(* More precise type specifications: a module can make an abstract type
   in the signature concrete (manifest). *)

module type S = sig
  type t           (* abstract *)
  val zero : t
  val to_int : t -> int
end

module M : S = struct
  type t = int     (* concrete: t = int *)
  let zero = 0
  let to_int x = x
end

(* Outside, M.t is abstract -- we can't treat M.zero as an int directly.
   We must use M.to_int. *)
let () = Printf.printf "M.to_int M.zero = %d\n" (M.to_int M.zero)
