(* Extra components: a module can have more members than the signature requires.
   The extra members are hidden after sealing. *)

module type S = sig
  type t
  val x : int
end

module M : S = struct
  type t = int
  let x = 42
  let y = 0   (* extra component, not in S *)
end

(* M.x is accessible, but M.y is not -- it was dropped by the constraint *)
let () = Printf.printf "M.x = %d\n" M.x
