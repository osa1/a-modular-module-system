(* More general value types: a module can provide a more general (polymorphic)
   type than the signature requires. *)

module type S = sig
  val f : int -> int
end

module M : S = struct
  let f x = x   (* f : 'a -> 'a, more general than int -> int *)
end

let () = Printf.printf "M.f 42 = %d\n" (M.f 42)
