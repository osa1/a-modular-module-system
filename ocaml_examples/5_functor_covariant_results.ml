(* Functor covariance on results: a functor that returns MORE components
   than required can be used where fewer are expected. *)

module type S = sig
  type t
end

module type EXPECTED = functor (X : S) -> sig
  val v : int
end

(* F returns {v, w} but the signature only requires {v} *)
module F : EXPECTED = functor (X : S) -> struct
  let v = 1
  let w = 2   (* extra, dropped by the constraint *)
end

module Arg = struct
  type t = int
end

module Result = F(Arg)

let () = Printf.printf "Result.v = %d\n" Result.v
