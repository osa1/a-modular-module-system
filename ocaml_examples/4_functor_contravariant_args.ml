(* Functor contravariance on arguments: a functor that accepts a LESS
   restrictive argument can be used where a MORE restrictive one is expected.

   F1 only requires {type t} from its argument.
   The signature expects a functor requiring {type t; val x : int}.
   F1 is compatible because it demands LESS -- any module with {type t; val x}
   certainly has {type t}, so F1 can handle it. *)

module type SMALL = sig
  type t
end

module type BIG = sig
  type t
  val x : int
end

module type EXPECTED = functor (X : BIG) -> sig
  val v : int
end

(* F1 only requires SMALL, which is less restrictive than BIG *)
module F1 : EXPECTED = functor (X : SMALL) -> struct
  let v = 1
end

(* Apply F1 to a module satisfying BIG *)
module Arg = struct
  type t = int
  let x = 42
end

module Result = F1(Arg)

let () = Printf.printf "Result.v = %d\n" Result.v
