import Extensions.OptimalZ
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Analysis.Complex.Basic

namespace LogApplication
open Extensions
noncomputable section

local notation "Kalg" => algebraicClosure ℚ ℂ

def Input : Prop :=
  AlgebraicIndependent Kalg (fun i : Option Nat.Primes =>
    Option.elim i (Real.pi : ℂ) (fun p => (Real.log (p.val : ℝ) : ℂ)))

theorem transfer (h : Input) :
    AlgebraicIndependent Kalg (Entropy.pair (1/6)) :=
  Entropy.of_prime_logs h

end
end LogApplication
