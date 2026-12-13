import Input
import OAI.NumberTheory.Transcendence.MixedTate.NumericalPeriods

namespace LogApplication
open Extensions
noncomputable section

theorem input_from_source : Input :=
  OAI.NumberTheory.Transcendence.MixedTate.algebraicIndependent_pi_primeLogs

/-- The false coordinate is the Shannon entropy and the true coordinate
is the information variance of a binary law, both in base two. -/
theorem oneSixth : AlgebraicIndependent (algebraicClosure ℚ ℂ)
    (fun i : Bool => if i then (Entropy.variance (1/6) : ℂ)
                     else (Entropy.mean (1/6) : ℂ)) :=
  transfer input_from_source

/-- Rational Bernoulli laws in lowest terms, ordered by smaller numerator. -/
theorem coins (u v : ℕ) (hu : 0 < u) (huv : u ≤ v) (hc : Nat.Coprime u v) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (Entropy.pair ((u:ℝ)/(u+v))) ↔
      ¬Entropy.Exceptional u v :=
  Entropy.coin_classification (K := algebraicClosure ℚ ℂ) input_from_source u v hu huv hc

/-- Independence for the two information moments at the explicit input law. -/
theorem reciprocalZ (k : ℕ) (hk : 2 ≤ k) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (Entropy.zPair k) :=
  Entropy.reciprocal_z (K := algebraicClosure ℚ ℂ) input_from_source k hk

/-- Capacity is a supremum over all binary input probabilities.
The variance is taken at the unique maximizing probability. -/
theorem capacityVariance (k : ℕ) (hk : 2 ≤ k) :
    let a := 1/((k:ℝ)+1)
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun i : Bool =>
       if i then (Entropy.zVariance a (Entropy.zWeight k) : ℂ)
       else (Entropy.zCapacity a : ℂ)) :=
  Entropy.optimal_z (K := algebraicClosure ℚ ℂ) input_from_source k hk

end
end LogApplication
