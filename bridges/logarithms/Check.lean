import Lean
import CertifiedEntropy
import Extensions.Binary

/- The original theorem in CertifiedEntropy is stated with the
three nonzero cells. This checks the same conclusion with the finite
stochastic matrix, all priors, and the variance of log likelihood. -/
theorem LogApplication.matrix (k : ℕ) (hk : 2 ≤ k) :
    let W := Extensions.Binary.channel (1/((k:ℝ)+1))
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun i : Bool =>
      if i then (Extensions.Binary.varianceBits (Extensions.Binary.input
        (Extensions.Entropy.zWeight k)) W : ℂ)
      else ((Extensions.Laws.capacity W / Real.log 2 : ℝ) : ℂ)) :=
  Extensions.Binary.capacity_variance LogApplication.input_from_source k hk

open Lean Elab Command
#print Extensions.Entropy.info
#print Extensions.Entropy.mean
#print Extensions.Entropy.variance
#check LogApplication.oneSixth
#print Extensions.Entropy.Exceptional
#print Extensions.Entropy.zWeight
#print Extensions.Entropy.zMean
#print Extensions.Entropy.zVariance
#print Extensions.Entropy.zPair
#check Extensions.Entropy.zFormula
#check LogApplication.coins
#check LogApplication.reciprocalZ
#print Extensions.Entropy.zCapacity
#check Extensions.Entropy.z_maximizer
#check Extensions.Entropy.z_capacity_eq
#check LogApplication.capacityVariance
#check Extensions.Binary.cells
#check Extensions.Binary.optimized
#check LogApplication.matrix
#check OAI.NumberTheory.Transcendence.MixedTate.algebraicIndependent_logarithms

run_cmd do
  for n in [`OAI.NumberTheory.Transcendence.MixedTate.algebraicIndependent_pi_primeLogs,
            `LogApplication.transfer, `LogApplication.input_from_source, `LogApplication.oneSixth,
            `Extensions.Entropy.zFormula, `LogApplication.coins, `LogApplication.reciprocalZ,
            `Extensions.Entropy.z_maximizer, `Extensions.Entropy.z_capacity_eq,
            `LogApplication.capacityVariance, `Extensions.Binary.cells, `Extensions.Binary.optimized,
            `LogApplication.matrix,
            `OAI.NumberTheory.Transcendence.MixedTate.algebraicIndependent_logarithms] do
    let some info := (← getEnv).find? n | throwError "Missing result {n}"
    if !info.isTheorem then throwError "Expected theorem {n}"
    let axs ← collectAxioms n
    for ax in axs do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unapproved axiom {ax} in {n}"
    IO.println s!"Checked {n} via {axs}"
