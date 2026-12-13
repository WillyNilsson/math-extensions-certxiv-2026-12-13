import Lean
import CertifiedAlphabet
open Lean Elab Command

#check CertifiedAlphabet.schoenfeld
#check CertifiedAlphabet.primePower
#check CertifiedAlphabet.explicitWindow
#check CertifiedAlphabet.generator
#check CertifiedAlphabet.second
#check CertifiedAlphabet.secondGenerator

run_cmd do
  for n in [`riemannHypothesis, `SchoenfeldRH.schoenfeldBoundStrict_iff_riemannHypothesis,
            `CertifiedAlphabet.schoenfeld, `CertifiedAlphabet.primePower,
            `CertifiedAlphabet.explicitWindow, `CertifiedAlphabet.generator,
            `CertifiedAlphabet.second, `CertifiedAlphabet.secondGenerator] do
    let some info := (← getEnv).find? n | throwError "Missing result {n}"
    if !info.isTheorem then throwError "Expected theorem {n}"
    let axs ← collectAxioms n
    for ax in axs do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unapproved axiom {ax} in {n}"
    IO.println s!"Checked {n} via {axs}"
