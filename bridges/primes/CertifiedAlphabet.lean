import Main
import SchoenfeldRH.Main
import Extensions.RefinedAlphabet

/-! Composition on the toolchain shared by the two upstream projects.
No extra assumption is provided to these results. -/
namespace CertifiedAlphabet
open Extensions

theorem schoenfeld : Alphabets.Schoenfeld :=
  SchoenfeldRH.schoenfeldBoundStrict_iff_riemannHypothesis.mpr riemannHypothesis

theorem primePower (x : ℕ) (hx : 2 ≤ x) :
    ∃ q : ℕ, IsPrimePow q ∧ x ≤ q ∧ 6*q ≤ 7*x :=
  Alphabets.alphabet_bound schoenfeld x hx

theorem explicitWindow (x : ℝ) (hx : 256 ≤ x) :
    ∃ q : ℕ, IsPrimePow q ∧ x < q ∧ (q : ℝ) ≤ x*(1+Alphabets.rho x)/(1-Alphabets.rho x) :=
  Alphabets.calibrated schoenfeld x hx

theorem generator (n : ℕ) (hn : 3 ≤ n) :
    ∃ q, IsPrimePow q ∧ n-1 ≤ q ∧ 6*q ≤ 7*(n-1) ∧
      ∃ f : Fin q × Fin q → Fin n → Fin q,
        ∀ i j, i ≠ j → Function.Bijective (fun x => (f x i, f x j)) :=
  Arrays.exists_generator schoenfeld n hn

theorem second (x : ℕ) (hx : 2 ≤ x) (h6 : x ≠ 6) (h20 : x ≠ 20) :
    ∃ q : ℕ, IsPrimePow q ∧ x ≤ q ∧ 20*q < 23*x :=
  Alphabets.below_second schoenfeld x hx h6 h20

theorem secondGenerator (n : ℕ) (hn : 3 ≤ n) (h7 : n ≠ 7) :
    ∃ q, IsPrimePow q ∧ n-1 ≤ q ∧ 20*q ≤ 23*(n-1) ∧
      ∃ f : Fin q × Fin q → Fin n → Fin q,
        ∀ i j, i ≠ j → Function.Bijective (fun x => (f x i, f x j)) :=
  Alphabets.second_generator schoenfeld n hn h7

end CertifiedAlphabet
