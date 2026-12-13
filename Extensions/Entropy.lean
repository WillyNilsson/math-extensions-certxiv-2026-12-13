import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open MvPolynomial
namespace Extensions.Entropy
noncomputable section
variable {K L I J : Type*} [Field K] [Field L] [Algebra K L]

/-- Clear all powers of a common denominator. Specializing the extra
variable to 1 recovers the original polynomial. -/
private lemma clear_powers (x : Option I → L) (hx : x none ≠ 0)
    (p : MvPolynomial I K) :
    ∃ (q : MvPolynomial (Option I) K) (n : ℕ),
      aeval x q = x none ^ n * aeval (fun i => x (some i) / x none) p ∧
      aeval (fun i => Option.elim i (1 : MvPolynomial I K) X) q = p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨C a,0,?_,?_⟩ <;> simp
  | add p q hp hq =>
    obtain ⟨P,m,hP,hP'⟩ := hp
    obtain ⟨Q,n,hQ,hQ'⟩ := hq
    refine ⟨P * X none ^ n + Q * X none ^ m,m+n,?_,?_⟩
    · simp only [map_add,map_mul,map_pow,aeval_X,hP,hQ,pow_add]
      ring
    rw [map_add,map_mul,map_mul,hP',hQ']
    simp
  | mul_X p i hp =>
    obtain ⟨P,m,hP,hP'⟩ := hp
    refine ⟨P * X (some i),m+1,?_,?_⟩
    · simp only [map_mul,aeval_X,hP,pow_succ]
      field_simp
    rw [map_mul,hP',aeval_X]
    rfl

/-- Passing from natural logarithms to bits, with the denominator
coordinate dropped, preserves algebraic independence. -/
theorem normalize (x : Option I → L) (hx : AlgebraicIndependent K x) :
    AlgebraicIndependent K (fun i => x (some i) / x none) := by
  apply algebraicIndependent_iff.mpr
  intro p h
  obtain ⟨q,n,hq,back⟩ := clear_powers x (hx.ne_zero none) p
  rw [h,mul_zero] at hq
  rw [hx.eq_zero_of_aeval_eq_zero q hq,map_zero] at back
  exact back.symm

/-- All polynomial identities in a collection of observables can be
decided by substitution once the logarithm coordinates are independent. -/
theorem relation_test (x : I → L) (hx : AlgebraicIndependent K x)
    (P : J → MvPolynomial I K) (q : MvPolynomial J K) :
    aeval (fun j => aeval x (P j)) q = 0 ↔ bind₁ P q = 0 := by
  rw [← aeval_bind₁]
  exact ⟨hx.eq_zero_of_aeval_eq_zero _,fun h => by rw [h,map_zero]⟩

/-- A polynomial change with a polynomial left inverse preserves
algebraic independence. -/
theorem reparametrize (x : I → L) (hx : AlgebraicIndependent K x)
    (P : J → MvPolynomial I K) (Q : I → MvPolynomial J K)
    (inv : ∀ i, aeval Q (P i) = X i) :
    AlgebraicIndependent K (fun i => aeval x (P i)) := by
  apply algebraicIndependent_iff.mpr
  intro p hp
  have zero := (relation_test x hx P p).mp hp
  have h := aeval_bind₁ Q P p
  rw [zero,map_zero,show (fun i => aeval Q (P i)) = X from funext inv,
      aeval_X_left, AlgHom.id_apply] at h
  exact h.symm

theorem power_coordinate [DecidableEq I] (x : I → L) (hx : AlgebraicIndependent K x)
    (i : I) (n : ℕ) (hn : 0 < n) :
    AlgebraicIndependent K (fun j => if j = i then x j ^ n else x j) := by
  let y := fun j => if j = i then x j ^ n else x j
  have e : y '' {i}ᶜ = x '' {i}ᶜ := Set.image_congr fun j hj => if_neg hj
  obtain ⟨h,t⟩ := (AlgebraicIndependent.iff_transcendental_adjoin_image i).mp hx
  apply (AlgebraicIndependent.iff_transcendental_adjoin_image i).mpr
  change AlgebraicIndependent K (fun j : {j // j ≠ i} => y j) ∧
    Transcendental (Algebra.adjoin K (y '' {i}ᶜ)) (y i)
  have he : (fun j : {j // j ≠ i} => y j) = fun j : {j // j ≠ i} => x j :=
    funext fun j => if_neg j.property
  rw [he,e,show y i = x i ^ n from if_pos rfl]
  exact ⟨h,t.pow hn⟩

private def triangular (a b c : K) (z : Bool → L) (i : Bool) : L :=
  if i then algebraMap K L c * z true
  else z false + algebraMap K L a + algebraMap K L b * z true

private lemma triangular_ai (z : Bool → L) (hz : AlgebraicIndependent K z)
    (a b c : K) (hc : c ≠ 0) : AlgebraicIndependent K (triangular a b c z) := by
  let P : Bool → MvPolynomial Bool K :=
    fun i => if i then C c * X true else X false + C a + C b * X true
  let Q : Bool → MvPolynomial Bool K :=
    fun i => if i then C c⁻¹ * X true else X false - C a - C b * (C c⁻¹ * X true)
  have inv : ∀ i, aeval Q (P i) = X i := by
    intro i
    cases i
    · simp [P,Q]
      ring
    simp [P,Q]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  have e : (fun i => aeval z (P i)) = triangular a b c z := by
    funext i
    cases i <;> simp [P,triangular]
  rw [← e]
  exact reparametrize z hz P Q inv

/-- An affine first coordinate and a nonzero scaled power of the second.
The triangular dependence matches binary entropy and information variance. -/
theorem affine_power (z : Bool → L) (hz : AlgebraicIndependent K z)
    (a b c : K) (hc : c ≠ 0) (n : ℕ) (hn : 0 < n) :
    AlgebraicIndependent K (fun i : Bool =>
      if i then algebraMap K L c * (z true)^n
      else z false + algebraMap K L a + algebraMap K L b * z true) := by
  have t := triangular_ai z hz a b 1 one_ne_zero
  have p := power_coordinate _ t true n hn
  have u := triangular_ai _ p 0 0 c hc
  convert u using 1
  funext i
  cases i <;> simp [triangular]

/-- Binary information in bits for a positive probability. -/
def info (x : ℝ) : ℝ := -Real.log x / Real.log 2

def mean (p : ℝ) : ℝ := p * info p + (1-p) * info (1-p)

def variance (p : ℝ) : ℝ :=
  p * (info p - mean p)^2 + (1-p) * (info (1-p) - mean p)^2

/-- False selects entropy, true selects varentropy. -/
def pair (p : ℝ) (i : Bool) : ℂ :=
  if i then (variance p : ℂ) else (mean p : ℂ)

def logs : Option Bool → ℂ
  | none => (Real.log 2 : ℝ)
  | some false => (Real.log 3 : ℝ)
  | some true => (Real.log 5 : ℝ)

theorem one_sixth :
    mean (1/6) = Real.log 3 / Real.log 2 + 1 + (-5/6) * (Real.log 5 / Real.log 2) ∧
    variance (1/6) = (5/36) * (Real.log 5 / Real.log 2)^2 := by
  have two : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  have e6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6:ℝ) = 2*3 from by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have l1 : Real.log (1/6) = -(Real.log 2 + Real.log 3) := by
    rw [Real.log_div one_ne_zero (by norm_num),e6,Real.log_one,zero_sub]
  have l2 : Real.log (5/6) = Real.log 5 - (Real.log 2 + Real.log 3) := by
    rw [Real.log_div (by norm_num) (by norm_num),e6]
  unfold variance mean info
  rw [show (1-1/6:ℝ) = 5/6 from by norm_num,l1,l2]
  constructor <;> field_simp <;> ring

/-- Direct application of the three-logarithm input at 2, 3 and 5.
The probability, normalization and variance are concrete. -/
theorem entropy_variance_independent [Algebra K ℂ] [CharZero K]
    (h : AlgebraicIndependent K logs) : AlgebraicIndependent K (pair (1/6)) := by
  have u := affine_power _ (normalize logs h) (1:K) (-5/6) (5/36)
    (by norm_num) 2 (by decide)
  convert! u using 1
  funext i
  unfold pair
  rw [one_sixth.1,one_sixth.2]
  cases i <;> norm_num [logs,map_ofNat]

/-- The upstream prime-logarithm family, including its extra π coordinate. -/
def primeLogs (i : Option Nat.Primes) : ℂ :=
  Option.elim i (Real.pi : ℂ) (fun p => (Real.log (p.val : ℝ) : ℂ))

private def threePrimes : Option Bool → Option Nat.Primes
  | none => some ⟨2,by decide⟩
  | some false => some ⟨3,by decide⟩
  | some true => some ⟨5,by decide⟩

/-- Only three coordinates of the prime-logarithm input are needed. -/
theorem of_prime_logs [Algebra K ℂ] [CharZero K]
    (h : AlgebraicIndependent K primeLogs) : AlgebraicIndependent K (pair (1/6)) := by
  apply entropy_variance_independent
  have inj : Function.Injective threePrimes := by
    intro x y
    rcases x with _|(_|_) <;> rcases y with _|(_|_) <;> decide
  have e : logs = primeLogs ∘ threePrimes := by
    funext x
    rcases x with _|(_|_) <;> norm_num [logs,primeLogs,threePrimes,Option.elim]
  rw [e]
  exact h.comp threePrimes inj

end
end Extensions.Entropy
