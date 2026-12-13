import Extensions.Prescribe
import Mathlib.NumberTheory.Real.Irrational

/-! A rational 9 by 15 channel whose exponentiated capacity is 3 but
whose unique optimal input and output generate a quadratic field. -/
namespace Extensions.Fields
open Real Finset Laws Prescribe
noncomputable section

abbrev X := Fin 6 ⊕ Fin 3
abbrev Y := Fin 6 ⊕ Fin 6 ⊕ Fin 3

def matrix : X → Y → ℚ
  | .inl i, .inl j => if i = j then 0 else 1/10
  | .inr _, .inl _ => 1/10
  | .inl i, .inr (.inl j) => if i = j then 1/2 else 0
  | .inr i, .inr (.inr j) => if i = j then 2/5 else 0
  | _, _ => 0

def W (x : X) (y : Y) : ℝ := matrix x y
def φ : ℝ := (1 + √5) / 2

def p : X → ℝ
  | .inl _ => (3 - √5)/6
  | .inr _ => (√5 - 2)/3

def q : Y → ℝ
  | .inl _ => (3 + √5)/60
  | .inr (.inl _) => (3 - √5)/12
  | .inr (.inr _) => 2*(√5 - 2)/15

private lemma bounds : (2:ℝ) < √5 ∧ √5 < 3 := by
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  constructor <;> nlinarith [Real.sqrt_nonneg 5]

private lemma cast_choice (P : Prop) [Decidable P] (a b : ℚ) :
    ((if P then a else b : ℚ) : ℝ) = if P then (a:ℝ) else b := by split <;> rfl

private lemma drop (P : Prop) [Decidable P] (a : ℝ) :
    (if P then 0 else a) = a - (if P then a else 0) := by split <;> simp

private lemma channel : ∀ x, Prob (W x) := by
  intro x
  constructor
  · intro y
    rcases x with i|i <;> rcases y with j|j|j <;>
      simp only [W, matrix] <;> (try split_ifs) <;> norm_num
  · rcases x with i|i <;>
      simp [Fintype.sum_sum_type, W, matrix, cast_choice, drop, sum_sub_distrib] <;>
      norm_num

private lemma prior : Prob p := by
  constructor
  · rintro (i|i) <;> simp only [p] <;> linarith [bounds.1,bounds.2]
  · simp [Fintype.sum_sum_type,p]
    ring

private lemma positive : ∀ y, 0 < q y := by
  rintro (j|j|j) <;> simp only [q] <;> linarith [bounds.1,bounds.2]

private lemma output : out p W = q := by
  funext y
  rcases y with i|i|i <;>
    simp [Fintype.sum_sum_type,out,p,W,matrix,q,cast_choice,mul_ite,drop,mul_sub,sum_sub_distrib] <;> ring

private lemma recover (z : X → ℝ) (hz : out z W = q) : z = p := by
  funext x
  rcases x with i|i
  · have h := congrFun hz (.inr (.inl i))
    simp [Fintype.sum_sum_type,out,W,matrix,q,cast_choice,mul_ite] at h
    simp only [p]
    linarith
  · have h := congrFun hz (.inr (.inr i))
    simp [Fintype.sum_sum_type,out,W,matrix,q,cast_choice,mul_ite] at h
    simp only [p]
    linarith

def exponent : Y → ℝ
  | .inl _ => 2
  | .inr (.inl _) => -2
  | .inr (.inr _) => -3

private lemma logs :
    log ((1/10) / ((3 + √5)/60)) = log 3 - 2*log φ ∧
    log ((1/2) / ((3 - √5)/12)) = log 3 - -2*log φ ∧
    log ((2/5) / (2*(√5 - 2)/15)) = log 3 - -3*log φ := by
  have t : 0 < φ := by unfold φ; positivity
  have a : (0:ℝ) < 3 - √5 := sub_pos.mpr bounds.2
  have b : (0:ℝ) < √5 - 2 := sub_pos.mpr bounds.1
  have sq : (√5:ℝ)^2 = 5 := by norm_num
  have cube : (√5:ℝ)^3 = 5*√5 := by rw [pow_succ,sq]
  have fourth : (√5:ℝ)^4 = 25 := by rw [pow_succ,cube]; nlinarith
  have a₁ : ((1/10) / ((3 + √5)/60):ℝ) = 3/φ^2 := by
    field_simp
    unfold φ
    nlinarith
  have a₂ : ((1/2) / ((3 - √5)/12):ℝ) = 3*φ^2 := by
    field_simp
    unfold φ
    nlinarith
  have a₃ : ((2/5) / (2*(√5 - 2)/15):ℝ) = 3*φ^3 := by
    field_simp
    unfold φ
    nlinarith
  rw [a₁,a₂,a₃,Real.log_div (by norm_num) (by positivity),
    Real.log_mul (by norm_num) (by positivity),Real.log_mul (by norm_num) (by positivity)]
  simp [Real.log_pow]

private lemma on_support (x : X) (y : Y) (h : W x y ≠ 0) :
    log (W x y / q y) = log 3 - exponent y * log φ := by
  obtain ⟨a,b,c⟩ := logs
  norm_num at a b c
  rcases x with i|i <;> rcases y with j|j|j <;>
    simp only [W,matrix,q,exponent] at h ⊢ <;> (try split_ifs at h ⊢) <;>
    norm_num at h <;> norm_num <;> assumption

private lemma zero_mean (x : X) : ∑ y, W x y * exponent y = 0 := by
  rcases x with i|i <;>
    simp [Fintype.sum_sum_type,W,matrix,cast_choice,exponent,ite_mul,drop,sub_mul,sum_sub_distrib] <;> ring

private lemma divergence (x : X) : rowD q (W x) = log 3 := by
  have item (y : Y) :
      W x y * log (W x y / q y) = W x y * log 3 - W x y * exponent y * log φ := by
    by_cases h : W x y = 0
    · simp [h]
    rw [on_support x y h]
    ring
  simp only [rowD,item,sum_sub_distrib,← sum_mul,(channel x).2,
    zero_mean,zero_mul,sub_zero,one_mul]

private lemma uniqueness :
    capacity W = log 3 ∧ ∀ z, Prob z → (information z W = log 3 ↔ z = p) := by
  have prob := out_prob prior channel
  rw [output] at prob
  obtain ⟨h,a⟩ := balanced_capacity channel prob positive divergence ⟨p,prior,output⟩
  refine ⟨h,fun z hz => (a z hz).trans ⟨recover z,?_⟩⟩
  rintro rfl
  exact output

/-- Capacity, uniqueness, and a named irrational coordinate at the optimum.
The matrix is a rational function on a sum of finite types. -/
theorem golden_channel :
    (∀ x, Prob (W x)) ∧ capacity W = log 3 ∧ Prob p ∧
    (∀ z, Prob z → (information z W = capacity W ↔ z = p)) ∧
    out p W = q ∧ Irrational (q (.inl 0)) := by
  refine ⟨channel, uniqueness.1, prior, ?_, output, ?_⟩
  · rw [uniqueness.1]
    exact uniqueness.2
  · have h : Irrational (√5) := by
      simpa using Nat.Prime.irrational_sqrt (show Nat.Prime 5 by decide)
    simpa [q] using ((h.natCast_add 3).div_natCast (show (60:ℕ) ≠ 0 by decide))

/-- The actual joint variance in square nats at every optimizer. -/
theorem golden_variance (z : X → ℝ) (hz : Prob z) (opt : information z W = capacity W) :
    joint z W = 2 * √5 * (log φ)^2 := by
  rw [uniqueness.1] at opt
  have equ := (uniqueness.2 z hz).mp opt
  subst z
  have item (x : X) (y : Y) :
      W x y * (log (W x y / q y) - log 3)^2 = W x y * (exponent y * log φ)^2 := by
    by_cases h : W x y = 0
    · simp [h]
    rw [on_support x y h]
    ring
  unfold joint
  rw [output,opt]
  simp only [item,mul_sum,← mul_assoc]
  rw [sum_comm]
  have e (y : Y) : ∑ x, p x * W x y = q y := congrFun output y
  simp only [← sum_mul,e]
  simp [Fintype.sum_sum_type,exponent,q]
  ring

end
end Extensions.Fields
