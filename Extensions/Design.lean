import Extensions.Arrays
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! A finite obstruction to the complement incidence matrix of a projective
plane. The modular argument only needs that p divides the order once.
The sign obstruction comes from a two-dimensional character sum. -/

namespace Extensions.Design
open Finset
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p
local notation "χ" => (ZMod.stdAddChar (N := p))

private def G (p : ℕ) [Fact p.Prime] : ℂ :=
  ∑ a : ZMod p, ZMod.stdAddChar (a^2)

private def S (t : K) : ℂ :=
  ∑ x : K × K, χ (t * (x.1^2+x.2^2))

private lemma similitude {t : K} (ht : t ≠ 0) : S t = G p ^ 2 := by
  obtain ⟨a,b,ab⟩ := ZMod.sq_add_sq p t
  let f : K × K → K × K := fun x => (a*x.1-b*x.2,b*x.1+a*x.2)
  have inj : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨u,v⟩ h
    obtain ⟨e,g⟩ := Prod.mk.inj h
    dsimp only at e g
    apply Prod.ext
    · change x = u
      apply mul_left_cancel₀ ht
      rw [← ab]
      linear_combination a*e + b*g
    · change y = v
      apply mul_left_cancel₀ ht
      rw [← ab]
      linear_combination -b*e + a*g
  let perm := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩)
  calc
    _ = ∑ x : K × K, χ (x.1^2+x.2^2) := by
      apply Fintype.sum_equiv perm
      rintro ⟨x,y⟩
      change χ (t*(x^2+y^2)) = χ ((a*x-b*y)^2+(b*x+a*y)^2)
      congr 1
      rw [← ab]
      ring
    _ = _ := by
      rw [Fintype.sum_prod_type,sq (G p)]
      unfold G
      simp only [AddChar.map_add_eq_mul,← mul_sum,← sum_mul]

private lemma nonzero_form (hp : p % 4 = 3) (x : K × K) :
    x.1^2 + x.2^2 = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_cases zero : x.2 = 0
    · rw [zero,zero_pow (by decide : 2 ≠ 0),add_zero] at h
      exact Prod.ext (sq_eq_zero_iff.mp h) zero
    have ns : IsSquare (-1:K) := by
      refine ⟨x.1/x.2,?_⟩
      rw [← sq,div_pow,eq_div_iff (pow_ne_zero _ zero),neg_one_mul]
      exact (eq_neg_of_add_eq_zero_left h).symm
    exact False.elim ((FiniteField.isSquare_neg_one_iff.mp ns) (by rwa [ZMod.card]))
  · rintro rfl
    simp

/-- Sign of the complete quadratic Gauss sum squared, by averaging over
all scalar multiples of the binary sum of squares. -/
theorem gauss_square (hp : p % 4 = 3) :
    (∑ a : ZMod p, ZMod.stdAddChar (a^2))^2 = -(p:ℂ) := by
  have aux : ∑ t : K, S t = (p:ℂ) := by
    unfold S
    rw [sum_comm]
    simp only [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p),
      nonzero_form hp,ZMod.card]
    simp
  have val (t : K) : S t = G p ^ 2 + if t = 0 then (p:ℂ)^2 - G p ^ 2 else 0 := by
    by_cases h : t = 0
    · simp [h,S,AddChar.map_zero_eq_one,Fintype.card_prod,ZMod.card,sq]
    simp [h,similitude h]
  simp only [val,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,ZMod.card,
    sum_ite_eq',mem_univ,if_true] at aux
  have ge : 1 < p := (Fact.out : p.Prime).one_lt
  have ne : (p:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ge.ne')
  change G p ^ 2 = -(p:ℂ)
  apply mul_left_cancel₀ ne
  linear_combination aux

private lemma cancel (two : (2:K) ≠ 0) (a : K) (h : a ≠ 0) :
    (∑ b : K, χ (2*b*a)) = 0 := by
  simp_rw [mul_comm (2:K),mul_assoc]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
  simp [mul_ne_zero two h]

variable {P I : Type*} [Fintype P] [Fintype I]

private lemma c_sum (f : P → K) : χ (∑ x, f x) = ∏ x, χ (f x) := by
  classical
  suffices all : ∀ s : Finset P, χ (∑ x ∈ s, f x) = ∏ x ∈ s, χ (f x) from all _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty,prod_empty,AddChar.map_zero_eq_one]
  | @insert a s ne ih => rw [sum_insert ne,prod_insert ne,AddChar.map_add_eq_mul,ih]

private def dot (x y : P → K) : K := ∑ i, x i * y i
private def q (x : P → K) : K := ∑ i, (x i)^2
private def amp (x : P → K) : ℂ := χ (q x)

private lemma gauss_all [DecidableEq P] :
    (∑ x : P → K, amp x) = G p ^ Fintype.card P := by
  unfold amp q
  simp_rw [c_sum]
  have e := Fintype.prod_sum (κ := fun _ : P => K) (fun _ x => χ (x^2))
  rw [← e]
  simp [G]

private def orth (f : I → P → K) (x : P → K) : Prop := ∀ i, dot (f i) x = 0

private def null (f : I → P → K) : Submodule K (P → K) where
  carrier := {x | orth f x}
  zero_mem' := by change orth f 0; intro i; simp [dot]
  add_mem' := by
    intro x y hx hy
    change orth f x at hx
    change orth f y at hy
    change orth f (x+y)
    intro i
    unfold dot
    simp only [Pi.add_apply,mul_add,sum_add_distrib]
    exact (congrArg₂ (·+·) (hx i) (hy i)).trans (zero_add _)
  smul_mem' := by
    intro r x hx
    change orth f x at hx
    change orth f (r • x)
    intro i
    have e : dot (f i) (r • x) = r * dot (f i) x := by
      unfold dot
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      simp [mul_left_comm]
    rw [e,hx i,mul_zero]

private def spanVec (f : I → P → K) (b : I → K) : P → K :=
  fun p => ∑ i, b i * f i p

private lemma dot_span (f : I → P → K) (b : I → K) (x : P → K) :
    dot (spanVec f b) x = ∑ i, b i * dot (f i) x := by
  unfold dot spanVec
  simp only [sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

private lemma shift (f : I → P → K) (hf : ∀ i j, dot (f i) (f j) = 0)
    (b : I → K) (x : P → K) :
    amp (x + spanVec f b) = amp x * ∏ i, χ (2*b i*dot (f i) x) := by
  have zero : q (spanVec f b) = 0 := by
    have d : ∀ i, dot (f i) (spanVec f b) = 0 := by
      intro i
      have sym : dot (f i) (spanVec f b) = dot (spanVec f b) (f i) :=
        sum_congr rfl fun _ _ => mul_comm _ _
      rw [sym,dot_span]
      simp [hf]
    have eq : q (spanVec f b) = dot (spanVec f b) (spanVec f b) := by simp [dot,q,sq]
    rw [eq,dot_span]
    simp [d]
  have add : q (x + spanVec f b) = q x + (∑ i, 2*b i*dot (f i) x) + q (spanVec f b) := by
    have e : (∑ i, 2*b i*dot (f i) x) = 2 * dot (spanVec f b) x := by
      simp only [dot_span,mul_sum,mul_assoc]
    rw [e]
    unfold q dot
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [Pi.add_apply]
    ring
  unfold amp
  rw [add,zero,add_zero,AddChar.map_add_eq_mul,c_sum]

private lemma restrict_sum [DecidableEq P] [DecidableEq I] (f : I → P → K)
    (hf : ∀ i j, dot (f i) (f j) = 0) (two : (2:K) ≠ 0) [Fintype (null f)] :
    (∑ x : P → K, amp x) = ∑ x : null f, amp x.val := by
  classical
  have average (x : P → K) : (∑ b : I → K, amp (x + spanVec f b)) =
      (Fintype.card (I → K) : ℂ) * (if x ∈ null f then amp x else 0) := by
    by_cases h : x ∈ null f
    · rw [if_pos h]
      change ∀ i, dot (f i) x = 0 at h
      have cz := (χ).map_zero_eq_one
      simp [shift f hf,h,cz]
    rw [if_neg h,mul_zero]
    change ¬ (∀ i, dot (f i) x = 0) at h
    obtain ⟨i,hi⟩ := not_forall.mp h
    simp_rw [shift f hf]
    rw [← mul_sum,← Fintype.prod_sum (κ := fun _ : I => K) (fun j t => χ (2*t*dot (f j) x)),
        prod_eq_zero (mem_univ i) (cancel two _ hi),mul_zero]
  have pos : (Fintype.card (I → K) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  apply mul_left_cancel₀ pos
  calc
    _ = ∑ b : I → K, ∑ x : P → K, amp (x + spanVec f b) := by
      have inv (b : I → K) : (∑ x : P → K, amp (x + spanVec f b)) = ∑ x : P → K, amp x :=
        Equiv.sum_comp (Equiv.addRight (spanVec f b)) amp
      simp [inv]
    _ = _ := by
      rw [sum_comm]
      simp_rw [average]
      rw [← mul_sum,← sum_filter]
      congr 1
      exact sum_subtype _ (by simp) _

private lemma impossible [DecidableEq P] [DecidableEq I] (hp : p % 4 = 3)
    (sz : Fintype.card P % 4 = 3) (unity : (Fintype.card P : K) = 1)
    (f : I → P → K) (hf : ∀ i j, dot (f i) (f j) = 0)
    (rows : ∀ i, ∑ j, f i j = 0)
    (form : ∀ x, orth f x → q x = (∑ j, x j)^2) : False := by
  classical
  let _ : Fintype (null f) := Fintype.ofFinite _
  let move (a : K) : null f := ⟨fun _ => a, by
    change ∀ i, dot (f i) (fun _ => a) = 0
    intro i
    unfold dot
    rw [← sum_mul,rows,zero_mul]⟩
  have axes (x : null f) : (∑ a : K, amp (x + move a).val) = G p := by
    unfold G
    apply Fintype.sum_equiv (Equiv.addLeft (∑ i, x.val i))
    intro a
    unfold amp
    rw [form _ (x + move a).property]
    change χ ((∑ i, (x.val i + a))^2) = χ (((∑ i, x.val i) + a)^2)
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,unity,one_mul]
  have two : (2:K) ≠ 0 := by
    have d : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp d
  have eq : (p:ℂ)*G p ^ Fintype.card P = (Fintype.card (null f) : ℂ) * G p := by
    calc
      _ = ∑ a : K, ∑ x : null f, amp (x + move a).val := by
        have inv (a : K) : (∑ x : null f, amp (x + move a).val) = ∑ x : null f, amp x.val :=
          Equiv.sum_comp (Equiv.addRight (move a)) (fun x => amp x.val)
        simp only [inv,← restrict_sum f hf two,gauss_all,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
      _ = _ := by
        rw [sum_comm]
        simp only [axes,sum_const,card_univ,nsmul_eq_mul]
  have g : G p ^ 2 = -(p:ℂ) := gauss_square hp
  have pos : 0 < p := (Fact.out : p.Prime).pos
  have ne : G p ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 2 ≠ 0)] at g
    exact (neg_ne_zero.mpr (by exact_mod_cast pos.ne' : (p:ℂ) ≠ 0)) g.symm
  let r := Fintype.card P / 4
  have n : Fintype.card P = 2*(2*r+1)+1 := by unfold r; omega
  rw [n,pow_succ] at eq
  have val : G p ^ (2*(2*r+1)) = -(p:ℂ)^(2*r+1) := by
    rw [pow_mul,g,(show Odd (2*r+1) from ⟨r,rfl⟩).neg_pow]
  rw [val,← mul_assoc] at eq
  have bad := mul_right_cancel₀ ne eq
  have real_bad : (p:ℝ)*(-(p:ℝ)^(2*r+1)) = (Fintype.card (null f) : ℝ) := by
    exact_mod_cast bad
  have neg : (p:ℝ)*(-(p:ℝ)^(2*r+1)) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (neg_neg_of_pos (by positivity))
  linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (null f))]

private lemma gram [DecidableEq P] (m : ℤ) (A : I → P → ℤ)
    (col : ∀ p q, (∑ i, A i p * A i q) = m*(m-1) + if p = q then (m:ℤ) else 0)
    (z : P → ℤ) :
    (∑ i, (∑ p, A i p * z p)^2) = m*(∑ p, z p ^ 2) + m*(m-1)*(∑ p, z p)^2 := by
  calc
    _ = ∑ i, ∑ p, ∑ r, A i p * A i r * (z p * z r) := by
      apply sum_congr rfl
      intro i _
      rw [sq,sum_mul]
      apply sum_congr rfl
      intro j _
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      ring
    _ = ∑ p, ∑ r, (m*(m-1) + if p = r then (m:ℤ) else 0) * (z p * z r) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      rw [← sum_mul,col]
    _ = _ := by
      simp only [add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true,
        ← mul_sum, ← sum_mul]
      simp only [sq]
      ring

/-- Bruck--Ryser obstruction when some prime congruent to three modulo
four divides the order exactly once. This version uses integer Gram data. -/
theorem obstruction [DecidableEq P] [DecidableEq I] {m : ℕ}
    (hp : p % 4 = 3) (hm : m % 4 = 1 ∨ m % 4 = 2)
    (divides : p ∣ m) (once : ¬p^2 ∣ m)
    (sz : Fintype.card P = m*m + m + 1)
    (A : I → P → ℤ) (total : ∀ i, ∑ j, A i j = (m:ℤ)^2)
    (row : ∀ i j, (∑ a, A i a * A j a) =
      (m:ℤ)*(m-1) + if i = j then (m:ℤ) else 0)
    (col : ∀ a b, (∑ i, A i a * A i b) =
      (m:ℤ)*(m-1) + if a = b then (m:ℤ) else 0) : False := by
  let f : I → P → K := fun i j => A i j
  have sm : Fintype.card P % 4 = 3 := by
    rw [sz,Nat.add_mod,Nat.add_mod (m*m),Nat.mul_mod]
    rcases hm with he|he <;> rw [he]
  have z0 := (ZMod.natCast_eq_zero_iff m p).mpr divides
  have one : (Fintype.card P : K) = 1 := by rw [sz]; simp [z0]
  apply impossible hp sm one f
  · intro i j
    have e : dot (f i) (f j) = ((∑ k, A i k * A j k : ℤ) : K) := by
      simp [dot,f]
    rw [e,row]
    split <;> simp [z0]
  · intro i
    have e : (∑ j, f i j) = ((∑ j, A i j : ℤ) : K) := by simp [f]
    rw [e,total]
    simp [z0]
  intro x hx
  let z : P → ℤ := fun i => (x i).val
  have lift (j : P) : (z j : K) = x j := by simp [z]
  have div : (p:ℤ)^2 ∣ ∑ i, (∑ j, A i j * z j)^2 := by
    apply dvd_sum
    intro i _
    have h : (p:ℤ) ∣ ∑ j, A i j * z j := by
      have hi := hx i
      unfold dot at hi
      have e : ((∑ j, A i j * z j : ℤ) : K) = 0 := by
        rw [Int.cast_sum]
        simp only [Int.cast_mul,lift]
        exact hi
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp e
    exact pow_dvd_pow_of_dvd h 2
  rw [gram m A col z,mul_assoc (m:ℤ) (m-1) _,← mul_add] at div
  obtain ⟨d,hd⟩ := divides
  have dn : (d:K) ≠ 0 := by
    intro bad
    exact once (by rw [hd,sq]; exact mul_dvd_mul_left _ ((ZMod.natCast_eq_zero_iff _ _).mp bad))
  have dm : (m:ℤ) = p * (d:ℤ) := by exact_mod_cast hd
  have pn : (p:ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have div2 : (p:ℤ) ∣ d * ((∑ j, z j^2) + ((m:ℤ)-1)*(∑ j, z j)^2) := by
    apply (mul_dvd_mul_iff_left pn).mp
    rw [← mul_assoc,← dm,← sq]
    exact div
  have red := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr div2
  push_cast at red
  simp only [lift,z0,zero_sub,neg_one_mul,mul_eq_zero,dn,false_or] at red
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg,q] using red)

end
end Extensions.Design
