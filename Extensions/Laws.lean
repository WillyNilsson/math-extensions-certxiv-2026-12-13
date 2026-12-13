import Extensions.Dispersion
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.Group.Fin.Basic

/-! Finite likelihood laws and their realization by rational channels.
Formal information quantities in this module use natural logarithms. -/
namespace Extensions.Laws
open Finset Real
noncomputable section

variable {X Y I A : Type*}

def Prob [Fintype X] (p : X → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def out [Fintype X] (p : X → ℝ) (W : X → Y → ℝ) (y : Y) := ∑ x, p x * W x y

def rowD [Fintype Y] (q f : Y → ℝ) := ∑ y, f y * log (f y / q y)

def information [Fintype X] [Fintype Y] (p : X → ℝ) (W : X → Y → ℝ) :=
  ∑ x, p x * rowD (out p W) (W x)

def capacity [Fintype X] [Fintype Y] (W : X → Y → ℝ) :=
  ⨆ p : {p : X → ℝ // Prob p}, information p.val W

section Channel
variable [Fintype X] [Fintype Y]

lemma out_prob {p : X → ℝ} {W : X → Y → ℝ} (hp : Prob p) (hw : ∀ x, Prob (W x)) :
    Prob (out p W) := by
  constructor
  · intro y
    exact sum_nonneg (fun x _ => mul_nonneg (hp.1 x) ((hw x).1 y))
  unfold out
  rw [sum_comm]
  simpa only [← mul_sum, fun x => (hw x).2,mul_one] using
    (show (∑ x, p x * ∑ y, W x y) = 1 from by simp [fun x => (hw x).2,hp.2])

/-- The change-of-output identity, including rows of zero prior. -/
theorem center {p : X → ℝ} {W : X → Y → ℝ} (hp : Prob p) (hw : ∀ x, Prob (W x))
    (q : Y → ℝ) (hq : ∀ y, 0 < q y) :
    information p W + rowD q (out p W) = ∑ x, p x * rowD q (W x) := by
  have cell : ∀ x y, p x * (W x y * log (W x y / out p W y)) +
      p x * W x y * log (out p W y / q y) =
      p x * (W x y * log (W x y / q y)) := by
    intro x y
    by_cases h : p x * W x y = 0
    · simp only [← mul_assoc, h,zero_mul,add_zero]
    have pp : W x y ≠ 0 := right_ne_zero_of_mul h
    have low : 0 < out p W y := lt_of_lt_of_le
      ((mul_nonneg (hp.1 x) ((hw x).1 y)).lt_of_ne (Ne.symm h))
      (single_le_sum (f:=fun i => p i*W i y)
        (fun i _ => mul_nonneg (hp.1 i) ((hw i).1 y)) (mem_univ x))
    rw [log_div pp low.ne',log_div low.ne' (hq y).ne',log_div pp (hq y).ne']
    ring
  have e : rowD q (out p W) = ∑ x, ∑ y, p x * W x y * log (out p W y / q y) := by
    rw [sum_comm]
    unfold rowD
    exact sum_congr rfl fun y _ => by rw [← sum_mul]; rfl
  rw [e]
  unfold information rowD
  simp only [mul_sum,← sum_add_distrib,cell]

private lemma nonneg_term (v q : ℝ) (h : 0 ≤ v) (hq : 0 < q) :
    0 ≤ v*log (v/q)-v+q := by
  have p := mul_nonneg hq.le (Dispersion.phi_nonneg (v/q) (div_nonneg h hq.le))
  unfold Dispersion.phi at p
  rw [mul_add,mul_sub,mul_one,← mul_assoc,mul_div_cancel₀ _ hq.ne'] at p
  exact p

private lemma strict_term (v q : ℝ) (h : 0 ≤ v) (hq : 0 < q) (ne : v ≠ q) :
    0 < v*log (v/q)-v+q := by
  rcases h.eq_or_lt with z|a
  · rw [← z,zero_mul,sub_zero,zero_add]; exact hq
  have g := log_lt_sub_one_of_pos (div_pos hq a)
    (show q/v ≠ 1 from fun eq => ne ((div_eq_one_iff_eq a.ne').mp eq).symm)
  rw [show q/v = (v/q)⁻¹ from by simp,log_inv] at g
  have f := mul_lt_mul_of_pos_left g a
  rw [inv_div,mul_sub v (q/v),mul_div_cancel₀ _ a.ne',mul_one] at f
  linarith

/-- At a positive output law, relative entropy is strictly positive
except at equality. -/
theorem strict_kl {v q : Y → ℝ} (hv : Prob v) (hu : Prob q) (hq : ∀ y, 0 < q y)
    (ne : v ≠ q) : 0 < rowD q v := by
  obtain ⟨y,hy⟩ : ∃ y, v y ≠ q y := Function.ne_iff.mp ne
  have z : 0 < ∑ j, (v j * log (v j / q j) - v j + q j) :=
    sum_pos' (fun j _ => nonneg_term _ _ (hv.1 j) (hq j))
      ⟨y,mem_univ _,strict_term _ _ (hv.1 y) (hq y) hy⟩
  rw [sum_add_distrib,sum_sub_distrib,hv.2,hu.2,sub_add_cancel] at z
  exact z

/-- Equal row divergences give the capacity and the complete optimizer
condition when some prior attains the reference output q. -/
theorem balanced_capacity {W : X → Y → ℝ} {q : Y → ℝ} {C : ℝ}
    (hw : ∀ x, Prob (W x)) (hu : Prob q) (hq : ∀ y, 0 < q y)
    (hd : ∀ x, rowD q (W x) = C) (hit : ∃ p, Prob p ∧ out p W = q) :
    capacity W = C ∧ ∀ p, Prob p → (information p W = C ↔ out p W = q) := by
  have u : ∀ p, Prob p → information p W + rowD q (out p W) = C := by
    intro p hp
    rw [center hp hw q hq]
    simp only [hd,← sum_mul,hp.2,one_mul]
  have lower : ∀ p, Prob p → out p W = q → information p W = C := by
    intro p hp eq
    have l := u p hp
    have z : rowD q q = 0 := by
      unfold rowD
      exact sum_eq_zero fun j _ => by rw [div_self (hq j).ne',log_one,mul_zero]
    rwa [eq,z,add_zero] at l
  have upper : ∀ p, Prob p → out p W ≠ q → information p W < C := by
    intro p hp ne
    linarith only [u p hp,strict_kl (out_prob hp hw) hu hq ne]
  obtain ⟨p,hp,e⟩ := hit
  let f := fun t : {p : X → ℝ // Prob p} => information t.val W
  let z : {p : X → ℝ // Prob p} := ⟨p,hp⟩
  have univ : ∀ t, f t ≤ C := by
    intro t
    by_cases good : out t.val W = q
    · exact (lower _ t.property good).le
    exact (upper _ t.property good).le
  constructor
  · have : Nonempty {p : X → ℝ // Prob p} := ⟨z⟩
    exact le_antisymm (ciSup_le univ)
      ((lower p hp e).symm.le.trans (le_ciSup (show BddAbove (Set.range f) from
        ⟨_,Set.forall_mem_range.mpr univ⟩) z))
  intro t ht
  exact ⟨fun eq => Classical.byContradiction fun ne => (upper t ht ne).ne eq, lower t ht⟩

end Channel

/-- A target law for the likelihood ratio W(x,y)/q(y), without
prescribing how large the output alphabet must be. -/
structure Law (I : Type*) [Fintype I] where
  p : I → ℚ
  r : I → ℚ
  nonneg : ∀ i, 0 ≤ p i
  unit : ∑ i, p i = 1
  pos : ∀ i, 0 < r i
  fit : ∑ i, p i / r i ≤ 1

namespace Law
variable [Fintype I] [Fintype A]

def mean (L : Law I) := ∑ i, (L.p i:ℝ) * log (L.r i : ℝ)

/-- Rational frequencies can all be represented on one finite
uniform space. This uses a product of denominators, not an optimal size. -/
theorem counts (L : A → Law I) :
    ∃ (n : ℕ) (c : A → I → ℕ), 0 < n ∧
      (∀ a i, (c a i : ℚ)*(L a).r i = (n:ℚ)*(L a).p i) ∧
      ∀ a, ∑ i, c a i ≤ n := by
  let x := fun z : A × I => (L z.1).p z.2 / (L z.1).r z.2
  let n := ∏ z, (x z).den
  have hn : n ≠ 0 := prod_ne_zero_iff.mpr fun z _ => (x z).den_pos.ne'
  have mult : ∀ z, ∃ d : ℕ, (d:ℚ) = n*x z := by
    intro z
    have low : 0 ≤ x z := div_nonneg ((L z.1).nonneg z.2) ((L z.1).pos z.2).le
    obtain ⟨k,hk⟩ := dvd_prod_of_mem (fun z => (x z).den) (mem_univ z)
    have e : (n:ℚ)*x z = ((x z).num:ℚ)*k := by
      unfold n
      rw [hk,Nat.cast_mul,mul_comm _ (k:ℚ),mul_assoc,Rat.den_mul_eq_num,mul_comm]
    have h : 0 ≤ (x z).num * (k:ℤ) := by
      exact_mod_cast (show (0:ℚ) ≤ ((x z).num:ℚ)*k by rw [← e]; positivity)
    refine ⟨((x z).num * (k:ℤ)).toNat,?_⟩
    rw [e]
    exact_mod_cast (Int.toNat_of_nonneg h)
  choose c hc using mult
  refine ⟨n,fun a i => c (a,i),Nat.pos_of_ne_zero hn,?_,?_⟩
  · intro a i
    rw [hc]
    change ((n:ℚ)*((L a).p i/(L a).r i)) * (L a).r i = _
    rw [mul_assoc,div_mul_cancel₀ _ ((L a).pos i).ne']
  intro a
  have lim := mul_le_mul_of_nonneg_left (L a).fit (Nat.cast_nonneg (α:=ℚ) n)
  rw [mul_one,mul_sum] at lim
  have z : ((∑ i, c (a,i) : ℕ):ℚ) ≤ n := by
    rw [Nat.cast_sum]
    simp only [hc]
    exact lim
  exact_mod_cast z

private lemma histogram {n : ℕ} (r : I → ℚ) (hr : ∀ i, 0 < r i)
    (c : I → ℕ) (fit : ∑ i, c i ≤ n) :
    ∃ f : Fin n → ℚ, (∀ j, 0 ≤ f j) ∧ ∀ g : ℚ → ℝ, g 0 = 0 →
      ∑ j, g (f j) = ∑ i, (c i : ℝ)*g (r i) := by
  classical
  let gap := n - ∑ i, c i
  let S := (Σ i, Fin (c i)) ⊕ Fin gap
  let h : S → ℚ := Sum.elim (fun z => r z.1) (fun _ => 0)
  have size : Fintype.card (Fin n) = Fintype.card S := by
    simp [S,gap,Fintype.card_sigma,Nat.add_sub_of_le fit]
  let e : Fin n ≃ S := Fintype.equivOfCardEq size
  refine ⟨h ∘ e, ?_, ?_⟩
  · intro j
    simp only [Function.comp_apply]
    cases e j with
    | inl z => exact (hr z.1).le
    | inr _ => exact le_rfl
  intro g g0
  calc
    _ = ∑ z : S, g (h z) := Fintype.sum_equiv e _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.sum_sum_type,Fintype.sum_sigma]
      simp [h,g0]

end Law

namespace Law
variable [Fintype I] [Fintype A]

/-- Equality of expectations against every real test, including
indicators of single likelihood ratios. -/
def Carries {n : ℕ} (L : Law I) (W : Fin n → ℚ) : Prop :=
  (∀ j, 0 ≤ W j) ∧ ∀ g : ℝ → ℝ,
      ∑ j, (W j : ℝ) * g ((n:ℝ)*W j) = ∑ i, (L.p i:ℝ) * g (L.r i : ℝ)

/-- Construct the entire list on one alphabet. The extra slots have
zero probability. -/
theorem one_alphabet (L : A → Law I) :
    ∃ (n : ℕ) (W : A → Fin n → ℚ), 0 < n ∧ ∀ a, (L a).Carries (W a) := by
  obtain ⟨n,c,nn,hc,fit⟩ := counts L
  have hn : (0:ℚ)<n := by exact_mod_cast nn
  have pos : (0:ℝ)<n := by exact_mod_cast nn
  choose f hf using fun a => histogram (L a).r (L a).pos (c a) (fit a)
  refine ⟨n,fun a j => f a j/n,nn,?_⟩
  intro a
  refine ⟨fun j => div_nonneg ((hf a).1 j) hn.le,?_⟩
  intro g
  let G := fun v : ℚ => ((v:ℝ)/n)*g (v:ℝ)
  have e := (hf a).2 G (by simp [G])
  calc
    _ = ∑ j, G (f a j) := by
      refine sum_congr rfl fun j _ => ?_
      dsimp [G]
      push_cast
      rw [mul_div_cancel₀ _ pos.ne']
    _ = _ := by
      rw [e]
      refine sum_congr rfl fun i _ => ?_
      have z : (c a i:ℝ)*((L a).r i:ℝ) = (n:ℝ)*((L a).p i:ℝ) := by
        exact_mod_cast hc a i
      unfold G
      rw [← mul_assoc,← mul_div_assoc,z,mul_div_cancel_left₀ _ pos.ne']

variable {n : ℕ}

theorem Carries.prob {L : Law I} {w : Fin n → ℚ} (h : L.Carries w) :
    Prob (fun j => (w j:ℝ)) := by
  constructor
  · intro j
    change 0 ≤ (w j:ℝ)
    exact_mod_cast h.1 j
  have e := h.2 (fun _ => 1)
  simp only [mul_one] at e
  exact e.trans (by exact_mod_cast L.unit)

variable [NeZero n]

def uniform (n : ℕ) (_j : Fin n) : ℝ := 1/n
def channel (w : A → Fin n → ℚ) (z : A × Fin n) (y : Fin n) : ℝ :=
  (w z.1 (y+z.2) : ℝ)

def prior (n : ℕ) (p : A → ℝ) (z : A × Fin n) := p z.1 / n

lemma prior_prob {p : A → ℝ} (hp : Prob p) : Prob (prior n p) := by
  have pos : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  refine ⟨fun x => div_nonneg (hp.1 _) pos.le,?_⟩
  rw [Fintype.sum_prod_type]
  simp [prior,mul_div_cancel₀ _ pos.ne',hp.2]

omit [Fintype A] in
private lemma shift {W : A → Fin n → ℚ} {L : A → Law I}
    (law : ∀ a, (L a).Carries (W a)) (z : A × Fin n) :
    (L z.1).Carries (fun j => W z.1 (j+z.2)) := by
  refine ⟨fun j => (law z.1).1 _,?_⟩
  intro g
  exact (Fintype.sum_equiv (Equiv.addRight z.2) _
    (fun j => (W z.1 j:ℝ) * g ((n:ℝ)*W z.1 j)) (fun _ => rfl)).trans ((law z.1).2 g)

/-- Averaging cyclic shifts gives the uniform reference output for
every mixture of the different row types. -/
theorem uniform_output {W : A → Fin n → ℚ} {L : A → Law I}
    (law : ∀ a, (L a).Carries (W a)) {p : A → ℝ} (hp : Prob p) :
    out (prior n p) (channel W) = uniform n := by
  funext y
  unfold out uniform
  rw [Fintype.sum_prod_type]
  have s : ∀ a, ∑ z : Fin n, prior n p (a,z) * channel W (a,z) y = p a/n := by
    intro a
    simp only [channel,prior]
    rw [← mul_sum]
    have eq : ∑ z : Fin n, (W a (y+z):ℝ) = 1 :=
      (Fintype.sum_equiv (Equiv.addLeft y) _ (fun j => (W a j:ℝ)) (fun _ => rfl)).trans
        (law a).prob.2
    rw [eq,mul_one]
  simp_rw [s]
  simp only [div_eq_mul_inv,← sum_mul,hp.2]

end Law
namespace Law
variable [Fintype I] [Fintype A] {n : ℕ} [NeZero n]

def mixed {n : ℕ} (p : A × Fin n → ℝ) (a : A) := ∑ t, p (a,t)

omit [Fintype A] in
lemma mixed_prior (p : A → ℝ) : mixed (prior n p) = p := by
  have pos : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  funext a
  simp [mixed,prior,mul_div_cancel₀ _ pos.ne']

omit [NeZero n] in
lemma mixed_prob {p : A × Fin n → ℝ} (hp : Prob p) : Prob (mixed p) := by
  constructor
  · intro a
    exact sum_nonneg fun t _ => hp.1 _
  unfold mixed
  rw [← Fintype.sum_prod_type,hp.2]

omit [Fintype A] in
private lemma row_entropy {W : A → Fin n → ℚ} {L : A → Law I}
    (law : ∀ a, (L a).Carries (W a)) (z : A × Fin n) :
    rowD (uniform n) (channel W z) = (L z.1).mean := by
  have eq := (shift law z).2 Real.log
  simpa only [rowD, uniform,channel,mean,div_one,div_div_eq_mul_div,
    mul_comm (n:ℝ),one_div, div_inv_eq_mul] using eq

/-- All input laws give the same unconditional ratio statistics
against the fixed reference, with mixture weights given by their
row-type probabilities. At an optimizer this is the actual output. -/
theorem mixture {W : A → Fin n → ℚ} {L : A → Law I}
    (law : ∀ a, (L a).Carries (W a)) (p : A × Fin n → ℝ) (g : ℝ → ℝ) :
    (∑ z, p z * ∑ y, channel W z y * g (n * channel W z y)) =
    ∑ a, mixed p a * ∑ i, ((L a).p i : ℝ) * g ((L a).r i : ℝ) := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  unfold mixed
  rw [sum_mul]
  exact sum_congr rfl fun t _ => congrArg (fun x => p (a,t) * x) ((shift law (a,t)).2 g)

theorem all_laws [Nonempty A] {W : A → Fin n → ℚ} {L : A → Law I}
    (law : ∀ a, (L a).Carries (W a)) {C : ℝ} (hc : ∀ a, (L a).mean = C) :
    capacity (channel W) = C ∧
    (∀ p, Prob p → (information p (channel W) = C ↔ out p (channel W) = uniform n)) ∧
    (∀ u, Prob u → Prob (prior n u) ∧ information (prior n u) (channel W) = C ∧
      mixed (prior n u) = u) := by
  classical
  have pos : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hq : Prob (uniform n) := by
    refine ⟨fun _ => by unfold uniform; positivity,?_⟩
    simp [uniform,pos.ne']
  obtain ⟨a⟩ := ‹Nonempty A›
  let p := fun i : A => if i = a then (1:ℝ) else 0
  have hp : Prob p := by
    refine ⟨fun i => ?_,by simp [p]⟩
    unfold p
    split <;> norm_num
  have f : ∀ z, Prob (channel W z) := fun z => (shift law z).prob
  have g : ∀ z, rowD (uniform n) (channel W z) = C :=
    fun z => (row_entropy law z).trans (hc _)
  have main := balanced_capacity f hq (fun _ => div_pos one_pos pos) g
    ⟨prior n p,prior_prob hp,uniform_output law hp⟩
  refine ⟨main.1,main.2,fun u hu => ⟨prior_prob hu,?_,mixed_prior u⟩⟩
  exact (main.2 _ (prior_prob hu)).mpr (uniform_output law hu)

/-- Every finite list of rational likelihood laws with a common mean
of log likelihood and reciprocal moment at most one is simultaneously
realized. The prior can realize every row-type mixture. -/
theorem realization [Nonempty A] (L : A → Law I) {C : ℝ} (hc : ∀ a, (L a).mean = C) :
    ∃ (n : ℕ) (_hn : NeZero n) (W : A → Fin n → ℚ),
     (∀ a, (L a).Carries (W a)) ∧ capacity (channel W) = C ∧
     (∀ p, Prob p → (information p (channel W) = C ↔ out p (channel W) = uniform n)) ∧
     (∀ u, Prob u → Prob (prior n u) ∧ information (prior n u) (channel W) = C ∧
       mixed (prior n u) = u) := by
  obtain ⟨d,W,hn,law⟩ := one_alphabet L
  let _ : NeZero d := ⟨hn.ne'⟩
  exact ⟨d,inferInstance,W,law,all_laws law hc⟩

end Law
end
end Extensions.Laws
