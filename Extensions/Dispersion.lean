import Extensions.Certificate
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Finite likelihood inequalities. All logarithms are natural. The
asymptotic extremal formulas and the noncommuting case are separate. -/
namespace Extensions.Dispersion
open Finset Real
noncomputable section

/-- The nonnegative integrand for relative entropy, including the zero cell. -/
def phi (t : ℝ) := t * log t - t + 1

theorem phi_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ phi t := by
  rcases ht.eq_or_lt with h|h
  · subst t
    simp [phi]
  have e := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at e
  have b := mul_le_mul_of_nonneg_left e h.le
  rw [mul_sub, mul_inv_cancel₀ h.ne'] at b
  unfold phi
  linarith

private lemma up_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => (t+1) * log t - 2 * (t-1)) (log x + x⁻¹ - 1) x := by
  have d := (((hasDerivAt_id' x).add_const 1).mul (hasDerivAt_log hx.ne')).sub
    (((hasDerivAt_id' x).sub_const 1).const_mul 2)
  convert! d using 1
  rw [add_mul,mul_inv_cancel₀ hx.ne']
  ring

private lemma down_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => 2 * phi t - t * (log t)^2) (-(log x)^2) x := by
  have t := hasDerivAt_id' x
  have d := hasDerivAt_log hx.ne'
  have dh := (((((t.mul d).sub t).add_const 1).const_mul 2).sub (t.mul (d.pow 2)))
  unfold phi
  convert! dh using 1
  dsimp
  field_simp
  ring

/-- The factor 2 handles all ratios below one. Above one the only
additional term needed is the positive part of log likelihood. -/
theorem likelihood_square (t : ℝ) (ht : 0 ≤ t) :
    t * (log t)^2 ≤ (2 + max 0 (log t)) * phi t := by
  rcases ht.eq_or_lt with h|h
  · subst t
    norm_num [phi]
  rcases le_total 1 t with big|small
  · let f := fun t : ℝ => (t+1) * log t - 2 * (t-1)
    have diff : DifferentiableOn ℝ f (Set.Ioi 0) :=
      fun x hx => (up_deriv hx).differentiableAt.differentiableWithinAt
    have mono : MonotoneOn f (Set.Ioi 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioi _) diff.continuousOn (diff.mono interior_subset)
      intro x hx
      have hpos : 0 < x := interior_subset hx
      have u := log_le_sub_one_of_pos (inv_pos.mpr hpos)
      rw [log_inv] at u
      rw [show deriv f x = _ from (up_deriv hpos).deriv]
      linarith
    have lower := mono (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr h) big
    simp [f] at lower
    rw [max_eq_right (log_nonneg big)]
    unfold phi
    linarith
  let f := fun t : ℝ => 2 * phi t - t * (log t)^2
  have diff : DifferentiableOn ℝ f (Set.Ioi 0) :=
    fun x hx => (down_deriv hx).differentiableAt.differentiableWithinAt
  have anti : AntitoneOn f (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _) diff.continuousOn (diff.mono interior_subset)
    intro x hx
    have hpos : 0 < x := interior_subset hx
    rw [show deriv f x = _ from (down_deriv hpos).deriv]
    exact neg_nonpos.mpr (sq_nonneg _)
  have lower := anti (Set.mem_Ioi.mpr h) (Set.mem_Ioi.mpr zero_lt_one) small
  have l : log t ≤ 0 := by simpa using log_le_log h small
  rw [max_eq_left l,add_zero]
  have z : f 1 = 0 := by norm_num [f,phi]
  rw [z] at lower
  exact sub_nonneg.mp lower

/-- Linear majorant at the alphabet size. -/
theorem scalar_tangent (t d : ℝ) (ht : 0 ≤ t) (hd : 0 ≤ d) :
    t * (log t)^2 ≤
        (2 + log (1+d) - d/(1+d)) * phi t + (1/(1+d)) * (phi t * t) := by
  have dp : 0 < 1+d := by linarith
  have tp : 0 < 1+t := by linarith
  have maj : max 0 (log t) ≤ log (1+t) := by
    apply max_le (log_nonneg (by linarith))
    rcases ht.eq_or_lt with e|e
    · simp [← e]
    exact log_le_log e (by linarith)
  have upper := log_le_sub_one_of_pos (div_pos tp dp)
  rw [log_div tp.ne' dp.ne'] at upper
  refine (likelihood_square t ht).trans ?_
  calc
    _ ≤ (2 + log (1+d) + ((1+t)/(1+d) - 1)) * phi t :=
      mul_le_mul_of_nonneg_right (by linarith) (phi_nonneg t ht)
    _ = _ := by field_simp; ring

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- At a capacity-achieving input each active row has the same divergence.
Here we assume those row equalities explicitly and only index active letters. -/
structure Balanced (p : X → ℝ) (W : X → Y → ℝ) (q : Y → ℝ) (C : ℝ) : Prop where
  pn : ∀ i, 0 ≤ p i
  ps : ∑ i, p i = 1
  wn : ∀ i j, 0 ≤ W i j
  ws : ∀ i, ∑ j, W i j = 1
  qp : ∀ j, 0 < q j
  qs : ∑ j, q j = 1
  output : ∀ j, (∑ i, p i * W i j) = q j
  row : ∀ i, (∑ j, W i j * log (W i j / q j)) = C

variable {p : X → ℝ} {W : X → Y → ℝ} {q : Y → ℝ} {C : ℝ}

def charge (q : Y → ℝ) (W : X → Y → ℝ) (i : X) (j : Y) :=
  q j * phi (W i j / q j)

private lemma row_sum (h : Balanced p W q C) (i : X) :
    (∑ j, charge q W i j) = C := by
  calc
    _ = ∑ j, (W i j * log (W i j / q j) - W i j + q j) := by
      refine sum_congr rfl fun j _ => ?_
      unfold charge phi
      have g := h.qp j
      field_simp
    _ = C := by rw [sum_add_distrib, sum_sub_distrib,h.row,h.ws,h.qs]; ring

private lemma cell_nonneg (h : Balanced p W q C) (i : X) (j : Y) :
    0 ≤ charge q W i j :=
  mul_nonneg (h.qp j).le (phi_nonneg _ (div_nonneg (h.wn i j) (h.qp j).le))

/-- The likelihood ratio has small first moment when tilted by its KL
cost. The factor only counts possible output letters. -/
theorem tilted_moment (h : Balanced p W q C) :
    (∑ i, ∑ j, (p i * charge q W i j) * (W i j / q j)) ≤ Fintype.card Y * C := by
  rw [sum_comm]
  calc
    _ ≤ ∑ j : Y, C := by
      refine sum_le_sum fun j _ => ?_
      have he : (∑ i, p i * (W i j / q j)) = 1 := by
        simp_rw [div_eq_mul_inv, ← mul_assoc]
        rw [← sum_mul, h.output j,mul_inv_cancel₀ (h.qp j).ne']
      calc
        _ ≤ ∑ i, C * (p i * (W i j / q j)) := by
          refine sum_le_sum fun i _ => ?_
          have bound : charge q W i j ≤ C :=
            (single_le_sum (fun k _ => cell_nonneg h i k) (mem_univ j)).trans_eq (row_sum h i)
          rw [mul_comm (p i),mul_assoc]
          exact mul_le_mul_of_nonneg_right bound
            (mul_nonneg (h.pn i) (div_nonneg (h.wn i j) (h.qp j).le))
        _ = C := by rw [← mul_sum,he,mul_one]
    _ = _ := by simp

/-- A finite dimension bound on the variance in nats. The subtraction
of C² uses the common mean contained in the row hypotheses. -/
private lemma bound_from_moment (h : Balanced p W q C) (d : ℝ) (dn : 0 ≤ d)
    (test : (∑ i, ∑ j, (p i * charge q W i j) * (W i j / q j)) ≤ d * C) :
    (∑ i, ∑ j, p i * W i j * (log (W i j / q j))^2) - C^2 ≤
      C * (2 + log (1 + d) - C) := by
  let a := 2 + log (1+d) - d/(1+d)
  let b := 1/(1+d)
  have bn : 0 ≤ b := by unfold b; positivity
  have total : (∑ i, ∑ j, p i * charge q W i j) = C := by
    calc
      _ = ∑ i, p i * C := by
        exact sum_congr rfl fun i _ => by rw [← mul_sum, row_sum h]
      _ = _ := by rw [← sum_mul,h.ps,one_mul]
  have sq : (∑ i, ∑ j, p i * W i j * (log (W i j / q j))^2) ≤ a*C + b*(d*C) := by
    calc
      _ ≤ ∑ i, ∑ j, (a * (p i * charge q W i j) +
              b * (p i * charge q W i j * (W i j / q j))) := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        have pos := h.qp j
        have u := scalar_tangent (W i j / q j) d (div_nonneg (h.wn i j) pos.le) dn
        have s := mul_le_mul_of_nonneg_left u (mul_nonneg (h.pn i) pos.le)
        change p i * q j * (_ * _ ^ 2) ≤ p i * q j * (a * _ + b * _) at s
        unfold charge
        have id : p i * q j * (W i j / q j * (log (W i j / q j))^2) =
            p i * W i j * (log (W i j / q j))^2 := by
          rw [mul_assoc (p i),← mul_assoc (q j),mul_div_cancel₀ _ pos.ne',← mul_assoc]
        rw [id] at s
        exact s.trans_eq (by ring)
      _ ≤ _ := by
        simp only [sum_add_distrib, ← mul_sum]
        simp only [← mul_sum] at total
        rw [total]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left test bn)
  have eq : a*C + b*(d*C) - C^2 = C * (2 + log (1+d) - C) := by
    unfold a b
    ring
  exact (sub_le_sub sq le_rfl).trans_eq eq

theorem channel_bound (h : Balanced p W q C) :
    (∑ i, ∑ j, p i * W i j * (log (W i j / q j))^2) - C^2 ≤
      C * (2 + log (1 + Fintype.card Y) - C) :=
  bound_from_moment h _ (Nat.cast_nonneg _) (tilted_moment h)

/-- The input alphabet gives a second bound, including priors with zero cells. -/
theorem input_moment (h : Balanced p W q C) :
    (∑ i, ∑ j, (p i * charge q W i j) * (W i j / q j)) ≤ Fintype.card X * C := by
  calc
    _ ≤ ∑ _ : X, C := by
      apply sum_le_sum
      intro i _
      rw [← row_sum h i]
      apply sum_le_sum
      intro j _
      have b : p i * W i j ≤ q j := by
        rw [← h.output]
        exact single_le_sum (f := fun x => p x * W x j)
          (fun x _ => mul_nonneg (h.pn x) (h.wn x j)) (mem_univ i)
      rw [mul_comm (p i),mul_assoc]
      exact mul_le_of_le_one_right (cell_nonneg h i j)
        (by rw [← mul_div_assoc]; exact (div_le_one (h.qp j)).mpr b)
    _ = _ := by simp

/-- Finite variance bound in terms of the smaller alphabet. -/
theorem smaller_alphabet (h : Balanced p W q C) :
    (∑ i, ∑ j, p i * W i j * (log (W i j / q j))^2) - C^2 ≤
      C * (2 + log (1 + (min (Fintype.card X) (Fintype.card Y) : ℕ)) - C) := by
  apply bound_from_moment h _ (Nat.cast_nonneg _)
  rcases le_total (Fintype.card X) (Fintype.card Y) with a|a
  · rw [min_eq_left a]
    exact input_moment h
  rw [min_eq_right a]
  exact tilted_moment h

/-- Limiting gain for the symmetric signal in the classical construction. -/
def correction (x : ℝ) : ℝ := log x - (1-x) * log (1-x) / x

private lemma correction_deriv {x : ℝ} (hx : 0 < x) (h1 : x < 1) :
    HasDerivAt correction ((2*x + log (1-x))/x^2) x := by
  have hn := sub_pos.mpr h1
  have one := (hasDerivAt_id' x).const_sub 1
  have d := (hasDerivAt_log hx.ne').sub
    ((one.mul (one.log hn.ne')).div (hasDerivAt_id' x) hx.ne')
  unfold correction
  convert! d using 1
  dsimp
  field_simp
  ring

private lemma log_secant (x y : ℝ) (hx : 0 < x) (h : x ≤ y) (hy : y < 1) :
    x * log (1-y) ≤ y * log (1-x) := by
  have yp := hx.trans_le h
  have p := div_pos hx yp
  have u := sub_nonneg.mpr ((div_le_one yp).mpr h)
  have z := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1-y) ∈ Set.Ioi (0:ℝ) from sub_pos.mpr hy)
    (show (1:ℝ) ∈ Set.Ioi (0:ℝ) from Set.mem_Ioi.mpr zero_lt_one) p.le u (by ring)
  simp only [smul_eq_mul,log_one,mul_zero,add_zero] at z
  rw [show x / y * (1-y) + (1-x/y) * 1 = 1-x by field_simp; ring] at z
  rwa [div_mul_eq_mul_div, div_le_iff₀ yp, mul_comm (log _)] at z

/-- An interior root of the displayed equation controls every signal
fraction in (0,1). The endpoint case x = 1 is handled by the limit. -/
theorem optimal_signal (r : ℝ) (hr : 0 < r) (h1 : r < 1)
    (critical : 2*r + log (1-r) = 0)
    (x : ℝ) (hx : 0 < x) (hu : x < 1) :
    correction x ≤ correction r := by
  have der : DifferentiableOn ℝ correction (Set.Ioo 0 1) :=
    fun z hz => (correction_deriv hz.1 hz.2).differentiableAt.differentiableWithinAt
  rcases le_total x r with h|h
  · have sub : Set.Icc x r ⊆ Set.Ioo (0:ℝ) 1 :=
      fun z hz => ⟨hx.trans_le hz.1,hz.2.trans_lt h1⟩
    have mono : MonotoneOn correction (Set.Icc x r) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (der.mono sub).continuousOn
        (der.mono (interior_subset.trans sub))
      intro z hz
      have hz0 := (sub (interior_subset hz)).1
      have hz1 := (sub (interior_subset hz)).2
      rw [(correction_deriv hz0 hz1).deriv]
      apply div_nonneg _ (sq_nonneg _)
      have e := log_secant z r hz0 (interior_subset hz).2 h1
      apply nonneg_of_mul_nonneg_right _ hr
      linarith only [e,congrArg (fun t => z*t) critical]
    exact mono ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h
  have sub : Set.Icc r x ⊆ Set.Ioo (0:ℝ) 1 :=
    fun z hz => ⟨hr.trans_le hz.1,hz.2.trans_lt hu⟩
  have anti : AntitoneOn correction (Set.Icc r x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (der.mono sub).continuousOn
      (der.mono (interior_subset.trans sub))
    intro z hz
    have hz0 := (sub (interior_subset hz)).1
    have hz1 := (sub (interior_subset hz)).2
    rw [(correction_deriv hz0 hz1).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have e := log_secant r z hr (interior_subset hz).1 hz1
    apply (mul_le_mul_iff_right₀ hr).mp
    linarith only [e,congrArg (fun t => z*t) critical]
  exact anti ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h

/-- The nonzero critical point exists away from the endpoints and
dominates the limiting correction of every admissible symmetric signal. -/
theorem critical_exists :
    ∃ r : ℝ, 3/4 ≤ r ∧ r ≤ 4/5 ∧ 2*r + log (1-r) = 0 ∧
       ∀ x : ℝ, 0 < x → x < 1 → correction x ≤ correction r := by
  let f := fun x : ℝ => 2*x + log (1-x)
  have hc : ContinuousOn f (Set.Icc (3/4) (4/5)) := by
    refine (continuousOn_const.mul (continuousOn_id' _)).add
      ((continuousOn_const.sub (continuousOn_id' _)).log ?_)
    intro x hx
    exact (sub_pos.mpr (hx.2.trans_lt (by norm_num))).ne'
  have lo : 0 ≤ f (3/4) := by
    unfold f
    rw [show (1-3/4:ℝ) = (2^2)⁻¹ by norm_num,log_inv,log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hi : f (4/5) ≤ 0 := by
    unfold f
    rw [show (1-4/5:ℝ) = 5⁻¹ by norm_num,log_inv]
    linarith [Real.log_five_gt_d9]
  obtain ⟨r,⟨hr,hr'⟩,eq⟩ := intermediate_value_Icc' (by norm_num : (3/4:ℝ) ≤ 4/5) hc
    (show (0:ℝ) ∈ Set.Icc (f (4/5)) (f (3/4)) from ⟨hi,lo⟩)
  exact ⟨r,hr,hr',eq,optimal_signal r (by linarith) (by linarith) eq⟩

/-- Entropy penalty used to optimize a high-information contribution.
The convention log 0 = 0 is harmless at zero mass. -/
theorem bucket_bound (C m u : ℝ) (hc : 0 < C) (hm : 0 ≤ m) :
    m * (1 + u + log (C/m)) ≤ exp u * C := by
  rcases hm.eq_or_lt with h|h
  · rw [← h,zero_mul]
    positivity
  have d := Real.log_le_sub_one_of_pos (show 0 < exp u * (C/m) by positivity)
  rw [log_mul (exp_pos u).ne' (div_pos hc h).ne',log_exp] at d
  rw [mul_comm, ← le_div_iff₀ h, mul_div_assoc]
  linarith

/-- Fable's finite correction inequality, also at both endpoints. -/
theorem clipped_log (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    t*(log t)^2 ≤ (1-t)^2 := by
  rcases ht.eq_or_lt with h|h
  · simp [← h]
  let f := fun s : ℝ => 1-s^2+2*(s*log s)
  have diff (x : ℝ) (hx : 0 < x) : HasDerivAt f (2*(1-x+log x)) x := by
    have d := (((hasDerivAt_id' x).pow 2).const_sub 1).add
      (((hasDerivAt_id' x).mul (hasDerivAt_log hx.ne')).const_mul 2)
    unfold f
    convert! d using 1
    dsimp
    field_simp
    ring
  have der : DifferentiableOn ℝ f (Set.Ioi 0) :=
    fun z hz => (diff z hz).differentiableAt.differentiableWithinAt
  have anti : AntitoneOn f (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _) der.continuousOn (der.mono interior_subset)
    intro x hx
    have pos : 0 < x := interior_subset hx
    rw [(diff _ pos).deriv]
    linarith [log_le_sub_one_of_pos pos]
  have low := anti (Set.mem_Ioi.mpr (sqrt_pos.mpr h)) (Set.mem_Ioi.mpr zero_lt_one)
    (Real.sqrt_le_one.mpr hu)
  simp [f,sq_sqrt ht,log_sqrt ht] at low
  have b : √t * (-log t) ≤ 1-t := by linarith
  have a := pow_le_pow_left₀ (mul_nonneg (sqrt_nonneg t) (neg_nonneg.mpr (log_nonpos ht hu))) b 2
  rwa [mul_pow,sq_sqrt ht,neg_sq] at a

end
end Extensions.Dispersion
