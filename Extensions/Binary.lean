import Extensions.Laws
import Extensions.OptimalZ

/-! From a stochastic matrix and all probability laws on the input alphabet
to the capacity and information variance of reciprocal Z-channels. -/
namespace Extensions.Binary
open Laws Entropy Finset
noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Joint information variance in bits squared. Cells of zero probability
contribute zero, including any symbol with zero output probability. -/
def varianceBits (p : X → ℝ) (W : X → Y → ℝ) : ℝ :=
  ∑ x, ∑ y, p x * W x y *
    (Real.log (W x y / out p W y) / Real.log 2 - information p W / Real.log 2)^2

def input (w : ℝ) (x : Bool) : ℝ := if x then w else 1-w

def channel (a : ℝ) (x : Bool) : Bool → ℝ := input (if x then a else 0)

theorem input_prob {w : ℝ} (hw : w ∈ Set.Icc (0:ℝ) 1) : Prob (input w) := by
  constructor
  · intro i
    cases i
    · exact sub_nonneg.mpr hw.2
    exact hw.1
  simp [input]

theorem channel_prob {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (x : Bool) :
    Prob (channel a x) := by
  unfold channel
  apply input_prob
  split
  · exact ha
  exact ⟨le_rfl,zero_le_one⟩

theorem input_unique (p : Bool → ℝ) (hp : Prob p) :
    p true ∈ Set.Icc (0:ℝ) 1 ∧ p = input (p true) := by
  have e := hp.2
  rw [Fintype.sum_bool] at e
  refine ⟨⟨hp.1 _,by linarith [hp.1 false]⟩,?_⟩
  funext x
  cases x
  · change p false = 1-p true
    linarith
  rfl

/-- The matrix law computes exactly the three occupied cells. -/
theorem cells (a w : ℝ) (ha : 0 < a) (lt : a < 1) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    information (input w) (channel a) / Real.log 2 = zMean a w ∧
    varianceBits (input w) (channel a) = zVariance a w := by
  have h0 : 0 < 1-a*w := by nlinarith [hw.1,hw.2]
  have h1 : 0 < 1-a := sub_pos.mpr lt
  have e0 : out (input w) (channel a) false = 1-a*w := by
    simp [out,channel,input]
    ring
  have e1 : out (input w) (channel a) true = w*a := by
    simp [out,channel,input]
  have e : a / (w*a) = w⁻¹ := by
    by_cases hz : w = 0
    · simp [hz]
    field_simp
  have eq : information (input w) (channel a) / Real.log 2 = zMean a w := by
    unfold information rowD
    simp only [Fintype.sum_bool,e0,e1]
    simp [channel,input,e,Real.log_div h1.ne' h0.ne',Real.log_inv,one_div,zMean,info]
    ring
  refine ⟨eq,?_⟩
  unfold varianceBits
  rw [eq]
  simp only [Fintype.sum_bool,e0,e1]
  simp [channel,input,e,Real.log_div h1.ne' h0.ne',Real.log_inv,one_div,zVariance,info]
  ring

/-- Supremum over all priors on the stochastic matrix. The optimizer is
unique even when zero input masses are admitted. -/
theorem optimized (k : ℕ) (hk : 2 ≤ k) :
    let a := 1/((k:ℝ)+1)
    let W := channel a
    let opt := input (zWeight k)
    (∀ x, Prob (W x)) ∧ Prob opt ∧
      capacity W / Real.log 2 = zCapacity a ∧
      varianceBits opt W = zVariance a (zWeight k) ∧
      (∀ p, Prob p → (information p W = capacity W ↔ p = opt)) := by
  intro a W opt
  have pos : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have ha : 0 < a := by unfold a; positivity
  have lt : a < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have two : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hv := (z_maximizer k hk).1
  have hp : Prob opt := input_prob hv
  obtain ⟨eq,var⟩ := cells a _ ha lt hv
  have strict : ∀ p, Prob p → p ≠ opt → information p W < information opt W := by
    intro p h ne
    obtain ⟨hw,re⟩ := input_unique _ h
    have d : p true ≠ zWeight k := fun he => ne (re.trans (congrArg input he))
    have less := (z_maximizer k hk).2 (p true) hw d
    have left := (cells a _ ha lt hw).1
    rw [← re] at left
    apply (div_lt_div_iff_of_pos_right two).mp
    exact left.trans_lt (less.trans_eq eq.symm)
  have cap : capacity W = information opt W := by
    let g := fun p : {p : Bool → ℝ // Prob p} => information p.val W
    let u : {p : Bool → ℝ // Prob p} := ⟨opt,hp⟩
    let _ : Nonempty {p : Bool → ℝ // Prob p} := ⟨u⟩
    have upper : ∀ p, g p ≤ g u := by
      intro p
      by_cases h : p.val = opt
      · change information p.val W ≤ information opt W
        rw [h]
      exact (strict p.val p.property h).le
    exact le_antisymm (ciSup_le upper)
      (le_ciSup (show BddAbove (Set.range g) from ⟨_,Set.forall_mem_range.mpr upper⟩) u)
  rw [cap]
  refine ⟨channel_prob ⟨ha.le,lt.le⟩,hp,eq.trans (z_capacity_eq k hk).symm,var,?_⟩
  intro p h
  exact ⟨fun e => Classical.byContradiction fun ne => (strict p h ne).ne e,
    fun e => congrArg (fun r => information r W) e⟩

/-- Independence for the matrix capacity and the actual joint information
variance in bits, from the prime-family input used by the source build. -/
theorem capacity_variance {K : Type*} [Field K] [CharZero K] [Algebra K ℂ]
    (h : AlgebraicIndependent K primeLogs) (k : ℕ) (hk : 2 ≤ k) :
    let W := channel (1/((k:ℝ)+1))
    AlgebraicIndependent K (fun i : Bool => if i then (varianceBits (input (zWeight k)) W : ℂ)
      else ((capacity W / Real.log 2 : ℝ) : ℂ)) := by
  dsimp only
  have data := (optimized k hk).2.2
  rw [data.1,data.2.1]
  exact optimal_z h k hk

end
end Extensions.Binary
