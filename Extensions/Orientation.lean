import Extensions.Duo
import Extensions.RootFlow
import Extensions.TwoHelpers

namespace Extensions.Duo
open Finset Choice
noncomputable section

namespace Stock
variable {E V : Type*} [DecidableEq E] [DecidableEq V]
variable (I : Stock E V)

/-- Candidate allocations for one prescribed helper type. -/
def typeCandidates (t : Kind) :=
  I.candidateFamily.filter fun a => a.2.1 = (⟨t,0⟩ : Slot)

omit [DecidableEq E] in
theorem type_candidate_owner {t : Kind} {a : Place E V}
    (ha : a ∈ I.typeCandidates t) : a.1 ∈ I.S := by
  have hc := (mem_filter.mp ha).1
  exact (mem_product.mp (mem_filter.mp hc).1).1

omit [DecidableEq E] in
theorem type_candidate_active {t : Kind} {a : Place E V}
    (ha : a ∈ I.typeCandidates t) : (I.typeGraph t).active a := by
  obtain ⟨hc,slot⟩ := mem_filter.mp ha
  obtain ⟨_,_,_,_,left,right⟩ := mem_filter.mp hc
  change a.2.1=(⟨t,0⟩ : Slot) ∧
    a.2.2.1 ∈ I.terminals t ∧ a.2.2.2 ∈ I.terminals t
  exact ⟨slot,by simpa only [slot] using left,by simpa only [slot] using right⟩

private lemma filtered_component_count (F : Finset E) (t : Kind) :
    (I.typeGraph t).count (options Prod.fst (I.typeCandidates t) F) =
      I.componentNumber F t := by
  classical
  let X := options Prod.fst (I.typeCandidates t) F
  let Y := I.subinventoryPairs F
  have sub : X ⊆ Y := by
    intro a ha
    obtain ⟨hc,he⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨(mem_filter.mp hc).1,he⟩
  apply le_antisymm
  · apply (I.typeGraph t).colors_le (f:=(I.typeGraph t).block X)
    intro a ha act
    obtain ⟨hc,he⟩ := mem_filter.mp ha
    have ax : a ∈ X := mem_filter.mpr ⟨mem_filter.mpr ⟨hc,act.1⟩,he⟩
    exact (I.typeGraph t).constant_block X a ax act
  exact (I.typeGraph t).count_anti sub

/-- An explicit finite orientation formulation with common pair allocations.
Each resource has unit total capacity across all four types and all its pairs. -/
structure RootAllocation (mass : Kind → ℝ) where
  weight : Place E V → ℝ
  orientation : ∀ t, RootedAllocation (I.typeGraph t) (I.typeCandidates t) weight (mass t)
  capacity : ∀ e ∈ I.S,
    (∑ t : Kind, ∑ a ∈ (I.typeCandidates t).filter (fun a => a.1=e), weight a) ≤ 1

/-- Actual orientation constraints imply all concrete component rows. -/
theorem RootAllocation.component_bound {mass : Kind → ℝ} (h : I.RootAllocation mass)
    (F : Finset E) :
    (∑ t : Kind, mass t*((I.componentNumber F t:ℝ)-1)) ≤ (I.S\F).card := by
  classical
  have each (t : Kind) :
      mass t*((I.componentNumber F t:ℝ)-1) ≤
        ∑ a ∈ I.typeCandidates t \ options Prod.fst (I.typeCandidates t) F, h.weight a := by
    have q := (h.orientation t).component_deficit
      (F:=options Prod.fst (I.typeCandidates t) F) (filter_subset _ _)
    rwa [I.filtered_component_count] at q
  have fiber (t : Kind) :
      (∑ a ∈ I.typeCandidates t \ options Prod.fst (I.typeCandidates t) F, h.weight a) =
        ∑ e ∈ I.S\F, ∑ a ∈ (I.typeCandidates t).filter (fun a => a.1=e), h.weight a := by
    rw [sum_fiberwise_eq_sum_filter]
    congr 1
    ext a
    simp only [mem_sdiff,mem_filter,options]
    constructor
    · rintro ⟨ha,miss⟩
      exact ⟨ha,I.type_candidate_owner ha,fun he => miss ⟨ha,he⟩⟩
    rintro ⟨ha,_,miss⟩
    exact ⟨ha,fun he => miss he.2⟩
  calc
    (∑ t : Kind, mass t*((I.componentNumber F t:ℝ)-1)) ≤
        ∑ t : Kind, ∑ a ∈ I.typeCandidates t \ options Prod.fst (I.typeCandidates t) F,
          h.weight a := sum_le_sum (fun t _ => each t)
    _ = ∑ t : Kind, ∑ e ∈ I.S\F,
          ∑ a ∈ (I.typeCandidates t).filter (fun a => a.1=e), h.weight a :=
      sum_congr rfl (fun t _ => fiber t)
    _ = ∑ e ∈ I.S\F, ∑ t : Kind,
          ∑ a ∈ (I.typeCandidates t).filter (fun a => a.1=e), h.weight a := sum_comm
    _ ≤ ∑ _e ∈ I.S\F, (1:ℝ) :=
      sum_le_sum (fun e he => h.capacity e (mem_sdiff.mp he).1)
    _ = (I.S\F).card := by simp

/-- The four real type masses determined by demand and appearance counts. -/
def profileMass (k p q v : ℝ) (t : Kind) : ℝ :=
  if t.1 then (if t.2 then q-v else p-q+v) else if t.2 then v else k-p-v

/-- Feasibility of the explicit root-orientation system, with real type masses. -/
def OrientationFeasible (k p q : ℝ) : Prop :=
  ∃ v : ℝ, Nonempty (I.RootAllocation (profileMass k p q v))

/-- The row hypotheses follow from root-specific endpoint flows on the actual
allowed pairs; no component or exchange premise appears in the input. -/
theorem RootAllocation.component_point {k p q v : ℝ}
    (h : I.RootAllocation (profileMass k p q v)) :
    TwoHelpers.Point I.componentRows k p q v := by
  have nn0 := (h.orientation (false,false)).mass_nonnegative
  have nn1 := (h.orientation (true,false)).mass_nonnegative
  have nn2 := (h.orientation (false,true)).mass_nonnegative
  have nn12 := (h.orientation (true,true)).mass_nonnegative
  simp [profileMass] at nn0 nn1 nn2 nn12
  refine ⟨by linarith,by linarith,nn2,by linarith,by linarith,by linarith,?_⟩
  intro F
  apply (I.component_row_test F.1 F.2 k p q v).mpr
  have bound := RootAllocation.component_bound I h F.1
  simp only [Fintype.sum_prod_type,profileMass] at bound
  simp at bound
  nlinarith only [bound]

/-- Every feasible integer demand and two appearance counts in the concrete
orientation relaxation is attained by actual resource-disjoint trees. -/
theorem orientation_to_packing (k p q : ℕ) (h : I.OrientationFeasible k p q) :
    I.ProfilePacking k p q := by
  obtain ⟨v,⟨allocation⟩⟩ := h
  exact I.concrete_integer_projection k p q ⟨v,RootAllocation.component_point I allocation⟩

/-- A feasible real second count can also be rounded while preserving the first
integer count and constructing actual trees. -/
theorem orientation_to_one_count (k p : ℕ)
    (h : ∃ q : ℝ, I.OrientationFeasible k p q) :
    ∃ q : ℕ, I.ProfilePacking k p q := by
  obtain ⟨q,v,⟨allocation⟩⟩ := h
  exact I.concrete_one_count_projection k p ⟨q,v,RootAllocation.component_point I allocation⟩

end Stock
end
end Extensions.Duo
