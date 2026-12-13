import Extensions.Orientation
import Extensions.FlowTransport

/-! Sum actual slot allocations into the four-type orientation formulation. -/

namespace Extensions.Duo
open Finset Choice
noncomputable section

namespace Stock
variable {E V : Type*} [DecidableEq E] [DecidableEq V]
variable (I : Stock E V)

/-- Forget the slot number while retaining its helper type, owner and endpoints. -/
def canonicalPair (a : Place E V) : Place E V :=
  (a.1,⟨a.2.1.1,0⟩,a.2.2.1,a.2.2.2)

/-- The selected pairs belonging to one actual tree slot. -/
def slotSelection (Z : Finset (Place E V)) (j : Slot) :=
  Z.filter fun a => a.2.1=j

omit [DecidableEq E] in
private lemma canonical_candidate {m : Kind → ℕ} {a : Place E V}
    (ha : a ∈ I.choices m) :
    canonicalPair a ∈ I.typeCandidates a.2.1.1 := by
  obtain ⟨prod,ne,pl,pr,vl,vr⟩ := mem_filter.mp ha
  obtain ⟨he,rest⟩ := mem_product.mp prod
  obtain ⟨hj,ends⟩ := mem_product.mp rest
  obtain ⟨hx,hy⟩ := mem_product.mp ends
  apply mem_filter.mpr
  refine ⟨?_,rfl⟩
  apply mem_filter.mpr
  refine ⟨?_,ne,pl,pr,vl,vr⟩
  apply mem_product.mpr
  refine ⟨he,mem_product.mpr ⟨?_,mem_product.mpr ⟨hx,hy⟩⟩⟩
  simp [slots,universalProfile,canonicalPair]

omit [DecidableEq E] in
private lemma selected_slot {m : Kind → ℕ} {Z : Finset (Place E V)}
    (sub : Z ⊆ I.choices m) {a : Place E V} (ha : a ∈ Z) : a.2.1 ∈ slots m := by
  exact (mem_product.mp (mem_product.mp (mem_filter.mp (sub ha)).1).2).1

private lemma canonical_weight_sum {m : Kind → ℕ} {Z : Finset (Place E V)}
    (sub : Z ⊆ I.choices m) (t : Kind) {a : Place E V}
    (ha : a ∈ I.typeCandidates t) :
    (∑ j : Fin (m t), transferred (slotSelection Z ⟨t,j⟩) canonicalPair (fun _ => 1) a) =
      transferred Z canonicalPair (fun _ => 1) a := by
  classical
  unfold transferred slotSelection
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  by_cases eq : canonicalPair b=a
  · have kind : b.2.1.1=t := by
      have slot := (mem_filter.mp ha).2
      rw [← eq] at slot
      exact congrArg Sigma.fst slot
    have old := I.selected_slot sub hb
    have lt : b.2.1.2 < m t := by
      simpa [slots,kind] using old
    let j0 : Fin (m t) := ⟨b.2.1.2,lt⟩
    have slot : b.2.1=(⟨t,j0⟩ : Slot) := by
      apply Sigma.ext kind
      rfl
    have matchSlot (j : Fin (m t)) :
        b.2.1=(⟨t,j⟩ : Slot) ↔ j=j0 := by
      rw [slot]
      constructor
      · intro same
        exact Fin.ext (congrArg (fun z : Slot => z.2) same).symm
      rintro rfl
      rfl
    simp_rw [matchSlot]
    simp [eq]
  simp [eq]

/-- Common allocations are obtained by summing explicit orientations of the
selected slots. The resource-injective selections prove the global capacities. -/
theorem rootAllocation_of_slots {m : Kind → ℕ} {Z : Finset (Place E V)}
    (sub : Z ⊆ I.choices m) (owners : Set.InjOn Prod.fst (Z : Set (Place E V)))
    (rooted : ∀ j ∈ slots m,
      RootedAllocation (I.view j) (slotSelection Z j) (fun _ => 1) 1) :
    Nonempty (I.RootAllocation (fun t => (m t:ℝ))) := by
  classical
  let weight := transferred Z canonicalPair (fun _ => 1)
  have orient (t : Kind) :
      RootedAllocation (I.typeGraph t) (I.typeCandidates t) weight (m t) := by
    let weights (j : Fin (m t)) :=
      transferred (slotSelection Z ⟨t,j⟩) canonicalPair (fun _ => (1:ℝ))
    have each (j : Fin (m t)) :
        RootedAllocation (I.typeGraph t) (I.typeCandidates t) (weights j) 1 := by
      have hj : (⟨t,j⟩ : Slot) ∈ slots m := by simp [slots,j.isLt]
      have source := rooted ⟨t,j⟩ hj
      apply source.transfer (H:=I.typeGraph t) (f:=canonicalPair) rfl
      · intro b hb
        obtain ⟨hb,slot⟩ := mem_filter.mp hb
        simpa only [slot] using I.canonical_candidate (sub hb)
      · intro b _
        rfl
      · intro b _
        rfl
      exact fun a ha => I.type_candidate_active ha
    have total := RootedAllocation.sum weights (fun _ : Fin (m t) => (1:ℝ))
      (fun a ha => I.type_candidate_active ha) each
    have total' : RootedAllocation (I.typeGraph t) (I.typeCandidates t)
        (fun a => ∑ j : Fin (m t), weights j a) (m t) := by
      simpa using total
    apply total'.congr
    intro a ha
    exact I.canonical_weight_sum sub t ha
  refine ⟨⟨weight,orient,?_⟩⟩
  intro e _
  have one : (Z.filter fun b => b.1=e).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    exact owners (mem_filter.mp ha).1 (mem_filter.mp hb).1
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  calc
    (∑ t : Kind, ∑ a ∈ (I.typeCandidates t).filter (fun a => a.1=e), weight a) =
        ∑ t : Kind, ∑ b ∈ Z,
          ∑ a ∈ (I.typeCandidates t).filter (fun a => a.1=e),
            if canonicalPair b=a then (1:ℝ) else 0 := by
      unfold weight transferred
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ = ∑ b ∈ Z, ∑ t : Kind,
          ∑ a ∈ (I.typeCandidates t).filter (fun a => a.1=e),
            if canonicalPair b=a then (1:ℝ) else 0 := sum_comm
    _ = ∑ b ∈ Z, if b.1=e then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro b hb
      have family : canonicalPair b ∈ I.candidateFamily :=
        (mem_filter.mp (I.canonical_candidate (sub hb))).1
      have member (t : Kind) :
          canonicalPair b ∈ I.typeCandidates t ↔ b.2.1.1=t := by
        simp only [typeCandidates,mem_filter,family,true_and]
        simp [canonicalPair]
      simp_rw [sum_ite_eq,mem_filter,member]
      by_cases owner : b.1=e <;> simp [canonicalPair,owner]
    _ = ((Z.filter fun b => b.1=e).card:ℝ) := by
      rw [← sum_filter]
      simp
    _ ≤ 1 := by exact_mod_cast one

end Stock
end
end Extensions.Duo
