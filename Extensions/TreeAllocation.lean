import Extensions.AllocationSum
import Extensions.TreeOrientation

/-! Actual resource-disjoint trees supply the concrete orientation relaxation. -/

namespace Extensions.Duo
open Finset Choice
noncomputable section

namespace Stock
variable {E V : Type*} [DecidableEq E] [DecidableEq V]
variable (I : Stock E V)

omit [DecidableEq E] in
private lemma slot_valid {m : Kind → ℕ} {Z : Finset (Place E V)}
    (sub : Z ⊆ I.choices m) (j : Slot) :
    ∀ a ∈ slotSelection Z j, (I.view j).active a := by
  intro a ha
  obtain ⟨ha,eq⟩ := mem_filter.mp ha
  obtain ⟨_,_,_,_,left,right⟩ := mem_filter.mp (sub ha)
  exact ⟨eq,by simpa only [eq] using left,by simpa only [eq] using right⟩

omit [DecidableEq E] in
private lemma slot_connected {Z : Finset (Place E V)} {j : Slot}
    (h : (I.view j).Connected Z) :
    (I.view j).Connected (slotSelection Z j) := by
  intro x hx y hy f hf
  apply h x hx y hy f
  intro a ha act
  exact hf a (mem_filter.mpr ⟨ha,act.1⟩) act

private lemma slot_minimal {Z : Finset (Place E V)}
    (h : ∀ a ∈ Z, ¬(I.view a.2.1).Connected (Z.erase a)) (j : Slot) :
    ∀ a ∈ slotSelection Z j,
      ¬(I.view j).Connected ((slotSelection Z j).erase a) := by
  intro a ha con
  obtain ⟨ha,slot⟩ := mem_filter.mp ha
  apply h a ha
  rw [slot]
  intro x hx y hy f hf
  apply con x hx y hy f
  intro b hb act
  obtain ⟨ne,hb⟩ := mem_erase.mp hb
  exact hf b (mem_erase.mpr ⟨ne,(mem_filter.mp hb).1⟩) act

omit [DecidableEq E] in
private lemma type_nodes_live (t : Kind) : (I.typeGraph t).nodes.Nonempty := by
  obtain ⟨x,hx⟩ := I.live
  exact ⟨x,mem_union_left _ (mem_union_left _ hx)⟩

private lemma slot_allocation {m : Kind → ℕ} {Z : Finset (Place E V)}
    (sub : Z ⊆ I.choices m)
    (connected : ∀ j ∈ slots m, (I.view j).Connected Z)
    (minimal : ∀ a ∈ Z, ¬(I.view a.2.1).Connected (Z.erase a))
    (j : Slot) (hj : j ∈ slots m) :
    RootedAllocation (I.view j) (slotSelection Z j) (fun _ => 1) 1 := by
  have valid := I.slot_valid sub j
  have con := I.slot_connected (connected j hj)
  have least := I.slot_minimal minimal j
  have live : (I.view j).nodes.Nonempty := I.type_nodes_live j.1
  obtain ⟨root,hr⟩ := live
  have card := (I.view j).card_of_minimal (slotSelection Z j) root hr valid con least
  refine ⟨valid,fun _ _ => zero_le_one,zero_le_one,?_,?_⟩
  · have eq : ((slotSelection Z j).card:ℝ)+1=(I.view j).nodes.card := by
      exact_mod_cast card
    simp only [sum_const,nsmul_eq_mul,mul_one,one_mul]
    linarith
  intro root hr
  exact (I.view j).rootFlow_of_minimal (slotSelection Z j) root hr valid con least


/-- Actual minimal connected tree selections supply the explicit root-orientation
formulation, with their original resource capacities and type counts. -/
theorem Trees.rootAllocation {m : Kind → ℕ} (h : I.Trees m) :
    Nonempty (I.RootAllocation (fun t => (m t:ℝ))) := by
  obtain ⟨Z,sub,owners,connected,minimal⟩ := h
  exact I.rootAllocation_of_slots sub owners (I.slot_allocation sub connected minimal)

/-- The concrete orientation relaxation and actual integer tree profiles agree
on every integer demand and pair of appearance counts. -/
theorem orientation_iff_packing (k p q : ℕ) :
    I.OrientationFeasible k p q ↔ I.ProfilePacking k p q := by
  constructor
  · exact I.orientation_to_packing k p q
  intro h
  obtain ⟨i,j,l,n,hk,hp,hq,trees⟩ := h
  subst k p q
  obtain ⟨allocation⟩ := Trees.rootAllocation I trees
  refine ⟨l,⟨?_⟩⟩
  have eq : (fun t => (amounts i j l n t:ℝ)) =
      profileMass (i+j+l+n) (j+n) (l+n) l := by
    funext t
    rcases t with ⟨u,v⟩
    cases u <;> cases v <;> simp [amounts,profileMass]
    all_goals ring
  simp only [Nat.cast_add]
  exact eq ▸ allocation

/-- Prescribing only one integer appearance count also loses nothing to the LP. -/
theorem orientation_one_count_iff (k p : ℕ) :
    (∃ q : ℝ, I.OrientationFeasible k p q) ↔ ∃ q : ℕ, I.ProfilePacking k p q := by
  constructor
  · rintro ⟨q,v,⟨allocation⟩⟩
    exact I.concrete_one_count_projection k p ⟨q,v,RootAllocation.component_point I allocation⟩
  rintro ⟨q,packing⟩
  exact ⟨q,(I.orientation_iff_packing k p q).mpr packing⟩

end Stock
end
end Extensions.Duo
