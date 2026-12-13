import Extensions.RootFlow

/-! Transport and addition of concrete endpoint flows. -/

namespace Extensions.Choice
open Finset
noncomputable section

variable {A C V : Type*} [DecidableEq A] [DecidableEq C] [DecidableEq V]

/-- Push an allocation through a map of its edge candidates. -/
def transferred (L : Finset A) (f : A → C) (weight : A → ℝ) (c : C) : ℝ :=
  ∑ a ∈ L, if f a=c then weight a else 0

variable {G : Graph A V} {H : Graph C V} {L : Finset A} {T : Finset C}
variable {weight : A → ℝ} {mass : ℝ} {root : V} {f : A → C}

omit [DecidableEq A] in
/-- Endpoint flows can be pushed to another candidate graph without an injectivity
assumption: coincident allocations add. Resource capacity is checked separately. -/
def RootFlow.transfer (q : RootFlow G L weight mass root)
    (nodes : H.nodes=G.nodes) (maps : ∀ a ∈ L, f a ∈ T)
    (left : ∀ a ∈ L, H.left (f a)=G.left a)
    (right : ∀ a ∈ L, H.right (f a)=G.right a) :
    RootFlow H T (transferred L f weight) mass root where
  enter c v := transferred L f (fun a => q.enter a v) c
  nonnegative := by
    intro c _ v hv
    apply sum_nonneg
    intro a ha
    split_ifs
    · exact q.nonnegative a ha v (nodes ▸ hv)
    exact le_rfl
  supported := by
    intro c _ v hv nl nr
    apply sum_eq_zero
    intro a ha
    split_ifs with eq
    · exact q.supported a ha v (nodes ▸ hv)
        (fun e => nl (e.trans ((left a ha).symm.trans (congrArg H.left eq))))
        (fun e => nr (e.trans ((right a ha).symm.trans (congrArg H.right eq))))
    rfl
  split := by
    intro c _
    unfold transferred
    rw [sum_comm]
    apply sum_congr rfl
    intro a ha
    by_cases eq : f a=c
    · simp only [if_pos eq]
      rw [nodes,q.split a ha]
    simp only [if_neg eq,sum_const_zero]
  incoming := by
    intro v hv
    unfold transferred
    rw [sum_comm]
    calc
      (∑ a ∈ L, ∑ c ∈ T, if f a=c then q.enter a v else 0) =
          ∑ a ∈ L, q.enter a v := by
        apply sum_congr rfl
        intro a ha
        simp [maps a ha]
      _ = if v=root then 0 else mass := q.incoming v (nodes ▸ hv)

omit [DecidableEq A] in
/-- Transport preserves the explicit all-root allocation system. -/
theorem RootedAllocation.transfer (h : RootedAllocation G L weight mass)
    (nodes : H.nodes=G.nodes) (maps : ∀ a ∈ L, f a ∈ T)
    (left : ∀ a ∈ L, H.left (f a)=G.left a)
    (right : ∀ a ∈ L, H.right (f a)=G.right a)
    (valid : ∀ c ∈ T, H.active c) :
    RootedAllocation H T (transferred L f weight) mass := by
  refine ⟨valid,?_,h.mass_nonnegative,?_,?_⟩
  · intro c _
    apply sum_nonneg
    intro a ha
    split_ifs
    · exact h.nonnegative a ha
    exact le_rfl
  · unfold transferred
    rw [sum_comm]
    have eq : (∑ a ∈ L, ∑ c ∈ T, if f a=c then weight a else 0) =
        ∑ a ∈ L, weight a := by
      apply sum_congr rfl
      intro a ha
      simp [maps a ha]
    rw [eq,nodes]
    exact h.total
  intro root hr
  obtain ⟨q⟩ := h.roots root (nodes ▸ hr)
  exact ⟨q.transfer nodes maps left right⟩

omit [DecidableEq A] in
/-- The formulation depends only on the allocated weights on listed candidates. -/
theorem RootedAllocation.congr {weight' : A → ℝ}
    (h : RootedAllocation G L weight mass) (eq : ∀ a ∈ L, weight a=weight' a) :
    RootedAllocation G L weight' mass := by
  refine ⟨h.valid,?_,h.mass_nonnegative,?_,?_⟩
  · intro a ha
    rw [← eq a ha]
    exact h.nonnegative a ha
  · rw [← sum_congr rfl eq]
    exact h.total
  intro root hr
  obtain ⟨q⟩ := h.roots root hr
  exact ⟨⟨q.enter,q.nonnegative,q.supported,
    fun a ha => (q.split a ha).trans (eq a ha),q.incoming⟩⟩

omit [DecidableEq A] in
/-- Independent type-compatible allocations add, including an empty family. -/
theorem RootedAllocation.sum {J : Type*} [Fintype J]
    (weights : J → A → ℝ) (masses : J → ℝ)
    (valid : ∀ a ∈ L, G.active a)
    (allocations : ∀ j, RootedAllocation G L (weights j) (masses j)) :
    RootedAllocation G L (fun a => ∑ j, weights j a) (∑ j, masses j) := by
  classical
  refine ⟨valid,?_,?_,?_,?_⟩
  · intro a ha
    exact sum_nonneg (fun j _ => (allocations j).nonnegative a ha)
  · exact sum_nonneg (fun j _ => (allocations j).mass_nonnegative)
  · rw [sum_comm]
    calc
      (∑ j, ∑ a ∈ L, weights j a) =
          ∑ j, masses j*((G.nodes.card:ℝ)-1) :=
        sum_congr rfl (fun j _ => (allocations j).total)
      _ = (∑ j, masses j)*((G.nodes.card:ℝ)-1) := (sum_mul _ _ _).symm
  intro root hr
  let q (j : J) : RootFlow G L (weights j) (masses j) root :=
    Classical.choice ((allocations j).roots root hr)
  refine ⟨⟨fun a v => ∑ j, (q j).enter a v,?_,?_,?_,?_⟩⟩
  · intro a ha v hv
    exact sum_nonneg (fun j _ => (q j).nonnegative a ha v hv)
  · intro a ha v hv nl nr
    exact sum_eq_zero (fun j _ => (q j).supported a ha v hv nl nr)
  · intro a ha
    rw [sum_comm]
    exact sum_congr rfl (fun j _ => (q j).split a ha)
  intro v hv
  rw [sum_comm]
  calc
    (∑ j, ∑ a ∈ L, (q j).enter a v) =
        ∑ j, if v=root then 0 else masses j :=
      sum_congr rfl (fun j _ => (q j).incoming v hv)
    _ = if v=root then 0 else ∑ j, masses j := by
      split_ifs <;> simp

end
end Extensions.Choice
