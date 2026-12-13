import Extensions.Components

/-! Cardinality bounds for the concrete finite candidate graph. -/
namespace Extensions.Choice
open Finset
noncomputable section

namespace Graph
variable {A V : Type*} [DecidableEq A] [DecidableEq V] (G : Graph A V)

omit [DecidableEq A] in
/-- With no selected edge, each prescribed vertex is its own component. -/
theorem count_empty : G.count ∅ = G.nodes.card := by
  have constant : G.Constant ∅ (fun v => ({v} : Finset V)) := by
    intro a ha
    simp at ha
  have lower := G.colors_le constant
  have inj : Set.InjOn (fun v : V => ({v} : Finset V)) G.nodes := by
    intro x _ y _ eq
    exact singleton_injective eq
  rw [card_image_of_injOn inj] at lower
  exact le_antisymm card_image_le lower

/-- Each selected edge can merge at most two components. -/
theorem nodes_le_count_add_card (X : Finset A) :
    G.nodes.card ≤ G.count X + X.card := by
  induction X using Finset.induction_on with
  | empty => simp [G.count_empty]
  | @insert a X fresh ih =>
    have step := G.count_insert X a
    rw [card_insert_of_notMem fresh]
    omega

/-- Any connected spanning selection has at least one fewer edge than vertices. -/
theorem connected_card_lower (X : Finset A) (h : G.Connected X) :
    G.nodes.card ≤ X.card + 1 := by
  have count := G.connected_iff.mp h
  have bound := G.nodes_le_count_add_card X
  omega

end Graph
end
end Extensions.Choice
