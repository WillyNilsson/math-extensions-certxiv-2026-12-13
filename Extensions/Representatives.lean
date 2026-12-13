import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-! A deletion proof of the independent representative criterion.
We allow a resource to be omitted and use the number of unfilled
requirements, so all quantities are natural numbers. -/

namespace Extensions.Choice
open Finset
variable {E A : Type*} [DecidableEq E] [DecidableEq A]

/-- Every candidate has an owner. Given a set of owners F, keep all
their options. Different owners may offer parallel choices. -/
def options (owner : A → E) (L : Finset A) (F : Finset E) :=
  L.filter fun a => owner a ∈ F

def Tests (owner : A → E) (L : Finset A) (S : Finset E)
    (D : Finset A → ℕ) (cap : ℕ) :=
  ∀ F ⊆ S, D (options owner L F) ≤ cap + (S \ F).card

omit [DecidableEq A] in
private lemma member {o : A → E} {L : Finset A} {F : Finset E} {a : A} :
    a ∈ options o L F ↔ a ∈ L ∧ o a ∈ F := mem_filter

private lemma failing (o : A → E) (L : Finset A) (S : Finset E)
    (D : Finset A → ℕ) (cap : ℕ) (a : A)
    (ok : Tests o L S D cap) (bad : ¬Tests o (L.erase a) S D cap) :
    ∃ F ⊆ S, o a ∈ F ∧ cap + (S \ F).card < D (options o (L.erase a) F) := by
  unfold Tests at bad
  push Not at bad
  obtain ⟨F,sub,viol⟩ := bad
  refine ⟨F,sub,?_,viol⟩
  by_contra miss
  have eq : options o (L.erase a) F = options o L F := by
    ext x
    simp only [member,mem_erase]
    constructor
    · exact fun h => ⟨h.1.2,h.2⟩
    exact fun h => ⟨⟨by rintro rfl; exact miss h.2,h.1⟩,h.2⟩
  rw [eq] at viol
  exact viol.not_ge (ok F sub)

/-- If two candidates share an owner, at least one can be dropped
without destroying any of the tests. -/
theorem one_deletion (o : A → E) (L : Finset A) (S : Finset E)
    (D : Finset A → ℕ) (cap : ℕ)
    (hd : Antitone D)
    (sup : ∀ F G, D F + D G ≤ D (F ∪ G) + D (F ∩ G))
    (ok : Tests o L S D cap)
    (a b : A) (same : o a = o b) (ne : a ≠ b) :
    Tests o (L.erase a) S D cap ∨ Tests o (L.erase b) S D cap := by
  by_contra! h
  obtain ⟨F,hF,ha,u⟩ := failing o L S D cap a ok h.1
  obtain ⟨G,hG,hb,v⟩ := failing o L S D cap b ok h.2
  rw [← same] at hb
  let X := options o (L.erase a) F
  let Y := options o (L.erase b) G
  have un : options o L (F ∪ G) ⊆ X ∪ Y := by
    intro x hx
    obtain ⟨hl,hu⟩ := member.mp hx
    by_cases hxa : x = a
    · subst x
      exact mem_union_right _ (member.mpr ⟨mem_erase.mpr ⟨ne,hl⟩,hb⟩)
    by_cases hxb : x = b
    · subst x
      exact mem_union_left _ (member.mpr ⟨mem_erase.mpr ⟨hxa,hl⟩,same ▸ ha⟩)
    rcases mem_union.mp hu with hm|hm
    · exact mem_union_left _ (member.mpr ⟨mem_erase.mpr ⟨hxa,hl⟩,hm⟩)
    exact mem_union_right _ (member.mpr ⟨mem_erase.mpr ⟨hxb,hl⟩,hm⟩)
  have both : options o L ((F ∩ G).erase (o a)) ⊆ X ∩ Y := by
    intro x hx
    obtain ⟨hl,hu⟩ := member.mp hx
    obtain ⟨dn,m⟩ := mem_erase.mp hu
    have na : x ≠ a := fun e => dn (congrArg o e)
    have nb : x ≠ b := fun e => dn ((congrArg o e).trans same.symm)
    exact mem_inter.mpr ⟨member.mpr ⟨mem_erase.mpr ⟨na,hl⟩,(mem_inter.mp m).1⟩,
      member.mpr ⟨mem_erase.mpr ⟨nb,hl⟩,(mem_inter.mp m).2⟩⟩
  have hu := (hd un).trans (ok _ (union_subset hF hG))
  have sub : F ∩ G ⊆ S := (inter_subset_left).trans hF
  have he := (hd both).trans (ok _ ((erase_subset _ _).trans sub))
  have t := sup X Y
  rw [card_sdiff_of_subset hF] at u
  rw [card_sdiff_of_subset hG] at v
  rw [card_sdiff_of_subset (union_subset hF hG)] at hu
  rw [card_sdiff_of_subset ((erase_subset _ _).trans sub),
      card_erase_of_mem (mem_inter.mpr ⟨ha,hb⟩)] at he
  have z := card_union_add_card_inter F G
  have a1 := card_le_card (union_subset hF hG)
  have a2 := card_le_card sub
  have a3 := card_le_card hF
  have a4 := card_le_card hG
  change _ < D X at u
  change _ < D Y at v
  omega

/-- All tests together suffice to choose a subset with no repeated
owner that attains the target. No vector representation is assumed. -/
theorem choose (o : A → E) (L : Finset A) (S : Finset E)
    (D : Finset A → ℕ) (cap : ℕ)
    (hd : Antitone D)
    (sup : ∀ F G, D F + D G ≤ D (F ∪ G) + D (F ∩ G))
    (ok : Tests o L S D cap) :
    ∃ Z ⊆ L, Set.InjOn o (Z : Set A) ∧ D Z ≤ cap := by
  classical
  let U := L.powerset.filter fun Z => Tests o Z S D cap
  obtain ⟨Z,hZ,least⟩ := exists_min_image U card
    ⟨L, mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl),ok⟩⟩
  obtain ⟨p,hp⟩ := mem_filter.mp hZ
  have sub := mem_powerset.mp p
  have tight : ∀ a ∈ Z, ¬Tests o (Z.erase a) S D cap := by
    intro a ha tests
    have h := least (Z.erase a) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset a Z).trans sub),tests⟩)
    exact (card_erase_lt_of_mem ha).not_ge h
  refine ⟨Z,sub,?_,?_⟩
  · intro a ha b hb eq
    by_contra ne
    exact (one_deletion o Z S D cap hd sup hp a b eq ne).elim (tight a ha) (tight b hb)
  have z := (hd (filter_subset (fun a => o a ∈ S) Z)).trans (hp S (Subset.rfl))
  simpa using z

end Extensions.Choice
