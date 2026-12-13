import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! Face interpolation by eliminating one alternating plane.

A Pauli label is a pair of binary linear functionals. We use a general
field, so the identities also cover characteristic two. The last theorem
gives explicit one-pair labels for every incident section simultaneously.
-/

namespace Extensions.Face
noncomputable section

variable {K V W : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

variable (B : LinearMap.BilinForm K W) (p q : W)

/-- A retraction onto the orthogonal complement of the relation plane. -/
def retract : W →ₗ[K] W :=
  LinearMap.id + (B q).smulRight p - (B p).smulRight q

theorem retract_apply (x : W) :
    retract B p q x = x + (B q x) • p - (B p x) • q := rfl

variable (alt : B.IsAlt) (unit : B p q = 1)

include alt unit in
theorem orthogonal (x : W) :
    B p (retract B p q x) = 0 ∧ B q (retract B p q x) = 0 := by
  have hpq : B q p = -1 := by rw [← alt.neg_eq p q,unit]
  simp [retract_apply,alt.self_eq_zero,unit,hpq]

include alt unit in
theorem kill_plane (a b : K) : retract B p q (a • p + b • q) = 0 := by
  have hpq : B q p = -1 := by rw [← alt.neg_eq p q,unit]
  simp only [retract_apply,map_add,map_smul,alt.self_eq_zero,hpq,unit]
  module

include alt unit in
theorem difference (x y : W) :
    B x y - B (retract B p q x) (retract B p q y) =
      B p x * B q y - B q x * B p y := by
  obtain ⟨hp,hq⟩ := orthogonal B p q alt unit y
  rw [retract_apply B p q x, map_sub, map_add, map_smul, map_smul]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,hp,hq,
    smul_zero,add_zero,sub_zero]
  rw [retract_apply,map_sub,map_add,map_smul,map_smul,← alt.neg_eq p x,← alt.neg_eq q x]
  simp only [smul_eq_mul]
  ring

variable (π : W →ₗ[K] V)
variable (ker : ∀ w, π w = 0 ↔ ∃ a b : K, w = a • p + b • q)

include alt unit ker in
theorem same_lift (x y : W) (eq : π x = π y) :
    retract B p q x = retract B p q y := by
  obtain ⟨a,b,h⟩ := (ker (x-y)).mp (by rw [map_sub,eq,sub_self])
  exact sub_eq_zero.mp (by rw [← map_sub,h,kill_plane B p q alt unit])

include ker in
theorem right_inverse (x : W) : π (retract B p q x) = π x := by
  have hp := (ker p).mpr ⟨1,0,by simp⟩
  have hq := (ker q).mpr ⟨0,1,by simp⟩
  simp [retract_apply,hp,hq]

include alt unit ker in
/-- Every section t of π is one wedge away from the same section r.
The equality exhibits the two linear forms, hence a single Bell pair. -/
theorem common_center (s : V →ₗ[K] W) (hs : ∀ x, π (s x) = x) :
    ∃ r : V →ₗ[K] W, (∀ x, π (r x) = x) ∧
      ∀ t : V →ₗ[K] W, (∀ x, π (t x) = x) →
        ∃ a b : V →ₗ[K] K, ∀ x y,
          B (t x) (t y) - B (r x) (r y) = a x * b y - b x * a y := by
  refine ⟨(retract B p q).comp s, ?_, ?_⟩
  · intro x
    exact (right_inverse B p q π ker (s x)).trans (hs x)
  intro t ht
  refine ⟨(B p).comp t,(B q).comp t,?_⟩
  intro x y
  have e (z : V) := same_lift B p q alt unit π ker (s z) (t z) ((hs z).trans (ht z).symm)
  simp only [LinearMap.comp_apply, e]
  exact difference B p q alt unit (t x) (t y)

end
end Extensions.Face
