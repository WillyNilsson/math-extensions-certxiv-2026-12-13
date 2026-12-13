import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Module

/-! Pull back local commutation pairings through adaptive measurement branches.

W is the total space of Pauli labels with phases omitted and B j the
contribution to the commutation form from laboratory j. The finite
algebra below uses the stabilizer update as a hypothesis. -/

namespace Extensions.Lift
open Finset
noncomputable section

variable {K V W J : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [Fintype J]

variable (B : J → LinearMap.BilinForm K W)

/-- The commutator with an old stabilizer generator. -/
def coefficient (r : W) : W →ₗ[K] K := ∑ j, B j r

/-- Subtract a multiple of the newly measured Pauli label. -/
def restore (r p : W) : W →ₗ[K] W :=
  LinearMap.id - (coefficient B r).smulRight p

variable {S T : Submodule K W} {p r : W} {i : J}

/-- Assumptions of a nontrivial local Pauli measurement on the
signless stabilizer subspace S, with new subspace T. -/
structure Update (S T : Submodule K W) (p r : W) (i : J) : Prop where
  local_support : ∀ j, j ≠ i → ∀ x, B j p x = 0
  pivot : coefficient B r p = 1
  old : ∀ x ∈ S, coefficient B r x = 0
  new : ∀ x ∈ T, coefficient B p x = 0
  enlargement : ∀ x ∈ T, ∃ c : K, x - c • p ∈ S

variable {B} (u : Update B S T p r i)
include u

theorem project (x : W) (hx : x ∈ T) : restore B r p x ∈ S := by
  obtain ⟨c,h⟩ := u.enlargement x hx
  have nul := u.old _ h
  rw [map_sub,map_smul,u.pivot,smul_eq_mul,mul_one,sub_eq_zero] at nul
  change x - coefficient B r x • p ∈ S
  rwa [nul]

theorem local_zero (x : W) (hx : x ∈ T) (j : J) : B j p x = 0 := by
  by_cases e : j = i
  · subst j
    have nul := u.new _ hx
    unfold coefficient at nul
    rw [LinearMap.sum_apply,Finset.sum_eq_single i] at nul
    · exact nul
    · exact fun j _ h => u.local_support j h x
    · simp
  exact u.local_support j e x

theorem pairing (alt : ∀ j, (B j).IsAlt)
    (x y : W) (hx : x ∈ T) (hy : y ∈ T) (j : J) :
    B j (restore B r p x) (restore B r p y) = B j x y := by
  have zv : B j x p = 0 := by rw [← (alt j).neg_eq p x,local_zero u x hx, neg_zero]
  change B j (x - (coefficient B r x) • p) (y - (coefficient B r y) • p) = B j x y
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
    (alt j).self_eq_zero, local_zero u y hy,zv,smul_zero,sub_zero]

omit u

/-- A fixed measurement record allows different Clifford maps and
Pauli choices at different steps. Unchanged subspaces need no step. -/
inductive Branch (B : J → LinearMap.BilinForm K W) (S : Submodule K W) :
    Submodule K W → Prop
  | start : Branch B S S
  | measure {T U : Submodule K W} {p r : W} {i : J} :
      Branch B S T → Update B T U p r i → Branch B S U
  | clifford {T U : Submodule K W} (inv : W →ₗ[K] W) :
      Branch B S T → (∀ x ∈ U, inv x ∈ T) →
      (∀ j x y, B j (inv x) (inv y) = B j x y) → Branch B S U

/-- Whatever the choices along the branch, a single linear map
from the final signless labels into the initial stabilizer preserves
all local commutation pairings. -/
theorem pullback (alt : ∀ j, (B j).IsAlt) (path : Branch B S T) :
    ∃ f : W →ₗ[K] W, (∀ x ∈ T, f x ∈ S) ∧
      ∀ x ∈ T, ∀ y ∈ T, ∀ j, B j (f x) (f y) = B j x y := by
  induction path with
  | start => exact ⟨LinearMap.id,fun _ h => h,fun _ _ _ _ _ => rfl⟩
  | measure prev step ih =>
    obtain ⟨f,inS,pair⟩ := ih
    refine ⟨f.comp (restore B _ _),fun x hx => inS _ (project step x hx),?_⟩
    exact fun x hx y hy j => (pair _ (project step x hx) _ (project step y hy) j).trans
      (pairing step alt x y hx hy j)
  | clifford inv prev maps pair' ih =>
    obtain ⟨f,inS,pair⟩ := ih
    refine ⟨f.comp inv,fun x hx => inS _ (maps x hx),?_⟩
    exact fun x hx y hy j => (pair _ (maps x hx) _ (maps y hy) j).trans (pair' j x y)

end
end Extensions.Lift
