import Extensions.Rectangle
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! Characteristic coefficients under a low-rank perturbation and an
unrestricted multiple of the modulus. The rank hypothesis is over ℝ. -/
namespace Extensions.Minors
open Finset Matrix
noncomputable section

variable {ι m n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]

private lemma retained (A G : Matrix ι ι ℤ) (S : Finset ι)
    (nz : (Matrix.of (S.piecewise A G)).det ≠ 0) :
    S.card ≤ (A.map (Int.castRingHom ℝ)).rank := by
  let R := Int.castRingHom ℝ
  let U := Matrix.of (S.piecewise A G)
  have dn : (R.mapMatrix U).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact Int.cast_ne_zero.mpr nz
  have li := (linearIndependent_rows_of_det_ne_zero dn).comp
    (Subtype.val : S → ι) Subtype.val_injective
  let B := (A.map R).submatrix (Subtype.val : S → ι) id
  have e : B.row = (fun i => (R.mapMatrix U) i) ∘ (Subtype.val : S → ι) := by
    ext i j
    change R (A i.val j) = R ((S.piecewise A G) i.val j)
    simp [Finset.piecewise]
  have ok : LinearIndependent ℝ B.row := by rw [e]; exact li
  have le : B.rank ≤ (A.map R).rank := rank_submatrix_le _ _ _
  rw [ok.rank_matrix,Fintype.card_coe] at le
  exact le

private lemma determinant (A G : Matrix ι ι ℤ) (N : ℤ)
    (R : ℕ) (h : (A.map (Int.castRingHom ℝ)).rank ≤ R) :
    N^(Fintype.card ι - R) ∣ (A + N • G).det := by
  let f := (detRowAlternating : (ι → ℤ) [⋀^ι]→ₗ[ℤ] ℤ).toMultilinearMap
  let a : ι → ι → ℤ := fun i j => A i j
  let g : ι → ι → ℤ := fun i j => G i j
  change N^(Fintype.card ι - R) ∣ f (a + N • g)
  rw [f.map_add_univ]
  apply Finset.dvd_sum
  intro S _
  let c (i : ι) : ℤ := if i ∈ S then 1 else N
  have split : S.piecewise a (N • g) =
      fun i => c i • (S.piecewise a g) i := by
    funext i
    by_cases hi : i ∈ S <;> simp [Finset.piecewise,c,hi]
  rw [split,f.map_smul_univ,smul_eq_mul]
  by_cases nz : (Matrix.of (S.piecewise A G)).det = 0
  · change _ ∣ _ * (Matrix.of (S.piecewise A G)).det
    rw [nz,mul_zero]
    exact dvd_zero _
  have small := (retained A G S nz).trans h
  have count : ∏ i, c i = N^(Fintype.card ι - S.card) := by
    have e : ∀ i, c i = if i ∈ Sᶜ then N else 1 := by
      intro i
      by_cases hi : i ∈ S <;> simp [c,hi]
    simp only [e]
    rw [Finset.prod_ite_mem,univ_inter,prod_const,Finset.card_compl]
  rw [count]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.sub_le_sub_left small _)) _


/-- Every square submatrix of order s has determinant divisible by
N to the power s-R. No bound on G or on its rank is used. -/
theorem minor (A G : Matrix m n ℤ) (N : ℤ) (R : ℕ)
    (h : (A.map (Int.castRingHom ℝ)).rank ≤ R) (u : ι → m) (v : ι → n) :
    N^(Fintype.card ι - R) ∣ ((A + N • G).submatrix u v).det := by
  have l := (rank_submatrix_le (A.map (Int.castRingHom ℝ)) u v).trans h
  have t := determinant (A.submatrix u v) (G.submatrix u v) N R l
  exact t

/-- The same factor divides the signed sum of the principal minors. -/
theorem coefficient (A G : Matrix ι ι ℤ) (N : ℤ) (R : ℕ)
    (h : (A.map (Int.castRingHom ℝ)).rank ≤ R)
    (s : ℕ) (hs : s ≤ Fintype.card ι) :
    N^(s-R) ∣ (A + N • G).charpoly.coeff (Fintype.card ι - s) := by
  rw [charpoly_coeff_eq_sum_minors _ _ hs]
  apply dvd_mul_of_dvd_right
  apply Finset.dvd_sum
  intro S hS
  have hj := (mem_powersetCard.mp hS).2
  have aux := minor A G N R h (Subtype.val : S → ι) (Subtype.val : S → ι)
  rwa [Fintype.card_coe,hj] at aux

end
end Extensions.Minors
