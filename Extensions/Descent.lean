import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Certifying integer decompositions by removing rays at height one.
Coordinates include the slacks of the homogeneous inequalities. -/
namespace Extensions.Descent
open Finset
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

def Combination (M : I → J → ℝ) (S : Finset J) (x : I → ℝ) : Prop :=
  ∃ w : J → ℝ, (∀ j, 0 ≤ w j) ∧ (∀ j, j ∉ S → w j = 0) ∧
    ∀ i, ∑ j, w j * M i j = x i

def IntegerCombination (M : I → J → ℝ) (S : Finset J) (x : I → ℝ) : Prop :=
  ∃ w : J → ℕ, (∀ j, j ∉ S → w j = 0) ∧
    ∀ i, ∑ j, (w j:ℝ) * M i j = x i

def Whole (x : I → ℝ) := ∀ i, ∃ n : ℕ, (n:ℝ) = x i

/-- Exactness of the real cone description in slack coordinates. -/
def Closed (M : I → J → ℝ) (S : Finset J) :=
  ∀ x, Combination M S x → ∀ r ∈ S, ∀ t : ℝ, 0 ≤ t →
    (∀ i, 0 ≤ x i - t * M i r) → Combination M S (fun i => x i - t * M i r)

def zeroFace (M : I → J → ℝ) (S : Finset J) (i : I) := S.filter fun r => M i r = 0

/-- The finite support and height comparisons made by the checker. -/
inductive Certificate (M : I → J → ℝ) : Finset J → Prop where
  | axes (S : Finset J)
      (expose : ∀ r ∈ S, ∃ i, M i r=1 ∧ ∀ j ∈ S, j≠r → M i j=0) :
      Certificate M S
  | pivot (S : Finset J) (r : J) (hr : r ∈ S) (B : Finset I)
      (positive : ∃ i, 0 < M i r)
      (cover : ∀ i, 0 < M i r → ∃ j ∈ B, M j r=1 ∧
        ∀ s ∈ S, M i s=0 → M j s=0)
      (sub : ∀ j ∈ B, Certificate M (zeroFace M S j)) :
      Certificate M S

variable {M : I → J → ℝ} {S : Finset J} {x : I → ℝ}

omit [Fintype I] [DecidableEq J] in
private lemma lift {i : I} (sp : Combination M (zeroFace M S i) x) : Combination M S x := by
  obtain ⟨w,n,s,t⟩ := sp
  exact ⟨w,n,fun j h => s j (fun e => h (mem_filter.mp e).1),t⟩

omit [Fintype I] [DecidableEq J] in
private lemma zeros (i : I) (sp : Combination M (zeroFace M S i) x) : x i=0 := by
  obtain ⟨w,_,s,t⟩ := sp
  rw [← t]
  apply sum_eq_zero
  intro j _
  by_cases e : j ∈ zeroFace M S i
  · rw [(mem_filter.mp e).2,mul_zero]
  rw [s j e,zero_mul]

omit [Fintype I] in
private lemma restrict (nn : ∀ i j, 0 ≤ M i j) (sp : Combination M S x)
    {i j : I} (eq : x i=0) (sub : ∀ r ∈ S, M i r=0 → M j r=0) :
    Combination M (zeroFace M S j) x := by
  obtain ⟨w,n,s,t⟩ := sp
  refine ⟨w,n,?_,t⟩
  intro r h
  by_cases a : r ∈ S
  · have nz : M i r ≠ 0 := fun z => h (mem_filter.mpr ⟨a,sub r a z⟩)
    have l := single_le_sum (f:=fun d => w d * M i d)
      (fun d _ => mul_nonneg (n d) (nn i d)) (mem_univ r)
    rw [t,eq] at l
    exact (mul_eq_zero.mp (le_antisymm l (mul_nonneg (n r) (nn i r)))).resolve_right nz
  exact s r a

omit [Fintype I] in
private lemma closed_face (nn : ∀ i j, 0 ≤ M i j) (cl : Closed M S)
    (i : I) : Closed M (zeroFace M S i) := by
  intro x sp r hr t ht ok
  have sm := mem_filter.mp hr
  apply restrict nn (cl x (lift sp) r sm.1 t ht ok) (i:=i)
  · rw [zeros i sp,sm.2]
    ring
  exact fun _ _ h => h

omit [Fintype I] in
private lemma axes (exp : ∀ r ∈ S, ∃ i, M i r=1 ∧ ∀ j ∈ S, j≠r → M i j=0)
    (sp : Combination M S x) (whole : Whole x) : IntegerCombination M S x := by
  obtain ⟨w,_,s,t⟩ := sp
  have h (r : J) : ∃ n : ℕ, (n:ℝ) = w r := by
    by_cases inS : r ∈ S
    · obtain ⟨i,u,v⟩ := exp r inS
      obtain ⟨m,e⟩ := whole i
      refine ⟨m,?_⟩
      rw [e,← t, sum_eq_single r]
      · rw [u,mul_one]
      · intro j _ hj
        by_cases act : j ∈ S
        · rw [v j act hj,mul_zero]
        rw [s j act,zero_mul]
      simp
    exact ⟨0,by simp [s r inS]⟩
  choose z hz using h
  refine ⟨z,fun j h => ?_,fun i => ?_⟩
  · have e := (hz j).trans (s j h)
    exact_mod_cast e
  simp_rw [hz,t]


omit [Fintype I] in
private lemma reconstruct {r : J} {j : I} (hr : r ∈ S) (n : ℕ)
    (tail : IntegerCombination M (zeroFace M S j) (fun i => x i - n*M i r)) :
    IntegerCombination M S x := by
  obtain ⟨w,off,eq⟩ := tail
  refine ⟨fun s => w s + if r=s then n else 0,?_,?_⟩
  · intro s hs
    have ne : r≠s := fun e => hs (e ▸ hr)
    simp [ne,off s (fun h => hs (mem_filter.mp h).1)]
  intro i
  simp only [Nat.cast_add,add_mul,sum_add_distrib,eq]
  have u : ∀ s, ((if r=s then n else 0:ℕ):ℝ)*M i s =
      if r=s then n*M i s else 0 := by intro s; split <;> simp
  simp only [u,sum_ite_eq,mem_univ,if_true,sub_add_cancel]

/-- Every whole vector in a closed real ray cone with the stated
finite certificate has a representation with nonnegative integer
multiplicities. No integrality assumption on the initial weights. -/
theorem integer_decomposition (nn : ∀ i j, 0 ≤ M i j)
    (integral : ∀ j, Whole (fun i => M i j)) (cert : Certificate M S)
    (cl : Closed M S) (sp : Combination M S x) (whole : Whole x) :
    IntegerCombination M S x := by
  classical
  induction cert generalizing x with
  | axes _ e => exact axes e sp whole
  | pivot S r hr B positive cover _ ih =>
    let active := univ.filter (fun i => 0 < M i r)
    obtain ⟨i0,p0⟩ := positive
    have ne : active.Nonempty := ⟨i0,mem_filter.mpr ⟨mem_univ _,p0⟩⟩
    obtain ⟨i,hi,least⟩ := exists_min_image active (fun u => x u/M u r) ne
    let t := x i/M i r
    have xp (u : I) : 0 ≤ x u := by
      obtain ⟨z,e⟩ := whole u
      rw [← e]
      exact Nat.cast_nonneg _
    have ip : 0 < M i r := (mem_filter.mp hi).2
    have tn : 0 ≤ t := div_nonneg (xp i) ip.le
    have ok (u : I) : 0 ≤ x u - t*M u r := by
      by_cases good : 0 < M u r
      · exact sub_nonneg.mpr ((le_div_iff₀ good).mp
          (least u (mem_filter.mpr ⟨mem_univ _,good⟩)))
      rw [le_antisymm (not_lt.mp good) (nn u r),mul_zero,sub_zero]
      exact xp u
    have ys := cl x sp r hr t tn ok
    obtain ⟨j,hj,unit,smaller⟩ := cover i ip
    have hit : x i-t*M i r=0 := sub_eq_zero.mpr (div_mul_cancel₀ _ ip.ne').symm
    have rem := restrict nn ys hit smaller
    have z := zeros j rem
    change x j - t*M j r = 0 at z
    rw [unit,mul_one] at z
    obtain ⟨n,en⟩ := whole j
    have wholeStep : (n:ℝ)=t := en.trans (sub_eq_zero.mp z)
    rw [← wholeStep] at rem
    refine reconstruct hr n (j:=j) (ih j hj (closed_face nn cl j) rem ?_)
    intro u
    obtain ⟨d,hd⟩ := whole u
    obtain ⟨a,ha⟩ := integral r u
    have step : n*a ≤ d := by
      have z' : (n:ℝ)*a ≤ d := by
        rw [hd,ha,wholeStep]
        exact sub_nonneg.mp (ok u)
      exact_mod_cast z'
    exact ⟨d-n*a,by rw [Nat.cast_sub step,Nat.cast_mul,hd,ha]⟩

end
end Extensions.Descent
