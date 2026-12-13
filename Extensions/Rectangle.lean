import Extensions.Certificate
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Finset.Max
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! The exact low-rank approximation problem for pairwise row-disjoint and
column-disjoint rectangles of ones, with unrestricted integral multiples
of an integer modulus as an additional correction. The proof uses a
triangular minor after reducing the output modulo the given modulus. -/

namespace Extensions.Rectangle
open Finset Matrix
noncomputable section

variable {I m n : Type*} [LinearOrder I] [Fintype I] [Fintype m] [Fintype n]
  [DecidableEq m] [DecidableEq n]

/-- A choice of rows and columns giving a triangular minor outside a set
of block indices whose total area is paid for by the loss matrix. -/
theorem select_triangle (row : I → Finset m) (col : I → Finset n)
    (hr : ∀ i, (row i).Nonempty)
    (rd : (Set.univ : Set I).PairwiseDisjoint row)
    (cd : (Set.univ : Set I).PairwiseDisjoint col)
    (ord : Monotone fun i => (row i).card) (loss : m → n → ℕ) :
    ∃ S : Finset I,
      (∑ i ∈ univ \ S, (row i).card * (col i).card) ≤ ∑ u, ∑ v, loss u v ∧
      ∃ (r : S → m) (c : S → n),
        (∀ i : S, r i ∈ row i.val) ∧ (∀ i : S, c i ∈ col i.val) ∧ ∀ i j : S, j ≤ i → loss (r i) (c j) = 0 := by
  classical
  choose r hmem hmin using fun i => exists_min_image (row i) (fun u => ∑ v, loss u v) (hr i)
  let score := fun v => ∑ i, (row i).card * loss (r i) v
  have total : (∑ v, score v) ≤ ∑ u, ∑ v, loss u v := by
    unfold score
    rw [sum_comm]
    refine le_trans (b := ∑ i, ∑ u ∈ row i, ∑ v, loss u v) (sum_le_sum ?_) ?_
    · intro i _
      rw [← mul_sum]
      have h := sum_le_sum (s := row i) (fun u hu => hmin i u hu)
      simpa only [sum_const, smul_eq_mul] using h
    · have h : (↑(univ : Finset I) : Set I).PairwiseDisjoint row := by simpa using rd
      rw [← sum_biUnion h]
      exact sum_le_sum_of_subset (subset_univ _)
  let S := univ.filter (fun j => ∃ v ∈ col j, ∀ i, j ≤ i → loss (r i) v = 0)
  have pay : ∀ j ∈ univ \ S, (row j).card * (col j).card ≤ ∑ v ∈ col j, score v := by
    intro j hj
    have no := (mem_sdiff.mp hj).2
    have b : ∀ v ∈ col j, (row j).card ≤ score v := by
      intro v hv
      have fail : ¬∀ i, j ≤ i → loss (r i) v = 0 :=
        fun all => no (mem_filter.mpr ⟨mem_univ _,v,hv,all⟩)
      push Not at fail
      obtain ⟨i,hij,hi⟩ := fail
      have ht : (row i).card ≤ (row i).card * loss (r i) v := by
        simpa using Nat.mul_le_mul_left (row i).card (Nat.one_le_iff_ne_zero.mpr hi)
      exact (ord hij).trans (ht.trans (single_le_sum (f := fun l => (row l).card * loss (r l) v)
        (fun _ _ => Nat.zero_le _) (mem_univ i)))
    rw [mul_comm]
    simpa only [sum_const, smul_eq_mul] using sum_le_sum b
  refine ⟨S, ?_, ?_⟩
  · have dis : (↑(univ \ S) : Set I).PairwiseDisjoint col := cd.subset (Set.subset_univ _)
    apply le_trans (sum_le_sum pay)
    rw [← sum_biUnion dis]
    exact (sum_le_sum_of_subset (subset_univ _)).trans total
  have pick : ∀ j : S, ∃ v ∈ col j.val, ∀ i, j.val ≤ i → loss (r i) v = 0 :=
    fun j => (mem_filter.mp j.property).2
  choose c hc hzero using pick
  exact ⟨fun i => r i.val,c,fun i => hmem i.val,hc,fun i j h => hzero j i.val h⟩

omit [Fintype I] [DecidableEq m] [DecidableEq n] [Fintype m] in
/-- Over any nontrivial residue ring, upper triangularity with diagonal
one certifies a nonzero real minor of the original integral matrix. -/
theorem lift_rank (Z : Matrix m n ℤ) {L : Type*} [CommRing L] [Nontrivial L]
    (φ : ℤ →+* L) (S : Finset I) (r : S → m) (c : S → n)
    (diag : ∀ i : S, φ (Z (r i) (c i)) = 1)
    (low : ∀ i j : S, j < i → φ (Z (r i) (c j)) = 0) :
    S.card ≤ (Z.map (Int.castRingHom ℝ)).rank := by
  let B := Z.submatrix r c
  have upper : (φ.mapMatrix B).IsUpperTriangular := fun i j h => low i j h
  have d : φ B.det = 1 := by
    rw [RingHom.map_det, det_of_isUpperTriangular upper]
    exact prod_eq_one fun i _ => diag i
  have nz : B.det ≠ 0 := by
    intro he
    rw [he,map_zero] at d
    exact zero_ne_one d
  let R := Int.castRingHom ℝ
  have dn : (R.mapMatrix B).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact Int.cast_ne_zero.mpr nz
  have le := rank_submatrix_le (Z.map R) r c
  change (R.mapMatrix B).rank ≤ _ at le
  rw [rank_of_det_ne_zero dn,Fintype.card_coe] at le
  exact le

/-- A rank lower bound from arbitrary nonnegative integer losses.
Only the entries on and below the diagonal of blocks are constrained. -/
theorem residue_lower (row : I → Finset m) (col : I → Finset n)
    (hr : ∀ i, (row i).Nonempty)
    (rd : (Set.univ : Set I).PairwiseDisjoint row)
    (cd : (Set.univ : Set I).PairwiseDisjoint col)
    (ord : Monotone fun i => (row i).card) (loss : m → n → ℕ)
    (Z : Matrix m n ℤ) {L : Type*} [CommRing L] [Nontrivial L] (φ : ℤ →+* L)
    (honest : ∀ i j, j ≤ i → ∀ u ∈ row i, ∀ v ∈ col j, loss u v = 0 →
                          φ (Z u v) = if i = j then 1 else 0) :
    ∃ S : Finset I, S.card ≤ (Z.map (Int.castRingHom ℝ)).rank ∧
      (∑ i ∈ univ \ S, (row i).card * (col i).card) ≤ ∑ u, ∑ v, loss u v := by
  obtain ⟨S,paid,r,c,hr',hc',hz⟩ := select_triangle row col hr rd cd ord loss
  refine ⟨S, lift_rank Z φ S r c ?_ ?_, paid⟩
  · intro i
    simpa using honest i.val i.val le_rfl _ (hr' i) _ (hc' i) (hz i i le_rfl)
  · intro i j h
    have ne : i.val ≠ j.val := ne_of_gt h
    simpa only [if_neg ne] using honest i.val j.val h.le _ (hr' i) _ (hc' j) (hz i j h.le)

def cell (row : I → Finset m) (col : I → Finset n) (i : I) (u : m) (v : n) : ℤ :=
  if u ∈ row i ∧ v ∈ col i then 1 else 0

def blocks (row : I → Finset m) (col : I → Finset n) (S : Finset I) : Matrix m n ℤ :=
  Matrix.of fun u v => ∑ i ∈ S, cell row col i u v

def cost (Y Z : Matrix m n ℤ) := ∑ u, ∑ v, (Y u v - Z u v).natAbs ^ 2

omit [Fintype I] [Fintype m] [Fintype n] in
private lemma unit_cell (row : I → Finset m) (col : I → Finset n)
    (rd : (Set.univ : Set I).PairwiseDisjoint row)
    (S : Finset I) (i : I) {u : m} {v : n} (hu : u ∈ row i) :
    blocks row col S u v = if i ∈ S ∧ v ∈ col i then 1 else 0 := by
  simp only [blocks, Matrix.of_apply]
  have z : ∀ a ∈ S, a ≠ i → cell row col a u v = 0 := by
    intro a _ ne
    have d := rd (Set.mem_univ a) (Set.mem_univ i) ne
    have h : u ∉ row a := fun x => disjoint_left.mp d x hu
    simp [cell,h]
  by_cases hi : i ∈ S
  · rw [sum_eq_single_of_mem i hi z]
    simp [cell,hu,hi]
  rw [sum_eq_zero (fun a ha => z a ha (fun e => hi (e ▸ ha)))]
  simp [hi]

omit [LinearOrder I] [Fintype I] [Fintype m] in
/-- Keeping any set of rectangles gives a product through that many columns. -/
theorem rank_blocks (row : I → Finset m) (col : I → Finset n) (S : Finset I) :
    ((blocks row col S).map (Int.castRingHom ℝ)).rank ≤ S.card := by
  let L : Matrix m S ℝ := Matrix.of fun u i => if u ∈ row i.val then 1 else 0
  let R : Matrix S n ℝ := Matrix.of fun i v => if v ∈ col i.val then 1 else 0
  have fac : (blocks row col S).map (Int.castRingHom ℝ) = L * R := by
    ext u v
    rw [Matrix.map_apply, Matrix.mul_apply]
    simp only [blocks, Matrix.of_apply, map_sum]
    rw [← sum_attach S]
    apply sum_congr rfl
    intro i _
    simp only [cell,L,R,Matrix.of_apply]
    split_ifs <;> simp_all
  rw [fac]
  have le := (rank_mul_le_left L R).trans (rank_le_card_width L)
  simpa using le

omit [Fintype m] [Fintype n] in
private lemma residual (row : I → Finset m) (col : I → Finset n)
    (rd : (Set.univ : Set I).PairwiseDisjoint row)
    (S : Finset I) (u : m) (v : n) :
    ((blocks row col univ u v - blocks row col S u v).natAbs ^ 2 : ℤ)
    = ∑ i ∈ univ \ S, cell row col i u v := by
  have e : blocks row col univ u v - blocks row col S u v = blocks row col (univ \ S) u v := by
    simp only [blocks, Matrix.of_apply, sub_eq_iff_eq_add]
    exact (sum_sdiff (subset_univ S)).symm
  rw [e]
  change ((blocks row col (univ \ S) u v).natAbs ^ 2 : ℤ) = blocks row col (univ \ S) u v
  by_cases h : ∃ i, u ∈ row i
  · obtain ⟨i,hi⟩ := h
    rw [unit_cell row col rd _ i hi]
    split <;> simp
  have z : blocks row col (univ \ S) u v = 0 := by
    apply sum_eq_zero
    intro i _
    simp [cell,show u ∉ row i from fun hu => h ⟨i,hu⟩]
  rw [z]
  simp

omit [LinearOrder I] [Fintype I] in
private lemma cell_area (row : I → Finset m) (col : I → Finset n) (i : I) :
    (∑ u, ∑ v, cell row col i u v) = ((row i).card:ℤ) * (col i).card := by
  have f : ∀ u, (∑ v, cell row col i u v) = if u ∈ row i then ((col i).card:ℤ) else 0 := by
    intro u
    by_cases h : u ∈ row i
    · simp [cell,h]
    · simp [cell,h]
  simp_rw [f]
  simp

/-- At the matching upper bound, the squared error is precisely the sum
of the omitted block areas. -/
theorem truncation_cost (row : I → Finset m) (col : I → Finset n)
    (rd : (Set.univ : Set I).PairwiseDisjoint row) (S : Finset I) :
    cost (blocks row col univ) (blocks row col S) =
      ∑ i ∈ univ \ S, (row i).card * (col i).card := by
  unfold cost
  apply Int.ofNat_inj.mp
  simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_mul]
  simp_rw [residual row col rd S]
  calc
    _ = ∑ u, ∑ i ∈ univ \ S, ∑ v, cell row col i u v := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i ∈ univ \ S, ∑ u, ∑ v, cell row col i u v := sum_comm
    _ = _ := sum_congr rfl fun i _ => cell_area row col i

/-- Uniform in the modulus, including composite moduli. Rank is real
rank. Cost is the exact sum of squares in the integers. -/
theorem integer_lower (row : I → Finset m) (col : I → Finset n)
    (hr : ∀ i, (row i).Nonempty)
    (rd : (Set.univ : Set I).PairwiseDisjoint row)
    (cd : (Set.univ : Set I).PairwiseDisjoint col)
    (ord : Monotone fun i => (row i).card)
    (d : ℕ) (hd : 1 < d) (Z G : Matrix m n ℤ) :
    ∃ S : Finset I, S.card ≤ (Z.map (Int.castRingHom ℝ)).rank ∧
      (∑ i ∈ univ \ S, (row i).card * (col i).card) ≤
          cost (blocks row col univ) (Z + (d:ℤ) • G) := by
  have : Fact (1 < d) := ⟨hd⟩
  let φ := Int.castRingHom (ZMod d)
  let Y := blocks row col univ
  let X := Z + (d:ℤ) • G
  let loss := fun u v => (Y u v - X u v).natAbs ^ 2
  apply residue_lower row col hr rd cd ord loss Z φ
  intro i j _ u hu v hv hz
  have eq : Y u v = X u v := by
    simp only [loss, pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0), Int.natAbs_eq_zero, sub_eq_zero] at hz
    exact hz
  have e : φ (X u v) = φ (Z u v) := by
    simp [X,φ]
  rw [← e, ← eq]
  unfold Y
  rw [unit_cell row col rd _ i hu]
  by_cases h : i = j
  · subst j
    simp [hv]
  have no : v ∉ col i := fun hi => disjoint_left.mp (cd (Set.mem_univ _) (Set.mem_univ _) h) hi hv
  simp [no,h]

/-- Exact error/rank tradeoff with an unrestricted d-divisible correction.
The right side is a finite block-selection problem and involves no matrices. -/
theorem integer_optimum (row : I → Finset m) (col : I → Finset n)
    (hr : ∀ i, (row i).Nonempty)
    (rd : (Set.univ : Set I).PairwiseDisjoint row)
    (cd : (Set.univ : Set I).PairwiseDisjoint col)
    (ord : Monotone fun i => (row i).card) (d : ℕ) (hd : 1 < d)
    (R budget : ℕ) :
    (∃ Z G : Matrix m n ℤ, (Z.map (Int.castRingHom ℝ)).rank ≤ R ∧
        cost (blocks row col univ) (Z + (d:ℤ) • G) ≤ budget) ↔
    (∃ S : Finset I, S.card ≤ R ∧
        (∑ i ∈ univ \ S, (row i).card * (col i).card) ≤ budget) := by
  constructor
  · rintro ⟨Z,G,hz,hg⟩
    obtain ⟨S,hs,paid⟩ := integer_lower row col hr rd cd ord d hd Z G
    exact ⟨S,hs.trans hz,paid.trans hg⟩
  rintro ⟨S,hs,paid⟩
  refine ⟨blocks row col S,0,(rank_blocks row col S).trans hs,?_⟩
  rw [smul_zero,add_zero,truncation_cost row col rd S]
  exact paid

end
end Extensions.Rectangle

namespace Extensions.Rectangle
open Finset Matrix
noncomputable section

variable {I m n : Type*} [Fintype I] [Fintype m] [Fintype n]
  [DecidableEq m] [DecidableEq n]

/-- Selection of the largest areas, allowing ties and oversize rank budgets. -/
def Top (w : I → ℕ) (R : ℕ) (S : Finset I) : Prop :=
  S.card = min R (Fintype.card I) ∧ ∀ i ∈ S, ∀ j ∉ S, w j ≤ w i

theorem top_exists (w : I → ℕ) (R : ℕ) : ∃ S, Top w R S := by
  classical
  let k := min R (Fintype.card I)
  let A := powersetCard k (univ : Finset I)
  have ex : A.Nonempty := powersetCard_nonempty.mpr (by rw [card_univ]; exact min_le_right _ _)
  obtain ⟨S,hS,best⟩ := exists_max_image A (fun T => ∑ i ∈ T, w i) ex
  have sz := (mem_powersetCard.mp hS).2
  refine ⟨S,sz,?_⟩
  intro i hi j hj
  have h : j ∉ S.erase i := fun e => hj (mem_erase.mp e).2
  have hm : insert j (S.erase i) ∈ A := by
    refine mem_powersetCard.mpr ⟨subset_univ _,?_⟩
    rw [card_insert_of_notMem h,card_erase_of_mem hi]
    have := card_pos.mpr (show S.Nonempty from ⟨_,hi⟩)
    omega
  have b := best _ hm
  rw [sum_insert h,← add_sum_erase _ _ hi] at b
  omega

theorem top_max {w : I → ℕ} {R : ℕ} {S : Finset I} (h : Top w R S)
    (T : Finset I) (ht : T.card ≤ R) : ∑ j ∈ T, w j ≤ ∑ i ∈ S, w i := by
  classical
  have sz : (T \ S).card ≤ (S \ T).card := card_sdiff_le_card_sdiff_iff.mpr
    (by rw [h.1]; exact le_min ht (card_le_univ _))
  have b : ∑ j ∈ T \ S, w j ≤ ∑ i ∈ S \ T, w i := by
    rcases (T \ S).eq_empty_or_nonempty with z|ne
    · simp [z]
    obtain ⟨j,hj,big⟩ := exists_max_image _ w ne
    calc
      _ ≤ ∑ _ ∈ T \ S, w j := sum_le_sum big
      _ ≤ ∑ _ ∈ S \ T, w j := by simp only [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ sz
      _ ≤ _ := sum_le_sum fun i hi => h.2 i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).2
  have a := sum_sdiff (f := w) (show T ∩ S ⊆ T from inter_subset_left)
  have c := sum_sdiff (f := w) (show T ∩ S ⊆ S from inter_subset_right)
  have x : T \ (T ∩ S) = T \ S := by ext; simp
  have y : S \ (T ∩ S) = S \ T := by ext; simp
  rw [x] at a
  rw [y] at c
  omega

omit [Fintype m] [DecidableEq m] in
private lemma choose_order (row : I → Finset m) :
    ∃ o : LinearOrder I, @Monotone I ℕ o.toPartialOrder.toPreorder _ (fun i => (row i).card) := by
  let g := fun i => toLex ((row i).card, Fintype.equivFin I i)
  have inj : Function.Injective g := fun _ _ e =>
    (Fintype.equivFin I).injective (congrArg (fun z => (ofLex z).2) e)
  exact ⟨LinearOrder.lift' g inj,fun {i j} h => Prod.Lex.monotone_fst (g i) (g j) h⟩

/-- No ordering hypothesis on the input. Any set of the largest blocks,
with any tie breaking, attains the exact cost and minimizes over all lifts. -/
theorem largest_integer (row : I → Finset m) (col : I → Finset n)
    (hr : ∀ i, (row i).Nonempty)
    (rd : (Set.univ : Set I).PairwiseDisjoint row)
    (cd : (Set.univ : Set I).PairwiseDisjoint col)
    (d : ℕ) (hd : 1 < d) (R : ℕ) (S : Finset I)
    (hs : Top (fun i => (row i).card * (col i).card) R S) :
    ((blocks row col S).map (Int.castRingHom ℝ)).rank ≤ R ∧
    cost (blocks row col univ) (blocks row col S) =
      (∑ i, (row i).card * (col i).card) - ∑ i ∈ S, (row i).card * (col i).card ∧
    ∀ Z G : Matrix m n ℤ, (Z.map (Int.castRingHom ℝ)).rank ≤ R →
      cost (blocks row col univ) (blocks row col S) ≤
        cost (blocks row col univ) (Z + (d:ℤ) • G) := by
  obtain ⟨ord,mono⟩ := choose_order row
  let w := fun i => (row i).card * (col i).card
  have eq := truncation_cost row col rd S
  have bal (T : Finset I) := sum_sdiff (f := w) (subset_univ T)
  refine ⟨(rank_blocks row col S).trans (hs.1.le.trans (min_le_left _ _)),?_,?_⟩
  · rw [eq]
    exact Nat.eq_sub_of_add_eq (bal S)
  intro Z G hz
  obtain ⟨T,ht,paid⟩ := integer_lower row col hr rd cd mono d hd Z G
  rw [eq]
  refine le_trans ?_ paid
  have comp : T.sum w ≤ S.sum w := top_max hs T (ht.trans hz)
  change (univ \ S).sum w ≤ (univ \ T).sum w
  exact Nat.le_of_add_le_add_right ((bal S).le.trans
    ((bal T).ge.trans (Nat.add_le_add_left comp _)))

variable {K : Type*} [Field K] [DecidableEq K]

def hamming (Y Z : Matrix m n K) := ∑ u, ∑ v, if Y u v = Z u v then (0:ℕ) else 1

omit [DecidableEq K] [Fintype I] [Fintype m] in
private lemma rank_over (row : I → Finset m) (col : I → Finset n) (S : Finset I) :
    ((blocks row col S).map (Int.castRingHom K)).rank ≤ S.card := by
  let L : Matrix m S K := Matrix.of fun u i => if u ∈ row i.val then 1 else 0
  let R : Matrix S n K := Matrix.of fun i v => if v ∈ col i.val then 1 else 0
  have fac : (blocks row col S).map (Int.castRingHom K) = L * R := by
    ext u v
    rw [Matrix.map_apply, Matrix.mul_apply]
    simp only [blocks, Matrix.of_apply, map_sum]
    rw [← sum_attach S]
    apply sum_congr rfl
    intro i _
    simp only [cell,L,R,Matrix.of_apply]
    split_ifs <;> simp_all
  rw [fac]
  have le := (rank_mul_le_left L R).trans (rank_le_card_width L)
  simpa using le

/-- Rigidity over any field, measured by number of changed entries. -/
theorem largest_hamming (K : Type*) [Field K] [DecidableEq K]
    (row : I → Finset m) (col : I → Finset n)
    (hr : ∀ i, (row i).Nonempty)
    (rd : (Set.univ : Set I).PairwiseDisjoint row)
    (cd : (Set.univ : Set I).PairwiseDisjoint col)
    (R : ℕ) (S : Finset I) (hs : Top (fun i => (row i).card * (col i).card) R S) :
    let Y := (blocks row col univ).map (Int.castRingHom K)
    let X := (blocks row col S).map (Int.castRingHom K)
    X.rank ≤ R ∧
    hamming Y X = (∑ i, (row i).card * (col i).card) - ∑ i ∈ S, (row i).card * (col i).card ∧
    ∀ Z : Matrix m n K, Z.rank ≤ R → hamming Y X ≤ hamming Y Z := by
  intro Y X
  obtain ⟨ord,mono⟩ := choose_order row
  let w := fun i => (row i).card * (col i).card
  have bal (T : Finset I) := sum_sdiff (f := w) (subset_univ T)
  have pay : hamming Y X = (univ \ S).sum w := by
    rw [← truncation_cost row col rd S]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    by_cases h : ∃ i, u ∈ row i
    · obtain ⟨i,hi⟩ := h
      simp only [Y,X,Matrix.map_apply,unit_cell row col rd _ i hi]
      split_ifs <;> simp_all
    have z (T : Finset I) : blocks row col T u v = 0 := by
      apply sum_eq_zero
      intro i _
      simp [cell,show u ∉ row i from fun hu => h ⟨i,hu⟩]
    simp [Y,X,z]
  refine ⟨(rank_over row col S).trans (hs.1.le.trans (min_le_left _ _)),
    pay.trans (Nat.eq_sub_of_add_eq (bal S)),?_⟩
  intro Z hz
  let loss := fun u v => if Y u v = Z u v then (0:ℕ) else 1
  obtain ⟨T,paid,r,c,hrow,hcol,good⟩ := select_triangle row col hr rd cd mono loss
  have cells (i j : T) (lt : j ≤ i) :
      Z (r i) (c j) = if i = j then 1 else 0 := by
    have h := good i j lt
    have eq : Y (r i) (c j) = Z (r i) (c j) := by
      by_contra ne
      simp [loss,ne] at h
    rw [← eq]
    simp only [Y,Matrix.map_apply,unit_cell row col rd _ i.val (hrow i)]
    by_cases e : i = j
    · subst j
      simp [hcol]
    have no : c j ∉ col i.val := fun hc =>
      disjoint_left.mp (cd (Set.mem_univ _) (Set.mem_univ _) (fun a => e (Subtype.ext a))) hc (hcol j)
    simp [e,no]
  have tri : (Z.submatrix r c).IsUpperTriangular := by
    intro i j h
    change j < i at h
    rw [submatrix_apply,cells i j h.le,if_neg (ne_of_gt h)]
  have d : (Z.submatrix r c).det = 1 := by
    rw [det_of_isUpperTriangular tri]
    exact prod_eq_one fun i _ => by simp [cells i i le_rfl]
  have le := rank_submatrix_le Z r c
  rw [rank_of_det_ne_zero (show (Z.submatrix r c).det ≠ 0 by rw [d]; exact one_ne_zero),
      Fintype.card_coe] at le
  have comp : T.sum w ≤ S.sum w := top_max hs T (le.trans hz)
  rw [pay]
  exact le_trans (Nat.le_of_add_le_add_right ((bal S).le.trans
    ((bal T).ge.trans (Nat.add_le_add_left comp _)))) paid

/-- Transfer a family of square lower bounds to a weighted matrix.
Each coordinate has a budget and may occur in multiple tests. -/
theorem weighted_tests [DecidableEq I] {T : Type*} [Fintype T]
    (p : I → ℝ) (cost : I → I → ℝ) (S : T → Finset I)
    (w lower : T → ℝ) (hp : ∀ i, 0 < p i)
    (hn : ∀ i j, 0 ≤ cost i j) (hw : ∀ t, 0 ≤ w t)
    (pay : ∀ i, ∑ t, (if i ∈ S t then w t else 0) ≤ p i)
    (bound : ∀ t, lower t ≤ ∑ i ∈ S t, ∑ j ∈ S t,
                     cost i j / Real.sqrt (p i*p j)) :
    ∑ t, w t * lower t ≤ ∑ i, ∑ j, cost i j := by
  classical
  let z := fun i j => cost i j / Real.sqrt (p i*p j)
  let a := fun t i j => if i ∈ S t ∧ j ∈ S t then w t else 0
  have move (t : T) : w t * (∑ i ∈ S t, ∑ j ∈ S t, z i j) =
      ∑ i, ∑ j, a t i j * z i j := by
    have e (i : I) : ∑ j, a t i j*z i j =
        if i ∈ S t then w t * (∑ j ∈ S t, z i j) else 0 := by
      by_cases h : i ∈ S t
      · simp only [a,h,true_and,if_true,ite_mul,zero_mul,← sum_filter,
          filter_mem_eq_inter,univ_inter,mul_sum]
      simp [a,h]
    simp only [e,← sum_filter,filter_mem_eq_inter,univ_inter,mul_sum]
  have budget (i j : I) : (∑ t, a t i j) ≤ Real.sqrt (p i*p j) := by
    have both : (∑ t, a t i j) ≤ min (p i) (p j) := by
      apply le_min
      · refine (sum_le_sum ?_).trans (pay i)
        intro t _
        unfold a
        split_ifs <;> first | exact le_rfl | exact hw t | tauto
      refine (sum_le_sum ?_).trans (pay j)
      intro t _
      unfold a
      split_ifs <;> first | exact le_rfl | exact hw t | tauto
    apply both.trans
    have n := le_min (hp i).le (hp j).le
    apply (Real.le_sqrt n (mul_nonneg (hp i).le (hp j).le)).mpr
    rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) n (hp i).le
  calc
    _ ≤ ∑ t, w t * (∑ i ∈ S t, ∑ j ∈ S t, z i j) :=
      sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (bound t) (hw t)
    _ ≤ _ := by
      simp_rw [move]
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      rw [sum_comm]
      apply sum_le_sum
      intro j _
      rw [← sum_mul]
      have h := Real.sqrt_pos.mpr (mul_pos (hp i) (hp j))
      exact (mul_le_mul_of_nonneg_right (budget i j) (div_nonneg (hn i j) h.le)).trans_eq
        (mul_div_cancel₀ _ h.ne')

end
end Extensions.Rectangle
