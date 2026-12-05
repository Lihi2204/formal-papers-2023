module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "A Note on Property
   Testing of the Binary Rank", arXiv:2301.04406, https://arxiv.org/abs/2301.04406. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04406.Defs

import Mathlib.Combinatorics.SetFamily.HarrisKleitman
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-!
# Sections 2–3: Factorization, Distinct Rows/Columns, and Sgall's Bound

Formalizes Sections 2 and 3 of Nader H. Bshouty, *"A Note on Property Testing of the Binary Rank"*
(`arXiv:2301.04406`):

- **Lemma 1 (`\label{DDD}`, `main.tex:180-194`)**: `hasSBinaryRankLe_iff_exists_mul` and
  `isLeast_sBinaryRank_mul` — factorization characterization of `s`-binary rank via
  `(0, 1)`-matrices `N, L` with `P = N * L`.
- **Lemma 2 (`\label{drc}`, `main.tex:197-202`)**: `rowCount_mul_le` and `colCount_mul_le` —
  `r(N * L) ≤ r(N)` and `c(N * L) ≤ c(L)`.
- **Lemma 3 (`\label{ngivesn}`, `main.tex:208-215`)**:
  `not_isNewRow_insert_iff_not_isNewCol_insert` — equivalence of new row and new column extensions.
- **Lemma 6 (`\label{kkeeyy}`, `main.tex:230-232`, Sgall 1999)**: `sgall_cross_inter_card_mul_le` —
  proved directly from Mathlib's Harris–Kleitman inequality (`IsLowerSet.le_card_inter_finset`).
- **Lemma 4 (`\label{rank}`, `main.tex:220-223`)**: `rowCount_mul_colCount_le` —
  `r(M) * c(M) ≤ \binom{d}{\le s} * 2 ^ d` for any `(0, 1)`-matrix `M` of `s`-binary rank at most
  `d`.
- **Lemma 5 (`\label{Eq}`, `main.tex:224-226`)**:
  `exists_matrix_sBinaryRank_eq_and_rowCount_mul_colCount_eq` — sharpness construction achieving
  equality `r(M') * c(M') = \binom{d}{\le s} * 2 ^ d` with `sBinaryRank M' s = d`.
-/

public section

namespace Papers.arxiv_2301_04406

open scoped Matrix

/-! ### Section 2: Factorization, row/column counts, and extension equivalence -/

section PreliminaryLemmas

variable {m n k R : Type*}

/-- **Lemma 1 (`\label{DDD}`, `main.tex:180-194`)**, threshold form: a `(0, 1)`-matrix
`M : Matrix m n ℕ` has `s`-binary rank at most `d` iff there exist `(0, 1)`-matrices
`N : Matrix m (Fin d) ℕ` and `L : Matrix (Fin d) n ℕ` such that for `P = N * L`,
`M i j = 0 ↔ P i j = 0` and `P i j ≤ s` for all `i, j`. -/
theorem hasSBinaryRankLe_iff_exists_mul {M : Matrix m n ℕ} (hM : IsZeroOne M) (s d : ℕ) :
    HasSBinaryRankLe M s d ↔
      ∃ (N : Matrix m (Fin d) ℕ) (L : Matrix (Fin d) n ℕ),
        IsZeroOne N ∧ IsZeroOne L ∧
          (∀ i j, M i j = 0 ↔ (N * L) i j = 0) ∧ (∀ i j, (N * L) i j ≤ s) := by
  classical
  rw [hasSBinaryRankLe_iff]
  constructor
  · rintro ⟨A, B, hC⟩
    obtain ⟨hmono, hcov⟩ := isSBinaryCover_iff.mp hC
    let N : Matrix m (Fin d) ℕ := Matrix.of fun i l ↦ if i ∈ A l then 1 else 0
    let L : Matrix (Fin d) n ℕ := Matrix.of fun l j ↦ if j ∈ B l then 1 else 0
    have hNL : ∀ i j, (N * L) i j = ({l : Fin d | i ∈ A l ∧ j ∈ B l} : Set (Fin d)).ncard := by
      intro i j
      rw [Matrix.mul_apply, Set.ncard_eq_toFinset_card']
      have hterm : ∀ l : Fin d, N i l * L l j = if i ∈ A l ∧ j ∈ B l then 1 else 0 := by
        intro l
        simp only [N, L, Matrix.of_apply]
        by_cases hi : i ∈ A l <;> by_cases hj : j ∈ B l <;> simp [hi, hj]
      simp_rw [hterm]
      rw [← Finset.card_filter]
      congr 1
      ext l
      simp
    refine ⟨N, L, isZeroOne_iff.mpr fun i l ↦ by simp only [N, Matrix.of_apply]; split_ifs <;> simp,
      isZeroOne_iff.mpr fun l j ↦ by simp only [L, Matrix.of_apply]; split_ifs <;> simp, ?_, ?_⟩
    · intro i j
      rw [hNL i j]
      rcases hM.apply i j with h0 | h1
      · rw [h0]
        simp only [true_iff]
        have hemp : ({l : Fin d | i ∈ A l ∧ j ∈ B l} : Set (Fin d)) = ∅ := by
          ext l
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hi, hj⟩
          have h1 := hmono l i j hi hj
          omega
        rw [hemp, Set.ncard_empty]
      · rw [h1]
        have hge := (hcov i j h1).1
        omega
    · intro i j
      rw [hNL i j]
      rcases hM.apply i j with h0 | h1
      · have hemp : ({l : Fin d | i ∈ A l ∧ j ∈ B l} : Set (Fin d)) = ∅ := by
          ext l
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hi, hj⟩
          have h1 := hmono l i j hi hj
          omega
        rw [hemp, Set.ncard_empty]
        exact Nat.zero_le s
      · exact (hcov i j h1).2
  · rintro ⟨N, L, hN, hL, hzero, hle⟩
    let A : Fin d → Set m := fun l ↦ {i | N i l = 1}
    let B : Fin d → Set n := fun l ↦ {j | L l j = 1}
    have hNL : ∀ i j, (N * L) i j = ({l : Fin d | i ∈ A l ∧ j ∈ B l} : Set (Fin d)).ncard := by
      intro i j
      rw [Matrix.mul_apply, Set.ncard_eq_toFinset_card']
      have hterm : ∀ l : Fin d, N i l * L l j = if i ∈ A l ∧ j ∈ B l then 1 else 0 := by
        intro l
        rcases hN.apply i l with hN0 | hN1 <;> rcases hL.apply l j with hL0 | hL1 <;>
          simp_all [A, B]
      simp_rw [hterm]
      rw [← Finset.card_filter]
      congr 1
      ext l
      simp
    refine ⟨A, B, isSBinaryCover_iff.mpr ⟨?_, ?_⟩⟩
    · intro l i j hi hj
      have hpos : 0 < (N * L) i j := by
        rw [hNL i j]
        have hne : ({l : Fin d | i ∈ A l ∧ j ∈ B l} : Set (Fin d)).Nonempty := ⟨l, hi, hj⟩
        exact (Set.ncard_pos (Set.toFinite _)).mpr hne
      rcases hM.apply i j with h0 | h1
      · have := (hzero i j).mp h0; omega
      · exact h1
    · intro i j h1
      rw [← hNL i j]
      have hne : (N * L) i j ≠ 0 := by
        intro h0
        have := (hzero i j).mpr h0
        omega
      exact ⟨Nat.one_le_iff_ne_zero.mpr hne, hle i j⟩

/-- **Lemma 1 (`\label{DDD}`, `main.tex:180-194`)**: for any finite `(0, 1)`-matrix `M` and `1 ≤ s`,
`sBinaryRank M s` is the minimal `d` admitting a `(0, 1)`-factorization `P = N * L` with the same
zero pattern as `M` and all entries at most `s`. -/
theorem isLeast_sBinaryRank_mul [Finite m] {M : Matrix m n ℕ} (hM : IsZeroOne M)
    {s : ℕ} (hs : 1 ≤ s) :
    IsLeast {d : ℕ | ∃ (N : Matrix m (Fin d) ℕ) (L : Matrix (Fin d) n ℕ),
      IsZeroOne N ∧ IsZeroOne L ∧
        (∀ i j, M i j = 0 ↔ (N * L) i j = 0) ∧ (∀ i j, (N * L) i j ≤ s)} (sBinaryRank M s) := by
  have hset : {d : ℕ | HasSBinaryRankLe M s d} =
      {d : ℕ | ∃ (N : Matrix m (Fin d) ℕ) (L : Matrix (Fin d) n ℕ),
        IsZeroOne N ∧ IsZeroOne L ∧
          (∀ i j, M i j = 0 ↔ (N * L) i j = 0) ∧ (∀ i j, (N * L) i j ≤ s)} := by
    ext d
    exact hasSBinaryRankLe_iff_exists_mul hM s d
  rw [← hset]
  exact isLeast_sBinaryRank M hs

/-- **Lemma 2 (`\label{drc}`, `main.tex:197-202`)**, row bound: for `P = N * L`,
`r(P) ≤ r(N)`. -/
theorem rowCount_mul_le [Finite m] [Fintype k] [NonUnitalNonAssocSemiring R]
    (N : Matrix m k R) (L : Matrix k n R) :
    rowCount (N * L) ≤ rowCount N := by
  rw [rowCount_eq_ncard_range, rowCount_eq_ncard_range]
  have himg : Set.range (N * L) = (fun r : k → R ↦ Matrix.vecMul r L) '' Set.range N := by
    ext p
    simp only [Set.mem_image]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨N i, ⟨i, rfl⟩, ?_⟩
      ext j
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨i, ?_⟩
      ext j
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
  rw [himg]
  exact Set.ncard_image_le (Set.finite_range N)

/-- **Lemma 2 (`\label{drc}`, `main.tex:197-202`)**, column bound: for `P = N * L`,
`c(P) ≤ c(L)`. -/
theorem colCount_mul_le [Finite n] [Fintype k] [CommSemiring R]
    (N : Matrix m k R) (L : Matrix k n R) :
    colCount (N * L) ≤ colCount L := by
  rw [colCount_eq_rowCount_transpose, Matrix.transpose_mul, colCount_eq_rowCount_transpose]
  exact rowCount_mul_le Lᵀ Nᵀ

/-- **Lemma 3 (`\label{ngivesn}`, `main.tex:208-215`)**: if `M[x, Y]` is not a new row to `M[X, Y]`
and `M[X, y]` is not a new column to `M[X, Y]`, then `M[x, Y ∪ {y}]` is not a new row to
`M[X, Y ∪ {y}]` iff `M[X ∪ {x}, y]` is not a new column to `M[X ∪ {x}, Y]`. -/
theorem not_isNewRow_insert_iff_not_isNewCol_insert [DecidableEq m] [DecidableEq n]
    (M : Matrix m n R) (X : Finset m) (Y : Finset n) (x : m) (y : n)
    (hx : ¬ IsNewRow M X Y x) (hy : ¬ IsNewCol M X Y y) :
    ¬ IsNewRow M X (insert y Y) x ↔ ¬ IsNewCol M (insert x X) Y y := by
  rw [not_isNewRow_iff] at hx ⊢
  rw [not_isNewCol_iff] at hy ⊢
  constructor
  · rintro ⟨x', hx', hrow⟩
    obtain ⟨y', hy', hcol⟩ := hy
    refine ⟨y', hy', fun x'' hx'' ↦ ?_⟩
    rcases Finset.mem_insert.mp hx'' with hx''_eq | hx''X
    · rw [hx''_eq]
      have h1 : M x y = M x' y := hrow y (Finset.mem_insert_self y Y)
      have h2 : M x' y = M x' y' := hcol x' hx'
      have h3 : M x y' = M x' y' := hrow y' (Finset.mem_insert_of_mem hy')
      rw [h1, h2, h3]
    · exact hcol x'' hx''X
  · rintro ⟨y', hy', hcol⟩
    obtain ⟨x', hx', hrow⟩ := hx
    refine ⟨x', hx', fun y'' hy'' ↦ ?_⟩
    rcases Finset.mem_insert.mp hy'' with hy''_eq | hy''Y
    · rw [hy''_eq]
      have h1 : M x y = M x y' := hcol x (Finset.mem_insert_self x X)
      have h2 : M x y' = M x' y' := hrow y' hy'
      have h3 : M x' y = M x' y' := hcol x' (Finset.mem_insert_of_mem hx')
      rw [h1, h2, h3]
    · exact hrow y'' hy''Y

end PreliminaryLemmas

/-! ### Section 3: Sgall's lemma and the sharp bound `r(M) * c(M) ≤ \binom{d}{\le s} * 2 ^ d` -/

section SgallAndRankBounds

/-- Cardinality of the family of subsets of `Fin d` of size at most `s` equals `binomLe d s`. -/
theorem card_filter_card_le_eq_binomLe (d s : ℕ) :
    (Finset.univ.filter fun C : Finset (Fin d) ↦ C.card ≤ s).card = binomLe d s := by
  classical
  have hbi : (Finset.univ.filter fun C : Finset (Fin d) ↦ C.card ≤ s) =
      (Finset.range (s + 1)).biUnion fun i ↦
        Finset.powersetCard i (Finset.univ : Finset (Fin d)) := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨fun h ↦ ⟨C.card, Nat.lt_succ_of_le h, rfl⟩,
      fun ⟨_, hi, hC⟩ ↦ hC ▸ Nat.lt_succ_iff.mp hi⟩
  rw [hbi, Finset.card_biUnion]
  · rw [binomLe_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro C hi hj
    rw [Finset.mem_powersetCard] at hi hj
    exact hij (hi.2.symm.trans hj.2)

/-- **Lemma 6 (`\label{kkeeyy}`, `main.tex:230-232`, Sgall 1999)**: if `𝒜, ℬ ⊆ 2^{[d]}` satisfy
`|A ∩ B| ≤ s` for all `A ∈ 𝒜` and `B ∈ ℬ`, then `|𝒜| * |ℬ| ≤ \binom{d}{\le s} * 2 ^ d`. -/
theorem sgall_cross_inter_card_mul_le {d s : ℕ}
    (𝒜 ℬ : Finset (Finset (Fin d))) (h : ∀ A ∈ 𝒜, ∀ B ∈ ℬ, (A ∩ B).card ≤ s) :
    𝒜.card * ℬ.card ≤ binomLe d s * 2 ^ d := by
  classical
  let 𝒜' : Finset (Finset (Fin d)) := Finset.univ.filter fun C ↦ ∃ A ∈ 𝒜, C ⊆ A
  let ℬ' : Finset (Finset (Fin d)) := Finset.univ.filter fun C ↦ ∃ B ∈ ℬ, C ⊆ B
  have h𝒜_sub : 𝒜 ⊆ 𝒜' := fun A hA ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, hA, Finset.Subset.rfl⟩
  have hℬ_sub : ℬ ⊆ ℬ' := fun B hB ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, B, hB, Finset.Subset.rfl⟩
  have h𝒜_low : IsLowerSet (𝒜' : Set (Finset (Fin d))) := by
    intro C₁ C₂ hle hC₁
    simp only [Finset.mem_coe, 𝒜', Finset.mem_filter, Finset.mem_univ, true_and] at hC₁ ⊢
    obtain ⟨A, hA, hsub⟩ := hC₁
    exact ⟨A, hA, hle.trans hsub⟩
  have hℬ_low : IsLowerSet (ℬ' : Set (Finset (Fin d))) := by
    intro C₁ C₂ hle hC₁
    simp only [Finset.mem_coe, ℬ', Finset.mem_filter, Finset.mem_univ, true_and] at hC₁ ⊢
    obtain ⟨B, hB, hsub⟩ := hC₁
    exact ⟨B, hB, hle.trans hsub⟩
  have hinter_sub : 𝒜' ∩ ℬ' ⊆ Finset.univ.filter fun C : Finset (Fin d) ↦ C.card ≤ s := by
    intro C hC
    simp only [Finset.mem_inter, 𝒜', ℬ', Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
    obtain ⟨⟨A, hA, hCA⟩, ⟨B, hB, hCB⟩⟩ := hC
    exact (Finset.card_le_card (Finset.subset_inter hCA hCB)).trans (h A hA B hB)
  have hhk := h𝒜_low.le_card_inter_finset hℬ_low
  rw [Fintype.card_fin] at hhk
  calc 𝒜.card * ℬ.card
      ≤ 𝒜'.card * ℬ'.card :=
        Nat.mul_le_mul (Finset.card_le_card h𝒜_sub) (Finset.card_le_card hℬ_sub)
    _ ≤ 2 ^ d * (𝒜' ∩ ℬ').card := hhk
    _ ≤ 2 ^ d * (Finset.univ.filter fun C : Finset (Fin d) ↦ C.card ≤ s).card :=
        Nat.mul_le_mul_left _ (Finset.card_le_card hinter_sub)
    _ = binomLe d s * 2 ^ d := by
        rw [card_filter_card_le_eq_binomLe, mul_comm]

/-- Auxiliary bound: if `M` is a `(0, 1)`-matrix with the same zero pattern as `P`, then
`r(M) ≤ r(P)`. -/
private theorem rowCount_le_of_zero_iff {m n : Type*} [Finite m]
    {M P : Matrix m n ℕ} (hM : IsZeroOne M) (hzero : ∀ i j, M i j = 0 ↔ P i j = 0) :
    rowCount M ≤ rowCount P := by
  rw [rowCount_eq_ncard_range, rowCount_eq_ncard_range]
  let f : (n → ℕ) → (n → ℕ) := fun r j ↦ if r j = 0 then 0 else 1
  have himg : Set.range M = f '' Set.range P := by
    ext r
    simp only [Set.mem_image]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨P i, ⟨i, rfl⟩, ?_⟩
      ext j
      simp only [f]
      rcases hM.apply i j with h0 | h1
      · simp [(hzero i j).mp h0, h0]
      · have hne : P i j ≠ 0 := fun hp ↦ by have := (hzero i j).mpr hp; omega
        simp [hne, h1]
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨i, ?_⟩
      ext j
      simp only [f]
      rcases hM.apply i j with h0 | h1
      · simp [(hzero i j).mp h0, h0]
      · have hne : P i j ≠ 0 := fun hp ↦ by have := (hzero i j).mpr hp; omega
        simp [hne, h1]
  rw [himg]
  exact Set.ncard_image_le (Set.finite_range P)

/-- **Lemma 4 (`\label{rank}`, `main.tex:220-223`)**: for any finite `(0, 1)`-matrix `M` admitting
a `d`-rectangle `s`-binary cover, `r(M) * c(M) ≤ \binom{d}{\le s} * 2 ^ d`. -/
theorem rowCount_mul_colCount_le_of_hasSBinaryRankLe {m n : Type*} [Finite m] [Finite n]
    {M : Matrix m n ℕ} (hM : IsZeroOne M) {s d : ℕ} (hRank : HasSBinaryRankLe M s d) :
    rowCount M * colCount M ≤ binomLe d s * 2 ^ d := by
  classical
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  obtain ⟨N, L, hN, hL, hzero, hle⟩ := (hasSBinaryRankLe_iff_exists_mul hM s d).mp hRank
  have hrM : rowCount M ≤ rowCount N :=
    (rowCount_le_of_zero_iff hM hzero).trans (rowCount_mul_le N L)
  have hcM : colCount M ≤ colCount L := by
    have hzeroT : ∀ j i, Mᵀ j i = 0 ↔ (N * L)ᵀ j i = 0 := fun j i ↦ hzero i j
    have h1 : rowCount Mᵀ ≤ rowCount (N * L)ᵀ := rowCount_le_of_zero_iff hM.transpose hzeroT
    rw [rowCount_transpose, rowCount_transpose] at h1
    exact h1.trans (colCount_mul_le N L)
  let rowSupp : m → Finset (Fin d) := fun i ↦ Finset.univ.filter fun k ↦ N i k = 1
  let colSupp : n → Finset (Fin d) := fun j ↦ Finset.univ.filter fun k ↦ L k j = 1
  let 𝒜 : Finset (Finset (Fin d)) := Finset.univ.image rowSupp
  let ℬ : Finset (Finset (Fin d)) := Finset.univ.image colSupp
  have hrN : rowCount N = 𝒜.card := by
    rw [rowCount_eq_ncard_range]
    let rows : Finset (Fin d → ℕ) := Finset.univ.image fun i ↦ N i
    have hrange : Set.range N = (rows : Set (Fin d → ℕ)) := by
      ext r
      simp only [Finset.mem_coe, rows, Finset.mem_image, Finset.mem_univ, true_and]
      exact Set.mem_range
    rw [hrange, Set.ncard_coe_finset]
    let φ : (Fin d → ℕ) → Finset (Fin d) := fun r ↦ Finset.univ.filter fun k ↦ r k = 1
    have h𝒜_eq : 𝒜 = rows.image φ := by
      rw [Finset.image_image]
      rfl
    rw [h𝒜_eq]
    symm
    apply Finset.card_image_of_injOn
    rintro _ h₁ _ h₂ heq
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₁)
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₂)
    ext k
    have hk := Finset.ext_iff.mp heq k
    simp only [φ, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    rcases hN.apply i₁ k with h1 | h1 <;> rcases hN.apply i₂ k with h2 | h2 <;> simp_all
  have hcL : colCount L = ℬ.card := by
    rw [colCount_eq_ncard_range]
    let cols : Finset (Fin d → ℕ) := Finset.univ.image fun j ↦ Lᵀ j
    have hrange : Set.range Lᵀ = (cols : Set (Fin d → ℕ)) := by
      ext c
      simp only [Finset.mem_coe, cols, Finset.mem_image, Finset.mem_univ, true_and]
      exact Set.mem_range
    rw [hrange, Set.ncard_coe_finset]
    let ψ : (Fin d → ℕ) → Finset (Fin d) := fun c ↦ Finset.univ.filter fun k ↦ c k = 1
    have hℬ_eq : ℬ = cols.image ψ := by
      rw [Finset.image_image]
      rfl
    rw [hℬ_eq]
    symm
    apply Finset.card_image_of_injOn
    rintro _ h₁ _ h₂ heq
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₁)
    obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₂)
    ext k
    have hk := Finset.ext_iff.mp heq k
    dsimp only [ψ] at hk
    rw [Finset.mem_filter, Finset.mem_filter] at hk
    simp only [Finset.mem_univ, true_and, Matrix.transpose_apply] at hk
    rcases hL.apply k j₁ with h1 | h1 <;> rcases hL.apply k j₂ with h2 | h2 <;> simp_all
  have hinter : ∀ A ∈ 𝒜, ∀ B ∈ ℬ, (A ∩ B).card ≤ s := by
    intro A hA B hB
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
    have hcard_eq : (rowSupp i ∩ colSupp j).card = (N * L) i j := by
      rw [Matrix.mul_apply]
      have hterm : ∀ k : Fin d, N i k * L k j = if k ∈ rowSupp i ∩ colSupp j then 1 else 0 := by
        intro k
        rcases hN.apply i k with h1 | h1 <;> rcases hL.apply k j with h2 | h2 <;>
          simp_all [rowSupp, colSupp]
      simp_rw [hterm]
      rw [← Finset.card_filter]
      congr 1
      ext k
      simp
    rw [hcard_eq]
    exact hle i j
  calc rowCount M * colCount M
      ≤ rowCount N * colCount L := Nat.mul_le_mul hrM hcM
    _ = 𝒜.card * ℬ.card := by rw [hrN, hcL]
    _ ≤ binomLe d s * 2 ^ d := sgall_cross_inter_card_mul_le 𝒜 ℬ hinter

/-- **Lemma 4 (`\label{rank}`, `main.tex:220-223`)**: for any finite `(0, 1)`-matrix `M` with
`1 ≤ s` and `sBinaryRank M s ≤ d`, `r(M) * c(M) ≤ \binom{d}{\le s} * 2 ^ d`. -/
theorem rowCount_mul_colCount_le {m n : Type*} [Finite m] [Finite n]
    {M : Matrix m n ℕ} (hM : IsZeroOne M) {s d : ℕ} (hs : 1 ≤ s) (hRank : sBinaryRank M s ≤ d) :
    rowCount M * colCount M ≤ binomLe d s * 2 ^ d :=
  rowCount_mul_colCount_le_of_hasSBinaryRankLe hM ((sBinaryRank_le_iff M hs d).mp hRank)

/-- **Lemma 5 (`\label{Eq}`, `main.tex:224-226`)**: for every `d : ℕ` and `1 ≤ s`, there exists a
`(0, 1)`-matrix `M'` of dimension `2 ^ d × \binom{d}{\le s}` whose `s`-binary rank equals `d` and
whose distinct row and column counts satisfy `r(M') * c(M') = \binom{d}{\le s} * 2 ^ d`. -/
theorem exists_matrix_sBinaryRank_eq_and_rowCount_mul_colCount_eq (d : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    ∃ M' : Matrix (Fin (2 ^ d)) (Fin (binomLe d s)) ℕ,
      IsZeroOne M' ∧ sBinaryRank M' s = d ∧ rowCount M' * colCount M' = binomLe d s * 2 ^ d := by
  classical
  let RowT := Finset (Fin d)
  let ColSet : Finset (Finset (Fin d)) := Finset.univ.filter fun B ↦ B.card ≤ s
  let ColT := {B : Finset (Fin d) // B ∈ ColSet}
  let M₀ : Matrix RowT ColT ℕ := Matrix.of fun A B ↦ if (A ∩ B.1).Nonempty then 1 else 0
  have hM₀_zo : IsZeroOne M₀ := isZeroOne_iff.mpr fun A B ↦ by
    simp only [M₀, Matrix.of_apply]
    split_ifs <;> simp
  have hM₀_le : sBinaryRank M₀ s ≤ d := by
    rw [sBinaryRank_le_iff M₀ hs d, hasSBinaryRankLe_iff_exists_mul hM₀_zo]
    let N : Matrix RowT (Fin d) ℕ := Matrix.of fun A k ↦ if k ∈ A then 1 else 0
    let L : Matrix (Fin d) ColT ℕ := Matrix.of fun k B ↦ if k ∈ B.1 then 1 else 0
    have hNL : ∀ A B, (N * L) A B = (A ∩ B.1).card := by
      intro A B
      rw [Matrix.mul_apply]
      have hterm : ∀ k : Fin d, N A k * L k B = if k ∈ A ∩ B.1 then 1 else 0 := by
        intro k
        by_cases hA : k ∈ A <;> by_cases hB : k ∈ B.1
        · have hAB : k ∈ A ∩ B.1 := Finset.mem_inter.mpr ⟨hA, hB⟩
          simp [N, L, hA, hB, hAB]
        · have hAB : k ∉ A ∩ B.1 := fun h ↦ hB (Finset.mem_inter.mp h).2
          simp [N, L, hA, hB, hAB]
        · have hAB : k ∉ A ∩ B.1 := fun h ↦ hA (Finset.mem_inter.mp h).1
          simp [N, L, hA, hB, hAB]
        · have hAB : k ∉ A ∩ B.1 := fun h ↦ hA (Finset.mem_inter.mp h).1
          simp [N, L, hA, hB, hAB]
      simp_rw [hterm]
      rw [← Finset.card_filter]
      congr 1
      ext k
      simp
    refine ⟨N, L,
      isZeroOne_iff.mpr fun A k ↦ by simp only [N, Matrix.of_apply]; split_ifs <;> simp,
      isZeroOne_iff.mpr fun k B ↦ by simp only [L, Matrix.of_apply]; split_ifs <;> simp, ?_, ?_⟩
    · intro A B
      rw [hNL A B]
      simp only [M₀, Matrix.of_apply]
      by_cases hne : (A ∩ B.1).Nonempty
      · simp [hne, Finset.card_ne_zero.mpr hne]
      · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
    · intro A B
      rw [hNL A B]
      have hB : B.1.card ≤ s := (Finset.mem_filter.mp B.2).2
      exact (Finset.card_le_card Finset.inter_subset_right).trans hB
  have hrow_inj : Function.Injective M₀ := by
    intro A₁ A₂ heq
    ext k
    have hk_mem : ({k} : Finset (Fin d)) ∈ ColSet := by
      simp [ColSet, hs]
    have hval := congr_fun heq ⟨{k}, hk_mem⟩
    simp only [M₀, Matrix.of_apply] at hval
    have hiff : (A₁ ∩ {k}).Nonempty ↔ (A₂ ∩ {k}).Nonempty := by
      by_cases h1 : (A₁ ∩ {k}).Nonempty <;> by_cases h2 : (A₂ ∩ {k}).Nonempty <;> simp_all
    have hmem : ∀ A : Finset (Fin d), (A ∩ {k}).Nonempty ↔ k ∈ A := fun A ↦ by
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨hxA, hxk⟩ := Finset.mem_inter.mp hx
        rwa [Finset.mem_singleton.mp hxk] at hxA
      · intro hkA
        exact ⟨k, Finset.mem_inter.mpr ⟨hkA, Finset.mem_singleton_self k⟩⟩
    rwa [hmem A₁, hmem A₂] at hiff
  have hcol_inj : Function.Injective M₀ᵀ := by
    intro B₁ B₂ heq
    apply Subtype.ext
    ext k
    have hval := congr_fun heq ({k} : Finset (Fin d))
    simp only [Matrix.transpose_apply, M₀, Matrix.of_apply] at hval
    have hiff : (({k} : Finset (Fin d)) ∩ B₁.1).Nonempty ↔
        (({k} : Finset (Fin d)) ∩ B₂.1).Nonempty := by
      by_cases h1 : (({k} : Finset (Fin d)) ∩ B₁.1).Nonempty <;>
        by_cases h2 : (({k} : Finset (Fin d)) ∩ B₂.1).Nonempty <;> simp_all
    have hmem : ∀ B : Finset (Fin d), (({k} : Finset (Fin d)) ∩ B).Nonempty ↔ k ∈ B := fun B ↦ by
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨hxk, hxB⟩ := Finset.mem_inter.mp hx
        rwa [Finset.mem_singleton.mp hxk] at hxB
      · intro hkB
        exact ⟨k, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self k, hkB⟩⟩
    rwa [hmem B₁.1, hmem B₂.1] at hiff
  have hrM₀ : rowCount M₀ = 2 ^ d := by
    rw [rowCount_eq_ncard_range, Set.ncard_range_of_injective hrow_inj, Nat.card_eq_fintype_card]
    simp [RowT]
  have hM₀_ge : d ≤ sBinaryRank M₀ s := by
    by_contra hlt
    push Not at hlt
    set d' := sBinaryRank M₀ s
    obtain ⟨N, L, hN, _, hzero, _⟩ :=
      (hasSBinaryRankLe_iff_exists_mul hM₀_zo s d').mp (hasSBinaryRankLe_sBinaryRank M₀ hs)
    have hle_row : rowCount M₀ ≤ rowCount N :=
      (rowCount_le_of_zero_iff hM₀_zo hzero).trans (rowCount_mul_le N L)
    have hN_card : rowCount N ≤ 2 ^ d' := by
      rw [rowCount_eq_ncard_range]
      let rows : Finset (Fin d' → ℕ) := Finset.univ.image fun i ↦ N i
      have hrange : Set.range N = (rows : Set (Fin d' → ℕ)) := by
        ext r
        simp only [Finset.mem_coe, rows, Finset.mem_image, Finset.mem_univ, true_and]
        exact Set.mem_range
      rw [hrange, Set.ncard_coe_finset]
      let ψ : (Fin d' → ℕ) → Finset (Fin d') := fun r ↦ Finset.univ.filter fun k ↦ r k = 1
      have hcard : rows.card = (rows.image ψ).card := by
        symm
        apply Finset.card_image_of_injOn
        rintro _ h₁ _ h₂ heq
        obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₁)
        obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₂)
        ext k
        have hk := Finset.ext_iff.mp heq k
        simp only [ψ, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rcases hN.apply i₁ k with h1 | h1 <;> rcases hN.apply i₂ k with h2 | h2 <;> simp_all
      calc rows.card
          = (rows.image ψ).card := hcard
        _ ≤ (Finset.univ : Finset (Finset (Fin d'))).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = 2 ^ d' := by simp
    have hpow : 2 ^ d' < 2 ^ d := Nat.pow_lt_pow_right (by norm_num) hlt
    omega
  have hM₀_eq : sBinaryRank M₀ s = d := le_antisymm hM₀_le hM₀_ge
  have hcardRow : Fintype.card RowT = 2 ^ d := by simp [RowT]
  have hcardCol : Fintype.card ColT = binomLe d s := by
    rw [Fintype.card_coe]; exact card_filter_card_le_eq_binomLe d s
  let eRow : Fin (2 ^ d) ≃ RowT := (Fintype.equivFinOfCardEq hcardRow).symm
  let eCol : Fin (binomLe d s) ≃ ColT := (Fintype.equivFinOfCardEq hcardCol).symm
  refine ⟨M₀.submatrix eRow eCol, hM₀_zo.submatrix eRow eCol, ?_, ?_⟩
  · rw [sBinaryRank_submatrix_equiv, hM₀_eq]
  · have hrow_sub : rowCount (M₀.submatrix eRow eCol) = 2 ^ d := by
      rw [rowCount_eq_ncard_range]
      have hinj : Function.Injective (M₀.submatrix eRow eCol) := fun i₁ i₂ heq ↦
        eRow.injective (hrow_inj (funext fun B ↦ by
          have := congr_fun heq (eCol.symm B)
          simpa using this))
      rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hcol_sub : colCount (M₀.submatrix eRow eCol) = binomLe d s := by
      rw [colCount_eq_ncard_range]
      have hinj : Function.Injective (M₀.submatrix eRow eCol)ᵀ := fun j₁ j₂ heq ↦
        eCol.injective (hcol_inj (funext fun A ↦ by
          have := congr_fun heq (eRow.symm A)
          simpa using this))
      rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [hrow_sub, hcol_sub, mul_comm]

end SgallAndRankBounds

end Papers.arxiv_2301_04406
