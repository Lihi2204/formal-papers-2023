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

import Mathlib.Tactic.Linarith

/-!
# Section 4.1 Structural Claims: Submatrix Retractions and Extension Trichotomy

Formalizes the two structural claims in Section 4.1 of Nader H. Bshouty, *"A Note on Property
Testing of the Binary Rank"* (`arXiv:2301.04406`):

- **Claim (`main.tex:412-425`)**: `rowCount_colCount_sBinaryRank_of_retracts` — if every row and
  column of `M` agrees with its projection into `X` and `Y` and `M[x, y] = M[f x, g y]`, then
  `r(M) ≤ |X|`, `c(M) ≤ |Y|`, and `\br_s(M) = \br_s(M[X, Y])`.
- **Claim (`\label{ranks}`, `main.tex:428-439`, citing Claim 10 of Parnas–Ron–Shraibman 2021)**:
  `far_submatrix_extension_trichotomy` — if `M` is `ε`-far from `s`-binary rank at most `d` and
  `M[X, Y]` has distinct rows, distinct columns, and `s`-binary rank at most `d`, then at least
  an `ε / 3` fraction of rows are new, or an `ε / 3` fraction of columns are new, or an `ε / 3`
  fraction of entry pairs `(x, y)` outside `X × Y` witness a discrepancy `M[x, y] ≠ M[x', y'']`.
-/

public section

namespace Papers.arxiv_2301_04406

open scoped Matrix

/-! ### Unnumbered Claim (`main.tex:412-425`): Submatrix retractions -/

section SubmatrixRetracts

variable {m n R : Type*}

/-- **Claim (`main.tex:412-425`)**: suppose `f : m → m` maps into `X` and `g : n → n` maps into
`Y` such that (1) `M[x, Y] = M[f x, Y]`, (2) `M[X, y] = M[X, g y]`, and (3) `M[x, y] = M[f x, g y]`
for all `x, y`. Then `r(M) ≤ |X|`, `c(M) ≤ |Y|`, and `\br_s(M) = \br_s(M[X, Y])`. -/
theorem rowCount_colCount_sBinaryRank_of_retracts [One R]
    (M : Matrix m n R) (X : Finset m) (Y : Finset n)
    (f : m → m) (g : n → n) (hf : ∀ x, f x ∈ X) (hg : ∀ y, g y ∈ Y)
    (h1 : ∀ x, ∀ y ∈ Y, M x y = M (f x) y)
    (h2 : ∀ y, ∀ x ∈ X, M x y = M x (g y))
    (h3 : ∀ x y, M x y = M (f x) (g y)) (s : ℕ) :
    rowCount M ≤ X.card ∧ colCount M ≤ Y.card ∧
      sBinaryRank M s =
        sBinaryRank (M.submatrix (Subtype.val : X → m) (Subtype.val : Y → n)) s := by
  have hrow_eq : ∀ x : m, M x = M (f x) := fun x ↦ funext fun y ↦ by
    rw [h3 x y, ← h2 y (f x) (hf x)]
  have hcol_eq : ∀ y : n, Mᵀ y = Mᵀ (g y) := fun y ↦ funext fun x ↦ by
    change M x y = M x (g y)
    rw [h3 x y, ← h1 x (g y) (hg y)]
  have hr : rowCount M ≤ X.card := by
    rw [rowCount_eq_ncard_range]
    have hsub : Set.range M ⊆ M '' (X : Set m) := by
      rintro _ ⟨x, rfl⟩
      exact ⟨f x, hf x, (hrow_eq x).symm⟩
    calc (Set.range M).ncard
        ≤ (M '' (X : Set m)).ncard := Set.ncard_le_ncard hsub (Set.Finite.image M X.finite_toSet)
      _ ≤ (X : Set m).ncard := Set.ncard_image_le X.finite_toSet
      _ = X.card := Set.ncard_coe_finset X
  have hc : colCount M ≤ Y.card := by
    rw [colCount_eq_ncard_range]
    have hsub : Set.range Mᵀ ⊆ Mᵀ '' (Y : Set n) := by
      rintro _ ⟨y, rfl⟩
      exact ⟨g y, hg y, (hcol_eq y).symm⟩
    calc (Set.range Mᵀ).ncard
        ≤ (Mᵀ '' (Y : Set n)).ncard :=
          Set.ncard_le_ncard hsub (Set.Finite.image Mᵀ Y.finite_toSet)
      _ ≤ (Y : Set n).ncard := Set.ncard_image_le Y.finite_toSet
      _ = Y.card := Set.ncard_coe_finset Y
  have hrank : sBinaryRank M s =
      sBinaryRank (M.submatrix (Subtype.val : X → m) (Subtype.val : Y → n)) s := by
    rw [sBinaryRank_eq_sInf, sBinaryRank_eq_sInf]
    congr 1
    ext d
    simp only [Set.mem_ofPred_eq, hasSBinaryRankLe_iff]
    constructor
    · rintro ⟨A, B, hC⟩
      exact ⟨_, _, hC.submatrix (Subtype.val : X → m) (Subtype.val : Y → n)⟩
    · rintro ⟨A, B, hC⟩
      obtain ⟨hmono, hcov⟩ := isSBinaryCover_iff.mp hC
      let A' : Fin d → Set m := fun l ↦ {x : m | (⟨f x, hf x⟩ : X) ∈ A l}
      let B' : Fin d → Set n := fun l ↦ {y : n | (⟨g y, hg y⟩ : Y) ∈ B l}
      refine ⟨A', B', isSBinaryCover_iff.mpr ⟨?_, ?_⟩⟩
      · intro l x y hx hy
        rw [h3 x y]
        exact hmono l ⟨f x, hf x⟩ ⟨g y, hg y⟩ hx hy
      · intro x y hxy
        rw [h3 x y] at hxy
        exact hcov ⟨f x, hf x⟩ ⟨g y, hg y⟩ hxy
  exact ⟨hr, hc, hrank⟩

end SubmatrixRetracts

/-! ### Claim `\ref{ranks}` (`main.tex:428-439`): Extension trichotomy -/

section ExtensionTrichotomy

/-- A pair `(x, y)` outside `X × Y` is *discrepant* for `M[X, Y]` if `M[x, Y]` matches some row
`x' ∈ X`, `M[X, y]` matches some column `y'' ∈ Y`, and `M[x, y] ≠ M[x', y'']`. -/
def IsDiscrepantPair {m n R : Type*} (M : Matrix m n R) (X : Finset m) (Y : Finset n)
    (p : m × n) : Prop :=
  p.1 ∉ X ∧ p.2 ∉ Y ∧ ∃ x' ∈ X, ∃ y'' ∈ Y,
    (∀ y ∈ Y, M p.1 y = M x' y) ∧ (∀ x ∈ X, M x p.2 = M x y'') ∧ M p.1 p.2 ≠ M x' y''

/-- Semantic characterization of `IsDiscrepantPair`. -/
theorem isDiscrepantPair_iff {m n R : Type*} {M : Matrix m n R} {X : Finset m} {Y : Finset n}
    {p : m × n} :
    IsDiscrepantPair M X Y p ↔
      p.1 ∉ X ∧ p.2 ∉ Y ∧ ∃ x' ∈ X, ∃ y'' ∈ Y,
        (∀ y ∈ Y, M p.1 y = M x' y) ∧ (∀ x ∈ X, M x p.2 = M x y'') ∧ M p.1 p.2 ≠ M x' y'' :=
  Iff.rfl

/-- When `M[X, Y]` has distinct rows, every discrepant pair `(x, y)` makes `M[x, Y ∪ {y}]` a new
row to `M[X, Y ∪ {y}]`. -/
theorem IsDiscrepantPair.isNewRow_insert {m n R : Type*} [DecidableEq n]
    {M : Matrix m n R} {X : Finset m} {Y : Finset n}
    (hrows : HasDistinctRowsOn M X Y) {x : m} {y : n} (hp : IsDiscrepantPair M X Y (x, y)) :
    IsNewRow M X (insert y Y) x := by
  obtain ⟨_, _, x', hx', y'', hy'', hrx, hcy, hne⟩ := hp
  rw [isNewRow_iff]
  intro x₁ hx₁
  by_cases hxx : x₁ = x'
  · subst hxx
    refine ⟨y, Finset.mem_insert_self y Y, ?_⟩
    rw [hcy x₁ hx₁]
    exact hne
  · have hdiff : ¬ ∀ y₁ ∈ Y, M x₁ y₁ = M x' y₁ := fun hall ↦
      hxx ((hasDistinctRowsOn_iff M X Y).mp hrows x₁ hx₁ x' hx' hall)
    push Not at hdiff
    obtain ⟨y₁, hy₁, hne₁⟩ := hdiff
    refine ⟨y₁, Finset.mem_insert_of_mem hy₁, ?_⟩
    rw [hrx y₁ hy₁]
    exact hne₁.symm

/-- Zeroing out rows `X'` and columns `Y'` does not increase the `s`-binary rank beyond that of
the remaining submatrix on `(Finset.univ \ X') × (Finset.univ \ Y')`. -/
private theorem hasSBinaryRankLe_of_zero_outside {n m s d : ℕ}
    {M' : Matrix (Fin n) (Fin m) ℕ} {X' : Finset (Fin n)} {Y' : Finset (Fin m)}
    (hzero : ∀ i j, i ∈ X' ∨ j ∈ Y' → M' i j = 0)
    (hsub : HasSBinaryRankLe
      (M'.submatrix (Subtype.val : ↥(Finset.univ \ X') → Fin n)
        (Subtype.val : ↥(Finset.univ \ Y') → Fin m)) s d) :
    HasSBinaryRankLe M' s d := by
  obtain ⟨A, B, hC⟩ := hasSBinaryRankLe_iff.mp hsub
  obtain ⟨hmono, hcov⟩ := isSBinaryCover_iff.mp hC
  let A' : Fin d → Set (Fin n) := fun l ↦ Subtype.val '' A l
  let B' : Fin d → Set (Fin m) := fun l ↦ Subtype.val '' B l
  refine hasSBinaryRankLe_iff.mpr ⟨A', B', isSBinaryCover_iff.mpr ⟨?_, ?_⟩⟩
  · rintro l _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact hmono l x y hx hy
  · intro i j hij
    have hi : i ∉ X' := fun h ↦ by have := hzero i j (Or.inl h); omega
    have hj : j ∉ Y' := fun h ↦ by have := hzero i j (Or.inr h); omega
    let xi : ↥(Finset.univ \ X') := ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let yj : ↥(Finset.univ \ Y') := ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩
    have hset : ({l : Fin d | i ∈ A' l ∧ j ∈ B' l} : Set (Fin d)) =
        {l : Fin d | xi ∈ A l ∧ yj ∈ B l} := by
      ext l
      simp only [Set.mem_ofPred_eq, A', B', Set.mem_image]
      constructor
      · rintro ⟨⟨x, hx, hxe⟩, ⟨y, hy, hye⟩⟩
        have hx' : x = xi := Subtype.ext hxe
        have hy' : y = yj := Subtype.ext hye
        exact ⟨hx' ▸ hx, hy' ▸ hy⟩
      · rintro ⟨hx, hy⟩
        exact ⟨⟨xi, hx, rfl⟩, ⟨yj, hy, rfl⟩⟩
    rw [hset]
    exact hcov xi yj hij

/-- **Claim `\ref{ranks}` (`main.tex:428-439`)**: let `M` be an `n × m` `(0, 1)`-matrix that is
`ε`-far from having `s`-binary rank at most `d`, and let `X ⊆ Fin n`, `Y ⊆ Fin m` satisfy
`\br_s(M[X, Y]) ≤ d` with distinct rows and distinct columns in `M[X, Y]`. Then at least one of the
following holds:
1. at least `n * ε / 3` rows `x` are new rows to `M[X, Y]`;
2. at least `m * ε / 3` columns `y` are new columns to `M[X, Y]`;
3. at least `m * n * ε / 3` pairs `(x, y)` outside `X × Y` are discrepant for `M[X, Y]`. -/
theorem far_submatrix_extension_trichotomy {n m s d : ℕ} {ε : ℝ}
    {M : Matrix (Fin n) (Fin m) ℕ} (hM : IsZeroOne M) (hs : 1 ≤ s)
    (hfar : IsFar M (fun H ↦ sBinaryRank H s ≤ d) ε)
    (X : Finset (Fin n)) (Y : Finset (Fin m))
    (hrank : sBinaryRank (M.submatrix (Subtype.val : X → Fin n) (Subtype.val : Y → Fin m)) s ≤ d)
    (hrows : HasDistinctRowsOn M X Y) (hcols : HasDistinctColsOn M X Y) :
    (n : ℝ) * ε / 3 ≤ (({x : Fin n | IsNewRow M X Y x} : Set (Fin n)).ncard : ℝ) ∨
      (m : ℝ) * ε / 3 ≤ (({y : Fin m | IsNewCol M X Y y} : Set (Fin m)).ncard : ℝ) ∨
      (m * n : ℝ) * ε / 3 ≤
        (({p : Fin n × Fin m | IsDiscrepantPair M X Y p} : Set (Fin n × Fin m)).ncard : ℝ) := by
  classical
  by_contra hnone
  push Not at hnone
  obtain ⟨h1, h2, h3⟩ := hnone
  let Xnew : Finset (Fin n) := Finset.univ.filter fun x ↦ IsNewRow M X Y x
  let Ynew : Finset (Fin m) := Finset.univ.filter fun y ↦ IsNewCol M X Y y
  let Dset : Finset (Fin n × Fin m) := Finset.univ.filter fun p ↦ IsDiscrepantPair M X Y p
  have hXnew_card : ({x : Fin n | IsNewRow M X Y x} : Set (Fin n)).ncard = Xnew.card := by
    rw [← Set.ncard_coe_finset Xnew]
    congr 1; ext x; simp [Xnew]
  have hYnew_card : ({y : Fin m | IsNewCol M X Y y} : Set (Fin m)).ncard = Ynew.card := by
    rw [← Set.ncard_coe_finset Ynew]
    congr 1; ext y; simp [Ynew]
  have hDset_card : ({p : Fin n × Fin m | IsDiscrepantPair M X Y p} :
      Set (Fin n × Fin m)).ncard = Dset.card := by
    rw [← Set.ncard_coe_finset Dset]
    congr 1; ext p; simp [Dset]
  rw [hXnew_card] at h1
  rw [hYnew_card] at h2
  rw [hDset_card] at h3
  have hX_sub : X ⊆ Finset.univ \ Xnew := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by
      simp [Xnew, not_isNewRow_of_mem M Y hx]⟩
  have hY_sub : Y ⊆ Finset.univ \ Ynew := by
    intro y hy
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, by
      simp [Ynew, not_isNewCol_of_mem M X hy]⟩
  have hmatchRow : ∀ x : Fin n, x ∉ Xnew → ∃ x' ∈ X, ∀ y ∈ Y, M x y = M x' y := by
    intro x hx
    have hnot : ¬ IsNewRow M X Y x := by simpa [Xnew] using hx
    exact (not_isNewRow_iff M X Y x).mp hnot
  have hmatchCol : ∀ y : Fin m, y ∉ Ynew → ∃ y'' ∈ Y, ∀ x ∈ X, M x y = M x y'' := by
    intro y hy
    have hnot : ¬ IsNewCol M X Y y := by simpa [Ynew] using hy
    exact (not_isNewCol_iff M X Y y).mp hnot
  let f : ↥(Finset.univ \ Xnew) → Fin n := fun x ↦
    (hmatchRow x.1 (Finset.mem_sdiff.mp x.2).2).choose
  have hf_mem : ∀ x : ↥(Finset.univ \ Xnew), f x ∈ X := fun x ↦
    (hmatchRow x.1 (Finset.mem_sdiff.mp x.2).2).choose_spec.1
  have hf_eq : ∀ x : ↥(Finset.univ \ Xnew), ∀ y ∈ Y, M x.1 y = M (f x) y := fun x ↦
    (hmatchRow x.1 (Finset.mem_sdiff.mp x.2).2).choose_spec.2
  have hf_id : ∀ x : ↥(Finset.univ \ Xnew), x.1 ∈ X → f x = x.1 := fun x hxX ↦
    (hasDistinctRowsOn_iff M X Y).mp hrows (f x) (hf_mem x) x.1 hxX fun y hy ↦ (hf_eq x y hy).symm
  let g : ↥(Finset.univ \ Ynew) → Fin m := fun y ↦
    (hmatchCol y.1 (Finset.mem_sdiff.mp y.2).2).choose
  have hg_mem : ∀ y : ↥(Finset.univ \ Ynew), g y ∈ Y := fun y ↦
    (hmatchCol y.1 (Finset.mem_sdiff.mp y.2).2).choose_spec.1
  have hg_eq : ∀ y : ↥(Finset.univ \ Ynew), ∀ x ∈ X, M x y.1 = M x (g y) := fun y ↦
    (hmatchCol y.1 (Finset.mem_sdiff.mp y.2).2).choose_spec.2
  have hg_id : ∀ y : ↥(Finset.univ \ Ynew), y.1 ∈ Y → g y = y.1 := fun y hyY ↦
    (hasDistinctColsOn_iff M X Y).mp hcols (g y) (hg_mem y) y.1 hyY fun x hx ↦ (hg_eq y x hx).symm
  let M' : Matrix (Fin n) (Fin m) ℕ := Matrix.of fun x y ↦
    if hx : x ∈ Xnew then 0
    else if hy : y ∈ Ynew then 0
    else M (f ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩)
      (g ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩)
  have hM'_zo : IsZeroOne M' := isZeroOne_iff.mpr fun x y ↦ by
    simp only [M', Matrix.of_apply]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact hM.apply _ _
  have hM'_rank : sBinaryRank M' s ≤ d := by
    rw [sBinaryRank_le_iff M' hs d]
    apply hasSBinaryRankLe_of_zero_outside (X' := Xnew) (Y' := Ynew)
    · intro i j hij
      simp only [M', Matrix.of_apply]
      rcases hij with hi | hj
      · simp [hi]
      · by_cases hi : i ∈ Xnew <;> simp [hi, hj]
    · rw [← sBinaryRank_le_iff _ hs d]
      let Xsub : Finset ↥(Finset.univ \ Xnew) := Finset.univ.filter fun x ↦ x.1 ∈ X
      let Ysub : Finset ↥(Finset.univ \ Ynew) := Finset.univ.filter fun y ↦ y.1 ∈ Y
      let fsub : ↥(Finset.univ \ Xnew) → ↥(Finset.univ \ Xnew) := fun x ↦
        ⟨f x, hX_sub (hf_mem x)⟩
      let gsub : ↥(Finset.univ \ Ynew) → ↥(Finset.univ \ Ynew) := fun y ↦
        ⟨g y, hY_sub (hg_mem y)⟩
      let Msub := M'.submatrix (Subtype.val : ↥(Finset.univ \ Xnew) → Fin n)
        (Subtype.val : ↥(Finset.univ \ Ynew) → Fin m)
      have hMsub_apply : ∀ (x : ↥(Finset.univ \ Xnew)) (y : ↥(Finset.univ \ Ynew)),
          Msub x y = M (f x) (g y) := by
        intro x y
        have hx : x.1 ∉ Xnew := (Finset.mem_sdiff.mp x.2).2
        have hy : y.1 ∉ Ynew := (Finset.mem_sdiff.mp y.2).2
        simp [Msub, M', hx, hy]
      have hretr := rowCount_colCount_sBinaryRank_of_retracts Msub Xsub Ysub fsub gsub
        (fun x ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_mem x⟩)
        (fun y ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_mem y⟩)
        (fun x y hy ↦ by
          rw [hMsub_apply, hMsub_apply, hf_id (fsub x) (hf_mem x)])
        (fun y x hx ↦ by
          rw [hMsub_apply, hMsub_apply, hg_id (gsub y) (hg_mem y)])
        (fun x y ↦ by
          rw [hMsub_apply, hMsub_apply, hf_id (fsub x) (hf_mem x), hg_id (gsub y) (hg_mem y)]) s
      rw [hretr.2.2]
      let eX : Xsub ≃ X :=
        { toFun := fun x ↦ ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
          invFun := fun x ↦ ⟨⟨x.1, hX_sub x.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      let eY : Ysub ≃ Y :=
        { toFun := fun y ↦ ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩
          invFun := fun y ↦ ⟨⟨y.1, hY_sub y.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      have hsub_eq : Msub.submatrix (Subtype.val : Xsub → _) (Subtype.val : Ysub → _) =
          (M.submatrix (Subtype.val : X → Fin n) (Subtype.val : Y → Fin m)).submatrix eX eY := by
        ext x y
        simp only [Matrix.submatrix_apply, hMsub_apply]
        rw [hf_id x.1 (Finset.mem_filter.mp x.2).2, hg_id y.1 (Finset.mem_filter.mp y.2).2]
        rfl
      rw [hsub_eq, sBinaryRank_submatrix_equiv]
      exact hrank
  have hdist_sub : (Finset.univ.filter fun p : Fin n × Fin m ↦ M p.1 p.2 ≠ M' p.1 p.2) ⊆
      (Xnew ×ˢ (Finset.univ : Finset (Fin m))) ∪
        ((Finset.univ : Finset (Fin n)) ×ˢ Ynew) ∪ Dset := by
    intro p hp
    have hne : M p.1 p.2 ≠ M' p.1 p.2 := (Finset.mem_filter.mp hp).2
    by_cases hx : p.1 ∈ Xnew
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩))
    · by_cases hy : p.2 ∈ Ynew
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_product.mpr ⟨Finset.mem_univ _, hy⟩))
      · apply Finset.mem_union_right
        let px : ↥(Finset.univ \ Xnew) := ⟨p.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩
        let py : ↥(Finset.univ \ Ynew) := ⟨p.2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩
        have hM'p : M' p.1 p.2 = M (f px) (g py) := by simp [M', hx, hy, px, py]
        rw [hM'p] at hne
        have hp1 : p.1 ∉ X := fun hpX ↦ by
          have h1' : f px = p.1 := hf_id px hpX
          rw [h1', ← hg_eq py p.1 hpX] at hne
          exact hne rfl
        have hp2 : p.2 ∉ Y := fun hpY ↦ by
          have h2' : g py = p.2 := hg_id py hpY
          rw [h2', ← hf_eq px p.2 hpY] at hne
          exact hne rfl
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          isDiscrepantPair_iff.mpr ⟨hp1, hp2,
            f px, hf_mem px, g py, hg_mem py, hf_eq px, hg_eq py, hne⟩⟩
  have hdist_le : matrixDist M M' ≤ Xnew.card * m + n * Ynew.card + Dset.card := by
    rw [matrixDist_eq_ncard, Set.ncard_eq_toFinset_card']
    have hto : ({p : Fin n × Fin m | M p.1 p.2 ≠ M' p.1 p.2} : Set (Fin n × Fin m)).toFinset =
        Finset.univ.filter fun p : Fin n × Fin m ↦ M p.1 p.2 ≠ M' p.1 p.2 := by
      ext p; simp
    rw [hto]
    calc (Finset.univ.filter fun p : Fin n × Fin m ↦ M p.1 p.2 ≠ M' p.1 p.2).card
        ≤ ((Xnew ×ˢ (Finset.univ : Finset (Fin m))) ∪
            ((Finset.univ : Finset (Fin n)) ×ˢ Ynew) ∪ Dset).card :=
          Finset.card_le_card hdist_sub
      _ ≤ ((Xnew ×ˢ (Finset.univ : Finset (Fin m))) ∪
            ((Finset.univ : Finset (Fin n)) ×ˢ Ynew)).card + Dset.card :=
          Finset.card_union_le _ _
      _ ≤ (Xnew ×ˢ (Finset.univ : Finset (Fin m))).card +
            ((Finset.univ : Finset (Fin n)) ×ˢ Ynew).card + Dset.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ = Xnew.card * m + n * Ynew.card + Dset.card := by
          simp [Finset.card_product]
  have hfarM' : ε * (n * m : ℕ) < (matrixDist M M' : ℝ) :=
    (isFar_iff M (fun H ↦ sBinaryRank H s ≤ d) ε).mp hfar M' hM'_zo hM'_rank
  have hdist_real : (matrixDist M M' : ℝ) ≤
      (Xnew.card : ℝ) * m + n * (Ynew.card : ℝ) + (Dset.card : ℝ) := by
    exact_mod_cast hdist_le
  have h1' : (Xnew.card : ℝ) * m ≤ (n : ℝ) * ε / 3 * m := by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    exact mul_le_mul_of_nonneg_right h1.le hm
  have h2' : (n : ℝ) * (Ynew.card : ℝ) ≤ (n : ℝ) * ((m : ℝ) * ε / 3) := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact mul_le_mul_of_nonneg_left h2.le hn
  have hcast : ((n * m : ℕ) : ℝ) = (n : ℝ) * (m : ℝ) := Nat.cast_mul n m
  rw [hcast] at hfarM'
  linarith

end ExtensionTrichotomy

end Papers.arxiv_2301_04406
