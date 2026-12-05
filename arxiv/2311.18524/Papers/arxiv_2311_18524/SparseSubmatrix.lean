module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benny Sudakov, István Tomon, "Matrix
   discrepancy and the log-rank conjecture", arXiv:2311.18524, https://arxiv.org/abs/2311.18524,
   DOI: https://doi.org/10.1007/s10107-024-02117-9. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18524.BipartiteSpectrum
public import Papers.arxiv_2311_18524.Defs

/-!
# Monochromatic Submatrices, Blow-Up Projection, and Sparse Low-Rank Matrices

Monochromatic submatrix predicates, Kronecker blow-up projection, maximum all-zero square
submatrix size `maxZeroSquare`, and the Gavinsky–Lovett sparse low-rank zero-submatrix lemma,
following Sudakov and Tomon, *Matrix discrepancy and the log-rank conjecture*
(`arXiv:2311.18524`).

1. **Monochromatic submatrices and blow-up projection**: `IsMonochromaticSubmatrix` together with
   monotonicity, `0`–`1` complementation, lifting across `submatrixOfFinset`, and projecting a
   monochromatic submatrix of `tensorBlowup M` back to `M`.
2. **Maximum zero square `z(M)`**: `maxZeroSquare`, attainment `exists_eq_maxZeroSquare`,
   lower bounds `le_maxZeroSquare` and `le_maxZeroSquare_of_le`, and dimension bound
   `maxZeroSquare_le_card`.
3. **Sparse low-rank zero-submatrix lemma**: `lemma_toosparse`, `lemma_toosparse_nat`, and
   `lemma_toosparse_floor` showing that any `n × n` binary matrix of rank at most `r` and density
   at most `1 / (8 * r)` contains an all-zero square submatrix of order at least `n / 4`.

## Main declarations

- `Papers.arxiv_2311_18524.IsMonochromaticSubmatrix`,
  `Papers.arxiv_2311_18524.isMonochromaticSubmatrix_def`,
  `Papers.arxiv_2311_18524.isMonochromaticSubmatrix_iff`,
  `Papers.arxiv_2311_18524.IsMonochromaticSubmatrix.mono`,
  `Papers.arxiv_2311_18524.IsMonochromaticSubmatrix.complement`,
  `Papers.arxiv_2311_18524.IsMonochromaticSubmatrix.transpose`,
  `Papers.arxiv_2311_18524.IsMonochromaticSubmatrix.of_submatrix_embedding`,
  `Papers.arxiv_2311_18524.IsMonochromaticSubmatrix.submatrixOfFinset`,
  `Papers.arxiv_2311_18524.exists_isMonochromaticSubmatrix_of_submatrixOfFinset`,
  `Papers.arxiv_2311_18524.exists_isMonochromaticSubmatrix_of_tensorBlowup`: monochromatic
  submatrix
  predicate, basic closure operations, induced-submatrix lifting, and `tensorBlowup` projection.
- `Papers.arxiv_2311_18524.maxZeroSquare`, `Papers.arxiv_2311_18524.maxZeroSquare_def`,
  `Papers.arxiv_2311_18524.le_maxZeroSquare`, `Papers.arxiv_2311_18524.le_maxZeroSquare_of_le`,
  `Papers.arxiv_2311_18524.exists_eq_maxZeroSquare`,
  `Papers.arxiv_2311_18524.maxZeroSquare_le_card`,
  `Papers.arxiv_2311_18524.maxZeroSquare_zero`: maximum size `z(M)` of an all-zero square
  submatrix.
- `Papers.arxiv_2311_18524.lemma_toosparse`, `Papers.arxiv_2311_18524.lemma_toosparse_nat`,
  `Papers.arxiv_2311_18524.lemma_toosparse_floor`: lower bound `n / 4 ≤ z(M)` for sparse low-rank
  binary matrices.

## Source correspondence

Corresponds to `main.tex`:
- Section 4 (`\label{lemma:toosparse}`, `main.tex` lines 307–317): `maxZeroSquare`,
  `lemma_toosparse`, `lemma_toosparse_nat`, `lemma_toosparse_floor`.
- Section 1 & Proof of `\label{thm:logrank}` (`main.tex` lines 115–119, 337–339):
  `IsMonochromaticSubmatrix`, `IsMonochromaticSubmatrix.complement`,
  `IsMonochromaticSubmatrix.submatrixOfFinset`,
  `exists_isMonochromaticSubmatrix_of_submatrixOfFinset`,
  `exists_isMonochromaticSubmatrix_of_tensorBlowup`.

-/

public section

open scoped Matrix

namespace Papers.arxiv_2311_18524

/-! ### 1. Monochromatic Submatrices and Blow-Up Projection -/

section Monochromatic

/-- A submatrix of `M` indexed by row set `X` and column set `Y` is `c`-monochromatic if every
entry `M i j` with `i ∈ X` and `j ∈ Y` equals `c`. -/
def IsMonochromaticSubmatrix {ι κ : Type*} (M : Matrix ι κ ℝ) (c : ℝ)
    (X : Finset ι) (Y : Finset κ) : Prop :=
  ∀ i ∈ X, ∀ j ∈ Y, M i j = c

/-- Definitional formula for `IsMonochromaticSubmatrix`. -/
lemma isMonochromaticSubmatrix_def {ι κ : Type*} (M : Matrix ι κ ℝ) (c : ℝ)
    (X : Finset ι) (Y : Finset κ) :
    IsMonochromaticSubmatrix M c X Y = ∀ i ∈ X, ∀ j ∈ Y, M i j = c := by rfl

/-- Entrywise characterization of `IsMonochromaticSubmatrix`. -/
@[simp, grind =]
lemma isMonochromaticSubmatrix_iff {ι κ : Type*} {M : Matrix ι κ ℝ} {c : ℝ}
    {X : Finset ι} {Y : Finset κ} :
    IsMonochromaticSubmatrix M c X Y ↔ ∀ i ∈ X, ∀ j ∈ Y, M i j = c := by rfl

/-- Passing to subsets preserves `IsMonochromaticSubmatrix`. -/
lemma IsMonochromaticSubmatrix.mono {ι κ : Type*} {M : Matrix ι κ ℝ} {c : ℝ}
    {X X' : Finset ι} {Y Y' : Finset κ}
    (h : IsMonochromaticSubmatrix M c X Y) (hX : X' ⊆ X) (hY : Y' ⊆ Y) :
    IsMonochromaticSubmatrix M c X' Y' :=
  fun _ hi _ hj ↦ h _ (hX hi) _ (hY hj)

/-- Entrywise `0`–`1` complementation `(Matrix.of fun _ _ ↦ 1) - M` sends `c`-monochromatic
submatrices to `(1 - c)`-monochromatic submatrices. -/
lemma IsMonochromaticSubmatrix.complement {ι κ : Type*} {M : Matrix ι κ ℝ} {c : ℝ}
    {X : Finset ι} {Y : Finset κ} (h : IsMonochromaticSubmatrix M c X Y) :
    IsMonochromaticSubmatrix ((Matrix.of fun _ _ ↦ 1) - M) (1 - c) X Y := by
  intro i hi j hj
  simp [h i hi j hj]

/-- Transposing a matrix swaps the row and column sets of a monochromatic submatrix. -/
lemma IsMonochromaticSubmatrix.transpose {ι κ : Type*} {M : Matrix ι κ ℝ} {c : ℝ}
    {X : Finset ι} {Y : Finset κ} (h : IsMonochromaticSubmatrix M c X Y) :
    IsMonochromaticSubmatrix Mᵀ c Y X :=
  fun j hj i hi ↦ h i hi j hj

/-- Lifting a `c`-monochromatic submatrix along row and column embeddings from `M.submatrix f g`
back to `M`. -/
lemma IsMonochromaticSubmatrix.of_submatrix_embedding {ι κ ι' κ' : Type*}
    {M : Matrix ι κ ℝ} {c : ℝ} (f : ι' ↪ ι) (g : κ' ↪ κ)
    {X : Finset ι'} {Y : Finset κ'}
    (h : IsMonochromaticSubmatrix (M.submatrix f g) c X Y) :
    IsMonochromaticSubmatrix M c (X.map f) (Y.map g) := by
  intro i hi j hj
  rw [Finset.mem_map] at hi hj
  obtain ⟨i₀, hi₀, rfl⟩ := hi
  obtain ⟨j₀, hj₀, rfl⟩ := hj
  exact h i₀ hi₀ j₀ hj₀

/-- Lifting a `c`-monochromatic submatrix of `submatrixOfFinset M A B` back to `M` via the order
embeddings of `A` and `B`. -/
lemma IsMonochromaticSubmatrix.submatrixOfFinset {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) ℝ} {c : ℝ} {A : Finset (Fin m)} {B : Finset (Fin n)}
    {X : Finset (Fin A.card)} {Y : Finset (Fin B.card)}
    (h : IsMonochromaticSubmatrix (submatrixOfFinset M A B) c X Y) :
    IsMonochromaticSubmatrix M c
      (X.map (A.orderEmbOfFin rfl).toEmbedding)
      (Y.map (B.orderEmbOfFin rfl).toEmbedding) := by
  intro i hi j hj
  rw [Finset.mem_map] at hi hj
  obtain ⟨i₀, hi₀, rfl⟩ := hi
  obtain ⟨j₀, hj₀, rfl⟩ := hj
  simpa [submatrixOfFinset_apply] using h i₀ hi₀ j₀ hj₀

/-- Lifting a `c`-monochromatic submatrix `(X, Y)` of `submatrixOfFinset M A B` back to subsets
`X' ⊆ A` and `Y' ⊆ B` of `M` with exact cardinalities `X'.card = X.card` and
`Y'.card = Y.card`. -/
lemma exists_isMonochromaticSubmatrix_of_submatrixOfFinset {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) ℝ} {c : ℝ} {A : Finset (Fin m)} {B : Finset (Fin n)}
    {X : Finset (Fin A.card)} {Y : Finset (Fin B.card)}
    (h : IsMonochromaticSubmatrix (submatrixOfFinset M A B) c X Y) :
    ∃ (X' : Finset (Fin m)) (Y' : Finset (Fin n)),
      X' ⊆ A ∧ Y' ⊆ B ∧ X'.card = X.card ∧ Y'.card = Y.card ∧
      IsMonochromaticSubmatrix M c X' Y' := by
  refine ⟨X.map (A.orderEmbOfFin rfl).toEmbedding,
    Y.map (B.orderEmbOfFin rfl).toEmbedding, ?_, ?_,
    Finset.card_map _, Finset.card_map _, h.submatrixOfFinset⟩
  · intro i hi
    rw [Finset.mem_map] at hi
    obtain ⟨i₀, _, rfl⟩ := hi
    exact Finset.orderEmbOfFin_mem A rfl i₀
  · intro j hj
    rw [Finset.mem_map] at hj
    obtain ⟨j₀, _, rfl⟩ := hj
    exact Finset.orderEmbOfFin_mem B rfl j₀

/-- Projecting a `c`-monochromatic submatrix `(X', Y')` of the Kronecker blow-up `tensorBlowup M`
to a `c`-monochromatic submatrix `(X, Y)` of `M` satisfying `X'.card ≤ n * X.card` and
`Y'.card ≤ m * Y.card`. -/
theorem exists_isMonochromaticSubmatrix_of_tensorBlowup {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) ℝ} {c : ℝ}
    {X' : Finset (Fin m × Fin n)} {Y' : Finset (Fin n × Fin m)}
    (h : IsMonochromaticSubmatrix (tensorBlowup M) c X' Y') :
    ∃ (X : Finset (Fin m)) (Y : Finset (Fin n)),
      X'.card ≤ n * X.card ∧ Y'.card ≤ m * Y.card ∧ IsMonochromaticSubmatrix M c X Y := by
  refine ⟨X'.image Prod.fst, Y'.image Prod.fst, ?_, ?_, ?_⟩
  · have hsub : X' ⊆ (X'.image Prod.fst) ×ˢ (Finset.univ : Finset (Fin n)) := by
      intro p hp
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩
    calc
      X'.card ≤ ((X'.image Prod.fst) ×ˢ (Finset.univ : Finset (Fin n))).card :=
        Finset.card_le_card hsub
      _ = (X'.image Prod.fst).card * n := by simp
      _ = n * (X'.image Prod.fst).card := mul_comm _ _
  · have hsub : Y' ⊆ (Y'.image Prod.fst) ×ˢ (Finset.univ : Finset (Fin m)) := by
      intro q hq
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hq, Finset.mem_univ _⟩
    calc
      Y'.card ≤ ((Y'.image Prod.fst) ×ˢ (Finset.univ : Finset (Fin m))).card :=
        Finset.card_le_card hsub
      _ = (Y'.image Prod.fst).card * m := by simp
      _ = m * (Y'.image Prod.fst).card := mul_comm _ _
  · intro i hi j hj
    rw [Finset.mem_image] at hi hj
    obtain ⟨p, hp, rfl⟩ := hi
    obtain ⟨q, hq, rfl⟩ := hj
    simpa [tensorBlowup_apply] using h p hp q hq

end Monochromatic

/-! ### 2. Maximum Zero Square -/

section MaxZeroSquare

/-- Maximum size `z(M)` of a square all-zero submatrix `M[X × Y]` of an `n × n` real matrix
`M`. -/
noncomputable def maxZeroSquare {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  (@Finset.filter (Finset (Fin n) × Finset (Fin n))
    (fun p ↦ p.1.card = p.2.card ∧ IsMonochromaticSubmatrix M 0 p.1 p.2)
    (Classical.decPred _) Finset.univ).sup (fun p ↦ p.1.card)

/-- Definitional formula for `maxZeroSquare`. -/
lemma maxZeroSquare_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    maxZeroSquare M =
      (@Finset.filter (Finset (Fin n) × Finset (Fin n))
        (fun p ↦ p.1.card = p.2.card ∧ IsMonochromaticSubmatrix M 0 p.1 p.2)
        (Classical.decPred _) Finset.univ).sup (fun p ↦ p.1.card) := by rfl

/-- Any equal-size all-zero submatrix `M[X × Y]` yields `X.card ≤ maxZeroSquare M`. -/
lemma le_maxZeroSquare {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {X Y : Finset (Fin n)} (hcard : X.card = Y.card)
    (hmono : IsMonochromaticSubmatrix M 0 X Y) :
    X.card ≤ maxZeroSquare M := by
  rw [maxZeroSquare_def]
  exact Finset.le_sup (f := fun p : Finset (Fin n) × Finset (Fin n) ↦ p.1.card)
    ((@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ (X, Y)).mpr
      ⟨Finset.mem_univ (X, Y), hcard, hmono⟩)

/-- Any all-zero submatrix `M[X × Y]` with `k ≤ X.card` and `k ≤ Y.card` yields
`k ≤ maxZeroSquare M`. -/
lemma le_maxZeroSquare_of_le {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {X Y : Finset (Fin n)} (hX : k ≤ X.card) (hY : k ≤ Y.card)
    (hmono : IsMonochromaticSubmatrix M 0 X Y) :
    k ≤ maxZeroSquare M := by
  obtain ⟨X₀, hX₀sub, hX₀card⟩ := Finset.exists_subset_card_eq hX
  obtain ⟨Y₀, hY₀sub, hY₀card⟩ := Finset.exists_subset_card_eq hY
  have hle := le_maxZeroSquare (hX₀card.trans hY₀card.symm) (hmono.mono hX₀sub hY₀sub)
  rwa [hX₀card] at hle

/-- Attainment of `maxZeroSquare M`: there exist `X, Y : Finset (Fin n)` of cardinality
`maxZeroSquare M` such that `M[X × Y]` is all-zero. -/
lemma exists_eq_maxZeroSquare {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ∃ (X Y : Finset (Fin n)),
      X.card = maxZeroSquare M ∧ Y.card = maxZeroSquare M ∧
      IsMonochromaticSubmatrix M 0 X Y := by
  rw [maxZeroSquare_def]
  let S : Finset (Finset (Fin n) × Finset (Fin n)) :=
    @Finset.filter (Finset (Fin n) × Finset (Fin n))
      (fun p ↦ p.1.card = p.2.card ∧ IsMonochromaticSubmatrix M 0 p.1 p.2)
      (Classical.decPred _) Finset.univ
  have hne : S.Nonempty := by
    refine ⟨(∅, ∅), (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ (∅, ∅)).mpr ?_⟩
    refine ⟨Finset.mem_univ _, rfl, fun _ hi ↦ ?_⟩
    simp at hi
  obtain ⟨p, hpS, hpsup⟩ := Finset.exists_mem_eq_sup S hne (fun p ↦ p.1.card)
  have hp := (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ p).mp hpS
  refine ⟨p.1, p.2, hpsup.symm, ?_, hp.2.2⟩
  rw [← hp.2.1, hpsup]

/-- `maxZeroSquare M` is at most the matrix order `n`. -/
lemma maxZeroSquare_le_card {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    maxZeroSquare M ≤ n := by
  obtain ⟨X, _, hX, _, _⟩ := exists_eq_maxZeroSquare M
  rw [← hX]
  simpa [Finset.card_univ] using Finset.card_le_univ X

/-- The `n × n` zero matrix satisfies `maxZeroSquare 0 = n`. -/
@[simp]
lemma maxZeroSquare_zero (n : ℕ) :
    maxZeroSquare (0 : Matrix (Fin n) (Fin n) ℝ) = n := by
  refine le_antisymm (maxZeroSquare_le_card _) ?_
  have h : (Finset.univ : Finset (Fin n)).card ≤
      maxZeroSquare (0 : Matrix (Fin n) (Fin n) ℝ) :=
    le_maxZeroSquare rfl (fun _ _ _ _ ↦ rfl)
  simpa using h

end MaxZeroSquare

/-! ### 3. Sparse Low-Rank Zero-Submatrix Lemma -/

section TooSparse

private lemma eq_zero_of_rank_eq_zero {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : M.rank = 0) : M = 0 := by
  by_contra hne
  have hex : ∃ i j, M i j ≠ 0 := by
    by_contra! hall
    exact hne (Matrix.ext hall)
  obtain ⟨i, j, hij⟩ := hex
  let S : Matrix (Fin 1) (Fin 1) ℝ := M.submatrix (fun _ ↦ i) (fun _ ↦ j)
  have hdet : S.det ≠ 0 := by
    simpa [S, Matrix.det_fin_one] using hij
  have hrank1 : S.rank = 1 := by
    simpa using Matrix.rank_of_det_ne_zero hdet
  have hle : S.rank ≤ M.rank := Matrix.rank_submatrix_le M (fun _ ↦ i) (fun _ ↦ j)
  omega

private lemma card_filter_rowDeg_gt_lt {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsBinaryMatrix M)
    (hp : density M ≤ 1 / (8 * (r : ℝ))) :
    2 * (Finset.univ.filter (fun i : Fin n ↦ (n : ℝ) / (4 * (r : ℝ)) < rowDeg M i)).card < n := by
  set X : Finset (Fin n) :=
    Finset.univ.filter (fun i : Fin n ↦ (n : ℝ) / (4 * (r : ℝ)) < rowDeg M i)
  rcases X.eq_empty_or_nonempty with hX | hX
  · simp [hX, hn]
  · have hdeg_nn : ∀ i : Fin n, 0 ≤ rowDeg M i := fun i ↦ by
      rw [rowDeg_def]
      exact Finset.sum_nonneg fun j _ ↦ hM.nonneg i j
    have hsum_lt : ∑ _i ∈ X, (n : ℝ) / (4 * (r : ℝ)) < ∑ i ∈ X, rowDeg M i :=
      Finset.sum_lt_sum_of_nonempty hX fun i hi ↦ (Finset.mem_filter.mp hi).2
    have hsum_le : ∑ i ∈ X, rowDeg M i ≤ onesCount M := by
      rw [← sum_rowDeg_eq_onesCount M]
      exact Finset.sum_le_univ_sum_of_nonneg hdeg_nn
    have hones : onesCount M ≤ (1 / (8 * (r : ℝ))) * ((n : ℝ) * (n : ℝ)) := by
      rw [density_def] at hp
      have hnn : (0 : ℝ) < (n : ℝ) * (n : ℝ) := by positivity
      exact (div_le_iff₀ hnn).mp hp
    have hconst : ∑ _i ∈ X, (n : ℝ) / (4 * (r : ℝ)) =
        (X.card : ℝ) * ((n : ℝ) / (4 * (r : ℝ))) := by
      simp
    have h1 : (X.card : ℝ) * ((n : ℝ) / (4 * (r : ℝ))) <
        (1 / (8 * (r : ℝ))) * ((n : ℝ) * (n : ℝ)) := by
      linarith
    have hcard_lt : ((2 * X.card : ℕ) : ℝ) * ((n : ℝ) / (8 * (r : ℝ))) <
        (n : ℝ) * ((n : ℝ) / (8 * (r : ℝ))) := by
      calc
        ((2 * X.card : ℕ) : ℝ) * ((n : ℝ) / (8 * (r : ℝ)))
            = (X.card : ℝ) * ((n : ℝ) / (4 * (r : ℝ))) := by push_cast; ring
        _ < (1 / (8 * (r : ℝ))) * ((n : ℝ) * (n : ℝ)) := h1
        _ = (n : ℝ) * ((n : ℝ) / (8 * (r : ℝ))) := by ring
    have hpos : (0 : ℝ) < (n : ℝ) / (8 * (r : ℝ)) := by positivity
    have hlt_real : ((2 * X.card : ℕ) : ℝ) < (n : ℝ) :=
      lt_of_mul_lt_mul_right hcard_lt hpos.le
    exact Nat.cast_lt.mp hlt_real

private lemma card_filter_exists_one_le {n r k : ℕ} (hr : 0 < r) (hk : k ≤ r)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsBinaryMatrix M)
    (U : Finset (Fin n)) (g : Fin k → Fin n)
    (hg : ∀ b : Fin k, colDeg M (g b) ≤ (n : ℝ) / (4 * (r : ℝ))) :
    4 * (U.filter (fun i ↦ ∃ b : Fin k, M i (g b) = 1)).card ≤ n := by
  classical
  let S : Fin k → Finset (Fin n) := fun b ↦ Finset.univ.filter (fun i ↦ M i (g b) = 1)
  have hsub : U.filter (fun i ↦ ∃ b : Fin k, M i (g b) = 1) ⊆ Finset.univ.biUnion S := by
    intro i hi
    obtain ⟨_, b, hb⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_biUnion.mpr
      ⟨b, Finset.mem_univ b, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hb⟩⟩
  have hS_le : ∀ b : Fin k, ((S b).card : ℝ) ≤ (n : ℝ) / (4 * (r : ℝ)) := by
    intro b
    have h1 : ((S b).card : ℝ) = ∑ i ∈ S b, M i (g b) := by
      calc
        ((S b).card : ℝ) = ∑ _i ∈ S b, (1 : ℝ) := by simp
        _ = ∑ i ∈ S b, M i (g b) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          exact ((Finset.mem_filter.mp hi).2).symm
    have h2 : ∑ i ∈ S b, M i (g b) ≤ colDeg M (g b) := by
      rw [colDeg_def]
      exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ hM.nonneg i (g b)
    exact le_trans (h1.trans_le h2) (hg b)
  have hcard_le : (U.filter (fun i ↦ ∃ b : Fin k, M i (g b) = 1)).card ≤
      ∑ b : Fin k, (S b).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hreal : ((4 * (U.filter (fun i ↦ ∃ b : Fin k, M i (g b) = 1)).card : ℕ) : ℝ) ≤
      (n : ℝ) := by
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr)
    have hsum_le : ((U.filter (fun i ↦ ∃ b : Fin k, M i (g b) = 1)).card : ℝ) ≤
        (k : ℝ) * ((n : ℝ) / (4 * (r : ℝ))) := by
      calc
        ((U.filter (fun i ↦ ∃ b : Fin k, M i (g b) = 1)).card : ℝ)
            ≤ ∑ b : Fin k, ((S b).card : ℝ) := by exact_mod_cast hcard_le
        _ ≤ ∑ _b : Fin k, (n : ℝ) / (4 * (r : ℝ)) :=
          Finset.sum_le_sum fun b _ ↦ hS_le b
        _ = (k : ℝ) * ((n : ℝ) / (4 * (r : ℝ))) := by simp
    have hkr : (k : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hk
    have hmul : (k : ℝ) * ((n : ℝ) / (4 * (r : ℝ))) ≤ (n : ℝ) / 4 := by
      calc
        (k : ℝ) * ((n : ℝ) / (4 * (r : ℝ)))
            ≤ (r : ℝ) * ((n : ℝ) / (4 * (r : ℝ))) :=
              mul_le_mul_of_nonneg_right hkr (by positivity)
        _ = (n : ℝ) / 4 := by field_simp
    push_cast
    linarith
  exact Nat.cast_le.mp hreal

private lemma exists_submatrix_eq_one_of_lt_quarter {n r : ℕ} (hr : 0 < r)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsBinaryMatrix M)
    (hz : 4 * maxZeroSquare M < n)
    {X' Y' : Finset (Fin n)}
    (hX' : n < 2 * X'.card) (hY' : n < 2 * Y'.card)
    (hdegX : ∀ i ∈ X', rowDeg M i ≤ (n : ℝ) / (4 * (r : ℝ)))
    (hdegY : ∀ j ∈ Y', colDeg M j ≤ (n : ℝ) / (4 * (r : ℝ))) :
    ∀ k : ℕ, k ≤ r + 1 →
      ∃ (f g : Fin k → Fin n),
        (∀ a, f a ∈ X') ∧ (∀ b, g b ∈ Y') ∧
        ∀ a b : Fin k, M (f a) (g b) = if a = b then 1 else 0 := by
  intro k hk
  induction k with
  | zero =>
    exact ⟨Fin.elim0, Fin.elim0, fun a ↦ Fin.elim0 a, fun b ↦ Fin.elim0 b, fun a ↦ Fin.elim0 a⟩
  | succ k ih =>
    classical
    obtain ⟨f, g, hf, hg, hfg⟩ := ih (Nat.le_of_succ_le hk)
    have hkr : k ≤ r := Nat.le_of_succ_le_succ hk
    let X₀ : Finset (Fin n) := X'.filter (fun i ↦ ∃ b : Fin k, M i (g b) = 1)
    let Y₀ : Finset (Fin n) := Y'.filter (fun j ↦ ∃ a : Fin k, M (f a) j = 1)
    have hX₀_le : 4 * X₀.card ≤ n :=
      card_filter_exists_one_le hr hkr hM X' g fun b ↦ hdegY (g b) (hg b)
    have hY₀_le : 4 * Y₀.card ≤ n := by
      have hMT : IsBinaryMatrix Mᵀ :=
        isBinaryMatrix_iff.mpr fun j i ↦ isBinaryMatrix_iff.mp hM i j
      have hdegMT : ∀ a : Fin k, colDeg Mᵀ (f a) ≤ (n : ℝ) / (4 * (r : ℝ)) := by
        intro a
        have hcol : colDeg Mᵀ (f a) = rowDeg M (f a) := by
          rw [colDeg_def, rowDeg_def]
          simp
        rw [hcol]
        exact hdegX (f a) (hf a)
      have hY₀_eq : Y₀ = Y'.filter (fun j ↦ ∃ a : Fin k, Mᵀ j (f a) = 1) :=
        Finset.filter_congr fun j _ ↦ by simp
      rw [hY₀_eq]
      exact card_filter_exists_one_le hr hkr hMT Y' f hdegMT
    have hX₀_sub : X₀ ⊆ X' := Finset.filter_subset _ _
    have hY₀_sub : Y₀ ⊆ Y' := Finset.filter_subset _ _
    have hXrem : maxZeroSquare M + 1 ≤ (X' \ X₀).card := by
      rw [Finset.card_sdiff_of_subset hX₀_sub]
      have hle : X₀.card ≤ X'.card := Finset.card_le_card hX₀_sub
      omega
    have hYrem : maxZeroSquare M + 1 ≤ (Y' \ Y₀).card := by
      rw [Finset.card_sdiff_of_subset hY₀_sub]
      have hle : Y₀.card ≤ Y'.card := Finset.card_le_card hY₀_sub
      omega
    have hnot_zero : ¬ IsMonochromaticSubmatrix M 0 (X' \ X₀) (Y' \ Y₀) := by
      intro hmono
      have hle := le_maxZeroSquare_of_le hXrem hYrem hmono
      omega
    rw [isMonochromaticSubmatrix_iff] at hnot_zero
    push Not at hnot_zero
    obtain ⟨i₀, hi₀, j₀, hj₀, hMne⟩ := hnot_zero
    have hMone : M i₀ j₀ = 1 := (isBinaryMatrix_iff.mp hM i₀ j₀).resolve_left hMne
    have hi₀_mem : i₀ ∈ X' := (Finset.mem_sdiff.mp hi₀).1
    have hi₀_not : i₀ ∉ X₀ := (Finset.mem_sdiff.mp hi₀).2
    have hj₀_mem : j₀ ∈ Y' := (Finset.mem_sdiff.mp hj₀).1
    have hj₀_not : j₀ ∉ Y₀ := (Finset.mem_sdiff.mp hj₀).2
    refine ⟨Fin.snoc f i₀, Fin.snoc g j₀, ?_, ?_, ?_⟩
    · intro a
      refine Fin.lastCases ?_ (fun a₀ ↦ ?_) a
      · simpa using hi₀_mem
      · simpa using hf a₀
    · intro b
      refine Fin.lastCases ?_ (fun b₀ ↦ ?_) b
      · simpa using hj₀_mem
      · simpa using hg b₀
    · intro a b
      refine Fin.lastCases ?_ (fun a₀ ↦ ?_) a <;> refine Fin.lastCases ?_ (fun b₀ ↦ ?_) b
      · simpa using hMone
      · have hne : (Fin.last k : Fin (k + 1)) ≠ Fin.castSucc b₀ := (Fin.castSucc_lt_last b₀).ne'
        rw [Fin.snoc_last, Fin.snoc_castSucc, ite_eq_right (fun h ↦ False.elim (hne h))]
        have hne1 : M i₀ (g b₀) ≠ 1 := fun h1 ↦
          hi₀_not (Finset.mem_filter.mpr ⟨hi₀_mem, b₀, h1⟩)
        exact (isBinaryMatrix_iff.mp hM i₀ (g b₀)).resolve_right hne1
      · have hne : (Fin.castSucc a₀ : Fin (k + 1)) ≠ Fin.last k := (Fin.castSucc_lt_last a₀).ne
        rw [Fin.snoc_castSucc, Fin.snoc_last, ite_eq_right (fun h ↦ False.elim (hne h))]
        have hne1 : M (f a₀) j₀ ≠ 1 := fun h1 ↦
          hj₀_not (Finset.mem_filter.mpr ⟨hj₀_mem, a₀, h1⟩)
        exact (isBinaryMatrix_iff.mp hM (f a₀) j₀).resolve_right hne1
      · simp only [Fin.snoc_castSucc, Fin.castSucc_inj]
        exact hfg a₀ b₀

/-- Any `n × n` binary matrix `M` with `M.rank ≤ r` and `density M ≤ 1 / (8 * r)` contains an
all-zero square submatrix of order at least `n / 4`. -/
theorem lemma_toosparse {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : IsBinaryMatrix M) (hr : M.rank ≤ r)
    (hp : density M ≤ 1 / (8 * (r : ℝ))) :
    (n : ℝ) / 4 ≤ (maxZeroSquare M : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have hrank0 : M.rank = 0 := Nat.eq_zero_of_le_zero hr
    have hM0 : M = 0 := eq_zero_of_rank_eq_zero hrank0
    rw [hM0, maxZeroSquare_zero]
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  by_contra! hlt
  have hz : 4 * maxZeroSquare M < n := by
    have hmul : (4 * maxZeroSquare M : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast hmul
  classical
  let X : Finset (Fin n) :=
    Finset.univ.filter (fun i : Fin n ↦ (n : ℝ) / (4 * (r : ℝ)) < rowDeg M i)
  let Y : Finset (Fin n) :=
    Finset.univ.filter (fun j : Fin n ↦ (n : ℝ) / (4 * (r : ℝ)) < colDeg M j)
  let X' : Finset (Fin n) := Finset.univ \ X
  let Y' : Finset (Fin n) := Finset.univ \ Y
  have hX_lt : 2 * X.card < n := card_filter_rowDeg_gt_lt hn hr_pos hM hp
  have hY_lt : 2 * Y.card < n := by
    have hMT : IsBinaryMatrix Mᵀ :=
      isBinaryMatrix_iff.mpr fun j i ↦ isBinaryMatrix_iff.mp hM i j
    have hpT : density Mᵀ ≤ 1 / (8 * (r : ℝ)) := by rwa [density_transpose]
    have hfilt : Y = Finset.univ.filter
        (fun j : Fin n ↦ (n : ℝ) / (4 * (r : ℝ)) < rowDeg Mᵀ j) := by
      ext j
      have hrow : rowDeg Mᵀ j = colDeg M j := by
        rw [rowDeg_def, colDeg_def]
        simp
      simp [Y, hrow]
    rw [hfilt]
    exact card_filter_rowDeg_gt_lt hn hr_pos hMT hpT
  have hX' : n < 2 * X'.card := by
    have hcard : X'.card = n - X.card := by
      simp [X', Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ]
    omega
  have hY' : n < 2 * Y'.card := by
    have hcard : Y'.card = n - Y.card := by
      simp [Y', Finset.card_sdiff_of_subset (Finset.subset_univ Y), Finset.card_univ]
    omega
  have hdegX : ∀ i ∈ X', rowDeg M i ≤ (n : ℝ) / (4 * (r : ℝ)) := by
    intro i hi
    have hi_not : i ∉ X := (Finset.mem_sdiff.mp hi).2
    simpa [X] using hi_not
  have hdegY : ∀ j ∈ Y', colDeg M j ≤ (n : ℝ) / (4 * (r : ℝ)) := by
    intro j hj
    have hj_not : j ∉ Y := (Finset.mem_sdiff.mp hj).2
    simpa [Y] using hj_not
  obtain ⟨f, g, _, _, hfg⟩ := exists_submatrix_eq_one_of_lt_quarter hr_pos hM hz hX' hY'
    hdegX hdegY (r + 1) le_rfl
  have hsub_one : M.submatrix f g = (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) := by
    ext a b
    simp [Matrix.submatrix_apply, Matrix.one_apply, hfg a b]
  have hrank_le : (M.submatrix f g).rank ≤ M.rank := Matrix.rank_submatrix_le M f g
  rw [hsub_one, Matrix.rank_one, Fintype.card_fin] at hrank_le
  omega

/-- Ceiling natural-number form of `lemma_toosparse`: `(n + 3) / 4 ≤ maxZeroSquare M`. -/
theorem lemma_toosparse_nat {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : IsBinaryMatrix M) (hr : M.rank ≤ r)
    (hp : density M ≤ 1 / (8 * (r : ℝ))) :
    (n + 3) / 4 ≤ maxZeroSquare M := by
  have hreal : (n : ℝ) ≤ 4 * (maxZeroSquare M : ℝ) := by
    linarith [lemma_toosparse M hM hr hp]
  have hnat : n ≤ 4 * maxZeroSquare M := by exact_mod_cast hreal
  omega

/-- Floor natural-number form of `lemma_toosparse`: `n / 4 ≤ maxZeroSquare M`. -/
theorem lemma_toosparse_floor {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : IsBinaryMatrix M) (hr : M.rank ≤ r)
    (hp : density M ≤ 1 / (8 * (r : ℝ))) :
    n / 4 ≤ maxZeroSquare M := by
  have h := lemma_toosparse_nat M hM hr hp
  omega

end TooSparse

end Papers.arxiv_2311_18524
