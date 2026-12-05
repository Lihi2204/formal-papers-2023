module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Bharadwaj, Osman Asif Malik, Riley
   Murray, Laura Grigori, Aydin Buluc, James Demmel, "Fast Exact Leverage Score Sampling from
   Khatri-Rao Products with Applications to Tensor Decomposition", arXiv:2301.12584,
   https://arxiv.org/abs/2301.12584. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12584.RowSampler

import Mathlib.Tactic.FinCases

/-!
# Sparse Nonzero Partitioning and Appendix A.8 Leaf-Count Erratum

This module formalizes the row-major greedy nonzero-segment partition underlying Corollary A.1
(Appendix A.8, lines 1590–1605) of Bharadwaj, Malik,
Murray, Grigori, Buluc, and Demmel (`arXiv:2301.12584`) under standard Lean axioms, together with
our counterexample and sharp repair for the paper's overstated greedy leaf-count bound:

1. **Matrix and segment nonzero counters (`rowNnz`, `segmentNnz`, `matrixNnz`, `sparseRowDot`,
   `rowQuadWeight_eq_zero_of_rowNnz_eq_zero`, `rowQuadWeight_allOnes_eq_sparseRowDot_sq`)**: row,
   contiguous-segment, and full-matrix nonzero entry counts, segment additivity/monotonicity,
   vanishing quadratic weights on zero rows, and sparse dot-product evaluation.
2. **Row-major greedy sparse partition (`sparseGreedySegments`,
   `sparseGreedySegments_length_eq_one_of_le`, `sparseGreedySegments_length_le_div_succ`,
   `sparseGreedySegments_pred_mul_sq_le`, `sparseGreedySegments_clog_le`)**: contiguous nonempty
   partition of `[0, I)` with per-segment capacity `segmentNnz U lo hi ≤ R ^ 2`, consecutive-pair
   overflow `R ^ 2 < segmentNnz U lo_m hi_{m+1}`, single-leaf collapse when `matrixNnz U ≤ R ^ 2`,
   the sharp upper bound `L ≤ 2 * (matrixNnz U / (R ^ 2 + 1)) + 1`, and balanced depth bound
   `Nat.clog 2 L ≤ Nat.clog 2 ⌈I / R⌉ + 1`.
3. **Sorted per-leaf nonzero row lists (`sparseLeafRows`, `sum_rowNnz_sparseLeafRows`)**: strictly
   increasing deduplicated nonzero row indices covering `[lo, hi)`.
4. **Appendix A.8 leaf-count erratum (`erratumSparseLeafCountU`,
   `erratumSparseLeafCount_counterexample`, `erratumSparseLeafCount_no_partition_le_six`)**:
   explicit `13 × 2` alternating matrix with `matrixNnz = 20` falsifying the Appendix A.8 bound
   `L ≤ ⌈nnz(U) / R^2⌉ + 1 = 6` (`L = 7 > 6`, and no contiguous partition into segments of
   `≤ R^2 = 4` nonzeros has `≤ 6` leaves), while satisfying `7 ≤ 2 * (20 / 5) + 1 = 9`.

## Main declarations

- `Papers.arxiv_2301_12584.rowNnz`, `segmentNnz`, `matrixNnz`, `segmentNnz_zero_self`,
  `segmentNnz_split`, `rowNnz_le`, `matrixNnz_le`, `rowQuadWeight_eq_zero_of_rowNnz_eq_zero`,
  `rowDist_eq_zero_of_rowNnz_eq_zero`, `sparseRowDot`,
  `rowQuadWeight_allOnes_eq_sparseRowDot_sq`.
- `Papers.arxiv_2301_12584.sparseGreedySegments`, `sparseGreedySegments_nonempty`,
  `sparseGreedySegments_length_pos`, `sparseGreedySegments_endpoints`,
  `sparseGreedySegments_mem_spec`, `sparseGreedySegments_chain_overflow`,
  `sparseGreedySegments_length_eq_one_of_le`, `sparseGreedySegments_length_le_div_succ`,
  `sparseGreedySegments_pred_mul_le`, `sparseGreedySegments_pred_le_div`,
  `sparseGreedySegments_pred_mul_sq_le`, `sparseGreedySegments_length_le_ceilDiv`,
  `sparseGreedySegments_clog_le`.
- `Papers.arxiv_2301_12584.sparseLeafRows`, `mem_sparseLeafRows`, `sparseLeafRows_pairwise_lt`,
  `sparseLeafRows_nodup`, `sum_rowNnz_sparseLeafRows`, `sum_rowNnz_sparseLeafRows_le`.
- `Papers.arxiv_2301_12584.erratumSparseLeafCountU`,
  `erratumSparseLeafCount_counterexample`, `erratumSparseLeafCount_no_partition_le_six`.

## Source correspondence

- `neurips_2023.tex`, Appendix A.8 (`\label{appendix:sparse_input_extension}`, Corollary A.1
  `\label{cor:sparse_inputs}`, lines 1590–1605).

## Formalization Notes

- Appendix A.8 (lines 1598–1601 of `neurips_2023.tex`): claims that partitioning `[0, I)` into
  segments with `≤ R ^ 2` nonzeros yields at most `⌈nnz(U) / R^2⌉ + 1` leaves. This is false
  even for the greedy partition (`erratumSparseLeafCount_counterexample`: on a `13 × 2` alternating
  matrix with `nnz = 20`, `L = 7 > 6 = ⌈20 / 4⌉ + 1`, and
  `erratumSparseLeafCount_no_partition_le_six` shows no valid contiguous partition has `≤ 6`
  leaves). Every greedy partition instead obeys the sharp bound `L ≤ 2 * (nnz(U) / (R ^ 2 + 1)) + 1`
  (`sparseGreedySegments_length_le_div_succ`).
-/

public section

namespace Papers.arxiv_2301_12584

/-! ### 1. Matrix and Segment Nonzero Counts and Zero-Row Properties -/

/-- Number of nonzero entries in row `s` of `U : Matrix (Fin I) (Fin R) ℝ`. -/
noncomputable def rowNnz {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) (s : Fin I) : ℕ :=
  (Finset.univ.filter fun r : Fin R ↦ U s r ≠ 0).card

/-- Definitional expansion of `rowNnz`. -/
theorem rowNnz_def {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) (s : Fin I) :
    rowNnz U s = (Finset.univ.filter fun r : Fin R ↦ U s r ≠ 0).card := by rfl

@[simp, grind =]
theorem rowNnz_zero {I R : ℕ} (s : Fin I) : rowNnz (0 : Matrix (Fin I) (Fin R) ℝ) s = 0 := by
  simp [rowNnz_def]

@[simp]
theorem rowNnz_eq_zero_iff {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) (s : Fin I) :
    rowNnz U s = 0 ↔ ∀ r : Fin R, U s r = 0 := by
  simp [rowNnz_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- Every row of `U : Matrix (Fin I) (Fin R) ℝ` has at most `R` nonzero entries. -/
theorem rowNnz_le {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) (s : Fin I) : rowNnz U s ≤ R := by
  rw [rowNnz_def]; exact le_trans (Finset.card_filter_le _ _) (by simp)

/-- Number of nonzero entries of `U` in the contiguous row interval `[lo, hi)`. -/
noncomputable def segmentNnz {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) (lo hi : ℕ) : ℕ :=
  ∑ s : Fin I, if lo ≤ s.1 ∧ s.1 < hi then rowNnz U s else 0

/-- Definitional expansion of `segmentNnz`. -/
theorem segmentNnz_def {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) (lo hi : ℕ) :
    segmentNnz U lo hi = ∑ s : Fin I, if lo ≤ s.1 ∧ s.1 < hi then rowNnz U s else 0 := by rfl

/-- Total number of nonzero entries across all rows of `U`. -/
noncomputable def matrixNnz {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) : ℕ :=
  ∑ s : Fin I, rowNnz U s

/-- Definitional expansion of `matrixNnz`. -/
theorem matrixNnz_def {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) :
    matrixNnz U = ∑ s : Fin I, rowNnz U s := by rfl

@[simp, grind =]
theorem segmentNnz_self {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) (k : ℕ) :
    segmentNnz U k k = 0 := by
  rw [segmentNnz_def]; exact Finset.sum_eq_zero fun s _ ↦ by split_ifs <;> omega

@[simp, grind =]
theorem segmentNnz_zero_matrix {I R : ℕ} (lo hi : ℕ) :
    segmentNnz (0 : Matrix (Fin I) (Fin R) ℝ) lo hi = 0 := by simp [segmentNnz_def]

@[simp, grind =]
theorem matrixNnz_zero {I R : ℕ} : matrixNnz (0 : Matrix (Fin I) (Fin R) ℝ) = 0 := by
  simp [matrixNnz_def]

/-- Over `[0, I)`, `segmentNnz U 0 I` equals `matrixNnz U`. -/
@[simp, grind =]
theorem segmentNnz_zero_self {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) :
    segmentNnz U 0 I = matrixNnz U := by simp [segmentNnz_def, matrixNnz_def, Fin.is_lt]

/-- Additivity of `segmentNnz` when splitting `[lo, hi)` at `mid`. -/
theorem segmentNnz_split {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    {lo mid hi : ℕ} (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    segmentNnz U lo hi = segmentNnz U lo mid + segmentNnz U mid hi := by
  simp only [segmentNnz_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs <;> omega

/-- Single-row segment `[s, s + 1)` has nonzero count `rowNnz U s`. -/
theorem segmentNnz_singleton {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) (s : Fin I) :
    segmentNnz U s.1 (s.1 + 1) = rowNnz U s := by
  rw [segmentNnz_def, Finset.sum_eq_single s]
  · simp
  · intro t _ ht; have : t.1 ≠ s.1 := fun h ↦ ht (Fin.ext h); split_ifs <;> omega
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Monotonicity of `segmentNnz` under interval inclusion `[lo₁, hi₁) ⊆ [lo₂, hi₂)`. -/
theorem segmentNnz_mono {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    {lo₁ lo₂ hi₁ hi₂ : ℕ} (hlo : lo₂ ≤ lo₁) (hhi : hi₁ ≤ hi₂) :
    segmentNnz U lo₁ hi₁ ≤ segmentNnz U lo₂ hi₂ := by
  rw [segmentNnz_def, segmentNnz_def]
  exact Finset.sum_le_sum fun s _ ↦ by split_ifs <;> omega

/-- Total nonzero count of an `I × R` matrix is at most `I * R`. -/
theorem matrixNnz_le {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) : matrixNnz U ≤ I * R := by
  calc matrixNnz U = ∑ s : Fin I, rowNnz U s := matrixNnz_def U
    _ ≤ ∑ _s : Fin I, R := Finset.sum_le_sum fun s _ ↦ rowNnz_le U s
    _ = I * R := by simp

/-- Any row with `rowNnz U s = 0` has zero quadratic weight `rowQuadWeight h U Y s = 0`. -/
theorem rowQuadWeight_eq_zero_of_rowNnz_eq_zero {I R : ℕ} (h : Fin R → ℝ)
    (U : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin R) (Fin R) ℝ)
    {s : Fin I} (hs : rowNnz U s = 0) : rowQuadWeight h U Y s = 0 := by
  have hz : ∀ r : Fin R, U s r = 0 := (rowNnz_eq_zero_iff U s).mp hs
  simp [rowQuadWeight_def, Matrix.vecMulVec_apply, hz]

/-- Any row with `rowNnz U s = 0` has zero normalized sampling probability `rowDist h U Y s = 0`. -/
theorem rowDist_eq_zero_of_rowNnz_eq_zero {I R : ℕ} (h : Fin R → ℝ)
    (U : Matrix (Fin I) (Fin R) ℝ) (Y : Matrix (Fin R) (Fin R) ℝ)
    {s : Fin I} (hs : rowNnz U s = 0) : rowDist h U Y s = 0 := by
  rw [rowDist_def, rowQuadWeight_eq_zero_of_rowNnz_eq_zero h U Y hs, mul_zero]

/-- Sparse inner product `∑_{r : U s r ≠ 0} U s r * h r` skipping zero entries of row `s`. -/
noncomputable def sparseRowDot {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (h : Fin R → ℝ) (s : Fin I) : ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin R ↦ U s r ≠ 0), U s r * h r

/-- Definitional expansion of `sparseRowDot`. -/
theorem sparseRowDot_def {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (h : Fin R → ℝ) (s : Fin I) :
    sparseRowDot U h s =
      ∑ r ∈ Finset.univ.filter (fun r : Fin R ↦ U s r ≠ 0), U s r * h r := by rfl

/-- `sparseRowDot U h s` equals the full dense inner product `∑ r : Fin R, U s r * h r`. -/
theorem sparseRowDot_eq_sum {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (h : Fin R → ℝ) (s : Fin I) : sparseRowDot U h s = ∑ r : Fin R, U s r * h r := by
  rw [sparseRowDot_def, Finset.sum_filter]
  exact Finset.sum_congr rfl fun r _ ↦ by by_cases hr : U s r = 0 <;> simp [hr]

/-- For `Y = Matrix.of 1`, `rowQuadWeight h U (Matrix.of 1) s = (sparseRowDot U h s) ^ 2`. -/
theorem rowQuadWeight_allOnes_eq_sparseRowDot_sq {I R : ℕ} (h : Fin R → ℝ)
    (U : Matrix (Fin I) (Fin R) ℝ) (s : Fin I) :
    rowQuadWeight h U (Matrix.of 1) s = (sparseRowDot U h s) ^ 2 := by
  rw [sparseRowDot_eq_sum, rowQuadWeight_def, genInner_def, sq]
  simp only [Matrix.vecMulVec_apply, Matrix.of_apply, Pi.one_apply, mul_one,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### 2. Row-Major Greedy Sparse Segment Partition -/

private noncomputable def greedySegmentsAux {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) :
    ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | curLo, k, 0 => [(curLo, k)]
  | curLo, k, rem + 1 =>
    if segmentNnz U curLo (k + 1) ≤ R ^ 2 then
      greedySegmentsAux U curLo (k + 1) rem
    else
      (curLo, k) :: greedySegmentsAux U k (k + 1) rem

/-- Row-major greedy partition of `[0, I)` into contiguous segments of nonzero count `≤ R ^ 2`
(empty when `I = 0` or `R = 0`). -/
noncomputable def sparseGreedySegments {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) :
    List (ℕ × ℕ) :=
  if 0 < I ∧ 0 < R then greedySegmentsAux U 0 1 (I - 1) else []

private theorem greedySegmentsAux_nonempty {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) :
    ∀ curLo k rem, greedySegmentsAux U curLo k rem ≠ []
  | _, _, 0 => by simp [greedySegmentsAux]
  | curLo, k, rem + 1 => by
    simp only [greedySegmentsAux]
    split_ifs
    · exact greedySegmentsAux_nonempty U curLo (k + 1) rem
    · simp

private theorem greedySegmentsAux_ends {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) :
    ∀ curLo k rem,
      let segs := greedySegmentsAux U curLo k rem
      let hne := greedySegmentsAux_nonempty U curLo k rem
      (segs.head hne).1 = curLo ∧ k ≤ (segs.head hne).2 ∧ (segs.getLast hne).2 = k + rem
  | curLo, k, 0 => by simp [greedySegmentsAux]
  | curLo, k, rem + 1 => by
    dsimp only [greedySegmentsAux]
    split_ifs with hle
    · obtain ⟨h1, h2, h3⟩ := greedySegmentsAux_ends U curLo (k + 1) rem
      exact ⟨h1, by omega, by omega⟩
    · obtain ⟨_, _, h3⟩ := greedySegmentsAux_ends U k (k + 1) rem
      refine ⟨rfl, le_rfl, ?_⟩
      rw [List.getLast_cons (greedySegmentsAux_nonempty U k (k + 1) rem)]
      omega

private theorem greedySegmentsAux_spec {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) (hR : 0 < R) :
    ∀ rem curLo k, curLo < k → k + rem = I → segmentNnz U curLo k ≤ R ^ 2 →
      let segs := greedySegmentsAux U curLo k rem
      (∀ p ∈ segs, p.1 < p.2 ∧ p.2 ≤ I ∧ segmentNnz U p.1 p.2 ≤ R ^ 2) ∧
      (∀ (m : ℕ) (hm : m + 1 < segs.length),
        (segs[m]).2 = (segs[m + 1]).1 ∧ R ^ 2 < segmentNnz U (segs[m]).1 (segs[m + 1]).2)
  | 0, curLo, k, hlt, hkI, hcur => by
    refine ⟨fun p hp ↦ ?_, fun m hm ↦ by simp [greedySegmentsAux] at hm⟩
    simp only [greedySegmentsAux, List.mem_singleton] at hp
    subst hp; exact ⟨hlt, by omega, hcur⟩
  | rem + 1, curLo, k, hlt, hkI, hcur => by
    dsimp only [greedySegmentsAux]
    split_ifs with hle
    · exact greedySegmentsAux_spec U hR rem curLo (k + 1) (by omega) (by omega) hle
    · have hk_lt : k < I := by omega
      have hrow : segmentNnz U k (k + 1) ≤ R ^ 2 := by
        rw [segmentNnz_singleton U ⟨k, hk_lt⟩]
        exact le_trans (rowNnz_le U ⟨k, hk_lt⟩) (by nlinarith)
      obtain ⟨hmem, hadj⟩ :=
        greedySegmentsAux_spec U hR rem k (k + 1) (lt_add_one k) (by omega) hrow
      refine ⟨fun p hp ↦ ?_, fun m hm ↦ ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨hlt, hk_lt.le, hcur⟩
        · exact hmem p hp'
      · cases m with
        | zero =>
          obtain ⟨hhd1, hhd2, _⟩ := greedySegmentsAux_ends U k (k + 1) rem
          have h0 : (greedySegmentsAux U k (k + 1) rem)[0]'(by simpa using hm) =
              (greedySegmentsAux U k (k + 1) rem).head
                (greedySegmentsAux_nonempty U k (k + 1) rem) :=
            List.getElem_zero _
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, h0]
          exact ⟨hhd1.symm, lt_of_lt_of_le (not_le.mp hle) (segmentNnz_mono U le_rfl hhd2)⟩
        | succ m' =>
          simp only [List.getElem_cons_succ]
          exact hadj m' (by simpa using hm)

/-- For `0 < I` and `0 < R`, `sparseGreedySegments U` is non-empty. -/
theorem sparseGreedySegments_nonempty {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (hI : 0 < I) (hR : 0 < R) : sparseGreedySegments U ≠ [] := by
  simp only [sparseGreedySegments, hI, hR, and_self, ↓reduceIte]
  exact greedySegmentsAux_nonempty U 0 1 (I - 1)

/-- Positive leaf count `0 < (sparseGreedySegments U).length` for `0 < I` and `0 < R`. -/
theorem sparseGreedySegments_length_pos {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (hI : 0 < I) (hR : 0 < R) : 0 < (sparseGreedySegments U).length :=
  List.length_pos_iff.mpr (sparseGreedySegments_nonempty U hI hR)

/-- First greedy segment starts at `0` and last greedy segment ends at `I`. -/
theorem sparseGreedySegments_endpoints {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (hI : 0 < I) (hR : 0 < R) :
    ((sparseGreedySegments U).head (sparseGreedySegments_nonempty U hI hR)).1 = 0 ∧
    ((sparseGreedySegments U).getLast (sparseGreedySegments_nonempty U hI hR)).2 = I := by
  generalize_proofs hne
  revert hne
  simp only [sparseGreedySegments, hI, hR, and_self, ↓reduceIte]
  intro _
  obtain ⟨h1, _, h3⟩ := greedySegmentsAux_ends U 0 1 (I - 1)
  exact ⟨h1, by omega⟩

/-- Every segment `(lo, hi) ∈ sparseGreedySegments U` satisfies `lo < hi ≤ I` and
`segmentNnz U lo hi ≤ R ^ 2`. -/
theorem sparseGreedySegments_mem_spec {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    {p : ℕ × ℕ} (hp : p ∈ sparseGreedySegments U) :
    p.1 < p.2 ∧ p.2 ≤ I ∧ segmentNnz U p.1 p.2 ≤ R ^ 2 := by
  unfold sparseGreedySegments at hp
  split_ifs at hp with hIR
  · have hrow : segmentNnz U 0 1 ≤ R ^ 2 := by
      have h0 := segmentNnz_singleton U ⟨0, hIR.1⟩
      exact le_trans (h0 ▸ rowNnz_le U ⟨0, hIR.1⟩) (by have := hIR.2; nlinarith)
    exact (greedySegmentsAux_spec U hIR.2 (I - 1) 0 1 Nat.zero_lt_one (by omega) hrow).1 p hp
  · simp at hp

/-- Consecutive segments in `sparseGreedySegments U` are contiguous (`hi_m = lo_{m+1}`) and
jointly exceed `R ^ 2` nonzeros (`R ^ 2 < segmentNnz U lo_m hi_{m+1}`). -/
theorem sparseGreedySegments_chain_overflow {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    {m : ℕ} (hm : m + 1 < (sparseGreedySegments U).length) :
    ((sparseGreedySegments U)[m]).2 = ((sparseGreedySegments U)[m + 1]).1 ∧
      R ^ 2 < segmentNnz U ((sparseGreedySegments U)[m]).1 ((sparseGreedySegments U)[m + 1]).2 := by
  revert hm
  unfold sparseGreedySegments
  split_ifs with hIR
  · intro hm
    have hrow : segmentNnz U 0 1 ≤ R ^ 2 := by
      have h0 := segmentNnz_singleton U ⟨0, hIR.1⟩
      exact le_trans (h0 ▸ rowNnz_le U ⟨0, hIR.1⟩) (by have := hIR.2; nlinarith)
    exact (greedySegmentsAux_spec U hIR.2 (I - 1) 0 1 Nat.zero_lt_one (by omega) hrow).2 m hm
  · simp

private theorem greedySegmentsAux_greedy {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) :
    ∀ rem curLo k, k + rem = I →
      ∀ p ∈ greedySegmentsAux U curLo k rem, p.2 < I → R ^ 2 < segmentNnz U p.1 (p.2 + 1)
  | 0, curLo, k, hkI, p, hp, hlt => by
    simp only [greedySegmentsAux, List.mem_singleton] at hp
    subst hp; omega
  | rem + 1, curLo, k, hkI, p, hp, hlt => by
    dsimp only [greedySegmentsAux] at hp
    split_ifs at hp with hle
    · exact greedySegmentsAux_greedy U rem curLo (k + 1) (by omega) p hp hlt
    · rcases List.mem_cons.mp hp with rfl | hp'
      · exact not_le.mp hle
      · exact greedySegmentsAux_greedy U rem k (k + 1) (by omega) p hp' hlt

/-- Greedy maximality of `sparseGreedySegments U`: every non-terminal segment `(lo, hi)` stops
only because appending row `hi` would exceed `R ^ 2` nonzeros. -/
theorem sparseGreedySegments_greedy {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    {p : ℕ × ℕ} (hp : p ∈ sparseGreedySegments U) (hlt : p.2 < I) :
    R ^ 2 < segmentNnz U p.1 (p.2 + 1) := by
  unfold sparseGreedySegments at hp
  split_ifs at hp with hIR
  · exact greedySegmentsAux_greedy U (I - 1) 0 1 (by omega) p hp hlt
  · simp at hp

private theorem greedy_partition_unique {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) :
    ∀ (l₁ l₂ : List (ℕ × ℕ)) (start : ℕ) (hne₁ : l₁ ≠ []) (hne₂ : l₂ ≠ []),
      (l₁.head hne₁).1 = start → (l₂.head hne₂).1 = start →
      (l₁.getLast hne₁).2 = I → (l₂.getLast hne₂).2 = I →
      (∀ p ∈ l₁, p.1 < p.2 ∧ p.2 ≤ I ∧ segmentNnz U p.1 p.2 ≤ R ^ 2) →
      (∀ p ∈ l₂, p.1 < p.2 ∧ p.2 ≤ I ∧ segmentNnz U p.1 p.2 ≤ R ^ 2) →
      (∀ (m : ℕ) (hm : m + 1 < l₁.length), (l₁[m]).2 = (l₁[m + 1]).1) →
      (∀ (m : ℕ) (hm : m + 1 < l₂.length), (l₂[m]).2 = (l₂[m + 1]).1) →
      (∀ p ∈ l₁, p.2 < I → R ^ 2 < segmentNnz U p.1 (p.2 + 1)) →
      (∀ p ∈ l₂, p.2 < I → R ^ 2 < segmentNnz U p.1 (p.2 + 1)) →
      l₁ = l₂
  | [], _, _, hne₁, _, _, _, _, _, _, _, _, _, _, _ => False.elim (hne₁ rfl)
  | _, [], _, _, hne₂, _, _, _, _, _, _, _, _, _, _ => False.elim (hne₂ rfl)
  | [p], [q], start, _, _, hs₁, hs₂, he₁, he₂, _, _, _, _, _, _ => by
    simp only [List.head_cons, List.getLast_singleton] at hs₁ hs₂ he₁ he₂
    exact congrArg (· :: []) (Prod.ext (hs₁.trans hs₂.symm) (he₁.trans he₂.symm))
  | [p], q₁ :: q₂ :: qs, start, _, _, hs₁, hs₂, he₁, _, hm₁, hm₂, _, hadj₂, _, hg₂ => by
    simp only [List.head_cons, List.getLast_singleton] at hs₁ hs₂ he₁
    have hq₁ := hm₂ q₁ (by simp)
    have hq₂ := hm₂ q₂ (by simp)
    have hq12 : q₁.2 = q₂.1 := hadj₂ 0 (by simp)
    have hqlt : q₁.2 < I := by omega
    have hovf := hg₂ q₁ (by simp) hqlt
    have hle : segmentNnz U q₁.1 (q₁.2 + 1) ≤ segmentNnz U p.1 p.2 :=
      segmentNnz_mono U (by omega) (by omega)
    have hpcap := hm₁ p (by simp)
    omega
  | p₁ :: p₂ :: ps, [q], start, _, _, hs₁, hs₂, _, he₂, hm₁, hm₂, hadj₁, _, hg₁, _ => by
    simp only [List.head_cons, List.getLast_singleton] at hs₁ hs₂ he₂
    have hp₁ := hm₁ p₁ (by simp)
    have hp₂ := hm₁ p₂ (by simp)
    have hp12 : p₁.2 = p₂.1 := hadj₁ 0 (by simp)
    have hplt : p₁.2 < I := by omega
    have hovf := hg₁ p₁ (by simp) hplt
    have hle : segmentNnz U p₁.1 (p₁.2 + 1) ≤ segmentNnz U q.1 q.2 :=
      segmentNnz_mono U (by omega) (by omega)
    have hqcap := hm₂ q (by simp)
    omega
  | p₁ :: p₂ :: ps, q₁ :: q₂ :: qs, start, _, _, hs₁, hs₂, he₁, he₂, hm₁, hm₂,
      hadj₁, hadj₂, hg₁, hg₂ => by
    simp only [List.head_cons] at hs₁ hs₂
    have hp₁ := hm₁ p₁ (by simp)
    have hp₂ := hm₁ p₂ (by simp)
    have hq₁ := hm₂ q₁ (by simp)
    have hq₂ := hm₂ q₂ (by simp)
    have hp12 : p₁.2 = p₂.1 := hadj₁ 0 (by simp)
    have hq12 : q₁.2 = q₂.1 := hadj₂ 0 (by simp)
    have hp_ltI : p₁.2 < I := by omega
    have hq_ltI : q₁.2 < I := by omega
    have h12_eq : p₁.2 = q₁.2 := by
      rcases lt_trichotomy p₁.2 q₁.2 with hlt | heq | hgt
      · have hovf := hg₁ p₁ (by simp) hp_ltI
        have hle := segmentNnz_mono U (show q₁.1 ≤ p₁.1 by omega) (show p₁.2 + 1 ≤ q₁.2 by omega)
        omega
      · exact heq
      · have hovf := hg₂ q₁ (by simp) hq_ltI
        have hle := segmentNnz_mono U (show p₁.1 ≤ q₁.1 by omega) (show q₁.2 + 1 ≤ p₁.2 by omega)
        omega
    have hpq : p₁ = q₁ := Prod.ext (hs₁.trans hs₂.symm) h12_eq
    have hlast₁ : ((p₂ :: ps).getLast (by simp)).2 = I := by
      simpa [List.getLast_cons] using he₁
    have hlast₂ : ((q₂ :: qs).getLast (by simp)).2 = I := by
      simpa [List.getLast_cons] using he₂
    have htail := greedy_partition_unique U (p₂ :: ps) (q₂ :: qs) p₁.2 (by simp) (by simp)
      (by simp [hp12]) (by simp [hq12, h12_eq]) hlast₁ hlast₂
      (fun p hp ↦ hm₁ p (by simp [hp])) (fun q hq ↦ hm₂ q (by simp [hq]))
      (fun m hm ↦ hadj₁ (m + 1) (by simpa using hm))
      (fun m hm ↦ hadj₂ (m + 1) (by simpa using hm))
      (fun p hp ↦ hg₁ p (by simp [hp])) (fun q hq ↦ hg₂ q (by simp [hq]))
    exact hpq ▸ congrArg (p₁ :: ·) htail

/-- Any contiguous partition of `[0, I)` satisfying per-segment capacity `≤ R ^ 2` and greedy
one-row overflow equals `sparseGreedySegments U`. -/
theorem eq_sparseGreedySegments_of_greedy {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (hI : 0 < I) (hR : 0 < R) (segs : List (ℕ × ℕ)) (hne : segs ≠ [])
    (hhead : (segs.head hne).1 = 0) (hlast : (segs.getLast hne).2 = I)
    (hmem : ∀ p ∈ segs, p.1 < p.2 ∧ p.2 ≤ I ∧ segmentNnz U p.1 p.2 ≤ R ^ 2)
    (hadj : ∀ (m : ℕ) (hm : m + 1 < segs.length), (segs[m]).2 = (segs[m + 1]).1)
    (hgreedy : ∀ p ∈ segs, p.2 < I → R ^ 2 < segmentNnz U p.1 (p.2 + 1)) :
    segs = sparseGreedySegments U := by
  have hne_s := sparseGreedySegments_nonempty U hI hR
  obtain ⟨hs, he⟩ := sparseGreedySegments_endpoints U hI hR
  exact greedy_partition_unique U segs (sparseGreedySegments U) 0 hne hne_s
    hhead hs hlast he hmem (fun _ hp ↦ sparseGreedySegments_mem_spec U hp)
    hadj (fun _ hm ↦ (sparseGreedySegments_chain_overflow U hm).1)
    hgreedy (fun _ hp hlt ↦ sparseGreedySegments_greedy U hp hlt)

private theorem pair_overflow_sum_le {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) :
    ∀ (segs : List (ℕ × ℕ)) (lo hi : ℕ),
      (∀ hne : segs ≠ [], (segs.head hne).1 = lo ∧ (segs.getLast hne).2 = hi) →
      (∀ p ∈ segs, p.1 < p.2 ∧ p.2 ≤ hi) →
      (∀ (m : ℕ) (hm : m + 1 < segs.length),
        (segs[m]).2 = (segs[m + 1]).1 ∧ R ^ 2 < segmentNnz U (segs[m]).1 (segs[m + 1]).2) →
      (segs.length / 2) * (R ^ 2 + 1) ≤ segmentNnz U lo hi
  | [], _, _, _, _, _ => by simp
  | [_], _, _, _, _, _ => by simp
  | x :: y :: rest, lo, hi, hend, hmem, hadj => by
    obtain ⟨hx_eq, hhi_eq⟩ := hend (by simp)
    simp only [List.head_cons] at hx_eq
    obtain ⟨hxy_adj, hxy_gt⟩ := hadj 0 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hxy_adj hxy_gt
    have hx_lt : x.1 < x.2 := (hmem x (by simp)).1
    have hy_lt : y.1 < y.2 := (hmem y (by simp)).1
    have hy_le : y.2 ≤ hi := (hmem y (by simp)).2
    have hlo_y2 : lo ≤ y.2 := by omega
    cases rest with
    | nil =>
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceDiv, one_mul]
      simp only [List.getLast_cons_cons, List.getLast_singleton] at hhi_eq
      rw [← hx_eq, ← hhi_eq]; omega
    | cons z rest' =>
      have hlen : (x :: y :: z :: rest').length / 2 = 1 + (z :: rest').length / 2 := by
        simp only [List.length_cons]; omega
      have hyz_adj : y.2 = z.1 := (hadj 1 (by simp)).1
      have hrest_last : ((z :: rest').getLast (by simp)).2 = hi := by
        simpa [List.getLast_cons] using hhi_eq
      have ih := pair_overflow_sum_le U (z :: rest') y.2 hi
        (fun _ ↦ ⟨hyz_adj.symm, hrest_last⟩)
        (fun p hp ↦ hmem p (by simp [hp]))
        (fun m hm ↦ by
          have hm' : (m + 2) + 1 < (x :: y :: z :: rest').length := by
            simp only [List.length_cons] at hm ⊢; omega
          exact hadj (m + 2) hm')
      rw [hlen, add_mul, one_mul, segmentNnz_split U hlo_y2 hy_le, ← hx_eq]
      omega

/-- General greedy leaf-count upper bound:
`(sparseGreedySegments U).length ≤ 2 * (matrixNnz U / (R ^ 2 + 1)) + 1`. -/
theorem sparseGreedySegments_length_le_div_succ {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) :
    (sparseGreedySegments U).length ≤ 2 * (matrixNnz U / (R ^ 2 + 1)) + 1 := by
  have hmul : ((sparseGreedySegments U).length / 2) * (R ^ 2 + 1) ≤ matrixNnz U := by
    by_cases hIR : 0 < I ∧ 0 < R
    · rw [← segmentNnz_zero_self]
      exact pair_overflow_sum_le U (sparseGreedySegments U) 0 I
        (fun _ ↦ sparseGreedySegments_endpoints U hIR.1 hIR.2)
        (fun p hp ↦ ⟨(sparseGreedySegments_mem_spec U hp).1,
          (sparseGreedySegments_mem_spec U hp).2.1⟩)
        (fun _ hm ↦ sparseGreedySegments_chain_overflow U hm)
    · unfold sparseGreedySegments; rw [ite_eq_right hIR]; simp
  have hdiv : (sparseGreedySegments U).length / 2 ≤ matrixNnz U / (R ^ 2 + 1) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr hmul
  omega

/-- When `matrixNnz U ≤ R ^ 2` (with `0 < I` and `0 < R`), `sparseGreedySegments U` has length `1`
(a single leaf `[0, I)` and `0` internal nodes). -/
theorem sparseGreedySegments_length_eq_one_of_le {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    (hI : 0 < I) (hR : 0 < R) (hle : matrixNnz U ≤ R ^ 2) :
    (sparseGreedySegments U).length = 1 := by
  have hpos := sparseGreedySegments_length_pos U hI hR
  have hub := sparseGreedySegments_length_le_div_succ U
  have hdiv0 : matrixNnz U / (R ^ 2 + 1) = 0 := Nat.div_eq_of_lt (by omega)
  omega

/-- Internal-node product bound `((sparseGreedySegments U).length - 1) * (R ^ 2 + 1) ≤
2 * matrixNnz U`. -/
theorem sparseGreedySegments_pred_mul_le {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) :
    ((sparseGreedySegments U).length - 1) * (R ^ 2 + 1) ≤ 2 * matrixNnz U := by
  have hub := sparseGreedySegments_length_le_div_succ U
  have h1 : (sparseGreedySegments U).length - 1 ≤ 2 * (matrixNnz U / (R ^ 2 + 1)) := by omega
  calc ((sparseGreedySegments U).length - 1) * (R ^ 2 + 1)
      ≤ (2 * (matrixNnz U / (R ^ 2 + 1))) * (R ^ 2 + 1) := Nat.mul_le_mul_right _ h1
    _ = 2 * ((matrixNnz U / (R ^ 2 + 1)) * (R ^ 2 + 1)) := by ring
    _ ≤ 2 * matrixNnz U := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)

/-- Internal-node count bound `L - 1 ≤ 2 * (matrixNnz U / R ^ 2)` for `0 < R`. -/
theorem sparseGreedySegments_pred_le_div {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) (hR : 0 < R) :
    (sparseGreedySegments U).length - 1 ≤ 2 * (matrixNnz U / R ^ 2) := by
  have hub := sparseGreedySegments_length_le_div_succ U
  have hle : matrixNnz U / (R ^ 2 + 1) ≤ matrixNnz U / R ^ 2 :=
    Nat.div_le_div_left (Nat.le_succ (R ^ 2)) (pow_pos hR 2)
  omega

/-- Internal-node scalar storage bound `((sparseGreedySegments U).length - 1) * R ^ 2 ≤
2 * matrixNnz U`. -/
theorem sparseGreedySegments_pred_mul_sq_le {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) :
    ((sparseGreedySegments U).length - 1) * R ^ 2 ≤ 2 * matrixNnz U :=
  le_trans (Nat.mul_le_mul_left _ (Nat.le_succ (R ^ 2))) (sparseGreedySegments_pred_mul_le U)

/-- Worst-case greedy leaf-count bound `(sparseGreedySegments U).length ≤ 2 * ((I + R - 1) / R)`. -/
theorem sparseGreedySegments_length_le_ceilDiv {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) :
    (sparseGreedySegments U).length ≤ 2 * ((I + R - 1) / R) := by
  by_cases hIR : 0 < I ∧ 0 < R
  · obtain ⟨hI, hR⟩ := hIR
    set q := (I + R - 1) / R
    have hq1 : 1 ≤ q := Nat.div_pos (by omega) hR
    have hIqR : I ≤ q * R := by
      by_contra hgt
      have h2 : q + 1 ≤ (I + R - 1) / R := by
        rw [Nat.le_div_iff_mul_le hR, add_one_mul]; omega
      change q + 1 ≤ q at h2
      omega
    have hnnz_lt : matrixNnz U < q * (R ^ 2 + 1) := by
      have h1 : matrixNnz U ≤ I * R := matrixNnz_le U
      nlinarith
    have hdiv_lt : matrixNnz U / (R ^ 2 + 1) < q :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mpr hnnz_lt
    have hub := sparseGreedySegments_length_le_div_succ U
    omega
  · unfold sparseGreedySegments; rw [ite_eq_right hIR]; simp

/-- Balanced binary tree depth bound:
`Nat.clog 2 (sparseGreedySegments U).length ≤ Nat.clog 2 ((I + R - 1) / R) + 1`. -/
theorem sparseGreedySegments_clog_le {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) :
    Nat.clog 2 (sparseGreedySegments U).length ≤ Nat.clog 2 ((I + R - 1) / R) + 1 := by
  by_cases hIR : 0 < I ∧ 0 < R
  · obtain ⟨hI, hR⟩ := hIR
    set q := (I + R - 1) / R
    have hq1 : 1 ≤ q := Nat.div_pos (by omega) hR
    have h1 : Nat.clog 2 (sparseGreedySegments U).length ≤ Nat.clog 2 (2 * q) :=
      Nat.clog_mono_right 2 (sparseGreedySegments_length_le_ceilDiv U)
    have h2 : Nat.clog 2 (2 * q) = Nat.clog 2 q + 1 := by
      rw [Nat.clog_of_two_le one_lt_two (by omega), show (2 * q + 2 - 1) / 2 = q by omega]
    omega
  · unfold sparseGreedySegments; rw [ite_eq_right hIR]; simp

/-! ### 3. Sorted Per-Leaf Nonzero Row Lists -/

/-- Sorted list of nonzero row indices `{s : Fin I | lo ≤ s.1 ∧ s.1 < hi ∧ 0 < rowNnz U s}` stored
at a sparse segment-tree leaf `[lo, hi)`. -/
noncomputable def sparseLeafRows {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) (lo hi : ℕ) :
    List (Fin I) :=
  (List.finRange I).filter fun s ↦
    if lo ≤ s.1 ∧ s.1 < hi ∧ 0 < rowNnz U s then true else false

@[simp]
theorem mem_sparseLeafRows {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) (lo hi : ℕ) (s : Fin I) :
    s ∈ sparseLeafRows U lo hi ↔ lo ≤ s.1 ∧ s.1 < hi ∧ 0 < rowNnz U s := by
  simp [sparseLeafRows]

/-- `sparseLeafRows U lo hi` is strictly increasing in row order. -/
theorem sparseLeafRows_pairwise_lt {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) (lo hi : ℕ) :
    List.Pairwise (· < ·) (sparseLeafRows U lo hi) :=
  (List.pairwise_lt_finRange I).filter _

/-- `sparseLeafRows U lo hi` contains no duplicate row indices. -/
theorem sparseLeafRows_nodup {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) (lo hi : ℕ) :
    (sparseLeafRows U lo hi).Nodup :=
  (List.nodup_finRange I).filter _

theorem sparseLeafRows_list_sum_eq_sum_filter {I : ℕ} {M : Type*} [AddCommMonoid M]
    {l : List (Fin I)} (hnd : l.Nodup) (f : Fin I → M) :
    (l.map f).sum = ∑ s : Fin I, if s ∈ l then f s else 0 := by
  classical
  rw [← List.sum_toFinset f hnd, ← Finset.sum_filter]
  congr 1; ext s; simp

/-- Total nonzeros across all rows in `sparseLeafRows U lo hi` equals `segmentNnz U lo hi`. -/
theorem sum_rowNnz_sparseLeafRows {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ) (lo hi : ℕ) :
    ((sparseLeafRows U lo hi).map (rowNnz U)).sum = segmentNnz U lo hi := by
  classical
  rw [sparseLeafRows_list_sum_eq_sum_filter (sparseLeafRows_nodup U lo hi), segmentNnz_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hmem : s ∈ sparseLeafRows U lo hi
  · have h := (mem_sparseLeafRows U lo hi s).mp hmem
    simp [hmem, h.1, h.2.1]
  · simp only [hmem, ↓reduceIte]
    by_cases h1 : lo ≤ s.1 ∧ s.1 < hi
    · have hnot : ¬ (0 < rowNnz U s) := fun hp ↦
        hmem ((mem_sparseLeafRows U lo hi s).mpr ⟨h1.1, h1.2, hp⟩)
      have hz : rowNnz U s = 0 := by omega
      simp [h1, hz]
    · rw [ite_eq_right h1]

/-- For every leaf `(lo, hi) ∈ sparseGreedySegments U`, the stored nonzero rows contain at most
`R ^ 2` nonzero entries in total. -/
theorem sum_rowNnz_sparseLeafRows_le {I R : ℕ} (U : Matrix (Fin I) (Fin R) ℝ)
    {p : ℕ × ℕ} (hp : p ∈ sparseGreedySegments U) :
    ((sparseLeafRows U p.1 p.2).map (rowNnz U)).sum ≤ R ^ 2 := by
  rw [sum_rowNnz_sparseLeafRows]
  exact (sparseGreedySegments_mem_spec U hp).2.2

/-! ### 4. Appendix A.8 Leaf-Count Erratum Counterexample and Sharp Repair -/

/-- Counterexample `13 × 2` alternating matrix (`2` nonzeros on even rows, `1` nonzero on odd rows,
`matrixNnz = 20`) falsifying the Appendix A.8 claim `L ≤ ⌈nnz(U) / R^2⌉ + 1`. -/
def erratumSparseLeafCountU : Matrix (Fin 13) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.1 % 2 = 0 ∨ j.1 = 0 then 1 else 0

private theorem erratumSparseLeafCountU_rowNnz (s : Fin 13) :
    rowNnz erratumSparseLeafCountU s = if s.1 % 2 = 0 then 2 else 1 := by
  rw [rowNnz_def, Finset.card_filter, Fin.sum_univ_two]
  fin_cases s <;> norm_num [erratumSparseLeafCountU]

private theorem erratumSparseLeafCountU_segmentNnz (lo hi : ℕ) :
    segmentNnz erratumSparseLeafCountU lo hi =
      ∑ s : Fin 13, if lo ≤ s.1 ∧ s.1 < hi then (if s.1 % 2 = 0 then 2 else 1) else 0 := by
  rw [segmentNnz_def]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [erratumSparseLeafCountU_rowNnz]

private theorem erratum_segment_potential_le {lo hi : ℕ} (hle : lo ≤ hi) (hhi : hi ≤ 13)
    (hcap : segmentNnz erratumSparseLeafCountU lo hi ≤ 4) :
    hi + hi % 2 ≤ (lo + lo % 2) + 2 := by
  rw [erratumSparseLeafCountU_segmentNnz] at hcap
  have hbound : hi ≤ lo + 3 ∧ (lo % 2 = 0 → hi ≤ lo + 2) := by
    by_contra hbad
    have hcase : (lo + 4 ≤ hi) ∨ (lo % 2 = 0 ∧ lo + 3 ≤ hi) := by omega
    rcases hcase with h4 | ⟨heven, h3⟩
    · have hsum5 :
          5 ≤ ∑ s : Fin 13,
            if lo ≤ s.1 ∧ s.1 < hi then (if s.1 % 2 = 0 then 2 else 1) else 0 := by
        let S : Finset (Fin 13) :=
          {⟨lo, by omega⟩, ⟨lo + 1, by omega⟩, ⟨lo + 2, by omega⟩, ⟨lo + 3, by omega⟩}
        have hS := Finset.sum_le_sum_of_subset (f := fun s : Fin 13 ↦
          if lo ≤ s.1 ∧ s.1 < hi then (if s.1 % 2 = 0 then 2 else 1) else 0) (Finset.subset_univ S)
        have hS5 : 5 ≤ ∑ s ∈ S,
            if lo ≤ s.1 ∧ s.1 < hi then (if s.1 % 2 = 0 then 2 else 1) else 0 := by
          have hd01 : (⟨lo, by omega⟩ : Fin 13) ≠ ⟨lo + 1, by omega⟩ := by simp [Fin.ext_iff]
          have hd02 : (⟨lo, by omega⟩ : Fin 13) ≠ ⟨lo + 2, by omega⟩ := by simp [Fin.ext_iff]
          have hd03 : (⟨lo, by omega⟩ : Fin 13) ≠ ⟨lo + 3, by omega⟩ := by simp [Fin.ext_iff]
          have hd12 : (⟨lo + 1, by omega⟩ : Fin 13) ≠ ⟨lo + 2, by omega⟩ := by simp [Fin.ext_iff]
          have hd13 : (⟨lo + 1, by omega⟩ : Fin 13) ≠ ⟨lo + 3, by omega⟩ := by simp [Fin.ext_iff]
          have hd23 : (⟨lo + 2, by omega⟩ : Fin 13) ≠ ⟨lo + 3, by omega⟩ := by simp [Fin.ext_iff]
          have hm1 : (lo + 1) % 2 = 1 - lo % 2 := by omega
          have hm2 : (lo + 2) % 2 = lo % 2 := by omega
          have hm3 : (lo + 3) % 2 = 1 - lo % 2 := by omega
          dsimp [S]
          rw [Finset.sum_insert (by simp [hd01, hd02, hd03]),
            Finset.sum_insert (by simp [hd12, hd13]),
            Finset.sum_insert (by simp [hd23]), Finset.sum_singleton]
          rcases Nat.mod_two_eq_zero_or_one lo with hm | hm <;>
            simp only [show lo ≤ lo ∧ lo < hi by omega, show lo ≤ lo + 1 ∧ lo + 1 < hi by omega,
              show lo ≤ lo + 2 ∧ lo + 2 < hi by omega, show lo ≤ lo + 3 ∧ lo + 3 < hi by omega,
              and_self, ite_true, hm1, hm2, hm3, hm] <;>
            norm_num
        exact le_trans hS5 hS
      omega
    · have hsum5 :
          5 ≤ ∑ s : Fin 13,
            if lo ≤ s.1 ∧ s.1 < hi then (if s.1 % 2 = 0 then 2 else 1) else 0 := by
        let S : Finset (Fin 13) :=
          {⟨lo, by omega⟩, ⟨lo + 1, by omega⟩, ⟨lo + 2, by omega⟩}
        have hS := Finset.sum_le_sum_of_subset (f := fun s : Fin 13 ↦
          if lo ≤ s.1 ∧ s.1 < hi then (if s.1 % 2 = 0 then 2 else 1) else 0) (Finset.subset_univ S)
        have hS5 : 5 ≤ ∑ s ∈ S,
            if lo ≤ s.1 ∧ s.1 < hi then (if s.1 % 2 = 0 then 2 else 1) else 0 := by
          have hd01 : (⟨lo, by omega⟩ : Fin 13) ≠ ⟨lo + 1, by omega⟩ := by simp [Fin.ext_iff]
          have hd02 : (⟨lo, by omega⟩ : Fin 13) ≠ ⟨lo + 2, by omega⟩ := by simp [Fin.ext_iff]
          have hd12 : (⟨lo + 1, by omega⟩ : Fin 13) ≠ ⟨lo + 2, by omega⟩ := by simp [Fin.ext_iff]
          have hm1 : (lo + 1) % 2 = 1 := by omega
          have hm2 : (lo + 2) % 2 = 0 := by omega
          dsimp [S]
          rw [Finset.sum_insert (by simp [hd01, hd02]),
            Finset.sum_insert (by simp [hd12]), Finset.sum_singleton]
          simp only [show lo ≤ lo ∧ lo < hi by omega, show lo ≤ lo + 1 ∧ lo + 1 < hi by omega,
            show lo ≤ lo + 2 ∧ lo + 2 < hi by omega, and_self, ite_true, heven, hm1, hm2]
          norm_num
        exact le_trans hS5 hS
      omega
  omega

/-- **Erratum 1 counterexample (Appendix A.8, `neurips_2023.tex` lines 1598–1601)**: for the
`13 × 2` alternating matrix `erratumSparseLeafCountU`, `matrixNnz = 20`, every greedy segment holds
at most `2 ^ 2 = 4` nonzeros, yet `(sparseGreedySegments erratumSparseLeafCountU).length = 7 > 6 =
(matrixNnz erratumSparseLeafCountU + 2 ^ 2 - 1) / 2 ^ 2 + 1`, falsifying the paper's claimed
leaf-count bound `⌈nnz(U) / R^2⌉ + 1` while obeying our sharp bound `7 ≤ 2 * (20 / 5) + 1 = 9`. -/
theorem erratumSparseLeafCount_counterexample :
    matrixNnz erratumSparseLeafCountU = 20 ∧
    (sparseGreedySegments erratumSparseLeafCountU).length = 7 ∧
    (matrixNnz erratumSparseLeafCountU + 2 ^ 2 - 1) / 2 ^ 2 + 1 = 6 ∧
    (matrixNnz erratumSparseLeafCountU + 2 ^ 2 - 1) / 2 ^ 2 + 1 <
      (sparseGreedySegments erratumSparseLeafCountU).length ∧
    (∀ p ∈ sparseGreedySegments erratumSparseLeafCountU,
      segmentNnz erratumSparseLeafCountU p.1 p.2 ≤ 2 ^ 2) ∧
    (sparseGreedySegments erratumSparseLeafCountU).length ≤
      2 * (matrixNnz erratumSparseLeafCountU / (2 ^ 2 + 1)) + 1 := by
  have hnnz : matrixNnz erratumSparseLeafCountU = 20 := by
    rw [matrixNnz_def, Fin.sum_univ_def]
    simp only [List.finRange_succ, List.finRange_zero, Fin.val_zero, Fin.val_succ,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, erratumSparseLeafCountU_rowNnz]
    decide
  have hseg_eval (lo hi : ℕ) :
      segmentNnz erratumSparseLeafCountU lo hi =
        (if lo ≤ 0 ∧ 0 < hi then 2 else 0) + (if lo ≤ 1 ∧ 1 < hi then 1 else 0) +
        (if lo ≤ 2 ∧ 2 < hi then 2 else 0) + (if lo ≤ 3 ∧ 3 < hi then 1 else 0) +
        (if lo ≤ 4 ∧ 4 < hi then 2 else 0) + (if lo ≤ 5 ∧ 5 < hi then 1 else 0) +
        (if lo ≤ 6 ∧ 6 < hi then 2 else 0) + (if lo ≤ 7 ∧ 7 < hi then 1 else 0) +
        (if lo ≤ 8 ∧ 8 < hi then 2 else 0) + (if lo ≤ 9 ∧ 9 < hi then 1 else 0) +
        (if lo ≤ 10 ∧ 10 < hi then 2 else 0) + (if lo ≤ 11 ∧ 11 < hi then 1 else 0) +
        (if lo ≤ 12 ∧ 12 < hi then 2 else 0) := by
    rw [erratumSparseLeafCountU_segmentNnz]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero]
    norm_num
    ring
  have hsegs : sparseGreedySegments erratumSparseLeafCountU =
      [(0, 2), (2, 4), (4, 6), (6, 8), (8, 10), (10, 12), (12, 13)] := by
    unfold sparseGreedySegments
    rw [ite_eq_left (by decide)]
    simp only [Nat.reduceSub, greedySegmentsAux, hseg_eval]
    decide
  refine ⟨hnnz, by rw [hsegs]; decide, by rw [hnnz]; decide, by rw [hsegs, hnnz]; decide,
    fun p hp ↦ (sparseGreedySegments_mem_spec erratumSparseLeafCountU hp).2.2,
    sparseGreedySegments_length_le_div_succ erratumSparseLeafCountU⟩

/-- Stronger obstruction for Erratum 1: NO contiguous partition of `[0, 13)` into segments of
capacity `segmentNnz erratumSparseLeafCountU p.1 p.2 ≤ 2 ^ 2` can have length `≤ 6` (every such
partition requires `7 ≤ segs.length`). -/
theorem erratumSparseLeafCount_no_partition_le_six (segs : List (ℕ × ℕ)) (hne : segs ≠ [])
    (hstart : (segs.head hne).1 = 0) (hend : (segs.getLast hne).2 = 13)
    (hmem : ∀ p ∈ segs, p.1 ≤ p.2 ∧ p.2 ≤ 13 ∧
      segmentNnz erratumSparseLeafCountU p.1 p.2 ≤ 2 ^ 2)
    (hadj : ∀ (m : ℕ) (hm : m + 1 < segs.length), (segs[m]).2 = (segs[m + 1]).1) :
    7 ≤ segs.length := by
  have hpot : ∀ (l : List (ℕ × ℕ)) (hl : l ≠ []) (lo : ℕ),
      (l.head hl).1 = lo →
      (∀ p ∈ l, p.1 ≤ p.2 ∧ p.2 ≤ 13 ∧ segmentNnz erratumSparseLeafCountU p.1 p.2 ≤ 4) →
      (∀ (m : ℕ) (hm : m + 1 < l.length), (l[m]).2 = (l[m + 1]).1) →
      (l.getLast hl).2 + (l.getLast hl).2 % 2 ≤ (lo + lo % 2) + 2 * l.length := by
    intro l
    induction l with
    | nil => intro hl; exact absurd rfl hl
    | cons a rest ih =>
      intro _ lo ha hmem_l hadj_l
      simp only [List.head_cons] at ha
      obtain ⟨ha1, ha2, hac⟩ := hmem_l a (List.mem_cons_self ..)
      have ha_pot : a.2 + a.2 % 2 ≤ (lo + lo % 2) + 2 :=
        ha ▸ erratum_segment_potential_le ha1 ha2 hac
      cases rest with
      | nil =>
        simp only [List.getLast_singleton, List.length_cons, List.length_nil]
        omega
      | cons b rest' =>
        have hstep_adj : a.2 = b.1 := hadj_l 0 (by simp)
        have ih_rest := ih (by simp) a.2 (by simp [hstep_adj])
          (fun p hp ↦ hmem_l p (List.mem_cons_of_mem a hp))
          (fun m hm ↦ hadj_l (m + 1) (by simpa using hm))
        rw [List.getLast_cons (by simp)]
        simp only [List.length_cons] at ih_rest ⊢
        omega
  have h13 := hpot segs hne 0 hstart hmem hadj
  rw [hend] at h13
  omega

end Papers.arxiv_2301_12584
