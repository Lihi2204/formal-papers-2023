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

public import Papers.arxiv_2301_12584.SparseKRPSamplerCore

import Mathlib.Tactic.FinCases

/-!
# End-to-End Sparse-Input Khatri-Rao Guarantees, Complexity Bounds, and Witness

This module completes Appendix A.8 Corollary A.1 of Bharadwaj,
Malik, Murray, Grigori, Buluc, and Demmel (`arXiv:2301.12584`) on top of `SparseKRPSamplerCore`
under standard Lean axioms:

1. **Least-squares Frobenius residual guarantees
   (`SparseKRPSampler.sampleBatch_least_squares_guarantee`,
   `SparseKRPSampler.sampleBatchLowMem_least_squares_guarantee`)**: drawing `J` samples via
   `ks.sampleBatch J` or low-memory `ks.sampleBatchLowMem J` from `krpBatchMeasure J N` achieves
   `(1 + ε)` Frobenius optimality with probability at least `1 - δ`.
2. **End-to-end Corollary A.1 complexity, instrumented execution cost, and `IsBigO` bounds
   (`sparseKrpConstructOps`, `sparseKrpStorageScalars`, `sparseKrpSampleBatchOps`,
   `sparseKrpScratchScalars`, `constructSparseKRPSamplerWithCost`,
   `SparseKRPSampler.updateEntryWithCost`, `SparseKRPSampler.sampleBatchLowMemWithCost`,
   `sparse_input_krp_modification`)**: explicit non-asymptotic, `Asymptotics.IsBigO` (including
   unguarded `1 + log` forms), and executed operation-count bounds for construction
   (`O(R ∑_j nnz(U_j))`), persistent storage (`≤ 4 ∑_j nnz(U_j)` matching
   `∑_j (ks.Z j).storageScalars`), `J`-draw batch sampling
   (`O(N R^3 + J ∑_k R^2 log max(I_k, R))`), scratch space (`O(R^3)`), and single-entry updates
   (`O(R log(I_j / R))` under `U_j[r, c] ≠ 0 ∨ u_hat = 0`, or `O(R nnz(U_j))` rebuild fallback on
   zero-to-nonzero leaf overflow), together with arbitrary-subfamily and low-memory guarantees.
3. **Concrete non-degenerate sparse KRP witness (`sparseKrpWitness_verification`)**: `N = 2`,
   `R = 2`, `I = ![8, 4]` sparse factor matrices simultaneously exercising multi-leaf (`L_0 = 3`),
   single-leaf zero-stored-Gram (`L_1 = 1`, `rootGram = none`), exact persistent storage
   `26 ≤ 4 * 14 = 56`, in-place `updateEntry`, `factorGram`, and `sampleBatchLowMem = sampleBatch`.

## Main declarations

- `Papers.arxiv_2301_12584.SparseKRPSampler.sampleBatch_least_squares_guarantee`,
  `SparseKRPSampler.sampleBatchLowMem_least_squares_guarantee`, `SparseKRPSampler.depthBound`.
- `Papers.arxiv_2301_12584.sparseKrpConstructOps`, `sparseKrpStorageScalars`,
  `constructSparseKRPSampler_storageScalars`, `sparseKrpSampleBatchOps`, `sparseKrpScratchScalars`,
  `constructSparseKRPSamplerWithCost`, `SparseKRPSampler.updateEntryWithCost`,
  `SparseKRPSampler.sampleBatchLowMemWithCost`, `sparseKrpConstructOps_isBigO`,
  `sparseKrpStorageScalars_isBigO`, `sparseKrpSampleBatchOps_isBigO`,
  `sparseKrpSampleBatchOps_isBigO_oneAdd`, `sparseKrpScratchScalars_isBigO`,
  `sparseKrpSingleUpdateOps_isBigO`, `sparseKrpSingleUpdateOps_isBigO_atTop`,
  `sparseKrpSingleUpdateOps_isBigO_oneAdd`, `sparse_input_krp_modification`.
- `Papers.arxiv_2301_12584.sparseKrpWitnessU1`, `sparseKrpWitnessDims`,
  `sparseKrpWitnessFactors`, `sparseKrpWitnessSampler`, `sparseKrpWitness_verification`.

## Source correspondence

- `neurips_2023.tex`, Section 1 (Theorem 1.1, lines 194–203) & Appendix A.8 (Corollary A.1,
  lines 1563–1664).

## Formalization Notes

- Single-entry updates (`SparseKRPSampler.updateEntryWithCost`) execute the in-place
  `O(R log(I_j / R))` path update whenever leaf capacity `≤ R^2` is preserved (guaranteed under
  `U j r c ≠ 0 ∨ u_hat = 0`), and fall back to rebuilding `Z j` in `O(R nnz(U_j))` on
  zero-to-nonzero leaf overflow (`erratumSparseOverflow_witness` in `SparseSampler.lean`).
- Unshifted `Real.log` asymptotic bounds (`sparseKrpSingleUpdateOps_isBigO` on `2 * R ≤ I`,
  `sparseKrpSampleBatchOps_isBigO` on `2 ≤ max (I_k) R`) carry sharp positivity guards; the
  shifted `1 + log` theorems (`*_isBigO_oneAdd`) hold for all positive dimensions.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Filter Matrix

namespace Papers.arxiv_2301_12584

local instance instIsProbabilityMeasureKrpBatchSparse (J M : ℕ) :
    IsProbabilityMeasure (krpBatchMeasure J M) :=
  isProbabilityMeasure_krpBatchMeasure J M

/-! ### 1. End-to-End Least-Squares Frobenius Guarantees -/

section LeastSquaresGuarantee

open scoped Matrix.Norms.Frobenius

/-- **End-to-end sparse KRP sketched least-squares Frobenius guarantee**: drawing `J` row samples
via `ks.sampleBatch J` from `krpBatchMeasure J N` achieves `(1 + ε)` Frobenius residual optimality
with probability at least `1 - δ`. -/
theorem SparseKRPSampler.sampleBatch_least_squares_guarantee {N R : ℕ} {I : Fin N → ℕ}
    {k_col : Type*} [Fintype k_col] (ks : SparseKRPSampler I R)
    (hA : krpFin ks.U ≠ 0) (B : Matrix (∀ k : Fin N, Fin (I k)) k_col ℝ)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) {J : ℕ}
    (hJ : 36 * (R : ℝ) * max (Real.log ((R : ℝ) / δ)) (1 / (ε * δ)) ≤ J) :
    let q : (∀ k : Fin N, Fin (I k)) → ℝ := fun i ↦ (rowLeveragePMF hA i).toReal
    1 - δ ≤ (krpBatchMeasure J N).real
      {d : Fin J → Fin N → ℝ × ℝ | ∀ X_hat : Matrix (Fin R) k_col ℝ,
        (leverageSamplingMatrix q (ks.sampleBatch J d) * krpFin ks.U).IsMatrixLeastSquaresSol
          (leverageSamplingMatrix q (ks.sampleBatch J d) * B) X_hat →
        ∀ X : Matrix (Fin R) k_col ℝ,
          ‖krpFin ks.U * X_hat - B‖ ≤ (1 + ε) * ‖krpFin ks.U * X - B‖} := by
  intro q
  have hJ' : 36 * (Fintype.card (Fin R) : ℝ) *
      max (Real.log ((Fintype.card (Fin R) : ℝ) / δ)) (1 / (ε * δ)) ≤ J := by
    simpa only [Fintype.card_fin] using hJ
  have hls := leverage_score_least_squares_guarantee hA B hε0 hε1 hδ0 hδ1 hJ'
  let S : Set (Fin J → ∀ k : Fin N, Fin (I k)) :=
    {x | ∀ X_hat : Matrix (Fin R) k_col ℝ,
      (leverageSamplingMatrix q x * krpFin ks.U).IsMatrixLeastSquaresSol
        (leverageSamplingMatrix q x * B) X_hat →
      ∀ X : Matrix (Fin R) k_col ℝ,
        ‖krpFin ks.U * X_hat - B‖ ≤ (1 + ε) * ‖krpFin ks.U * X - B‖}
  have hS_meas : MeasurableSet S := (Set.toFinite S).measurableSet
  have heq : (Measure.pi fun _ : Fin J ↦ (rowLeveragePMF hA).toMeasure).real S =
      (krpBatchMeasure J N).real (ks.sampleBatch J ⁻¹' S) := by
    rw [← ks.map_sampleBatch_eq_productMeasure hA J, Measure.real_def, Measure.real_def,
      Measure.map_apply (ks.measurable_sampleBatch J) hS_meas]
  exact le_trans hls (le_of_eq heq)

/-- **Low-memory end-to-end sparse KRP sketched least-squares Frobenius guarantee**: drawing `J`
samples via `ks.sampleBatchLowMem J` (`O(R^3)` scratch) achieves the identical `(1 + ε)` Frobenius
residual optimality with probability at least `1 - δ`. -/
theorem SparseKRPSampler.sampleBatchLowMem_least_squares_guarantee {N R : ℕ} {I : Fin N → ℕ}
    {k_col : Type*} [Fintype k_col] (ks : SparseKRPSampler I R)
    (hA : krpFin ks.U ≠ 0) (B : Matrix (∀ k : Fin N, Fin (I k)) k_col ℝ)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) {J : ℕ}
    (hJ : 36 * (R : ℝ) * max (Real.log ((R : ℝ) / δ)) (1 / (ε * δ)) ≤ J) :
    let q : (∀ k : Fin N, Fin (I k)) → ℝ := fun i ↦ (rowLeveragePMF hA i).toReal
    1 - δ ≤ (krpBatchMeasure J N).real
      {d : Fin J → Fin N → ℝ × ℝ | ∀ X_hat : Matrix (Fin R) k_col ℝ,
        (leverageSamplingMatrix q (ks.sampleBatchLowMem J d) * krpFin ks.U).IsMatrixLeastSquaresSol
          (leverageSamplingMatrix q (ks.sampleBatchLowMem J d) * B) X_hat →
        ∀ X : Matrix (Fin R) k_col ℝ,
          ‖krpFin ks.U * X_hat - B‖ ≤ (1 + ε) * ‖krpFin ks.U * X - B‖} := by
  simpa only [ks.sampleBatchLowMem_eq_sampleBatch J] using
    ks.sampleBatch_least_squares_guarantee hA B hε0 hε1 hδ0 hδ1 hJ

end LeastSquaresGuarantee

/-! ### 2. End-to-End Corollary A.1 Complexity Counters and Master Theorem -/

/-- Total scalar arithmetic operations to construct `SparseKRPSampler` across all `N` sparse
factor matrices `U j`. -/
noncomputable def sparseKrpConstructOps {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ) : ℕ :=
  ∑ j : Fin N, sparseBuildOps (U j)

/-- Definitional expansion of `sparseKrpConstructOps`. -/
theorem sparseKrpConstructOps_def {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ) :
    sparseKrpConstructOps U = ∑ j : Fin N, sparseBuildOps (U j) := by rfl

/-- Non-asymptotic construction operation bound:
`sparseKrpConstructOps U ≤ 4 * R * ∑ j, matrixNnz (U j)`. -/
theorem sparseKrpConstructOps_le {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ) :
    sparseKrpConstructOps U ≤ 4 * R * ∑ j : Fin N, matrixNnz (U j) :=
  sum_sparseBuildOps_le U

/-- Asymptotic construction time bound `sparseKrpConstructOps U = O(R * ∑ j, matrixNnz (U j))`. -/
theorem sparseKrpConstructOps_isBigO {N : ℕ} :
    (fun p : Σ (I : Fin N → ℕ) (R : ℕ), ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ ↦
      (sparseKrpConstructOps p.2.2 : ℝ))
      =O[⊤]
    (fun p : Σ (I : Fin N → ℕ) (R : ℕ), ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ ↦
      (p.2.1 : ℝ) * ∑ j : Fin N, (matrixNnz (p.2.2 j) : ℝ)) := by
  simp_rw [sparseKrpConstructOps_def, Nat.cast_sum]
  exact sum_sparseBuildOps_isBigO

/-- Persistent scalar storage required by `SparseKRPSampler` across all `N` sparse factor
matrices `U j`. -/
noncomputable def sparseKrpStorageScalars {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ) : ℕ :=
  ∑ j : Fin N, sparseStorageScalars (U j)

/-- Definitional expansion of `sparseKrpStorageScalars`. -/
theorem sparseKrpStorageScalars_def {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ) :
    sparseKrpStorageScalars U = ∑ j : Fin N, sparseStorageScalars (U j) := by rfl

/-- Exact agreement between the persistent scalar storage of `constructSparseKRPSampler U hI hR`
and `sparseKrpStorageScalars U`. -/
theorem constructSparseKRPSampler_storageScalars {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ)
    (hI : ∀ j : Fin N, 0 < I j) (hR : 0 < R) :
    (∑ j : Fin N, ((constructSparseKRPSampler U hI hR).Z j).storageScalars) =
      sparseKrpStorageScalars U := by
  rw [sparseKrpStorageScalars_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [constructSparseKRPSampler_Z]
  exact buildSparseRowSampler_storageScalars (U j) (hI j) hR

/-- Non-asymptotic persistent storage bound:
`sparseKrpStorageScalars U ≤ 4 * ∑ j, matrixNnz (U j)`. -/
theorem sparseKrpStorageScalars_le {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ) :
    sparseKrpStorageScalars U ≤ 4 * ∑ j : Fin N, matrixNnz (U j) :=
  sum_sparseStorageScalars_le U

/-- Asymptotic persistent storage bound `sparseKrpStorageScalars U = O(∑ j, matrixNnz (U j))`. -/
theorem sparseKrpStorageScalars_isBigO {N : ℕ} :
    (fun p : Σ (I : Fin N → ℕ) (R : ℕ), ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ ↦
      (sparseKrpStorageScalars p.2.2 : ℝ))
      =O[⊤]
    (fun p : Σ (I : Fin N → ℕ) (R : ℕ), ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ ↦
      ∑ j : Fin N, (matrixNnz (p.2.2 j) : ℝ)) := by
  simp_rw [sparseKrpStorageScalars_def, Nat.cast_sum]
  exact sum_sparseStorageScalars_isBigO

/-- Worst-case scalar arithmetic operation count for drawing `J` samples via `SparseKRPSampler`:
`N` per-mode spectral decompositions + `E_k` builds (`N * (5 * R ^ 3 + buildOps R R 1)`) plus `J`
two-stage passes querying `E_k`, `Z_k`, and updating the `R`-entry history vector. -/
noncomputable def sparseKrpSampleBatchOps {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (J : ℕ) : ℕ :=
  N * (5 * R ^ 3 + buildOps R R 1) +
    J * ∑ k : Fin N, (queryOps R R 1 + sparseQueryOps (U k) + R)

/-- Definitional expansion of `sparseKrpSampleBatchOps`. -/
theorem sparseKrpSampleBatchOps_def {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (J : ℕ) :
    sparseKrpSampleBatchOps U J =
      N * (5 * R ^ 3 + buildOps R R 1) +
        J * ∑ k : Fin N, (queryOps R R 1 + sparseQueryOps (U k) + R) := by rfl

/-- Sampling from any injected subfamily `e : Fin M ↪ Fin N` costs no more operations than
sampling from the full `N`-mode sparse Khatri-Rao product. -/
theorem sparseKrpSampleBatchOps_subfamily_le {M N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (e : Fin M ↪ Fin N) (J : ℕ) :
    sparseKrpSampleBatchOps (subfamilyFactors U e) J ≤ sparseKrpSampleBatchOps U J := by
  have hMN : M ≤ N := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective e e.injective
  let f (k : Fin N) : ℕ := queryOps R R 1 + sparseQueryOps (U k) + R
  have hsum : (∑ m : Fin M, f (e m)) ≤ ∑ k : Fin N, f k := by
    rw [← Finset.sum_map Finset.univ e f]
    exact Finset.sum_le_sum_of_subset fun _ _ ↦ Finset.mem_univ _
  rw [sparseKrpSampleBatchOps_def, sparseKrpSampleBatchOps_def]
  simp_rw [subfamilyFactors_apply U e]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hMN) (Nat.mul_le_mul_left J hsum)

private lemma ceilDiv_le_max_local {n R : ℕ} (hR : 0 < R) :
    (n + R - 1) / R ≤ max n R := by
  refine le_trans ?_ (le_max_left n R)
  rw [Nat.div_le_iff_le_mul_add_pred hR]
  have h1 : n ≤ R * n := Nat.le_mul_of_pos_left n hR
  omega

/-- Non-asymptotic `J`-sample batch operation bound: for `0 < R`,
`sparseKrpSampleBatchOps U J ≤ 28 * (N * R ^ 3 + J * ∑ k, R ^ 2 * (Nat.clog 2 (max (I k) R) + 1))`.
-/
theorem sparseKrpSampleBatchOps_le {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ) (hR : 0 < R) (J : ℕ) :
    sparseKrpSampleBatchOps U J ≤
      28 * (N * R ^ 3 + J * ∑ k : Fin N, R ^ 2 * (Nat.clog 2 (max (I k) R) + 1)) := by
  rw [sparseKrpSampleBatchOps_def]
  have hb : buildOps R R 1 ≤ 3 * R ^ 3 := by
    calc buildOps R R 1 ≤ 3 * R * R ^ 2 := buildOps_le Nat.one_pos
      _ = 3 * R ^ 3 := by ring
  have hpre : N * (5 * R ^ 3 + buildOps R R 1) ≤ 28 * (N * R ^ 3) := by
    calc N * (5 * R ^ 3 + buildOps R R 1)
        ≤ N * (5 * R ^ 3 + 3 * R ^ 3) := Nat.mul_le_mul_left N (Nat.add_le_add_left hb _)
      _ = 8 * (N * R ^ 3) := by ring
      _ ≤ 28 * (N * R ^ 3) := Nat.mul_le_mul_right _ (by decide)
  have hper (k : Fin N) :
      queryOps R R 1 + sparseQueryOps (U k) + R ≤
        28 * (R ^ 2 * (Nat.clog 2 (max (I k) R) + 1)) := by
    set M := max (I k) R
    have hq1 : queryOps R R 1 ≤ 11 * (R ^ 2 * (Nat.clog 2 M + 1)) := by
      have h1 := queryOps_le hR hR Nat.one_pos
      have hdiv : (R + 1 - 1) / 1 = R := by simp
      rw [hdiv, one_mul] at h1
      have hcm : Nat.clog 2 R ≤ Nat.clog 2 M := Nat.clog_mono_right 2 (le_max_right (I k) R)
      calc queryOps R R 1 ≤ 11 * (R ^ 2 * Nat.clog 2 R + R ^ 2) := h1
        _ ≤ 11 * (R ^ 2 * Nat.clog 2 M + R ^ 2) :=
            Nat.mul_le_mul_left 11 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hcm) _)
        _ = 11 * (R ^ 2 * (Nat.clog 2 M + 1)) := by ring
    have hq2 : sparseQueryOps (U k) ≤ 16 * (R ^ 2 * (Nat.clog 2 M + 1)) := by
      have h2 := sparseQueryOps_le (U k)
      have hcm : Nat.clog 2 ((I k + R - 1) / R) ≤ Nat.clog 2 M :=
        Nat.clog_mono_right 2 (ceilDiv_le_max_local hR)
      calc sparseQueryOps (U k)
          ≤ 16 * (R ^ 2 * Nat.clog 2 ((I k + R - 1) / R) + R ^ 2) := h2
        _ ≤ 16 * (R ^ 2 * Nat.clog 2 M + R ^ 2) :=
            Nat.mul_le_mul_left 16 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hcm) _)
        _ = 16 * (R ^ 2 * (Nat.clog 2 M + 1)) := by ring
    have hq3 : R ≤ R ^ 2 * (Nat.clog 2 M + 1) := by
      have hRR2 : R ≤ R ^ 2 := by nlinarith
      exact le_trans hRR2 (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    calc queryOps R R 1 + sparseQueryOps (U k) + R
        ≤ 11 * (R ^ 2 * (Nat.clog 2 M + 1)) + 16 * (R ^ 2 * (Nat.clog 2 M + 1)) +
            R ^ 2 * (Nat.clog 2 M + 1) := Nat.add_le_add (Nat.add_le_add hq1 hq2) hq3
      _ = 28 * (R ^ 2 * (Nat.clog 2 M + 1)) := by ring
  have hsum : J * ∑ k : Fin N, (queryOps R R 1 + sparseQueryOps (U k) + R) ≤
      28 * (J * ∑ k : Fin N, R ^ 2 * (Nat.clog 2 (max (I k) R) + 1)) := by
    calc J * ∑ k : Fin N, (queryOps R R 1 + sparseQueryOps (U k) + R)
        ≤ J * ∑ k : Fin N, 28 * (R ^ 2 * (Nat.clog 2 (max (I k) R) + 1)) :=
          Nat.mul_le_mul_left J (Finset.sum_le_sum fun k _ ↦ hper k)
      _ = 28 * (J * ∑ k : Fin N, R ^ 2 * (Nat.clog 2 (max (I k) R) + 1)) := by
          rw [← Finset.mul_sum]; ring
  omega

private lemma clog_add_one_le_three_div_log_two {M : ℕ} (hM : 2 ≤ M) :
    (Nat.clog 2 M : ℝ) + 1 ≤ (3 / Real.log 2) * Real.log (M : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc_pos : 0 < Nat.clog 2 M := Nat.clog_pos one_lt_two hM
  have hpow : (2 : ℝ) ^ (Nat.clog 2 M - 1) ≤ (M : ℝ) := by
    exact_mod_cast (Nat.pow_lt_of_lt_clog (Nat.sub_lt hc_pos Nat.one_pos)).le
  have hlog_pow : ((Nat.clog 2 M - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (M : ℝ) := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow
  have hlog2_le : Real.log 2 ≤ Real.log (M : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hM)
  rw [Nat.cast_sub hc_pos, Nat.cast_one] at hlog_pow
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
  linarith

/-- Asymptotic `J`-sample batch time bound:
`sparseKrpSampleBatchOps U J = O(N R^3 + J ∑_k R^2 log max(I_k, R))` on
`{0 < R ∧ ∀ k, 0 < I k ∧ 2 ≤ max (I k) R}`. -/
theorem sparseKrpSampleBatchOps_isBigO {N : ℕ} :
    (fun p : Σ (I : Fin N → ℕ) (R _J : ℕ), ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ ↦
      (sparseKrpSampleBatchOps p.2.2.2 p.2.2.1 : ℝ))
      =O[𝓟 {p : Σ (I : Fin N → ℕ) (R _J : ℕ), ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ |
        0 < p.2.1 ∧ ∀ k : Fin N, 0 < p.1 k ∧ 2 ≤ max (p.1 k) p.2.1}]
    (fun p : Σ (I : Fin N → ℕ) (R _J : ℕ), ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ ↦
      (N : ℝ) * (p.2.1 : ℝ) ^ 3 +
        (p.2.2.1 : ℝ) * ∑ k : Fin N, (p.2.1 : ℝ) ^ 2 *
          Real.log ((max (p.1 k) p.2.1 : ℕ) : ℝ)) := by
  rw [Asymptotics.isBigO_principal]
  refine ⟨28 * (3 / Real.log 2 + 1), fun p ⟨hR, hIk⟩ ↦ ?_⟩
  set R := p.2.1
  set J := p.2.2.1
  set U := p.2.2.2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3_pos : 0 < 3 / Real.log 2 := div_pos (by norm_num) hlog2_pos
  have hnat : (sparseKrpSampleBatchOps U J : ℝ) ≤
      28 * ((N : ℝ) * (R : ℝ) ^ 3 +
        (J : ℝ) * ∑ k : Fin N, (R : ℝ) ^ 2 * ((Nat.clog 2 (max (p.1 k) R) : ℝ) + 1)) := by
    exact_mod_cast sparseKrpSampleBatchOps_le U hR J
  have hsum_le : (∑ k : Fin N, (R : ℝ) ^ 2 * ((Nat.clog 2 (max (p.1 k) R) : ℝ) + 1)) ≤
      (3 / Real.log 2 + 1) *
        ∑ k : Fin N, (R : ℝ) ^ 2 * Real.log ((max (p.1 k) R : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    set M : ℕ := max (p.1 k) R
    have hM2 : 2 ≤ M := (hIk k).2
    have hlog_nn : 0 ≤ Real.log (M : ℝ) :=
      Real.log_nonneg (by exact_mod_cast le_trans (by decide : 1 ≤ 2) hM2)
    have hc : (Nat.clog 2 M : ℝ) + 1 ≤ (3 / Real.log 2 + 1) * Real.log (M : ℝ) := by
      linarith [clog_add_one_le_three_div_log_two hM2]
    calc (R : ℝ) ^ 2 * ((Nat.clog 2 M : ℝ) + 1)
        ≤ (R : ℝ) ^ 2 * ((3 / Real.log 2 + 1) * Real.log (M : ℝ)) :=
          mul_le_mul_of_nonneg_left hc (sq_nonneg _)
      _ = (3 / Real.log 2 + 1) * ((R : ℝ) ^ 2 * Real.log (M : ℝ)) := by ring
  have hrhs_nn : 0 ≤ (N : ℝ) * (R : ℝ) ^ 3 +
      (J : ℝ) * ∑ k : Fin N, (R : ℝ) ^ 2 * Real.log ((max (p.1 k) R : ℕ) : ℝ) := by
    refine add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg J) ?_)
    refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) ?_
    exact Real.log_nonneg (by exact_mod_cast le_trans (by decide : 1 ≤ 2) (hIk k).2)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nn]
  have hpre_le : (N : ℝ) * (R : ℝ) ^ 3 ≤ (3 / Real.log 2 + 1) * ((N : ℝ) * (R : ℝ) ^ 3) := by
    nlinarith [(by positivity : 0 ≤ (N : ℝ) * (R : ℝ) ^ 3)]
  have hJ_le : (J : ℝ) * ∑ k : Fin N, (R : ℝ) ^ 2 * ((Nat.clog 2 (max (p.1 k) R) : ℝ) + 1) ≤
      (3 / Real.log 2 + 1) *
        ((J : ℝ) * ∑ k : Fin N, (R : ℝ) ^ 2 * Real.log ((max (p.1 k) R : ℕ) : ℝ)) := by
    calc (J : ℝ) * ∑ k : Fin N, (R : ℝ) ^ 2 * ((Nat.clog 2 (max (p.1 k) R) : ℝ) + 1)
        ≤ (J : ℝ) * ((3 / Real.log 2 + 1) *
            ∑ k : Fin N, (R : ℝ) ^ 2 * Real.log ((max (p.1 k) R : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg J)
      _ = (3 / Real.log 2 + 1) *
            ((J : ℝ) * ∑ k : Fin N, (R : ℝ) ^ 2 * Real.log ((max (p.1 k) R : ℕ) : ℝ)) := by ring
  linarith

/-- Unguarded `J`-sample batch time bound over `{0 < R ∧ ∀ k, 0 < I k}` using
`1 + Real.log (max (I_k, R))` (removing the `2 ≤ max (I_k, R)` guard needed only when
`I_k = R = 1`). -/
theorem sparseKrpSampleBatchOps_isBigO_oneAdd {N : ℕ} :
    (fun p : Σ (I : Fin N → ℕ) (R _J : ℕ), ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ ↦
      (sparseKrpSampleBatchOps p.2.2.2 p.2.2.1 : ℝ))
      =O[𝓟 {p : Σ (I : Fin N → ℕ) (R _J : ℕ), ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ |
        0 < p.2.1 ∧ ∀ k : Fin N, 0 < p.1 k}]
    (fun p : Σ (I : Fin N → ℕ) (R _J : ℕ), ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ ↦
      (N : ℝ) * (p.2.1 : ℝ) ^ 3 +
        (p.2.2.1 : ℝ) * ∑ k : Fin N, (p.2.1 : ℝ) ^ 2 *
          (1 + Real.log ((max (p.1 k) p.2.1 : ℕ) : ℝ))) := by
  rw [Asymptotics.isBigO_principal]
  refine ⟨28 * (3 / Real.log 2 + 1), fun p ⟨hR, _⟩ ↦ ?_⟩
  set R := p.2.1
  set J := p.2.2.1
  set U := p.2.2.2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3_pos : 0 < 3 / Real.log 2 := div_pos (by norm_num) hlog2_pos
  have hnat : (sparseKrpSampleBatchOps U J : ℝ) ≤
      28 * ((N : ℝ) * (R : ℝ) ^ 3 +
        (J : ℝ) * ∑ k : Fin N, (R : ℝ) ^ 2 * ((Nat.clog 2 (max (p.1 k) R) : ℝ) + 1)) := by
    exact_mod_cast sparseKrpSampleBatchOps_le U hR J
  have hsum_le : (∑ k : Fin N, (R : ℝ) ^ 2 * ((Nat.clog 2 (max (p.1 k) R) : ℝ) + 1)) ≤
      (3 / Real.log 2 + 1) *
        ∑ k : Fin N, (R : ℝ) ^ 2 * (1 + Real.log ((max (p.1 k) R : ℕ) : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    set M : ℕ := max (p.1 k) R
    have hM1 : 1 ≤ M := le_trans hR (le_max_right _ _)
    have hlog_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM1)
    have hc : (Nat.clog 2 M : ℝ) + 1 ≤ (3 / Real.log 2 + 1) * (1 + Real.log (M : ℝ)) := by
      by_cases hM2 : 2 ≤ M
      · have hcl := clog_add_one_le_three_div_log_two hM2
        nlinarith
      · have hM_eq : M = 1 := by omega
        rw [hM_eq]; norm_num; linarith
    calc (R : ℝ) ^ 2 * ((Nat.clog 2 M : ℝ) + 1)
        ≤ (R : ℝ) ^ 2 * ((3 / Real.log 2 + 1) * (1 + Real.log (M : ℝ))) :=
          mul_le_mul_of_nonneg_left hc (sq_nonneg _)
      _ = (3 / Real.log 2 + 1) * ((R : ℝ) ^ 2 * (1 + Real.log (M : ℝ))) := by ring
  have hrhs_nn : 0 ≤ (N : ℝ) * (R : ℝ) ^ 3 +
      (J : ℝ) * ∑ k : Fin N, (R : ℝ) ^ 2 * (1 + Real.log ((max (p.1 k) R : ℕ) : ℝ)) := by
    refine add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg J) ?_)
    refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) ?_
    linarith [Real.log_nonneg (by exact_mod_cast le_trans hR (le_max_right (p.1 k) R) :
      (1 : ℝ) ≤ (max (p.1 k) R : ℕ))]
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nn]
  have hpre_le : (N : ℝ) * (R : ℝ) ^ 3 ≤ (3 / Real.log 2 + 1) * ((N : ℝ) * (R : ℝ) ^ 3) := by
    nlinarith [(by positivity : 0 ≤ (N : ℝ) * (R : ℝ) ^ 3)]
  have hJ_le : (J : ℝ) * ∑ k : Fin N, (R : ℝ) ^ 2 * ((Nat.clog 2 (max (p.1 k) R) : ℝ) + 1) ≤
      (3 / Real.log 2 + 1) *
        ((J : ℝ) * ∑ k : Fin N, (R : ℝ) ^ 2 * (1 + Real.log ((max (p.1 k) R : ℕ) : ℝ))) := by
    calc (J : ℝ) * ∑ k : Fin N, (R : ℝ) ^ 2 * ((Nat.clog 2 (max (p.1 k) R) : ℝ) + 1)
        ≤ (J : ℝ) * ((3 / Real.log 2 + 1) *
            ∑ k : Fin N, (R : ℝ) ^ 2 * (1 + Real.log ((max (p.1 k) R : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg J)
      _ = (3 / Real.log 2 + 1) *
            ((J : ℝ) * ∑ k : Fin N, (R : ℝ) ^ 2 * (1 + Real.log ((max (p.1 k) R : ℕ) : ℝ))) := by
          ring
  linarith

/-- Temporary scalar scratch space used during loop-interchanged `SparseKRPSampler` batch sampling:
one first-stage tree `E_k` (`storageScalars R R 1` scalars) plus `3 * R ^ 2` Gram and eigenvector
workspace scalars. -/
def sparseKrpScratchScalars (R : ℕ) : ℕ :=
  if R = 0 then 0 else storageScalars R R 1 + 3 * R ^ 2

/-- Definitional expansion of `sparseKrpScratchScalars`. -/
theorem sparseKrpScratchScalars_def (R : ℕ) :
    sparseKrpScratchScalars R = if R = 0 then 0 else storageScalars R R 1 + 3 * R ^ 2 := by rfl

/-- Non-asymptotic scratch space bound: `sparseKrpScratchScalars R ≤ 5 * R ^ 3`. -/
theorem sparseKrpScratchScalars_le (R : ℕ) : sparseKrpScratchScalars R ≤ 5 * R ^ 3 := by
  rw [sparseKrpScratchScalars_def]
  rcases eq_or_ne R 0 with rfl | hR0
  · simp
  · rw [ite_eq_right hR0]
    have hR : 0 < R := Nat.pos_of_ne_zero hR0
    have hst : storageScalars R R 1 ≤ 2 * R ^ 3 := by
      have h1 := storageScalars_le hR hR Nat.one_pos
      have hdiv : (R + 1 - 1) / 1 = R := by simp
      rw [hdiv] at h1
      calc storageScalars R R 1 ≤ 2 * R * R ^ 2 := h1
        _ = 2 * R ^ 3 := by ring
    have hw : 3 * R ^ 2 ≤ 3 * R ^ 3 := by
      calc 3 * R ^ 2 = 3 * 1 * R ^ 2 := by ring
        _ ≤ 3 * R * R ^ 2 := Nat.mul_le_mul_right (R ^ 2) (Nat.mul_le_mul_left 3 hR)
        _ = 3 * R ^ 3 := by ring
    calc storageScalars R R 1 + 3 * R ^ 2
        ≤ 2 * R ^ 3 + 3 * R ^ 3 := Nat.add_le_add hst hw
      _ = 5 * R ^ 3 := by ring

/-- Asymptotic scratch space bound `sparseKrpScratchScalars R = O(R ^ 3)` on `Filter.atTop`. -/
theorem sparseKrpScratchScalars_isBigO :
    (fun R : ℕ ↦ (sparseKrpScratchScalars R : ℝ)) =O[Filter.atTop] (fun R : ℕ ↦ (R : ℝ) ^ 3) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨5, Filter.eventually_atTop.mpr ⟨0, fun R _ ↦ ?_⟩⟩
  have hle : (sparseKrpScratchScalars R : ℝ) ≤ 5 * (R : ℝ) ^ 3 := by
    exact_mod_cast sparseKrpScratchScalars_le R
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hle

private lemma sparseSingleUpdateOps_le_real_log_div {I R : ℕ}
    (U : Matrix (Fin I) (Fin R) ℝ) (h2R : 2 * R ≤ I) :
    (sparseSingleUpdateOps U : ℝ) ≤
      (50 / Real.log 2) * ((R : ℝ) * Real.log ((I : ℝ) / (R : ℝ))) := by
  rcases eq_or_ne R 0 with rfl | hR0
  · rw [sparseSingleUpdateOps_def, ite_eq_left (Or.inr rfl)]
    simp
  · have hR : 0 < R := Nat.pos_of_ne_zero hR0
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
    set x : ℝ := (I : ℝ) / (R : ℝ)
    have hx2 : 2 ≤ x := by
      rw [le_div_iff₀ hR_pos]
      exact_mod_cast h2R
    set K := (I + R - 1) / R
    have hK2 : 2 ≤ K := by
      rw [Nat.le_div_iff_mul_le hR]
      omega
    have hKR : K * R ≤ I + R := le_trans (Nat.div_mul_le_self _ _) (by omega)
    have hK_le_x1 : (K : ℝ) ≤ x + 1 := by
      have hcast : (K : ℝ) * (R : ℝ) ≤ (I : ℝ) + (R : ℝ) := by exact_mod_cast hKR
      have hdiv : ((I : ℝ) + (R : ℝ)) / (R : ℝ) = x + 1 := by
        rw [add_div, div_self hR_pos.ne']
      calc (K : ℝ) = ((K : ℝ) * (R : ℝ)) / (R : ℝ) := by rw [mul_div_cancel_right₀ _ hR_pos.ne']
        _ ≤ ((I : ℝ) + (R : ℝ)) / (R : ℝ) := div_le_div_of_nonneg_right hcast hR_pos.le
        _ = x + 1 := hdiv
    have hK_le_sq : (K : ℝ) ≤ x ^ 2 := by nlinarith
    have hlogK : Real.log (K : ℝ) ≤ 2 * Real.log x := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (K : ℝ)) hK_le_sq
      have h2 : Real.log (x ^ 2) = 2 * Real.log x := by simp
      linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_x : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
    have hc_pos : 0 < Nat.clog 2 K := Nat.clog_pos one_lt_two hK2
    have hpow : (2 : ℝ) ^ (Nat.clog 2 K - 1) ≤ (K : ℝ) := by
      exact_mod_cast (Nat.pow_lt_of_lt_clog (Nat.sub_lt hc_pos Nat.one_pos)).le
    have hlog_pow : ((Nat.clog 2 K - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (K : ℝ) := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow
    have hlog2_K : Real.log 2 ≤ Real.log (K : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hK2)
    rw [Nat.cast_sub hc_pos, Nat.cast_one] at hlog_pow
    have hclog_div : (Nat.clog 2 K : ℝ) + 1 ≤ (5 / Real.log 2) * Real.log x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      linarith
    have hu : (sparseSingleUpdateOps U : ℝ) ≤ 10 * (R : ℝ) * ((Nat.clog 2 K : ℝ) + 1) := by
      exact_mod_cast sparseSingleUpdateOps_le U
    calc (sparseSingleUpdateOps U : ℝ)
        ≤ 10 * (R : ℝ) * ((Nat.clog 2 K : ℝ) + 1) := hu
      _ ≤ 10 * (R : ℝ) * ((5 / Real.log 2) * Real.log x) :=
          mul_le_mul_of_nonneg_left hclog_div (by positivity)
      _ = (50 / Real.log 2) * ((R : ℝ) * Real.log x) := by ring

/-- Asymptotic single-entry update time bound `sparseSingleUpdateOps U = O(R * log(I / R))` on
`2 * R ≤ I`. -/
theorem sparseKrpSingleUpdateOps_isBigO :
    (fun p : Σ (I R : ℕ), Matrix (Fin I) (Fin R) ℝ ↦ (sparseSingleUpdateOps p.2.2 : ℝ))
      =O[𝓟 {p : Σ (I R : ℕ), Matrix (Fin I) (Fin R) ℝ | 2 * p.2.1 ≤ p.1}]
    (fun p : Σ (I R : ℕ), Matrix (Fin I) (Fin R) ℝ ↦
      (p.2.1 : ℝ) * Real.log ((p.1 : ℝ) / (p.2.1 : ℝ))) := by
  rw [Asymptotics.isBigO_principal]
  refine ⟨50 / Real.log 2, fun p hp ↦ ?_⟩
  have hle := sparseSingleUpdateOps_le_real_log_div p.2.2 hp
  have hrhs_nn : 0 ≤ (p.2.1 : ℝ) * Real.log ((p.1 : ℝ) / (p.2.1 : ℝ)) := by
    rcases eq_or_ne p.2.1 0 with h0 | h0
    · simp [h0]
    · have hR : (0 : ℝ) < (p.2.1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      have hx2 : 2 ≤ (p.1 : ℝ) / (p.2.1 : ℝ) := by rw [le_div_iff₀ hR]; exact_mod_cast hp
      exact mul_nonneg hR.le (Real.log_nonneg (by linarith))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nn]
  exact hle

/-- Asymptotic single-entry update time bound `sparseSingleUpdateOps (U I) = O(R * log(I / R))`
as `I → ∞` (`Filter.atTop`). -/
theorem sparseKrpSingleUpdateOps_isBigO_atTop (R : ℕ)
    (U : ∀ I : ℕ, Matrix (Fin I) (Fin R) ℝ) :
    (fun I : ℕ ↦ (sparseSingleUpdateOps (U I) : ℝ))
      =O[Filter.atTop]
    (fun I : ℕ ↦ (R : ℝ) * Real.log ((I : ℝ) / (R : ℝ))) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨50 / Real.log 2, Filter.eventually_atTop.mpr ⟨2 * R, fun I hI ↦ ?_⟩⟩
  have hle := sparseSingleUpdateOps_le_real_log_div (U I) hI
  have hrhs_nn : 0 ≤ (R : ℝ) * Real.log ((I : ℝ) / (R : ℝ)) := by
    rcases eq_or_ne R 0 with rfl | h0
    · simp
    · have hR : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      have hx2 : 2 ≤ (I : ℝ) / (R : ℝ) := by rw [le_div_iff₀ hR]; exact_mod_cast hI
      exact mul_nonneg hR.le (Real.log_nonneg (by linarith))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nn]
  exact hle

/-- Unguarded multivariate sparse single-entry update bound over `{0 < R}` with
`1 + max 0 (Real.log (I / R))` (removing the `2 * R ≤ I` guard needed only for unshifted
`Real.log (I / R)`). -/
theorem sparseKrpSingleUpdateOps_isBigO_oneAdd :
    (fun p : Σ (I R : ℕ), Matrix (Fin I) (Fin R) ℝ ↦ (sparseSingleUpdateOps p.2.2 : ℝ))
      =O[𝓟 {p : Σ (I R : ℕ), Matrix (Fin I) (Fin R) ℝ | 0 < p.2.1}]
    (fun p : Σ (I R : ℕ), Matrix (Fin I) (Fin R) ℝ ↦
      (p.2.1 : ℝ) * (1 + max 0 (Real.log ((p.1 : ℝ) / (p.2.1 : ℝ))))) := by
  rw [Asymptotics.isBigO_principal]
  refine ⟨50 / Real.log 2, fun p hR ↦ ?_⟩
  have hR_pos : (0 : ℝ) < (p.2.1 : ℝ) := Nat.cast_pos.mpr hR
  have hlog_nn : 0 ≤ max 0 (Real.log ((p.1 : ℝ) / (p.2.1 : ℝ))) := le_max_left _ _
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  by_cases h2R : 2 * p.2.1 ≤ p.1
  · have h1 := sparseSingleUpdateOps_le_real_log_div p.2.2 h2R
    have hx2 : 2 ≤ (p.1 : ℝ) / (p.2.1 : ℝ) := (le_div_iff₀ hR_pos).mpr (by exact_mod_cast h2R)
    have hlog_ge : 0 ≤ Real.log ((p.1 : ℝ) / (p.2.1 : ℝ)) := Real.log_nonneg (by linarith)
    have hle1 : Real.log ((p.1 : ℝ) / (p.2.1 : ℝ)) ≤
        1 + max 0 (Real.log ((p.1 : ℝ) / (p.2.1 : ℝ))) :=
      le_trans (le_max_right _ _) (by linarith)
    calc (sparseSingleUpdateOps p.2.2 : ℝ)
        ≤ (50 / Real.log 2) * ((p.2.1 : ℝ) * Real.log ((p.1 : ℝ) / (p.2.1 : ℝ))) := h1
      _ ≤ (50 / Real.log 2) *
          ((p.2.1 : ℝ) * (1 + max 0 (Real.log ((p.1 : ℝ) / (p.2.1 : ℝ))))) := by
          gcongr
  · have hlt : p.1 < 2 * p.2.1 := not_le.mp h2R
    have hK_le : (p.1 + p.2.1 - 1) / p.2.1 ≤ 2 := by
      rw [Nat.div_le_iff_le_mul_add_pred hR]; omega
    have hclog : Nat.clog 2 ((p.1 + p.2.1 - 1) / p.2.1) ≤ 1 :=
      le_trans (Nat.clog_mono_right 2 hK_le) (by decide)
    have hnat : sparseSingleUpdateOps p.2.2 ≤ 20 * p.2.1 := by
      have := sparseSingleUpdateOps_le p.2.2; nlinarith
    have h20_50 : (20 : ℝ) ≤ 50 / Real.log 2 := by
      have hlog2_le : Real.log 2 ≤ 1 :=
        (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)
      rw [le_div_iff₀ (Real.log_pos (by norm_num))]; nlinarith
    have h1_le : (1 : ℝ) ≤ 1 + max 0 (Real.log ((p.1 : ℝ) / (p.2.1 : ℝ))) := by linarith
    have hdiv_nn : 0 ≤ (50 : ℝ) / Real.log 2 :=
      div_nonneg (by norm_num) (Real.log_pos (by norm_num)).le
    calc (sparseSingleUpdateOps p.2.2 : ℝ)
        ≤ 20 * (p.2.1 : ℝ) := by exact_mod_cast hnat
      _ ≤ (50 / Real.log 2) * (p.2.1 : ℝ) := mul_le_mul_of_nonneg_right h20_50 hR_pos.le
      _ ≤ (50 / Real.log 2) *
          ((p.2.1 : ℝ) * (1 + max 0 (Real.log ((p.1 : ℝ) / (p.2.1 : ℝ))))) :=
        mul_le_mul_of_nonneg_left
          (by simpa using mul_le_mul_of_nonneg_left h1_le hR_pos.le) hdiv_nn

/-! ### Instrumented Execution Cost Wrappers for `SparseKRPSampler` -/

/-- Tree depth invariant asserting every `ks.Z j` satisfies `SparseRowSampler.depthBound`. -/
def SparseKRPSampler.depthBound {N R : ℕ} {I : Fin N → ℕ} (ks : SparseKRPSampler I R) : Prop :=
  ∀ j : Fin N, (ks.Z j).depthBound

/-- `constructSparseKRPSampler` satisfies `depthBound`. -/
theorem constructSparseKRPSampler_depthBound {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ)
    (hI : ∀ j : Fin N, 0 < I j) (hR : 0 < R) :
    (constructSparseKRPSampler U hI hR).depthBound := by
  intro j
  rw [constructSparseKRPSampler_Z]
  exact buildSparseRowSampler_depthBound (U j) (hI j) hR

/-- `SparseKRPSampler.updateEntry` preserves `depthBound` (in both no-overflow and overflow
branches). -/
theorem SparseKRPSampler.updateEntry_depthBound {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (hdb : ks.depthBound) (j : Fin N) (r : Fin (I j))
    (c : Fin R) (u_hat : ℝ) : (ks.updateEntry j r c u_hat).depthBound := by
  intro j'
  rcases eq_or_ne j' j with rfl | hj
  · rw [ks.updateEntry_Z_self]; exact (ks.Z j').updateEntry_depthBound (hdb j') r c u_hat
  · rw [ks.updateEntry_Z_of_ne hj]; exact hdb j'

/-- `SparseKRPSampler.updateFactor` preserves `depthBound`. -/
theorem SparseKRPSampler.updateFactor_depthBound {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (hdb : ks.depthBound) (j : Fin N)
    (U_new : Matrix (Fin (I j)) (Fin R) ℝ) : (ks.updateFactor j U_new).depthBound := by
  intro j'
  rcases eq_or_ne j' j with rfl | hj
  · rw [ks.updateFactor_Z_self]
    exact buildSparseRowSampler_depthBound U_new (ks.hI j') ks.hR
  · rw [ks.updateFactor_Z_of_ne hj]; exact hdb j'

/-- `SparseKRPSampler.restrictSubfamily` preserves `depthBound`. -/
theorem SparseKRPSampler.restrictSubfamily_depthBound {M N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (hdb : ks.depthBound) (e : Fin M ↪ Fin N) :
    (ks.restrictSubfamily e).depthBound := by
  intro m
  rw [ks.restrictSubfamily_Z]
  exact hdb (e m)

/-- Instrumented `constructSparseKRPSampler` pairing the constructed `SparseKRPSampler` with its
executed construction operation count. -/
noncomputable def constructSparseKRPSamplerWithCost {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ)
    (hI : ∀ j : Fin N, 0 < I j) (hR : 0 < R) : SparseKRPSampler I R × ℕ :=
  (constructSparseKRPSampler U hI hR,
    ∑ j : Fin N, (buildSparseRowSamplerWithCost (U j) (hI j) hR).2)

/-- First component of `constructSparseKRPSamplerWithCost` equals `constructSparseKRPSampler`. -/
@[simp]
theorem constructSparseKRPSamplerWithCost_fst {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ)
    (hI : ∀ j : Fin N, 0 < I j) (hR : 0 < R) :
    (constructSparseKRPSamplerWithCost U hI hR).1 = constructSparseKRPSampler U hI hR := by rfl

/-- Executed construction cost of `constructSparseKRPSamplerWithCost` equals
`sparseKrpConstructOps U ≤ 4 * R * ∑ j, matrixNnz (U j)`. -/
theorem constructSparseKRPSamplerWithCost_snd_le {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ)
    (hI : ∀ j : Fin N, 0 < I j) (hR : 0 < R) :
    (constructSparseKRPSamplerWithCost U hI hR).2 = sparseKrpConstructOps U ∧
      (constructSparseKRPSamplerWithCost U hI hR).2 ≤ 4 * R * ∑ j : Fin N, matrixNnz (U j) := by
  have heq : (constructSparseKRPSamplerWithCost U hI hR).2 = sparseKrpConstructOps U := by
    dsimp only [constructSparseKRPSamplerWithCost]
    rw [sparseKrpConstructOps_def]
    exact Finset.sum_congr rfl fun j _ ↦ (buildSparseRowSamplerWithCost_snd_le (U j) (hI j) hR).1
  exact ⟨heq, heq ▸ sparseKrpConstructOps_le U⟩

/-- Instrumented single-entry update pairing `ks.updateEntry j r c u_hat` with its executed cost
`(ks.Z j).updateEntryOps r c u_hat` (covering both in-place path update and overflow rebuild). -/
noncomputable def SparseKRPSampler.updateEntryWithCost {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (j : Fin N) (r : Fin (I j)) (c : Fin R) (u_hat : ℝ) :
    SparseKRPSampler I R × ℕ :=
  (ks.updateEntry j r c u_hat, (ks.Z j).updateEntryOps r c u_hat)

/-- First component of `ks.updateEntryWithCost` equals `ks.updateEntry`. -/
@[simp]
theorem SparseKRPSampler.updateEntryWithCost_fst {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (j : Fin N) (r : Fin (I j)) (c : Fin R) (u_hat : ℝ) :
    (ks.updateEntryWithCost j r c u_hat).1 = ks.updateEntry j r c u_hat := by rfl

/-- Under `ks.U j r c ≠ 0 ∨ u_hat = 0` and `ks.depthBound`, `ks.updateEntryWithCost` executes the
in-place path update in `≤ 10 * R * (Nat.clog 2 ⌈I j / R⌉ + 1)` operations. -/
theorem SparseKRPSampler.updateEntryWithCost_snd_of_no_overflow {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (hdb : ks.depthBound) (j : Fin N) (r : Fin (I j)) (c : Fin R)
    (u_hat : ℝ) (hno : ks.U j r c ≠ 0 ∨ u_hat = 0) :
    (ks.updateEntryWithCost j r c u_hat).2 ≤ 10 * R * (Nat.clog 2 ((I j + R - 1) / R) + 1) := by
  have hno' : (ks.Z j).U r c ≠ 0 ∨ u_hat = 0 := by rwa [ks.hZ_U j]
  simpa only [SparseKRPSampler.updateEntryWithCost, SparseRowSampler.updateEntryWithCost_snd]
    using (ks.Z j).updateEntryWithCost_snd_of_no_overflow (hdb j) r c u_hat hno'

/-- On zero-to-nonzero leaf overflow (`¬ (ks.Z j).tree.LeafCapacityPreserved (ks.U j) r c u_hat`),
`ks.updateEntryWithCost` executes the rebuild fallback in `≤ 4 * R * (matrixNnz (ks.U j) + 1)`
operations. -/
theorem SparseKRPSampler.updateEntryWithCost_snd_of_overflow {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (j : Fin N) (r : Fin (I j)) (c : Fin R) (u_hat : ℝ)
    (hovf : ¬ (ks.Z j).tree.LeafCapacityPreserved (ks.U j) r c u_hat) :
    (ks.updateEntryWithCost j r c u_hat).2 ≤ 4 * R * (matrixNnz (ks.U j) + 1) := by
  have hovf' : ¬ (ks.Z j).tree.LeafCapacityPreserved (ks.Z j).U r c u_hat := by
    rwa [ks.hZ_U j]
  have hle := ((ks.Z j).updateEntryWithCost_snd_of_overflow r c u_hat hovf').2
  rw [SparseRowSampler.updateEntryWithCost_snd, ks.hZ_U j] at hle
  exact hle

/-- Instrumented single-mode transition of `SparseKRPSampler.krpStepUpdate`. -/
noncomputable def SparseKRPSampler.krpStepUpdateWithCost {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) {k : ℕ} (hk : k < N) (E_k : RowSampler R R 1)
    (st : KRPPrefix I k × (Fin R → ℝ)) (p : ℝ × ℝ) :
    (KRPPrefix I (k + 1) × (Fin R → ℝ)) × ℕ :=
  let hY := krpFutureGram_posSemidef ks.U ⟨k, hk⟩
  let uRes := E_k.querySampleWithCost st.2 p.1
  let h2 := fun r ↦ psdEigenvectorMatrix hY r uRes.1 * st.2 r
  let tRes := (ks.Z ⟨k, hk⟩).querySampleWithCost h2 p.2
  ((prefixSnoc hk st.1 tRes.1, st.2 * ks.U ⟨k, hk⟩ tRes.1), uRes.2 + tRes.2 + R)

private theorem SparseKRPSampler.krpStepUpdateWithCost_fst {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) {k : ℕ} (hk : k < N) (E_k : RowSampler R R 1)
    (st : KRPPrefix I k × (Fin R → ℝ)) (p : ℝ × ℝ) :
    (ks.krpStepUpdateWithCost hk E_k st p).1 = ks.krpStepUpdate hk E_k st p := by
  simp only [SparseKRPSampler.krpStepUpdateWithCost, SparseKRPSampler.krpStepUpdate_def,
    RowSampler.querySampleWithCost_fst, SparseRowSampler.querySampleWithCost_fst]

/-- Instrumented outer-mode loop-interchanged recursion of `SparseKRPSampler.sampleBatchLowMemAux`.
-/
noncomputable def SparseKRPSampler.sampleBatchLowMemAuxWithCost {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (J : ℕ) (ω : Fin J → Fin N → ℝ × ℝ) :
    ∀ (k : ℕ), k ≤ N → (Fin J → KRPPrefix I k × (Fin R → ℝ)) × ℕ
  | 0, _ => (fun _ ↦ (prefixZero, 1), 0)
  | k + 1, hk1 =>
    let prev := ks.sampleBatchLowMemAuxWithCost J ω k (Nat.le_of_succ_le hk1)
    let kFin : Fin N := ⟨k, hk1⟩
    let E_res := buildRowSamplerWithCost
      (psdScaledEigTranspose (krpFutureGram_posSemidef ks.U kFin))
      (ks.factorGram kFin) (ks.factorGram_posSemidef kFin) Nat.one_pos ks.hR
    let gramCost :=
      if (ks.Z kFin).rootGram.isSome then 0 else 2 * R * matrixNnz (ks.U kFin)
    let setupCost := gramCost + 3 * R ^ 3 + E_res.2
    let steps := fun d ↦ ks.krpStepUpdateWithCost hk1 E_res.1 (prev.1 d) (ω d kFin)
    (fun d ↦ (steps d).1, prev.2 + setupCost + ∑ d : Fin J, (steps d).2)

private theorem SparseKRPSampler.sampleBatchLowMemAuxWithCost_fst {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (J : ℕ) (ω : Fin J → Fin N → ℝ × ℝ) (k : ℕ) (hk : k ≤ N) :
    (ks.sampleBatchLowMemAuxWithCost J ω k hk).1 = ks.sampleBatchLowMemAux J ω k hk := by
  induction k with
  | zero =>
    rw [SparseKRPSampler.sampleBatchLowMemAux_zero]; rfl
  | succ k ih =>
    funext d
    simp only [SparseKRPSampler.sampleBatchLowMemAuxWithCost,
      SparseKRPSampler.sampleBatchLowMemAux_succ, buildRowSamplerWithCost_fst,
      ← SparseKRPSampler.stage1Sampler_def, SparseKRPSampler.krpStepUpdateWithCost_fst]
    rw [ih (Nat.le_of_succ_le hk)]

/-- Instrumented low-memory `J`-sample sparse KRP batch query pairing `ks.sampleBatchLowMem J ω`
with its executed scalar operation count. -/
noncomputable def SparseKRPSampler.sampleBatchLowMemWithCost {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (J : ℕ) (ω : Fin J → Fin N → ℝ × ℝ) :
    (Fin J → ∀ k : Fin N, Fin (I k)) × ℕ :=
  let res := ks.sampleBatchLowMemAuxWithCost J ω N le_rfl
  (fun d ↦ prefixFullEquiv (res.1 d).1, res.2)

/-- First component of `ks.sampleBatchLowMemWithCost J ω` equals `ks.sampleBatchLowMem J ω`. -/
@[simp]
theorem SparseKRPSampler.sampleBatchLowMemWithCost_fst {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (J : ℕ) (ω : Fin J → Fin N → ℝ × ℝ) :
    (ks.sampleBatchLowMemWithCost J ω).1 = ks.sampleBatchLowMem J ω := by
  dsimp only [SparseKRPSampler.sampleBatchLowMemWithCost]
  rw [ks.sampleBatchLowMem_def, ks.sampleBatchLowMemAuxWithCost_fst]

private theorem SparseKRPSampler.sampleBatchLowMemAuxWithCost_snd_le {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (hdb : ks.depthBound) (J : ℕ) (ω : Fin J → Fin N → ℝ × ℝ)
    (k : ℕ) (hk : k ≤ N) :
    (ks.sampleBatchLowMemAuxWithCost J ω k hk).2 ≤
      k * (5 * R ^ 3 + buildOps R R 1) +
        J * ∑ a : Fin N, if a.1 < k then
          28 * (R ^ 2 * (Nat.clog 2 (max (I a) R) + 1)) else 0 := by
  induction k with
  | zero => simp [SparseKRPSampler.sampleBatchLowMemAuxWithCost]
  | succ k ih =>
    have hk_le : k ≤ N := Nat.le_of_succ_le hk
    have ih' := ih hk_le
    let kFin : Fin N := ⟨k, hk⟩
    have hsetup :
        (if (ks.Z kFin).rootGram.isSome then 0 else 2 * R * matrixNnz (ks.U kFin)) +
          3 * R ^ 3 +
          (buildRowSamplerWithCost
            (psdScaledEigTranspose (krpFutureGram_posSemidef ks.U kFin))
            (ks.factorGram kFin) (ks.factorGram_posSemidef kFin) Nat.one_pos ks.hR).2 ≤
          5 * R ^ 3 + buildOps R R 1 := by
      have hg : (if (ks.Z kFin).rootGram.isSome then 0 else 2 * R * matrixNnz (ks.U kFin)) ≤
          2 * R ^ 3 := by
        split_ifs with hsome
        · exact Nat.zero_le _
        · have hnone : (ks.Z kFin).rootGram = none := Option.not_isSome_iff_eq_none.mp hsome
          exact (ks.singleLeaf_gram_ops_le kFin hnone).2.2
      have hb := (buildRowSamplerWithCost_snd_le
        (psdScaledEigTranspose (krpFutureGram_posSemidef ks.U kFin))
        (ks.factorGram kFin) (ks.factorGram_posSemidef kFin) Nat.one_pos ks.hR).1
      omega
    have hstep (d : Fin J) :
        (ks.krpStepUpdateWithCost hk
          (buildRowSamplerWithCost
            (psdScaledEigTranspose (krpFutureGram_posSemidef ks.U kFin))
            (ks.factorGram kFin) (ks.factorGram_posSemidef kFin) Nat.one_pos ks.hR).1
          ((ks.sampleBatchLowMemAuxWithCost J ω k hk_le).1 d) (ω d kFin)).2 ≤
          28 * (R ^ 2 * (Nat.clog 2 (max (I kFin) R) + 1)) := by
      dsimp only [SparseKRPSampler.krpStepUpdateWithCost]
      set E_k := (buildRowSamplerWithCost
        (psdScaledEigTranspose (krpFutureGram_posSemidef ks.U kFin))
        (ks.factorGram kFin) (ks.factorGram_posSemidef kFin) Nat.one_pos ks.hR).1
      have hE_tree : ∀ t, E_k.tree = some t → t.depth ≤ Nat.clog 2 ((R + 1 - 1) / 1) := by
        dsimp only [E_k]; rw [buildRowSamplerWithCost_fst]
        exact fun t ht ↦ buildRowSampler_tree_depth_le _ _ _ Nat.one_pos ks.hR ht
      have hE := RowSampler.querySampleWithCost_snd_le E_k
        ((ks.sampleBatchLowMemAuxWithCost J ω k hk_le).1 d).2 (ω d kFin).1 ks.hR hE_tree
      simp only [Nat.add_sub_cancel, Nat.div_one, one_mul] at hE
      have hZ := (ks.Z kFin).querySampleWithCost_snd_le (hdb kFin)
        (fun r ↦ psdEigenvectorMatrix (krpFutureGram_posSemidef ks.U kFin) r
          (E_k.querySampleWithCost ((ks.sampleBatchLowMemAuxWithCost J ω k hk_le).1 d).2
            (ω d kFin).1).1 *
          ((ks.sampleBatchLowMemAuxWithCost J ω k hk_le).1 d).2 r)
        (ω d kFin).2
      have hc1 : Nat.clog 2 R ≤ Nat.clog 2 (max (I kFin) R) :=
        Nat.clog_mono_right 2 (le_max_right (I kFin) R)
      have hc2 : Nat.clog 2 ((I kFin + R - 1) / R) ≤ Nat.clog 2 (max (I kFin) R) :=
        Nat.clog_mono_right 2 (ceilDiv_le_max_local ks.hR)
      have hR2 : R ≤ R ^ 2 := by nlinarith [ks.hR]
      have hterm1 : 11 * (R ^ 2 * Nat.clog 2 R + R ^ 2) ≤
          11 * (R ^ 2 * (Nat.clog 2 (max (I kFin) R) + 1)) := by
        have : R ^ 2 * Nat.clog 2 R ≤ R ^ 2 * Nat.clog 2 (max (I kFin) R) :=
          Nat.mul_le_mul_left _ hc1
        nlinarith
      have hterm2 : 16 * (R ^ 2 * Nat.clog 2 ((I kFin + R - 1) / R) + R ^ 2) ≤
          16 * (R ^ 2 * (Nat.clog 2 (max (I kFin) R) + 1)) := by
        have : R ^ 2 * Nat.clog 2 ((I kFin + R - 1) / R) ≤
            R ^ 2 * Nat.clog 2 (max (I kFin) R) :=
          Nat.mul_le_mul_left _ hc2
        nlinarith
      have hterm3 : R ≤ R ^ 2 * (Nat.clog 2 (max (I kFin) R) + 1) := by nlinarith
      linarith
    have hsum_d : (∑ d : Fin J,
        (ks.krpStepUpdateWithCost hk
          (buildRowSamplerWithCost
            (psdScaledEigTranspose (krpFutureGram_posSemidef ks.U kFin))
            (ks.factorGram kFin) (ks.factorGram_posSemidef kFin) Nat.one_pos ks.hR).1
          ((ks.sampleBatchLowMemAuxWithCost J ω k hk_le).1 d) (ω d kFin)).2) ≤
        J * (28 * (R ^ 2 * (Nat.clog 2 (max (I kFin) R) + 1))) := by
      calc (∑ d : Fin J, _)
          ≤ ∑ _d : Fin J, 28 * (R ^ 2 * (Nat.clog 2 (max (I kFin) R) + 1)) :=
            Finset.sum_le_sum fun d _ ↦ hstep d
        _ = J * (28 * (R ^ 2 * (Nat.clog 2 (max (I kFin) R) + 1))) := by simp
    have hsum_split :
        (∑ a : Fin N, if a.1 < k + 1 then 28 * (R ^ 2 * (Nat.clog 2 (max (I a) R) + 1)) else 0) =
        (∑ a : Fin N, if a.1 < k then 28 * (R ^ 2 * (Nat.clog 2 (max (I a) R) + 1)) else 0) +
          28 * (R ^ 2 * (Nat.clog 2 (max (I kFin) R) + 1)) := by
      have hk_eq : ∀ a : Fin N,
          (if a.1 < k + 1 then 28 * (R ^ 2 * (Nat.clog 2 (max (I a) R) + 1)) else 0) =
          (if a.1 < k then 28 * (R ^ 2 * (Nat.clog 2 (max (I a) R) + 1)) else 0) +
            (if a = kFin then 28 * (R ^ 2 * (Nat.clog 2 (max (I a) R) + 1)) else 0) := by
        intro a
        by_cases h1 : a.1 < k
        · have hne : a ≠ kFin := fun h ↦ by subst h; simp [kFin] at h1
          have h2 : a.1 < k + 1 := Nat.lt_succ_of_lt h1
          simp [h1, h2, hne]
        · by_cases h2 : a = kFin
          · subst h2; simp [kFin]
          · have h3 : ¬ (a.1 < k + 1) := by
              intro hlt
              have : a.1 = k := by omega
              exact h2 (Fin.ext this)
            simp [h1, h2, h3]
      simp only [hk_eq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    dsimp only [SparseKRPSampler.sampleBatchLowMemAuxWithCost]
    have htot := Nat.add_le_add (Nat.add_le_add ih' hsetup) hsum_d
    have heq : k * (5 * R ^ 3 + buildOps R R 1) +
        J * ∑ a : Fin N,
          (if a.1 < k then 28 * (R ^ 2 * (Nat.clog 2 (max (I a) R) + 1)) else 0) +
        (5 * R ^ 3 + buildOps R R 1) + J * (28 * (R ^ 2 * (Nat.clog 2 (max (I kFin) R) + 1))) =
        (k + 1) * (5 * R ^ 3 + buildOps R R 1) +
        J * ∑ a : Fin N,
          (if a.1 < k + 1 then 28 * (R ^ 2 * (Nat.clog 2 (max (I a) R) + 1)) else 0) := by
      rw [hsum_split]; ring
    exact le_trans htot heq.le

/-- Executed batch operation count of `ks.sampleBatchLowMemWithCost J ω` satisfies the Corollary
A.1 bound `28 * (N * R^3 + J * ∑ k, R^2 * (Nat.clog 2 (max (I k) R) + 1))` under
`ks.depthBound`. -/
theorem SparseKRPSampler.sampleBatchLowMemWithCost_snd_le {N R : ℕ} {I : Fin N → ℕ}
    (ks : SparseKRPSampler I R) (hdb : ks.depthBound) (J : ℕ) (ω : Fin J → Fin N → ℝ × ℝ) :
    (ks.sampleBatchLowMemWithCost J ω).2 ≤
      28 * (N * R ^ 3 + J * ∑ k : Fin N, R ^ 2 * (Nat.clog 2 (max (I k) R) + 1)) := by
  have haux := ks.sampleBatchLowMemAuxWithCost_snd_le hdb J ω N le_rfl
  have hb1 : buildOps R R 1 ≤ 3 * R ^ 3 := by
    calc buildOps R R 1 ≤ 3 * R * R ^ 2 := buildOps_le (I := R) (R := R) Nat.one_pos
      _ = 3 * R ^ 3 := by ring
  have hsetup : N * (5 * R ^ 3 + buildOps R R 1) ≤ 8 * (N * R ^ 3) := by
    have : 5 * R ^ 3 + buildOps R R 1 ≤ 8 * R ^ 3 := by omega
    calc N * (5 * R ^ 3 + buildOps R R 1) ≤ N * (8 * R ^ 3) := Nat.mul_le_mul_left N this
      _ = 8 * (N * R ^ 3) := by ring
  have hsum : (∑ a : Fin N, if a.1 < N then
      28 * (R ^ 2 * (Nat.clog 2 (max (I a) R) + 1)) else 0) =
      28 * ∑ a : Fin N, R ^ 2 * (Nat.clog 2 (max (I a) R) + 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [a.2]
  dsimp only [SparseKRPSampler.sampleBatchLowMemWithCost]
  rw [hsum] at haux
  nlinarith

/-- **Corollary A.1 (Sparse-Input Khatri-Rao Modification)**:
for sparse input matrices `U j ∈ ℝ^{I_j × R}` (`0 < I j`, `0 < R`), `constructSparseKRPSampler`
produces `ks : SparseKRPSampler I R` achieving:
1. Exact single-sample, `J`-sample low-memory batch, and arbitrary-subfamily product leverage-score
   distributions (`rowLeveragePMF`),
2. Instrumented single-entry updates (`ks.updateEntryWithCost`) executing the in-place path update
   (`depth` and `segments` preserved) in `≤ 10 * R * (Nat.clog 2 ⌈I j / R⌉ + 1)` ops when
   `U j r c ≠ 0 ∨ u_hat = 0`, and falling back to `buildSparseRowSampler` in
   `≤ 4 * R * (matrixNnz (U j) + 1)` ops on zero-to-nonzero leaf overflow,
3. Instrumented construction `(constructSparseKRPSamplerWithCost U hI hR).2 ≤ 4 * R * ∑ j,
   matrixNnz (U j)`,
4. Persistent storage `∑ j, (ks.Z j).storageScalars = sparseKrpStorageScalars U ≤
   4 * ∑ j, matrixNnz (U j)`,
5. Instrumented batch sampling ops
   `≤ 28 * (N * R^3 + J * ∑ k, R^2 * (Nat.clog 2 (max (I k) R) + 1))`, and
6. Sampling scratch space `sparseKrpScratchScalars R ≤ 5 * R ^ 3`. -/
theorem sparse_input_krp_modification {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ)
    (hI : ∀ j : Fin N, 0 < I j) (hR : 0 < R) :
    ∃ ks : SparseKRPSampler I R,
      ks.U = U ∧
      (∀ hA : krpFin U ≠ 0,
        (krpSampleMeasure N).map ks.sampleOne = (rowLeveragePMF hA).toMeasure ∧
        ∀ J : ℕ,
          ks.sampleBatchLowMem J = ks.sampleBatch J ∧
          (krpBatchMeasure J N).map (ks.sampleBatchLowMem J) =
            Measure.pi fun _ : Fin J ↦ (rowLeveragePMF hA).toMeasure) ∧
      (∀ {M : ℕ} (e : Fin M ↪ Fin N) (hSub : krpFin (subfamilyFactors U e) ≠ 0) (J : ℕ),
        (krpBatchMeasure J M).map (ks.sampleSubfamilyBatch e J) =
          Measure.pi fun _ : Fin J ↦ (rowLeveragePMF hSub).toMeasure) ∧
      (∀ (j : Fin N) (r : Fin (I j)) (c : Fin R) (u_hat : ℝ),
        (ks.updateEntry j r c u_hat).U = Function.update U j (matrixUpdateEntry (U j) r c u_hat) ∧
        (ks.updateEntryWithCost j r c u_hat).1 = ks.updateEntry j r c u_hat ∧
        (U j r c ≠ 0 ∨ u_hat = 0 →
          ((ks.updateEntry j r c u_hat).Z j).tree.depth = (ks.Z j).tree.depth ∧
          ((ks.updateEntry j r c u_hat).Z j).segments = (ks.Z j).segments ∧
          (ks.updateEntryWithCost j r c u_hat).2 ≤ 10 * R * (Nat.clog 2 ((I j + R - 1) / R) + 1)) ∧
        (¬ (ks.Z j).tree.LeafCapacityPreserved (U j) r c u_hat →
          (ks.updateEntryWithCost j r c u_hat).2 ≤ 4 * R * (matrixNnz (U j) + 1))) ∧
      ((constructSparseKRPSamplerWithCost U hI hR).1 = ks ∧
        (constructSparseKRPSamplerWithCost U hI hR).2 ≤ 4 * R * ∑ j : Fin N, matrixNnz (U j)) ∧
      ((∑ j : Fin N, (ks.Z j).storageScalars) = sparseKrpStorageScalars U ∧
        sparseKrpStorageScalars U ≤ 4 * ∑ j : Fin N, matrixNnz (U j)) ∧
      (∀ (J : ℕ) (ω : Fin J → Fin N → ℝ × ℝ),
        (ks.sampleBatchLowMemWithCost J ω).1 = ks.sampleBatchLowMem J ω ∧
        (ks.sampleBatchLowMemWithCost J ω).2 ≤
          28 * (N * R ^ 3 + J * ∑ k : Fin N, R ^ 2 * (Nat.clog 2 (max (I k) R) + 1))) ∧
      sparseKrpScratchScalars R ≤ 5 * R ^ 3 := by
  let ks := constructSparseKRPSampler U hI hR
  have hU : ks.U = U := constructSparseKRPSampler_U U hI hR
  have hdb : ks.depthBound := constructSparseKRPSampler_depthBound U hI hR
  refine ⟨ks, hU, fun hA ↦ ?_, fun e hSub J ↦ ?_, fun j r c u_hat ↦ ?_,
    ⟨rfl, (constructSparseKRPSamplerWithCost_snd_le U hI hR).2⟩,
    ⟨constructSparseKRPSampler_storageScalars U hI hR, sparseKrpStorageScalars_le U⟩,
    fun J ω ↦ ⟨ks.sampleBatchLowMemWithCost_fst J ω,
      ks.sampleBatchLowMemWithCost_snd_le hdb J ω⟩, sparseKrpScratchScalars_le R⟩
  · have hA' : krpFin ks.U ≠ 0 := by rwa [hU]
    have hone := ks.map_sampleOne_eq_rowLeveragePMF hA'
    have hbatch := ks.map_sampleBatchLowMem_eq_productMeasure hA'
    have hpmf : rowLeveragePMF hA' = rowLeveragePMF hA := by ext i; simp [hU]
    rw [hpmf] at hone
    refine ⟨hone, fun J ↦ ⟨ks.sampleBatchLowMem_eq_sampleBatch J, ?_⟩⟩
    simpa only [hpmf] using hbatch J
  · have hSub' : krpFin (subfamilyFactors ks.U e) ≠ 0 := by rwa [hU]
    have hsub_batch := ks.map_sampleSubfamilyBatch_eq_productMeasure e hSub' J
    have hpmf : rowLeveragePMF hSub' = rowLeveragePMF hSub := by ext i; simp [hU]
    simpa only [hpmf] using hsub_batch
  · refine ⟨by rw [ks.updateEntry_U, hU], rfl, fun hno ↦ ?_, fun hovf ↦ ?_⟩
    · have hno' : ks.U j r c ≠ 0 ∨ u_hat = 0 := by rwa [hU]
      obtain ⟨_, _, hdp, _, hsg⟩ := ks.updateEntry_of_no_overflow j r c u_hat hno'
      exact ⟨hdp, hsg, ks.updateEntryWithCost_snd_of_no_overflow hdb j r c u_hat hno'⟩
    · have hovf' : ¬ (ks.Z j).tree.LeafCapacityPreserved (ks.U j) r c u_hat := by rwa [hU]
      simpa [hU] using ks.updateEntryWithCost_snd_of_overflow j r c u_hat hovf'

/-! ### 3. Concrete Non-Degenerate Sparse KRP Witness (`N = 2, R = 2, I = ![8, 4]`) -/

/-- Sparse `4 × 2` mode-1 factor matrix with zero row `1` and `4 ≤ R ^ 2` nonzeros (exercising
the single-leaf zero-stored-Gram regime alongside multi-leaf `sparseWitnessU`). -/
def sparseKrpWitnessU1 : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1 | 0, 1 => 0
    | 1, _ => 0
    | 2, 0 => 0 | 2, 1 => 2
    | _, 0 => 1 | _, _ => -1

/-- Dimension profile `I = ![8, 4]` for the concrete `N = 2, R = 2` sparse KRP witness. -/
def sparseKrpWitnessDims : Fin 2 → ℕ
  | 0 => 8
  | 1 => 4

/-- Concrete `N = 2, R = 2, I = ![8, 4]` sparse factor family pairing `sparseWitnessU` (`8 × 2`,
`10` nonzeros, `3` greedy leaves) with `sparseKrpWitnessU1` (`4 × 2`, `4` nonzeros, `1` leaf). -/
def sparseKrpWitnessFactors : ∀ j : Fin 2, Matrix (Fin (sparseKrpWitnessDims j)) (Fin 2) ℝ
  | 0 => sparseWitnessU
  | 1 => sparseKrpWitnessU1

/-- Concrete `SparseKRPSampler sparseKrpWitnessDims 2` built via `constructSparseKRPSampler`. -/
noncomputable def sparseKrpWitnessSampler : SparseKRPSampler sparseKrpWitnessDims 2 :=
  constructSparseKRPSampler sparseKrpWitnessFactors (fun j ↦ by fin_cases j <;> decide) (by decide)

private lemma sparseWitnessU_ne_zero : sparseWitnessU ≠ 0 := by
  intro h
  have hnnz := sparseWitness_metrics.1
  rw [h, matrixNnz_zero] at hnnz
  exact absurd hnnz (by decide)

private lemma sparseKrpWitness_krpFin_ne_zero : krpFin sparseKrpWitnessSampler.U ≠ 0 := by
  intro h
  refine sparseWitnessU_ne_zero ?_
  ext s r
  let hidx : ∀ j : Fin 2, Fin (sparseKrpWitnessDims j) := fun j ↦
    match j with | 0 => s | 1 => ⟨3, by decide⟩
  have h0 : krpFin sparseKrpWitnessSampler.U hidx r = 0 := by rw [h]; rfl
  rw [sparseKrpWitnessSampler, constructSparseKRPSampler_U, krpFin_apply, Fin.prod_univ_two] at h0
  change sparseWitnessU s r * sparseKrpWitnessU1 3 r = 0 at h0
  have h1 : sparseKrpWitnessU1 3 r ≠ 0 := by fin_cases r <;> norm_num [sparseKrpWitnessU1]
  exact (mul_eq_zero.mp h0).resolve_right h1

private theorem sparseKrpWitnessU1_rowNnz (s : Fin 4) :
    rowNnz sparseKrpWitnessU1 s =
      match s.1 with
      | 0 => 1 | 1 => 0 | 2 => 1 | _ => 2 := by
  rw [rowNnz_def, Finset.card_filter, Fin.sum_univ_two]
  fin_cases s <;> norm_num [sparseKrpWitnessU1]

/-- Joint non-vacuity verification on `N = 2, R = 2, I = ![8, 4]`: verifies `krpFin ≠ 0`, exact
nonzero counts (`10` and `4`, total `14`), mixed multi-leaf (`L_0 = 3`) and single-leaf (`L_1 = 1`,
`rootGram = none` zero stored Gram matrices) modes, exact persistent storage (`26 ≤ 4 * 14 = 56`)
and construction (`78 ≤ 112`) counts, factor Gram recovery in both regimes, in-place path-based
`updateEntry` (`depth = 2` on mode 0 and `u_hat = 5` on nonzero entry `(0, 0)` of mode 1),
`sampleBatchLowMem = sampleBatch`, and `map_sampleBatchLowMem_eq_productMeasure`. -/
theorem sparseKrpWitness_verification :
    ∃ hA : krpFin sparseKrpWitnessSampler.U ≠ 0,
      let r0 : Fin (sparseKrpWitnessDims 0) := ⟨0, sparseKrpWitnessSampler.hI 0⟩
      let r1 : Fin (sparseKrpWitnessDims 1) := ⟨0, sparseKrpWitnessSampler.hI 1⟩
      (∑ j : Fin 2, matrixNnz (sparseKrpWitnessFactors j)) = 14 ∧
      (sparseKrpWitnessSampler.Z 0).segments.length = 3 ∧
      (sparseKrpWitnessSampler.Z 1).segments.length = 1 ∧
      (sparseKrpWitnessSampler.Z 1).rootGram = none ∧
      (∑ j : Fin 2, (sparseKrpWitnessSampler.Z j).storageScalars) = 26 ∧
      sparseKrpStorageScalars sparseKrpWitnessFactors = 26 ∧
      sparseKrpStorageScalars sparseKrpWitnessFactors ≤
        4 * ∑ j : Fin 2, matrixNnz (sparseKrpWitnessFactors j) ∧
      sparseKrpConstructOps sparseKrpWitnessFactors = 78 ∧
      sparseKrpConstructOps sparseKrpWitnessFactors ≤
        4 * 2 * ∑ j : Fin 2, matrixNnz (sparseKrpWitnessFactors j) ∧
      (∀ j : Fin 2, sparseKrpWitnessSampler.factorGram j =
        krpFactorGram sparseKrpWitnessSampler.U j) ∧
      (sparseKrpWitnessSampler.updateEntry 0 r0 1 0).U 0 r0 1 = 0 ∧
      ((sparseKrpWitnessSampler.updateEntry 0 r0 1 0).Z 0).tree.depth = 2 ∧
      (sparseKrpWitnessSampler.updateEntry 1 r1 0 5).U 1 r1 0 = 5 ∧
      ((sparseKrpWitnessSampler.updateEntry 1 r1 0 5).Z 1).rootGram = none ∧
      sparseKrpWitnessSampler.sampleBatchLowMem 3 = sparseKrpWitnessSampler.sampleBatch 3 ∧
      (krpBatchMeasure 3 2).map (sparseKrpWitnessSampler.sampleBatchLowMem 3) =
        Measure.pi fun _ : Fin 3 ↦ (rowLeveragePMF hA).toMeasure := by
  refine ⟨sparseKrpWitness_krpFin_ne_zero, ?_⟩
  dsimp only
  obtain ⟨hnnz0, hsegs0, _, _, _, _, hstor0, _, hbuild0, _⟩ := sparseWitness_metrics
  have hnnz0' : matrixNnz (sparseKrpWitnessFactors 0) = 10 := hnnz0
  have hsegs0' : sparseGreedySegments (sparseKrpWitnessFactors 0) = [(0, 3), (3, 6), (6, 8)] :=
    hsegs0
  have hstor0' : sparseStorageScalars (sparseKrpWitnessFactors 0) = 22 := hstor0
  have hbuild0' : sparseBuildOps (sparseKrpWitnessFactors 0) = 58 := hbuild0
  have hnnz1 : matrixNnz sparseKrpWitnessU1 = 4 := by
    rw [matrixNnz_def, Fin.sum_univ_four]
    simp only [sparseKrpWitnessU1_rowNnz]
    decide
  have hlen1 : (sparseGreedySegments sparseKrpWitnessU1).length = 1 :=
    sparseGreedySegments_length_eq_one_of_le sparseKrpWitnessU1 (by decide) (by decide) (by omega)
  have hstor1 : sparseStorageScalars sparseKrpWitnessU1 = 4 := by
    rw [sparseStorageScalars_def, hnnz1, hlen1]; decide
  have hbuild1 : sparseBuildOps sparseKrpWitnessU1 = 20 := by
    rw [sparseBuildOps_def, hnnz1, hlen1]; decide
  have hnnz1' : matrixNnz (sparseKrpWitnessFactors 1) = 4 := hnnz1
  have hlen1' : (sparseGreedySegments (sparseKrpWitnessFactors 1)).length = 1 := hlen1
  have hstor1' : sparseStorageScalars (sparseKrpWitnessFactors 1) = 4 := hstor1
  have hbuild1' : sparseBuildOps (sparseKrpWitnessFactors 1) = 20 := hbuild1
  have hnone1 : (sparseKrpWitnessSampler.Z 1).rootGram = none := by
    rw [sparseKrpWitnessSampler, constructSparseKRPSampler_Z,
      buildSparseRowSampler_rootGram_none_iff, hlen1']
  have hsum_nnz : (∑ j : Fin 2, matrixNnz (sparseKrpWitnessFactors j)) = 14 := by
    rw [Fin.sum_univ_two, hnnz0', hnnz1']
  have hZ0 : (sparseKrpWitnessSampler.Z 0).segments.length = 3 := by
    rw [sparseKrpWitnessSampler, constructSparseKRPSampler_Z_segments, hsegs0']
    decide
  have hZ1 : (sparseKrpWitnessSampler.Z 1).segments.length = 1 := by
    rw [sparseKrpWitnessSampler, constructSparseKRPSampler_Z_segments]
    exact hlen1'
  have hstor_tot : sparseKrpStorageScalars sparseKrpWitnessFactors = 26 := by
    rw [sparseKrpStorageScalars_def, Fin.sum_univ_two, hstor0', hstor1']
  have hstor_srs_tot : (∑ j : Fin 2, (sparseKrpWitnessSampler.Z j).storageScalars) = 26 := by
    rw [sparseKrpWitnessSampler, constructSparseKRPSampler_storageScalars, hstor_tot]
  have hbuild_tot : sparseKrpConstructOps sparseKrpWitnessFactors = 78 := by
    rw [sparseKrpConstructOps_def, Fin.sum_univ_two, hbuild0', hbuild1']
  let r0 : Fin (sparseKrpWitnessDims 0) := ⟨0, sparseKrpWitnessSampler.hI 0⟩
  let r1 : Fin (sparseKrpWitnessDims 1) := ⟨0, sparseKrpWitnessSampler.hI 1⟩
  have hupd0_val : (sparseKrpWitnessSampler.updateEntry 0 r0 1 0).U 0 r0 1 = 0 := by
    rw [sparseKrpWitnessSampler.updateEntry_U, Function.update_self, matrixUpdateEntry_self]
  have hupd0_depth : ((sparseKrpWitnessSampler.updateEntry 0 r0 1 0).Z 0).tree.depth = 2 := by
    have hno : sparseKrpWitnessSampler.U 0 r0 1 ≠ 0 ∨ (0 : ℝ) = 0 := Or.inr rfl
    obtain ⟨_, _, hdp, _, _⟩ := sparseKrpWitnessSampler.updateEntry_of_no_overflow 0 r0 1 0 hno
    rw [hdp, sparseKrpWitnessSampler, constructSparseKRPSampler_Z_tree,
      buildSparseSegTree_depth_eq, hsegs0']
    decide
  have hupd1_val : (sparseKrpWitnessSampler.updateEntry 1 r1 0 5).U 1 r1 0 = 5 := by
    rw [sparseKrpWitnessSampler.updateEntry_U, Function.update_self, matrixUpdateEntry_self]
  have hupd1_none : ((sparseKrpWitnessSampler.updateEntry 1 r1 0 5).Z 1).rootGram = none := by
    have hno : sparseKrpWitnessSampler.U 1 r1 0 ≠ 0 ∨ (5 : ℝ) = 0 := Or.inl (by
      rw [sparseKrpWitnessSampler, constructSparseKRPSampler_U]
      change sparseKrpWitnessU1 ⟨0, by decide⟩ 0 ≠ 0
      norm_num [sparseKrpWitnessU1])
    obtain ⟨_, hrg, _, _, _⟩ := sparseKrpWitnessSampler.updateEntry_of_no_overflow 1 r1 0 5 hno
    rw [hrg, hnone1, Option.map_none]
  exact ⟨hsum_nnz, hZ0, hZ1, hnone1, hstor_srs_tot, hstor_tot,
    sparseKrpStorageScalars_le sparseKrpWitnessFactors,
    hbuild_tot, sparseKrpConstructOps_le sparseKrpWitnessFactors,
    sparseKrpWitnessSampler.factorGram_eq_krpFactorGram, hupd0_val, hupd0_depth,
    hupd1_val, hupd1_none,
    sparseKrpWitnessSampler.sampleBatchLowMem_eq_sampleBatch 3,
    sparseKrpWitnessSampler.map_sampleBatchLowMem_eq_productMeasure
      sparseKrpWitness_krpFin_ne_zero 3⟩

end Papers.arxiv_2301_12584
