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

public import Papers.arxiv_2301_12584.KRPSamplerComplexity
public import Papers.arxiv_2301_12584.TensorCP

/-!
# STS-CP: Randomized Alternating Least Squares CP Tensor Decomposition

This module formalizes Section 3.3, Table 1, Appendix A.1,
and Appendix A.9 Corollary 3.3 of Bharadwaj, Malik,
Murray, Grigori, Buluc, and Demmel (`arXiv:2301.12584`) under standard Lean axioms:

1. **End-to-end STS-CP mode-`j` randomized ALS guarantee (`stsCpSampleCount`,
   `stsCp_mode_solve_guarantee`)**: wiring `KRPSampler.sampleLeaveOneOutBatch` directly to
   `sketched_cpAls_mode_guarantee` and `cpTensor_alsRenormalizeMatrix`, proving that with
   `J = ⌈36 R max(log(R / δ), 1 / (ε δ))⌉ = Õ(R / (ε δ))` samples drawn via `KRPSampler`, with
   probability at least `1 - δ` under the uniform `[0, 1)` randomness `krpBatchMeasure J (N - 1)`,
   every sketched mode-`j` least-squares solution (and its column-renormalized CP update from
   Algorithm 6 lines 7–8) achieves a tensor Frobenius residual within `(1 + ε)` of the exact
   mode-`j` ALS optimum.
2. **Exact, asymptotic, and instrumented STS-CP complexity (`stsCpModeSolveOps`,
   `stsCpRoundOps`, `stsCpTotalOps`, `stsCpModeSolveExecWithCost`, `stsCpRoundExecWithCost`,
   `stsCpTotalExecWithCost`, `stsCpTotalOps_le`, `stsCpTotalOps_isBigO`,
   `stsCpTotalOps_isBigO_oneAdd`, `stsCpUniformRoundOps_isBigO`,
   `stsCpUniformRoundOps_isBigO_oneAdd`)**: accounting for one-time `KRPSampler` construction,
   leave-one-out leverage sampling (`sampleBatchLowMemWithCost`), observation-matrix subsampling,
   `J × R` against `J × I_j` sketched least-squares solves, column renormalization, and
   factor-matrix `KRPSampler` updates (`updateMatrixWithCost`) across `numIter` ALS rounds to
   establish Corollary 3.3 `Õ((numIter / (ε δ)) ∑_j (N R^3 log max(I_j, R) + I_j R^2))` (where
   `Õ` hides `O(log(R / δ))` defined in Section 2), unguarded `1 + log max(I_j, R)` variants over
   `0 < I_j, 0 < R`, and the uniform-dimension `I_j = I` bound of Table 1.
3. **Appendix A.9 mode-solve complexity formalization note
   (`erratum_stscp_observation_domination_counterexample`,
   `erratum_stscp_solve_not_isBigO_fixed_dim`, `stscp_mode_solve_sharp_terms`)**: falsifies the
   intermediate claims in `neurips_2023.tex` lines 1787–1791 (`J R^2 = Õ(I_j R^2 / (ε δ))` and
   `J R^2` dominating `J I_j`) and gives the sharp absorption repairing Corollary 3.3.
4. **Concrete 3-mode STS-CP witness (`stsCp_three_mode_witness`)**: non-degenerate `2 × 2 × 2`
   rank-2 tensor instantiation verifying end-to-end `KRPSampler` leave-one-out sampling accuracy
   and complexity bounds.

## Main declarations

- `Papers.arxiv_2301_12584.stsCpSampleCount`, `stsCpSampleCount_ge`, `stsCpSampleCount_le`.
- `Papers.arxiv_2301_12584.stsCp_mode_solve_guarantee`.
- `Papers.arxiv_2301_12584.stsCpModeSolveOps`, `stsCpRoundOps`, `stsCpTotalOps`,
  `stsCpModeSolveExecWithCost`, `stsCpRoundExecWithCost`, `stsCpTotalExecWithCost`,
  `stsCpTotalOps_le`, `stsCpTotalOps_isBigO`, `stsCpTotalOps_isBigO_oneAdd`,
  `stsCpUniformRoundOps_isBigO`, `stsCpUniformRoundOps_isBigO_oneAdd`, `sts_cp_als_corollary`.
- `Papers.arxiv_2301_12584.erratum_stscp_observation_domination_counterexample`,
  `erratum_stscp_solve_not_isBigO_fixed_dim`, `stscp_mode_solve_sharp_terms`.
- `Papers.arxiv_2301_12584.stsCp_three_mode_witness`.

## Source correspondence

- `neurips_2023.tex`, Section 1 Table 1, Section 2 (`Õ` convention, lines 253–256), Section 3.3
  Corollary 3.3, and Appendix A.9 (lines 1769–1809).

## Formalization Notes

- Appendix A.9 (lines 1787–1791 of `neurips_2023.tex`): states that the downsampled mode-`j`
  least-squares solve costs `O(J R^2) = Õ(I_j R^2 / (ε δ))` and dominates the observation
  subsampling cost `O(J I_j)`. Both intermediate statements fail under standing hypotheses:
  for `R = 2, I_j = 10, ε = δ = 1/2, J = 288`, `J R^2 = 1152 < 2880 = J I_j`
  (`erratum_stscp_observation_domination_counterexample`), while for fixed `I_j = 2` as `R → ∞`,
  `J R^2 = Ω(R^3 / (ε δ))` is not `O(I_j R^2 (1 + log(R / δ)) / (ε δ))`
  (`erratum_stscp_solve_not_isBigO_fixed_dim`). Multi-RHS solving genuinely costs
  `2 J R^2 + 2 J R I_j + I_j R^2`, where `J I_j ≤ J R I_j = Õ(I_j R^2 / (ε δ))` and
  `2 J R^2 = Õ(R^3 / (ε δ)) ≤ Õ(N R^3 log max(I_j, R) / (ε δ))` (`stscp_mode_solve_sharp_terms`),
  so Corollary 3.3 holds verbatim.
-/

public section

open MeasureTheory
open scoped Filter Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2301_12584

local instance instIsProbabilityMeasureKrpBatch (J M : ℕ) :
    IsProbabilityMeasure (krpBatchMeasure J M) :=
  isProbabilityMeasure_krpBatchMeasure J M

/-! ### 1. Sample count schedule `J = Õ(R / (ε δ))` and end-to-end mode-`j` STS-CP guarantee -/

/-- Sample count `J = ⌈36 R max(log(R / δ), 1 / (ε δ))⌉` realizing the `Õ(R / (ε δ))` leverage-score
sample budget per ALS mode solve in Theorem 2.1 and Corollary 3.3. -/
noncomputable def stsCpSampleCount (R : ℕ) (ε δ : ℝ) : ℕ :=
  Nat.ceil (36 * (R : ℝ) * max (Real.log ((R : ℝ) / δ)) (1 / (ε * δ)))

/-- Definitional expansion of `stsCpSampleCount`. -/
theorem stsCpSampleCount_def (R : ℕ) (ε δ : ℝ) :
    stsCpSampleCount R ε δ =
      Nat.ceil (36 * (R : ℝ) * max (Real.log ((R : ℝ) / δ)) (1 / (ε * δ))) := by rfl

/-- `stsCpSampleCount R ε δ` satisfies the sample-count lower bound of Theorem 2.1. -/
theorem stsCpSampleCount_ge (R : ℕ) (ε δ : ℝ) :
    36 * (R : ℝ) * max (Real.log ((R : ℝ) / δ)) (1 / (ε * δ)) ≤
      (stsCpSampleCount R ε δ : ℝ) :=
  Nat.le_ceil _

/-- Upper bound `stsCpSampleCount R ε δ ≤ 37 * (R / (ε * δ)) * (1 + max 0 (log(R / δ)))` for
`0 < R` and `ε, δ ∈ (0, 1)`, isolating the `O(log(R / δ))` factor hidden by `Õ` (Section 2). -/
theorem stsCpSampleCount_le {R : ℕ} (hR : 0 < R)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (stsCpSampleCount R ε δ : ℝ) ≤
      37 * ((R : ℝ) / (ε * δ)) * (1 + max 0 (Real.log ((R : ℝ) / δ))) := by
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hεδ_pos : 0 < ε * δ := mul_pos hε0 hδ0
  have hεδ_lt1 : ε * δ < 1 := by nlinarith
  have hinv_gt1 : 1 < 1 / (ε * δ) := (one_lt_div hεδ_pos).mpr hεδ_lt1
  set L := max 0 (Real.log ((R : ℝ) / δ))
  have hL_nn : 0 ≤ L := le_max_left 0 _
  have hmax_le : max (Real.log ((R : ℝ) / δ)) (1 / (ε * δ)) ≤ (1 / (ε * δ)) * (1 + L) := by
    refine max_le ?_ ?_
    · have hlog_le : Real.log ((R : ℝ) / δ) ≤ L := le_max_right 0 _
      nlinarith
    · nlinarith
  have harg_pos : 0 < 36 * (R : ℝ) * max (Real.log ((R : ℝ) / δ)) (1 / (ε * δ)) := by
    have hm_pos : 0 < max (Real.log ((R : ℝ) / δ)) (1 / (ε * δ)) :=
      lt_of_lt_of_le (by positivity) (le_max_right _ _)
    positivity
  have hceil : (stsCpSampleCount R ε δ : ℝ) ≤
      36 * (R : ℝ) * max (Real.log ((R : ℝ) / δ)) (1 / (ε * δ)) + 1 := by
    rw [stsCpSampleCount_def]
    exact (Nat.ceil_lt_add_one harg_pos.le).le
  have h36_le : 36 * (R : ℝ) * max (Real.log ((R : ℝ) / δ)) (1 / (ε * δ)) ≤
      36 * (R : ℝ) * ((1 / (ε * δ)) * (1 + L)) :=
    mul_le_mul_of_nonneg_left hmax_le (by positivity)
  have hone_le : (1 : ℝ) ≤ ((R : ℝ) / (ε * δ)) * (1 + L) := by
    have hRdiv : 1 ≤ (R : ℝ) / (ε * δ) := by
      rw [div_eq_mul_one_div]; nlinarith
    nlinarith
  calc (stsCpSampleCount R ε δ : ℝ)
      ≤ 36 * (R : ℝ) * ((1 / (ε * δ)) * (1 + L)) + 1 := by linarith
    _ ≤ 36 * ((R : ℝ) / (ε * δ)) * (1 + L) + ((R : ℝ) / (ε * δ)) * (1 + L) := by
        have h36 : 36 * (R : ℝ) * ((1 / (ε * δ)) * (1 + L)) =
            36 * ((R : ℝ) / (ε * δ)) * (1 + L) := by ring
        linarith
    _ = 37 * ((R : ℝ) / (ε * δ)) * (1 + L) := by ring

/-- **End-to-end STS-CP mode-`j` randomized ALS solve guarantee**: when `J` row indices of `U_{≠ j}`
are drawn via `ks.sampleLeaveOneOutBatch j J` on `ks : KRPSampler I R` (with
`krpLeaveOneOut ks.U j ≠ 0` and `J ≥ 36 R max(log(R / δ), 1 / (ε δ))`), with probability at least
`1 - δ` under `krpBatchMeasure J (N - 1)`, every sketched ALS mode-`j` minimizer `X_hat` (and its
column-renormalized CP factor update) achieves a tensor Frobenius residual within `(1 + ε)` of the
exact mode-`j` ALS optimum `cpAlsExactUpdate ks.U T j` (and hence within `(1 + ε)` of every
candidate factor `X`). -/
theorem stsCp_mode_solve_guarantee {N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) {j : Fin N} (hU : krpLeaveOneOut ks.U j ≠ 0) (T : TensorFin I)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) {J : ℕ}
    (hJ : 36 * (R : ℝ) * max (Real.log ((R : ℝ) / δ)) (1 / (ε * δ)) ≤ J) :
    let q : Fin (∏ k ∈ Finset.univ.erase j, I k) → ℝ := fun u ↦ (rowLeveragePMF hU u).toReal
    1 - δ ≤ (krpBatchMeasure J (N - 1)).real
      {ω : Fin J → Fin (N - 1) → ℝ × ℝ |
        let x := ks.sampleLeaveOneOutBatch j J ω
        ∀ X_hat : Matrix (Fin (I j)) (Fin R) ℝ,
          (leverageSamplingMatrix q x * krpLeaveOneOut ks.U j).IsMatrixLeastSquaresSol
            (leverageSamplingMatrix q x * (matricize T j)ᵀ) X_hatᵀ →
          tensorFrobeniusNorm
              (cpTensor (alsColNorms X_hat)
                (Function.update ks.U j (alsRenormalizeMatrix X_hat)) - T) ≤
            (1 + ε) *
              tensorFrobeniusNorm
                (cpTensor 1 (Function.update ks.U j (cpAlsExactUpdate ks.U T j)) - T) ∧
          ∀ X : Matrix (Fin (I j)) (Fin R) ℝ,
            tensorFrobeniusNorm (cpTensor 1 (Function.update ks.U j X_hat) - T) ≤
              (1 + ε) * tensorFrobeniusNorm (cpTensor 1 (Function.update ks.U j X) - T)} := by
  intro q
  let E : Set (Fin J → Fin (∏ k ∈ Finset.univ.erase j, I k)) :=
    {x | ∀ X_hat : Matrix (Fin (I j)) (Fin R) ℝ,
      (leverageSamplingMatrix q x * krpLeaveOneOut ks.U j).IsMatrixLeastSquaresSol
        (leverageSamplingMatrix q x * (matricize T j)ᵀ) X_hatᵀ →
      ∀ X : Matrix (Fin (I j)) (Fin R) ℝ,
        tensorFrobeniusNorm (cpTensor 1 (Function.update ks.U j X_hat) - T) ≤
          (1 + ε) * tensorFrobeniusNorm (cpTensor 1 (Function.update ks.U j X) - T)}
  have hE_meas : MeasurableSet E := E.toFinite.measurableSet
  have hprob := sketched_cpAls_mode_guarantee hU T hε0 hε1 hδ0 hδ1 hJ
  change 1 - δ ≤ (Measure.pi fun _ : Fin J ↦ (rowLeveragePMF hU).toMeasure).real E at hprob
  rw [← ks.map_sampleLeaveOneOutBatch_eq_productMeasure j hU J,
    Measure.real_def, Measure.map_apply (ks.measurable_sampleLeaveOneOutBatch j J) hE_meas,
    ← Measure.real_def] at hprob
  refine le_trans hprob (measureReal_mono ?_)
  intro ω hω X_hat hX_hat
  have hall := hω X_hat hX_hat
  refine ⟨?_, hall⟩
  rw [cpTensor_alsRenormalizeMatrix ks.U j X_hat]
  exact hall (cpAlsExactUpdate ks.U T j)

/-! ### 2. STS-CP per-mode, per-round, and multi-iteration arithmetic complexity -/

/-- Exact arithmetic operation count for a single mode-`j` solve within an STS-CP round with sample
count `J` (Appendix A.9 proof of Corollary 3.3):
1. Leave-one-out leverage sampling via `KRPSampler`: `krpSampleBatchOps I_{≠ j} R J`;
2. Subsampling `S * U_{≠ j}` (`J * R` row scalings) and `S * mat(T, j)ᵀ` (`J * I j` entries);
3. Solving the `J × R` against `J × I_j` sketched least-squares problem (`2 J R^2 + 2 J R I_j +
   I_j R^2` operations);
4. Column renormalization (`3 * I_j * R`) and updating `Z_j, G_j` (`krpMatrixUpdateOps (I j) R`). -/
def stsCpModeSolveOps {N : ℕ} (I : Fin N → ℕ) (R J : ℕ) (j : Fin N) : ℕ :=
  krpSampleBatchOps (fun m ↦ I (otherModesEmbedding j m)) R J +
    (J * R + J * I j) +
    (2 * J * R ^ 2 + 2 * J * R * I j + I j * R ^ 2) +
    3 * I j * R +
    krpMatrixUpdateOps (I j) R

/-- Definitional expansion of `stsCpModeSolveOps`. -/
theorem stsCpModeSolveOps_def {N : ℕ} (I : Fin N → ℕ) (R J : ℕ) (j : Fin N) :
    stsCpModeSolveOps I R J (j : Fin N) =
      krpSampleBatchOps (fun m ↦ I (otherModesEmbedding j m)) R J +
        (J * R + J * I j) +
        (2 * J * R ^ 2 + 2 * J * R * I j + I j * R ^ 2) +
        3 * I j * R +
        krpMatrixUpdateOps (I j) R := by rfl

/-- Arithmetic operation count for one full STS-CP round updating all `N` factor matrices. -/
def stsCpRoundOps {N : ℕ} (I : Fin N → ℕ) (R J : ℕ) : ℕ :=
  ∑ j : Fin N, stsCpModeSolveOps I R J j

/-- Definitional expansion of `stsCpRoundOps`. -/
theorem stsCpRoundOps_def {N : ℕ} (I : Fin N → ℕ) (R J : ℕ) :
    stsCpRoundOps I R J = ∑ j : Fin N, stsCpModeSolveOps I R J j := by rfl

/-- Total arithmetic operation count of STS-CP across one-time `KRPSampler` initialization plus
`numIter` full ALS rounds with sample count `J`. -/
def stsCpTotalOps {N : ℕ} (I : Fin N → ℕ) (R J numIter : ℕ) : ℕ :=
  krpConstructOps I R + numIter * stsCpRoundOps I R J

/-- Definitional expansion of `stsCpTotalOps`. -/
theorem stsCpTotalOps_def {N : ℕ} (I : Fin N → ℕ) (R J numIter : ℕ) :
    stsCpTotalOps I R J numIter = krpConstructOps I R + numIter * stsCpRoundOps I R J := by rfl

private lemma nat_clog_two_add_one_le_log {M : ℕ} (hM : 2 ≤ M) :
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
  have hclog : (Nat.clog 2 M : ℝ) ≤ (2 / Real.log 2) * Real.log (M : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]; linarith
  have hone : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log (M : ℝ) := by
    rw [one_div_mul_eq_div, one_le_div hlog2_pos]; exact hlog2_le
  calc (Nat.clog 2 M : ℝ) + 1
      ≤ (2 / Real.log 2) * Real.log (M : ℝ) + (1 / Real.log 2) * Real.log (M : ℝ) :=
        add_le_add hclog hone
    _ = (3 / Real.log 2) * Real.log (M : ℝ) := by ring

private lemma nat_clog_two_add_one_le_oneAdd {M : ℕ} (hM : 1 ≤ M) :
    (Nat.clog 2 M : ℝ) + 1 ≤ (3 / Real.log 2) * (1 + Real.log (M : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  rcases eq_or_lt_of_le hM with rfl | hM2
  · simp only [Nat.clog_one_right, Nat.cast_zero, zero_add, Nat.cast_one, Real.log_one, add_zero,
      mul_one]
    rw [le_div_iff₀ hlog2_pos]; linarith
  · calc (Nat.clog 2 M : ℝ) + 1
        ≤ (3 / Real.log 2) * Real.log (M : ℝ) := nat_clog_two_add_one_le_log hM2
      _ ≤ (3 / Real.log 2) * (1 + Real.log (M : ℝ)) := by
          gcongr; linarith

private lemma stsCp_sum_mode_nat_le {N R J : ℕ} (I : Fin N → ℕ)
    (f : Fin N → ℕ)
    (hf : ∀ j : Fin N, f j ≤
      22 * (N * R ^ 3 + J * ∑ k : Fin N, R ^ 2 * (Nat.clog 2 (max (I k) R) + 1)) +
        3 * J * R ^ 2 + 3 * (J * (R * I j)) + 9 * (I j * R ^ 2)) :
    (∑ j : Fin N, f j) ≤
      25 * (N ^ 2 * R ^ 3 +
        J * (∑ j : Fin N, (N * R ^ 2 * (Nat.clog 2 (max (I j) R) + 1) + R * I j)) +
        ∑ j : Fin N, I j * R ^ 2) := by
  set S_c := ∑ k : Fin N, R ^ 2 * (Nat.clog 2 (max (I k) R) + 1)
  have hsum_le : (∑ j : Fin N, f j) ≤
      ∑ j : Fin N, (22 * (N * R ^ 3 + J * S_c) + 3 * J * R ^ 2 +
        3 * (J * (R * I j)) + 9 * (I j * R ^ 2)) :=
    Finset.sum_le_sum fun j _ ↦ hf j
  have hNS_c : N * S_c = ∑ j : Fin N, N * R ^ 2 * (Nat.clog 2 (max (I j) R) + 1) := by
    dsimp [S_c]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hNJR2 : N * (3 * J * R ^ 2) ≤ 3 * (J * (N * S_c)) := by
    have hNR2_le : N * R ^ 2 ≤ N * S_c := by
      rcases eq_or_ne N 0 with rfl | hN0
      · simp
      · have h0 : Fin N := ⟨0, Nat.pos_of_ne_zero hN0⟩
        have hterm : R ^ 2 ≤ S_c := by
          have hmem : h0 ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ h0
          calc R ^ 2 ≤ R ^ 2 * (Nat.clog 2 (max (I h0) R) + 1) :=
                Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
            _ ≤ S_c := Finset.single_le_sum
                (f := fun k : Fin N ↦ R ^ 2 * (Nat.clog 2 (max (I k) R) + 1))
                (fun _ _ ↦ Nat.zero_le _) hmem
        exact Nat.mul_le_mul_left N hterm
    nlinarith
  have hsimp :
      (∑ j : Fin N, (22 * (N * R ^ 3 + J * S_c) + 3 * J * R ^ 2 +
        3 * (J * (R * I j)) + 9 * (I j * R ^ 2))) =
      22 * (N ^ 2 * R ^ 3) + 22 * (J * (N * S_c)) + N * (3 * J * R ^ 2) +
        3 * (J * ∑ j : Fin N, R * I j) + 9 * ∑ j : Fin N, I j * R ^ 2 := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      ← Finset.mul_sum]
    ring
  have hcomb : 25 * (N ^ 2 * R ^ 3 +
      J * (∑ j : Fin N, (N * R ^ 2 * (Nat.clog 2 (max (I j) R) + 1) + R * I j)) +
      ∑ j : Fin N, I j * R ^ 2) =
      25 * (N ^ 2 * R ^ 3) + 25 * (J * (N * S_c)) + 25 * (J * ∑ j : Fin N, R * I j) +
        25 * ∑ j : Fin N, I j * R ^ 2 := by
    have h1 : J * (N * S_c) + J * (∑ j : Fin N, R * I j) =
        J * ∑ j : Fin N, (N * R ^ 2 * (Nat.clog 2 (max (I j) R) + 1) + R * I j) := by
      rw [hNS_c, ← mul_add, ← Finset.sum_add_distrib]
    rw [← h1]; ring
  omega

/-- Non-asymptotic round operation bound for arbitrary sample count `J`:
`stsCpRoundOps I R J ≤ 25 * (N^2 * R^3 +
  J * ∑ j, (N * R^2 * (Nat.clog 2 (max (I j) R) + 1) + R * I j) + ∑ j, I j * R^2)`. -/
theorem stsCpRoundOps_le_nat {N : ℕ} {I : Fin N → ℕ} {R : ℕ}
    (hR : 0 < R) (hI : ∀ j : Fin N, 0 < I j) (J : ℕ) :
    stsCpRoundOps I R J ≤
      25 * (N ^ 2 * R ^ 3 +
        J * (∑ j : Fin N, (N * R ^ 2 * (Nat.clog 2 (max (I j) R) + 1) + R * I j)) +
        ∑ j : Fin N, I j * R ^ 2) := by
  have hR1 : 1 ≤ R := hR
  rw [stsCpRoundOps_def]
  refine stsCp_sum_mode_nat_le I _ fun j ↦ ?_
  have h1 := le_trans (krpSampleBatchOps_leaveOneOut_le I j R J) (krpSampleBatchOps_le hR hI J)
  have hupd := krpMatrixUpdateOps_le (I j) R
  have hJR : J * R ≤ J * R ^ 2 := Nat.mul_le_mul_left J (by nlinarith)
  have hJI : J * I j ≤ J * (R * I j) :=
    Nat.mul_le_mul_left J (Nat.le_mul_of_pos_left (I j) hR)
  have h3IR : 3 * I j * R ≤ 3 * (I j * R ^ 2) := by nlinarith
  have h2JRI : 2 * J * R * I j = 2 * (J * (R * I j)) := by ring
  rw [stsCpModeSolveOps_def]; linarith

/-- Instrumented mode-`j` execution in Algorithm 6 (`STS-CP`): pairs updating `ks` via
`ks.updateMatrixWithCost j X_hat` with the executed operation count covering leave-one-out
`sampleBatchLowMemWithCost`, observation subsampling (`J * R + J * I j`), multi-RHS sketched
least squares (`2 J R^2 + 2 J R I_j + I_j R^2`), column renormalization (`3 I_j R`), and the
`KRPSampler` update (`updateMatrixWithCost`). -/
noncomputable def stsCpModeSolveExecWithCost {N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) (J : ℕ) (j : Fin N)
    (ω : Fin J → Fin (N - 1) → ℝ × ℝ) (X_hat : Matrix (Fin (I j)) (Fin R) ℝ) :
    KRPSampler I R × ℕ :=
  let sRes := (ks.restrictSubfamily (otherModesEmbedding j)).sampleBatchLowMemWithCost J ω
  let uRes := ks.updateMatrixWithCost j X_hat
  let denseOps :=
    (J * R + J * I j) + (2 * J * R ^ 2 + 2 * J * R * I j + I j * R ^ 2) + 3 * I j * R
  (uRes.1, sRes.2 + denseOps + uRes.2)

private lemma stsCpModeSolveExecWithCost_snd_le {N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) (hdb : ks.depthBound) (J : ℕ) (j : Fin N)
    (ω : Fin J → Fin (N - 1) → ℝ × ℝ) (X_hat : Matrix (Fin (I j)) (Fin R) ℝ) :
    (stsCpModeSolveExecWithCost ks J j ω X_hat).2 ≤
      22 * (N * R ^ 3 + J * ∑ k : Fin N, R ^ 2 * (Nat.clog 2 (max (I k) R) + 1)) +
        3 * J * R ^ 2 + 3 * (J * (R * I j)) + 9 * (I j * R ^ 2) := by
  dsimp only [stsCpModeSolveExecWithCost]
  have hs := (ks.restrictSubfamily (otherModesEmbedding j)).sampleBatchLowMemWithCost_snd_le
    (ks.restrictSubfamily_depthBound hdb (otherModesEmbedding j)) J ω
  have hsub_le : 22 * ((N - 1) * R ^ 3 + J * ∑ m : Fin (N - 1),
      R ^ 2 * (Nat.clog 2 (max (I (otherModesEmbedding j m)) R) + 1)) ≤
      22 * (N * R ^ 3 + J * ∑ k : Fin N, R ^ 2 * (Nat.clog 2 (max (I k) R) + 1)) := by
    have hsum : (∑ m : Fin (N - 1),
        R ^ 2 * (Nat.clog 2 (max (I (otherModesEmbedding j m)) R) + 1)) ≤
        ∑ k : Fin N, R ^ 2 * (Nat.clog 2 (max (I k) R) + 1) := by
      let g : Fin N → ℕ := fun k ↦ R ^ 2 * (Nat.clog 2 (max (I k) R) + 1)
      change (∑ m : Fin (N - 1), g (otherModesEmbedding j m)) ≤ ∑ k : Fin N, g k
      rw [← Finset.sum_map Finset.univ (otherModesEmbedding j) g]
      exact Finset.sum_le_sum_of_subset fun _ _ ↦ Finset.mem_univ _
    have hJ := Nat.mul_le_mul_left J hsum
    have hN : (N - 1) * R ^ 3 ≤ N * R ^ 3 := Nat.mul_le_mul_right _ (Nat.sub_le N 1)
    exact Nat.mul_le_mul_left 22 (Nat.add_le_add hN hJ)
  have hu := (ks.updateMatrixWithCost_snd_le j X_hat).2
  have h5IR : 5 * I j * R ^ 2 = 5 * (I j * R ^ 2) := by ring
  have hR1 : 1 ≤ R := ks.hR
  have hJR : J * R ≤ J * R ^ 2 := Nat.mul_le_mul_left J (by nlinarith)
  have hJI : J * I j ≤ J * (R * I j) :=
    Nat.mul_le_mul_left J (Nat.le_mul_of_pos_left (I j) ks.hR)
  have h3IR : 3 * I j * R ≤ 3 * (I j * R ^ 2) := by nlinarith
  have h2JRI : 2 * J * R * I j = 2 * (J * (R * I j)) := by ring
  linarith

/-- Auxiliary recursion executing modes `0 .. m - 1` sequentially in an STS-CP round. -/
noncomputable def stsCpRoundExecAux {N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) (J : ℕ)
    (ω : Fin N → Fin J → Fin (N - 1) → ℝ × ℝ)
    (X_hat : ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ) :
    ∀ m : ℕ, m ≤ N → KRPSampler I R × ℕ
  | 0, _ => (ks, 0)
  | m + 1, hm =>
    let prev := stsCpRoundExecAux ks J ω X_hat m (Nat.le_of_succ_le hm)
    let jFin : Fin N := ⟨m, hm⟩
    let step := stsCpModeSolveExecWithCost prev.1 J jFin (ω jFin) (X_hat jFin)
    (step.1, prev.2 + step.2)

/-- Instrumented full STS-CP round iterating over all `N` modes sequentially. -/
noncomputable def stsCpRoundExecWithCost {N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) (J : ℕ)
    (ω : Fin N → Fin J → Fin (N - 1) → ℝ × ℝ)
    (X_hat : ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ) :
    KRPSampler I R × ℕ :=
  stsCpRoundExecAux ks J ω X_hat N le_rfl

private theorem stsCpRoundExecAux_spec {N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) (hdb : ks.depthBound) (J : ℕ)
    (ω : Fin N → Fin J → Fin (N - 1) → ℝ × ℝ)
    (X_hat : ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ)
    (m : ℕ) (hm : m ≤ N) :
    (stsCpRoundExecAux ks J ω X_hat m hm).1.depthBound ∧
      (stsCpRoundExecAux ks J ω X_hat m hm).2 ≤
        ∑ j : Fin N, if j.1 < m then
          (22 * (N * R ^ 3 + J * ∑ k : Fin N, R ^ 2 * (Nat.clog 2 (max (I k) R) + 1)) +
            3 * J * R ^ 2 + 3 * (J * (R * I j)) + 9 * (I j * R ^ 2))
        else 0 := by
  induction m with
  | zero => simp [stsCpRoundExecAux, hdb]
  | succ m ih =>
    have hm_le : m ≤ N := Nat.le_of_succ_le hm
    obtain ⟨hdb_prev, hcost_prev⟩ := ih hm_le
    let prev := stsCpRoundExecAux ks J ω X_hat m hm_le
    let jFin : Fin N := ⟨m, hm⟩
    have hdb_next :
        (stsCpModeSolveExecWithCost prev.1 J jFin (ω jFin) (X_hat jFin)).1.depthBound := by
      dsimp only [stsCpModeSolveExecWithCost]
      rw [KRPSampler.updateMatrixWithCost_fst]
      exact prev.1.updateMatrix_depthBound hdb_prev jFin (X_hat jFin)
    have hstep := stsCpModeSolveExecWithCost_snd_le prev.1 hdb_prev J jFin (ω jFin) (X_hat jFin)
    let g : Fin N → ℕ := fun j ↦
      22 * (N * R ^ 3 + J * ∑ k : Fin N, R ^ 2 * (Nat.clog 2 (max (I k) R) + 1)) +
        3 * J * R ^ 2 + 3 * (J * (R * I j)) + 9 * (I j * R ^ 2)
    have hsplit : (∑ j : Fin N, if j.1 < m + 1 then g j else 0) =
        (∑ j : Fin N, if j.1 < m then g j else 0) + g jFin := by
      have heq : ∀ j : Fin N, (if j.1 < m + 1 then g j else 0) =
          (if j.1 < m then g j else 0) + (if j = jFin then g j else 0) := by
        intro j
        by_cases h1 : j.1 < m
        · have hne : j ≠ jFin := fun h ↦ by subst h; simp [jFin] at h1
          simp [h1, Nat.lt_succ_of_lt h1, hne]
        · by_cases h2 : j = jFin
          · subst h2; simp [jFin]
          · have h3 : ¬ (j.1 < m + 1) := fun hlt ↦ h2 (Fin.ext (by dsimp [jFin]; omega))
            simp [h1, h2, h3]
      simp only [heq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine ⟨hdb_next, ?_⟩
    dsimp only [stsCpRoundExecAux]
    rw [hsplit]
    exact Nat.add_le_add hcost_prev hstep

/-- A full instrumented STS-CP round preserves `depthBound` and satisfies the exact non-asymptotic
bound of `stsCpRoundOps_le_nat`. -/
theorem stsCpRoundExecWithCost_spec {N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) (hdb : ks.depthBound) (J : ℕ)
    (ω : Fin N → Fin J → Fin (N - 1) → ℝ × ℝ)
    (X_hat : ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ) :
    (stsCpRoundExecWithCost ks J ω X_hat).1.depthBound ∧
      (stsCpRoundExecWithCost ks J ω X_hat).2 ≤
        25 * (N ^ 2 * R ^ 3 +
          J * (∑ j : Fin N, (N * R ^ 2 * (Nat.clog 2 (max (I j) R) + 1) + R * I j)) +
          ∑ j : Fin N, I j * R ^ 2) := by
  obtain ⟨hdb', hcost⟩ := stsCpRoundExecAux_spec ks hdb J ω X_hat N le_rfl
  refine ⟨hdb', le_trans hcost ?_⟩
  have hsum : (∑ j : Fin N, if j.1 < N then
      (22 * (N * R ^ 3 + J * ∑ k : Fin N, R ^ 2 * (Nat.clog 2 (max (I k) R) + 1)) +
        3 * J * R ^ 2 + 3 * (J * (R * I j)) + 9 * (I j * R ^ 2)) else 0) =
      ∑ j : Fin N, (22 * (N * R ^ 3 + J * ∑ k : Fin N, R ^ 2 * (Nat.clog 2 (max (I k) R) + 1)) +
        3 * J * R ^ 2 + 3 * (J * (R * I j)) + 9 * (I j * R ^ 2)) :=
    Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
  rw [hsum]
  exact stsCp_sum_mode_nat_le I _ fun _ ↦ le_rfl

/-- Auxiliary recursion executing `k` full instrumented STS-CP rounds sequentially. -/
noncomputable def stsCpRoundsExecAux {N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) (J : ℕ) :
    (k : ℕ) →
    (Fin k → Fin N → Fin J → Fin (N - 1) → ℝ × ℝ) →
    (Fin k → ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ) →
    KRPSampler I R × ℕ
  | 0, _, _ => (ks, 0)
  | k + 1, ω, X_hat =>
    let prev := stsCpRoundsExecAux ks J k (fun i ↦ ω i.castSucc) (fun i ↦ X_hat i.castSucc)
    let r := stsCpRoundExecWithCost prev.1 J (ω (Fin.last k)) (X_hat (Fin.last k))
    (r.1, prev.2 + r.2)

private theorem stsCpRoundsExecAux_snd_le {N R : ℕ} {I : Fin N → ℕ}
    (ks : KRPSampler I R) (hdb : ks.depthBound) (J numIter : ℕ)
    (ω : Fin numIter → Fin N → Fin J → Fin (N - 1) → ℝ × ℝ)
    (X_hat : Fin numIter → ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ) :
    (stsCpRoundsExecAux ks J numIter ω X_hat).1.depthBound ∧
      (stsCpRoundsExecAux ks J numIter ω X_hat).2 ≤
        numIter * (25 * (N ^ 2 * R ^ 3 +
          J * (∑ j : Fin N, (N * R ^ 2 * (Nat.clog 2 (max (I j) R) + 1) + R * I j)) +
          ∑ j : Fin N, I j * R ^ 2)) := by
  induction numIter with
  | zero => simp [stsCpRoundsExecAux, hdb]
  | succ k ih =>
    obtain ⟨hdb_prev, hcost_prev⟩ := ih (fun i ↦ ω i.castSucc) (fun i ↦ X_hat i.castSucc)
    obtain ⟨hdb_r, hcost_r⟩ := stsCpRoundExecWithCost_spec
      (stsCpRoundsExecAux ks J k (fun i ↦ ω i.castSucc) (fun i ↦ X_hat i.castSucc)).1
      hdb_prev J (ω (Fin.last k)) (X_hat (Fin.last k))
    refine ⟨hdb_r, ?_⟩
    dsimp only [stsCpRoundsExecAux]
    rw [Nat.succ_mul]
    exact Nat.add_le_add hcost_prev hcost_r

/-- End-to-end instrumented execution of Algorithm 6 (`STS-CP`): constructs the initial
`KRPSampler` via `constructKRPSamplerWithCost` and runs `numIter` sequential STS-CP rounds via
`stsCpRoundExecWithCost`, returning the updated sampler paired with its executed operation count. -/
noncomputable def stsCpTotalExecWithCost {N R : ℕ} {I : Fin N → ℕ}
    (U : ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ) (hR : 0 < R) (hI : ∀ j : Fin N, 0 < I j)
    (J numIter : ℕ)
    (ω : Fin numIter → Fin N → Fin J → Fin (N - 1) → ℝ × ℝ)
    (X_hat : Fin numIter → ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ) :
    KRPSampler I R × ℕ :=
  let init := constructKRPSamplerWithCost U hR hI
  let rounds := stsCpRoundsExecAux init.1 J numIter ω X_hat
  (rounds.1, init.2 + rounds.2)

private lemma stsCp_abstract_total_le {N R numIter J : ℕ} {I : Fin N → ℕ}
    (hIter : 0 < numIter) (hR : 0 < R)
    (hI : ∀ j : Fin N, 0 < I j ∧ 2 ≤ max (I j) R)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hJ_le : (J : ℝ) ≤ 37 * ((R : ℝ) / (ε * δ)) * (1 + max 0 (Real.log ((R : ℝ) / δ))))
    {initCost totalRoundCost : ℝ}
    (hinit_le : initCost ≤ 5 * ∑ j : Fin N, (I j : ℝ) * (R : ℝ) ^ 2)
    (hround_le : totalRoundCost ≤ (numIter : ℝ) * (25 * ((N : ℝ) ^ 2 * (R : ℝ) ^ 3 +
      (J : ℝ) * (∑ j : Fin N, ((N : ℝ) * (R : ℝ) ^ 2 *
        ((Nat.clog 2 (max (I j) R) : ℝ) + 1) + (R : ℝ) * (I j : ℝ))) +
      ∑ j : Fin N, (I j : ℝ) * (R : ℝ) ^ 2))) :
    initCost + totalRoundCost ≤
      (3000 / Real.log 2) * (((numIter : ℝ) / (ε * δ)) *
        (1 + max 0 (Real.log ((R : ℝ) / δ))) *
        ∑ j : Fin N,
          ((N : ℝ) * (R : ℝ) ^ 3 * Real.log (max (I j : ℝ) (R : ℝ)) +
            (I j : ℝ) * (R : ℝ) ^ 2)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1_div_log2 : (1 : ℝ) ≤ 1 / Real.log 2 := (one_le_div hlog2_pos).mpr hlog2_le1
  have hεδ_pos : 0 < ε * δ := mul_pos hε0 hδ0
  have hεδ_lt1 : ε * δ < 1 := by nlinarith
  have hinv_gt1 : 1 < 1 / (ε * δ) := (one_lt_div hεδ_pos).mpr hεδ_lt1
  have hIter1 : (1 : ℝ) ≤ (numIter : ℝ) := by exact_mod_cast hIter
  set L := 1 + max 0 (Real.log ((R : ℝ) / δ))
  have hL1 : 1 ≤ L := by dsimp [L]; linarith [le_max_left (0 : ℝ) (Real.log ((R : ℝ) / δ))]
  set Φ := ∑ j : Fin N,
    ((N : ℝ) * (R : ℝ) ^ 3 * Real.log (max (I j : ℝ) (R : ℝ)) + (I j : ℝ) * (R : ℝ) ^ 2)
  have hlog_ge_log2 (j : Fin N) : Real.log 2 ≤ Real.log (max (I j : ℝ) (R : ℝ)) := by
    have hcast : ((max (I j) R : ℕ) : ℝ) = max (I j : ℝ) (R : ℝ) := by push_cast; rfl
    rw [← hcast]; exact Real.log_le_log (by norm_num) (by exact_mod_cast (hI j).2)
  have hΦ_nn : 0 ≤ Φ := Finset.sum_nonneg fun j _ ↦ by
    have := lt_of_lt_of_le hlog2_pos (hlog_ge_log2 j); positivity
  have hinit : initCost ≤ (5 / Real.log 2) * (((numIter : ℝ) / (ε * δ)) * L * Φ) := by
    have hsum_le_Φ : (∑ j : Fin N, (I j : ℝ) * (R : ℝ) ^ 2) ≤ Φ := by
      dsimp [Φ]; refine Finset.sum_le_sum fun j _ ↦ ?_
      have := lt_of_lt_of_le hlog2_pos (hlog_ge_log2 j)
      have : 0 ≤ (N : ℝ) * (R : ℝ) ^ 3 * Real.log (max (I j : ℝ) (R : ℝ)) := by positivity
      linarith
    have hmult1 : (1 : ℝ) ≤ (numIter : ℝ) / (ε * δ) := by
      rw [div_eq_mul_one_div]; nlinarith
    have hmult : (1 : ℝ) ≤ ((numIter : ℝ) / (ε * δ)) * L := by nlinarith
    have h5 : (5 : ℝ) ≤ 5 / Real.log 2 := by rw [div_eq_mul_one_div]; linarith
    calc initCost
        ≤ 5 * Φ := le_trans hinit_le (mul_le_mul_of_nonneg_left hsum_le_Φ (by norm_num))
      _ ≤ (5 / Real.log 2) * (1 * Φ) := by nlinarith
      _ ≤ (5 / Real.log 2) * ((((numIter : ℝ) / (ε * δ)) * L) * Φ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmult hΦ_nn) (by positivity)
  have hN2R3 : (N : ℝ) ^ 2 * (R : ℝ) ^ 3 ≤ (1 / Real.log 2) * Φ := by
    have h1 : (N : ℝ) ^ 2 * (R : ℝ) ^ 3 = ∑ _j : Fin N, (N : ℝ) * (R : ℝ) ^ 3 := by
      simp [sq, mul_assoc]
    rw [h1, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have hone : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log (max (I j : ℝ) (R : ℝ)) := by
      rw [one_div_mul_eq_div, one_le_div hlog2_pos]; exact hlog_ge_log2 j
    have hterm : (N : ℝ) * (R : ℝ) ^ 3 ≤
        (1 / Real.log 2) * ((N : ℝ) * (R : ℝ) ^ 3 * Real.log (max (I j : ℝ) (R : ℝ))) := by
      calc (N : ℝ) * (R : ℝ) ^ 3 = ((N : ℝ) * (R : ℝ) ^ 3) * 1 := (mul_one _).symm
        _ ≤ ((N : ℝ) * (R : ℝ) ^ 3) * ((1 / Real.log 2) * Real.log (max (I j : ℝ) (R : ℝ))) :=
            mul_le_mul_of_nonneg_left hone (by positivity)
        _ = (1 / Real.log 2) * ((N : ℝ) * (R : ℝ) ^ 3 * Real.log (max (I j : ℝ) (R : ℝ))) := by
            ring
    have hextra : 0 ≤ (1 / Real.log 2) * ((I j : ℝ) * (R : ℝ) ^ 2) := by positivity
    linarith
  have hJ_inner :
      (J : ℝ) * (∑ j : Fin N, ((N : ℝ) * (R : ℝ) ^ 2 *
        ((Nat.clog 2 (max (I j) R) : ℝ) + 1) + (R : ℝ) * (I j : ℝ))) ≤
      (111 / Real.log 2) * ((1 / (ε * δ)) * L * Φ) := by
    have hper (j : Fin N) :
        (R : ℝ) * ((N : ℝ) * (R : ℝ) ^ 2 * ((Nat.clog 2 (max (I j) R) : ℝ) + 1) +
          (R : ℝ) * (I j : ℝ)) ≤
        (3 / Real.log 2) *
          ((N : ℝ) * (R : ℝ) ^ 3 * Real.log (max (I j : ℝ) (R : ℝ)) +
            (I j : ℝ) * (R : ℝ) ^ 2) := by
      have hc := nat_clog_two_add_one_le_log (hI j).2
      have hcast : ((max (I j) R : ℕ) : ℝ) = max (I j : ℝ) (R : ℝ) := by push_cast; rfl
      rw [hcast] at hc
      have hA : (N : ℝ) * (R : ℝ) ^ 3 * ((Nat.clog 2 (max (I j) R) : ℝ) + 1) ≤
          (3 / Real.log 2) * ((N : ℝ) * (R : ℝ) ^ 3 * Real.log (max (I j : ℝ) (R : ℝ))) := by
        calc (N : ℝ) * (R : ℝ) ^ 3 * ((Nat.clog 2 (max (I j) R) : ℝ) + 1)
            ≤ (N : ℝ) * (R : ℝ) ^ 3 * ((3 / Real.log 2) * Real.log (max (I j : ℝ) (R : ℝ))) :=
              mul_le_mul_of_nonneg_left hc (by positivity)
          _ = (3 / Real.log 2) * ((N : ℝ) * (R : ℝ) ^ 3 * Real.log (max (I j : ℝ) (R : ℝ))) := by
              ring
      have h3ge1 : (1 : ℝ) ≤ 3 / Real.log 2 := by
        rw [show (3 : ℝ) / Real.log 2 = 3 * (1 / Real.log 2) by ring]; linarith
      have hB : (I j : ℝ) * (R : ℝ) ^ 2 ≤ (3 / Real.log 2) * ((I j : ℝ) * (R : ℝ) ^ 2) :=
        le_mul_of_one_le_left (by positivity) h3ge1
      have hexp : (R : ℝ) * ((N : ℝ) * (R : ℝ) ^ 2 * ((Nat.clog 2 (max (I j) R) : ℝ) + 1) +
          (R : ℝ) * (I j : ℝ)) =
          (N : ℝ) * (R : ℝ) ^ 3 * ((Nat.clog 2 (max (I j) R) : ℝ) + 1) +
            (I j : ℝ) * (R : ℝ) ^ 2 := by ring
      rw [hexp]; linarith
    have hR_sum : (R : ℝ) * (∑ j : Fin N, ((N : ℝ) * (R : ℝ) ^ 2 *
        ((Nat.clog 2 (max (I j) R) : ℝ) + 1) + (R : ℝ) * (I j : ℝ))) ≤
        (3 / Real.log 2) * Φ := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ hper j
    set S_in := ∑ j : Fin N, ((N : ℝ) * (R : ℝ) ^ 2 *
      ((Nat.clog 2 (max (I j) R) : ℝ) + 1) + (R : ℝ) * (I j : ℝ))
    have hS_nn : 0 ≤ S_in := Finset.sum_nonneg fun _ _ ↦ by positivity
    calc (J : ℝ) * S_in
        ≤ (37 * ((R : ℝ) / (ε * δ)) * L) * S_in := mul_le_mul_of_nonneg_right hJ_le hS_nn
      _ = (37 * (1 / (ε * δ)) * L) * ((R : ℝ) * S_in) := by ring
      _ ≤ (37 * (1 / (ε * δ)) * L) * ((3 / Real.log 2) * Φ) :=
          mul_le_mul_of_nonneg_left hR_sum (by positivity)
      _ = (111 / Real.log 2) * ((1 / (ε * δ)) * L * Φ) := by ring
  have hIR2_le : (∑ j : Fin N, (I j : ℝ) * (R : ℝ) ^ 2) ≤ (1 / Real.log 2) * Φ := by
    have hsum_le_Φ : (∑ j : Fin N, (I j : ℝ) * (R : ℝ) ^ 2) ≤ Φ := by
      dsimp [Φ]; refine Finset.sum_le_sum fun j _ ↦ ?_
      have := lt_of_lt_of_le hlog2_pos (hlog_ge_log2 j)
      have : 0 ≤ (N : ℝ) * (R : ℝ) ^ 3 * Real.log (max (I j : ℝ) (R : ℝ)) := by positivity
      linarith
    exact le_trans hsum_le_Φ (le_mul_of_one_le_left hΦ_nn h1_div_log2)
  have h1_le_mult : (1 : ℝ) ≤ (1 / (ε * δ)) * L := by nlinarith
  have hround_real : totalRoundCost ≤
      (2825 / Real.log 2) * (((numIter : ℝ) / (ε * δ)) * L * Φ) := by
    have hA : (N : ℝ) ^ 2 * (R : ℝ) ^ 3 ≤
        (1 / Real.log 2) * ((1 / (ε * δ)) * L * Φ) := by
      calc (N : ℝ) ^ 2 * (R : ℝ) ^ 3 ≤ (1 / Real.log 2) * (1 * Φ) := by simpa using hN2R3
        _ ≤ (1 / Real.log 2) * (((1 / (ε * δ)) * L) * Φ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1_le_mult hΦ_nn) (by positivity)
        _ = (1 / Real.log 2) * ((1 / (ε * δ)) * L * Φ) := by ring
    have hC : (∑ j : Fin N, (I j : ℝ) * (R : ℝ) ^ 2) ≤
        (1 / Real.log 2) * ((1 / (ε * δ)) * L * Φ) := by
      calc (∑ j : Fin N, (I j : ℝ) * (R : ℝ) ^ 2)
          ≤ (1 / Real.log 2) * (1 * Φ) := by simpa using hIR2_le
        _ ≤ (1 / Real.log 2) * (((1 / (ε * δ)) * L) * Φ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1_le_mult hΦ_nn) (by positivity)
        _ = (1 / Real.log 2) * ((1 / (ε * δ)) * L * Φ) := by ring
    have hsingle : 25 * ((N : ℝ) ^ 2 * (R : ℝ) ^ 3 +
        (J : ℝ) * (∑ j : Fin N, ((N : ℝ) * (R : ℝ) ^ 2 *
          ((Nat.clog 2 (max (I j) R) : ℝ) + 1) + (R : ℝ) * (I j : ℝ))) +
        ∑ j : Fin N, (I j : ℝ) * (R : ℝ) ^ 2) ≤
        (2825 / Real.log 2) * ((1 / (ε * δ)) * L * Φ) := by
      calc 25 * ((N : ℝ) ^ 2 * (R : ℝ) ^ 3 + _ + ∑ j : Fin N, (I j : ℝ) * (R : ℝ) ^ 2)
          ≤ 25 * ((1 / Real.log 2) * ((1 / (ε * δ)) * L * Φ) +
              (111 / Real.log 2) * ((1 / (ε * δ)) * L * Φ) +
              (1 / Real.log 2) * ((1 / (ε * δ)) * L * Φ)) :=
            mul_le_mul_of_nonneg_left (add_le_add (add_le_add hA hJ_inner) hC) (by norm_num)
        _ = (2825 / Real.log 2) * ((1 / (ε * δ)) * L * Φ) := by ring
    calc totalRoundCost
        ≤ (numIter : ℝ) * ((2825 / Real.log 2) * ((1 / (ε * δ)) * L * Φ)) :=
          le_trans hround_le (mul_le_mul_of_nonneg_left hsingle (by positivity))
      _ = (2825 / Real.log 2) * (((numIter : ℝ) / (ε * δ)) * L * Φ) := by ring
  have h5_2825 : (5 / Real.log 2) + (2825 / Real.log 2) ≤ 3000 / Real.log 2 := by
    have : (2830 : ℝ) ≤ 3000 := by norm_num
    calc (5 / Real.log 2) + (2825 / Real.log 2) = 2830 / Real.log 2 := by ring
      _ ≤ 3000 / Real.log 2 := div_le_div_of_nonneg_right this hlog2_pos.le
  have hprod_nn : 0 ≤ ((numIter : ℝ) / (ε * δ)) * L * Φ := by positivity
  calc initCost + totalRoundCost
      ≤ ((5 / Real.log 2) + (2825 / Real.log 2)) * (((numIter : ℝ) / (ε * δ)) * L * Φ) := by
        linarith
    _ ≤ (3000 / Real.log 2) * (((numIter : ℝ) / (ε * δ)) * L * Φ) :=
        mul_le_mul_of_nonneg_right h5_2825 hprod_nn

private lemma stsCp_abstract_total_le_oneAdd {N R numIter J : ℕ} {I : Fin N → ℕ}
    (hIter : 0 < numIter) (hR : 0 < R) (_hI : ∀ j : Fin N, 0 < I j)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hJ_le : (J : ℝ) ≤ 37 * ((R : ℝ) / (ε * δ)) * (1 + max 0 (Real.log ((R : ℝ) / δ))))
    {initCost totalRoundCost : ℝ}
    (hinit_le : initCost ≤ 5 * ∑ j : Fin N, (I j : ℝ) * (R : ℝ) ^ 2)
    (hround_le : totalRoundCost ≤ (numIter : ℝ) * (25 * ((N : ℝ) ^ 2 * (R : ℝ) ^ 3 +
      (J : ℝ) * (∑ j : Fin N, ((N : ℝ) * (R : ℝ) ^ 2 *
        ((Nat.clog 2 (max (I j) R) : ℝ) + 1) + (R : ℝ) * (I j : ℝ))) +
      ∑ j : Fin N, (I j : ℝ) * (R : ℝ) ^ 2))) :
    initCost + totalRoundCost ≤
      (3000 / Real.log 2) * (((numIter : ℝ) / (ε * δ)) *
        (1 + max 0 (Real.log ((R : ℝ) / δ))) *
        ∑ j : Fin N,
          ((N : ℝ) * (R : ℝ) ^ 3 * (1 + Real.log (max (I j : ℝ) (R : ℝ))) +
            (I j : ℝ) * (R : ℝ) ^ 2)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1_div_log2 : (1 : ℝ) ≤ 1 / Real.log 2 := (one_le_div hlog2_pos).mpr hlog2_le1
  have hεδ_pos : 0 < ε * δ := mul_pos hε0 hδ0
  have hεδ_lt1 : ε * δ < 1 := by nlinarith
  have hinv_gt1 : 1 < 1 / (ε * δ) := (one_lt_div hεδ_pos).mpr hεδ_lt1
  have hIter1 : (1 : ℝ) ≤ (numIter : ℝ) := by exact_mod_cast hIter
  set L := 1 + max 0 (Real.log ((R : ℝ) / δ))
  have hL1 : 1 ≤ L := by dsimp [L]; linarith [le_max_left (0 : ℝ) (Real.log ((R : ℝ) / δ))]
  set Φ₁ := ∑ j : Fin N,
    ((N : ℝ) * (R : ℝ) ^ 3 * (1 + Real.log (max (I j : ℝ) (R : ℝ))) + (I j : ℝ) * (R : ℝ) ^ 2)
  have hone_le_oneAdd (j : Fin N) :
      (1 : ℝ) ≤ 1 + Real.log (max (I j : ℝ) (R : ℝ)) := by
    have hcast : ((max (I j) R : ℕ) : ℝ) = max (I j : ℝ) (R : ℝ) := by push_cast; rfl
    have hm1 : (1 : ℝ) ≤ max (I j : ℝ) (R : ℝ) := by
      rw [← hcast]; exact_mod_cast le_trans hR (le_max_right (I j) R)
    linarith [Real.log_nonneg hm1]
  have hΦ_nn : 0 ≤ Φ₁ := Finset.sum_nonneg fun j _ ↦ by
    have := lt_of_lt_of_le zero_lt_one (hone_le_oneAdd j); positivity
  have hinit : initCost ≤ (5 / Real.log 2) * (((numIter : ℝ) / (ε * δ)) * L * Φ₁) := by
    have hsum_le_Φ : (∑ j : Fin N, (I j : ℝ) * (R : ℝ) ^ 2) ≤ Φ₁ := by
      dsimp [Φ₁]; refine Finset.sum_le_sum fun j _ ↦ ?_
      have := lt_of_lt_of_le zero_lt_one (hone_le_oneAdd j)
      have : 0 ≤ (N : ℝ) * (R : ℝ) ^ 3 * (1 + Real.log (max (I j : ℝ) (R : ℝ))) := by positivity
      linarith
    have hmult1 : (1 : ℝ) ≤ (numIter : ℝ) / (ε * δ) := by
      rw [div_eq_mul_one_div]; nlinarith
    have hmult : (1 : ℝ) ≤ ((numIter : ℝ) / (ε * δ)) * L := by nlinarith
    have h5 : (5 : ℝ) ≤ 5 / Real.log 2 := by rw [div_eq_mul_one_div]; linarith
    calc initCost
        ≤ 5 * Φ₁ := le_trans hinit_le (mul_le_mul_of_nonneg_left hsum_le_Φ (by norm_num))
      _ ≤ (5 / Real.log 2) * (1 * Φ₁) := by nlinarith
      _ ≤ (5 / Real.log 2) * ((((numIter : ℝ) / (ε * δ)) * L) * Φ₁) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmult hΦ_nn) (by positivity)
  have hN2R3 : (N : ℝ) ^ 2 * (R : ℝ) ^ 3 ≤ (1 / Real.log 2) * Φ₁ := by
    have h1 : (N : ℝ) ^ 2 * (R : ℝ) ^ 3 = ∑ _j : Fin N, (N : ℝ) * (R : ℝ) ^ 3 := by
      simp [sq, mul_assoc]
    rw [h1, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have hdiv_nn : 0 ≤ 1 / Real.log 2 := div_nonneg zero_le_one hlog2_pos.le
    have hone : (1 : ℝ) ≤ (1 / Real.log 2) * (1 + Real.log (max (I j : ℝ) (R : ℝ))) :=
      le_trans h1_div_log2 (by simpa using mul_le_mul_of_nonneg_left (hone_le_oneAdd j) hdiv_nn)
    have hterm : (N : ℝ) * (R : ℝ) ^ 3 ≤
        (1 / Real.log 2) *
          ((N : ℝ) * (R : ℝ) ^ 3 * (1 + Real.log (max (I j : ℝ) (R : ℝ)))) := by
      calc (N : ℝ) * (R : ℝ) ^ 3 = ((N : ℝ) * (R : ℝ) ^ 3) * 1 := (mul_one _).symm
        _ ≤ ((N : ℝ) * (R : ℝ) ^ 3) *
              ((1 / Real.log 2) * (1 + Real.log (max (I j : ℝ) (R : ℝ)))) :=
            mul_le_mul_of_nonneg_left hone (by positivity)
        _ = (1 / Real.log 2) *
              ((N : ℝ) * (R : ℝ) ^ 3 * (1 + Real.log (max (I j : ℝ) (R : ℝ)))) := by ring
    have hextra : 0 ≤ (1 / Real.log 2) * ((I j : ℝ) * (R : ℝ) ^ 2) := by positivity
    linarith
  have hJ_inner :
      (J : ℝ) * (∑ j : Fin N, ((N : ℝ) * (R : ℝ) ^ 2 *
        ((Nat.clog 2 (max (I j) R) : ℝ) + 1) + (R : ℝ) * (I j : ℝ))) ≤
      (111 / Real.log 2) * ((1 / (ε * δ)) * L * Φ₁) := by
    have hper (j : Fin N) :
        (R : ℝ) * ((N : ℝ) * (R : ℝ) ^ 2 * ((Nat.clog 2 (max (I j) R) : ℝ) + 1) +
          (R : ℝ) * (I j : ℝ)) ≤
        (3 / Real.log 2) *
          ((N : ℝ) * (R : ℝ) ^ 3 * (1 + Real.log (max (I j : ℝ) (R : ℝ))) +
            (I j : ℝ) * (R : ℝ) ^ 2) := by
      have hc := nat_clog_two_add_one_le_oneAdd (le_trans hR (le_max_right (I j) R))
      have hcast : ((max (I j) R : ℕ) : ℝ) = max (I j : ℝ) (R : ℝ) := by push_cast; rfl
      rw [hcast] at hc
      have hA : (N : ℝ) * (R : ℝ) ^ 3 * ((Nat.clog 2 (max (I j) R) : ℝ) + 1) ≤
          (3 / Real.log 2) *
            ((N : ℝ) * (R : ℝ) ^ 3 * (1 + Real.log (max (I j : ℝ) (R : ℝ)))) := by
        calc (N : ℝ) * (R : ℝ) ^ 3 * ((Nat.clog 2 (max (I j) R) : ℝ) + 1)
            ≤ (N : ℝ) * (R : ℝ) ^ 3 *
                ((3 / Real.log 2) * (1 + Real.log (max (I j : ℝ) (R : ℝ)))) :=
              mul_le_mul_of_nonneg_left hc (by positivity)
          _ = (3 / Real.log 2) *
                ((N : ℝ) * (R : ℝ) ^ 3 * (1 + Real.log (max (I j : ℝ) (R : ℝ)))) := by ring
      have h3ge1 : (1 : ℝ) ≤ 3 / Real.log 2 := by
        rw [show (3 : ℝ) / Real.log 2 = 3 * (1 / Real.log 2) by ring]; linarith
      have hB : (I j : ℝ) * (R : ℝ) ^ 2 ≤ (3 / Real.log 2) * ((I j : ℝ) * (R : ℝ) ^ 2) :=
        le_mul_of_one_le_left (by positivity) h3ge1
      have hexp : (R : ℝ) * ((N : ℝ) * (R : ℝ) ^ 2 * ((Nat.clog 2 (max (I j) R) : ℝ) + 1) +
          (R : ℝ) * (I j : ℝ)) =
          (N : ℝ) * (R : ℝ) ^ 3 * ((Nat.clog 2 (max (I j) R) : ℝ) + 1) +
            (I j : ℝ) * (R : ℝ) ^ 2 := by ring
      rw [hexp]; linarith
    have hR_sum : (R : ℝ) * (∑ j : Fin N, ((N : ℝ) * (R : ℝ) ^ 2 *
        ((Nat.clog 2 (max (I j) R) : ℝ) + 1) + (R : ℝ) * (I j : ℝ))) ≤
        (3 / Real.log 2) * Φ₁ := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ hper j
    set S_in := ∑ j : Fin N, ((N : ℝ) * (R : ℝ) ^ 2 *
      ((Nat.clog 2 (max (I j) R) : ℝ) + 1) + (R : ℝ) * (I j : ℝ))
    have hS_nn : 0 ≤ S_in := Finset.sum_nonneg fun _ _ ↦ by positivity
    calc (J : ℝ) * S_in
        ≤ (37 * ((R : ℝ) / (ε * δ)) * L) * S_in := mul_le_mul_of_nonneg_right hJ_le hS_nn
      _ = (37 * (1 / (ε * δ)) * L) * ((R : ℝ) * S_in) := by ring
      _ ≤ (37 * (1 / (ε * δ)) * L) * ((3 / Real.log 2) * Φ₁) :=
          mul_le_mul_of_nonneg_left hR_sum (by positivity)
      _ = (111 / Real.log 2) * ((1 / (ε * δ)) * L * Φ₁) := by ring
  have hIR2_le : (∑ j : Fin N, (I j : ℝ) * (R : ℝ) ^ 2) ≤ (1 / Real.log 2) * Φ₁ := by
    have hsum_le_Φ : (∑ j : Fin N, (I j : ℝ) * (R : ℝ) ^ 2) ≤ Φ₁ := by
      dsimp [Φ₁]; refine Finset.sum_le_sum fun j _ ↦ ?_
      have := lt_of_lt_of_le zero_lt_one (hone_le_oneAdd j)
      have : 0 ≤ (N : ℝ) * (R : ℝ) ^ 3 * (1 + Real.log (max (I j : ℝ) (R : ℝ))) := by positivity
      linarith
    exact le_trans hsum_le_Φ (le_mul_of_one_le_left hΦ_nn h1_div_log2)
  have h1_le_mult : (1 : ℝ) ≤ (1 / (ε * δ)) * L := by nlinarith
  have hround_real : totalRoundCost ≤
      (2825 / Real.log 2) * (((numIter : ℝ) / (ε * δ)) * L * Φ₁) := by
    have hA : (N : ℝ) ^ 2 * (R : ℝ) ^ 3 ≤
        (1 / Real.log 2) * ((1 / (ε * δ)) * L * Φ₁) := by
      calc (N : ℝ) ^ 2 * (R : ℝ) ^ 3 ≤ (1 / Real.log 2) * (1 * Φ₁) := by simpa using hN2R3
        _ ≤ (1 / Real.log 2) * (((1 / (ε * δ)) * L) * Φ₁) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1_le_mult hΦ_nn) (by positivity)
        _ = (1 / Real.log 2) * ((1 / (ε * δ)) * L * Φ₁) := by ring
    have hC : (∑ j : Fin N, (I j : ℝ) * (R : ℝ) ^ 2) ≤
        (1 / Real.log 2) * ((1 / (ε * δ)) * L * Φ₁) := by
      calc (∑ j : Fin N, (I j : ℝ) * (R : ℝ) ^ 2)
          ≤ (1 / Real.log 2) * (1 * Φ₁) := by simpa using hIR2_le
        _ ≤ (1 / Real.log 2) * (((1 / (ε * δ)) * L) * Φ₁) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1_le_mult hΦ_nn) (by positivity)
        _ = (1 / Real.log 2) * ((1 / (ε * δ)) * L * Φ₁) := by ring
    have hsingle : 25 * ((N : ℝ) ^ 2 * (R : ℝ) ^ 3 +
        (J : ℝ) * (∑ j : Fin N, ((N : ℝ) * (R : ℝ) ^ 2 *
          ((Nat.clog 2 (max (I j) R) : ℝ) + 1) + (R : ℝ) * (I j : ℝ))) +
        ∑ j : Fin N, (I j : ℝ) * (R : ℝ) ^ 2) ≤
        (2825 / Real.log 2) * ((1 / (ε * δ)) * L * Φ₁) := by
      calc 25 * ((N : ℝ) ^ 2 * (R : ℝ) ^ 3 + _ + ∑ j : Fin N, (I j : ℝ) * (R : ℝ) ^ 2)
          ≤ 25 * ((1 / Real.log 2) * ((1 / (ε * δ)) * L * Φ₁) +
              (111 / Real.log 2) * ((1 / (ε * δ)) * L * Φ₁) +
              (1 / Real.log 2) * ((1 / (ε * δ)) * L * Φ₁)) :=
            mul_le_mul_of_nonneg_left (add_le_add (add_le_add hA hJ_inner) hC) (by norm_num)
        _ = (2825 / Real.log 2) * ((1 / (ε * δ)) * L * Φ₁) := by ring
    calc totalRoundCost
        ≤ (numIter : ℝ) * ((2825 / Real.log 2) * ((1 / (ε * δ)) * L * Φ₁)) :=
          le_trans hround_le (mul_le_mul_of_nonneg_left hsingle (by positivity))
      _ = (2825 / Real.log 2) * (((numIter : ℝ) / (ε * δ)) * L * Φ₁) := by ring
  have h5_2825 : (5 / Real.log 2) + (2825 / Real.log 2) ≤ 3000 / Real.log 2 := by
    have : (2830 : ℝ) ≤ 3000 := by norm_num
    calc (5 / Real.log 2) + (2825 / Real.log 2) = 2830 / Real.log 2 := by ring
      _ ≤ 3000 / Real.log 2 := div_le_div_of_nonneg_right this hlog2_pos.le
  have hprod_nn : 0 ≤ ((numIter : ℝ) / (ε * δ)) * L * Φ₁ := by positivity
  calc initCost + totalRoundCost
      ≤ ((5 / Real.log 2) + (2825 / Real.log 2)) * (((numIter : ℝ) / (ε * δ)) * L * Φ₁) := by
        linarith
    _ ≤ (3000 / Real.log 2) * (((numIter : ℝ) / (ε * δ)) * L * Φ₁) :=
        mul_le_mul_of_nonneg_right h5_2825 hprod_nn

/-- **Corollary 3.3 explicit complexity bound**: for
`0 < numIter`, `0 < R`, `0 < I j`, `2 ≤ max (I j) R`, `ε, δ ∈ (0, 1)`, and
`J = stsCpSampleCount R ε δ`, total STS-CP operations satisfy
`stsCpTotalOps I R J numIter ≤ (3000 / log 2) * (numIter / (ε * δ)) * (1 + max 0 (log(R / δ))) *
  ∑ j, (N * R^3 * log(max(I_j, R)) + I_j * R^2)`. -/
theorem stsCpTotalOps_le {N R numIter : ℕ} {I : Fin N → ℕ}
    (hIter : 0 < numIter) (hR : 0 < R)
    (hI : ∀ j : Fin N, 0 < I j ∧ 2 ≤ max (I j) R)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let J := stsCpSampleCount R ε δ
    (stsCpTotalOps I R J numIter : ℝ) ≤
      (3000 / Real.log 2) * (((numIter : ℝ) / (ε * δ)) *
        (1 + max 0 (Real.log ((R : ℝ) / δ))) *
        ∑ j : Fin N,
          ((N : ℝ) * (R : ℝ) ^ 3 * Real.log (max (I j : ℝ) (R : ℝ)) +
            (I j : ℝ) * (R : ℝ) ^ 2)) := by
  intro J
  have htot_eq : (stsCpTotalOps I R J numIter : ℝ) =
      (krpConstructOps I R : ℝ) + (numIter : ℝ) * (stsCpRoundOps I R J : ℝ) := by
    rw [stsCpTotalOps_def]; push_cast; rfl
  rw [htot_eq]
  refine stsCp_abstract_total_le hIter hR hI hε0 hε1 hδ0 hδ1
    (stsCpSampleCount_le hR hε0 hε1 hδ0 hδ1)
    (by exact_mod_cast krpConstructOps_le I R) ?_
  exact mul_le_mul_of_nonneg_left
    (by exact_mod_cast stsCpRoundOps_le_nat hR (fun j ↦ (hI j).1) J) (Nat.cast_nonneg _)

/-- Unguarded explicit Corollary 3.3 bound over `{0 < numIter, 0 < R, 0 < I j}` using
`1 + Real.log (max (I_j, R))` (removing `2 ≤ max (I_j, R)`). -/
theorem stsCpTotalOps_le_oneAdd {N R numIter : ℕ} {I : Fin N → ℕ}
    (hIter : 0 < numIter) (hR : 0 < R) (hI : ∀ j : Fin N, 0 < I j)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let J := stsCpSampleCount R ε δ
    (stsCpTotalOps I R J numIter : ℝ) ≤
      (3000 / Real.log 2) * (((numIter : ℝ) / (ε * δ)) *
        (1 + max 0 (Real.log ((R : ℝ) / δ))) *
        ∑ j : Fin N,
          ((N : ℝ) * (R : ℝ) ^ 3 * (1 + Real.log (max (I j : ℝ) (R : ℝ))) +
            (I j : ℝ) * (R : ℝ) ^ 2)) := by
  intro J
  have htot_eq : (stsCpTotalOps I R J numIter : ℝ) =
      (krpConstructOps I R : ℝ) + (numIter : ℝ) * (stsCpRoundOps I R J : ℝ) := by
    rw [stsCpTotalOps_def]; push_cast; rfl
  rw [htot_eq]
  refine stsCp_abstract_total_le_oneAdd hIter hR hI hε0 hε1 hδ0 hδ1
    (stsCpSampleCount_le hR hε0 hε1 hδ0 hδ1)
    (by exact_mod_cast krpConstructOps_le I R) ?_
  exact mul_le_mul_of_nonneg_left
    (by exact_mod_cast stsCpRoundOps_le_nat hR hI J) (Nat.cast_nonneg _)

/-- Instrumented execution complexity bound for `stsCpTotalExecWithCost`: the executed scalar
operation count across `constructKRPSamplerWithCost` and `numIter` sequential STS-CP rounds
satisfies the exact Corollary 3.3 bound under `2 ≤ max (I_j, R)`. -/
theorem stsCpTotalExecWithCost_snd_le {N R numIter : ℕ} {I : Fin N → ℕ}
    (U : ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ)
    (hIter : 0 < numIter) (hR : 0 < R)
    (hI : ∀ j : Fin N, 0 < I j ∧ 2 ≤ max (I j) R)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ω : Fin numIter → Fin N → Fin (stsCpSampleCount R ε δ) → Fin (N - 1) → ℝ × ℝ)
    (X_hat : Fin numIter → ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ) :
    let J := stsCpSampleCount R ε δ
    ((stsCpTotalExecWithCost U hR (fun j ↦ (hI j).1) J numIter ω X_hat).2 : ℝ) ≤
      (3000 / Real.log 2) * (((numIter : ℝ) / (ε * δ)) *
        (1 + max 0 (Real.log ((R : ℝ) / δ))) * ∑ j : Fin N,
          ((N : ℝ) * (R : ℝ) ^ 3 * Real.log (max (I j : ℝ) (R : ℝ)) +
            (I j : ℝ) * (R : ℝ) ^ 2)) := by
  intro J
  have hI0 : ∀ j : Fin N, 0 < I j := fun j ↦ (hI j).1
  dsimp only [stsCpTotalExecWithCost]
  push_cast
  have hinit := (constructKRPSamplerWithCost_snd_le U hR hI0).2
  have hrounds := (stsCpRoundsExecAux_snd_le
    (constructKRPSamplerWithCost U hR hI0).1
    (by rw [constructKRPSamplerWithCost_fst]; exact constructKRPSampler_depthBound U hR hI0)
    J numIter ω X_hat).2
  refine stsCp_abstract_total_le hIter hR hI hε0 hε1 hδ0 hδ1
    (stsCpSampleCount_le hR hε0 hε1 hδ0 hδ1) ?_ ?_
  · exact_mod_cast hinit
  · exact_mod_cast hrounds

/-- Unguarded instrumented execution complexity bound for `stsCpTotalExecWithCost` over all
`0 < numIter`, `0 < R`, `0 < I j` using `1 + Real.log (max (I_j, R))`. -/
theorem stsCpTotalExecWithCost_snd_le_oneAdd {N R numIter : ℕ} {I : Fin N → ℕ}
    (U : ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ)
    (hIter : 0 < numIter) (hR : 0 < R) (hI : ∀ j : Fin N, 0 < I j)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ω : Fin numIter → Fin N → Fin (stsCpSampleCount R ε δ) → Fin (N - 1) → ℝ × ℝ)
    (X_hat : Fin numIter → ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ) :
    let J := stsCpSampleCount R ε δ
    ((stsCpTotalExecWithCost U hR hI J numIter ω X_hat).2 : ℝ) ≤
      (3000 / Real.log 2) * (((numIter : ℝ) / (ε * δ)) *
        (1 + max 0 (Real.log ((R : ℝ) / δ))) *
        ∑ j : Fin N,
          ((N : ℝ) * (R : ℝ) ^ 3 * (1 + Real.log (max (I j : ℝ) (R : ℝ))) +
            (I j : ℝ) * (R : ℝ) ^ 2)) := by
  intro J
  dsimp only [stsCpTotalExecWithCost]
  push_cast
  have hinit := (constructKRPSamplerWithCost_snd_le U hR hI).2
  have hrounds := (stsCpRoundsExecAux_snd_le
    (constructKRPSamplerWithCost U hR hI).1
    (by rw [constructKRPSamplerWithCost_fst]; exact constructKRPSampler_depthBound U hR hI)
    J numIter ω X_hat).2
  refine stsCp_abstract_total_le_oneAdd hIter hR hI hε0 hε1 hδ0 hδ1
    (stsCpSampleCount_le hR hε0 hε1 hδ0 hδ1) ?_ ?_
  · exact_mod_cast hinit
  · exact_mod_cast hrounds

/-- **Asymptotic Corollary 3.3 bound (`stsCpTotalOps_isBigO`)**: total STS-CP operations with
`J = stsCpSampleCount R ε δ` satisfy
`stsCpTotalOps = O((numIter / (ε δ)) * (1 + max 0 (log(R / δ))) *
  ∑_j (N R^3 log max(I_j, R) + I_j R^2))`. -/
theorem stsCpTotalOps_isBigO {N : ℕ} :
    (fun p : (Fin N → ℕ) × ℕ × ℕ × ℝ × ℝ ↦
      (stsCpTotalOps p.1 p.2.1 (stsCpSampleCount p.2.1 p.2.2.2.1 p.2.2.2.2) p.2.2.1 : ℝ))
      =O[𝓟 {p : (Fin N → ℕ) × ℕ × ℕ × ℝ × ℝ |
        0 < p.2.2.1 ∧ 0 < p.2.1 ∧ (∀ j : Fin N, 0 < p.1 j ∧ 2 ≤ max (p.1 j) p.2.1) ∧
        0 < p.2.2.2.1 ∧ p.2.2.2.1 < 1 ∧ 0 < p.2.2.2.2 ∧ p.2.2.2.2 < 1}]
    (fun p : (Fin N → ℕ) × ℕ × ℕ × ℝ × ℝ ↦
      ((p.2.2.1 : ℝ) / (p.2.2.2.1 * p.2.2.2.2)) *
        (1 + max 0 (Real.log ((p.2.1 : ℝ) / p.2.2.2.2))) *
        ∑ j : Fin N,
          ((N : ℝ) * (p.2.1 : ℝ) ^ 3 * Real.log (max (p.1 j : ℝ) (p.2.1 : ℝ)) +
            (p.1 j : ℝ) * (p.2.1 : ℝ) ^ 2)) := by
  rw [Asymptotics.isBigO_principal]
  refine ⟨3000 / Real.log 2, fun p ⟨hIter, hR, hI, hε0, hε1, hδ0, hδ1⟩ ↦ ?_⟩
  have hle := stsCpTotalOps_le hIter hR hI hε0 hε1 hδ0 hδ1
  have hrhs_nn : 0 ≤ ((p.2.2.1 : ℝ) / (p.2.2.2.1 * p.2.2.2.2)) *
      (1 + max 0 (Real.log ((p.2.1 : ℝ) / p.2.2.2.2))) *
      ∑ j : Fin N, ((N : ℝ) * (p.2.1 : ℝ) ^ 3 * Real.log (max (p.1 j : ℝ) (p.2.1 : ℝ)) +
        (p.1 j : ℝ) * (p.2.1 : ℝ) ^ 2) := by
    have hL : 0 ≤ 1 + max 0 (Real.log ((p.2.1 : ℝ) / p.2.2.2.2)) :=
      add_nonneg zero_le_one (le_max_left 0 _)
    have hsum : 0 ≤ ∑ j : Fin N,
        ((N : ℝ) * (p.2.1 : ℝ) ^ 3 * Real.log (max (p.1 j : ℝ) (p.2.1 : ℝ)) +
          (p.1 j : ℝ) * (p.2.1 : ℝ) ^ 2) := Finset.sum_nonneg fun j _ ↦ by
      have hcast : ((max (p.1 j) p.2.1 : ℕ) : ℝ) = max (p.1 j : ℝ) (p.2.1 : ℝ) := by push_cast; rfl
      have hlog : 0 ≤ Real.log (max (p.1 j : ℝ) (p.2.1 : ℝ)) := by
        rw [← hcast]; exact Real.log_nonneg (by exact_mod_cast le_trans Nat.one_lt_two.le (hI j).2)
      positivity
    have hdiv : 0 ≤ (p.2.2.1 : ℝ) / (p.2.2.2.1 * p.2.2.2.2) := by positivity
    exact mul_nonneg (mul_nonneg hdiv hL) hsum
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nn]
  exact hle

/-- Unguarded asymptotic Corollary 3.3 bound over `{0 < numIter, 0 < R, ∀ j, 0 < I_j}` using
`1 + Real.log (max (I_j, R))` (removing the `2 ≤ max (I_j, R)` guard). -/
theorem stsCpTotalOps_isBigO_oneAdd {N : ℕ} :
    (fun p : (Fin N → ℕ) × ℕ × ℕ × ℝ × ℝ ↦
      (stsCpTotalOps p.1 p.2.1 (stsCpSampleCount p.2.1 p.2.2.2.1 p.2.2.2.2) p.2.2.1 : ℝ))
      =O[𝓟 {p : (Fin N → ℕ) × ℕ × ℕ × ℝ × ℝ |
        0 < p.2.2.1 ∧ 0 < p.2.1 ∧ (∀ j : Fin N, 0 < p.1 j) ∧
        0 < p.2.2.2.1 ∧ p.2.2.2.1 < 1 ∧ 0 < p.2.2.2.2 ∧ p.2.2.2.2 < 1}]
    (fun p : (Fin N → ℕ) × ℕ × ℕ × ℝ × ℝ ↦
      ((p.2.2.1 : ℝ) / (p.2.2.2.1 * p.2.2.2.2)) *
        (1 + max 0 (Real.log ((p.2.1 : ℝ) / p.2.2.2.2))) *
        ∑ j : Fin N,
          ((N : ℝ) * (p.2.1 : ℝ) ^ 3 * (1 + Real.log (max (p.1 j : ℝ) (p.2.1 : ℝ))) +
            (p.1 j : ℝ) * (p.2.1 : ℝ) ^ 2)) := by
  rw [Asymptotics.isBigO_principal]
  refine ⟨3000 / Real.log 2, fun p ⟨hIter, hR, hI, hε0, hε1, hδ0, hδ1⟩ ↦ ?_⟩
  have hle := stsCpTotalOps_le_oneAdd hIter hR hI hε0 hε1 hδ0 hδ1
  have hrhs_nn : 0 ≤ ((p.2.2.1 : ℝ) / (p.2.2.2.1 * p.2.2.2.2)) *
      (1 + max 0 (Real.log ((p.2.1 : ℝ) / p.2.2.2.2))) *
      ∑ j : Fin N, ((N : ℝ) * (p.2.1 : ℝ) ^ 3 *
        (1 + Real.log (max (p.1 j : ℝ) (p.2.1 : ℝ))) + (p.1 j : ℝ) * (p.2.1 : ℝ) ^ 2) := by
    have hL : 0 ≤ 1 + max 0 (Real.log ((p.2.1 : ℝ) / p.2.2.2.2)) :=
      add_nonneg zero_le_one (le_max_left 0 _)
    have hsum : 0 ≤ ∑ j : Fin N,
        ((N : ℝ) * (p.2.1 : ℝ) ^ 3 * (1 + Real.log (max (p.1 j : ℝ) (p.2.1 : ℝ))) +
          (p.1 j : ℝ) * (p.2.1 : ℝ) ^ 2) := Finset.sum_nonneg fun j _ ↦ by
      have hcast : ((max (p.1 j) p.2.1 : ℕ) : ℝ) = max (p.1 j : ℝ) (p.2.1 : ℝ) := by push_cast; rfl
      have hlog : 0 ≤ Real.log (max (p.1 j : ℝ) (p.2.1 : ℝ)) := by
        rw [← hcast]; exact Real.log_nonneg (by exact_mod_cast le_trans hR (le_max_right _ _))
      positivity
    have hdiv : 0 ≤ (p.2.2.1 : ℝ) / (p.2.2.2.1 * p.2.2.2.2) := by positivity
    exact mul_nonneg (mul_nonneg hdiv hL) hsum
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nn]
  exact hle

/-- **Table 1 uniform-mode per-iteration STS-CP complexity (`stsCpUniformRoundOps_isBigO`)**: for
an `N`-dimensional `I × ... × I` dense tensor (`I_j = I`), per-iteration operations satisfy
`stsCpRoundOps (fun _ ↦ I) R J =
  O((N * (N * R^3 * log(max(I, R)) + I * R^2) / (ε * δ)) * (1 + max 0 (log(R / δ))))`. -/
theorem stsCpUniformRoundOps_isBigO {N : ℕ} :
    (fun p : ℕ × ℕ × ℝ × ℝ ↦
      (stsCpRoundOps (fun _ : Fin N ↦ p.1) p.2.1
        (stsCpSampleCount p.2.1 p.2.2.1 p.2.2.2) : ℝ))
      =O[𝓟 {p : ℕ × ℕ × ℝ × ℝ |
        0 < p.1 ∧ 0 < p.2.1 ∧ 2 ≤ max p.1 p.2.1 ∧
        0 < p.2.2.1 ∧ p.2.2.1 < 1 ∧ 0 < p.2.2.2 ∧ p.2.2.2 < 1}]
    (fun p : ℕ × ℕ × ℝ × ℝ ↦
      (((N : ℝ) * ((N : ℝ) * (p.2.1 : ℝ) ^ 3 * Real.log (max (p.1 : ℝ) (p.2.1 : ℝ)) +
        (p.1 : ℝ) * (p.2.1 : ℝ) ^ 2)) / (p.2.2.1 * p.2.2.2)) *
        (1 + max 0 (Real.log ((p.2.1 : ℝ) / p.2.2.2)))) := by
  rw [Asymptotics.isBigO_principal]
  refine ⟨3000 / Real.log 2, fun p ⟨hI0, hR, hmax2, hε0, hε1, hδ0, hδ1⟩ ↦ ?_⟩
  set J := stsCpSampleCount p.2.1 p.2.2.1 p.2.2.2
  have htot := stsCpTotalOps_le (N := N) (I := fun _ : Fin N ↦ p.1)
    Nat.one_pos hR (fun _ ↦ ⟨hI0, hmax2⟩) hε0 hε1 hδ0 hδ1
  have hround_le_tot : (stsCpRoundOps (fun _ : Fin N ↦ p.1) p.2.1 J : ℝ) ≤
      (stsCpTotalOps (fun _ : Fin N ↦ p.1) p.2.1 J 1 : ℝ) := by
    exact_mod_cast (by rw [stsCpTotalOps_def, one_mul]; exact Nat.le_add_left _ _)
  have hsum_const :
      (∑ _j : Fin N, ((N : ℝ) * (p.2.1 : ℝ) ^ 3 * Real.log (max (p.1 : ℝ) (p.2.1 : ℝ)) +
        (p.1 : ℝ) * (p.2.1 : ℝ) ^ 2)) =
      (N : ℝ) * ((N : ℝ) * (p.2.1 : ℝ) ^ 3 * Real.log (max (p.1 : ℝ) (p.2.1 : ℝ)) +
        (p.1 : ℝ) * (p.2.1 : ℝ) ^ 2) := by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [Nat.cast_one, hsum_const] at htot
  have hcast : ((max p.1 p.2.1 : ℕ) : ℝ) = max (p.1 : ℝ) (p.2.1 : ℝ) := by push_cast; rfl
  have hlog : 0 ≤ Real.log (max (p.1 : ℝ) (p.2.1 : ℝ)) := by
    rw [← hcast]; exact Real.log_nonneg (by exact_mod_cast le_trans Nat.one_lt_two.le hmax2)
  have hL : 0 ≤ 1 + max 0 (Real.log ((p.2.1 : ℝ) / p.2.2.2)) :=
    add_nonneg zero_le_one (le_max_left 0 _)
  have hrhs_nn : 0 ≤ (((N : ℝ) * ((N : ℝ) * (p.2.1 : ℝ) ^ 3 *
      Real.log (max (p.1 : ℝ) (p.2.1 : ℝ)) + (p.1 : ℝ) * (p.2.1 : ℝ) ^ 2)) /
      (p.2.2.1 * p.2.2.2)) * (1 + max 0 (Real.log ((p.2.1 : ℝ) / p.2.2.2))) := by positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nn]
  have heq : (1 / (p.2.2.1 * p.2.2.2)) *
      (1 + max 0 (Real.log ((p.2.1 : ℝ) / p.2.2.2))) *
      ((N : ℝ) * ((N : ℝ) * (p.2.1 : ℝ) ^ 3 * Real.log (max (p.1 : ℝ) (p.2.1 : ℝ)) +
        (p.1 : ℝ) * (p.2.1 : ℝ) ^ 2)) =
      (((N : ℝ) * ((N : ℝ) * (p.2.1 : ℝ) ^ 3 * Real.log (max (p.1 : ℝ) (p.2.1 : ℝ)) +
        (p.1 : ℝ) * (p.2.1 : ℝ) ^ 2)) / (p.2.2.1 * p.2.2.2)) *
        (1 + max 0 (Real.log ((p.2.1 : ℝ) / p.2.2.2))) := by ring
  exact le_trans hround_le_tot (heq ▸ htot)

/-- Unguarded Table 1 uniform-mode per-iteration STS-CP bound over `{0 < I, 0 < R, ε, δ ∈ (0,1)}`
using `1 + Real.log (max (I, R))` (removing `2 ≤ max (I, R)`). -/
theorem stsCpUniformRoundOps_isBigO_oneAdd {N : ℕ} :
    (fun p : ℕ × ℕ × ℝ × ℝ ↦
      (stsCpRoundOps (fun _ : Fin N ↦ p.1) p.2.1
        (stsCpSampleCount p.2.1 p.2.2.1 p.2.2.2) : ℝ))
      =O[𝓟 {p : ℕ × ℕ × ℝ × ℝ |
        0 < p.1 ∧ 0 < p.2.1 ∧
        0 < p.2.2.1 ∧ p.2.2.1 < 1 ∧ 0 < p.2.2.2 ∧ p.2.2.2 < 1}]
    (fun p : ℕ × ℕ × ℝ × ℝ ↦
      (((N : ℝ) * ((N : ℝ) * (p.2.1 : ℝ) ^ 3 * (1 + Real.log (max (p.1 : ℝ) (p.2.1 : ℝ))) +
        (p.1 : ℝ) * (p.2.1 : ℝ) ^ 2)) / (p.2.2.1 * p.2.2.2)) *
        (1 + max 0 (Real.log ((p.2.1 : ℝ) / p.2.2.2)))) := by
  rw [Asymptotics.isBigO_principal]
  refine ⟨3000 / Real.log 2, fun p ⟨hI0, hR, hε0, hε1, hδ0, hδ1⟩ ↦ ?_⟩
  set J := stsCpSampleCount p.2.1 p.2.2.1 p.2.2.2
  have htot := stsCpTotalOps_le_oneAdd (N := N) (I := fun _ : Fin N ↦ p.1)
    Nat.one_pos hR (fun _ ↦ hI0) hε0 hε1 hδ0 hδ1
  have hround_le_tot : (stsCpRoundOps (fun _ : Fin N ↦ p.1) p.2.1 J : ℝ) ≤
      (stsCpTotalOps (fun _ : Fin N ↦ p.1) p.2.1 J 1 : ℝ) := by
    exact_mod_cast (by rw [stsCpTotalOps_def, one_mul]; exact Nat.le_add_left _ _)
  have hsum_const :
      (∑ _j : Fin N, ((N : ℝ) * (p.2.1 : ℝ) ^ 3 * (1 + Real.log (max (p.1 : ℝ) (p.2.1 : ℝ))) +
        (p.1 : ℝ) * (p.2.1 : ℝ) ^ 2)) =
      (N : ℝ) * ((N : ℝ) * (p.2.1 : ℝ) ^ 3 * (1 + Real.log (max (p.1 : ℝ) (p.2.1 : ℝ))) +
        (p.1 : ℝ) * (p.2.1 : ℝ) ^ 2) := by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [Nat.cast_one, hsum_const] at htot
  have hcast : ((max p.1 p.2.1 : ℕ) : ℝ) = max (p.1 : ℝ) (p.2.1 : ℝ) := by push_cast; rfl
  have hlog : 0 ≤ Real.log (max (p.1 : ℝ) (p.2.1 : ℝ)) := by
    rw [← hcast]; exact Real.log_nonneg (by exact_mod_cast le_trans hR (le_max_right p.1 p.2.1))
  have hL : 0 ≤ 1 + max 0 (Real.log ((p.2.1 : ℝ) / p.2.2.2)) :=
    add_nonneg zero_le_one (le_max_left 0 _)
  have hrhs_nn : 0 ≤ (((N : ℝ) * ((N : ℝ) * (p.2.1 : ℝ) ^ 3 *
      (1 + Real.log (max (p.1 : ℝ) (p.2.1 : ℝ))) + (p.1 : ℝ) * (p.2.1 : ℝ) ^ 2)) /
      (p.2.2.1 * p.2.2.2)) * (1 + max 0 (Real.log ((p.2.1 : ℝ) / p.2.2.2))) := by positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nn]
  have heq : (1 / (p.2.2.1 * p.2.2.2)) *
      (1 + max 0 (Real.log ((p.2.1 : ℝ) / p.2.2.2))) *
      ((N : ℝ) * ((N : ℝ) * (p.2.1 : ℝ) ^ 3 * (1 + Real.log (max (p.1 : ℝ) (p.2.1 : ℝ))) +
        (p.1 : ℝ) * (p.2.1 : ℝ) ^ 2)) =
      (((N : ℝ) * ((N : ℝ) * (p.2.1 : ℝ) ^ 3 * (1 + Real.log (max (p.1 : ℝ) (p.2.1 : ℝ))) +
        (p.1 : ℝ) * (p.2.1 : ℝ) ^ 2)) / (p.2.2.1 * p.2.2.2)) *
        (1 + max 0 (Real.log ((p.2.1 : ℝ) / p.2.2.2))) := by ring
  exact le_trans hround_le_tot (heq ▸ htot)

/-- **Master Corollary 3.3 (`sts_cp_als_corollary`)**:
combines per-solve `(1 + ε)` residual optimality with probability `≥ 1 - δ` under `KRPSampler`
draws (`J = stsCpSampleCount R ε δ = Õ(R / (ε δ))`) and the `numIter`-round `Õ` complexity bound
for both the analytical operation counter (`stsCpTotalOps`) and the instrumented execution
`stsCpTotalExecWithCost`. -/
theorem sts_cp_als_corollary {N R numIter : ℕ} {I : Fin N → ℕ}
    (U : ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ) (T : TensorFin I)
    (hIter : 0 < numIter) (hR : 0 < R)
    (hI : ∀ j : Fin N, 0 < I j ∧ 2 ≤ max (I j) R)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let ks := constructKRPSampler U hR (fun j ↦ (hI j).1)
    let J := stsCpSampleCount R ε δ
    (∀ (j : Fin N) (hU : krpLeaveOneOut ks.U j ≠ 0),
      let q : Fin (∏ k ∈ Finset.univ.erase j, I k) → ℝ := fun u ↦ (rowLeveragePMF hU u).toReal
      1 - δ ≤ (krpBatchMeasure J (N - 1)).real
        {ω : Fin J → Fin (N - 1) → ℝ × ℝ |
          let x := ks.sampleLeaveOneOutBatch j J ω
          ∀ X_hat : Matrix (Fin (I j)) (Fin R) ℝ,
            (leverageSamplingMatrix q x * krpLeaveOneOut ks.U j).IsMatrixLeastSquaresSol
              (leverageSamplingMatrix q x * (matricize T j)ᵀ) X_hatᵀ →
            ∀ X : Matrix (Fin (I j)) (Fin R) ℝ,
              tensorFrobeniusNorm (cpTensor 1 (Function.update ks.U j X_hat) - T) ≤
                (1 + ε) * tensorFrobeniusNorm (cpTensor 1 (Function.update ks.U j X) - T)}) ∧
    (stsCpTotalOps I R J numIter : ℝ) ≤
      (3000 / Real.log 2) * (((numIter : ℝ) / (ε * δ)) *
        (1 + max 0 (Real.log ((R : ℝ) / δ))) *
        ∑ j : Fin N,
          ((N : ℝ) * (R : ℝ) ^ 3 * Real.log (max (I j : ℝ) (R : ℝ)) +
            (I j : ℝ) * (R : ℝ) ^ 2)) ∧
    ∀ (ω : Fin numIter → Fin N → Fin J → Fin (N - 1) → ℝ × ℝ)
      (X_hat : Fin numIter → ∀ j : Fin N, Matrix (Fin (I j)) (Fin R) ℝ),
      ((stsCpTotalExecWithCost U hR (fun j ↦ (hI j).1) J numIter ω X_hat).2 : ℝ) ≤
        (3000 / Real.log 2) * (((numIter : ℝ) / (ε * δ)) *
          (1 + max 0 (Real.log ((R : ℝ) / δ))) *
          ∑ j : Fin N,
            ((N : ℝ) * (R : ℝ) ^ 3 * Real.log (max (I j : ℝ) (R : ℝ)) +
              (I j : ℝ) * (R : ℝ) ^ 2)) := by
  intro ks J
  refine ⟨fun j hU ↦ ?_, stsCpTotalOps_le hIter hR hI hε0 hε1 hδ0 hδ1,
    fun ω X_hat ↦ stsCpTotalExecWithCost_snd_le U hIter hR hI hε0 hε1 hδ0 hδ1 ω X_hat⟩
  have hg := stsCp_mode_solve_guarantee ks hU T hε0 hε1 hδ0 hδ1 (stsCpSampleCount_ge R ε δ)
  refine le_trans hg (measureReal_mono fun ω hω X_hat hX_hat ↦ (hω X_hat hX_hat).2)

/-! ### 3. Appendix A.9 Mode-Solve Complexity Erratum -/

/-- Counterexample to the intermediate claim in Appendix A.9 (`neurips_2023.tex`, lines 1787–1791)
that the `O(J R^2)` solve step dominates the `O(J I_j)` observation-matrix subsampling step: for
`R = 2`, `I_j = 10`, `ε = 1 / 2`, `δ = 1 / 2`, and `J = stsCpSampleCount 2 (1 / 2) (1 / 2) = 288`,
we have `J * R^2 = 1152 < 2880 = J * I_j`, whereas `J * I_j ≤ J * R * I_j` holds unconditionally.
-/
theorem erratum_stscp_observation_domination_counterexample :
    let R := 2
    let I_j := 10
    let J := stsCpSampleCount R (1 / 2) (1 / 2)
    0 < R ∧ 0 < I_j ∧ 2 ≤ max I_j R ∧
    J = 288 ∧
    J * R ^ 2 = 1152 ∧
    J * I_j = 2880 ∧
    J * R ^ 2 < J * I_j ∧
    J * I_j ≤ J * R * I_j := by
  have hlog : Real.log ((2 : ℝ) / (1 / 2)) ≤ 4 := by
    rw [show ((2 : ℝ) / (1 / 2)) = 4 by norm_num]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hJ : stsCpSampleCount 2 (1 / 2) (1 / 2) = 288 := by
    rw [stsCpSampleCount_def]
    push_cast
    rw [show (1 / ((1 / 2 : ℝ) * (1 / 2))) = 4 by norm_num, max_eq_right hlog]
    norm_num
  refine ⟨by decide, by decide, by decide, hJ, ?_, ?_, ?_, ?_⟩
  · rw [hJ]; norm_num
  · rw [hJ]
  · rw [hJ]; norm_num
  · rw [hJ]; norm_num

/-- Counterexample to the intermediate claim in Appendix A.9 (`neurips_2023.tex`, lines 1789–1790)
that `O(J R^2) = Õ(I_j R^2 / (ε δ))`: for fixed `I_j = 2`, `ε = 1 / 2`, `δ = 1 / 2` (satisfying
`0 < I_j` and `2 ≤ max I_j R` for all `R`), `stsCpSampleCount R (1/2) (1/2) * R^2` grows as
`Ω(R^3)` and therefore is not `O(2 R^2 (1 + max 0 (log(R / δ))) / (ε δ))` as `R → ∞`. -/
theorem erratum_stscp_solve_not_isBigO_fixed_dim :
    ¬ ((fun R : ℕ ↦ ((stsCpSampleCount R (1 / 2) (1 / 2) * R ^ 2 : ℕ) : ℝ))
      =O[Filter.atTop]
    (fun R : ℕ ↦
      (2 * (R : ℝ) ^ 2 / ((1 / 2 : ℝ) * (1 / 2))) *
        (1 + max 0 (Real.log ((R : ℝ) / (1 / 2)))))) := by
  rw [Asymptotics.isBigO_iff]
  rintro ⟨C, hEv⟩
  rw [Filter.eventually_atTop] at hEv
  obtain ⟨R0, hR0⟩ := hEv
  set K : ℕ := Nat.ceil (max 1 (C ^ 2)) + R0 + 2
  have hK_ge : R0 ≤ K := by omega
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hK_sq : C ^ 2 ≤ (K : ℝ) :=
    le_trans (le_max_right 1 (C ^ 2)) (le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega :
      Nat.ceil (max 1 (C ^ 2)) ≤ K)))
  have hK_bound := hR0 K hK_ge
  have hC_nn : 0 ≤ C := by
    have h1 := hK_bound
    by_contra hCneg
    have hC_lt : C < 0 := lt_of_not_ge hCneg
    have hK_ge_J : 144 * (K : ℝ) ≤ (stsCpSampleCount K (1 / 2) (1 / 2) : ℝ) := by
      have hge := stsCpSampleCount_ge K (1 / 2) (1 / 2)
      have h4le :
          (4 : ℝ) ≤ max (Real.log ((K : ℝ) / (1 / 2))) (1 / ((1 / 2 : ℝ) * (1 / 2))) := by
        calc (4 : ℝ) = 1 / ((1 / 2 : ℝ) * (1 / 2)) := by norm_num
          _ ≤ _ := le_max_right _ _
      nlinarith
    have hlhs_pos : 0 < ((stsCpSampleCount K (1 / 2) (1 / 2) * K ^ 2 : ℕ) : ℝ) := by
      push_cast
      exact mul_pos (by linarith) (pow_pos hK_pos 2)
    have hlog_pos : 0 < 1 + max 0 (Real.log ((K : ℝ) / (1 / 2))) := by
      linarith [le_max_left (0 : ℝ) (Real.log ((K : ℝ) / (1 / 2)))]
    have hrhs_pos :
        0 < ‖(2 * (K : ℝ) ^ 2 / ((1 / 2 : ℝ) * (1 / 2))) *
          (1 + max 0 (Real.log ((K : ℝ) / (1 / 2))))‖ := by
      rw [Real.norm_of_nonneg (by positivity)]; positivity
    rw [Real.norm_of_nonneg hlhs_pos.le] at h1
    nlinarith
  have hlhs_ge : 144 * (K : ℝ) ^ 3 ≤
      ((stsCpSampleCount K (1 / 2) (1 / 2) * K ^ 2 : ℕ) : ℝ) := by
    have hge := stsCpSampleCount_ge K (1 / 2) (1 / 2)
    have h4le :
        (4 : ℝ) ≤ max (Real.log ((K : ℝ) / (1 / 2))) (1 / ((1 / 2 : ℝ) * (1 / 2))) := by
      calc (4 : ℝ) = 1 / ((1 / 2 : ℝ) * (1 / 2)) := by norm_num
        _ ≤ _ := le_max_right _ _
    have hJ144 : 144 * (K : ℝ) ≤ (stsCpSampleCount K (1 / 2) (1 / 2) : ℝ) := by nlinarith
    push_cast
    nlinarith [sq_nonneg (K : ℝ)]
  set t : ℝ := Real.sqrt (2 * (K : ℝ))
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht_sq : t ^ 2 = 2 * (K : ℝ) := Real.sq_sqrt (by positivity)
  have hlog_2K : Real.log ((K : ℝ) / (1 / 2)) ≤ 2 * t - 2 := by
    rw [show (K : ℝ) / (1 / 2) = t ^ 2 by linarith [ht_sq], Real.log_pow]
    have ht_le := Real.log_le_sub_one_of_pos ht_pos
    push_cast
    linarith
  have hlog_nonneg : 0 ≤ Real.log ((K : ℝ) / (1 / 2)) :=
    Real.log_nonneg (by linarith)
  have hfactor : 1 + max 0 (Real.log ((K : ℝ) / (1 / 2))) ≤ 2 * t := by
    rw [max_eq_right hlog_nonneg]
    linarith
  have hrhs_le :
      (2 * (K : ℝ) ^ 2 / ((1 / 2 : ℝ) * (1 / 2))) *
        (1 + max 0 (Real.log ((K : ℝ) / (1 / 2)))) ≤ 16 * (K : ℝ) ^ 2 * t := by
    have h2 : 2 * (K : ℝ) ^ 2 / ((1 / 2 : ℝ) * (1 / 2)) = 8 * (K : ℝ) ^ 2 := by ring
    rw [h2]
    nlinarith [sq_nonneg (K : ℝ)]
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)] at hK_bound
  have hcomb : 144 * (K : ℝ) ^ 3 ≤ 16 * C * (K : ℝ) ^ 2 * t := by
    have hCrhs : C * ((2 * (K : ℝ) ^ 2 / ((1 / 2 : ℝ) * (1 / 2))) *
        (1 + max 0 (Real.log ((K : ℝ) / (1 / 2))))) ≤ C * (16 * (K : ℝ) ^ 2 * t) :=
      mul_le_mul_of_nonneg_left hrhs_le hC_nn
    linarith
  have h9 : 9 * (K : ℝ) ≤ C * t := by
    have hdiff : 0 ≤ 16 * (K : ℝ) ^ 2 * (C * t - 9 * (K : ℝ)) := by linarith
    by_contra hlt
    have hneg : C * t - 9 * (K : ℝ) < 0 := by linarith
    have hK2 : 0 < 16 * (K : ℝ) ^ 2 := by positivity
    nlinarith
  have h81 : 81 * (K : ℝ) ^ 2 ≤ 2 * C ^ 2 * (K : ℝ) := by
    calc 81 * (K : ℝ) ^ 2 = (9 * (K : ℝ)) ^ 2 := by ring
      _ ≤ (C * t) ^ 2 := by nlinarith
      _ = C ^ 2 * t ^ 2 := by ring
      _ = 2 * C ^ 2 * (K : ℝ) := by rw [ht_sq]; ring
  have hcontra : 81 * (K : ℝ) ^ 2 ≤ 2 * (K : ℝ) ^ 2 := by nlinarith
  nlinarith

/-- **Sharp repair of Appendix A.9 intermediate bounds**: for `0 < N`, `0 < R`, `0 < I j`,
`2 ≤ max (I j) R`, `ε, δ ∈ (0, 1)`, and `J = stsCpSampleCount R ε δ`:
1. Forming the subsampled observation rows satisfies `J * I j ≤ J * R * I j`, and the combined
   observation-subsampling, multi-RHS solve, and renormalization cost
   `2 J R I_j + 3 I_j R + I_j R^2` is bounded by
   `78 * ((1 / (ε * δ)) * (1 + max 0 (log(R / δ))) * (I_j R^2))`;
2. The `J × R` design factorization term `2 J R^2` is `Õ(R^3 / (ε δ))` and is absorbed into the
   sampling term `N R^3 log max(I_j, R) / (ε δ)` via
   `2 J R^2 ≤ (74 / log 2) * ((1 / (ε δ)) * (1 + max 0 (log(R / δ))) * N R^3 log max(I_j, R))`.
-/
theorem stscp_mode_solve_sharp_terms {N R : ℕ} {I : Fin N → ℕ} (j : Fin N)
    (hN : 0 < N) (hR : 0 < R) (hI : 0 < I j) (hmax : 2 ≤ max (I j) R)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let J := stsCpSampleCount R ε δ
    let L := 1 + max 0 (Real.log ((R : ℝ) / δ))
    J * I j ≤ J * R * I j ∧
    ((2 * J * R * I j + 3 * I j * R + I j * R ^ 2 : ℕ) : ℝ) ≤
      78 * ((1 / (ε * δ)) * L * ((I j : ℝ) * (R : ℝ) ^ 2)) ∧
    ((2 * J * R ^ 2 : ℕ) : ℝ) ≤
      (74 / Real.log 2) * ((1 / (ε * δ)) * L *
        ((N : ℝ) * (R : ℝ) ^ 3 * Real.log (max (I j : ℝ) (R : ℝ)))) := by
  intro J L
  have hJI : J * I j ≤ J * R * I j := by
    calc J * I j = J * 1 * I j := by ring
      _ ≤ J * R * I j := Nat.mul_le_mul_right (I j) (Nat.mul_le_mul_left J hR)
  have hJ_le := stsCpSampleCount_le hR hε0 hε1 hδ0 hδ1
  change (J : ℝ) ≤ 37 * ((R : ℝ) / (ε * δ)) * L at hJ_le
  have hL1 : 1 ≤ L := by dsimp [L]; linarith [le_max_left (0 : ℝ) (Real.log ((R : ℝ) / δ))]
  have hεδ_pos : 0 < ε * δ := mul_pos hε0 hδ0
  have hεδ_lt1 : ε * δ < 1 := by nlinarith
  have hinv_gt1 : 1 < 1 / (ε * δ) := (one_lt_div hεδ_pos).mpr hεδ_lt1
  have hmult1 : 1 ≤ (1 / (ε * δ)) * L := by nlinarith
  have hIR2_nn : 0 ≤ (I j : ℝ) * (R : ℝ) ^ 2 := by positivity
  have hJR_term : (2 : ℝ) * (J : ℝ) * (R : ℝ) * (I j : ℝ) ≤
      74 * ((1 / (ε * δ)) * L * ((I j : ℝ) * (R : ℝ) ^ 2)) := by
    calc (2 : ℝ) * (J : ℝ) * (R : ℝ) * (I j : ℝ)
        ≤ 2 * (37 * ((R : ℝ) / (ε * δ)) * L) * (R : ℝ) * (I j : ℝ) := by
          nlinarith [show (0 : ℝ) ≤ (R : ℝ) * (I j : ℝ) by positivity]
      _ = 74 * ((1 / (ε * δ)) * L * ((I j : ℝ) * (R : ℝ) ^ 2)) := by ring
  have h3IR_le : (3 : ℝ) * (I j : ℝ) * (R : ℝ) ≤
      3 * ((1 / (ε * δ)) * L * ((I j : ℝ) * (R : ℝ) ^ 2)) := by
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have h3 : (3 : ℝ) * (I j : ℝ) * (R : ℝ) ≤ 3 * ((I j : ℝ) * (R : ℝ) ^ 2) := by
      nlinarith [show (0 : ℝ) ≤ (I j : ℝ) * (R : ℝ) by positivity]
    nlinarith
  have hIR2_le : (I j : ℝ) * (R : ℝ) ^ 2 ≤
      (1 / (ε * δ)) * L * ((I j : ℝ) * (R : ℝ) ^ 2) := by nlinarith
  have hpart2 : ((2 * J * R * I j + 3 * I j * R + I j * R ^ 2 : ℕ) : ℝ) ≤
      78 * ((1 / (ε * δ)) * L * ((I j : ℝ) * (R : ℝ) ^ 2)) := by
    push_cast
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge_log2 : Real.log 2 ≤ Real.log (max (I j : ℝ) (R : ℝ)) := by
    have hcast : ((max (I j) R : ℕ) : ℝ) = max (I j : ℝ) (R : ℝ) := by push_cast; rfl
    rw [← hcast]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hmax)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h1_le_Nlog : 1 ≤ (N : ℝ) * ((1 / Real.log 2) * Real.log (max (I j : ℝ) (R : ℝ))) := by
    have h1 : 1 ≤ (1 / Real.log 2) * Real.log (max (I j : ℝ) (R : ℝ)) := by
      rw [one_div_mul_eq_div, one_le_div hlog2_pos]
      exact hlog_ge_log2
    nlinarith
  have hpart3 : ((2 * J * R ^ 2 : ℕ) : ℝ) ≤
      (74 / Real.log 2) * ((1 / (ε * δ)) * L *
        ((N : ℝ) * (R : ℝ) ^ 3 * Real.log (max (I j : ℝ) (R : ℝ)))) := by
    have hJ_R2 : (2 : ℝ) * (J : ℝ) * (R : ℝ) ^ 2 ≤
        74 * ((1 / (ε * δ)) * L * (R : ℝ) ^ 3) := by
      calc (2 : ℝ) * (J : ℝ) * (R : ℝ) ^ 2
          ≤ 2 * (37 * ((R : ℝ) / (ε * δ)) * L) * (R : ℝ) ^ 2 := by
            nlinarith [sq_nonneg (R : ℝ)]
        _ = 74 * ((1 / (ε * δ)) * L * (R : ℝ) ^ 3) := by ring
    have hR3_scale : (R : ℝ) ^ 3 ≤
        (1 / Real.log 2) * ((N : ℝ) * (R : ℝ) ^ 3 * Real.log (max (I j : ℝ) (R : ℝ))) := by
      have h0 : 0 ≤ (R : ℝ) ^ 3 := by positivity
      calc (R : ℝ) ^ 3 = (R : ℝ) ^ 3 * 1 := (mul_one _).symm
        _ ≤ (R : ℝ) ^ 3 * ((N : ℝ) * ((1 / Real.log 2) * Real.log (max (I j : ℝ) (R : ℝ)))) :=
          mul_le_mul_of_nonneg_left h1_le_Nlog h0
        _ = (1 / Real.log 2) * ((N : ℝ) * (R : ℝ) ^ 3 * Real.log (max (I j : ℝ) (R : ℝ))) := by
          ring
    have hcoeff_nn : 0 ≤ 74 * ((1 / (ε * δ)) * L) := by positivity
    push_cast
    calc 2 * (J : ℝ) * (R : ℝ) ^ 2
        ≤ 74 * ((1 / (ε * δ)) * L) * (R : ℝ) ^ 3 := by linarith
      _ ≤ 74 * ((1 / (ε * δ)) * L) *
          ((1 / Real.log 2) * ((N : ℝ) * (R : ℝ) ^ 3 * Real.log (max (I j : ℝ) (R : ℝ)))) :=
          mul_le_mul_of_nonneg_left hR3_scale hcoeff_nn
      _ = (74 / Real.log 2) * ((1 / (ε * δ)) * L *
          ((N : ℝ) * (R : ℝ) ^ 3 * Real.log (max (I j : ℝ) (R : ℝ)))) := by ring
  exact ⟨hJI, hpart2, hpart3⟩

/-! ### 4. Concrete 3-mode STS-CP witness -/

/-- Non-degenerate `2 × 2 × 2` rank-2 instantiation of `sts_cp_als_corollary` (`N = 3`,
`I = ![2, 2, 2]`, `R = 2`, `ε = 1 / 2`, `δ = 1 / 2`, `numIter = 5`), verifying `J = 288` and
joint satisfiability of all hypotheses on a genuine 3-mode tensor. -/
theorem stsCp_three_mode_witness :
    let I : Fin 3 → ℕ := ![2, 2, 2]
    let U : ∀ k : Fin 3, Matrix (Fin (I k)) (Fin 2) ℝ :=
      Fin.cons (Matrix.of ![![3, 5], ![4, 12]])
        (Fin.cons (Matrix.of ![![1, 2], ![2, -1]])
          (Fin.cons (Matrix.of ![![1, 4], ![2, -2]]) fun i ↦ i.elim0))
    let T : TensorFin I := cpTensor ![2, 3] U
    let ks := constructKRPSampler U (by decide) (by intro j; fin_cases j <;> decide)
    let J := stsCpSampleCount 2 (1 / 2) (1 / 2)
    J = 288 ∧
    ∃ hU1 : krpLeaveOneOut ks.U 1 ≠ 0,
      let q : Fin (∏ k ∈ Finset.univ.erase 1, I k) → ℝ := fun u ↦ (rowLeveragePMF hU1 u).toReal
      (1 : ℝ) / 2 ≤ (krpBatchMeasure J 2).real
        {ω : Fin J → Fin 2 → ℝ × ℝ |
          let x := ks.sampleLeaveOneOutBatch 1 J ω
          ∀ X_hat : Matrix (Fin (I 1)) (Fin 2) ℝ,
            (leverageSamplingMatrix q x * krpLeaveOneOut ks.U 1).IsMatrixLeastSquaresSol
              (leverageSamplingMatrix q x * (matricize T 1)ᵀ) X_hatᵀ →
            ∀ X : Matrix (Fin (I 1)) (Fin 2) ℝ,
              tensorFrobeniusNorm (cpTensor 1 (Function.update ks.U 1 X_hat) - T) ≤
                (3 / 2 : ℝ) * tensorFrobeniusNorm (cpTensor 1 (Function.update ks.U 1 X) - T)} := by
  intro I U T ks J
  have hlog : Real.log ((2 : ℝ) / (1 / 2)) ≤ 4 := by
    rw [show ((2 : ℝ) / (1 / 2)) = 4 by norm_num]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hJ_eq : J = 288 := by
    dsimp [J]; rw [stsCpSampleCount_def]; push_cast
    rw [show (1 / ((1 / 2 : ℝ) * (1 / 2))) = 4 by norm_num, max_eq_right hlog]
    norm_num
  have hU1 : krpLeaveOneOut ks.U 1 ≠ 0 := fun h ↦ by
    let pair00 : ∀ k : OtherModes 3 1, Fin (I k.1) := fun k ↦
      (Fin.cons (0 : Fin 2) (Fin.cons (0 : Fin 2) (Fin.cons (0 : Fin 2) fun i ↦ i.elim0)) :
        ∀ m : Fin 3, Fin (I m)) k.1
    have h0 : krpLeaveOneOut ks.U 1 (matricizeColEquiv I 1 pair00) 0 = 0 := by rw [h]; rfl
    rw [krpLeaveOneOut_colEquiv, constructKRPSampler_U] at h0
    have huniv : (Finset.univ : Finset (OtherModes 3 1)) =
        {⟨0, by decide⟩, ⟨2, by decide⟩} := by decide
    rw [huniv, Finset.prod_pair (by decide)] at h0
    have h00 : U 0 (pair00 ⟨0, by decide⟩) 0 = 3 := by
      change (Matrix.of ![![3, 5], ![4, 12]] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 3; norm_num
    have h20 : U 2 (pair00 ⟨2, by decide⟩) 0 = 1 := by
      change (Matrix.of ![![1, 4], ![2, -2]] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1; norm_num
    rw [h00, h20] at h0; norm_num at h0
  refine ⟨hJ_eq, hU1, ?_⟩
  have hI_all : ∀ j : Fin 3, 0 < I j ∧ 2 ≤ max (I j) 2 := by intro j; fin_cases j <;> decide
  have hcor := (sts_cp_als_corollary U T (numIter := 5) (by decide) (by decide) hI_all
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).1 1 hU1
  simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] using hcor

end Papers.arxiv_2301_12584
