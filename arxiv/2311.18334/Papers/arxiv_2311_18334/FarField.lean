module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adrian Agustin and Xavier Mestre, "Near-Field Beamfocusing with Polarized Antennas",
arXiv:2311.18334 (v1), https://arxiv.org/abs/2311.18334. Original paper copyright (c) 2023
Adrian Agustin and Xavier Mestre, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.InformationTheory.MimoCapacity.Waterfilling
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2311_18334.ApproxEigenvalues
public import Papers.arxiv_2311_18334.GramianRank
public import Papers.arxiv_2311_18334.SystemModel
import Mathlib.Data.Matrix.Diagonal
import Papers.arxiv_2311_18334.HighSnrCapacity

/-!
# Far-Field Asymptotics, Rank Collapse, and Spatial Degrees of Freedom

This module formalizes the far-field asymptotic analysis (Section IV, Lemma IV.2,
`lm:eigenvalues_FF`) of Agustin and Mestre, *Near-Field Beamfocusing with Polarized Antennas*
(`arXiv:2311.18334v1`, 2023), using standard Lean axioms only.

## Main declarations

* Continuum far-field eigenvalue limits and ratios (`lm:eigenvalues_FF`):
  `Papers.«arxiv-2311.18334».tendsto_apertureRatio_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_mul_sq_approxEig3x3First_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_mul_sq_approxEig3x3Second_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_mul_sq_approxEig3x3Third_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_mul_sq_approxEig3x2First_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_mul_sq_approxEig3x2Second_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_mul_sq_approxEig3x2Third_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_mul_sq_approxEig2x2First_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_mul_sq_approxEig2x2Second_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_approxEig3x3Second_div_first_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_approxEig3x3Third_div_first_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_approxEig3x2Second_div_first_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_approxEig3x2Third_div_first_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_approxEig2x2Second_div_first_atTop`.
* Discrete far-field limiting matrices, rank-2 collapse, and rescaled Gramian limits for all
  three polarization configurations $(3, 3)$, $(3, 2)$, and $(2, 2)$:
  `Papers.«arxiv-2311.18334».farFieldLimitCoeff`,
  `Papers.«arxiv-2311.18334».farFieldLimitVec3`,
  `Papers.«arxiv-2311.18334».farFieldLimitVec2`,
  `Papers.«arxiv-2311.18334».farFieldLimitMatrix3x3`,
  `Papers.«arxiv-2311.18334».farFieldLimitMatrix3x2`,
  `Papers.«arxiv-2311.18334».farFieldLimitMatrix2x2`,
  `Papers.«arxiv-2311.18334».rank_farFieldLimitMatrix3x3`,
  `Papers.«arxiv-2311.18334».rank_farFieldLimitMatrix3x2`,
  `Papers.«arxiv-2311.18334».rank_farFieldLimitMatrix2x2`,
  `Papers.«arxiv-2311.18334».tendsto_mul_sq_gramian3x3Diag_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_mul_sq_gramian3x2Diag_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_mul_sq_gramian2x2Diag_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_mul_sq_channelGramianReal3x3_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_mul_sq_channelGramian3x3_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_mul_sq_channelGramianReal3x2_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_mul_sq_channelGramian3x2_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_mul_sq_channelGramianReal2x2_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_mul_sq_channelGramian2x2_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_gramian3x3Diag_one_div_zero_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_gramian3x3Diag_two_div_zero_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_gramian3x2Diag_one_div_zero_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_gramian3x2Diag_two_div_zero_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_gramian2x2Diag_one_div_zero_atTop`.
* Far-field spatial degrees of freedom via canonical water-filling:
  `Papers.«arxiv-2311.18334».tendsto_farFieldDoF_three_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_farFieldDoF_two_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_farFieldDoF_three_log_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_farFieldDoF_two_log_atTop`.
* Quantitative far-field mode-cutoff theorems:
  `Papers.«arxiv-2311.18334».eventually_mode_cutoff_three_three`,
  `Papers.«arxiv-2311.18334».eventually_mode_cutoff_three_two`.
* Exact rescaled Gramian water-filling capacity convergence and active-mode collapse:
  `Papers.«arxiv-2311.18334».waterfillLevel_farFieldLimitVec3`,
  `Papers.«arxiv-2311.18334».tendsto_waterfillCapacity_mul_sq_gramian3x3Diag_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_waterfillCapacity_mul_sq_gramian3x2Diag_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_waterfillCapacity_mul_sq_gramian2x2Diag_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_waterfillCapacity_mul_sq_channelGramian_three_three_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_waterfillCapacity_mul_sq_channelGramian_three_two_atTop`,
  `Papers.«arxiv-2311.18334».tendsto_waterfillCapacity_mul_sq_channelGramian_two_two_atTop`,
  `Papers.«arxiv-2311.18334».eventually_activeModes_mul_sq_gramian3x3Diag_eq_two`,
  `Papers.«arxiv-2311.18334».eventually_activeModes_mul_sq_gramian3x2Diag_eq_two`,
  `Papers.«arxiv-2311.18334».eventually_activeModes_mul_sq_channelGramian_three_three_eq_two`,
  `Papers.«arxiv-2311.18334».eventually_activeModes_mul_sq_channelGramian_three_two_eq_two`.

## Source correspondence

* `lm:eigenvalues_FF` -> continuum limits `tendsto_mul_sq_approxEig*_atTop`,
  ratios `tendsto_approxEig*_div_first_atTop`, discrete Gramian limits
  `tendsto_mul_sq_channelGramian*_atTop`, rank-2 limit matrices
  `rank_farFieldLimitMatrix*`, far-field DoF `tendsto_farFieldDoF_*_atTop`,
  quantitative mode-cutoff theorems `eventually_mode_cutoff_*`, exact rescaled Gramian
  water-filling capacity limits `tendsto_waterfillCapacity_mul_sq_*_atTop`, and active-mode
  collapse `eventually_activeModes_mul_sq_*_eq_two`.
-/

public section

namespace Papers.arxiv_2311_18334

open scoped BigOperators Matrix

/-! ### Part 1: Continuum far-field eigenvalue limits and ratios -/

/-- For fixed $M$ and $\Delta_T$, the normalized half-aperture ratio $\epsilon = M \Delta_T / D$
converges to $0$ in the far-field limit $D \to \infty$. -/
theorem tendsto_apertureRatio_atTop (M : ℕ) (Δ_T : ℝ) :
    Filter.Tendsto (fun D : ℝ ↦ apertureRatio M Δ_T D) Filter.atTop (nhds 0) := by
  have h : Filter.Tendsto (fun D : ℝ ↦ ((M : ℝ) * Δ_T) * D⁻¹) Filter.atTop (nhds 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul ((M : ℝ) * Δ_T)
  exact h.congr fun D ↦ by rw [apertureRatio_def, div_eq_mul_inv]

private lemma tendsto_arctan_div_apertureRatio_atTop {M : ℕ} (hM : M ≠ 0) {Δ_T : ℝ}
    (hΔ : Δ_T ≠ 0) :
    Filter.Tendsto
      (fun D : ℝ ↦ Real.arctan (apertureRatio M Δ_T D) / apertureRatio M Δ_T D)
      Filter.atTop (nhds 1) := by
  refine (tendsto_zeta_zero.comp (tendsto_apertureRatio_atTop M Δ_T)).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with D hD
  have hap : apertureRatio M Δ_T D ≠ 0 := by
    rw [apertureRatio_def]
    exact div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hM) hΔ) hD.ne'
  exact zeta_of_ne_zero hap

private lemma tendsto_one_div_apertureRatio_sq_add_one_atTop (M : ℕ) (Δ_T : ℝ) :
    Filter.Tendsto (fun D : ℝ ↦ 1 / (apertureRatio M Δ_T D ^ 2 + 1)) Filter.atTop (nhds 1) := by
  have hcont : ContinuousAt (fun ε : ℝ ↦ 1 / (ε ^ 2 + 1)) 0 :=
    continuousAt_const.div ((continuousAt_id.pow 2).add continuousAt_const) (by norm_num)
  simpa [Function.comp_def, one_div] using hcont.tendsto.comp (tendsto_apertureRatio_atTop M Δ_T)

/-- Far-field limit of the first rescaled $(3, 3)$ approximated eigenvalue (Lemma IV.2,
`lm:eigenvalues_FF`):
$\lim_{D \to \infty} D^2 \lambda_1^{3 \times 3}(M \Delta_T / D) =
\left(\frac{\eta}{2\lambda}\right)^2 (2M)$. -/
theorem tendsto_mul_sq_approxEig3x3First_atTop {M : ℕ} (hM : M ≠ 0) (η lam : ℝ) {Δ_T : ℝ}
    (hΔ : Δ_T ≠ 0) :
    Filter.Tendsto
      (fun D : ℝ ↦ D ^ 2 * approxEig3x3First η lam M D (apertureRatio M Δ_T D))
      Filter.atTop (nhds ((η / (2 * lam)) ^ 2 * (2 * (M : ℝ)))) := by
  have h1 :=
    (tendsto_arctan_div_apertureRatio_atTop hM hΔ).const_mul
      ((η / (2 * lam)) ^ 2 * (2 * (M : ℝ)))
  rw [mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with D hD
  rw [approxEig3x3First_def]; field_simp [hD.ne']

/-- Far-field limit of the second rescaled $(3, 3)$ approximated eigenvalue (Lemma IV.2,
`lm:eigenvalues_FF`):
$\lim_{D \to \infty} D^2 \lambda_2^{3 \times 3}(M \Delta_T / D) =
\left(\frac{\eta}{2\lambda}\right)^2 (2M)$. -/
theorem tendsto_mul_sq_approxEig3x3Second_atTop {M : ℕ} (hM : M ≠ 0) (η lam : ℝ) {Δ_T : ℝ}
    (hΔ : Δ_T ≠ 0) :
    Filter.Tendsto
      (fun D : ℝ ↦ D ^ 2 * approxEig3x3Second η lam M D (apertureRatio M Δ_T D))
      Filter.atTop (nhds ((η / (2 * lam)) ^ 2 * (2 * (M : ℝ)))) := by
  have h_sum :=
    ((tendsto_arctan_div_apertureRatio_atTop hM hΔ).add
      (tendsto_one_div_apertureRatio_sq_add_one_atTop M Δ_T)).const_mul
      ((η / (2 * lam)) ^ 2 * (M : ℝ))
  have htarget :
      (η / (2 * lam)) ^ 2 * (M : ℝ) * (1 + 1) = (η / (2 * lam)) ^ 2 * (2 * (M : ℝ)) := by ring
  rw [htarget] at h_sum
  refine h_sum.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with D hD
  rw [approxEig3x3Second_def]; field_simp [hD.ne']

/-- Far-field collapse of the third rescaled $(3, 3)$ approximated eigenvalue (Lemma IV.2,
`lm:eigenvalues_FF`):
$\lim_{D \to \infty} D^2 \lambda_3^{3 \times 3}(M \Delta_T / D) = 0$. -/
theorem tendsto_mul_sq_approxEig3x3Third_atTop {M : ℕ} (hM : M ≠ 0) (η lam : ℝ) {Δ_T : ℝ}
    (hΔ : Δ_T ≠ 0) :
    Filter.Tendsto
      (fun D : ℝ ↦ D ^ 2 * approxEig3x3Third η lam M D (apertureRatio M Δ_T D))
      Filter.atTop (nhds 0) := by
  have h_diff :=
    ((tendsto_arctan_div_apertureRatio_atTop hM hΔ).sub
      (tendsto_one_div_apertureRatio_sq_add_one_atTop M Δ_T)).const_mul
      ((η / (2 * lam)) ^ 2 * (M : ℝ))
  have htarget : (η / (2 * lam)) ^ 2 * (M : ℝ) * (1 - 1) = 0 := by ring
  rw [htarget] at h_diff
  refine h_diff.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with D hD
  rw [approxEig3x3Third_def]; field_simp [hD.ne']

/-- Far-field limit of the first rescaled $(3, 2)$ approximated eigenvalue (Lemma IV.2,
`lm:eigenvalues_FF`):
$\lim_{D \to \infty} D^2 \lambda_1^{3 \times 2}(M \Delta_T / D) =
\left(\frac{\eta}{2\lambda}\right)^2 (2M)$. -/
theorem tendsto_mul_sq_approxEig3x2First_atTop {M : ℕ} (hM : M ≠ 0) (η lam : ℝ) {Δ_T : ℝ}
    (hΔ : Δ_T ≠ 0) :
    Filter.Tendsto
      (fun D : ℝ ↦ D ^ 2 * approxEig3x2First η lam M D (apertureRatio M Δ_T D))
      Filter.atTop (nhds ((η / (2 * lam)) ^ 2 * (2 * (M : ℝ)))) := by
  simpa [approxEig3x2First_def, ← approxEig3x3First_def] using
    tendsto_mul_sq_approxEig3x3First_atTop hM η lam hΔ

/-- Far-field limit of the second rescaled $(3, 2)$ approximated eigenvalue (Lemma IV.2,
`lm:eigenvalues_FF`):
$\lim_{D \to \infty} D^2 \lambda_2^{3 \times 2}(M \Delta_T / D) =
\left(\frac{\eta}{2\lambda}\right)^2 (2M)$. -/
theorem tendsto_mul_sq_approxEig3x2Second_atTop {M : ℕ} (hM : M ≠ 0) (η lam : ℝ) {Δ_T : ℝ}
    (hΔ : Δ_T ≠ 0) :
    Filter.Tendsto
      (fun D : ℝ ↦ D ^ 2 * approxEig3x2Second η lam M D (apertureRatio M Δ_T D))
      Filter.atTop (nhds ((η / (2 * lam)) ^ 2 * (2 * (M : ℝ)))) := by
  have h_rat :
      Filter.Tendsto
        (fun D : ℝ ↦
          (3 * apertureRatio M Δ_T D ^ 2 + 5) / (apertureRatio M Δ_T D ^ 2 + 1) ^ 2)
        Filter.atTop (nhds 5) := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ (3 * ε ^ 2 + 5) / (ε ^ 2 + 1) ^ 2) 0 :=
      ((continuousAt_const.mul (continuousAt_id.pow 2)).add continuousAt_const).div
        (((continuousAt_id.pow 2).add continuousAt_const).pow 2) (by norm_num)
    simpa [Function.comp_def] using hcont.tendsto.comp (tendsto_apertureRatio_atTop M Δ_T)
  have h_sum :=
    (((tendsto_arctan_div_apertureRatio_atTop hM hΔ).const_mul 3).add h_rat).const_mul
      ((η / (2 * lam)) ^ 2 * ((M : ℝ) / 4))
  have htarget :
      (η / (2 * lam)) ^ 2 * ((M : ℝ) / 4) * (3 * 1 + 5) =
        (η / (2 * lam)) ^ 2 * (2 * (M : ℝ)) := by ring
  rw [htarget] at h_sum
  refine h_sum.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with D hD
  rw [approxEig3x2Second_def, mul_div_assoc]; field_simp [hD.ne']

/-- Far-field collapse of the third rescaled $(3, 2)$ approximated eigenvalue (Lemma IV.2,
`lm:eigenvalues_FF`):
$\lim_{D \to \infty} D^2 \lambda_3^{3 \times 2}(M \Delta_T / D) = 0$. -/
theorem tendsto_mul_sq_approxEig3x2Third_atTop {M : ℕ} (hM : M ≠ 0) (η lam : ℝ) {Δ_T : ℝ}
    (hΔ : Δ_T ≠ 0) :
    Filter.Tendsto
      (fun D : ℝ ↦ D ^ 2 * approxEig3x2Third η lam M D (apertureRatio M Δ_T D))
      Filter.atTop (nhds 0) := by
  have h_rat :
      Filter.Tendsto
        (fun D : ℝ ↦
          (apertureRatio M Δ_T D ^ 2 - 1) / (apertureRatio M Δ_T D ^ 2 + 1) ^ 2)
        Filter.atTop (nhds (-1)) := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ (ε ^ 2 - 1) / (ε ^ 2 + 1) ^ 2) 0 :=
      ((continuousAt_id.pow 2).sub continuousAt_const).div
        (((continuousAt_id.pow 2).add continuousAt_const).pow 2) (by norm_num)
    simpa [Function.comp_def] using hcont.tendsto.comp (tendsto_apertureRatio_atTop M Δ_T)
  have h_sum :=
    ((tendsto_arctan_div_apertureRatio_atTop hM hΔ).add h_rat).const_mul
      ((η / (2 * lam)) ^ 2 * ((M : ℝ) / 4))
  have htarget : (η / (2 * lam)) ^ 2 * ((M : ℝ) / 4) * (1 + -1) = 0 := by ring
  rw [htarget] at h_sum
  refine h_sum.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with D hD
  rw [approxEig3x2Third_def]; field_simp [hD.ne']

/-- Far-field limit of the first rescaled $(2, 2)$ approximated eigenvalue (Lemma IV.2,
`lm:eigenvalues_FF`):
$\lim_{D \to \infty} D^2 \lambda_1^{2 \times 2}(M \Delta_T / D) =
\left(\frac{\eta}{2\lambda}\right)^2 (2M)$. -/
theorem tendsto_mul_sq_approxEig2x2First_atTop {M : ℕ} (hM : M ≠ 0) (η lam : ℝ) {Δ_T : ℝ}
    (hΔ : Δ_T ≠ 0) :
    Filter.Tendsto
      (fun D : ℝ ↦ D ^ 2 * approxEig2x2First η lam M D (apertureRatio M Δ_T D))
      Filter.atTop (nhds ((η / (2 * lam)) ^ 2 * (2 * (M : ℝ)))) :=
  (tendsto_mul_sq_approxEig3x3First_atTop hM η lam hΔ).congr fun D ↦ by
    rw [approxEig3x3First_def, approxEig2x2First_def]

/-- Far-field limit of the second rescaled $(2, 2)$ approximated eigenvalue (Lemma IV.2,
`lm:eigenvalues_FF`):
$\lim_{D \to \infty} D^2 \lambda_2^{2 \times 2}(M \Delta_T / D) =
\left(\frac{\eta}{2\lambda}\right)^2 (2M)$. -/
theorem tendsto_mul_sq_approxEig2x2Second_atTop {M : ℕ} (hM : M ≠ 0) (η lam : ℝ) {Δ_T : ℝ}
    (hΔ : Δ_T ≠ 0) :
    Filter.Tendsto
      (fun D : ℝ ↦ D ^ 2 * approxEig2x2Second η lam M D (apertureRatio M Δ_T D))
      Filter.atTop (nhds ((η / (2 * lam)) ^ 2 * (2 * (M : ℝ)))) :=
  (tendsto_mul_sq_approxEig3x2Second_atTop hM η lam hΔ).congr fun D ↦ by
    rw [approxEig3x2Second_def, approxEig2x2Second_def]

private lemma tendsto_div_of_tendsto_mul_sq {f g : ℝ → ℝ} {a b : ℝ} (hb : b ≠ 0)
    (hf : Filter.Tendsto (fun D : ℝ ↦ D ^ 2 * f D) Filter.atTop (nhds a))
    (hg : Filter.Tendsto (fun D : ℝ ↦ D ^ 2 * g D) Filter.atTop (nhds b)) :
    Filter.Tendsto (fun D : ℝ ↦ f D / g D) Filter.atTop (nhds (a / b)) := by
  refine (hf.div hg hb).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with D hD
  exact mul_div_mul_left (f D) (g D) (pow_ne_zero 2 hD.ne')

/-- In the far-field limit $D \to \infty$, the ratio of the second to the first $(3, 3)$
approximated eigenvalue converges to $1$. -/
theorem tendsto_approxEig3x3Second_div_first_atTop {M : ℕ} (hM : M ≠ 0) {η lam Δ_T : ℝ}
    (hη : η ≠ 0) (hlam : lam ≠ 0) (hΔ : Δ_T ≠ 0) :
    Filter.Tendsto
      (fun D : ℝ ↦
        approxEig3x3Second η lam M D (apertureRatio M Δ_T D) /
          approxEig3x3First η lam M D (apertureRatio M Δ_T D))
      Filter.atTop (nhds 1) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hlim1 : (η / (2 * lam)) ^ 2 * (2 * (M : ℝ)) ≠ 0 := by positivity
  simpa [div_self hlim1] using tendsto_div_of_tendsto_mul_sq hlim1
    (tendsto_mul_sq_approxEig3x3Second_atTop hM η lam hΔ)
    (tendsto_mul_sq_approxEig3x3First_atTop hM η lam hΔ)

/-- In the far-field limit $D \to \infty$, the ratio of the third to the first $(3, 3)$
approximated eigenvalue converges to $0$. -/
theorem tendsto_approxEig3x3Third_div_first_atTop {M : ℕ} (hM : M ≠ 0) {η lam Δ_T : ℝ}
    (hη : η ≠ 0) (hlam : lam ≠ 0) (hΔ : Δ_T ≠ 0) :
    Filter.Tendsto
      (fun D : ℝ ↦
        approxEig3x3Third η lam M D (apertureRatio M Δ_T D) /
          approxEig3x3First η lam M D (apertureRatio M Δ_T D))
      Filter.atTop (nhds 0) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hlim1 : (η / (2 * lam)) ^ 2 * (2 * (M : ℝ)) ≠ 0 := by positivity
  simpa using tendsto_div_of_tendsto_mul_sq hlim1
    (tendsto_mul_sq_approxEig3x3Third_atTop hM η lam hΔ)
    (tendsto_mul_sq_approxEig3x3First_atTop hM η lam hΔ)

/-- In the far-field limit $D \to \infty$, the ratio of the second to the first $(3, 2)$
approximated eigenvalue converges to $1$. -/
theorem tendsto_approxEig3x2Second_div_first_atTop {M : ℕ} (hM : M ≠ 0) {η lam Δ_T : ℝ}
    (hη : η ≠ 0) (hlam : lam ≠ 0) (hΔ : Δ_T ≠ 0) :
    Filter.Tendsto
      (fun D : ℝ ↦
        approxEig3x2Second η lam M D (apertureRatio M Δ_T D) /
          approxEig3x2First η lam M D (apertureRatio M Δ_T D))
      Filter.atTop (nhds 1) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hlim1 : (η / (2 * lam)) ^ 2 * (2 * (M : ℝ)) ≠ 0 := by positivity
  simpa [div_self hlim1] using tendsto_div_of_tendsto_mul_sq hlim1
    (tendsto_mul_sq_approxEig3x2Second_atTop hM η lam hΔ)
    (tendsto_mul_sq_approxEig3x2First_atTop hM η lam hΔ)

/-- In the far-field limit $D \to \infty$, the ratio of the third to the first $(3, 2)$
approximated eigenvalue converges to $0$. -/
theorem tendsto_approxEig3x2Third_div_first_atTop {M : ℕ} (hM : M ≠ 0) {η lam Δ_T : ℝ}
    (hη : η ≠ 0) (hlam : lam ≠ 0) (hΔ : Δ_T ≠ 0) :
    Filter.Tendsto
      (fun D : ℝ ↦
        approxEig3x2Third η lam M D (apertureRatio M Δ_T D) /
          approxEig3x2First η lam M D (apertureRatio M Δ_T D))
      Filter.atTop (nhds 0) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hlim1 : (η / (2 * lam)) ^ 2 * (2 * (M : ℝ)) ≠ 0 := by positivity
  simpa using tendsto_div_of_tendsto_mul_sq hlim1
    (tendsto_mul_sq_approxEig3x2Third_atTop hM η lam hΔ)
    (tendsto_mul_sq_approxEig3x2First_atTop hM η lam hΔ)

/-- In the far-field limit $D \to \infty$, the ratio of the second to the first $(2, 2)$
approximated eigenvalue converges to $1$. -/
theorem tendsto_approxEig2x2Second_div_first_atTop {M : ℕ} (hM : M ≠ 0) {η lam Δ_T : ℝ}
    (hη : η ≠ 0) (hlam : lam ≠ 0) (hΔ : Δ_T ≠ 0) :
    Filter.Tendsto
      (fun D : ℝ ↦
        approxEig2x2Second η lam M D (apertureRatio M Δ_T D) /
          approxEig2x2First η lam M D (apertureRatio M Δ_T D))
      Filter.atTop (nhds 1) :=
  (tendsto_approxEig3x2Second_div_first_atTop hM hη hlam hΔ).congr fun D ↦ by
    rw [approxEig3x2Second_def, approxEig2x2Second_def,
      approxEig3x2First_def, approxEig2x2First_def]

/-! ### Part 2: Discrete far-field limit matrices, ranks, and Gramian limits -/

/-- Common far-field limiting rescaled channel gain
$c_{\mathrm{FF}} = \left(\frac{\eta}{2\lambda}\right)^2 (2M + 1)$ of the two transverse
polarization modes as $D \to \infty$. -/
noncomputable def farFieldLimitCoeff (M : ℕ) (η lam : ℝ) : ℝ :=
  (η / (2 * lam)) ^ 2 * (2 * (M : ℝ) + 1)

lemma farFieldLimitCoeff_def (M : ℕ) (η lam : ℝ) :
    farFieldLimitCoeff M η lam = (η / (2 * lam)) ^ 2 * (2 * (M : ℝ) + 1) := by rfl

/-- The far-field limiting gain $c_{\mathrm{FF}}$ is strictly positive whenever $\eta \ne 0$ and
$\lambda \ne 0$. -/
lemma farFieldLimitCoeff_pos (M : ℕ) {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0) :
    0 < farFieldLimitCoeff M η lam := by
  rw [farFieldLimitCoeff_def]; positivity

/-- Far-field limiting diagonal eigenvalue vector $(c_{\mathrm{FF}}, c_{\mathrm{FF}}, 0)$ for the
$3$-receive-polarization configurations $(3, 3)$ and $(3, 2)$. -/
noncomputable def farFieldLimitVec3 (M : ℕ) (η lam : ℝ) : Fin 3 → ℝ :=
  ![farFieldLimitCoeff M η lam, farFieldLimitCoeff M η lam, 0]

lemma farFieldLimitVec3_def (M : ℕ) (η lam : ℝ) :
    farFieldLimitVec3 M η lam = ![farFieldLimitCoeff M η lam, farFieldLimitCoeff M η lam, 0] := by
  rfl

@[simp, grind =] lemma farFieldLimitVec3_zero (M : ℕ) (η lam : ℝ) :
    farFieldLimitVec3 M η lam 0 = farFieldLimitCoeff M η lam := by rfl
@[simp, grind =] lemma farFieldLimitVec3_one (M : ℕ) (η lam : ℝ) :
    farFieldLimitVec3 M η lam 1 = farFieldLimitCoeff M η lam := by rfl
@[simp, grind =] lemma farFieldLimitVec3_two (M : ℕ) (η lam : ℝ) :
    farFieldLimitVec3 M η lam 2 = 0 := by rfl

/-- Far-field limiting diagonal eigenvalue vector $(c_{\mathrm{FF}}, c_{\mathrm{FF}})$ for the
$(2, 2)$ dipole-dipole configuration. -/
noncomputable def farFieldLimitVec2 (M : ℕ) (η lam : ℝ) : Fin 2 → ℝ :=
  ![farFieldLimitCoeff M η lam, farFieldLimitCoeff M η lam]

lemma farFieldLimitVec2_def (M : ℕ) (η lam : ℝ) :
    farFieldLimitVec2 M η lam = ![farFieldLimitCoeff M η lam, farFieldLimitCoeff M η lam] := by
  rfl

@[simp, grind =] lemma farFieldLimitVec2_zero (M : ℕ) (η lam : ℝ) :
    farFieldLimitVec2 M η lam 0 = farFieldLimitCoeff M η lam := by rfl
@[simp, grind =] lemma farFieldLimitVec2_one (M : ℕ) (η lam : ℝ) :
    farFieldLimitVec2 M η lam 1 = farFieldLimitCoeff M η lam := by rfl

/-- Far-field limiting rescaled $(3, 3)$ channel Gramian matrix
$\mathrm{diag}(c_{\mathrm{FF}}, c_{\mathrm{FF}}, 0)$. -/
noncomputable def farFieldLimitMatrix3x3 (M : ℕ) (η lam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal (farFieldLimitVec3 M η lam)

lemma farFieldLimitMatrix3x3_def (M : ℕ) (η lam : ℝ) :
    farFieldLimitMatrix3x3 M η lam = Matrix.diagonal (farFieldLimitVec3 M η lam) := by rfl

@[simp, grind =] lemma farFieldLimitMatrix3x3_apply (M : ℕ) (η lam : ℝ) (i j : Fin 3) :
    farFieldLimitMatrix3x3 M η lam i j = Matrix.diagonal (farFieldLimitVec3 M η lam) i j := by rfl

/-- Far-field limiting rescaled $(3, 2)$ channel Gramian matrix
$\mathrm{diag}(c_{\mathrm{FF}}, c_{\mathrm{FF}}, 0)$, identical to the $(3, 3)$ far-field limit. -/
noncomputable def farFieldLimitMatrix3x2 (M : ℕ) (η lam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal (farFieldLimitVec3 M η lam)

lemma farFieldLimitMatrix3x2_def (M : ℕ) (η lam : ℝ) :
    farFieldLimitMatrix3x2 M η lam = Matrix.diagonal (farFieldLimitVec3 M η lam) := by rfl

lemma farFieldLimitMatrix3x2_eq_3x3 (M : ℕ) (η lam : ℝ) :
    farFieldLimitMatrix3x2 M η lam = farFieldLimitMatrix3x3 M η lam := by rfl

@[simp, grind =] lemma farFieldLimitMatrix3x2_apply (M : ℕ) (η lam : ℝ) (i j : Fin 3) :
    farFieldLimitMatrix3x2 M η lam i j = Matrix.diagonal (farFieldLimitVec3 M η lam) i j := by rfl

/-- Far-field limiting rescaled $(2, 2)$ channel Gramian matrix
$\mathrm{diag}(c_{\mathrm{FF}}, c_{\mathrm{FF}})$. -/
noncomputable def farFieldLimitMatrix2x2 (M : ℕ) (η lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal (farFieldLimitVec2 M η lam)

lemma farFieldLimitMatrix2x2_def (M : ℕ) (η lam : ℝ) :
    farFieldLimitMatrix2x2 M η lam = Matrix.diagonal (farFieldLimitVec2 M η lam) := by rfl

@[simp, grind =] lemma farFieldLimitMatrix2x2_apply (M : ℕ) (η lam : ℝ) (i j : Fin 2) :
    farFieldLimitMatrix2x2 M η lam i j = Matrix.diagonal (farFieldLimitVec2 M η lam) i j := by rfl

/-- The far-field limiting $(3, 3)$ channel Gramian matrix has rank $2$ whenever $\eta \ne 0$
and $\lambda \ne 0$ (Lemma IV.2, `lm:eigenvalues_FF`). -/
theorem rank_farFieldLimitMatrix3x3 (M : ℕ) {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0) :
    (farFieldLimitMatrix3x3 M η lam).rank = 2 := by
  classical
  have hc : farFieldLimitCoeff M η lam ≠ 0 := (farFieldLimitCoeff_pos M hη hlam).ne'
  rw [farFieldLimitMatrix3x3_def, Matrix.rank_diagonal, Fintype.card_subtype]
  have hfilter :
      Finset.univ.filter (fun i : Fin 3 ↦ farFieldLimitVec3 M η lam i ≠ 0) = {0, 1} := by
    ext i; fin_cases i <;> simp [hc]
  rw [hfilter]; decide

/-- The far-field limiting $(3, 2)$ channel Gramian matrix has rank $2$ whenever $\eta \ne 0$
and $\lambda \ne 0$ (Lemma IV.2, `lm:eigenvalues_FF`). -/
theorem rank_farFieldLimitMatrix3x2 (M : ℕ) {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0) :
    (farFieldLimitMatrix3x2 M η lam).rank = 2 := by
  rw [farFieldLimitMatrix3x2_eq_3x3]
  exact rank_farFieldLimitMatrix3x3 M hη hlam

/-- The far-field limiting $(2, 2)$ channel Gramian matrix has rank $2$ whenever $\eta \ne 0$
and $\lambda \ne 0$ (Lemma IV.2, `lm:eigenvalues_FF`). -/
theorem rank_farFieldLimitMatrix2x2 (M : ℕ) {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0) :
    (farFieldLimitMatrix2x2 M η lam).rank = 2 := by
  classical
  have hc : farFieldLimitCoeff M η lam ≠ 0 := (farFieldLimitCoeff_pos M hη hlam).ne'
  rw [farFieldLimitMatrix2x2_def, Matrix.rank_diagonal, Fintype.card_subtype]
  have hfilter :
      Finset.univ.filter (fun i : Fin 2 ↦ farFieldLimitVec2 M η lam i ≠ 0) = {0, 1} := by
    ext i; fin_cases i <;> simp [hc]
  rw [hfilter]; decide

/-- The complexified far-field limiting $(3, 3)$ channel Gramian matrix has rank $2$ whenever
$\eta \ne 0$ and $\lambda \ne 0$. -/
theorem rank_farFieldLimitMatrix3x3_complex (M : ℕ) {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0) :
    ((farFieldLimitMatrix3x3 M η lam).map Complex.ofReal).rank = 2 := by
  classical
  have hc : farFieldLimitCoeff M η lam ≠ 0 := (farFieldLimitCoeff_pos M hη hlam).ne'
  rw [farFieldLimitMatrix3x3_def, Matrix.diagonal_map Complex.ofReal_zero, Matrix.rank_diagonal,
    Fintype.card_subtype]
  have hfilter :
      Finset.univ.filter (fun i : Fin 3 ↦ (farFieldLimitVec3 M η lam i : ℂ) ≠ 0) = {0, 1} := by
    ext i; fin_cases i <;> simp [hc]
  rw [hfilter]; decide

/-- The complexified far-field limiting $(3, 2)$ channel Gramian matrix has rank $2$ whenever
$\eta \ne 0$ and $\lambda \ne 0$. -/
theorem rank_farFieldLimitMatrix3x2_complex (M : ℕ) {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0) :
    ((farFieldLimitMatrix3x2 M η lam).map Complex.ofReal).rank = 2 := by
  rw [farFieldLimitMatrix3x2_eq_3x3]
  exact rank_farFieldLimitMatrix3x3_complex M hη hlam

/-- The complexified far-field limiting $(2, 2)$ channel Gramian matrix has rank $2$ whenever
$\eta \ne 0$ and $\lambda \ne 0$. -/
theorem rank_farFieldLimitMatrix2x2_complex (M : ℕ) {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0) :
    ((farFieldLimitMatrix2x2 M η lam).map Complex.ofReal).rank = 2 := by
  classical
  have hc : farFieldLimitCoeff M η lam ≠ 0 := (farFieldLimitCoeff_pos M hη hlam).ne'
  rw [farFieldLimitMatrix2x2_def, Matrix.diagonal_map Complex.ofReal_zero, Matrix.rank_diagonal,
    Fintype.card_subtype]
  have hfilter :
      Finset.univ.filter (fun i : Fin 2 ↦ (farFieldLimitVec2 M η lam i : ℂ) ≠ 0) = {0, 1} := by
    ext i; fin_cases i <;> simp [hc]
  rw [hfilter]; decide

/-! #### Discrete distance-power sum asymptotics as $D \to \infty$ -/

private lemma tendsto_sq_div_elemDistSq_atTop (Δ_T : ℝ) (m : ℤ) :
    Filter.Tendsto (fun D : ℝ ↦ D ^ 2 / elemDistSq Δ_T D m) Filter.atTop (nhds 1) := by
  have h_inv :
      Filter.Tendsto (fun D : ℝ ↦ 1 + ((m : ℝ) ^ 2 * Δ_T ^ 2) * (D⁻¹ * D⁻¹))
        Filter.atTop (nhds 1) := by
    have h0 := (tendsto_inv_atTop_zero.mul tendsto_inv_atTop_zero).const_mul
      ((m : ℝ) ^ 2 * Δ_T ^ 2)
    rw [mul_zero, mul_zero] at h0
    simpa using tendsto_const_nhds.add h0
  have h_quot :
      Filter.Tendsto (fun D : ℝ ↦ (1 + ((m : ℝ) ^ 2 * Δ_T ^ 2) * (D⁻¹ * D⁻¹))⁻¹)
        Filter.atTop (nhds 1) := by
    simpa using h_inv.inv₀ one_ne_zero
  refine h_quot.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with D hD
  rw [elemDistSq_def]; field_simp [hD.ne']

private lemma sum_const_one_ulaIndexSet (M : ℕ) :
    (∑ _m ∈ ulaIndexSet M, (1 : ℝ)) = 2 * (M : ℝ) + 1 := by
  rw [Finset.sum_const, card_ulaIndexSet, nsmul_eq_mul, mul_one]; push_cast; ring

private lemma tendsto_pow_four_mul_beta0_atTop (M : ℕ) (Δ_T : ℝ) :
    Filter.Tendsto (fun D : ℝ ↦ D ^ 4 * beta0 M Δ_T D) Filter.atTop (nhds (2 * (M : ℝ) + 1)) := by
  have hsum :
      Filter.Tendsto
        (fun D : ℝ ↦ ∑ m ∈ ulaIndexSet M, (D ^ 2 / elemDistSq Δ_T D m) ^ 2)
        Filter.atTop (nhds (∑ _m ∈ ulaIndexSet M, (1 : ℝ))) := by
    refine tendsto_finsetSum (ulaIndexSet M) fun m _ ↦ ?_
    simpa using (tendsto_sq_div_elemDistSq_atTop Δ_T m).pow 2
  rw [sum_const_one_ulaIndexSet] at hsum
  refine hsum.congr fun D ↦ ?_
  rw [beta0_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [elemDistSq_def, div_pow]; ring

private lemma tendsto_sq_mul_beta1_atTop (M : ℕ) (Δ_T : ℝ) :
    Filter.Tendsto (fun D : ℝ ↦ D ^ 2 * beta1 M Δ_T D) Filter.atTop (nhds 0) := by
  have hsum :
      Filter.Tendsto
        (fun D : ℝ ↦
          ∑ m ∈ ulaIndexSet M,
            ((m : ℝ) ^ 2 * (D⁻¹ * D⁻¹)) * (D ^ 2 / elemDistSq Δ_T D m) ^ 2)
        Filter.atTop (nhds (∑ _m ∈ ulaIndexSet M, (0 : ℝ))) := by
    refine tendsto_finsetSum (ulaIndexSet M) fun m _ ↦ ?_
    have h0 := (tendsto_inv_atTop_zero.mul tendsto_inv_atTop_zero).const_mul ((m : ℝ) ^ 2)
    rw [mul_zero, mul_zero] at h0
    simpa using h0.mul ((tendsto_sq_div_elemDistSq_atTop Δ_T m).pow 2)
  rw [Finset.sum_const_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with D hD
  rw [beta1_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [elemDistSq_def]; field_simp [hD.ne']

private lemma tendsto_sq_mul_beta2_atTop (M : ℕ) (Δ_T : ℝ) :
    Filter.Tendsto (fun D : ℝ ↦ D ^ 2 * beta2 M Δ_T D) Filter.atTop (nhds (2 * (M : ℝ) + 1)) := by
  have hsum :
      Filter.Tendsto
        (fun D : ℝ ↦ ∑ m ∈ ulaIndexSet M, D ^ 2 / elemDistSq Δ_T D m)
        Filter.atTop (nhds (∑ _m ∈ ulaIndexSet M, (1 : ℝ))) :=
    tendsto_finsetSum (ulaIndexSet M) fun m _ ↦ tendsto_sq_div_elemDistSq_atTop Δ_T m
  rw [sum_const_one_ulaIndexSet] at hsum
  refine hsum.congr fun D ↦ ?_
  rw [beta2_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [elemDistSq_def]; ring

private lemma tendsto_pow_six_mul_beta3_atTop (M : ℕ) (Δ_T : ℝ) :
    Filter.Tendsto (fun D : ℝ ↦ D ^ 6 * beta3 M Δ_T D) Filter.atTop (nhds (2 * (M : ℝ) + 1)) := by
  have hsum :
      Filter.Tendsto
        (fun D : ℝ ↦ ∑ m ∈ ulaIndexSet M, (D ^ 2 / elemDistSq Δ_T D m) ^ 3)
        Filter.atTop (nhds (∑ _m ∈ ulaIndexSet M, (1 : ℝ))) := by
    refine tendsto_finsetSum (ulaIndexSet M) fun m _ ↦ ?_
    simpa using (tendsto_sq_div_elemDistSq_atTop Δ_T m).pow 3
  rw [sum_const_one_ulaIndexSet] at hsum
  refine hsum.congr fun D ↦ ?_
  rw [beta3_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [elemDistSq_def, div_pow]; ring

private lemma tendsto_pow_four_mul_beta4_atTop (M : ℕ) (Δ_T : ℝ) :
    Filter.Tendsto (fun D : ℝ ↦ D ^ 4 * beta4 M Δ_T D) Filter.atTop (nhds 0) := by
  have hsum :
      Filter.Tendsto
        (fun D : ℝ ↦
          ∑ m ∈ ulaIndexSet M,
            ((m : ℝ) ^ 2 * (D⁻¹ * D⁻¹)) * (D ^ 2 / elemDistSq Δ_T D m) ^ 3)
        Filter.atTop (nhds (∑ _m ∈ ulaIndexSet M, (0 : ℝ))) := by
    refine tendsto_finsetSum (ulaIndexSet M) fun m _ ↦ ?_
    have h0 := (tendsto_inv_atTop_zero.mul tendsto_inv_atTop_zero).const_mul ((m : ℝ) ^ 2)
    rw [mul_zero, mul_zero] at h0
    simpa using h0.mul ((tendsto_sq_div_elemDistSq_atTop Δ_T m).pow 3)
  rw [Finset.sum_const_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with D hD
  rw [beta4_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [elemDistSq_def]; field_simp [hD.ne']

/-! #### Exact discrete rescaled diagonal eigenvalue limits -/

/-- Exact discrete far-field limit of each rescaled diagonal entry $D^2 \lambda_i^{3 \times 3}$
of the $(3, 3)$ channel Gramian as $D \to \infty$ (Lemma IV.2). -/
theorem tendsto_mul_sq_gramian3x3Diag_atTop (M : ℕ) (η lam Δ_T : ℝ) (i : Fin 3) :
    Filter.Tendsto (fun D : ℝ ↦ D ^ 2 * gramian3x3Diag M η lam Δ_T D i)
      Filter.atTop (nhds (farFieldLimitVec3 M η lam i)) := by
  fin_cases i
  · have hsum :=
      ((tendsto_pow_four_mul_beta0_atTop M Δ_T).add
        ((tendsto_sq_mul_beta1_atTop M Δ_T).const_mul (Δ_T ^ 2))).const_mul ((η / (2 * lam)) ^ 2)
    rw [mul_zero, add_zero, ← farFieldLimitCoeff_def] at hsum
    exact hsum.congr fun D ↦ by simp only [Fin.zero_eta, gramian3x3Diag_zero]; ring
  · have h1 := (tendsto_pow_four_mul_beta0_atTop M Δ_T).const_mul ((η / (2 * lam)) ^ 2)
    rw [← farFieldLimitCoeff_def] at h1
    exact h1.congr fun D ↦ by simp only [Fin.mk_one, gramian3x3Diag_one]; ring
  · have h2 := ((tendsto_sq_mul_beta1_atTop M Δ_T).const_mul (Δ_T ^ 2)).const_mul
      ((η / (2 * lam)) ^ 2)
    rw [mul_zero, mul_zero] at h2
    exact h2.congr fun D ↦ by simp only [Fin.reduceFinMk, gramian3x3Diag_two]; ring

/-- Exact discrete far-field limit of each rescaled diagonal entry $D^2 \lambda_i^{3 \times 2}$
of the $(3, 2)$ channel Gramian as $D \to \infty$ (Lemma IV.2). -/
theorem tendsto_mul_sq_gramian3x2Diag_atTop (M : ℕ) (η lam Δ_T : ℝ) (i : Fin 3) :
    Filter.Tendsto (fun D : ℝ ↦ D ^ 2 * gramian3x2Diag M η lam Δ_T D i)
      Filter.atTop (nhds (farFieldLimitVec3 M η lam i)) := by
  fin_cases i
  · have h0 := (tendsto_sq_mul_beta2_atTop M Δ_T).const_mul ((η / (2 * lam)) ^ 2)
    rw [← farFieldLimitCoeff_def] at h0
    exact h0.congr fun D ↦ by simp only [Fin.zero_eta, gramian3x2Diag_zero]; ring
  · have h1 := (tendsto_pow_six_mul_beta3_atTop M Δ_T).const_mul ((η / (2 * lam)) ^ 2)
    rw [← farFieldLimitCoeff_def] at h1
    exact h1.congr fun D ↦ by simp only [Fin.mk_one, gramian3x2Diag_one]; ring
  · have h2 := ((tendsto_pow_four_mul_beta4_atTop M Δ_T).const_mul (Δ_T ^ 2)).const_mul
      ((η / (2 * lam)) ^ 2)
    rw [mul_zero, mul_zero] at h2
    exact h2.congr fun D ↦ by simp only [Fin.reduceFinMk, gramian3x2Diag_two]; ring

/-- Exact discrete far-field limit of each rescaled diagonal entry $D^2 \lambda_i^{2 \times 2}$
of the $(2, 2)$ channel Gramian as $D \to \infty$ (Lemma IV.2). -/
theorem tendsto_mul_sq_gramian2x2Diag_atTop (M : ℕ) (η lam Δ_T : ℝ) (i : Fin 2) :
    Filter.Tendsto (fun D : ℝ ↦ D ^ 2 * gramian2x2Diag M η lam Δ_T D i)
      Filter.atTop (nhds (farFieldLimitVec2 M η lam i)) := by
  fin_cases i
  · have h0 := (tendsto_sq_mul_beta2_atTop M Δ_T).const_mul ((η / (2 * lam)) ^ 2)
    rw [← farFieldLimitCoeff_def] at h0
    exact h0.congr fun D ↦ by simp only [Fin.zero_eta, gramian2x2Diag_zero]; ring
  · have h1 := (tendsto_pow_six_mul_beta3_atTop M Δ_T).const_mul ((η / (2 * lam)) ^ 2)
    rw [← farFieldLimitCoeff_def] at h1
    exact h1.congr fun D ↦ by simp only [Fin.mk_one, gramian2x2Diag_one]; ring

/-! #### Discrete rescaled matrix limits of $D^2 \mathbf{W}_{\mathbb{R}}$ and $D^2 \mathbf{W}$ -/

private lemma tendsto_mul_sq_diagonal_real_atTop {n : ℕ} {d : ℝ → Fin n → ℝ} {v : Fin n → ℝ}
    (hd : ∀ i : Fin n, Filter.Tendsto (fun D : ℝ ↦ D ^ 2 * d D i) Filter.atTop (nhds (v i))) :
    Filter.Tendsto (fun D : ℝ ↦ D ^ 2 • Matrix.diagonal (d D)) Filter.atTop
      (nhds (Matrix.diagonal v)) := by
  have hvec : Filter.Tendsto (fun D : ℝ ↦ fun i : Fin n ↦ D ^ 2 * d D i) Filter.atTop (nhds v) :=
    tendsto_pi_nhds.mpr hd
  have hcont : Continuous (Matrix.diagonal : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) := by
    refine continuous_matrix fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simpa [Matrix.diagonal_apply_eq] using continuous_apply i
    · simpa [Matrix.diagonal_apply_ne _ hij] using continuous_const
  refine ((hcont.tendsto v).comp hvec).congr fun D ↦ ?_
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq]
  · simp [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_ne _ hij]

private lemma tendsto_mul_sq_map_ofReal_atTop {n : ℕ}
    {W : ℝ → Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hW : Filter.Tendsto (fun D : ℝ ↦ D ^ 2 • W D) Filter.atTop (nhds L)) :
    Filter.Tendsto (fun D : ℝ ↦ ((D ^ 2 : ℝ) : ℂ) • (W D).map Complex.ofReal)
      Filter.atTop (nhds (L.map Complex.ofReal)) := by
  have hcont : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.map Complex.ofReal) :=
    continuous_id.matrix_map Complex.continuous_ofReal
  refine ((hcont.tendsto L).comp hW).congr fun D ↦ ?_
  ext i j
  simp only [Function.comp_def, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_mul]

/-- Exact discrete far-field limit of the rescaled real $(3, 3)$ channel Gramian
$D^2 \mathbf{W}_{\mathbb{R}}^{3 \times 3}$ as $D \to \infty$ (Lemma IV.2). -/
theorem tendsto_mul_sq_channelGramianReal3x3_atTop (M : ℕ) (η lam Δ_T : ℝ) :
    Filter.Tendsto
      (fun D : ℝ ↦ D ^ 2 • channelGramianReal M 3 3 (le_refl 3) (le_refl 3) η lam Δ_T D)
      Filter.atTop (nhds (farFieldLimitMatrix3x3 M η lam)) := by
  rw [farFieldLimitMatrix3x3_def]
  refine (tendsto_mul_sq_diagonal_real_atTop
    (tendsto_mul_sq_gramian3x3Diag_atTop M η lam Δ_T)).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with D hD
  rw [channelGramianReal_three_three_eq_diagonal M η lam Δ_T hD]

/-- Exact discrete far-field limit of the rescaled complex $(3, 3)$ channel Gramian
$D^2 \mathbf{W}^{3 \times 3}$ as $D \to \infty$ (Lemma IV.2). -/
theorem tendsto_mul_sq_channelGramian3x3_atTop (M : ℕ) (η lam Δ_T : ℝ) :
    Filter.Tendsto
      (fun D : ℝ ↦
        ((D ^ 2 : ℝ) : ℂ) • channelGramian M 3 3 (le_refl 3) (le_refl 3) η lam Δ_T D)
      Filter.atTop (nhds ((farFieldLimitMatrix3x3 M η lam).map Complex.ofReal)) := by
  refine (tendsto_mul_sq_map_ofReal_atTop
    (tendsto_mul_sq_channelGramianReal3x3_atTop M η lam Δ_T)).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with D hD
  rw [channelGramian_eq_map_real M 3 3 (le_refl 3) (le_refl 3) η lam Δ_T hD]

/-- Exact discrete far-field limit of the rescaled real $(3, 2)$ channel Gramian
$D^2 \mathbf{W}_{\mathbb{R}}^{3 \times 2}$ as $D \to \infty$ (Lemma IV.2). -/
theorem tendsto_mul_sq_channelGramianReal3x2_atTop (M : ℕ) (η lam Δ_T : ℝ) :
    Filter.Tendsto
      (fun D : ℝ ↦ D ^ 2 • channelGramianReal M 3 2 (le_refl 3) (by decide) η lam Δ_T D)
      Filter.atTop (nhds (farFieldLimitMatrix3x2 M η lam)) := by
  rw [farFieldLimitMatrix3x2_def]
  refine (tendsto_mul_sq_diagonal_real_atTop
    (tendsto_mul_sq_gramian3x2Diag_atTop M η lam Δ_T)).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with D hD
  rw [channelGramianReal_three_two_eq_diagonal M η lam Δ_T hD]

/-- Exact discrete far-field limit of the rescaled complex $(3, 2)$ channel Gramian
$D^2 \mathbf{W}^{3 \times 2}$ as $D \to \infty$ (Lemma IV.2). -/
theorem tendsto_mul_sq_channelGramian3x2_atTop (M : ℕ) (η lam Δ_T : ℝ) :
    Filter.Tendsto
      (fun D : ℝ ↦
        ((D ^ 2 : ℝ) : ℂ) • channelGramian M 3 2 (le_refl 3) (by decide) η lam Δ_T D)
      Filter.atTop (nhds ((farFieldLimitMatrix3x2 M η lam).map Complex.ofReal)) := by
  refine (tendsto_mul_sq_map_ofReal_atTop
    (tendsto_mul_sq_channelGramianReal3x2_atTop M η lam Δ_T)).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with D hD
  rw [channelGramian_eq_map_real M 3 2 (le_refl 3) (by decide) η lam Δ_T hD]

/-- Exact discrete far-field limit of the rescaled real $(2, 2)$ channel Gramian
$D^2 \mathbf{W}_{\mathbb{R}}^{2 \times 2}$ as $D \to \infty$ (Lemma IV.2). -/
theorem tendsto_mul_sq_channelGramianReal2x2_atTop (M : ℕ) (η lam Δ_T : ℝ) :
    Filter.Tendsto
      (fun D : ℝ ↦ D ^ 2 • channelGramianReal M 2 2 (by decide) (by decide) η lam Δ_T D)
      Filter.atTop (nhds (farFieldLimitMatrix2x2 M η lam)) := by
  rw [farFieldLimitMatrix2x2_def]
  refine (tendsto_mul_sq_diagonal_real_atTop
    (tendsto_mul_sq_gramian2x2Diag_atTop M η lam Δ_T)).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with D hD
  rw [channelGramianReal_two_two_eq_diagonal M η lam Δ_T hD]

/-- Exact discrete far-field limit of the rescaled complex $(2, 2)$ channel Gramian
$D^2 \mathbf{W}^{2 \times 2}$ as $D \to \infty$ (Lemma IV.2). -/
theorem tendsto_mul_sq_channelGramian2x2_atTop (M : ℕ) (η lam Δ_T : ℝ) :
    Filter.Tendsto
      (fun D : ℝ ↦
        ((D ^ 2 : ℝ) : ℂ) • channelGramian M 2 2 (by decide) (by decide) η lam Δ_T D)
      Filter.atTop (nhds ((farFieldLimitMatrix2x2 M η lam).map Complex.ofReal)) := by
  refine (tendsto_mul_sq_map_ofReal_atTop
    (tendsto_mul_sq_channelGramianReal2x2_atTop M η lam Δ_T)).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with D hD
  rw [channelGramian_eq_map_real M 2 2 (by decide) (by decide) η lam Δ_T hD]

/-! #### Exact discrete eigenvalue ratios as $D \to \infty$ -/

/-- Exact discrete far-field eigenvalue ratio: for $(3, 3)$, the ratio of the second to the first
Gramian diagonal entry converges to $1$ as $D \to \infty$. -/
theorem tendsto_gramian3x3Diag_one_div_zero_atTop (M : ℕ) {η lam : ℝ} (hη : η ≠ 0)
    (hlam : lam ≠ 0) (Δ_T : ℝ) :
    Filter.Tendsto
      (fun D : ℝ ↦ gramian3x3Diag M η lam Δ_T D 1 / gramian3x3Diag M η lam Δ_T D 0)
      Filter.atTop (nhds 1) := by
  have hc : farFieldLimitCoeff M η lam ≠ 0 := (farFieldLimitCoeff_pos M hη hlam).ne'
  simpa [farFieldLimitVec3_zero, farFieldLimitVec3_one, div_self hc] using
    tendsto_div_of_tendsto_mul_sq hc
      (tendsto_mul_sq_gramian3x3Diag_atTop M η lam Δ_T 1)
      (tendsto_mul_sq_gramian3x3Diag_atTop M η lam Δ_T 0)

/-- Exact discrete far-field eigenvalue ratio: for $(3, 3)$, the ratio of the third to the first
Gramian diagonal entry converges to $0$ as $D \to \infty$. -/
theorem tendsto_gramian3x3Diag_two_div_zero_atTop (M : ℕ) {η lam : ℝ} (hη : η ≠ 0)
    (hlam : lam ≠ 0) (Δ_T : ℝ) :
    Filter.Tendsto
      (fun D : ℝ ↦ gramian3x3Diag M η lam Δ_T D 2 / gramian3x3Diag M η lam Δ_T D 0)
      Filter.atTop (nhds 0) := by
  have hc : farFieldLimitCoeff M η lam ≠ 0 := (farFieldLimitCoeff_pos M hη hlam).ne'
  simpa [farFieldLimitVec3_zero, farFieldLimitVec3_two] using
    tendsto_div_of_tendsto_mul_sq hc
      (tendsto_mul_sq_gramian3x3Diag_atTop M η lam Δ_T 2)
      (tendsto_mul_sq_gramian3x3Diag_atTop M η lam Δ_T 0)

/-- Exact discrete far-field eigenvalue ratio: for $(3, 2)$, the ratio of the second to the first
Gramian diagonal entry converges to $1$ as $D \to \infty$. -/
theorem tendsto_gramian3x2Diag_one_div_zero_atTop (M : ℕ) {η lam : ℝ} (hη : η ≠ 0)
    (hlam : lam ≠ 0) (Δ_T : ℝ) :
    Filter.Tendsto
      (fun D : ℝ ↦ gramian3x2Diag M η lam Δ_T D 1 / gramian3x2Diag M η lam Δ_T D 0)
      Filter.atTop (nhds 1) := by
  have hc : farFieldLimitCoeff M η lam ≠ 0 := (farFieldLimitCoeff_pos M hη hlam).ne'
  simpa [farFieldLimitVec3_zero, farFieldLimitVec3_one, div_self hc] using
    tendsto_div_of_tendsto_mul_sq hc
      (tendsto_mul_sq_gramian3x2Diag_atTop M η lam Δ_T 1)
      (tendsto_mul_sq_gramian3x2Diag_atTop M η lam Δ_T 0)

/-- Exact discrete far-field eigenvalue ratio: for $(3, 2)$, the ratio of the third to the first
Gramian diagonal entry converges to $0$ as $D \to \infty$. -/
theorem tendsto_gramian3x2Diag_two_div_zero_atTop (M : ℕ) {η lam : ℝ} (hη : η ≠ 0)
    (hlam : lam ≠ 0) (Δ_T : ℝ) :
    Filter.Tendsto
      (fun D : ℝ ↦ gramian3x2Diag M η lam Δ_T D 2 / gramian3x2Diag M η lam Δ_T D 0)
      Filter.atTop (nhds 0) := by
  have hc : farFieldLimitCoeff M η lam ≠ 0 := (farFieldLimitCoeff_pos M hη hlam).ne'
  simpa [farFieldLimitVec3_zero, farFieldLimitVec3_two] using
    tendsto_div_of_tendsto_mul_sq hc
      (tendsto_mul_sq_gramian3x2Diag_atTop M η lam Δ_T 2)
      (tendsto_mul_sq_gramian3x2Diag_atTop M η lam Δ_T 0)

/-- Exact discrete far-field eigenvalue ratio: for $(2, 2)$, the ratio of the second to the first
Gramian diagonal entry converges to $1$ as $D \to \infty$. -/
theorem tendsto_gramian2x2Diag_one_div_zero_atTop (M : ℕ) {η lam : ℝ} (hη : η ≠ 0)
    (hlam : lam ≠ 0) (Δ_T : ℝ) :
    Filter.Tendsto
      (fun D : ℝ ↦ gramian2x2Diag M η lam Δ_T D 1 / gramian2x2Diag M η lam Δ_T D 0)
      Filter.atTop (nhds 1) := by
  have hc : farFieldLimitCoeff M η lam ≠ 0 := (farFieldLimitCoeff_pos M hη hlam).ne'
  simpa [farFieldLimitVec2_zero, farFieldLimitVec2_one, div_self hc] using
    tendsto_div_of_tendsto_mul_sq hc
      (tendsto_mul_sq_gramian2x2Diag_atTop M η lam Δ_T 1)
      (tendsto_mul_sq_gramian2x2Diag_atTop M η lam Δ_T 0)

/-! ### Part 3: Far-field spatial degrees of freedom via canonical water-filling -/

private lemma filter_pos_farFieldLimitVec3 (M : ℕ) {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0) :
    Finset.univ.filter (fun i : Fin 3 ↦ 0 < farFieldLimitVec3 M η lam i) = {0, 1} := by
  have hc : 0 < farFieldLimitCoeff M η lam := farFieldLimitCoeff_pos M hη hlam
  ext i; fin_cases i <;> simp [hc]

private lemma filter_pos_farFieldLimitVec2 (M : ℕ) {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0) :
    Finset.univ.filter (fun i : Fin 2 ↦ 0 < farFieldLimitVec2 M η lam i) = {0, 1} := by
  have hc : 0 < farFieldLimitCoeff M η lam := farFieldLimitCoeff_pos M hη hlam
  ext i; fin_cases i <;> simp [hc]

/-- Far-field spatial degrees of freedom for the $3$-receive-polarization configurations $(3, 3)$
and $(3, 2)$ (Lemma IV.2, `lm:eigenvalues_FF`): the canonical water-filling DoF on the far-field
limiting spectrum $(c_{\mathrm{FF}}, c_{\mathrm{FF}}, 0)$ equals $2$. -/
theorem tendsto_farFieldDoF_three_atTop (M : ℕ) {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0) :
    Filter.Tendsto
      (fun ρ : ℝ ↦
        InformationTheory.waterfillCapacity (farFieldLimitVec3 M η lam) ρ / Real.logb 2 ρ)
      Filter.atTop (nhds (2 : ℝ)) := by
  have hfilt := filter_pos_farFieldLimitVec3 M hη hlam
  have hS : (Finset.univ.filter (fun i : Fin 3 ↦ 0 < farFieldLimitVec3 M η lam i)).Nonempty := by
    rw [hfilt]; exact ⟨0, by simp⟩
  have hlim := tendsto_waterfillDoF_atTop hS
  have hcard :
      ((Finset.univ.filter (fun i : Fin 3 ↦ 0 < farFieldLimitVec3 M η lam i)).card : ℝ) = 2 := by
    rw [hfilt]; norm_num
  rwa [hcard] at hlim

/-- Far-field spatial degrees of freedom for the $(2, 2)$ dipole-dipole configuration (Lemma IV.2,
`lm:eigenvalues_FF`): the canonical water-filling DoF on the far-field limiting spectrum
$(c_{\mathrm{FF}}, c_{\mathrm{FF}})$ equals $2$. -/
theorem tendsto_farFieldDoF_two_atTop (M : ℕ) {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0) :
    Filter.Tendsto
      (fun ρ : ℝ ↦
        InformationTheory.waterfillCapacity (farFieldLimitVec2 M η lam) ρ / Real.logb 2 ρ)
      Filter.atTop (nhds (2 : ℝ)) := by
  have hfilt := filter_pos_farFieldLimitVec2 M hη hlam
  have hS : (Finset.univ.filter (fun i : Fin 2 ↦ 0 < farFieldLimitVec2 M η lam i)).Nonempty := by
    rw [hfilt]; exact ⟨0, by simp⟩
  have hlim := tendsto_waterfillDoF_atTop hS
  have hcard :
      ((Finset.univ.filter (fun i : Fin 2 ↦ 0 < farFieldLimitVec2 M η lam i)).card : ℝ) = 2 := by
    rw [hfilt]; norm_num
  rwa [hcard] at hlim

/-- Logarithmic `eq:dof` form of the far-field spatial degrees of freedom ($= 2$) for $(3, 3)$ and
$(3, 2)$. -/
theorem tendsto_farFieldDoF_three_log_atTop (M : ℕ) {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0) :
    Filter.Tendsto
      (fun ρ : ℝ ↦
        Real.log ((2 : ℝ) ^ InformationTheory.waterfillCapacity (farFieldLimitVec3 M η lam) ρ) /
          Real.log ρ)
      Filter.atTop (nhds (2 : ℝ)) := by
  have hfilt := filter_pos_farFieldLimitVec3 M hη hlam
  have hS : (Finset.univ.filter (fun i : Fin 3 ↦ 0 < farFieldLimitVec3 M η lam i)).Nonempty := by
    rw [hfilt]; exact ⟨0, by simp⟩
  have hlim := tendsto_waterfillDoF_log_atTop hS
  have hcard :
      ((Finset.univ.filter (fun i : Fin 3 ↦ 0 < farFieldLimitVec3 M η lam i)).card : ℝ) = 2 := by
    rw [hfilt]; norm_num
  rwa [hcard] at hlim

/-- Logarithmic `eq:dof` form of the far-field spatial degrees of freedom ($= 2$) for $(2, 2)$. -/
theorem tendsto_farFieldDoF_two_log_atTop (M : ℕ) {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0) :
    Filter.Tendsto
      (fun ρ : ℝ ↦
        Real.log ((2 : ℝ) ^ InformationTheory.waterfillCapacity (farFieldLimitVec2 M η lam) ρ) /
          Real.log ρ)
      Filter.atTop (nhds (2 : ℝ)) := by
  have hfilt := filter_pos_farFieldLimitVec2 M hη hlam
  have hS : (Finset.univ.filter (fun i : Fin 2 ↦ 0 < farFieldLimitVec2 M η lam i)).Nonempty := by
    rw [hfilt]; exact ⟨0, by simp⟩
  have hlim := tendsto_waterfillDoF_log_atTop hS
  have hcard :
      ((Finset.univ.filter (fun i : Fin 2 ↦ 0 < farFieldLimitVec2 M η lam i)).card : ℝ) = 2 := by
    rw [hfilt]; norm_num
  rwa [hcard] at hlim

/-! ### Part 4: Quantitative far-field mode-cutoff theorems -/

/-- Quantitative far-field mode-cutoff for $(3, 3)$ (Lemma IV.2, `lm:eigenvalues_FF`): for any
threshold $\gamma \in (0, c_{\mathrm{FF}})$, eventually as $D \to \infty$ the first two rescaled
eigenvalues strictly exceed $\gamma$ while the third rescaled eigenvalue drops strictly below
$\gamma$, leaving only two active spatial modes above threshold. -/
theorem eventually_mode_cutoff_three_three (M : ℕ) (η lam Δ_T : ℝ) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ_lt : γ < farFieldLimitCoeff M η lam) :
    ∀ᶠ D : ℝ in Filter.atTop,
      γ < D ^ 2 * gramian3x3Diag M η lam Δ_T D 0 ∧
      γ < D ^ 2 * gramian3x3Diag M η lam Δ_T D 1 ∧
      D ^ 2 * gramian3x3Diag M η lam Δ_T D 2 < γ := by
  have h0 : ∀ᶠ D : ℝ in Filter.atTop, γ < D ^ 2 * gramian3x3Diag M η lam Δ_T D 0 := by
    have hlim := tendsto_mul_sq_gramian3x3Diag_atTop M η lam Δ_T 0
    rw [farFieldLimitVec3_zero] at hlim
    exact hlim.eventually (eventually_gt_nhds hγ_lt)
  have h1 : ∀ᶠ D : ℝ in Filter.atTop, γ < D ^ 2 * gramian3x3Diag M η lam Δ_T D 1 := by
    have hlim := tendsto_mul_sq_gramian3x3Diag_atTop M η lam Δ_T 1
    rw [farFieldLimitVec3_one] at hlim
    exact hlim.eventually (eventually_gt_nhds hγ_lt)
  have h2 : ∀ᶠ D : ℝ in Filter.atTop, D ^ 2 * gramian3x3Diag M η lam Δ_T D 2 < γ := by
    have hlim := tendsto_mul_sq_gramian3x3Diag_atTop M η lam Δ_T 2
    rw [farFieldLimitVec3_two] at hlim
    exact hlim.eventually (eventually_lt_nhds hγ0)
  filter_upwards [h0, h1, h2] with D hd0 hd1 hd2
  exact ⟨hd0, hd1, hd2⟩

/-- Quantitative far-field mode-cutoff for $(3, 2)$ (Lemma IV.2, `lm:eigenvalues_FF`): for any
threshold $\gamma \in (0, c_{\mathrm{FF}})$, eventually as $D \to \infty$ the first two rescaled
eigenvalues strictly exceed $\gamma$ while the third rescaled eigenvalue drops strictly below
$\gamma$, leaving only two active spatial modes above threshold. -/
theorem eventually_mode_cutoff_three_two (M : ℕ) (η lam Δ_T : ℝ) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ_lt : γ < farFieldLimitCoeff M η lam) :
    ∀ᶠ D : ℝ in Filter.atTop,
      γ < D ^ 2 * gramian3x2Diag M η lam Δ_T D 0 ∧
      γ < D ^ 2 * gramian3x2Diag M η lam Δ_T D 1 ∧
      D ^ 2 * gramian3x2Diag M η lam Δ_T D 2 < γ := by
  have h0 : ∀ᶠ D : ℝ in Filter.atTop, γ < D ^ 2 * gramian3x2Diag M η lam Δ_T D 0 := by
    have hlim := tendsto_mul_sq_gramian3x2Diag_atTop M η lam Δ_T 0
    rw [farFieldLimitVec3_zero] at hlim
    exact hlim.eventually (eventually_gt_nhds hγ_lt)
  have h1 : ∀ᶠ D : ℝ in Filter.atTop, γ < D ^ 2 * gramian3x2Diag M η lam Δ_T D 1 := by
    have hlim := tendsto_mul_sq_gramian3x2Diag_atTop M η lam Δ_T 1
    rw [farFieldLimitVec3_one] at hlim
    exact hlim.eventually (eventually_gt_nhds hγ_lt)
  have h2 : ∀ᶠ D : ℝ in Filter.atTop, D ^ 2 * gramian3x2Diag M η lam Δ_T D 2 < γ := by
    have hlim := tendsto_mul_sq_gramian3x2Diag_atTop M η lam Δ_T 2
    rw [farFieldLimitVec3_two] at hlim
    exact hlim.eventually (eventually_lt_nhds hγ0)
  filter_upwards [h0, h1, h2] with D hd0 hd1 hd2
  exact ⟨hd0, hd1, hd2⟩

/-! ### Part 5: Exact rescaled Gramian water-filling capacity and active-mode collapse -/

private lemma tendsto_waterfillPower_of_tendsto {α : Type*} {l : Filter α}
    {ν g : α → ℝ} {ν₀ g₀ : ℝ}
    (hν : Filter.Tendsto ν l (nhds ν₀)) (hg : Filter.Tendsto g l (nhds g₀)) :
    Filter.Tendsto (fun x ↦ InformationTheory.waterfillPower (ν x) (g x))
      l (nhds (InformationTheory.waterfillPower ν₀ g₀)) := by
  rcases lt_trichotomy g₀ 0 with hg₀ | rfl | hg₀
  · rw [InformationTheory.waterfillPower_eq_zero_of_nonpos hg₀.le]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hg.eventually (eventually_lt_nhds hg₀)] with x hx
    exact (InformationTheory.waterfillPower_eq_zero_of_nonpos hx.le).symm
  · rw [InformationTheory.waterfillPower_eq_zero_of_nonpos le_rfl]
    refine tendsto_const_nhds.congr' ?_
    set B : ℝ := max ν₀ 0 + 1
    have hB : 0 < B := by dsimp only [B]; linarith [le_max_right ν₀ 0]
    have hνB : ν₀ < B := by dsimp only [B]; linarith [le_max_left ν₀ 0]
    filter_upwards [hν.eventually (eventually_lt_nhds hνB),
      hg.eventually (eventually_lt_nhds (inv_pos.mpr hB))] with x hxν hxg
    symm
    rw [InformationTheory.waterfillPower_def]
    split_ifs with hpos
    · have hinv : B < (g x)⁻¹ := (lt_inv_comm₀ hB hpos).mpr hxg
      exact max_eq_right (by linarith)
    · rfl
  · have hlim :
        Filter.Tendsto (fun x ↦ max (ν x - (g x)⁻¹) 0) l (nhds (max (ν₀ - g₀⁻¹) 0)) :=
      (hν.sub (hg.inv₀ hg₀.ne')).max tendsto_const_nhds
    rw [InformationTheory.waterfillPower_def]
    simp only [hg₀, ↓reduceIte]
    refine hlim.congr' ?_
    filter_upwards [hg.eventually (eventually_gt_nhds hg₀)] with x hx
    simp only [InformationTheory.waterfillPower_def, hx, ↓reduceIte]

private lemma tendsto_waterfillTotalPower_of_tendsto {k : ℕ} {α : Type*} {l : Filter α}
    {g : α → Fin k → ℝ} {v : Fin k → ℝ}
    (hg : ∀ i : Fin k, Filter.Tendsto (fun x ↦ g x i) l (nhds (v i))) (ν : ℝ) :
    Filter.Tendsto (fun x ↦ InformationTheory.waterfillTotalPower (g x) ν)
      l (nhds (InformationTheory.waterfillTotalPower v ν)) := by
  simp_rw [InformationTheory.waterfillTotalPower_def]
  exact tendsto_finsetSum _ fun i _ ↦ tendsto_waterfillPower_of_tendsto tendsto_const_nhds (hg i)

private lemma exists_active_mode_of_waterfillLevel {k : ℕ} {v : Fin k → ℝ}
    (hv : ∃ i, 0 < v i) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ i₀ : Fin k, 0 < v i₀ ∧ (v i₀)⁻¹ < InformationTheory.waterfillLevel v ρ := by
  set ν₀ := InformationTheory.waterfillLevel v ρ
  have hsum : InformationTheory.waterfillTotalPower v ν₀ = ρ :=
    InformationTheory.waterfillTotalPower_waterfillLevel v hv hρ
  have hex : ∃ i₀ : Fin k, 0 < InformationTheory.waterfillPower ν₀ (v i₀) := by
    by_contra h
    push Not at h
    have hle : ∑ i : Fin k, InformationTheory.waterfillPower ν₀ (v i) ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ h i
    rw [← InformationTheory.waterfillTotalPower_def, hsum] at hle
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  exact ⟨i₀, InformationTheory.waterfillPower_pos_iff.mp hi₀⟩

private lemma waterfillTotalPower_lt_of_lt_waterfillLevel {k : ℕ} {v : Fin k → ℝ}
    (hv : ∃ i, 0 < v i) {ρ a : ℝ} (hρ : 0 < ρ)
    (ha : a < InformationTheory.waterfillLevel v ρ) :
    InformationTheory.waterfillTotalPower v a < ρ := by
  set ν₀ := InformationTheory.waterfillLevel v ρ
  have hsum : InformationTheory.waterfillTotalPower v ν₀ = ρ :=
    InformationTheory.waterfillTotalPower_waterfillLevel v hv hρ
  obtain ⟨i₀, hvi₀, hinv⟩ := exists_active_mode_of_waterfillLevel hv hρ
  rw [← hsum, InformationTheory.waterfillTotalPower_def,
    InformationTheory.waterfillTotalPower_def]
  refine Finset.sum_lt_sum (fun i _ ↦ InformationTheory.monotone_waterfillPower (v i) ha.le)
    ⟨i₀, Finset.mem_univ i₀, ?_⟩
  simp only [InformationTheory.waterfillPower_def, hvi₀, ↓reduceIte]
  rw [max_eq_left (by linarith : 0 ≤ ν₀ - (v i₀)⁻¹), max_lt_iff]
  exact ⟨by linarith, by linarith⟩

private lemma lt_waterfillTotalPower_of_waterfillLevel_lt {k : ℕ} {v : Fin k → ℝ}
    (hv : ∃ i, 0 < v i) {ρ b : ℝ} (hρ : 0 < ρ)
    (hb : InformationTheory.waterfillLevel v ρ < b) :
    ρ < InformationTheory.waterfillTotalPower v b := by
  set ν₀ := InformationTheory.waterfillLevel v ρ
  have hsum : InformationTheory.waterfillTotalPower v ν₀ = ρ :=
    InformationTheory.waterfillTotalPower_waterfillLevel v hv hρ
  obtain ⟨i₀, hvi₀, hinv⟩ := exists_active_mode_of_waterfillLevel hv hρ
  rw [← hsum, InformationTheory.waterfillTotalPower_def,
    InformationTheory.waterfillTotalPower_def]
  refine Finset.sum_lt_sum (fun i _ ↦ InformationTheory.monotone_waterfillPower (v i) hb.le)
    ⟨i₀, Finset.mem_univ i₀, ?_⟩
  simp only [InformationTheory.waterfillPower_def, hvi₀, ↓reduceIte]
  rw [max_eq_left (by linarith : 0 ≤ ν₀ - (v i₀)⁻¹),
    max_eq_left (by linarith : 0 ≤ b - (v i₀)⁻¹)]
  linarith

private lemma tendsto_waterfillLevel_of_tendsto {k : ℕ} {α : Type*} {l : Filter α}
    {g : α → Fin k → ℝ} {v : Fin k → ℝ}
    (hg : ∀ i : Fin k, Filter.Tendsto (fun x ↦ g x i) l (nhds (v i)))
    (hv : ∃ i, 0 < v i) {ρ : ℝ} (hρ : 0 < ρ) :
    Filter.Tendsto (fun x ↦ InformationTheory.waterfillLevel (g x) ρ)
      l (nhds (InformationTheory.waterfillLevel v ρ)) := by
  obtain ⟨i₀, hi₀⟩ := hv
  have hev_pos : ∀ᶠ x in l, ∃ i, 0 < g x i :=
    ((hg i₀).eventually (eventually_gt_nhds hi₀)).mono fun _ hx ↦ ⟨i₀, hx⟩
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hlt := waterfillTotalPower_lt_of_lt_waterfillLevel ⟨i₀, hi₀⟩ hρ ha
    filter_upwards [hev_pos,
      (tendsto_waterfillTotalPower_of_tendsto hg a).eventually (eventually_lt_nhds hlt)] with
      x hpos hx
    by_contra hle
    push Not at hle
    have hmono := InformationTheory.monotone_waterfillTotalPower (g x) hle
    dsimp only at hmono
    rw [InformationTheory.waterfillTotalPower_waterfillLevel (g x) hpos hρ] at hmono
    linarith
  · have hgt := lt_waterfillTotalPower_of_waterfillLevel_lt ⟨i₀, hi₀⟩ hρ hb
    filter_upwards [hev_pos,
      (tendsto_waterfillTotalPower_of_tendsto hg b).eventually (eventually_gt_nhds hgt)] with
      x hpos hx
    by_contra hle
    push Not at hle
    have hmono := InformationTheory.monotone_waterfillTotalPower (g x) hle
    dsimp only at hmono
    rw [InformationTheory.waterfillTotalPower_waterfillLevel (g x) hpos hρ] at hmono
    linarith

private lemma tendsto_waterfillCapacity_of_tendsto {k : ℕ} {α : Type*} {l : Filter α}
    {g : α → Fin k → ℝ} {v : Fin k → ℝ}
    (hg : ∀ i : Fin k, Filter.Tendsto (fun x ↦ g x i) l (nhds (v i)))
    (hv : ∃ i, 0 < v i) (ρ : ℝ) :
    Filter.Tendsto (fun x ↦ InformationTheory.waterfillCapacity (g x) ρ)
      l (nhds (InformationTheory.waterfillCapacity v ρ)) := by
  by_cases hρ : 0 < ρ
  · have hν := tendsto_waterfillLevel_of_tendsto hg hv hρ
    simp_rw [InformationTheory.waterfillCapacity_def, Real.logb]
    refine tendsto_finsetSum _ fun i _ ↦ ?_
    have harg :
        Filter.Tendsto
          (fun x ↦
            1 + InformationTheory.waterfillPower
              (InformationTheory.waterfillLevel (g x) ρ) (g x i) * g x i)
          l
          (nhds (1 + InformationTheory.waterfillPower
            (InformationTheory.waterfillLevel v ρ) (v i) * v i)) :=
      tendsto_const_nhds.add ((tendsto_waterfillPower_of_tendsto hν (hg i)).mul (hg i))
    have hpos :
        0 < 1 + InformationTheory.waterfillPower
          (InformationTheory.waterfillLevel v ρ) (v i) * v i := by
      by_cases hvi : 0 < v i
      · have hp := InformationTheory.waterfillPower_nonneg
          (InformationTheory.waterfillLevel v ρ) (v i)
        nlinarith
      · rw [InformationTheory.waterfillPower_eq_zero_of_nonpos (le_of_not_gt hvi), zero_mul,
          add_zero]
        norm_num
    exact (harg.log hpos.ne').div_const (Real.log 2)
  · push Not at hρ
    simp_rw [InformationTheory.waterfillCapacity_of_nonpos _ hρ]
    exact tendsto_const_nhds

/-- Exact water-filling level of the far-field limiting three-mode spectrum
$(c_{\mathrm{FF}}, c_{\mathrm{FF}}, 0)$ at positive SNR $\rho > 0$. -/
theorem waterfillLevel_farFieldLimitVec3 (M : ℕ) {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    {ρ : ℝ} (hρ : 0 < ρ) :
    InformationTheory.waterfillLevel (farFieldLimitVec3 M η lam) ρ =
      (farFieldLimitCoeff M η lam)⁻¹ + ρ / 2 := by
  have hc : 0 < farFieldLimitCoeff M η lam := farFieldLimitCoeff_pos M hη hlam
  refine InformationTheory.waterfillLevel_unique _ hρ ?_
  rw [InformationTheory.waterfillTotalPower_def, Fin.sum_univ_three]
  simp only [farFieldLimitVec3_zero, farFieldLimitVec3_one, farFieldLimitVec3_two,
    InformationTheory.waterfillPower_def, hc, ↓reduceIte, lt_irrefl]
  have hmax :
      max ((farFieldLimitCoeff M η lam)⁻¹ + ρ / 2 - (farFieldLimitCoeff M η lam)⁻¹) 0 =
        ρ / 2 := by
    rw [add_sub_cancel_left]
    exact max_eq_left (by linarith)
  rw [hmax]
  ring

/-- Convergence of the canonical water-filling capacity of the rescaled $(3, 3)$ Gramian diagonal
vector $D^2 \lambda^{3 \times 3}(D)$ to the far-field limiting capacity as $D \to \infty$. -/
theorem tendsto_waterfillCapacity_mul_sq_gramian3x3Diag_atTop (M : ℕ) {η lam : ℝ}
    (hη : η ≠ 0) (hlam : lam ≠ 0) (Δ_T ρ : ℝ) :
    Filter.Tendsto
      (fun D : ℝ ↦
        InformationTheory.waterfillCapacity
          (fun i ↦ D ^ 2 * gramian3x3Diag M η lam Δ_T D i) ρ)
      Filter.atTop
      (nhds (InformationTheory.waterfillCapacity (farFieldLimitVec3 M η lam) ρ)) :=
  tendsto_waterfillCapacity_of_tendsto (tendsto_mul_sq_gramian3x3Diag_atTop M η lam Δ_T)
    ⟨0, farFieldLimitCoeff_pos M hη hlam⟩ ρ

/-- Convergence of the canonical water-filling capacity of the rescaled $(3, 2)$ Gramian diagonal
vector $D^2 \lambda^{3 \times 2}(D)$ to the far-field limiting capacity as $D \to \infty$. -/
theorem tendsto_waterfillCapacity_mul_sq_gramian3x2Diag_atTop (M : ℕ) {η lam : ℝ}
    (hη : η ≠ 0) (hlam : lam ≠ 0) (Δ_T ρ : ℝ) :
    Filter.Tendsto
      (fun D : ℝ ↦
        InformationTheory.waterfillCapacity
          (fun i ↦ D ^ 2 * gramian3x2Diag M η lam Δ_T D i) ρ)
      Filter.atTop
      (nhds (InformationTheory.waterfillCapacity (farFieldLimitVec3 M η lam) ρ)) :=
  tendsto_waterfillCapacity_of_tendsto (tendsto_mul_sq_gramian3x2Diag_atTop M η lam Δ_T)
    ⟨0, farFieldLimitCoeff_pos M hη hlam⟩ ρ

/-- Convergence of the canonical water-filling capacity of the rescaled $(2, 2)$ Gramian diagonal
vector $D^2 \lambda^{2 \times 2}(D)$ to the far-field limiting capacity as $D \to \infty$. -/
theorem tendsto_waterfillCapacity_mul_sq_gramian2x2Diag_atTop (M : ℕ) {η lam : ℝ}
    (hη : η ≠ 0) (hlam : lam ≠ 0) (Δ_T ρ : ℝ) :
    Filter.Tendsto
      (fun D : ℝ ↦
        InformationTheory.waterfillCapacity
          (fun i ↦ D ^ 2 * gramian2x2Diag M η lam Δ_T D i) ρ)
      Filter.atTop
      (nhds (InformationTheory.waterfillCapacity (farFieldLimitVec2 M η lam) ρ)) :=
  tendsto_waterfillCapacity_of_tendsto (tendsto_mul_sq_gramian2x2Diag_atTop M η lam Δ_T)
    ⟨0, farFieldLimitCoeff_pos M hη hlam⟩ ρ

/-- Convergence of the canonical water-filling capacity of the rescaled Hermitian eigenvalues of
the $(3, 3)$ channel Gramian $\mathbf{W}^{3 \times 3}(D)$ to the far-field limiting capacity as
$D \to \infty$. -/
theorem tendsto_waterfillCapacity_mul_sq_channelGramian_three_three_atTop (M : ℕ) {η lam : ℝ}
    (hη : η ≠ 0) (hlam : lam ≠ 0) (Δ_T ρ : ℝ) :
    Filter.Tendsto
      (fun D : ℝ ↦
        InformationTheory.waterfillCapacity
          (fun i ↦ D ^ 2 *
            (channelGramian_isHermitian M 3 3 (le_refl 3) (le_refl 3) η lam Δ_T D).eigenvalues i)
          ρ)
      Filter.atTop
      (nhds (InformationTheory.waterfillCapacity (farFieldLimitVec3 M η lam) ρ)) := by
  refine (tendsto_waterfillCapacity_mul_sq_gramian3x3Diag_atTop M hη hlam Δ_T ρ).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with D hD
  obtain ⟨e, he⟩ := exists_equiv_eigenvalues_channelGramian_three_three M η lam Δ_T hD
  have hcomp :
      (fun i ↦ D ^ 2 *
        (channelGramian_isHermitian M 3 3 (le_refl 3) (le_refl 3) η lam Δ_T D).eigenvalues i) ∘
        e = fun i ↦ D ^ 2 * gramian3x3Diag M η lam Δ_T D i := by
    ext i
    simp only [Function.comp_apply, ← he]
  rw [← hcomp, waterfillCapacity_comp_equiv]

/-- Convergence of the canonical water-filling capacity of the rescaled Hermitian eigenvalues of
the $(3, 2)$ channel Gramian $\mathbf{W}^{3 \times 2}(D)$ to the far-field limiting capacity as
$D \to \infty$. -/
theorem tendsto_waterfillCapacity_mul_sq_channelGramian_three_two_atTop (M : ℕ) {η lam : ℝ}
    (hη : η ≠ 0) (hlam : lam ≠ 0) (Δ_T ρ : ℝ) :
    Filter.Tendsto
      (fun D : ℝ ↦
        InformationTheory.waterfillCapacity
          (fun i ↦ D ^ 2 *
            (channelGramian_isHermitian M 3 2 (le_refl 3) (by decide) η lam Δ_T D).eigenvalues i)
          ρ)
      Filter.atTop
      (nhds (InformationTheory.waterfillCapacity (farFieldLimitVec3 M η lam) ρ)) := by
  refine (tendsto_waterfillCapacity_mul_sq_gramian3x2Diag_atTop M hη hlam Δ_T ρ).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with D hD
  obtain ⟨e, he⟩ := exists_equiv_eigenvalues_channelGramian_three_two M η lam Δ_T hD
  have hcomp :
      (fun i ↦ D ^ 2 *
        (channelGramian_isHermitian M 3 2 (le_refl 3) (by decide) η lam Δ_T D).eigenvalues i) ∘
        e = fun i ↦ D ^ 2 * gramian3x2Diag M η lam Δ_T D i := by
    ext i
    simp only [Function.comp_apply, ← he]
  rw [← hcomp, waterfillCapacity_comp_equiv]

/-- Convergence of the canonical water-filling capacity of the rescaled Hermitian eigenvalues of
the $(2, 2)$ channel Gramian $\mathbf{W}^{2 \times 2}(D)$ to the far-field limiting capacity as
$D \to \infty$. -/
theorem tendsto_waterfillCapacity_mul_sq_channelGramian_two_two_atTop (M : ℕ) {η lam : ℝ}
    (hη : η ≠ 0) (hlam : lam ≠ 0) (Δ_T ρ : ℝ) :
    Filter.Tendsto
      (fun D : ℝ ↦
        InformationTheory.waterfillCapacity
          (fun i ↦ D ^ 2 *
            (channelGramian_isHermitian M 2 2 (by decide) (by decide) η lam Δ_T D).eigenvalues i)
          ρ)
      Filter.atTop
      (nhds (InformationTheory.waterfillCapacity (farFieldLimitVec2 M η lam) ρ)) := by
  refine (tendsto_waterfillCapacity_mul_sq_gramian2x2Diag_atTop M hη hlam Δ_T ρ).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with D hD
  obtain ⟨e, he⟩ := exists_equiv_eigenvalues_channelGramian_two_two M η lam Δ_T hD
  have hcomp :
      (fun i ↦ D ^ 2 *
        (channelGramian_isHermitian M 2 2 (by decide) (by decide) η lam Δ_T D).eigenvalues i) ∘
        e = fun i ↦ D ^ 2 * gramian2x2Diag M η lam Δ_T D i := by
    ext i
    simp only [Function.comp_apply, ← he]
  rw [← hcomp, waterfillCapacity_comp_equiv]

private lemma card_activeModes_eq_of_comp_equiv {k : ℕ} {f g : Fin k → ℝ} (e : Fin k ≃ Fin k)
    (he : f ∘ e = g) (ρ : ℝ) :
    (Finset.univ.filter (fun i : Fin k ↦
      0 < InformationTheory.waterfillPower
        (InformationTheory.waterfillLevel f ρ) (f i))).card =
      (Finset.univ.filter (fun i : Fin k ↦
        0 < InformationTheory.waterfillPower
          (InformationTheory.waterfillLevel g ρ) (g i))).card := by
  subst he
  symm
  rw [waterfillLevel_comp_equiv]
  refine Finset.card_bij (fun i _ ↦ e i) ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ hij
    exact e.injective hij
  · intro j hj
    refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using (Finset.mem_filter.mp hj).2

private lemma eventually_activeModes_eq_two_of_tendsto_farFieldLimitVec3
    {g : ℝ → Fin 3 → ℝ} (M : ℕ) {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hg : ∀ i : Fin 3,
      Filter.Tendsto (fun D : ℝ ↦ g D i) Filter.atTop (nhds (farFieldLimitVec3 M η lam i))) :
    ∀ᶠ D : ℝ in Filter.atTop,
      (Finset.univ.filter (fun i : Fin 3 ↦
        0 < InformationTheory.waterfillPower
          (InformationTheory.waterfillLevel (g D) ρ) (g D i))).card = 2 := by
  set c : ℝ := farFieldLimitCoeff M η lam
  have hc : 0 < c := farFieldLimitCoeff_pos M hη hlam
  set ν_lim : ℝ := c⁻¹ + ρ / 2
  set mid : ℝ := c⁻¹ + ρ / 4
  set B : ℝ := ν_lim + 1
  have hB : 0 < B := by
    have hcinv : 0 < c⁻¹ := inv_pos.mpr hc
    dsimp only [B, ν_lim]
    linarith
  have hν :
      Filter.Tendsto (fun D : ℝ ↦ InformationTheory.waterfillLevel (g D) ρ)
        Filter.atTop (nhds ν_lim) := by
    have hlim := tendsto_waterfillLevel_of_tendsto hg ⟨0, hc⟩ hρ
    rwa [waterfillLevel_farFieldLimitVec3 M hη hlam hρ] at hlim
  have hg0 : Filter.Tendsto (fun D : ℝ ↦ g D 0) Filter.atTop (nhds c) := by
    simpa [farFieldLimitVec3_zero] using hg 0
  have hg1 : Filter.Tendsto (fun D : ℝ ↦ g D 1) Filter.atTop (nhds c) := by
    simpa [farFieldLimitVec3_one] using hg 1
  have hg2 : Filter.Tendsto (fun D : ℝ ↦ g D 2) Filter.atTop (nhds 0) := by
    simpa [farFieldLimitVec3_two] using hg 2
  have h0_pos : ∀ᶠ D : ℝ in Filter.atTop, 0 < g D 0 := hg0.eventually (eventually_gt_nhds hc)
  have h1_pos : ∀ᶠ D : ℝ in Filter.atTop, 0 < g D 1 := hg1.eventually (eventually_gt_nhds hc)
  have h0_inv : ∀ᶠ D : ℝ in Filter.atTop, (g D 0)⁻¹ < mid :=
    (hg0.inv₀ hc.ne').eventually (eventually_lt_nhds (by dsimp only [mid]; linarith))
  have h1_inv : ∀ᶠ D : ℝ in Filter.atTop, (g D 1)⁻¹ < mid :=
    (hg1.inv₀ hc.ne').eventually (eventually_lt_nhds (by dsimp only [mid]; linarith))
  have hν_gt : ∀ᶠ D : ℝ in Filter.atTop, mid < InformationTheory.waterfillLevel (g D) ρ :=
    hν.eventually (eventually_gt_nhds (by dsimp only [mid, ν_lim]; linarith))
  have hν_lt : ∀ᶠ D : ℝ in Filter.atTop, InformationTheory.waterfillLevel (g D) ρ < B :=
    hν.eventually (eventually_lt_nhds (by dsimp only [B]; linarith))
  have h2_lt : ∀ᶠ D : ℝ in Filter.atTop, g D 2 < B⁻¹ :=
    hg2.eventually (eventually_lt_nhds (inv_pos.mpr hB))
  filter_upwards [h0_pos, h1_pos, h0_inv, h1_inv, hν_gt, hν_lt, h2_lt] with
    D h0p h1p h0i h1i hνg hνl h2l
  have hfilt :
      Finset.univ.filter (fun i : Fin 3 ↦
        0 < InformationTheory.waterfillPower
          (InformationTheory.waterfillLevel (g D) ρ) (g D i)) = {0, 1} := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, true_or, iff_true,
        InformationTheory.waterfillPower_pos_iff]
      exact ⟨h0p, h0i.trans hνg⟩
    · simp only [Fin.mk_one, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, or_true, iff_true,
        InformationTheory.waterfillPower_pos_iff]
      exact ⟨h1p, h1i.trans hνg⟩
    · simp only [Fin.reduceFinMk, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, iff_false,
        InformationTheory.waterfillPower_pos_iff, not_and_or, not_lt]
      by_cases h2p : 0 < g D 2
      · right
        have hB_lt : B < (g D 2)⁻¹ := (lt_inv_comm₀ hB h2p).mpr h2l
        exact (hνl.trans hB_lt).le
      · left
        exact le_of_not_gt h2p
  rw [hfilt]
  decide

/-- Far-field active water-filling mode collapse for the rescaled $(3, 3)$ Gramian diagonal:
at any fixed positive SNR $\rho > 0$, eventually as $D \to \infty$ exactly $2$ spatial modes
receive strictly positive water-filling power. -/
theorem eventually_activeModes_mul_sq_gramian3x3Diag_eq_two (M : ℕ) {η lam : ℝ}
    (hη : η ≠ 0) (hlam : lam ≠ 0) (Δ_T : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ D : ℝ in Filter.atTop,
      (Finset.univ.filter (fun i : Fin 3 ↦
        0 < InformationTheory.waterfillPower
          (InformationTheory.waterfillLevel
            (fun j ↦ D ^ 2 * gramian3x3Diag M η lam Δ_T D j) ρ)
          (D ^ 2 * gramian3x3Diag M η lam Δ_T D i))).card = 2 :=
  eventually_activeModes_eq_two_of_tendsto_farFieldLimitVec3 M hη hlam hρ
    (tendsto_mul_sq_gramian3x3Diag_atTop M η lam Δ_T)

/-- Far-field active water-filling mode collapse for the rescaled $(3, 2)$ Gramian diagonal:
at any fixed positive SNR $\rho > 0$, eventually as $D \to \infty$ exactly $2$ spatial modes
receive strictly positive water-filling power. -/
theorem eventually_activeModes_mul_sq_gramian3x2Diag_eq_two (M : ℕ) {η lam : ℝ}
    (hη : η ≠ 0) (hlam : lam ≠ 0) (Δ_T : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ D : ℝ in Filter.atTop,
      (Finset.univ.filter (fun i : Fin 3 ↦
        0 < InformationTheory.waterfillPower
          (InformationTheory.waterfillLevel
            (fun j ↦ D ^ 2 * gramian3x2Diag M η lam Δ_T D j) ρ)
          (D ^ 2 * gramian3x2Diag M η lam Δ_T D i))).card = 2 :=
  eventually_activeModes_eq_two_of_tendsto_farFieldLimitVec3 M hη hlam hρ
    (tendsto_mul_sq_gramian3x2Diag_atTop M η lam Δ_T)

/-- Far-field active water-filling mode collapse for the rescaled Hermitian eigenvalues of the
$(3, 3)$ channel Gramian $\mathbf{W}^{3 \times 3}(D)$: at any fixed positive SNR $\rho > 0$,
eventually as $D \to \infty$ exactly $2$ spatial modes receive strictly positive water-filling
power. -/
theorem eventually_activeModes_mul_sq_channelGramian_three_three_eq_two (M : ℕ) {η lam : ℝ}
    (hη : η ≠ 0) (hlam : lam ≠ 0) (Δ_T : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ D : ℝ in Filter.atTop,
      (Finset.univ.filter (fun i : Fin 3 ↦
        0 < InformationTheory.waterfillPower
          (InformationTheory.waterfillLevel
            (fun j ↦ D ^ 2 *
              (channelGramian_isHermitian M 3 3 (le_refl 3) (le_refl 3) η lam Δ_T D).eigenvalues j)
            ρ)
          (D ^ 2 *
            (channelGramian_isHermitian M 3 3 (le_refl 3) (le_refl 3) η lam Δ_T D).eigenvalues
              i))).card = 2 := by
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
    eventually_activeModes_mul_sq_gramian3x3Diag_eq_two M hη hlam Δ_T hρ] with D hD hcard
  obtain ⟨e, he⟩ := exists_equiv_eigenvalues_channelGramian_three_three M η lam Δ_T hD
  have hcomp :
      (fun j ↦ D ^ 2 *
        (channelGramian_isHermitian M 3 3 (le_refl 3) (le_refl 3) η lam Δ_T D).eigenvalues j) ∘
        e = fun j ↦ D ^ 2 * gramian3x3Diag M η lam Δ_T D j := by
    ext j
    simp only [Function.comp_apply, ← he]
  exact (card_activeModes_eq_of_comp_equiv e hcomp ρ).trans hcard

/-- Far-field active water-filling mode collapse for the rescaled Hermitian eigenvalues of the
$(3, 2)$ channel Gramian $\mathbf{W}^{3 \times 2}(D)$: at any fixed positive SNR $\rho > 0$,
eventually as $D \to \infty$ exactly $2$ spatial modes receive strictly positive water-filling
power. -/
theorem eventually_activeModes_mul_sq_channelGramian_three_two_eq_two (M : ℕ) {η lam : ℝ}
    (hη : η ≠ 0) (hlam : lam ≠ 0) (Δ_T : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ D : ℝ in Filter.atTop,
      (Finset.univ.filter (fun i : Fin 3 ↦
        0 < InformationTheory.waterfillPower
          (InformationTheory.waterfillLevel
            (fun j ↦ D ^ 2 *
              (channelGramian_isHermitian M 3 2 (le_refl 3) (by decide) η lam Δ_T D).eigenvalues j)
            ρ)
          (D ^ 2 *
            (channelGramian_isHermitian M 3 2 (le_refl 3) (by decide) η lam Δ_T D).eigenvalues
              i))).card = 2 := by
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
    eventually_activeModes_mul_sq_gramian3x2Diag_eq_two M hη hlam Δ_T hρ] with D hD hcard
  obtain ⟨e, he⟩ := exists_equiv_eigenvalues_channelGramian_three_two M η lam Δ_T hD
  have hcomp :
      (fun j ↦ D ^ 2 *
        (channelGramian_isHermitian M 3 2 (le_refl 3) (by decide) η lam Δ_T D).eigenvalues j) ∘
        e = fun j ↦ D ^ 2 * gramian3x2Diag M η lam Δ_T D j := by
    ext j
    simp only [Function.comp_apply, ← he]
  exact (card_activeModes_eq_of_comp_equiv e hcomp ρ).trans hcard

end Papers.arxiv_2311_18334

end

