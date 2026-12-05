module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumeng Zhang, Sundar Aditya, Bruno Clerckx,
   "Multi-functional OFDM Signal Design for Integrated Sensing, Communications, and Power
   Transfer", arXiv:2311.00104 (v1), https://arxiv.org/abs/2311.00104. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.GaussianQuadraticForm
public import Papers.arxiv_2311_00104.ChannelMatrices
public import Papers.arxiv_2311_00104.SignalModel

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FinCases
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Powering Second and Fourth Moments for Multi-functional OFDM ISCAP

This module formalizes the data-duration and cyclic-prefix (CP) powering metrics, their exact
expectation derivations (Appendices A and B), the total harvested power scaling formula, and
counterexamples documenting the noise and tilde-matrix discrepancies in
`RadComPow_double_column.tex` (§II-B and Appendices A–B).

## Main declarations

* `Papers.arxiv_2311_00104.zData2`, `zData4`, `zData4Tilde`, `zCP2`, `zCP4`, `zCP4Tilde`, `zDC`,
  plus `_def` unfolding lemmas and `zDC_data_shift`.
* `Papers.arxiv_2311_00104.ofdmVec_cov_eq_PMat`, `blockVec_fromBlocks_PMat`,
  `blockVec_fromBlocks_UMat`, `ofdm_integral_quad`, `ofdm_integral_quad_sq`.
* `Papers.arxiv_2311_00104.eq_mean_OFDM`, `eq_4th_mean_OFDM`, `eq_4th_mean2_OFDM` (Appendix A).
* `Papers.arxiv_2311_00104.eq_mean_CP`, `eq_mean4_CP`, `eq_4th_CP2` (Appendix B).
* `Papers.arxiv_2311_00104.eq_scaling_term1_eq_zDC` (total harvested power formula).
* `Papers.arxiv_2311_00104.eq_4th_mean_OFDM_typo_counterexample`,
  `eq_4th_mean2_OFDM_typo_A_counterexample`, `eq_mean4_CP_typo_counterexample`.

## Source correspondence

From `RadComPow_double_column.tex`:
* `eq_mean_OFDM`–`eq_4th_mean2_OFDM` & App. A: `zData2`, `zData4`, `zData4Tilde`,
  `eq_mean_OFDM`, `eq_4th_mean_OFDM`, `eq_4th_mean2_OFDM`.
* `eq_mean_CP`–`eq_4th_CP2` & App. B: `zCP2`, `zCP4`, `zCP4Tilde`, `blockVec_fromBlocks_PMat`,
  `eq_mean_CP`, `eq_mean4_CP`, `eq_4th_CP2`.
* `eq_scaling_term1`, `eq_z_DC_final`: `zDC`, `zDC_data_shift`, `eq_scaling_term1_eq_zDC`.

## Formalization notes

* `eq_4th_mean_OFDM`, `eq_4th_mean2_OFDM`, `eq_mean4_CP`, `eq_4th_CP2` print `6 σ^2 Tr(...) +
  3 σ^4` instead of `4 σ^2 Tr(...) + 2 σ^4` for CSCG noise `w ~ CN(0, σ^2)`.
* `eq_4th_mean2_OFDM` prints `Tr(A_n P)` instead of `Tr(\tilde{A}_n P)` in the noise cross term.
-/

public section
noncomputable section

namespace Papers.arxiv_2311_00104

open MeasureTheory Matrix Finset ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

/-! ### 1. Powering Metric Definitions and Periodicity Shift -/

section MetricDefs

/-- Second-order data-duration powering metric `z^{data, 2}_{DC, r}(P)`. -/
def zData2 (K : ℕ) {L : ℕ} (a : Fin L → ℂ) (σnP : ℝ) (r : ℕ)
    (P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) : ℝ :=
  (AData K a r * P).trace + σnP
/-- Definitional unfolding of `zData2`. -/
theorem zData2_def (K : ℕ) {L : ℕ} (a : Fin L → ℂ) (σnP : ℝ) (r : ℕ)
    (P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    zData2 K a σnP r P = (AData K a r * P).trace + σnP := by rfl

/-- Fourth-order data-duration powering metric `z^{data, 4}_{DC, r}(P, U)`. -/
def zData4 (K : ℕ) {L : ℕ} (a : Fin L → ℂ) (σnP : ℝ) (r : ℕ)
    (P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) : ℝ :=
  (AData K a r * P).trace ^ 2 + 4 * σnP * (AData K a r * P).trace +
    2 * (AData K a r * P * AData K a r * P).trace -
    2 * (AData K a r * U * AData K a r * U).trace + 2 * σnP ^ 2
/-- Definitional unfolding of `zData4`. -/
theorem zData4_def (K : ℕ) {L : ℕ} (a : Fin L → ℂ) (σnP : ℝ) (r : ℕ)
    (P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    zData4 K a σnP r P U = (AData K a r * P).trace ^ 2 +
      4 * σnP * (AData K a r * P).trace + 2 * (AData K a r * P * AData K a r * P).trace -
      2 * (AData K a r * U * AData K a r * U).trace + 2 * σnP ^ 2 := by rfl

/-- Half-sample tilde fourth-order data-duration metric `\tilde{z}^{data, 4}_{DC, r}(P, U)`. -/
def zData4Tilde (K : ℕ) {L : ℕ} (a : Fin L → ℂ) (σnP : ℝ) (r : ℕ)
    (P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) : ℝ :=
  zData4 K (aTildeVec a) σnP r P U
/-- Definitional unfolding of `zData4Tilde`. -/
theorem zData4Tilde_def (K : ℕ) {L : ℕ} (a : Fin L → ℂ) (σnP : ℝ) (r : ℕ)
    (P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    zData4Tilde K a σnP r P U = zData4 K (aTildeVec a) σnP r P U := by rfl

/-- Trace expansion of `zData4Tilde` in terms of `ADataTilde`. -/
theorem zData4Tilde_eq_trace (K : ℕ) {L : ℕ} (a : Fin L → ℂ) (σnP : ℝ) (r : ℕ)
    (P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    zData4Tilde K a σnP r P U = (ADataTilde K a r * P).trace ^ 2 +
      4 * σnP * (ADataTilde K a r * P).trace +
      2 * (ADataTilde K a r * P * ADataTilde K a r * P).trace -
      2 * (ADataTilde K a r * U * ADataTilde K a r * U).trace + 2 * σnP ^ 2 := by
  rw [zData4Tilde_def, zData4_def, ADataTilde_def]

/-- Second-order CP-duration powering metric `z^{CP, 2}_{DC, n}(P, U)`. -/
def zCP2 (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (σnP : ℝ) (n : ℕ)
    (P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) : ℝ :=
  (BCP K K_G a n * P + 2 • (DCP K K_G a n * U)).trace + σnP
/-- Definitional unfolding of `zCP2`. -/
theorem zCP2_def (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (σnP : ℝ) (n : ℕ)
    (P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    zCP2 K K_G a σnP n P U = (BCP K K_G a n * P + 2 • (DCP K K_G a n * U)).trace + σnP := by rfl

/-- Fourth-order CP-duration powering metric `z^{CP, 4}_{DC, n}(P, U)`. -/
def zCP4 (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (σnP : ℝ) (n : ℕ)
    (P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) : ℝ :=
  (BCP K K_G a n * P + 2 • (DCP K K_G a n * U)).trace ^ 2 +
    4 * σnP * (BCP K K_G a n * P + 2 • (DCP K K_G a n * U)).trace +
    2 * (BCP1 K K_G a n * P * BCP1 K K_G a n * P +
      BCP2 K K_G a n * P * BCP2 K K_G a n * P).trace +
    4 * (DCP K K_G a n * P * (DCP K K_G a n)ᵀ * P +
      DCP K K_G a n * U * DCP K K_G a n * U).trace +
    4 * (BCP1 K K_G a n * U * BCP2 K K_G a n * U +
      BCP1 K K_G a n * P * DCP K K_G a n * U).trace +
    4 * (BCP2 K K_G a n * P * (DCP K K_G a n)ᵀ * U +
      BCP1 K K_G a n * U * (DCP K K_G a n)ᵀ * P).trace +
    4 * (BCP2 K K_G a n * U * DCP K K_G a n * P).trace -
    2 * (ECP K K_G a n * U * (ECP K K_G a n)ᵀ * U).trace + 2 * σnP ^ 2
/-- Definitional unfolding of `zCP4`. -/
theorem zCP4_def (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (σnP : ℝ) (n : ℕ)
    (P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    zCP4 K K_G a σnP n P U = (BCP K K_G a n * P + 2 • (DCP K K_G a n * U)).trace ^ 2 +
      4 * σnP * (BCP K K_G a n * P + 2 • (DCP K K_G a n * U)).trace +
      2 * (BCP1 K K_G a n * P * BCP1 K K_G a n * P +
        BCP2 K K_G a n * P * BCP2 K K_G a n * P).trace +
      4 * (DCP K K_G a n * P * (DCP K K_G a n)ᵀ * P +
        DCP K K_G a n * U * DCP K K_G a n * U).trace +
      4 * (BCP1 K K_G a n * U * BCP2 K K_G a n * U +
        BCP1 K K_G a n * P * DCP K K_G a n * U).trace +
      4 * (BCP2 K K_G a n * P * (DCP K K_G a n)ᵀ * U +
        BCP1 K K_G a n * U * (DCP K K_G a n)ᵀ * P).trace +
      4 * (BCP2 K K_G a n * U * DCP K K_G a n * P).trace -
      2 * (ECP K K_G a n * U * (ECP K K_G a n)ᵀ * U).trace + 2 * σnP ^ 2 := by rfl

/-- Half-sample tilde fourth-order CP-duration metric `\tilde{z}^{CP, 4}_{DC, n}(P, U)`. -/
def zCP4Tilde (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (σnP : ℝ) (n : ℕ)
    (P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) : ℝ :=
  zCP4 K K_G (aTildeVec a) σnP n P U
/-- Definitional unfolding of `zCP4Tilde`. -/
theorem zCP4Tilde_def (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (σnP : ℝ) (n : ℕ)
    (P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    zCP4Tilde K K_G a σnP n P U = zCP4 K K_G (aTildeVec a) σnP n P U := by rfl

/-- Total powering objective `z_{DC}(P, U)` summing CP-duration and data-duration terms. -/
def zDC (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP : ℝ)
    (P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) : ℝ :=
  (∑ n ∈ Finset.range K_G, (k₂ * zCP2 K K_G a σnP n P U +
    (3 * k₄ / 4) * (zCP4 K K_G a σnP n P U + zCP4Tilde K K_G a σnP n P U))) +
  ∑ n ∈ Finset.Ico K_G (K + K_G), (k₂ * zData2 K a σnP (n - K_G) P +
    (3 * k₄ / 4) * (zData4 K a σnP (n - K_G) P U + zData4Tilde K a σnP (n - K_G) P U))
/-- Definitional unfolding of `zDC`. -/
theorem zDC_def (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP : ℝ)
    (P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    zDC K K_G a k₂ k₄ σnP P U = (∑ n ∈ Finset.range K_G, (k₂ * zCP2 K K_G a σnP n P U +
        (3 * k₄ / 4) * (zCP4 K K_G a σnP n P U + zCP4Tilde K K_G a σnP n P U))) +
      ∑ n ∈ Finset.Ico K_G (K + K_G), (k₂ * zData2 K a σnP (n - K_G) P + (3 * k₄ / 4) *
        (zData4 K a σnP (n - K_G) P U + zData4Tilde K a σnP (n - K_G) P U)) := by rfl

/-- Reindex the data-duration sum in `zDC` to `r : Fin K` via `sum_Ico_AData_shift` for `0 < K`. -/
theorem zDC_data_shift {K : ℕ} (hK : 0 < K) (K_G : ℕ) {L : ℕ} (a : Fin L → ℂ)
    (k₂ k₄ σnP : ℝ) (P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    zDC K K_G a k₂ k₄ σnP P U = (∑ n ∈ Finset.range K_G, (k₂ * zCP2 K K_G a σnP n P U +
        (3 * k₄ / 4) * (zCP4 K K_G a σnP n P U + zCP4Tilde K K_G a σnP n P U))) +
      ∑ r : Fin K, (k₂ * zData2 K a σnP r P +
        (3 * k₄ / 4) * (zData4 K a σnP r P U + zData4Tilde K a σnP r P U)) := by
  rw [zDC_def]; congr 1
  let f₂ : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ → ℝ := fun A ↦ (3 * k₄ / 4) *
    ((A * P).trace ^ 2 + 4 * σnP * (A * P).trace + 2 * (A * P * A * P).trace -
      2 * (A * U * A * U).trace + 2 * σnP ^ 2)
  let f₁ : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ → ℝ :=
    fun A ↦ k₂ * ((A * P).trace + σnP) + f₂ A
  have hsplit : ∀ r : ℕ, k₂ * zData2 K a σnP r P +
      (3 * k₄ / 4) * (zData4 K a σnP r P U + zData4Tilde K a σnP r P U) =
      f₁ (AData K a r) + f₂ (ADataTilde K a r) := fun r ↦ by
    simp only [f₁, f₂, zData2_def, zData4_def, zData4Tilde_eq_trace]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, (sum_Ico_AData_shift hK K_G a f₁).1,
    (sum_Ico_ADataTilde_shift hK K_G a f₂).1]

end MetricDefs

/-! ### 2. General Gaussian Quadratic Moments and Block Covariance Identities -/

section GeneralMoments

/-- Covariance / second-moment matrix of `complexToRealVec (X ω m)` equals `ofdmPMat`. -/
theorem ofdmVec_cov_eq_PMat {K : ℕ} (μR μI : Fin K → ℝ) (vR vI : Fin K → ℝ≥0) :
    Matrix.vecMulVec (ofdmMeanVec μR μI) (ofdmMeanVec μR μI) +
        Matrix.diagonal (fun i ↦ (ofdmVarVec vR vI i : ℝ)) =
      ofdmPMat μR μI vR vI := by
  rw [ofdmPMat_def, ofdmUMat_def, ofdmVarRealVec_def]

/-- Block form of the concatenated two-symbol covariance/second-moment matrix `[P U; U P]`. -/
theorem blockVec_fromBlocks_PMat {K : ℕ} (μR μI : Fin K → ℝ) (vR vI : Fin K → ℝ≥0) :
    let μ := ofdmMeanVec μR μI
    let v := ofdmVarRealVec vR vI
    Matrix.vecMulVec (Sum.elim μ μ) (Sum.elim μ μ) + Matrix.diagonal (Sum.elim v v) =
      Matrix.fromBlocks (ofdmPMat μR μI vR vI) (ofdmUMat μR μI)
        (ofdmUMat μR μI) (ofdmPMat μR μI vR vI) := by
  ext (i | i) (j | j) <;> simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Sum.elim_inl,
    Sum.elim_inr, Matrix.diagonal_apply, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr,
    Sum.inr_ne_inl, ↓reduceIte, add_zero, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, ofdmPMat_apply, ofdmUMat_apply]

/-- Block form of the concatenated two-symbol mean outer product `[U U; U U]`. -/
theorem blockVec_fromBlocks_UMat {K : ℕ} (μR μI : Fin K → ℝ) :
    let μ := ofdmMeanVec μR μI
    Matrix.vecMulVec (Sum.elim μ μ) (Sum.elim μ μ) =
      Matrix.fromBlocks (ofdmUMat μR μI) (ofdmUMat μR μI)
        (ofdmUMat μR μI) (ofdmUMat μR μI) := by
  ext (i | i) (j | j) <;> simp only [Matrix.vecMulVec_apply, Sum.elim_inl, Sum.elim_inr,
    fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, ofdmUMat_apply]

/-- Expectation of any real quadratic form `x_m^T A x_m` of an OFDM symbol equals `Tr(A P)`. -/
theorem ofdm_integral_quad {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M K : ℕ}
    {X : Ω → Fin M → Fin K → ℂ} {μR μI : Fin K → ℝ} {vR vI : Fin K → ℝ≥0}
    (hX : IsOfdmInput P X μR μI vR vI) (m : Fin M)
    (A : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    ∫ ω, complexToRealVec (X ω m) ⬝ᵥ (A *ᵥ complexToRealVec (X ω m)) ∂P =
      (A * ofdmPMat μR μI vR vI).trace := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rw [integral_dotProduct_mulVec_gaussian (hX.iIndep_symbol m) (hX.hasLaw_realCoord m) A,
    ofdmVec_cov_eq_PMat]

/-- Second moment of any symmetric quadratic form `(x_m^T A x_m)^2` of an OFDM symbol. -/
theorem ofdm_integral_quad_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M K : ℕ}
    {X : Ω → Fin M → Fin K → ℂ} {μR μI : Fin K → ℝ} {vR vI : Fin K → ℝ≥0}
    (hX : IsOfdmInput P X μR μI vR vI) (m : Fin M)
    {A : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ} (hA : A.IsSymm) :
    ∫ ω, (complexToRealVec (X ω m) ⬝ᵥ (A *ᵥ complexToRealVec (X ω m))) ^ 2 ∂P =
      (A * ofdmPMat μR μI vR vI).trace ^ 2 +
        2 * (A * ofdmPMat μR μI vR vI * A * ofdmPMat μR μI vR vI).trace -
        2 * (A * ofdmUMat μR μI * A * ofdmUMat μR μI).trace := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rw [integral_sq_dotProduct_mulVec_gaussian (hX.iIndep_symbol m) (hX.hasLaw_realCoord m) hA,
    ofdmVec_cov_eq_PMat, ofdmUMat_def]

private lemma memLp_realifiedLinear {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] {Z : Ω → ι → ℝ} {μ : ι → ℝ} {v : ι → ℝ≥0}
    (hLaw : ∀ i, HasLaw (fun ω ↦ Z ω i) (gaussianReal (μ i) (v i)) P) (cR cI : ι → ℝ) :
    MemLp (fun ω ↦ ((cR ⬝ᵥ Z ω : ℝ) : ℂ) + Complex.I * ((cI ⬝ᵥ Z ω : ℝ) : ℂ)) 4 P := by
  have hdot : ∀ c : ι → ℝ, MemLp (fun ω ↦ c ⬝ᵥ Z ω) 4 P := fun c ↦
    memLp_finsetSum Finset.univ fun i _ ↦
      ((hLaw i).memLp (memLp_id_gaussianReal' 4 (by simp))).const_mul (c i)
  exact (Complex.ofRealCLM.comp_memLp' (hdot cR)).add
    ((Complex.ofRealCLM.comp_memLp' (hdot cI)).const_mul Complex.I)

private lemma indepFun_realifiedLinear {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] {Z : Ω → ι → ℝ} {w : Ω → ℂ} (hind : IndepFun Z w P) (cR cI : ι → ℝ) :
    IndepFun (fun ω ↦ ((cR ⬝ᵥ Z ω : ℝ) : ℂ) + Complex.I * ((cI ⬝ᵥ Z ω : ℝ) : ℂ)) w P := by
  have hf : Measurable (fun x : ι → ℝ ↦
      ((cR ⬝ᵥ x : ℝ) : ℂ) + Complex.I * ((cI ⬝ᵥ x : ℝ) : ℂ)) := by
    refine Measurable.add (Complex.continuous_ofReal.measurable.comp ?_)
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp ?_))
    all_goals exact Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)
  exact hind.comp hf measurable_id

private lemma normSq_realifiedLinear {ι : Type*} [Fintype ι] (cR cI x : ι → ℝ) :
    ‖((cR ⬝ᵥ x : ℝ) : ℂ) + Complex.I * ((cI ⬝ᵥ x : ℝ) : ℂ)‖ ^ 2 =
      x ⬝ᵥ ((Matrix.vecMulVec cR cR + Matrix.vecMulVec cI cI) *ᵥ x) := by
  rw [Complex.sq_norm, Complex.normSq_apply, Matrix.add_mulVec, dotProduct_add,
    dotProduct_vecMulVec_mulVec, dotProduct_vecMulVec_mulVec]; simp

private lemma integral_normSq_realified_add_cscg {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] {Z : Ω → ι → ℝ} {μ : ι → ℝ} {v : ι → ℝ≥0}
    {w : Ω → ℂ} {vW : ℝ≥0} (hInd : iIndepFun (fun i ω ↦ Z ω i) P)
    (hLaw : ∀ i, HasLaw (fun ω ↦ Z ω i) (gaussianReal (μ i) (v i)) P)
    (hw : IsCSCG P w vW) (hind : IndepFun Z w P) (cR cI : ι → ℝ) :
    ∫ ω, ‖((cR ⬝ᵥ Z ω : ℝ) : ℂ) + Complex.I * ((cI ⬝ᵥ Z ω : ℝ) : ℂ) + w ω‖ ^ 2 ∂P =
      ((Matrix.vecMulVec cR cR + Matrix.vecMulVec cI cI) *
        (Matrix.vecMulVec μ μ + Matrix.diagonal (fun i ↦ (v i : ℝ)))).trace + (vW : ℝ) := by
  rw [isCSCG_def, isSymmComplexGaussian_def] at hw
  have : IsProbabilityMeasure P := hw.isProbabilityMeasure
  rw [integral_normSq_add_complexGaussian ((memLp_realifiedLinear hLaw cR cI).mono_exponent
    (by norm_num)) hw.hasLaw_re hw.hasLaw_im (indepFun_realifiedLinear hind cR cI)]
  simp_rw [normSq_realifiedLinear cR cI]; rw [integral_dotProduct_mulVec_gaussian hInd hLaw]

private lemma integral_normPowFour_realified_add_cscg {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] {Z : Ω → ι → ℝ} {μ : ι → ℝ} {v : ι → ℝ≥0}
    {w : Ω → ℂ} {vW : ℝ≥0} (hInd : iIndepFun (fun i ω ↦ Z ω i) P)
    (hLaw : ∀ i, HasLaw (fun ω ↦ Z ω i) (gaussianReal (μ i) (v i)) P)
    (hw : IsCSCG P w vW) (hind : IndepFun Z w P) (cR cI : ι → ℝ) :
    let A := Matrix.vecMulVec cR cR + Matrix.vecMulVec cI cI
    let PM := Matrix.vecMulVec μ μ + Matrix.diagonal (fun i ↦ (v i : ℝ))
    let UM := Matrix.vecMulVec μ μ
    ∫ ω, ‖((cR ⬝ᵥ Z ω : ℝ) : ℂ) + Complex.I * ((cI ⬝ᵥ Z ω : ℝ) : ℂ) + w ω‖ ^ 4 ∂P =
      (A * PM).trace ^ 2 + 4 * (vW : ℝ) * (A * PM).trace +
        2 * (A * PM * A * PM).trace - 2 * (A * UM * A * UM).trace + 2 * (vW : ℝ) ^ 2 := by
  intro A PM UM
  rw [isCSCG_def, isSymmComplexGaussian_def] at hw
  have : IsProbabilityMeasure P := hw.isProbabilityMeasure
  rw [integral_normPowFour_add_complexGaussian (memLp_realifiedLinear hLaw cR cI)
    hw.hasLaw_re hw.hasLaw_im (indepFun_realifiedLinear hind cR cI) hw.indep]
  have hpow4 : ∀ z : ℂ, ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 := fun z ↦ by ring
  simp_rw [hpow4, normSq_realifiedLinear cR cI]
  rw [integral_sq_dotProduct_mulVec_gaussian hInd hLaw (isSymm_vecMulVec_add_vecMulVec cR cI),
    integral_dotProduct_mulVec_gaussian hInd hLaw]
  dsimp only [A, PM, UM]; ring

end GeneralMoments

/-! ### 3. Appendix A: Data-Duration Second and Fourth Moment Theorems -/

section AppendixA

/-- Appendix A: Second-order expectation of data-duration Nyquist sample `y[n, m]`. -/
theorem eq_mean_OFDM {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K K_G M L m n : ℕ} {X : Ω → Fin M → Fin K → ℂ} {μR μI : Fin K → ℝ}
    {vR vI : Fin K → ℝ≥0} (a : Fin L → ℂ) (τ : Fin L → ℝ) {B : ℝ} {w : Ω → ℂ} {vW : ℝ≥0}
    (hX : IsOfdmInput P X μR μI vR vI) (hw : IsCSCG P w vW) (hm : m < M)
    (hind : IndepFun (fun ω ↦ complexToRealVec (X ω ⟨m, hm⟩)) w P)
    (hB : 0 < B) (hm1 : 1 ≤ m) (hn_lo : K_G ≤ n) (hn_hi : n < K + K_G)
    (hL : L ≤ K_G) (hKG : K_G ≤ K) (hτ : ∀ l : Fin L, B * τ l = (l : ℝ)) :
    ∫ ω, ‖yBaseband K K_G M (X ω) a τ B (((((K + K_G) * m + n : ℕ) : ℝ)) / B) (w ω)‖ ^ 2 ∂P =
      zData2 K a (vW : ℝ) (n - K_G) (ofdmPMat μR μI vR vI) := by
  have hy (ω : Ω) := eq_y_data (X ω) a τ (w ω) hB hm1 hm hn_lo hn_hi hL hKG hτ
  simp_rw [hy]
  rw [integral_normSq_realified_add_cscg (hX.iIndep_symbol ⟨m, hm⟩)
    (hX.hasLaw_realCoord ⟨m, hm⟩) hw hind, ← AData_def, ofdmVec_cov_eq_PMat, zData2_def]

/-- Appendix A: Fourth-order expectation of data-duration Nyquist sample `y[n, m]` (repaired
noise coefficients `4 * vW` and `2 * vW ^ 2`). -/
theorem eq_4th_mean_OFDM {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K K_G M L m n : ℕ} {X : Ω → Fin M → Fin K → ℂ} {μR μI : Fin K → ℝ}
    {vR vI : Fin K → ℝ≥0} (a : Fin L → ℂ) (τ : Fin L → ℝ) {B : ℝ} {w : Ω → ℂ} {vW : ℝ≥0}
    (hX : IsOfdmInput P X μR μI vR vI) (hw : IsCSCG P w vW) (hm : m < M)
    (hind : IndepFun (fun ω ↦ complexToRealVec (X ω ⟨m, hm⟩)) w P)
    (hB : 0 < B) (hm1 : 1 ≤ m) (hn_lo : K_G ≤ n) (hn_hi : n < K + K_G)
    (hL : L ≤ K_G) (hKG : K_G ≤ K) (hτ : ∀ l : Fin L, B * τ l = (l : ℝ)) :
    ∫ ω, ‖yBaseband K K_G M (X ω) a τ B (((((K + K_G) * m + n : ℕ) : ℝ)) / B) (w ω)‖ ^ 4 ∂P =
      zData4 K a (vW : ℝ) (n - K_G) (ofdmPMat μR μI vR vI) (ofdmUMat μR μI) := by
  have hy (ω : Ω) := eq_y_data (X ω) a τ (w ω) hB hm1 hm hn_lo hn_hi hL hKG hτ
  simp_rw [hy]
  rw [integral_normPowFour_realified_add_cscg (hX.iIndep_symbol ⟨m, hm⟩)
    (hX.hasLaw_realCoord ⟨m, hm⟩) hw hind, ofdmVec_cov_eq_PMat, ← ofdmUMat_def,
    ← AData_def, zData4_def]

/-- Appendix A: Fourth-order expectation of data-duration half-sample tilde signal
`\tilde{y}[n, m]` (repaired `\tilde{A}` and CSCG noise coefficients). -/
theorem eq_4th_mean2_OFDM {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K K_G M L m n : ℕ} {X : Ω → Fin M → Fin K → ℂ} {μR μI : Fin K → ℝ}
    {vR vI : Fin K → ℝ≥0} (a : Fin L → ℂ) {w : Ω → ℂ} {vW : ℝ≥0}
    (hX : IsOfdmInput P X μR μI vR vI) (hw : IsCSCG P w vW) (hm : m < M)
    (hind : IndepFun (fun ω ↦ complexToRealVec (X ω ⟨m, hm⟩)) w P)
    (hn_lo : K_G ≤ n) (hn_hi : n < K + K_G) (hL : L ≤ K_G) (hKG : K_G ≤ K) :
    ∫ ω, ‖(∑ j : Fin L, aTilde a j * xCP K K_G (X ω ⟨m, hm⟩) (n - j)) + w ω‖ ^ 4 ∂P =
      zData4Tilde K a (vW : ℝ) (n - K_G) (ofdmPMat μR μI vR vI) (ofdmUMat μR μI) := by
  have hy (ω : Ω) := eq_y_data_tilde (X ω) a (w ω) hm hn_lo hn_hi hL hKG
  simp_rw [hy]
  rw [integral_normPowFour_realified_add_cscg (hX.iIndep_symbol ⟨m, hm⟩)
    (hX.hasLaw_realCoord ⟨m, hm⟩) hw hind, aDataRTilde_def, aDataITilde_def, ← AData_def,
    ofdmVec_cov_eq_PMat, ← ofdmUMat_def, zData4Tilde_def, zData4_def]

end AppendixA

/-! ### 4. Appendix B: CP-Duration Second and Fourth Moment Theorems -/

section AppendixB

private lemma sum_elim_dotProduct {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (u₁ x₁ : ι₁ → ℝ) (u₂ x₂ : ι₂ → ℝ) :
    Sum.elim u₁ u₂ ⬝ᵥ Sum.elim x₁ x₂ = u₁ ⬝ᵥ x₁ + u₂ ⬝ᵥ x₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma indepFun_pair_to_sumElim {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f₁ : Ω → ι₁ → ℝ} {f₂ : Ω → ι₂ → ℝ} {w : Ω → ℂ}
    (hind : IndepFun (fun ω ↦ (f₁ ω, f₂ ω)) w P) :
    IndepFun (fun ω ↦ Sum.elim (f₁ ω) (f₂ ω)) w P := by
  have hg : Measurable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ Sum.elim p.1 p.2) :=
    measurable_pi_iff.mpr fun s ↦ by
      cases s with
      | inl i => exact (measurable_pi_apply i).comp measurable_fst
      | inr i => exact (measurable_pi_apply i).comp measurable_snd
  exact hind.comp hg measurable_id

private lemma ofdm_pair_iIndep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M K m : ℕ}
    {X : Ω → Fin M → Fin K → ℂ} {μR μI : Fin K → ℝ} {vR vI : Fin K → ℝ≥0}
    (hX : IsOfdmInput P X μR μI vR vI) (hm1 : 1 ≤ m) (hm : m < M) :
    iIndepFun (fun (s : (Fin 2 × Fin K) ⊕ (Fin 2 × Fin K)) ω ↦
      Sum.elim (complexToRealVec (X ω ⟨m, hm⟩))
        (complexToRealVec (X ω ⟨m - 1, by omega⟩)) s) P :=
  hX.iIndep_pair (by intro h; have := congrArg Fin.val h; simp only at this; omega)

private lemma ofdm_pair_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M K m : ℕ}
    {X : Ω → Fin M → Fin K → ℂ} {μR μI : Fin K → ℝ} {vR vI : Fin K → ℝ≥0}
    (hX : IsOfdmInput P X μR μI vR vI) (hm1 : 1 ≤ m) (hm : m < M)
    (s : (Fin 2 × Fin K) ⊕ (Fin 2 × Fin K)) :
    HasLaw (fun ω ↦ Sum.elim (complexToRealVec (X ω ⟨m, hm⟩))
        (complexToRealVec (X ω ⟨m - 1, by omega⟩)) s)
      (gaussianReal (Sum.elim (ofdmMeanVec μR μI) (ofdmMeanVec μR μI) s)
        (Sum.elim (ofdmVarVec vR vI) (ofdmVarVec vR vI) s)) P := by
  cases s with
  | inl i => exact hX.hasLaw_realCoord ⟨m, hm⟩ i
  | inr i => exact hX.hasLaw_realCoord ⟨m - 1, by omega⟩ i

private lemma sumElim_coe_ofdmVarVec {K : ℕ} (vR vI : Fin K → ℝ≥0) :
    (fun s ↦ ((Sum.elim (ofdmVarVec vR vI) (ofdmVarVec vR vI) s : ℝ≥0) : ℝ)) =
      Sum.elim (ofdmVarRealVec vR vI) (ofdmVarRealVec vR vI) :=
  funext fun s ↦ by cases s <;> simp [ofdmVarRealVec_apply]

/-- Appendix B: Second-order expectation of CP-duration Nyquist sample `y[n, m]`. -/
theorem eq_mean_CP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K K_G M L m n : ℕ} {X : Ω → Fin M → Fin K → ℂ} {μR μI : Fin K → ℝ}
    {vR vI : Fin K → ℝ≥0} (a : Fin L → ℂ) (τ : Fin L → ℝ) {B : ℝ} {w : Ω → ℂ} {vW : ℝ≥0}
    (hX : IsOfdmInput P X μR μI vR vI) (hw : IsCSCG P w vW) (hm1 : 1 ≤ m) (hm : m < M)
    (hind : IndepFun (fun ω ↦ (complexToRealVec (X ω ⟨m, hm⟩),
      complexToRealVec (X ω ⟨m - 1, by omega⟩))) w P)
    (hB : 0 < B) (hn : n < K_G) (hKG : K_G ≤ K) (hL : L ≤ K_G)
    (hτ : ∀ l : Fin L, B * τ l = (l : ℝ)) :
    ∫ ω, ‖yBaseband K K_G M (X ω) a τ B (((((K + K_G) * m + n : ℕ) : ℝ)) / B) (w ω)‖ ^ 2 ∂P =
      zCP2 K K_G a (vW : ℝ) n (ofdmPMat μR μI vR vI) (ofdmUMat μR μI) := by
  let cR := Sum.elim (bCP1R K K_G a n) (bCP2R K K_G a n)
  let cI := Sum.elim (bCP1I K K_G a n) (bCP2I K K_G a n)
  let Z : Ω → (Fin 2 × Fin K) ⊕ (Fin 2 × Fin K) → ℝ := fun ω ↦
    Sum.elim (complexToRealVec (X ω ⟨m, hm⟩)) (complexToRealVec (X ω ⟨m - 1, by omega⟩))
  have hy (ω : Ω) : yBaseband K K_G M (X ω) a τ B
      (((((K + K_G) * m + n : ℕ) : ℝ)) / B) (w ω) =
      ((cR ⬝ᵥ Z ω : ℝ) : ℂ) + Complex.I * ((cI ⬝ᵥ Z ω : ℝ) : ℂ) + w ω := by
    simp only [cR, cI, Z, sum_elim_dotProduct]
    exact eq_y_CP (X ω) a τ (w ω) hB hm1 hm hn hKG hL hτ
  simp_rw [hy]
  rw [integral_normSq_realified_add_cscg (ofdm_pair_iIndep hX hm1 hm)
    (ofdm_pair_hasLaw hX hm1 hm) hw (indepFun_pair_to_sumElim hind) cR cI,
    ← BPrime_eq_vecMulVec, sumElim_coe_ofdmVarVec, blockVec_fromBlocks_PMat,
    trace_BPrime_mul_blockP K K_G a n (ofdmUMat_isSymm μR μI), zCP2_def, trace_add, trace_smul,
    nsmul_eq_mul, Nat.cast_ofNat]

private lemma eq_mean4_CP_gen {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K K_G M L m n : ℕ} {X : Ω → Fin M → Fin K → ℂ} {μR μI : Fin K → ℝ}
    {vR vI : Fin K → ℝ≥0} (a : Fin L → ℂ) {w : Ω → ℂ} {vW : ℝ≥0}
    (hX : IsOfdmInput P X μR μI vR vI) (hw : IsCSCG P w vW) (hm1 : 1 ≤ m) (hm : m < M)
    (hind : IndepFun (fun ω ↦ (complexToRealVec (X ω ⟨m, hm⟩),
      complexToRealVec (X ω ⟨m - 1, by omega⟩))) w P) :
    let cR := Sum.elim (bCP1R K K_G a n) (bCP2R K K_G a n)
    let cI := Sum.elim (bCP1I K K_G a n) (bCP2I K K_G a n)
    let Z : Ω → (Fin 2 × Fin K) ⊕ (Fin 2 × Fin K) → ℝ := fun ω ↦
      Sum.elim (complexToRealVec (X ω ⟨m, hm⟩)) (complexToRealVec (X ω ⟨m - 1, by omega⟩))
    ∫ ω, ‖((cR ⬝ᵥ Z ω : ℝ) : ℂ) + Complex.I * ((cI ⬝ᵥ Z ω : ℝ) : ℂ) + w ω‖ ^ 4 ∂P =
      zCP4 K K_G a (vW : ℝ) n (ofdmPMat μR μI vR vI) (ofdmUMat μR μI) := by
  intro cR cI Z
  rw [integral_normPowFour_realified_add_cscg (ofdm_pair_iIndep hX hm1 hm)
    (ofdm_pair_hasLaw hX hm1 hm) hw (indepFun_pair_to_sumElim hind) cR cI,
    ← BPrime_eq_vecMulVec, sumElim_coe_ofdmVarVec, blockVec_fromBlocks_PMat,
    blockVec_fromBlocks_UMat, trace_BPrime_mul_blockP K K_G a n (ofdmUMat_isSymm μR μI),
    trace_BPrime_blockP K K_G a n (ofdmPMat μR μI vR vI) (ofdmUMat_isSymm μR μI),
    trace_BPrime_blockU K K_G a n (ofdmUMat μR μI), zCP4_def]
  simp only [trace_add, trace_smul]; simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring

/-- Appendix B: Fourth-order expectation of CP-duration Nyquist sample `y[n, m]` (repaired
CSCG noise coefficients `4 * vW` and `2 * vW ^ 2`). -/
theorem eq_mean4_CP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K K_G M L m n : ℕ} {X : Ω → Fin M → Fin K → ℂ} {μR μI : Fin K → ℝ}
    {vR vI : Fin K → ℝ≥0} (a : Fin L → ℂ) (τ : Fin L → ℝ) {B : ℝ} {w : Ω → ℂ} {vW : ℝ≥0}
    (hX : IsOfdmInput P X μR μI vR vI) (hw : IsCSCG P w vW) (hm1 : 1 ≤ m) (hm : m < M)
    (hind : IndepFun (fun ω ↦ (complexToRealVec (X ω ⟨m, hm⟩),
      complexToRealVec (X ω ⟨m - 1, by omega⟩))) w P)
    (hB : 0 < B) (hn : n < K_G) (hKG : K_G ≤ K) (hL : L ≤ K_G)
    (hτ : ∀ l : Fin L, B * τ l = (l : ℝ)) :
    ∫ ω, ‖yBaseband K K_G M (X ω) a τ B (((((K + K_G) * m + n : ℕ) : ℝ)) / B) (w ω)‖ ^ 4 ∂P =
      zCP4 K K_G a (vW : ℝ) n (ofdmPMat μR μI vR vI) (ofdmUMat μR μI) := by
  have hy (ω : Ω) := eq_y_CP (X ω) a τ (w ω) hB hm1 hm hn hKG hL hτ
  simp only [← sum_elim_dotProduct] at hy; simp_rw [hy]
  exact eq_mean4_CP_gen a hX hw hm1 hm hind

/-- Appendix B: Fourth-order expectation of CP-duration half-sample tilde signal
`\tilde{y}[n, m]` (repaired CSCG noise coefficients `4 * vW` and `2 * vW ^ 2`). -/
theorem eq_4th_CP2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K K_G M L m n : ℕ} {X : Ω → Fin M → Fin K → ℂ} {μR μI : Fin K → ℝ}
    {vR vI : Fin K → ℝ≥0} (a : Fin L → ℂ) {w : Ω → ℂ} {vW : ℝ≥0}
    (hX : IsOfdmInput P X μR μI vR vI) (hw : IsCSCG P w vW) (hm1 : 1 ≤ m) (hm : m < M)
    (hind : IndepFun (fun ω ↦ (complexToRealVec (X ω ⟨m, hm⟩),
      complexToRealVec (X ω ⟨m - 1, by omega⟩))) w P)
    (hn : n < K_G) (hKG : K_G ≤ K) (hL : L ≤ K_G) :
    ∫ ω, ‖(∑ j : Fin L, aTilde a j *
        if _h : (j : ℕ) ≤ n then xCP K K_G (X ω ⟨m, hm⟩) (n - j)
        else xCP K K_G (X ω ⟨m - 1, by omega⟩) (K + K_G + n - j)) + w ω‖ ^ 4 ∂P =
      zCP4Tilde K K_G a (vW : ℝ) n (ofdmPMat μR μI vR vI) (ofdmUMat μR μI) := by
  have hy (ω : Ω) := eq_y_CP_tilde (X ω) a (w ω) hm1 hm hn hKG hL
  simp only [bCP1RTilde_def, bCP2RTilde_def, bCP1ITilde_def, bCP2ITilde_def,
    ← sum_elim_dotProduct] at hy
  simp_rw [hy, zCP4Tilde_def]; exact eq_mean4_CP_gen (aTildeVec a) hX hw hm1 hm hind

end AppendixB

/-! ### 5. Total Harvested Power Scaling Formula -/

section TotalPower

/-- Exact equality between the sampled total powering expectation (`eq_scaling_term1`) and the
closed-form matrix metric `zDC` (`eq_z_DC_final`). -/
theorem eq_scaling_term1_eq_zDC {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K K_G M L : ℕ} {XExt : Ω → Fin (M + 1) → Fin K → ℂ}
    {μR μI : Fin K → ℝ} {vR vI : Fin K → ℝ≥0}
    (a : Fin L → ℂ) (τ : Fin L → ℝ) {B k₂ k₄ : ℝ} {vW : ℝ≥0}
    (w wTilde : Ω → Fin M → Fin (K + K_G) → ℂ)
    (hM : 1 ≤ M) (hB : 0 < B) (hKG : K_G ≤ K) (hL : L ≤ K_G)
    (hτ : ∀ l : Fin L, B * τ l = (l : ℝ))
    (hX : IsOfdmInput P XExt μR μI vR vI)
    (hw : ∀ m n, IsCSCG P (fun ω ↦ w ω m n) vW)
    (hwTilde : ∀ m n, IsCSCG P (fun ω ↦ wTilde ω m n) vW)
    (hind : ∀ m n, IndepFun (fun ω ↦ (complexToRealVec (XExt ω m.succ),
      complexToRealVec (XExt ω m.castSucc))) (fun ω ↦ w ω m n) P)
    (hindTilde : ∀ m n, IndepFun (fun ω ↦ (complexToRealVec (XExt ω m.succ),
      complexToRealVec (XExt ω m.castSucc))) (fun ω ↦ wTilde ω m n) P) :
    let yExt : Ω → Fin M → Fin (K + K_G) → ℂ := fun ω m n ↦
      yBaseband K K_G (M + 1) (XExt ω) a τ B
        (((((K + K_G) * (m.succ : ℕ) + (n : ℕ) : ℕ) : ℝ)) / B) (w ω m n)
    let yTildeExt : Ω → Fin M → Fin (K + K_G) → ℂ := fun ω m n ↦
      (∑ j : Fin L, aTilde a j *
        if _h : (j : ℕ) ≤ (n : ℕ) then xCP K K_G (XExt ω m.succ) ((n : ℕ) - j)
        else xCP K K_G (XExt ω m.castSucc) (K + K_G + (n : ℕ) - j)) + wTilde ω m n
    (M : ℝ)⁻¹ * ∑ m : Fin M, ∑ n : Fin (K + K_G),
      (k₂ * ∫ ω, ‖yExt ω m n‖ ^ 2 ∂P +
        (3 * k₄ / 4) * (∫ ω, ‖yExt ω m n‖ ^ 4 ∂P + ∫ ω, ‖yTildeExt ω m n‖ ^ 4 ∂P)) =
      zDC K K_G a k₂ k₄ (vW : ℝ) (ofdmPMat μR μI vR vI) (ofdmUMat μR μI) := by
  intro yExt yTildeExt
  let PMat := ofdmPMat μR μI vR vI; let UMat := ofdmUMat μR μI
  let g : ℕ → ℝ := fun n ↦ if n < K_G then
      k₂ * zCP2 K K_G a (vW : ℝ) n PMat UMat + (3 * k₄ / 4) *
        (zCP4 K K_G a (vW : ℝ) n PMat UMat + zCP4Tilde K K_G a (vW : ℝ) n PMat UMat)
    else k₂ * zData2 K a (vW : ℝ) (n - K_G) PMat + (3 * k₄ / 4) *
      (zData4 K a (vW : ℝ) (n - K_G) PMat UMat + zData4Tilde K a (vW : ℝ) (n - K_G) PMat UMat)
  have hterm : ∀ (m : Fin M) (n : Fin (K + K_G)),
      k₂ * ∫ ω, ‖yExt ω m n‖ ^ 2 ∂P +
        (3 * k₄ / 4) * (∫ ω, ‖yExt ω m n‖ ^ 4 ∂P + ∫ ω, ‖yTildeExt ω m n‖ ^ 4 ∂P) = g (n : ℕ) := by
    intro m n
    have hm1 : 1 ≤ (m.succ : ℕ) := Nat.succ_pos _
    have hm_lt : (m.succ : ℕ) < M + 1 := m.succ.isLt
    have h_succ : ∀ h, (⟨(m.succ : ℕ), h⟩ : Fin (M + 1)) = m.succ := fun _ ↦ Fin.eta _ _
    have h_pred : ∀ h, (⟨(m.succ : ℕ) - 1, h⟩ : Fin (M + 1)) = m.castSucc :=
      fun _ ↦ Fin.ext (Nat.succ_sub_one _)
    have hind_cp : IndepFun (fun ω ↦ (complexToRealVec (XExt ω ⟨(m.succ : ℕ), hm_lt⟩),
        complexToRealVec (XExt ω ⟨(m.succ : ℕ) - 1, by omega⟩))) (fun ω ↦ w ω m n) P := by
      simpa only [h_succ, h_pred] using hind m n
    have hindT_cp : IndepFun (fun ω ↦ (complexToRealVec (XExt ω ⟨(m.succ : ℕ), hm_lt⟩),
        complexToRealVec (XExt ω ⟨(m.succ : ℕ) - 1, by omega⟩))) (fun ω ↦ wTilde ω m n) P := by
      simpa only [h_succ, h_pred] using hindTilde m n
    dsimp only [g]; split_ifs with hn
    · have h2 := eq_mean_CP a τ hX (hw m n) hm1 hm_lt hind_cp hB hn hKG hL hτ
      have h4 := eq_mean4_CP a τ hX (hw m n) hm1 hm_lt hind_cp hB hn hKG hL hτ
      have h4t := eq_4th_CP2 a hX (hwTilde m n) hm1 hm_lt hindT_cp hn hKG hL
      simp only [h_succ, h_pred] at h4t; dsimp only [yExt, yTildeExt, PMat, UMat]; rw [h2, h4, h4t]
    · have hn_lo : K_G ≤ (n : ℕ) := Nat.le_of_not_lt hn
      have hind_data : IndepFun (fun ω ↦ complexToRealVec (XExt ω ⟨(m.succ : ℕ), hm_lt⟩))
          (fun ω ↦ w ω m n) P := hind_cp.comp measurable_fst measurable_id
      have hindT_data : IndepFun (fun ω ↦ complexToRealVec (XExt ω ⟨(m.succ : ℕ), hm_lt⟩))
          (fun ω ↦ wTilde ω m n) P := hindT_cp.comp measurable_fst measurable_id
      have h2 := eq_mean_OFDM a τ hX (hw m n) hm_lt hind_data hB hm1 hn_lo n.isLt hL hKG hτ
      have h4 := eq_4th_mean_OFDM a τ hX (hw m n) hm_lt hind_data hB hm1 hn_lo n.isLt hL hKG hτ
      have h4t := eq_4th_mean2_OFDM a hX (hwTilde m n) hm_lt hindT_data hn_lo n.isLt hL hKG
      simp only [h_succ] at h4t
      have htilde_eq (ω : Ω) : yTildeExt ω m n =
          (∑ j : Fin L, aTilde a j * xCP K K_G (XExt ω m.succ) ((n : ℕ) - j)) +
            wTilde ω m n := by
        dsimp only [yTildeExt]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
          split_ifs with hj
          · rfl
          · exact absurd (le_trans (lt_of_lt_of_le j.isLt hL).le hn_lo) hj
      simp_rw [htilde_eq]; dsimp only [yExt, PMat, UMat]; rw [h2, h4, h4t]
  have hsum_n : (∑ n : Fin (K + K_G), g (n : ℕ)) = zDC K K_G a k₂ k₄ (vW : ℝ) PMat UMat := by
    rw [Fin.sum_univ_eq_sum_range g, ← Finset.sum_range_add_sum_Ico g (Nat.le_add_left K_G K),
      zDC_def]
    congr 1
    · exact Finset.sum_congr rfl fun n hn ↦ by
        dsimp only [g]; split_ifs with h
        · rfl
        · exact absurd (Finset.mem_range.mp hn) h
    · exact Finset.sum_congr rfl fun n hn ↦ by
        dsimp only [g]; split_ifs with h
        · exact absurd h (Nat.not_lt.mpr (Finset.mem_Ico.mp hn).1)
        · rfl
  simp_rw [hterm, hsum_n, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]

private lemma measure_prod_preimage_fst {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂] (s : Set Ω₁) :
    (P₁.prod P₂) (Prod.fst ⁻¹' s) = P₁ s := by
  rw [show Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set Ω₂) by ext ⟨_, _⟩; simp,
    Measure.prod_prod, measure_univ, mul_one]

private lemma measure_prod_preimage_snd {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (t : Set Ω₂) :
    (P₁.prod P₂) (Prod.snd ⁻¹' t) = P₂ t := by
  rw [show Prod.snd ⁻¹' t = (Set.univ : Set Ω₁) ×ˢ t by ext ⟨_, _⟩; simp,
    Measure.prod_prod, measure_univ, one_mul]

private lemma indepFun_comp_fst_snd {Ω₁ Ω₂ α β : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α] [MeasurableSpace β] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
    (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂] (f : Ω₁ → α) (g : Ω₂ → β) :
    IndepFun (fun ω : Ω₁ × Ω₂ ↦ f ω.1) (fun ω : Ω₁ × Ω₂ ↦ g ω.2) (P₁.prod P₂) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  have hint : (fun ω : Ω₁ × Ω₂ ↦ f ω.1) ⁻¹' s ∩ (fun ω : Ω₁ × Ω₂ ↦ g ω.2) ⁻¹' t =
      (f ⁻¹' s) ×ˢ (g ⁻¹' t) := by ext ⟨_, _⟩; simp
  rw [hint, Measure.prod_prod]
  change P₁ (f ⁻¹' s) * P₂ (g ⁻¹' t) =
    (P₁.prod P₂) (Prod.fst ⁻¹' (f ⁻¹' s)) * (P₁.prod P₂) (Prod.snd ⁻¹' (g ⁻¹' t))
  rw [measure_prod_preimage_fst, measure_prod_preimage_snd]

private lemma hasLaw_comp_fst {Ω₁ Ω₂ α : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {f : Ω₁ → α} {ν : Measure α} (h : HasLaw f ν P₁) :
    HasLaw (fun ω : Ω₁ × Ω₂ ↦ f ω.1) ν (P₁.prod P₂) := by
  have hm : AEMeasurable (fun ω : Ω₁ × Ω₂ ↦ f ω.1) (P₁.prod P₂) :=
    h.aemeasurable.comp_quasiMeasurePreserving
      MeasureTheory.measurePreserving_fst.quasiMeasurePreserving
  refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply_of_aemeasurable hm hs, ← h.map_eq,
    Measure.map_apply_of_aemeasurable h.aemeasurable hs]
  exact measure_prod_preimage_fst P₁ P₂ (f ⁻¹' s)

private lemma hasLaw_comp_snd {Ω₁ Ω₂ α : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₂] {f : Ω₂ → α} {ν : Measure α} (h : HasLaw f ν P₂) :
    HasLaw (fun ω : Ω₁ × Ω₂ ↦ f ω.2) ν (P₁.prod P₂) := by
  have hm : AEMeasurable (fun ω : Ω₁ × Ω₂ ↦ f ω.2) (P₁.prod P₂) :=
    h.aemeasurable.comp_quasiMeasurePreserving
      MeasureTheory.measurePreserving_snd.quasiMeasurePreserving
  refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply_of_aemeasurable hm hs, ← h.map_eq,
    Measure.map_apply_of_aemeasurable h.aemeasurable hs]
  exact measure_prod_preimage_snd P₁ P₂ (f ⁻¹' s)

private lemma indepFun_comp_fst_fst {Ω₁ Ω₂ α β : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α] [MeasurableSpace β] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₂] {f : Ω₁ → α} {g : Ω₁ → β} (h : IndepFun f g P₁) :
    IndepFun (fun ω : Ω₁ × Ω₂ ↦ f ω.1) (fun ω : Ω₁ × Ω₂ ↦ g ω.1) (P₁.prod P₂) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro s t hs ht
  change (P₁.prod P₂) (Prod.fst ⁻¹' (f ⁻¹' s ∩ g ⁻¹' t)) =
    (P₁.prod P₂) (Prod.fst ⁻¹' (f ⁻¹' s)) * (P₁.prod P₂) (Prod.fst ⁻¹' (g ⁻¹' t))
  rw [measure_prod_preimage_fst, measure_prod_preimage_fst, measure_prod_preimage_fst]
  exact h s t hs ht

private lemma indepFun_comp_snd_snd {Ω₁ Ω₂ α β : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α] [MeasurableSpace β] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂] {f : Ω₂ → α} {g : Ω₂ → β} (h : IndepFun f g P₂) :
    IndepFun (fun ω : Ω₁ × Ω₂ ↦ f ω.2) (fun ω : Ω₁ × Ω₂ ↦ g ω.2) (P₁.prod P₂) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro s t hs ht
  change (P₁.prod P₂) (Prod.snd ⁻¹' (f ⁻¹' s ∩ g ⁻¹' t)) =
    (P₁.prod P₂) (Prod.snd ⁻¹' (f ⁻¹' s)) * (P₁.prod P₂) (Prod.snd ⁻¹' (g ⁻¹' t))
  rw [measure_prod_preimage_snd, measure_prod_preimage_snd, measure_prod_preimage_snd]
  exact h s t hs ht

private lemma iIndepFun_comp_fst {Ω₁ Ω₂ ι α : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {f : ι → Ω₁ → α} (h : iIndepFun f P₁) :
    iIndepFun (fun i (ω : Ω₁ × Ω₂) ↦ f i ω.1) (P₁.prod P₂) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro S sets hsets
  have hL : (⋂ i ∈ S, (fun ω : Ω₁ × Ω₂ ↦ f i ω.1) ⁻¹' sets i) =
      Prod.fst ⁻¹' (⋂ i ∈ S, f i ⁻¹' sets i) := by ext ⟨_, _⟩; simp
  rw [hL, measure_prod_preimage_fst]
  have hR : ∀ i ∈ S,
      (P₁.prod P₂) ((fun ω : Ω₁ × Ω₂ ↦ f i ω.1) ⁻¹' sets i) = P₁ (f i ⁻¹' sets i) :=
    fun i _ ↦ measure_prod_preimage_fst P₁ P₂ (f i ⁻¹' sets i)
  rw [Finset.prod_congr rfl hR]
  exact h S hsets

/-- Unconditional non-degenerate joint-hypothesis witness for `eq_scaling_term1_eq_zDC`
(`K = 2, K_G = 1, M = 2, L = 1`, asymmetric nonzero means `μR = ![1, 0], μI = ![0, 1]`, strictly
positive variances `vR = ![1, 2], vI = ![2, 1], vW = 1`, `B = 1`). -/
theorem eq_scaling_term1_eq_zDC_joint_nonvacuity :
    let K : ℕ := 2; let K_G : ℕ := 1; let M : ℕ := 2; let L : ℕ := 1
    let τ : Fin L → ℝ := ![0]; let B : ℝ := 1
    let μR : Fin K → ℝ := ![1, 0]; let μI : Fin K → ℝ := ![0, 1]
    let vR : Fin K → ℝ≥0 := ![1, 2]; let vI : Fin K → ℝ≥0 := ![2, 1]; let vW : ℝ≥0 := 1
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (XExt : Ω → Fin (M + 1) → Fin K → ℂ)
      (w wTilde : Ω → Fin M → Fin (K + K_G) → ℂ),
      IsProbabilityMeasure P ∧ 1 ≤ M ∧ 0 < B ∧ K_G ≤ K ∧ L ≤ K_G ∧
      μR ≠ μI ∧ (∀ k, 0 < vR k) ∧ (∀ k, 0 < vI k) ∧ 0 < vW ∧
      (∀ l : Fin L, B * τ l = (l : ℝ)) ∧
      IsOfdmInput P XExt μR μI vR vI ∧
      (∀ m n, IsCSCG P (fun ω ↦ w ω m n) vW) ∧
      (∀ m n, IsCSCG P (fun ω ↦ wTilde ω m n) vW) ∧
      (∀ m n, IndepFun (fun ω ↦ (complexToRealVec (XExt ω m.succ),
        complexToRealVec (XExt ω m.castSucc))) (fun ω ↦ w ω m n) P) ∧
      (∀ m n, IndepFun (fun ω ↦ (complexToRealVec (XExt ω m.succ),
        complexToRealVec (XExt ω m.castSucc))) (fun ω ↦ wTilde ω m n) P) := by
  intro K K_G M L τ B μR μI vR vI vW
  obtain ⟨ΩX, instX, PX, X₀, hPX, hX₀⟩ := exists_isOfdmInput (M + 1) K μR μI vR vI
  obtain ⟨ΩW, instW, PW, w₀, hPW, hw₀⟩ := exists_isCSCG vW
  have hM : 1 ≤ M := by omega
  have hB : 0 < B := by norm_num [B]
  have hKG : K_G ≤ K := by omega
  have hL : L ≤ K_G := by omega
  have hne : μR ≠ μI := fun h ↦ by have := congrFun h 0; norm_num [μR, μI] at this
  have hvR : ∀ k : Fin K, 0 < vR k := fun k ↦ by fin_cases k <;> norm_num [vR]
  have hvI : ∀ k : Fin K, 0 < vI k := fun k ↦ by fin_cases k <;> norm_num [vI]
  have hvW : 0 < vW := by norm_num [vW]
  have hτ : ∀ l : Fin L, B * τ l = (l : ℝ) := fun l ↦ by fin_cases l; simp [B, τ]
  have hX : IsOfdmInput (PX.prod PW) (fun ω : ΩX × ΩW ↦ X₀ ω.1) μR μI vR vI :=
    ⟨fun m k ↦ ⟨hasLaw_comp_fst (hX₀.isComplexGaussian m k).hasLaw_re,
      hasLaw_comp_fst (hX₀.isComplexGaussian m k).hasLaw_im,
      indepFun_comp_fst_fst (hX₀.isComplexGaussian m k).indep⟩,
      iIndepFun_comp_fst hX₀.iIndep⟩
  have hw : ∀ (m : Fin M) (n : Fin (K + K_G)),
      IsCSCG (PX.prod PW) (fun ω : ΩX × ΩW ↦ w₀ ω.2) vW := fun _ _ ↦ by
    rw [isCSCG_def, isSymmComplexGaussian_def] at hw₀ ⊢
    exact ⟨hasLaw_comp_snd hw₀.hasLaw_re, hasLaw_comp_snd hw₀.hasLaw_im,
      indepFun_comp_snd_snd hw₀.indep⟩
  have hind : ∀ (m : Fin M) (n : Fin (K + K_G)),
      IndepFun (fun ω : ΩX × ΩW ↦ (complexToRealVec (X₀ ω.1 m.succ),
        complexToRealVec (X₀ ω.1 m.castSucc))) (fun ω : ΩX × ΩW ↦ w₀ ω.2) (PX.prod PW) :=
    fun m _ ↦ indepFun_comp_fst_snd PX PW
      (fun x ↦ (complexToRealVec (X₀ x m.succ), complexToRealVec (X₀ x m.castSucc))) w₀
  exact ⟨ΩX × ΩW, inferInstance, PX.prod PW, fun ω ↦ X₀ ω.1, fun ω _ _ ↦ w₀ ω.2,
    fun ω _ _ ↦ w₀ ω.2, inferInstance, hM, hB, hKG, hL, hne, hvR, hvI, hvW, hτ,
    hX, hw, hw, hind, hind⟩

end TotalPower

/-! ### 6. Source Discrepancy Counterexamples -/

section Counterexamples

private lemma prod_gaussian_cscg (vW : ℝ≥0) :
    let P : Measure (ℝ × ℝ) := (gaussianReal 0 (vW / 2)).prod (gaussianReal 0 (vW / 2))
    let w : ℝ × ℝ → ℂ := fun p ↦ ⟨p.1, p.2⟩
    IsProbabilityMeasure P ∧ IsCSCG P w vW := by
  intro P w
  have : IsProbabilityMeasure P := inferInstance
  have hre : HasLaw (fun p : ℝ × ℝ ↦ (w p).re) (gaussianReal 0 (vW / 2)) P :=
    MeasureTheory.measurePreserving_fst.hasLaw
  have him : HasLaw (fun p : ℝ × ℝ ↦ (w p).im) (gaussianReal 0 (vW / 2)) P :=
    MeasureTheory.measurePreserving_snd.hasLaw
  have hcg : IsComplexGaussian P w 0 0 (vW / 2) (vW / 2) :=
    ⟨hre, him, (indepFun_iff_hasLaw_prodMk_prod hre him).mpr HasLaw.id⟩
  rw [isCSCG_def, isSymmComplexGaussian_def]; exact ⟨this, hcg⟩

private lemma det_isOfdmInput {M : ℕ} (μR μI : Fin 1 → ℝ) (vW : ℝ≥0) :
    let P : Measure (ℝ × ℝ) := (gaussianReal 0 (vW / 2)).prod (gaussianReal 0 (vW / 2))
    let X : (ℝ × ℝ) → Fin M → Fin 1 → ℂ := fun _ _ _ ↦ (μR 0 : ℂ) + Complex.I * (μI 0 : ℂ)
    IsOfdmInput P X μR μI 0 0 := by
  intro P X
  have : IsProbabilityMeasure P := inferInstance
  have hre (m : Fin M) (k : Fin 1) :
      HasLaw (fun ω : ℝ × ℝ ↦ (X ω m k).re) (gaussianReal (μR k) 0) P := by
    have hk := Subsingleton.elim k 0; subst hk
    have hconst : (fun ω : ℝ × ℝ ↦ (X ω m 0).re) = fun _ ↦ μR 0 := by ext; simp [X]
    rw [hconst, gaussianReal_zero_var]; exact ⟨measurable_const.aemeasurable, by simp⟩
  have him (m : Fin M) (k : Fin 1) :
      HasLaw (fun ω : ℝ × ℝ ↦ (X ω m k).im) (gaussianReal (μI k) 0) P := by
    have hk := Subsingleton.elim k 0; subst hk
    have hconst : (fun ω : ℝ × ℝ ↦ (X ω m 0).im) = fun _ ↦ μI 0 := by ext; simp [X]
    rw [hconst, gaussianReal_zero_var]; exact ⟨measurable_const.aemeasurable, by simp⟩
  have hind : iIndepFun (fun (p : Fin M × Fin 2 × Fin 1) (ω : ℝ × ℝ) ↦
      complexToRealVec (X ω p.1) p.2) P := by
    let c : Fin M × Fin 2 × Fin 1 → ℝ := fun p ↦ complexToRealVec (X (0, 0) p.1) p.2
    change iIndepFun (fun p (_ : ℝ × ℝ) ↦ c p) P
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets _
    by_cases h : ∀ s ∈ S, c s ∈ sets s
    · have hinter : ⋂ s ∈ S, (fun _ : ℝ × ℝ ↦ c s) ⁻¹' sets s = Set.univ := by
        ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]
        exact fun s hs ↦ h s hs
      rw [hinter, measure_univ, Finset.prod_eq_one fun s hs ↦ by
        rw [Set.preimage_const_of_mem (h s hs), measure_univ]]
    · push Not at h; obtain ⟨s₀, hs₀, hns₀⟩ := h
      have hinter : ⋂ s ∈ S, (fun _ : ℝ × ℝ ↦ c s) ⁻¹' sets s = ∅ := by
        ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false,
          not_forall]; exact ⟨s₀, hs₀, hns₀⟩
      have h0 : (fun _ : ℝ × ℝ ↦ c s₀) ⁻¹' sets s₀ = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ ↦ hns₀
      rw [hinter, measure_empty, Finset.prod_eq_zero hs₀ (by rw [h0, measure_empty])]
  exact ⟨fun m k ↦ ⟨hre m k, him m k, indepFun_const_left _ _⟩, hind⟩

private lemma trace_rank2_mul_vecMulVec {ι : Type*} [Fintype ι] (u v μ : ι → ℝ) :
    ((Matrix.vecMulVec u u + Matrix.vecMulVec v v) * Matrix.vecMulVec μ μ).trace =
      (u ⬝ᵥ μ) ^ 2 + (v ⬝ᵥ μ) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.add_apply,
    Matrix.vecMulVec_apply, add_mul, Finset.sum_add_distrib, dotProduct, sq]
  simp only [Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> rw [Finset.sum_comm] <;>
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma trace_AData_one (a : Fin 1 → ℂ) :
    (AData 1 a 0 * ofdmUMat ![1] ![0]).trace = Complex.normSq (hFreq 1 a 0) := by
  have hm : ofdmMeanVec (![1] : Fin 1 → ℝ) ![0] = complexToRealVec ![1] := by
    ext ⟨j, k⟩; fin_cases j <;> simp [ofdmMeanVec_apply, complexToRealVec_apply]
  rw [AData_def, ofdmUMat_def, trace_rank2_mul_vecMulVec, hm, aDataR_def, aDataI_def,
    cRealPart_dotProduct_complexToRealVec, cImagPart_dotProduct_complexToRealVec]
  simp [fRow_def, Complex.normSq_apply, sq]

private lemma zero_ofdm_mats (K : ℕ) :
    ofdmPMat (0 : Fin K → ℝ) 0 0 0 = 0 ∧ ofdmUMat (0 : Fin K → ℝ) 0 = 0 := by
  constructor <;> ext i j <;>
    simp [ofdmPMat_apply, ofdmUMat_apply, ofdmMeanVec_apply, ofdmVarRealVec_apply]

/-- Counterexample showing `eq_4th_mean_OFDM`'s printed `6 σ^2 Tr + 3 σ^4` fails for CSCG noise,
both at `X = 0` (`2 ≠ 3`) and at deterministic nonzero `μ = ![1, 0]` (`7 ≠ 10`). -/
theorem eq_4th_mean_OFDM_typo_counterexample :
    let K : ℕ := 1; let K_G : ℕ := 1; let M : ℕ := 2; let L : ℕ := 1
    let a : Fin L → ℂ := ![1]; let τ : Fin L → ℝ := ![0]; let B : ℝ := 1; let vW : ℝ≥0 := 1
    let P : Measure (ℝ × ℝ) := (gaussianReal 0 (vW / 2)).prod (gaussianReal 0 (vW / 2))
    let w : ℝ × ℝ → ℂ := fun p ↦ ⟨p.1, p.2⟩
    let X0 : (ℝ × ℝ) → Fin M → Fin K → ℂ := fun _ _ _ ↦ 0
    let X1 : (ℝ × ℝ) → Fin M → Fin K → ℂ := fun _ _ _ ↦ 1
    let y0 := fun ω ↦ yBaseband K K_G M (X0 ω) a τ B ((((K + K_G) * 1 + 1 : ℕ) : ℝ) / B) (w ω)
    let y1 := fun ω ↦ yBaseband K K_G M (X1 ω) a τ B ((((K + K_G) * 1 + 1 : ℕ) : ℝ) / B) (w ω)
    let P0 := ofdmPMat (0 : Fin K → ℝ) 0 0 0
    let U0 := ofdmUMat (0 : Fin K → ℝ) 0
    let P1 := ofdmPMat (![1] : Fin K → ℝ) ![0] 0 0
    let U1 := ofdmUMat (![1] : Fin K → ℝ) ![0]
    let zPaper (Pm Um : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :=
      (AData K a 0 * Pm).trace ^ 2 + 6 * (vW : ℝ) * (AData K a 0 * Pm).trace +
        2 * (AData K a 0 * Pm * AData K a 0 * Pm).trace -
        2 * (AData K a 0 * Um * AData K a 0 * Um).trace + 3 * (vW : ℝ) ^ 2
    IsProbabilityMeasure P ∧ IsCSCG P w vW ∧
      (∫ ω, ‖y0 ω‖ ^ 4 ∂P = 2 ∧ zPaper P0 U0 = 3 ∧ ∫ ω, ‖y0 ω‖ ^ 4 ∂P ≠ zPaper P0 U0) ∧
      (∫ ω, ‖y1 ω‖ ^ 4 ∂P = 7 ∧ zPaper P1 U1 = 10 ∧ ∫ ω, ‖y1 ω‖ ^ 4 ∂P ≠ zPaper P1 U1) := by
  intro K K_G M L a τ B vW P w X0 X1 y0 y1 P0 U0 P1 U1 zPaper
  obtain ⟨hP, hw⟩ := prod_gaussian_cscg vW
  have hX0 : IsOfdmInput P X0 0 0 0 0 := by simpa [X0, P, vW] using det_isOfdmInput (M := M) 0 0 1
  have hX1 : IsOfdmInput P X1 ![1] ![0] 0 0 := by
    simpa [X1, P, vW] using det_isOfdmInput (M := M) ![1] ![0] 1
  have hind0 : IndepFun (fun ω ↦ complexToRealVec (X0 ω ⟨1, by omega⟩)) w P :=
    indepFun_const_left (complexToRealVec (fun _ ↦ (0 : ℂ))) w
  have hind1 : IndepFun (fun ω ↦ complexToRealVec (X1 ω ⟨1, by omega⟩)) w P :=
    indepFun_const_left (complexToRealVec (fun _ ↦ (1 : ℂ))) w
  have hm0 := eq_4th_mean_OFDM (K := K) (K_G := K_G) (n := 1) a τ hX0 hw (by omega) hind0
    one_pos le_rfl le_rfl (by omega) le_rfl le_rfl fun l ↦ by fin_cases l; simp [τ]
  have hm1 := eq_4th_mean_OFDM (K := K) (K_G := K_G) (n := 1) a τ hX1 hw (by omega) hind1
    one_pos le_rfl le_rfl (by omega) le_rfl le_rfl fun l ↦ by fin_cases l; simp [τ]
  have hPU0 : P0 = 0 ∧ U0 = 0 := zero_ofdm_mats K
  have hPU1 : P1 = U1 := by ext i j; simp [P1, U1, ofdmPMat_apply, ofdmVarRealVec_apply]
  have ha : hFreq 1 a 0 = 1 := by rw [hFreq_eq_sum (K := 1) (L := 1) le_rfl a 0]; simp [a]
  have htr1 : (AData K a 0 * U1).trace = 1 := by
    dsimp only [K, U1]; rw [trace_AData_one, ha]; norm_num
  have hy0_eq : ∫ ω, ‖y0 ω‖ ^ 4 ∂P = 2 := by
    rw [show y0 = _ from rfl, hm0]; dsimp only [K_G, P0, U0] at hPU0 ⊢
    rw [zData4_def, Nat.sub_self, hPU0.1, hPU0.2]; simp [vW]
  have hz0_eq : zPaper P0 U0 = 3 := by simp [zPaper, hPU0.1, hPU0.2, vW]
  have hy1_eq : ∫ ω, ‖y1 ω‖ ^ 4 ∂P = 7 := by
    rw [show y1 = _ from rfl, hm1]; dsimp only [K, K_G, P1, U1] at hPU1 htr1 ⊢
    rw [zData4_def, Nat.sub_self, hPU1, htr1]; norm_num [vW]
  have hz1_eq : zPaper P1 U1 = 10 := by
    simp only [zPaper, hPU1, htr1, vW, NNReal.coe_one]; norm_num
  exact ⟨hP, hw, ⟨hy0_eq, hz0_eq, by norm_num [hy0_eq, hz0_eq]⟩,
    ⟨hy1_eq, hz1_eq, by norm_num [hy1_eq, hz1_eq]⟩⟩

/-- Counterexample showing `eq_4th_mean2_OFDM`'s printed `A_n` (instead of `\tilde{A}_n`) and
`6, 3` noise coefficients fail at `K = 1, K_G = 1, L = 1, a = ![1], μ = ![1, 0], vW = 1`. -/
theorem eq_4th_mean2_OFDM_typo_A_counterexample :
    let K : ℕ := 1; let L : ℕ := 1; let a : Fin L → ℂ := ![1]; let vW : ℝ≥0 := 1
    let P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ := ofdmPMat ![1] ![0] 0 0
    let U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ := ofdmUMat ![1] ![0]
    let zPaperA :=
      (ADataTilde K a 0 * P).trace ^ 2 + 6 * (vW : ℝ) * (AData K a 0 * P).trace +
        2 * (ADataTilde K a 0 * P * ADataTilde K a 0 * P).trace -
        2 * (ADataTilde K a 0 * U * ADataTilde K a 0 * U).trace + 3 * (vW : ℝ) ^ 2
    let zHalfTypoA :=
      (ADataTilde K a 0 * P).trace ^ 2 + 4 * (vW : ℝ) * (AData K a 0 * P).trace +
        2 * (ADataTilde K a 0 * P * ADataTilde K a 0 * P).trace -
        2 * (ADataTilde K a 0 * U * ADataTilde K a 0 * U).trace + 2 * (vW : ℝ) ^ 2
    ADataTilde K a 0 ≠ AData K a 0 ∧
      4 * (vW : ℝ) * (ADataTilde K a 0 * P).trace ≠ 4 * (vW : ℝ) * (AData K a 0 * P).trace ∧
      4 * (vW : ℝ) * (ADataTilde K a 0 * P).trace ≠ 6 * (vW : ℝ) * (AData K a 0 * P).trace ∧
      zData4Tilde K a (vW : ℝ) 0 P U ≠ zPaperA ∧
      zData4Tilde K a (vW : ℝ) 0 P U ≠ zHalfTypoA := by
  intro K L a vW P U zPaperA zHalfTypoA
  have hsinc : sincPi (2⁻¹ : ℝ) = 2 / Real.pi := by
    rw [sincPi_def, Real.sinc_of_ne_zero (by positivity),
      show Real.pi * (2⁻¹ : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]; ring
  have ha : hFreq K a 0 = 1 := by rw [hFreq_eq_sum (K := K) (L := L) le_rfl a 0]; simp [K, L, a]
  have hat : hFreq K (aTildeVec a) 0 = ((2 / Real.pi : ℝ) : ℂ) := by
    rw [hFreq_eq_sum (K := K) (L := L) le_rfl (aTildeVec a) 0]
    simp [K, L, a, aTildeVec_apply, aTilde_def, hsinc]
  have hPU : P = U := by ext i j; simp [P, U, ofdmPMat_apply, ofdmVarRealVec_apply]
  have htrA : (AData K a 0 * P).trace = 1 := by
    rw [hPU]; dsimp only [K, U]; rw [trace_AData_one, ha]; norm_num
  have htrAT : (ADataTilde K a 0 * P).trace = (2 / Real.pi) ^ 2 := by
    rw [hPU, ADataTilde_def]; dsimp only [K, U]
    rw [trace_AData_one, hat, Complex.normSq_ofReal, sq]
  have hlt : (2 / Real.pi) ^ 2 < 1 := by
    have h1 : 2 / Real.pi < 1 := (div_lt_one (by positivity)).mpr (by linarith [Real.pi_gt_three])
    nlinarith [show (0 : ℝ) ≤ 2 / Real.pi by positivity]
  have hne_mat : ADataTilde K a 0 ≠ AData K a 0 := fun h ↦ by
    have ht := congrArg (fun M ↦ (M * P).trace) h; rw [htrAT, htrA] at ht; linarith
  refine ⟨hne_mat, ?_, ?_, ?_, ?_⟩ <;>
    (try (rw [zData4Tilde_eq_trace]; dsimp only [zPaperA, zHalfTypoA])) <;>
    (rw [htrAT, htrA]; try rw [hPU]) <;> simp only [vW, NNReal.coe_one] <;> intro h <;> linarith

/-- Counterexample showing `eq_mean4_CP`'s printed `3 * σ^4` noise term fails at
`X = 0` (`2 ≠ 3`). -/
theorem eq_mean4_CP_typo_counterexample :
    let K : ℕ := 1; let K_G : ℕ := 1; let M : ℕ := 2; let L : ℕ := 1
    let a : Fin L → ℂ := ![1]; let τ : Fin L → ℝ := ![0]; let B : ℝ := 1; let vW : ℝ≥0 := 1
    let P : Measure (ℝ × ℝ) := (gaussianReal 0 (vW / 2)).prod (gaussianReal 0 (vW / 2))
    let w : ℝ × ℝ → ℂ := fun p ↦ ⟨p.1, p.2⟩
    let X0 : (ℝ × ℝ) → Fin M → Fin K → ℂ := fun _ _ _ ↦ 0
    let yCP := fun ω ↦ yBaseband K K_G M (X0 ω) a τ B ((((K + K_G) * 1 + 0 : ℕ) : ℝ) / B) (w ω)
    let P0 := ofdmPMat (0 : Fin K → ℝ) 0 0 0
    let U0 := ofdmUMat (0 : Fin K → ℝ) 0
    let zCP4Paper := zCP4 K K_G a (vW : ℝ) 0 P0 U0 +
      2 * (vW : ℝ) * (BCP K K_G a 0 * P0 + 2 • (DCP K K_G a 0 * U0)).trace + (vW : ℝ) ^ 2
    IsProbabilityMeasure P ∧ IsCSCG P w vW ∧
      ∫ ω, ‖yCP ω‖ ^ 4 ∂P = 2 ∧ zCP4Paper = 3 ∧ ∫ ω, ‖yCP ω‖ ^ 4 ∂P ≠ zCP4Paper := by
  intro K K_G M L a τ B vW P w X0 yCP P0 U0 zCP4Paper
  obtain ⟨hP, hw⟩ := prod_gaussian_cscg vW
  have hX0 : IsOfdmInput P X0 0 0 0 0 := by simpa [X0, P, vW] using det_isOfdmInput (M := M) 0 0 1
  have hind0 : IndepFun (fun ω ↦ (complexToRealVec (X0 ω ⟨1, by omega⟩),
      complexToRealVec (X0 ω ⟨1 - 1, by omega⟩))) w P :=
    indepFun_const_left (complexToRealVec (fun _ ↦ (0 : ℂ)),
      complexToRealVec (fun _ ↦ (0 : ℂ))) w
  have hm := eq_mean4_CP (K := K) (K_G := K_G) (n := 0) a τ hX0 hw le_rfl (by omega) hind0
    one_pos (by omega) le_rfl le_rfl fun l ↦ by fin_cases l; simp [τ]
  have hPU0 : P0 = 0 ∧ U0 = 0 := zero_ofdm_mats K
  have hy_eq : ∫ ω, ‖yCP ω‖ ^ 4 ∂P = 2 := by
    rw [show yCP = _ from rfl, hm]; dsimp only [P0, U0] at hPU0 ⊢
    rw [zCP4_def, hPU0.1, hPU0.2]; simp [vW]
  have hz_eq : zCP4Paper = 3 := by simp [zCP4Paper, hPU0.1, hPU0.2, zCP4_def, vW]; norm_num
  exact ⟨hP, hw, hy_eq, hz_eq, by norm_num [hy_eq, hz_eq]⟩

end Counterexamples

end Papers.arxiv_2311_00104
