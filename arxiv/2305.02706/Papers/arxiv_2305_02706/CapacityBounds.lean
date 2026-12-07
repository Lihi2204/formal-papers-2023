module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun-Feng Lo, Yen-Chi Lee, Min-Hsiu Hsieh,
   "Capacity Bounds for Vertically-Drifted First Arrival Position Channels under a Covariance
   Constraint", arXiv:2305.02706 (v4), https://arxiv.org/abs/2305.02706v4. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.BhatiaDavis
public import Papers.arxiv_2305_02706.ChannelCapacity
public import Papers.arxiv_2305_02706.WeakStability

/-!
# Capacity Bounds for 3D VDFAP Channels under a Covariance Constraint

Formalization of the capacity lower and upper bounds of Section 4 (including Section 4.A and
Section 4.B) of:
Yun-Feng Lo, Yen-Chi Lee, and Min-Hsiu Hsieh, *"Capacity Bounds for Vertically-Drifted First
Arrival Position Channels under a Covariance Constraint"*, `arXiv:2305.02706v4`.

Canonical eigenvalue and Loewner order results (`Matrix.IsHermitian.minEigenvalue`,
`Matrix.PosDef.minEigenvalue_pos`, `Matrix.IsHermitian.minEigenvalue_smul_one_le`) are imported
from `PaperLib.Analysis.Matrix.BhatiaDavis`, and the capacity definitions and moment/MI bridge
are imported from `Papers.arxiv_2305_02706.ChannelCapacity`.

## Main declarations

- **VDFAP input feasibility**:
  - `Papers.arxiv_2305_02706.vdfapSecondMoment_le_of_le_mul_minEigenvalue`,
    `Papers.arxiv_2305_02706.isAdmissibleVDFAPInput_vdfapMeasure`,
    `Papers.arxiv_2305_02706.isAdmissibleVDFAPDensityInput_vdfapDensity`: feasibility chain
    $\mathbb{E}[\boldsymbol{X}\boldsymbol{X}^\intercal] = (\lambda' / |u|)\,\mathbb{I}_2 \preceq
    \sigma_{\min}(\Sigma)\,\mathbb{I}_2 \preceq \Sigma$ for $0 < \lambda' \le
    |u|\sigma_{\min}(\Sigma)$ via canonical `Matrix.IsHermitian.minEigenvalue`.
- **Section 4.B — Gaussian maximum-entropy upper bound**:
  - `Papers.arxiv_2305_02706.vdfapCapacityGaussianUpperBound`,
    `Papers.arxiv_2305_02706.vdfapCapacityUpperBound`,
    `Papers.arxiv_2305_02706.multivariateDiffEntropy_gaussian_vdfapOutputBound`,
    `Papers.arxiv_2305_02706.coe_vdfapCapacityGaussianUpperBound_eq_multivariateDiffEntropy_sub`,
    `Papers.arxiv_2305_02706.vdfapCapacityGaussianUpperBound_eq_vdfapCapacityUpperBound`:
    bivariate Gaussian differential entropy evaluation, intermediate Gaussian-minus-VDFAP bound,
    and closed-form capacity upper bound.
  - `Papers.arxiv_2305_02706.multivariateDiffEntropy_conv_vdfapMeasure_le`,
    `Papers.arxiv_2305_02706.vdfapMutualInfoEReal_le_vdfapCapacityGaussianUpperBound`,
    `Papers.arxiv_2305_02706.vdfapMutualInfoEReal_le_vdfapCapacityUpperBound`,
    `Papers.arxiv_2305_02706.vdfapMutualInfo_le_vdfapCapacityGaussianUpperBound`,
    `Papers.arxiv_2305_02706.vdfapMutualInfo_le_vdfapCapacityUpperBound`,
    `Papers.arxiv_2305_02706.vdfapCapacity3D_le_vdfapCapacityGaussianUpperBound`,
    `Papers.arxiv_2305_02706.vdfapCapacity3D_le_vdfapCapacityUpperBound`,
    `Papers.arxiv_2305_02706.vdfapCapacity3DDensity_le_vdfapCapacityGaussianUpperBound`,
    `Papers.arxiv_2305_02706.vdfapCapacity3DDensity_le_vdfapCapacityUpperBound`: pointwise and
    capacity-level Gaussian maximum-entropy upper bounds for both `vdfapCapacity3D` and
    `vdfapCapacity3DDensity`.
- **Section 4.A — Weak-stability capacity lower bound**:
  - `Papers.arxiv_2305_02706.vdfapCapacityLowerBound`,
    `Papers.arxiv_2305_02706.vdfapAuxH0_sub_eq_vdfapCapacityLowerBound`,
    `Papers.arxiv_2305_02706.vdfapMutualInfoEReal_vdfapMeasure`,
    `Papers.arxiv_2305_02706.vdfapMutualInfo_vdfapMeasure`: closed-form lower bound and weak
    stability evaluation.
  - `Papers.arxiv_2305_02706.vdfapCapacity3DDensity_le_vdfapCapacity3D`,
    `Papers.arxiv_2305_02706.vdfapAuxH0_sub_le_vdfapCapacity3DDensity`,
    `Papers.arxiv_2305_02706.vdfapAuxH0_sub_le_vdfapCapacity3D`,
    `Papers.arxiv_2305_02706.sSup_vdfapAuxH0_sub_le_vdfapCapacity3DDensity`,
    `Papers.arxiv_2305_02706.sSup_vdfapAuxH0_sub_le_vdfapCapacity3D`,
    `Papers.arxiv_2305_02706.sSup_vdfapAuxH0_sub_eq`,
    `Papers.arxiv_2305_02706.vdfapAuxH0_sub_minEigenvalue_le_vdfapCapacity3DDensity`,
    `Papers.arxiv_2305_02706.vdfapAuxH0_sub_minEigenvalue_le_vdfapCapacity3D`,
    `Papers.arxiv_2305_02706.vdfapCapacityLowerBound_le_vdfapCapacity3DDensity`,
    `Papers.arxiv_2305_02706.vdfapCapacityLowerBound_le_vdfapCapacity3D`,
    `Papers.arxiv_2305_02706.vdfapCapacityLowerBound_pos`,
    `Papers.arxiv_2305_02706.vdfapCapacity3DDensity_pos`,
    `Papers.arxiv_2305_02706.vdfapCapacity3D_pos`: weak-stability supremum optimization, strict
    positivity, two-sided sandwich theorems (`vdfapCapacity3DDensity_bounds`,
    `vdfapCapacity3D_bounds`), and concrete unit witness (`vdfapCapacity3D_witness_unit`).
-/

public section

noncomputable section

open Filter InformationTheory Matrix MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal MatrixOrder NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2305_02706

/-! ### Section 4.A: VDFAP input feasibility via `Matrix.IsHermitian.minEigenvalue` -/

private lemma smul_one_le_smul_one_of_le {n : Type*} [DecidableEq n]
    {a b : ℝ} (hab : a ≤ b) :
    a • (1 : Matrix n n ℝ) ≤ b • (1 : Matrix n n ℝ) := by
  rw [Matrix.le_iff, ← sub_smul]
  exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hab)

/-- VDFAP second-moment feasibility bound from Section 4.A: if
$\boldsymbol{X} \sim \mathrm{VDFAP}^{(2)}(u, \lambda')$ with $u \ne 0$, $0 < \lambda'$,
$\Sigma \succ 0$, and $\lambda' \le |u| \sigma_{\min}(\Sigma)$, then
$$\mathbb{E}[\boldsymbol{X}\boldsymbol{X}^\intercal] = \frac{\lambda'}{|u|}\,\mathbb{I}_2 \preceq
\sigma_{\min}(\Sigma)\,\mathbb{I}_2 \preceq \Sigma.$$ -/
theorem vdfapSecondMoment_le_of_le_mul_minEigenvalue {u lam' : ℝ}
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hu : u ≠ 0) (hlam' : 0 < lam') (hS : S.PosDef)
    (hle : lam' ≤ |u| * hS.isHermitian.minEigenvalue) :
    ProbabilityTheory.secondMomentMatrix (vdfapMeasure 2 u lam') id ≤ S := by
  rw [secondMomentMatrix_vdfapMeasure 2 hu hlam']
  have hdiv : lam' / |u| ≤ hS.isHermitian.minEigenvalue :=
    (div_le_iff₀ (abs_pos.mpr hu)).mpr (by linarith)
  exact (smul_one_le_smul_one_of_le hdiv).trans hS.isHermitian.minEigenvalue_smul_one_le

/-- Every VDFAP input measure $\mathrm{VDFAP}^{(2)}(u, \lambda')$ with $u \ne 0$,
$0 < \lambda' \le |u|\sigma_{\min}(\Sigma)$, and $\Sigma \succ 0$ is admissible for the covariance
constraint $\mathbb{E}[\boldsymbol{X}\boldsymbol{X}^\intercal] \preceq \Sigma$ (Section 4.A). -/
theorem isAdmissibleVDFAPInput_vdfapMeasure {u lam' : ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hu : u ≠ 0) (hlam' : 0 < lam') (hS : S.PosDef)
    (hle : lam' ≤ |u| * hS.isHermitian.minEigenvalue) :
    IsAdmissibleVDFAPInput 2 S (vdfapMeasure 2 u lam') := by
  rw [isAdmissibleVDFAPInput_def]
  exact ⟨isProbabilityMeasure_vdfapMeasure 2 hu hlam',
    memLp_id_vdfapMeasure 2 hu hlam',
    vdfapSecondMoment_le_of_le_mul_minEigenvalue hu hlam' hS hle⟩

/-- Every VDFAP density $f^{(2)}_{\boldsymbol{N}}(\cdot; u, \lambda')$ with $u \ne 0$,
$0 < \lambda' \le |u|\sigma_{\min}(\Sigma)$, and $\Sigma \succ 0$ is an admissible probability
density input (`IsAdmissibleVDFAPDensityInput 2 S`). -/
theorem isAdmissibleVDFAPDensityInput_vdfapDensity {u lam' : ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hu : u ≠ 0) (hlam' : 0 < lam') (hS : S.PosDef)
    (hle : lam' ≤ |u| * hS.isHermitian.minEigenvalue) :
    IsAdmissibleVDFAPDensityInput 2 S (vdfapDensity 2 u lam') := by
  rw [isAdmissibleVDFAPDensityInput_def]
  refine ⟨isProbabilityDensity_vdfapDensity 2 hu hlam', ?_⟩
  rw [← vdfapMeasure_def]
  exact isAdmissibleVDFAPInput_vdfapMeasure hu hlam' hS hle

/-! ### Section 4.B: Gaussian maximum-entropy upper bound -/

/-- Intermediate Gaussian-minus-VDFAP capacity upper bound expression from Section 4.B:
$$h\left(\mathcal{N}\left(\boldsymbol{0}, \Sigma + \frac{\lambda}{|u|}\mathbb{I}_2\right)\right) -
h\left(\mathrm{VDFAP}^{(2)}(u, \lambda)\right) =
\frac{1}{2}\log\left((2\pi e)^2 \det\left(\Sigma + \frac{\lambda}{|u|}\mathbb{I}_2\right)\right) -
h\left(\mathrm{VDFAP}^{(2)}(u, \lambda)\right).$$ -/
def vdfapCapacityGaussianUpperBound (u lam : ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  2⁻¹ * Real.log ((2 * Real.pi * Real.exp 1) ^ 2 *
    (S + (lam / |u|) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det) -
    vdfap3DDiffEntropyFormula u lam

/-- Definitional unfolding of `vdfapCapacityGaussianUpperBound`. -/
theorem vdfapCapacityGaussianUpperBound_def (u lam : ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ) :
    vdfapCapacityGaussianUpperBound u lam S =
      2⁻¹ * Real.log ((2 * Real.pi * Real.exp 1) ^ 2 *
        (S + (lam / |u|) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det) -
        vdfap3DDiffEntropyFormula u lam := by
  rfl

/-- Closed-form capacity upper bound from Section 4.B:
$$U(u, \lambda, \Sigma) :=
\frac{1}{2}\log\det\left(\frac{1}{\lambda^2}\Sigma + \frac{1}{\lambda|u|}\mathbb{I}_2\right) +
\log(1 + \lambda|u|) +
\lambda|u|e^{\lambda|u|}\left(e\,\mathrm{Ei}(-1-\lambda|u|) -
3\,\mathrm{Ei}(-\lambda|u|)\right) - 2.$$ -/
def vdfapCapacityUpperBound (u lam : ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((1 / lam ^ 2) • S +
    (1 / (lam * |u|)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det +
    Real.log (1 + lam * |u|) +
    lam * |u| * Real.exp (lam * |u|) *
      (Real.exp 1 * Real.cauchyExpIntegral (-1 - lam * |u|) -
        3 * Real.cauchyExpIntegral (-lam * |u|)) - 2

/-- Definitional unfolding of `vdfapCapacityUpperBound`. -/
theorem vdfapCapacityUpperBound_def (u lam : ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ) :
    vdfapCapacityUpperBound u lam S =
      (1 / 2 : ℝ) * Real.log ((1 / lam ^ 2) • S +
        (1 / (lam * |u|)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det +
        Real.log (1 + lam * |u|) +
        lam * |u| * Real.exp (lam * |u|) *
          (Real.exp 1 * Real.cauchyExpIntegral (-1 - lam * |u|) -
            3 * Real.cauchyExpIntegral (-lam * |u|)) - 2 := by
  rfl

private lemma posDef_add_div_abs_smul_one {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    (S + (lam / |u|) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
  Matrix.PosDef.posSemidef_add hS (Matrix.PosDef.one.smul (div_pos hlam (abs_pos.mpr hu)))

/-- Differential entropy of the bounding bivariate Gaussian distribution
$\mathcal{N}(\boldsymbol{0}, \Sigma + (\lambda / |u|)\mathbb{I}_2)$ in Section 4.B:
$$h\left(\mathcal{N}\left(\boldsymbol{0}, \Sigma + \frac{\lambda}{|u|}\mathbb{I}_2\right)\right)
= \frac{1}{2}\log\left((2\pi e)^2
\det\left(\Sigma + \frac{\lambda}{|u|}\mathbb{I}_2\right)\right).$$ -/
theorem multivariateDiffEntropy_gaussian_vdfapOutputBound
    {u lam : ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hS : S.PosDef) :
    InformationTheory.multivariateDiffEntropy
        (ProbabilityTheory.multivariateGaussian 0
          (S + (lam / |u|) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) =
      ((2⁻¹ * Real.log ((2 * Real.pi * Real.exp 1) ^ 2 *
        (S + (lam / |u|) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det) : ℝ) : EReal) := by
  have hpd := posDef_add_div_abs_smul_one hS.posSemidef hu hlam
  rw [InformationTheory.multivariateDiffEntropy_multivariateGaussian_eq_half_log 0 hpd,
    Fintype.card_fin]

/-- Exact identification of `vdfapCapacityGaussianUpperBound u lam S` in `EReal` with the
differential entropy difference
$h(\mathcal{N}(\boldsymbol{0}, \Sigma + (\lambda / |u|)\mathbb{I}_2)) -
h(\mathrm{VDFAP}^{(2)}(u, \lambda))$. -/
theorem coe_vdfapCapacityGaussianUpperBound_eq_multivariateDiffEntropy_sub
    {u lam : ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hS : S.PosDef) :
    (vdfapCapacityGaussianUpperBound u lam S : EReal) =
      InformationTheory.multivariateDiffEntropy
        (ProbabilityTheory.multivariateGaussian 0
          (S + (lam / |u|) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) -
        InformationTheory.multivariateDiffEntropy (vdfapMeasure 2 u lam) := by
  rw [multivariateDiffEntropy_gaussian_vdfapOutputBound hu hlam hS,
    multivariateDiffEntropy_vdfapMeasure_two hu hlam, ← EReal.coe_sub,
    vdfapCapacityGaussianUpperBound_def]

/-- Algebraic simplification from the intermediate Gaussian-minus-VDFAP bound
`\label{eq:upper-bound-2}` to the closed-form capacity upper bound `\label{eq:upper-bound}`:
for $u \ne 0$, $\lambda > 0$, and $\Sigma \succ 0$,
$$\mathrm{vdfapCapacityGaussianUpperBound}(u, \lambda, \Sigma) =
\mathrm{vdfapCapacityUpperBound}(u, \lambda, \Sigma).$$ -/
theorem vdfapCapacityGaussianUpperBound_eq_vdfapCapacityUpperBound
    {u lam : ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hS : S.PosDef) :
    vdfapCapacityGaussianUpperBound u lam S = vdfapCapacityUpperBound u lam S := by
  have hu_pos : 0 < |u| := abs_pos.mpr hu
  have hpd := posDef_add_div_abs_smul_one hS.posSemidef hu hlam
  have hdet_pos : 0 < (S + (lam / |u|) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det := hpd.det_pos
  have hmat :
      (1 / lam ^ 2) • S + (1 / (lam * |u|)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        (1 / lam ^ 2) • (S + (lam / |u|) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [smul_add, smul_smul]
    congr 2
    field_simp [hlam.ne', hu_pos.ne']
  have hdet_scale :
      ((1 / lam ^ 2) • S + (1 / (lam * |u|)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
        (1 / lam ^ 2) ^ 2 * (S + (lam / |u|) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det := by
    rw [hmat, Matrix.det_smul, Fintype.card_fin]
  have hlog_scale :
      Real.log (((1 / lam ^ 2) • S + (1 / (lam * |u|)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det) =
        Real.log ((S + (lam / |u|) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det) -
          4 * Real.log lam := by
    rw [hdet_scale, Real.log_mul (by positivity) hdet_pos.ne', Real.log_pow,
      one_div, Real.log_inv, Real.log_pow]
    ring
  have hlog_gauss :
      Real.log ((2 * Real.pi * Real.exp 1) ^ 2 *
        (S + (lam / |u|) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det) =
        2 * Real.log (2 * Real.pi) + 2 +
          Real.log ((S + (lam / |u|) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det) := by
    rw [Real.log_mul (by positivity) hdet_pos.ne', Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_exp]
    ring
  have hlog_2pie3 :
      Real.log (2 * Real.pi * Real.exp 3) = Real.log (2 * Real.pi) + 3 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]
  rw [vdfapCapacityGaussianUpperBound_def, vdfapCapacityUpperBound_def,
    vdfap3DDiffEntropyFormula_def, hlog_scale, hlog_gauss, hlog_2pie3]
  ring

/-- Gaussian maximum-entropy upper bound on the output differential entropy $h(\boldsymbol{Y})$
under the covariance constraint $\mathbb{E}[\boldsymbol{X}\boldsymbol{X}^\intercal] \preceq \Sigma$
(Section 4.B): for every admissible input distribution $\mu_{\boldsymbol{X}}$,
$$h\left(\mu_{\boldsymbol{X}} \ast \mathrm{VDFAP}^{(2)}(u, \lambda)\right) \le
h\left(\mathcal{N}\left(\boldsymbol{0}, \Sigma + \frac{\lambda}{|u|}\mathbb{I}_2\right)\right).$$ -/
theorem multivariateDiffEntropy_conv_vdfapMeasure_le
    {u lam : ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hS : S.PosDef)
    {μ_X : Measure (EuclideanSpace ℝ (Fin 2))} (hadm : IsAdmissibleVDFAPInput 2 S μ_X) :
    InformationTheory.multivariateDiffEntropy (μ_X.conv (vdfapMeasure 2 u lam)) ≤
      InformationTheory.multivariateDiffEntropy
        (ProbabilityTheory.multivariateGaussian 0
          (S + (lam / |u|) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  rw [isAdmissibleVDFAPInput_def] at hadm
  obtain ⟨hprob, hmem, hle⟩ := hadm
  have := isProbabilityMeasure_conv_vdfapMeasure μ_X hu hlam
  let μ_Y := μ_X.conv (vdfapMeasure 2 u lam)
  have hY_mem : MemLp id 2 μ_Y := memLp_id_conv_vdfapMeasure hmem hu hlam
  have hY_pd : (TauCeti.covMatrix μ_Y).PosDef := posDef_covMatrix_conv_vdfapMeasure hmem hu hlam
  have hupper_pd : (S + (lam / |u|) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    posDef_add_div_abs_smul_one hS.posSemidef hu hlam
  have hmaxent :
      InformationTheory.multivariateDiffEntropy μ_Y ≤
        InformationTheory.multivariateDiffEntropy
          (ProbabilityTheory.multivariateGaussian (∫ y, y ∂μ_Y) (TauCeti.covMatrix μ_Y)) :=
    InformationTheory.multivariateDiffEntropy_le_multivariateGaussian_covMatrix hY_mem hY_pd
  have hdet_le :
      (TauCeti.covMatrix μ_Y).det ≤
        (S + (lam / |u|) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det :=
    hY_pd.posSemidef.det_le_det (covMatrix_conv_vdfapMeasure_le hmem hu hlam hle)
  have hgauss_le :
      InformationTheory.multivariateDiffEntropy
        (ProbabilityTheory.multivariateGaussian (∫ y, y ∂μ_Y) (TauCeti.covMatrix μ_Y)) ≤
      InformationTheory.multivariateDiffEntropy
        (ProbabilityTheory.multivariateGaussian 0
          (S + (lam / |u|) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
    rw [InformationTheory.multivariateDiffEntropy_multivariateGaussian_eq_half_log _ hY_pd,
      InformationTheory.multivariateDiffEntropy_multivariateGaussian_eq_half_log _ hupper_pd,
      EReal.coe_le_coe_iff]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.log_le_log (mul_pos (by positivity) hY_pd.det_pos)
      (mul_le_mul_of_nonneg_left hdet_le (by positivity))
  exact hmaxent.trans hgauss_le

/-- Pointwise `EReal` mutual information upper bound for any
admissible input distribution $\mu_{\boldsymbol{X}}$. -/
theorem vdfapMutualInfoEReal_le_vdfapCapacityGaussianUpperBound
    {u lam : ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hS : S.PosDef)
    {μ_X : Measure (EuclideanSpace ℝ (Fin 2))} (hadm : IsAdmissibleVDFAPInput 2 S μ_X) :
    vdfapMutualInfoEReal u lam μ_X ≤ (vdfapCapacityGaussianUpperBound u lam S : EReal) := by
  rw [vdfapMutualInfoEReal_def,
    coe_vdfapCapacityGaussianUpperBound_eq_multivariateDiffEntropy_sub hu hlam hS,
    multivariateDiffEntropy_vdfapMeasure_two hu hlam]
  exact EReal.sub_le_sub (multivariateDiffEntropy_conv_vdfapMeasure_le hu hlam hS hadm) le_rfl

/-- Pointwise `EReal` mutual information upper bound for any
admissible input distribution $\mu_{\boldsymbol{X}}$. -/
theorem vdfapMutualInfoEReal_le_vdfapCapacityUpperBound
    {u lam : ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hS : S.PosDef)
    {μ_X : Measure (EuclideanSpace ℝ (Fin 2))} (hadm : IsAdmissibleVDFAPInput 2 S μ_X) :
    vdfapMutualInfoEReal u lam μ_X ≤ (vdfapCapacityUpperBound u lam S : EReal) := by
  rw [← vdfapCapacityGaussianUpperBound_eq_vdfapCapacityUpperBound hu hlam hS]
  exact vdfapMutualInfoEReal_le_vdfapCapacityGaussianUpperBound hu hlam hS hadm

/-- Pointwise real mutual information upper bound for any admissible
input distribution $\mu_{\boldsymbol{X}}$ (finiteness of $h(\boldsymbol{Y})$ follows automatically
from `channelMutualInfo_vdfapChannel_two_ne_top`). -/
theorem vdfapMutualInfo_le_vdfapCapacityGaussianUpperBound
    {u lam : ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hS : S.PosDef)
    {μ_X : Measure (EuclideanSpace ℝ (Fin 2))} (hadm : IsAdmissibleVDFAPInput 2 S μ_X) :
    vdfapMutualInfo u lam μ_X ≤ vdfapCapacityGaussianUpperBound u lam S := by
  have hadm' := (isAdmissibleVDFAPInput_def 2 S μ_X).mp hadm
  have := hadm'.1
  obtain ⟨_, hbot, htop⟩ := channelMutualInfo_vdfapChannel_two_ne_top hu hlam hadm'.2.1
  have hle := vdfapMutualInfoEReal_le_vdfapCapacityGaussianUpperBound hu hlam hS hadm
  rwa [vdfapMutualInfoEReal_eq_vdfapMutualInfo hu hlam hbot htop, EReal.coe_le_coe_iff] at hle

/-- Pointwise real mutual information upper bound for any admissible
input distribution $\mu_{\boldsymbol{X}}$. -/
theorem vdfapMutualInfo_le_vdfapCapacityUpperBound
    {u lam : ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hS : S.PosDef)
    {μ_X : Measure (EuclideanSpace ℝ (Fin 2))} (hadm : IsAdmissibleVDFAPInput 2 S μ_X) :
    vdfapMutualInfo u lam μ_X ≤ vdfapCapacityUpperBound u lam S := by
  rw [← vdfapCapacityGaussianUpperBound_eq_vdfapCapacityUpperBound hu hlam hS]
  exact vdfapMutualInfo_le_vdfapCapacityGaussianUpperBound hu hlam hS hadm

/-! ### Section 4.A: Weak-stability capacity lower bound and strict positivity -/

/-- Closed-form capacity lower bound from Section 4.A, parameterized by
canonical `hS.minEigenvalue` (`Matrix.IsHermitian.minEigenvalue`):
$$L(u, \lambda, \Sigma) :=
2\log\left(1 + \frac{|u|}{\lambda}\sigma_{\min}\right) -
\log\left(1 + \frac{|u|^2}{1 + \lambda|u|}\sigma_{\min}\right) +
\lambda|u|e^{\lambda|u|}\left(e\,\mathrm{Ei}(-1-\lambda|u|) - 3\,\mathrm{Ei}(-\lambda|u|)\right) -
(\lambda + |u|\sigma_{\min})|u|e^{(\lambda + |u|\sigma_{\min})|u|}
\left(e\,\mathrm{Ei}(-1-(\lambda + |u|\sigma_{\min})|u|) -
3\,\mathrm{Ei}(-(\lambda + |u|\sigma_{\min})|u|)\right).$$ -/
def vdfapCapacityLowerBound (u lam : ℝ) {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.IsHermitian) : ℝ :=
  2 * Real.log (1 + (|u| / lam) * hS.minEigenvalue) -
    Real.log (1 + (|u| ^ 2 / (1 + lam * |u|)) * hS.minEigenvalue) +
    lam * |u| * Real.exp (lam * |u|) *
      (Real.exp 1 * Real.cauchyExpIntegral (-1 - lam * |u|) -
        3 * Real.cauchyExpIntegral (-lam * |u|)) -
    (lam + |u| * hS.minEigenvalue) * |u| *
      Real.exp ((lam + |u| * hS.minEigenvalue) * |u|) *
      (Real.exp 1 * Real.cauchyExpIntegral (-1 - (lam + |u| * hS.minEigenvalue) * |u|) -
        3 * Real.cauchyExpIntegral (-((lam + |u| * hS.minEigenvalue) * |u|)))

/-- Definitional unfolding of `vdfapCapacityLowerBound`. -/
theorem vdfapCapacityLowerBound_def (u lam : ℝ) {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.IsHermitian) :
    vdfapCapacityLowerBound u lam hS =
      2 * Real.log (1 + (|u| / lam) * hS.minEigenvalue) -
        Real.log (1 + (|u| ^ 2 / (1 + lam * |u|)) * hS.minEigenvalue) +
        lam * |u| * Real.exp (lam * |u|) *
          (Real.exp 1 * Real.cauchyExpIntegral (-1 - lam * |u|) -
            3 * Real.cauchyExpIntegral (-lam * |u|)) -
        (lam + |u| * hS.minEigenvalue) * |u| *
          Real.exp ((lam + |u| * hS.minEigenvalue) * |u|) *
          (Real.exp 1 * Real.cauchyExpIntegral (-1 - (lam + |u| * hS.minEigenvalue) * |u|) -
            3 * Real.cauchyExpIntegral (-((lam + |u| * hS.minEigenvalue) * |u|))) := by
  rfl

/-- Algebraic equivalence between the $h_0$-difference expression `\label{eq:lower-bound-2}` and
the closed-form capacity lower bound `\label{eq:lower-bound}`: for $u \ne 0$, $\lambda > 0$, and
$\Sigma \succ 0$,
$$h_0\left(|u|\left(\lambda + |u|\sigma_{\min}(\Sigma)\right)\right) - h_0(|u|\lambda) =
\mathrm{vdfapCapacityLowerBound}(u, \lambda, \Sigma).$$ -/
theorem vdfapAuxH0_sub_eq_vdfapCapacityLowerBound {u lam : ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hS : S.PosDef) :
    vdfapAuxH0 (|u| * (lam + |u| * hS.isHermitian.minEigenvalue)) - vdfapAuxH0 (|u| * lam) =
      vdfapCapacityLowerBound u lam hS.isHermitian := by
  have hu_pos : 0 < |u| := abs_pos.mpr hu
  have hσ_pos : 0 < hS.isHermitian.minEigenvalue := hS.minEigenvalue_pos
  set σ : ℝ := hS.isHermitian.minEigenvalue
  set s₁ : ℝ := |u| * lam
  set s₂ : ℝ := |u| * (lam + |u| * σ)
  have hs₁ : 0 < s₁ := mul_pos hu_pos hlam
  have h1s₁ : 0 < 1 + lam * |u| := by positivity
  have hratio1 : s₂ = s₁ * (1 + (|u| / lam) * σ) := by
    dsimp [s₁, s₂]
    field_simp [hlam.ne']
  have hratio2 : 1 + s₂ = (1 + s₁) * (1 + (|u| ^ 2 / (1 + lam * |u|)) * σ) := by
    dsimp [s₁, s₂]
    field_simp [h1s₁.ne']
    ring
  have hlog1 :
      Real.log s₂ - Real.log s₁ =
        Real.log (1 + (|u| / lam) * hS.isHermitian.minEigenvalue) := by
    change Real.log s₂ - Real.log s₁ = Real.log (1 + (|u| / lam) * σ)
    rw [hratio1, Real.log_mul hs₁.ne' (by positivity)]
    ring
  have hlog2 :
      Real.log (1 + s₂) - Real.log (1 + s₁) =
        Real.log (1 + (|u| ^ 2 / (1 + lam * |u|)) * hS.isHermitian.minEigenvalue) := by
    change Real.log (1 + s₂) - Real.log (1 + s₁) =
      Real.log (1 + (|u| ^ 2 / (1 + lam * |u|)) * σ)
    rw [hratio2, Real.log_mul (by positivity) (by positivity)]
    ring
  have hexp1 :
      s₁ * Real.exp s₁ *
        (Real.exp 1 * Real.cauchyExpIntegral (-1 - s₁) - 3 * Real.cauchyExpIntegral (-s₁)) =
      lam * |u| * Real.exp (lam * |u|) *
        (Real.exp 1 * Real.cauchyExpIntegral (-1 - lam * |u|) -
          3 * Real.cauchyExpIntegral (-lam * |u|)) := by
    dsimp [s₁]
    rw [mul_comm |u| lam, show -(lam * |u|) = -lam * |u| by ring]
  have hexp2 :
      s₂ * Real.exp s₂ *
        (Real.exp 1 * Real.cauchyExpIntegral (-1 - s₂) - 3 * Real.cauchyExpIntegral (-s₂)) =
      (lam + |u| * hS.isHermitian.minEigenvalue) * |u| *
        Real.exp ((lam + |u| * hS.isHermitian.minEigenvalue) * |u|) *
        (Real.exp 1 *
            Real.cauchyExpIntegral (-1 - (lam + |u| * hS.isHermitian.minEigenvalue) * |u|) -
          3 * Real.cauchyExpIntegral (-((lam + |u| * hS.isHermitian.minEigenvalue) * |u|))) := by
    dsimp [s₂, σ]
    rw [mul_comm |u| (lam + |u| * hS.isHermitian.minEigenvalue)]
  rw [vdfapAuxH0_def, vdfapAuxH0_def, vdfapCapacityLowerBound_def]
  change (2 * Real.log s₂ - Real.log (1 + s₂) -
      s₂ * Real.exp s₂ *
        (Real.exp 1 * Real.cauchyExpIntegral (-1 - s₂) - 3 * Real.cauchyExpIntegral (-s₂))) -
    (2 * Real.log s₁ - Real.log (1 + s₁) -
      s₁ * Real.exp s₁ *
        (Real.exp 1 * Real.cauchyExpIntegral (-1 - s₁) - 3 * Real.cauchyExpIntegral (-s₁))) = _
  linarith [hlog1, hlog2, hexp1, hexp2]

/-- By weak stability (`vdfapMeasure_conv`), the `EReal` mutual information objective for a
VDFAP input $\boldsymbol{X} \sim \mathrm{VDFAP}^{(2)}(u, \lambda')$ equals
$h_0(|u|(\lambda + \lambda')) - h_0(|u|\lambda)$ (Section 4.A). -/
theorem vdfapMutualInfoEReal_vdfapMeasure {u lam lam' : ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hlam' : 0 < lam') :
    vdfapMutualInfoEReal u lam (vdfapMeasure 2 u lam') =
      ((vdfapAuxH0 (|u| * (lam + lam')) - vdfapAuxH0 (|u| * lam) : ℝ) : EReal) := by
  rw [vdfapMutualInfoEReal_def, vdfapMeasure_conv 2 hu hlam' hlam, add_comm lam' lam,
    multivariateDiffEntropy_vdfapMeasure_two hu (add_pos hlam hlam'),
    multivariateDiffEntropy_vdfapMeasure_two hu hlam, ← EReal.coe_sub,
    EReal.coe_eq_coe_iff,
    vdfap3DDiffEntropyFormula_eq_vdfapAuxH0 hu (add_pos hlam hlam'),
    vdfap3DDiffEntropyFormula_eq_vdfapAuxH0 hu hlam]
  ring

/-- Real-valued mutual information evaluation for a VDFAP input
$\boldsymbol{X} \sim \mathrm{VDFAP}^{(2)}(u, \lambda')$:
$$\mathrm{vdfapMutualInfo}(u, \lambda, \mathrm{VDFAP}^{(2)}(u, \lambda')) =
h_0(|u|(\lambda + \lambda')) - h_0(|u|\lambda).$$ -/
theorem vdfapMutualInfo_vdfapMeasure {u lam lam' : ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hlam' : 0 < lam') :
    vdfapMutualInfo u lam (vdfapMeasure 2 u lam') =
      vdfapAuxH0 (|u| * (lam + lam')) - vdfapAuxH0 (|u| * lam) := by
  rw [vdfapMutualInfo_def, vdfapMeasure_conv 2 hu hlam' hlam, add_comm lam' lam,
    multivariateDiffEntropy_vdfapMeasure_two hu (add_pos hlam hlam'), EReal.toReal_coe,
    vdfap3DDiffEntropyFormula_eq_vdfapAuxH0 hu (add_pos hlam hlam'),
    vdfap3DDiffEntropyFormula_eq_vdfapAuxH0 hu hlam]
  ring

/-- The set of achievable mutual information values for `vdfapCapacity3D u lam S` is bounded above
by `vdfapCapacityGaussianUpperBound u lam S`. -/
theorem bddAbove_vdfapCapacity3D_set {u lam : ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hS : S.PosDef) :
    BddAbove {r : ℝ | ∃ μ_X : Measure (EuclideanSpace ℝ (Fin 2)),
      IsAdmissibleVDFAPInput 2 S μ_X ∧ r = vdfapMutualInfo u lam μ_X} := by
  refine ⟨vdfapCapacityGaussianUpperBound u lam S, ?_⟩
  rintro r ⟨μ_X, hadm, rfl⟩
  exact vdfapMutualInfo_le_vdfapCapacityGaussianUpperBound hu hlam hS hadm

/-- The set of achievable mutual information values for `vdfapCapacity3DDensity u lam S` is
bounded above by `vdfapCapacityGaussianUpperBound u lam S`. -/
theorem bddAbove_vdfapCapacity3DDensity_set {u lam : ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hS : S.PosDef) :
    BddAbove {r : ℝ | ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsAdmissibleVDFAPDensityInput 2 S f ∧
        r = vdfapMutualInfo u lam (volume.withDensity fun x ↦ ENNReal.ofReal (f x))} := by
  refine ⟨vdfapCapacityGaussianUpperBound u lam S, ?_⟩
  rintro r ⟨f, hf, rfl⟩
  rw [isAdmissibleVDFAPDensityInput_def] at hf
  exact vdfapMutualInfo_le_vdfapCapacityGaussianUpperBound hu hlam hS hf.2

/-- The set of achievable mutual information values for `vdfapCapacity3DDensity u lam S` is
nonempty whenever $u \ne 0$ and $\Sigma \succ 0$. -/
theorem nonempty_vdfapCapacity3DDensity_set {u lam : ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hu : u ≠ 0) (hS : S.PosDef) :
    {r : ℝ | ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsAdmissibleVDFAPDensityInput 2 S f ∧
        r = vdfapMutualInfo u lam (volume.withDensity fun x ↦ ENNReal.ofReal (f x))}.Nonempty := by
  have hlam' : 0 < |u| * hS.isHermitian.minEigenvalue :=
    mul_pos (abs_pos.mpr hu) hS.minEigenvalue_pos
  refine ⟨_, vdfapDensity 2 u (|u| * hS.isHermitian.minEigenvalue),
    isAdmissibleVDFAPDensityInput_vdfapDensity hu hlam' hS le_rfl, rfl⟩

/-- The set of achievable mutual information values for `vdfapCapacity3D u lam S` is nonempty
whenever $u \ne 0$ and $\Sigma \succ 0$. -/
theorem nonempty_vdfapCapacity3D_set {u lam : ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hu : u ≠ 0) (hS : S.PosDef) :
    {r : ℝ | ∃ μ_X : Measure (EuclideanSpace ℝ (Fin 2)),
      IsAdmissibleVDFAPInput 2 S μ_X ∧ r = vdfapMutualInfo u lam μ_X}.Nonempty := by
  obtain ⟨r, f, hf, hr⟩ := nonempty_vdfapCapacity3DDensity_set (lam := lam) hu hS
  rw [isAdmissibleVDFAPDensityInput_def] at hf
  exact ⟨r, volume.withDensity fun x ↦ ENNReal.ofReal (f x), hf.2, hr⟩

/-- Comparison between the probability-density capacity `vdfapCapacity3DDensity` and the general
Borel probability-measure capacity
`vdfapCapacity3D`: $C_{\mathrm{dens}}(u, \lambda, \Sigma) \le C(u, \lambda, \Sigma)$. -/
theorem vdfapCapacity3DDensity_le_vdfapCapacity3D {u lam : ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hS : S.PosDef) :
    vdfapCapacity3DDensity u lam S ≤ vdfapCapacity3D u lam S := by
  rw [vdfapCapacity3DDensity_eq_sSup_vdfapMutualInfo hu hlam,
    vdfapCapacity3D_eq_sSup_vdfapMutualInfo hu hlam]
  refine csSup_le_csSup (bddAbove_vdfapCapacity3D_set hu hlam hS)
    (nonempty_vdfapCapacity3DDensity_set hu hS) ?_
  rintro r ⟨f, hf, hr⟩
  rw [isAdmissibleVDFAPDensityInput_def] at hf
  exact ⟨volume.withDensity fun x ↦ ENNReal.ofReal (f x), hf.2, hr⟩

/-- For every $0 < \lambda' \le |u|\sigma_{\min}(\Sigma)$, the weak-stability mutual information
$h_0(|u|(\lambda + \lambda')) - h_0(|u|\lambda)$ is a lower bound on the density-restricted
3D VDFAP capacity `vdfapCapacity3DDensity u lam S`. -/
theorem vdfapAuxH0_sub_le_vdfapCapacity3DDensity {u lam lam' : ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hS : S.PosDef)
    (hlam'_pos : 0 < lam') (hlam'_le : lam' ≤ |u| * hS.isHermitian.minEigenvalue) :
    vdfapAuxH0 (|u| * (lam + lam')) - vdfapAuxH0 (|u| * lam) ≤
      vdfapCapacity3DDensity u lam S := by
  rw [vdfapCapacity3DDensity_eq_sSup_vdfapMutualInfo hu hlam]
  refine le_csSup (bddAbove_vdfapCapacity3DDensity_set hu hlam hS) ?_
  exact ⟨vdfapDensity 2 u lam',
    isAdmissibleVDFAPDensityInput_vdfapDensity hu hlam'_pos hS hlam'_le,
    by rw [← vdfapMeasure_def, vdfapMutualInfo_vdfapMeasure hu hlam hlam'_pos]⟩

/-- For every $0 < \lambda' \le |u|\sigma_{\min}(\Sigma)$, the weak-stability mutual information
$h_0(|u|(\lambda + \lambda')) - h_0(|u|\lambda)$ is a lower bound on the 3D VDFAP capacity
$C(u, \lambda, \Sigma)$ (Section 4.A). -/
theorem vdfapAuxH0_sub_le_vdfapCapacity3D {u lam lam' : ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hS : S.PosDef)
    (hlam'_pos : 0 < lam') (hlam'_le : lam' ≤ |u| * hS.isHermitian.minEigenvalue) :
    vdfapAuxH0 (|u| * (lam + lam')) - vdfapAuxH0 (|u| * lam) ≤ vdfapCapacity3D u lam S :=
  (vdfapAuxH0_sub_le_vdfapCapacity3DDensity hu hlam hS hlam'_pos hlam'_le).trans
    (vdfapCapacity3DDensity_le_vdfapCapacity3D hu hlam hS)

/-- Section 4.A supremum lower bound for `vdfapCapacity3DDensity`. -/
theorem sSup_vdfapAuxH0_sub_le_vdfapCapacity3DDensity
    {u lam : ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hS : S.PosDef) :
    sSup ((fun lam' : ℝ ↦ vdfapAuxH0 (|u| * (lam + lam')) - vdfapAuxH0 (|u| * lam)) ''
      Ioc 0 (|u| * hS.isHermitian.minEigenvalue)) ≤ vdfapCapacity3DDensity u lam S := by
  have hpos : 0 < |u| * hS.isHermitian.minEigenvalue :=
    mul_pos (abs_pos.mpr hu) hS.minEigenvalue_pos
  refine csSup_le ((nonempty_Ioc.mpr hpos).image _) ?_
  rintro _ ⟨lam', ⟨hlam'_pos, hlam'_le⟩, rfl⟩
  exact vdfapAuxH0_sub_le_vdfapCapacity3DDensity hu hlam hS hlam'_pos hlam'_le

/-- Section 4.A supremum lower bound:
$$\sup_{0 < \lambda' \le |u|\sigma_{\min}(\Sigma)}
\left(h_0(|u|(\lambda + \lambda')) - h_0(|u|\lambda)\right) \le C(u, \lambda, \Sigma).$$ -/
theorem sSup_vdfapAuxH0_sub_le_vdfapCapacity3D {u lam : ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hS : S.PosDef) :
    sSup ((fun lam' : ℝ ↦ vdfapAuxH0 (|u| * (lam + lam')) - vdfapAuxH0 (|u| * lam)) ''
      Ioc 0 (|u| * hS.isHermitian.minEigenvalue)) ≤ vdfapCapacity3D u lam S :=
  (sSup_vdfapAuxH0_sub_le_vdfapCapacity3DDensity hu hlam hS).trans
    (vdfapCapacity3DDensity_le_vdfapCapacity3D hu hlam hS)

/-- Because $h_0$ is strictly increasing on $(0, \infty)$ (`strictMonoOn_vdfapAuxH0`), the supremum
in `\label{eq:lower-bound-3}` over $\lambda' \in (0, |u|\sigma_{\min}(\Sigma)]$ is attained at
$\lambda' = |u|\sigma_{\min}(\Sigma)$, yielding `\label{eq:lower-bound-2}`:
$$\sup_{0 < \lambda' \le |u|\sigma_{\min}(\Sigma)}
\left(h_0(|u|(\lambda + \lambda')) - h_0(|u|\lambda)\right) =
h_0\left(|u|\left(\lambda + |u|\sigma_{\min}(\Sigma)\right)\right) - h_0(|u|\lambda).$$ -/
theorem sSup_vdfapAuxH0_sub_eq {u lam : ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hS : S.PosDef) :
    sSup ((fun lam' : ℝ ↦ vdfapAuxH0 (|u| * (lam + lam')) - vdfapAuxH0 (|u| * lam)) ''
      Ioc 0 (|u| * hS.isHermitian.minEigenvalue)) =
      vdfapAuxH0 (|u| * (lam + |u| * hS.isHermitian.minEigenvalue)) - vdfapAuxH0 (|u| * lam) := by
  have hu_pos : 0 < |u| := abs_pos.mpr hu
  have hpos : 0 < |u| * hS.isHermitian.minEigenvalue := mul_pos hu_pos hS.minEigenvalue_pos
  have hmem : |u| * hS.isHermitian.minEigenvalue ∈ Ioc 0 (|u| * hS.isHermitian.minEigenvalue) :=
    ⟨hpos, le_rfl⟩
  have hupper :
      ∀ y ∈ (fun lam' : ℝ ↦ vdfapAuxH0 (|u| * (lam + lam')) - vdfapAuxH0 (|u| * lam)) ''
        Ioc 0 (|u| * hS.isHermitian.minEigenvalue),
        y ≤ vdfapAuxH0 (|u| * (lam + |u| * hS.isHermitian.minEigenvalue)) -
          vdfapAuxH0 (|u| * lam) := by
    rintro _ ⟨lam', ⟨hlam'_pos, hlam'_le⟩, rfl⟩
    refine sub_le_sub_right ?_ _
    exact strictMonoOn_vdfapAuxH0.monotoneOn
      (mul_pos hu_pos (add_pos hlam hlam'_pos))
      (mul_pos hu_pos (add_pos hlam hpos))
      (mul_le_mul_of_nonneg_left (by linarith) hu_pos.le)
  refine le_antisymm (csSup_le ((nonempty_Ioc.mpr hpos).image _) hupper) ?_
  exact le_csSup
    ⟨vdfapAuxH0 (|u| * (lam + |u| * hS.isHermitian.minEigenvalue)) - vdfapAuxH0 (|u| * lam),
      hupper⟩
    ⟨|u| * hS.isHermitian.minEigenvalue, hmem, rfl⟩

/-- Section 4.A capacity lower bound in terms of $h_0$ for
`vdfapCapacity3DDensity`. -/
theorem vdfapAuxH0_sub_minEigenvalue_le_vdfapCapacity3DDensity
    {u lam : ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hS : S.PosDef) :
    vdfapAuxH0 (|u| * (lam + |u| * hS.isHermitian.minEigenvalue)) - vdfapAuxH0 (|u| * lam) ≤
      vdfapCapacity3DDensity u lam S := by
  rw [← sSup_vdfapAuxH0_sub_eq hu hlam hS]
  exact sSup_vdfapAuxH0_sub_le_vdfapCapacity3DDensity hu hlam hS

/-- Section 4.A capacity lower bound in terms of $h_0$:
$$h_0\left(|u|\left(\lambda + |u|\sigma_{\min}(\Sigma)\right)\right) - h_0(|u|\lambda) \le
C(u, \lambda, \Sigma).$$ -/
theorem vdfapAuxH0_sub_minEigenvalue_le_vdfapCapacity3D
    {u lam : ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hS : S.PosDef) :
    vdfapAuxH0 (|u| * (lam + |u| * hS.isHermitian.minEigenvalue)) - vdfapAuxH0 (|u| * lam) ≤
      vdfapCapacity3D u lam S :=
  (vdfapAuxH0_sub_minEigenvalue_le_vdfapCapacity3DDensity hu hlam hS).trans
    (vdfapCapacity3DDensity_le_vdfapCapacity3D hu hlam hS)

/-- Section 4.A closed-form capacity lower bound for the
density-restricted 3D capacity `vdfapCapacity3DDensity`. -/
theorem vdfapCapacityLowerBound_le_vdfapCapacity3DDensity
    {u lam : ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hS : S.PosDef) :
    vdfapCapacityLowerBound u lam hS.isHermitian ≤ vdfapCapacity3DDensity u lam S := by
  rw [← vdfapAuxH0_sub_eq_vdfapCapacityLowerBound hu hlam hS]
  exact vdfapAuxH0_sub_minEigenvalue_le_vdfapCapacity3DDensity hu hlam hS

/-- Section 4.A closed-form capacity lower bound: for $u \ne 0$,
$\lambda > 0$, and $\Sigma \succ 0$,
$$\mathrm{vdfapCapacityLowerBound}(u, \lambda, \Sigma) \le C(u, \lambda, \Sigma).$$ -/
theorem vdfapCapacityLowerBound_le_vdfapCapacity3D
    {u lam : ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hS : S.PosDef) :
    vdfapCapacityLowerBound u lam hS.isHermitian ≤ vdfapCapacity3D u lam S :=
  (vdfapCapacityLowerBound_le_vdfapCapacity3DDensity hu hlam hS).trans
    (vdfapCapacity3DDensity_le_vdfapCapacity3D hu hlam hS)

/-- Strict positivity of the closed-form capacity lower bound: for
$u \ne 0$, $\lambda > 0$, and $\Sigma \succ 0$,
$$0 < \mathrm{vdfapCapacityLowerBound}(u, \lambda, \Sigma).$$ -/
theorem vdfapCapacityLowerBound_pos {u lam : ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hS : S.PosDef) :
    0 < vdfapCapacityLowerBound u lam hS.isHermitian := by
  rw [← vdfapAuxH0_sub_eq_vdfapCapacityLowerBound hu hlam hS, sub_pos]
  have hu_pos : 0 < |u| := abs_pos.mpr hu
  have hσ_pos : 0 < hS.isHermitian.minEigenvalue := hS.minEigenvalue_pos
  refine vdfapAuxH0_lt_vdfapAuxH0 (mul_pos hu_pos hlam) ?_
  exact mul_lt_mul_of_pos_left (by linarith [mul_pos hu_pos hσ_pos]) hu_pos

/-- Strict positivity of the density-restricted 3D VDFAP capacity for $u \ne 0$, $\lambda > 0$,
and $\Sigma \succ 0$. -/
theorem vdfapCapacity3DDensity_pos {u lam : ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hS : S.PosDef) :
    0 < vdfapCapacity3DDensity u lam S :=
  (vdfapCapacityLowerBound_pos hu hlam hS).trans_le
    (vdfapCapacityLowerBound_le_vdfapCapacity3DDensity hu hlam hS)

/-- Strict positivity of the 3D VDFAP channel capacity $C(u, \lambda, \Sigma) > 0$ for $u \ne 0$,
$\lambda > 0$, and $\Sigma \succ 0$. -/
theorem vdfapCapacity3D_pos {u lam : ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hS : S.PosDef) :
    0 < vdfapCapacity3D u lam S :=
  (vdfapCapacityLowerBound_pos hu hlam hS).trans_le
    (vdfapCapacityLowerBound_le_vdfapCapacity3D hu hlam hS)

/-! ### Section 4.B & Section 4 Summary: Capacity upper bounds, two-sided sandwich, and witness -/

/-- Section 4.B Gaussian-minus-VDFAP capacity upper bound: for
$u \ne 0$, $\lambda > 0$, and $\Sigma \succ 0$,
$$C(u, \lambda, \Sigma) \le \mathrm{vdfapCapacityGaussianUpperBound}(u, \lambda, \Sigma).$$ -/
theorem vdfapCapacity3D_le_vdfapCapacityGaussianUpperBound
    {u lam : ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hS : S.PosDef) :
    vdfapCapacity3D u lam S ≤ vdfapCapacityGaussianUpperBound u lam S := by
  rw [vdfapCapacity3D_eq_sSup_vdfapMutualInfo hu hlam]
  refine csSup_le (nonempty_vdfapCapacity3D_set hu hS) ?_
  rintro r ⟨μ_X, hadm, rfl⟩
  exact vdfapMutualInfo_le_vdfapCapacityGaussianUpperBound hu hlam hS hadm

/-- Section 4.B closed-form capacity upper bound: for $u \ne 0$,
$\lambda > 0$, and $\Sigma \succ 0$,
$$C(u, \lambda, \Sigma) \le \mathrm{vdfapCapacityUpperBound}(u, \lambda, \Sigma).$$ -/
theorem vdfapCapacity3D_le_vdfapCapacityUpperBound
    {u lam : ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hS : S.PosDef) :
    vdfapCapacity3D u lam S ≤ vdfapCapacityUpperBound u lam S := by
  rw [← vdfapCapacityGaussianUpperBound_eq_vdfapCapacityUpperBound hu hlam hS]
  exact vdfapCapacity3D_le_vdfapCapacityGaussianUpperBound hu hlam hS

/-- Section 4.B Gaussian-minus-VDFAP upper bound for the
density-restricted 3D VDFAP capacity. -/
theorem vdfapCapacity3DDensity_le_vdfapCapacityGaussianUpperBound
    {u lam : ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hS : S.PosDef) :
    vdfapCapacity3DDensity u lam S ≤ vdfapCapacityGaussianUpperBound u lam S :=
  (vdfapCapacity3DDensity_le_vdfapCapacity3D hu hlam hS).trans
    (vdfapCapacity3D_le_vdfapCapacityGaussianUpperBound hu hlam hS)

/-- Section 4.B closed-form capacity upper bound for the
density-restricted 3D VDFAP capacity. -/
theorem vdfapCapacity3DDensity_le_vdfapCapacityUpperBound
    {u lam : ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hS : S.PosDef) :
    vdfapCapacity3DDensity u lam S ≤ vdfapCapacityUpperBound u lam S :=
  (vdfapCapacity3DDensity_le_vdfapCapacity3D hu hlam hS).trans
    (vdfapCapacity3D_le_vdfapCapacityUpperBound hu hlam hS)

/-- Two-sided capacity sandwich for the density-restricted 3D VDFAP capacity. -/
theorem vdfapCapacity3DDensity_bounds {u lam : ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hS : S.PosDef) :
    0 < vdfapCapacityLowerBound u lam hS.isHermitian ∧
      vdfapCapacityLowerBound u lam hS.isHermitian ≤ vdfapCapacity3DDensity u lam S ∧
      vdfapCapacity3DDensity u lam S ≤ vdfapCapacityUpperBound u lam S :=
  ⟨vdfapCapacityLowerBound_pos hu hlam hS,
    vdfapCapacityLowerBound_le_vdfapCapacity3DDensity hu hlam hS,
    vdfapCapacity3DDensity_le_vdfapCapacityUpperBound hu hlam hS⟩

/-- Complete two-sided capacity sandwich for the 3D VDFAP channel under a positive-definite
covariance constraint $\Sigma \succ 0$:
for $u \ne 0$, $\lambda > 0$, and $\Sigma \succ 0$,
$$0 < \mathrm{vdfapCapacityLowerBound}(u, \lambda, \Sigma) \le
C_{\mathrm{dens}}(u, \lambda, \Sigma) \le C(u, \lambda, \Sigma) \le
\mathrm{vdfapCapacityUpperBound}(u, \lambda, \Sigma).$$ -/
theorem vdfapCapacity3D_bounds {u lam : ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hS : S.PosDef) :
    0 < vdfapCapacityLowerBound u lam hS.isHermitian ∧
      vdfapCapacityLowerBound u lam hS.isHermitian ≤ vdfapCapacity3DDensity u lam S ∧
      vdfapCapacity3DDensity u lam S ≤ vdfapCapacity3D u lam S ∧
      vdfapCapacity3D u lam S ≤ vdfapCapacityUpperBound u lam S :=
  ⟨vdfapCapacityLowerBound_pos hu hlam hS,
    vdfapCapacityLowerBound_le_vdfapCapacity3DDensity hu hlam hS,
    vdfapCapacity3DDensity_le_vdfapCapacity3D hu hlam hS,
    vdfapCapacity3D_le_vdfapCapacityUpperBound hu hlam hS⟩

/-- Concrete non-vacuity witness on $(u, \lambda, \Sigma) = (-1, 1, \mathbb{I}_2)$: the parameter
triplet satisfies all hypotheses of the 3D VDFAP capacity bounds, with
$\mathrm{VDFAP}^{(2)}(-1, 1)$ as an explicit admissible density and measure input,
`minEigenvalue = 1`, and strictly positive two-sided capacity bounds. -/
theorem vdfapCapacity3D_witness_unit :
    (Matrix.isHermitian_one : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian).minEigenvalue = 1 ∧
      IsAdmissibleVDFAPDensityInput 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) (vdfapDensity 2 (-1) 1) ∧
      IsAdmissibleVDFAPInput 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) (vdfapMeasure 2 (-1) 1) ∧
      0 < vdfapCapacityLowerBound (-1) 1
        (Matrix.isHermitian_one : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian) ∧
      vdfapCapacityLowerBound (-1) 1
        (Matrix.isHermitian_one : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian) ≤
          vdfapCapacity3DDensity (-1) 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      vdfapCapacity3DDensity (-1) 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
        vdfapCapacity3D (-1) 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      vdfapCapacity3D (-1) 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
        vdfapCapacityUpperBound (-1) 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hu : (-1 : ℝ) ≠ 0 := by norm_num
  have hlam : (0 : ℝ) < 1 := zero_lt_one
  have hS : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hmin : (Matrix.isHermitian_one :
      (1 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian).minEigenvalue = 1 :=
    Matrix.IsHermitian.minEigenvalue_one
  have hadm_dens : IsAdmissibleVDFAPDensityInput 2 (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (vdfapDensity 2 (-1) 1) := by
    refine isAdmissibleVDFAPDensityInput_vdfapDensity hu hlam hS ?_
    simp [Matrix.IsHermitian.minEigenvalue_one]
  have hadm_meas : IsAdmissibleVDFAPInput 2 (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (vdfapMeasure 2 (-1) 1) :=
    isAdmissibleVDFAPInput_vdfapMeasure hu hlam hS (by simp [Matrix.IsHermitian.minEigenvalue_one])
  exact ⟨hmin, hadm_dens, hadm_meas, vdfapCapacity3D_bounds hu hlam hS⟩

end Papers.arxiv_2305_02706

end
