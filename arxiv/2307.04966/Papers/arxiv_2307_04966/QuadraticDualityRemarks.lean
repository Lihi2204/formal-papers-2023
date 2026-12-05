module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joudi Hajar, Taylan Kargin, Babak Hassibi,
   "Wasserstein Distributionally Robust Regret-Optimal Control under Partial Observability",
   arXiv:2307.04966 (v1), https://arxiv.org/abs/2307.04966. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Optimization.ChanceConstrained.WassersteinDualNorm
public import PaperLib.Probability.Moments.SecondMomentMatrix
public import Papers.arxiv_2307_04966.QuadraticDuality
public import Papers.arxiv_2307_04966.QuadraticDualityWeak
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Asymptotics, Gaussian Remarks, and Source Discrepancies for `thm::SDQO`

Formalizes Remarks 1 and 2 (`main.tex:266–268`) and explicit counterexamples for the statement
discrepancies in Theorem IV.1 (`thm::SDQO`, `arXiv:2307.04966v1`):
- Remark 1: second-moment dependence (`sdqo_depends_only_on_secondMoment`) and `r → ∞` convergence
  of `γ*(r)` and normalized worst-case cost to `λ_max(C)` (`tendsto_sdqoOptimalGamma_atTop`,
  `tendsto_sdqoWorstCase_div_sq_atTop`).
- Remark 2: Gaussian pushforward stability (`sdqoPushforward_multivariateGaussian`), covariance
  formula (`covMatrix_sdqoPushforward_multivariateGaussian_one`), and white-noise correlation
  witness on `Fin 2` (`sdqo_whiteNoise_becomes_correlated_fin_two`).
- Source discrepancy counterexamples: negative maximum eigenvalue on a genuine Gaussian measure
  (`sdqo_counterexample_neg_maxEigenvalue`) and infinite second moment under Lebesgue absolute
  continuity (`sdqo_counterexample_infinite_secondMoment`).

## Main declarations

- `sdqo_depends_only_on_secondMoment`, `tendsto_sdqoOptimalGamma_atTop`,
  `tendsto_sdqoWorstCase_div_sq_atTop`
- `sdqoPushforward_multivariateGaussian`, `covMatrix_sdqoPushforward_multivariateGaussian_one`,
  `sdqo_whiteNoise_becomes_correlated_fin_two`
- `sdqo_counterexample_neg_maxEigenvalue`, `cauchyDensityOne`, `cauchyMeasureOne`,
  `sdqo_counterexample_infinite_secondMoment`

## Source correspondence

- `main.tex:266` (Remark 1): `sdqo_depends_only_on_secondMoment`, `tendsto_sdqoOptimalGamma_atTop`,
  `tendsto_sdqoWorstCase_div_sq_atTop`.
- `main.tex:268` (Remark 2): `sdqoPushforward_multivariateGaussian`,
  `covMatrix_sdqoPushforward_multivariateGaussian_one`,
  `sdqo_whiteNoise_becomes_correlated_fin_two`.
- `main.tex:236, 245` (Theorem IV.1, `thm::SDQO`): `sdqo_counterexample_infinite_secondMoment`,
  `sdqo_counterexample_neg_maxEigenvalue`.

## Formalization notes

- `main.tex:236` omits finite second moment (`HasFiniteMoment 2 P₀`); `cauchyMeasureOne` gives a
  1D Cauchy measure absolutely continuous w.r.t. Lebesgue measure with infinite second moment.
- `main.tex:245` states $\lambda_{\max}(\mathcal{C}_K) \neq 0$, whereas `(257)` fails to admit a
  nonnegative solution when $\lambda_{\max} < 0$ and `r²` is large
  (`sdqo_counterexample_neg_maxEigenvalue`).
- `main.tex:266` identifies the limit of `γ*(r)` as `‖C‖`; for general symmetric `C` it is
  `λ_max(C)` (`tendsto_sdqoOptimalGamma_atTop`), matching `‖C_K‖` specifically for the regret
  matrix `C_K` (see `RegretSpectralNorm.lean`).
-/

noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal InnerProductSpace MatrixOrder Topology

namespace Papers.arxiv_2307_04966

@[expose] public section

/-! ### Remarks 1 and 2 (`main.tex:266–268`) -/

section Remarks

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Remark 1 (second-moment sufficiency)**: for two nominal distributions with the same
second-moment matrix (`secondMomentMatrix P₁ id = secondMomentMatrix P₂ id`), the worst-case
expected quadratic form over the type-2 Wasserstein ball of radius `r > 0` coincides. -/
theorem sdqo_depends_only_on_secondMoment [Nonempty ι]
    {P₁ P₂ : Measure (EuclideanSpace ℝ ι)} (hac₁ : P₁ ≪ volume) (hac₂ : P₂ ≪ volume)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hfin₁ : TauCeti.HasFiniteMoment 2 P₁) (hfin₂ : TauCeti.HasFiniteMoment 2 P₂)
    (hmom : secondMomentMatrix P₁ id = secondMomentMatrix P₂ id)
    {C : Matrix ι ι ℝ} (hC : C.IsHermitian) (hCpos : 0 < hC.maxEigenvalue)
    {r : ℝ} (hr : 0 < r) :
    sSup { val : ℝ | ∃ P ∈ ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ P₁ r,
      val = ∫ z : EuclideanSpace ℝ ι, z.ofLp ⬝ᵥ C *ᵥ z.ofLp ∂P } =
    sSup { val : ℝ | ∃ P ∈ ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ P₂ r,
      val = ∫ z : EuclideanSpace ℝ ι, z.ofLp ⬝ᵥ C *ᵥ z.ofLp ∂P } := by
  have h1 := (sdqo_duality_of_maxEigenvalue_pos hac₁ hfin₁ hC hCpos hr).2.2.2.2.2.2
  have h2 := (sdqo_duality_of_maxEigenvalue_pos hac₂ hfin₂ hC hCpos hr).2.2.2.2.2.2
  rw [h1, h2, hmom]

/-- **Remark 1 (asymptotic limit of `γ*(r)`)**: for `0 < λ_max(C)` and `M₀.PosDef`, the optimal
multiplier `γ*(r)` converges to `λ_max(C)` as `r → ∞`. -/
theorem tendsto_sdqoOptimalGamma_atTop [Nonempty ι]
    {C M₀ : Matrix ι ι ℝ} (hC : C.IsHermitian) (hCpos : 0 < hC.maxEigenvalue) (hM₀ : M₀.PosDef) :
    Tendsto (fun r : ℝ ↦ if hr : 0 < r then sdqoOptimalGamma hC hCpos hM₀ hr else 0)
      atTop (𝓝 hC.maxEigenvalue) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let m : ι → ℝ := fun i ↦ ⟪hC.eigenvectorBasis i, M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ
  have hm_pos : ∀ i : ι, 0 < m i := fun i ↦ by
    simp only [m, Matrix.inner_toEuclideanLin_eq_dotProduct]
    exact hM₀.dotProduct_mulVec_pos fun h ↦
      hC.eigenvectorBasis.orthonormal.ne_zero i (by ext j; exact congrFun h j)
  set γ₁ := hC.maxEigenvalue + ε / 2
  have hγ₁_gt : hC.maxEigenvalue < γ₁ := by
    dsimp only [γ₁]
    linarith
  let B := sdqoTransportGap C M₀ γ₁
  have hB_nn : 0 ≤ B := by
    have hA : (γ₁ • (1 : Matrix ι ι ℝ) - C).PosDef := (posDef_gamma_smul_one_sub_iff hC).mpr hγ₁_gt
    have hne : ∀ i : ι, γ₁ - hC.eigenvalues i ≠ 0 := fun i ↦ by
      linarith [hC.eigenvalues_le_maxEigenvalue i]
    rw [show B = sdqoTransportGap C M₀ γ₁ from rfl, sdqoTransportGap_spectral hC hA.isUnit hne]
    exact Finset.sum_nonneg fun i _ ↦
      div_nonneg (mul_nonneg (hm_pos i).le (sq_nonneg _)) (sq_nonneg _)
  refine ⟨max 1 (Real.sqrt B + 1), fun r hr ↦ ?_⟩
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hr_pos : 0 < r := lt_of_lt_of_le one_pos hr1
  have hrB : Real.sqrt B < r :=
    lt_of_lt_of_le (by linarith [le_max_right (1 : ℝ) (Real.sqrt B + 1)]) hr
  have hB_lt_r2 : B < r ^ 2 := by
    calc B = (Real.sqrt B) ^ 2 := (Real.sq_sqrt hB_nn).symm
      _ < r ^ 2 := by nlinarith [Real.sqrt_nonneg B]
  rw [dite_eq_left hr_pos, Real.dist_eq]
  obtain ⟨hγ_gt, hgap⟩ := sdqoOptimalGamma_spec hC hCpos hM₀ hr_pos
  have hγ_lt_γ₁ : sdqoOptimalGamma hC hCpos hM₀ hr_pos < γ₁ := by
    by_contra hge
    push Not at hge
    have hA₁ : (γ₁ • (1 : Matrix ι ι ℝ) - C).PosDef := (posDef_gamma_smul_one_sub_iff hC).mpr hγ₁_gt
    have hA_opt : (sdqoOptimalGamma hC hCpos hM₀ hr_pos • (1 : Matrix ι ι ℝ) - C).PosDef :=
      (posDef_gamma_smul_one_sub_iff hC).mpr hγ_gt
    have hne₁ : ∀ i : ι, γ₁ - hC.eigenvalues i ≠ 0 := fun i ↦ by
      linarith [hC.eigenvalues_le_maxEigenvalue i]
    have hne_opt : ∀ i : ι, sdqoOptimalGamma hC hCpos hM₀ hr_pos - hC.eigenvalues i ≠ 0 :=
      fun i ↦ by linarith [hC.eigenvalues_le_maxEigenvalue i]
    have hgap_le : sdqoTransportGap C M₀ (sdqoOptimalGamma hC hCpos hM₀ hr_pos) ≤ B := by
      rw [sdqoTransportGap_spectral hC hA_opt.isUnit hne_opt,
        show B = sdqoTransportGap C M₀ γ₁ from rfl, sdqoTransportGap_spectral hC hA₁.isUnit hne₁]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hx0 : 0 < γ₁ - hC.eigenvalues i := by linarith [hC.eigenvalues_le_maxEigenvalue i]
      exact div_le_div_of_nonneg_left (mul_nonneg (hm_pos i).le (sq_nonneg _))
        (sq_pos_of_pos hx0) (by nlinarith)
    linarith
  rw [abs_of_pos (sub_pos.mpr hγ_gt)]
  dsimp only [γ₁] at hγ_lt_γ₁
  linarith

/-- **Remark 1 (asymptotic quadratic-growth limit)**: for `P₀ ≪ volume` with finite second
moment and `0 < λ_max(C)`, the worst-case expected quadratic form normalized by `r²` converges to
`λ_max(C)` as `r → ∞`. -/
theorem tendsto_sdqoWorstCase_div_sq_atTop [Nonempty ι]
    {P₀ : Measure (EuclideanSpace ℝ ι)} (hac : P₀ ≪ volume) [IsProbabilityMeasure P₀]
    (hfin : TauCeti.HasFiniteMoment 2 P₀)
    {C : Matrix ι ι ℝ} (hC : C.IsHermitian) (hCpos : 0 < hC.maxEigenvalue) :
    Tendsto (fun r : ℝ ↦ (sSup { val : ℝ | ∃ P ∈
        ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ P₀ r,
        val = ∫ z : EuclideanSpace ℝ ι, z.ofLp ⬝ᵥ C *ᵥ z.ofLp ∂P }) / r ^ 2)
      atTop (𝓝 hC.maxEigenvalue) := by
  set M₀ := secondMomentMatrix P₀ id
  have hM₀ : M₀.PosDef := secondMomentMatrix_posDef_of_ac_volume hac hfin
  let m : ι → ℝ := fun i ↦ ⟪hC.eigenvectorBasis i, M₀.toEuclideanLin (hC.eigenvectorBasis i)⟫_ℝ
  have hm_nn : ∀ i : ι, 0 ≤ m i := fun i ↦ by
    simp only [m, Matrix.inner_toEuclideanLin_eq_dotProduct]
    exact hM₀.posSemidef.dotProduct_mulVec_nonneg _
  let Ssum : ℝ := ∑ i : ι, m i * hC.eigenvalues i ^ 2
  let lower : ℝ → ℝ := fun r ↦ hC.maxEigenvalue + (C * M₀).trace / r ^ 2
  let upper : ℝ → ℝ := fun r ↦ (hC.maxEigenvalue + 1 / r) + (C * M₀).trace / r ^ 2 + Ssum / r
  have hlow_lim : Tendsto lower atTop (𝓝 hC.maxEigenvalue) := by
    have h0 : Tendsto (fun r : ℝ ↦ (C * M₀).trace / r ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
    simpa [lower] using tendsto_const_nhds.add h0
  have hupp_lim : Tendsto upper atTop (𝓝 hC.maxEigenvalue) := by
    have h1 : Tendsto (fun r : ℝ ↦ 1 / r) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun r : ℝ ↦ (C * M₀).trace / r ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
    have h3 : Tendsto (fun r : ℝ ↦ Ssum / r) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa [upper] using ((tendsto_const_nhds.add h1).add h2).add h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hupp_lim ?_ ?_
  · refine eventually_atTop.mpr ⟨1, fun r hr ↦ ?_⟩
    have hr_pos : 0 < r := lt_of_lt_of_le one_pos hr
    have hmain := sdqo_duality_of_maxEigenvalue_pos hac hfin hC hCpos hr_pos
    dsimp only at hmain
    set γStar := sdqoOptimalGamma hC hCpos hM₀ hr_pos
    have hγ_gt := (sdqoOptimalGamma_spec hC hCpos hM₀ hr_pos).1
    have hA_opt := hmain.2.1
    have hne : ∀ i : ι, γStar - hC.eigenvalues i ≠ 0 := fun i ↦ by
      linarith [hC.eigenvalues_le_maxEigenvalue i]
    have hspec := sdqoDualObj_spectral (M₀ := M₀) hC hA_opt.isUnit hne r
    have hsum_nn : 0 ≤ ∑ i : ι, m i * hC.eigenvalues i ^ 2 / (γStar - hC.eigenvalues i) := by
      refine Finset.sum_nonneg fun i _ ↦ div_nonneg (mul_nonneg (hm_nn i) (sq_nonneg _)) ?_
      linarith [hC.eigenvalues_le_maxEigenvalue i]
    have hsSup_eq : sSup { val : ℝ | ∃ P ∈
        ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ P₀ r,
        val = ∫ z : EuclideanSpace ℝ ι, z.ofLp ⬝ᵥ C *ᵥ z.ofLp ∂P } =
        sdqoDualObj C M₀ r γStar :=
      hmain.2.2.2.2.2.1.csSup_eq
    rw [hsSup_eq, hspec]
    have hge : hC.maxEigenvalue * r ^ 2 + (C * M₀).trace ≤
        γStar * r ^ 2 + (C * M₀).trace +
          ∑ i : ι, m i * hC.eigenvalues i ^ 2 / (γStar - hC.eigenvalues i) := by
      nlinarith [sq_pos_of_pos hr_pos]
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
    rw [show lower r = (hC.maxEigenvalue * r ^ 2 + (C * M₀).trace) / r ^ 2 by
      dsimp only [lower]; field_simp]
    exact div_le_div_of_nonneg_right hge hr2_pos.le
  · refine eventually_atTop.mpr ⟨1, fun r hr ↦ ?_⟩
    have hr_pos : 0 < r := lt_of_lt_of_le one_pos hr
    have hmain := sdqo_duality_of_maxEigenvalue_pos hac hfin hC hCpos hr_pos
    dsimp only at hmain
    set γ₁ := hC.maxEigenvalue + 1 / r
    have hγ₁_gt : hC.maxEigenvalue < γ₁ := by
      have : 0 < 1 / r := one_div_pos.mpr hr_pos
      dsimp only [γ₁]
      linarith
    have hγ₁_nn : 0 ≤ γ₁ := (hCpos.trans hγ₁_gt).le
    have hA₁ : (γ₁ • (1 : Matrix ι ι ℝ) - C).PosDef :=
      (posDef_gamma_smul_one_sub_iff hC).mpr hγ₁_gt
    have hne : ∀ i : ι, γ₁ - hC.eigenvalues i ≠ 0 := fun i ↦ by
      linarith [hC.eigenvalues_le_maxEigenvalue i]
    have hsSup_le : sSup { val : ℝ | ∃ P ∈
        ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ P₀ r,
        val = ∫ z : EuclideanSpace ℝ ι, z.ofLp ⬝ᵥ C *ᵥ z.ofLp ∂P } ≤
        sdqoDualObj C M₀ r γ₁ := by
      rw [hmain.2.2.2.2.2.1.csSup_eq]
      exact hmain.2.2.2.2.1.2 ⟨γ₁, hγ₁_nn, hA₁, rfl⟩
    rw [sdqoDualObj_spectral (M₀ := M₀) hC hA₁.isUnit hne r] at hsSup_le
    have hsum_le : ∑ i : ι, m i * hC.eigenvalues i ^ 2 / (γ₁ - hC.eigenvalues i) ≤ Ssum * r := by
      calc ∑ i : ι, m i * hC.eigenvalues i ^ 2 / (γ₁ - hC.eigenvalues i)
          ≤ ∑ i : ι, m i * hC.eigenvalues i ^ 2 / (1 / r) := by
            refine Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_left
              (mul_nonneg (hm_nn i) (sq_nonneg _)) (one_div_pos.mpr hr_pos) ?_
            have := hC.eigenvalues_le_maxEigenvalue i
            dsimp only [γ₁]
            linarith
        _ = Ssum / (1 / r) := (Finset.sum_div _ _ _).symm
        _ = Ssum * r := by field_simp
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
    have hle_num : sSup { val : ℝ | ∃ P ∈
        ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ P₀ r,
        val = ∫ z : EuclideanSpace ℝ ι, z.ofLp ⬝ᵥ C *ᵥ z.ofLp ∂P } ≤
        γ₁ * r ^ 2 + (C * M₀).trace + Ssum * r := hsSup_le.trans (by linarith)
    have hupper_eq : upper r = (γ₁ * r ^ 2 + (C * M₀).trace + Ssum * r) / r ^ 2 := by
      have hr0 := hr_pos.ne'
      simp only [upper, γ₁]
      field_simp
    rw [hupper_eq]
    exact div_le_div_of_nonneg_right hle_num hr2_pos.le

/-- **Remark 2 (Gaussian stability of the worst-case distribution)**: pushing forward a
multivariate Gaussian `N(m, S₀)` by `γ (γ I - C)⁻¹` yields `N(γ (γ I - C)⁻¹ m, L S₀ Lᵀ)`. -/
theorem sdqoPushforward_multivariateGaussian (m : EuclideanSpace ℝ ι)
    {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosSemidef) (C : Matrix ι ι ℝ) (γ : ℝ) :
    let L := γ • (γ • (1 : Matrix ι ι ℝ) - C)⁻¹
    sdqoPushforward C γ (multivariateGaussian m S₀) =
      multivariateGaussian (L.toEuclideanLin m) (L * S₀ * Lᵀ) := by
  intro L
  rw [sdqoPushforward_def]
  have h := TauCeti.Probability.map_affine_multivariateGaussian m hS₀ L 0
  simpa only [add_zero] using h

/-- **Remark 2 (covariance of the worst-case Gaussian for nominal white noise `N(0, I)`)**:
the worst-case pushforward distribution `P*` of `N(0, I)` is centered Gaussian with covariance
`γ² ((γ I - C)⁻¹)²`. -/
theorem covMatrix_sdqoPushforward_multivariateGaussian_one
    {C : Matrix ι ι ℝ} (hC : C.IsHermitian) (γ : ℝ) :
    TauCeti.covMatrix (sdqoPushforward C γ
      (multivariateGaussian (0 : EuclideanSpace ℝ ι) 1)) =
      γ ^ 2 • ((γ • (1 : Matrix ι ι ℝ) - C)⁻¹ * (γ • (1 : Matrix ι ι ℝ) - C)⁻¹) := by
  have h1 : (1 : Matrix ι ι ℝ).PosSemidef := Matrix.PosDef.one.posSemidef
  rw [sdqoPushforward_multivariateGaussian 0 h1 C γ, map_zero]
  let L := γ • (γ • (1 : Matrix ι ι ℝ) - C)⁻¹
  have hL_psd : (L * 1 * Lᵀ).PosSemidef := by
    rw [Matrix.mul_one]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose L
  rw [TauCeti.Probability.covMatrix_multivariateGaussian 0 hL_psd, Matrix.mul_one]
  have hCsym : Cᵀ = C := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hC.eq
  have hAsym : (γ • (1 : Matrix ι ι ℝ) - C)ᵀ = γ • (1 : Matrix ι ι ℝ) - C := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hCsym]
  have hLsym : Lᵀ = L := by
    simp only [L, Matrix.transpose_smul, Matrix.transpose_nonsing_inv, hAsym]
  rw [hLsym]
  simp only [L, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]

/-- **Remark 2 (`Fin 2` witness: nominal white noise yields a correlated worst-case Gaussian)**:
for `C = ![![0, 1], ![1, 0]]`, nominal white noise `P₀ = N(0, I)` (`P₀ ≪ volume`,
`HasFiniteMoment 2 P₀`), and `r = 1`, the optimal worst-case distribution `P*` is centered
Gaussian with strictly positive off-diagonal covariance `(0, 1)`. -/
theorem sdqo_whiteNoise_becomes_correlated_fin_two :
    let P₀ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    ∃ (hac : P₀ ≪ volume) (hfin : TauCeti.HasFiniteMoment 2 P₀)
      (hC : C.IsHermitian) (hCpos : 0 < hC.maxEigenvalue),
      let hM₀ := secondMomentMatrix_posDef_of_ac_volume hac hfin
      let γStar := sdqoOptimalGamma hC hCpos hM₀ one_pos
      let PStar := sdqoPushforward C γStar P₀
      0 < TauCeti.covMatrix PStar 0 1 := by
  let P₀ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 1
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  have hac : P₀ ≪ volume := by
    rw [show P₀ = volume.withDensity (TauCeti.Probability.multivariateGaussianPDF 0 1) from
      TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one 0]
    exact withDensity_absolutelyContinuous _ _
  have hfin : TauCeti.HasFiniteMoment 2 P₀ := by
    have hmem : MemLp id 2 P₀ := ProbabilityTheory.IsGaussian.memLp_two_id
    rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := 0)
      (measurable_const.edist measurable_id).aestronglyMeasurable]
    refine hmem.congr_eNorm (measurable_const.edist measurable_id).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ by simp [eDist_eq_eNorm_sub])
  have hC : C.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [C]
  have hCpos : 0 < hC.maxEigenvalue := by
    let x : Fin 2 → ℝ := ![1, 1]
    have hxC : x ⬝ᵥ C *ᵥ x = 2 := by
      simp [C, x, dotProduct, mulVec, Fin.sum_univ_two]
      norm_num
    have hxx : x ⬝ᵥ x = 2 := by
      simp [x, dotProduct, Fin.sum_univ_two]
      norm_num
    have hle := hC.dotProduct_le_maxEigenvalue_mul x
    rw [hxC, hxx] at hle
    linarith
  refine ⟨hac, hfin, hC, hCpos, ?_⟩
  dsimp only
  set M₀ := secondMomentMatrix P₀ id
  set hM₀ := secondMomentMatrix_posDef_of_ac_volume hac hfin
  set γStar := sdqoOptimalGamma hC hCpos hM₀ one_pos
  have hγ_gt : hC.maxEigenvalue < γStar := (sdqoOptimalGamma_spec hC hCpos hM₀ one_pos).1
  have h1_le : 1 ≤ hC.maxEigenvalue := by
    let x : Fin 2 → ℝ := ![1, 1]
    have hxC : x ⬝ᵥ C *ᵥ x = 2 := by
      simp [C, x, dotProduct, mulVec, Fin.sum_univ_two]
      norm_num
    have hxx : x ⬝ᵥ x = 2 := by
      simp [x, dotProduct, Fin.sum_univ_two]
      norm_num
    have hle := hC.dotProduct_le_maxEigenvalue_mul x
    rw [hxC, hxx] at hle
    linarith
  have hγ1 : 1 < γStar := lt_of_le_of_lt h1_le hγ_gt
  have hdet_pos : 0 < γStar ^ 2 - 1 := by nlinarith
  let A : Matrix (Fin 2) (Fin 2) ℝ := γStar • (1 : Matrix (Fin 2) (Fin 2) ℝ) - C
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    (γStar ^ 2 - 1)⁻¹ • Matrix.of ![![γStar, 1], ![1, γStar]]
  have hAB : A * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, C, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  have hAinv : A⁻¹ = B := Matrix.inv_eq_right_inv hAB
  rw [covMatrix_sdqoPushforward_multivariateGaussian_one hC γStar,
    show (γStar • (1 : Matrix (Fin 2) (Fin 2) ℝ) - C)⁻¹ = B from hAinv]
  have hB2_01 : (B * B) 0 1 = 2 * γStar / (γStar ^ 2 - 1) ^ 2 := by
    simp only [B, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    field_simp
    ring
  simp only [Matrix.smul_apply, smul_eq_mul, hB2_01]
  positivity

end Remarks

/-! ### Source Discrepancy Counterexamples (`main.tex:236, 245`) -/

section ErrataCounterexamples

/-- **Negative-eigenvalue counterexample (`main.tex:245`)**: on `EuclideanSpace ℝ (Fin 1)` with
nominal measure `P₀ = multivariateGaussian 0 1` (`P₀ ≪ volume`, `IsProbabilityMeasure P₀`,
`HasFiniteMoment 2 P₀`, `secondMomentMatrix P₀ id = 1`), `C = -1`, and radius `r = 2`, we have
`λ_max(C) = -1 ≠ 0` while the algebraic transport-gap equation
`sdqoTransportGap C (secondMomentMatrix P₀ id) γ = r²` has no solution `γ ≥ 0` (since
`sdqoTransportGap (-1) 1 γ = 1 / (γ + 1)² ≤ 1 < 4` for all `γ ≥ 0`). -/
theorem sdqo_counterexample_neg_maxEigenvalue :
    let P₀ : Measure (EuclideanSpace ℝ (Fin 1)) := multivariateGaussian 0 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := -(1 : Matrix (Fin 1) (Fin 1) ℝ)
    P₀ ≪ volume ∧
    IsProbabilityMeasure P₀ ∧
    TauCeti.HasFiniteMoment 2 P₀ ∧
    secondMomentMatrix P₀ id = 1 ∧
    ∃ hC : C.IsHermitian,
      hC.maxEigenvalue ≠ 0 ∧
      hC.maxEigenvalue = -1 ∧
      ∀ γ : ℝ, 0 ≤ γ →
        sdqoTransportGap C (secondMomentMatrix P₀ id) γ ≠ (2 : ℝ) ^ 2 := by
  let P₀ : Measure (EuclideanSpace ℝ (Fin 1)) := multivariateGaussian 0 1
  let C : Matrix (Fin 1) (Fin 1) ℝ := -(1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hac : P₀ ≪ volume := by
    rw [show P₀ = volume.withDensity (TauCeti.Probability.multivariateGaussianPDF 0 1) from
      TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one 0]
    exact withDensity_absolutelyContinuous _ _
  have hmem : MemLp id 2 P₀ := ProbabilityTheory.IsGaussian.memLp_two_id
  have hfin : TauCeti.HasFiniteMoment 2 P₀ := by
    rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := 0)
      (measurable_const.edist measurable_id).aestronglyMeasurable]
    exact hmem.congr_eNorm (measurable_const.edist measurable_id).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ by simp [eDist_eq_eNorm_sub])
  have hmom : secondMomentMatrix P₀ id = 1 := by
    have hmean : ∫ z : EuclideanSpace ℝ (Fin 1), id z ∂P₀ = 0 := by
      ext i
      have hi : Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦ z) P₀ := hmem.integrable one_le_two
      have heval := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i) hi
      change (∫ z : EuclideanSpace ℝ (Fin 1), z ∂P₀) i = 0
      have hproj : (EuclideanSpace.proj i) (∫ z : EuclideanSpace ℝ (Fin 1), z ∂P₀) =
          (∫ z : EuclideanSpace ℝ (Fin 1), z ∂P₀) i := rfl
      rw [← hproj, ← heval]
      have h0 := TauCeti.Probability.integral_eval_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ) i
      simpa [P₀] using h0
    rw [secondMomentMatrix_eq_covMatrix_add_outer hmem, Measure.map_id, hmean]
    have hcov : TauCeti.covMatrix P₀ = 1 :=
      TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosDef.one.posSemidef
    have houter : Matrix.vecMulVec (0 : EuclideanSpace ℝ (Fin 1)).ofLp
        (0 : EuclideanSpace ℝ (Fin 1)).ofLp = 0 := by
      ext i j
      simp [Matrix.vecMulVec_apply]
    rw [hcov, houter, add_zero]
  have hC : C.IsHermitian := Matrix.isHermitian_one.neg
  have hmax : hC.maxEigenvalue = -1 := by
    simpa only [Matrix.IsHermitian.minEigenvalue_one, neg_eq_iff_eq_neg] using
      Matrix.IsHermitian.maxEigenvalue_neg (Matrix.isHermitian_one (n := Fin 1) (α := ℝ))
  refine ⟨hac, inferInstance, hfin, hmom, hC, by linarith, hmax, fun γ hγ ↦ ?_⟩
  rw [hmom]
  have h1 : γ • (1 : Matrix (Fin 1) (Fin 1) ℝ) - C = (γ + 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    simp only [C, sub_neg_eq_add, add_smul, one_smul]
  have hinv : (γ • (1 : Matrix (Fin 1) (Fin 1) ℝ) - C)⁻¹ =
      (γ + 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [h1]
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ (by linarith), one_smul, Matrix.one_mul]
  have hgap : sdqoTransportGap C 1 γ = 1 / (γ + 1) ^ 2 := by
    rw [sdqoTransportGap_def, hinv, Matrix.mul_one]
    simp only [smul_smul, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, Matrix.trace, Matrix.diag, Fin.sum_univ_one, sq, Matrix.mul_apply]
    field_simp [show γ + 1 ≠ 0 by linarith]
    ring
  rw [hgap]
  have hle : 1 / (γ + 1) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  linarith

/-- One-dimensional Cauchy probability density on `EuclideanSpace ℝ (Fin 1)`. -/
def cauchyDensityOne (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (Real.pi * (1 + x 0 ^ 2))⁻¹

theorem cauchyDensityOne_def (x : EuclideanSpace ℝ (Fin 1)) :
    cauchyDensityOne x = (Real.pi * (1 + x 0 ^ 2))⁻¹ := rfl

/-- One-dimensional Cauchy distribution on `EuclideanSpace ℝ (Fin 1)`. -/
def cauchyMeasureOne : Measure (EuclideanSpace ℝ (Fin 1)) :=
  volume.withDensity fun x ↦ ENNReal.ofReal (cauchyDensityOne x)

theorem cauchyMeasureOne_def :
    cauchyMeasureOne = volume.withDensity fun x ↦ ENNReal.ofReal (cauchyDensityOne x) := rfl

/-- **Source erratum (`main.tex:236`)**: `main.tex:236` assumes only `P₀ ≪ volume` (omitting finite
second moment `HasFiniteMoment 2 P₀`), which is insufficient: the 1D Cauchy distribution
`cauchyMeasureOne` is a probability measure absolutely continuous w.r.t. Lebesgue measure on
`EuclideanSpace ℝ (Fin 1)` yet fails `HasFiniteMoment 2`. -/
theorem sdqo_counterexample_infinite_secondMoment :
    IsProbabilityMeasure cauchyMeasureOne ∧
      cauchyMeasureOne ≪ volume ∧
      ¬ TauCeti.HasFiniteMoment 2 cauchyMeasureOne := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hmp : MeasurePreserving e volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  have he_apply : ∀ z : EuclideanSpace ℝ (Fin 1), e z = z 0 := fun _ ↦ rfl
  have hmeas_z0 : Measurable (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
  have hpdf_nonneg : ∀ t : ℝ, 0 ≤ (Real.pi * (1 + t ^ 2))⁻¹ := fun t ↦ by positivity
  have hint_real : Integrable (fun t : ℝ ↦ (Real.pi * (1 + t ^ 2))⁻¹) volume := by
    have hpt : (fun t : ℝ ↦ (Real.pi * (1 + t ^ 2))⁻¹) =
        fun t ↦ Real.pi⁻¹ * (1 + t ^ 2)⁻¹ := by
      funext t; rw [mul_inv]
    rw [hpt]
    exact integrable_inv_one_add_sq.const_mul Real.pi⁻¹
  have hlin_mass : ∫⁻ t : ℝ, ENNReal.ofReal ((Real.pi * (1 + t ^ 2))⁻¹) ∂volume = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_real
      (Filter.Eventually.of_forall hpdf_nonneg)]
    have hval : ∫ t : ℝ, (Real.pi * (1 + t ^ 2))⁻¹ ∂volume = 1 := by
      have hpt : (fun t : ℝ ↦ (Real.pi * (1 + t ^ 2))⁻¹) =
          fun t ↦ Real.pi⁻¹ * (1 + t ^ 2)⁻¹ := by
        funext t; rw [mul_inv]
      rw [hpt, integral_const_mul, integral_univ_inv_one_add_sq, inv_mul_cancel₀ Real.pi_ne_zero]
    rw [hval, ENNReal.ofReal_one]
  have huniv : cauchyMeasureOne Set.univ = 1 := by
    rw [cauchyMeasureOne_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    change ∫⁻ x : EuclideanSpace ℝ (Fin 1),
        (fun t : ℝ ↦ ENNReal.ofReal ((Real.pi * (1 + t ^ 2))⁻¹)) (e x) ∂volume = 1
    rw [hmp.lintegral_comp_emb e.measurableEmbedding
      (fun t : ℝ ↦ ENNReal.ofReal ((Real.pi * (1 + t ^ 2))⁻¹))]
    exact hlin_mass
  have hprob : IsProbabilityMeasure cauchyMeasureOne := ⟨huniv⟩
  have hac : cauchyMeasureOne ≪ volume := by
    rw [cauchyMeasureOne_def]
    exact withDensity_absolutelyContinuous _ _
  refine ⟨hprob, hac, ?_⟩
  intro hfin
  have hint_norm_sq : Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2) cauchyMeasureOne :=
    hfin.memLp_id.norm.integrable_sq
  have hmeas_dens : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      ENNReal.ofReal (cauchyDensityOne x)) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_const.mul (measurable_const.add (hmeas_z0.pow_const 2))).inv)
  have hint_prod : Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦
      cauchyDensityOne z * ‖z‖ ^ 2) volume := by
    have hsmul : Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦
        (ENNReal.ofReal (cauchyDensityOne z)).toReal • ‖z‖ ^ 2) volume :=
      (integrable_withDensity_iff_integrable_smul₀' hmeas_dens.aemeasurable
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp hint_norm_sq
    refine hsmul.congr (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [smul_eq_mul, cauchyDensityOne_def, ENNReal.toReal_ofReal (hpdf_nonneg (z 0))]
  have hnorm_fin1 : ∀ z : EuclideanSpace ℝ (Fin 1), ‖z‖ ^ 2 = z 0 ^ 2 := fun z ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [Real.norm_eq_abs, sq_abs]
  have hpt_eq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ cauchyDensityOne z * ‖z‖ ^ 2) =
      (fun t : ℝ ↦ (Real.pi * (1 + t ^ 2))⁻¹ * t ^ 2) ∘ e := by
    funext z
    simp [cauchyDensityOne_def, hnorm_fin1, he_apply]
  rw [hpt_eq] at hint_prod
  have hint_t2 : Integrable (fun t : ℝ ↦ (Real.pi * (1 + t ^ 2))⁻¹ * t ^ 2) volume :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mp hint_prod
  have hint_one : Integrable (fun _ : ℝ ↦ (1 : ℝ)) volume := by
    have hsum : Integrable (fun t : ℝ ↦
        Real.pi * (Real.pi * (1 + t ^ 2))⁻¹ + Real.pi * ((Real.pi * (1 + t ^ 2))⁻¹ * t ^ 2))
        volume := (hint_real.const_mul Real.pi).add (hint_t2.const_mul Real.pi)
    refine hsum.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h1t : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp
  rcases integrable_const_iff.mp hint_one with h0 | hfin_vol
  · exact one_ne_zero h0
  · exact hfin_vol.measure_univ_lt_top.ne Real.volume_univ

end ErrataCounterexamples

end

end Papers.arxiv_2307_04966
