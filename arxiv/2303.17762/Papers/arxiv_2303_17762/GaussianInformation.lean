module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vudtiwat Ngampruetikorn, David J. Schwab,
   "Generalized Information Bottleneck for Gaussian Variables", arXiv:2303.17762 (v1),
   https://arxiv.org/abs/2303.17762v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Papers.arxiv_2303_17762.Defs
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import PaperLib.InformationTheory.Divergence.AlphaDivergence.Gaussian
import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Gaussian
import PaperLib.InformationTheory.Renyi.Monotonicity
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Rényi and Jeffreys Information for Multivariate Gaussian Variables

Closed-form Rényi and Jeffreys information formulas for multivariate Gaussian variables from
Ngampruetikorn and Schwab (`arXiv:2303.17762v1`, Section 3.1, Appendix A, and Appendix B) under
standard Lean axioms: joint and product-of-marginals Gaussian laws, general-order Rényi
divergence and $I_q(X; Y)$ for $q \in (0, 1) \cup (1, 2]$, order monotonicity of $I_q(X; Y)$,
forward/reverse KL divergences and
$J(X; Y) = \tfrac{1}{2}\mathrm{tr}(\Sigma_X \Sigma_{X|Y}^{-1} - I)$, distinctness of Jeffreys
information from Rényi $q$-information, divergence for $q > 2$, limiting orders
$I_2(X; Y) = 2 I(X; Y)$, $\lim_{q \to 1} I_q(X; Y) = I(X; Y)$, $\lim_{q \to 0^+} I_q(X; Y) = 0$,
and $q$-independence of differential Rényi mutual information $S_q(X) + S_q(Y) - S_q(X, Y)$.

## Source correspondence

* `main.tex`: `\label{eq:I_q_gauss}`,
  `\label{eq:shannon_info}`.

## Formalization Notes

* In `arXiv:2303.17762v1`, Appendix A, Eqs. `(A3)`–`(A4)` (`\label{eq:P_XY}` and
  `\label{eq:P_XP_Y}`), the intermediate Gaussian density displays omit the factor of $1/2$ in the
  quadratic-form exponent, whereas Eq. `(A5)` and Eq. `(5)` use the normalized Gaussian density
  with $-\tfrac{1}{2}$ in the
  exponent. Formalized with the normalized density in `toRealRenyiInfo_gaussian` and witnessed by
  `erratum_appendixA_density_counterexample`.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Matrix Real TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2303_17762

/-! ### 1. Joint and product-of-marginals Gaussian measures -/

section GaussianJoint
variable {ιX ιY : Type*} [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY]

/-- Joint bivariate Gaussian distribution $P_{XY}$ on
`EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY` induced by `multivariateGaussian μ S` along
`EuclideanSpace.sumEquivProd`. -/
noncomputable def jointGaussianMeasure (μ : EuclideanSpace ℝ (ιX ⊕ ιY))
    (S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ) :
    Measure (EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY) :=
  (multivariateGaussian μ S).map EuclideanSpace.sumEquivProd

/-- Definitional unfolding of `jointGaussianMeasure`. -/
theorem jointGaussianMeasure_def (μ : EuclideanSpace ℝ (ιX ⊕ ιY))
    (S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ) :
    jointGaussianMeasure μ S = (multivariateGaussian μ S).map EuclideanSpace.sumEquivProd := by
  rfl

instance instIsProbabilityMeasureJointGaussianMeasure (μ : EuclideanSpace ℝ (ιX ⊕ ιY))
    (S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ) :
    IsProbabilityMeasure (jointGaussianMeasure μ S) := by
  rw [jointGaussianMeasure_def]; infer_instance

/-- First marginal $P_X$ of a joint multivariate Gaussian $P_{XY} = \mathcal{N}(\mu, \Sigma)$. -/
theorem jointGaussianMeasure_fst_eq (μ : EuclideanSpace ℝ (ιX ⊕ ιY))
    {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosSemidef) :
    (jointGaussianMeasure μ S).fst =
      multivariateGaussian (WithLp.toLp 2 fun i ↦ μ (Sum.inl i)) S.toBlocks₁₁ := by
  rw [jointGaussianMeasure_def, Measure.fst,
    Measure.map_map measurable_fst EuclideanSpace.sumEquivProd.continuous.measurable]
  exact map_comp_multivariateGaussian μ hS Sum.inl

/-- Second marginal $P_Y$ of a joint multivariate Gaussian $P_{XY} = \mathcal{N}(\mu, \Sigma)$. -/
theorem jointGaussianMeasure_snd_eq (μ : EuclideanSpace ℝ (ιX ⊕ ιY))
    {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosSemidef) :
    (jointGaussianMeasure μ S).snd =
      multivariateGaussian (WithLp.toLp 2 fun j ↦ μ (Sum.inr j)) S.toBlocks₂₂ := by
  rw [jointGaussianMeasure_def, Measure.snd,
    Measure.map_map measurable_snd EuclideanSpace.sumEquivProd.continuous.measurable]
  exact map_comp_multivariateGaussian μ hS Sum.inr

/-- Product of marginals $P_X \otimes P_Y$ equals the joint Gaussian law with block-diagonal
independent covariance $\bar{\Sigma} = \mathrm{diag}(\Sigma_X, \Sigma_Y)$. -/
theorem jointGaussianMeasure_fst_prod_snd_eq (μ : EuclideanSpace ℝ (ιX ⊕ ιY))
    {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef) :
    (jointGaussianMeasure μ S).fst.prod (jointGaussianMeasure μ S).snd =
      jointGaussianMeasure μ (indepBlockCov S.toBlocks₁₁ S.toBlocks₂₂) := by
  set Sbar := indepBlockCov S.toBlocks₁₁ S.toBlocks₂₂
  have hSbar := posDef_indepBlockCov (posDef_toBlocks₁₁ hS) (posDef_toBlocks₂₂ hS)
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map
    (measurable_fst.comp EuclideanSpace.sumEquivProd.continuous.measurable).aemeasurable
    (measurable_snd.comp EuclideanSpace.sumEquivProd.continuous.measurable).aemeasurable).mp
    ((indepFun_sumEquivProd_multivariateGaussian_iff μ hSbar.posSemidef).mpr
      (indepBlockCov_toBlocks₁₂ S.toBlocks₁₁ S.toBlocks₂₂))
  have h1 : (jointGaussianMeasure μ S).fst =
      (multivariateGaussian μ Sbar).map fun x ↦ (EuclideanSpace.sumEquivProd x).1 := by
    rw [jointGaussianMeasure_fst_eq μ hS.posSemidef,
      ← indepBlockCov_toBlocks₁₁ S.toBlocks₁₁ S.toBlocks₂₂,
      ← jointGaussianMeasure_fst_eq μ hSbar.posSemidef, jointGaussianMeasure_def, Measure.fst,
      Measure.map_map measurable_fst EuclideanSpace.sumEquivProd.continuous.measurable]; rfl
  have h2 : (jointGaussianMeasure μ S).snd =
      (multivariateGaussian μ Sbar).map fun x ↦ (EuclideanSpace.sumEquivProd x).2 := by
    rw [jointGaussianMeasure_snd_eq μ hS.posSemidef,
      ← indepBlockCov_toBlocks₂₂ S.toBlocks₁₁ S.toBlocks₂₂,
      ← jointGaussianMeasure_snd_eq μ hSbar.posSemidef, jointGaussianMeasure_def, Measure.snd,
      Measure.map_map measurable_snd EuclideanSpace.sumEquivProd.continuous.measurable]; rfl
  rw [h1, h2]; exact hmap.symm

/-- Rényi $q$-information of a joint Gaussian equals the Rényi $q$-divergence between
$\mathcal{N}(\mu, \Sigma)$ and $\mathcal{N}(\mu, \bar{\Sigma})$. -/
theorem renyiInfo_gaussian_eq_renyiDiv (q : ℝ≥0∞) (μ : EuclideanSpace ℝ (ιX ⊕ ιY))
    {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef) :
    renyiInfo q (jointGaussianMeasure μ S) =
      renyiDiv q (multivariateGaussian μ S)
        (multivariateGaussian μ (indepBlockCov S.toBlocks₁₁ S.toBlocks₂₂)) := by
  rw [renyiInfo_def, jointGaussianMeasure_fst_prod_snd_eq μ hS, jointGaussianMeasure_def,
    jointGaussianMeasure_def]
  exact renyiDiv_map_measurableEquiv q EuclideanSpace.sumEquivProd.toHomeomorph.toMeasurableEquiv

private lemma klDiv_gaussian_joint_indep_eq (μ : EuclideanSpace ℝ (ιX ⊕ ιY))
    {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef) :
    klDiv (jointGaussianMeasure μ S)
      ((jointGaussianMeasure μ S).fst.prod (jointGaussianMeasure μ S).snd) =
      klDiv (multivariateGaussian μ S)
        (multivariateGaussian μ (indepBlockCov S.toBlocks₁₁ S.toBlocks₂₂)) := by
  simpa only [renyiInfo_def, renyiDiv_one] using renyiInfo_gaussian_eq_renyiDiv 1 μ hS

private lemma klDiv_gaussian_indep_joint_eq (μ : EuclideanSpace ℝ (ιX ⊕ ιY))
    {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef) :
    klDiv ((jointGaussianMeasure μ S).fst.prod (jointGaussianMeasure μ S).snd)
      (jointGaussianMeasure μ S) =
      klDiv (multivariateGaussian μ (indepBlockCov S.toBlocks₁₁ S.toBlocks₂₂))
        (multivariateGaussian μ S) := by
  rw [← renyiDiv_one, ← renyiDiv_one, jointGaussianMeasure_fst_prod_snd_eq μ hS,
    jointGaussianMeasure_def, jointGaussianMeasure_def]
  exact renyiDiv_map_measurableEquiv 1 EuclideanSpace.sumEquivProd.toHomeomorph.toMeasurableEquiv

/-- Jeffreys information of a joint Gaussian equals the symmetrized Jeffreys divergence between
$\mathcal{N}(\mu, \Sigma)$ and $\mathcal{N}(\mu, \bar{\Sigma})$. -/
theorem jeffreysInfo_gaussian_eq_paperJeffreysDiv (μ : EuclideanSpace ℝ (ιX ⊕ ιY))
    {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef) :
    jeffreysInfo (jointGaussianMeasure μ S) =
      paperJeffreysDiv (multivariateGaussian μ S)
        (multivariateGaussian μ (indepBlockCov S.toBlocks₁₁ S.toBlocks₂₂)) := by
  simp only [jeffreysInfo_def, paperJeffreysDiv_def, jeffreysDiv_def,
    klDiv_gaussian_joint_indep_eq μ hS, klDiv_gaussian_indep_joint_eq μ hS]

end GaussianJoint

/-! ### 2. General-order Gaussian Rényi divergence and Appendix A -/

section GaussianRenyi

private lemma integral_multivariateGaussianPDFReal_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∫ x : EuclideanSpace ℝ ι, multivariateGaussianPDFReal μ S x = 1 := by
  have hwd := integral_withDensity_ofReal (μ := (volume : Measure (EuclideanSpace ℝ ι)))
    (measurable_multivariateGaussianPDFReal μ S).aemeasurable
    (Filter.Eventually.of_forall (multivariateGaussianPDFReal_nonneg μ S))
    (fun _ : EuclideanSpace ℝ ι ↦ (1 : ℝ))
  simp_rw [← multivariateGaussianPDF_def] at hwd
  rw [← multivariateGaussian_eq_withDensity hS μ, integral_const, probReal_univ,
    smul_eq_mul, mul_one] at hwd
  simpa using hwd.symm

private lemma rpow_mul_rpow_same_mean_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    {q : ℝ} (hP : (q • S₁⁻¹ + (1 - q) • S₂⁻¹).PosDef) (x : EuclideanSpace ℝ ι) :
    let P := q • S₁⁻¹ + (1 - q) • S₂⁻¹
    multivariateGaussianPDFReal μ S₁ x ^ q * multivariateGaussianPDFReal μ S₂ x ^ (1 - q) =
      (P.det ^ (-(1 : ℝ) / 2) / (S₁.det ^ (q / 2) * S₂.det ^ ((1 - q) / 2))) *
        multivariateGaussianPDFReal μ P⁻¹ x := by
  intro P
  have hdet₁ := hS₁.det_pos; have hdet₂ := hS₂.det_pos; have hdetP : 0 < P.det := hP.det_pos
  have hPinv_inv : P⁻¹⁻¹ = P := Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul P hdetP.ne'.isUnit)
  have hdetPinv : (P⁻¹).det ^ (-(1 : ℝ) / 2) = P.det ^ (1 / 2 : ℝ) := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, ← Real.rpow_neg_one, ← Real.rpow_mul hdetP.le]
    congr 1; ring
  have hdet_eq : S₁.det ^ (-(1 : ℝ) / 2 * q) * S₂.det ^ (-(1 : ℝ) / 2 * (1 - q)) =
      (P.det ^ (-(1 : ℝ) / 2) / (S₁.det ^ (q / 2) * S₂.det ^ ((1 - q) / 2))) *
        (P⁻¹).det ^ (-(1 : ℝ) / 2) := by
    rw [hdetPinv, show (P.det ^ (-(1 : ℝ) / 2) / (S₁.det ^ (q / 2) * S₂.det ^ ((1 - q) / 2))) *
        P.det ^ (1 / 2 : ℝ) = (P.det ^ (-(1 : ℝ) / 2) * P.det ^ (1 / 2 : ℝ)) /
          (S₁.det ^ (q / 2) * S₂.det ^ ((1 - q) / 2)) by ring, ← Real.rpow_add hdetP,
      show -(1 : ℝ) / 2 + 1 / 2 = 0 by norm_num, Real.rpow_zero, one_div, mul_inv,
      ← Real.rpow_neg hdet₁.le, ← Real.rpow_neg hdet₂.le]; congr 1 <;> congr 1 <;> ring
  have hexp_eq : Real.exp (-⟪x - μ, S₁⁻¹.toEuclideanLin (x - μ)⟫ / 2) ^ q *
      Real.exp (-⟪x - μ, S₂⁻¹.toEuclideanLin (x - μ)⟫ / 2) ^ (1 - q) =
      Real.exp (-⟪x - μ, (P⁻¹)⁻¹.toEuclideanLin (x - μ)⟫ / 2) := by
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, hPinv_inv]
    congr 1; simp [P, inner_add_right, inner_smul_right]; ring
  rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def,
    multivariateGaussianPDFReal_def]; dsimp only
  rw [Real.mul_rpow (by positivity) (Real.exp_nonneg _),
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hdet₁.le _),
    Real.mul_rpow (by positivity) (Real.exp_nonneg _),
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hdet₂.le _),
    ← Real.rpow_mul hdet₁.le, ← Real.rpow_mul hdet₂.le]
  calc _ = (((2 * π) ^ (-(Fintype.card ι : ℝ) / 2)) ^ q *
        ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2)) ^ (1 - q)) *
        (S₁.det ^ (-(1 : ℝ) / 2 * q) * S₂.det ^ (-(1 : ℝ) / 2 * (1 - q))) *
        (Real.exp (-⟪x - μ, S₁⁻¹.toEuclideanLin (x - μ)⟫ / 2) ^ q *
          Real.exp (-⟪x - μ, S₂⁻¹.toEuclideanLin (x - μ)⟫ / 2) ^ (1 - q)) := by ring
    _ = _ := by rw [← Real.rpow_add (by positivity), add_sub_cancel, Real.rpow_one,
          hdet_eq, hexp_eq]; ring

/-- **Closed-form Rényi divergence for same-mean multivariate Gaussians of general positive order**:
for `0 < q`, `q ≠ 1`, and positive-definite `S₁`, `S₂`, and `P_q = q • S₁⁻¹ + (1 - q) • S₂⁻¹`,
`renyiDiv (ENNReal.ofReal q) (multivariateGaussian μ S₁) (multivariateGaussian μ S₂)` has real
value `(q - 1)⁻¹ * Real.log (P_q.det ^ (-(1 : ℝ) / 2) /
(S₁.det ^ (q / 2) * S₂.det ^ ((1 - q) / 2)))`. -/
theorem toReal_renyiDiv_multivariateGaussian_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≠ 1) (hP : (q • S₁⁻¹ + (1 - q) • S₂⁻¹).PosDef) :
    (renyiDiv (ENNReal.ofReal q) (multivariateGaussian μ S₁) (multivariateGaussian μ S₂)).toReal =
      (q - 1)⁻¹ * Real.log ((q • S₁⁻¹ + (1 - q) • S₂⁻¹).det ^ (-(1 : ℝ) / 2) /
        (S₁.det ^ (q / 2) * S₂.det ^ ((1 - q) / 2))) := by
  set P := q • S₁⁻¹ + (1 - q) • S₂⁻¹
  set C := P.det ^ (-(1 : ℝ) / 2) / (S₁.det ^ (q / 2) * S₂.det ^ ((1 - q) / 2))
  have hdet₁ := hS₁.det_pos; have hdet₂ := hS₂.det_pos; have hdetP := hP.det_pos
  have hC : 0 < C := by positivity
  have hP₂_wd : multivariateGaussian μ S₂ = (volume : Measure (EuclideanSpace ℝ ι)).withDensity
      fun x ↦ ENNReal.ofReal (multivariateGaussianPDFReal μ S₂ x) := by
    rw [multivariateGaussian_eq_withDensity hS₂ μ]; simp_rw [multivariateGaussianPDF_def]
  have hlaw_P : multivariateGaussian μ P⁻¹ = (volume : Measure (EuclideanSpace ℝ ι)).withDensity
      fun x ↦ ENNReal.ofReal (multivariateGaussianPDFReal μ P⁻¹ x) := by
    rw [multivariateGaussian_eq_withDensity hP.inv μ]; simp_rw [multivariateGaussianPDF_def]
  have hint_prod : Integrable (fun x : EuclideanSpace ℝ ι ↦
      multivariateGaussianPDFReal μ S₁ x ^ q * multivariateGaussianPDFReal μ S₂ x ^ (1 - q))
      volume :=
    ((integrable_of_eq_withDensity hlaw_P
      (measurable_multivariateGaussianPDFReal μ P⁻¹).aemeasurable
      (Filter.Eventually.of_forall (multivariateGaussianPDFReal_nonneg μ P⁻¹))).const_mul C).congr
      (Filter.Eventually.of_forall fun x ↦ (rpow_mul_rpow_same_mean_eq μ hS₁ hS₂ hP x).symm)
  have hint_val : (∫ x : EuclideanSpace ℝ ι,
      multivariateGaussianPDFReal μ S₁ x ^ q * multivariateGaussianPDFReal μ S₂ x ^ (1 - q)) =
      C := by
    rw [integral_congr_ae (Filter.Eventually.of_forall (rpow_mul_rpow_same_mean_eq μ hS₁ hS₂ hP)),
      integral_const_mul, integral_multivariateGaussianPDFReal_eq_one μ hP.inv, mul_one]
  have hhell : hellingerIntegral q (multivariateGaussian μ S₁) (multivariateGaussian μ S₂) =
      ENNReal.ofReal C := by
    rw [hellingerIntegral_of_pos_of_ac hq₀
      (multivariateGaussian_absolutelyContinuous_multivariateGaussian μ μ hS₁ hS₂)]
    conv_lhs => rw [hP₂_wd]
    rw [lintegral_withDensity_eq_lintegral_mul₀
      (measurable_multivariateGaussianPDFReal μ S₂).ennreal_ofReal.aemeasurable
      ((Measure.measurable_rnDeriv _ _).pow_const q).aemeasurable, ← hint_val,
      ofReal_integral_eq_lintegral_ofReal hint_prod (Filter.Eventually.of_forall fun x ↦ mul_nonneg
        (Real.rpow_nonneg (multivariateGaussianPDFReal_nonneg μ S₁ x) _)
        (Real.rpow_nonneg (multivariateGaussianPDFReal_nonneg μ S₂ x) _))]
    refine lintegral_congr_ae ?_
    have hdiv := (volume_absolutelyContinuous_multivariateGaussian μ hS₂).ae_le
      (Measure.rnDeriv_eq_div (multivariateGaussian_absolutelyContinuous_volume μ hS₁)
        (multivariateGaussian_absolutelyContinuous_volume μ hS₂))
    filter_upwards [hdiv, rnDeriv_multivariateGaussian hS₁ μ,
      rnDeriv_multivariateGaussian hS₂ μ] with x hx h₁ h₂
    have hp₁ := multivariateGaussianPDFReal_pos hdet₁ μ x
    have hp₂ := multivariateGaussianPDFReal_pos hdet₂ μ x
    dsimp only [Pi.mul_apply]
    rw [← hP₂_wd, hx, h₁, h₂, multivariateGaussianPDF_def, multivariateGaussianPDF_def]; dsimp only
    rw [ENNReal.div_rpow_of_nonneg _ _ hq₀.le,
      ENNReal.ofReal_rpow_of_pos hp₁, ENNReal.ofReal_rpow_of_pos hp₂,
      ENNReal.ofReal_mul (Real.rpow_nonneg hp₁.le _), div_eq_mul_inv, mul_left_comm,
      ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hp₂ _),
      ← ENNReal.ofReal_mul hp₂.le]
    congr 2; conv_lhs => arg 1; rw [← Real.rpow_one (multivariateGaussianPDFReal μ S₂ x)]
    rw [← Real.rpow_neg hp₂.le, ← Real.rpow_add hp₂, sub_eq_add_neg]
  have hnonneg : 0 ≤ (q - 1)⁻¹ * Real.log C := by
    rcases lt_or_gt_of_ne hq₁ with hlt | hgt
    · have hle := hellingerIntegral_le_one (μ := multivariateGaussian μ S₁)
        (ν := multivariateGaussian μ S₂) hlt.le
      rw [hhell, ENNReal.ofReal_le_one] at hle
      exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (sub_nonpos.mpr hlt.le))
        (Real.log_nonpos hC.le hle)
    · have hge := one_le_hellingerIntegral (μ := multivariateGaussian μ S₁)
        (ν := multivariateGaussian μ S₂) hgt
      rw [hhell, ENNReal.one_le_ofReal] at hge
      exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hgt.le)) (Real.log_nonneg hge)
  rw [renyiDiv_ofReal hq₀ hq₁, hhell, ENNReal.log_ofReal_of_pos hC, ← EReal.coe_mul,
    EReal.real_coe_toENNReal, ENNReal.toReal_ofReal hnonneg]

section BlockRenyi

variable {ιX ιY : Type*} [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY]

private lemma det_normRegMatrix_eq {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} :
    (normRegMatrix S).det = (condCov S).det / S.toBlocks₁₁.det := by
  rw [normRegMatrix_def, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
    div_eq_mul_inv]

private lemma det_normRegMatrix_pos {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef) :
    0 < (normRegMatrix S).det := by
  rw [det_normRegMatrix_eq]
  exact div_pos (posDef_condCov hS).det_pos (posDef_toBlocks₁₁ hS).det_pos

private lemma posDef_two_inv_sub_indepBlockCov_inv {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ}
    (hS : S.PosDef) :
    ((2 : ℝ) • S⁻¹ - (indepBlockCov S.toBlocks₁₁ S.toBlocks₂₂)⁻¹).PosDef := by
  set Sbar := indepBlockCov S.toBlocks₁₁ S.toBlocks₂₂
  have hSbar := posDef_indepBlockCov (posDef_toBlocks₁₁ hS) (posDef_toBlocks₂₂ hS)
  set J : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ := Matrix.fromBlocks 1 0 0 (-1)
  have hJ_symm : Jᵀ = J := by simp [J, Matrix.fromBlocks_transpose]
  have hJJ : J * J = 1 := by simp [J, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  have hJ_inj : Function.Injective J.mulVec := fun x y h ↦ by
    simpa [Matrix.mulVec_mulVec, hJJ] using congrArg J.mulVec h
  have hΔ_eq : (2 : ℝ) • Sbar - S = J * S * J := by
    have hfb := Matrix.fromBlocks_toBlocks S
    conv_lhs => rw [← hfb]
    conv_rhs => rw [← hfb]
    ext (i | i) (j | j) <;> simp [Sbar, indepBlockCov_def, J, Matrix.fromBlocks_multiply] <;> ring
  have hΔ_pos : ((2 : ℝ) • Sbar - S).PosDef := by
    rw [hΔ_eq]; simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hJ_symm] using
      hS.conjTranspose_mul_mul_same hJ_inj
  set Δ := (2 : ℝ) • Sbar - S
  have huS := hS.det_pos.ne'.isUnit; have huSbar := hSbar.det_pos.ne'.isUnit
  have hSbar_inv_inj : Function.Injective Sbar⁻¹.mulVec := fun x y h ↦ by
    simpa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Sbar huSbar] using congrArg Sbar.mulVec h
  have hid : (2 : ℝ) • S⁻¹ - Sbar⁻¹ = (2⁻¹ : ℝ) • (Sbar⁻¹ * Δ * Sbar⁻¹) +
      (2⁻¹ : ℝ) • ((Sbar⁻¹ * Δ) * S⁻¹ * (Δ * Sbar⁻¹)) := by
    have h1 : Δ * S⁻¹ * Δ = (4 : ℝ) • (Sbar * S⁻¹ * Sbar) - (4 : ℝ) • Sbar + S := by
      simp only [Δ, sub_mul, mul_sub, smul_mul, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv S huS, Matrix.nonsing_inv_mul S huS, Matrix.mul_one, Matrix.one_mul]
      ext i j; simp; ring
    have h2 : Δ + Δ * S⁻¹ * Δ = (2 : ℝ) • ((2 : ℝ) • (Sbar * S⁻¹ * Sbar) - Sbar) := by
      rw [h1]; ext i j; simp [Δ]; ring
    rw [show (2⁻¹ : ℝ) • (Sbar⁻¹ * Δ * Sbar⁻¹) + (2⁻¹ : ℝ) • ((Sbar⁻¹ * Δ) * S⁻¹ * (Δ * Sbar⁻¹)) =
        (2⁻¹ : ℝ) • (Sbar⁻¹ * (Δ + Δ * S⁻¹ * Δ) * Sbar⁻¹) by
        simp only [Matrix.mul_add, Matrix.add_mul, smul_add, Matrix.mul_assoc],
      h2, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    norm_num
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv Sbar huSbar, Matrix.mul_one]
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul Sbar huSbar, Matrix.one_mul]
  rw [hid]
  have htr_inv : Sbar⁻¹ᵀ = Sbar⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hSbar.inv.isHermitian.eq
  have hterm1 : ((2⁻¹ : ℝ) • (Sbar⁻¹ * Δ * Sbar⁻¹)).PosDef :=
    (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial, htr_inv] using
      hΔ_pos.conjTranspose_mul_mul_same hSbar_inv_inj :
      (Sbar⁻¹ * Δ * Sbar⁻¹).PosDef).smul (by norm_num)
  have hterm2 : ((2⁻¹ : ℝ) • ((Sbar⁻¹ * Δ) * S⁻¹ * (Δ * Sbar⁻¹))).PosSemidef := by
    have htr : (Sbar⁻¹ * Δ)ᵀ = Δ * Sbar⁻¹ := by
      rw [Matrix.transpose_mul, htr_inv, ← Matrix.conjTranspose_eq_transpose_of_trivial,
        hΔ_pos.isHermitian.eq]
    exact (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial, htr] using
      hS.inv.posSemidef.mul_mul_conjTranspose_same (Sbar⁻¹ * Δ) :
      ((Sbar⁻¹ * Δ) * S⁻¹ * (Δ * Sbar⁻¹)).PosSemidef).smul (by norm_num)
  exact hterm1.add_posSemidef hterm2

/-- Positive definiteness of $q \Sigma^{-1} + (1 - q) \bar{\Sigma}^{-1}$ for every
$q \in (0, 2)$ whenever $\Sigma \succ 0$ (Appendix A). -/
theorem posDef_q_inv_add_one_sub_q_indepBlockCov_inv {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ}
    (hS : S.PosDef) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 2) :
    (q • S⁻¹ + (1 - q) • (indepBlockCov S.toBlocks₁₁ S.toBlocks₂₂)⁻¹).PosDef := by
  set Sbar := indepBlockCov S.toBlocks₁₁ S.toBlocks₂₂
  have hSbar := posDef_indepBlockCov (posDef_toBlocks₁₁ hS) (posDef_toBlocks₂₂ hS)
  rcases le_or_gt q 1 with hq1 | hq1
  · exact (hS.inv.smul hq.1).add_posSemidef (hSbar.inv.posSemidef.smul (sub_nonneg.mpr hq1))
  · rw [show q • S⁻¹ + (1 - q) • Sbar⁻¹ = (2 - q) • S⁻¹ + (q - 1) • ((2 : ℝ) • S⁻¹ - Sbar⁻¹) by
      ext i j; simp; ring]
    exact (hS.inv.smul (sub_pos.mpr hq.2)).add
      ((posDef_two_inv_sub_indepBlockCov_inv hS).smul (sub_pos.mpr hq1))

/-- Appendix A block-determinant factorization:
$\det(q \Sigma^{-1} + (1 - q)\bar{\Sigma}^{-1}) =
\det(I - (1 - q)^2 (I - \Sigma_{X|Y}\Sigma_X^{-1})) / (\det \Sigma_Y \det \Sigma_{X|Y})$. -/
theorem det_q_inv_add_one_sub_q_indepBlockCov_inv {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ}
    (hS : S.PosDef) (q : ℝ) :
    (q • S⁻¹ + (1 - q) • (indepBlockCov S.toBlocks₁₁ S.toBlocks₂₂)⁻¹).det =
      (1 - (1 - q) ^ 2 • (1 - normRegMatrix S)).det /
        (S.toBlocks₂₂.det * (condCov S).det) := by
  set Sbar := indepBlockCov S.toBlocks₁₁ S.toBlocks₂₂
  have hX := posDef_toBlocks₁₁ hS; have hY := posDef_toBlocks₂₂ hS
  have hSbar := posDef_indepBlockCov hX hY
  have hprod : q • S⁻¹ + (1 - q) • Sbar⁻¹ = S⁻¹ * (q • Sbar + (1 - q) • S) * Sbar⁻¹ := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul S hS.det_pos.ne'.isUnit,
      Matrix.mul_nonsing_inv Sbar hSbar.det_pos.ne'.isUnit, Matrix.one_mul, Matrix.mul_one]
  have hblocks : q • Sbar + (1 - q) • S = Matrix.fromBlocks S.toBlocks₁₁
      ((1 - q) • S.toBlocks₁₂) ((1 - q) • S.toBlocks₂₁) S.toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks S]
    ext (i | i) (j | j) <;> simp [Sbar, indepBlockCov_def] <;> ring
  have : Invertible S.toBlocks₂₂ :=
    Matrix.invertibleOfIsUnitDet S.toBlocks₂₂ hY.det_pos.ne'.isUnit
  have hschur : S.toBlocks₁₁ -
      ((1 - q) • S.toBlocks₁₂) * S.toBlocks₂₂⁻¹ * ((1 - q) • S.toBlocks₂₁) =
      (1 - (1 - q) ^ 2 • (1 - normRegMatrix S)) * S.toBlocks₁₁ := by
    rw [show ((1 - q) • S.toBlocks₁₂) * S.toBlocks₂₂⁻¹ * ((1 - q) • S.toBlocks₂₁) =
        (1 - q) ^ 2 • (S.toBlocks₁₂ * S.toBlocks₂₂⁻¹ * S.toBlocks₂₁) by
        rw [smul_mul, smul_mul, Matrix.mul_smul, smul_smul, sq],
      show S.toBlocks₁₂ * S.toBlocks₂₂⁻¹ * S.toBlocks₂₁ = S.toBlocks₁₁ - condCov S by
        simp [condCov_def]]
    simp only [sub_mul, Matrix.one_mul, smul_mul, normRegMatrix_def, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul S.toBlocks₁₁ hX.det_pos.ne'.isUnit, Matrix.mul_one]
  rw [hprod, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv, Ring.inverse_eq_inv, hblocks, Matrix.det_fromBlocks₂₂,
    Matrix.invOf_eq_nonsing_inv, hschur, Matrix.det_mul, det_fromBlocks_eq_mul_condCov hS,
    det_indepBlockCov]
  field_simp [hX.det_pos.ne', hY.det_pos.ne', (posDef_condCov hS).det_pos.ne']

private lemma det_ratio_gaussian_renyi {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef)
    (q : ℝ) (hA : 0 < (1 - (1 - q) ^ 2 • (1 - normRegMatrix S)).det) :
    ((1 - (1 - q) ^ 2 • (1 - normRegMatrix S)).det / (S.toBlocks₂₂.det * (condCov S).det)) ^
      (-(1 : ℝ) / 2) /
      ((S.toBlocks₂₂.det * (condCov S).det) ^ (q / 2) *
        (S.toBlocks₂₂.det * S.toBlocks₁₁.det) ^ ((1 - q) / 2)) =
    (((normRegMatrix S).det ^ (1 - q)) /
      (1 - (1 - q) ^ 2 • (1 - normRegMatrix S)).det) ^ (1 / 2 : ℝ) := by
  set A := (1 - (1 - q) ^ 2 • (1 - normRegMatrix S)).det
  have hdetX := (posDef_toBlocks₁₁ hS).det_pos; have hdetY := (posDef_toBlocks₂₂ hS).det_pos
  have hdetXY := (posDef_condCov hS).det_pos; have hdetM := det_normRegMatrix_pos hS
  rw [Real.div_rpow hA.le (mul_pos hdetY hdetXY).le,
    Real.div_rpow (Real.rpow_nonneg hdetM.le _) hA.le,
    Real.mul_rpow hdetY.le hdetXY.le, Real.mul_rpow hdetY.le hdetXY.le,
    Real.mul_rpow hdetY.le hdetX.le,
    det_normRegMatrix_eq, Real.div_rpow hdetXY.le hdetX.le,
    Real.div_rpow (Real.rpow_nonneg hdetXY.le _) (Real.rpow_nonneg hdetX.le _),
    ← Real.rpow_mul hdetXY.le, ← Real.rpow_mul hdetX.le,
    show A ^ (-(1 : ℝ) / 2) = (A ^ (1 / 2 : ℝ))⁻¹ by rw [← Real.rpow_neg hA.le]; congr 1; ring]
  have hY_pow : (S.toBlocks₂₂.det ^ (-(1 : ℝ) / 2))⁻¹ /
      (S.toBlocks₂₂.det ^ (q / 2) * S.toBlocks₂₂.det ^ ((1 - q) / 2)) = 1 := by
    rw [← Real.rpow_neg hdetY.le, ← Real.rpow_add hdetY,
      show -(-(1 : ℝ) / 2) = q / 2 + (1 - q) / 2 by ring,
      div_self (Real.rpow_pos_of_pos hdetY _).ne']
  have hXY_pow : ((condCov S).det ^ (-(1 : ℝ) / 2))⁻¹ / (condCov S).det ^ (q / 2) =
      (condCov S).det ^ ((1 - q) * (1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg hdetXY.le, ← Real.rpow_sub hdetXY]; congr 1; ring
  have hX_pow : (S.toBlocks₁₁.det ^ ((1 - q) / 2))⁻¹ =
      (S.toBlocks₁₁.det ^ ((1 - q) * (1 / 2 : ℝ)))⁻¹ := by congr 2; ring
  calc _ = (A ^ (1 / 2 : ℝ))⁻¹ * ((S.toBlocks₂₂.det ^ (-(1 : ℝ) / 2))⁻¹ /
        (S.toBlocks₂₂.det ^ (q / 2) * S.toBlocks₂₂.det ^ ((1 - q) / 2))) *
      (((condCov S).det ^ (-(1 : ℝ) / 2))⁻¹ / (condCov S).det ^ (q / 2)) *
      (S.toBlocks₁₁.det ^ ((1 - q) / 2))⁻¹ := by ring
    _ = _ := by rw [hY_pow, hXY_pow, hX_pow]; ring

/-- **Closed-form Rényi $q$-information for multivariate Gaussian variables**:
for $q \in (0, 1) \cup (1, 2]$ and $\bar{q} = 1 - q$,
$$I_q(X; Y) = \frac{-1}{2\bar{q}}
\ln \frac{|\Sigma_{X|Y}\Sigma_X^{-1}|^{\bar{q}}}
{|I - \bar{q}^2(I - \Sigma_{X|Y}\Sigma_X^{-1})|}.$$ -/
theorem toRealRenyiInfo_gaussian (μ : EuclideanSpace ℝ (ιX ⊕ ιY))
    {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef)
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioc 1 2) :
    let qbar := 1 - q
    toRealRenyiInfo q (jointGaussianMeasure μ S) =
      (-1 / (2 * qbar)) * Real.log (((normRegMatrix S).det ^ qbar) /
        (1 - qbar ^ 2 • (1 - normRegMatrix S)).det) := by
  intro qbar
  have hq0 : 0 < q := hq.elim (fun h ↦ h.1) (fun h ↦ zero_lt_one.trans h.1)
  have hq1 : q ≠ 1 := hq.elim (fun h ↦ h.2.ne) (fun h ↦ h.1.ne')
  have hSbar := posDef_indepBlockCov (posDef_toBlocks₁₁ hS) (posDef_toBlocks₂₂ hS)
  have hP : (q • S⁻¹ + (1 - q) • (indepBlockCov S.toBlocks₁₁ S.toBlocks₂₂)⁻¹).PosDef := by
    rcases eq_or_lt_of_le (hq.elim (fun h ↦ h.2.le.trans one_le_two) (fun h ↦ h.2)) with rfl | hlt
    · convert posDef_two_inv_sub_indepBlockCov_inv hS using 1
      ext i j; simp; ring
    · exact posDef_q_inv_add_one_sub_q_indepBlockCov_inv hS ⟨hq0, hlt⟩
  have hdetA : 0 < (1 - (1 - q) ^ 2 • (1 - normRegMatrix S)).det := by
    have hdetP := hP.det_pos
    rw [det_q_inv_add_one_sub_q_indepBlockCov_inv hS q] at hdetP
    exact (div_pos_iff_of_pos_right
      (mul_pos (posDef_toBlocks₂₂ hS).det_pos (posDef_condCov hS).det_pos)).mp hdetP
  have hdetM := det_normRegMatrix_pos hS
  rw [toRealRenyiInfo_def, renyiInfo_gaussian_eq_renyiDiv (ENNReal.ofReal q) μ hS,
    toReal_renyiDiv_multivariateGaussian_of_posDef μ hS hSbar hq0 hq1 hP,
    det_q_inv_add_one_sub_q_indepBlockCov_inv hS q, det_fromBlocks_eq_mul_condCov hS,
    det_indepBlockCov, det_ratio_gaussian_renyi hS q hdetA, Real.log_rpow (by positivity)]
  have hcoeff : (q - 1)⁻¹ * (1 / 2 : ℝ) = -1 / (2 * qbar) := by
    dsimp [qbar]; field_simp [sub_ne_zero.mpr hq1, sub_ne_zero.mpr hq1.symm]; ring
  rw [← mul_assoc, hcoeff]

end BlockRenyi

end GaussianRenyi

/-! ### 3. Appendix B: Gaussian KL and Jeffreys information -/

section GaussianJeffreys

variable {ιX ιY : Type*} [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY]

private lemma trace_inv_indepBlockCov_mul_eq {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ}
    (hS : S.PosDef) :
    ((indepBlockCov S.toBlocks₁₁ S.toBlocks₂₂)⁻¹ * S).trace =
      (Fintype.card (ιX ⊕ ιY) : ℝ) := by
  have hX := posDef_toBlocks₁₁ hS; have hY := posDef_toBlocks₂₂ hS
  rw [inv_indepBlockCov hX hY]
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks S]
  rw [Matrix.fromBlocks_multiply]
  simp [Matrix.trace, Fintype.sum_sum_type,
    Matrix.nonsing_inv_mul S.toBlocks₁₁ hX.det_pos.ne'.isUnit,
    Matrix.nonsing_inv_mul S.toBlocks₂₂ hY.det_pos.ne'.isUnit, Nat.cast_add]

private lemma trace_inv_mul_indepBlockCov_sub_card {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ}
    (hS : S.PosDef) :
    (S⁻¹ * indepBlockCov S.toBlocks₁₁ S.toBlocks₂₂).trace - (Fintype.card (ιX ⊕ ιY) : ℝ) =
      2 * (S.toBlocks₁₁ * (condCov S)⁻¹ - 1).trace := by
  set Sbar := indepBlockCov S.toBlocks₁₁ S.toBlocks₂₂
  have huS := hS.det_pos.ne'.isUnit; have huY := (posDef_toBlocks₂₂ hS).det_pos.ne'.isUnit
  have hfbS := Matrix.fromBlocks_toBlocks S; have hfbSinv := Matrix.fromBlocks_toBlocks S⁻¹
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S huS
  have hSinvS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S huS
  have hmul_r : Matrix.fromBlocks S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₁ S.toBlocks₂₂ *
      Matrix.fromBlocks S⁻¹.toBlocks₁₁ S⁻¹.toBlocks₁₂ S⁻¹.toBlocks₂₁ S⁻¹.toBlocks₂₂ = 1 := by
    rw [hfbS, hfbSinv, hSSinv]
  have hmul_l : Matrix.fromBlocks S⁻¹.toBlocks₁₁ S⁻¹.toBlocks₁₂ S⁻¹.toBlocks₂₁ S⁻¹.toBlocks₂₂ *
      Matrix.fromBlocks S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₁ S.toBlocks₂₂ = 1 := by
    rw [hfbSinv, hfbS, hSinvS]
  have h11_r : S.toBlocks₁₁ * S⁻¹.toBlocks₁₁ + S.toBlocks₁₂ * S⁻¹.toBlocks₂₁ = 1 := by
    have h := congrArg Matrix.toBlocks₁₁ hmul_r; rw [Matrix.fromBlocks_multiply] at h
    ext i j; simpa [Matrix.toBlocks₁₁, Matrix.one_apply] using congr_fun (congr_fun h i) j
  have h21_r : S.toBlocks₂₁ * S⁻¹.toBlocks₁₁ + S.toBlocks₂₂ * S⁻¹.toBlocks₂₁ = 0 := by
    have h := congrArg Matrix.toBlocks₂₁ hmul_r; rw [Matrix.fromBlocks_multiply] at h
    ext i j; simpa [Matrix.toBlocks₂₁, Matrix.one_apply] using congr_fun (congr_fun h i) j
  have h11_l : S⁻¹.toBlocks₁₁ * S.toBlocks₁₁ + S⁻¹.toBlocks₁₂ * S.toBlocks₂₁ = 1 := by
    have h := congrArg Matrix.toBlocks₁₁ hmul_l; rw [Matrix.fromBlocks_multiply] at h
    ext i j; simpa [Matrix.toBlocks₁₁, Matrix.one_apply] using congr_fun (congr_fun h i) j
  have hB21 : S⁻¹.toBlocks₂₁ = -S.toBlocks₂₂⁻¹ * S.toBlocks₂₁ * S⁻¹.toBlocks₁₁ := by
    calc S⁻¹.toBlocks₂₁ = S.toBlocks₂₂⁻¹ * (S.toBlocks₂₂ * S⁻¹.toBlocks₂₁) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul S.toBlocks₂₂ huY, Matrix.one_mul]
      _ = -S.toBlocks₂₂⁻¹ * S.toBlocks₂₁ * S⁻¹.toBlocks₁₁ := by
          rw [eq_neg_of_add_eq_zero_right h21_r]; simp [Matrix.mul_assoc]
  have hB11 : S⁻¹.toBlocks₁₁ = (condCov S)⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    rw [condCov_def, sub_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      show S.toBlocks₁₂ * (S.toBlocks₂₂⁻¹ * (S.toBlocks₂₁ * S⁻¹.toBlocks₁₁)) =
        -(S.toBlocks₁₂ * S⁻¹.toBlocks₂₁) by rw [hB21]; simp [Matrix.mul_assoc], sub_neg_eq_add]
    exact h11_r
  have htr_diff : (S⁻¹ * Sbar).trace - (Fintype.card (ιX ⊕ ιY) : ℝ) =
      (S⁻¹ * (Sbar - S)).trace := by
    rw [← Matrix.trace_one (R := ℝ) (n := ιX ⊕ ιY), ← Matrix.trace_sub, mul_sub, hSinvS]
  have hSbar_sub : Sbar - S = Matrix.fromBlocks 0 (-S.toBlocks₁₂) (-S.toBlocks₂₁) 0 := by
    conv_lhs => rw [← hfbS]
    ext (i | i) (j | j) <;> simp [Sbar, indepBlockCov_def]
  have hprod_tr : (S⁻¹ * (Sbar - S)).trace =
      -(S⁻¹.toBlocks₁₂ * S.toBlocks₂₁).trace - (S⁻¹.toBlocks₂₁ * S.toBlocks₁₂).trace := by
    rw [hSbar_sub]; conv_lhs => rw [← hfbSinv, Matrix.fromBlocks_multiply]
    simp [Matrix.trace, Fintype.sum_sum_type, sub_eq_add_neg]
  have htr1 : -(S⁻¹.toBlocks₁₂ * S.toBlocks₂₁).trace =
      (S.toBlocks₁₁ * (condCov S)⁻¹ - 1).trace := by
    have h1 : -(S⁻¹.toBlocks₁₂ * S.toBlocks₂₁) = S⁻¹.toBlocks₁₁ * S.toBlocks₁₁ - 1 := by
      rw [← h11_l]; abel
    rw [← Matrix.trace_neg, h1, hB11, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_mul_comm (condCov S)⁻¹ S.toBlocks₁₁]
  have htr2 : -(S⁻¹.toBlocks₂₁ * S.toBlocks₁₂).trace =
      (S.toBlocks₁₁ * (condCov S)⁻¹ - 1).trace := by
    have h1 : -(S.toBlocks₁₂ * S⁻¹.toBlocks₂₁) = S.toBlocks₁₁ * S⁻¹.toBlocks₁₁ - 1 := by
      rw [← h11_r]; abel
    rw [Matrix.trace_mul_comm S⁻¹.toBlocks₂₁ S.toBlocks₁₂, ← Matrix.trace_neg, h1, hB11]
  rw [htr_diff, hprod_tr, sub_eq_add_neg, htr1, htr2]; ring

/-- Forward relative entropy $\mathrm{KL}(P_{XY} \parallel P_X \otimes P_Y)$ for Gaussian
variables. -/
theorem toReal_klDiv_gaussian_joint_indep (μ : EuclideanSpace ℝ (ιX ⊕ ιY))
    {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef) :
    (klDiv (jointGaussianMeasure μ S)
      ((jointGaussianMeasure μ S).fst.prod (jointGaussianMeasure μ S).snd)).toReal =
      -2⁻¹ * Real.log (normRegMatrix S).det := by
  have hX := posDef_toBlocks₁₁ hS; have hY := posDef_toBlocks₂₂ hS; have hXY := posDef_condCov hS
  rw [klDiv_gaussian_joint_indep_eq μ hS,
    toReal_klDiv_multivariateGaussian_same_mean μ hS (posDef_indepBlockCov hX hY),
    trace_inv_indepBlockCov_mul_eq hS, sub_add_cancel, det_indepBlockCov,
    det_fromBlocks_eq_mul_condCov hS,
    show (S.toBlocks₂₂.det * S.toBlocks₁₁.det) / (S.toBlocks₂₂.det * (condCov S).det) =
      (normRegMatrix S).det⁻¹ by
      rw [det_normRegMatrix_eq]; field_simp [hX.det_pos.ne', hY.det_pos.ne', hXY.det_pos.ne'],
    Real.log_inv]; ring

/-- Reverse relative entropy $\mathrm{KL}(P_X \otimes P_Y \parallel P_{XY})$ for Gaussian
variables. -/
theorem toReal_klDiv_gaussian_indep_joint (μ : EuclideanSpace ℝ (ιX ⊕ ιY))
    {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef) :
    (klDiv ((jointGaussianMeasure μ S).fst.prod (jointGaussianMeasure μ S).snd)
      (jointGaussianMeasure μ S)).toReal =
      (S.toBlocks₁₁ * (condCov S)⁻¹ - 1).trace + 2⁻¹ * Real.log (normRegMatrix S).det := by
  have hX := posDef_toBlocks₁₁ hS; have hY := posDef_toBlocks₂₂ hS; have hXY := posDef_condCov hS
  rw [klDiv_gaussian_indep_joint_eq μ hS,
    toReal_klDiv_multivariateGaussian_same_mean μ (posDef_indepBlockCov hX hY) hS,
    sub_add_eq_add_sub, add_sub_assoc, trace_inv_mul_indepBlockCov_sub_card hS,
    det_fromBlocks_eq_mul_condCov hS, det_indepBlockCov,
    show (S.toBlocks₂₂.det * (condCov S).det) / (S.toBlocks₂₂.det * S.toBlocks₁₁.det) =
      (normRegMatrix S).det by
      rw [det_normRegMatrix_eq]; field_simp [hX.det_pos.ne', hY.det_pos.ne', hXY.det_pos.ne']]; ring

/-- **Closed-form Jeffreys information for Gaussian variables**:
$J(X; Y) = \tfrac{1}{2} \mathrm{tr}(\Sigma_X \Sigma_{X|Y}^{-1} - I)$. -/
theorem toRealJeffreysInfo_gaussian (μ : EuclideanSpace ℝ (ιX ⊕ ιY))
    {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef) :
    toRealJeffreysInfo (jointGaussianMeasure μ S) =
      2⁻¹ * (S.toBlocks₁₁ * (condCov S)⁻¹ - 1).trace := by
  have hSbar := posDef_indepBlockCov (posDef_toBlocks₁₁ hS) (posDef_toBlocks₂₂ hS)
  rw [toRealJeffreysInfo_eq_half_add
      (by rw [klDiv_gaussian_joint_indep_eq μ hS]; exact klDiv_multivariateGaussian_ne_top hS hSbar)
      (by rw [klDiv_gaussian_indep_joint_eq μ hS]
          exact klDiv_multivariateGaussian_ne_top hSbar hS),
    toReal_klDiv_gaussian_joint_indep μ hS, toReal_klDiv_gaussian_indep_joint μ hS]; ring

end GaussianJeffreys

/-! ### 4. Special orders, limiting behavior, and differential Rényi entropy -/

section GaussianRenyiLimits
variable {ιX ιY : Type*} [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY]

/-- Order-$2$ Gaussian Rényi information equals twice Shannon mutual information:
$I_2(X; Y) = 2 I(X; Y)$. -/
theorem toRealRenyiInfo_gaussian_two (μ : EuclideanSpace ℝ (ιX ⊕ ιY))
    {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef) :
    toRealRenyiInfo 2 (jointGaussianMeasure μ S) =
      2 * (mutualInfo (jointGaussianMeasure μ S)).toReal := by
  have hSbar := posDef_indepBlockCov (posDef_toBlocks₁₁ hS) (posDef_toBlocks₂₂ hS)
  have hP2 : ((2 : ℝ) • S⁻¹ + (1 - (2 : ℝ)) •
      (indepBlockCov S.toBlocks₁₁ S.toBlocks₂₂)⁻¹).PosDef := by
    convert posDef_two_inv_sub_indepBlockCov_inv hS using 1; ext i j; simp; ring
  have hdetM := det_normRegMatrix_pos hS
  have hmat2 : (1 - (1 - (2 : ℝ)) ^ 2 • (1 - normRegMatrix S)) = normRegMatrix S := by
    ext i j; simp; ring
  have hdetA : 0 < (1 - (1 - (2 : ℝ)) ^ 2 • (1 - normRegMatrix S)).det := by
    rw [hmat2]; exact hdetM
  rw [mutualInfo_def, toReal_klDiv_gaussian_joint_indep μ hS, toRealRenyiInfo_def,
    renyiInfo_gaussian_eq_renyiDiv (ENNReal.ofReal 2) μ hS,
    toReal_renyiDiv_multivariateGaussian_of_posDef μ hS hSbar (by norm_num) (by norm_num) hP2,
    det_q_inv_add_one_sub_q_indepBlockCov_inv hS 2, det_fromBlocks_eq_mul_condCov hS,
    det_indepBlockCov, det_ratio_gaussian_renyi hS 2 hdetA, hmat2,
    show (((normRegMatrix S).det ^ (1 - (2 : ℝ))) / (normRegMatrix S).det) ^ (1 / 2 : ℝ) =
      (normRegMatrix S).det ^ (-1 : ℝ) by
      rw [← Real.rpow_sub_one hdetM.ne', ← Real.rpow_mul hdetM.le]; congr 1; norm_num,
    Real.log_rpow hdetM]; ring

/-- Shannon mutual information limit as $q \to 1$:
$\lim_{q \to 1} I_q(X; Y) = -\tfrac{1}{2} \ln |\Sigma_{X|Y} \Sigma_X^{-1}|$. -/
theorem tendsto_toRealRenyiInfo_gaussian_one (μ : EuclideanSpace ℝ (ιX ⊕ ιY))
    {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef) :
    Filter.Tendsto (fun q ↦ toRealRenyiInfo q (jointGaussianMeasure μ S))
      (nhdsWithin 1 {1}ᶜ) (nhds (-2⁻¹ * Real.log (normRegMatrix S).det)) := by
  have hdetM := det_normRegMatrix_pos hS
  let B : Matrix ιX ιX ℝ := 1 - normRegMatrix S
  let g : ℝ → ℝ := fun q ↦ Real.log (1 + (-(1 - q) ^ 2) • B).det
  have hg1 : g 1 = 0 := by simp [g]
  have h2 : HasDerivAt (fun q : ℝ ↦ (1 - q) ^ 2) (2 * (1 - 1) ^ (2 - 1) * (0 - 1)) 1 :=
    ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (1 : ℝ))).pow 2
  have hg_deriv : HasDerivAt g 0 1 := by
    convert (by simpa using Real.hasDerivAt_log one_ne_zero :
      HasDerivAt Real.log 1 ((1 + (-(1 - (1 : ℝ)) ^ 2) • B).det)).comp (1 : ℝ)
      ((by simpa using Matrix.hasDerivAt_det_one_add_smul B :
        HasDerivAt (fun t : ℝ ↦ (1 + t • B).det) B.trace (-(1 - (1 : ℝ)) ^ 2)).comp
        (1 : ℝ) h2.neg) using 1
    · ext q; simp [g]
    · norm_num
  have hg_slope : Filter.Tendsto (fun q ↦ (g q - g 1) / (q - 1))
      (nhdsWithin 1 {1}ᶜ) (nhds 0) :=
    (hasDerivAt_iff_tendsto_slope.mp hg_deriv).congr fun q ↦ slope_def_field g 1 q
  refine (by simpa using tendsto_const_nhds.add (hg_slope.const_mul (-2⁻¹)) :
    Filter.Tendsto (fun q ↦ -2⁻¹ * Real.log (normRegMatrix S).det +
      (-2⁻¹) * ((g q - g 1) / (q - 1)))
      (nhdsWithin 1 {1}ᶜ) (nhds (-2⁻¹ * Real.log (normRegMatrix S).det))).congr' ?_
  have hmem : Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 1 2 ∈ nhdsWithin (1 : ℝ) {1}ᶜ := by
    refine Filter.mem_of_superset
      (inter_mem_nhdsWithin ({1}ᶜ : Set ℝ) (Ioo_mem_nhds zero_lt_one one_lt_two)) fun q hq ↦ ?_
    exact (lt_or_gt_of_ne hq.1).elim (fun h ↦ Or.inl ⟨hq.2.1, h⟩) (fun h ↦ Or.inr ⟨h, hq.2.2⟩)
  filter_upwards [hmem] with q hq
  have hq1 : q ≠ 1 := hq.elim (fun h ↦ h.2.ne) (fun h ↦ h.1.ne')
  have hmat_eq : (1 - (1 - q) ^ 2 • (1 - normRegMatrix S)) = 1 + (-(1 - q) ^ 2) • B := by
    ext i j; simp [B]; ring
  have hpos_det : 0 < (1 + (-(1 - q) ^ 2) • B).det := by
    rw [← hmat_eq]
    have hq02 : q ∈ Set.Ioo (0 : ℝ) 2 :=
      hq.elim (fun h ↦ ⟨h.1, h.2.trans one_lt_two⟩) (fun h ↦ ⟨zero_lt_one.trans h.1, h.2⟩)
    have hdetP := (posDef_q_inv_add_one_sub_q_indepBlockCov_inv hS hq02).det_pos
    rw [det_q_inv_add_one_sub_q_indepBlockCov_inv hS q] at hdetP
    exact (div_pos_iff_of_pos_right
      (mul_pos (posDef_toBlocks₂₂ hS).det_pos (posDef_condCov hS).det_pos)).mp hdetP
  rw [toRealRenyiInfo_gaussian μ hS (hq.imp id fun h ↦ ⟨h.1, h.2.le⟩), hmat_eq,
    Real.log_div (Real.rpow_pos_of_pos hdetM _).ne' hpos_det.ne', Real.log_rpow hdetM]
  change -2⁻¹ * Real.log (normRegMatrix S).det + -2⁻¹ * ((g q - g 1) / (q - 1)) =
    -1 / (2 * (1 - q)) * ((1 - q) * Real.log (normRegMatrix S).det - g q)
  rw [hg1]; field_simp [hq1, sub_ne_zero.mpr hq1.symm]; ring

/-- Zero-order limit $\lim_{q \to 0^+} I_q(X; Y) = 0$. -/
theorem tendsto_toRealRenyiInfo_gaussian_zero (μ : EuclideanSpace ℝ (ιX ⊕ ιY))
    {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef) :
    Filter.Tendsto (fun q ↦ toRealRenyiInfo q (jointGaussianMeasure μ S))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hdetM := det_normRegMatrix_pos hS
  let f : ℝ → ℝ := fun q ↦
    (-1 / (2 * (1 - q))) * Real.log (((normRegMatrix S).det ^ (1 - q)) /
      (1 - (1 - q) ^ 2 • (1 - normRegMatrix S)).det)
  have hmat0 : (1 - (1 - (0 : ℝ)) ^ 2 • (1 - normRegMatrix S)) = normRegMatrix S := by
    ext i j; simp
  have hf_cont : ContinuousAt f 0 := by
    have hdet_cont : Continuous fun q : ℝ ↦ (1 - (1 - q) ^ 2 • (1 - normRegMatrix S)).det :=
      (continuous_pi fun i ↦ continuous_pi fun j ↦ by fun_prop).matrix_det
    have hnum_cont : ContinuousAt (fun q : ℝ ↦ (normRegMatrix S).det ^ (1 - q)) 0 :=
      continuousAt_const.rpow (continuous_const.sub continuous_id).continuousAt (Or.inl hdetM.ne')
    have hden0 : (1 - (1 - (0 : ℝ)) ^ 2 • (1 - normRegMatrix S)).det ≠ 0 := by
      rw [hmat0]; exact hdetM.ne'
    have hratio0 : ((normRegMatrix S).det ^ (1 - (0 : ℝ))) /
        (1 - (1 - (0 : ℝ)) ^ 2 • (1 - normRegMatrix S)).det ≠ 0 := by
      rw [hmat0]; simp [hdetM.ne']
    exact (by fun_prop (disch := norm_num) :
      ContinuousAt (fun q : ℝ ↦ -1 / (2 * (1 - q))) 0).mul
      ((hnum_cont.div hdet_cont.continuousAt hden0).log hratio0)
  have hf0 : f 0 = 0 := by simp [f, div_self hdetM.ne']
  refine ((by convert hf_cont.tendsto; exact hf0.symm :
    Filter.Tendsto f (nhds 0) (nhds 0)).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [inter_mem_nhdsWithin (Set.Ioi (0 : ℝ)) (Iio_mem_nhds zero_lt_one)] with q hq
  exact (toRealRenyiInfo_gaussian μ hS (Or.inl ⟨hq.1, hq.2⟩)).symm

/-- Finiteness of Gaussian Rényi $q$-information for every order $q \le 2$ when $\Sigma \succ 0$. -/
theorem renyiInfo_gaussian_ne_top (μ : EuclideanSpace ℝ (ιX ⊕ ιY))
    {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef) {q : ℝ} (hq : q ≤ 2) :
    renyiInfo (ENNReal.ofReal q) (jointGaussianMeasure μ S) ≠ ∞ := by
  have hmono : renyiInfo (ENNReal.ofReal q) (jointGaussianMeasure μ S) ≤
      renyiInfo (ENNReal.ofReal 2) (jointGaussianMeasure μ S) := by
    rw [renyiInfo_def, renyiInfo_def]
    exact renyiDiv_mono (ENNReal.ofReal_le_ofReal hq)
  refine ne_top_of_le_ne_top ?_ hmono
  set Sbar := indepBlockCov S.toBlocks₁₁ S.toBlocks₂₂
  have hSbar : Sbar.PosDef := posDef_indepBlockCov (posDef_toBlocks₁₁ hS) (posDef_toBlocks₂₂ hS)
  have hP2 : ((2 : ℝ) • S⁻¹ + (1 - (2 : ℝ)) • Sbar⁻¹).PosDef := by
    convert posDef_two_inv_sub_indepBlockCov_inv hS using 1; ext i j; simp [Sbar]; ring
  have hdet₁ := hS.det_pos; have hdet₂ := hSbar.det_pos; have hdetP := hP2.det_pos
  set C := ((2 : ℝ) • S⁻¹ + (1 - (2 : ℝ)) • Sbar⁻¹).det ^ (-(1 : ℝ) / 2) /
    (S.det ^ ((2 : ℝ) / 2) * Sbar.det ^ ((1 - (2 : ℝ)) / 2))
  have hC : 0 < C := by positivity
  have hP₂_wd : multivariateGaussian μ Sbar =
      (volume : Measure (EuclideanSpace ℝ (ιX ⊕ ιY))).withDensity
      fun x ↦ ENNReal.ofReal (multivariateGaussianPDFReal μ Sbar x) := by
    rw [multivariateGaussian_eq_withDensity hSbar μ]; simp_rw [multivariateGaussianPDF_def]
  have hlaw_P : multivariateGaussian μ ((2 : ℝ) • S⁻¹ + (1 - (2 : ℝ)) • Sbar⁻¹)⁻¹ =
      (volume : Measure (EuclideanSpace ℝ (ιX ⊕ ιY))).withDensity
      fun x ↦ ENNReal.ofReal (multivariateGaussianPDFReal μ
        ((2 : ℝ) • S⁻¹ + (1 - (2 : ℝ)) • Sbar⁻¹)⁻¹ x) := by
    rw [multivariateGaussian_eq_withDensity hP2.inv μ]; simp_rw [multivariateGaussianPDF_def]
  have hint_prod : Integrable (fun x : EuclideanSpace ℝ (ιX ⊕ ιY) ↦
      multivariateGaussianPDFReal μ S x ^ (2 : ℝ) *
        multivariateGaussianPDFReal μ Sbar x ^ (1 - (2 : ℝ))) volume :=
    ((integrable_of_eq_withDensity hlaw_P
      (measurable_multivariateGaussianPDFReal μ _).aemeasurable
      (Filter.Eventually.of_forall (multivariateGaussianPDFReal_nonneg μ _))).const_mul C).congr
      (Filter.Eventually.of_forall fun x ↦ (rpow_mul_rpow_same_mean_eq μ hS hSbar hP2 x).symm)
  have hint_val : (∫ x : EuclideanSpace ℝ (ιX ⊕ ιY),
      multivariateGaussianPDFReal μ S x ^ (2 : ℝ) *
        multivariateGaussianPDFReal μ Sbar x ^ (1 - (2 : ℝ))) = C := by
    rw [integral_congr_ae (Filter.Eventually.of_forall (rpow_mul_rpow_same_mean_eq μ hS hSbar hP2)),
      integral_const_mul, integral_multivariateGaussianPDFReal_eq_one μ hP2.inv, mul_one]
  have hhell : hellingerIntegral 2 (multivariateGaussian μ S) (multivariateGaussian μ Sbar) =
      ENNReal.ofReal C := by
    rw [hellingerIntegral_of_pos_of_ac (by norm_num)
      (multivariateGaussian_absolutelyContinuous_multivariateGaussian μ μ hS hSbar)]
    conv_lhs => rw [hP₂_wd]
    rw [lintegral_withDensity_eq_lintegral_mul₀
      (measurable_multivariateGaussianPDFReal μ Sbar).ennreal_ofReal.aemeasurable
      ((Measure.measurable_rnDeriv _ _).pow_const 2).aemeasurable, ← hint_val,
      ofReal_integral_eq_lintegral_ofReal hint_prod (Filter.Eventually.of_forall fun x ↦ mul_nonneg
        (Real.rpow_nonneg (multivariateGaussianPDFReal_nonneg μ S x) _)
        (Real.rpow_nonneg (multivariateGaussianPDFReal_nonneg μ Sbar x) _))]
    refine lintegral_congr_ae ?_
    have hdiv := (volume_absolutelyContinuous_multivariateGaussian μ hSbar).ae_le
      (Measure.rnDeriv_eq_div (multivariateGaussian_absolutelyContinuous_volume μ hS)
        (multivariateGaussian_absolutelyContinuous_volume μ hSbar))
    filter_upwards [hdiv, rnDeriv_multivariateGaussian hS μ,
      rnDeriv_multivariateGaussian hSbar μ] with x hx h₁ h₂
    have hp₁ := multivariateGaussianPDFReal_pos hdet₁ μ x
    have hp₂ := multivariateGaussianPDFReal_pos hdet₂ μ x
    dsimp only [Pi.mul_apply]
    rw [← hP₂_wd, hx, h₁, h₂, multivariateGaussianPDF_def, multivariateGaussianPDF_def]; dsimp only
    rw [ENNReal.div_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_pos hp₁, ENNReal.ofReal_rpow_of_pos hp₂,
      ENNReal.ofReal_mul (Real.rpow_nonneg hp₁.le _), div_eq_mul_inv, mul_left_comm,
      ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hp₂ _),
      ← ENNReal.ofReal_mul hp₂.le]
    congr 2; conv_lhs => arg 1; rw [← Real.rpow_one (multivariateGaussianPDFReal μ Sbar x)]
    rw [← Real.rpow_neg hp₂.le, ← Real.rpow_add hp₂, sub_eq_add_neg]
  rw [renyiInfo_gaussian_eq_renyiDiv (ENNReal.ofReal 2) μ hS,
    renyiDiv_ofReal (by norm_num) (by norm_num), hhell, ENNReal.log_ofReal_of_pos hC]
  norm_num

/-- **Order monotonicity of Gaussian Rényi information**: for any positive-definite joint
Gaussian law $\mathcal{N}(\mu, \Sigma)$, $q \mapsto I_q(X; Y)$ is monotone nondecreasing on
$(-\infty, 2]$. -/
theorem monotoneOn_toRealRenyiInfo_gaussian (μ : EuclideanSpace ℝ (ιX ⊕ ιY))
    {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef) :
    MonotoneOn (fun q : ℝ ↦ toRealRenyiInfo q (jointGaussianMeasure μ S)) (Set.Iic 2) := by
  intro q₁ _ q₂ hq₂ hq₁₂
  dsimp only
  rw [toRealRenyiInfo_def, toRealRenyiInfo_def]
  refine ENNReal.toReal_mono (renyiInfo_gaussian_ne_top μ hS hq₂) ?_
  rw [renyiInfo_def, renyiInfo_def]
  exact renyiDiv_mono (ENNReal.ofReal_le_ofReal hq₁₂)

/-- Differential Rényi entropy of order $q \ne 1$ for a $d$-dimensional Gaussian distribution
$\mathcal{N}(\mu, \Sigma)$:
$$S_q(\mathcal{N}(\mu, \Sigma)) = \tfrac{1}{2}\ln\bigl((2\pi)^d \det\Sigma\bigr) -
\frac{d}{2(1 - q)} \ln q.$$ -/
noncomputable def gaussianRenyiDiffEntropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℝ) (d : ℕ) (S : Matrix ι ι ℝ) : ℝ :=
  2⁻¹ * Real.log ((2 * Real.pi) ^ d * S.det) - (d : ℝ) / (2 * (1 - q)) * Real.log q

/-- Definitional unfolding of `gaussianRenyiDiffEntropy`. -/
theorem gaussianRenyiDiffEntropy_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℝ) (d : ℕ) (S : Matrix ι ι ℝ) :
    gaussianRenyiDiffEntropy q d S =
      2⁻¹ * Real.log ((2 * Real.pi) ^ d * S.det) - (d : ℝ) / (2 * (1 - q)) * Real.log q := by
  rfl

/-- Integral evaluation $S_q(\mathcal{N}(\mu, \Sigma)) = (1 - q)^{-1} \ln \int p(x)^q \, dx$
for $0 < q$, $q ≠ 1$, and $\Sigma \succ 0$. -/
theorem gaussianRenyiDiffEntropy_eq_inv_one_sub_mul_log_integral
    {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≠ 1) :
    (1 - q)⁻¹ * Real.log (∫ x : EuclideanSpace ℝ ι, multivariateGaussianPDFReal μ S x ^ q) =
      gaussianRenyiDiffEntropy q (Fintype.card ι) S := by
  set d : ℝ := (Fintype.card ι : ℝ)
  set C : ℝ := (2 * π) ^ (d * (1 - q) / 2) * S.det ^ ((1 - q) / 2) * q ^ (-d / 2)
  have hdet := hS.det_pos; have hSq := hS.smul (inv_pos.mpr hq₀)
  have hSq_inv : (q⁻¹ • S)⁻¹ = q • S⁻¹ := Matrix.inv_eq_right_inv (by
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hq₀.ne', one_smul,
      Matrix.mul_nonsing_inv S hdet.ne'.isUnit])
  have hdet_Sq : (q⁻¹ • S).det = q ^ (-d) * S.det := by
    rw [Matrix.det_smul, Fintype.card_eq_nat_card, ← Real.rpow_natCast, ← Real.rpow_neg_one,
      ← Real.rpow_mul hq₀.le]; congr 2; dsimp [d]; simp [Nat.card_eq_fintype_card]
  have hpw : ∀ x : EuclideanSpace ℝ ι,
      multivariateGaussianPDFReal μ S x ^ q = C * multivariateGaussianPDFReal μ (q⁻¹ • S) x := by
    intro x; rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def]; dsimp only
    rw [Real.mul_rpow (by positivity) (Real.exp_nonneg _),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hdet.le _),
      ← Real.rpow_mul hdet.le, ← Real.exp_mul, hSq_inv, hdet_Sq,
      Real.mul_rpow (Real.rpow_nonneg hq₀.le _) hdet.le, ← Real.rpow_mul hq₀.le,
      show (-⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ / 2) * q =
        -⟪x - μ, (q • S⁻¹).toEuclideanLin (x - μ)⟫ / 2 by simp [inner_smul_right]; ring,
      show ((2 * π) ^ (-d / 2)) ^ q = (2 * π) ^ (d * (1 - q) / 2) * (2 * π) ^ (-d / 2) by
        rw [← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]; congr 1; ring,
      show S.det ^ (-(1 : ℝ) / 2 * q) = S.det ^ ((1 - q) / 2) * S.det ^ (-(1 : ℝ) / 2) by
        rw [← Real.rpow_add hdet]; congr 1; ring,
      show q ^ (-d * (-(1 : ℝ) / 2)) = q ^ (d / 2) by congr 1; ring]
    have hq_cancel : q ^ (-d / 2) * q ^ (d / 2) = 1 := by
      rw [← Real.rpow_add hq₀, neg_div, neg_add_cancel, Real.rpow_zero]
    dsimp only [C, d]; dsimp only [d] at hq_cancel
    calc _ = (2 * π) ^ ((Fintype.card ι : ℝ) * (1 - q) / 2) * S.det ^ ((1 - q) / 2) *
          (q ^ (-(Fintype.card ι : ℝ) / 2) * q ^ ((Fintype.card ι : ℝ) / 2)) *
          ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
            Real.exp (-⟪x - μ, (q • S⁻¹).toEuclideanLin (x - μ)⟫ / 2)) := by
          rw [hq_cancel]; ring
      _ = _ := by ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpw), integral_const_mul,
    integral_multivariateGaussianPDFReal_eq_one μ hSq, mul_one, gaussianRenyiDiffEntropy_def]
  dsimp only [C, d]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity), Real.log_rpow hdet, Real.log_rpow hq₀,
    Real.log_mul (by positivity) hdet.ne', Real.log_pow]
  field_simp [sub_ne_zero.mpr hq₁.symm]; ring

/-- The physics differential Rényi mutual information $S_q(X) + S_q(Y) - S_q(X, Y)$ for jointly
Gaussian variables is independent of $q$ and equals Shannon mutual information. -/
theorem gaussian_renyiDiffEntropy_mutualInfo_eq_shannon
    {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef) {q : ℝ} (hq₁ : q ≠ 1) :
    gaussianRenyiDiffEntropy q (Fintype.card ιX) S.toBlocks₁₁ +
        gaussianRenyiDiffEntropy q (Fintype.card ιY) S.toBlocks₂₂ -
        gaussianRenyiDiffEntropy q (Fintype.card (ιX ⊕ ιY)) S =
      -2⁻¹ * Real.log (normRegMatrix S).det := by
  have hdetX := (posDef_toBlocks₁₁ hS).det_pos
  have hdetY := (posDef_toBlocks₂₂ hS).det_pos
  have hdetXY := (posDef_condCov hS).det_pos
  rw [gaussianRenyiDiffEntropy_def, gaussianRenyiDiffEntropy_def, gaussianRenyiDiffEntropy_def,
    Real.log_mul (by positivity) hdetX.ne', Real.log_pow,
    Real.log_mul (by positivity) hdetY.ne', Real.log_pow,
    Real.log_mul (by positivity) hS.det_pos.ne', Real.log_pow,
    det_fromBlocks_eq_mul_condCov hS, Real.log_mul hdetY.ne' hdetXY.ne',
    Fintype.card_sum, Nat.cast_add, det_normRegMatrix_eq, Real.log_div hdetXY.ne' hdetX.ne']
  field_simp [sub_ne_zero.mpr hq₁.symm]; ring

end GaussianRenyiLimits

section JeffreysNotRenyi

private noncomputable def corrCov2 (ρ : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks 1 (Matrix.diagonal ![ρ]) (Matrix.diagonal ![ρ]) 1

private lemma posDef_corrCov2 {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) : (corrCov2 ρ).PosDef := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [corrCov2]
  · rw [Finsupp.sum_of_support_subset x (Finset.subset_univ _) _ (fun _ _ ↦ by simp)]
    have hinner : ∀ i : Fin 1 ⊕ Fin 1,
        (x.sum fun j xj ↦ star (x i) * corrCov2 ρ i j * xj) =
          ∑ j : Fin 1 ⊕ Fin 1, star (x i) * corrCov2 ρ i j * x j := fun i ↦
      Finsupp.sum_of_support_subset x (Finset.subset_univ _) _ (fun _ _ ↦ by simp)
    simp_rw [hinner]
    simp only [star_trivial, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.isValue, corrCov2,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq, Matrix.diagonal_apply_eq,
      Matrix.cons_val_zero, mul_one]
    have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
    have hid :
        x (Sum.inl 0) * x (Sum.inl 0) + x (Sum.inl 0) * ρ * x (Sum.inr 0) +
          (x (Sum.inr 0) * ρ * x (Sum.inl 0) + x (Sum.inr 0) * x (Sum.inr 0)) =
          (x (Sum.inl 0) + ρ * x (Sum.inr 0)) ^ 2 + (1 - ρ ^ 2) * x (Sum.inr 0) ^ 2 := by ring
    rw [hid]
    by_contra hle; push Not at hle
    have hsq1 : 0 ≤ (x (Sum.inl 0) + ρ * x (Sum.inr 0)) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ x (Sum.inr 0) ^ 2 := sq_nonneg _
    have hr0 : x (Sum.inr 0) = 0 := sq_eq_zero_iff.mp (by nlinarith)
    have hl0 : x (Sum.inl 0) = 0 := by
      have : (x (Sum.inl 0) + ρ * x (Sum.inr 0)) ^ 2 = 0 := by nlinarith
      have hlin := sq_eq_zero_iff.mp this
      rw [hr0] at hlin; linarith
    apply hx
    ext z
    rcases z with i | i <;> fin_cases i <;> assumption

private lemma toRealJeffreysInfo_corrCov2 {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    toRealJeffreysInfo (jointGaussianMeasure 0 (corrCov2 ρ)) = 2⁻¹ * (ρ ^ 2 / (1 - ρ ^ 2)) := by
  have hS := posDef_corrCov2 hρ
  rw [toRealJeffreysInfo_gaussian 0 hS]
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hcond : condCov (corrCov2 ρ) = Matrix.diagonal ![1 - ρ ^ 2] := by
    dsimp only [corrCov2]
    rw [condCov_fromBlocks]
    ext i j; fin_cases i; fin_cases j; simp [sq]
  have hinv : (condCov (corrCov2 ρ))⁻¹ = Matrix.diagonal ![(1 - ρ ^ 2)⁻¹] := by
    rw [hcond]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i; fin_cases j; simp [h1ρ.ne']
  have hX : (corrCov2 ρ).toBlocks₁₁ = 1 := rfl
  rw [hX, Matrix.one_mul, hinv]
  simp [Matrix.trace, div_eq_mul_inv]
  field_simp [h1ρ.ne']; ring

private lemma jeffreysInfo_gaussian_ne_top {ιX ιY : Type*}
    [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY]
    (μ : EuclideanSpace ℝ (ιX ⊕ ιY)) {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef) :
    jeffreysInfo (jointGaussianMeasure μ S) ≠ ∞ := by
  have hSbar := posDef_indepBlockCov (posDef_toBlocks₁₁ hS) (posDef_toBlocks₂₂ hS)
  rw [jeffreysInfo_gaussian_eq_paperJeffreysDiv μ hS, paperJeffreysDiv_def, jeffreysDiv_def]
  exact ENNReal.mul_ne_top (by norm_num)
    (ENNReal.add_ne_top.mpr
      ⟨klDiv_multivariateGaussian_ne_top hS hSbar, klDiv_multivariateGaussian_ne_top hSbar hS⟩)

private lemma renyiInfo_corrCov2_eq_top {q : ℝ} (hq : 2 < q) :
    let ρ : ℝ := (q - 1)⁻¹
    renyiInfo (ENNReal.ofReal q) (jointGaussianMeasure 0 (corrCov2 ρ)) = ∞ := by
  intro ρ
  have hq0 : 0 < q := by linarith
  have hq1 : 1 < q - 1 := by linarith
  have hρ : ρ ∈ Set.Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hq1⟩
  have hS := posDef_corrCov2 hρ
  let L : Matrix Unit (Fin 1 ⊕ Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let g : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ := fun z ↦ (L.toEuclideanLin z + 0) ()
  have heval_meas : Measurable (fun u : EuclideanSpace ℝ Unit ↦ u ()) :=
    (measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ Unit))
      (Matrix.PosDef.one (R := ℝ)).posSemidef (i := ())).measurable
  have haff_meas : Measurable
      (fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ L.toEuclideanLin z + 0) :=
    (L.toEuclideanLin.continuous_of_finiteDimensional.add continuous_const).measurable
  have hg_meas : Measurable g := heval_meas.comp haff_meas
  have hmap_gauss : ∀ (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ), M.PosSemidef →
      (multivariateGaussian 0 M).map g =
        gaussianReal 0 ((L * M * Lᵀ) () ()).toNNReal := by
    intro M hM
    have haff := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) hM L 0
    have hM' : (L * M * Lᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.mul_mul_conjTranspose_same L
    have heval := (measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ Unit)) hM' (i := ())).map_eq
    have hcomp : g = (fun u : EuclideanSpace ℝ Unit ↦ u ()) ∘
        (fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ L.toEuclideanLin z + 0) := rfl
    rw [hcomp, ← Measure.map_map heval_meas haff_meas, haff]
    simpa using heval
  have hSbar := posDef_indepBlockCov (posDef_toBlocks₁₁ hS) (posDef_toBlocks₂₂ hS)
  have hv1 : (L * corrCov2 ρ * Lᵀ) () () = 2 * (1 + ρ) := by
    simp only [L, corrCov2, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fintype.sum_sum_type, Fin.sum_univ_one, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.one_apply_eq, Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
    ring
  have hv2 : (L * indepBlockCov (corrCov2 ρ).toBlocks₁₁ (corrCov2 ρ).toBlocks₂₂ * Lᵀ) () () =
      2 := by
    simp only [L, corrCov2, indepBlockCov_def, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply]
    norm_num
  have hhell_1d : hellingerIntegral q ((multivariateGaussian 0 (corrCov2 ρ)).map g)
      ((multivariateGaussian 0
        (indepBlockCov (corrCov2 ρ).toBlocks₁₁ (corrCov2 ρ).toBlocks₂₂)).map g) = ∞ := by
    rw [hmap_gauss (corrCov2 ρ) hS.posSemidef, hmap_gauss _ hSbar.posSemidef]
    have hv1_ne : ((L * corrCov2 ρ * Lᵀ) () ()).toNNReal ≠ 0 := by
      rw [hv1, ne_eq, Real.toNNReal_eq_zero]; linarith [hρ.1]
    have hv2_ne : ((L * indepBlockCov (corrCov2 ρ).toBlocks₁₁
        (corrCov2 ρ).toBlocks₂₂ * Lᵀ) () ()).toNNReal ≠ 0 := by
      rw [hv2, ne_eq, Real.toNNReal_eq_zero]; norm_num
    exact hellingerIntegral_gaussianReal_of_nonpos 0 0 hv1_ne hv2_ne hq0
      (by rw [hv1, hv2, Real.coe_toNNReal _ (by linarith [hρ.1]),
            Real.coe_toNNReal _ (by norm_num)]
          have hprod1 : (q - 1) * ρ = 1 := mul_inv_cancel₀ (by linarith : q - 1 ≠ 0)
          nlinarith)
  have hhell_top : hellingerIntegral q (multivariateGaussian 0 (corrCov2 ρ))
      (multivariateGaussian 0
        (indepBlockCov (corrCov2 ρ).toBlocks₁₁ (corrCov2 ρ).toBlocks₂₂)) = ∞ :=
    eq_top_iff.mpr (hhell_1d ▸ hellingerIntegral_map_le (by linarith) hg_meas)
  rw [renyiInfo_gaussian_eq_renyiDiv (ENNReal.ofReal q) 0 hS,
    renyiDiv_ofReal (by linarith) (by linarith), hhell_top]
  have hpos_inv : (0 : ℝ) < (q - 1)⁻¹ := inv_pos.mpr (by linarith)
  rw [ENNReal.log_top, EReal.coe_mul_top_of_pos hpos_inv, EReal.toENNReal_top]

/-- **Divergence of Gaussian Rényi $q$-information for $q > 2$** (Section 3.1): for every order
$q > 2$, there exists a nondegenerate positive-definite bivariate Gaussian covariance $\Sigma$
for which $I_q(X; Y) = \infty$. -/
theorem exists_renyiInfo_gaussian_eq_top_of_two_lt {q : ℝ} (hq : 2 < q) :
    ∃ S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ, S.PosDef ∧
      renyiInfo (ENNReal.ofReal q) (jointGaussianMeasure 0 S) = ∞ := by
  have hq1 : 1 < q - 1 := by linarith
  have hρ : (q - 1)⁻¹ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hq1⟩
  exact ⟨corrCov2 (q - 1)⁻¹, posDef_corrCov2 hρ, renyiInfo_corrCov2_eq_top hq⟩

/-- **Jeffreys information is not a special case of Rényi information**: for every extended Rényi
order $q \in [0, \infty]$, there exists a nondegenerate bivariate Gaussian distribution
$\mathcal{N}(0, \Sigma)$ on which $J(X; Y) \ne I_q(X; Y)$ in $\mathbb{R}_{\ge 0} \cup \{\infty\}$.
-/
theorem gaussian_jeffreysInfo_ne_renyiInfo (q : ℝ≥0∞) :
    ∃ S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ, S.PosDef ∧
      jeffreysInfo (jointGaussianMeasure 0 S) ≠
        renyiInfo q (jointGaussianMeasure 0 S) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · have hS := posDef_corrCov2 (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)
    refine ⟨corrCov2 (1 / 2), hS, ?_⟩
    have hSbar := posDef_indepBlockCov (posDef_toBlocks₁₁ hS) (posDef_toBlocks₂₂ hS)
    have hac : (jointGaussianMeasure 0 (corrCov2 (1 / 2))).fst.prod
        (jointGaussianMeasure 0 (corrCov2 (1 / 2))).snd ≪
        jointGaussianMeasure 0 (corrCov2 (1 / 2)) := by
      rw [jointGaussianMeasure_fst_prod_snd_eq 0 hS, jointGaussianMeasure_def,
        jointGaussianMeasure_def]
      exact (multivariateGaussian_absolutelyContinuous_multivariateGaussian 0 0 hSbar hS).map
        EuclideanSpace.sumEquivProd.continuous.measurable
    have hI0 : renyiInfo 0 (jointGaussianMeasure 0 (corrCov2 (1 / 2))) = 0 := by
      rw [renyiInfo_def]; exact renyiDiv_zero_eq_zero_iff.mpr hac
    have hJpos : toRealJeffreysInfo (jointGaussianMeasure 0 (corrCov2 (1 / 2))) = 1 / 6 := by
      rw [toRealJeffreysInfo_corrCov2 (by norm_num)]; norm_num
    intro heq
    rw [hI0] at heq
    have : toRealJeffreysInfo (jointGaussianMeasure 0 (corrCov2 (1 / 2))) = 0 := by
      rw [toRealJeffreysInfo_def, heq, ENNReal.toReal_zero]
    linarith
  · rcases le_or_gt q 2 with hq2 | hq2
    · have hS := posDef_corrCov2 (by norm_num : (19 / 20 : ℝ) ∈ Set.Ioo 0 1)
      refine ⟨corrCov2 (19 / 20), hS, ?_⟩
      have hJ : toRealJeffreysInfo (jointGaussianMeasure 0 (corrCov2 (19 / 20))) = 361 / 78 := by
        rw [toRealJeffreysInfo_corrCov2 (by norm_num)]; norm_num
      have hq_ne_top : q ≠ ∞ := ne_top_of_le_ne_top (by norm_num) hq2
      have hq_real_le : q.toReal ≤ 2 := by
        have h := ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hq2
        simpa using h
      have hof : ENNReal.ofReal q.toReal = q := ENNReal.ofReal_toReal hq_ne_top
      have hle2 : toRealRenyiInfo q.toReal (jointGaussianMeasure 0 (corrCov2 (19 / 20))) ≤
          toRealRenyiInfo 2 (jointGaussianMeasure 0 (corrCov2 (19 / 20))) :=
        monotoneOn_toRealRenyiInfo_gaussian 0 hS hq_real_le le_rfl hq_real_le
      have hI2 : toRealRenyiInfo 2 (jointGaussianMeasure 0 (corrCov2 (19 / 20))) =
          Real.log (400 / 39) := by
        rw [toRealRenyiInfo_gaussian_two 0 hS, mutualInfo_def,
          toReal_klDiv_gaussian_joint_indep 0 hS]
        have hnorm : (normRegMatrix (corrCov2 (19 / 20))).det = 39 / 400 := by
          rw [det_normRegMatrix_eq]
          have hX : (corrCov2 (19 / 20)).toBlocks₁₁ = 1 := rfl
          rw [hX, Matrix.det_one, div_one]
          dsimp only [corrCov2]
          rw [condCov_fromBlocks]
          simp; norm_num
        rw [hnorm, show (39 / 400 : ℝ) = (400 / 39 : ℝ)⁻¹ by norm_num, Real.log_inv]
        ring
      have hlog_lt : Real.log (400 / 39) < 4 := by
        have h4 : Real.log (400 / 39) = 4 * Real.log ((400 / 39 : ℝ) ^ (1 / 4 : ℝ)) := by
          rw [← Real.log_rpow (by positivity), ← Real.rpow_mul (by positivity)]
          norm_num
        have hrpow_lt : (400 / 39 : ℝ) ^ (1 / 4 : ℝ) < 2 := by
          rw [show (2 : ℝ) = ((16 : ℝ) ^ (1 / 4 : ℝ)) by
            rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by positivity)]
            norm_num]
          exact Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)
        have hlog1 := Real.log_le_sub_one_of_pos
          (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 400 / 39) (1 / 4 : ℝ))
        linarith
      intro heq
      have htr : toRealJeffreysInfo (jointGaussianMeasure 0 (corrCov2 (19 / 20))) =
          toRealRenyiInfo q.toReal (jointGaussianMeasure 0 (corrCov2 (19 / 20))) := by
        rw [toRealJeffreysInfo_def, toRealRenyiInfo_def, hof, heq]
      linarith
    · rcases eq_or_ne q ∞ with rfl | hq_ne_top
      · have hS := posDef_corrCov2 (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)
        refine ⟨corrCov2 (1 / 2), hS, ?_⟩
        have hI3 :
            renyiInfo (ENNReal.ofReal 3) (jointGaussianMeasure 0 (corrCov2 (1 / 2))) = ∞ := by
          simpa [show ((3 : ℝ) - 1)⁻¹ = 1 / 2 by norm_num] using
            renyiInfo_corrCov2_eq_top (q := 3) (by norm_num)
        have hItop : renyiInfo ∞ (jointGaussianMeasure 0 (corrCov2 (1 / 2))) = ∞ := by
          refine eq_top_iff.mpr ?_
          calc ∞ = renyiInfo (ENNReal.ofReal 3) (jointGaussianMeasure 0 (corrCov2 (1 / 2))) :=
                hI3.symm
            _ ≤ renyiInfo ∞ (jointGaussianMeasure 0 (corrCov2 (1 / 2))) := by
                rw [renyiInfo_def, renyiInfo_def]
                exact renyiDiv_mono le_top
        rw [hItop]
        exact jeffreysInfo_gaussian_ne_top 0 hS
      · have hq_gt : 2 < q.toReal := by
          have h := ENNReal.toReal_strict_mono hq_ne_top hq2
          simpa using h
        have hof : ENNReal.ofReal q.toReal = q := ENNReal.ofReal_toReal hq_ne_top
        rcases exists_renyiInfo_gaussian_eq_top_of_two_lt hq_gt with ⟨S, hS, htop⟩
        refine ⟨S, hS, ?_⟩
        rw [hof] at htop
        rw [htop]
        exact jeffreysInfo_gaussian_ne_top 0 hS

end JeffreysNotRenyi

section ErrataCounterexamples

/-- **Counterexample to the unhalved Gaussian density exponent in Appendix A**
(`arXiv:2303.17762v1`, Appendix A, Eqs. `(A3)`–`(A4)`, `\label{eq:P_XY}` and `\label{eq:P_XP_Y}`):
for $X, Y \sim \mathcal{N}(0, I_2)$ on `EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)` at $z = e_0$, the true
joint density `multivariateGaussianPDFReal 0 1 z` equals $(2\pi)^{-1} e^{-1/2}$, whereas the
printed expression $(2\pi)^{-1} e^{-\|z\|^2} = (2\pi)^{-1} e^{-1}$ omits the factor of $1/2$ in
the quadratic-form exponent. -/
theorem erratum_appendixA_density_counterexample :
    let S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := 1
    let z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := EuclideanSpace.single (Sum.inl 0) 1
    multivariateGaussianPDFReal 0 S z =
        (2 * π) ^ (-1 : ℝ) * Real.exp (-1 / 2) ∧
      multivariateGaussianPDFReal 0 S z ≠
        (2 * π) ^ (-1 : ℝ) * Real.exp (-1) := by
  intro S z
  have hpdf : multivariateGaussianPDFReal 0 S z =
      (2 * π) ^ (-1 : ℝ) * Real.exp (-1 / 2) := by
    rw [multivariateGaussianPDFReal_def]
    dsimp only
    have hcard : (Fintype.card (Fin 1 ⊕ Fin 1) : ℝ) = 2 := by simp
    have hinner : ⟪z - 0, S⁻¹.toEuclideanLin (z - 0)⟫ = 1 := by
      dsimp [S, z]
      simp
    rw [hcard, hinner]
    dsimp [S]
    simp only [Matrix.det_one, Real.one_rpow, mul_one]
    congr 2
    norm_num
  refine ⟨hpdf, ?_⟩
  rw [hpdf]
  intro heq
  have hpi_ne : ((2 * π) ^ (-1 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hexp := mul_left_cancel₀ hpi_ne heq
  have harg := Real.exp_injective hexp
  norm_num at harg

end ErrataCounterexamples

end Papers.arxiv_2303_17762
