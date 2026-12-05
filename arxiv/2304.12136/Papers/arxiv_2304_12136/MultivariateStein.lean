module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Patrick N. Raanes, Andreas S. Stordal, Rolf J. Lorentzen, "Review of ensemble gradients for
robust optimisation", arXiv:2304.12136 (v1), https://arxiv.org/abs/2304.12136. Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2304_12136.ConsistencyAndBlurring
public import PaperLib.Probability.Moments.SecondMomentMatrix

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Multivariate Stein's Lemma and Asymptotic Ensemble Gradient Limit

This module formalizes multivariate Stein's lemma (Section 2.3, `eq:cov_grad`, `eq:ensgrad_lim`)
from Raanes, Stordal, and Lorentzen (*Review of ensemble gradients for robust optimisation*,
`arXiv:2304.12136v1`):

- `integral_coord_mul_eq_integral_fderiv_stdGaussian`: standard-normal Stein integration by parts
  on any finite-dimensional Euclidean space `EuclideanSpace ℝ d` for differentiable $g$ with
  bounded Fréchet derivative.
- `multivariate_stein_lemma_cov` and `multivariate_stein_lemma`: for
  $u \sim \mathcal{N}(\mu, C_u)$ with positive-definite $C_u$ and differentiable
  $f : \mathrm{EuclideanSpace}\,\mathbb{R}\,d \to \mathbb{R}^p$ with bounded Fréchet derivative,
  $\mathbb{E}[\nabla f(u)] = C_{f, u} C_u^{-1}$ (`eq:cov_grad`).
- `tendsto_ensembleGrad_eq_integral_grad_ae` (`eq:ensgrad_lim`): combining strong consistency and
  multivariate Stein's lemma yields
  $\bar{\nabla}^{(N)} f \xrightarrow{\mathrm{a.s.}} \mathbb{E}[\nabla f(u)]$.

## Main declarations

- `Papers.arxiv_2304_12136.integral_coord_mul_eq_integral_fderiv_stdGaussian`,
  `Papers.arxiv_2304_12136.multivariate_stein_lemma_cov`,
  `Papers.arxiv_2304_12136.multivariate_stein_lemma`,
  `Papers.arxiv_2304_12136.tendsto_ensembleGrad_eq_integral_grad_ae`.

## Source correspondence

From `EnOpt-review.tex` (`arXiv:2304.12136v1`):

- `\label{eq:cov_grad}`, `\label{eq:ensgrad_lim}` (Section 2.3): `multivariate_stein_lemma_cov`,
  `multivariate_stein_lemma`, `tendsto_ensembleGrad_eq_integral_grad_ae`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_12136

open Filter MeasureTheory ProbabilityTheory Matrix Finset
open scoped Matrix MatrixOrder Topology RealInnerProductSpace

/-! ### Multivariate Stein's lemma (Section 2.3, `eq:cov_grad` and `eq:ensgrad_lim`) -/

section MultivariateStein

variable {d p : Type*} [Fintype d] [DecidableEq d]

private lemma norm_euclidean_single_one (k : d) :
    ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single k (1 : ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [PiLp.single_apply]
  nlinarith [norm_nonneg (EuclideanSpace.single k (1 : ℝ))]

/-- **Standard-normal directional Stein identity** on `EuclideanSpace ℝ d`:
for a differentiable function $g : \mathrm{EuclideanSpace}\,\mathbb{R}\,d \to \mathbb{R}$ with
bounded Fréchet derivative $\|D g(z)\| \le L$,
$\mathbb{E}_{z \sim \mathcal{N}(0, I)}[\langle e_k, z \rangle g(z)] =
\mathbb{E}_{z \sim \mathcal{N}(0, I)}[D g(z)(e_k)]$. -/
theorem integral_coord_mul_eq_integral_fderiv_stdGaussian
    {g : EuclideanSpace ℝ d → ℝ} {L : ℝ}
    (hg : Differentiable ℝ g)
    (hL : ∀ z : EuclideanSpace ℝ d, ‖fderiv ℝ g z‖ ≤ L)
    (k : d) :
    ∫ z : EuclideanSpace ℝ d, z k * g z ∂(stdGaussian (EuclideanSpace ℝ d)) =
      ∫ z : EuclideanSpace ℝ d,
        fderiv ℝ g z (EuclideanSpace.single k (1 : ℝ)) ∂(stdGaussian (EuclideanSpace ℝ d)) := by
  have hL_nn : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hlip : ∀ z : EuclideanSpace ℝ d, |g z| ≤ |g 0| + L * ‖z‖ := fun z ↦ by
    have hdiff := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ)
      (fun x _ ↦ hg x) (fun x _ ↦ hL x) convex_univ (Set.mem_univ 0) (Set.mem_univ z)
    rw [sub_zero, Real.norm_eq_abs] at hdiff
    linarith [abs_sub_abs_le_abs_sub (g z) (g 0)]
  let b : OrthonormalBasis d ℝ (EuclideanSpace ℝ d) := EuclideanSpace.basisFun d ℝ
  let Φ : (d → ℝ) → EuclideanSpace ℝ d := WithLp.toLp 2
  have hΦ_cont : Continuous Φ := PiLp.continuous_toLp 2 (fun _ : d ↦ ℝ)
  let μpi : Measure (d → ℝ) := Measure.pi fun _ : d ↦ gaussianReal 0 1
  have hstd : stdGaussian (EuclideanSpace ℝ d) = μpi.map Φ := by
    have h := stdGaussian_eq_map_pi_orthonormalBasis b
    convert h using 2
    ext x i
    simp [Φ, b, EuclideanSpace.basisFun_apply, Pi.single_apply]
  have hg_cont : Continuous g := hg.continuous
  have hL_int_pi : Integrable (fun x : d → ℝ ↦ x k * g (Φ x)) μpi := by
    have hnorm_x : ∀ x : d → ℝ, ‖Φ x‖ ≤ ∑ i : d, |x i| := fun x ↦ by
      have hsq : ‖Φ x‖ ^ 2 ≤ (∑ i : d, |x i|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hle : ∑ i : d, ‖(Φ x) i‖ ^ 2 = ∑ i : d, |x i| ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ by simp [Φ, Real.norm_eq_abs]
        rw [hle]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (x i)
      exact le_of_sq_le_sq hsq (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
    have hcoord_mem2 : ∀ i : d, MemLp (fun x : d → ℝ ↦ x i) 2 μpi := fun i ↦ by
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : d ↦ gaussianReal 0 1) i
      exact (memLp_id_gaussianReal 2).comp_measurePreserving hmp
    have hcoord_abs_mem2 : ∀ i : d, MemLp (fun x : d → ℝ ↦ |x i|) 2 μpi := fun i ↦
      (hcoord_mem2 i).norm
    have hdom : Integrable (fun x : d → ℝ ↦ |x k| * (|g 0| + L * ∑ i : d, |x i|)) μpi := by
      have h1 : Integrable (fun x : d → ℝ ↦ |g 0| * |x k|) μpi :=
        ((hcoord_abs_mem2 k).integrable one_le_two).const_mul |g 0|
      have h2 : Integrable (fun x : d → ℝ ↦ L * ∑ i : d, |x k| * |x i|) μpi :=
        (integrable_finsetSum Finset.univ fun i _ ↦
          (hcoord_abs_mem2 k).integrable_mul (hcoord_abs_mem2 i)).const_mul L
      refine (h1.add h2).congr (ae_of_all _ fun x ↦ ?_)
      simp only [Pi.add_apply, mul_add]
      rw [mul_comm |g 0| |x k|, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    refine hdom.mono' (((continuous_apply k).mul (hg_cont.comp hΦ_cont)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |x k| * |g (Φ x)| ≤ |x k| * (|g 0| + L * ‖Φ x‖) :=
        mul_le_mul_of_nonneg_left (hlip (Φ x)) (abs_nonneg _)
      _ ≤ |x k| * (|g 0| + L * ∑ i : d, |x i|) := by
        gcongr
        exact hnorm_x x
  have hR_int_pi : Integrable
      (fun x : d → ℝ ↦ fderiv ℝ g (Φ x) (EuclideanSpace.single k (1 : ℝ))) μpi := by
    have hmeas : AEStronglyMeasurable
        (fun x : d → ℝ ↦ fderiv ℝ g (Φ x) (EuclideanSpace.single k (1 : ℝ))) μpi :=
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).measurable.comp
        ((measurable_fderiv ℝ g).comp hΦ_cont.measurable)).aestronglyMeasurable
    refine Integrable.of_bound hmeas L (ae_of_all _ fun x ↦ ?_)
    calc
      ‖fderiv ℝ g (Φ x) (EuclideanSpace.single k (1 : ℝ))‖
          ≤ ‖fderiv ℝ g (Φ x)‖ * ‖EuclideanSpace.single k (1 : ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ L * 1 := by
        rw [norm_euclidean_single_one]
        exact mul_le_mul_of_nonneg_right (hL (Φ x)) zero_le_one
      _ = L := mul_one L
  have hlhs_map :
      ∫ z : EuclideanSpace ℝ d, z k * g z ∂(stdGaussian (EuclideanSpace ℝ d)) =
        ∫ x : d → ℝ, (Φ x) k * g (Φ x) ∂μpi := by
    rw [hstd]
    exact integral_map hΦ_cont.measurable.aemeasurable
      (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.mul hg_cont).aestronglyMeasurable)
  have hrhs_map :
      ∫ z : EuclideanSpace ℝ d,
          fderiv ℝ g z (EuclideanSpace.single k (1 : ℝ)) ∂(stdGaussian (EuclideanSpace ℝ d)) =
        ∫ x : d → ℝ, fderiv ℝ g (Φ x) (EuclideanSpace.single k (1 : ℝ)) ∂μpi := by
    rw [hstd]
    exact integral_map hΦ_cont.measurable.aemeasurable
      (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).measurable.comp
        (measurable_fderiv ℝ g)).aestronglyMeasurable)
  rw [hlhs_map, hrhs_map]
  let e := (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : d ↦ ℝ) (fun i ↦ i = k)).symm
  let e1 : (ℝ × ({i : d // ¬ i = k} → ℝ)) ≃ᵐ (d → ℝ) :=
    ((MeasurableEquiv.piUnique (fun _ : {i : d // i = k} ↦ ℝ)).symm.prodCongr
      (MeasurableEquiv.refl _)).trans e
  have hmp : MeasurePreserving e1
      ((gaussianReal 0 1).prod (Measure.pi fun _ : {i : d // ¬ i = k} ↦ gaussianReal 0 1)) μpi := by
    have h1 : MeasurePreserving (MeasurableEquiv.piUnique (fun _ : {i : d // i = k} ↦ ℝ)).symm
        (gaussianReal 0 1)
        (@Measure.pi {i : d // i = k} (fun _ ↦ ℝ) (Subtype.fintype fun i ↦ i = k) _
          fun _ ↦ gaussianReal 0 1) := by
      have hpi := (MeasureTheory.measurePreserving_piUnique
        (fun _ : {i : d // i = k} ↦ gaussianReal 0 1)).symm
      convert hpi using 2
    have h3 : MeasurePreserving e
        ((@Measure.pi {i : d // i = k} (fun _ ↦ ℝ) (Subtype.fintype fun i ↦ i = k) _
            fun _ ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : {i : d // ¬ i = k} ↦ gaussianReal 0 1)) μpi :=
      (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
        (fun _ : d ↦ gaussianReal 0 1) (fun i ↦ i = k)).symm
    exact h3.comp (h1.prod (MeasurePreserving.id _))
  have hL_p : Integrable (fun q : ℝ × ({i : d // ¬ i = k} → ℝ) ↦ (e1 q) k * g (Φ (e1 q)))
      ((gaussianReal 0 1).prod (Measure.pi fun _ : {i : d // ¬ i = k} ↦ gaussianReal 0 1)) :=
    (hmp.integrable_comp_emb e1.measurableEmbedding).mpr hL_int_pi
  have hR_p : Integrable
      (fun q : ℝ × ({i : d // ¬ i = k} → ℝ) ↦
        fderiv ℝ g (Φ (e1 q)) (EuclideanSpace.single k (1 : ℝ)))
      ((gaussianReal 0 1).prod (Measure.pi fun _ : {i : d // ¬ i = k} ↦ gaussianReal 0 1)) :=
    (hmp.integrable_comp_emb e1.measurableEmbedding).mpr hR_int_pi
  rw [← hmp.integral_comp' (g := fun x ↦ (Φ x) k * g (Φ x)),
    ← hmp.integral_comp' (g := fun x ↦ fderiv ℝ g (Φ x) (EuclideanSpace.single k (1 : ℝ))),
    integral_prod_symm _ (by simpa [Φ] using hL_p),
    integral_prod_symm _ hR_p]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  let γ : ℝ → EuclideanSpace ℝ d := fun t ↦ Φ (e1 (t, y))
  have he1_eq : ∀ (t : ℝ) (i : d), e1 (t, y) i = if hik : i = k then t else y ⟨i, hik⟩ := by
    intro t i
    change ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : d ↦ ℝ) (fun j ↦ j = k)).symm
      (fun _ ↦ t, y)) i = if hik : i = k then t else y ⟨i, hik⟩
    by_cases hik : i = k
    · subst hik
      simp
    · simp [hik]
  have hγ_eq : ∀ t : ℝ, γ t = γ 0 + t • EuclideanSpace.single k (1 : ℝ) := fun t ↦ by
    ext i
    simp only [γ, Φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, he1_eq]
    by_cases hik : i = k <;> simp [hik]
  have hγ_d : ∀ t : ℝ, HasDerivAt γ (EuclideanSpace.single k (1 : ℝ)) t := fun t ↦ by
    have hfun : γ = fun s ↦ γ 0 + s • EuclideanSpace.single k (1 : ℝ) := funext hγ_eq
    rw [hfun]
    simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single k (1 : ℝ))).const_add (γ 0)
  have hfγ : ∀ t : ℝ,
      HasDerivAt (fun s ↦ g (γ s)) (fderiv ℝ g (γ t) (EuclideanSpace.single k (1 : ℝ))) t :=
    fun t ↦ (hg (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_d t)
  have hderiv_eq : deriv (fun s ↦ g (γ s)) =
      fun t ↦ fderiv ℝ g (γ t) (EuclideanSpace.single k (1 : ℝ)) :=
    funext fun t ↦ (hfγ t).deriv
  have he1_k : ∀ t : ℝ, (Φ (e1 (t, y))) k = t := fun t ↦ by
    simp [Φ, he1_eq]
  have h1d_int1 : Integrable (fun t : ℝ ↦ t * g (γ t)) (gaussianReal 0 1) := by
    have hnorm_γ : ∀ t : ℝ, ‖γ t‖ ≤ ‖γ 0‖ + |t| := fun t ↦ by
      rw [hγ_eq t]
      calc
        ‖γ 0 + t • EuclideanSpace.single k (1 : ℝ)‖
            ≤ ‖γ 0‖ + ‖t • EuclideanSpace.single k (1 : ℝ)‖ := norm_add_le _ _
        _ = ‖γ 0‖ + |t| := by
          rw [norm_smul, Real.norm_eq_abs, norm_euclidean_single_one, mul_one]
    have hdom : Integrable (fun t : ℝ ↦ |t| * (|g 0| + L * ‖γ 0‖) + L * |t| ^ 2)
        (gaussianReal 0 1) := by
      have hmem2 : MemLp (fun t : ℝ ↦ |t|) 2 (gaussianReal 0 1) := (memLp_id_gaussianReal 2).norm
      have ha : Integrable (fun t : ℝ ↦ |t| * (|g 0| + L * ‖γ 0‖)) (gaussianReal 0 1) :=
        (hmem2.integrable one_le_two).mul_const _
      have hb : Integrable (fun t : ℝ ↦ L * |t| ^ 2) (gaussianReal 0 1) := by
        have hsq := hmem2.integrable_mul hmem2
        simpa [sq] using hsq.const_mul L
      exact ha.add hb
    refine hdom.mono'
      ((continuous_id.mul (hg_cont.comp (continuous_iff_continuousAt.mpr fun t ↦
        (hγ_d t).continuousAt))).aestronglyMeasurable)
      (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hbound : |g (γ t)| ≤ |g 0| + L * (‖γ 0‖ + |t|) :=
      (hlip (γ t)).trans (by gcongr; exact hnorm_γ t)
    calc
      |t| * |g (γ t)| ≤ |t| * (|g 0| + L * (‖γ 0‖ + |t|)) :=
        mul_le_mul_of_nonneg_left hbound (abs_nonneg t)
      _ = |t| * (|g 0| + L * ‖γ 0‖) + L * |t| ^ 2 := by ring
  have h1d_int2 : Integrable (deriv fun s ↦ g (γ s)) (gaussianReal 0 1) := by
    rw [hderiv_eq]
    have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hγ_d t).continuousAt
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ fderiv ℝ g (γ t) (EuclideanSpace.single k (1 : ℝ))) (gaussianReal 0 1) :=
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).measurable.comp
        ((measurable_fderiv ℝ g).comp hγ_cont.measurable)).aestronglyMeasurable
    refine Integrable.of_bound hmeas L (ae_of_all _ fun t ↦ ?_)
    calc
      ‖fderiv ℝ g (γ t) (EuclideanSpace.single k (1 : ℝ))‖
          ≤ ‖fderiv ℝ g (γ t)‖ * ‖EuclideanSpace.single k (1 : ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ L * 1 := by
        rw [norm_euclidean_single_one]
        exact mul_le_mul_of_nonneg_right (hL (γ t)) zero_le_one
      _ = L := mul_one L
  have hstein := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal
    (fun s ↦ g (γ s)) (fun t ↦ (hfγ t).differentiableAt) h1d_int1 h1d_int2
  simpa only [he1_k, hderiv_eq] using hstein

/-- **Multivariate Stein's lemma in covariance form** (`eq:cov_grad`, Section 2.3):
for $u \sim \mathcal{N}(\mu, C_u)$ with $C_u$ positive semidefinite and a differentiable scalar
function $g : \mathrm{EuclideanSpace}\,\mathbb{R}\,d \to \mathbb{R}$ with bounded Fréchet
derivative,
$\mathrm{Cov}(g(u), u_i) = \sum_k (C_u)_{i, k} \, \mathbb{E}[\partial_k g(u)]$. -/
theorem multivariate_stein_lemma_cov
    (μ : EuclideanSpace ℝ d) {C_u : Matrix d d ℝ} (hCu : C_u.PosSemidef)
    {g : EuclideanSpace ℝ d → ℝ} {L : ℝ}
    (hg : Differentiable ℝ g)
    (hL : ∀ u : EuclideanSpace ℝ d, ‖fderiv ℝ g u‖ ≤ L)
    (i : d) :
    cov[g, fun u : EuclideanSpace ℝ d ↦ u i; multivariateGaussian μ C_u] =
      ∑ k : d, C_u i k *
        ∫ u : EuclideanSpace ℝ d, fderiv ℝ g u (EuclideanSpace.single k (1 : ℝ))
          ∂(multivariateGaussian μ C_u) := by
  let S : Matrix d d ℝ := CFC.sqrt C_u
  have hS_symm : S.IsSymm :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C_u)).isHermitian.eq
  have hS_sq : S * S = C_u := CFC.sqrt_mul_sqrt_self C_u (Matrix.nonneg_iff_posSemidef.mpr hCu)
  let T : EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d := Matrix.toEuclideanCLM (𝕜 := ℝ) S
  let Ψ : EuclideanSpace ℝ d → EuclideanSpace ℝ d := fun z ↦ μ + T z
  have hΨ_map : multivariateGaussian μ C_u = (stdGaussian (EuclideanSpace ℝ d)).map Ψ := rfl
  have hΨ_diff : ∀ z : EuclideanSpace ℝ d, HasFDerivAt Ψ T z := fun z ↦
    (T.hasFDerivAt (x := z)).const_add μ
  let h : EuclideanSpace ℝ d → ℝ := fun z ↦ g (Ψ z)
  have hh_diff : Differentiable ℝ h := fun z ↦ (hg (Ψ z)).comp z (hΨ_diff z).differentiableAt
  have hh_fderiv : ∀ z : EuclideanSpace ℝ d, fderiv ℝ h z = (fderiv ℝ g (Ψ z)).comp T := fun z ↦
    ((hg (Ψ z)).hasFDerivAt.comp z (hΨ_diff z)).fderiv
  have hh_L : ∀ z : EuclideanSpace ℝ d, ‖fderiv ℝ h z‖ ≤ L * ‖T‖ := fun z ↦ by
    rw [hh_fderiv z]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hL (Ψ z)) (norm_nonneg T))
  have hcov_eq :
      cov[g, fun u : EuclideanSpace ℝ d ↦ u i; multivariateGaussian μ C_u] =
        ∫ u : EuclideanSpace ℝ d, (u i - μ i) * g u ∂(multivariateGaussian μ C_u) := by
    have hmean_u : ∫ u : EuclideanSpace ℝ d, u i ∂(multivariateGaussian μ C_u) = μ i :=
      TauCeti.Probability.integral_eval_multivariateGaussian μ C_u i
    have hmem_u : MemLp (fun u : EuclideanSpace ℝ d ↦ u i) 2 (multivariateGaussian μ C_u) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp'
        (IsGaussian.memLp_two_id (μ := multivariateGaussian μ C_u))
    have hmem_g : MemLp g 2 (multivariateGaussian μ C_u) := by
      have hlip : ∀ u : EuclideanSpace ℝ d, ‖g u‖ ≤ |g 0| + L * ‖u‖ := fun u ↦ by
        have hd := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ)
          (fun x _ ↦ hg x) (fun x _ ↦ hL x) convex_univ (Set.mem_univ 0) (Set.mem_univ u)
        rw [sub_zero, Real.norm_eq_abs] at hd
        rw [Real.norm_eq_abs]
        linarith [abs_sub_abs_le_abs_sub (g u) (g 0)]
      have hdom : MemLp (fun u : EuclideanSpace ℝ d ↦ |g 0| + L * ‖u‖) 2
          (multivariateGaussian μ C_u) :=
        (memLp_const |g 0|).add
          ((IsGaussian.memLp_two_id (μ := multivariateGaussian μ C_u)).norm.const_mul L)
      exact hdom.mono' hg.continuous.aestronglyMeasurable (ae_of_all _ hlip)
    rw [covariance_comm, covariance_eq_sub hmem_u hmem_g, hmean_u]
    have hsplit : (fun u : EuclideanSpace ℝ d ↦ (u i - μ i) * g u) =
        fun u ↦ u i * g u - μ i * g u := by ext u; ring
    have hint1 : Integrable (fun u : EuclideanSpace ℝ d ↦ u i * g u)
        (multivariateGaussian μ C_u) := hmem_u.integrable_mul hmem_g
    have hint2 : Integrable (fun u : EuclideanSpace ℝ d ↦ μ i * g u)
        (multivariateGaussian μ C_u) := (hmem_g.integrable one_le_two).const_mul (μ i)
    rw [hsplit, integral_sub hint1 hint2, integral_const_mul]
    rfl
  have hcov_map :
      ∫ u : EuclideanSpace ℝ d, (u i - μ i) * g u ∂(multivariateGaussian μ C_u) =
        ∫ z : EuclideanSpace ℝ d, ((Ψ z) i - μ i) * g (Ψ z)
          ∂(stdGaussian (EuclideanSpace ℝ d)) := by
    rw [hΨ_map]
    exact integral_map (by fun_prop)
      ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.sub continuous_const).mul
        hg.continuous).aestronglyMeasurable)
  rw [hcov_eq, hcov_map]
  have hT_apply : ∀ (z : EuclideanSpace ℝ d) (r : d), (T z) r = ∑ l : d, S r l * z l := by
    intro z r
    change (Matrix.toLpLin 2 2 S z) r = ∑ l : d, S r l * z l
    rw [Matrix.toLpLin_apply]
    simp [Matrix.mulVec, dotProduct]
  have hΨ_sub : ∀ z : EuclideanSpace ℝ d, (Ψ z) i - μ i = ∑ l : d, S i l * z l := fun z ↦ by
    simp only [Ψ, PiLp.add_apply, add_sub_cancel_left]
    exact hT_apply z i
  have hint_term : ∀ l : d,
      Integrable (fun z : EuclideanSpace ℝ d ↦ z l * h z) (stdGaussian (EuclideanSpace ℝ d)) := by
    intro l
    have hmem_z : MemLp (fun z : EuclideanSpace ℝ d ↦ z l) 2 (stdGaussian (EuclideanSpace ℝ d)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) l).comp_memLp'
        (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ d)))
    have hmem_h : MemLp h 2 (stdGaussian (EuclideanSpace ℝ d)) := by
      have hlip : ∀ z : EuclideanSpace ℝ d, ‖h z‖ ≤ |h 0| + (L * ‖T‖) * ‖z‖ := fun z ↦ by
        have hd := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ)
          (fun x _ ↦ hh_diff x) (fun x _ ↦ hh_L x) convex_univ (Set.mem_univ 0) (Set.mem_univ z)
        rw [sub_zero, Real.norm_eq_abs] at hd
        rw [Real.norm_eq_abs]
        linarith [abs_sub_abs_le_abs_sub (h z) (h 0)]
      exact ((memLp_const |h 0|).add
        ((IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ d))).norm.const_mul
          (L * ‖T‖))).mono' hh_diff.continuous.aestronglyMeasurable (ae_of_all _ hlip)
    exact hmem_z.integrable_mul hmem_h
  have hlhs_eq : (fun z : EuclideanSpace ℝ d ↦ ((Ψ z) i - μ i) * g (Ψ z)) =
      fun z ↦ ∑ l : d, S i l * (z l * h z) := by
    ext z
    rw [hΨ_sub z, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ by simp [h]; ring
  rw [hlhs_eq, integral_finsetSum Finset.univ fun l _ ↦ (hint_term l).const_mul (S i l)]
  simp_rw [integral_const_mul,
    integral_coord_mul_eq_integral_fderiv_stdGaussian hh_diff hh_L]
  have hT_single : ∀ l : d,
      T (EuclideanSpace.single l (1 : ℝ)) = ∑ k : d, S k l • EuclideanSpace.single k (1 : ℝ) := by
    intro l
    ext k
    rw [hT_apply (EuclideanSpace.single l (1 : ℝ)) k]
    simp [PiLp.single_apply, Pi.single_apply]
  have hint_df : ∀ k : d,
      Integrable (fun z : EuclideanSpace ℝ d ↦ fderiv ℝ g (Ψ z) (EuclideanSpace.single k (1 : ℝ)))
        (stdGaussian (EuclideanSpace ℝ d)) := fun k ↦ by
    have hmeas : AEStronglyMeasurable
        (fun z : EuclideanSpace ℝ d ↦ fderiv ℝ g (Ψ z) (EuclideanSpace.single k (1 : ℝ)))
        (stdGaussian (EuclideanSpace ℝ d)) :=
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).measurable.comp
        ((measurable_fderiv ℝ g).comp (by fun_prop))).aestronglyMeasurable
    refine Integrable.of_bound hmeas L (ae_of_all _ fun z ↦ ?_)
    calc
      ‖fderiv ℝ g (Ψ z) (EuclideanSpace.single k (1 : ℝ))‖
          ≤ ‖fderiv ℝ g (Ψ z)‖ * ‖EuclideanSpace.single k (1 : ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ L * 1 := by
        rw [norm_euclidean_single_one]
        exact mul_le_mul_of_nonneg_right (hL (Ψ z)) zero_le_one
      _ = L := mul_one L
  have hinner : ∀ l : d,
      ∫ z : EuclideanSpace ℝ d, fderiv ℝ h z (EuclideanSpace.single l (1 : ℝ))
          ∂(stdGaussian (EuclideanSpace ℝ d)) =
        ∑ k : d, S k l *
          ∫ z : EuclideanSpace ℝ d, fderiv ℝ g (Ψ z) (EuclideanSpace.single k (1 : ℝ))
            ∂(stdGaussian (EuclideanSpace ℝ d)) := fun l ↦ by
    have hfun : (fun z : EuclideanSpace ℝ d ↦ fderiv ℝ h z (EuclideanSpace.single l (1 : ℝ))) =
        fun z ↦ ∑ k : d, S k l * fderiv ℝ g (Ψ z) (EuclideanSpace.single k (1 : ℝ)) := by
      ext z
      rw [hh_fderiv z, ContinuousLinearMap.comp_apply, hT_single l, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul]
    rw [hfun, integral_finsetSum Finset.univ fun k _ ↦ (hint_df k).const_mul (S k l)]
    simp_rw [integral_const_mul]
  simp_rw [hinner, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcoeff : ∑ l : d, S i l * (S k l *
      ∫ z : EuclideanSpace ℝ d, fderiv ℝ g (Ψ z) (EuclideanSpace.single k (1 : ℝ))
        ∂(stdGaussian (EuclideanSpace ℝ d))) =
      C_u i k * ∫ z : EuclideanSpace ℝ d, fderiv ℝ g (Ψ z) (EuclideanSpace.single k (1 : ℝ))
        ∂(stdGaussian (EuclideanSpace ℝ d)) := by
    have hassoc : ∀ l : d,
        S i l * (S k l *
          ∫ z : EuclideanSpace ℝ d, fderiv ℝ g (Ψ z) (EuclideanSpace.single k (1 : ℝ))
            ∂(stdGaussian (EuclideanSpace ℝ d))) =
          (S i l * S l k) *
            ∫ z : EuclideanSpace ℝ d, fderiv ℝ g (Ψ z) (EuclideanSpace.single k (1 : ℝ))
              ∂(stdGaussian (EuclideanSpace ℝ d)) := fun l ↦ by
      rw [hS_symm.apply l k, mul_assoc]
    simp_rw [hassoc, ← Finset.sum_mul]
    congr 1
    have hmul : (S * S) i k = C_u i k := congrFun (congrFun hS_sq i) k
    simpa [Matrix.mul_apply] using hmul
  rw [hcoeff]
  congr 1
  symm
  exact integral_map (by fun_prop)
    (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).measurable.comp
      (measurable_fderiv ℝ g)).aestronglyMeasurable)

/-- **Multivariate Stein's lemma** (`eq:cov_grad`, Section 2.3):
for $u \sim \mathcal{N}(\mu, C_u)$ with positive-definite $C_u$ and a vector-valued function
$f : \mathrm{EuclideanSpace}\,\mathbb{R}\,d \to (p \to \mathbb{R})$ whose coordinates are
differentiable with bounded Fréchet derivatives, the expected Jacobian matrix equals the exact
regression coefficient matrix:
$\mathbb{E}[\nabla f(u)] = C_{f, u} C_u^{-1}$. -/
theorem multivariate_stein_lemma
    (μ : EuclideanSpace ℝ d) {C_u : Matrix d d ℝ} (hCu : C_u.PosDef)
    {f : EuclideanSpace ℝ d → (p → ℝ)} {L : p → ℝ}
    (hf : ∀ j : p, Differentiable ℝ fun u ↦ f u j)
    (hL : ∀ (j : p) (u : EuclideanSpace ℝ d), ‖fderiv ℝ (fun v ↦ f v j) u‖ ≤ L j) :
    (Matrix.of fun (j : p) (k : d) ↦
      ∫ u : EuclideanSpace ℝ d, fderiv ℝ (fun v ↦ f v j) u (EuclideanSpace.single k (1 : ℝ))
        ∂(multivariateGaussian μ C_u)) =
      (Matrix.of fun (j : p) (i : d) ↦
        cov[fun u : EuclideanSpace ℝ d ↦ f u j, fun u ↦ u i; multivariateGaussian μ C_u]) *
        C_u⁻¹ := by
  have hCu_symm : C_u.IsSymm := hCu.isHermitian.eq
  have hmul :
      (Matrix.of fun (j : p) (i : d) ↦
        cov[fun u : EuclideanSpace ℝ d ↦ f u j, fun u ↦ u i; multivariateGaussian μ C_u]) =
      (Matrix.of fun (j : p) (k : d) ↦
        ∫ u : EuclideanSpace ℝ d, fderiv ℝ (fun v ↦ f v j) u (EuclideanSpace.single k (1 : ℝ))
          ∂(multivariateGaussian μ C_u)) * C_u := by
    ext j i
    rw [Matrix.of_apply, Matrix.mul_apply,
      multivariate_stein_lemma_cov μ hCu.posSemidef (hf j) (hL j) i]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.of_apply, mul_comm, hCu_symm.apply k i]
  rw [hmul, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv C_u (isUnit_iff_ne_zero.mpr hCu.det_pos.ne'), Matrix.mul_one]

/-- **Asymptotic limit of the ensemble gradient for Gaussian ensembles** (`eq:ensgrad_lim`,
Section 2.3): for i.i.d. draws $u_n \sim \mathcal{N}(\mu, C_u)$ with positive-definite $C_u$ and
differentiable $f$ with bounded Fréchet derivative, the ensemble regression gradient converges
almost surely to the expected Jacobian $\mathbb{E}[\nabla f(u)]$. -/
theorem tendsto_ensembleGrad_eq_integral_grad_ae [Finite p]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Useq : ℕ → Ω → EuclideanSpace ℝ d} (μ : EuclideanSpace ℝ d) {C_u : Matrix d d ℝ}
    (hCu : C_u.PosDef)
    (hLaw : ∀ k : ℕ, HasLaw (Useq k) (multivariateGaussian μ C_u) P)
    (hindep : Pairwise fun k l : ℕ ↦ IndepFun (Useq k) (Useq l) P)
    {f : EuclideanSpace ℝ d → (p → ℝ)} {L : p → ℝ}
    (hf : ∀ j : p, Differentiable ℝ fun u ↦ f u j)
    (hL : ∀ (j : p) (u : EuclideanSpace ℝ d), ‖fderiv ℝ (fun v ↦ f v j) u‖ ≤ L j) :
    ∀ᵐ ω ∂P,
      Tendsto
        (fun N : ℕ ↦
          ensembleGrad (fun u : d → ℝ ↦ f (WithLp.toLp 2 u))
            (ensemblePrefix (fun k ω ↦ (Useq k ω).ofLp) N ω))
        atTop
        (𝓝 (Matrix.of fun (j : p) (k : d) ↦
          ∫ u : EuclideanSpace ℝ d,
            fderiv ℝ (fun v ↦ f v j) u (EuclideanSpace.single k (1 : ℝ))
              ∂(multivariateGaussian μ C_u))) := by
  let f' : (d → ℝ) → (p → ℝ) := fun u ↦ f (WithLp.toLp 2 u)
  let U' : ℕ → Ω → (d → ℝ) := fun k ω ↦ (Useq k ω).ofLp
  have hof_meas : Measurable (WithLp.ofLp : EuclideanSpace ℝ d → (d → ℝ)) :=
    (PiLp.continuous_ofLp 2 (fun _ : d ↦ ℝ)).measurable
  have hto_meas : Measurable (WithLp.toLp 2 : (d → ℝ) → EuclideanSpace ℝ d) :=
    (PiLp.continuous_toLp 2 (fun _ : d ↦ ℝ)).measurable
  have hident : ∀ k : ℕ, IdentDistrib (U' k) (U' 0) P P := fun k ↦ by
    have h0 : IdentDistrib (Useq k) (Useq 0) P P :=
      ⟨(hLaw k).aemeasurable, (hLaw 0).aemeasurable, (hLaw k).map_eq.trans (hLaw 0).map_eq.symm⟩
    exact h0.comp hof_meas
  have hindep' : Pairwise fun k l : ℕ ↦ IndepFun (U' k) (U' l) P :=
    fun k l hkl ↦ (hindep hkl).comp hof_meas hof_meas
  have hcov_coord : ∀ i j : d,
      cov[fun ω ↦ U' 0 ω i, fun ω ↦ U' 0 ω j; P] = C_u i j := fun i j ↦ by
    have hmap : P.map (Useq 0) = multivariateGaussian μ C_u := (hLaw 0).map_eq
    have h1 := covariance_map (μ := P) (X := fun u : EuclideanSpace ℝ d ↦ u i)
      (Y := fun u : EuclideanSpace ℝ d ↦ u j) (Z := Useq 0)
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aestronglyMeasurable
      (hLaw 0).aemeasurable
    rw [hmap, covariance_eval_multivariateGaussian hCu.posSemidef i j] at h1
    exact h1.symm
  have hcov_f : ∀ (j : p) (i : d),
      cov[fun ω ↦ f' (U' 0 ω) j, fun ω ↦ U' 0 ω i; P] =
        cov[fun u : EuclideanSpace ℝ d ↦ f u j, fun u ↦ u i; multivariateGaussian μ C_u] := by
    intro j i
    have hmap : P.map (Useq 0) = multivariateGaussian μ C_u := (hLaw 0).map_eq
    have h1 := covariance_map (μ := P) (X := fun u : EuclideanSpace ℝ d ↦ f u j)
      (Y := fun u : EuclideanSpace ℝ d ↦ u i) (Z := Useq 0)
      (hf j).continuous.aestronglyMeasurable
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
      (hLaw 0).aemeasurable
    rw [hmap] at h1
    exact h1.symm
  have hu_mem : ∀ i : d, MemLp (fun ω ↦ U' 0 ω i) 2 P := fun i ↦ by
    have hmem_gauss : MemLp (fun u : EuclideanSpace ℝ d ↦ u i) 2 (multivariateGaussian μ C_u) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp'
        (IsGaussian.memLp_two_id (μ := multivariateGaussian μ C_u))
    rw [← (hLaw 0).map_eq] at hmem_gauss
    exact hmem_gauss.comp_of_map (hLaw 0).aemeasurable
  have hfu_mem : ∀ j : p, MemLp (fun ω ↦ f' (U' 0 ω) j) 2 P := fun j ↦ by
    have hlip : ∀ u : EuclideanSpace ℝ d, ‖f u j‖ ≤ |f 0 j| + L j * ‖u‖ := fun u ↦ by
      have hd := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ)
        (fun x _ ↦ hf j x) (fun x _ ↦ hL j x) convex_univ (Set.mem_univ 0) (Set.mem_univ u)
      rw [sub_zero, Real.norm_eq_abs] at hd
      rw [Real.norm_eq_abs]
      linarith [abs_sub_abs_le_abs_sub (f u j) (f 0 j)]
    have hmem_gauss : MemLp (fun u : EuclideanSpace ℝ d ↦ f u j) 2 (multivariateGaussian μ C_u) :=
      ((memLp_const |f 0 j|).add
        ((IsGaussian.memLp_two_id (μ := multivariateGaussian μ C_u)).norm.const_mul
          (L j))).mono' (hf j).continuous.aestronglyMeasurable (ae_of_all _ hlip)
    rw [← (hLaw 0).map_eq] at hmem_gauss
    exact hmem_gauss.comp_of_map (hLaw 0).aemeasurable
  have hCu_eq : (Matrix.of fun (i j : d) ↦ cov[fun ω ↦ U' 0 ω i, fun ω ↦ U' 0 ω j; P]) = C_u := by
    ext i j; simp [hcov_coord i j]
  have hCfu_eq : (Matrix.of fun (j : p) (i : d) ↦
      cov[fun ω ↦ f' (U' 0 ω) j, fun ω ↦ U' 0 ω i; P]) =
      Matrix.of fun (j : p) (i : d) ↦
        cov[fun u : EuclideanSpace ℝ d ↦ f u j, fun u ↦ u i; multivariateGaussian μ C_u] := by
    ext j i; simp [hcov_f j i]
  have hcons := tendsto_ensembleGrad_ae (P := P) (Useq := U') f' hfu_mem hu_mem hident hindep'
    (fun j ↦ (hf j).continuous.measurable.comp hto_meas) (hCu_eq.symm ▸ hCu)
  rw [hCu_eq, hCfu_eq, ← multivariate_stein_lemma μ hCu hf hL] at hcons
  exact hcons

end MultivariateStein

end Papers.arxiv_2304_12136
