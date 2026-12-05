module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasper M Everink, Yiqiu Dong, Martin S
   Andersen, "Sparse Bayesian inference with regularized Gaussian distributions *",
   arXiv:2302.07012, https://arxiv.org/abs/2302.07012, DOI:
   https://doi.org/10.1088/1361-6420/acf9c5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.PolyhedralProximal
public import PaperLib.Optimization.FirstOrder.VariableMetricProx
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Papers.arxiv_2302_07012.AppendixMeasureTopology
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Regularized Multivariate Gaussian Distributions: General Theory

This module formalizes Subsection 2.1 (*General theory*, lines 188–321) of Jasper M. Everink,
Yiqiu Dong, and Martin S. Andersen, *Sparse Bayesian Inference with Regularized Gaussian
Distributions* (`arXiv:2302.07012v1`), under standard Lean axioms.

Given $x^\star \sim \mathcal{N}(\mu, S)$ on $\mathbb{R}^\iota$ with positive-definite covariance
$S$ and a proper lower semicontinuous convex regularizer $f \in \Gamma_0(\mathbb{R}^\iota)$, the
*regularized Gaussian* is the pushforward of $\mathcal{N}(\mu, S)$ under the variable-metric
proximal map $\mathrm{prox}_{S^{-1}, f}(x) = \arg\min_z \{\frac{1}{2}\|z - x\|_{S^{-1}}^2 + f(z)\}$.

## Main declarations

- `Papers.arxiv_2302_07012.regularizedGaussian`,
  `Papers.arxiv_2302_07012.regularizedGaussian_def`,
  `Papers.arxiv_2302_07012.isProbabilityMeasure_regularizedGaussian`,
  `Papers.arxiv_2302_07012.instIsProbabilityMeasureRegularizedGaussian`,
  `Papers.arxiv_2302_07012.hasLaw_variableMetricProx`: pushforward law and `HasLaw` transfer.
- `Papers.arxiv_2302_07012.continuous_variableMetricProx`,
  `Papers.arxiv_2302_07012.measurable_variableMetricProx`,
  `Papers.arxiv_2302_07012.range_variableMetricProx_eq_setOf_subdifferential_nonempty`,
  `Papers.arxiv_2302_07012.range_variableMetricProx_subset_dom`,
  `Papers.arxiv_2302_07012.closure_range_variableMetricProx`: continuity, measurability, exact
  range, and
  $\mathrm{cl}(\mathrm{range}(\mathrm{prox}_{M, f})) = \mathrm{cl}(\mathrm{dom}\,f)$.
- `Papers.arxiv_2302_07012.posDef_smul_transpose_mul_self_of_ker_eq_bot`,
  `Papers.arxiv_2302_07012.leastSquares_minimizers_eq_variableMetricProxSet`: full-rank linear
  least-squares reduction to `TauCeti.variableMetricProxSet`.
- `Papers.arxiv_2302_07012.posDef_inv_add_transpose_mul_self`,
  `Papers.arxiv_2302_07012.inGamma0_half_norm_sub_sq`,
  `Papers.arxiv_2302_07012.variableMetricProx_tikhonov`,
  `Papers.arxiv_2302_07012.regularizedGaussian_tikhonov`: Tikhonov closed form and Gaussianity.
- `Papers.arxiv_2302_07012.support_regularizedGaussian`: topological support identity
  $\mathrm{supp}(\mathrm{regularizedGaussian}\,\mu\,S\,f) = \mathrm{cl}(\mathrm{dom}\,f)$.
- `Papers.arxiv_2302_07012.subdifferential_eq_singleton_of_hasGradientAt`,
  `Papers.arxiv_2302_07012.absolutelyContinuous_regularizedGaussian_of_locallyLipschitzOn_grad`:
  Lebesgue absolute continuity under an open effective domain and locally Lipschitz gradient.
- `Papers.arxiv_2302_07012.regularizedGaussian_pos_of_subdiff_param`,
  `Papers.arxiv_2302_07012.prob_variableMetricProx_mem_image_pos`,
  `Papers.arxiv_2302_07012.regularizedGaussian_pos_of_homeomorph_subdiff_param`,
  `Papers.arxiv_2302_07012.regularizedGaussian_low_dim_empty_interior_eq_zero`: positive
  probability on
  low-dimensional manifolds and empty-interior `Fin 3` counterexample.

## Source correspondence

- `\eqref{eq:proximal_derivation}` (`arXiv:2302.07012v1`, `main.tex:190–200`):
  `Papers.arxiv_2302_07012.posDef_smul_transpose_mul_self_of_ker_eq_bot`,
  `Papers.arxiv_2302_07012.leastSquares_minimizers_eq_variableMetricProxSet`.
- `\label{as:gaussian}`, `\label{def:regularized_Gaussian}` (`arXiv:2302.07012v1`,
  `main.tex:203–217`): `Papers.arxiv_2302_07012.regularizedGaussian`,
  `Papers.arxiv_2302_07012.continuous_variableMetricProx`,
  `Papers.arxiv_2302_07012.isProbabilityMeasure_regularizedGaussian`,
  `Papers.arxiv_2302_07012.hasLaw_variableMetricProx`.
- Generalized Tikhonov (`arXiv:2302.07012v1`, `main.tex:218–221`):
  `Papers.arxiv_2302_07012.variableMetricProx_tikhonov`,
  `Papers.arxiv_2302_07012.regularizedGaussian_tikhonov`.
- `\label{prop:regularized_support}` (`arXiv:2302.07012v1`, `main.tex:225–234`):
  `Papers.arxiv_2302_07012.closure_range_variableMetricProx`,
  `Papers.arxiv_2302_07012.support_regularizedGaussian`.
- `\label{prop:lipschitz_density}` (`arXiv:2302.07012v1`, `main.tex:238–251`):
  `Papers.arxiv_2302_07012.absolutelyContinuous_regularizedGaussian_of_locallyLipschitzOn_grad`.
- `\label{thm:low_dimensional}` (`arXiv:2302.07012v1`, `main.tex:255–281`):
  `Papers.arxiv_2302_07012.regularizedGaussian_pos_of_subdiff_param`,
  `Papers.arxiv_2302_07012.prob_variableMetricProx_mem_image_pos`,
  `Papers.arxiv_2302_07012.regularizedGaussian_pos_of_homeomorph_subdiff_param`,
  `Papers.arxiv_2302_07012.regularizedGaussian_low_dim_empty_interior_eq_zero`.

## Formalization Notes

1. **Range vs. closure in Proposition 2.2 (`arXiv:2302.07012v1`, `main.tex:233`)**: For general
   $f \in \Gamma_0(\mathbb{R}^n)$, $\mathrm{range}(\mathrm{prox}_f^{\Sigma^{-1}}) =
   \{z \mid \partial f(z) \neq \emptyset\}$
   (`Papers.arxiv_2302_07012.range_variableMetricProx_eq_setOf_subdifferential_nonempty`), while
   Moreau
   approximants give $\mathrm{cl}(\mathrm{range}(\mathrm{prox}_f^{\Sigma^{-1}})) =
   \mathrm{cl}(\mathrm{dom}(f))$ (`Papers.arxiv_2302_07012.closure_range_variableMetricProx`), so
   Proposition 2.2 holds unconditionally.
2. **Nonempty-interior hypothesis in Theorem 2.4 (`arXiv:2302.07012v1`, `main.tex:255–281`)**: For
   the homeomorphic image of $U \times V \subseteq \mathbb{R}^k \times \mathbb{R}^{n - k}$ in
   $\mathbb{R}^n$ to contain an open set (`main.tex:280`), one needs $k \le n$,
   $\mathrm{int}(U) \neq \emptyset$, and $\mathrm{int}(V) \neq \emptyset$; otherwise a compact
   segment $U \subset \mathbb{R}^2$ ($n = 3, k = 2$, $f(x) = |x_3|$, $V = [-1, 1]$) satisfies all
   printed hypotheses with probability zero
   (`Papers.arxiv_2302_07012.regularizedGaussian_low_dim_empty_interior_eq_zero`).
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Module Set
open scoped ENNReal NNReal Matrix InnerProductSpace RealInnerProductSpace Topology
namespace Papers.arxiv_2302_07012

open ProbabilityTheory

/-! ### Variable-metric proximal continuity, range, and regularized Gaussian definition -/

private lemma one_toEuclideanLin_apply {α : Type*} [Fintype α] [DecidableEq α]
    (x : EuclideanSpace ℝ α) : (1 : Matrix α α ℝ).toEuclideanLin x = x := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]

section RegularizedGaussianDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Gaussian distribution `multivariateGaussian μ S` regularized by an extended-real functional
`f : EuclideanSpace ℝ ι → EReal`, defined as the pushforward measure under
`TauCeti.variableMetricProx S⁻¹ f`. -/
def regularizedGaussian (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (f : EuclideanSpace ℝ ι → EReal) : Measure (EuclideanSpace ℝ ι) :=
  (multivariateGaussian μ S).map (TauCeti.variableMetricProx S⁻¹ f)

/-- Unfolded definition of `Papers.arxiv_2302_07012.regularizedGaussian`. -/
theorem regularizedGaussian_def (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (f : EuclideanSpace ℝ ι → EReal) :
    regularizedGaussian μ S f =
      (multivariateGaussian μ S).map (TauCeti.variableMetricProx S⁻¹ f) := by
  rw [regularizedGaussian]

private lemma mul_inv_of_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)

private lemma inv_mul_of_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)

private lemma gramFactor_of_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∃ A : Matrix ι ι ℝ, Aᵀ * A = M ∧ A.det ≠ 0 := by
  obtain ⟨A, hA⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hM.posSemidef
  have hAT : Aᵀ * A = M := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.symm
  have hunit : IsUnit A := (Matrix.isUnit_iff_posDef_of_transpose_mul_self hAT).mpr hM
  exact ⟨A, hAT, ((Matrix.isUnit_iff_isUnit_det A).mp hunit).ne_zero⟩

private lemma inGamma0_comp_symm {A : Matrix ι ι ℝ} (hdet : A.det ≠ 0)
    {f : EuclideanSpace ℝ ι → EReal} (hf : TauCeti.InGamma0 f) :
    TauCeti.InGamma0 (f ∘ (A.toEuclideanCLE hdet).symm) := by
  let e := A.toEuclideanCLE hdet
  rw [TauCeti.inGamma0_iff]
  refine ⟨TauCeti.isProper_iff.mpr ⟨fun _ ↦ hf.isProper.ne_bot _, ?_⟩, ?_,
    hf.lowerSemicontinuous.comp e.symm.continuous⟩
  · obtain ⟨x₀, hx₀⟩ := hf.isProper.exists_ne_top
    exact ⟨e x₀, by dsimp [e]; rwa [ContinuousLinearEquiv.symm_apply_apply]⟩
  · convert hf.convex_epigraph.linear_preimage ((e.symm.toLinearMap).prodMap LinearMap.id) using 1
    ext ⟨u, r⟩; simp [e]

private lemma variableMetricProx_eq_conj_proximalMap {A M : Matrix ι ι ℝ} (hM : M.PosDef)
    (hAT : Aᵀ * A = M) (hdet : A.det ≠ 0) {f : EuclideanSpace ℝ ι → EReal}
    (hf : TauCeti.InGamma0 f) (y : EuclideanSpace ℝ ι) :
    TauCeti.variableMetricProx M f y =
      (A.toEuclideanCLE hdet).symm
        (TauCeti.proximalMap (f ∘ (A.toEuclideanCLE hdet).symm) 1 (A.toEuclideanCLE hdet y)) := by
  let e := A.toEuclideanCLE hdet
  let g := f ∘ e.symm
  have hg : TauCeti.InGamma0 g := inGamma0_comp_symm hdet hf
  symm
  refine TauCeti.eq_variableMetricProx_of_mem_variableMetricProxSet hM hf.isProper
    hf.convex_epigraph hf.lowerSemicontinuous (TauCeti.mem_variableMetricProxSet_iff.mpr fun z ↦ ?_)
  have hobj (w : EuclideanSpace ℝ ι) :
      TauCeti.variableMetricProxObj M f y w =
        TauCeti.variableMetricProxObj (1 : Matrix ι ι ℝ) g (e y) (e w) := by
    rw [TauCeti.variableMetricProxObj_def, TauCeti.variableMetricProxObj_one]
    dsimp only [g, e]
    rw [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply,
      Matrix.weightedNorm_eq_norm_toEuclideanLin hAT, map_sub,
      Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLE_apply]
  rw [hobj, hobj z, ContinuousLinearEquiv.apply_symm_apply,
    ← TauCeti.variableMetricProx_one_eq_proximalMap hg.isProper hg.convex_epigraph]
  exact TauCeti.mem_variableMetricProxSet_iff.mp
    (TauCeti.variableMetricProx_mem_variableMetricProxSet Matrix.PosDef.one hg.isProper
      hg.convex_epigraph hg.lowerSemicontinuous (e y)) (e z)

/-- For positive-definite `M` and `f` in `Γ₀`, `TauCeti.variableMetricProx M f` is continuous. -/
theorem continuous_variableMetricProx {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {f : EuclideanSpace ℝ ι → EReal} (hf : TauCeti.InGamma0 f) :
    Continuous (TauCeti.variableMetricProx M f) := by
  obtain ⟨A, hAT, hdet⟩ := gramFactor_of_posDef hM
  have hg := inGamma0_comp_symm hdet hf
  rw [funext (variableMetricProx_eq_conj_proximalMap hM hAT hdet hf)]
  exact (A.toEuclideanCLE hdet).symm.continuous.comp <|
    (TauCeti.lipschitzWith_proximalMap hg.isProper hg.convex_epigraph hg.lowerSemicontinuous
      zero_lt_one).continuous.comp (A.toEuclideanCLE hdet).continuous

/-- For positive-definite `M` and `f` in `Γ₀`, `TauCeti.variableMetricProx M f` is measurable. -/
theorem measurable_variableMetricProx {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {f : EuclideanSpace ℝ ι → EReal} (hf : TauCeti.InGamma0 f) :
    Measurable (TauCeti.variableMetricProx M f) :=
  (continuous_variableMetricProx hM hf).measurable

/-- When `S.PosDef` and `InGamma0 f`, `regularizedGaussian μ S f` is a probability measure. -/
theorem isProbabilityMeasure_regularizedGaussian (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) {f : EuclideanSpace ℝ ι → EReal} (hf : TauCeti.InGamma0 f) :
    IsProbabilityMeasure (regularizedGaussian μ S f) :=
  ⟨by rw [regularizedGaussian_def, Measure.map_apply (measurable_variableMetricProx hS.inv hf)
    MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- `Fact`-based `IsProbabilityMeasure` instance for `regularizedGaussian μ S f`. -/
instance instIsProbabilityMeasureRegularizedGaussian (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (f : EuclideanSpace ℝ ι → EReal) [hS : Fact S.PosDef] [hf : Fact (TauCeti.InGamma0 f)] :
    IsProbabilityMeasure (regularizedGaussian μ S f) :=
  isProbabilityMeasure_regularizedGaussian μ hS.out hf.out

/-- If `X` has law `multivariateGaussian μ S` (`S.PosDef`, `InGamma0 f`), then
`ω ↦ TauCeti.variableMetricProx S⁻¹ f (X ω)` has law `regularizedGaussian μ S f`. -/
theorem hasLaw_variableMetricProx {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {X : Ω₀ → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {f : EuclideanSpace ℝ ι → EReal} (hf : TauCeti.InGamma0 f)
    (hX : HasLaw X (multivariateGaussian μ S) P) :
    HasLaw (fun ω ↦ TauCeti.variableMetricProx S⁻¹ f (X ω)) (regularizedGaussian μ S f) P :=
  HasLaw.comp ⟨(measurable_variableMetricProx hS.inv hf).aemeasurable,
    (regularizedGaussian_def μ S f).symm⟩ hX

/-- For `M.PosDef` and `InGamma0 f`, the range of `TauCeti.variableMetricProx M f` is the set of
points where `f` has a nonempty Hilbert subdifferential. -/
theorem range_variableMetricProx_eq_setOf_subdifferential_nonempty {M : Matrix ι ι ℝ}
    (hM : M.PosDef) {f : EuclideanSpace ℝ ι → EReal} (hf : TauCeti.InGamma0 f) :
    range (TauCeti.variableMetricProx M f) =
      {z | (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f z).Nonempty} := by
  ext z; simp only [mem_range, mem_ofPred_eq]; refine ⟨fun ⟨y, hy⟩ ↦ hy ▸ ⟨_,
    TauCeti.toEuclideanLin_sub_variableMetricProx_mem_subdifferential hM hf.isProper
      hf.convex_epigraph hf.lowerSemicontinuous y⟩, fun ⟨u, hu⟩ ↦ ?_⟩
  refine ⟨z + M⁻¹.toEuclideanLin u, (TauCeti.eq_variableMetricProx_iff_mem_subdifferential hM
    hf.isProper hf.convex_epigraph hf.lowerSemicontinuous).mpr ?_ |>.symm⟩
  simpa [add_sub_cancel_left, ← Matrix.mul_toEuclideanLin_apply, mul_inv_of_posDef hM] using hu

/-- Values of `TauCeti.variableMetricProx M f` (`M.PosDef`, `InGamma0 f`) lie in `{z | f z ≠ ⊤}`. -/
theorem range_variableMetricProx_subset_dom {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {f : EuclideanSpace ℝ ι → EReal} (hf : TauCeti.InGamma0 f) :
    range (TauCeti.variableMetricProx M f) ⊆ {z | f z ≠ ⊤} :=
  fun _ ⟨y, hy⟩ ↦ hy ▸ TauCeti.apply_variableMetricProx_ne_top hM hf.isProper
    hf.convex_epigraph hf.lowerSemicontinuous y

omit [DecidableEq ι] in
private lemma closure_range_proximalMap_one {g : EuclideanSpace ℝ ι → EReal}
    (hg : TauCeti.InGamma0 g) :
    closure (range (TauCeti.proximalMap g 1)) = closure {w | g w ≠ ⊤} := by
  refine Subset.antisymm (closure_mono fun _ ⟨y, hy⟩ ↦ hy ▸ TauCeti.apply_proximalMap_ne_top
    hg.isProper hg.convex_epigraph hg.lowerSemicontinuous zero_lt_one y) ?_
  refine closure_minimal (fun w hw ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_) isClosed_closure
  let p₀ := TauCeti.proximalMap g 1 0
  let u₀ := (0 : EuclideanSpace ℝ ι) - p₀
  have hu₀ : u₀ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) g p₀ := by
    simpa [p₀, u₀] using TauCeti.smul_sub_proximalMap_mem_subdifferential hg.isProper
      hg.convex_epigraph hg.lowerSemicontinuous zero_lt_one (0 : EuclideanSpace ℝ ι)
  let B : ℝ := (g w).toReal - (g p₀).toReal - ⟪w - p₀, u₀⟫_ℝ + ‖u₀‖ ^ 2
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * max B 0 / ε ^ 2 + 1)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  let τ : ℝ≥0 := ⟨((k : ℝ) + 1)⁻¹, inv_nonneg.mpr hk1_pos.le⟩
  have hτ : 0 < τ := NNReal.coe_pos.mp (inv_pos.mpr hk1_pos)
  let p := TauCeti.proximalMap g τ w
  have hp_top := TauCeti.apply_proximalMap_ne_top hg.isProper hg.convex_epigraph
    hg.lowerSemicontinuous hτ w
  have hu_sub := TauCeti.smul_sub_proximalMap_mem_subdifferential hg.isProper hg.convex_epigraph
    hg.lowerSemicontinuous hτ w
  have hp_range : p ∈ range (TauCeti.proximalMap g 1) :=
    ⟨p + (τ : ℝ)⁻¹ • (w - p), ((TauCeti.eq_proximalMap_one_iff_sub_mem_subdifferential hg).mpr
      (by simpa only [add_sub_cancel_left] using hu_sub)).symm⟩
  have hmin := TauCeti.moreauEnvelope_le_toReal_add_div hg.isProper hg.convex_epigraph
    hg.lowerSemicontinuous hτ w hw
  rw [TauCeti.moreauEnvelope_eq_toReal_add_div hg.isProper hg.convex_epigraph
    hg.lowerSemicontinuous hτ w, sub_self, norm_zero, zero_pow two_ne_zero, zero_div,
    add_zero] at hmin
  have hpen : ‖w - p‖ ^ 2 / (2 * (τ : ℝ)) = (((k : ℝ) + 1) / 2) * ‖w - p‖ ^ 2 := by
    change ‖w - p‖ ^ 2 / (2 * ((k : ℝ) + 1)⁻¹) = (((k : ℝ) + 1) / 2) * ‖w - p‖ ^ 2; field_simp
  have hsub₀ := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
    (innerₗ (EuclideanSpace ℝ ι)) hu₀ hp_top
  rw [innerₗ_apply_apply, show p - p₀ = (p - w) + (w - p₀) by abel, inner_add_left] at hsub₀
  have hcs : -⟪p - w, u₀⟫_ℝ ≤ ‖w - p‖ * ‖u₀‖ := by
    rw [← neg_sub w p, inner_neg_left, neg_neg]; exact real_inner_le_norm (w - p) u₀
  have hbound : ((k : ℝ) / 2) * ‖w - p‖ ^ 2 ≤ max B 0 :=
    (by nlinarith [sq_nonneg (‖w - p‖ / 2 - ‖u₀‖), sq_nonneg ‖w - p‖] :
      ((k : ℝ) / 2) * ‖w - p‖ ^ 2 ≤ B).trans (le_max_left B 0)
  have hk' := (div_lt_iff₀ (sq_pos_of_pos hε)).mp (by linarith : 2 * max B 0 / ε ^ 2 < k - 1)
  have hlt_sq : ‖w - p‖ ^ 2 < ε ^ 2 := by nlinarith [sq_pos_of_pos hε, le_max_right B 0]
  exact ⟨p, hp_range, by rw [dist_eq_norm]; exact (abs_lt_of_sq_lt_sq' hlt_sq hε.le).2⟩

/-- For positive-definite `M` and `f` in `Γ₀`, the closure of the range of
`TauCeti.variableMetricProx M f` equals the closure of the effective domain `{z | f z ≠ ⊤}`. -/
theorem closure_range_variableMetricProx {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {f : EuclideanSpace ℝ ι → EReal} (hf : TauCeti.InGamma0 f) :
    closure (range (TauCeti.variableMetricProx M f)) = closure {z | f z ≠ ⊤} := by
  obtain ⟨A, hAT, hdet⟩ := gramFactor_of_posDef hM
  let e := A.toEuclideanCLE hdet
  have hrange : range (TauCeti.variableMetricProx M f) =
      e.symm.toHomeomorph '' range (TauCeti.proximalMap (f ∘ e.symm) 1) := Set.ext fun z ↦ by
    simp only [mem_range, mem_image]
    refine ⟨fun ⟨y, hy⟩ ↦ ⟨_, ⟨e y, rfl⟩, ?_⟩, fun ⟨_, ⟨w, rfl⟩, hw⟩ ↦ ⟨e.symm w, ?_⟩⟩
    · rw [← hy, variableMetricProx_eq_conj_proximalMap hM hAT hdet hf y]; rfl
    · rw [← hw, variableMetricProx_eq_conj_proximalMap hM hAT hdet hf (e.symm w)]
      change e.symm (TauCeti.proximalMap (f ∘ e.symm) 1 (e (e.symm w))) = _
      rw [ContinuousLinearEquiv.apply_symm_apply]; rfl
  have hdom : ({z | f z ≠ ⊤} : Set (EuclideanSpace ℝ ι)) =
      e.symm.toHomeomorph '' {w | (f ∘ e.symm) w ≠ ⊤} := Set.ext fun z ↦ by
    simp only [mem_ofPred_eq, mem_image, Function.comp_apply]
    exact ⟨fun hz ↦ ⟨e z, by rwa [ContinuousLinearEquiv.symm_apply_apply],
      ContinuousLinearEquiv.symm_apply_apply e z⟩, by rintro ⟨w, hw, rfl⟩; exact hw⟩
  rw [hrange, hdom, ← Homeomorph.image_closure, ← Homeomorph.image_closure,
    closure_range_proximalMap_one (inGamma0_comp_symm hdet hf)]

end RegularizedGaussianDefs

/-! ### Full-rank linear least-squares reduction and generalized Tikhonov closed form -/

section LeastSquaresAndTikhonov

/-- If `A : Matrix m n ℝ` has trivial Euclidean kernel (`LinearMap.ker A.toEuclideanLin = ⊥`) and
`0 < lam`, then the scaled Gram matrix `lam • (Aᵀ * A)` is positive definite. -/
theorem posDef_smul_transpose_mul_self_of_ker_eq_bot {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n ℝ} (hker : LinearMap.ker A.toEuclideanLin = ⊥)
    {lam : ℝ} (hlam : 0 < lam) :
    (lam • (Aᵀ * A)).PosDef := by
  have hgram_symm : (Aᵀ * A).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.isHermitian_iff_isSymm] at hgram_symm ⊢; exact hgram_symm.smul lam, ?_⟩
  intro x hx
  let v : EuclideanSpace ℝ n := WithLp.toLp 2 x
  have hv : v ≠ 0 := fun h ↦ hx (funext fun i ↦ congrArg (fun u : EuclideanSpace ℝ n ↦ u i) h)
  have hAv : A.toEuclideanLin v ≠ 0 := fun h ↦ hv (LinearMap.ker_eq_bot'.mp hker v h)
  have hdot : star x ⬝ᵥ (Aᵀ * A) *ᵥ x = ‖A.toEuclideanLin v‖ ^ 2 := by
    have hw := Matrix.weightedNorm_eq_norm_toEuclideanLin (M := Aᵀ * A) rfl v
    have hsq := Matrix.weightedNorm_sq_of_posSemidef
      (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self A) v
    have hin : ⟪v, (Aᵀ * A).toEuclideanLin v⟫_ℝ = star x ⬝ᵥ (Aᵀ * A) *ᵥ x := by
      simpa [v, Matrix.toEuclideanCLM_apply] using Matrix.inner_toEuclideanCLM (Aᵀ * A) v v
    rw [hw, hin] at hsq
    exact hsq.symm
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hdot]
  exact mul_pos hlam (sq_pos_of_pos (norm_pos_iff.mpr hAv))

private lemma ereal_add_coe_le_iff {a b : EReal} (c : ℝ) :
    a + (c : EReal) ≤ b + (c : EReal) ↔ a ≤ b := by
  have hcancel (t : EReal) (d : ℝ) : t + (d : EReal) + ((-d : ℝ) : EReal) = t := by
    cases t with
    | bot | top => simp
    | coe r => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
  refine ⟨fun h ↦ ?_, fun h ↦ add_le_add_left h (c : EReal)⟩
  have h' := add_le_add_left h ((-c : ℝ) : EReal)
  rwa [hcancel a c, hcancel b c] at h'

/-- When `A : Matrix m n ℝ` has trivial kernel and `0 < lam`, the global minimizers of the
regularized linear least-squares objective `x ↦ f x + (lam / 2) * ‖A x - bHat‖ ^ 2` coincide with
the variable-metric proximal minimizer set anchored at `(Aᵀ * A)⁻¹ (Aᵀ bHat)`. -/
theorem leastSquares_minimizers_eq_variableMetricProxSet {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m n ℝ} (hker : LinearMap.ker A.toEuclideanLin = ⊥)
    {lam : ℝ} (hlam : 0 < lam) (f : EuclideanSpace ℝ n → EReal) (bHat : EuclideanSpace ℝ m) :
    {x | ∀ z, f x + (((lam / 2 : ℝ) * ‖A.toEuclideanLin x - bHat‖ ^ 2 : ℝ) : EReal) ≤
      f z + (((lam / 2 : ℝ) * ‖A.toEuclideanLin z - bHat‖ ^ 2 : ℝ) : EReal)} =
      TauCeti.variableMetricProxSet (lam • (Aᵀ * A)) f
        ((Aᵀ * A)⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin bHat)) := by
  have hATA_pd : (Aᵀ * A).PosDef := by
    simpa only [one_smul] using posDef_smul_transpose_mul_self_of_ker_eq_bot hker zero_lt_one
  have hsmul_pd := posDef_smul_transpose_mul_self_of_ker_eq_bot hker hlam
  let xStar : EuclideanSpace ℝ n := (Aᵀ * A)⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin bHat)
  have hxStar : (Aᵀ * A).toEuclideanLin xStar = Aᵀ.toEuclideanLin bHat := by
    dsimp only [xStar]
    rw [← Matrix.mul_toEuclideanLin_apply, mul_inv_of_posDef hATA_pd, one_toEuclideanLin_apply]
  let c : ℝ := (lam / 2) * (‖bHat‖ ^ 2 - ⟪xStar, (Aᵀ * A).toEuclideanLin xStar⟫_ℝ)
  have hquad (w : EuclideanSpace ℝ n) : (lam / 2) * ‖A.toEuclideanLin w - bHat‖ ^ 2 =
      (1 / 2) * Matrix.weightedNorm (lam • (Aᵀ * A)) (w - xStar) ^ 2 + c := by
    have hw_sq : Matrix.weightedNorm (lam • (Aᵀ * A)) (w - xStar) ^ 2 =
        lam * ⟪w - xStar, (Aᵀ * A).toEuclideanLin (w - xStar)⟫_ℝ := by
      rw [Matrix.weightedNorm_sq_of_posSemidef hsmul_pd.posSemidef,
        map_smul Matrix.toEuclideanLin lam (Aᵀ * A), LinearMap.smul_apply, real_inner_smul_right]
    have hAw : ‖A.toEuclideanLin w‖ ^ 2 = ⟪w, (Aᵀ * A).toEuclideanLin w⟫_ℝ := by
      rw [← Matrix.weightedNorm_eq_norm_toEuclideanLin (M := Aᵀ * A) rfl w,
        Matrix.weightedNorm_sq_of_posSemidef hATA_pd.posSemidef]
    have hAb : ⟪A.toEuclideanLin w, bHat⟫_ℝ = ⟪w, (Aᵀ * A).toEuclideanLin xStar⟫_ℝ := by
      rw [hxStar, ← Matrix.conjTranspose_eq_transpose_of_trivial A,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    have hsymm : ⟪xStar, (Aᵀ * A).toEuclideanLin w⟫_ℝ = ⟪w, (Aᵀ * A).toEuclideanLin xStar⟫_ℝ := by
      have htr : (Aᵀ * A)ᴴ = Aᵀ * A := hATA_pd.isHermitian
      calc ⟪xStar, (Aᵀ * A).toEuclideanLin w⟫_ℝ = ⟪(Aᵀ * A)ᴴ.toEuclideanLin xStar, w⟫_ℝ := by
            rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
        _ = ⟪w, (Aᵀ * A).toEuclideanLin xStar⟫_ℝ := by rw [htr, real_inner_comm]
    rw [norm_sub_sq_real, hw_sq, map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      hAw, hAb, hsymm]; dsimp only [c]; ring
  ext x; rw [TauCeti.mem_variableMetricProxSet_iff, mem_ofPred_eq]; refine forall_congr' fun z ↦ ?_
  rw [TauCeti.variableMetricProxObj_def, TauCeti.variableMetricProxObj_def, hquad x, hquad z,
    EReal.coe_add, EReal.coe_add, ← add_assoc, ← add_assoc]
  exact ereal_add_coe_le_iff c

section Tikhonov

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
/-- If `S` is positive definite, then `S⁻¹ + Dᵀ * D` is positive definite for any `D`. -/
theorem posDef_inv_add_transpose_mul_self {S : Matrix ι ι ℝ} (hS : S.PosDef) (D : Matrix κ ι ℝ) :
    (S⁻¹ + Dᵀ * D).PosDef :=
  hS.inv.add_posSemidef (by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self D)

omit [DecidableEq κ] in
/-- The generalized Tikhonov penalty `z ↦ ((1 / 2) * ‖D z - d‖ ^ 2 : EReal)` belongs to `Γ₀`. -/
theorem inGamma0_half_norm_sub_sq (D : Matrix κ ι ℝ) (d : EuclideanSpace ℝ κ) :
    TauCeti.InGamma0 (fun z : EuclideanSpace ℝ ι ↦
      (((1 / 2 : ℝ) * ‖D.toEuclideanLin z - d‖ ^ 2 : ℝ) : EReal)) := by
  let L : EuclideanSpace ℝ ι × ℝ →ᵃ[ℝ] EuclideanSpace ℝ κ × ℝ :=
    (D.toEuclideanLin.toAffineMap - AffineMap.const ℝ _ d).prodMap (AffineMap.id ℝ ℝ)
  have hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ |
      (((1 / 2 : ℝ) * ‖D.toEuclideanLin p.1 - d‖ ^ 2 : ℝ) : EReal) ≤ p.2} := by
    convert TauCeti.convex_epigraph_half_norm_sq (H := EuclideanSpace ℝ κ).affine_preimage L using 1
    ext ⟨z, r⟩; simp [L, div_eq_inv_mul]
  have hcont : Continuous (fun z ↦ (1 / 2 : ℝ) * ‖D.toEuclideanLin z - d‖ ^ 2) :=
    continuous_const.mul ((D.toEuclideanLin.toContinuousLinearMap.continuous.sub
      continuous_const).norm.pow 2)
  exact TauCeti.inGamma0_iff.mpr
    ⟨TauCeti.isProper_coe _, hconv, (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous⟩

/-- Closed-form variable-metric proximal operator for generalized Tikhonov regularization
`f(z) = (1 / 2) * ‖D z - d‖ ^ 2`: `variableMetricProx S⁻¹ f x = (S⁻¹ + Dᵀ * D)⁻¹ (S⁻¹ x + Dᵀ d)`. -/
theorem variableMetricProx_tikhonov {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (D : Matrix κ ι ℝ) (d : EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) :
    TauCeti.variableMetricProx S⁻¹
      (fun z ↦ (((1 / 2 : ℝ) * ‖D.toEuclideanLin z - d‖ ^ 2 : ℝ) : EReal)) x =
      (S⁻¹ + Dᵀ * D)⁻¹.toEuclideanLin (S⁻¹.toEuclideanLin x + Dᵀ.toEuclideanLin d) := by
  let f : EuclideanSpace ℝ ι → EReal :=
    fun z ↦ (((1 / 2 : ℝ) * ‖D.toEuclideanLin z - d‖ ^ 2 : ℝ) : EReal)
  have hf := inGamma0_half_norm_sub_sq D d
  have hM_pd := posDef_inv_add_transpose_mul_self hS D
  let zStar := (S⁻¹ + Dᵀ * D)⁻¹.toEuclideanLin (S⁻¹.toEuclideanLin x + Dᵀ.toEuclideanLin d)
  symm; rw [TauCeti.eq_variableMetricProx_iff_mem_subdifferential hS.inv hf.isProper
    hf.convex_epigraph hf.lowerSemicontinuous]
  have hzStar : (S⁻¹ + Dᵀ * D).toEuclideanLin zStar =
      S⁻¹.toEuclideanLin x + Dᵀ.toEuclideanLin d := by
    dsimp only [zStar]
    rw [← Matrix.mul_toEuclideanLin_apply, mul_inv_of_posDef hM_pd, one_toEuclideanLin_apply]
  have hgrad_eq : S⁻¹.toEuclideanLin (x - zStar) =
      Dᵀ.toEuclideanLin (D.toEuclideanLin zStar - d) := by
    rw [map_add Matrix.toEuclideanLin, LinearMap.add_apply,
      Matrix.mul_toEuclideanLin_apply] at hzStar
    rw [map_sub, map_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm _ (S⁻¹.toEuclideanLin zStar), ← hzStar,
      add_comm])
  rw [hgrad_eq]
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le
    (innerₗ (EuclideanSpace ℝ ι)) hf.isProper.ne_bot (EReal.coe_ne_top _)).mpr fun z _ ↦ ?_
  simp only [EReal.toReal_coe, innerₗ_apply_apply]
  have hadj : ⟪z - zStar, Dᵀ.toEuclideanLin (D.toEuclideanLin zStar - d)⟫_ℝ =
      ⟪D.toEuclideanLin z - D.toEuclideanLin zStar, D.toEuclideanLin zStar - d⟫_ℝ := by
    rw [← map_sub, ← Matrix.conjTranspose_eq_transpose_of_trivial D,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  rw [hadj, show D.toEuclideanLin z - d =
    (D.toEuclideanLin z - D.toEuclideanLin zStar) + (D.toEuclideanLin zStar - d) by abel,
    norm_add_sq_real]
  linarith [sq_nonneg ‖D.toEuclideanLin z - D.toEuclideanLin zStar‖]

/-- Regularizing `multivariateGaussian μ S` (`S.PosDef`) with `z ↦ (1 / 2) * ‖D z - d‖ ^ 2` yields a
`multivariateGaussian` with mean `(S⁻¹ + Dᵀ * D)⁻¹ (S⁻¹ μ + Dᵀ d)` and covariance
`(S⁻¹ + Dᵀ * D)⁻¹ * S⁻¹ * (S⁻¹ + Dᵀ * D)⁻¹`. -/
theorem regularizedGaussian_tikhonov (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (D : Matrix κ ι ℝ) (d : EuclideanSpace ℝ κ) :
    regularizedGaussian μ S
      (fun z ↦ (((1 / 2 : ℝ) * ‖D.toEuclideanLin z - d‖ ^ 2 : ℝ) : EReal)) =
      multivariateGaussian
        ((S⁻¹ + Dᵀ * D)⁻¹.toEuclideanLin (S⁻¹.toEuclideanLin μ + Dᵀ.toEuclideanLin d))
        ((S⁻¹ + Dᵀ * D)⁻¹ * S⁻¹ * (S⁻¹ + Dᵀ * D)⁻¹) := by
  let M : Matrix ι ι ℝ := (S⁻¹ + Dᵀ * D)⁻¹
  have hM_pd : M.PosDef := (posDef_inv_add_transpose_mul_self hS D).inv
  have hmap_eq : (TauCeti.variableMetricProx S⁻¹
      (fun z ↦ (((1 / 2 : ℝ) * ‖D.toEuclideanLin z - d‖ ^ 2 : ℝ) : EReal))) =
      fun x ↦ (M * S⁻¹).toEuclideanLin x + M.toEuclideanLin (Dᵀ.toEuclideanLin d) := by
    ext x; rw [variableMetricProx_tikhonov hS D d x, map_add, Matrix.mul_toEuclideanLin_apply]
  rw [regularizedGaussian_def, hmap_eq, TauCeti.Probability.map_affine_multivariateGaussian μ
    hS.posSemidef (M * S⁻¹) (M.toEuclideanLin (Dᵀ.toEuclideanLin d))]
  congr 1
  · rw [map_add, Matrix.mul_toEuclideanLin_apply]
  · have hSinv_tr : (S⁻¹)ᵀ = S⁻¹ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hS.inv.isHermitian.eq]
    have hM_tr : Mᵀ = M := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hM_pd.isHermitian.eq]
    calc (M * S⁻¹) * S * (M * S⁻¹)ᵀ = M * (S⁻¹ * S) * (S⁻¹ * M) := by
          rw [Matrix.transpose_mul, hSinv_tr, hM_tr, Matrix.mul_assoc M S⁻¹ S]
      _ = M * S⁻¹ * M := by rw [inv_mul_of_posDef hS, Matrix.mul_one, Matrix.mul_assoc]
end Tikhonov
end LeastSquaresAndTikhonov

/-! ### Topological support and smooth locally Lipschitz density -/

section SupportAndSmoothDensity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma support_multivariateGaussian_of_posDef (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : (multivariateGaussian μ S).support = univ := by
  rw [TauCeti.Probability.support_multivariateGaussian hS.posSemidef μ]; ext y
  simp only [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_range,
    mem_univ, iff_true]
  exact ⟨S⁻¹.toEuclideanLin (y - μ),
    by simp [← Matrix.mul_toEuclideanLin_apply, mul_inv_of_posDef hS]⟩

/-- For a positive-definite covariance matrix `S` and `f` in `Γ₀`, the topological support of
`regularizedGaussian μ S f` equals `closure {z | f z ≠ ⊤}`. -/
theorem support_regularizedGaussian (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {f : EuclideanSpace ℝ ι → EReal} (hf : TauCeti.InGamma0 f) :
    (regularizedGaussian μ S f).support = closure {z : EuclideanSpace ℝ ι | f z ≠ ⊤} := by
  rw [regularizedGaussian_def, support_map_eq_closure_image (multivariateGaussian μ S)
    (continuous_variableMetricProx hS.inv hf), support_multivariateGaussian_of_posDef μ hS,
    image_univ, closure_range_variableMetricProx hS.inv hf]

omit [DecidableEq ι] in
/-- At an interior point `z` of `{w | f w ≠ ⊤}` where `w ↦ (f w).toReal` has gradient `gz` and `f`
belongs to `Γ₀`, the Hilbert subdifferential of `f` at `z` is the singleton `{gz}`. -/
theorem subdifferential_eq_singleton_of_hasGradientAt {f : EuclideanSpace ℝ ι → EReal}
    (hf : TauCeti.InGamma0 f) {z gz : EuclideanSpace ℝ ι}
    (hdom : ∀ᶠ w in 𝓝 z, f w ≠ ⊤) (hgrad : HasGradientAt (fun w ↦ (f w).toReal) gz z) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f z = {gz} := by
  ext u; rw [mem_singleton_iff]
  refine ⟨fun hu ↦ (TauCeti.hasGradientAt_toReal_of_mem_subdifferential hu hdom
    hgrad.differentiableAt).unique hgrad, fun h ↦ ?_⟩
  rw [h, ← hgrad.gradient]
  exact TauCeti.gradient_toReal_mem_subdifferential hf.convex_epigraph hf.isProper.ne_bot
    hdom.self_of_nhds hgrad.differentiableAt

/-- If `S` is positive definite, `f` belongs to `Γ₀` with open effective domain
`Ω := {z | f z ≠ ⊤}`, and `w ↦ (f w).toReal` has a locally Lipschitz gradient `g` on `Ω`, then
`regularizedGaussian μ S f` is absolutely continuous with respect to `volume.restrict Ω` and
`volume`. -/
theorem absolutelyContinuous_regularizedGaussian_of_locallyLipschitzOn_grad
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {f : EuclideanSpace ℝ ι → EReal} (hf : TauCeti.InGamma0 f)
    (hopen : IsOpen {z : EuclideanSpace ℝ ι | f z ≠ ⊤})
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hgrad : ∀ z ∈ {z : EuclideanSpace ℝ ι | f z ≠ ⊤},
      HasGradientAt (fun w ↦ (f w).toReal) (g z) z)
    (hlip : LocallyLipschitzOn {z : EuclideanSpace ℝ ι | f z ≠ ⊤} g) :
    regularizedGaussian μ S f ≪ volume.restrict {z : EuclideanSpace ℝ ι | f z ≠ ⊤} ∧
      regularizedGaussian μ S f ≪ volume := by
  let Ω : Set (EuclideanSpace ℝ ι) := {z | f z ≠ ⊤}
  let ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun z ↦ z + S.toEuclideanLin (g z)
  have hψ_lip : LocallyLipschitzOn Ω ψ := fun z hz ↦ by
    obtain ⟨K, t, ht, hKt⟩ := hlip hz
    let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) S
    refine ⟨1 + ‖L‖₊ * K, t, ht, LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
    have hg_dist := hKt.dist_le_mul y₁ hy₁ y₂ hy₂
    have hL_dist : dist (S.toEuclideanLin (g y₁)) (S.toEuclideanLin (g y₂)) ≤
        ‖L‖ * dist (g y₁) (g y₂) := by
      simpa only [L, Matrix.toEuclideanCLM_apply, dist_eq_norm, ← map_sub] using
        L.le_opNorm (g y₁ - g y₂)
    calc dist (ψ y₁) (ψ y₂)
        = ‖(y₁ - y₂) + (S.toEuclideanLin (g y₁) - S.toEuclideanLin (g y₂))‖ := by
          rw [dist_eq_norm]; congr 1; simp [ψ]; abel
      _ ≤ dist y₁ y₂ + dist (S.toEuclideanLin (g y₁)) (S.toEuclideanLin (g y₂)) := by
          simpa only [dist_eq_norm] using norm_add_le _ _
      _ ≤ dist y₁ y₂ + ‖L‖ * ((K : ℝ) * dist y₁ y₂) :=
          add_le_add le_rfl (hL_dist.trans (mul_le_mul_of_nonneg_left hg_dist (norm_nonneg L)))
      _ = ((1 + ‖L‖₊ * K : ℝ≥0) : ℝ) * dist y₁ y₂ := by push_cast; ring
  have hpre : ∀ U ⊆ Ω, (TauCeti.variableMetricProx S⁻¹ f) ⁻¹' U ⊆ ψ '' U := fun U hUΩ x hx ↦ by
    let z := TauCeti.variableMetricProx S⁻¹ f x
    have hsub := TauCeti.toEuclideanLin_sub_variableMetricProx_mem_subdifferential hS.inv
      hf.isProper hf.convex_epigraph hf.lowerSemicontinuous x
    rw [subdifferential_eq_singleton_of_hasGradientAt hf (hopen.mem_nhds (hUΩ hx))
      (hgrad z (hUΩ hx)), mem_singleton_iff] at hsub
    have hxz : x - z = S.toEuclideanLin (g z) := by
      calc x - z = (S * S⁻¹).toEuclideanLin (x - z) := by simp [mul_inv_of_posDef hS]
        _ = S.toEuclideanLin (g z) := by rw [Matrix.mul_toEuclideanLin_apply, hsub]
    exact ⟨z, hx, by simp [ψ, ← hxz]⟩
  have hgauss_ac : multivariateGaussian μ S ≪ volume :=
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ ▸
      withDensity_absolutelyContinuous volume _
  rw [regularizedGaussian_def]
  exact absolutelyContinuous_map_of_range_subset_locallyLipschitzOn hopen
    (measurable_variableMetricProx hS.inv hf) hψ_lip hpre
    (range_variableMetricProx_subset_dom hS.inv hf) hgauss_ac

end SupportAndSmoothDensity

/-! ### Positive probability on low-dimensional surfaces and empty-interior counterexample -/

section LowDimensionalAtoms

/-- Let `k ≤ n`, `S` be positive definite on `Fin n`, and `f` belong to `Γ₀`. Suppose `U ⊆ ℝ^k` and
`V ⊆ ℝ^{n - k}` are compact with nonempty interiors, `s` is continuous and injective on `U`, and
`d` is continuous on `U ×ˢ V`, fiberwise injective in its second argument on `V`, and satisfies
`d (u, v) ∈ ∂f(s u)` on `U ×ˢ V`. Then `0 < regularizedGaussian μ S f (s '' U)`. -/
theorem regularizedGaussian_pos_of_subdiff_param {k n : ℕ} (hk : k ≤ n)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : TauCeti.InGamma0 f)
    {U : Set (EuclideanSpace ℝ (Fin k))} (hU_comp : IsCompact U) (hU_int : (interior U).Nonempty)
    {s : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hs_cont : ContinuousOn s U)
    (hs_inj : InjOn s U) {V : Set (EuclideanSpace ℝ (Fin (n - k)))} (hV_comp : IsCompact V)
    (hV_int : (interior V).Nonempty)
    {d : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) → EuclideanSpace ℝ (Fin n)}
    (hd_cont : ContinuousOn d (U ×ˢ V)) (hd_inj : ∀ u ∈ U, InjOn (fun v ↦ d (u, v)) V)
    (hd_sub : ∀ u ∈ U, ∀ v ∈ V,
      d (u, v) ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f (s u)) :
    0 < regularizedGaussian μ S f (s '' U) := by
  let φ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ s p.1
  let ψ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ S.toEuclideanLin (d p)
  have hcont : ContinuousOn (fun p ↦ φ p + ψ p) (U ×ˢ V) :=
    (hs_cont.comp continuousOn_fst fun _ (hp : _ ∈ U ×ˢ V) ↦ hp.1).add
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) S).continuous.comp_continuousOn hd_cont)
  have hSS := inv_mul_of_posDef hS
  have hprox_eq : ∀ u ∈ U, ∀ v ∈ V,
      TauCeti.variableMetricProx S⁻¹ f (φ (u, v) + ψ (u, v)) = s u := fun u hu v hv ↦ by
    symm; rw [TauCeti.eq_variableMetricProx_iff_mem_subdifferential hS.inv hf.isProper
      hf.convex_epigraph hf.lowerSemicontinuous]; dsimp only [φ, ψ]
    rw [add_sub_cancel_left, ← Matrix.mul_toEuclideanLin_apply, hSS, one_toEuclideanLin_apply]
    exact hd_sub u hu v hv
  have hinj : InjOn (fun p ↦ φ p + ψ p) (U ×ˢ V) := by
    rintro ⟨u₁, v₁⟩ ⟨hu₁, hv₁⟩ ⟨u₂, v₂⟩ ⟨hu₂, hv₂⟩ heq; dsimp only at heq
    have hu_eq : u₁ = u₂ := hs_inj hu₁ hu₂
      (by rw [← hprox_eq u₁ hu₁ v₁ hv₁, ← hprox_eq u₂ hu₂ v₂ hv₂, heq])
    subst hu_eq
    have hmul := congrArg S⁻¹.toEuclideanLin (add_left_cancel heq)
    rw [← Matrix.mul_toEuclideanLin_apply, ← Matrix.mul_toEuclideanLin_apply, hSS,
      one_toEuclideanLin_apply, one_toEuclideanLin_apply] at hmul
    exact Prod.ext rfl (hd_inj u₁ hu₁ hv₁ hv₂ hmul)
  let e := sweepingHomeomorph hU_comp hV_comp hcont hinj
  obtain ⟨hG_open, ⟨y₀, hy₀⟩, hG_img⟩ :=
    isOpen_and_nonempty_image_interior_prod hk hU_int hV_int hcont hinj
  let G := (fun p ↦ φ p + ψ p) '' (interior U ×ˢ interior V)
  have hG_sub : G ⊆ (TauCeti.variableMetricProx S⁻¹ f) ⁻¹' (s '' U) := fun y hy ↦ by
    let p := e.symm ⟨y, hG_img hy⟩
    have hp_eq : φ p.1 + ψ p.1 = y :=
      add_sweepingHomeomorph_symm_apply hU_comp hV_comp hcont hinj ⟨y, hG_img hy⟩
    exact ⟨p.1.1, p.2.1, hp_eq ▸ (hprox_eq p.1.1 p.2.1 p.1.2 p.2.2).symm⟩
  have hG_pos : 0 < multivariateGaussian μ S G :=
    (Measure.mem_support_iff_forall _).mp
      (by simp [support_multivariateGaussian_of_posDef μ hS]) G (hG_open.mem_nhds hy₀)
  rw [regularizedGaussian_def, Measure.map_apply (measurable_variableMetricProx hS.inv hf)
    (hU_comp.image_of_continuousOn hs_cont).isClosed.measurableSet]
  exact hG_pos.trans_le (measure_mono hG_sub)

/-- Random-variable event probability form of `regularizedGaussian_pos_of_subdiff_param`: if `X`
has law `multivariateGaussian μ S` under `P`, then the event
`{ω | variableMetricProx S⁻¹ f (X ω) ∈ s '' U}` has strictly positive `P`-probability. -/
theorem prob_variableMetricProx_mem_image_pos {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {k n : ℕ} {X : Ω₀ → EuclideanSpace ℝ (Fin n)} (hk : k ≤ n)
    {μ : EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (hX : HasLaw X (multivariateGaussian μ S) P) {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : TauCeti.InGamma0 f) {U : Set (EuclideanSpace ℝ (Fin k))} (hU_comp : IsCompact U)
    (hU_int : (interior U).Nonempty) {s : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    (hs_cont : ContinuousOn s U) (hs_inj : InjOn s U) {V : Set (EuclideanSpace ℝ (Fin (n - k)))}
    (hV_comp : IsCompact V) (hV_int : (interior V).Nonempty)
    {d : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) → EuclideanSpace ℝ (Fin n)}
    (hd_cont : ContinuousOn d (U ×ˢ V)) (hd_inj : ∀ u ∈ U, InjOn (fun v ↦ d (u, v)) V)
    (hd_sub : ∀ u ∈ U, ∀ v ∈ V,
      d (u, v) ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f (s u)) :
    0 < P {ω | TauCeti.variableMetricProx S⁻¹ f (X ω) ∈ s '' U} := by
  have hlaw := hasLaw_variableMetricProx hS hf hX
  have hpos := regularizedGaussian_pos_of_subdiff_param hk μ hS hf hU_comp hU_int hs_cont hs_inj
    hV_comp hV_int hd_cont hd_inj hd_sub
  rwa [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable
    (hU_comp.image_of_continuousOn hs_cont).isClosed.measurableSet] at hpos

/-- Bundled-homeomorphism form of `regularizedGaussian_pos_of_subdiff_param`, taking `e : ↥U ≃ₜ ↥F`
directly onto a target set `F ⊆ EuclideanSpace ℝ (Fin n)`. -/
theorem regularizedGaussian_pos_of_homeomorph_subdiff_param {k n : ℕ} (hk : k ≤ n)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : TauCeti.InGamma0 f)
    {U : Set (EuclideanSpace ℝ (Fin k))} (hU_comp : IsCompact U) (hU_int : (interior U).Nonempty)
    {F : Set (EuclideanSpace ℝ (Fin n))} (e : ↥U ≃ₜ ↥F) {V : Set (EuclideanSpace ℝ (Fin (n - k)))}
    (hV_comp : IsCompact V) (hV_int : (interior V).Nonempty)
    {d : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) → EuclideanSpace ℝ (Fin n)}
    (hd_cont : ContinuousOn d (U ×ˢ V)) (hd_inj : ∀ u ∈ U, InjOn (fun v ↦ d (u, v)) V)
    (hd_sub : ∀ x : ↥U, ∀ v ∈ V,
      d (x.1, v) ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f (e x).1) :
    0 < regularizedGaussian μ S f F := by
  classical
  let s : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) :=
    fun u ↦ if hu : u ∈ U then (e ⟨u, hu⟩).1 else 0
  have hs_dom : U.domRestrict s = Subtype.val ∘ e := by ext x; simp [s, x.2]
  have hs_cont : ContinuousOn s U :=
    continuousOn_iff_continuous_domRestrict.mpr (hs_dom ▸ continuous_subtype_val.comp e.continuous)
  have hs_inj : InjOn s U := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    simp only [s, hu₁, hu₂, ↓reduceDIte] at heq
    exact congrArg Subtype.val (e.injective (Subtype.ext heq))
  have hs_img : s '' U = F := Set.ext fun y ↦
    ⟨by rintro ⟨u, hu, rfl⟩; simp [s, hu],
      fun hy ↦ ⟨(e.symm ⟨y, hy⟩).1, (e.symm ⟨y, hy⟩).2, by simp [s]⟩⟩
  rw [← hs_img]
  refine regularizedGaussian_pos_of_subdiff_param hk μ hS hf hU_comp hU_int hs_cont hs_inj
    hV_comp hV_int hd_cont hd_inj fun u hu v hv ↦ ?_
  simp only [s, hu, ↓reduceDIte]; exact hd_sub ⟨u, hu⟩ v hv

/-- Counterexample on `n = 3, k = 2` (`μ = 0, S = 1, f(x) = |x 2|`): for the compact non-singleton
segment `U = [0, 1] × {0} ⊆ ℝ²` (which has empty interior in `ℝ²`), `s(u) = (u 0, u 1, 0)`,
`V = [-1, 1] ⊆ ℝ¹`, and `d(u, v) = (0, 0, v 0)`, all compactness, homeomorphism, continuity,
fiberwise injectivity, and subdifferential inclusion hypotheses hold, yet
`regularizedGaussian 0 1 f (s '' U) = 0`. -/
theorem regularizedGaussian_low_dim_empty_interior_eq_zero :
    let f : EuclideanSpace ℝ (Fin 3) → EReal := fun x ↦ ((|x 2| : ℝ) : EReal)
    let U : Set (EuclideanSpace ℝ (Fin 2)) := {u | u 0 ∈ Icc (0 : ℝ) 1 ∧ u 1 = 0}
    let s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
      fun u ↦ WithLp.toLp 2 ![u 0, u 1, 0]
    let V : Set (EuclideanSpace ℝ (Fin 1)) := {v | v 0 ∈ Icc (-1 : ℝ) 1}
    let d : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 3) :=
      fun p ↦ WithLp.toLp 2 ![0, 0, p.2 0]
    TauCeti.InGamma0 f ∧ IsCompact U ∧ U.Nontrivial ∧ Nonempty (↥U ≃ₜ ↥(s '' U)) ∧
      IsCompact V ∧ ContinuousOn d (U ×ˢ V) ∧ (∀ u ∈ U, InjOn (fun v ↦ d (u, v)) V) ∧
      (∀ u ∈ U, (fun v ↦ d (u, v)) '' V ⊆
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 3))) f (s u)) ∧
      regularizedGaussian 0 (1 : Matrix (Fin 3) (Fin 3) ℝ) f (s '' U) = 0 := by
  intro f U s V d
  have hf : TauCeti.InGamma0 f := TauCeti.inGamma0_coe_of_convexOn_finiteDimensional
    ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
      calc |a * x 2 + b * y 2| ≤ |a * x 2| + |b * y 2| := abs_add_le _ _
        _ = a * |x 2| + b * |y 2| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]⟩
  let γU : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t, 0]
  have hγU_cont : Continuous γU :=
    PiLp.continuous_toLp _ _ |>.comp (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)
  have hU_eq : U = γU '' Icc 0 1 := Set.ext fun u ↦
    ⟨fun ⟨hu0, hu1⟩ ↦ ⟨u 0, hu0, by ext i; fin_cases i <;> simp [γU, hu1]⟩,
      by rintro ⟨t, ht, rfl⟩; exact ⟨ht, rfl⟩⟩
  have hU_comp : IsCompact U := hU_eq ▸ isCompact_Icc.image hγU_cont
  have hU_nontriv : U.Nontrivial := ⟨γU 0, ⟨by norm_num [γU], rfl⟩, γU 1, ⟨by norm_num [γU], rfl⟩,
    fun h ↦ by have h0 := congrArg (fun x ↦ x 0) h; norm_num [γU] at h0⟩
  have hs_cont : Continuous s :=
    PiLp.continuous_toLp _ _ |>.comp (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)
  have hs_inj : Injective s := fun u₁ u₂ heq ↦ by
    ext i; fin_cases i
    · exact congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) heq
    · exact congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) heq
  have hs_homeo : Nonempty (↥U ≃ₜ ↥(s '' U)) := by
    have : CompactSpace ↥U := isCompact_iff_compactSpace.mp hU_comp
    exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn s U hs_inj.injOn)
      (continuousOn_iff_continuous_domRestrict.mp hs_cont.continuousOn |>
        continuous_induced_rng.mpr)⟩
  let γV : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 ![t]
  have hγV_cont : Continuous γV :=
    PiLp.continuous_toLp _ _ |>.comp (continuous_pi fun i ↦ by fin_cases i; fun_prop)
  have hV_eq : V = γV '' Icc (-1) 1 := Set.ext fun v ↦
    ⟨fun hv ↦ ⟨v 0, hv, by ext i; fin_cases i; rfl⟩, by rintro ⟨t, ht, rfl⟩; exact ht⟩
  have hV_comp : IsCompact V := hV_eq ▸ isCompact_Icc.image hγV_cont
  have hd_cont : Continuous d :=
    PiLp.continuous_toLp _ _ |>.comp (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)
  have hd_inj : ∀ u ∈ U, InjOn (fun v ↦ d (u, v)) V := fun _ _ v₁ _ v₂ _ heq ↦ by
    ext i; fin_cases i; exact congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) heq
  have hd_sub : ∀ u ∈ U, (fun v ↦ d (u, v)) '' V ⊆
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 3))) f (s u) := by
    rintro u _ _ ⟨v, hv, rfl⟩
    refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le
      (innerₗ (EuclideanSpace ℝ (Fin 3))) hf.isProper.ne_bot (EReal.coe_ne_top _)).mpr fun z _ ↦ ?_
    have hs2 : (s u) 2 = 0 := rfl
    have hd0 : d (u, v) 0 = 0 := rfl
    have hd1 : d (u, v) 1 = 0 := rfl
    have hd2 : d (u, v) 2 = v 0 := rfl
    have hinner : ⟪z - s u, d (u, v)⟫_ℝ = z 2 * v 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, hd0, hd1, hd2, hs2, RCLike.inner_apply, conj_trivial]; ring
    rw [innerₗ_apply_apply, hinner]; dsimp only [f]
    rw [hs2, abs_zero, EReal.coe_zero, EReal.toReal_zero, EReal.toReal_coe, zero_add]
    calc z 2 * v 0 ≤ |z 2 * v 0| := le_abs_self _
      _ = |z 2| * |v 0| := abs_mul (z 2) (v 0)
      _ ≤ |z 2| * 1 := mul_le_mul_of_nonneg_left (abs_le.mpr hv) (abs_nonneg _)
      _ = |z 2| := mul_one _
  have hprob_zero : regularizedGaussian 0 (1 : Matrix (Fin 3) (Fin 3) ℝ) f (s '' U) = 0 := by
    let H : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
      LinearMap.ker (EuclideanSpace.proj (1 : Fin 3)).toLinearMap
    have hH_ne : H ≠ ⊤ := fun htop ↦ by
      have hmem : WithLp.toLp 2 ![(0 : ℝ), 1, 0] ∈ H := htop ▸ Submodule.mem_top
      simp [H, EuclideanSpace.proj] at hmem
    have hpre_sub : (TauCeti.variableMetricProx (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ f) ⁻¹' (s '' U) ⊆
        (H : Set (EuclideanSpace ℝ (Fin 3))) := by
      intro x hx; rw [inv_one] at hx
      let z := TauCeti.variableMetricProx (1 : Matrix (Fin 3) (Fin 3) ℝ) f x
      obtain ⟨u, hu, hzu⟩ : z ∈ s '' U := hx; have hz1 : z 1 = 0 := hzu ▸ hu.2
      have hsub := TauCeti.toEuclideanLin_sub_variableMetricProx_mem_subdifferential
        Matrix.PosDef.one hf.isProper hf.convex_epigraph hf.lowerSemicontinuous x
      rw [one_toEuclideanLin_apply] at hsub
      let e₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
      have hle_pos := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
        (innerₗ (EuclideanSpace ℝ (Fin 3))) hsub (EReal.coe_ne_top (|(z + e₁) 2|))
      have hle_neg := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
        (innerₗ (EuclideanSpace ℝ (Fin 3))) hsub (EReal.coe_ne_top (|(z - e₁) 2|))
      have he₁_pos : ⟪(z + e₁) - z, x - z⟫_ℝ = x 1 - z 1 := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, e₁, dotProduct]
      have he₁_neg : ⟪(z - e₁) - z, x - z⟫_ℝ = -(x 1 - z 1) := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, e₁, dotProduct]
      rw [innerₗ_apply_apply, he₁_pos,
        show (f (z + e₁)).toReal = (f z).toReal by simp [f, e₁]] at hle_pos
      rw [innerₗ_apply_apply, he₁_neg,
        show (f (z - e₁)).toReal = (f z).toReal by simp [f, e₁]] at hle_neg
      simpa [H, EuclideanSpace.proj] using (by linarith : x 1 = 0)
    have hgauss_ac : multivariateGaussian 0 (1 : Matrix (Fin 3) (Fin 3) ℝ) ≪ volume := by
      rw [TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one 0]
      exact withDensity_absolutelyContinuous volume _
    rw [regularizedGaussian_def, Measure.map_apply
      (measurable_variableMetricProx Matrix.PosDef.one.inv hf)
      (hU_comp.image hs_cont).isClosed.measurableSet]
    exact measure_mono_null hpre_sub (hgauss_ac (Measure.addHaar_submodule volume H hH_ne))
  exact ⟨hf, hU_comp, hU_nontriv, hs_homeo, hV_comp, hd_cont.continuousOn, hd_inj, hd_sub,
    hprob_zero⟩

end LowDimensionalAtoms
end Papers.arxiv_2302_07012
