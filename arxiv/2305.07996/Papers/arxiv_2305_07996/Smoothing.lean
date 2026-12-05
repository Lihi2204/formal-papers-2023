module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuesheng Xu,
   "Successive Affine Learning for Deep Neural Networks",
   arXiv:2305.07996 (v1), https://arxiv.org/abs/2305.07996. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2305_07996.AveragePooling

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Gaussian Smoothing, Regularized Subspace Learning, and Optimal Activation Combinations

Formalizes Sections 6, 7, and 8 (`\eqref{D-Smoothing}`) of Yuesheng Xu, *"Successive Affine
Learning for Deep Neural Networks"* (`arXiv:2305.07996v1`):
1. **Gaussian smoothing & discrete quadrature**: `gaussianKernel`, `scaledGaussianKernel`,
   `gaussianSmooth1D`, `contDiff_gaussianKernel`, `contDiff_scaledGaussianKernel`,
   `contDiff_tensorGaussianKernel`, `differentiable_gaussianSmooth1D`, approximate-identity limits
   (`gaussianSmooth1D_tendsto_of_lebesguePoint`, `gaussianSmooth1D_tendsto_of_continuousAt`,
   `gaussianSmooth1D_ae_tendsto`), `discreteLocalSmooth` (`discreteLocalSmooth_tendsto_integral`).
2. **Smoothed SAL & Tikhonov regularization**: `tensorGaussianKernel`, `multivarGaussianSmooth`,
   `salSmoothedGradeFn`, `salSmoothedOptError`, `sal_smoothed_expansion`, `IsSmoothedSALSequence`,
   `exists_smoothedSALSequence`, `smoothedFeatureHidden`, `smoothedAtom`, `smoothedAtomLp`,
   `smoothedFeatureMap`, `smoothedSubspace`, `tikhonovRegObj`, `exists_unique_tikhonov_minimizer`,
   `tikhonov_minimizer_eq_smul_starProjection`, `exists_unique_smoothedSubspace_tikhonov_minimizer`,
   `generalTikhonovRegObj`, and `exists_unique_general_tikhonov_minimizer`.
3. **Optimal activation combinations**: `combinedAct`, `actComboAtom`--`actComboSubspace`,
   `optimal_activation_combo_inner_eq_zero`, `exists_optimal_activation_combo`,
   `salOptimalActHidden`, and `salOptimalActPoolErr`.

## Source correspondence
- Section 6 (lines 953--1000): `\eqref{Aprox-I}` (`gaussianKernel`--`gaussianSmooth1D_ae_tendsto`,
  `differentiable_gaussianSmooth1D`); `\eqref{smoothed-function}` (`tensorGaussianKernel`--
  `exists_smoothedSALSequence`); `\eqref{Smoothed-learning}` (`smoothedFeatureHidden`--
  `exists_unique_general_tikhonov_minimizer`).
- Section 7 (lines 1014--1035): `\eqref{step(k)-sigma}` (`combinedAct`--
  `exists_optimal_activation_combo`); `\eqref{network(k)-A-Modify}` (`salOptimalActHidden`);
  `\eqref{optimal-error-k-A}` (`salOptimalActPoolErr`).
- Section 8 (lines 1078--1083): `\eqref{D-Smoothing}` (`discreteLocalSmooth`,
  `discreteLocalSmooth_tendsto_integral`).

## Formalization Notes
None in this module; in line 990 of `multigrade-learning-new.tex`, $\mathbb{R}^{m_1 \times m_{i-1}}$
is a typo for $\mathbb{R}^{m_i \times m_{i-1}}$ (`Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ`).
-/

public section

namespace Papers.arxiv_2305_07996

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace Matrix

private lemma memLp_of_continuous_on_bounded {s t : ℕ} {𝔻 : Set (Euclid s)}
    (h𝔻_meas : MeasurableSet 𝔻) (h𝔻_bdd : Bornology.IsBounded 𝔻)
    {g : Euclid s → Euclid t} (hg : Continuous g) : MemLp g 2 (volume.restrict 𝔻) := by
  obtain ⟨R, hR⟩ := h𝔻_bdd.subset_closedBall 0
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : Euclid s) R).exists_bound_of_continuousOn hg.continuousOn
  exact memLp_domainL2_of_bounded_measurable h𝔻_meas h𝔻_bdd hg.measurable fun x hx ↦ hC x (hR hx)

/-! ### One-Dimensional Gaussian Kernel, Smoothness, and Approximate Identity -/

/-- One-dimensional standard Gaussian kernel $G(x) := \frac{1}{\sqrt{2\pi}} e^{-x^2 / 2}$. -/
noncomputable def gaussianKernel (x : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x ^ 2 / 2))
/-- Definitional equation for `gaussianKernel`. -/
theorem gaussianKernel_def (x : ℝ) :
    gaussianKernel x = (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x ^ 2 / 2)) := by rfl
/-- Strict positivity of the standard Gaussian kernel on $\mathbb{R}$. -/
theorem gaussianKernel_pos (x : ℝ) : 0 < gaussianKernel x := by unfold gaussianKernel; positivity
/-- Nonnegativity of the standard Gaussian kernel on $\mathbb{R}$. -/
theorem gaussianKernel_nonneg (x : ℝ) : 0 ≤ gaussianKernel x := (gaussianKernel_pos x).le
/-- Even symmetry $G(-x) = G(x)$ of the standard Gaussian kernel. -/
theorem gaussianKernel_even (x : ℝ) : gaussianKernel (-x) = gaussianKernel x := by
  simp [gaussianKernel]
private lemma inv_sqrt_two_pi_le_one : 1 / Real.sqrt (2 * Real.pi) ≤ 1 :=
  (div_le_one (by positivity)).mpr (Real.le_sqrt_of_sq_le (by linarith [Real.two_le_pi]))
/-- Pointwise upper bound $G(x) \le 1$ on $\mathbb{R}$. -/
theorem gaussianKernel_le_one (x : ℝ) : gaussianKernel x ≤ 1 := by
  unfold gaussianKernel
  nlinarith [inv_sqrt_two_pi_le_one, Real.exp_pos (-(x ^ 2 / 2)),
    Real.exp_le_one_iff.mpr (by nlinarith : -(x ^ 2 / 2) ≤ 0)]
/-- Smoothness ($C^\infty$) of the one-dimensional standard Gaussian kernel on $\mathbb{R}$. -/
theorem contDiff_gaussianKernel : ContDiff ℝ (⊤ : ℕ∞) gaussianKernel := by
  unfold gaussianKernel; exact contDiff_const.mul (((contDiff_id.pow 2).div_const 2).neg.exp)
/-- Continuity of `gaussianKernel` on $\mathbb{R}$. -/
theorem continuous_gaussianKernel : Continuous gaussianKernel := contDiff_gaussianKernel.continuous
/-- Borel measurability of `gaussianKernel` on $\mathbb{R}$. -/
theorem measurable_gaussianKernel : Measurable gaussianKernel :=
  continuous_gaussianKernel.measurable
/-- Lebesgue integrability of `gaussianKernel` over $\mathbb{R}$. -/
theorem integrable_gaussianKernel : Integrable gaussianKernel volume := by
  rw [show gaussianKernel = fun x : ℝ ↦
      (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) by
    ext x; unfold gaussianKernel; ring_nf]
  exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
/-- Normalization $\int_{\mathbb{R}} G(x)\,dx = 1$ of the standard Gaussian kernel. -/
theorem integral_gaussianKernel : ∫ x : ℝ, gaussianKernel x = 1 := by
  rw [show (∫ x : ℝ, gaussianKernel x) =
      (1 / Real.sqrt (2 * Real.pi)) * ∫ x : ℝ, Real.exp (-(1 / 2 : ℝ) * x ^ 2) by
    rw [← integral_const_mul]; congr 1 with x; unfold gaussianKernel; ring_nf,
    integral_gaussian (1 / 2), show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring,
    one_div_mul_cancel (by positivity)]

/-- Scaled one-dimensional Gaussian kernel $G_\tau(x) := \frac{1}{\tau} G(x / \tau)$. -/
noncomputable def scaledGaussianKernel (τ : ℝ) (x : ℝ) : ℝ := (1 / τ) * gaussianKernel (x / τ)
/-- Definitional equation for `scaledGaussianKernel`. -/
theorem scaledGaussianKernel_def (τ : ℝ) (x : ℝ) :
    scaledGaussianKernel τ x = (1 / τ) * gaussianKernel (x / τ) := by rfl
/-- Strict positivity of `scaledGaussianKernel τ` for $\tau > 0$. -/
theorem scaledGaussianKernel_pos {τ : ℝ} (hτ : 0 < τ) (x : ℝ) : 0 < scaledGaussianKernel τ x := by
  unfold scaledGaussianKernel; exact mul_pos (one_div_pos.mpr hτ) (gaussianKernel_pos _)
/-- Nonnegativity of `scaledGaussianKernel τ` for $\tau > 0$. -/
theorem scaledGaussianKernel_nonneg {τ : ℝ} (hτ : 0 < τ) (x : ℝ) : 0 ≤ scaledGaussianKernel τ x :=
  (scaledGaussianKernel_pos hτ x).le
/-- Uniform pointwise bound $|G_\tau(x)| \le |1 / \tau|$ for all $\tau, x \in \mathbb{R}$. -/
theorem abs_scaledGaussianKernel_le (τ x : ℝ) : |scaledGaussianKernel τ x| ≤ |1 / τ| := by
  unfold scaledGaussianKernel; rw [abs_mul, abs_of_nonneg (gaussianKernel_nonneg _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (gaussianKernel_le_one _)
/-- Smoothness ($C^\infty$) of `scaledGaussianKernel τ` on $\mathbb{R}$. -/
theorem contDiff_scaledGaussianKernel (τ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (scaledGaussianKernel τ) := by
  unfold scaledGaussianKernel
  exact contDiff_const.mul (contDiff_gaussianKernel.comp (contDiff_id.div_const τ))
/-- Continuity of `scaledGaussianKernel τ` on $\mathbb{R}$. -/
theorem continuous_scaledGaussianKernel (τ : ℝ) : Continuous (scaledGaussianKernel τ) :=
  (contDiff_scaledGaussianKernel τ).continuous
/-- Borel measurability of `scaledGaussianKernel τ` on $\mathbb{R}$. -/
theorem measurable_scaledGaussianKernel (τ : ℝ) : Measurable (scaledGaussianKernel τ) :=
  (continuous_scaledGaussianKernel τ).measurable
/-- Lebesgue integrability of `scaledGaussianKernel τ` over $\mathbb{R}$ for $\tau > 0$. -/
theorem integrable_scaledGaussianKernel {τ : ℝ} (hτ : 0 < τ) :
    Integrable (scaledGaussianKernel τ) volume :=
  (integrable_gaussianKernel.comp_div hτ.ne').const_mul (1 / τ)
/-- Normalization $\int_{\mathbb{R}} G_\tau(x)\,dx = 1$ for $\tau > 0$. -/
theorem integral_scaledGaussianKernel {τ : ℝ} (hτ : 0 < τ) :
    ∫ x : ℝ, scaledGaussianKernel τ x = 1 := by
  unfold scaledGaussianKernel
  rw [integral_const_mul, Measure.integral_comp_div gaussianKernel τ, smul_eq_mul,
    integral_gaussianKernel, abs_of_pos hτ, mul_one, one_div_mul_cancel hτ.ne']

/-- One-dimensional Gaussian convolution
$(G_\tau * f)(x) := \int_{\mathbb{R}} G_\tau(x - y) f(y)\,dy$. -/
noncomputable def gaussianSmooth1D (τ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, scaledGaussianKernel τ (x - y) * f y
/-- Definitional equation for `gaussianSmooth1D`. -/
theorem gaussianSmooth1D_def (τ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    gaussianSmooth1D τ f x = ∫ y : ℝ, scaledGaussianKernel τ (x - y) * f y := by rfl
private lemma integrable_scaledGaussianKernel_sub_mul {τ : ℝ} (hτ : 0 < τ) {f : ℝ → ℝ}
    (hf : Integrable f volume) (x : ℝ) :
    Integrable (fun y : ℝ ↦ scaledGaussianKernel τ (x - y) * f y) volume := by
  refine hf.bdd_mul (c := 1 / τ) ((continuous_scaledGaussianKernel τ).comp
    (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (abs_scaledGaussianKernel_le τ (x - y)).trans_eq (abs_of_pos (one_div_pos.mpr hτ))
private lemma abs_mul_gaussianKernel_le_one (u : ℝ) : |u * gaussianKernel u| ≤ 1 := by
  unfold gaussianKernel
  have h_exp : |u| ≤ Real.exp (u ^ 2 / 2) :=
    (by nlinarith [sq_abs u, sq_nonneg (|u| - 1)] : |u| ≤ u ^ 2 / 2 + 1).trans
      (Real.add_one_le_exp (u ^ 2 / 2))
  have h_prod : |u| * Real.exp (-(u ^ 2 / 2)) ≤ 1 :=
    (mul_le_mul_of_nonneg_right h_exp (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
  rw [show u * (1 / Real.sqrt (2 * Real.pi) * Real.exp (-(u ^ 2 / 2))) =
      (1 / Real.sqrt (2 * Real.pi)) * (u * Real.exp (-(u ^ 2 / 2))) by ring,
    abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.sqrt (2 * Real.pi)),
    abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg u) (Real.exp_pos _).le)
    inv_sqrt_two_pi_le_one).trans h_prod
private lemma hasDerivAt_gaussianKernel (u : ℝ) :
    HasDerivAt gaussianKernel (-u * gaussianKernel u) u := by
  unfold gaussianKernel
  have h1 : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 / 2)) (-u) u :=
    (((hasDerivAt_pow 2 u).div_const 2).neg).congr_deriv (by ring)
  exact (h1.exp.const_mul (1 / Real.sqrt (2 * Real.pi))).congr_deriv (by ring)
/-- Differentiability on $\mathbb{R}$ of $G_\tau * f$ for $\tau > 0$ and $f \in L_1(\mathbb{R})$. -/
theorem differentiable_gaussianSmooth1D {τ : ℝ} (hτ : 0 < τ) {f : ℝ → ℝ}
    (hf : Integrable f volume) : Differentiable ℝ (gaussianSmooth1D τ f) := by
  intro x₀
  let F : ℝ → ℝ → ℝ := fun x y ↦ scaledGaussianKernel τ (x - y) * f y
  let F' : ℝ → ℝ → ℝ := fun x y ↦
    (-(1 / τ ^ 2) * (((x - y) / τ) * gaussianKernel ((x - y) / τ))) * f y
  have hF'_meas : AEStronglyMeasurable (F' x₀) volume :=
    (continuous_const.mul (((continuous_const.sub continuous_id).div_const τ).mul
      (continuous_gaussianKernel.comp ((continuous_const.sub continuous_id).div_const τ)))
      ).aestronglyMeasurable.mul hf.aestronglyMeasurable
  have h_bound : ∀ᵐ y ∂volume, ∀ x ∈ (Set.univ : Set ℝ), ‖F' x y‖ ≤ (1 / τ ^ 2) * ‖f y‖ :=
    Filter.Eventually.of_forall fun y x _ ↦ by
      dsimp only [F']; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
        abs_of_pos (by positivity : 0 < 1 / τ ^ 2), ← Real.norm_eq_abs (f y)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) (abs_mul_gaussianKernel_le_one ((x - y) / τ)))
        (norm_nonneg _)
  have h_diff : ∀ᵐ y ∂volume, ∀ x ∈ (Set.univ : Set ℝ), HasDerivAt (F · y) (F' x y) x :=
    Filter.Eventually.of_forall fun y x _ ↦ by
      have hlin : HasDerivAt (fun z : ℝ ↦ (z - y) / τ) (1 / τ) x :=
        (((hasDerivAt_id' x).sub_const y).div_const τ).congr_deriv (by ring)
      refine (?_ : HasDerivAt (fun z ↦ scaledGaussianKernel τ (z - y)) _ x).mul_const (f y)
      unfold scaledGaussianKernel
      exact (((hasDerivAt_gaussianKernel ((x - y) / τ)).comp x hlin).const_mul
        (1 / τ)).congr_deriv (by ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
    (Filter.Eventually.of_forall fun x ↦
      (integrable_scaledGaussianKernel_sub_mul hτ hf x).aestronglyMeasurable)
    (integrable_scaledGaussianKernel_sub_mul hτ hf x₀) hF'_meas h_bound
    (hf.norm.const_mul (1 / τ ^ 2)) h_diff).2.differentiableAt

private lemma integrable_abs_mul_gaussianKernel :
    Integrable (fun u : ℝ ↦ |u| * gaussianKernel u) volume := by
  have h : (fun u : ℝ ↦ |u| * gaussianKernel u) =
      fun u : ℝ ↦ (1 / Real.sqrt (2 * Real.pi)) * |u * Real.exp (-(1 / 2 : ℝ) * u ^ 2)| := by
    ext u; unfold gaussianKernel; rw [abs_mul, abs_of_pos (Real.exp_pos _)]; ring_nf
  rw [h]; exact (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).norm.const_mul _
private lemma scaledGaussianKernel_le_two_mul_div_sq {τ z : ℝ} (hτ : 0 < τ) (hz : z ≠ 0) :
    scaledGaussianKernel τ z ≤ 2 * τ / z ^ 2 := by
  unfold scaledGaussianKernel gaussianKernel
  let t : ℝ := (z / τ) ^ 2 / 2; have ht_pos : 0 < t := by dsimp only [t]; positivity
  have hexp_le : Real.exp (-t) ≤ 1 / t := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le ht_pos (by linarith [Real.add_one_le_exp t])
  have ht_inv : 1 / t ≤ 2 * τ ^ 2 / z ^ 2 := by
    rw [div_le_div_iff₀ ht_pos (sq_pos_of_ne_zero hz)]; dsimp only [t]
    nlinarith [show (z / τ) ^ 2 * τ ^ 2 = z ^ 2 by field_simp [hτ.ne']]
  calc (1 / τ) * (1 / Real.sqrt (2 * Real.pi) * Real.exp (-((z / τ) ^ 2 / 2)))
      ≤ (1 / τ) * (1 * Real.exp (-t)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right inv_sqrt_two_pi_le_one (Real.exp_pos _).le)
        (one_div_pos.mpr hτ).le
    _ ≤ (1 / τ) * (2 * τ ^ 2 / z ^ 2) := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_left (hexp_le.trans ht_inv) (one_div_pos.mpr hτ).le
    _ = 2 * τ / z ^ 2 := by field_simp [hτ.ne', hz]
private lemma exists_dyadic_scale {δ τ : ℝ} (hτ : 0 < τ) (h2τ : 2 * τ ≤ δ) :
    ∃ N : ℕ, δ / 2 < 2 ^ (N + 1) * τ ∧ 2 ^ (N + 1) * τ ≤ δ := by
  let M : ℕ := Nat.ceil (δ / τ) + 2
  let S : Finset ℕ := (Finset.range M).filter (fun k ↦ 2 ^ (k + 1) * τ ≤ δ)
  have h0 : 0 ∈ S := by
    simp only [S, M, Finset.mem_filter, Finset.mem_range, zero_add, pow_one]; exact ⟨by omega, h2τ⟩
  let N : ℕ := S.max' ⟨0, h0⟩
  have hN_le : 2 ^ (N + 1) * τ ≤ δ := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0⟩)).2
  refine ⟨N, ?_, hN_le⟩; by_contra! hle
  have hN1_le : 2 ^ (N + 1 + 1) * τ ≤ δ := by
    linarith [show 2 ^ (N + 1 + 1) * τ = 2 * (2 ^ (N + 1) * τ) by ring]
  have hN1_lt_M : N + 1 < M := by
    have hpow : (N + 2 : ℝ) ≤ (2 : ℝ) ^ (N + 1 + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by omega) (by omega)) :
        N + 2 ≤ 2 ^ (N + 1 + 1))
    have hnat : N + 2 ≤ Nat.ceil (δ / τ) := by
      exact_mod_cast hpow.trans (((le_div_iff₀ hτ).mpr hN1_le).trans (Nat.le_ceil _))
    dsimp only [M]; omega
  exact absurd (Finset.le_max' S (N + 1)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hN1_lt_M, hN1_le⟩)) (by omega)
private lemma setIntegral_dyadic_union {h : ℝ → ℝ} (hh : Integrable h volume)
    {D : ℕ → Set ℝ} (hD_meas : ∀ k, MeasurableSet (D k)) (hD_sub : ∀ k, D k ⊆ D (k + 1))
    (n : ℕ) :
    ∫ y in D n, h y = (∫ y in D 0, h y) + ∑ k ∈ Finset.range n, ∫ y in D (k + 1) \ D k, h y := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← add_assoc, ← ih,
      ← setIntegral_union disjoint_sdiff_self_right ((hD_meas (n + 1)).diff (hD_meas n))
        hh.integrableOn hh.integrableOn, Set.union_sdiff_cancel (hD_sub n)]
private lemma geom_half_sum_le_two (N : ℕ) : (∑ k ∈ Finset.range N, ((1 / 2 : ℝ) ^ k)) ≤ 2 := by
  have heq : ∀ n : ℕ, (∑ k ∈ Finset.range n, ((1 / 2 : ℝ) ^ k)) = 2 - 2 * (1 / 2 : ℝ) ^ n := by
    intro n; induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [heq N]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N by positivity]

/-- Approximate identity convergence at every Lebesgue point of $f \in L_1(\mathbb{R})$:
$\lim_{\tau \to 0^+} (G_\tau * f)(x) = f(x)$. -/
theorem gaussianSmooth1D_tendsto_of_lebesguePoint {f : ℝ → ℝ} (hf : Integrable f volume) (x : ℝ)
    (hx : Tendsto (fun r : ℝ ↦ (2 * r)⁻¹ * ∫ y in Set.Icc (x - r) (x + r), |f y - f x|)
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun τ : ℝ ↦ gaussianSmooth1D τ f x) (𝓝[>] 0) (𝓝 (f x)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let η : ℝ := ε / 32; have hη : 0 < η := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ > 0, ∀ r : ℝ, 0 < r → r ≤ δ →
      (2 * r)⁻¹ * ∫ y in Set.Icc (x - r) (x + r), |f y - f x| ≤ η := by
    have hmem :
        ∀ᶠ r : ℝ in 𝓝[>] 0, (2 * r)⁻¹ * ∫ y in Set.Icc (x - r) (x + r), |f y - f x| < η :=
      (tendsto_order.mp hx).2 η hη
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmem
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hmem
    exact ⟨δ₀ / 2, half_pos hδ₀_pos, fun r hr_pos hr_le ↦
      (hδ₀ (by rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]; linarith) hr_pos).le⟩
  let If : ℝ := ∫ y : ℝ, |f y|; have hIf_nn : 0 ≤ If := integral_nonneg fun _ ↦ abs_nonneg _
  let K₁ : ℝ := ∫ u : ℝ, |u| * gaussianKernel u
  have hK₁_nn : 0 ≤ K₁ :=
    integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (gaussianKernel_nonneg _)
  let τ₀ : ℝ := min (δ / 2) (min (ε * δ ^ 2 / (32 * (If + 1))) (ε * δ / (8 * (|f x| * K₁ + 1))))
  have hτ₀_pos : 0 < τ₀ := lt_min (half_pos hδ_pos) (lt_min (by positivity) (by positivity))
  refine Filter.mem_of_superset (Ioo_mem_nhdsGT hτ₀_pos) fun τ hτ_mem ↦ ?_
  have hτ : 0 < τ := hτ_mem.1; have hτ_lt : τ < τ₀ := hτ_mem.2
  have h2τ : 2 * τ ≤ δ := by linarith [hτ_lt.le.trans (min_le_left _ _)]
  let h : ℝ → ℝ := fun y ↦ scaledGaussianKernel τ (x - y) * |f y - f x|
  have hh_int : Integrable h volume := by
    have hsub : Integrable (fun y : ℝ ↦ scaledGaussianKernel τ (x - y) * (f y - f x)) volume :=
      ((integrable_scaledGaussianKernel_sub_mul hτ hf x).sub
        (((integrable_scaledGaussianKernel hτ).comp_sub_left x).mul_const (f x))).congr
        (Filter.Eventually.of_forall fun y ↦ (mul_sub _ _ _).symm)
    have hnorm : (fun y : ℝ ↦ ‖scaledGaussianKernel τ (x - y) * (f y - f x)‖) = h := by
      ext y; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (scaledGaussianKernel_pos hτ _)]
    rw [← hnorm]; exact hsub.norm
  have habs_le_int : |gaussianSmooth1D τ f x - f x| ≤ ∫ y : ℝ, h y := by
    have hconst : ∫ y : ℝ, scaledGaussianKernel τ (x - y) * f x = f x := by
      rw [integral_mul_const, integral_sub_left_eq_self (scaledGaussianKernel τ) volume x,
        integral_scaledGaussianKernel hτ, one_mul]
    have hdiff_eq : gaussianSmooth1D τ f x - f x =
        ∫ y : ℝ, scaledGaussianKernel τ (x - y) * (f y - f x) := by
      rw [gaussianSmooth1D_def]; conv_lhs => rw [← hconst]
      rw [← integral_sub (integrable_scaledGaussianKernel_sub_mul hτ hf x)
        (((integrable_scaledGaussianKernel hτ).comp_sub_left x).mul_const (f x))]
      congr 1 with y; ring
    rw [hdiff_eq, ← Real.norm_eq_abs]; refine (norm_integral_le_integral_norm _).trans_eq ?_
    congr 1 with y; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (scaledGaussianKernel_pos hτ _)]
  obtain ⟨N, hN_gt, hN_le⟩ := exists_dyadic_scale hτ h2τ
  let D : ℕ → Set ℝ := fun k ↦ Set.Icc (x - 2 ^ (k + 1) * τ) (x + 2 ^ (k + 1) * τ)
  have hD_meas : ∀ k : ℕ, MeasurableSet (D k) := fun _ ↦ isClosed_Icc.measurableSet
  have hD_sub : ∀ k : ℕ, D k ⊆ D (k + 1) := fun k ↦ by
    have := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : k + 1 ≤ k + 1 + 1)) hτ.le
    exact Set.Icc_subset_Icc (by linarith) (by linarith)
  have habs_intOn :
      ∀ R : ℝ, IntegrableOn (fun y : ℝ ↦ |f y - f x|) (Set.Icc (x - R) (x + R)) volume :=
    fun R ↦ (hf.integrableOn.sub (integrableOn_const measure_Icc_lt_top.ne)).norm
  have hdecomp : ∫ y : ℝ, h y = (∫ y in D 0, h y) +
      (∑ k ∈ Finset.range N, ∫ y in D (k + 1) \ D k, h y) + ∫ y in (D N)ᶜ, h y := by
    rw [← setIntegral_univ, ← Set.union_compl_self (D N),
      setIntegral_union disjoint_compl_right (hD_meas N).compl
        hh_int.integrableOn hh_int.integrableOn, setIntegral_dyadic_union hh_int hD_meas hD_sub N]
  have hB0 : ∫ y in D 0, h y ≤ 4 * η := by
    rw [show D 0 = Set.Icc (x - 2 * τ) (x + 2 * τ) by simp [D]]
    have hmono : ∫ y in Set.Icc (x - 2 * τ) (x + 2 * τ), h y ≤
        (1 / τ) * ∫ y in Set.Icc (x - 2 * τ) (x + 2 * τ), |f y - f x| := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hh_int.integrableOn ((habs_intOn (2 * τ)).const_mul (1 / τ))
        isClosed_Icc.measurableSet fun y _ ↦ mul_le_mul_of_nonneg_right
          ((le_abs_self _).trans ((abs_scaledGaussianKernel_le τ (x - y)).trans_eq
            (abs_of_pos (one_div_pos.mpr hτ)))) (abs_nonneg _)
    have havg := hδ (2 * τ) (by positivity) h2τ
    rw [show (1 / τ) * ∫ y in Set.Icc (x - 2 * τ) (x + 2 * τ), |f y - f x| =
        4 * ((2 * (2 * τ))⁻¹ * ∫ y in Set.Icc (x - 2 * τ) (x + 2 * τ), |f y - f x|) by
      rw [← mul_assoc]; congr 1; field_simp [hτ.ne']; ring] at hmono
    linarith
  have hshells : (∑ k ∈ Finset.range N, ∫ y in D (k + 1) \ D k, h y) ≤ 8 * η := by
    have hterm :
        ∀ k ∈ Finset.range N, ∫ y in D (k + 1) \ D k, h y ≤ 4 * η * ((1 / 2 : ℝ) ^ k) := by
      intro k hk; have hk_lt : k < N := Finset.mem_range.mp hk
      have hk_le : 2 ^ (k + 1 + 1) * τ ≤ δ := le_trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hτ.le) hN_le
      have hmono1 : ∫ y in D (k + 1) \ D k, h y ≤
          (2 * τ / (2 ^ (k + 1) * τ) ^ 2) * ∫ y in D (k + 1) \ D k, |f y - f x| := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on hh_int.integrableOn
          (((habs_intOn _).mono_set Set.sdiff_subset).const_mul _)
          ((hD_meas (k + 1)).diff (hD_meas k)) fun y hy ↦
          mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hnot := hy.2; simp only [D, Set.mem_Icc, not_and_or, not_le] at hnot
        have hgt : 2 ^ (k + 1) * τ < |x - y| := by
          rcases hnot with hlt | hgt
          · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
          · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
        have hsq : (2 ^ (k + 1) * τ) ^ 2 ≤ (x - y) ^ 2 := by
          rw [← sq_abs (x - y)]; refine sq_le_sq.mpr ?_
          rw [abs_of_pos (by positivity), abs_of_pos (lt_trans (by positivity) hgt)]; exact hgt.le
        exact (scaledGaussianKernel_le_two_mul_div_sq hτ
          (abs_pos.mp (lt_trans (by positivity) hgt))).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq)
      have havg := hδ (2 ^ (k + 1 + 1) * τ) (by positivity) hk_le
      have hcoeff : 2 * τ / (2 ^ (k + 1) * τ) ^ 2 =
          (4 * ((1 / 2 : ℝ) ^ k)) * (2 * (2 ^ (k + 1 + 1) * τ))⁻¹ := by
        rw [show (2 : ℝ) ^ (k + 1 + 1) = 4 * 2 ^ k by rw [pow_add, pow_add]; ring,
          show (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k by rw [pow_add]; ring]
        field_simp [hτ.ne']; rw [← mul_pow]; norm_num
      calc ∫ y in D (k + 1) \ D k, h y
          ≤ (2 * τ / (2 ^ (k + 1) * τ) ^ 2) * ∫ y in D (k + 1), |f y - f x| :=
            hmono1.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set (habs_intOn _)
              (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
              (Filter.Eventually.of_forall Set.sdiff_subset)) (by positivity))
        _ = (4 * ((1 / 2 : ℝ) ^ k)) *
              ((2 * (2 ^ (k + 1 + 1) * τ))⁻¹ * ∫ y in D (k + 1), |f y - f x|) := by
            dsimp only [D]; rw [hcoeff, mul_assoc]
        _ ≤ 4 * η * ((1 / 2 : ℝ) ^ k) := by
            linarith [mul_le_mul_of_nonneg_left havg (by positivity : 0 ≤ 4 * ((1 / 2 : ℝ) ^ k))]
    calc (∑ k ∈ Finset.range N, ∫ y in D (k + 1) \ D k, h y)
        ≤ ∑ k ∈ Finset.range N, 4 * η * ((1 / 2 : ℝ) ^ k) := Finset.sum_le_sum hterm
      _ = 4 * η * ∑ k ∈ Finset.range N, ((1 / 2 : ℝ) ^ k) := by rw [← Finset.mul_sum]
      _ ≤ 8 * η := by
          linarith [mul_le_mul_of_nonneg_left (geom_half_sum_le_two N) (by positivity : 0 ≤ 4 * η)]
  have htail : ∫ y in (D N)ᶜ, h y ≤ ε / 2 := by
    let g₁ : ℝ → ℝ := fun y ↦ (8 * τ / δ ^ 2) * |f y|
    let g₂ : ℝ → ℝ := fun y ↦ (2 * |f x| / δ) * (|x - y| * scaledGaussianKernel τ (x - y))
    have hg₁_int : Integrable g₁ volume := hf.norm.const_mul _
    have hg₂_int : Integrable g₂ volume := by
      have hdiv : Integrable (fun z : ℝ ↦ |z| * scaledGaussianKernel τ z) volume := by
        refine (integrable_abs_mul_gaussianKernel.comp_div hτ.ne').congr
          (Filter.Eventually.of_forall fun z ↦ ?_)
        dsimp only; unfold scaledGaussianKernel; rw [abs_div, abs_of_pos hτ]; ring
      exact (hdiv.comp_sub_left x).const_mul (2 * |f x| / δ)
    have hmono1 : ∫ y in (D N)ᶜ, h y ≤ ∫ y in (D N)ᶜ, (g₁ y + g₂ y) := by
      refine setIntegral_mono_on hh_int.integrableOn (hg₁_int.add hg₂_int).integrableOn
        (hD_meas N).compl fun y hy ↦ ?_
      have hnot : y ∉ D N := hy; simp only [D, Set.mem_Icc, not_and_or, not_le] at hnot
      have hgt : δ / 2 < |x - y| := by
        rcases hnot with hlt | hgt
        · exact hN_gt.trans (lt_of_lt_of_le (by linarith) (le_abs_self _))
        · exact hN_gt.trans (lt_of_lt_of_le (by linarith) (neg_le_abs _))
      have hsq : (δ / 2) ^ 2 ≤ (x - y) ^ 2 := by
        rw [← sq_abs (x - y)]; refine sq_le_sq.mpr ?_
        rw [abs_of_pos (half_pos hδ_pos), abs_of_pos (lt_trans (half_pos hδ_pos) hgt)]; exact hgt.le
      have hk_tail : scaledGaussianKernel τ (x - y) ≤ 8 * τ / δ ^ 2 := by
        refine (scaledGaussianKernel_le_two_mul_div_sq hτ
          (abs_pos.mp (lt_trans (half_pos hδ_pos) hgt))).trans ?_
        calc 2 * τ / (x - y) ^ 2 ≤ 2 * τ / (δ / 2) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
          _ = 8 * τ / δ ^ 2 := by field_simp [hδ_pos.ne']; ring
      have h1_le : 1 ≤ (2 / δ) * |x - y| := by rw [div_mul_eq_mul_div, one_le_div hδ_pos]; linarith
      calc h y ≤ scaledGaussianKernel τ (x - y) * (|f y| + |f x|) := mul_le_mul_of_nonneg_left
            (by simpa [sub_eq_add_neg] using abs_add_le (f y) (-f x))
            (scaledGaussianKernel_nonneg hτ _)
        _ ≤ (8 * τ / δ ^ 2) * |f y| +
              scaledGaussianKernel τ (x - y) * (|f x| * ((2 / δ) * |x - y|)) := by
            rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right hk_tail (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (abs_nonneg _) h1_le)
                (scaledGaussianKernel_nonneg hτ _))
        _ = g₁ y + g₂ y := by dsimp only [g₁, g₂]; ring
    have hmono2 : ∫ y in (D N)ᶜ, (g₁ y + g₂ y) ≤ ∫ y : ℝ, (g₁ y + g₂ y) :=
      setIntegral_le_integral (hg₁_int.add hg₂_int) (Filter.Eventually.of_forall fun _ ↦
        add_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) (mul_nonneg (by positivity)
          (mul_nonneg (abs_nonneg _) (scaledGaussianKernel_nonneg hτ _))))
    have hint_g :
        ∫ y : ℝ, (g₁ y + g₂ y) = (8 * τ / δ ^ 2) * If + (2 * (|f x| * K₁) / δ) * τ := by
      rw [integral_add hg₁_int hg₂_int, integral_const_mul, integral_const_mul,
        integral_sub_left_eq_self (fun z : ℝ ↦ |z| * scaledGaussianKernel τ z) volume x]
      have hpt : (fun z : ℝ ↦ |z| * scaledGaussianKernel τ z) =
          fun z : ℝ ↦ |(z / τ)| * gaussianKernel (z / τ) := by
        ext z; unfold scaledGaussianKernel; rw [abs_div, abs_of_pos hτ]; ring
      rw [hpt, Measure.integral_comp_div (fun u : ℝ ↦ |u| * gaussianKernel u) τ,
        smul_eq_mul, abs_of_pos hτ]; dsimp only [If, K₁]; ring
    have hb1 : (8 * τ / δ ^ 2) * If ≤ ε / 4 := by
      have hτ_le := hτ_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      calc (8 * τ / δ ^ 2) * If ≤ (8 * (ε * δ ^ 2 / (32 * (If + 1))) / δ ^ 2) * (If + 1) :=
            mul_le_mul (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hτ_le (by norm_num)) (sq_nonneg δ))
              (by linarith) hIf_nn (by positivity)
        _ = ε / 4 := by field_simp [hδ_pos.ne', show If + 1 ≠ 0 by linarith]; norm_num
    have hb2 : (2 * (|f x| * K₁) / δ) * τ ≤ ε / 4 := by
      have hτ_le := hτ_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      calc (2 * (|f x| * K₁) / δ) * τ ≤
            (2 * (|f x| * K₁ + 1) / δ) * (ε * δ / (8 * (|f x| * K₁ + 1))) :=
            mul_le_mul (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) hδ_pos.le)
              hτ_le hτ.le (by positivity)
        _ = ε / 4 := by field_simp [hδ_pos.ne', show |f x| * K₁ + 1 ≠ 0 by positivity]; norm_num
    linarith [hmono1.trans hmono2]
  change dist (gaussianSmooth1D τ f x) (f x) < ε; rw [Real.dist_eq]
  rw [hdecomp] at habs_le_int; dsimp only [η] at habs_le_int hB0 hshells; linarith

/-- Approximate identity convergence at every continuity point of $f \in L_1(\mathbb{R})$:
$\lim_{\tau \to 0^+} (G_\tau * f)(x) = f(x)$. -/
theorem gaussianSmooth1D_tendsto_of_continuousAt {f : ℝ → ℝ} (hf : Integrable f volume) {x : ℝ}
    (hx : ContinuousAt f x) :
    Tendsto (fun τ : ℝ ↦ gaussianSmooth1D τ f x) (𝓝[>] 0) (𝓝 (f x)) := by
  refine gaussianSmooth1D_tendsto_of_lebesguePoint hf x ?_
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hx (ε / 2) (half_pos hε)
  refine Filter.mem_of_superset (Ioo_mem_nhdsGT hδ_pos) fun r hr ↦ ?_
  have hr_pos : 0 < r := hr.1
  have habs_intOn : IntegrableOn (fun y : ℝ ↦ |f y - f x|) (Set.Icc (x - r) (x + r)) volume :=
    (hf.integrableOn.sub (integrableOn_const measure_Icc_lt_top.ne)).norm
  have hmono : ∫ y in Set.Icc (x - r) (x + r), |f y - f x| ≤
      ∫ _y in Set.Icc (x - r) (x + r), (ε / 2) := by
    refine setIntegral_mono_on habs_intOn (integrableOn_const measure_Icc_lt_top.ne)
      isClosed_Icc.measurableSet fun y hy ↦ (hδ ?_).le
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2, hr.2]
  rw [setIntegral_const, measureReal_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at hmono
  change dist _ 0 < ε; rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg
    (inv_nonneg.mpr (by positivity))
    (setIntegral_nonneg isClosed_Icc.measurableSet fun _ _ ↦ abs_nonneg _))]
  calc (2 * r)⁻¹ * ∫ y in Set.Icc (x - r) (x + r), |f y - f x|
      ≤ (2 * r)⁻¹ * ((x + r - (x - r)) * (ε / 2)) :=
        mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr (by positivity))
    _ = ε / 2 := by field_simp [hr_pos.ne']; ring
    _ < ε := half_lt_self hε

/-- Almost-everywhere convergence of $G_\tau * f$ to $f$ for $f \in L_1(\mathbb{R})$. -/
theorem gaussianSmooth1D_ae_tendsto {f : ℝ → ℝ} (hf : Integrable f volume) :
    ∀ᵐ x ∂volume, Tendsto (fun τ : ℝ ↦ gaussianSmooth1D τ f x) (𝓝[>] 0) (𝓝 (f x)) := by
  filter_upwards [VitaliFamily.ae_tendsto_average_norm_sub
    (Besicovitch.vitaliFamily (volume : Measure ℝ)) hf.locallyIntegrable] with x hx
  refine gaussianSmooth1D_tendsto_of_lebesguePoint hf x ?_
  refine (hx.comp (Besicovitch.tendsto_filterAt (volume : Measure ℝ) x)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  simp only [Function.comp_apply, Real.closedBall_eq_Icc, setAverage_eq, measureReal_def,
    Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ x + r - (x - r)), smul_eq_mul,
    Real.norm_eq_abs]; congr 2; ring

/-- Local discrete Gaussian quadrature smoothing operator $\hat{f}(x) := \frac{b_x - a_x}{M}
\sum_{i=1}^M G_\tau(x - y_i) f(y_i)$ with nodes $y_i := \frac{b_x - a_x}{M} i + a_x$. -/
noncomputable def discreteLocalSmooth (τ a_x b_x : ℝ) (M : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ((b_x - a_x) / (M : ℝ)) * ∑ i : Fin M,
    scaledGaussianKernel τ (x - (((b_x - a_x) / (M : ℝ)) * ((i.1 : ℝ) + 1) + a_x)) *
      f (((b_x - a_x) / (M : ℝ)) * ((i.1 : ℝ) + 1) + a_x)
/-- Definitional equation for `discreteLocalSmooth`. -/
theorem discreteLocalSmooth_def (τ a_x b_x : ℝ) (M : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    discreteLocalSmooth τ a_x b_x M f x = ((b_x - a_x) / (M : ℝ)) * ∑ i : Fin M,
      scaledGaussianKernel τ (x - (((b_x - a_x) / (M : ℝ)) * ((i.1 : ℝ) + 1) + a_x)) *
        f (((b_x - a_x) / (M : ℝ)) * ((i.1 : ℝ) + 1) + a_x) := by rfl
/-- Riemann-sum convergence of `discreteLocalSmooth` to the local Gaussian integral. -/
theorem discreteLocalSmooth_tendsto_integral (τ a_x b_x : ℝ) (hab : a_x ≤ b_x)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a_x b_x)) (x : ℝ) :
    Tendsto (fun M : ℕ ↦ discreteLocalSmooth τ a_x b_x M f x) atTop
      (𝓝 (∫ y in a_x..b_x, scaledGaussianKernel τ (x - y) * f y)) := by
  let g : ℝ → ℝ := fun y ↦ scaledGaussianKernel τ (x - y) * f y
  have hg_cont : ContinuousOn g (Set.Icc a_x b_x) :=
    ((continuous_scaledGaussianKernel τ).comp (continuous_const.sub continuous_id)).continuousOn.mul
      hf
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [discreteLocalSmooth_def]
  · let L : ℝ := b_x - a_x; have hL : 0 < L := sub_pos.mpr hlt
    have hunif := isCompact_Icc.uniformContinuousOn_of_continuous hg_cont
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / (2 * L)) (by positivity)
    refine ⟨Nat.ceil (L / δ) + 1, fun M hM ↦ ?_⟩
    have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep_lt : L / (M : ℝ) < δ := (div_lt_iff₀ hM_real).mpr <| by
      linarith [(div_lt_iff₀ hδ_pos).mp
        ((Nat.le_ceil (L / δ)).trans_lt (Nat.cast_lt.mpr (by omega : Nat.ceil (L / δ) < M)))]
    let pt : ℕ → ℝ := fun k ↦ (L / (M : ℝ)) * (k : ℝ) + a_x
    have hpt_in : ∀ k ≤ M, pt k ∈ Set.Icc a_x b_x := fun k hk ↦ by
      dsimp only [pt, L]; refine ⟨by linarith [show 0 ≤ (b_x - a_x) / M * k by positivity], ?_⟩
      have := mul_le_mul_of_nonneg_left (by exact_mod_cast hk : (k : ℝ) ≤ M)
        (by positivity : 0 ≤ (b_x - a_x) / (M : ℝ))
      rw [div_mul_cancel₀ _ hM_real.ne'] at this; linarith
    have hg_int : IntervalIntegrable g volume a_x b_x := hg_cont.intervalIntegrable_of_Icc hab
    have hsum_int : (∫ y in a_x..b_x, g y) =
        ∑ k ∈ Finset.range M, ∫ y in pt k..pt (k + 1), g y := by
      conv_lhs => rw [← show pt 0 = a_x by simp [pt],
        ← show pt M = b_x by dsimp only [pt, L]; rw [div_mul_cancel₀ _ hM_real.ne', sub_add_cancel]]
      symm; refine intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦
        hg_int.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hab]; exact hpt_in _ (by omega))
          (by rw [uIcc_of_le hab]; exact hpt_in _ (by omega)))
    have hdisc_eq : discreteLocalSmooth τ a_x b_x M f x =
        ∑ k ∈ Finset.range M, ∫ _y in pt k..pt (k + 1), g (pt (k + 1)) := by
      rw [discreteLocalSmooth_def, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [intervalIntegral.integral_const, smul_eq_mul,
        show pt (k.1 + 1) - pt k.1 = (b_x - a_x) / (M : ℝ) by dsimp only [pt, L]; push_cast; ring]
      dsimp only [g, pt, L]; push_cast; rfl
    rw [Real.dist_eq, hdisc_eq, hsum_int, ← Finset.sum_sub_distrib]
    have hterm_le : ∀ k ∈ Finset.range M,
        ‖(∫ _y in pt k..pt (k + 1), g (pt (k + 1))) - ∫ y in pt k..pt (k + 1), g y‖ ≤
          ε / (2 * (M : ℝ)) := fun k hk ↦ by
      have hk_lt : k < M := Finset.mem_range.mp hk
      rw [← intervalIntegral.integral_sub intervalIntegrable_const (hg_int.mono_set
        (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hab]; exact hpt_in k hk_lt.le)
          (by rw [Set.uIcc_of_le hab]; exact hpt_in (k + 1) hk_lt)))]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2 * L)) fun y hy ↦ ?_
        ).trans ?_
      · rw [Set.uIoc_of_le (by dsimp only [pt]; push_cast; linarith [div_pos hL hM_real])] at hy
        refine (hδ (pt (k + 1)) (hpt_in (k + 1) hk_lt) y
          ⟨(hpt_in k hk_lt.le).1.trans hy.1.le, hy.2.trans (hpt_in (k + 1) hk_lt).2⟩ ?_).le
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hy.2])]
        linarith [hy.1, show pt (k + 1) - pt k = L / M by dsimp only [pt]; push_cast; ring]
      · rw [show pt (k + 1) - pt k = L / M by dsimp only [pt]; push_cast; ring,
          abs_of_pos (div_pos hL hM_real)]
        exact (by field_simp [hL.ne', hM_real.ne'] : ε / (2 * L) * (L / M) = ε / (2 * M)).le
    calc |∑ k ∈ Finset.range M,
          ((∫ _y in pt k..pt (k + 1), g (pt (k + 1))) - ∫ y in pt k..pt (k + 1), g y)|
        ≤ ∑ k ∈ Finset.range M,
            ‖(∫ _y in pt k..pt (k + 1), g (pt (k + 1))) - ∫ y in pt k..pt (k + 1), g y‖ := by
          rw [← Real.norm_eq_abs]; exact norm_sum_le (Finset.range M) _
      _ ≤ ∑ _k ∈ Finset.range M, (ε / (2 * (M : ℝ))) := Finset.sum_le_sum hterm_le
      _ = ε / 2 := by simp; field_simp [hM_real.ne']
      _ < ε := half_lt_self hε

/-! ### Multivariate Tensor-Product Smoothing and Smoothed SAL Sequences -/

/-- Tensor-product Gaussian kernel $G_\tau(\mathbf{x}) := \prod_{i=1}^d G_\tau(x_i)$. -/
noncomputable def tensorGaussianKernel (d : ℕ) (τ : ℝ) (x : Euclid d) : ℝ :=
  ∏ i : Fin d, scaledGaussianKernel τ (x.ofLp i)
/-- Definitional equation for `tensorGaussianKernel`. -/
theorem tensorGaussianKernel_def (d : ℕ) (τ : ℝ) (x : Euclid d) :
    tensorGaussianKernel d τ x = ∏ i : Fin d, scaledGaussianKernel τ (x.ofLp i) := by rfl
/-- Nonnegativity of `tensorGaussianKernel d τ` on $\mathbb{R}^d$ for $\tau > 0$. -/
theorem tensorGaussianKernel_nonneg (d : ℕ) {τ : ℝ} (hτ : 0 < τ) (x : Euclid d) :
    0 ≤ tensorGaussianKernel d τ x :=
  Finset.prod_nonneg fun i _ ↦ scaledGaussianKernel_nonneg hτ (x.ofLp i)
/-- Uniform pointwise bound $|G_\tau(\mathbf{x})| \le |1 / \tau|^d$ on $\mathbb{R}^d$. -/
theorem abs_tensorGaussianKernel_le (d : ℕ) (τ : ℝ) (x : Euclid d) :
    |tensorGaussianKernel d τ x| ≤ |1 / τ| ^ d := by
  unfold tensorGaussianKernel; rw [Finset.abs_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun _ _ ↦
    abs_scaledGaussianKernel_le τ _).trans_eq (by simp)
/-- Smoothness ($C^\infty$) of `tensorGaussianKernel d τ` on $\mathbb{R}^d$. -/
theorem contDiff_tensorGaussianKernel (d : ℕ) (τ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (tensorGaussianKernel d τ) := by
  unfold tensorGaussianKernel
  suffices ∀ s : Finset (Fin d),
      ContDiff ℝ (⊤ : ℕ∞) (fun x : Euclid d ↦ ∏ i ∈ s, scaledGaussianKernel τ (x.ofLp i)) from
    this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiff_const
  | insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact ((contDiff_scaledGaussianKernel τ).comp
      (EuclideanSpace.proj j : Euclid d →L[ℝ] ℝ).contDiff).mul ih
/-- Continuity of `tensorGaussianKernel d τ` on $\mathbb{R}^d$. -/
theorem continuous_tensorGaussianKernel (d : ℕ) (τ : ℝ) :
    Continuous (tensorGaussianKernel d τ) := (contDiff_tensorGaussianKernel d τ).continuous
/-- Borel measurability of `tensorGaussianKernel d τ` on $\mathbb{R}^d$. -/
theorem measurable_tensorGaussianKernel (d : ℕ) (τ : ℝ) : Measurable (tensorGaussianKernel d τ) :=
  (continuous_tensorGaussianKernel d τ).measurable
/-- Lebesgue integrability of `tensorGaussianKernel d τ` over $\mathbb{R}^d$ for $\tau > 0$. -/
theorem integrable_tensorGaussianKernel (d : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    Integrable (tensorGaussianKernel d τ) volume :=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding).mpr
    (Integrable.fintype_prod fun _ ↦ integrable_scaledGaussianKernel hτ)
/-- Normalization $\int_{\mathbb{R}^d} G_\tau(\mathbf{x})\,d\mathbf{x} = 1$ for $\tau > 0$. -/
theorem integral_tensorGaussianKernel (d : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ∫ x : Euclid d, tensorGaussianKernel d τ x = 1 := by
  calc ∫ x : Euclid d, tensorGaussianKernel d τ x
      = ∫ y : Fin d → ℝ, ∏ i : Fin d, scaledGaussianKernel τ (y i) :=
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integral_comp'
          (fun y : Fin d → ℝ ↦ ∏ i : Fin d, scaledGaussianKernel τ (y i))
    _ = (∫ u : ℝ, scaledGaussianKernel τ u) ^ Fintype.card (Fin d) :=
        integral_fintype_prod_volume_eq_pow _
    _ = 1 := by simp [integral_scaledGaussianKernel hτ]

/-- Multivariate Gaussian smoothing operator $(\mathcal{G}_\tau \mathbf{f})(\mathbf{x}') :=
\int_{\mathbb{R}^s} G_\tau(\mathbf{x}' - \mathbf{x}) \mathbf{f}(\mathbf{x})\,d\mathbf{x}$. -/
noncomputable def multivarGaussianSmooth {s t : ℕ} (τ : ℝ)
    (f : Euclid s → Euclid t) (x' : Euclid s) : Euclid t :=
  ∫ x : Euclid s, tensorGaussianKernel s τ (x' - x) • f x
/-- Definitional equation for `multivarGaussianSmooth`. -/
theorem multivarGaussianSmooth_def {s t : ℕ} (τ : ℝ) (f : Euclid s → Euclid t) (x' : Euclid s) :
    multivarGaussianSmooth τ f x' =
      ∫ x : Euclid s, tensorGaussianKernel s τ (x' - x) • f x := by rfl
/-- Coordinatewise integral representation of `multivarGaussianSmooth`. -/
theorem multivarGaussianSmooth_apply {s t : ℕ} (τ : ℝ) (f : Euclid s → Euclid t) (x' : Euclid s)
    (hf : Integrable (fun x : Euclid s ↦ tensorGaussianKernel s τ (x' - x) • f x) volume)
    (j : Fin t) : (multivarGaussianSmooth τ f x').ofLp j =
      ∫ x : Euclid s, tensorGaussianKernel s τ (x' - x) * (f x).ofLp j := by
  rw [multivarGaussianSmooth_def]
  exact ((EuclideanSpace.proj j : Euclid t →L[ℝ] ℝ).integral_comp_comm hf).symm.trans
    (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp))
/-- Integrability over $\mathbb{R}^s$ of the Gaussian-weighted zero-extended integrand for any
$\mathbf{g} \in L_1(\mathbb{D}, \mathbb{R}^t)$. -/
theorem integrable_tensorGaussianKernel_smul_indicator {s t : ℕ} {𝔻 : Set (Euclid s)}
    (h𝔻_meas : MeasurableSet 𝔻) {g : Euclid s → Euclid t} (hg : IntegrableOn g 𝔻 volume)
    (τ : ℝ) (x' : Euclid s) : Integrable
      (fun x : Euclid s ↦ tensorGaussianKernel s τ (x' - x) • Set.indicator 𝔻 g x) volume :=
  (hg.integrable_indicator h𝔻_meas).bdd_smul (|1 / τ| ^ s)
    (((continuous_tensorGaussianKernel s τ).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_tensorGaussianKernel_le s τ (x' - x))
/-- Continuity across $\mathbb{R}^s$ of multivariate Gaussian smoothing on $L_1(\mathbb{D})$. -/
theorem continuous_multivarGaussianSmooth_indicator {s t : ℕ} {𝔻 : Set (Euclid s)}
    (h𝔻_meas : MeasurableSet 𝔻) {g : Euclid s → Euclid t} (hg : IntegrableOn g 𝔻 volume) (τ : ℝ) :
    Continuous (multivarGaussianSmooth τ (Set.indicator 𝔻 g)) := by
  refine continuous_of_dominated (bound := fun x : Euclid s ↦ |1 / τ| ^ s * ‖Set.indicator 𝔻 g x‖)
    (fun x' ↦
      (integrable_tensorGaussianKernel_smul_indicator h𝔻_meas hg τ x').aestronglyMeasurable)
    (fun x' ↦ Filter.Eventually.of_forall fun x ↦ ?_)
    ((hg.integrable_indicator h𝔻_meas).norm.const_mul _)
    (Filter.Eventually.of_forall fun _ ↦ ((continuous_tensorGaussianKernel s τ).comp
      (continuous_id.sub continuous_const)).smul continuous_const)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_tensorGaussianKernel_le s τ (x' - x)) (norm_nonneg _)
/-- Square-integrability on a bounded measurable domain $\mathbb{D}$ of the multivariate Gaussian
smoothing of any $\mathbf{g} \in L_1(\mathbb{D}, \mathbb{R}^t)$. -/
theorem memLp_multivarGaussianSmooth_indicator {s t : ℕ} {𝔻 : Set (Euclid s)}
    (h𝔻_meas : MeasurableSet 𝔻) (h𝔻_bdd : Bornology.IsBounded 𝔻)
    {g : Euclid s → Euclid t} (hg : IntegrableOn g 𝔻 volume) (τ : ℝ) :
    MemLp (multivarGaussianSmooth τ (Set.indicator 𝔻 g)) 2 (volume.restrict 𝔻) :=
  memLp_of_continuous_on_bounded h𝔻_meas h𝔻_bdd
    (continuous_multivarGaussianSmooth_indicator h𝔻_meas hg τ)
/-- Integrability on a bounded domain $\mathbb{D}$ of any element of
$L_2(\mathbb{D}, \mathbb{R}^t)$. -/
theorem integrableOn_of_memLp_domainL2 {s t : ℕ} {𝔻 : Set (Euclid s)}
    (h𝔻_bdd : Bornology.IsBounded 𝔻) {g : Euclid s → Euclid t}
    (hg : MemLp g 2 (volume.restrict 𝔻)) : IntegrableOn g 𝔻 volume := by
  have : IsFiniteMeasure (volume.restrict 𝔻) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact h𝔻_bdd.measure_lt_top⟩
  exact memLp_one_iff_integrable.mp (hg.mono_exponent one_le_two)
/-- Square-integrability of `salGradeFnPt` on a bounded measurable domain $\mathbb{D}$. -/
theorem memLp_salGradeFnPt {m : ℕ → ℕ} {𝔻 : Set (Euclid (m 0))}
    (h𝔻_meas : MeasurableSet 𝔻) (h𝔻_bdd : Bornology.IsBounded 𝔻)
    {σ : ℝ → ℝ} (hσ_meas : Measurable σ) (hσ_bdd : IsLocallyBoundedReal σ)
    (t : ℕ) (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ) :
    MemLp (salGradeFnPt t σ W b k) 2 (volume.restrict 𝔻) := by
  cases k with
  | zero =>
    have : IsFiniteMeasure (volume.restrict 𝔻) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact h𝔻_bdd.measure_lt_top⟩
    rw [salGradeFnPt_zero]
    exact MemLp.of_bound aestronglyMeasurable_zero 0 (Filter.Eventually.of_forall fun _ ↦ by simp)
  | succ k => rw [salGradeFnPt_succ]; exact memLp_salAtom h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k _ _

private theorem salHidden_congr_params {m : ℕ → ℕ} (σ : ℝ → ℝ)
    {W₁ W₂ : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ}
    {b₁ b₂ : ∀ k : ℕ, Euclid (m (k + 1))} (k : ℕ)
    (hW : ∀ j < k, W₁ j = W₂ j) (hb : ∀ j < k, b₁ j = b₂ j) :
    salHidden σ W₁ b₁ k = salHidden σ W₂ b₂ k := by
  induction k with
  | zero => funext x; rw [salHidden_zero, salHidden_zero]
  | succ k ih =>
    funext x; rw [salHidden_succ, salHidden_succ,
      ih (fun j hj ↦ hW j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hb j (Nat.lt_succ_of_lt hj)),
      hW k (Nat.lt_succ_self k), hb k (Nat.lt_succ_self k)]

section SmoothedSal
variable {m : ℕ → ℕ} {𝔻 : Set (Euclid (m 0))}
  (h𝔻_meas : MeasurableSet 𝔻) (h𝔻_bdd : Bornology.IsBounded 𝔻)
  {σ : ℝ → ℝ} (hσ_meas : Measurable σ) (hσ_bdd : IsLocallyBoundedReal σ)
  {t : ℕ} (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ) (b : ∀ k : ℕ, Euclid (m (k + 1)))
include h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd
/-- Smoothed grade-$k$ approximation $\mathcal{G}_\tau(\mathbf{1}_{\mathbb{D}}\mathbf{f}_k^P)$. -/
noncomputable def salSmoothedGradeFn (t : ℕ) (τ : ℝ) (k : ℕ) : DomainL2 (m 0) t 𝔻 :=
  (memLp_multivarGaussianSmooth_indicator h𝔻_meas h𝔻_bdd (integrableOn_of_memLp_domainL2 h𝔻_bdd
    (memLp_salGradeFnPt h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k)) τ).toLp _
local notation "gradeFn" => salSmoothedGradeFn h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd W b
/-- Almost-everywhere pointwise representative of `salSmoothedGradeFn`. -/
theorem coeFn_salSmoothedGradeFn (t : ℕ) (τ : ℝ) (k : ℕ) :
    ⇑(gradeFn t τ k) =ᵐ[volume.restrict 𝔻]
      multivarGaussianSmooth τ (Set.indicator 𝔻 (salGradeFnPt t σ W b k)) := by
  exact MemLp.coeFn_toLp _
/-- Grade-$0$ smoothed SAL approximation vanishes identically. -/
@[simp] theorem salSmoothedGradeFn_zero (t : ℕ) (τ : ℝ) : gradeFn t τ 0 = 0 := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_salSmoothedGradeFn h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd W b t τ 0,
    Lp.coeFn_zero (Euclid t) 2 (volume.restrict 𝔻)] with x hx h0
  rw [hx, h0, Pi.zero_apply]; simp [multivarGaussianSmooth_def, salGradeFnPt_zero]
/-- Grade-$k$ smoothed SAL residual $\mathbf{f} - \sum_{j=1}^k \mathbf{f}_{j,\tau_j}^P$. -/
noncomputable def salSmoothedOptError (f : DomainL2 (m 0) t 𝔻) (τ : ℕ → ℝ) (k : ℕ) :
    DomainL2 (m 0) t 𝔻 :=
  f - ∑ j ∈ Finset.range k, gradeFn t (τ (j + 1)) (j + 1)
local notation "optErr" => salSmoothedOptError h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd W b
/-- Definitional equation for `salSmoothedOptError`. -/
theorem salSmoothedOptError_def (f : DomainL2 (m 0) t 𝔻) (τ : ℕ → ℝ) (k : ℕ) :
    optErr f τ k = f - ∑ j ∈ Finset.range k, gradeFn t (τ (j + 1)) (j + 1) := by rfl
/-- Grade-$0$ smoothed SAL residual equals the target function $\mathbf{f}$. -/
@[simp] theorem salSmoothedOptError_zero (f : DomainL2 (m 0) t 𝔻) (τ : ℕ → ℝ) :
    optErr f τ 0 = f := by rw [salSmoothedOptError_def]; simp
/-- Recursive step for the grade-$(k + 1)$ smoothed SAL residual. -/
@[simp] theorem salSmoothedOptError_succ (f : DomainL2 (m 0) t 𝔻) (τ : ℕ → ℝ) (k : ℕ) :
    optErr f τ (k + 1) = optErr f τ k - gradeFn t (τ (k + 1)) (k + 1) := by
  rw [salSmoothedOptError_def, salSmoothedOptError_def, Finset.sum_range_succ, sub_add_eq_sub_sub]
/-- Finite-grade smoothed SAL expansion in $L_2(\mathbb{D}, \mathbb{R}^t)$. -/
theorem sal_smoothed_expansion (f : DomainL2 (m 0) t 𝔻) (τ : ℕ → ℝ) (k : ℕ) :
    f = (∑ j ∈ Finset.range k, gradeFn t (τ (j + 1)) (j + 1)) + optErr f τ k := by
  rw [salSmoothedOptError_def, add_sub_cancel]
end SmoothedSal

section SmoothedSalSeq
variable {m : ℕ → ℕ} {𝔻 : Set (Euclid (m 0))}
  (h𝔻_meas : MeasurableSet 𝔻) (h𝔻_bdd : Bornology.IsBounded 𝔻)
  {σ : ℝ → ℝ} (hσ_meas : Measurable σ) (hσ_bdd : IsLocallyBoundedReal σ)
include h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd
local notation "smErr" => salSmoothedOptError h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd
local notation "sAtom" => salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd
/-- Predicate characterizing parameter sequences generated by the smoothed SAL process. -/
def IsSmoothedSALSequence {t : ℕ} (f : DomainL2 (m 0) t 𝔻) (τ : ℕ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ) (b : ∀ k : ℕ, Euclid (m (k + 1))) :
    Prop :=
  ∀ (k : ℕ) (M : Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ) (v : Euclid (m (k + 1))),
    ‖smErr W b f τ k - sAtom t W b k (W k) (b k)‖ ^ 2 ≤
      ‖smErr W b f τ k - sAtom t W b k M v‖ ^ 2
/-- Characterization of smoothed SAL sequences (`IsSmoothedSALSequence`). -/
theorem isSmoothedSALSequence_iff {t : ℕ} (f : DomainL2 (m 0) t 𝔻) (τ : ℕ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ) (b : ∀ k : ℕ, Euclid (m (k + 1))) :
    IsSmoothedSALSequence h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f τ W b ↔
      ∀ (k : ℕ) (M : Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ) (v : Euclid (m (k + 1))),
        ‖smErr W b f τ k - sAtom t W b k (W k) (b k)‖ ^ 2 ≤
          ‖smErr W b f τ k - sAtom t W b k M v‖ ^ 2 := by rfl
private noncomputable def smoothedSALParamsAux {t : ℕ} (f : DomainL2 (m 0) t 𝔻) (τ : ℕ → ℝ) :
    (k : ℕ) → (∀ j : Fin k, Matrix (Fin (m (j.1 + 1))) (Fin (m j.1)) ℝ) ×
      (∀ j : Fin k, Euclid (m (j.1 + 1)))
  | 0 => ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
  | k + 1 =>
    let prev := smoothedSALParamsAux f τ k
    let Wprev : ∀ j : ℕ, Matrix (Fin (m (j + 1))) (Fin (m j)) ℝ :=
      fun j ↦ if hj : j < k then prev.1 ⟨j, hj⟩ else 0
    let bprev : ∀ j : ℕ, Euclid (m (j + 1)) := fun j ↦ if hj : j < k then prev.2 ⟨j, hj⟩ else 0
    let hex := exists_sal_step_minimizer h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t Wprev bprev k
      (smErr Wprev bprev f τ k)
    ⟨Fin.snoc prev.1 (Classical.choose hex),
     Fin.snoc prev.2 (Classical.choose (Classical.choose_spec hex))⟩
private theorem salSmoothedOptError_congr_params {t : ℕ} (f : DomainL2 (m 0) t 𝔻) (τ : ℕ → ℝ)
    {W₁ W₂ : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ}
    {b₁ b₂ : ∀ k : ℕ, Euclid (m (k + 1))} (k : ℕ)
    (hW : ∀ j < k, W₁ j = W₂ j) (hb : ∀ j < k, b₁ j = b₂ j) :
    smErr W₁ b₁ f τ k = smErr W₂ b₂ f τ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [salSmoothedOptError_succ, salSmoothedOptError_succ,
      ih (fun j hj ↦ hW j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hb j (Nat.lt_succ_of_lt hj))]
    congr 1; rw [Lp.ext_iff]
    filter_upwards [
      coeFn_salSmoothedGradeFn h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd W₁ b₁ t (τ (k + 1)) (k + 1),
      coeFn_salSmoothedGradeFn h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd W₂ b₂ t (τ (k + 1)) (k + 1)]
      with x hx₁ hx₂
    rw [hx₁, hx₂, show salGradeFnPt t σ W₁ b₁ (k + 1) = salGradeFnPt t σ W₂ b₂ (k + 1) by
      funext y; rw [salGradeFnPt_succ, salGradeFnPt_succ, salAtom_def, salAtom_def,
        salHidden_congr_params σ k (fun j hj ↦ hW j (Nat.lt_succ_of_lt hj))
          (fun j hj ↦ hb j (Nat.lt_succ_of_lt hj)),
        hW k (Nat.lt_succ_self k), hb k (Nat.lt_succ_self k)]]
local notation "pAux" => smoothedSALParamsAux h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd
/-- Unconditional existence of a coherent smoothed SAL sequence (`IsSmoothedSALSequence`). -/
theorem exists_smoothedSALSequence {t : ℕ} (f : DomainL2 (m 0) t 𝔻) (τ : ℕ → ℝ) :
    ∃ (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ) (b : ∀ k : ℕ, Euclid (m (k + 1))),
      IsSmoothedSALSequence h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f τ W b := by
  let W : ∀ k, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ := fun k ↦ (pAux f τ (k + 1)).1 (Fin.last k)
  let b : ∀ k : ℕ, Euclid (m (k + 1)) := fun k ↦ (pAux f τ (k + 1)).2 (Fin.last k)
  have hpref : ∀ (n k : ℕ) (hk : k < n),
      (pAux f τ n).1 ⟨k, hk⟩ = W k ∧ (pAux f τ n).2 ⟨k, hk⟩ = b k := by
    intro n; induction n with
    | zero => intro _ hk; omega
    | succ n ih =>
      intro k hk; rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · obtain ⟨hW, hb⟩ := ih k hlt; constructor
        · rw [smoothedSALParamsAux.eq_2, ← hW]; dsimp only; exact Fin.snoc_castSucc _ _ ⟨k, hlt⟩
        · rw [smoothedSALParamsAux.eq_2, ← hb]; dsimp only; exact Fin.snoc_castSucc _ _ ⟨k, hlt⟩
      · exact ⟨rfl, rfl⟩
  refine ⟨W, b, fun k M v ↦ ?_⟩
  let prev := pAux f τ k
  let Wprev : ∀ j : ℕ, Matrix (Fin (m (j + 1))) (Fin (m j)) ℝ :=
    fun j ↦ if hj : j < k then prev.1 ⟨j, hj⟩ else 0
  let bprev : ∀ j : ℕ, Euclid (m (j + 1)) := fun j ↦ if hj : j < k then prev.2 ⟨j, hj⟩ else 0
  have hpW : ∀ j < k, Wprev j = W j := fun j hj ↦ by
    simp only [Wprev, hj, ↓reduceDIte]; exact (hpref k j hj).1
  have hpb : ∀ j < k, bprev j = b j := fun j hj ↦ by
    simp only [bprev, hj, ↓reduceDIte]; exact (hpref k j hj).2
  let hex := exists_sal_step_minimizer h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t Wprev bprev k
    (smErr Wprev bprev f τ k)
  have hWk : W k = Classical.choose hex := by
    dsimp only [W]; rw [smoothedSALParamsAux.eq_2]; dsimp only; exact Fin.snoc_last _ _
  have hbk : b k = Classical.choose (Classical.choose_spec hex) := by
    dsimp only [b]; rw [smoothedSALParamsAux.eq_2]; dsimp only; exact Fin.snoc_last _ _
  have herr : smErr W b f τ k = smErr Wprev bprev f τ k :=
    (salSmoothedOptError_congr_params h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f τ k hpW hpb).symm
  have hatom : ∀ (M' : Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ) (v' : Euclid (m (k + 1))),
      sAtom t W b k M' v' = sAtom t Wprev bprev k M' v' := fun M' v' ↦ by
    rw [Lp.ext_iff]
    filter_upwards [coeFn_salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k M' v',
      coeFn_salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t Wprev bprev k M' v'] with x hx₁ hx₂
    rw [hx₁, hx₂, salAtom_def, salAtom_def, salHidden_congr_params σ k hpW hpb]
  rw [herr, hatom, hatom, hWk, hbk]; exact Classical.choose_spec (Classical.choose_spec hex) M v
end SmoothedSalSeq

/-! ### Smoothed Subspaces and Tikhonov Regularization -/

section SmoothedAtoms
variable {m : ℕ → ℕ} (𝔻 : Set (Euclid (m 0))) (t : ℕ) (τ : ℝ) (σ : ℝ → ℝ)
  (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ) (b : ∀ k : ℕ, Euclid (m (k + 1)))
/-- Smoothed hidden-layer feature map $G_{k+1,\tau}(\mathbf{x}') :=
\int_{\mathbb{D}} G_\tau(\mathbf{x}' - \mathbf{x}) \mathcal{N}_k^P(\mathbf{x})\,d\mathbf{x}$. -/
noncomputable def smoothedFeatureHidden (k : ℕ) (x' : Euclid (m 0)) : Euclid (m k) :=
  multivarGaussianSmooth τ (Set.indicator 𝔻 (salHidden σ W b k)) x'
/-- Definitional equation for `smoothedFeatureHidden`. -/
theorem smoothedFeatureHidden_def (k : ℕ) (x' : Euclid (m 0)) :
    smoothedFeatureHidden 𝔻 τ σ W b k x' =
      multivarGaussianSmooth τ (Set.indicator 𝔻 (salHidden σ W b k)) x' := by rfl
/-- Pooled smoothed atom $\mathcal{P}_{\mu_{k+1}}(\mathbf{M} G_{k+1,\tau}(\cdot) + \mathbf{v})$. -/
noncomputable def smoothedAtom (k : ℕ) (M : Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (v : Euclid (m (k + 1))) (x' : Euclid (m 0)) : Euclid t :=
  avgPoolTo t (m (k + 1)) (affineMap M v (smoothedFeatureHidden 𝔻 τ σ W b k x'))
/-- Definitional equation for `smoothedAtom`. -/
theorem smoothedAtom_def (k : ℕ) (M : Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (v : Euclid (m (k + 1))) (x' : Euclid (m 0)) :
    smoothedAtom 𝔻 t τ σ W b k M v x' =
      avgPoolTo t (m (k + 1)) (affineMap M v (smoothedFeatureHidden 𝔻 τ σ W b k x')) := by rfl
end SmoothedAtoms

section SmoothedSubspace
variable {m : ℕ → ℕ} {𝔻 : Set (Euclid (m 0))}
  (h𝔻_meas : MeasurableSet 𝔻) (h𝔻_bdd : Bornology.IsBounded 𝔻)
  {σ : ℝ → ℝ} (hσ_meas : Measurable σ) (hσ_bdd : IsLocallyBoundedReal σ)
  (t : ℕ) (τ : ℝ) (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
  (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ)
include h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd
/-- Continuity of `smoothedFeatureHidden` across $\mathbb{R}^{m_0}$. -/
theorem continuous_smoothedFeatureHidden : Continuous (smoothedFeatureHidden 𝔻 τ σ W b k) :=
  continuous_multivarGaussianSmooth_indicator h𝔻_meas (integrableOn_of_memLp_domainL2 h𝔻_bdd
    (memLp_salHidden h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd W b k)) τ
/-- Square-integrability of `smoothedAtom` on a bounded measurable domain $\mathbb{D}$. -/
theorem memLp_smoothedAtom (M : Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ) (v : Euclid (m (k + 1))) :
    MemLp (smoothedAtom 𝔻 t τ σ W b k M v) 2 (volume.restrict 𝔻) :=
  memLp_of_continuous_on_bounded h𝔻_meas h𝔻_bdd
    ((avgPoolTo t (m (k + 1))).continuous.comp ((continuous_affineMap M v).comp
      (continuous_smoothedFeatureHidden h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd τ W b k)))
/-- Element of $L_2(\mathbb{D}, \mathbb{R}^t)$ corresponding to `smoothedAtom`. -/
noncomputable def smoothedAtomLp (M : Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (v : Euclid (m (k + 1))) : DomainL2 (m 0) t 𝔻 :=
  (memLp_smoothedAtom h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t τ W b k M v).toLp _
local notation "atomLp" => smoothedAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t τ W b k
/-- Almost-everywhere pointwise representative of `smoothedAtomLp`. -/
theorem coeFn_smoothedAtomLp (M : Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (v : Euclid (m (k + 1))) : ⇑(atomLp M v) =ᵐ[volume.restrict 𝔻]
      smoothedAtom 𝔻 t τ σ W b k M v := by exact MemLp.coeFn_toLp _
local notation "coeAtom" => coeFn_smoothedAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t τ W b k
/-- Linear map sending $(\mathbf{M}, \mathbf{v})$ to the corresponding `smoothedAtomLp`. -/
noncomputable def smoothedFeatureMap :
    (Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ × Euclid (m (k + 1))) →ₗ[ℝ] DomainL2 (m 0) t 𝔻 where
  toFun p := atomLp p.1 p.2
  map_add' p q := by
    rw [Lp.ext_iff]; simp only [Prod.fst_add, Prod.snd_add]
    filter_upwards [coeAtom (p.1 + q.1) (p.2 + q.2),
      Lp.coeFn_add (atomLp p.1 p.2) (atomLp q.1 q.2),
      coeAtom p.1 p.2, coeAtom q.1 q.2] with x hx hadd hp hq
    rw [hx, hadd, Pi.add_apply, hp, hq]; simp only [smoothedAtom_def, ← map_add]
    congr 1; ext i; simp only [WithLp.ofLp_add, Pi.add_apply, affineMap_apply, Matrix.add_apply,
      add_mul, Finset.sum_add_distrib]; ring
  map_smul' c p := by
    rw [Lp.ext_iff]; simp only [Prod.smul_fst, Prod.smul_snd]
    filter_upwards [coeAtom (c • p.1) (c • p.2), Lp.coeFn_smul c (atomLp p.1 p.2),
      coeAtom p.1 p.2] with x hx hsmul hp
    rw [RingHom.id_apply, hx, hsmul, Pi.smul_apply, hp]; simp only [smoothedAtom_def, ← map_smul]
    congr 1; ext i; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, affineMap_apply,
      Matrix.smul_apply, mul_add, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Application of `smoothedFeatureMap` to a parameter pair $(\mathbf{M}, \mathbf{v})$. -/
@[simp, grind =] theorem smoothedFeatureMap_apply
    (p : Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ × Euclid (m (k + 1))) :
    smoothedFeatureMap h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t τ W b k p = atomLp p.1 p.2 := by rfl
/-- Smoothed SAL approximation subspace $\mathbb{H}_{k+1,\tau}$ spanned by smoothed atoms. -/
noncomputable def smoothedSubspace : Submodule ℝ (DomainL2 (m 0) t 𝔻) :=
  LinearMap.range (smoothedFeatureMap h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t τ W b k)
local notation "subsp" => smoothedSubspace h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t τ W b k
/-- Membership characterization for `smoothedSubspace`. -/
theorem mem_smoothedSubspace_iff (g : DomainL2 (m 0) t 𝔻) : g ∈ subsp ↔
    ∃ (M : Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ) (v : Euclid (m (k + 1))), atomLp M v = g := by
  rw [smoothedSubspace, LinearMap.mem_range]; simp only [Prod.exists, smoothedFeatureMap_apply]
/-- Every pooled smoothed atom belongs to `smoothedSubspace`. -/
theorem smoothedAtomLp_mem_smoothedSubspace (M : Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (v : Euclid (m (k + 1))) : atomLp M v ∈ subsp :=
  (mem_smoothedSubspace_iff h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t τ W b k _).mpr ⟨M, v, rfl⟩
/-- `smoothedSubspace` equals the linear span of all pooled smoothed atoms. -/
theorem smoothedSubspace_eq_span : subsp = Submodule.span ℝ (Set.range fun
    p : Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ × Euclid (m (k + 1)) ↦ atomLp p.1 p.2) := by
  rw [smoothedSubspace, LinearMap.range_eq_map, ← Submodule.span_univ, Submodule.map_span,
    Set.image_univ]; rfl
/-- Finite-dimensionality over $\mathbb{R}$ of `smoothedSubspace`. -/
instance instFiniteDimensionalSmoothedSubspace : FiniteDimensional ℝ subsp := by
  rw [smoothedSubspace]; infer_instance
/-- Existence of an orthogonal projection onto `smoothedSubspace`. -/
instance instHasOrthogonalProjectionSmoothedSubspace : Submodule.HasOrthogonalProjection subsp := by
  have : CompleteSpace subsp := (subsp).isClosed_of_finiteDimensional.completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace subsp
end SmoothedSubspace

/-- Tikhonov objective $\|\mathbf{e} - \mathbf{h}\|_2^2 + \lambda \|\mathbf{h}\|_2^2$ on $H$. -/
noncomputable def tikhonovRegObj {s t : ℕ} {𝔻 : Set (Euclid s)}
    {H : Submodule ℝ (DomainL2 s t 𝔻)} (e : DomainL2 s t 𝔻) (lam : ℝ) (h : H) : ℝ :=
  ‖e - (h : DomainL2 s t 𝔻)‖ ^ 2 + lam * ‖(h : DomainL2 s t 𝔻)‖ ^ 2
/-- Definitional equation for `tikhonovRegObj`. -/
theorem tikhonovRegObj_def {s t : ℕ} {𝔻 : Set (Euclid s)}
    {H : Submodule ℝ (DomainL2 s t 𝔻)} (e : DomainL2 s t 𝔻) (lam : ℝ) (h : H) :
    tikhonovRegObj e lam h =
      ‖e - (h : DomainL2 s t 𝔻)‖ ^ 2 + lam * ‖(h : DomainL2 s t 𝔻)‖ ^ 2 := by rfl
/-- Completion-of-squares identity for `tikhonovRegObj` when $1 + \lambda \ne 0$. -/
theorem tikhonovRegObj_eq_add_norm_sq {s t : ℕ} {𝔻 : Set (Euclid s)}
    (H : Submodule ℝ (DomainL2 s t 𝔻)) [H.HasOrthogonalProjection]
    (e : DomainL2 s t 𝔻) {lam : ℝ} (hlam : 1 + lam ≠ 0) (h : H) :
    let hStar : H := ⟨(1 / (1 + lam)) • H.starProjection e,
      H.smul_mem _ (H.starProjection_apply_mem e)⟩
    tikhonovRegObj e lam h = tikhonovRegObj e lam hStar +
      (1 + lam) * ‖(h : DomainL2 s t 𝔻) - (hStar : DomainL2 s t 𝔻)‖ ^ 2 := by
  intro hStar; let p : DomainL2 s t 𝔻 := H.starProjection e
  let hs : DomainL2 s t 𝔻 := hStar; let hc : DomainL2 s t 𝔻 := h
  let v : DomainL2 s t 𝔻 := hc - hs
  have hp_mem : p ∈ H := H.starProjection_apply_mem e
  have hortho_p : inner ℝ (e - p) (p - hs) = 0 :=
    H.starProjection_inner_eq_zero e _ (H.sub_mem hp_mem hStar.2)
  have hortho_h : inner ℝ (e - p) (p - hc) = 0 :=
    H.starProjection_inner_eq_zero e _ (H.sub_mem hp_mem h.2)
  have h1 : ‖e - hc‖ ^ 2 = ‖e - p‖ ^ 2 + ‖p - hc‖ ^ 2 := by
    rw [← sub_add_sub_cancel e p _, norm_add_sq_real, hortho_h]; ring
  have h2 : ‖e - hs‖ ^ 2 = ‖e - p‖ ^ 2 + ‖p - hs‖ ^ 2 := by
    rw [← sub_add_sub_cancel e p _, norm_add_sq_real, hortho_p]; ring
  have h3 : ‖p - hc‖ ^ 2 = ‖p - hs‖ ^ 2 - 2 * inner ℝ (p - hs) v + ‖v‖ ^ 2 := by
    rw [show p - hc = (p - hs) - v by dsimp only [v]; abel, norm_sub_sq_real]
  have h4 : ‖hc‖ ^ 2 = ‖hs‖ ^ 2 + 2 * inner ℝ hs v + ‖v‖ ^ 2 := by
    rw [show hc = hs + v by dsimp only [v]; abel, norm_add_sq_real]
  have hcross : -2 * inner ℝ (p - hs) v + lam * (2 * inner ℝ hs v) = 0 := by
    rw [show p - hs = lam • hs by
      change p - (1 / (1 + lam)) • p = lam • ((1 / (1 + lam)) • p)
      conv_lhs => arg 1; rw [← one_smul ℝ p]
      rw [smul_smul, ← sub_smul]; congr 1; rw [one_sub_div hlam, mul_one_div]; ring,
      inner_smul_left]; simp only [conj_trivial]; ring
  simp only [tikhonovRegObj_def]
  change ‖e - hc‖ ^ 2 + lam * ‖hc‖ ^ 2 = ‖e - hs‖ ^ 2 + lam * ‖hs‖ ^ 2 + (1 + lam) * ‖v‖ ^ 2
  rw [h1, h2, h3, h4]; linear_combination hcross
/-- Existence and uniqueness of the Tikhonov minimizer on $H$ for $\lambda > 0$. -/
theorem exists_unique_tikhonov_minimizer {s t : ℕ} {𝔻 : Set (Euclid s)}
    (H : Submodule ℝ (DomainL2 s t 𝔻)) [H.HasOrthogonalProjection]
    (e : DomainL2 s t 𝔻) {lam : ℝ} (hlam : 0 < lam) :
    ∃! hStar : H, ∀ h : H, tikhonovRegObj e lam hStar ≤ tikhonovRegObj e lam h := by
  have h1lam : 0 < 1 + lam := by linarith
  let hStar : H := ⟨(1 / (1 + lam)) • H.starProjection e,
    H.smul_mem _ (H.starProjection_apply_mem e)⟩
  refine ⟨hStar, fun h ↦ ?_, fun y hy ↦ ?_⟩
  · rw [tikhonovRegObj_eq_add_norm_sq H e h1lam.ne' h]
    exact le_add_of_nonneg_right (mul_nonneg h1lam.le (sq_nonneg _))
  · have hle := hy hStar
    rw [tikhonovRegObj_eq_add_norm_sq H e h1lam.ne' y] at hle
    change tikhonovRegObj e lam hStar +
        (1 + lam) * ‖(y : DomainL2 s t 𝔻) - (hStar : DomainL2 s t 𝔻)‖ ^ 2 ≤
      tikhonovRegObj e lam hStar at hle
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (le_antisymm (by linarith)
        (mul_nonneg h1lam.le (sq_nonneg _)))).resolve_left h1lam.ne'))))
/-- Formula $\mathbf{h}^* = \frac{1}{1 + \lambda} P_H \mathbf{e}$ for the Tikhonov minimizer. -/
theorem tikhonov_minimizer_eq_smul_starProjection {s t : ℕ} {𝔻 : Set (Euclid s)}
    (H : Submodule ℝ (DomainL2 s t 𝔻)) [H.HasOrthogonalProjection]
    (e : DomainL2 s t 𝔻) {lam : ℝ} (hlam : 0 < lam) (hStar : H)
    (hmin : ∀ h : H, tikhonovRegObj e lam hStar ≤ tikhonovRegObj e lam h) :
    (hStar : DomainL2 s t 𝔻) = (1 / (1 + lam)) • H.starProjection e :=
  congrArg Subtype.val ((exists_unique_tikhonov_minimizer H e hlam).unique hmin fun h ↦ by
    rw [tikhonovRegObj_eq_add_norm_sq H e (by linarith) h]
    exact le_add_of_nonneg_right (mul_nonneg (by linarith) (sq_nonneg _)))
/-- Existence and uniqueness of the $L_2$ Tikhonov minimizer on `smoothedSubspace`. -/
theorem exists_unique_smoothedSubspace_tikhonov_minimizer {m : ℕ → ℕ} {𝔻 : Set (Euclid (m 0))}
    (h𝔻_meas : MeasurableSet 𝔻) (h𝔻_bdd : Bornology.IsBounded 𝔻)
    {σ : ℝ → ℝ} (hσ_meas : Measurable σ) (hσ_bdd : IsLocallyBoundedReal σ)
    (t : ℕ) (τ : ℝ) (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ) (e : DomainL2 (m 0) t 𝔻)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃! hStar : smoothedSubspace h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t τ W b k,
      ∀ h : smoothedSubspace h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t τ W b k,
        tikhonovRegObj e lam hStar ≤ tikhonovRegObj e lam h :=
  exists_unique_tikhonov_minimizer _ e hlam

/-- General quadratic Tikhonov objective on an inner product space $\mathcal{H}$. -/
noncomputable def generalTikhonovRegObj {s t : ℕ} {𝔻 : Set (Euclid s)} {𝓗 : Type*}
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
    (ι : 𝓗 →ₗ[ℝ] DomainL2 s t 𝔻) (e : DomainL2 s t 𝔻) (lam : ℝ) (h : 𝓗) : ℝ :=
  ‖e - ι h‖ ^ 2 + lam * ‖h‖ ^ 2
/-- Definitional equation for `generalTikhonovRegObj`. -/
theorem generalTikhonovRegObj_def {s t : ℕ} {𝔻 : Set (Euclid s)} {𝓗 : Type*}
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
    (ι : 𝓗 →ₗ[ℝ] DomainL2 s t 𝔻) (e : DomainL2 s t 𝔻) (lam : ℝ) (h : 𝓗) :
    generalTikhonovRegObj ι e lam h = ‖e - ι h‖ ^ 2 + lam * ‖h‖ ^ 2 := by rfl
private lemma norm_midpoint_sq_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) : ‖(1 / 2 : ℝ) • (u + v)‖ ^ 2 =
      (1 / 2) * ‖u‖ ^ 2 + (1 / 2) * ‖v‖ ^ 2 - (1 / 4) * ‖u - v‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith [norm_add_sq_real u v, norm_sub_sq_real u v]
/-- Existence and uniqueness of the Tikhonov minimizer on finite-dimensional $\mathcal{H}$. -/
theorem exists_unique_general_tikhonov_minimizer {s t : ℕ} {𝔻 : Set (Euclid s)} {𝓗 : Type*}
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [FiniteDimensional ℝ 𝓗]
    (ι : 𝓗 →ₗ[ℝ] DomainL2 s t 𝔻) (e : DomainL2 s t 𝔻) {lam : ℝ} (hlam : 0 < lam) :
    ∃! hStar : 𝓗, ∀ h : 𝓗,
      generalTikhonovRegObj ι e lam hStar ≤ generalTikhonovRegObj ι e lam h := by
  let Φ : 𝓗 → ℝ := generalTikhonovRegObj ι e lam
  have hΦ_cont : Continuous Φ := by
    have hfun : Φ = fun h : 𝓗 ↦ ‖e - ι h‖ ^ 2 + lam * ‖h‖ ^ 2 := by
      ext h; exact generalTikhonovRegObj_def ι e lam h
    rw [hfun]; exact ((continuous_const.sub ι.continuous_of_finiteDimensional).norm.pow 2).add
      (continuous_const.mul (continuous_norm.pow 2))
  let R : ℝ := ‖e‖ / Real.sqrt lam + 1
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have h0_mem : (0 : 𝓗) ∈ Metric.closedBall (0 : 𝓗) R := Metric.mem_closedBall_self hR_pos.le
  obtain ⟨hStar, _, hStar_min⟩ :=
    (isCompact_closedBall (0 : 𝓗) R).exists_isMinOn ⟨0, h0_mem⟩ hΦ_cont.continuousOn
  have hStar_le : Φ hStar ≤ ‖e‖ ^ 2 :=
    (by simp [Φ, generalTikhonovRegObj_def] : Φ 0 = ‖e‖ ^ 2) ▸ hStar_min h0_mem
  have hglobal : ∀ h : 𝓗, Φ hStar ≤ Φ h := fun h ↦ by
    by_cases hh : h ∈ Metric.closedBall (0 : 𝓗) R
    · exact hStar_min hh
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hh
      have he_lt : ‖e‖ < R * Real.sqrt lam :=
        (div_lt_iff₀ (Real.sqrt_pos.mpr hlam)).mp (by dsimp only [R]; linarith)
      have he_sq : ‖e‖ ^ 2 ≤ lam * R ^ 2 := by
        have hsq := sq_le_sq' (by linarith [norm_nonneg e]) he_lt.le
        rwa [mul_pow, Real.sq_sqrt hlam.le, mul_comm] at hsq
      calc Φ hStar ≤ ‖e‖ ^ 2 := hStar_le
        _ ≤ lam * R ^ 2 := he_sq
        _ ≤ lam * ‖h‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [norm_nonneg h]) hh.le) hlam.le
        _ ≤ ‖e - ι h‖ ^ 2 + lam * ‖h‖ ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
        _ = Φ h := (generalTikhonovRegObj_def ι e lam h).symm
  refine ⟨hStar, hglobal, fun y hy ↦ ?_⟩
  let mid : 𝓗 := (1 / 2 : ℝ) • (y + hStar)
  have hmid_im : e - ι mid = (1 / 2 : ℝ) • ((e - ι y) + (e - ι hStar)) := by
    dsimp only [mid]; rw [map_smul, map_add]; module
  have h1 := norm_midpoint_sq_eq (e - ι y) (e - ι hStar); rw [← hmid_im] at h1
  have h2 := norm_midpoint_sq_eq y hStar
  have hΦ_mid : Φ mid ≤ (1 / 2) * Φ y + (1 / 2) * Φ hStar - (lam / 4) * ‖y - hStar‖ ^ 2 := by
    simp only [Φ, generalTikhonovRegObj_def]; rw [h1, h2]
    nlinarith [sq_nonneg ‖(e - ι y) - (e - ι hStar)‖]
  have hy_eq : Φ y = Φ hStar := le_antisymm (hy hStar) (hglobal y)
  have hdiff_nonpos : (lam / 4) * ‖y - hStar‖ ^ 2 ≤ 0 := by linarith [hglobal mid]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hdiff_nonpos (by positivity)) (sq_nonneg _))))

/-! ### Optimal Linear Combinations of Activation Functions -/

/-- Linear combination $\sigma_\alpha(z) := \sum_{j=1}^L \alpha_j \sigma_j(z)$ of activations. -/
noncomputable def combinedAct {L : ℕ} (σs : Fin L → ℝ → ℝ) (α : Euclid L) (z : ℝ) : ℝ :=
  ∑ j : Fin L, α.ofLp j * σs j z
/-- Definitional equation for `combinedAct`. -/
theorem combinedAct_def {L : ℕ} (σs : Fin L → ℝ → ℝ) (α : Euclid L) (z : ℝ) :
    combinedAct σs α z = ∑ j : Fin L, α.ofLp j * σs j z := by rfl
/-- Continuity of `combinedAct` when each $\sigma_j$ is continuous. -/
theorem continuous_combinedAct {L : ℕ} {σs : Fin L → ℝ → ℝ}
    (hσs : ∀ j : Fin L, Continuous (σs j)) (α : Euclid L) : Continuous (combinedAct σs α) := by
  unfold combinedAct
  suffices ∀ s : Finset (Fin L), Continuous fun z : ℝ ↦ ∑ j ∈ s, α.ofLp j * σs j z from this _
  intro s; induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert j s hj ih => simp_rw [Finset.sum_insert hj]; exact (continuous_const.mul (hσs j)).add ih
/-- Borel measurability of `combinedAct` when each $\sigma_j$ is Borel measurable. -/
theorem measurable_combinedAct {L : ℕ} {σs : Fin L → ℝ → ℝ}
    (hσs : ∀ j : Fin L, Measurable (σs j)) (α : Euclid L) : Measurable (combinedAct σs α) := by
  unfold combinedAct; exact Finset.measurable_sum _ fun j _ ↦ (hσs j).const_mul _
/-- Preservation of local boundedness under linear combinations of scalar activations. -/
theorem isLocallyBoundedReal_combinedAct {L : ℕ} {σs : Fin L → ℝ → ℝ}
    (hσs : ∀ j : Fin L, IsLocallyBoundedReal (σs j)) (α : Euclid L) :
    IsLocallyBoundedReal (combinedAct σs α) := by
  rw [isLocallyBoundedReal_iff]; intro R
  choose M hM using fun j : Fin L ↦ isLocallyBoundedReal_iff.mp (hσs j) R
  refine ⟨∑ j : Fin L, |α.ofLp j| * max (M j) 0, ?_⟩
  rintro _ ⟨z, hz, rfl⟩; unfold combinedAct
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left
    ((hM j ⟨z, hz, rfl⟩).trans (le_max_left _ _)) (abs_nonneg _)

section ActComboAtoms
variable {m : ℕ → ℕ} {L : ℕ} (t : ℕ) (σ : ℝ → ℝ) (σs : Fin L → ℝ → ℝ)
  (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ) (b : ∀ k : ℕ, Euclid (m (k + 1)))
/-- Pooled activation-combination atom parameterized by $\alpha \in \mathbb{R}^L$. -/
noncomputable def actComboAtom (k : ℕ) (α : Euclid L) (x : Euclid (m 0)) : Euclid t :=
  avgPoolTo t (m (k + 1)) (vecAct (combinedAct σs α) (affineMap (W k) (b k) (salHidden σ W b k x)))
/-- Definitional equation for `actComboAtom`. -/
theorem actComboAtom_def (k : ℕ) (α : Euclid L) (x : Euclid (m 0)) :
    actComboAtom t σ σs W b k α x = avgPoolTo t (m (k + 1))
      (vecAct (combinedAct σs α) (affineMap (W k) (b k) (salHidden σ W b k x))) := by rfl
/-- Linearity of pooled activation combinations with respect to the coefficient vector $\alpha$. -/
theorem actComboAtom_eq_sum (k : ℕ) (α : Euclid L) (x : Euclid (m 0)) :
    actComboAtom t σ σs W b k α x = ∑ j : Fin L, α.ofLp j • avgPoolTo t (m (k + 1))
      (vecAct (σs j) (affineMap (W k) (b k) (salHidden σ W b k x))) := by
  rw [actComboAtom_def]
  have hvec : ∀ z : Euclid (m (k + 1)),
      vecAct (combinedAct σs α) z = ∑ j : Fin L, α.ofLp j • vecAct (σs j) z := by
    intro z; ext i; simp [vecAct_apply, combinedAct_def]
  rw [hvec, map_sum]; exact Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
end ActComboAtoms

section ActComboLp
variable {m : ℕ → ℕ} {𝔻 : Set (Euclid (m 0))}
  (h𝔻_meas : MeasurableSet 𝔻) (h𝔻_bdd : Bornology.IsBounded 𝔻)
  {σ : ℝ → ℝ} (hσ_meas : Measurable σ) (hσ_bdd : IsLocallyBoundedReal σ)
  {L : ℕ} {σs : Fin L → ℝ → ℝ}
  (hσs_meas : ∀ j : Fin L, Measurable (σs j)) (hσs_bdd : ∀ j : Fin L, IsLocallyBoundedReal (σs j))
  (t : ℕ) (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
  (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ)
include h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd hσs_meas hσs_bdd
/-- Square-integrability of `actComboAtom` on a bounded measurable domain $\mathbb{D}$. -/
theorem memLp_actComboAtom (α : Euclid L) :
    MemLp (actComboAtom t σ σs W b k α) 2 (volume.restrict 𝔻) := by
  obtain ⟨Ck, _, hCk⟩ := exists_bound_salHidden_on h𝔻_bdd hσ_bdd W b k
  let R : ℝ := (∑ i : Fin (m (k + 1)), ∑ j : Fin (m k), |W k i j|) * Ck + ‖b k‖
  obtain ⟨M₀, hM₀⟩ :=
    isLocallyBoundedReal_iff.mp (isLocallyBoundedReal_combinedAct hσs_bdd α) R
  let M : ℝ := max M₀ 0
  have hmeas : Measurable (actComboAtom t σ σs W b k α) :=
    (avgPoolTo t (m (k + 1))).continuous.measurable.comp
      ((measurable_vecAct (measurable_combinedAct hσs_meas α) _).comp
        ((measurable_affineMap (W k) (b k)).comp (measurable_salHidden hσ_meas W b k)))
  refine memLp_domainL2_of_bounded_measurable h𝔻_meas h𝔻_bdd hmeas
    (C := ‖avgPoolTo t (m (k + 1))‖ * (Real.sqrt (m (k + 1)) * M)) fun x hx ↦ ?_
  rw [actComboAtom_def]
  refine ((avgPoolTo t (m (k + 1))).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_vecAct_le_of_coord_bound (le_max_right M₀ 0) fun i ↦ ?_)
      (norm_nonneg _))
  have haff : ‖affineMap (W k) (b k) (salHidden σ W b k x)‖ ≤ R :=
    (norm_affineMap_le (W k) (b k) _).trans (add_le_add_left (mul_le_mul_of_nonneg_left (hCk x hx)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) _)
  have hcoord : |(affineMap (W k) (b k) (salHidden σ W b k x)).ofLp i| ≤ R :=
    le_trans (by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ i) haff
  exact (hM₀ ⟨_, abs_le.mp hcoord, rfl⟩).trans (le_max_left M₀ 0)
/-- Element of $L_2(\mathbb{D}, \mathbb{R}^t)$ corresponding to `actComboAtom`. -/
noncomputable def actComboAtomLp (α : Euclid L) : DomainL2 (m 0) t 𝔻 :=
  (memLp_actComboAtom h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd hσs_meas hσs_bdd t W b k α).toLp _
local notation "comboLp" => actComboAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd hσs_meas hσs_bdd t W b k
/-- Almost-everywhere pointwise representative of `actComboAtomLp`. -/
theorem coeFn_actComboAtomLp (α : Euclid L) :
    ⇑(comboLp α) =ᵐ[volume.restrict 𝔻] actComboAtom t σ σs W b k α := by exact MemLp.coeFn_toLp _
local notation "coeCombo" =>
  coeFn_actComboAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd hσs_meas hσs_bdd t W b k
/-- Linear parameterization map sending $\alpha \in \mathbb{R}^L$ to `actComboAtomLp`. -/
noncomputable def actComboFeatureMap : Euclid L →ₗ[ℝ] DomainL2 (m 0) t 𝔻 where
  toFun α := comboLp α
  map_add' α β := by
    rw [Lp.ext_iff]
    filter_upwards [coeCombo (α + β), Lp.coeFn_add (comboLp α) (comboLp β),
      coeCombo α, coeCombo β] with x hx hadd hα hβ
    rw [hx, hadd, Pi.add_apply, hα, hβ]
    simp only [actComboAtom_eq_sum, WithLp.ofLp_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c α := by
    rw [Lp.ext_iff]
    filter_upwards [coeCombo (c • α), Lp.coeFn_smul c (comboLp α), coeCombo α] with x hx hsmul hα
    rw [RingHom.id_apply, hx, hsmul, Pi.smul_apply, hα]
    simp only [actComboAtom_eq_sum, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
      Finset.smul_sum]
/-- Application of `actComboFeatureMap` to activation weights $\alpha$. -/
@[simp, grind =] theorem actComboFeatureMap_apply (α : Euclid L) :
    actComboFeatureMap h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd hσs_meas hσs_bdd t W b k α = comboLp α := by
  rfl
/-- Subspace of $L_2(\mathbb{D}, \mathbb{R}^t)$ spanned by pooled activation combinations. -/
noncomputable def actComboSubspace : Submodule ℝ (DomainL2 (m 0) t 𝔻) :=
  LinearMap.range (actComboFeatureMap h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd hσs_meas hσs_bdd t W b k)
local notation "comboSub" =>
  actComboSubspace h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd hσs_meas hσs_bdd t W b k
/-- Membership characterization for `actComboSubspace`. -/
theorem mem_actComboSubspace_iff (g : DomainL2 (m 0) t 𝔻) :
    g ∈ comboSub ↔ ∃ α : Euclid L, comboLp α = g := by
  rw [actComboSubspace, LinearMap.mem_range]; simp only [actComboFeatureMap_apply]
/-- Every pooled activation-combination atom belongs to `actComboSubspace`. -/
theorem actComboAtomLp_mem_actComboSubspace (α : Euclid L) : comboLp α ∈ comboSub :=
  (mem_actComboSubspace_iff h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd hσs_meas hσs_bdd t W b k _).mpr ⟨α, rfl⟩
/-- `actComboSubspace` equals the linear span of all pooled activation-combination atoms. -/
theorem actComboSubspace_eq_span : comboSub = Submodule.span ℝ (Set.range comboLp) := by
  rw [actComboSubspace, LinearMap.range_eq_map, ← Submodule.span_univ, Submodule.map_span,
    Set.image_univ]; rfl
/-- Finite-dimensionality over $\mathbb{R}$ of `actComboSubspace`. -/
instance instFiniteDimensionalActComboSubspace : FiniteDimensional ℝ comboSub := by
  rw [actComboSubspace]; infer_instance
/-- Existence of an orthogonal projection onto `actComboSubspace`. -/
instance instHasOrthogonalProjectionActComboSubspace :
    Submodule.HasOrthogonalProjection comboSub := by
  have : CompleteSpace comboSub := (comboSub).isClosed_of_finiteDimensional.completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace comboSub
/-- Orthogonality characterization of optimal activation-combination weights $\alpha^*$. -/
theorem optimal_activation_combo_inner_eq_zero (e : DomainL2 (m 0) t 𝔻) (αStar : Euclid L) :
    (∀ α : Euclid L, ‖e - comboLp αStar‖ ^ 2 ≤ ‖e - comboLp α‖ ^ 2) ↔
      ∀ α : Euclid L, inner ℝ (e - comboLp αStar) (comboLp α) = 0 := by
  let fmap := actComboFeatureMap h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd hσs_meas hσs_bdd t W b k
  constructor
  · intro hmin α; by_cases hwn : ‖fmap α‖ = 0
    · change inner ℝ (e - fmap αStar) (fmap α) = 0; rw [norm_eq_zero.mp hwn, inner_zero_right]
    · have hwn_pos : 0 < ‖fmap α‖ ^ 2 :=
        sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hwn))
      let c : ℝ := inner ℝ (e - fmap αStar) (fmap α) / ‖fmap α‖ ^ 2
      have hstep : ‖e - fmap αStar‖ ^ 2 ≤ ‖(e - fmap αStar) - c • fmap α‖ ^ 2 := by
        rw [← sub_add_eq_sub_sub, ← map_smul, ← map_add]; exact hmin (αStar + c • α)
      rw [norm_sub_sq_real (e - fmap αStar) (c • fmap α), inner_smul_right, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs] at hstep
      have hcalc : c * inner ℝ (e - fmap αStar) (fmap α) =
          (inner ℝ (e - fmap αStar) (fmap α)) ^ 2 / ‖fmap α‖ ^ 2 := by simp only [c]; ring
      have hcalc2 : c ^ 2 * ‖fmap α‖ ^ 2 =
          (inner ℝ (e - fmap αStar) (fmap α)) ^ 2 / ‖fmap α‖ ^ 2 := by
        simp only [c]; field_simp [hwn_pos.ne']
      have hsq_le : (inner ℝ (e - fmap αStar) (fmap α)) ^ 2 / ‖fmap α‖ ^ 2 ≤ 0 := by linarith
      have hmul := mul_nonpos_of_nonpos_of_nonneg hsq_le hwn_pos.le
      rw [div_mul_cancel₀ _ hwn_pos.ne'] at hmul
      exact sq_eq_zero_iff.mp (le_antisymm hmul (sq_nonneg _))
  · intro hortho α
    have hortho' : inner ℝ (e - fmap αStar) (fmap αStar - fmap α) = 0 := by
      rw [← map_sub fmap αStar α]; exact hortho (αStar - α)
    change ‖e - fmap αStar‖ ^ 2 ≤ ‖e - fmap α‖ ^ 2
    rw [(sub_add_sub_cancel e (fmap αStar) (fmap α)).symm, norm_add_sq_real, hortho']
    nlinarith [norm_nonneg (fmap αStar - fmap α)]
/-- Unconditional existence of optimal activation-combination coefficients $\alpha^*$. -/
theorem exists_optimal_activation_combo (e : DomainL2 (m 0) t 𝔻) :
    ∃ αStar : Euclid L, ∀ α : Euclid L, ‖e - comboLp αStar‖ ^ 2 ≤ ‖e - comboLp α‖ ^ 2 := by
  obtain ⟨αStar, hα⟩ := (mem_actComboSubspace_iff h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd hσs_meas hσs_bdd
    t W b k ((comboSub).starProjection e)).mp ((comboSub).starProjection_apply_mem e)
  refine ⟨αStar, (optimal_activation_combo_inner_eq_zero h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd hσs_meas
    hσs_bdd t W b k e αStar).mpr fun α ↦ ?_⟩
  rw [hα]; exact (comboSub).starProjection_inner_eq_zero e _
    (actComboAtomLp_mem_actComboSubspace h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd hσs_meas hσs_bdd t W b k α)
end ActComboLp

section OptimalAct
variable {m : ℕ → ℕ} {t L : ℕ} (f : Euclid (m 0) → Euclid t) (σ : ℝ → ℝ) (σs : Fin L → ℝ → ℝ)
  (αStar : Euclid L) (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
  (b : ∀ k : ℕ, Euclid (m (k + 1)))
/-- Updated SAL hidden layer using the optimal activation combination $\sigma_{\alpha^*}$. -/
noncomputable def salOptimalActHidden (k : ℕ) (x : Euclid (m 0)) : Euclid (m (k + 1)) :=
  vecAct (combinedAct σs αStar) (affineMap (W k) (b k) (salHidden σ W b k x))
/-- Definitional equation for `salOptimalActHidden`. -/
theorem salOptimalActHidden_def (k : ℕ) (x : Euclid (m 0)) :
    salOptimalActHidden σ σs αStar W b k x =
      vecAct (combinedAct σs αStar) (affineMap (W k) (b k) (salHidden σ W b k x)) := by rfl
/-- Updated grade-$(k + 2)$ pooled residual using `salOptimalActHidden`. -/
noncomputable def salOptimalActPoolErr (k : ℕ)
    (Wnext : Matrix (Fin (m (k + 2))) (Fin (m (k + 1))) ℝ)
    (bnext : Euclid (m (k + 2))) (x : Euclid (m 0)) : Euclid t :=
  salOptErrorPt f σ W b (k + 1) x - avgPoolTo t (m (k + 2))
    (affineMap Wnext bnext (salOptimalActHidden σ σs αStar W b k x))
/-- Definitional equation for `salOptimalActPoolErr`. -/
theorem salOptimalActPoolErr_def (k : ℕ) (Wnext : Matrix (Fin (m (k + 2))) (Fin (m (k + 1))) ℝ)
    (bnext : Euclid (m (k + 2))) (x : Euclid (m 0)) :
    salOptimalActPoolErr f σ σs αStar W b k Wnext bnext x = salOptErrorPt f σ W b (k + 1) x -
      avgPoolTo t (m (k + 2)) (affineMap Wnext bnext (salOptimalActHidden σ σs αStar W b k x)) := by
  rfl
end OptimalAct

/-- Non-degenerate existence witness for `IsSmoothedSALSequence` on $[0, 1] \subseteq \mathbb{R}^1$
with widths $m_k = 1$, activation $\sigma(z) = z^2$, smoothing scales $\tau_k = 1 > 0$, and
nonzero constant target $\mathbf{f} \equiv 1$. -/
theorem smoothedSALSequence_nondegenerate_witness :
    let m : ℕ → ℕ := fun _ ↦ 1
    let 𝔻 : Set (Euclid (m 0)) := {x : Euclid 1 | x.ofLp 0 ∈ Set.Icc (0 : ℝ) 1}
    let σ : ℝ → ℝ := fun z : ℝ ↦ z ^ 2
    let τ : ℕ → ℝ := fun _ : ℕ ↦ (1 : ℝ)
    ∃ (h𝔻_meas : MeasurableSet 𝔻) (h𝔻_bdd : Bornology.IsBounded 𝔻)
      (hσ_meas : Measurable σ) (hσ_bdd : IsLocallyBoundedReal σ)
      (f : DomainL2 1 1 𝔻)
      (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
      (b : ∀ k : ℕ, Euclid (m (k + 1))),
      f ≠ 0 ∧ (∀ k : ℕ, 0 < τ k) ∧
        IsSmoothedSALSequence h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f τ W b := by
  intro m 𝔻 σ τ
  have h𝔻_meas : MeasurableSet 𝔻 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable isClosed_Icc.measurableSet
  have h𝔻_bdd : Bornology.IsBounded 𝔻 := by
    refine (Metric.isBounded_closedBall (x := (0 : Euclid 1)) (r := 1)).subset fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one,
      Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
    exact abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  have hσ_meas : Measurable σ := (continuous_pow 2 : Continuous fun z : ℝ ↦ z ^ 2).measurable
  have hσ_bdd : IsLocallyBoundedReal σ :=
    Continuous.isLocallyBoundedReal (continuous_pow 2 : Continuous fun z : ℝ ↦ z ^ 2)
  have hf₀_memLp : MemLp (fun _ : Euclid 1 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) 2
      (volume.restrict 𝔻) :=
    memLp_domainL2_of_bounded_measurable h𝔻_meas h𝔻_bdd continuous_const.measurable
      (C := 1) fun _ _ ↦ by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, norm_one, one_pow, Real.sqrt_one]
  let f : DomainL2 1 1 𝔻 := hf₀_memLp.toLp _
  have hf_ne : f ≠ 0 := by
    intro h0
    have hint0 : ∫ x in 𝔻, ((f : Euclid 1 → Euclid 1) x).ofLp 0 = 0 := by
      rw [h0]
      have hz : (fun x : Euclid 1 ↦ (((0 : DomainL2 1 1 𝔻) : Euclid 1 → Euclid 1) x).ofLp 0)
          =ᵐ[volume.restrict 𝔻] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Lp.coeFn_zero (Euclid 1) 2 (volume.restrict 𝔻)] with x hx
        rw [hx]; simp
      rw [integral_congr_ae hz, setIntegral_const, smul_zero]
    have hvol : volume 𝔻 = 1 := by
      have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
        (Fin 1)).symm.measure_preimage h𝔻_meas.nullMeasurableSet
      rw [MeasurableEquiv.symm_symm, show (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)) ⁻¹' 𝔻 =
        Set.univ.pi (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1) by
          ext y; simp [𝔻, Pi.le_def]] at hmp
      rw [← hmp, volume_pi_pi]; simp
    have hint1 : ∫ x in 𝔻, ((f : Euclid 1 → Euclid 1) x).ofLp 0 = 1 := by
      have hae : (fun x : Euclid 1 ↦ ((f : Euclid 1 → Euclid 1) x).ofLp 0) =ᵐ[
          volume.restrict 𝔻] fun _ : Euclid 1 ↦ (1 : ℝ) := by
        filter_upwards [MemLp.coeFn_toLp hf₀_memLp] with x hx
        rw [hx]
      rw [integral_congr_ae hae, setIntegral_const, measureReal_def, hvol,
        ENNReal.toReal_one, smul_eq_mul, mul_one]
    linarith
  obtain ⟨W, b, hsal⟩ := exists_smoothedSALSequence h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f τ
  exact ⟨h𝔻_meas, h𝔻_bdd, hσ_meas, hσ_bdd, f, W, b, hf_ne, fun _ ↦ zero_lt_one, hsal⟩

end Papers.arxiv_2305_07996
