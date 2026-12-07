module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Khanduri, Chengyin Li, Rafi Ibn
   Sultan, Yao Qiang, Joerg Kliewer, Dongxiao Zhu, "FedDRO: Federated Compositional Optimization
   for Distributionally Robust Learning", arXiv:2311.12652 (v1),
   https://arxiv.org/abs/2311.12652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Papers.arxiv_2311_12652.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Compositional Smoothness, Variance, Heterogeneity, and Complexity Definitions

This module formalizes the Lipschitzness, smoothness, unbiasedness/bounded-variance, and
bounded-heterogeneity assumptions, Lemma 3.1 establishing $L_\Phi$-Lipschitz smoothness of the
federated composite objective $\Phi$, the quadratic smooth descent and growth bounds, and the
$\epsilon$-stationarity, sample complexity, and communication complexity definitions from Section 3
of arXiv:2311.12652v1 under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_12652.IsLipschitzSmoothScalar`, `IsLipschitzSmoothVec`, `IsLipschitzFun`,
  `IsMeanSquaredLipschitz`: deterministic and mean-squared Lipschitz and smoothness predicates.
* `Papers.arxiv_2311_12652.LipAssump`, `StochLipAssump`, `StochLipAssump.toLipAssump`,
  `BoundedVarAssump`, `BoundedHeteroAssump`: Assumptions 1–3 and the Jensen bridge from
  mean-squared Lipschitzness to deterministic Lipschitzness.
* `Papers.arxiv_2311_12652.phiSmoothConst`, `isLipschitzSmoothScalar_fedCompositeObj`,
  `IsLipschitzSmoothScalar.sub_le_inner_gradient_add_half_mul_norm_sq`,
  `IsLipschitzSmoothScalar.norm_le_quad`: composite smoothness Lemma 3.1 and descent/growth bounds.
* `Papers.arxiv_2311_12652.IsEpsStationaryPoint`, `totalSampleComplexity`,
  `clientSampleComplexity`, `commRounds`: stationarity and complexity definitions.

## Source correspondence

* Section 3, Definition 3.1: `IsLipschitzSmoothScalar`,
  `IsLipschitzSmoothVec`, `IsLipschitzFun`, `IsMeanSquaredLipschitz`
* Section 3, Assumptions 1–3: `LipAssump`, `StochLipAssump`, `StochLipAssump.toLipAssump`,
  `BoundedVarAssump`, `BoundedHeteroAssump`
* Section 3, Lemma 3.1: `phiSmoothConst`, `phiSmoothConst_pos`,
  `isLipschitzSmoothScalar_fedCompositeObj`
* Section 3, Definitions 3.2–3.3:
  `IsEpsStationaryPoint`, `totalSampleComplexity`, `clientSampleComplexity`, `commRounds`

## Formalization Notes

None in this module.
-/

public section

open MeasureTheory
open scoped BigOperators Gradient InnerProductSpace

namespace Papers.arxiv_2311_12652

/-! ## Section 1: Lipschitzness, Smoothness, Variance, and Heterogeneity Assumptions -/

/-- A differentiable scalar function $\Phi : \mathbb{R}^d \to \mathbb{R}$ is $L$-Lipschitz smooth if
$L > 0$ and $\|\nabla \Phi(x_1) - \nabla \Phi(x_2)\| \le L \|x_1 - x_2\|$ for all $x_1, x_2$. -/
@[expose] def IsLipschitzSmoothScalar {d : ℕ} (Φ : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) : Prop :=
  Differentiable ℝ Φ ∧ 0 < L ∧
    ∀ x₁ x₂ : EuclideanSpace ℝ (Fin d), ‖gradient Φ x₁ - gradient Φ x₂‖ ≤ L * ‖x₁ - x₂‖

/-- Continuity of the gradient of an $L$-Lipschitz smooth scalar function. -/
theorem IsLipschitzSmoothScalar.continuous_gradient {d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hΦ : IsLipschitzSmoothScalar Φ L) :
    Continuous (gradient Φ) :=
  (LipschitzWith.of_dist_le' fun x₁ x₂ ↦ by
    simpa [dist_eq_norm] using hΦ.2.2 x₁ x₂).continuous

/-- Continuity of an $L$-Lipschitz smooth scalar function. -/
theorem IsLipschitzSmoothScalar.continuous {d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hΦ : IsLipschitzSmoothScalar Φ L) :
    Continuous Φ :=
  hΦ.1.continuous

/-- A differentiable vector-valued function $g : \mathbb{R}^d \to \mathbb{R}^{d_g}$ is $L$-Lipschitz
smooth if $L > 0$ and $\|(\mathrm{D}g(x_1))^\dagger - (\mathrm{D}g(x_2))^\dagger\| \le
L \|x_1 - x_2\|$ for all $x_1, x_2$. -/
@[expose] def IsLipschitzSmoothVec {d d_g : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g)) (L : ℝ) : Prop :=
  Differentiable ℝ g ∧ 0 < L ∧
    ∀ x₁ x₂ : EuclideanSpace ℝ (Fin d),
      ‖adjointJacobian g x₁ - adjointJacobian g x₂‖ ≤ L * ‖x₁ - x₂‖

/-- Continuity of the adjoint Jacobian of an $L$-Lipschitz smooth vector-valued function. -/
theorem IsLipschitzSmoothVec.continuous_adjointJacobian {d d_g : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g)} {L : ℝ}
    (hg : IsLipschitzSmoothVec g L) : Continuous (adjointJacobian g) :=
  (LipschitzWith.of_dist_le' fun x₁ x₂ ↦ by
    simpa [dist_eq_norm] using hg.2.2 x₁ x₂).continuous

/-- A mapping $\Phi : E \to F$ between seminormed groups is $B$-Lipschitz if $B > 0$ and
$\|\Phi(x_1) - \Phi(x_2)\| \le B \|x_1 - x_2\|$ for all $x_1, x_2$. -/
@[expose] def IsLipschitzFun {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (Φ : E → F) (B : ℝ) : Prop :=
  0 < B ∧ ∀ x₁ x₂ : E, ‖Φ x₁ - Φ x₂‖ ≤ B * ‖x₁ - x₂‖

/-- Continuity of a $B$-Lipschitz function. -/
theorem IsLipschitzFun.continuous {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {Φ : E → F} {B : ℝ} (hΦ : IsLipschitzFun Φ B) : Continuous Φ :=
  (LipschitzWith.of_dist_le' fun x₁ x₂ ↦ by
    simpa [dist_eq_norm] using hΦ.2 x₁ x₂).continuous

/-- Composition of a $B_f$-Lipschitz function with a $B_g$-Lipschitz function is
$(B_f B_g)$-Lipschitz. -/
theorem IsLipschitzFun.comp {E F G : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]
    {f : F → G} {g : E → F} {B_f B_g : ℝ}
    (hf : IsLipschitzFun f B_f) (hg : IsLipschitzFun g B_g) :
    IsLipschitzFun (f ∘ g) (B_f * B_g) := by
  refine ⟨mul_pos hf.1 hg.1, fun x₁ x₂ ↦ ?_⟩
  calc
    ‖f (g x₁) - f (g x₂)‖ ≤ B_f * ‖g x₁ - g x₂‖ := hf.2 (g x₁) (g x₂)
    _ ≤ B_f * (B_g * ‖x₁ - x₂‖) := mul_le_mul_of_nonneg_left (hg.2 x₁ x₂) hf.1.le
    _ = B_f * B_g * ‖x₁ - x₂‖ := by ring

/-- A stochastic mapping $\Phi : E \to \Omega \to F$ on a measure space $(\Omega, \mu)$ is
$B$-mean-squared Lipschitz if $B > 0$, $\|\Phi(x_1; \cdot) - \Phi(x_2; \cdot)\|^2$ is
$\mu$-integrable, and
$\int_\Omega \|\Phi(x_1; \omega) - \Phi(x_2; \omega)\|^2 \,\mathrm{d}\mu(\omega) \le
B^2 \|x_1 - x_2\|^2$ for all $x_1, x_2$. -/
@[expose] def IsMeanSquaredLipschitz {Ω E F : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (μ : Measure Ω) (Φ : E → Ω → F) (B : ℝ) : Prop :=
  0 < B ∧
    (∀ x₁ x₂ : E, Integrable (fun ω ↦ ‖Φ x₁ ω - Φ x₂ ω‖ ^ 2) μ) ∧
    ∀ x₁ x₂ : E, (∫ ω, ‖Φ x₁ ω - Φ x₂ ω‖ ^ 2 ∂μ) ≤ B ^ 2 * ‖x₁ - x₂‖ ^ 2

/-- Any deterministic function $\Phi : E \to F$ satisfying `IsLipschitzFun Φ B` induces a
$B$-mean-squared Lipschitz constant-sample function on any probability space $(\Omega, \mu)$. -/
theorem IsLipschitzFun.isMeanSquaredLipschitz_const {Ω E F : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Φ : E → F} {B : ℝ} (hΦ : IsLipschitzFun Φ B) :
    IsMeanSquaredLipschitz μ (fun x _ ↦ Φ x) B := by
  refine ⟨hΦ.1, fun _ _ ↦ integrable_const _, fun x₁ x₂ ↦ ?_⟩
  rw [integral_const, probReal_univ, one_smul, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hΦ.2 x₁ x₂) 2

/-- Deterministic Lipschitz and smoothness assumption bundle on $h_k$, $f$, and $g_k$. -/
structure LipAssump {K d d_g : ℕ}
    (h : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d_g) → ℝ)
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))
    (L_f L_h L_g B_f B_g : ℝ) : Prop where
  /-- Outer function $f$ is $L_f$-Lipschitz smooth. -/
  smooth_f : IsLipschitzSmoothScalar f L_f
  /-- Each local non-compositional function $h_k$ is $L_h$-Lipschitz smooth. -/
  smooth_h : ∀ k : Fin K, IsLipschitzSmoothScalar (h k) L_h
  /-- Each local inner embedding $g_k$ is $L_g$-Lipschitz smooth. -/
  smooth_g : ∀ k : Fin K, IsLipschitzSmoothVec (g k) L_g
  /-- Outer function $f$ is $B_f$-Lipschitz. -/
  lip_f : IsLipschitzFun f B_f
  /-- Each local inner embedding $g_k$ is $B_g$-Lipschitz. -/
  lip_g : ∀ k : Fin K, IsLipschitzFun (g k) B_g

/-- Stochastic Lipschitz and smoothness assumption (Assumption 1 of the source paper): $f$, $h_k$,
and $g_k$ are Lipschitz smooth, $f$ is $B_f$-Lipschitz, and the stochastic inner mappings
$g_k(\cdot; \zeta_k)$ are $B_g$-mean-squared Lipschitz. -/
structure StochLipAssump {K d d_g : ℕ} {Ω_g : Type*} [MeasurableSpace Ω_g]
    (μ_g : Fin K → Measure Ω_g)
    (h : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d_g) → ℝ)
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))
    (gStoch : Fin K → EuclideanSpace ℝ (Fin d) → Ω_g → EuclideanSpace ℝ (Fin d_g))
    (L_f L_h L_g B_f B_g : ℝ) : Prop where
  /-- Outer function $f$ is $L_f$-Lipschitz smooth. -/
  smooth_f : IsLipschitzSmoothScalar f L_f
  /-- Each local non-compositional function $h_k$ is $L_h$-Lipschitz smooth. -/
  smooth_h : ∀ k : Fin K, IsLipschitzSmoothScalar (h k) L_h
  /-- Each local inner embedding $g_k$ is $L_g$-Lipschitz smooth. -/
  smooth_g : ∀ k : Fin K, IsLipschitzSmoothVec (g k) L_g
  /-- Outer function $f$ is $B_f$-Lipschitz. -/
  lip_f : IsLipschitzFun f B_f
  /-- Each stochastic inner mapping $g_k(\cdot; \zeta_k)$ is $B_g$-mean-squared Lipschitz. -/
  msLip_g : ∀ k : Fin K, IsMeanSquaredLipschitz (μ_g k) (gStoch k) B_g

/-- Any deterministic `LipAssump` lifts to `StochLipAssump` on `(Unit, Measure.dirac ())`. -/
theorem LipAssump.toStochLipAssump_dirac {K d d_g : ℕ}
    {h : Fin K → EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d_g) → ℝ}
    {g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g)}
    {L_f L_h L_g B_f B_g : ℝ} (hL : LipAssump h f g L_f L_h L_g B_f B_g) :
    StochLipAssump (fun _ : Fin K ↦ Measure.dirac ()) h f g
      (fun k x _ ↦ g k x) L_f L_h L_g B_f B_g :=
  ⟨hL.smooth_f, hL.smooth_h, hL.smooth_g, hL.lip_f,
    fun k ↦ (hL.lip_g k).isMeanSquaredLipschitz_const (Measure.dirac ())⟩

/-- Standing unbiasedness and bounded-variance assumption (Assumption 2) on the local stochastic
function and gradient estimators at each client, with product-space joint strong measurability
and $L^2$-integrability guarding all variance integrals against totalized zero defaults. -/
structure BoundedVarAssump {K d d_g : ℕ} {Ω_h Ω_g : Type*}
    [MeasurableSpace Ω_h] [MeasurableSpace Ω_g]
    (μ_h : Fin K → Measure Ω_h) (μ_g : Fin K → Measure Ω_g)
    (h : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))
    (gradHStoch : Fin K → EuclideanSpace ℝ (Fin d) → Ω_h → EuclideanSpace ℝ (Fin d))
    (gStoch : Fin K → EuclideanSpace ℝ (Fin d) → Ω_g → EuclideanSpace ℝ (Fin d_g))
    (adjJacGStoch : Fin K → EuclideanSpace ℝ (Fin d) → Ω_g →
      (EuclideanSpace ℝ (Fin d_g) →L[ℝ] EuclideanSpace ℝ (Fin d))) (σ_h σ_g : ℝ) : Prop where
  /-- Positive variance bound $\sigma_h > 0$ for $\nabla h_k$. -/
  sigma_h_pos : 0 < σ_h
  /-- Positive variance bound $\sigma_g > 0$ for $g_k$ and $\nabla g_k$. -/
  sigma_g_pos : 0 < σ_g
  /-- Joint strong measurability of $(x, \xi_k) \mapsto \nabla h_k(x; \xi_k)$. -/
  joint_meas_grad_h : ∀ k : Fin K, StronglyMeasurable (Function.uncurry (gradHStoch k))
  /-- Joint strong measurability of $(x, \zeta_k) \mapsto g_k(x; \zeta_k)$. -/
  joint_meas_g : ∀ k : Fin K, StronglyMeasurable (Function.uncurry (gStoch k))
  /-- Joint strong measurability of $(x, \zeta_k) \mapsto (\mathrm{D}g_k(x; \zeta_k))^\dagger$. -/
  joint_meas_adjJac_g : ∀ k : Fin K, StronglyMeasurable (Function.uncurry (adjJacGStoch k))
  /-- Square-integrability of $\nabla h_k(x; \cdot) - \nabla h_k(x)$. -/
  int_var_grad_h : ∀ (k : Fin K) (x : EuclideanSpace ℝ (Fin d)),
    Integrable (fun ω ↦ ‖gradHStoch k x ω - gradient (h k) x‖ ^ 2) (μ_h k)
  /-- Square-integrability of $g_k(x; \cdot) - g_k(x)$. -/
  int_var_g : ∀ (k : Fin K) (x : EuclideanSpace ℝ (Fin d)),
    Integrable (fun ω ↦ ‖gStoch k x ω - g k x‖ ^ 2) (μ_g k)
  /-- Square-integrability of $(\mathrm{D}g_k(x; \cdot))^\dagger - (\mathrm{D}g_k(x))^\dagger$. -/
  int_var_adjJac_g : ∀ (k : Fin K) (x : EuclideanSpace ℝ (Fin d)),
    Integrable (fun ω ↦ ‖adjJacGStoch k x ω - adjointJacobian (g k) x‖ ^ 2) (μ_g k)
  /-- Unbiasedness of the stochastic gradient $\nabla h_k(x; \xi_k)$. -/
  unbiased_grad_h : ∀ (k : Fin K) (x : EuclideanSpace ℝ (Fin d)),
    (∫ ω, gradHStoch k x ω ∂(μ_h k)) = gradient (h k) x
  /-- Unbiasedness of the stochastic inner evaluation $g_k(x; \zeta_k)$. -/
  unbiased_g : ∀ (k : Fin K) (x : EuclideanSpace ℝ (Fin d)),
    (∫ ω, gStoch k x ω ∂(μ_g k)) = g k x
  /-- Unbiasedness of the stochastic adjoint Jacobian $(\mathrm{D}g_k(x; \zeta_k))^\dagger$. -/
  unbiased_adjJac_g : ∀ (k : Fin K) (x : EuclideanSpace ℝ (Fin d)),
    (∫ ω, adjJacGStoch k x ω ∂(μ_g k)) = adjointJacobian (g k) x
  /-- Unbiasedness of the compositional product. -/
  unbiased_comp : ∀ (k : Fin K) (x : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d_g)),
    (∫ ω, adjJacGStoch k x ω v ∂(μ_g k)) = adjointJacobian (g k) x v
  /-- Bounded variance $\mathbb{E}\|\nabla h_k(x; \xi_k) - \nabla h_k(x)\|^2 \le \sigma_h^2$. -/
  var_grad_h : ∀ (k : Fin K) (x : EuclideanSpace ℝ (Fin d)),
    (∫ ω, ‖gradHStoch k x ω - gradient (h k) x‖ ^ 2 ∂(μ_h k)) ≤ σ_h ^ 2
  /-- Bounded variance $\mathbb{E}\|g_k(x; \zeta_k) - g_k(x)\|^2 \le \sigma_g^2$. -/
  var_g : ∀ (k : Fin K) (x : EuclideanSpace ℝ (Fin d)),
    (∫ ω, ‖gStoch k x ω - g k x‖ ^ 2 ∂(μ_g k)) ≤ σ_g ^ 2
  /-- Bounded variance of the stochastic adjoint Jacobian $(\mathrm{D}g_k(x; \zeta_k))^\dagger$. -/
  var_adjJac_g : ∀ (k : Fin K) (x : EuclideanSpace ℝ (Fin d)),
    (∫ ω, ‖adjJacGStoch k x ω - adjointJacobian (g k) x‖ ^ 2 ∂(μ_g k)) ≤ σ_g ^ 2

/-- Slice strong measurability of $\nabla h_k(x; \cdot)$ for each $x$. -/
theorem BoundedVarAssump.meas_grad_h {K d d_g : ℕ} {Ω_h Ω_g : Type*}
    [MeasurableSpace Ω_h] [MeasurableSpace Ω_g]
    {μ_h : Fin K → Measure Ω_h} {μ_g : Fin K → Measure Ω_g}
    {h : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g)}
    {gradHStoch : Fin K → EuclideanSpace ℝ (Fin d) → Ω_h → EuclideanSpace ℝ (Fin d)}
    {gStoch : Fin K → EuclideanSpace ℝ (Fin d) → Ω_g → EuclideanSpace ℝ (Fin d_g)}
    {adjJacGStoch : Fin K → EuclideanSpace ℝ (Fin d) → Ω_g →
      (EuclideanSpace ℝ (Fin d_g) →L[ℝ] EuclideanSpace ℝ (Fin d))} {σ_h σ_g : ℝ}
    (hVar : BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g)
    (k : Fin K) (x : EuclideanSpace ℝ (Fin d)) :
    StronglyMeasurable (gradHStoch k x) :=
  (hVar.joint_meas_grad_h k).comp_measurable measurable_prodMk_left

/-- Slice strong measurability of $g_k(x; \cdot)$ for each $x$. -/
theorem BoundedVarAssump.meas_g {K d d_g : ℕ} {Ω_h Ω_g : Type*}
    [MeasurableSpace Ω_h] [MeasurableSpace Ω_g]
    {μ_h : Fin K → Measure Ω_h} {μ_g : Fin K → Measure Ω_g}
    {h : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g)}
    {gradHStoch : Fin K → EuclideanSpace ℝ (Fin d) → Ω_h → EuclideanSpace ℝ (Fin d)}
    {gStoch : Fin K → EuclideanSpace ℝ (Fin d) → Ω_g → EuclideanSpace ℝ (Fin d_g)}
    {adjJacGStoch : Fin K → EuclideanSpace ℝ (Fin d) → Ω_g →
      (EuclideanSpace ℝ (Fin d_g) →L[ℝ] EuclideanSpace ℝ (Fin d))} {σ_h σ_g : ℝ}
    (hVar : BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g)
    (k : Fin K) (x : EuclideanSpace ℝ (Fin d)) :
    StronglyMeasurable (gStoch k x) :=
  (hVar.joint_meas_g k).comp_measurable measurable_prodMk_left

/-- Slice strong measurability of $(\mathrm{D}g_k(x; \cdot))^\dagger$ for each $x$. -/
theorem BoundedVarAssump.meas_adjJac_g {K d d_g : ℕ} {Ω_h Ω_g : Type*}
    [MeasurableSpace Ω_h] [MeasurableSpace Ω_g]
    {μ_h : Fin K → Measure Ω_h} {μ_g : Fin K → Measure Ω_g}
    {h : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g)}
    {gradHStoch : Fin K → EuclideanSpace ℝ (Fin d) → Ω_h → EuclideanSpace ℝ (Fin d)}
    {gStoch : Fin K → EuclideanSpace ℝ (Fin d) → Ω_g → EuclideanSpace ℝ (Fin d_g)}
    {adjJacGStoch : Fin K → EuclideanSpace ℝ (Fin d) → Ω_g →
      (EuclideanSpace ℝ (Fin d_g) →L[ℝ] EuclideanSpace ℝ (Fin d))} {σ_h σ_g : ℝ}
    (hVar : BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g)
    (k : Fin K) (x : EuclideanSpace ℝ (Fin d)) :
    StronglyMeasurable (adjJacGStoch k x) :=
  (hVar.joint_meas_adjJac_g k).comp_measurable measurable_prodMk_left

/-- Pointwise Bochner integrability of `gStoch k x` on a probability space from
`BoundedVarAssump`. -/
theorem BoundedVarAssump.integrable_gStoch {K d d_g : ℕ} {Ω_h Ω_g : Type*}
    [MeasurableSpace Ω_h] [MeasurableSpace Ω_g]
    {μ_h : Fin K → Measure Ω_h} {μ_g : Fin K → Measure Ω_g}
    [∀ k, IsProbabilityMeasure (μ_g k)]
    {h : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g)}
    {gradHStoch : Fin K → EuclideanSpace ℝ (Fin d) → Ω_h → EuclideanSpace ℝ (Fin d)}
    {gStoch : Fin K → EuclideanSpace ℝ (Fin d) → Ω_g → EuclideanSpace ℝ (Fin d_g)}
    {adjJacGStoch : Fin K → EuclideanSpace ℝ (Fin d) → Ω_g →
      (EuclideanSpace ℝ (Fin d_g) →L[ℝ] EuclideanSpace ℝ (Fin d))} {σ_h σ_g : ℝ}
    (hVar : BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g)
    (k : Fin K) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (gStoch k x) (μ_g k) := by
  have hm : AEStronglyMeasurable (fun ω ↦ gStoch k x ω - g k x) (μ_g k) :=
    (hVar.meas_g k x).aestronglyMeasurable.sub aestronglyMeasurable_const
  have hmem : MemLp (fun ω ↦ gStoch k x ω - g k x) 2 (μ_g k) :=
    (memLp_two_iff_integrable_sq_norm hm).mpr (hVar.int_var_g k x)
  have heq : gStoch k x = (fun ω ↦ gStoch k x ω - g k x) + fun _ ↦ g k x :=
    funext fun ω ↦ (sub_add_cancel _ _).symm
  exact heq ▸ (hmem.integrable one_le_two).add (integrable_const (g k x))

/-- Pointwise Bochner integrability of `gradHStoch k x` on a probability space from
`BoundedVarAssump`. -/
theorem BoundedVarAssump.integrable_gradHStoch {K d d_g : ℕ} {Ω_h Ω_g : Type*}
    [MeasurableSpace Ω_h] [MeasurableSpace Ω_g]
    {μ_h : Fin K → Measure Ω_h} {μ_g : Fin K → Measure Ω_g}
    [∀ k, IsProbabilityMeasure (μ_h k)]
    {h : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g)}
    {gradHStoch : Fin K → EuclideanSpace ℝ (Fin d) → Ω_h → EuclideanSpace ℝ (Fin d)}
    {gStoch : Fin K → EuclideanSpace ℝ (Fin d) → Ω_g → EuclideanSpace ℝ (Fin d_g)}
    {adjJacGStoch : Fin K → EuclideanSpace ℝ (Fin d) → Ω_g →
      (EuclideanSpace ℝ (Fin d_g) →L[ℝ] EuclideanSpace ℝ (Fin d))} {σ_h σ_g : ℝ}
    (hVar : BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g)
    (k : Fin K) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (gradHStoch k x) (μ_h k) := by
  have hm : AEStronglyMeasurable (fun ω ↦ gradHStoch k x ω - gradient (h k) x) (μ_h k) :=
    (hVar.meas_grad_h k x).aestronglyMeasurable.sub aestronglyMeasurable_const
  have hmem : MemLp (fun ω ↦ gradHStoch k x ω - gradient (h k) x) 2 (μ_h k) :=
    (memLp_two_iff_integrable_sq_norm hm).mpr (hVar.int_var_grad_h k x)
  have heq : gradHStoch k x = (fun ω ↦ gradHStoch k x ω - gradient (h k) x) +
      fun _ ↦ gradient (h k) x := funext fun ω ↦ (sub_add_cancel _ _).symm
  exact heq ▸ (hmem.integrable one_le_two).add (integrable_const (gradient (h k) x))

/-- Pointwise Bochner integrability of `adjJacGStoch k x` on a probability space from
`BoundedVarAssump`. -/
theorem BoundedVarAssump.integrable_adjJacGStoch {K d d_g : ℕ} {Ω_h Ω_g : Type*}
    [MeasurableSpace Ω_h] [MeasurableSpace Ω_g]
    {μ_h : Fin K → Measure Ω_h} {μ_g : Fin K → Measure Ω_g}
    [∀ k, IsProbabilityMeasure (μ_g k)]
    {h : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g)}
    {gradHStoch : Fin K → EuclideanSpace ℝ (Fin d) → Ω_h → EuclideanSpace ℝ (Fin d)}
    {gStoch : Fin K → EuclideanSpace ℝ (Fin d) → Ω_g → EuclideanSpace ℝ (Fin d_g)}
    {adjJacGStoch : Fin K → EuclideanSpace ℝ (Fin d) → Ω_g →
      (EuclideanSpace ℝ (Fin d_g) →L[ℝ] EuclideanSpace ℝ (Fin d))} {σ_h σ_g : ℝ}
    (hVar : BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g)
    (k : Fin K) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (adjJacGStoch k x) (μ_g k) := by
  have hm : AEStronglyMeasurable (fun ω ↦ adjJacGStoch k x ω - adjointJacobian (g k) x) (μ_g k) :=
    (hVar.meas_adjJac_g k x).aestronglyMeasurable.sub aestronglyMeasurable_const
  have hmem : MemLp (fun ω ↦ adjJacGStoch k x ω - adjointJacobian (g k) x) 2 (μ_g k) :=
    (memLp_two_iff_integrable_sq_norm hm).mpr (hVar.int_var_adjJac_g k x)
  have heq : adjJacGStoch k x = (fun ω ↦ adjJacGStoch k x ω - adjointJacobian (g k) x) +
      fun _ ↦ adjointJacobian (g k) x := funext fun ω ↦ (sub_add_cancel _ _).symm
  exact heq ▸ (hmem.integrable one_le_two).add (integrable_const (adjointJacobian (g k) x))

private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {φ : Ω → ℝ} (hφ : Integrable φ μ)
    (hφ2 : Integrable (fun ω ↦ φ ω ^ 2) μ) :
    (∫ ω, φ ω ∂μ) ^ 2 ≤ ∫ ω, φ ω ^ 2 ∂μ := by
  let m := ∫ ω, φ ω ∂μ
  have hIntLin : Integrable (fun ω ↦ 2 * m * φ ω) μ := hφ.const_mul (2 * m)
  have hIntDiff : Integrable (fun ω ↦ φ ω ^ 2 - 2 * m * φ ω) μ := hφ2.sub hIntLin
  have hnn : 0 ≤ ∫ ω, (φ ω - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have heq : (∫ ω, (φ ω - m) ^ 2 ∂μ) = (∫ ω, φ ω ^ 2 ∂μ) - m ^ 2 := by
    have hexp : (fun ω ↦ (φ ω - m) ^ 2) = fun ω ↦ (φ ω ^ 2 - 2 * m * φ ω) + m ^ 2 := by
      ext ω; ring
    rw [hexp, integral_add hIntDiff (integrable_const _), integral_sub hφ2 hIntLin,
      integral_const_mul, integral_const, probReal_univ, one_smul]
    dsimp [m]; ring
  linarith

/-- By Jensen's inequality, `StochLipAssump` combined with unbiasedness of `gStoch` implies
deterministic `B_g`-Lipschitzness (`LipAssump`). -/
theorem StochLipAssump.toLipAssump {K d d_g : ℕ} {Ω_h Ω_g : Type*}
    [MeasurableSpace Ω_h] [MeasurableSpace Ω_g]
    {μ_h : Fin K → Measure Ω_h} {μ_g : Fin K → Measure Ω_g}
    [∀ k, IsProbabilityMeasure (μ_g k)]
    {h : Fin K → EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d_g) → ℝ}
    {g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g)}
    {gradHStoch : Fin K → EuclideanSpace ℝ (Fin d) → Ω_h → EuclideanSpace ℝ (Fin d)}
    {gStoch : Fin K → EuclideanSpace ℝ (Fin d) → Ω_g → EuclideanSpace ℝ (Fin d_g)}
    {adjJacGStoch : Fin K → EuclideanSpace ℝ (Fin d) → Ω_g →
      (EuclideanSpace ℝ (Fin d_g) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {L_f L_h L_g B_f B_g σ_h σ_g : ℝ}
    (hSLip : StochLipAssump μ_g h f g gStoch L_f L_h L_g B_f B_g)
    (hVar : BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g) :
    LipAssump h f g L_f L_h L_g B_f B_g := by
  refine ⟨hSLip.smooth_f, hSLip.smooth_h, hSLip.smooth_g, hSLip.lip_f, fun k ↦ ?_⟩
  refine ⟨(hSLip.msLip_g k).1, fun x₁ x₂ ↦ ?_⟩
  have hIntSub : Integrable (fun ω ↦ gStoch k x₁ ω - gStoch k x₂ ω) (μ_g k) :=
    (hVar.integrable_gStoch k x₁).sub (hVar.integrable_gStoch k x₂)
  have hEq : g k x₁ - g k x₂ = ∫ ω, (gStoch k x₁ ω - gStoch k x₂ ω) ∂(μ_g k) := by
    rw [integral_sub (hVar.integrable_gStoch k x₁) (hVar.integrable_gStoch k x₂),
      hVar.unbiased_g k x₁, hVar.unbiased_g k x₂]
  have hNormLe : ‖g k x₁ - g k x₂‖ ≤ ∫ ω, ‖gStoch k x₁ ω - gStoch k x₂ ω‖ ∂(μ_g k) := by
    rw [hEq]; exact norm_integral_le_integral_norm _
  have hCS := sq_integral_le_integral_sq hIntSub.norm ((hSLip.msLip_g k).2.1 x₁ x₂)
  have hsq : ‖g k x₁ - g k x₂‖ ^ 2 ≤ (B_g * ‖x₁ - x₂‖) ^ 2 := by
    calc
      ‖g k x₁ - g k x₂‖ ^ 2 ≤ (∫ ω, ‖gStoch k x₁ ω - gStoch k x₂ ω‖ ∂(μ_g k)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hNormLe 2
      _ ≤ ∫ ω, ‖gStoch k x₁ ω - gStoch k x₂ ω‖ ^ 2 ∂(μ_g k) := hCS
      _ ≤ B_g ^ 2 * ‖x₁ - x₂‖ ^ 2 := (hSLip.msLip_g k).2.2 x₁ x₂
      _ = (B_g * ‖x₁ - x₂‖) ^ 2 := by ring
  exact le_of_pow_le_pow_left₀ (by norm_num)
    (mul_nonneg (hSLip.msLip_g k).1.le (norm_nonneg _)) hsq

/-- Any deterministic family $(h_k, g_k)$ satisfying `LipAssump` satisfies `BoundedVarAssump`
on `(Unit, Measure.dirac ())` for any $\sigma_h, \sigma_g > 0$. -/
theorem LipAssump.boundedVarAssump_dirac {K d d_g : ℕ}
    {h : Fin K → EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d_g) → ℝ}
    {g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g)}
    {L_f L_h L_g B_f B_g σ_h σ_g : ℝ}
    (hLip : LipAssump h f g L_f L_h L_g B_f B_g) (hσ_h : 0 < σ_h) (hσ_g : 0 < σ_g) :
    BoundedVarAssump
      (fun _ : Fin K ↦ Measure.dirac ()) (fun _ : Fin K ↦ Measure.dirac ())
      h g
      (fun k x _ ↦ gradient (h k) x)
      (fun k x _ ↦ g k x)
      (fun k x _ ↦ adjointJacobian (g k) x)
      σ_h σ_g :=
  { sigma_h_pos := hσ_h
    sigma_g_pos := hσ_g
    joint_meas_grad_h := fun k ↦ stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun _ ↦ (hLip.smooth_h k).continuous_gradient) fun _ ↦ stronglyMeasurable_const
    joint_meas_g := fun k ↦ stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun _ ↦ (hLip.lip_g k).continuous) fun _ ↦ stronglyMeasurable_const
    joint_meas_adjJac_g := fun k ↦ stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun _ ↦ (hLip.smooth_g k).continuous_adjointJacobian) fun _ ↦ stronglyMeasurable_const
    int_var_grad_h := fun _ _ ↦ integrable_const _
    int_var_g := fun _ _ ↦ integrable_const _
    int_var_adjJac_g := fun _ _ ↦ integrable_const _
    unbiased_grad_h := fun _ _ ↦ by simp
    unbiased_g := fun _ _ ↦ by simp
    unbiased_adjJac_g := fun _ _ ↦ by simp
    unbiased_comp := fun _ _ _ ↦ by simp
    var_grad_h := fun _ _ ↦ by simp [sq_nonneg]
    var_g := fun _ _ ↦ by simp [sq_nonneg]
    var_adjJac_g := fun _ _ ↦ by simp [sq_nonneg] }

/-- Standing bounded client heterogeneity assumption (Assumption 3) on $\nabla h_k$ and
$(\mathrm{D}g_k)^\dagger$. -/
structure BoundedHeteroAssump {K d d_g : ℕ}
    (h : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g)) (Δ_h Δ_g : ℝ) : Prop where
  /-- Positive heterogeneity bound $\Delta_h > 0$ for $\nabla h_k$. -/
  delta_h_pos : 0 < Δ_h
  /-- Positive heterogeneity bound $\Delta_g > 0$ for $\nabla g_k$. -/
  delta_g_pos : 0 < Δ_g
  /-- Uniform bound $\|\nabla h_k(x) - \nabla h(x)\|^2 \le \Delta_h^2$ across clients and points. -/
  hetero_h : ∀ (k : Fin K) (x : EuclideanSpace ℝ (Fin d)),
    ‖gradient (h k) x - gradient (globalNonCompObj h) x‖ ^ 2 ≤ Δ_h ^ 2
  /-- Uniform bound $\|(\mathrm{D}g_k(x))^\dagger - (\mathrm{D}g(x))^\dagger\|^2 \le \Delta_g^2$. -/
  hetero_g : ∀ (k : Fin K) (x : EuclideanSpace ℝ (Fin d)),
    ‖adjointJacobian (g k) x - adjointJacobian (globalInnerObj g) x‖ ^ 2 ≤ Δ_g ^ 2

/-- Minibatch variance reduction in a real inner product space: for $b > 0$ pairwise orthogonal in
$L^2(\mu)$ random fluctuation vectors $\delta_0, \dots, \delta_{b-1}$ each having mean squared norm
at most $\sigma^2$, their sample average $\frac{1}{b} \sum_{i=1}^b \delta_i$ has mean squared norm
at most $\sigma^2 / b$. -/
theorem integral_norm_minibatchAverage_sq_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure Ω) {b : ℕ} (hb : 0 < b) (δ : Fin b → Ω → E) (σ : ℝ)
    (hInt : ∀ i j : Fin b, Integrable (fun ω ↦ inner ℝ (δ i ω) (δ j ω)) μ)
    (hOrth : ∀ i j : Fin b, i ≠ j → (∫ ω, inner ℝ (δ i ω) (δ j ω) ∂μ) = 0)
    (hVar : ∀ i : Fin b, (∫ ω, ‖δ i ω‖ ^ 2 ∂μ) ≤ σ ^ 2) :
    (∫ ω, ‖clientAverage (fun i ↦ δ i ω)‖ ^ 2 ∂μ) ≤ σ ^ 2 / (b : ℝ) := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hpoint : ∀ ω : Ω, ‖clientAverage (fun i ↦ δ i ω)‖ ^ 2 =
      ((b : ℝ)⁻¹) ^ 2 * ∑ i : Fin b, ∑ j : Fin b, inner ℝ (δ i ω) (δ j ω) := fun ω ↦ by
    rw [clientAverage_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb_pos), mul_pow,
      ← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum]
  simp_rw [hpoint]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦
    integrable_finsetSum _ (fun j _ ↦ hInt i j))]
  have hdiag : ∀ i : Fin b, (∫ ω, (∑ j : Fin b, inner ℝ (δ i ω) (δ j ω)) ∂μ) ≤ σ ^ 2 := fun i ↦ by
    rw [integral_finsetSum _ (fun j _ ↦ hInt i j),
      Finset.sum_eq_single i (fun j _ hji ↦ hOrth i j hji.symm) (by simp)]
    simpa [real_inner_self_eq_norm_sq] using hVar i
  have hsum_le :
      (∑ i : Fin b, ∫ ω, (∑ j : Fin b, inner ℝ (δ i ω) (δ j ω)) ∂μ) ≤ (b : ℝ) * σ ^ 2 := by
    calc
      (∑ i : Fin b, ∫ ω, (∑ j : Fin b, inner ℝ (δ i ω) (δ j ω)) ∂μ)
        ≤ ∑ _i : Fin b, σ ^ 2 := Finset.sum_le_sum fun i _ ↦ hdiag i
      _ = (b : ℝ) * σ ^ 2 := by simp
  calc
    ((b : ℝ)⁻¹) ^ 2 * (∑ i : Fin b, ∫ ω, (∑ j : Fin b, inner ℝ (δ i ω) (δ j ω)) ∂μ)
      ≤ ((b : ℝ)⁻¹) ^ 2 * ((b : ℝ) * σ ^ 2) := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
    _ = σ ^ 2 / (b : ℝ) := by field_simp [hb_pos.ne']

/-! ## Section 2: Smoothness of the Federated Composite Objective $\Phi$ and Descent Bound -/

/-- Smoothness constant $L_\Phi = L_h + B_f L_g + B_g^2 L_f$ of the federated composite objective
$\Phi(x) = h(x) + f(g(x))$. -/
def phiSmoothConst (L_h B_f L_g B_g L_f : ℝ) : ℝ := L_h + B_f * L_g + B_g ^ 2 * L_f

/-- Unfolding lemma for `phiSmoothConst`. -/
theorem phiSmoothConst_def (L_h B_f L_g B_g L_f : ℝ) :
    phiSmoothConst L_h B_f L_g B_g L_f = L_h + B_f * L_g + B_g ^ 2 * L_f := by rfl

/-- Positivity of `phiSmoothConst` under positive component constants. -/
theorem phiSmoothConst_pos {L_h B_f L_g B_g L_f : ℝ}
    (hLh : 0 < L_h) (hBf : 0 < B_f) (hLg : 0 < L_g) (hBg : 0 < B_g) (hLf : 0 < L_f) :
    0 < phiSmoothConst L_h B_f L_g B_g L_f := by
  unfold phiSmoothConst; positivity

/-- The global non-compositional objective $h(x) = \frac{1}{K}\sum_{k=1}^K h_k(x)$ is
$L_h$-Lipschitz smooth when $K > 0$ and each $h_k$ is $L_h$-Lipschitz smooth. -/
theorem isLipschitzSmoothScalar_globalNonCompObj {K d : ℕ} (hK : 0 < K)
    (h : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (L_h : ℝ)
    (hh : ∀ k : Fin K, IsLipschitzSmoothScalar (h k) L_h) :
    IsLipschitzSmoothScalar (globalNonCompObj h) L_h := by
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  refine ⟨fun x ↦ differentiableAt_globalNonCompObj h x (fun k ↦ (hh k).1 x),
    (hh (Classical.arbitrary (Fin K))).2.1, fun x₁ x₂ ↦ ?_⟩
  rw [gradient_globalNonCompObj h x₁ (fun k ↦ (hh k).1 x₁),
    gradient_globalNonCompObj h x₂ (fun k ↦ (hh k).1 x₂), ← clientAverage_sub]
  exact norm_clientAverage_le_of_forall_le hK _ (fun k ↦ (hh k).2.2 x₁ x₂)

/-- The global inner embedding $g(x) = \frac{1}{K}\sum_{k=1}^K g_k(x)$ is $B_g$-Lipschitz when
$K > 0$ and each $g_k$ is $B_g$-Lipschitz. -/
theorem isLipschitzFun_globalInnerObj {K d d_g : ℕ} (hK : 0 < K)
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g)) (B_g : ℝ)
    (hg : ∀ k : Fin K, IsLipschitzFun (g k) B_g) :
    IsLipschitzFun (globalInnerObj g) B_g := by
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  refine ⟨(hg (Classical.arbitrary (Fin K))).1, fun x₁ x₂ ↦ ?_⟩
  rw [globalInnerObj_def, globalInnerObj_def, ← clientAverage_sub]
  exact norm_clientAverage_le_of_forall_le hK _ (fun k ↦ (hg k).2 x₁ x₂)

/-- The global inner embedding $g(x) = \frac{1}{K}\sum_{k=1}^K g_k(x)$ is $L_g$-Lipschitz smooth
when $K > 0$ and each $g_k$ is $L_g$-Lipschitz smooth. -/
theorem isLipschitzSmoothVec_globalInnerObj {K d d_g : ℕ} (hK : 0 < K)
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g)) (L_g : ℝ)
    (hg : ∀ k : Fin K, IsLipschitzSmoothVec (g k) L_g) :
    IsLipschitzSmoothVec (globalInnerObj g) L_g := by
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  refine ⟨fun x ↦ differentiableAt_globalInnerObj g x (fun k ↦ (hg k).1 x),
    (hg (Classical.arbitrary (Fin K))).2.1, fun x₁ x₂ ↦ ?_⟩
  rw [adjointJacobian_globalInnerObj g x₁ (fun k ↦ (hg k).1 x₁),
    adjointJacobian_globalInnerObj g x₂ (fun k ↦ (hg k).1 x₂), ← clientAverage_sub]
  exact norm_clientAverage_le_of_forall_le hK _ (fun k ↦ (hg k).2.2 x₁ x₂)

/-- Under the standing Lipschitz and smoothness assumptions (`LipAssump`) with $K > 0$,
the federated compositional objective $\Phi(x) = h(x) + f(g(x))$ is $L_\Phi$-Lipschitz smooth with
$L_\Phi = L_h + B_f L_g + B_g^2 L_f$ (Lemma 3.1). -/
theorem isLipschitzSmoothScalar_fedCompositeObj {K d d_g : ℕ} (hK : 0 < K)
    {h : Fin K → EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d_g) → ℝ}
    {g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g)}
    {L_f L_h L_g B_f B_g : ℝ} (hAssump : LipAssump h f g L_f L_h L_g B_f B_g) :
    IsLipschitzSmoothScalar (fedCompositeObj h f g) (phiSmoothConst L_h B_f L_g B_g L_f) := by
  have hSmoothH := isLipschitzSmoothScalar_globalNonCompObj hK h L_h hAssump.smooth_h
  have hSmoothG := isLipschitzSmoothVec_globalInnerObj hK g L_g hAssump.smooth_g
  have hLipG := isLipschitzFun_globalInnerObj hK g B_g hAssump.lip_g
  have hComp : (fun x ↦ f (globalInnerObj g x)) = f ∘ globalInnerObj g := rfl
  have hDiffPhi : Differentiable ℝ (fedCompositeObj h f g) := fun x ↦ by
    rw [show fedCompositeObj h f g = fun y ↦ globalNonCompObj h y + f (globalInnerObj g y)
      from funext (fedCompositeObj_def h f g)]
    exact (hSmoothH.1 x).add
      (hComp ▸ (hAssump.smooth_f.1 (globalInnerObj g x)).comp x (hSmoothG.1 x))
  have hLpos := phiSmoothConst_pos hSmoothH.2.1 hAssump.lip_f.1 hSmoothG.2.1 hLipG.1
    hAssump.smooth_f.2.1
  refine ⟨hDiffPhi, hLpos, fun x₁ x₂ ↦ ?_⟩
  let G := globalInnerObj g
  have hgrad : ∀ x, gradient (fedCompositeObj h f g) x =
      gradient (globalNonCompObj h) x + adjointJacobian G x (gradient f (G x)) := fun x ↦ by
    rw [show fedCompositeObj h f g = fun y ↦ globalNonCompObj h y + f (G y)
      from funext (fedCompositeObj_def h f g)]
    rw [gradient_add (hSmoothH.1 x) (hComp ▸ (hAssump.smooth_f.1 (G x)).comp x (hSmoothG.1 x)),
      hComp, gradient_comp_eq_adjointJacobian f G x (hSmoothG.1 x) (hAssump.smooth_f.1 (G x))]
  rw [hgrad x₁, hgrad x₂]
  have hdecomp :
      (gradient (globalNonCompObj h) x₁ + adjointJacobian G x₁ (gradient f (G x₁))) -
        (gradient (globalNonCompObj h) x₂ + adjointJacobian G x₂ (gradient f (G x₂))) =
      (gradient (globalNonCompObj h) x₁ - gradient (globalNonCompObj h) x₂) +
        ((adjointJacobian G x₁ - adjointJacobian G x₂) (gradient f (G x₁)) +
          adjointJacobian G x₂ (gradient f (G x₁) - gradient f (G x₂))) := by
    simp [map_sub]; abel
  rw [hdecomp]
  have h1 := hSmoothH.2.2 x₁ x₂
  have h2 : ‖(adjointJacobian G x₁ - adjointJacobian G x₂) (gradient f (G x₁))‖ ≤
      B_f * L_g * ‖x₁ - x₂‖ := by
    calc
      ‖(adjointJacobian G x₁ - adjointJacobian G x₂) (gradient f (G x₁))‖
        ≤ ‖adjointJacobian G x₁ - adjointJacobian G x₂‖ * ‖gradient f (G x₁)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (L_g * ‖x₁ - x₂‖) * B_f :=
          mul_le_mul (hSmoothG.2.2 x₁ x₂)
            (norm_gradient_le_of_lipschitz f B_f hAssump.lip_f.1.le hAssump.lip_f.2 (G x₁))
            (norm_nonneg _) (mul_nonneg hSmoothG.2.1.le (norm_nonneg _))
      _ = B_f * L_g * ‖x₁ - x₂‖ := by ring
  have h3 : ‖adjointJacobian G x₂ (gradient f (G x₁) - gradient f (G x₂))‖ ≤
      B_g ^ 2 * L_f * ‖x₁ - x₂‖ := by
    calc
      ‖adjointJacobian G x₂ (gradient f (G x₁) - gradient f (G x₂))‖
        ≤ B_g * ‖gradient f (G x₁) - gradient f (G x₂)‖ :=
          norm_adjointJacobian_apply_le_of_lipschitz G B_g hLipG.1.le hLipG.2 x₂ _
      _ ≤ B_g * (L_f * ‖G x₁ - G x₂‖) :=
          mul_le_mul_of_nonneg_left (hAssump.smooth_f.2.2 (G x₁) (G x₂)) hLipG.1.le
      _ ≤ B_g * (L_f * (B_g * ‖x₁ - x₂‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hLipG.2 x₁ x₂) hAssump.smooth_f.2.1.le) hLipG.1.le
      _ = B_g ^ 2 * L_f * ‖x₁ - x₂‖ := by ring
  have ha := norm_add_le (gradient (globalNonCompObj h) x₁ - gradient (globalNonCompObj h) x₂)
    ((adjointJacobian G x₁ - adjointJacobian G x₂) (gradient f (G x₁)) +
      adjointJacobian G x₂ (gradient f (G x₁) - gradient f (G x₂)))
  have hb := norm_add_le ((adjointJacobian G x₁ - adjointJacobian G x₂) (gradient f (G x₁)))
    (adjointJacobian G x₂ (gradient f (G x₁) - gradient f (G x₂)))
  unfold phiSmoothConst; linarith

/-- Under the stochastic Lipschitz assumption (Assumption 1, `StochLipAssump`) and unbiasedness
(Assumption 2, `BoundedVarAssump`), the federated compositional objective $\Phi$ is
$L_\Phi$-Lipschitz smooth with $L_\Phi = L_h + B_f L_g + B_g^2 L_f$ (Lemma 3.1). -/
theorem isLipschitzSmoothScalar_fedCompositeObj_of_stoch {K d d_g : ℕ} {Ω_h Ω_g : Type*}
    [MeasurableSpace Ω_h] [MeasurableSpace Ω_g]
    {μ_h : Fin K → Measure Ω_h} {μ_g : Fin K → Measure Ω_g} [∀ k, IsProbabilityMeasure (μ_g k)]
    (hK : 0 < K)
    {h : Fin K → EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d_g) → ℝ}
    {g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g)}
    {gradHStoch : Fin K → EuclideanSpace ℝ (Fin d) → Ω_h → EuclideanSpace ℝ (Fin d)}
    {gStoch : Fin K → EuclideanSpace ℝ (Fin d) → Ω_g → EuclideanSpace ℝ (Fin d_g)}
    {adjJacGStoch : Fin K → EuclideanSpace ℝ (Fin d) → Ω_g →
      (EuclideanSpace ℝ (Fin d_g) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {L_f L_h L_g B_f B_g σ_h σ_g : ℝ}
    (hSLip : StochLipAssump μ_g h f g gStoch L_f L_h L_g B_f B_g)
    (hVar : BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g) :
    IsLipschitzSmoothScalar (fedCompositeObj h f g) (phiSmoothConst L_h B_f L_g B_g L_f) :=
  isLipschitzSmoothScalar_fedCompositeObj hK (hSLip.toLipAssump hVar)

/-- Fundamental quadratic upper bound (descent lemma) for an $L_\Phi$-Lipschitz smooth scalar
function $\Phi$:
$\Phi(y) - \Phi(x) \le \langle \nabla \Phi(x), y - x \rangle + \frac{L_\Phi}{2} \|y - x\|^2$. -/
theorem IsLipschitzSmoothScalar.sub_le_inner_gradient_add_half_mul_norm_sq {d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ} {L_Φ : ℝ}
    (hΦ : IsLipschitzSmoothScalar Φ L_Φ) (x y : EuclideanSpace ℝ (Fin d)) :
    Φ y - Φ x ≤ inner ℝ (gradient Φ x) (y - x) + (L_Φ / 2) * ‖y - x‖ ^ 2 := by
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + t • (y - x)
  let F : ℝ → ℝ := fun t ↦ Φ (γ t) - Φ x
  let F' : ℝ → ℝ := fun t ↦ inner ℝ (gradient Φ (γ t)) (y - x)
  let B : ℝ → ℝ := fun t ↦ t * inner ℝ (gradient Φ x) (y - x) + (L_Φ / 2) * ‖y - x‖ ^ 2 * t ^ 2
  let B' : ℝ → ℝ := fun t ↦ inner ℝ (gradient Φ x) (y - x) + L_Φ * ‖y - x‖ ^ 2 * t
  have hγ : ∀ t : ℝ, HasDerivAt γ (y - x) t := fun t ↦ by
    have h1 := ((hasDerivAt_id t).smul_const (y - x)).const_add x; rwa [one_smul] at h1
  have hF : ∀ t : ℝ, HasDerivAt F (F' t) t := fun t ↦ by
    have hcomp := HasFDerivAt.comp_hasDerivAt t (hΦ.1 (γ t)).hasFDerivAt (hγ t)
    dsimp [F, F']; rw [inner_gradient_left]; simpa using hcomp.sub_const (Φ x)
  have hB : ∀ t : ℝ, HasDerivAt B (B' t) t := fun t ↦ by
    dsimp [B, B']
    have h1 : HasDerivAt (fun s : ℝ ↦ s * inner ℝ (gradient Φ x) (y - x))
        (1 * inner ℝ (gradient Φ x) (y - x)) t := (hasDerivAt_id t).mul_const _
    have h2 : HasDerivAt (fun s : ℝ ↦ (L_Φ / 2) * ‖y - x‖ ^ 2 * s ^ 2)
        ((L_Φ / 2) * ‖y - x‖ ^ 2 * ((2 : ℕ) * t ^ (2 - 1))) t :=
      (hasDerivAt_pow 2 t).const_mul ((L_Φ / 2) * ‖y - x‖ ^ 2)
    convert h1.add h2 using 1; push_cast; ring
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, F' t ≤ B' t := fun t ht ↦ by
    dsimp [F', B']
    have hsub : inner ℝ (gradient Φ (γ t)) (y - x) - inner ℝ (gradient Φ x) (y - x) =
        inner ℝ (gradient Φ (γ t) - gradient Φ x) (y - x) := by rw [inner_sub_left]
    have hle : inner ℝ (gradient Φ (γ t) - gradient Φ x) (y - x) ≤ L_Φ * ‖y - x‖ ^ 2 * t := by
      calc
        inner ℝ (gradient Φ (γ t) - gradient Φ x) (y - x)
          ≤ ‖gradient Φ (γ t) - gradient Φ x‖ * ‖y - x‖ := real_inner_le_norm _ _
        _ ≤ (L_Φ * ‖γ t - x‖) * ‖y - x‖ :=
            mul_le_mul_of_nonneg_right (hΦ.2.2 (γ t) x) (norm_nonneg _)
        _ = L_Φ * ‖y - x‖ ^ 2 * t := by
            dsimp [γ]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
            ring
    linarith
  have h1 := image_le_of_deriv_right_le_deriv_boundary
    (fun t _ ↦ (hF t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hF t).hasDerivWithinAt) (by simp [F, B, γ])
    (fun t _ ↦ (hB t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hB t).hasDerivWithinAt) hbound (Set.right_mem_Icc.mpr zero_le_one)
  dsimp [F, B, γ] at h1; rw [one_smul, add_sub_cancel] at h1; linarith

/-- Quadratic norm growth bound for any $L_\Phi$-Lipschitz smooth scalar function $\Phi$. -/
theorem IsLipschitzSmoothScalar.norm_le_quad {d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ} {L_Φ : ℝ}
    (hΦ : IsLipschitzSmoothScalar Φ L_Φ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖Φ x‖ ≤ (|Φ 0| + ‖gradient Φ 0‖ ^ 2 / 2) + (1 / 2 + 3 * L_Φ / 2) * ‖x‖ ^ 2 := by
  have hupper := hΦ.sub_le_inner_gradient_add_half_mul_norm_sq 0 x
  have hlower := hΦ.sub_le_inner_gradient_add_half_mul_norm_sq x 0
  rw [sub_zero] at hupper
  rw [zero_sub, inner_neg_right, norm_neg] at hlower
  have hgrad_x : ‖gradient Φ x‖ ≤ ‖gradient Φ 0‖ + L_Φ * ‖x‖ := by
    have h := hΦ.2.2 x 0; rw [sub_zero] at h
    linarith [norm_sub_norm_le (gradient Φ x) (gradient Φ 0)]
  have hin1 : inner ℝ (gradient Φ 0) x ≤ ‖gradient Φ 0‖ ^ 2 / 2 + ‖x‖ ^ 2 / 2 := by
    linarith [real_inner_le_norm (gradient Φ 0) x, sq_nonneg (‖gradient Φ 0‖ - ‖x‖)]
  have hin2 : -inner ℝ (gradient Φ x) x ≤ ‖gradient Φ 0‖ ^ 2 / 2 + (1 / 2 + L_Φ) * ‖x‖ ^ 2 := by
    have hcs : -inner ℝ (gradient Φ x) x ≤ ‖gradient Φ x‖ * ‖x‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm (gradient Φ x) x)
    have hmul : ‖gradient Φ x‖ * ‖x‖ ≤ ‖gradient Φ 0‖ * ‖x‖ + L_Φ * ‖x‖ ^ 2 := by
      calc
        ‖gradient Φ x‖ * ‖x‖ ≤ (‖gradient Φ 0‖ + L_Φ * ‖x‖) * ‖x‖ :=
          mul_le_mul_of_nonneg_right hgrad_x (norm_nonneg x)
        _ = ‖gradient Φ 0‖ * ‖x‖ + L_Φ * ‖x‖ ^ 2 := by ring
    linarith [sq_nonneg (‖gradient Φ 0‖ - ‖x‖)]
  have hl_pos : 0 ≤ L_Φ * ‖x‖ ^ 2 := mul_nonneg hΦ.2.1.le (sq_nonneg ‖x‖)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [le_abs_self (Φ 0), neg_le_abs (Φ 0)]

/-! ## Section 3: Approximate Stationarity, Sample Complexity, and Communication Complexity -/

/-- A random point $x : \Omega \to \mathbb{R}^d$ on a measure space $(\Omega, \mu)$ is an
$\epsilon$-stationary point of $\Phi$ if $x$ has integrable squared gradient norm and
$\mathbb{E}[\|\nabla \Phi(x)\|^2] \le \epsilon$. -/
def IsEpsStationaryPoint {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (Φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Ω → EuclideanSpace ℝ (Fin d)) (ε : ℝ) : Prop :=
  Integrable (fun ω ↦ ‖gradient Φ (x ω)‖ ^ 2) μ ∧ (∫ ω, ‖gradient Φ (x ω)‖ ^ 2 ∂μ) ≤ ε

/-- Unfolding lemma for `IsEpsStationaryPoint`. -/
theorem isEpsStationaryPoint_iff {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (Φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Ω → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    IsEpsStationaryPoint μ Φ x ε ↔
      Integrable (fun ω ↦ ‖gradient Φ (x ω)‖ ^ 2) μ ∧ (∫ ω, ‖gradient Φ (x ω)‖ ^ 2 ∂μ) ≤ ε := by
  rfl

/-- Total sample complexity $K b T$ across $K$ clients with batch size $b$ over $T$ iterations. -/
def totalSampleComplexity (K b T : ℕ) : ℕ := K * b * T

/-- Per-client sample complexity $b T$ with batch size $b$ over $T$ iterations. -/
def clientSampleComplexity (b T : ℕ) : ℕ := b * T

/-- Unfolding lemma for `clientSampleComplexity`. -/
theorem clientSampleComplexity_def (b T : ℕ) : clientSampleComplexity b T = b * T := by rfl

/-- Total sample complexity factors as $K$ times the per-client sample complexity. -/
@[simp] theorem totalSampleComplexity_eq_mul_clientSampleComplexity (K b T : ℕ) :
    totalSampleComplexity K b T = K * clientSampleComplexity b T := by
  simp [totalSampleComplexity, clientSampleComplexity, mul_assoc]

/-- Number of parameter communication rounds $\lfloor T / I \rfloor$ over $T$ iterations. -/
def commRounds (T I : ℕ) : ℕ := T / I

/-- Unfolding lemma for `commRounds`. -/
theorem commRounds_def (T I : ℕ) : commRounds T I = T / I := by rfl

end Papers.arxiv_2311_12652
