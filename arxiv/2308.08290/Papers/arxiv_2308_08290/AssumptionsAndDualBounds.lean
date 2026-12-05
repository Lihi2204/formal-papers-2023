module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinglun Li, Li Shen, Guanghao Li, Quanjun
   Yin, Dacheng Tao, "DFedADMM: Dual Constraints Controlled Model Inconsistency for
   Decentralized Federated Learning", arXiv:2308.08290 (v1), https://arxiv.org/abs/2308.08290.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08290.SetupAndAlgorithms
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Statistics.Bayesian.MeanSquareError
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Convergence Assumptions, Filtration Orthogonality, and Dual Update Bounds

This module formalizes the four standing convergence assumptions of Section 4 ($L$-smoothness,
reusing `TauCeti.HasLipschitzGrad`, filtration-adapted unbiased bounded-variance stochastic
gradients, bounded data heterogeneity, and bounded gradients), proves $L^2(\mu)$ integrability,
filtration measurability, conditional expectation inner-product orthogonality, and Pythagorean
second-moment bounds via `PaperLib.Statistics.Bayesian.MeanSquareError`, and proves Appendix
Lemmas 4 and 5 bounding the global and local dual updates of *DFedADMM: Dual Constraints Controlled
Model Inconsistency for Decentralized Federated Learning* (`arXiv:2308.08290v1`) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2308_08290.IsLSmooth`,
  `Papers.arxiv_2308_08290.IsLSmooth.local_descent_le`,
  `Papers.arxiv_2308_08290.IsLSmooth.globalObj_descent_le`:
  $L$-smoothness of the local objectives $f_i$ and quadratic upper bounds (descent lemmas) for
  each $f_i$ and the global objective $f = \frac{1}{m}\sum_{i=1}^m f_i$.
- `Papers.arxiv_2308_08290.IsAdaptedStochasticGrad`,
  `Papers.arxiv_2308_08290.IsSamStochasticGrad`,
  `Papers.arxiv_2308_08290.IsBoundedHeterogeneity`,
  `Papers.arxiv_2308_08290.IsBoundedGrad`,
  `Papers.arxiv_2308_08290.integral_norm_stochGrad_sq_le`:
  filtration-adapted conditional unbiasedness
  $\mu[g_{i,k}^t \mid \mathcal{F}_{\mathrm{eval}}] =^{\text{a.e.}}
  \nabla f_i(x_{\mathrm{eval}, i, k}^t)$, derived Hilbert conditional-expectation
  orthogonality identities, and Pythagorean second-moment bound
  $\mathbb{E}\|g_{i,k}^t\|^2 \le \sigma_l^2 + B^2$.
- `Papers.arxiv_2308_08290.integral_norm_prevDualVar_sq_le`,
  `Papers.arxiv_2308_08290.integral_norm_dualVar_sq_le`,
  `Papers.arxiv_2308_08290.avg_integral_norm_dualVar_sq_le`,
  `Papers.arxiv_2308_08290.integral_norm_clientMean_dualVar_sq_le`:
  Appendix Lemmas 4 and 5 establishing uniform second-moment bounds $\le \sigma_l^2 + B^2$ on
  the local dual variables $\hat{g}_i^t$ and their client mean
  $\frac{1}{m}\sum_{i=1}^m \hat{g}_i^t$.

## Source correspondence

- Section 4, Assumption `\label{smoothness}` (Assumption 1) and Appendix `\label{L-smoth}`
  (Eq. 21): `IsLSmooth`, `IsLSmooth.local_descent_le`, `IsLSmooth.globalObj_descent_le`
- Section 4, Assumption `\label{bounded_stochastic_gradient}` (Assumption 2):
  `IsAdaptedStochasticGrad`, `IsSamStochasticGrad`, `integral_norm_stochGrad_sq_le`
- Section 4, Assumption `\label{bounded_heterogeneity}` (Assumption 3):
  `IsBoundedHeterogeneity`
- Section 4, Assumption `\label{Bounded gradient}` (Assumption 4):
  `IsBoundedGrad`
- Appendix, Lemma `\label{true_global_update}` (Lemma 4):
  `integral_norm_clientMean_dualVar_sq_le`, `integral_norm_clientMean_prevDualVar_sq_le`
- Appendix, Lemma `\label{Bounded local update}` (Lemma 5):
  `integral_norm_dualVar_sq_le`, `avg_integral_norm_dualVar_sq_le`

## Formalization Notes

- Appendix Lemmas 4 and 5 (`tex/7-proof.tex` lines 70–124) invoke convexity of $\|\cdot\|^2$ on
  $\hat{g}_i^t = (1 - \gamma)\hat{g}_i^{t-1} + \gamma \sum_{k=0}^{K-1} \frac{\gamma_k}{\gamma}
  g_{i,k}^t$, which requires $0 < \eta_l \le \lambda$ so that $\gamma_k \ge 0$ and $\gamma \in
  (0, 1]$; under the looser bound $\eta_l \le 2\lambda$ stated in Theorem 1
  (`tex/4-convergence_analysis.tex` line 65), $\gamma$ vanishes at $\eta_l = 2\lambda, K = 2$ and
  $\mathbb{E}\|\hat{g}_i^0\|^2$ can strictly exceed $\sigma_l^2 + B^2$ at
  $\eta_l = \frac{3}{2}\lambda, K = 2$. Lemmas 4 and 5 are therefore proved under the sharp
  condition `η_l ≤ lam` (see `README.md#formalization-notes` Item 1).
- In DFedADMM-SAM (`tex/3-methodology.tex` lines 119–121, 143 vs `tex/7-proof.tex` line 358),
  reusing the same minibatch $\varepsilon_{i,k}^t$ for both the ascent gradient $g_{i,k,1}^t$ and
  the perturbed gradient $g_{i,k}^t$ biases $g_{i,k}^t$; `IsAdaptedStochasticGrad` and
  `IsSamStochasticGrad` formulate conditional unbiasedness given the post-perturbation filtration
  $\mathcal{F}_{\mathrm{eval}}(t, k)$ (see `README.md#formalization-notes` Item 4).
-/

public section

open scoped BigOperators InnerProductSpace Matrix ENNReal

namespace Papers.arxiv_2308_08290

open MeasureTheory

/-! ### Section 4: Standing Assumptions 1, 3, 4 and Smoothness Descent Lemmas -/

/-- $L$-smoothness assumption on the local client objectives $f_1, \dots, f_m$ with gradients
$\nabla f_1, \dots, \nabla f_m$, built directly on `TauCeti.HasLipschitzGrad`: $L \ge 0$ and each
pair `(f i, gradF i)` is $L$-smooth on $E$. -/
def IsLSmooth {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ) (f : Fin m → E → ℝ) (gradF : Fin m → E → E) : Prop :=
  0 ≤ L ∧ ∀ i : Fin m, TauCeti.HasLipschitzGrad L (f i) (gradF i)

theorem isLSmooth_def {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ) (f : Fin m → E → ℝ) (gradF : Fin m → E → E) :
    IsLSmooth L f gradF =
      (0 ≤ L ∧ ∀ i : Fin m, TauCeti.HasLipschitzGrad L (f i) (gradF i)) := by rfl

@[simp, grind =] theorem isLSmooth_iff {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ) (f : Fin m → E → ℝ) (gradF : Fin m → E → E) :
    IsLSmooth L f gradF ↔
      0 ≤ L ∧ ∀ i : Fin m, TauCeti.HasLipschitzGrad L (f i) (gradF i) := by rfl

theorem isLSmooth_iff_hasFDerivAt_lipschitz {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ) (f : Fin m → E → ℝ) (gradF : Fin m → E → E) :
    IsLSmooth L f gradF ↔
      0 ≤ L ∧ (∀ i : Fin m, ∀ x : E, HasFDerivAt (f i) (innerSL ℝ (gradF i x)) x) ∧
      ∀ i : Fin m, ∀ x y : E, ‖gradF i x - gradF i y‖ ≤ L * ‖x - y‖ := by
  simp only [isLSmooth_iff, TauCeti.hasLipschitzGrad_iff]
  constructor
  · rintro ⟨hL, hi⟩
    exact ⟨hL, fun i x ↦ (hi i).2.1 x, fun i x y ↦ (hi i).2.2 x y⟩
  · rintro ⟨hL, hd, hlip⟩
    exact ⟨hL, fun i ↦ ⟨hL, hd i, hlip i⟩⟩

theorem IsLSmooth.nonneg {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {f : Fin m → E → ℝ} {gradF : Fin m → E → E} (h : IsLSmooth L f gradF) :
    0 ≤ L := h.1

theorem IsLSmooth.hasLipschitzGrad {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {f : Fin m → E → ℝ} {gradF : Fin m → E → E} (h : IsLSmooth L f gradF) (i : Fin m) :
    TauCeti.HasLipschitzGrad L (f i) (gradF i) := h.2 i

theorem IsLSmooth.hasFDerivAt {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {f : Fin m → E → ℝ} {gradF : Fin m → E → E} (h : IsLSmooth L f gradF)
    (i : Fin m) (x : E) : HasFDerivAt (f i) (innerSL ℝ (gradF i x)) x :=
  (h.hasLipschitzGrad i).hasFDerivAt x

theorem IsLSmooth.lipschitz {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {f : Fin m → E → ℝ} {gradF : Fin m → E → E} (h : IsLSmooth L f gradF)
    (i : Fin m) (x y : E) : ‖gradF i x - gradF i y‖ ≤ L * ‖x - y‖ :=
  (h.hasLipschitzGrad i).lipschitz x y

/-- Under $L$-smoothness, each local gradient $\nabla f_i$ is continuous. -/
theorem IsLSmooth.continuous_gradF {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {f : Fin m → E → ℝ} {gradF : Fin m → E → E} (h : IsLSmooth L f gradF) (i : Fin m) :
    Continuous (gradF i) :=
  (h.hasLipschitzGrad i).continuous_grad

/-- Under $L$-smoothness, the global gradient $\nabla f = \frac{1}{m}\sum_{i=1}^m \nabla f_i$
is continuous. -/
theorem IsLSmooth.continuous_globalGrad {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {f : Fin m → E → ℝ} {gradF : Fin m → E → E} (h : IsLSmooth L f gradF) :
    Continuous (globalGrad gradF) := by
  have hgrad : ∀ i : Fin m, Continuous (gradF i) := fun i ↦ h.continuous_gradF i
  have hfun : globalGrad gradF = fun x ↦ (m : ℝ)⁻¹ • ∑ i : Fin m, gradF i x :=
    funext (globalGrad_def gradF)
  rw [hfun]
  fun_prop

/-- Under $L$-smoothness, the global objective $f(x) = \frac{1}{m}\sum_{i=1}^m f_i(x)$ has
Fréchet derivative $\langle \nabla f(x), \cdot \rangle$ at every $x \in E$. -/
theorem IsLSmooth.hasFDerivAt_globalObj {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {f : Fin m → E → ℝ} {gradF : Fin m → E → E} (h : IsLSmooth L f gradF) (x : E) :
    HasFDerivAt (globalObj f) (innerSL ℝ (globalGrad gradF x)) x := by
  have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin m, f i y)
      (∑ i : Fin m, innerSL ℝ (gradF i x)) x := by
    convert HasFDerivAt.sum (u := Finset.univ) (A := fun i y ↦ f i y)
      (A' := fun i ↦ innerSL ℝ (gradF i x)) (x := x) (fun i _ ↦ h.hasFDerivAt i x) using 1
    ext y; simp
  have hlin : (m : ℝ)⁻¹ • ∑ i : Fin m, innerSL ℝ (gradF i x) =
      innerSL ℝ (globalGrad gradF x) := by
    ext v
    simp only [smul_apply, sum_apply,
      innerSL_apply_apply, smul_eq_mul, globalGrad_def, real_inner_smul_left, sum_inner]
  have hfn : globalObj f = fun y ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, f i y := by
    ext y; rw [globalObj_def]
  rw [hfn, ← hlin]
  exact hsum.const_smul (m : ℝ)⁻¹

/-- Under $L$-smoothness, the global gradient $\nabla f = \frac{1}{m}\sum_{i=1}^m \nabla f_i$
is $L$-Lipschitz continuous. -/
theorem IsLSmooth.lipschitz_globalGrad {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {f : Fin m → E → ℝ} {gradF : Fin m → E → E} (h : IsLSmooth L f gradF) (x y : E) :
    ‖globalGrad gradF x - globalGrad gradF y‖ ≤ L * ‖x - y‖ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hdiff : globalGrad gradF x - globalGrad gradF y =
      (m : ℝ)⁻¹ • ∑ i : Fin m, (gradF i x - gradF i y) := by
    simp [← smul_sub, Finset.sum_sub_distrib]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
  calc
    (m : ℝ)⁻¹ * ‖∑ i : Fin m, (gradF i x - gradF i y)‖
      ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradF i x - gradF i y‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hm_pos.le)
    _ ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, (L * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ h.lipschitz i x y)
          (inv_nonneg.mpr hm_pos.le)
    _ = L * ‖x - y‖ := by
        simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hm_pos.ne']

/-- Quadratic upper bound (descent lemma) for an $L$-smooth local objective $f_i$:
$f_i(y) \le f_i(x) + \langle \nabla f_i(x), y - x \rangle + \frac{L}{2}\|y - x\|^2$. -/
theorem IsLSmooth.local_descent_le {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {f : Fin m → E → ℝ} {gradF : Fin m → E → E} (h : IsLSmooth L f gradF)
    (i : Fin m) (x y : E) :
    f i y ≤ f i x + ⟪gradF i x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2 :=
  (h.hasLipschitzGrad i).apply_le_add_inner_add_div_norm_sq x y

/-- Quadratic upper bound (descent lemma) for the global objective
$f(y) \le f(x) + \langle \nabla f(x), y - x \rangle + \frac{L}{2}\|y - x\|^2$. -/
theorem IsLSmooth.globalObj_descent_le {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {f : Fin m → E → ℝ} {gradF : Fin m → E → E} (h : IsLSmooth L f gradF) (x y : E) :
    globalObj f y ≤ globalObj f x + ⟪globalGrad gradF x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hsum : ∑ i : Fin m, f i y ≤
      ∑ i : Fin m, (f i x + ⟪gradF i x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2) :=
    Finset.sum_le_sum fun i _ ↦ h.local_descent_le i x y
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm_pos.le)
  have hRHS : (m : ℝ)⁻¹ * ∑ i : Fin m, (f i x + ⟪gradF i x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2) =
      globalObj f x + ⟪globalGrad gradF x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2 := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, globalObj_def, globalGrad_def, real_inner_smul_left, sum_inner]
    rw [mul_add, mul_add, ← mul_assoc (m : ℝ)⁻¹ (m : ℝ), inv_mul_cancel₀ hm_pos.ne', one_mul]
  rwa [← globalObj_def, hRHS] at hmul

/-- Bounded data heterogeneity assumption: for every client $i$ and model $x \in E$,
$\|\nabla f_i(x) - \nabla f(x)\|^2 \le \sigma_g^2$, and the client average satisfies
$\frac{1}{m}\sum_{i=1}^m \|\nabla f_i(x) - \nabla f(x)\|^2 \le \sigma_g^2$. -/
def IsBoundedHeterogeneity {m : ℕ} {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (σ_g : ℝ) (gradF : Fin m → E → E) : Prop :=
  0 ≤ σ_g ∧ (∀ i : Fin m, ∀ x : E, ‖gradF i x - globalGrad gradF x‖ ^ 2 ≤ σ_g ^ 2) ∧
  ∀ x : E, (m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradF i x - globalGrad gradF x‖ ^ 2 ≤ σ_g ^ 2

theorem isBoundedHeterogeneity_def {m : ℕ} {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (σ_g : ℝ) (gradF : Fin m → E → E) :
    IsBoundedHeterogeneity σ_g gradF =
      (0 ≤ σ_g ∧ (∀ i : Fin m, ∀ x : E, ‖gradF i x - globalGrad gradF x‖ ^ 2 ≤ σ_g ^ 2) ∧
      ∀ x : E, (m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradF i x - globalGrad gradF x‖ ^ 2 ≤ σ_g ^ 2) := by rfl

@[simp, grind =] theorem isBoundedHeterogeneity_iff {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [Module ℝ E]
    (σ_g : ℝ) (gradF : Fin m → E → E) :
    IsBoundedHeterogeneity σ_g gradF ↔
      0 ≤ σ_g ∧ (∀ i : Fin m, ∀ x : E, ‖gradF i x - globalGrad gradF x‖ ^ 2 ≤ σ_g ^ 2) ∧
      ∀ x : E, (m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradF i x - globalGrad gradF x‖ ^ 2 ≤ σ_g ^ 2 := by rfl

theorem IsBoundedHeterogeneity.nonneg {m : ℕ} {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {σ_g : ℝ} {gradF : Fin m → E → E} (h : IsBoundedHeterogeneity σ_g gradF) :
    0 ≤ σ_g := by exact h.1

theorem IsBoundedHeterogeneity.norm_sub_globalGrad_sq_le {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [Module ℝ E]
    {σ_g : ℝ} {gradF : Fin m → E → E} (h : IsBoundedHeterogeneity σ_g gradF)
    (i : Fin m) (x : E) : ‖gradF i x - globalGrad gradF x‖ ^ 2 ≤ σ_g ^ 2 := by exact h.2.1 i x

theorem IsBoundedHeterogeneity.avg_norm_sub_globalGrad_sq_le {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [Module ℝ E]
    {σ_g : ℝ} {gradF : Fin m → E → E} (h : IsBoundedHeterogeneity σ_g gradF)
    (x : E) : (m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradF i x - globalGrad gradF x‖ ^ 2 ≤ σ_g ^ 2 := by
  exact h.2.2 x

/-- Bounded gradient assumption: $B \ge 0$ and $\|\nabla f_i(x)\| \le B$ for all $i \in [m]$
and $x \in E$. -/
def IsBoundedGrad {m : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (B : ℝ) (gradF : Fin m → E → E) : Prop :=
  0 ≤ B ∧ ∀ i : Fin m, ∀ x : E, ‖gradF i x‖ ≤ B

theorem isBoundedGrad_def {m : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (B : ℝ) (gradF : Fin m → E → E) :
    IsBoundedGrad B gradF = (0 ≤ B ∧ ∀ i : Fin m, ∀ x : E, ‖gradF i x‖ ≤ B) := by rfl

@[simp, grind =] theorem isBoundedGrad_iff {m : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (B : ℝ) (gradF : Fin m → E → E) :
    IsBoundedGrad B gradF ↔ 0 ≤ B ∧ ∀ i : Fin m, ∀ x : E, ‖gradF i x‖ ≤ B := by rfl

theorem IsBoundedGrad.nonneg {m : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {B : ℝ} {gradF : Fin m → E → E} (h : IsBoundedGrad B gradF) : 0 ≤ B := by exact h.1

theorem IsBoundedGrad.norm_gradF_le {m : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {B : ℝ} {gradF : Fin m → E → E} (h : IsBoundedGrad B gradF) (i : Fin m) (x : E) :
    ‖gradF i x‖ ≤ B := by exact h.2 i x

/-- Under `IsBoundedGrad B gradF`, $\|\nabla f_i(x)\|^2 \le B^2$ for all $i$ and $x$. -/
theorem IsBoundedGrad.norm_gradF_sq_le {m : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {B : ℝ} {gradF : Fin m → E → E} (h : IsBoundedGrad B gradF) (i : Fin m) (x : E) :
    ‖gradF i x‖ ^ 2 ≤ B ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (h.norm_gradF_le i x) 2

/-- Under `IsBoundedGrad B gradF`, the global gradient satisfies $\|\nabla f(x)\| \le B$. -/
theorem IsBoundedGrad.norm_globalGrad_le {m : ℕ} [NeZero m] {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ} {gradF : Fin m → E → E} (h : IsBoundedGrad B gradF) (x : E) :
    ‖globalGrad gradF x‖ ≤ B := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  rw [globalGrad_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
  calc
    (m : ℝ)⁻¹ * ‖∑ i : Fin m, gradF i x‖
      ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradF i x‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hm_pos.le)
    _ ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ h.norm_gradF_le i x)
          (inv_nonneg.mpr hm_pos.le)
    _ = B := by simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hm_pos.ne']

/-- Under `IsBoundedGrad B gradF`, the squared global gradient norm satisfies
$\|\nabla f(x)\|^2 \le B^2$. -/
theorem IsBoundedGrad.norm_globalGrad_sq_le {m : ℕ} [NeZero m] {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ} {gradF : Fin m → E → E} (h : IsBoundedGrad B gradF) (x : E) :
    ‖globalGrad gradF x‖ ^ 2 ≤ B ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (h.norm_globalGrad_le x) 2

/-! ### Section 4, Assumption 2: Filtration-Adapted Stochastic Gradients -/

/-- Filtration-adapted bounded-variance stochastic gradient assumption: given a filtration
`ℱ` (prior to local step $k$ of round $t$) and evaluation sub-$\sigma$-algebras `ℱ_eval`
(`ℱ t k ≤ ℱ_eval t k ≤ ℱ t (k + 1) ≤ ...`, `ℱ t K ≤ ℱ (t + 1) 0`), the initial models $x_0$
are `ℱ 0 0`-strongly measurable in $L^2(\mu)$, each descent stochastic gradient $g_{i,k}^t$ is
`ℱ t (k + 1)`-strongly measurable in $L^2(\mu)$, conditionally unbiased given `ℱ_eval t k`
($\mu[g_{i,k}^t \mid \mathcal{F}_{\mathrm{eval}}(t, k)] =^{\text{a.e.}}
\nabla f_i(x_{\mathrm{eval}, i, k}^t)$),
and satisfies $\mathbb{E}\|g_{i,k}^t - \nabla f_i(x_{\mathrm{eval}, i, k}^t)\|^2 \le \sigma_l^2$. -/
def IsAdaptedStochasticGrad {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Type*} [m₀ : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (ℱ ℱ_eval : ℕ → ℕ → MeasurableSpace Ω) (K : ℕ)
    (gradF : Fin m → E → E) (x₀ : Ω → Fin m → E)
    (xEval g : Ω → ℕ → Fin m → ℕ → E) (σ_l : ℝ) : Prop :=
  0 ≤ σ_l ∧
  (∀ t k, ℱ t k ≤ ℱ_eval t k) ∧
  (∀ t k, ℱ_eval t k ≤ ℱ t (k + 1)) ∧
  (∀ t, ℱ t K ≤ ℱ (t + 1) 0) ∧
  (∀ t k, ℱ_eval t k ≤ m₀) ∧
  (∀ i : Fin m, StronglyMeasurable[ℱ 0 0] (fun ω ↦ x₀ ω i)) ∧
  (∀ i : Fin m, MeasureTheory.MemLp (fun ω ↦ x₀ ω i) 2 μ) ∧
  (∀ t i k, StronglyMeasurable[ℱ t (k + 1)] (fun ω ↦ g ω t i k)) ∧
  (∀ t i k, MeasureTheory.MemLp (fun ω ↦ g ω t i k) 2 μ) ∧
  (∀ t i k,
    μ[fun ω ↦ g ω t i k | ℱ_eval t k] =ᵐ[μ] fun ω ↦ gradF i (xEval ω t i k)) ∧
  ∀ t i k, ∫ ω, ‖g ω t i k - gradF i (xEval ω t i k)‖ ^ 2 ∂μ ≤ σ_l ^ 2

theorem isAdaptedStochasticGrad_def {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Type*} [m₀ : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (ℱ ℱ_eval : ℕ → ℕ → MeasurableSpace Ω) (K : ℕ)
    (gradF : Fin m → E → E) (x₀ : Ω → Fin m → E)
    (xEval g : Ω → ℕ → Fin m → ℕ → E) (σ_l : ℝ) :
    IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l =
      (0 ≤ σ_l ∧
      (∀ t k, ℱ t k ≤ ℱ_eval t k) ∧
      (∀ t k, ℱ_eval t k ≤ ℱ t (k + 1)) ∧
      (∀ t, ℱ t K ≤ ℱ (t + 1) 0) ∧
      (∀ t k, ℱ_eval t k ≤ m₀) ∧
      (∀ i : Fin m, StronglyMeasurable[ℱ 0 0] (fun ω ↦ x₀ ω i)) ∧
      (∀ i : Fin m, MeasureTheory.MemLp (fun ω ↦ x₀ ω i) 2 μ) ∧
      (∀ t i k, StronglyMeasurable[ℱ t (k + 1)] (fun ω ↦ g ω t i k)) ∧
      (∀ t i k, MeasureTheory.MemLp (fun ω ↦ g ω t i k) 2 μ) ∧
      (∀ t i k,
        μ[fun ω ↦ g ω t i k | ℱ_eval t k] =ᵐ[μ] fun ω ↦ gradF i (xEval ω t i k)) ∧
      ∀ t i k, ∫ ω, ‖g ω t i k - gradF i (xEval ω t i k)‖ ^ 2 ∂μ ≤ σ_l ^ 2) := by rfl

@[simp, grind =] theorem isAdaptedStochasticGrad_iff {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Type*} [m₀ : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (ℱ ℱ_eval : ℕ → ℕ → MeasurableSpace Ω) (K : ℕ)
    (gradF : Fin m → E → E) (x₀ : Ω → Fin m → E)
    (xEval g : Ω → ℕ → Fin m → ℕ → E) (σ_l : ℝ) :
    IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l ↔
      0 ≤ σ_l ∧
      (∀ t k, ℱ t k ≤ ℱ_eval t k) ∧
      (∀ t k, ℱ_eval t k ≤ ℱ t (k + 1)) ∧
      (∀ t, ℱ t K ≤ ℱ (t + 1) 0) ∧
      (∀ t k, ℱ_eval t k ≤ m₀) ∧
      (∀ i : Fin m, StronglyMeasurable[ℱ 0 0] (fun ω ↦ x₀ ω i)) ∧
      (∀ i : Fin m, MeasureTheory.MemLp (fun ω ↦ x₀ ω i) 2 μ) ∧
      (∀ t i k, StronglyMeasurable[ℱ t (k + 1)] (fun ω ↦ g ω t i k)) ∧
      (∀ t i k, MeasureTheory.MemLp (fun ω ↦ g ω t i k) 2 μ) ∧
      (∀ t i k,
        μ[fun ω ↦ g ω t i k | ℱ_eval t k] =ᵐ[μ] fun ω ↦ gradF i (xEval ω t i k)) ∧
      ∀ t i k, ∫ ω, ‖g ω t i k - gradF i (xEval ω t i k)‖ ^ 2 ∂μ ≤ σ_l ^ 2 := by rfl

/-- Two-stage filtration-adapted stochastic gradient assumption for DFedADMM-SAM: both the ascent
stochastic gradient $g_{i,k,1}^t$ (evaluated at $x_{i,k}^t$ given $\mathcal{F}(t, k)$ and adapted
to $\mathcal{F}_{\mathrm{pert}}(t, k)$) and the descent stochastic gradient $g_{i,k}^t$ (evaluated
at $\breve{x}_{i,k}^t$ given $\mathcal{F}_{\mathrm{pert}}(t, k)$ and adapted to
$\mathcal{F}(t, k + 1)$) are conditionally unbiased with variance at most $\sigma_l^2$. -/
def IsSamStochasticGrad {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Type*} [m₀ : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (ℱ ℱ_pert : ℕ → ℕ → MeasurableSpace Ω)
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    (gradF : Fin m → E → E) (x₀ : Ω → Fin m → E)
    (xEval g₁ g : Ω → ℕ → Fin m → ℕ → E) (σ_l : ℝ) : Prop :=
  IsAdaptedStochasticGrad μ ℱ ℱ_pert K gradF x₀ xEval g σ_l ∧
  (∀ t i k, StronglyMeasurable[ℱ_pert t k] (fun ω ↦ g₁ ω t i k)) ∧
  (∀ t i k, MeasureTheory.MemLp (fun ω ↦ g₁ ω t i k) 2 μ) ∧
  (∀ t i k,
    μ[fun ω ↦ g₁ ω t i k | ℱ t k] =ᵐ[μ]
      fun ω ↦ gradF i (localIterModel W η_l lam K (x₀ ω) (g ω) t i k)) ∧
  ∀ t i k,
    ∫ ω, ‖g₁ ω t i k - gradF i (localIterModel W η_l lam K (x₀ ω) (g ω) t i k)‖ ^ 2 ∂μ ≤
      σ_l ^ 2

theorem isSamStochasticGrad_def {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Type*} [m₀ : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (ℱ ℱ_pert : ℕ → ℕ → MeasurableSpace Ω)
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    (gradF : Fin m → E → E) (x₀ : Ω → Fin m → E)
    (xEval g₁ g : Ω → ℕ → Fin m → ℕ → E) (σ_l : ℝ) :
    IsSamStochasticGrad μ ℱ ℱ_pert W η_l lam K gradF x₀ xEval g₁ g σ_l =
      (IsAdaptedStochasticGrad μ ℱ ℱ_pert K gradF x₀ xEval g σ_l ∧
      (∀ t i k, StronglyMeasurable[ℱ_pert t k] (fun ω ↦ g₁ ω t i k)) ∧
      (∀ t i k, MeasureTheory.MemLp (fun ω ↦ g₁ ω t i k) 2 μ) ∧
      (∀ t i k,
        μ[fun ω ↦ g₁ ω t i k | ℱ t k] =ᵐ[μ]
          fun ω ↦ gradF i (localIterModel W η_l lam K (x₀ ω) (g ω) t i k)) ∧
      ∀ t i k,
        ∫ ω, ‖g₁ ω t i k - gradF i (localIterModel W η_l lam K (x₀ ω) (g ω) t i k)‖ ^ 2 ∂μ ≤
          σ_l ^ 2) := by rfl

@[simp, grind =] theorem isSamStochasticGrad_iff {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Type*} [m₀ : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (ℱ ℱ_pert : ℕ → ℕ → MeasurableSpace Ω)
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    (gradF : Fin m → E → E) (x₀ : Ω → Fin m → E)
    (xEval g₁ g : Ω → ℕ → Fin m → ℕ → E) (σ_l : ℝ) :
    IsSamStochasticGrad μ ℱ ℱ_pert W η_l lam K gradF x₀ xEval g₁ g σ_l ↔
      IsAdaptedStochasticGrad μ ℱ ℱ_pert K gradF x₀ xEval g σ_l ∧
      (∀ t i k, StronglyMeasurable[ℱ_pert t k] (fun ω ↦ g₁ ω t i k)) ∧
      (∀ t i k, MeasureTheory.MemLp (fun ω ↦ g₁ ω t i k) 2 μ) ∧
      (∀ t i k,
        μ[fun ω ↦ g₁ ω t i k | ℱ t k] =ᵐ[μ]
          fun ω ↦ gradF i (localIterModel W η_l lam K (x₀ ω) (g ω) t i k)) ∧
      ∀ t i k,
        ∫ ω, ‖g₁ ω t i k - gradF i (localIterModel W η_l lam K (x₀ ω) (g ω) t i k)‖ ^ 2 ∂μ ≤
          σ_l ^ 2 := by rfl

/-! ### $L^2(\mu)$ Integrability, Adaptation, and Conditional-Expectation Orthogonality -/

/-- If $X \in L^2(\mu; E)$, then $\omega \mapsto \|X(\omega)\|^2$ is Bochner integrable. -/
theorem memLp_two_integrable_norm_sq {E : Type*} [NormedAddCommGroup E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {X : Ω → E} (hX : MeasureTheory.MemLp X 2 μ) :
    MeasureTheory.Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ :=
  hX.norm.integrable_sq

/-- If $X, Y \in L^2(\mu; E)$, then $\omega \mapsto \langle X(\omega), Y(\omega) \rangle$ is
Bochner integrable. -/
theorem memLp_two_integrable_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {X Y : Ω → E} (hX : MeasureTheory.MemLp X 2 μ) (hY : MeasureTheory.MemLp Y 2 μ) :
    MeasureTheory.Integrable (fun ω ↦ ⟪X ω, Y ω⟫_ℝ) μ := by
  have hpol : (fun ω ↦ ⟪X ω, Y ω⟫_ℝ) =
      fun ω ↦ (2 : ℝ)⁻¹ * (‖X ω + Y ω‖ ^ 2 - ‖X ω‖ ^ 2 - ‖Y ω‖ ^ 2) := by
    ext ω; rw [norm_add_sq_real]; ring
  rw [hpol]
  exact (((hX.add hY).norm.integrable_sq.sub hX.norm.integrable_sq).sub
    hY.norm.integrable_sq).const_mul (2 : ℝ)⁻¹

private theorem memLp_localPrimalStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (η_l lam : ℝ) {xInit gHat x g : Ω → E}
    (hxInit : MeasureTheory.MemLp xInit 2 μ) (hgHat : MeasureTheory.MemLp gHat 2 μ)
    (hx : MeasureTheory.MemLp x 2 μ) (hg : MeasureTheory.MemLp g 2 μ) :
    MeasureTheory.MemLp (fun ω ↦ localPrimalStep η_l lam (xInit ω) (gHat ω) (x ω) (g ω)) 2 μ := by
  simp_rw [localPrimalStep_def]
  exact hx.sub (((hg.sub hgHat).add ((hx.sub hxInit).const_smul lam⁻¹)).const_smul η_l)

private theorem memLp_localPrimalIter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (η_l lam : ℝ) {xInit gHat : Ω → E} {g : Ω → ℕ → E}
    (hxInit : MeasureTheory.MemLp xInit 2 μ) (hgHat : MeasureTheory.MemLp gHat 2 μ)
    (hg : ∀ k, MeasureTheory.MemLp (fun ω ↦ g ω k) 2 μ) (k : ℕ) :
    MeasureTheory.MemLp (fun ω ↦ localPrimalIter η_l lam (xInit ω) (gHat ω) (g ω) k) 2 μ := by
  induction k with
  | zero => simpa using hxInit
  | succ k ih => simpa using memLp_localPrimalStep η_l lam hxInit hgHat ih (hg k)

private theorem memLp_dualUpdate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (lam : ℝ) {xInit xK gHat : Ω → E}
    (hxInit : MeasureTheory.MemLp xInit 2 μ) (hxK : MeasureTheory.MemLp xK 2 μ)
    (hgHat : MeasureTheory.MemLp gHat 2 μ) :
    MeasureTheory.MemLp (fun ω ↦ dualUpdate lam (xInit ω) (xK ω) (gHat ω)) 2 μ := by
  simp_rw [dualUpdate_def]
  exact hgHat.sub ((hxK.sub hxInit).const_smul lam⁻¹)

private theorem memLp_preCommModel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (lam : ℝ) {xK gHat : Ω → E}
    (hxK : MeasureTheory.MemLp xK 2 μ) (hgHat : MeasureTheory.MemLp gHat 2 μ) :
    MeasureTheory.MemLp (fun ω ↦ preCommModel lam (xK ω) (gHat ω)) 2 μ := by
  simp_rw [preCommModel_def]
  exact hxK.sub (hgHat.const_smul lam)

private theorem memLp_gossipUpdate {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (W : Matrix (Fin m) (Fin m) ℝ) {z : Ω → Fin m → E}
    (hz : ∀ l : Fin m, MeasureTheory.MemLp (fun ω ↦ z ω l) 2 μ) (i : Fin m) :
    MeasureTheory.MemLp (fun ω ↦ gossipUpdate W (z ω) i) 2 μ := by
  simp_rw [gossipUpdate_def]
  exact MeasureTheory.memLp_finsetSum Finset.univ fun l _ ↦ (hz l).const_smul (W i l)

/-- $L^2(\mu)$ preservation for the client mean $\overline{x} = \frac{1}{m}\sum_{i=1}^m x_i$. -/
theorem memLp_clientMean {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {x : Ω → Fin m → E} (hx : ∀ i : Fin m, MeasureTheory.MemLp (fun ω ↦ x ω i) 2 μ) :
    MeasureTheory.MemLp (fun ω ↦ clientMean (x ω)) 2 μ := by
  simp_rw [clientMean_def]
  exact (MeasureTheory.memLp_finsetSum Finset.univ fun i _ ↦ hx i).const_smul (m : ℝ)⁻¹

private theorem memLp_clientModel_and_prevDualVar {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    {x₀ : Ω → Fin m → E} {g : Ω → ℕ → Fin m → ℕ → E}
    (hx₀ : ∀ i : Fin m, MeasureTheory.MemLp (fun ω ↦ x₀ ω i) 2 μ)
    (hg : ∀ t i k, MeasureTheory.MemLp (fun ω ↦ g ω t i k) 2 μ) (t : ℕ) :
    (∀ i : Fin m, MeasureTheory.MemLp (fun ω ↦ clientModel W η_l lam K (x₀ ω) (g ω) t i) 2 μ) ∧
      ∀ i : Fin m, MeasureTheory.MemLp (fun ω ↦ prevDualVar W η_l lam K (x₀ ω) (g ω) t i) 2 μ := by
  induction t with
  | zero =>
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · simpa using hx₀ i
    · simp
  | succ t ih =>
    have hxK : ∀ i : Fin m,
        MeasureTheory.MemLp (fun ω ↦ localIterModel W η_l lam K (x₀ ω) (g ω) t i K) 2 μ :=
      fun i ↦ by
      simp_rw [localIterModel_def]
      exact memLp_localPrimalIter η_l lam (ih.1 i) (ih.2 i) (hg t i) K
    have hdual : ∀ i : Fin m,
        MeasureTheory.MemLp (fun ω ↦ dualVar W η_l lam K (x₀ ω) (g ω) t i) 2 μ := fun i ↦ by
      simp_rw [dualVar_def]
      exact memLp_dualUpdate lam (ih.1 i) (hxK i) (ih.2 i)
    have hz : ∀ i : Fin m,
        MeasureTheory.MemLp (fun ω ↦ preCommVar W η_l lam K (x₀ ω) (g ω) t i) 2 μ := fun i ↦ by
      simp_rw [preCommVar_def]
      exact memLp_preCommModel lam (hxK i) (ih.2 i)
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · simpa [clientModel_succ] using memLp_gossipUpdate W hz i
    · simpa [prevDualVar_succ] using hdual i

/-- Every round-$t$ client model $x_i^t$ belongs to $L^2(\mu; E)$. -/
theorem memLp_clientModel {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    {x₀ : Ω → Fin m → E} {g : Ω → ℕ → Fin m → ℕ → E}
    (hx₀ : ∀ i : Fin m, MeasureTheory.MemLp (fun ω ↦ x₀ ω i) 2 μ)
    (hg : ∀ t i k, MeasureTheory.MemLp (fun ω ↦ g ω t i k) 2 μ) (t : ℕ) (i : Fin m) :
    MeasureTheory.MemLp (fun ω ↦ clientModel W η_l lam K (x₀ ω) (g ω) t i) 2 μ :=
  (memLp_clientModel_and_prevDualVar W η_l lam K hx₀ hg t).1 i

/-- Every round-$t$ previous dual variable $\hat{g}_i^{t-1}$ belongs to $L^2(\mu; E)$. -/
theorem memLp_prevDualVar {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    {x₀ : Ω → Fin m → E} {g : Ω → ℕ → Fin m → ℕ → E}
    (hx₀ : ∀ i : Fin m, MeasureTheory.MemLp (fun ω ↦ x₀ ω i) 2 μ)
    (hg : ∀ t i k, MeasureTheory.MemLp (fun ω ↦ g ω t i k) 2 μ) (t : ℕ) (i : Fin m) :
    MeasureTheory.MemLp (fun ω ↦ prevDualVar W η_l lam K (x₀ ω) (g ω) t i) 2 μ :=
  (memLp_clientModel_and_prevDualVar W η_l lam K hx₀ hg t).2 i

/-- Every local iterate $x_{i,k}^t$ belongs to $L^2(\mu; E)$. -/
theorem memLp_localIterModel {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    {x₀ : Ω → Fin m → E} {g : Ω → ℕ → Fin m → ℕ → E}
    (hx₀ : ∀ i : Fin m, MeasureTheory.MemLp (fun ω ↦ x₀ ω i) 2 μ)
    (hg : ∀ t i k, MeasureTheory.MemLp (fun ω ↦ g ω t i k) 2 μ) (t : ℕ) (i : Fin m) (k : ℕ) :
    MeasureTheory.MemLp (fun ω ↦ localIterModel W η_l lam K (x₀ ω) (g ω) t i k) 2 μ := by
  simp_rw [localIterModel_def]
  exact memLp_localPrimalIter η_l lam (memLp_clientModel W η_l lam K hx₀ hg t i)
    (memLp_prevDualVar W η_l lam K hx₀ hg t i) (hg t i) k

/-- Every updated dual variable $\hat{g}_i^t$ belongs to $L^2(\mu; E)$. -/
theorem memLp_dualVar {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    {x₀ : Ω → Fin m → E} {g : Ω → ℕ → Fin m → ℕ → E}
    (hx₀ : ∀ i : Fin m, MeasureTheory.MemLp (fun ω ↦ x₀ ω i) 2 μ)
    (hg : ∀ t i k, MeasureTheory.MemLp (fun ω ↦ g ω t i k) 2 μ) (t : ℕ) (i : Fin m) :
    MeasureTheory.MemLp (fun ω ↦ dualVar W η_l lam K (x₀ ω) (g ω) t i) 2 μ := by
  simp_rw [dualVar_def]
  exact memLp_dualUpdate lam (memLp_clientModel W η_l lam K hx₀ hg t i)
    (memLp_localIterModel W η_l lam K hx₀ hg t i K) (memLp_prevDualVar W η_l lam K hx₀ hg t i)

/-- Every pre-communication state $z_i^t$ belongs to $L^2(\mu; E)$. -/
theorem memLp_preCommVar {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    {x₀ : Ω → Fin m → E} {g : Ω → ℕ → Fin m → ℕ → E}
    (hx₀ : ∀ i : Fin m, MeasureTheory.MemLp (fun ω ↦ x₀ ω i) 2 μ)
    (hg : ∀ t i k, MeasureTheory.MemLp (fun ω ↦ g ω t i k) 2 μ) (t : ℕ) (i : Fin m) :
    MeasureTheory.MemLp (fun ω ↦ preCommVar W η_l lam K (x₀ ω) (g ω) t i) 2 μ := by
  simp_rw [preCommVar_def]
  exact memLp_preCommModel lam (memLp_localIterModel W η_l lam K hx₀ hg t i K)
    (memLp_prevDualVar W η_l lam K hx₀ hg t i)

/-- Every averaged client model $\overline{x^t}$ belongs to $L^2(\mu; E)$. -/
theorem memLp_avgModel {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    {x₀ : Ω → Fin m → E} {g : Ω → ℕ → Fin m → ℕ → E}
    (hx₀ : ∀ i : Fin m, MeasureTheory.MemLp (fun ω ↦ x₀ ω i) 2 μ)
    (hg : ∀ t i k, MeasureTheory.MemLp (fun ω ↦ g ω t i k) 2 μ) (t : ℕ) :
    MeasureTheory.MemLp (fun ω ↦ avgModel W η_l lam K (x₀ ω) (g ω) t) 2 μ := by
  simp_rw [avgModel_def]
  exact memLp_clientMean (memLp_clientModel W η_l lam K hx₀ hg t)

/-- Every auxiliary sequence iterate $w^t$ belongs to $L^2(\mu; E)$. -/
theorem memLp_auxSeqW {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (K : ℕ)
    {x₀ : Ω → Fin m → E} {g : Ω → ℕ → Fin m → ℕ → E}
    (hx₀ : ∀ i : Fin m, MeasureTheory.MemLp (fun ω ↦ x₀ ω i) 2 μ)
    (hg : ∀ t i k, MeasureTheory.MemLp (fun ω ↦ g ω t i k) 2 μ) (t : ℕ) :
    MeasureTheory.MemLp (fun ω ↦ auxSeqW W η_l lam K (x₀ ω) (g ω) t) 2 μ := by
  simp_rw [auxSeqW_def]
  exact (memLp_avgModel W η_l lam K hx₀ hg t).sub
    ((memLp_clientMean (memLp_prevDualVar W η_l lam K hx₀ hg t)).const_smul
      (lam * ((1 - totalWeight η_l lam K) / totalWeight η_l lam K)))

/-- Under $L$-smoothness on a finite measure space, composing $\nabla f_i$ with any
$X \in L^2(\mu; E)$ yields a random vector in $L^2(\mu; E)$. -/
theorem IsLSmooth.memLp_gradF_comp {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsFiniteMeasure μ]
    {L : ℝ} {f : Fin m → E → ℝ} {gradF : Fin m → E → E} (hL : IsLSmooth L f gradF)
    (i : Fin m) {X : Ω → E} (hX : MeasureTheory.MemLp X 2 μ) :
    MeasureTheory.MemLp (fun ω ↦ gradF i (X ω)) 2 μ := by
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun ω ↦ gradF i (X ω)) μ :=
    (hL.continuous_gradF i).comp_aestronglyMeasurable hX.aestronglyMeasurable
  have hdom : MeasureTheory.MemLp (fun ω ↦ L * ‖X ω‖ + ‖gradF i 0‖) 2 μ :=
    (hX.norm.const_mul L).add (MeasureTheory.memLp_const ‖gradF i 0‖)
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  calc
    ‖gradF i (X ω)‖ = ‖(gradF i (X ω) - gradF i 0) + gradF i 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖gradF i (X ω) - gradF i 0‖ + ‖gradF i 0‖ := norm_add_le _ _
    _ ≤ L * ‖X ω‖ + ‖gradF i 0‖ := by
        have h0 := hL.lipschitz i (X ω) 0
        rw [sub_zero] at h0; linarith

/-- Under $L$-smoothness on a finite measure space, composing the global gradient $\nabla f$
with any $X \in L^2(\mu; E)$ yields a random vector in $L^2(\mu; E)$. -/
theorem IsLSmooth.memLp_globalGrad_comp {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsFiniteMeasure μ]
    {L : ℝ} {f : Fin m → E → ℝ} {gradF : Fin m → E → E} (hL : IsLSmooth L f gradF)
    {X : Ω → E} (hX : MeasureTheory.MemLp X 2 μ) :
    MeasureTheory.MemLp (fun ω ↦ globalGrad gradF (X ω)) 2 μ := by
  simp_rw [globalGrad_def]
  exact (MeasureTheory.memLp_finsetSum Finset.univ
    fun i _ ↦ hL.memLp_gradF_comp i hX).const_smul (m : ℝ)⁻¹

/-- Under $L$-smoothness on a finite measure space, composing $f_i$ with any $X \in L^2(\mu; E)$
is Bochner integrable. -/
theorem IsLSmooth.integrable_localObj_comp {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsFiniteMeasure μ]
    {L : ℝ} {f : Fin m → E → ℝ} {gradF : Fin m → E → E} (hL : IsLSmooth L f gradF)
    (i : Fin m) {X : Ω → E} (hX : MeasureTheory.MemLp X 2 μ) :
    MeasureTheory.Integrable (fun ω ↦ f i (X ω)) μ := by
  have hcont : Continuous (f i) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hL.hasFDerivAt i x).continuousAt
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun ω ↦ f i (X ω)) μ :=
    hcont.comp_aestronglyMeasurable hX.aestronglyMeasurable
  have hX_int : MeasureTheory.Integrable (fun ω ↦ ‖X ω‖) μ := (hX.integrable one_le_two).norm
  have hdom : MeasureTheory.Integrable
      (fun ω ↦ |f i 0| + ‖gradF i 0‖ * ‖X ω‖ + (3 * L / 2) * ‖X ω‖ ^ 2) μ :=
    ((MeasureTheory.integrable_const |f i 0|).add (hX_int.const_mul ‖gradF i 0‖)).add
      (hX.norm.integrable_sq.const_mul (3 * L / 2))
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  have hL0 := hL.nonneg
  have hsq_nonneg : 0 ≤ ‖X ω‖ ^ 2 := sq_nonneg _
  constructor
  · have hd := hL.local_descent_le i (X ω) 0
    rw [zero_sub, norm_neg] at hd
    have hcs : ⟪gradF i (X ω), -X ω⟫_ℝ ≤ (L * ‖X ω‖ + ‖gradF i 0‖) * ‖X ω‖ := by
      calc
        ⟪gradF i (X ω), -X ω⟫_ℝ ≤ ‖gradF i (X ω)‖ * ‖-X ω‖ := real_inner_le_norm _ _
        _ = ‖gradF i (X ω)‖ * ‖X ω‖ := by rw [norm_neg]
        _ ≤ (‖gradF i (X ω) - gradF i 0‖ + ‖gradF i 0‖) * ‖X ω‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            calc
              ‖gradF i (X ω)‖ = ‖(gradF i (X ω) - gradF i 0) + gradF i 0‖ := by rw [sub_add_cancel]
              _ ≤ ‖gradF i (X ω) - gradF i 0‖ + ‖gradF i 0‖ := norm_add_le _ _
        _ ≤ (L * ‖X ω‖ + ‖gradF i 0‖) * ‖X ω‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            have hlip := hL.lipschitz i (X ω) 0
            rw [sub_zero] at hlip; linarith
    have hcs' : ⟪gradF i (X ω), -X ω⟫_ℝ ≤ L * ‖X ω‖ ^ 2 + ‖gradF i 0‖ * ‖X ω‖ := by
      linarith [hcs, show (L * ‖X ω‖ + ‖gradF i 0‖) * ‖X ω‖ =
        L * ‖X ω‖ ^ 2 + ‖gradF i 0‖ * ‖X ω‖ by ring]
    have hneg_abs : -|f i 0| ≤ f i 0 := neg_abs_le (f i 0)
    have hL_nonneg : 0 ≤ L * ‖X ω‖ ^ 2 := mul_nonneg hL0 hsq_nonneg
    linarith
  · have hd := hL.local_descent_le i 0 (X ω)
    rw [sub_zero] at hd
    have hcs : ⟪gradF i 0, X ω⟫_ℝ ≤ ‖gradF i 0‖ * ‖X ω‖ := real_inner_le_norm _ _
    have habs : f i 0 ≤ |f i 0| := le_abs_self (f i 0)
    have hL_nonneg : 0 ≤ L * ‖X ω‖ ^ 2 := mul_nonneg hL0 hsq_nonneg
    linarith

/-- Under $L$-smoothness on a finite measure space, composing the global objective $f$ with any
$X \in L^2(\mu; E)$ is Bochner integrable. -/
theorem IsLSmooth.integrable_globalObj_comp {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsFiniteMeasure μ]
    {L : ℝ} {f : Fin m → E → ℝ} {gradF : Fin m → E → E} (hL : IsLSmooth L f gradF)
    {X : Ω → E} (hX : MeasureTheory.MemLp X 2 μ) :
    MeasureTheory.Integrable (fun ω ↦ globalObj f (X ω)) μ := by
  simp_rw [globalObj_def]
  exact (MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
    hL.integrable_localObj_comp i hX).const_mul (m : ℝ)⁻¹

private theorem stronglyMeasurable_finset_sum {ι E : Type*}
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    {Ω : Type*} {m : MeasurableSpace Ω}
    (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, StronglyMeasurable[m] (f i)) :
    StronglyMeasurable[m] (fun ω ↦ ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact MeasureTheory.stronglyMeasurable_const
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact h1.add h2

/-- General Hilbert-space conditional-unbiasedness orthogonality: if
$\mu[X \mid m] =^{\text{a.e.}} G$ and $Z$ is $m$-strongly measurable in $L^2(\mu)$, then
$\int \langle Z, X - G \rangle\,\mathrm{d}\mu = 0$. -/
theorem integral_inner_sub_eq_zero_of_condExp_ae_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {X G Z : Ω → E} (hX : MeasureTheory.MemLp X 2 μ)
    (hcond : μ[X | m] =ᵐ[μ] G)
    (hZ_sm : StronglyMeasurable[m] Z)
    (hZ_lp : MeasureTheory.MemLp Z 2 μ) :
    ∫ ω, ⟪Z ω, X ω - G ω⟫_ℝ ∂μ = 0 := by
  have h0 := ProbabilityTheory.integral_inner_sub_condExp_eq_zero hm hX
    hZ_sm.aestronglyMeasurable hZ_lp
  have hae : (fun ω ↦ ⟪Z ω, X ω - G ω⟫_ℝ) =ᵐ[μ] fun ω ↦ ⟪X ω - μ[X | m] ω, Z ω⟫_ℝ := by
    filter_upwards [hcond] with ω hω
    rw [← hω, real_inner_comm]
  exact (MeasureTheory.integral_congr_ae hae).trans h0

/-- General Hilbert-space Pythagorean second-moment bound from conditional unbiasedness: if
$\mu[X \mid m] =^{\text{a.e.}} G$, $\int \|X - G\|^2 \le \sigma_l^2$, and $\|G(\omega)\| \le B$
for all $\omega$, then $\int \|X\|^2 \le \sigma_l^2 + B^2$. -/
theorem integral_norm_sq_le_of_condExp_ae_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {X G : Ω → E} {σ_l B : ℝ}
    (hX : MeasureTheory.MemLp X 2 μ)
    (hcond : μ[X | m] =ᵐ[μ] G)
    (hvar : ∫ ω, ‖X ω - G ω‖ ^ 2 ∂μ ≤ σ_l ^ 2)
    (hG_le : ∀ ω, ‖G ω‖ ^ 2 ≤ B ^ 2) :
    ∫ ω, ‖X ω‖ ^ 2 ∂μ ≤ σ_l ^ 2 + B ^ 2 := by
  have hpyth := ProbabilityTheory.integral_norm_sub_condExp_sq hm hX
  have hres_eq : ∫ ω, ‖X ω - μ[X | m] ω‖ ^ 2 ∂μ = ∫ ω, ‖X ω - G ω‖ ^ 2 ∂μ := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hcond] with ω hω
    rw [hω]
  have hcond_eq : ∫ ω, ‖μ[X | m] ω‖ ^ 2 ∂μ = ∫ ω, ‖G ω‖ ^ 2 ∂μ := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hcond] with ω hω
    rw [hω]
  have hG_lp : MeasureTheory.MemLp G 2 μ := (hX.condExp one_le_two).ae_eq hcond
  have hG_bound : ∫ ω, ‖G ω‖ ^ 2 ∂μ ≤ B ^ 2 := by
    calc
      ∫ ω, ‖G ω‖ ^ 2 ∂μ ≤ ∫ _ω, B ^ 2 ∂μ :=
        MeasureTheory.integral_mono hG_lp.norm.integrable_sq
          (MeasureTheory.integrable_const (B ^ 2)) hG_le
      _ = B ^ 2 := by simp
  linarith

namespace IsAdaptedStochasticGrad

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
  {ℱ ℱ_eval : ℕ → ℕ → MeasurableSpace Ω} {K : ℕ}
  {gradF : Fin m → E → E} {x₀ : Ω → Fin m → E}
  {xEval g : Ω → ℕ → Fin m → ℕ → E} {σ_l : ℝ}

theorem nonneg (h : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l) :
    0 ≤ σ_l := by exact h.1

theorem le_eval (h : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (t k : ℕ) : ℱ t k ≤ ℱ_eval t k := by exact h.2.1 t k

theorem eval_le_succ (h : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (t k : ℕ) : ℱ_eval t k ≤ ℱ t (k + 1) := by exact h.2.2.1 t k

theorem step_le_succ (h : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (t k : ℕ) : ℱ t k ≤ ℱ t (k + 1) :=
  (h.le_eval t k).trans (h.eval_le_succ t k)

theorem step_mono (h : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (t : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : ℱ t k₁ ≤ ℱ t k₂ := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (h.step_le_succ t _)

theorem round_le_next (h : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (t : ℕ) : ℱ t K ≤ ℱ (t + 1) 0 := by exact h.2.2.2.1 t

theorem eval_le_ambient (h : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (t k : ℕ) : ℱ_eval t k ≤ m₀ := by exact h.2.2.2.2.1 t k

theorem step_le_ambient (h : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (t k : ℕ) : ℱ t k ≤ m₀ :=
  (h.le_eval t k).trans (h.eval_le_ambient t k)

theorem stronglyMeasurable_x₀ (h : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (i : Fin m) : StronglyMeasurable[ℱ 0 0] (fun ω ↦ x₀ ω i) := by
  exact h.2.2.2.2.2.1 i

theorem memLp_x₀ (h : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (i : Fin m) : MeasureTheory.MemLp (fun ω ↦ x₀ ω i) 2 μ := by exact h.2.2.2.2.2.2.1 i

theorem stronglyMeasurable_g (h : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (t : ℕ) (i : Fin m) (k : ℕ) :
    StronglyMeasurable[ℱ t (k + 1)] (fun ω ↦ g ω t i k) := by
  exact h.2.2.2.2.2.2.2.1 t i k

theorem memLp_g (h : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (t : ℕ) (i : Fin m) (k : ℕ) : MeasureTheory.MemLp (fun ω ↦ g ω t i k) 2 μ := by
  exact h.2.2.2.2.2.2.2.2.1 t i k

theorem condExp_ae_eq (h : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (t : ℕ) (i : Fin m) (k : ℕ) :
    μ[fun ω ↦ g ω t i k | ℱ_eval t k] =ᵐ[μ] fun ω ↦ gradF i (xEval ω t i k) := by
  exact h.2.2.2.2.2.2.2.2.2.1 t i k

theorem integral_norm_sub_sq_le (h : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (t : ℕ) (i : Fin m) (k : ℕ) :
    ∫ ω, ‖g ω t i k - gradF i (xEval ω t i k)‖ ^ 2 ∂μ ≤ σ_l ^ 2 := by
  exact h.2.2.2.2.2.2.2.2.2.2 t i k

/-- Derived $L^2(\mu)$ membership of $\nabla f_i(x_{\mathrm{eval}, i, k}^t)$ from conditional
expectation contraction in $L^2(\mu)$. -/
theorem memLp_gradF_xEval [CompleteSpace E]
    (h : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (t : ℕ) (i : Fin m) (k : ℕ) :
    MeasureTheory.MemLp (fun ω ↦ gradF i (xEval ω t i k)) 2 μ :=
  ((h.memLp_g t i k).condExp one_le_two).ae_eq (h.condExp_ae_eq t i k)

/-- Unconditional zero-mean property
$\mathbb{E}[g_{i,k}^t - \nabla f_i(x_{\mathrm{eval}, i, k}^t)] = 0$
derived from the law of total expectation. -/
theorem integral_sub_eq_zero [CompleteSpace E] [MeasureTheory.IsFiniteMeasure μ]
    (h : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (t : ℕ) (i : Fin m) (k : ℕ) :
    ∫ ω, (g ω t i k - gradF i (xEval ω t i k)) ∂μ = 0 := by
  have hg_int : MeasureTheory.Integrable (fun ω ↦ g ω t i k) μ :=
    (h.memLp_g t i k).integrable one_le_two
  have hG_int : MeasureTheory.Integrable (fun ω ↦ gradF i (xEval ω t i k)) μ :=
    (h.memLp_gradF_xEval t i k).integrable one_le_two
  rw [MeasureTheory.integral_sub hg_int hG_int]
  have hce := MeasureTheory.integral_congr_ae (h.condExp_ae_eq t i k)
  rw [MeasureTheory.integral_condExp (h.eval_le_ambient t k)] at hce
  rw [← hce, sub_self]

/-- Derived orthogonality $\mathbb{E}\langle \nabla f_i(x_{\mathrm{eval}, i, k}^t),
g_{i,k}^t - \nabla f_i(x_{\mathrm{eval}, i, k}^t) \rangle = 0$. -/
theorem integral_inner_gradF_sub_eq_zero [CompleteSpace E] [MeasureTheory.IsFiniteMeasure μ]
    (h : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (t : ℕ) (i : Fin m) (k : ℕ) :
    ∫ ω, ⟪gradF i (xEval ω t i k), g ω t i k - gradF i (xEval ω t i k)⟫_ℝ ∂μ = 0 := by
  have h0 := ProbabilityTheory.integral_inner_sub_condExp_eq_zero (h.eval_le_ambient t k)
    (h.memLp_g t i k) MeasureTheory.stronglyMeasurable_condExp.aestronglyMeasurable
    ((h.memLp_g t i k).condExp one_le_two)
  have hae : (fun ω ↦ ⟪gradF i (xEval ω t i k), g ω t i k - gradF i (xEval ω t i k)⟫_ℝ) =ᵐ[μ]
      fun ω ↦ ⟪g ω t i k - μ[fun ω' ↦ g ω' t i k | ℱ_eval t k] ω,
        μ[fun ω' ↦ g ω' t i k | ℱ_eval t k] ω⟫_ℝ := by
    filter_upwards [h.condExp_ae_eq t i k] with ω hω
    rw [← hω, real_inner_comm]
  exact (MeasureTheory.integral_congr_ae hae).trans h0

private theorem stronglyMeasurable_localPrimalIter
    (h : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (η_l lam : ℝ) (t : ℕ) (i : Fin m) {xInit gHat : Ω → E}
    (hxInit : StronglyMeasurable[ℱ t 0] xInit)
    (hgHat : StronglyMeasurable[ℱ t 0] gHat) (k : ℕ) :
    StronglyMeasurable[ℱ t k]
      (fun ω ↦ localPrimalIter η_l lam (xInit ω) (gHat ω) (g ω t i) k) := by
  induction k with
  | zero => simpa using hxInit
  | succ k ih =>
    simp_rw [localPrimalIter_succ, localPrimalStep_def]
    have hxInit' := hxInit.mono (h.step_mono t (Nat.zero_le (k + 1)))
    have hgHat' := hgHat.mono (h.step_mono t (Nat.zero_le (k + 1)))
    have ih' := ih.mono (h.step_le_succ t k)
    have hg' := h.stronglyMeasurable_g t i k
    exact ih'.sub (((hg'.sub hgHat').add ((ih'.sub hxInit').const_smul lam⁻¹)).const_smul η_l)

private theorem stronglyMeasurable_clientModel_and_prevDualVar
    (h : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (t : ℕ) :
    (∀ i : Fin m,
      StronglyMeasurable[ℱ t 0]
        (fun ω ↦ clientModel W η_l lam K (x₀ ω) (g ω) t i)) ∧
    ∀ i : Fin m,
      StronglyMeasurable[ℱ t 0]
        (fun ω ↦ prevDualVar W η_l lam K (x₀ ω) (g ω) t i) := by
  induction t with
  | zero =>
    refine ⟨fun i ↦ ?_, fun _ ↦ ?_⟩
    · simpa using h.stronglyMeasurable_x₀ i
    · simpa using (MeasureTheory.stronglyMeasurable_const :
        StronglyMeasurable[ℱ 0 0] (fun _ : Ω ↦ (0 : E)))
  | succ t ih =>
    have hxK : ∀ i : Fin m,
        StronglyMeasurable[ℱ (t + 1) 0]
          (fun ω ↦ localIterModel W η_l lam K (x₀ ω) (g ω) t i K) := fun i ↦ by
      simp_rw [localIterModel_def]
      exact (h.stronglyMeasurable_localPrimalIter η_l lam t i (ih.1 i) (ih.2 i) K).mono
        (h.round_le_next t)
    have hx0' : ∀ i : Fin m,
        StronglyMeasurable[ℱ (t + 1) 0]
          (fun ω ↦ clientModel W η_l lam K (x₀ ω) (g ω) t i) :=
      fun i ↦ (ih.1 i).mono ((h.step_mono t (Nat.zero_le K)).trans (h.round_le_next t))
    have hgHat' : ∀ i : Fin m,
        StronglyMeasurable[ℱ (t + 1) 0]
          (fun ω ↦ prevDualVar W η_l lam K (x₀ ω) (g ω) t i) :=
      fun i ↦ (ih.2 i).mono ((h.step_mono t (Nat.zero_le K)).trans (h.round_le_next t))
    have hdual : ∀ i : Fin m,
        StronglyMeasurable[ℱ (t + 1) 0]
          (fun ω ↦ dualVar W η_l lam K (x₀ ω) (g ω) t i) := fun i ↦ by
      simp_rw [dualVar_def, dualUpdate_def]
      exact (hgHat' i).sub (((hxK i).sub (hx0' i)).const_smul lam⁻¹)
    have hz : ∀ i : Fin m,
        StronglyMeasurable[ℱ (t + 1) 0]
          (fun ω ↦ preCommVar W η_l lam K (x₀ ω) (g ω) t i) := fun i ↦ by
      simp_rw [preCommVar_def, preCommModel_def]
      exact (hxK i).sub ((hgHat' i).const_smul lam)
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · simp_rw [clientModel_succ, gossipUpdate_def]
      exact stronglyMeasurable_finset_sum Finset.univ fun l _ ↦ (hz l).const_smul (W i l)
    · simpa [prevDualVar_succ] using hdual i

/-- Every round-$t$ client model $x_i^t$ is `ℱ t 0`-strongly measurable. -/
theorem stronglyMeasurable_clientModel
    (h : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (t : ℕ) (i : Fin m) :
    StronglyMeasurable[ℱ t 0]
      (fun ω ↦ clientModel W η_l lam K (x₀ ω) (g ω) t i) :=
  (h.stronglyMeasurable_clientModel_and_prevDualVar W η_l lam t).1 i

/-- Every round-$t$ previous dual variable $\hat{g}_i^{t-1}$ is `ℱ t 0`-strongly measurable. -/
theorem stronglyMeasurable_prevDualVar
    (h : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (t : ℕ) (i : Fin m) :
    StronglyMeasurable[ℱ t 0]
      (fun ω ↦ prevDualVar W η_l lam K (x₀ ω) (g ω) t i) :=
  (h.stronglyMeasurable_clientModel_and_prevDualVar W η_l lam t).2 i

/-- Every local iterate $x_{i,k}^t$ is `ℱ t k`-strongly measurable. -/
theorem stronglyMeasurable_localIterModel
    (h : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (t : ℕ) (i : Fin m) (k : ℕ) :
    StronglyMeasurable[ℱ t k]
      (fun ω ↦ localIterModel W η_l lam K (x₀ ω) (g ω) t i k) := by
  simp_rw [localIterModel_def]
  exact h.stronglyMeasurable_localPrimalIter η_l lam t i
    (h.stronglyMeasurable_clientModel W η_l lam t i)
    (h.stronglyMeasurable_prevDualVar W η_l lam t i) k

/-- Every auxiliary sequence iterate $w^t$ is `ℱ t 0`-strongly measurable. -/
theorem stronglyMeasurable_auxSeqW
    (h : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (t : ℕ) :
    StronglyMeasurable[ℱ t 0]
      (fun ω ↦ auxSeqW W η_l lam K (x₀ ω) (g ω) t) := by
  simp_rw [auxSeqW_def, avgModel_def, clientMean_def]
  have havg := (stronglyMeasurable_finset_sum Finset.univ fun i _ ↦
    h.stronglyMeasurable_clientModel W η_l lam t i).const_smul (m : ℝ)⁻¹
  have hprev := (stronglyMeasurable_finset_sum Finset.univ fun i _ ↦
    h.stronglyMeasurable_prevDualVar W η_l lam t i).const_smul (m : ℝ)⁻¹
  exact havg.sub (hprev.const_smul (lam * ((1 - totalWeight η_l lam K) / totalWeight η_l lam K)))

/-- Derived orthogonality $\mathbb{E}\langle \hat{g}_i^{t-1},
g_{i,k}^t - \nabla f_i(x_{\mathrm{eval}, i, k}^t) \rangle = 0$. -/
theorem integral_inner_prevDualVar_sub_eq_zero [CompleteSpace E] [MeasureTheory.IsFiniteMeasure μ]
    (h : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (t : ℕ) (i : Fin m) (k : ℕ) :
    ∫ ω, ⟪prevDualVar W η_l lam K (x₀ ω) (g ω) t i,
      g ω t i k - gradF i (xEval ω t i k)⟫_ℝ ∂μ = 0 :=
  integral_inner_sub_eq_zero_of_condExp_ae_eq (h.eval_le_ambient t k) (h.memLp_g t i k)
    (h.condExp_ae_eq t i k)
    ((h.stronglyMeasurable_prevDualVar W η_l lam t i).mono
      ((h.step_mono t (Nat.zero_le k)).trans (h.le_eval t k)))
    (memLp_prevDualVar W η_l lam K h.memLp_x₀ h.memLp_g t i)

/-- Derived orthogonality $\mathbb{E}\langle \nabla f(w^t),
g_{i,k}^t - \nabla f_i(x_{\mathrm{eval}, i, k}^t) \rangle = 0$ under $L$-smoothness. -/
theorem integral_inner_globalGrad_auxSeqW_sub_eq_zero [CompleteSpace E]
    [MeasureTheory.IsFiniteMeasure μ]
    (h : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    {L : ℝ} {f : Fin m → E → ℝ} (hL : IsLSmooth L f gradF)
    (W : Matrix (Fin m) (Fin m) ℝ) (η_l lam : ℝ) (t : ℕ) (i : Fin m) (k : ℕ) :
    ∫ ω, ⟪globalGrad gradF (auxSeqW W η_l lam K (x₀ ω) (g ω) t),
      g ω t i k - gradF i (xEval ω t i k)⟫_ℝ ∂μ = 0 := by
  have hw_sm : StronglyMeasurable[ℱ_eval t k]
      (fun ω ↦ auxSeqW W η_l lam K (x₀ ω) (g ω) t) :=
    (h.stronglyMeasurable_auxSeqW W η_l lam t).mono
      ((h.step_mono t (Nat.zero_le k)).trans (h.le_eval t k))
  have hgw_sm : StronglyMeasurable[ℱ_eval t k]
      (fun ω ↦ globalGrad gradF (auxSeqW W η_l lam K (x₀ ω) (g ω) t)) :=
    hL.continuous_globalGrad.comp_stronglyMeasurable hw_sm
  have hgw_lp : MeasureTheory.MemLp
      (fun ω ↦ globalGrad gradF (auxSeqW W η_l lam K (x₀ ω) (g ω) t)) 2 μ :=
    hL.memLp_globalGrad_comp (memLp_auxSeqW W η_l lam K h.memLp_x₀ h.memLp_g t)
  exact integral_inner_sub_eq_zero_of_condExp_ae_eq (h.eval_le_ambient t k) (h.memLp_g t i k)
    (h.condExp_ae_eq t i k) hgw_sm hgw_lp

end IsAdaptedStochasticGrad

namespace IsSamStochasticGrad

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
  {ℱ ℱ_pert : ℕ → ℕ → MeasurableSpace Ω}
  {W : Matrix (Fin m) (Fin m) ℝ} {η_l lam : ℝ} {K : ℕ}
  {gradF : Fin m → E → E} {x₀ : Ω → Fin m → E}
  {xEval g₁ g : Ω → ℕ → Fin m → ℕ → E} {σ_l : ℝ}

theorem descent (h : IsSamStochasticGrad μ ℱ ℱ_pert W η_l lam K gradF x₀ xEval g₁ g σ_l) :
    IsAdaptedStochasticGrad μ ℱ ℱ_pert K gradF x₀ xEval g σ_l := by exact h.1

theorem stronglyMeasurable_g₁
    (h : IsSamStochasticGrad μ ℱ ℱ_pert W η_l lam K gradF x₀ xEval g₁ g σ_l)
    (t : ℕ) (i : Fin m) (k : ℕ) :
    StronglyMeasurable[ℱ_pert t k] (fun ω ↦ g₁ ω t i k) := by exact h.2.1 t i k

theorem memLp_g₁ (h : IsSamStochasticGrad μ ℱ ℱ_pert W η_l lam K gradF x₀ xEval g₁ g σ_l)
    (t : ℕ) (i : Fin m) (k : ℕ) :
    MeasureTheory.MemLp (fun ω ↦ g₁ ω t i k) 2 μ := by exact h.2.2.1 t i k

theorem condExp_g₁_ae_eq (h : IsSamStochasticGrad μ ℱ ℱ_pert W η_l lam K gradF x₀ xEval g₁ g σ_l)
    (t : ℕ) (i : Fin m) (k : ℕ) :
    μ[fun ω ↦ g₁ ω t i k | ℱ t k] =ᵐ[μ]
      fun ω ↦ gradF i (localIterModel W η_l lam K (x₀ ω) (g ω) t i k) := by
  exact h.2.2.2.1 t i k

theorem integral_norm_g₁_sub_sq_le
    (h : IsSamStochasticGrad μ ℱ ℱ_pert W η_l lam K gradF x₀ xEval g₁ g σ_l)
    (t : ℕ) (i : Fin m) (k : ℕ) :
    ∫ ω, ‖g₁ ω t i k - gradF i (localIterModel W η_l lam K (x₀ ω) (g ω) t i k)‖ ^ 2 ∂μ ≤
      σ_l ^ 2 := by
  exact h.2.2.2.2 t i k

/-- Second-moment bound $\mathbb{E}\|g_{i,k,1}^t\|^2 \le \sigma_l^2 + B^2$ on the ascent
stochastic gradient in DFedADMM-SAM. -/
theorem integral_norm_g₁_sq_le [CompleteSpace E] [MeasureTheory.IsProbabilityMeasure μ]
    (h : IsSamStochasticGrad μ ℱ ℱ_pert W η_l lam K gradF x₀ xEval g₁ g σ_l)
    {B : ℝ} (hGrad : IsBoundedGrad B gradF) (t : ℕ) (i : Fin m) (k : ℕ) :
    ∫ ω, ‖g₁ ω t i k‖ ^ 2 ∂μ ≤ σ_l ^ 2 + B ^ 2 :=
  integral_norm_sq_le_of_condExp_ae_eq (h.descent.step_le_ambient t k) (h.memLp_g₁ t i k)
    (h.condExp_g₁_ae_eq t i k) (h.integral_norm_g₁_sub_sq_le t i k)
    fun ω ↦ hGrad.norm_gradF_sq_le i (localIterModel W η_l lam K (x₀ ω) (g ω) t i k)

end IsSamStochasticGrad

/-- Fundamental second-moment bound on the local stochastic gradients:
$\mathbb{E}\|g_{i,k}^t\|^2 \le \sigma_l^2 + B^2$. -/
theorem integral_norm_stochGrad_sq_le {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_eval : ℕ → ℕ → MeasurableSpace Ω} {K : ℕ}
    {gradF : Fin m → E → E} {x₀ : Ω → Fin m → E}
    {xEval g : Ω → ℕ → Fin m → ℕ → E} {σ_l B : ℝ}
    (hStoch : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (hGrad : IsBoundedGrad B gradF) (t : ℕ) (i : Fin m) (k : ℕ) :
    ∫ ω, ‖g ω t i k‖ ^ 2 ∂μ ≤ σ_l ^ 2 + B ^ 2 :=
  integral_norm_sq_le_of_condExp_ae_eq (hStoch.eval_le_ambient t k) (hStoch.memLp_g t i k)
    (hStoch.condExp_ae_eq t i k) (hStoch.integral_norm_sub_sq_le t i k)
    fun ω ↦ hGrad.norm_gradF_sq_le i (xEval ω t i k)

/-! ### Appendix Lemmas 4 and 5: Bounded Local and Global Dual Updates -/

private theorem integral_mono_add {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {f g₁ g₂ : Ω → ℝ} (hf : MeasureTheory.Integrable f μ)
    (hg₁ : MeasureTheory.Integrable g₁ μ) (hg₂ : MeasureTheory.Integrable g₂ μ)
    (hpt : ∀ ω, f ω ≤ g₁ ω + g₂ ω) :
    ∫ ω, f ω ∂μ ≤ (∫ ω, g₁ ω ∂μ) + ∫ ω, g₂ ω ∂μ :=
  (MeasureTheory.integral_mono hf (hg₁.add hg₂) hpt).trans_eq (MeasureTheory.integral_add hg₁ hg₂)

private theorem integral_norm_dualVar_sq_le_of_prevDualVar {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_eval : ℕ → ℕ → MeasurableSpace Ω}
    {W : Matrix (Fin m) (Fin m) ℝ} {η_l lam : ℝ} {K : ℕ}
    {gradF : Fin m → E → E} {x₀ : Ω → Fin m → E}
    {xEval g : Ω → ℕ → Fin m → ℕ → E} {σ_l B : ℝ}
    (hStoch : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (hGrad : IsBoundedGrad B gradF)
    (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : 1 ≤ K)
    (t : ℕ) (i : Fin m)
    (hprev : ∫ ω, ‖prevDualVar W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2 ∂μ ≤ σ_l ^ 2 + B ^ 2) :
    ∫ ω, ‖dualVar W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2 ∂μ ≤ σ_l ^ 2 + B ^ 2 := by
  set γ := totalWeight η_l lam K
  have hγ_pos : 0 < γ := totalWeight_pos hη hlam hle hK
  have hγ_le_one : γ ≤ 1 := totalWeight_le_one hlam hle K
  have hdual_int : MeasureTheory.Integrable
      (fun ω ↦ ‖dualVar W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2) μ :=
    (memLp_dualVar W η_l lam K hStoch.memLp_x₀ hStoch.memLp_g t i).norm.integrable_sq
  have hprev_int : MeasureTheory.Integrable
      (fun ω ↦ ‖prevDualVar W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2) μ :=
    (memLp_prevDualVar W η_l lam K hStoch.memLp_x₀ hStoch.memLp_g t i).norm.integrable_sq
  have hg_int : ∀ k, MeasureTheory.Integrable (fun ω ↦ ‖g ω t i k‖ ^ 2) μ :=
    fun k ↦ (hStoch.memLp_g t i k).norm.integrable_sq
  have hsum_int : MeasureTheory.Integrable
      (fun ω ↦ ∑ k ∈ Finset.range K, (localWeight η_l lam K k / γ) * ‖g ω t i k‖ ^ 2) μ :=
    MeasureTheory.integrable_finsetSum _ fun k _ ↦ (hg_int k).const_mul _
  have hpt : ∀ ω, ‖dualVar W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2 ≤
      (1 - γ) * ‖prevDualVar W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2 +
        γ * ∑ k ∈ Finset.range K, (localWeight η_l lam K k / γ) * ‖g ω t i k‖ ^ 2 := fun ω ↦ by
    rw [dualVar_def, localIterModel_def,
      dualUpdate_localPrimalIter_eq_normalized η_l lam hlam.ne' hγ_pos.ne']
    exact (norm_convex_comb_sq_le hγ_pos.le hγ_le_one _ _).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left
        (norm_sum_localWeight_div_sq_le hη hlam hle hK _) hγ_pos.le) _)
  have hint_le := integral_mono_add hdual_int (hprev_int.const_mul (1 - γ))
    (hsum_int.const_mul γ) hpt
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum _ fun k _ ↦ (hg_int k).const_mul _] at hint_le
  have hsum_bound :
      ∑ k ∈ Finset.range K, ∫ ω, (localWeight η_l lam K k / γ) * ‖g ω t i k‖ ^ 2 ∂μ ≤
        σ_l ^ 2 + B ^ 2 := by
    calc
      ∑ k ∈ Finset.range K, ∫ ω, (localWeight η_l lam K k / γ) * ‖g ω t i k‖ ^ 2 ∂μ
        = ∑ k ∈ Finset.range K, (localWeight η_l lam K k / γ) * ∫ ω, ‖g ω t i k‖ ^ 2 ∂μ :=
          Finset.sum_congr rfl fun k _ ↦ MeasureTheory.integral_const_mul _ _
      _ ≤ ∑ k ∈ Finset.range K, (localWeight η_l lam K k / γ) * (σ_l ^ 2 + B ^ 2) := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
            (integral_norm_stochGrad_sq_le hStoch hGrad t i k) ?_
          exact div_nonneg (localWeight_nonneg hη.le hlam hle K k) hγ_pos.le
      _ = σ_l ^ 2 + B ^ 2 := by
          rw [← Finset.sum_mul, sum_localWeight_div_totalWeight hγ_pos.ne', one_mul]
  have h1 : (1 - γ) * ∫ ω, ‖prevDualVar W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2 ∂μ ≤
      (1 - γ) * (σ_l ^ 2 + B ^ 2) :=
    mul_le_mul_of_nonneg_left hprev (sub_nonneg.mpr hγ_le_one)
  have h2 : γ * ∑ k ∈ Finset.range K, ∫ ω, (localWeight η_l lam K k / γ) * ‖g ω t i k‖ ^ 2 ∂μ ≤
      γ * (σ_l ^ 2 + B ^ 2) :=
    mul_le_mul_of_nonneg_left hsum_bound hγ_pos.le
  linarith

/-- Per-client second-moment bound on the previous-round dual variable:
$\mathbb{E}\|\hat{g}_i^{t-1}\|^2 \le \sigma_l^2 + B^2$. -/
theorem integral_norm_prevDualVar_sq_le {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_eval : ℕ → ℕ → MeasurableSpace Ω}
    (W : Matrix (Fin m) (Fin m) ℝ) {η_l lam : ℝ} {K : ℕ}
    {gradF : Fin m → E → E} {x₀ : Ω → Fin m → E}
    {xEval g : Ω → ℕ → Fin m → ℕ → E} {σ_l B : ℝ}
    (hStoch : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (hGrad : IsBoundedGrad B gradF)
    (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : 1 ≤ K)
    (t : ℕ) (i : Fin m) :
    ∫ ω, ‖prevDualVar W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2 ∂μ ≤ σ_l ^ 2 + B ^ 2 := by
  induction t with
  | zero =>
    have h0 : 0 ≤ σ_l ^ 2 + B ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    simpa using h0
  | succ t ih =>
    simpa [prevDualVar_succ] using
      integral_norm_dualVar_sq_le_of_prevDualVar hStoch hGrad hη hlam hle hK t i ih

/-- Per-client second-moment bound on the updated dual variable:
$\mathbb{E}\|\hat{g}_i^t\|^2 \le \sigma_l^2 + B^2$. -/
theorem integral_norm_dualVar_sq_le {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_eval : ℕ → ℕ → MeasurableSpace Ω}
    (W : Matrix (Fin m) (Fin m) ℝ) {η_l lam : ℝ} {K : ℕ}
    {gradF : Fin m → E → E} {x₀ : Ω → Fin m → E}
    {xEval g : Ω → ℕ → Fin m → ℕ → E} {σ_l B : ℝ}
    (hStoch : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (hGrad : IsBoundedGrad B gradF)
    (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : 1 ≤ K)
    (t : ℕ) (i : Fin m) :
    ∫ ω, ‖dualVar W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2 ∂μ ≤ σ_l ^ 2 + B ^ 2 :=
  integral_norm_dualVar_sq_le_of_prevDualVar hStoch hGrad hη hlam hle hK t i
    (integral_norm_prevDualVar_sq_le W hStoch hGrad hη hlam hle hK t i)

/-- Client-averaged second-moment bound on the updated dual variables (Appendix Lemma 5):
$\frac{1}{m}\sum_{i=1}^m \mathbb{E}\|\hat{g}_i^t\|^2 \le \sigma_l^2 + B^2$. -/
theorem avg_integral_norm_dualVar_sq_le {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_eval : ℕ → ℕ → MeasurableSpace Ω}
    (W : Matrix (Fin m) (Fin m) ℝ) {η_l lam : ℝ} {K : ℕ}
    {gradF : Fin m → E → E} {x₀ : Ω → Fin m → E}
    {xEval g : Ω → ℕ → Fin m → ℕ → E} {σ_l B : ℝ}
    (hStoch : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (hGrad : IsBoundedGrad B gradF)
    (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : 1 ≤ K) (t : ℕ) :
    (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖dualVar W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2 ∂μ ≤
      σ_l ^ 2 + B ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  calc
    (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖dualVar W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2 ∂μ
      ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, (σ_l ^ 2 + B ^ 2) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦
            integral_norm_dualVar_sq_le W hStoch hGrad hη hlam hle hK t i)
          (inv_nonneg.mpr hm_pos.le)
    _ = σ_l ^ 2 + B ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]

/-- Client-averaged second-moment bound on the previous-round dual variables:
$\frac{1}{m}\sum_{i=1}^m \mathbb{E}\|\hat{g}_i^{t-1}\|^2 \le \sigma_l^2 + B^2$. -/
theorem avg_integral_norm_prevDualVar_sq_le {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_eval : ℕ → ℕ → MeasurableSpace Ω}
    (W : Matrix (Fin m) (Fin m) ℝ) {η_l lam : ℝ} {K : ℕ}
    {gradF : Fin m → E → E} {x₀ : Ω → Fin m → E}
    {xEval g : Ω → ℕ → Fin m → ℕ → E} {σ_l B : ℝ}
    (hStoch : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (hGrad : IsBoundedGrad B gradF)
    (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : 1 ≤ K) (t : ℕ) :
    (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖prevDualVar W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2 ∂μ ≤
      σ_l ^ 2 + B ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  calc
    (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖prevDualVar W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2 ∂μ
      ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, (σ_l ^ 2 + B ^ 2) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦
            integral_norm_prevDualVar_sq_le W hStoch hGrad hη hlam hle hK t i)
          (inv_nonneg.mpr hm_pos.le)
    _ = σ_l ^ 2 + B ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]

/-- Squared-norm Jensen inequality for the client mean:
$\|\frac{1}{m}\sum_{i=1}^m u_i\|^2 \le \frac{1}{m}\sum_{i=1}^m \|u_i\|^2$. -/
theorem norm_clientMean_sq_le {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : Fin m → E) :
    ‖clientMean u‖ ^ 2 ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ‖u i‖ ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hsum_u : ∑ i : Fin m, u i = (m : ℝ) • clientMean u := by
    rw [clientMean_def, smul_smul, mul_inv_cancel₀ hm_ne, one_smul]
  have hident : ∑ i : Fin m, ‖u i - clientMean u‖ ^ 2 =
      ∑ i : Fin m, ‖u i‖ ^ 2 - (m : ℝ) * ‖clientMean u‖ ^ 2 := by
    simp_rw [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← sum_inner, hsum_u, real_inner_smul_left, real_inner_self_eq_norm_sq, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hnonneg : 0 ≤ ∑ i : Fin m, ‖u i - clientMean u‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hmul : (m : ℝ) * ‖clientMean u‖ ^ 2 ≤ ∑ i : Fin m, ‖u i‖ ^ 2 := by linarith
  have hinv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hm_pos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul] at hinv

/-- Bounded global dual update (Appendix Lemma 4):
$\mathbb{E}\|\frac{1}{m}\sum_{i=1}^m \hat{g}_i^t\|^2 \le \sigma_l^2 + B^2$. -/
theorem integral_norm_clientMean_dualVar_sq_le {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_eval : ℕ → ℕ → MeasurableSpace Ω}
    (W : Matrix (Fin m) (Fin m) ℝ) {η_l lam : ℝ} {K : ℕ}
    {gradF : Fin m → E → E} {x₀ : Ω → Fin m → E}
    {xEval g : Ω → ℕ → Fin m → ℕ → E} {σ_l B : ℝ}
    (hStoch : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (hGrad : IsBoundedGrad B gradF)
    (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : 1 ≤ K) (t : ℕ) :
    ∫ ω, ‖clientMean (dualVar W η_l lam K (x₀ ω) (g ω) t)‖ ^ 2 ∂μ ≤ σ_l ^ 2 + B ^ 2 := by
  have hmean_int : MeasureTheory.Integrable
      (fun ω ↦ ‖clientMean (dualVar W η_l lam K (x₀ ω) (g ω) t)‖ ^ 2) μ :=
    (memLp_clientMean
      (memLp_dualVar W η_l lam K hStoch.memLp_x₀ hStoch.memLp_g t)).norm.integrable_sq
  have hi_int : ∀ i : Fin m,
      MeasureTheory.Integrable (fun ω ↦ ‖dualVar W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2) μ :=
    fun i ↦ (memLp_dualVar W η_l lam K hStoch.memLp_x₀ hStoch.memLp_g t i).norm.integrable_sq
  have hsum_int : MeasureTheory.Integrable
      (fun ω ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, ‖dualVar W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2) μ :=
    (MeasureTheory.integrable_finsetSum _ fun i _ ↦ hi_int i).const_mul (m : ℝ)⁻¹
  calc
    ∫ ω, ‖clientMean (dualVar W η_l lam K (x₀ ω) (g ω) t)‖ ^ 2 ∂μ
      ≤ ∫ ω, (m : ℝ)⁻¹ * ∑ i : Fin m, ‖dualVar W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2 ∂μ :=
        MeasureTheory.integral_mono hmean_int hsum_int fun ω ↦ norm_clientMean_sq_le _
    _ = (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖dualVar W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2 ∂μ := by
        rw [MeasureTheory.integral_const_mul,
          MeasureTheory.integral_finsetSum _ fun i _ ↦ hi_int i]
    _ ≤ σ_l ^ 2 + B ^ 2 := avg_integral_norm_dualVar_sq_le W hStoch hGrad hη hlam hle hK t

/-- Bounded global previous-round dual update:
$\mathbb{E}\|\frac{1}{m}\sum_{i=1}^m \hat{g}_i^{t-1}\|^2 \le \sigma_l^2 + B^2$. -/
theorem integral_norm_clientMean_prevDualVar_sq_le {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_eval : ℕ → ℕ → MeasurableSpace Ω}
    (W : Matrix (Fin m) (Fin m) ℝ) {η_l lam : ℝ} {K : ℕ}
    {gradF : Fin m → E → E} {x₀ : Ω → Fin m → E}
    {xEval g : Ω → ℕ → Fin m → ℕ → E} {σ_l B : ℝ}
    (hStoch : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (hGrad : IsBoundedGrad B gradF)
    (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : 1 ≤ K) (t : ℕ) :
    ∫ ω, ‖clientMean (prevDualVar W η_l lam K (x₀ ω) (g ω) t)‖ ^ 2 ∂μ ≤ σ_l ^ 2 + B ^ 2 := by
  have hmean_int : MeasureTheory.Integrable
      (fun ω ↦ ‖clientMean (prevDualVar W η_l lam K (x₀ ω) (g ω) t)‖ ^ 2) μ :=
    (memLp_clientMean
      (memLp_prevDualVar W η_l lam K hStoch.memLp_x₀ hStoch.memLp_g t)).norm.integrable_sq
  have hi_int : ∀ i : Fin m,
      MeasureTheory.Integrable (fun ω ↦ ‖prevDualVar W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2) μ :=
    fun i ↦ (memLp_prevDualVar W η_l lam K hStoch.memLp_x₀ hStoch.memLp_g t i).norm.integrable_sq
  have hsum_int : MeasureTheory.Integrable
      (fun ω ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, ‖prevDualVar W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2) μ :=
    (MeasureTheory.integrable_finsetSum _ fun i _ ↦ hi_int i).const_mul (m : ℝ)⁻¹
  calc
    ∫ ω, ‖clientMean (prevDualVar W η_l lam K (x₀ ω) (g ω) t)‖ ^ 2 ∂μ
      ≤ ∫ ω, (m : ℝ)⁻¹ * ∑ i : Fin m, ‖prevDualVar W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2 ∂μ :=
        MeasureTheory.integral_mono hmean_int hsum_int fun ω ↦ norm_clientMean_sq_le _
    _ = (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖prevDualVar W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2 ∂μ := by
        rw [MeasureTheory.integral_const_mul,
          MeasureTheory.integral_finsetSum _ fun i _ ↦ hi_int i]
    _ ≤ σ_l ^ 2 + B ^ 2 := avg_integral_norm_prevDualVar_sq_le W hStoch hGrad hη hlam hle hK t

/-- Second-moment bound on the $\gamma_k / \gamma$-weighted client mean of stochastic gradients:
$\mathbb{E}\|\frac{1}{m}\sum_{i=1}^m \sum_{k=0}^{K-1}\frac{\gamma_k}{\gamma} g_{i,k}^t\|^2
\le \sigma_l^2 + B^2$. -/
theorem integral_norm_clientMean_weighted_stochGrad_sq_le {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ ℱ_eval : ℕ → ℕ → MeasurableSpace Ω}
    {η_l lam : ℝ} {K : ℕ}
    {gradF : Fin m → E → E} {x₀ : Ω → Fin m → E}
    {xEval g : Ω → ℕ → Fin m → ℕ → E} {σ_l B : ℝ}
    (hStoch : IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g σ_l)
    (hGrad : IsBoundedGrad B gradF)
    (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : 1 ≤ K) (t : ℕ) :
    ∫ ω, ‖clientMean (fun i ↦
      ∑ k ∈ Finset.range K,
        (localWeight η_l lam K k / totalWeight η_l lam K) • g ω t i k)‖ ^ 2 ∂μ ≤
      σ_l ^ 2 + B ^ 2 := by
  set γ := totalWeight η_l lam K
  have hγ_pos : 0 < γ := totalWeight_pos hη hlam hle hK
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hw_lp : ∀ i : Fin m, MeasureTheory.MemLp
      (fun ω ↦ ∑ k ∈ Finset.range K, (localWeight η_l lam K k / γ) • g ω t i k) 2 μ :=
    fun i ↦ MeasureTheory.memLp_finsetSum _ fun k _ ↦
      (hStoch.memLp_g t i k).const_smul (localWeight η_l lam K k / γ)
  have hmean_int : MeasureTheory.Integrable
      (fun ω ↦ ‖clientMean (fun i ↦
        ∑ k ∈ Finset.range K, (localWeight η_l lam K k / γ) • g ω t i k)‖ ^ 2) μ :=
    (memLp_clientMean hw_lp).norm.integrable_sq
  have hgk_int : ∀ i k,
      MeasureTheory.Integrable (fun ω ↦ (localWeight η_l lam K k / γ) * ‖g ω t i k‖ ^ 2) μ :=
    fun i k ↦ (hStoch.memLp_g t i k).norm.integrable_sq.const_mul _
  have hdom_int : MeasureTheory.Integrable
      (fun ω ↦ (m : ℝ)⁻¹ * ∑ i : Fin m,
        ∑ k ∈ Finset.range K, (localWeight η_l lam K k / γ) * ‖g ω t i k‖ ^ 2) μ :=
    (MeasureTheory.integrable_finsetSum _ fun i _ ↦
      MeasureTheory.integrable_finsetSum _ fun k _ ↦ hgk_int i k).const_mul (m : ℝ)⁻¹
  have hpt : ∀ ω, ‖clientMean (fun i ↦
      ∑ k ∈ Finset.range K, (localWeight η_l lam K k / γ) • g ω t i k)‖ ^ 2 ≤
      (m : ℝ)⁻¹ * ∑ i : Fin m,
        ∑ k ∈ Finset.range K, (localWeight η_l lam K k / γ) * ‖g ω t i k‖ ^ 2 := fun ω ↦
    (norm_clientMean_sq_le _).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ norm_sum_localWeight_div_sq_le hη hlam hle hK _)
      (inv_nonneg.mpr hm_pos.le))
  calc
    ∫ ω, ‖clientMean (fun i ↦
        ∑ k ∈ Finset.range K, (localWeight η_l lam K k / γ) • g ω t i k)‖ ^ 2 ∂μ
      ≤ ∫ ω, (m : ℝ)⁻¹ * ∑ i : Fin m,
          ∑ k ∈ Finset.range K, (localWeight η_l lam K k / γ) * ‖g ω t i k‖ ^ 2 ∂μ :=
        MeasureTheory.integral_mono hmean_int hdom_int hpt
    _ = (m : ℝ)⁻¹ * ∑ i : Fin m,
          ∑ k ∈ Finset.range K, (localWeight η_l lam K k / γ) * ∫ ω, ‖g ω t i k‖ ^ 2 ∂μ := by
        rw [MeasureTheory.integral_const_mul,
          MeasureTheory.integral_finsetSum _ fun i _ ↦
            MeasureTheory.integrable_finsetSum _ fun k _ ↦ hgk_int i k]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ hgk_int i k]
        exact Finset.sum_congr rfl fun k _ ↦ MeasureTheory.integral_const_mul _ _
    _ ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m,
          ∑ k ∈ Finset.range K, (localWeight η_l lam K k / γ) * (σ_l ^ 2 + B ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
            (integral_norm_stochGrad_sq_le hStoch hGrad t i k) ?_) (inv_nonneg.mpr hm_pos.le)
        exact div_nonneg (localWeight_nonneg hη.le hlam hle K k) hγ_pos.le
    _ = σ_l ^ 2 + B ^ 2 := by
        dsimp only [γ]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul,
          ← Finset.sum_mul, sum_localWeight_div_totalWeight hγ_pos.ne', one_mul]

end Papers.arxiv_2308_08290
