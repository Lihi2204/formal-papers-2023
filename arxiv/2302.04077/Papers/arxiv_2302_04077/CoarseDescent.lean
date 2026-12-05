/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andersen Ang, Hans De Sterck, Stephen
   Vavasis, "MGProx: A Nonsmooth Multigrid Proximal Gradient Method with Adaptive Restriction
   for Strongly Convex Optimization", arXiv:2302.04077, https://arxiv.org/abs/2302.04077, DOI:
   https://doi.org/10.1137/23m1552140. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04077.AdaptiveRestriction
public import Papers.arxiv_2302_04077.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Strong

/-!
# Coarse-Grid Optimality, Fixed-Point Preservation, and Nonsmooth Descent for MGProx

This module formalizes the two-level algorithmic core and nonsmooth descent theory of `MGProx`
(`arXiv:2302.04077`, Ang–De Sterck–Vavasis):

1. **Tilted coarse objective and first-order optimality** (`mgproxTiltedCoarseObj`):
   preservation of convexity, $\mu_1$-strong convexity, continuity, and $L_1$-smoothness under
   linear tilting $F_1^\tau(\xi) = F_1(\xi) - \langle \tau, \xi \rangle$, subdifferential shift
   $\partial F_1^\tau(x_1) = \partial F_1(x_1) - \tau$, global Fermat optimality
   $x_1 \in \arg\min F_1^\tau \iff \tau \in \partial F_1(x_1)$, and unique attainment on complete
   real Hilbert spaces.
2. **Two-level `MGOPT` and `MGProx` operators and trajectory predicate**: prolonged coarse search
   direction (`mgproxCoarseDir`), trial point (`mgproxTrialPt`), two-level
   step (`mgproxTwoLevelStep`) with smooth `MGOPT` specialization, and the downstream
   trajectory contract `IsMGProxIterSeq` with nontrivial positive/negative witnesses.
3. **Fixed-point preservation**: at a global minimizer $x_0$ of $f_0 + g_0$ under singleton
   subdifferential collapse and $\mu_1$-strong convexity of $F_1$ ($\mu_1 > 0$), pre-smoothing fixes
   $x_0$, $R(\partial F_0(x_0)) = \{0\}$, $\tau \in \partial F_1(R x_0)$, $R x_0$ uniquely minimizes
   $F_1^\tau$, and `mgproxTwoLevelStep` fixes $x_0$ for every $P$ and $\alpha$.
4. **Coarse-correction descent angle, convex case, and inexact coarse solve**: for Galerkin
   prolongation $P = c R^\ast$ ($c > 0$), every $s_0 \in \partial F_0(y_0)$ satisfies
   $\langle s_0, d \rangle \le c (F_1^\tau(x_1^+) - F_1^\tau(y_1))$ (strictly negative for inexact
   improving coarse steps, nonpositive for convex coarse minimizers) and
   $\langle s_0, d \rangle \le -c \mu_1 \|x_1^+ - y_1\|^2 < 0$ for exact $\mu_1$-strongly convex
   coarse solves with $x_1^+ \neq y_1$.
5. **Positive coarse stepsize existence**: uniform or pointwise negativity of
   $\langle s_0, d \rangle$ on $\partial(f_0 + g_0)(y_0)$ implies $F_0'(y_0; d) < 0$ and existence
   of $\bar{\alpha} > 0$ such that $(f_0 + g_0)(y_0 + \alpha d) < (f_0 + g_0)(y_0)$ for all
   $\alpha \in (0, \bar{\alpha})$.
6. **Smoother sufficient descent, safeguarded backtracking, $\tau$-invariance, and `Fin 2 → Fin 1`
   witness**: pre- and post-smoother descent with stepsize $1 / L_0$, safeguarded halving
   (`mgproxBacktrackStep`) with $2^{-50} < 10^{-15} < 2^{-49}$, $\tau$-selection
   invariance across `mgproxTauSet`, and a concrete `Fin 2 → Fin 1` $\ell_1$ witness.

## Main declarations

* `mgproxTiltedCoarseObj`,
  `mem_subdifferential_mgproxTiltedCoarseObj_coe_iff`,
  `isMinOn_univ_mgproxTiltedCoarseObj_iff_mem_subdifferential`,
  `existsUnique_isMinOn_mgproxTiltedCoarseObj`.
* `mgproxCoarseDir`, `mgproxTrialPt`, `mgproxTwoLevelStep`,
  `IsMGProxIterSeq`, `exists_nontrivial_isMGProxIterSeq`,
  `exists_not_isMGProxIterSeq`.
* `proxGradStep_eq_self_of_isMinOn_composite`,
  `mgprox_fixedPoint_of_isMinOn`,
  `mgproxTwoLevelStep_eq_self_of_isMinOn`.
* `inner_mgproxCoarseDir_le_mul_tiltedCoarseObj_sub`,
  `inner_mgproxCoarseDir_lt_zero_of_tiltedCoarseObj_lt`,
  `inner_mgproxCoarseDir_nonpos_of_isMinOn`,
  `inner_mgproxCoarseDir_le_neg_mul_norm_sub_sq`,
  `inner_mgproxCoarseDir_lt_zero_of_dir_ne_zero`,
  `rightDirectionalDeriv_mgproxCoarseDir_le_neg_mul_norm_sub_sq`.
* `rightDirectionalDeriv_composite_le_of_forall_inner_le`,
  `exists_pos_forall_Ioo_mgproxTrialPt_lt_of_forall_inner_le`,
  `exists_pos_forall_Ioo_mgproxTrialPt_lt_of_forall_inner_neg`,
  `exists_pos_forall_Ioo_coarse_descent`.
* `compositeObj_proxGradStep_le_sub_gradMapping_sq`,
  `IsMGProxIterSeq.compositeObj_chain_and_descent`,
  `mgproxBacktrackStep`, `apply_mgproxBacktrackStep_le`,
  `apply_mgproxBacktrackStep_lt`,
  `inv_two_pow_fifty_lt_ten_zpow_neg_fifteen`,
  `mgproxTauSet_eq_singleton_of_hasFDerivAt`,
  `mgprox_fixedPoint_invariance_of_mem_mgproxTauSet`,
  `mgprox_coarseDescent_invariance_of_mem_mgproxTauSet`,
  `exists_fin2_to_fin1_mgprox_coarse_strict_descent`.

## Source correspondence

* `1intro.tex` (`\label{prob:mgopt_coarse}`, lines 69–74, 125–153) and
  `2mgprox.tex` (`\label{prob:minfg_coarse}`, lines 330–375):
  tilted coarse objective, two-level operators, and `IsMGProxIterSeq`.
* `2mgprox.tex` (`\label{thm:fpp}`, lines 418–456): `mgprox_fixedPoint_of_isMinOn` and
  `mgproxTwoLevelStep_eq_self_of_isMinOn`.
* `2mgprox.tex` (`\label{thm:coarse_dir_descent}`, lines 502–565, and
  lines 689–694): Section 4 descent-angle theorems and
  `mgproxTiltedCoarseObj_proxGradStep_lt_of_ne`.
* `2mgprox.tex` (`\label{lemma:alphaexists}`, lines 595–638):
  Section 5 positive stepsize existence theorems.
* `2mgprox.tex` (`\label{lemma:suff_descent_proxgrad}`,
  lines 667–760) and (`\label{sec:mgprox:subsec:tau}`, lines 1337–1380): smoother descent,
  `mgproxBacktrackStep`, $N = 50$ complexity check, and $\tau$-choice invariance.

## Formalization Notes

None (`mgproxBacktrackStep` tests strict decrease $F_0(z_0) < F_0(y_0)$ matching
`2mgprox.tex:603` when selecting a positive halving step, with fallback $z_0 = y_0$ so
$F_0(z_0) \le F_0(y_0)$ holds unconditionally).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2302_04077

/-! ### 1. Tilted coarse-grid objective and first-order optimality -/

section TiltedCoarseObj

variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]

/-- Tilted coarse-grid objective $F_1^\tau(\xi) = F_1(\xi) - \langle \tau, \xi \rangle$. -/
def mgproxTiltedCoarseObj (F₁ : H₁ → ℝ) (τ : H₁) (ξ : H₁) : ℝ := F₁ ξ - ⟪τ, ξ⟫_ℝ

/-- Defining formula for `mgproxTiltedCoarseObj`. -/
theorem mgproxTiltedCoarseObj_def (F₁ : H₁ → ℝ) (τ : H₁) (ξ : H₁) :
    mgproxTiltedCoarseObj F₁ τ ξ = F₁ ξ - ⟪τ, ξ⟫_ℝ := rfl

/-- Evaluation simp lemma for `mgproxTiltedCoarseObj`. -/
@[simp, grind =]
theorem mgproxTiltedCoarseObj_apply (F₁ : H₁ → ℝ) (τ : H₁) (ξ : H₁) :
    mgproxTiltedCoarseObj F₁ τ ξ = F₁ ξ - ⟪τ, ξ⟫_ℝ := rfl

/-- At zero $\tau$-correction, `mgproxTiltedCoarseObj F₁ 0` coincides with `F₁`. -/
theorem mgproxTiltedCoarseObj_zero_tau (F₁ : H₁ → ℝ) (ξ : H₁) :
    mgproxTiltedCoarseObj F₁ 0 ξ = F₁ ξ := by
  rw [mgproxTiltedCoarseObj_apply, inner_zero_left, sub_zero]

private lemma convexOn_neg_inner_left (τ : H₁) : ConvexOn ℝ univ (fun ξ : H₁ ↦ -⟪τ, ξ⟫_ℝ) :=
  LinearMap.convexOn (-(innerₗ H₁ τ)) convex_univ

private lemma continuous_neg_inner_left (τ : H₁) : Continuous (fun ξ : H₁ ↦ -⟪τ, ξ⟫_ℝ) :=
  (continuous_const.inner continuous_id).neg

/-- Linear tilting by `-⟪τ, ·⟫_ℝ` preserves global convexity on `H₁`. -/
theorem convexOn_mgproxTiltedCoarseObj (τ : H₁) {F₁ : H₁ → ℝ} (hF₁ : ConvexOn ℝ univ F₁) :
    ConvexOn ℝ univ (mgproxTiltedCoarseObj F₁ τ) :=
  (hF₁.add (convexOn_neg_inner_left τ)).congr fun _ _ ↦ by simp [sub_eq_add_neg]

/-- Linear tilting by `-⟪τ, ·⟫_ℝ` preserves global `μ₁`-strong convexity on `H₁`. -/
theorem strongConvexOn_mgproxTiltedCoarseObj (τ : H₁) {μ₁ : ℝ} {F₁ : H₁ → ℝ}
    (hF₁ : StrongConvexOn univ μ₁ F₁) : StrongConvexOn univ μ₁ (mgproxTiltedCoarseObj F₁ τ) := by
  have heq : (fun ξ ↦ F₁ ξ + -⟪τ, ξ⟫_ℝ) = mgproxTiltedCoarseObj F₁ τ := by
    ext ξ; simp [sub_eq_add_neg]
  exact heq ▸ strongConvexOn_add_of_convexOn hF₁ (convexOn_neg_inner_left τ)

/-- Linear tilting by `-⟪τ, ·⟫_ℝ` preserves continuity on `H₁`. -/
theorem continuous_mgproxTiltedCoarseObj (τ : H₁) {F₁ : H₁ → ℝ} (hF₁ : Continuous F₁) :
    Continuous (mgproxTiltedCoarseObj F₁ τ) :=
  hF₁.sub (continuous_const.inner continuous_id)

/-- Linear tilting of an `L₁`-smooth objective `F₁` yields shifted gradient `ξ ↦ grad_F₁ ξ - τ`. -/
theorem hasLipschitzGrad_mgproxTiltedCoarseObj (τ : H₁) {L₁ : ℝ} {F₁ : H₁ → ℝ}
    {grad_F₁ : H₁ → H₁} (hF₁ : TauCeti.HasLipschitzGrad L₁ F₁ grad_F₁) :
    TauCeti.HasLipschitzGrad L₁ (mgproxTiltedCoarseObj F₁ τ) (fun ξ ↦ grad_F₁ ξ - τ) := by
  refine ⟨hF₁.nonneg, fun ξ ↦ ?_, fun u v ↦ ?_⟩
  · refine ((hF₁.hasFDerivAt ξ).sub (innerSL ℝ τ).hasFDerivAt).congr_fderiv ?_
    ext w; simp
  · simpa only [sub_sub_sub_cancel_right] using hF₁.lipschitz u v

/-- Subdifferential shift law: `q ∈ ∂(mgproxTiltedCoarseObj F₁ τ)(x₁) ↔ q + τ ∈ ∂F₁(x₁)`. -/
theorem mem_subdifferential_mgproxTiltedCoarseObj_coe_iff (F₁ : H₁ → ℝ) (τ x₁ q : H₁) :
    q ∈ TauCeti.subdifferential (innerₗ H₁)
        (fun ξ ↦ ((mgproxTiltedCoarseObj F₁ τ ξ : ℝ) : EReal)) x₁ ↔
      q + τ ∈ TauCeti.subdifferential (innerₗ H₁) (fun ξ ↦ (F₁ ξ : EReal)) x₁ := by
  rw [TauCeti.mem_subdifferential_coe_iff, TauCeti.mem_subdifferential_coe_iff]
  refine forall_congr' fun ξ ↦ ?_
  simp only [mgproxTiltedCoarseObj_apply, innerₗ_apply_apply, inner_add_right]
  have hτ : ⟪ξ - x₁, τ⟫_ℝ = ⟪τ, ξ⟫_ℝ - ⟪τ, x₁⟫_ℝ := by rw [real_inner_comm, inner_sub_right]
  constructor <;> intro h <;> linarith

/-- Zero belongs to `∂(mgproxTiltedCoarseObj F₁ τ)(x₁)` if and only if `τ ∈ ∂F₁(x₁)`. -/
theorem zero_mem_subdifferential_mgproxTiltedCoarseObj_coe_iff (F₁ : H₁ → ℝ) (τ x₁ : H₁) :
    0 ∈ TauCeti.subdifferential (innerₗ H₁)
        (fun ξ ↦ ((mgproxTiltedCoarseObj F₁ τ ξ : ℝ) : EReal)) x₁ ↔
      τ ∈ TauCeti.subdifferential (innerₗ H₁) (fun ξ ↦ (F₁ ξ : EReal)) x₁ := by
  rw [mem_subdifferential_mgproxTiltedCoarseObj_coe_iff, zero_add]

/-- Set-level subdifferential shift `∂(mgproxTiltedCoarseObj F₁ τ)(x₁) = (· - τ) '' ∂F₁(x₁)`. -/
theorem subdifferential_mgproxTiltedCoarseObj_coe_eq (F₁ : H₁ → ℝ) (τ x₁ : H₁) :
    TauCeti.subdifferential (innerₗ H₁)
        (fun ξ ↦ ((mgproxTiltedCoarseObj F₁ τ ξ : ℝ) : EReal)) x₁ =
      (fun s₁ ↦ s₁ - τ) '' TauCeti.subdifferential (innerₗ H₁) (fun ξ ↦ (F₁ ξ : EReal)) x₁ := by
  ext q; rw [mem_subdifferential_mgproxTiltedCoarseObj_coe_iff, mem_image]
  exact ⟨fun h ↦ ⟨q + τ, h, by abel⟩, by rintro ⟨s₁, hs₁, rfl⟩; simpa using hs₁⟩

/-- Global Fermat optimality: `IsMinOn (mgproxTiltedCoarseObj F₁ τ) univ x₁ ↔ τ ∈ ∂F₁(x₁)`. -/
theorem isMinOn_univ_mgproxTiltedCoarseObj_iff_mem_subdifferential (F₁ : H₁ → ℝ) (τ x₁ : H₁) :
    IsMinOn (mgproxTiltedCoarseObj F₁ τ) univ x₁ ↔
      τ ∈ TauCeti.subdifferential (innerₗ H₁) (fun ξ ↦ (F₁ ξ : EReal)) x₁ := by
  rw [TauCeti.mem_subdifferential_coe_iff_isMinOn_sub]
  have heq : (fun ξ ↦ F₁ ξ - innerₗ H₁ ξ τ) = mgproxTiltedCoarseObj F₁ τ := by
    ext ξ; simp [mgproxTiltedCoarseObj_apply, real_inner_comm]
  rw [heq]

/-- Uniqueness of the global minimizer of `mgproxTiltedCoarseObj F₁ τ` under `μ₁`-strong convexity
(`0 < μ₁`). -/
theorem eq_of_isMinOn_univ_mgproxTiltedCoarseObj {μ₁ : ℝ} {F₁ : H₁ → ℝ} {τ u v : H₁}
    (hμ₁ : 0 < μ₁) (hF₁ : StrongConvexOn univ μ₁ F₁)
    (hu : IsMinOn (mgproxTiltedCoarseObj F₁ τ) univ u)
    (hv : IsMinOn (mgproxTiltedCoarseObj F₁ τ) univ v) : u = v := by
  by_contra hne
  have hpos : 0 < μ₁ / 2 * ‖u - v‖ ^ 2 :=
    mul_pos (half_pos hμ₁) (sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)))
  have hqg := (strongConvexOn_mgproxTiltedCoarseObj τ hF₁).half_mul_norm_sub_sq_le_of_isMin hv u
  have hle : mgproxTiltedCoarseObj F₁ τ u ≤ mgproxTiltedCoarseObj F₁ τ v := hu (mem_univ v)
  linarith

/-- Existence and uniqueness of the global minimizer of `mgproxTiltedCoarseObj F₁ τ` on a complete
real Hilbert space when `F₁` is `μ₁`-strongly convex (`0 < μ₁`) and continuous. -/
theorem existsUnique_isMinOn_mgproxTiltedCoarseObj [CompleteSpace H₁] {μ₁ : ℝ}
    {F₁ : H₁ → ℝ} (τ : H₁) (hμ₁ : 0 < μ₁) (hF₁ : StrongConvexOn univ μ₁ F₁)
    (hF₁_cont : Continuous F₁) :
    ∃! x₁ : H₁, IsMinOn (mgproxTiltedCoarseObj F₁ τ) univ x₁ := by
  have heq : mgproxTiltedCoarseObj F₁ τ = fun ξ ↦ F₁ ξ + -⟪τ, ξ⟫_ℝ := by
    ext ξ; simp [sub_eq_add_neg]
  exact heq ▸ existsUnique_isMinOn_composite hμ₁ hF₁ hF₁_cont
    (convexOn_neg_inner_left τ) (continuous_neg_inner_left τ).lowerSemicontinuous

end TiltedCoarseObj

/-! ### 2. Two-level MGOPT and MGProx operators and iterate-trajectory predicate -/

section OperatorsAndTrajectory

section TrialPt

variable {H₀ : Type*} [AddCommMonoid H₀] [Module ℝ H₀]

/-- Fine-grid line-search trial point `y₀ + α • d` from `y₀` along direction `d` with step `α`. -/
def mgproxTrialPt (y₀ d : H₀) (α : ℝ) : H₀ := y₀ + α • d

/-- Defining formula for `mgproxTrialPt`. -/
theorem mgproxTrialPt_def (y₀ d : H₀) (α : ℝ) : mgproxTrialPt y₀ d α = y₀ + α • d := rfl

/-- Evaluation simp lemma for `mgproxTrialPt`. -/
@[simp, grind =]
theorem mgproxTrialPt_apply (y₀ d : H₀) (α : ℝ) : mgproxTrialPt y₀ d α = y₀ + α • d := rfl

/-- At zero stepsize, `mgproxTrialPt y₀ d 0` returns `y₀`. -/
theorem mgproxTrialPt_zero (y₀ d : H₀) : mgproxTrialPt y₀ d 0 = y₀ := by
  rw [mgproxTrialPt_apply, zero_smul, add_zero]

/-- Along the zero search direction, `mgproxTrialPt y₀ 0 α` returns `y₀`. -/
theorem mgproxTrialPt_zero_dir (y₀ : H₀) (α : ℝ) : mgproxTrialPt y₀ 0 α = y₀ := by
  rw [mgproxTrialPt_apply, smul_zero, add_zero]

end TrialPt

section CoarseDir

variable {H₀ H₁ : Type*} [SeminormedAddCommGroup H₀] [NormedSpace ℝ H₀]
  [SeminormedAddCommGroup H₁] [NormedSpace ℝ H₁]

/-- Prolonged coarse-grid search direction `P (x₁_next - y₁)` in the fine space `H₀`. -/
def mgproxCoarseDir (P : H₁ →L[ℝ] H₀) (y₁ x₁_next : H₁) : H₀ := P (x₁_next - y₁)

/-- Defining formula for `mgproxCoarseDir`. -/
theorem mgproxCoarseDir_def (P : H₁ →L[ℝ] H₀) (y₁ x₁_next : H₁) :
    mgproxCoarseDir P y₁ x₁_next = P (x₁_next - y₁) := rfl

/-- Evaluation simp lemma for `mgproxCoarseDir`. -/
@[simp, grind =]
theorem mgproxCoarseDir_apply (P : H₁ →L[ℝ] H₀) (y₁ x₁_next : H₁) :
    mgproxCoarseDir P y₁ x₁_next = P (x₁_next - y₁) := rfl

/-- When `x₁_next = y₁`, `mgproxCoarseDir P y₁ y₁` vanishes. -/
theorem mgproxCoarseDir_self (P : H₁ →L[ℝ] H₀) (y₁ : H₁) : mgproxCoarseDir P y₁ y₁ = 0 := by
  rw [mgproxCoarseDir_apply, sub_self, map_zero]

/-- If `mgproxCoarseDir P y₁ x₁_next ≠ 0`, then `x₁_next ≠ y₁`. -/
theorem ne_of_mgproxCoarseDir_ne_zero {P : H₁ →L[ℝ] H₀} {y₁ x₁_next : H₁}
    (hd : mgproxCoarseDir P y₁ x₁_next ≠ 0) : x₁_next ≠ y₁ := fun h ↦
  hd (h ▸ mgproxCoarseDir_self P x₁_next)

end CoarseDir

section TwoLevelStepAndTrajectory

variable {H₀ H₁ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
  [SeminormedAddCommGroup H₁] [NormedSpace ℝ H₁]

/-- Single two-level `MGProx` step performing pre-smoothing `y₀ = proxGradStep grad_f₀ ψ₀ γ₀ x₀`,
coarse correction `z₀ = y₀ + α • P (x₁_next - R y₀)`, and post-smoothing on `z₀`. -/
def mgproxTwoLevelStep (grad_f₀ : H₀ → H₀) (ψ₀ : H₀ → EReal) (γ₀ : ℝ≥0)
    (P : H₁ →L[ℝ] H₀) (R : H₀ →L[ℝ] H₁) (x₀ : H₀) (x₁_next : H₁) (α : ℝ) : H₀ :=
  let y₀ := TauCeti.proxGradStep grad_f₀ ψ₀ γ₀ x₀
  TauCeti.proxGradStep grad_f₀ ψ₀ γ₀ (mgproxTrialPt y₀ (mgproxCoarseDir P (R y₀) x₁_next) α)

/-- Defining formula for `mgproxTwoLevelStep`. -/
theorem mgproxTwoLevelStep_def (grad_f₀ : H₀ → H₀) (ψ₀ : H₀ → EReal) (γ₀ : ℝ≥0)
    (P : H₁ →L[ℝ] H₀) (R : H₀ →L[ℝ] H₁) (x₀ : H₀) (x₁_next : H₁) (α : ℝ) :
    mgproxTwoLevelStep grad_f₀ ψ₀ γ₀ P R x₀ x₁_next α =
      let y₀ := TauCeti.proxGradStep grad_f₀ ψ₀ γ₀ x₀
      TauCeti.proxGradStep grad_f₀ ψ₀ γ₀
        (mgproxTrialPt y₀ (mgproxCoarseDir P (R y₀) x₁_next) α) := rfl

/-- Expanded vector formula for `mgproxTwoLevelStep`. -/
theorem mgproxTwoLevelStep_eq (grad_f₀ : H₀ → H₀) (ψ₀ : H₀ → EReal) (γ₀ : ℝ≥0)
    (P : H₁ →L[ℝ] H₀) (R : H₀ →L[ℝ] H₁) (x₀ : H₀) (x₁_next : H₁) (α : ℝ) :
    mgproxTwoLevelStep grad_f₀ ψ₀ γ₀ P R x₀ x₁_next α =
      let y₀ := TauCeti.proxGradStep grad_f₀ ψ₀ γ₀ x₀
      TauCeti.proxGradStep grad_f₀ ψ₀ γ₀ (y₀ + α • P (x₁_next - R y₀)) := rfl

/-- Smooth `MGOPT` specialization (`ψ₀ = 0`). -/
@[simp, grind =]
theorem mgproxTwoLevelStep_zero_regularizer (grad_f₀ : H₀ → H₀) (γ₀ : ℝ≥0)
    (P : H₁ →L[ℝ] H₀) (R : H₀ →L[ℝ] H₁) (x₀ : H₀) (x₁_next : H₁) (α : ℝ) :
    mgproxTwoLevelStep grad_f₀ 0 γ₀ P R x₀ x₁_next α =
      let y₀ := x₀ - (γ₀ : ℝ) • grad_f₀ x₀
      let z₀ := y₀ + α • P (x₁_next - R y₀)
      z₀ - (γ₀ : ℝ) • grad_f₀ z₀ := by simp [mgproxTwoLevelStep_def]

/-- At zero coarse stepsize `α = 0`, `mgproxTwoLevelStep` reduces to two fine `proxGradStep`s. -/
theorem mgproxTwoLevelStep_zero_alpha (grad_f₀ : H₀ → H₀) (ψ₀ : H₀ → EReal) (γ₀ : ℝ≥0)
    (P : H₁ →L[ℝ] H₀) (R : H₀ →L[ℝ] H₁) (x₀ : H₀) (x₁_next : H₁) :
    mgproxTwoLevelStep grad_f₀ ψ₀ γ₀ P R x₀ x₁_next 0 =
      TauCeti.proxGradStep grad_f₀ ψ₀ γ₀ (TauCeti.proxGradStep grad_f₀ ψ₀ γ₀ x₀) := by
  rw [mgproxTwoLevelStep_def]; dsimp only; rw [mgproxTrialPt_zero]

/-- When `x₁_next = R (proxGradStep grad_f₀ ψ₀ γ₀ x₀)`, `mgproxTwoLevelStep` reduces to two fine
`proxGradStep`s for every `α : ℝ`. -/
theorem mgproxTwoLevelStep_self_coarse (grad_f₀ : H₀ → H₀) (ψ₀ : H₀ → EReal) (γ₀ : ℝ≥0)
    (P : H₁ →L[ℝ] H₀) (R : H₀ →L[ℝ] H₁) (x₀ : H₀) (α : ℝ) :
    mgproxTwoLevelStep grad_f₀ ψ₀ γ₀ P R x₀ (R (TauCeti.proxGradStep grad_f₀ ψ₀ γ₀ x₀)) α =
      TauCeti.proxGradStep grad_f₀ ψ₀ γ₀ (TauCeti.proxGradStep grad_f₀ ψ₀ γ₀ x₀) := by
  rw [mgproxTwoLevelStep_def]; dsimp only; rw [mgproxCoarseDir_self, mgproxTrialPt_zero_dir]

/-- Predicate asserting that `(x₀, y₀, z₀)` is a valid `MGProx` iterate trajectory for minimizing
`TauCeti.compositeObj f₀ ψ₀` with proximal-gradient step parameter `γ₀`. -/
def IsMGProxIterSeq (f₀ : H₀ → ℝ) (grad_f₀ : H₀ → H₀) (ψ₀ : H₀ → EReal) (γ₀ : ℝ≥0)
    (x₀ y₀ z₀ : ℕ → H₀) : Prop :=
  ∀ k, y₀ k = TauCeti.proxGradStep grad_f₀ ψ₀ γ₀ (x₀ k) ∧
    ψ₀ (z₀ k) ≠ ⊤ ∧
    TauCeti.compositeObj f₀ ψ₀ (z₀ k) ≤ TauCeti.compositeObj f₀ ψ₀ (y₀ k) ∧
    x₀ (k + 1) = TauCeti.proxGradStep grad_f₀ ψ₀ γ₀ (z₀ k)

/-- Defining formula for `IsMGProxIterSeq`. -/
theorem isMGProxIterSeq_def (f₀ : H₀ → ℝ) (grad_f₀ : H₀ → H₀) (ψ₀ : H₀ → EReal) (γ₀ : ℝ≥0)
    (x₀ y₀ z₀ : ℕ → H₀) :
    IsMGProxIterSeq f₀ grad_f₀ ψ₀ γ₀ x₀ y₀ z₀ =
      ∀ k, y₀ k = TauCeti.proxGradStep grad_f₀ ψ₀ γ₀ (x₀ k) ∧ ψ₀ (z₀ k) ≠ ⊤ ∧
        TauCeti.compositeObj f₀ ψ₀ (z₀ k) ≤ TauCeti.compositeObj f₀ ψ₀ (y₀ k) ∧
        x₀ (k + 1) = TauCeti.proxGradStep grad_f₀ ψ₀ γ₀ (z₀ k) := rfl

/-- Equivalence unfolding `IsMGProxIterSeq`. -/
@[simp, grind =]
theorem isMGProxIterSeq_iff {f₀ : H₀ → ℝ} {grad_f₀ : H₀ → H₀} {ψ₀ : H₀ → EReal} {γ₀ : ℝ≥0}
    {x₀ y₀ z₀ : ℕ → H₀} :
    IsMGProxIterSeq f₀ grad_f₀ ψ₀ γ₀ x₀ y₀ z₀ ↔
      ∀ k, y₀ k = TauCeti.proxGradStep grad_f₀ ψ₀ γ₀ (x₀ k) ∧ ψ₀ (z₀ k) ≠ ⊤ ∧
        TauCeti.compositeObj f₀ ψ₀ (z₀ k) ≤ TauCeti.compositeObj f₀ ψ₀ (y₀ k) ∧
        x₀ (k + 1) = TauCeti.proxGradStep grad_f₀ ψ₀ γ₀ (z₀ k) := Iff.rfl

namespace IsMGProxIterSeq

/-- Pre-smoothing identity `y₀ k = proxGradStep grad_f₀ ψ₀ γ₀ (x₀ k)`. -/
theorem y_eq_proxGradStep {f₀ : H₀ → ℝ} {grad_f₀ : H₀ → H₀} {ψ₀ : H₀ → EReal} {γ₀ : ℝ≥0}
    {x₀ y₀ z₀ : ℕ → H₀} (h : IsMGProxIterSeq f₀ grad_f₀ ψ₀ γ₀ x₀ y₀ z₀) (k : ℕ) :
    y₀ k = TauCeti.proxGradStep grad_f₀ ψ₀ γ₀ (x₀ k) := (h k).1

/-- Effective-domain membership `ψ₀ (z₀ k) ≠ ⊤`. -/
theorem psi_z_ne_top {f₀ : H₀ → ℝ} {grad_f₀ : H₀ → H₀} {ψ₀ : H₀ → EReal} {γ₀ : ℝ≥0}
    {x₀ y₀ z₀ : ℕ → H₀} (h : IsMGProxIterSeq f₀ grad_f₀ ψ₀ γ₀ x₀ y₀ z₀) (k : ℕ) :
    ψ₀ (z₀ k) ≠ ⊤ := (h k).2.1

/-- Monotone coarse-correction condition `compositeObj f₀ ψ₀ (z₀ k) ≤ compositeObj f₀ ψ₀ (y₀ k)`. -/
theorem compositeObj_z_le_y {f₀ : H₀ → ℝ} {grad_f₀ : H₀ → H₀} {ψ₀ : H₀ → EReal} {γ₀ : ℝ≥0}
    {x₀ y₀ z₀ : ℕ → H₀} (h : IsMGProxIterSeq f₀ grad_f₀ ψ₀ γ₀ x₀ y₀ z₀) (k : ℕ) :
    TauCeti.compositeObj f₀ ψ₀ (z₀ k) ≤ TauCeti.compositeObj f₀ ψ₀ (y₀ k) := (h k).2.2.1

/-- Post-smoothing identity `x₀ (k + 1) = proxGradStep grad_f₀ ψ₀ γ₀ (z₀ k)`. -/
theorem x_succ_eq_proxGradStep {f₀ : H₀ → ℝ} {grad_f₀ : H₀ → H₀} {ψ₀ : H₀ → EReal} {γ₀ : ℝ≥0}
    {x₀ y₀ z₀ : ℕ → H₀} (h : IsMGProxIterSeq f₀ grad_f₀ ψ₀ γ₀ x₀ y₀ z₀) (k : ℕ) :
    x₀ (k + 1) = TauCeti.proxGradStep grad_f₀ ψ₀ γ₀ (z₀ k) := (h k).2.2.2

end IsMGProxIterSeq

/-- Constructor for `IsMGProxIterSeq` when `g₀ : H₀ → ℝ` is real-valued and the trial points
`z₀ k = mgproxTrialPt (y₀ k) (d k) (α k)` do not increase `TauCeti.compositeObj`. -/
theorem isMGProxIterSeq_of_coe_trialPt {f₀ g₀ : H₀ → ℝ} {grad_f₀ : H₀ → H₀} {γ₀ : ℝ≥0}
    {x₀ y₀ z₀ d : ℕ → H₀} {α : ℕ → ℝ}
    (hy : ∀ k, y₀ k = TauCeti.proxGradStep grad_f₀ (fun y ↦ (g₀ y : EReal)) γ₀ (x₀ k))
    (hz : ∀ k, z₀ k = mgproxTrialPt (y₀ k) (d k) (α k))
    (hdesc : ∀ k,
      TauCeti.compositeObj f₀ (fun y ↦ (g₀ y : EReal)) (mgproxTrialPt (y₀ k) (d k) (α k)) ≤
        TauCeti.compositeObj f₀ (fun y ↦ (g₀ y : EReal)) (y₀ k))
    (hx : ∀ k, x₀ (k + 1) = TauCeti.proxGradStep grad_f₀ (fun y ↦ (g₀ y : EReal)) γ₀ (z₀ k)) :
    IsMGProxIterSeq f₀ grad_f₀ (fun y ↦ (g₀ y : EReal)) γ₀ x₀ y₀ z₀ :=
  fun k ↦ ⟨hy k, EReal.coe_ne_top _, (hz k).symm ▸ hdesc k, hx k⟩

/-- Any trajectory generated by `mgproxTwoLevelStep` with real-valued `g₀ : H₀ → ℝ` and monotone
coarse stepsizes `α k` satisfies `IsMGProxIterSeq`. -/
theorem isMGProxIterSeq_of_twoLevelStep_coe {f₀ g₀ : H₀ → ℝ} {grad_f₀ : H₀ → H₀} {γ₀ : ℝ≥0}
    {P : ℕ → H₁ →L[ℝ] H₀} {R : ℕ → H₀ →L[ℝ] H₁} {x₀ : ℕ → H₀} {x₁_next : ℕ → H₁} {α : ℕ → ℝ}
    (hstep : ∀ k, x₀ (k + 1) =
      mgproxTwoLevelStep grad_f₀ (fun y ↦ (g₀ y : EReal)) γ₀ (P k) (R k) (x₀ k)
        (x₁_next k) (α k))
    (hdesc : ∀ k,
      let yk := TauCeti.proxGradStep grad_f₀ (fun y ↦ (g₀ y : EReal)) γ₀ (x₀ k)
      TauCeti.compositeObj f₀ (fun y ↦ (g₀ y : EReal))
          (mgproxTrialPt yk (mgproxCoarseDir (P k) (R k yk) (x₁_next k)) (α k)) ≤
        TauCeti.compositeObj f₀ (fun y ↦ (g₀ y : EReal)) yk) :
    IsMGProxIterSeq f₀ grad_f₀ (fun y ↦ (g₀ y : EReal)) γ₀ x₀
      (fun k ↦ TauCeti.proxGradStep grad_f₀ (fun y ↦ (g₀ y : EReal)) γ₀ (x₀ k))
      (fun k ↦
        let yk := TauCeti.proxGradStep grad_f₀ (fun y ↦ (g₀ y : EReal)) γ₀ (x₀ k)
        mgproxTrialPt yk (mgproxCoarseDir (P k) (R k yk) (x₁_next k)) (α k)) := by
  refine isMGProxIterSeq_of_coe_trialPt (fun _ ↦ rfl) (fun _ ↦ rfl) hdesc fun k ↦ ?_
  rw [hstep k, mgproxTwoLevelStep_def]

end TwoLevelStepAndTrajectory

section TrajectoryWitnesses

variable {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [Nontrivial H₀]

/-- Positive non-vacuity witness: on any nontrivial real normed space `H₀`, there exists a
non-stationary trajectory (`x₀ 0 ≠ x₀ 1`) satisfying `IsMGProxIterSeq`. -/
theorem exists_nontrivial_isMGProxIterSeq :
    ∃ (f₀ : H₀ → ℝ) (grad_f₀ : H₀ → H₀) (ψ₀ : H₀ → EReal) (γ₀ : ℝ≥0) (x₀ y₀ z₀ : ℕ → H₀),
      0 < γ₀ ∧ x₀ 0 ≠ x₀ 1 ∧ IsMGProxIterSeq f₀ grad_f₀ ψ₀ γ₀ x₀ y₀ z₀ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H₀)
  let γ₀ : ℝ≥0 := ⟨1 / 2, by positivity⟩
  let x₀ : ℕ → H₀ := fun k ↦ ((1 / 4 : ℝ) ^ k) • v
  let y₀ : ℕ → H₀ := fun k ↦ ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k) • v
  have hγ₀ : 0 < γ₀ := NNReal.coe_pos.1 (by change (0 : ℝ) < 1 / 2; norm_num)
  have hx01 : x₀ 0 ≠ x₀ 1 := fun heq ↦ by
    have hsub : ((1 : ℝ) - 1 / 4) • v = 0 := by
      rw [sub_smul]; simpa [x₀] using sub_eq_zero.2 heq
    exact (smul_eq_zero.1 hsub).elim (by norm_num) hv
  have hstep : ∀ w : ℝ, w • v - (γ₀ : ℝ) • (w • v) = ((1 / 2 : ℝ) * w) • v := fun w ↦ by
    rw [show (γ₀ : ℝ) = 1 / 2 from rfl, smul_smul, ← sub_smul]; congr 1; ring
  refine ⟨fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2, id, 0, γ₀, x₀, y₀, y₀, hγ₀, hx01, fun k ↦ ?_⟩
  refine ⟨?_, EReal.zero_ne_top, le_rfl, ?_⟩
  · rw [TauCeti.proxGradStep_zero_regularizer, id_eq]; exact (hstep ((1 / 4 : ℝ) ^ k)).symm
  · rw [TauCeti.proxGradStep_zero_regularizer, id_eq]; dsimp only [x₀, y₀]
    rw [hstep, pow_succ']; congr 1; ring

/-- Negative non-tautology witness: on any nontrivial real normed space `H₀`, there exist sequences
violating `IsMGProxIterSeq` due to coarse objective ascent. -/
theorem exists_not_isMGProxIterSeq :
    ∃ (f₀ : H₀ → ℝ) (grad_f₀ : H₀ → H₀) (ψ₀ : H₀ → EReal) (γ₀ : ℝ≥0) (x₀ y₀ z₀ : ℕ → H₀),
      0 < γ₀ ∧ ¬ IsMGProxIterSeq f₀ grad_f₀ ψ₀ γ₀ x₀ y₀ z₀ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H₀)
  refine ⟨fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2, id, 0, 1, (fun _ ↦ 0), (fun _ ↦ 0), (fun _ ↦ v),
    one_pos, fun hseq ↦ ?_⟩
  have hle := hseq.compositeObj_z_le_y 0
  simp only [TauCeti.compositeObj_zero_right, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero] at hle
  nlinarith [sq_pos_of_pos (norm_pos_iff.2 hv)]

end TrajectoryWitnesses

end OperatorsAndTrajectory

/-! ### 3. Fixed-point preservation across fine and coarse levels -/

section FixedPointPreservation

variable {H₀ H₁ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]

/-- At any global minimizer `x₀` of `f₀ + g₀` on `univ`, `0` belongs to `∂(f₀ + g₀)(x₀)`. -/
theorem zero_mem_subdifferential_composite_coe_of_isMinOn {f₀ g₀ : H₀ → ℝ} {x₀ : H₀}
    (hmin : IsMinOn (fun x ↦ f₀ x + g₀ x) univ x₀) :
    0 ∈ TauCeti.subdifferential (innerₗ H₀)
      (TauCeti.erealCompositeObj f₀ (fun y ↦ (g₀ y : EReal))) x₀ := by
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨TauCeti.erealCompositeObj_ne_bot (fun y ↦ EReal.coe_ne_bot (g₀ y)) x₀,
    by simp, fun z ↦ ?_⟩
  simp only [TauCeti.erealCompositeObj_coe, map_zero, EReal.coe_zero, add_zero,
    EReal.coe_le_coe_iff]
  exact hmin (mem_univ z)

/-- Any global minimizer `x₀` of convex `f₀ + g₀` (`f₀` Fréchet differentiable at `x₀`, `0 < γ₀`)
is a fixed point of `TauCeti.proxGradStep`. -/
theorem proxGradStep_eq_self_of_isMinOn_composite {f₀ g₀ : H₀ → ℝ} {grad_f₀ : H₀ → H₀}
    {γ₀ : ℝ≥0} {x₀ : H₀} (hf₀_conv : ConvexOn ℝ univ f₀)
    (hf₀_deriv : HasFDerivAt f₀ (innerSL ℝ (grad_f₀ x₀)) x₀)
    (hg₀_conv : ConvexOn ℝ univ g₀) (hγ₀ : 0 < γ₀)
    (hmin : IsMinOn (fun x ↦ f₀ x + g₀ x) univ x₀) :
    TauCeti.proxGradStep grad_f₀ (fun y ↦ (g₀ y : EReal)) γ₀ x₀ = x₀ := by
  let ψ₀ : H₀ → EReal := fun y ↦ (g₀ y : EReal)
  have hψ₀_prop : TauCeti.IsProper ψ₀ := TauCeti.isProper_coe g₀
  have hψ₀_conv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2} := by
    simpa only [ψ₀, mem_univ, ↓reduceIte] using TauCeti.convexOn_iff_convex_epigraph_ite.1 hg₀_conv
  have hneg_mem : -grad_f₀ x₀ ∈ TauCeti.subdifferential (innerₗ H₀) ψ₀ x₀ := by
    simpa only [zero_sub] using
      (mem_subdifferential_erealCompositeObj_iff hf₀_conv hf₀_deriv hψ₀_conv).1
        (zero_mem_subdifferential_composite_coe_of_isMinOn hmin)
  have hx₀_res : x₀ ∈ TauCeti.moreauYosidaResolvent ψ₀ γ₀ (x₀ - (γ₀ : ℝ) • grad_f₀ x₀) := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hψ₀_prop hψ₀_conv hγ₀,
      show x₀ - (γ₀ : ℝ) • grad_f₀ x₀ - x₀ = -((γ₀ : ℝ) • grad_f₀ x₀) by abel,
      smul_neg, inv_smul_smul₀ (NNReal.coe_pos.2 hγ₀).ne']
    exact hneg_mem
  exact TauCeti.subsingleton_moreauYosidaResolvent hψ₀_prop hψ₀_conv hγ₀ _
    (TauCeti.proximalMap_mem_of_nonempty ⟨x₀, hx₀_res⟩) hx₀_res

/-- At a global minimizer `x₀` of `f₀ + g₀` under `IsSubdiffSingletonUnder R`,
`R '' ∂(f₀ + g₀)(x₀) = {0}`. -/
theorem image_subdifferential_eq_singleton_zero_of_isMinOn {R : H₀ →L[ℝ] H₁} {f₀ g₀ : H₀ → ℝ}
    {x₀ : H₀} (hmin : IsMinOn (fun x ↦ f₀ x + g₀ x) univ x₀)
    (hR : IsSubdiffSingletonUnder R
      (TauCeti.erealCompositeObj f₀ (fun y ↦ (g₀ y : EReal))) x₀) :
    R '' TauCeti.subdifferential (innerₗ H₀)
      (TauCeti.erealCompositeObj f₀ (fun y ↦ (g₀ y : EReal))) x₀ = {0} := by
  simpa only [map_zero] using
    image_subdifferential_eq_singleton_of_isSubdiffSingletonUnder hR
      (zero_mem_subdifferential_composite_coe_of_isMinOn hmin)

/-- At a global minimizer `x₀` of `f₀ + g₀` under `IsSubdiffSingletonUnder R`, every
`τ ∈ mgproxTauSet R F₀_ext F₁_ext x₀ y₁` belongs directly to `∂F₁(y₁)`. -/
theorem mem_subdifferential_coarse_of_isMinOn_of_mem_mgproxTauSet {R : H₀ →L[ℝ] H₁}
    {f₀ g₀ : H₀ → ℝ} {F₁ : H₁ → EReal} {x₀ : H₀} {y₁ τ : H₁}
    (hmin : IsMinOn (fun x ↦ f₀ x + g₀ x) univ x₀)
    (hR : IsSubdiffSingletonUnder R
      (TauCeti.erealCompositeObj f₀ (fun y ↦ (g₀ y : EReal))) x₀)
    (hτ : τ ∈ mgproxTauSet R
      (TauCeti.erealCompositeObj f₀ (fun y ↦ (g₀ y : EReal))) F₁ x₀ y₁) :
    τ ∈ TauCeti.subdifferential (innerₗ H₁) F₁ y₁ := by
  simpa only [map_zero, zero_add] using
    (mem_mgproxTauSet_iff_add_mem_of_isSubdiffSingletonUnder hR
      (zero_mem_subdifferential_composite_coe_of_isMinOn hmin)).1 hτ

/-- When `x₀` minimizes `f₀ + g₀`, `R` collapses `∂(f₀ + g₀)(x₀)`, `F₁` is `μ₁`-strongly convex
(`0 < μ₁`), and `τ ∈ mgproxTauSet ... x₀ y₁`, `x₁_next` minimizes `mgproxTiltedCoarseObj F₁ τ`
on `univ` if and only if `x₁_next = y₁`. -/
theorem isMinOn_univ_mgproxTiltedCoarseObj_iff_eq {R : H₀ →L[ℝ] H₁} {f₀ g₀ : H₀ → ℝ}
    {μ₁ : ℝ} {F₁ : H₁ → ℝ} {x₀ : H₀} {y₁ τ x₁_next : H₁}
    (hmin : IsMinOn (fun x ↦ f₀ x + g₀ x) univ x₀)
    (hR : IsSubdiffSingletonUnder R
      (TauCeti.erealCompositeObj f₀ (fun y ↦ (g₀ y : EReal))) x₀)
    (hμ₁ : 0 < μ₁) (hF₁ : StrongConvexOn univ μ₁ F₁)
    (hτ : τ ∈ mgproxTauSet R (TauCeti.erealCompositeObj f₀ (fun y ↦ (g₀ y : EReal)))
      (fun ξ ↦ (F₁ ξ : EReal)) x₀ y₁) :
    IsMinOn (mgproxTiltedCoarseObj F₁ τ) univ x₁_next ↔ x₁_next = y₁ := by
  have hy₁_min : IsMinOn (mgproxTiltedCoarseObj F₁ τ) univ y₁ :=
    (isMinOn_univ_mgproxTiltedCoarseObj_iff_mem_subdifferential F₁ τ y₁).2
      (mem_subdifferential_coarse_of_isMinOn_of_mem_mgproxTauSet hmin hR hτ)
  exact ⟨fun hx₁ ↦ eq_of_isMinOn_univ_mgproxTiltedCoarseObj hμ₁ hF₁ hx₁ hy₁_min,
    fun h ↦ h ▸ hy₁_min⟩

/-- Complete fixed-point preservation chain for two-level `MGProx` at a global minimizer `x₀` of
`f₀ + g₀` on `univ`. -/
theorem mgprox_fixedPoint_of_isMinOn {f₀ g₀ : H₀ → ℝ} {grad_f₀ : H₀ → H₀} {γ₀ : ℝ≥0}
    (P : H₁ →L[ℝ] H₀) {R : H₀ →L[ℝ] H₁} {μ₁ : ℝ} {F₁ : H₁ → ℝ} {x₀ : H₀} {τ x₁_next : H₁}
    (α : ℝ) (hf₀_conv : ConvexOn ℝ univ f₀)
    (hf₀_deriv : HasFDerivAt f₀ (innerSL ℝ (grad_f₀ x₀)) x₀)
    (hg₀_conv : ConvexOn ℝ univ g₀) (hγ₀ : 0 < γ₀)
    (hmin : IsMinOn (fun x ↦ f₀ x + g₀ x) univ x₀)
    (hR : IsSubdiffSingletonUnder R
      (TauCeti.erealCompositeObj f₀ (fun y ↦ (g₀ y : EReal))) x₀)
    (hμ₁ : 0 < μ₁) (hF₁ : StrongConvexOn univ μ₁ F₁)
    (hτ : τ ∈ mgproxTauSet R (TauCeti.erealCompositeObj f₀ (fun y ↦ (g₀ y : EReal)))
      (fun ξ ↦ (F₁ ξ : EReal)) x₀ (R x₀))
    (hx₁ : IsMinOn (mgproxTiltedCoarseObj F₁ τ) univ x₁_next) :
    let ψ₀ := fun y : H₀ ↦ (g₀ y : EReal)
    let y₀ := TauCeti.proxGradStep grad_f₀ ψ₀ γ₀ x₀
    let y₁ := R y₀
    y₀ = x₀ ∧
      R '' TauCeti.subdifferential (innerₗ H₀) (TauCeti.erealCompositeObj f₀ ψ₀) x₀ = {0} ∧
      τ ∈ TauCeti.subdifferential (innerₗ H₁) (fun ξ ↦ (F₁ ξ : EReal)) (R x₀) ∧
      x₁_next = y₁ ∧ mgproxCoarseDir P y₁ x₁_next = 0 ∧
      mgproxTrialPt y₀ (mgproxCoarseDir P y₁ x₁_next) α = x₀ ∧
      mgproxTwoLevelStep grad_f₀ ψ₀ γ₀ P R x₀ x₁_next α = x₀ := by
  dsimp only
  have hy₀ := proxGradStep_eq_self_of_isMinOn_composite hf₀_conv hf₀_deriv hg₀_conv hγ₀ hmin
  have hx₁_eq : x₁_next = R x₀ :=
    (isMinOn_univ_mgproxTiltedCoarseObj_iff_eq hmin hR hμ₁ hF₁ hτ).1 hx₁
  have hx₁_y₁ : x₁_next = R (TauCeti.proxGradStep grad_f₀ (fun y ↦ (g₀ y : EReal)) γ₀ x₀) := by
    rw [hy₀, hx₁_eq]
  refine ⟨hy₀, image_subdifferential_eq_singleton_zero_of_isMinOn hmin hR,
    mem_subdifferential_coarse_of_isMinOn_of_mem_mgproxTauSet hmin hR hτ, hx₁_y₁, ?_, ?_, ?_⟩
  · rw [hx₁_y₁, mgproxCoarseDir_self]
  · rw [hx₁_y₁, mgproxCoarseDir_self, mgproxTrialPt_zero_dir, hy₀]
  · rw [hx₁_y₁, mgproxTwoLevelStep_self_coarse, hy₀, hy₀]

/-- Standalone fixed-point equation for `mgproxTwoLevelStep` at a fine global minimizer `x₀`. -/
theorem mgproxTwoLevelStep_eq_self_of_isMinOn {f₀ g₀ : H₀ → ℝ} {grad_f₀ : H₀ → H₀} {γ₀ : ℝ≥0}
    (P : H₁ →L[ℝ] H₀) {R : H₀ →L[ℝ] H₁} {μ₁ : ℝ} {F₁ : H₁ → ℝ} {x₀ : H₀} {τ x₁_next : H₁}
    (α : ℝ) (hf₀_conv : ConvexOn ℝ univ f₀)
    (hf₀_deriv : HasFDerivAt f₀ (innerSL ℝ (grad_f₀ x₀)) x₀)
    (hg₀_conv : ConvexOn ℝ univ g₀) (hγ₀ : 0 < γ₀)
    (hmin : IsMinOn (fun x ↦ f₀ x + g₀ x) univ x₀)
    (hR : IsSubdiffSingletonUnder R
      (TauCeti.erealCompositeObj f₀ (fun y ↦ (g₀ y : EReal))) x₀)
    (hμ₁ : 0 < μ₁) (hF₁ : StrongConvexOn univ μ₁ F₁)
    (hτ : τ ∈ mgproxTauSet R (TauCeti.erealCompositeObj f₀ (fun y ↦ (g₀ y : EReal)))
      (fun ξ ↦ (F₁ ξ : EReal)) x₀ (R x₀))
    (hx₁ : IsMinOn (mgproxTiltedCoarseObj F₁ τ) univ x₁_next) :
    mgproxTwoLevelStep grad_f₀ (fun y ↦ (g₀ y : EReal)) γ₀ P R x₀ x₁_next α = x₀ :=
  (mgprox_fixedPoint_of_isMinOn P α hf₀_conv hf₀_deriv hg₀_conv hγ₀ hmin hR hμ₁ hF₁ hτ hx₁
    ).2.2.2.2.2.2

/-- $\tau$-choice invariance of fixed-point preservation across any two elements
`τ, τ' ∈ mgproxTauSet R F₀_ext F₁_ext x₀ (R x₀)` at a fine global minimizer `x₀`. -/
theorem mgprox_fixedPoint_invariance_of_mem_mgproxTauSet {f₀ g₀ : H₀ → ℝ} {grad_f₀ : H₀ → H₀}
    {γ₀ : ℝ≥0} (P : H₁ →L[ℝ] H₀) {R : H₀ →L[ℝ] H₁} {μ₁ : ℝ} {F₁ : H₁ → ℝ} {x₀ : H₀}
    {τ τ' x₁ x₁' : H₁} (α α' : ℝ) (hf₀_conv : ConvexOn ℝ univ f₀)
    (hf₀_deriv : HasFDerivAt f₀ (innerSL ℝ (grad_f₀ x₀)) x₀)
    (hg₀_conv : ConvexOn ℝ univ g₀) (hγ₀ : 0 < γ₀)
    (hmin : IsMinOn (fun x ↦ f₀ x + g₀ x) univ x₀)
    (hR : IsSubdiffSingletonUnder R
      (TauCeti.erealCompositeObj f₀ (fun y ↦ (g₀ y : EReal))) x₀)
    (hμ₁ : 0 < μ₁) (hF₁ : StrongConvexOn univ μ₁ F₁)
    (hτ : τ ∈ mgproxTauSet R (TauCeti.erealCompositeObj f₀ (fun y ↦ (g₀ y : EReal)))
      (fun ξ ↦ (F₁ ξ : EReal)) x₀ (R x₀))
    (hτ' : τ' ∈ mgproxTauSet R (TauCeti.erealCompositeObj f₀ (fun y ↦ (g₀ y : EReal)))
      (fun ξ ↦ (F₁ ξ : EReal)) x₀ (R x₀))
    (hx₁ : IsMinOn (mgproxTiltedCoarseObj F₁ τ) univ x₁)
    (hx₁' : IsMinOn (mgproxTiltedCoarseObj F₁ τ') univ x₁') :
    x₁ = R x₀ ∧ x₁' = R x₀ ∧ x₁ = x₁' ∧
      mgproxTwoLevelStep grad_f₀ (fun y ↦ (g₀ y : EReal)) γ₀ P R x₀ x₁ α = x₀ ∧
      mgproxTwoLevelStep grad_f₀ (fun y ↦ (g₀ y : EReal)) γ₀ P R x₀ x₁' α' = x₀ := by
  have heq₁ : x₁ = R x₀ := (isMinOn_univ_mgproxTiltedCoarseObj_iff_eq hmin hR hμ₁ hF₁ hτ).1 hx₁
  have heq₁' : x₁' = R x₀ := (isMinOn_univ_mgproxTiltedCoarseObj_iff_eq hmin hR hμ₁ hF₁ hτ').1 hx₁'
  exact ⟨heq₁, heq₁', heq₁.trans heq₁'.symm,
    mgproxTwoLevelStep_eq_self_of_isMinOn P α hf₀_conv hf₀_deriv hg₀_conv hγ₀ hmin hR hμ₁ hF₁
      hτ hx₁,
    mgproxTwoLevelStep_eq_self_of_isMinOn P α' hf₀_conv hf₀_deriv hg₀_conv hγ₀ hmin hR hμ₁ hF₁
      hτ' hx₁'⟩

/-- Under `IsSubdiffSingletonUnder R F₀_ext y₀` and `τ ∈ mgproxTauSet R F₀_ext F₁_ext y₀ y₁`,
`R s₀ ∈ ∂(mgproxTiltedCoarseObj F₁ τ)(y₁)` for every fine subgradient `s₀ ∈ ∂F₀_ext(y₀)`. -/
theorem map_mem_subdifferential_mgproxTiltedCoarseObj_of_mem_mgproxTauSet {R : H₀ →L[ℝ] H₁}
    {F₀_ext : H₀ → EReal} {F₁ : H₁ → ℝ} {y₀ s₀ : H₀} {y₁ τ : H₁}
    (hR : IsSubdiffSingletonUnder R F₀_ext y₀)
    (hτ : τ ∈ mgproxTauSet R F₀_ext (fun ξ ↦ (F₁ ξ : EReal)) y₀ y₁)
    (hs₀ : s₀ ∈ TauCeti.subdifferential (innerₗ H₀) F₀_ext y₀) :
    R s₀ ∈ TauCeti.subdifferential (innerₗ H₁)
      (fun ξ ↦ ((mgproxTiltedCoarseObj F₁ τ ξ : ℝ) : EReal)) y₁ := by
  rw [mem_subdifferential_mgproxTiltedCoarseObj_coe_iff]
  exact (mem_mgproxTauSet_iff_add_mem_of_isSubdiffSingletonUnder hR hs₀).1 hτ

end FixedPointPreservation

/-! ### 4. Coarse-correction descent angle, convex case, and inexact coarse solve -/

section CoarseDescentAngle

variable {H₀ H₁ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]

/-- Master coarse-objective gap bound: for `0 ≤ c` and Galerkin prolongation
`mgproxProlongation c R`, every `s₀ ∈ ∂F₀_ext(y₀)` satisfies
`⟪s₀, mgproxCoarseDir (mgproxProlongation c R) y₁ x₁_next⟫_ℝ ≤
  c * (mgproxTiltedCoarseObj F₁ τ x₁_next - mgproxTiltedCoarseObj F₁ τ y₁)`. -/
theorem inner_mgproxCoarseDir_le_mul_tiltedCoarseObj_sub {c : ℝ} {R : H₀ →L[ℝ] H₁}
    {F₀_ext : H₀ → EReal} {F₁ : H₁ → ℝ} {y₀ s₀ : H₀} {y₁ τ : H₁} (x₁_next : H₁)
    (hc : 0 ≤ c) (hR : IsSubdiffSingletonUnder R F₀_ext y₀)
    (hτ : τ ∈ mgproxTauSet R F₀_ext (fun ξ ↦ (F₁ ξ : EReal)) y₀ y₁)
    (hs₀ : s₀ ∈ TauCeti.subdifferential (innerₗ H₀) F₀_ext y₀) :
    ⟪s₀, mgproxCoarseDir (mgproxProlongation c R) y₁ x₁_next⟫_ℝ ≤
      c * (mgproxTiltedCoarseObj F₁ τ x₁_next - mgproxTiltedCoarseObj F₁ τ y₁) := by
  have hineq := (TauCeti.mem_subdifferential_coe_iff (innerₗ H₁)
    (mgproxTiltedCoarseObj F₁ τ)).1
    (map_mem_subdifferential_mgproxTiltedCoarseObj_of_mem_mgproxTauSet hR hτ hs₀) x₁_next
  rw [innerₗ_apply_apply, real_inner_comm] at hineq
  rw [mgproxCoarseDir_apply, inner_mgproxProlongation_right]
  exact mul_le_mul_of_nonneg_left (by linarith) hc

/-- Inexact coarse-solve strict descent angle whenever `0 < c` and `x₁_next` strictly improves
`mgproxTiltedCoarseObj F₁ τ` relative to `y₁`. -/
theorem inner_mgproxCoarseDir_lt_zero_of_tiltedCoarseObj_lt {c : ℝ} {R : H₀ →L[ℝ] H₁}
    {F₀_ext : H₀ → EReal} {F₁ : H₁ → ℝ} {y₀ s₀ : H₀} {y₁ τ x₁_next : H₁}
    (hc : 0 < c) (hR : IsSubdiffSingletonUnder R F₀_ext y₀)
    (hτ : τ ∈ mgproxTauSet R F₀_ext (fun ξ ↦ (F₁ ξ : EReal)) y₀ y₁)
    (himp : mgproxTiltedCoarseObj F₁ τ x₁_next < mgproxTiltedCoarseObj F₁ τ y₁)
    (hs₀ : s₀ ∈ TauCeti.subdifferential (innerₗ H₀) F₀_ext y₀) :
    ⟪s₀, mgproxCoarseDir (mgproxProlongation c R) y₁ x₁_next⟫_ℝ ≤
        c * (mgproxTiltedCoarseObj F₁ τ x₁_next - mgproxTiltedCoarseObj F₁ τ y₁) ∧
      c * (mgproxTiltedCoarseObj F₁ τ x₁_next - mgproxTiltedCoarseObj F₁ τ y₁) < 0 :=
  ⟨inner_mgproxCoarseDir_le_mul_tiltedCoarseObj_sub x₁_next hc.le hR hτ hs₀,
    mul_neg_of_pos_of_neg hc (sub_neg.2 himp)⟩

/-- Directional-derivative upper bound for inexact coarse updates on composite `f₀ + g₀`. -/
theorem rightDirectionalDeriv_le_mul_tiltedCoarseObj_sub {c : ℝ} {R : H₀ →L[ℝ] H₁}
    {f₀ g₀ : H₀ → ℝ} {grad_f₀ : H₀ → H₀} {F₁ : H₁ → ℝ} {y₀ : H₀} {y₁ τ : H₁} (x₁_next : H₁)
    (hc : 0 ≤ c) (hf₀_conv : ConvexOn ℝ univ f₀)
    (hf₀_deriv : HasFDerivAt f₀ (innerSL ℝ (grad_f₀ y₀)) y₀)
    (hg₀_conv : ConvexOn ℝ univ g₀) (hg₀_cont : ContinuousAt g₀ y₀)
    (hR : IsSubdiffSingletonUnder R
      (TauCeti.erealCompositeObj f₀ (fun y ↦ (g₀ y : EReal))) y₀)
    (hτ : τ ∈ mgproxTauSet R (TauCeti.erealCompositeObj f₀ (fun y ↦ (g₀ y : EReal)))
      (fun ξ ↦ (F₁ ξ : EReal)) y₀ y₁) :
    PaperLib.Optimization.rightDirectionalDeriv (fun y ↦ f₀ y + g₀ y) y₀
        (mgproxCoarseDir (mgproxProlongation c R) y₁ x₁_next) ≤
      c * (mgproxTiltedCoarseObj F₁ τ x₁_next - mgproxTiltedCoarseObj F₁ τ y₁) := by
  obtain ⟨⟨sMax, hsMax, hsMax_eq⟩, -⟩ :=
    isGreatest_inner_subdifferential_composite_rightDirectionalDeriv hf₀_conv hf₀_deriv
      hg₀_conv hg₀_cont (mgproxCoarseDir (mgproxProlongation c R) y₁ x₁_next)
  dsimp only at hsMax_eq
  exact hsMax_eq ▸ inner_mgproxCoarseDir_le_mul_tiltedCoarseObj_sub x₁_next hc hR hτ hsMax

/-- Convex non-ascent angle property: without strong convexity, whenever `x₁_next` minimizes
`mgproxTiltedCoarseObj F₁ τ` on `univ` and `0 ≤ c`, every `s₀ ∈ ∂F₀_ext(y₀)` satisfies
`⟪s₀, mgproxCoarseDir (mgproxProlongation c R) y₁ x₁_next⟫_ℝ ≤ 0`. -/
theorem inner_mgproxCoarseDir_nonpos_of_isMinOn {c : ℝ} {R : H₀ →L[ℝ] H₁}
    {F₀_ext : H₀ → EReal} {F₁ : H₁ → ℝ} {y₀ s₀ : H₀} {y₁ τ x₁_next : H₁}
    (hc : 0 ≤ c) (hR : IsSubdiffSingletonUnder R F₀_ext y₀)
    (hτ : τ ∈ mgproxTauSet R F₀_ext (fun ξ ↦ (F₁ ξ : EReal)) y₀ y₁)
    (hx₁ : IsMinOn (mgproxTiltedCoarseObj F₁ τ) univ x₁_next)
    (hs₀ : s₀ ∈ TauCeti.subdifferential (innerₗ H₀) F₀_ext y₀) :
    ⟪s₀, mgproxCoarseDir (mgproxProlongation c R) y₁ x₁_next⟫_ℝ ≤ 0 :=
  (inner_mgproxCoarseDir_le_mul_tiltedCoarseObj_sub x₁_next hc hR hτ hs₀).trans
    (mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.2 (hx₁ (mem_univ y₁))))

/-- Quantitative strongly convex coarse-correction angle bound:
`⟪s₀, mgproxCoarseDir (mgproxProlongation c R) y₁ x₁_next⟫_ℝ ≤ -c * μ₁ * ‖x₁_next - y₁‖ ^ 2`. -/
theorem inner_mgproxCoarseDir_le_neg_mul_norm_sub_sq {c μ₁ : ℝ} {R : H₀ →L[ℝ] H₁}
    {F₀_ext : H₀ → EReal} {F₁ : H₁ → ℝ} {y₀ s₀ : H₀} {y₁ τ x₁_next : H₁}
    (hc : 0 ≤ c) (hF₁ : StrongConvexOn univ μ₁ F₁)
    (hR : IsSubdiffSingletonUnder R F₀_ext y₀)
    (hτ : τ ∈ mgproxTauSet R F₀_ext (fun ξ ↦ (F₁ ξ : EReal)) y₀ y₁)
    (hx₁ : IsMinOn (mgproxTiltedCoarseObj F₁ τ) univ x₁_next)
    (hs₀ : s₀ ∈ TauCeti.subdifferential (innerₗ H₀) F₀_ext y₀) :
    ⟪s₀, mgproxCoarseDir (mgproxProlongation c R) y₁ x₁_next⟫_ℝ ≤
      -c * μ₁ * ‖x₁_next - y₁‖ ^ 2 := by
  have h0_x₁ : 0 ∈ TauCeti.subdifferential (innerₗ H₁)
      (fun ξ ↦ ((mgproxTiltedCoarseObj F₁ τ ξ : ℝ) : EReal)) x₁_next :=
    (zero_mem_subdifferential_mgproxTiltedCoarseObj_coe_iff F₁ τ x₁_next).2
      ((isMinOn_univ_mgproxTiltedCoarseObj_iff_mem_subdifferential F₁ τ x₁_next).1 hx₁)
  have hmono := subdifferential_strong_monotone_of_strongConvexOn
    (strongConvexOn_mgproxTiltedCoarseObj τ hF₁) h0_x₁
    (map_mem_subdifferential_mgproxTiltedCoarseObj_of_mem_mgproxTauSet hR hτ hs₀)
  rw [zero_sub, inner_neg_left] at hmono
  rw [mgproxCoarseDir_apply, inner_mgproxProlongation_right]
  calc
    c * ⟪R s₀, x₁_next - y₁⟫_ℝ ≤ c * -(μ₁ * ‖x₁_next - y₁‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hc
    _ = -c * μ₁ * ‖x₁_next - y₁‖ ^ 2 := by ring

/-- Strict obtuse-angle bound under `x₁_next ≠ y₁` (`0 < c`, `0 < μ₁`). -/
theorem inner_mgproxCoarseDir_lt_zero_of_ne {c μ₁ : ℝ} {R : H₀ →L[ℝ] H₁}
    {F₀_ext : H₀ → EReal} {F₁ : H₁ → ℝ} {y₀ s₀ : H₀} {y₁ τ x₁_next : H₁}
    (hc : 0 < c) (hμ₁ : 0 < μ₁) (hF₁ : StrongConvexOn univ μ₁ F₁)
    (hR : IsSubdiffSingletonUnder R F₀_ext y₀)
    (hτ : τ ∈ mgproxTauSet R F₀_ext (fun ξ ↦ (F₁ ξ : EReal)) y₀ y₁)
    (hx₁ : IsMinOn (mgproxTiltedCoarseObj F₁ τ) univ x₁_next)
    (hne : x₁_next ≠ y₁) (hs₀ : s₀ ∈ TauCeti.subdifferential (innerₗ H₀) F₀_ext y₀) :
    ⟪s₀, mgproxCoarseDir (mgproxProlongation c R) y₁ x₁_next⟫_ℝ ≤
        -c * μ₁ * ‖x₁_next - y₁‖ ^ 2 ∧
      -c * μ₁ * ‖x₁_next - y₁‖ ^ 2 < 0 := by
  refine ⟨inner_mgproxCoarseDir_le_neg_mul_norm_sub_sq hc.le hF₁ hR hτ hx₁ hs₀, ?_⟩
  have hpos : 0 < c * μ₁ * ‖x₁_next - y₁‖ ^ 2 :=
    mul_pos (mul_pos hc hμ₁) (sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)))
  linarith

/-- Strict obtuse-angle bound under `mgproxCoarseDir (mgproxProlongation c R) y₁ x₁_next ≠ 0`. -/
theorem inner_mgproxCoarseDir_lt_zero_of_dir_ne_zero {c μ₁ : ℝ} {R : H₀ →L[ℝ] H₁}
    {F₀_ext : H₀ → EReal} {F₁ : H₁ → ℝ} {y₀ s₀ : H₀} {y₁ τ x₁_next : H₁}
    (hc : 0 < c) (hμ₁ : 0 < μ₁) (hF₁ : StrongConvexOn univ μ₁ F₁)
    (hR : IsSubdiffSingletonUnder R F₀_ext y₀)
    (hτ : τ ∈ mgproxTauSet R F₀_ext (fun ξ ↦ (F₁ ξ : EReal)) y₀ y₁)
    (hx₁ : IsMinOn (mgproxTiltedCoarseObj F₁ τ) univ x₁_next)
    (hd : mgproxCoarseDir (mgproxProlongation c R) y₁ x₁_next ≠ 0)
    (hs₀ : s₀ ∈ TauCeti.subdifferential (innerₗ H₀) F₀_ext y₀) :
    ⟪s₀, mgproxCoarseDir (mgproxProlongation c R) y₁ x₁_next⟫_ℝ ≤
        -c * μ₁ * ‖x₁_next - y₁‖ ^ 2 ∧
      -c * μ₁ * ‖x₁_next - y₁‖ ^ 2 < 0 :=
  inner_mgproxCoarseDir_lt_zero_of_ne hc hμ₁ hF₁ hR hτ hx₁ (ne_of_mgproxCoarseDir_ne_zero hd) hs₀

/-- Quantitative directional-derivative bound along the prolonged coarse search direction:
`rightDirectionalDeriv (fun y ↦ f₀ y + g₀ y) y₀ d ≤ -c * μ₁ * ‖x₁_next - y₁‖ ^ 2`. -/
theorem rightDirectionalDeriv_mgproxCoarseDir_le_neg_mul_norm_sub_sq {c μ₁ : ℝ}
    {R : H₀ →L[ℝ] H₁} {f₀ g₀ : H₀ → ℝ} {grad_f₀ : H₀ → H₀} {F₁ : H₁ → ℝ} {y₀ : H₀}
    {y₁ τ x₁_next : H₁} (hc : 0 ≤ c) (hF₁ : StrongConvexOn univ μ₁ F₁)
    (hf₀_conv : ConvexOn ℝ univ f₀) (hf₀_deriv : HasFDerivAt f₀ (innerSL ℝ (grad_f₀ y₀)) y₀)
    (hg₀_conv : ConvexOn ℝ univ g₀) (hg₀_cont : ContinuousAt g₀ y₀)
    (hR : IsSubdiffSingletonUnder R
      (TauCeti.erealCompositeObj f₀ (fun y ↦ (g₀ y : EReal))) y₀)
    (hτ : τ ∈ mgproxTauSet R (TauCeti.erealCompositeObj f₀ (fun y ↦ (g₀ y : EReal)))
      (fun ξ ↦ (F₁ ξ : EReal)) y₀ y₁)
    (hx₁ : IsMinOn (mgproxTiltedCoarseObj F₁ τ) univ x₁_next) :
    PaperLib.Optimization.rightDirectionalDeriv (fun y ↦ f₀ y + g₀ y) y₀
        (mgproxCoarseDir (mgproxProlongation c R) y₁ x₁_next) ≤
      -c * μ₁ * ‖x₁_next - y₁‖ ^ 2 := by
  obtain ⟨⟨sMax, hsMax, hsMax_eq⟩, -⟩ :=
    isGreatest_inner_subdifferential_composite_rightDirectionalDeriv hf₀_conv hf₀_deriv
      hg₀_conv hg₀_cont (mgproxCoarseDir (mgproxProlongation c R) y₁ x₁_next)
  dsimp only at hsMax_eq
  exact hsMax_eq ▸ inner_mgproxCoarseDir_le_neg_mul_norm_sub_sq hc hF₁ hR hτ hx₁ hsMax

/-- Strict directional-derivative negativity along the prolonged coarse search direction when
`0 < c`, `0 < μ₁`, and `x₁_next ≠ y₁`. -/
theorem rightDirectionalDeriv_mgproxCoarseDir_lt_zero_of_ne {c μ₁ : ℝ} {R : H₀ →L[ℝ] H₁}
    {f₀ g₀ : H₀ → ℝ} {grad_f₀ : H₀ → H₀} {F₁ : H₁ → ℝ} {y₀ : H₀} {y₁ τ x₁_next : H₁}
    (hc : 0 < c) (hμ₁ : 0 < μ₁) (hF₁ : StrongConvexOn univ μ₁ F₁)
    (hf₀_conv : ConvexOn ℝ univ f₀) (hf₀_deriv : HasFDerivAt f₀ (innerSL ℝ (grad_f₀ y₀)) y₀)
    (hg₀_conv : ConvexOn ℝ univ g₀) (hg₀_cont : ContinuousAt g₀ y₀)
    (hR : IsSubdiffSingletonUnder R
      (TauCeti.erealCompositeObj f₀ (fun y ↦ (g₀ y : EReal))) y₀)
    (hτ : τ ∈ mgproxTauSet R (TauCeti.erealCompositeObj f₀ (fun y ↦ (g₀ y : EReal)))
      (fun ξ ↦ (F₁ ξ : EReal)) y₀ y₁)
    (hx₁ : IsMinOn (mgproxTiltedCoarseObj F₁ τ) univ x₁_next) (hne : x₁_next ≠ y₁) :
    PaperLib.Optimization.rightDirectionalDeriv (fun y ↦ f₀ y + g₀ y) y₀
        (mgproxCoarseDir (mgproxProlongation c R) y₁ x₁_next) ≤
        -c * μ₁ * ‖x₁_next - y₁‖ ^ 2 ∧
      -c * μ₁ * ‖x₁_next - y₁‖ ^ 2 < 0 := by
  refine ⟨rightDirectionalDeriv_mgproxCoarseDir_le_neg_mul_norm_sub_sq hc.le hF₁ hf₀_conv
    hf₀_deriv hg₀_conv hg₀_cont hR hτ hx₁, ?_⟩
  have hpos : 0 < c * μ₁ * ‖x₁_next - y₁‖ ^ 2 :=
    mul_pos (mul_pos hc hμ₁) (sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)))
  linarith

/-- $\tau$-choice invariance of the coarse descent-angle guarantee across any two elements
`τ, τ' ∈ mgproxTauSet R F₀_ext F₁_ext y₀ y₁` (`0 < c`, `0 < μ₁`, `F₁` `μ₁`-strongly convex). -/
theorem mgprox_coarseDescent_invariance_of_mem_mgproxTauSet {c μ₁ : ℝ} {R : H₀ →L[ℝ] H₁}
    {F₀_ext : H₀ → EReal} {F₁ : H₁ → ℝ} {y₀ : H₀} {y₁ τ τ' x₁ x₁' : H₁}
    (hc : 0 < c) (hμ₁ : 0 < μ₁) (hF₁ : StrongConvexOn univ μ₁ F₁)
    (hR : IsSubdiffSingletonUnder R F₀_ext y₀)
    (hτ : τ ∈ mgproxTauSet R F₀_ext (fun ξ ↦ (F₁ ξ : EReal)) y₀ y₁)
    (hτ' : τ' ∈ mgproxTauSet R F₀_ext (fun ξ ↦ (F₁ ξ : EReal)) y₀ y₁)
    (hx₁ : IsMinOn (mgproxTiltedCoarseObj F₁ τ) univ x₁)
    (hx₁' : IsMinOn (mgproxTiltedCoarseObj F₁ τ') univ x₁') :
    (∀ s₀ ∈ TauCeti.subdifferential (innerₗ H₀) F₀_ext y₀,
      ⟪s₀, mgproxCoarseDir (mgproxProlongation c R) y₁ x₁⟫_ℝ ≤ -c * μ₁ * ‖x₁ - y₁‖ ^ 2 ∧
        (x₁ ≠ y₁ → ⟪s₀, mgproxCoarseDir (mgproxProlongation c R) y₁ x₁⟫_ℝ < 0)) ∧
    (∀ s₀ ∈ TauCeti.subdifferential (innerₗ H₀) F₀_ext y₀,
      ⟪s₀, mgproxCoarseDir (mgproxProlongation c R) y₁ x₁'⟫_ℝ ≤ -c * μ₁ * ‖x₁' - y₁‖ ^ 2 ∧
        (x₁' ≠ y₁ → ⟪s₀, mgproxCoarseDir (mgproxProlongation c R) y₁ x₁'⟫_ℝ < 0)) :=
  ⟨fun _ hs₀ ↦ ⟨inner_mgproxCoarseDir_le_neg_mul_norm_sub_sq hc.le hF₁ hR hτ hx₁ hs₀,
    fun hne ↦ (inner_mgproxCoarseDir_lt_zero_of_ne hc hμ₁ hF₁ hR hτ hx₁ hne hs₀).1.trans_lt
      (inner_mgproxCoarseDir_lt_zero_of_ne hc hμ₁ hF₁ hR hτ hx₁ hne hs₀).2⟩,
    fun _ hs₀ ↦ ⟨inner_mgproxCoarseDir_le_neg_mul_norm_sub_sq hc.le hF₁ hR hτ' hx₁' hs₀,
      fun hne' ↦ (inner_mgproxCoarseDir_lt_zero_of_ne hc hμ₁ hF₁ hR hτ' hx₁' hne' hs₀).1.trans_lt
        (inner_mgproxCoarseDir_lt_zero_of_ne hc hμ₁ hF₁ hR hτ' hx₁' hne' hs₀).2⟩⟩

/-- Nonemptiness of `mgproxTauSet` for composite fine `f₀ + g₀` and convex continuous `F₁`. -/
theorem nonempty_mgproxTauSet_composite (R : H₀ →L[ℝ] H₁) {f₀ g₀ : H₀ → ℝ}
    {grad_f₀ : H₀ → H₀} {F₁ : H₁ → ℝ} {y₀ : H₀} {y₁ : H₁}
    (hf₀_conv : ConvexOn ℝ univ f₀) (hf₀_deriv : HasFDerivAt f₀ (innerSL ℝ (grad_f₀ y₀)) y₀)
    (hg₀_conv : ConvexOn ℝ univ g₀) (hg₀_cont : ContinuousAt g₀ y₀)
    (hF₁_conv : ConvexOn ℝ univ F₁) (hF₁_cont : ContinuousAt F₁ y₁) :
    (mgproxTauSet R (TauCeti.erealCompositeObj f₀ (fun y ↦ (g₀ y : EReal)))
      (fun ξ ↦ (F₁ ξ : EReal)) y₀ y₁).Nonempty := by
  obtain ⟨s₀, hs₀⟩ := nonempty_subdifferential_composite_coe hf₀_conv hf₀_deriv hg₀_conv hg₀_cont
  obtain ⟨s₁, hs₁⟩ :=
    PaperLib.Optimization.nonempty_subdifferential_innerₗ_coe hF₁_conv hF₁_cont
  exact ⟨s₁ - R s₀, s₁, hs₁, s₀, hs₀, rfl⟩

end CoarseDescentAngle

section SmoothTauSingleton

variable {H₀ H₁ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]

/-- Singleton collapse of `mgproxTauSet` when `F₁` is convex and Fréchet differentiable at `y₁`. -/
theorem mgproxTauSet_eq_singleton_of_hasFDerivAt {R : H₀ →L[ℝ] H₁} {F₀_ext : H₀ → EReal}
    {F₁ : H₁ → ℝ} {grad_F₁ : H₁ → H₁} {y₀ s₀ : H₀} {y₁ : H₁}
    (hF₁_conv : ConvexOn ℝ univ F₁) (hF₁_deriv : HasFDerivAt F₁ (innerSL ℝ (grad_F₁ y₁)) y₁)
    (hR : IsSubdiffSingletonUnder R F₀_ext y₀)
    (hs₀ : s₀ ∈ TauCeti.subdifferential (innerₗ H₀) F₀_ext y₀) :
    mgproxTauSet R F₀_ext (fun ξ ↦ (F₁ ξ : EReal)) y₀ y₁ = {grad_F₁ y₁ - R s₀} := by
  rw [mgproxTauSet_eq_image_of_isSubdiffSingletonUnder y₁ hR hs₀,
    PaperLib.Optimization.subdifferential_innerₗ_coe_eq_singleton_of_hasFDerivAt
      hF₁_conv hF₁_deriv,
    image_singleton]

end SmoothTauSingleton

/-! ### 5. Positive coarse-correction stepsize existence -/

section PositiveStepsize

section NormedLimitHelper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Negative right-hand difference-quotient limit implies positive-interval strict descent. -/
theorem exists_pos_forall_Ioo_mgproxTrialPt_lt_of_tendsto_neg {F₀ : E → ℝ} {y₀ d : E} {L : ℝ}
    (htend : Tendsto (fun α : ℝ ↦ (F₀ (y₀ + α • d) - F₀ y₀) / α) (𝓝[>] 0) (𝓝 L)) (hL : L < 0) :
    ∃ αBar : ℝ, 0 < αBar ∧ ∀ α ∈ Ioo (0 : ℝ) αBar, F₀ (mgproxTrialPt y₀ d α) < F₀ y₀ := by
  obtain ⟨αBar, hαBar_pos, hsub⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.1 (htend.eventually (gt_mem_nhds hL))
  refine ⟨αBar, hαBar_pos, fun α hα ↦ ?_⟩
  have hmul := mul_neg_of_neg_of_pos (hsub hα) hα.1
  rw [div_mul_cancel₀ _ hα.1.ne'] at hmul; rw [mgproxTrialPt_apply]; linarith

end NormedLimitHelper

section SingleSpaceStepsize

variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]

/-- Uniform bound `∀ s₀ ∈ ∂(f₀ + g₀)(y₀), ⟪s₀, d⟫_ℝ ≤ -δ` implies
`rightDirectionalDeriv (fun y ↦ f₀ y + g₀ y) y₀ d ≤ -δ`. -/
theorem rightDirectionalDeriv_composite_le_of_forall_inner_le {f₀ g₀ : H₀ → ℝ} {grad_f₀ : H₀ → H₀}
    {y₀ d : H₀} {δ : ℝ} (hf₀_conv : ConvexOn ℝ univ f₀)
    (hf₀_deriv : HasFDerivAt f₀ (innerSL ℝ (grad_f₀ y₀)) y₀)
    (hg₀_conv : ConvexOn ℝ univ g₀) (hg₀_cont : ContinuousAt g₀ y₀)
    (hbound : ∀ s₀ ∈ TauCeti.subdifferential (innerₗ H₀)
      (TauCeti.erealCompositeObj f₀ (fun y ↦ (g₀ y : EReal))) y₀, ⟪s₀, d⟫_ℝ ≤ -δ) :
    PaperLib.Optimization.rightDirectionalDeriv (fun y ↦ f₀ y + g₀ y) y₀ d ≤ -δ := by
  obtain ⟨⟨sMax, hsMax, hsMax_eq⟩, -⟩ :=
    isGreatest_inner_subdifferential_composite_rightDirectionalDeriv
      hf₀_conv hf₀_deriv hg₀_conv hg₀_cont d
  dsimp only at hsMax_eq; exact hsMax_eq ▸ hbound sMax hsMax

/-- Positive stepsize existence under a uniform negative upper bound `-δ` (`0 < δ`) on
`⟪s₀, d⟫_ℝ` across `∂(f₀ + g₀)(y₀)` on any complete real Hilbert space `H₀`. -/
theorem exists_pos_forall_Ioo_mgproxTrialPt_lt_of_forall_inner_le {f₀ g₀ : H₀ → ℝ}
    {grad_f₀ : H₀ → H₀} {y₀ d : H₀} {δ : ℝ} (hf₀_conv : ConvexOn ℝ univ f₀)
    (hf₀_deriv : HasFDerivAt f₀ (innerSL ℝ (grad_f₀ y₀)) y₀)
    (hg₀_conv : ConvexOn ℝ univ g₀) (hg₀_cont : ContinuousAt g₀ y₀) (hδ : 0 < δ)
    (hbound : ∀ s₀ ∈ TauCeti.subdifferential (innerₗ H₀)
      (TauCeti.erealCompositeObj f₀ (fun y ↦ (g₀ y : EReal))) y₀, ⟪s₀, d⟫_ℝ ≤ -δ) :
    ∃ αBar : ℝ, 0 < αBar ∧ ∀ α ∈ Ioo (0 : ℝ) αBar,
      f₀ (y₀ + α • d) + g₀ (y₀ + α • d) < f₀ y₀ + g₀ y₀ := by
  have hdir_le := rightDirectionalDeriv_composite_le_of_forall_inner_le
    hf₀_conv hf₀_deriv hg₀_conv hg₀_cont hbound
  have hconv_sum : ConvexOn ℝ univ (fun y ↦ f₀ y + g₀ y) := hf₀_conv.add hg₀_conv
  have htend := PaperLib.Optimization.tendsto_rightDirectionalDeriv_of_convexOn hconv_sum y₀ d
  rw [← PaperLib.Optimization.rightDirectionalDeriv_of_convexOn hconv_sum y₀ d] at htend
  exact exists_pos_forall_Ioo_mgproxTrialPt_lt_of_tendsto_neg
    (F₀ := fun y ↦ f₀ y + g₀ y) htend (by linarith)

/-- Qualitative positive stepsize existence on any complete real Hilbert space `H₀` from pointwise
negativity `∀ s₀ ∈ ∂(f₀ + g₀)(y₀), ⟪s₀, d⟫_ℝ < 0`. -/
theorem exists_pos_forall_Ioo_mgproxTrialPt_lt_of_forall_inner_neg {f₀ g₀ : H₀ → ℝ}
    {grad_f₀ : H₀ → H₀} {y₀ d : H₀} (hf₀_conv : ConvexOn ℝ univ f₀)
    (hf₀_deriv : HasFDerivAt f₀ (innerSL ℝ (grad_f₀ y₀)) y₀)
    (hg₀_conv : ConvexOn ℝ univ g₀) (hg₀_cont : ContinuousAt g₀ y₀)
    (hneg : ∀ s₀ ∈ TauCeti.subdifferential (innerₗ H₀)
      (TauCeti.erealCompositeObj f₀ (fun y ↦ (g₀ y : EReal))) y₀, ⟪s₀, d⟫_ℝ < 0) :
    ∃ αBar : ℝ, 0 < αBar ∧ ∀ α ∈ Ioo (0 : ℝ) αBar,
      f₀ (y₀ + α • d) + g₀ (y₀ + α • d) < f₀ y₀ + g₀ y₀ := by
  obtain ⟨⟨sMax, hsMax, hsMax_eq⟩, hmax⟩ :=
    isGreatest_inner_subdifferential_composite_rightDirectionalDeriv
      hf₀_conv hf₀_deriv hg₀_conv hg₀_cont d
  dsimp only at hsMax_eq
  refine exists_pos_forall_Ioo_mgproxTrialPt_lt_of_forall_inner_le hf₀_conv hf₀_deriv
    hg₀_conv hg₀_cont (δ := -⟪sMax, d⟫_ℝ) (neg_pos.2 (hneg sMax hsMax)) fun s₀ hs₀ ↦ ?_
  rw [neg_neg, hsMax_eq]; exact hmax ⟨s₀, hs₀, rfl⟩

end SingleSpaceStepsize

section TwoSpaceCoarseStepsize

variable {H₀ H₁ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]

/-- End-to-end coarse-correction strict descent for exact strongly convex coarse solves
(`x₁_next ≠ y₁`, `0 < c`, `0 < μ₁`). -/
theorem exists_pos_forall_Ioo_coarse_descent {c μ₁ : ℝ} {R : H₀ →L[ℝ] H₁}
    {f₀ g₀ : H₀ → ℝ} {grad_f₀ : H₀ → H₀} {F₁ : H₁ → ℝ} {y₀ : H₀} {y₁ τ x₁_next : H₁}
    (hc : 0 < c) (hμ₁ : 0 < μ₁) (hF₁ : StrongConvexOn univ μ₁ F₁)
    (hf₀_conv : ConvexOn ℝ univ f₀) (hf₀_deriv : HasFDerivAt f₀ (innerSL ℝ (grad_f₀ y₀)) y₀)
    (hg₀_conv : ConvexOn ℝ univ g₀) (hg₀_cont : ContinuousAt g₀ y₀)
    (hR : IsSubdiffSingletonUnder R
      (TauCeti.erealCompositeObj f₀ (fun y ↦ (g₀ y : EReal))) y₀)
    (hτ : τ ∈ mgproxTauSet R (TauCeti.erealCompositeObj f₀ (fun y ↦ (g₀ y : EReal)))
      (fun ξ ↦ (F₁ ξ : EReal)) y₀ y₁)
    (hx₁ : IsMinOn (mgproxTiltedCoarseObj F₁ τ) univ x₁_next) (hne : x₁_next ≠ y₁) :
    ∃ αBar : ℝ, 0 < αBar ∧ ∀ α ∈ Ioo (0 : ℝ) αBar,
      let z₀ := mgproxTrialPt y₀ (mgproxCoarseDir (mgproxProlongation c R) y₁ x₁_next) α
      f₀ z₀ + g₀ z₀ < f₀ y₀ + g₀ y₀ :=
  exists_pos_forall_Ioo_mgproxTrialPt_lt_of_forall_inner_neg hf₀_conv hf₀_deriv hg₀_conv hg₀_cont
    fun _ hs₀ ↦ (inner_mgproxCoarseDir_lt_zero_of_ne hc hμ₁ hF₁ hR hτ hx₁ hne hs₀).1.trans_lt
      (inner_mgproxCoarseDir_lt_zero_of_ne hc hμ₁ hF₁ hR hτ hx₁ hne hs₀).2

/-- End-to-end coarse-correction strict descent for inexact improving coarse updates (`0 < c`). -/
theorem exists_pos_forall_Ioo_inexact_coarse_descent {c : ℝ} {R : H₀ →L[ℝ] H₁}
    {f₀ g₀ : H₀ → ℝ} {grad_f₀ : H₀ → H₀} {F₁ : H₁ → ℝ} {y₀ : H₀} {y₁ τ x₁_next : H₁}
    (hc : 0 < c) (hf₀_conv : ConvexOn ℝ univ f₀)
    (hf₀_deriv : HasFDerivAt f₀ (innerSL ℝ (grad_f₀ y₀)) y₀)
    (hg₀_conv : ConvexOn ℝ univ g₀) (hg₀_cont : ContinuousAt g₀ y₀)
    (hR : IsSubdiffSingletonUnder R
      (TauCeti.erealCompositeObj f₀ (fun y ↦ (g₀ y : EReal))) y₀)
    (hτ : τ ∈ mgproxTauSet R (TauCeti.erealCompositeObj f₀ (fun y ↦ (g₀ y : EReal)))
      (fun ξ ↦ (F₁ ξ : EReal)) y₀ y₁)
    (himp : mgproxTiltedCoarseObj F₁ τ x₁_next < mgproxTiltedCoarseObj F₁ τ y₁) :
    ∃ αBar : ℝ, 0 < αBar ∧ ∀ α ∈ Ioo (0 : ℝ) αBar,
      let z₀ := mgproxTrialPt y₀ (mgproxCoarseDir (mgproxProlongation c R) y₁ x₁_next) α
      f₀ z₀ + g₀ z₀ < f₀ y₀ + g₀ y₀ :=
  exists_pos_forall_Ioo_mgproxTrialPt_lt_of_forall_inner_neg hf₀_conv hf₀_deriv hg₀_conv hg₀_cont
    fun _ hs₀ ↦ (inner_mgproxCoarseDir_lt_zero_of_tiltedCoarseObj_lt hc hR hτ himp hs₀).1.trans_lt
      (inner_mgproxCoarseDir_lt_zero_of_tiltedCoarseObj_lt hc hR hτ himp hs₀).2

end TwoSpaceCoarseStepsize

end PositiveStepsize

/-! ### 6. Smoother descent, safeguarded backtracking, and `Fin 2 → Fin 1` witness -/

section SufficientDescentAndBacktracking

section GradMappingDisplacement

variable {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]

/-- At constant proximal-gradient stepsize `(γ₀ : ℝ) = 1 / L₀` (`0 < L₀`),
`1 / (2 * L₀) * ‖gradMapping y‖ ^ 2 = L₀ / 2 * ‖proxGradStep y - y‖ ^ 2`. -/
theorem one_div_two_mul_norm_gradMapping_sq_eq (grad_f₀ : H₀ → H₀) (ψ₀ : H₀ → EReal)
    {L₀ : ℝ} {γ₀ : ℝ≥0} (hL₀ : 0 < L₀) (hγ₀ : (γ₀ : ℝ) = 1 / L₀) (y : H₀) :
    1 / (2 * L₀) * ‖TauCeti.gradMapping grad_f₀ ψ₀ γ₀ y‖ ^ 2 =
      L₀ / 2 * ‖TauCeti.proxGradStep grad_f₀ ψ₀ γ₀ y - y‖ ^ 2 := by
  have hγ₀_pos : 0 < γ₀ := NNReal.coe_pos.1 (hγ₀ ▸ one_div_pos.2 hL₀)
  rw [TauCeti.norm_proxGradStep_sub_eq grad_f₀ ψ₀ hγ₀_pos y, hγ₀]
  have : L₀ ≠ 0 := hL₀.ne'; field_simp

end GradMappingDisplacement

section ProxGradSufficientDescent

variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]

/-- Smoother sufficient descent in terms of `TauCeti.gradMapping` for `L₀`-smooth `f₀` (`0 < L₀`)
with `(γ₀ : ℝ) = 1 / L₀`. -/
theorem compositeObj_proxGradStep_le_sub_gradMapping_sq {f₀ : H₀ → ℝ} {grad_f₀ : H₀ → H₀}
    {ψ₀ : H₀ → EReal} {L₀ : ℝ} {γ₀ : ℝ≥0} (hψ₀ : TauCeti.IsProper ψ₀)
    (hlsc : LowerSemicontinuous ψ₀) (hconv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2})
    (hf₀ : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀) (hL₀ : 0 < L₀) (hγ₀ : (γ₀ : ℝ) = 1 / L₀)
    {y : H₀} (hy : ψ₀ y ≠ ⊤) :
    TauCeti.compositeObj f₀ ψ₀ (TauCeti.proxGradStep grad_f₀ ψ₀ γ₀ y) ≤
      TauCeti.compositeObj f₀ ψ₀ y -
        1 / (2 * L₀) * ‖TauCeti.gradMapping grad_f₀ ψ₀ γ₀ y‖ ^ 2 := by
  have hγ₀_pos : 0 < γ₀ := NNReal.coe_pos.1 (hγ₀ ▸ one_div_pos.2 hL₀)
  have hsmooth := TauCeti.apply_le_add_inner_add_div_norm_sq hf₀.hasFDerivAt hf₀.lipschitz
  have hdesc := TauCeti.compositeObj_proxGradStep_le hψ₀ hlsc hconv hγ₀_pos hsmooth hy
  have hcoeff : (γ₀ : ℝ) * (1 - (γ₀ : ℝ) * L₀ / 2) = 1 / (2 * L₀) := by
    rw [hγ₀]; have : L₀ ≠ 0 := hL₀.ne'; field_simp; ring
  rwa [hcoeff] at hdesc

/-- Smoother sufficient descent in terms of `‖proxGradStep y - y‖ ^ 2` for `L₀`-smooth `f₀`
(`0 < L₀`) with `(γ₀ : ℝ) = 1 / L₀`. -/
theorem compositeObj_proxGradStep_le_sub_norm_sub_sq {f₀ : H₀ → ℝ} {grad_f₀ : H₀ → H₀}
    {ψ₀ : H₀ → EReal} {L₀ : ℝ} {γ₀ : ℝ≥0} (hψ₀ : TauCeti.IsProper ψ₀)
    (hlsc : LowerSemicontinuous ψ₀) (hconv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2})
    (hf₀ : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀) (hL₀ : 0 < L₀) (hγ₀ : (γ₀ : ℝ) = 1 / L₀)
    {y : H₀} (hy : ψ₀ y ≠ ⊤) :
    TauCeti.compositeObj f₀ ψ₀ (TauCeti.proxGradStep grad_f₀ ψ₀ γ₀ y) ≤
      TauCeti.compositeObj f₀ ψ₀ y -
        L₀ / 2 * ‖TauCeti.proxGradStep grad_f₀ ψ₀ γ₀ y - y‖ ^ 2 := by
  rw [← one_div_two_mul_norm_gradMapping_sq_eq grad_f₀ ψ₀ hL₀ hγ₀ y]
  exact compositeObj_proxGradStep_le_sub_gradMapping_sq hψ₀ hlsc hconv hf₀ hL₀ hγ₀ hy

/-- Strict proximal-gradient descent whenever `proxGradStep grad_f₀ ψ₀ γ₀ y ≠ y`. -/
theorem compositeObj_proxGradStep_lt_of_ne {f₀ : H₀ → ℝ} {grad_f₀ : H₀ → H₀}
    {ψ₀ : H₀ → EReal} {L₀ : ℝ} {γ₀ : ℝ≥0} (hψ₀ : TauCeti.IsProper ψ₀)
    (hlsc : LowerSemicontinuous ψ₀) (hconv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2})
    (hf₀ : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀) (hL₀ : 0 < L₀) (hγ₀ : (γ₀ : ℝ) = 1 / L₀)
    {y : H₀} (hy : ψ₀ y ≠ ⊤) (hne : TauCeti.proxGradStep grad_f₀ ψ₀ γ₀ y ≠ y) :
    TauCeti.compositeObj f₀ ψ₀ (TauCeti.proxGradStep grad_f₀ ψ₀ γ₀ y) <
      TauCeti.compositeObj f₀ ψ₀ y := by
  have hle := compositeObj_proxGradStep_le_sub_norm_sub_sq hψ₀ hlsc hconv hf₀ hL₀ hγ₀ hy
  have hterm : 0 < L₀ / 2 * ‖TauCeti.proxGradStep grad_f₀ ψ₀ γ₀ y - y‖ ^ 2 :=
    mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)))
  linarith

/-- One-step coarse `proxGradStep` on `mgproxTiltedCoarseObj (f₁ + g₁) τ` with stepsize `1 / L₁`
strictly improves `mgproxTiltedCoarseObj` whenever `x₁_next ≠ y₁`. -/
theorem mgproxTiltedCoarseObj_proxGradStep_lt_of_ne {f₁ g₁ : H₀ → ℝ} {grad_f₁ : H₀ → H₀}
    {L₁ : ℝ} {γ₁ : ℝ≥0} (τ : H₀) (hf₁ : TauCeti.HasLipschitzGrad L₁ f₁ grad_f₁)
    (hg₁_conv : ConvexOn ℝ univ g₁) (hg₁_lsc : LowerSemicontinuous g₁)
    (hL₁ : 0 < L₁) (hγ₁ : (γ₁ : ℝ) = 1 / L₁) {y₁ : H₀}
    (hne : TauCeti.proxGradStep (fun ξ ↦ grad_f₁ ξ - τ) (fun ξ ↦ (g₁ ξ : EReal)) γ₁ y₁ ≠ y₁) :
    mgproxTiltedCoarseObj (fun ξ ↦ f₁ ξ + g₁ ξ) τ
        (TauCeti.proxGradStep (fun ξ ↦ grad_f₁ ξ - τ) (fun ξ ↦ (g₁ ξ : EReal)) γ₁ y₁) <
      mgproxTiltedCoarseObj (fun ξ ↦ f₁ ξ + g₁ ξ) τ y₁ := by
  let ψ₁ : H₀ → EReal := fun ξ ↦ (g₁ ξ : EReal)
  have hψ₁_lsc : LowerSemicontinuous ψ₁ :=
    continuous_coe_real_ereal.comp_lowerSemicontinuous hg₁_lsc EReal.coe_strictMono.monotone
  have hψ₁_conv : Convex ℝ {p : H₀ × ℝ | ψ₁ p.1 ≤ p.2} := by
    simpa only [ψ₁, mem_univ, ↓reduceIte] using TauCeti.convexOn_iff_convex_epigraph_ite.1 hg₁_conv
  have hlt := compositeObj_proxGradStep_lt_of_ne (TauCeti.isProper_coe g₁) hψ₁_lsc hψ₁_conv
    (hasLipschitzGrad_mgproxTiltedCoarseObj τ hf₁) hL₁ hγ₁ (EReal.coe_ne_top (g₁ y₁)) hne
  have heq : ∀ ξ : H₀, TauCeti.compositeObj (mgproxTiltedCoarseObj f₁ τ) ψ₁ ξ =
      mgproxTiltedCoarseObj (fun u ↦ f₁ u + g₁ u) τ ξ := fun ξ ↦ by
    simp only [ψ₁, TauCeti.compositeObj_coe, mgproxTiltedCoarseObj_apply]; ring
  rwa [heq, heq] at hlt

/-- Full per-iteration `MGProx` monotone chain and combined pre- and post-smoothing sufficient
descent for any `IsMGProxIterSeq` trajectory at iteration `k` with `ψ₀ (x₀ k) ≠ ⊤`. -/
theorem IsMGProxIterSeq.compositeObj_chain_and_descent {f₀ : H₀ → ℝ} {grad_f₀ : H₀ → H₀}
    {ψ₀ : H₀ → EReal} {L₀ : ℝ} {γ₀ : ℝ≥0} {x₀ y₀ z₀ : ℕ → H₀}
    (hseq : IsMGProxIterSeq f₀ grad_f₀ ψ₀ γ₀ x₀ y₀ z₀)
    (hψ₀ : TauCeti.IsProper ψ₀) (hlsc : LowerSemicontinuous ψ₀)
    (hconv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2})
    (hf₀ : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀) (hL₀ : 0 < L₀) (hγ₀ : (γ₀ : ℝ) = 1 / L₀)
    {k : ℕ} (hxk : ψ₀ (x₀ k) ≠ ⊤) :
    TauCeti.compositeObj f₀ ψ₀ (x₀ (k + 1)) ≤
        TauCeti.compositeObj f₀ ψ₀ (z₀ k) - L₀ / 2 * ‖x₀ (k + 1) - z₀ k‖ ^ 2 ∧
      TauCeti.compositeObj f₀ ψ₀ (x₀ (k + 1)) ≤ TauCeti.compositeObj f₀ ψ₀ (z₀ k) ∧
      TauCeti.compositeObj f₀ ψ₀ (z₀ k) ≤ TauCeti.compositeObj f₀ ψ₀ (y₀ k) ∧
      TauCeti.compositeObj f₀ ψ₀ (y₀ k) ≤
        TauCeti.compositeObj f₀ ψ₀ (x₀ k) - L₀ / 2 * ‖y₀ k - x₀ k‖ ^ 2 ∧
      TauCeti.compositeObj f₀ ψ₀ (x₀ (k + 1)) ≤
        TauCeti.compositeObj f₀ ψ₀ (x₀ k) -
          L₀ / 2 * (‖y₀ k - x₀ k‖ ^ 2 + ‖x₀ (k + 1) - z₀ k‖ ^ 2) := by
  have hpre : TauCeti.compositeObj f₀ ψ₀ (y₀ k) ≤
      TauCeti.compositeObj f₀ ψ₀ (x₀ k) - L₀ / 2 * ‖y₀ k - x₀ k‖ ^ 2 := by
    rw [hseq.y_eq_proxGradStep k]
    exact compositeObj_proxGradStep_le_sub_norm_sub_sq hψ₀ hlsc hconv hf₀ hL₀ hγ₀ hxk
  have hpost : TauCeti.compositeObj f₀ ψ₀ (x₀ (k + 1)) ≤
      TauCeti.compositeObj f₀ ψ₀ (z₀ k) - L₀ / 2 * ‖x₀ (k + 1) - z₀ k‖ ^ 2 := by
    rw [hseq.x_succ_eq_proxGradStep k]
    exact compositeObj_proxGradStep_le_sub_norm_sub_sq hψ₀ hlsc hconv hf₀ hL₀ hγ₀
      (hseq.psi_z_ne_top k)
  have hcoarse := hseq.compositeObj_z_le_y k
  have hnonneg_post : 0 ≤ L₀ / 2 * ‖x₀ (k + 1) - z₀ k‖ ^ 2 := by positivity
  exact ⟨hpost, by linarith, hcoarse, hpre, by linarith⟩

end ProxGradSufficientDescent

section BacktrackingLineSearch

variable {H₀ : Type*} [AddCommMonoid H₀] [Module ℝ H₀]

/-- Safeguarded halving backtracking line search with budget `N`: tests `(2⁻¹ : ℝ) ^ j` for
`j = 0, …, N - 1`, returning the first strictly improving trial point or falling back to `y₀`. -/
def mgproxBacktrackStep (F₀ : H₀ → ℝ) (y₀ d : H₀) : ℕ → H₀
  | 0 => y₀
  | n + 1 =>
    let prev := mgproxBacktrackStep F₀ y₀ d n
    @ite H₀ (F₀ prev < F₀ y₀) (Classical.propDecidable _) prev
      (@ite H₀ (F₀ (mgproxTrialPt y₀ d ((2⁻¹ : ℝ) ^ n)) < F₀ y₀) (Classical.propDecidable _)
        (mgproxTrialPt y₀ d ((2⁻¹ : ℝ) ^ n)) y₀)

/-- With budget `N = 0`, `mgproxBacktrackStep` immediately falls back to `y₀`. -/
@[simp, grind =]
theorem mgproxBacktrackStep_zero (F₀ : H₀ → ℝ) (y₀ d : H₀) :
    mgproxBacktrackStep F₀ y₀ d 0 = y₀ := rfl

/-- Successor recursion equation for `mgproxBacktrackStep`. -/
theorem mgproxBacktrackStep_succ (F₀ : H₀ → ℝ) (y₀ d : H₀) (n : ℕ) :
    mgproxBacktrackStep F₀ y₀ d (n + 1) =
      let prev := mgproxBacktrackStep F₀ y₀ d n
      @ite H₀ (F₀ prev < F₀ y₀) (Classical.propDecidable _) prev
        (@ite H₀ (F₀ (mgproxTrialPt y₀ d ((2⁻¹ : ℝ) ^ n)) < F₀ y₀) (Classical.propDecidable _)
          (mgproxTrialPt y₀ d ((2⁻¹ : ℝ) ^ n)) y₀) := rfl

/-- Defining characterization of `mgproxBacktrackStep`. -/
theorem mgproxBacktrackStep_def (F₀ : H₀ → ℝ) (y₀ d : H₀) (N : ℕ) :
    mgproxBacktrackStep F₀ y₀ d N =
      Nat.casesOn N y₀ (fun n ↦
        let prev := mgproxBacktrackStep F₀ y₀ d n
        @ite H₀ (F₀ prev < F₀ y₀) (Classical.propDecidable _) prev
          (@ite H₀ (F₀ (mgproxTrialPt y₀ d ((2⁻¹ : ℝ) ^ n)) < F₀ y₀) (Classical.propDecidable _)
            (mgproxTrialPt y₀ d ((2⁻¹ : ℝ) ^ n)) y₀)) := by cases N <;> rfl

/-- Along the zero search direction, `mgproxBacktrackStep F₀ y₀ 0 N` returns `y₀` for all `N`. -/
@[simp, grind =]
theorem mgproxBacktrackStep_zero_dir (F₀ : H₀ → ℝ) (y₀ : H₀) (N : ℕ) :
    mgproxBacktrackStep F₀ y₀ 0 N = y₀ := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [mgproxBacktrackStep_succ]; dsimp only
    rw [ih, mgproxTrialPt_zero_dir, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]

/-- Every output of `mgproxBacktrackStep F₀ y₀ d N` equals `mgproxTrialPt y₀ d α` for some
`α ∈ Icc 0 1`. -/
theorem exists_Icc_mgproxBacktrackStep_eq_mgproxTrialPt (F₀ : H₀ → ℝ) (y₀ d : H₀) (N : ℕ) :
    ∃ α ∈ Icc (0 : ℝ) 1, mgproxBacktrackStep F₀ y₀ d N = mgproxTrialPt y₀ d α := by
  induction N with
  | zero => exact ⟨0, ⟨le_rfl, zero_le_one⟩, (mgproxTrialPt_zero y₀ d).symm⟩
  | succ n ih =>
    rw [mgproxBacktrackStep_succ]; dsimp only
    by_cases h₁ : F₀ (mgproxBacktrackStep F₀ y₀ d n) < F₀ y₀
    · rwa [ite_eq_left h₁]
    · rw [ite_eq_right h₁]
      by_cases h₂ : F₀ (mgproxTrialPt y₀ d ((2⁻¹ : ℝ) ^ n)) < F₀ y₀
      · rw [ite_eq_left h₂]
        exact ⟨(2⁻¹ : ℝ) ^ n, ⟨by positivity, pow_le_one₀ (by positivity) (by norm_num)⟩, rfl⟩
      · rw [ite_eq_right h₂]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, (mgproxTrialPt_zero y₀ d).symm⟩

/-- Unconditional safeguard: `F₀ (mgproxBacktrackStep F₀ y₀ d N) ≤ F₀ y₀` for every `N : ℕ`. -/
theorem apply_mgproxBacktrackStep_le (F₀ : H₀ → ℝ) (y₀ d : H₀) (N : ℕ) :
    F₀ (mgproxBacktrackStep F₀ y₀ d N) ≤ F₀ y₀ := by
  induction N with
  | zero => exact le_rfl
  | succ n _ =>
    rw [mgproxBacktrackStep_succ]; dsimp only
    by_cases h₁ : F₀ (mgproxBacktrackStep F₀ y₀ d n) < F₀ y₀
    · rw [ite_eq_left h₁]; exact h₁.le
    · rw [ite_eq_right h₁]
      by_cases h₂ : F₀ (mgproxTrialPt y₀ d ((2⁻¹ : ℝ) ^ n)) < F₀ y₀
      · rw [ite_eq_left h₂]; exact h₂.le
      · rw [ite_eq_right h₂]

/-- Strict decrease occurs within `N` halvings iff some `j < N` satisfies
`F₀ (mgproxTrialPt y₀ d ((2⁻¹ : ℝ) ^ j)) < F₀ y₀`. -/
theorem apply_mgproxBacktrackStep_lt_iff (F₀ : H₀ → ℝ) (y₀ d : H₀) (N : ℕ) :
    F₀ (mgproxBacktrackStep F₀ y₀ d N) < F₀ y₀ ↔
      ∃ j < N, F₀ (mgproxTrialPt y₀ d ((2⁻¹ : ℝ) ^ j)) < F₀ y₀ := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [mgproxBacktrackStep_succ]; dsimp only
    by_cases h₁ : F₀ (mgproxBacktrackStep F₀ y₀ d n) < F₀ y₀
    · rw [ite_eq_left h₁]; obtain ⟨j, hj, hlt⟩ := ih.1 h₁
      exact ⟨fun _ ↦ ⟨j, Nat.lt_succ_of_lt hj, hlt⟩, fun _ ↦ h₁⟩
    · rw [ite_eq_right h₁]
      by_cases h₂ : F₀ (mgproxTrialPt y₀ d ((2⁻¹ : ℝ) ^ n)) < F₀ y₀
      · rw [ite_eq_left h₂]; exact ⟨fun _ ↦ ⟨n, Nat.lt_succ_self n, h₂⟩, fun _ ↦ h₂⟩
      · rw [ite_eq_right h₂]
        refine ⟨fun hlt ↦ absurd hlt (lt_irrefl _), fun ⟨j, hj, hlt⟩ ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hjn | rfl
        · exact absurd (ih.2 ⟨j, hjn, hlt⟩) h₁
        · exact absurd hlt h₂

/-- Finite-budget strict descent of `mgproxBacktrackStep` whenever `1 ≤ N`,
`∀ α ∈ Ioo 0 αBar, F₀ (y₀ + α • d) < F₀ y₀`, and `(2⁻¹ : ℝ) ^ (N - 1) < αBar`. -/
theorem apply_mgproxBacktrackStep_lt {F₀ : H₀ → ℝ} {y₀ d : H₀} {N : ℕ} {αBar : ℝ}
    (hN : 1 ≤ N) (hα : ∀ α ∈ Ioo (0 : ℝ) αBar, F₀ (y₀ + α • d) < F₀ y₀)
    (hpow : (2⁻¹ : ℝ) ^ (N - 1) < αBar) :
    F₀ (mgproxBacktrackStep F₀ y₀ d N) < F₀ y₀ :=
  (apply_mgproxBacktrackStep_lt_iff F₀ y₀ d N).2
    ⟨N - 1, Nat.sub_lt hN zero_lt_one, hα ((2⁻¹ : ℝ) ^ (N - 1)) ⟨by positivity, hpow⟩⟩

/-- Numerical halving bound `(2⁻¹ : ℝ) ^ 50 < 10 ^ (-15 : ℤ)`. -/
theorem inv_two_pow_fifty_lt_ten_zpow_neg_fifteen :
    (2⁻¹ : ℝ) ^ 50 < (10 : ℝ) ^ (-15 : ℤ) := by norm_num

/-- Sharpness of 50 halvings: `10 ^ (-15 : ℤ) < (2⁻¹ : ℝ) ^ 49`. -/
theorem ten_zpow_neg_fifteen_lt_inv_two_pow_forty_nine :
    (10 : ℝ) ^ (-15 : ℤ) < (2⁻¹ : ℝ) ^ 49 := by norm_num

end BacktrackingLineSearch

section BacktrackTrajectoryBridge

variable {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]

/-- Pairing pre- and post-smoothing `proxGradStep` with `mgproxBacktrackStep` on a real-valued
regularizer `g₀ : H₀ → ℝ` unconditionally satisfies `IsMGProxIterSeq`. -/
theorem isMGProxIterSeq_of_mgproxBacktrackStep_coe {f₀ g₀ : H₀ → ℝ} {grad_f₀ : H₀ → H₀}
    {γ₀ : ℝ≥0} {x₀ y₀ z₀ d : ℕ → H₀} {N : ℕ → ℕ}
    (hy : ∀ k, y₀ k = TauCeti.proxGradStep grad_f₀ (fun y ↦ (g₀ y : EReal)) γ₀ (x₀ k))
    (hz : ∀ k, z₀ k =
      mgproxBacktrackStep (TauCeti.compositeObj f₀ (fun y ↦ (g₀ y : EReal)))
        (y₀ k) (d k) (N k))
    (hx : ∀ k, x₀ (k + 1) = TauCeti.proxGradStep grad_f₀ (fun y ↦ (g₀ y : EReal)) γ₀ (z₀ k)) :
    IsMGProxIterSeq f₀ grad_f₀ (fun y ↦ (g₀ y : EReal)) γ₀ x₀ y₀ z₀ :=
  fun k ↦ ⟨hy k, EReal.coe_ne_top _,
    (hz k) ▸ apply_mgproxBacktrackStep_le _ (y₀ k) (d k) (N k), hx k⟩

end BacktrackTrajectoryBridge

section Fin2ToFin1Witness

/-- Domain-authentic `Fin 2 → Fin 1` nonsmooth strongly convex composite witness where full
restriction fails singleton collapse at the kink `y₀ = (0, 1)`, `adaptiveRestriction` collapses
`∂F₀(y₀)` with `R y₀ = Rbar y₀`, the prolonged coarse direction is nonzero, every fine subgradient
forms a strict obtuse angle, and both unit step and `mgproxBacktrackStep` strictly decrease `F₀`. -/
theorem exists_fin2_to_fin1_mgprox_coarse_strict_descent :
    ∃ (f₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (grad_f₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (g_coord : Fin 2 → ℝ → EReal)
      (Rbar : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (F₁ : EuclideanSpace ℝ (Fin 1) → ℝ)
      (y₀ : EuclideanSpace ℝ (Fin 2))
      (τ x₁_next : EuclideanSpace ℝ (Fin 1)),
      let ψ₀ := separableERealObj g_coord
      let F₀_ext := TauCeti.erealCompositeObj f₀ ψ₀
      let F₀ := TauCeti.compositeObj f₀ ψ₀
      let R := adaptiveRestriction Rbar g_coord y₀
      let y₁ := R y₀
      let d := mgproxCoarseDir (mgproxProlongation 1 R) y₁ x₁_next
      StrongConvexOn univ 1 f₀ ∧ HasFDerivAt f₀ (innerSL ℝ (grad_f₀ y₀)) y₀ ∧
      StrongConvexOn univ 1 F₁ ∧
      ¬ IsSubdiffSingletonUnder Rbar F₀_ext y₀ ∧ IsSubdiffSingletonUnder R F₀_ext y₀ ∧
      R y₀ = Rbar y₀ ∧ τ ∈ mgproxTauSet R F₀_ext (fun ξ ↦ (F₁ ξ : EReal)) y₀ y₁ ∧
      IsMinOn (mgproxTiltedCoarseObj F₁ τ) univ x₁_next ∧ d ≠ 0 ∧
      (∀ s₀ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) F₀_ext y₀,
        ⟪s₀, d⟫_ℝ < 0) ∧
      F₀ (mgproxTrialPt y₀ d 1) < F₀ y₀ ∧ F₀ (mgproxBacktrackStep F₀ y₀ d 1) < F₀ y₀ := by
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 4]
  let f₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x - b‖ ^ 2
  let grad_f₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x - b
  let g_coord : Fin 2 → ℝ → EReal := fun _ s ↦ ((1 * |s| : ℝ) : EReal)
  let Rbar : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 ![x 0 + x 1]
        map_add' := fun x y ↦ by ext i; fin_cases i; simp; ring
        map_smul' := fun r x ↦ by ext i; fin_cases i; simp; ring }
  let F₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 + |u 0|
  let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let τ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![4]
  let x₁_next : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![3]
  have hconv_abs : ConvexOn ℝ univ (abs : ℝ → ℝ) := ⟨convex_univ, fun _ _ _ _ a c ha hc _ ↦
    (abs_add_le _ _).trans
      (by simp only [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hc]; exact le_rfl)⟩
  have hf₀_sc : StrongConvexOn univ 1 f₀ := by
    rw [strongConvexOn_iff_convex]
    refine ((LinearMap.convexOn (-(innerₗ (EuclideanSpace ℝ (Fin 2)) b)) convex_univ).add
      (convexOn_const ((1 / 2 : ℝ) * ‖b‖ ^ 2) convex_univ)).congr fun x _ ↦ ?_
    simp only [Pi.add_apply, LinearMap.neg_apply, innerₗ_apply_apply, f₀]
    rw [norm_sub_sq_real, real_inner_comm x b]; ring
  have hf₀_conv : ConvexOn ℝ univ f₀ := hf₀_sc.convexOn fun _ ↦ by positivity
  have hf₀_deriv : HasFDerivAt f₀ (innerSL ℝ (grad_f₀ y₀)) y₀ := by
    have hd := ((hasStrictFDerivAt_norm_sq (y₀ - b)).hasFDerivAt.const_mul (1 / 2 : ℝ)).comp y₀
      ((hasFDerivAt_id y₀).sub (hasFDerivAt_const b y₀))
    refine hd.congr_fderiv ?_
    ext v
    simp only [grad_f₀, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      sub_zero, smul_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul]; ring
  have hF₁_sc : StrongConvexOn univ 1 F₁ := by
    refine strongConvexOn_add_of_convexOn ?_ ⟨convex_univ, fun u _ v _ a c ha hc hac ↦ ?_⟩
    · rw [strongConvexOn_iff_convex]
      simpa only [one_div, sub_self] using convexOn_const (0 : ℝ) convex_univ
    · simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
        hconv_abs.2 (mem_univ (u 0)) (mem_univ (v 0)) ha hc hac
  have hψ₀_top : ∀ i : Fin 2, g_coord i (y₀ i) ≠ ⊤ := fun _ ↦ EReal.coe_ne_top _
  have hψ₀_bot : ∀ (i : Fin 2) (t : ℝ), g_coord i t ≠ ⊥ := fun _ _ ↦ EReal.coe_ne_bot _
  have hψ₀_conv : Convex ℝ
      {p : EuclideanSpace ℝ (Fin 2) × ℝ | separableERealObj g_coord p.1 ≤ p.2} := by
    refine convex_epigraph_separableERealObj (fun _ ↦ ?_) hψ₀_bot
    have hc1 : ConvexOn ℝ univ (fun s : ℝ ↦ 1 * |s|) := by simpa only [one_mul] using hconv_abs
    simpa only [g_coord, mem_univ, ↓reduceIte] using TauCeti.convexOn_iff_convex_epigraph_ite.1 hc1
  let R := adaptiveRestriction Rbar g_coord y₀
  have hR_sing : IsSubdiffSingletonUnder R
      (TauCeti.erealCompositeObj f₀ (separableERealObj g_coord)) y₀ :=
    isSubdiffSingletonUnder_erealCompositeObj hf₀_conv hf₀_deriv hψ₀_conv
      (isSubdiffSingletonUnder_adaptiveRestriction Rbar hψ₀_top hψ₀_bot)
  have hRy₀_eq : R y₀ = Rbar y₀ :=
    adaptiveRestriction_scaled_abs_apply_self Rbar (fun _ ↦ zero_le_one) y₀
  have hRbar_val : ∀ z : EuclideanSpace ℝ (Fin 2), (Rbar z) 0 = z 0 + z 1 := fun _ ↦ rfl
  have hy₁_val : (R y₀) 0 = 1 := by rw [hRy₀_eq, hRbar_val]; norm_num [y₀]
  have h0_not_smooth : (0 : Fin 2) ∉ smoothCoordSet g_coord y₀ := by
    rw [mem_smoothCoordSet_iff, show y₀ 0 = 0 from rfl,
      subsingleton_subdifferential_scaled_abs_iff zero_lt_one]; exact not_not.2 rfl
  have h1_smooth : (1 : Fin 2) ∈ smoothCoordSet g_coord y₀ := by
    rw [mem_smoothCoordSet_iff, show y₀ 1 = 1 from rfl,
      subsingleton_subdifferential_scaled_abs_iff zero_lt_one]; exact one_ne_zero
  have hRz_val : ∀ z : EuclideanSpace ℝ (Fin 2), (R z) 0 = z 1 := fun z ↦ by
    rw [adaptiveRestriction_apply, hRbar_val, activeCoordProj_apply_of_notMem h0_not_smooth,
      activeCoordProj_apply_of_mem h1_smooth, zero_add]
  have hq_mem : ∀ c₀ ∈ Icc (-1 : ℝ) 1,
      WithLp.toLp 2 ![c₀, 1] ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (separableERealObj g_coord) y₀ := fun c₀ hc₀ ↦ by
    rw [mem_subdifferential_separableERealObj_iff hψ₀_top hψ₀_bot]; intro i; fin_cases i
    · change c₀ ∈ TauCeti.subdifferential (innerₗ ℝ) (g_coord 0) 0
      rw [subdifferential_scaled_abs_eq zero_le_one]; simpa using hc₀
    · change (1 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) (g_coord 1) 1
      rw [subdifferential_scaled_abs_eq zero_le_one]; norm_num
  have hs_pos_mem : grad_f₀ y₀ + WithLp.toLp 2 ![1, 1] ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (TauCeti.erealCompositeObj f₀ (separableERealObj g_coord)) y₀ := by
    rw [mem_subdifferential_erealCompositeObj_iff hf₀_conv hf₀_deriv hψ₀_conv, add_sub_cancel_left]
    exact hq_mem 1 ⟨by norm_num, le_rfl⟩
  have hs_neg_mem : grad_f₀ y₀ + WithLp.toLp 2 ![-1, 1] ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (TauCeti.erealCompositeObj f₀ (separableERealObj g_coord)) y₀ := by
    rw [mem_subdifferential_erealCompositeObj_iff hf₀_conv hf₀_deriv hψ₀_conv, add_sub_cancel_left]
    exact hq_mem (-1) ⟨le_rfl, by norm_num⟩
  have hnot_Rbar : ¬ IsSubdiffSingletonUnder Rbar
      (TauCeti.erealCompositeObj f₀ (separableERealObj g_coord)) y₀ := fun hsub ↦ by
    have heq := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0)
      (hsub.map_eq hs_pos_mem hs_neg_mem)
    rw [hRbar_val, hRbar_val] at heq; norm_num [grad_f₀, y₀, b] at heq
  have hF₁_sub : ∀ {u : EuclideanSpace ℝ (Fin 1)}, 0 < u 0 →
      WithLp.toLp 2 ![u 0 + 1] ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 1)))
          (fun ξ ↦ (F₁ ξ : EReal)) u := fun {u} hu ↦ by
    rw [TauCeti.mem_subdifferential_coe_iff]; intro ξ
    simp only [F₁, innerₗ_apply_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one,
      PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    rw [abs_of_pos hu, Matrix.cons_val_zero]
    nlinarith [sq_nonneg (ξ 0 - u 0), le_abs_self (ξ 0)]
  have hτ_mem : τ ∈ mgproxTauSet R
      (TauCeti.erealCompositeObj f₀ (separableERealObj g_coord))
      (fun ξ ↦ (F₁ ξ : EReal)) y₀ (R y₀) := by
    rw [mem_mgproxTauSet_iff]
    refine ⟨WithLp.toLp 2 ![R y₀ 0 + 1], hF₁_sub (by linarith [hy₁_val]),
      grad_f₀ y₀ + WithLp.toLp 2 ![1, 1], hs_pos_mem, ?_⟩
    ext i; fin_cases i
    change τ 0 = (R y₀ 0 + 1) - (R (grad_f₀ y₀ + WithLp.toLp 2 ![1, 1])) 0
    rw [hy₁_val, hRz_val]; norm_num [τ, grad_f₀, y₀, b]
  have hx₁_min : IsMinOn (mgproxTiltedCoarseObj F₁ τ) univ x₁_next := by
    rw [isMinOn_univ_mgproxTiltedCoarseObj_iff_mem_subdifferential]
    have h3 : WithLp.toLp 2 ![x₁_next 0 + 1] = τ := by
      ext i; fin_cases i; norm_num [x₁_next, τ]
    exact h3 ▸ hF₁_sub (by norm_num [x₁_next])
  let d := mgproxCoarseDir (mgproxProlongation 1 R) (R y₀) x₁_next
  have hd0 : d 0 = 0 := by
    have hij : ⟪WithLp.toLp 2 ![1, 0], d⟫_ℝ = d 0 := by simp [PiLp.inner_apply, Fin.sum_univ_two]
    rw [← hij, show d = mgproxProlongation 1 R (x₁_next - R y₀) from rfl,
      inner_mgproxProlongation_right, one_mul, PiLp.inner_apply, Fin.sum_univ_one,
      PiLp.sub_apply, hRz_val]; simp
  have hd1 : d 1 = 2 := by
    have hij : ⟪WithLp.toLp 2 ![0, 1], d⟫_ℝ = d 1 := by simp [PiLp.inner_apply, Fin.sum_univ_two]
    rw [← hij, show d = mgproxProlongation 1 R (x₁_next - R y₀) from rfl,
      inner_mgproxProlongation_right, one_mul, PiLp.inner_apply, Fin.sum_univ_one,
      PiLp.sub_apply, hRz_val]; simp [x₁_next]; norm_num
  have hd_ne : d ≠ 0 := fun hd_zero ↦ by rw [hd_zero, PiLp.zero_apply] at hd1; norm_num at hd1
  have hangle : ∀ s₀ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (TauCeti.erealCompositeObj f₀ (separableERealObj g_coord)) y₀, ⟪s₀, d⟫_ℝ < 0 :=
    fun s₀ hs₀ ↦ (inner_mgproxCoarseDir_lt_zero_of_dir_ne_zero zero_lt_one zero_lt_one hF₁_sc
      hR_sing hτ_mem hx₁_min hd_ne hs₀).1.trans_lt
      (inner_mgproxCoarseDir_lt_zero_of_dir_ne_zero zero_lt_one zero_lt_one hF₁_sc hR_sing
        hτ_mem hx₁_min hd_ne hs₀).2
  let F₀ := TauCeti.compositeObj f₀ (separableERealObj g_coord)
  have hF₀_eq : ∀ z : EuclideanSpace ℝ (Fin 2),
      F₀ z = (1 / 2 : ℝ) * ((z 0) ^ 2 + (z 1 - 4) ^ 2) + (|z 0| + |z 1|) := fun z ↦ by
    dsimp only [F₀, g_coord, f₀]
    rw [TauCeti.compositeObj_def, separableERealObj_coe, EReal.toReal_coe, separableObj_apply,
      Fin.sum_univ_two, EuclideanSpace.real_norm_sq_eq]
    simp [b]
  have htrial_lt : F₀ (mgproxTrialPt y₀ d 1) < F₀ y₀ := by
    rw [hF₀_eq, hF₀_eq]
    have hz0 : (mgproxTrialPt y₀ d 1) 0 = 0 := by simp [mgproxTrialPt_apply, y₀, hd0]
    have hz1 : (mgproxTrialPt y₀ d 1) 1 = 3 := by simp [mgproxTrialPt_apply, y₀, hd1]; norm_num
    rw [hz0, hz1, show y₀ 0 = 0 from rfl, show y₀ 1 = 1 from rfl]; norm_num
  have hbt_lt : F₀ (mgproxBacktrackStep F₀ y₀ d 1) < F₀ y₀ :=
    (apply_mgproxBacktrackStep_lt_iff F₀ y₀ d 1).2 ⟨0, zero_lt_one, by simpa using htrial_lt⟩
  exact ⟨f₀, grad_f₀, g_coord, Rbar, F₁, y₀, τ, x₁_next, hf₀_sc, hf₀_deriv, hF₁_sc, hnot_Rbar,
    hR_sing, hRy₀_eq, hτ_mem, hx₁_min, hd_ne, hangle, htrial_lt, hbt_lt⟩

end Fin2ToFin1Witness

end SufficientDescentAndBacktracking

end Papers.arxiv_2302_04077

end

end
