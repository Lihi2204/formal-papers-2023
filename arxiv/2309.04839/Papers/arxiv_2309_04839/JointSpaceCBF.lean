module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujie Wang, Xiangru Xu, "Safe Control of
   Euler-Lagrange Systems with Limited Model Information", arXiv:2309.04839 (v1),
   https://arxiv.org/abs/2309.04839. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04839.Defs
public import Papers.arxiv_2309_04839.JointSpaceBLF
public import PaperLib.Optimization.Control.ControlBarrier
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import PaperLib.Analysis.ODE.PiecewiseSmooth

import PaperLib.Analysis.ODE.ExtendedClassK
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# CBF-Based Safe Control for the Joint-Space Proxy Subsystem

Control barrier function (CBF) design, QP safety filter, closed-loop safety guarantees, and
nominal/feasibility remarks for the joint-space proxy subsystem (`arXiv:2309.04839v1`,
Section III-C and Remarks 1–4):

1. Auxiliary barrier `jointAuxBarrier`, gradient vector `jointAuxGradVec`, CBF terms
   `jointCbfPsi0`/`jointCbfPsi1`, and admissible control set `jointCbfAdmissibleSet`.
2. Right-hand derivative `hasDerivWithinAt_jointAuxBarrier` and Theorem 2
   (`theorem_cbf_joint_proxy`) via `ContDiffAt.hasFDerivAt_gradient`,
   `ContDiffAt.isSelfAdjoint_hessianOperator`, and
   `ODE.nonneg_of_hasDerivWithinAt_ge_neg_extendedClassKInf`.
3. Closed-form CBF-QP (16) controller `jointCbfQpControl` via `Dynamics.halfspaceProj`.
4. Closed-loop Problem 1 safety (`theorem_joint_safe_closed_loop`,
   `theorem_joint_cbf_qp_closed_loop`, `theorem_joint_cbf_qp_strict_closed_loop`).
5. Remarks 1–4 (`remark_zero_initial_error`, `remark2_hurwitz_nominal_uub`,
   `remark3_finite_zeros_feasible`, `remark3_unique_zero_feasible`).

## Main declarations

* `Papers.arxiv_2309_04839.jointAuxBarrier`, `jointAuxGradVec`, `jointCbfPsi0`, `jointCbfPsi1`,
  `jointCbfAdmissibleSet`, `jointCbfQpControl`
* `Papers.arxiv_2309_04839.hasDerivWithinAt_jointAuxBarrier`, `theorem_cbf_joint_proxy`
* `Papers.arxiv_2309_04839.jointCbfQpControl_mem_admissible`, `jointCbfQpControl_minimizer`,
  `eq_jointCbfQpControl_of_minimizer`
* `Papers.arxiv_2309_04839.theorem_joint_safe_closed_loop`,
  `Papers.arxiv_2309_04839.theorem_joint_cbf_qp_closed_loop`,
  `Papers.arxiv_2309_04839.theorem_joint_cbf_qp_strict_closed_loop`
* `Papers.arxiv_2309_04839.remark_zero_initial_error`, `remark2_hurwitz_nominal_uub`,
  `remark3_finite_zeros_feasible`, `remark3_unique_zero_feasible`

## Source correspondence

* `main.tex` (`arXiv:2309.04839v1`):
  - Section III-C (`\label{theorem:cbf}`, lines 477–525).
  - Remarks 1–4 (lines 374–378, 527–574).

## Formalization Notes

In Remark 2 (`main.tex`, lines 527–545), the paper states $\sigma_{\min}(A) = -\alpha < -1/2$ and
writes $\dot{V} = \varepsilon^\top A \varepsilon + E_q^\top (e_q + \xi) \le -(2\alpha - 1)V +
\frac{(D_1+L)^2}{2}$ for $V = \frac{1}{2} \varepsilon^\top \varepsilon$. Since singular values
are nonnegative and the symmetric part of $\bigl[\begin{smallmatrix} 0 & 1 \\ -\alpha_1 & -\alpha_2
\end{smallmatrix}\bigr]$ always has a nonnegative eigenvalue, the identity Lyapunov matrix
cannot yield exponential decay. `remark2_hurwitz_nominal_uub` repairs this by applying
`ODE.planarHurwitzLyapunov` to each coordinate pair $(E_{q,i}, E_{\mu,i})$ for arbitrary
$\alpha_1, \alpha_2 > 0$.
-/

public section

open Filter Matrix Set Topology
open scoped Gradient RealInnerProductSpace

namespace Papers.arxiv_2309_04839

/-! ### Auxiliary Barrier, Gradient Vector, and Admissible Control Set -/

/-- Auxiliary barrier function
`h̄(q, μ) = ⟪∇ h q, μ⟫ - (1 / (2 * β)) * ‖∇ h q‖² - (β * (D₁ + L)²) / 2 + lam * h q`. -/
noncomputable def jointAuxBarrier {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (h : E → ℝ) (D₁ L β lam : ℝ) (q μ : E) : ℝ :=
  ⟪∇ h q, μ⟫ - (1 / (2 * β)) * ‖∇ h q‖ ^ 2 - (β * (D₁ + L) ^ 2) / 2 + lam * h q

theorem jointAuxBarrier_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (h : E → ℝ) (D₁ L β lam : ℝ) (q μ : E) :
    jointAuxBarrier h D₁ L β lam q μ =
      ⟪∇ h q, μ⟫ - (1 / (2 * β)) * ‖∇ h q‖ ^ 2 - (β * (D₁ + L) ^ 2) / 2 + lam * h q := by rfl

@[simp, grind =]
theorem jointAuxBarrier_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (h : E → ℝ) (D₁ L β lam : ℝ) (q μ : E) :
    jointAuxBarrier h D₁ L β lam q μ =
      ⟪∇ h q, μ⟫ - (1 / (2 * β)) * ‖∇ h q‖ ^ 2 - (β * (D₁ + L) ^ 2) / 2 + lam * h q := by rfl

/-- Auxiliary gradient vector `ℳ(q, μ) = Hess h(q) (μ - β⁻¹ • ∇ h q) + lam • ∇ h q`. -/
noncomputable def jointAuxGradVec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (h : E → ℝ) (β lam : ℝ) (q μ : E) : E :=
  TauCeti.hessianOperator h q (μ - β⁻¹ • ∇ h q) + lam • ∇ h q

theorem jointAuxGradVec_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (h : E → ℝ) (β lam : ℝ) (q μ : E) :
    jointAuxGradVec h β lam q μ =
      TauCeti.hessianOperator h q (μ - β⁻¹ • ∇ h q) + lam • ∇ h q := by rfl

@[simp, grind =]
theorem jointAuxGradVec_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (h : E → ℝ) (β lam : ℝ) (q μ : E) :
    jointAuxGradVec h β lam q μ =
      TauCeti.hessianOperator h q (μ - β⁻¹ • ∇ h q) + lam • ∇ h q := by rfl

/-- Drift-and-robustness scalar term
`Ψ₀(q, μ) = ⟪ℳ(q, μ), μ⟫ - ‖ℳ(q, μ)‖ * (D₁ + L) + γ * h̄(q, μ)`. -/
noncomputable def jointCbfPsi0 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (h : E → ℝ) (D₁ L β lam γ : ℝ) (q μ : E) : ℝ :=
  ⟪jointAuxGradVec h β lam q μ, μ⟫ - ‖jointAuxGradVec h β lam q μ‖ * (D₁ + L) +
    γ * jointAuxBarrier h D₁ L β lam q μ

theorem jointCbfPsi0_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (h : E → ℝ) (D₁ L β lam γ : ℝ) (q μ : E) :
    jointCbfPsi0 h D₁ L β lam γ q μ =
      ⟪jointAuxGradVec h β lam q μ, μ⟫ - ‖jointAuxGradVec h β lam q μ‖ * (D₁ + L) +
        γ * jointAuxBarrier h D₁ L β lam q μ := by rfl

@[simp, grind =]
theorem jointCbfPsi0_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (h : E → ℝ) (D₁ L β lam γ : ℝ) (q μ : E) :
    jointCbfPsi0 h D₁ L β lam γ q μ =
      ⟪jointAuxGradVec h β lam q μ, μ⟫ - ‖jointAuxGradVec h β lam q μ‖ * (D₁ + L) +
        γ * jointAuxBarrier h D₁ L β lam q μ := by rfl

/-- Control input direction `Ψ₁(q) = ∇ h q`. -/
noncomputable def jointCbfPsi1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (h : E → ℝ) (q : E) : E :=
  ∇ h q

theorem jointCbfPsi1_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (h : E → ℝ) (q : E) : jointCbfPsi1 h q = ∇ h q := by rfl

@[simp, grind =]
theorem jointCbfPsi1_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (h : E → ℝ) (q : E) : jointCbfPsi1 h q = ∇ h q := by rfl

/-- Admissible virtual control set `K_BF^q(q, μ) = {u | 0 ≤ Ψ₀(q, μ) + ⟪Ψ₁(q), u⟫}`. -/
def jointCbfAdmissibleSet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (h : E → ℝ) (D₁ L β lam γ : ℝ) (q μ : E) : Set E :=
  {u | 0 ≤ jointCbfPsi0 h D₁ L β lam γ q μ + ⟪jointCbfPsi1 h q, u⟫}

theorem jointCbfAdmissibleSet_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (h : E → ℝ) (D₁ L β lam γ : ℝ) (q μ : E) :
    jointCbfAdmissibleSet h D₁ L β lam γ q μ =
      {u | 0 ≤ jointCbfPsi0 h D₁ L β lam γ q μ + ⟪jointCbfPsi1 h q, u⟫} := by rfl

@[simp, grind =]
theorem mem_jointCbfAdmissibleSet_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {h : E → ℝ} {D₁ L β lam γ : ℝ} {q μ u : E} :
    u ∈ jointCbfAdmissibleSet h D₁ L β lam γ q μ ↔
      0 ≤ jointCbfPsi0 h D₁ L β lam γ q μ + ⟪jointCbfPsi1 h q, u⟫ := by rfl

/-! ### Derivative Chain Rules and Theorem 2 (`theorem_cbf_joint_proxy`) -/

private lemma hasDerivWithinAt_comp_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {h : E → ℝ} {q : ℝ → E} {q' : E} {t : ℝ}
    (hh : ContDiffAt ℝ 2 h (q t)) (hq : HasDerivWithinAt q q' (Ici t) t) :
    HasDerivWithinAt (fun r ↦ h (q r)) ⟪∇ h (q t), q'⟫ (Ici t) t := by
  simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
    (hh.differentiableAt (by simp)).hasGradientAt.hasFDerivAt.comp_hasDerivWithinAt t hq

/-- Right-hand derivative chain rule for `jointAuxBarrier h D₁ L β lam (q s) (μ s)` when `h` is
`C²` at `q t`, using `ContDiffAt.hasFDerivAt_gradient` and
`ContDiffAt.isSelfAdjoint_hessianOperator`. -/
theorem hasDerivWithinAt_jointAuxBarrier {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {h : E → ℝ} {q μ : ℝ → E} {q' μ' : E} {D₁ L β lam t : ℝ}
    (hh : ContDiffAt ℝ 2 h (q t))
    (hq : HasDerivWithinAt q q' (Ici t) t) (hμ : HasDerivWithinAt μ μ' (Ici t) t) :
    HasDerivWithinAt (fun s ↦ jointAuxBarrier h D₁ L β lam (q s) (μ s))
      (⟪jointAuxGradVec h β lam (q t) (μ t), q'⟫ + ⟪jointCbfPsi1 h (q t), μ'⟫) (Ici t) t := by
  let H := TauCeti.hessianOperator h (q t)
  have hsym : ∀ u v : E, ⟪H u, v⟫ = ⟪u, H v⟫ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hh.isSelfAdjoint_hessianOperator
  have hgrad_d : HasDerivWithinAt (fun s ↦ ∇ h (q s)) (H q') (Ici t) t :=
    hh.hasFDerivAt_gradient.comp_hasDerivWithinAt t hq
  have hcomb := (((hgrad_d.inner ℝ hμ).sub
    ((ODE.hasDerivWithinAt_norm_sq hgrad_d).const_mul (1 / (2 * β)))).sub_const
      ((β * (D₁ + L) ^ 2) / 2)).add ((hasDerivWithinAt_comp_gradient hh hq).const_mul lam)
  simp only [jointAuxBarrier_apply]
  refine hcomb.congr_deriv ?_
  have hsym1 : ⟪H q', μ t⟫ = ⟪H (μ t), q'⟫ := by rw [hsym q' (μ t), real_inner_comm]
  have hsym2 : ⟪∇ h (q t), H q'⟫ = ⟪H (∇ h (q t)), q'⟫ := (hsym (∇ h (q t)) q').symm
  have hcoeff : (1 / (2 * β)) * (2 * ⟪∇ h (q t), H q'⟫) = β⁻¹ * ⟪H (∇ h (q t)), q'⟫ := by
    rw [hsym2]; by_cases hβ : β = 0 <;> [simp [hβ]; field_simp]
  rw [hsym1, hcoeff, jointAuxGradVec_apply, jointCbfPsi1_apply]
  simp only [show TauCeti.hessianOperator h (q t) = H from rfl, map_sub, map_smul,
    inner_add_left, inner_sub_left, real_inner_smul_left]
  ring

/-- Young's inequality bound comparing `h̄(q, μ)` against `⟪∇ h q, μ + e⟫ + lam * h q` whenever
`0 < β` and `‖e‖ ≤ D₁ + L`. -/
theorem jointAuxBarrier_le_inner_add_lam_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {h : E → ℝ} {D₁ L β lam : ℝ} {q μ e : E}
    (hβ : 0 < β) (he : ‖e‖ ≤ D₁ + L) :
    jointAuxBarrier h D₁ L β lam q μ ≤ ⟪∇ h q, μ + e⟫ + lam * h q := by
  have hcs : -⟪∇ h q, e⟫ ≤ ‖∇ h q‖ * ‖e‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm (∇ h q) e)
  have hdiff : (1 / (2 * β)) * ‖∇ h q‖ ^ 2 + (β / 2) * ‖e‖ ^ 2 - ‖∇ h q‖ * ‖e‖ =
      (‖∇ h q‖ - β * ‖e‖) ^ 2 / (2 * β) := by field_simp [hβ.ne']; ring
  have hyoung : ‖∇ h q‖ * ‖e‖ ≤ (1 / (2 * β)) * ‖∇ h q‖ ^ 2 + (β / 2) * ‖e‖ ^ 2 :=
    sub_nonneg.mp (by rw [hdiff]; positivity)
  have hsq : ‖e‖ ^ 2 ≤ (D₁ + L) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg e) ((norm_nonneg e).trans he)).mpr he
  have he_sq : (β / 2) * ‖e‖ ^ 2 ≤ (β * (D₁ + L) ^ 2) / 2 := by
    linarith [mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ β / 2)]
  rw [jointAuxBarrier_apply, inner_add_right]; linarith

private lemma continuousOn_Ici_of_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f f' : ℝ → E} (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t) :
    ContinuousOn f (Ici 0) :=
  fun t ht ↦ (hf t ht).continuousWithinAt

private lemma continuousOn_jointAuxBarrier {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {h : E → ℝ} {q μ : ℝ → E} {S : Set ℝ}
    {D₁ L β lam : ℝ} (hh : ContDiff ℝ 2 h) (hq : ContinuousOn q S) (hμ : ContinuousOn μ S) :
    ContinuousOn (fun s ↦ jointAuxBarrier h D₁ L β lam (q s) (μ s)) S := by
  have hgc : Continuous (∇ h) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hh.contDiffAt (x := x)).hasFDerivAt_gradient.continuousAt
  have hgrad : ContinuousOn (fun s ↦ ∇ h (q s)) S := hgc.comp_continuousOn hq
  simp only [jointAuxBarrier_apply]
  exact (((hgrad.inner hμ).sub (continuousOn_const.mul (hgrad.norm.pow 2))).sub
    continuousOn_const).add (continuousOn_const.mul (hh.continuous.comp_continuousOn hq))

private lemma jointAuxBarrier_deriv_ge_neg_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {h : E → ℝ} {D₁ L β lam γ : ℝ}
    {q μ eq ξ ν : E} (he : ‖eq + ξ‖ ≤ D₁ + L)
    (hν : ν ∈ jointCbfAdmissibleSet h D₁ L β lam γ q μ) :
    -γ * jointAuxBarrier h D₁ L β lam q μ ≤
      ⟪jointAuxGradVec h β lam q μ, μ + eq + ξ⟫ + ⟪jointCbfPsi1 h q, ν⟫ := by
  set M := jointAuxGradVec h β lam q μ
  have hcs : -(‖M‖ * (D₁ + L)) ≤ ⟪M, eq + ξ⟫ := by
    have h1 : -⟪M, eq + ξ⟫ ≤ ‖M‖ * ‖eq + ξ‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm M (eq + ξ))
    linarith [mul_le_mul_of_nonneg_left he (norm_nonneg M)]
  have hν' : 0 ≤ ⟪M, μ⟫ - ‖M‖ * (D₁ + L) + γ * jointAuxBarrier h D₁ L β lam q μ +
      ⟪jointCbfPsi1 h q, ν⟫ := by
    simpa [mem_jointCbfAdmissibleSet_iff, jointCbfPsi0_apply, M] using hν
  rw [add_assoc μ eq ξ, inner_add_right]
  linarith

/-- **Theorem 2 (`theorem:cbf`)**: Along a `C²` joint-space proxy trajectory satisfying
`‖eq t‖ < L`, `‖ξ t‖ ≤ D₁`, `0 ≤ h (q 0)`, Condition `(i)`
`0 ≤ jointAuxBarrier h D₁ L β lam (q 0) (μ 0)`, and admissibility
`ν t ∈ jointCbfAdmissibleSet h D₁ L β lam γ (q t) (μ t)` for all `t ≥ 0`, both
`jointAuxBarrier` and `h (q t)` remain nonnegative for all `t ≥ 0`. -/
theorem theorem_cbf_joint_proxy {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {q μ eq ξ ν : ℝ → EuclideanSpace ℝ (Fin n)} {D₁ L β lam γ : ℝ}
    (hlam : 0 < lam) (hγ : 0 < γ) (hβ : 0 < β)
    (hh : ContDiff ℝ 2 h) (hq0 : 0 ≤ h (q 0))
    (hbar0 : 0 ≤ jointAuxBarrier h D₁ L β lam (q 0) (μ 0))
    (hproxy : IsJointProxyTrajectory q μ eq ξ ν)
    (heq : ∀ t, 0 ≤ t → ‖eq t‖ < L) (hξ : ∀ t, 0 ≤ t → ‖ξ t‖ ≤ D₁)
    (hν : ∀ t, 0 ≤ t → ν t ∈ jointCbfAdmissibleSet h D₁ L β lam γ (q t) (μ t)) :
    ∀ t, 0 ≤ t → 0 ≤ jointAuxBarrier h D₁ L β lam (q t) (μ t) ∧ 0 ≤ h (q t) := by
  have hq_cont : ContinuousOn q (Ici 0) :=
    continuousOn_Ici_of_hasDerivWithinAt fun t ht ↦ (isJointProxyTrajectory_iff.mp hproxy t ht).1
  have hμ_cont : ContinuousOn μ (Ici 0) :=
    continuousOn_Ici_of_hasDerivWithinAt fun t ht ↦ (isJointProxyTrajectory_iff.mp hproxy t ht).2
  have he_bd : ∀ s, 0 ≤ s → ‖eq s + ξ s‖ ≤ D₁ + L := fun s hs ↦
    (norm_add_le (eq s) (ξ s)).trans (by linarith [heq s hs, hξ s hs])
  have hbar_nn : ∀ t, 0 ≤ t → 0 ≤ jointAuxBarrier h D₁ L β lam (q t) (μ t) :=
    ODE.nonneg_of_hasDerivWithinAt_ge_neg_extendedClassKInf
      (ODE.isExtendedClassKInf_mul_left hγ) (continuousOn_jointAuxBarrier hh hq_cont hμ_cont) hbar0
      (fun s hs ↦ hasDerivWithinAt_jointAuxBarrier (hh.contDiffAt (x := q s))
        ((isJointProxyTrajectory_iff.mp hproxy s hs).1.mono (Ici_subset_Ici.mpr hs))
        ((isJointProxyTrajectory_iff.mp hproxy s hs).2.mono (Ici_subset_Ici.mpr hs)))
      (fun s hs ↦ by linarith [jointAuxBarrier_deriv_ge_neg_mul (he_bd s hs) (hν s hs)])
  have hh_nn : ∀ t, 0 ≤ t → 0 ≤ h (q t) :=
    ODE.nonneg_of_hasDerivWithinAt_ge_neg_extendedClassKInf
      (ODE.isExtendedClassKInf_mul_left hlam) (hh.continuous.comp_continuousOn hq_cont) hq0
      (fun s hs ↦ hasDerivWithinAt_comp_gradient (hh.contDiffAt (x := q s))
        ((isJointProxyTrajectory_iff.mp hproxy s hs).1.mono (Ici_subset_Ici.mpr hs)))
      (fun s hs ↦ by
        have hle := jointAuxBarrier_le_inner_add_lam_mul (h := h) (lam := lam) hβ (he_bd s hs)
          (q := q s) (μ := μ s)
        rw [← add_assoc] at hle
        linarith [hbar_nn s hs])
  exact fun t ht ↦ ⟨hbar_nn t ht, hh_nn t ht⟩

/-! ### CBF-QP (16) Closed-Form Control Law -/

/-- Minimum-norm QP safety filter (16) for the joint-space proxy subsystem: projects nominal
virtual input `νd` onto `jointCbfAdmissibleSet h D₁ L β lam γ q μ`. -/
noncomputable def jointCbfQpControl {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (h : E → ℝ) (D₁ L β lam γ : ℝ) (q μ νd : E) : E :=
  Dynamics.halfspaceProj (jointCbfPsi1 h q) (-jointCbfPsi0 h D₁ L β lam γ q μ) νd

theorem jointCbfQpControl_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (h : E → ℝ) (D₁ L β lam γ : ℝ) (q μ νd : E) :
    jointCbfQpControl h D₁ L β lam γ q μ νd =
      Dynamics.halfspaceProj (jointCbfPsi1 h q) (-jointCbfPsi0 h D₁ L β lam γ q μ) νd := by rfl

@[simp, grind =]
theorem jointCbfQpControl_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (h : E → ℝ) (D₁ L β lam γ : ℝ) (q μ νd : E) :
    jointCbfQpControl h D₁ L β lam γ q μ νd =
      Dynamics.halfspaceProj (jointCbfPsi1 h q) (-jointCbfPsi0 h D₁ L β lam γ q μ) νd := by rfl

/-- Feasibility of `jointCbfQpControl`: whenever `jointCbfAdmissibleSet` is nonempty, the QP
output belongs to `jointCbfAdmissibleSet`. -/
theorem jointCbfQpControl_mem_admissible {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {h : E → ℝ} {D₁ L β lam γ : ℝ} {q μ νd : E}
    (hne : (jointCbfAdmissibleSet h D₁ L β lam γ q μ).Nonempty) :
    jointCbfQpControl h D₁ L β lam γ q μ νd ∈ jointCbfAdmissibleSet h D₁ L β lam γ q μ := by
  rw [mem_jointCbfAdmissibleSet_iff, jointCbfQpControl_apply, ← neg_le_iff_add_nonneg']
  refine Dynamics.inner_halfspaceProj_ge _ _ _ ?_
  by_cases hnom : -jointCbfPsi0 h D₁ L β lam γ q μ ≤ ⟪jointCbfPsi1 h q, νd⟫
  · exact Or.inl hnom
  · right; intro h0; obtain ⟨u₀, hu₀⟩ := hne
    rw [mem_jointCbfAdmissibleSet_iff, h0, inner_zero_left, add_zero] at hu₀
    rw [h0, inner_zero_left, not_le, neg_pos] at hnom; linarith

/-- Optimality of `jointCbfQpControl` for QP (16): it minimizes `‖u - νd‖²` over all
`u ∈ jointCbfAdmissibleSet h D₁ L β lam γ q μ`. -/
theorem jointCbfQpControl_minimizer {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {h : E → ℝ} {D₁ L β lam γ : ℝ} {q μ νd u : E}
    (hu : u ∈ jointCbfAdmissibleSet h D₁ L β lam γ q μ) :
    ‖jointCbfQpControl h D₁ L β lam γ q μ νd - νd‖ ^ 2 ≤ ‖u - νd‖ ^ 2 := by
  rw [mem_jointCbfAdmissibleSet_iff] at hu
  rw [jointCbfQpControl_apply]
  exact Dynamics.norm_halfspaceProj_sub_sq_le _ _ _ u (by linarith)

/-- Uniqueness of the QP (16) minimizer in `jointCbfAdmissibleSet`. -/
theorem eq_jointCbfQpControl_of_minimizer {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {h : E → ℝ} {D₁ L β lam γ : ℝ} {q μ νd u : E}
    (hu : u ∈ jointCbfAdmissibleSet h D₁ L β lam γ q μ)
    (hle : ‖u - νd‖ ^ 2 ≤ ‖jointCbfQpControl h D₁ L β lam γ q μ νd - νd‖ ^ 2) :
    u = jointCbfQpControl h D₁ L β lam γ q μ νd := by
  rw [mem_jointCbfAdmissibleSet_iff] at hu
  rw [jointCbfQpControl_apply] at hle ⊢
  exact Dynamics.eq_halfspaceProj_of_sq_le _ _ _ u (by linarith) hle

/-! ### Joint-Space Closed-Loop Safety Solving Problem 1 -/

/-- Closed-loop joint-space safety combining `theorem_blf_virtual_tracking` and
`theorem_cbf_joint_proxy` via `isEulerLagrangeTrajectory_iff_jointProxy_and_virtualTracking`. -/
theorem theorem_joint_safe_closed_loop {n : ℕ}
    {sys : EulerLagrangeDynamics n} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {q ω ωHat μ τ τd ξDot ν : ℝ → EuclideanSpace ℝ (Fin n)} {θHat₁ θHat₂ : ℝ → ℝ}
    {L k₁ ε ε₁ ε₂ γθ D₀ D₁ D₂ lam₁ lam₂ ζc ζg lam γ β : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hγθ : 0 < γθ)
    (hk₁ : blfDampingSum ε ε₁ ε₂ / L ^ 2 < k₁) (hlam : 0 < lam) (hγ : 0 < γ) (hβ : 0 < β)
    (hh : ContDiff ℝ 2 h) (hq0 : 0 ≤ h (q 0))
    (hbar0 : 0 ≤ jointAuxBarrier h D₁ L β lam (q 0) (μ 0))
    (hτd : IsBoundedDisturbance τd D₀)
    (hξ : IsBoundedVelocityNoise (fun s ↦ velocityUncertainty (ω s) (ωHat s)) ξDot D₁ D₂)
    (hM : IsUniformlyPosDefInertia sys.inertia lam₁ lam₂)
    (hCG : IsBoundedCoriolisGravity sys.coriolis sys.gravity ζc ζg)
    (hel : IsEulerLagrangeTrajectory sys q ω τ τd)
    (hμ : ∀ t, 0 ≤ t → HasDerivWithinAt μ (ν t) (Ici 0) t)
    (hadapt : IsAdaptiveThetaLaw L γθ D₁ (fun s ↦ virtualTrackingError (ωHat s) (μ s))
      ωHat θHat₁ θHat₂)
    (hτ : ∀ t, 0 ≤ t → τ t = adaptiveBlfTorque lam₂ k₁ ε ε₁ ε₂ (θHat₁ t) (θHat₂ t)
      (blfRegressor (ωHat t) D₁) (virtualTrackingError (ωHat t) (μ t)) (ν t))
    (hθ₁0 : 0 < θHat₁ 0) (hθ₂0 : 0 < θHat₂ 0)
    (heq0 : ‖virtualTrackingError (ωHat 0) (μ 0)‖ < L)
    (hν : ∀ t, 0 ≤ t → ν t ∈ jointCbfAdmissibleSet h D₁ L β lam γ (q t) (μ t)) :
    IsSafeTrajectory h q ∧ (∀ t, 0 ≤ t → ‖ωHat t - μ t‖ < L) := by
  have hξ' := isBoundedVelocityNoise_iff.mp hξ
  obtain ⟨hjp, hvts⟩ := (isEulerLagrangeTrajectory_iff_jointProxy_and_virtualTracking sys
    (fun t ht ↦ (hξ'.2.2 t ht).1)).mp ⟨hel, hμ⟩
  have hblf := (theorem_blf_virtual_tracking hL hε hε₁ hε₂ hγθ hk₁ hτd hξ hM hCG hvts hadapt
    hτ hθ₁0 hθ₂0 heq0).1
  have hcbf := theorem_cbf_joint_proxy hlam hγ hβ hh hq0 hbar0 hjp hblf
    (fun t ht ↦ (hξ'.2.2 t ht).2.1) hν
  refine ⟨isSafeTrajectory_iff.mpr fun t ht ↦ (hcbf t ht).2, fun t ht ↦ ?_⟩
  simpa only [virtualTrackingError_apply] using hblf t ht

/-- Closed-loop joint-space safety under the CBF-QP (16) controller `jointCbfQpControl` assuming
`0 < h (q 0)`, Condition `(i)` `0 ≤ jointAuxBarrier h D₁ L β lam (q 0) (μ 0)`, and Condition
`(ii)` on `Dynamics.safeSet h`. Proved via a non-circular first-exit argument using
`ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc` and `ODE.pos_of_hasDerivWithinAt_ge_neg_mul`
(valid for arbitrary `lam, γ : ℝ`). -/
theorem theorem_joint_cbf_qp_closed_loop {n : ℕ}
    {sys : EulerLagrangeDynamics n} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {q ω ωHat μ τ τd ξDot ν νd : ℝ → EuclideanSpace ℝ (Fin n)} {θHat₁ θHat₂ : ℝ → ℝ}
    {L k₁ ε ε₁ ε₂ γθ D₀ D₁ D₂ lam₁ lam₂ ζc ζg lam γ β : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hγθ : 0 < γθ)
    (hk₁ : blfDampingSum ε ε₁ ε₂ / L ^ 2 < k₁) (hβ : 0 < β)
    (hh : ContDiff ℝ 2 h) (hq0 : 0 < h (q 0))
    (hbar0 : 0 ≤ jointAuxBarrier h D₁ L β lam (q 0) (μ 0))
    (hcond2 : ∀ q0 ∈ Dynamics.safeSet h, ∀ μ0,
      (jointCbfAdmissibleSet h D₁ L β lam γ q0 μ0).Nonempty)
    (hτd : IsBoundedDisturbance τd D₀)
    (hξ : IsBoundedVelocityNoise (fun s ↦ velocityUncertainty (ω s) (ωHat s)) ξDot D₁ D₂)
    (hM : IsUniformlyPosDefInertia sys.inertia lam₁ lam₂)
    (hCG : IsBoundedCoriolisGravity sys.coriolis sys.gravity ζc ζg)
    (hel : IsEulerLagrangeTrajectory sys q ω τ τd)
    (hμ : ∀ t, 0 ≤ t → HasDerivWithinAt μ (ν t) (Ici 0) t)
    (hν_qp : ∀ t, 0 ≤ t → ν t = jointCbfQpControl h D₁ L β lam γ (q t) (μ t) (νd t))
    (hadapt : IsAdaptiveThetaLaw L γθ D₁ (fun s ↦ virtualTrackingError (ωHat s) (μ s))
      ωHat θHat₁ θHat₂)
    (hτ : ∀ t, 0 ≤ t → τ t = adaptiveBlfTorque lam₂ k₁ ε ε₁ ε₂ (θHat₁ t) (θHat₂ t)
      (blfRegressor (ωHat t) D₁) (virtualTrackingError (ωHat t) (μ t)) (ν t))
    (hθ₁0 : 0 < θHat₁ 0) (hθ₂0 : 0 < θHat₂ 0)
    (heq0 : ‖virtualTrackingError (ωHat 0) (μ 0)‖ < L) :
    IsSafeTrajectory h q ∧
      (∀ t, 0 ≤ t → 0 < h (q t) ∧ 0 ≤ jointAuxBarrier h D₁ L β lam (q t) (μ t)) ∧
      (∀ t, 0 ≤ t → ‖ωHat t - μ t‖ < L) := by
  have hξ' := isBoundedVelocityNoise_iff.mp hξ
  obtain ⟨hjp, hvts⟩ := (isEulerLagrangeTrajectory_iff_jointProxy_and_virtualTracking sys
    (fun t ht ↦ (hξ'.2.2 t ht).1)).mp ⟨hel, hμ⟩
  have hblf := (theorem_blf_virtual_tracking hL hε hε₁ hε₂ hγθ hk₁ hτd hξ hM hCG hvts hadapt
    hτ hθ₁0 hθ₂0 heq0).1
  have hq_cont : ContinuousOn q (Ici 0) :=
    continuousOn_Ici_of_hasDerivWithinAt fun t ht ↦ (isJointProxyTrajectory_iff.mp hjp t ht).1
  have hμ_cont : ContinuousOn μ (Ici 0) :=
    continuousOn_Ici_of_hasDerivWithinAt fun t ht ↦ (isJointProxyTrajectory_iff.mp hjp t ht).2
  have hh_cont : ContinuousOn (fun s ↦ h (q s)) (Ici 0) :=
    hh.continuous.comp_continuousOn hq_cont
  have hbar_cont := continuousOn_jointAuxBarrier (D₁ := D₁) (L := L) (β := β) (lam := lam)
    hh hq_cont hμ_cont
  have he_bd : ∀ s, 0 ≤ s → ‖virtualTrackingError (ωHat s) (μ s) +
      velocityUncertainty (ω s) (ωHat s)‖ ≤ D₁ + L := fun s hs ↦
    (norm_add_le _ _).trans (by linarith [hblf s hs, (hξ'.2.2 s hs).2.1])
  have hbar_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt
      (fun r ↦ jointAuxBarrier h D₁ L β lam (q r) (μ r))
      (⟪jointAuxGradVec h β lam (q s) (μ s),
          μ s + virtualTrackingError (ωHat s) (μ s) + velocityUncertainty (ω s) (ωHat s)⟫ +
        ⟪jointCbfPsi1 h (q s), ν s⟫) (Ici s) s := fun s hs ↦
    hasDerivWithinAt_jointAuxBarrier (hh.contDiffAt (x := q s))
      ((isJointProxyTrajectory_iff.mp hjp s hs).1.mono (Ici_subset_Ici.mpr hs))
      ((isJointProxyTrajectory_iff.mp hjp s hs).2.mono (Ici_subset_Ici.mpr hs))
  have hh_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun r ↦ h (q r))
      (⟪∇ h (q s), μ s + virtualTrackingError (ωHat s) (μ s) +
        velocityUncertainty (ω s) (ωHat s)⟫) (Ici s) s := fun s hs ↦
    hasDerivWithinAt_comp_gradient (hh.contDiffAt (x := q s))
      ((isJointProxyTrajectory_iff.mp hjp s hs).1.mono (Ici_subset_Ici.mpr hs))
  have hν_of_pos : ∀ s, 0 ≤ s → 0 < h (q s) →
      ν s ∈ jointCbfAdmissibleSet h D₁ L β lam γ (q s) (μ s) := fun s hs hhs ↦ by
    rw [hν_qp s hs]
    exact jointCbfQpControl_mem_admissible
      (hcond2 (q s) ((Dynamics.mem_safeSet_iff h (q s)).mpr hhs.le) (μ s))
  have hpos_h : ∀ t, 0 ≤ t → 0 < h (q t) := by
    intro t ht; by_contra hnot; push Not at hnot
    let S : Set ℝ := {s ∈ Icc 0 t | h (q s) ≤ 0}
    have hS_closed : IsClosed S :=
      (hh_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    let tstar := sInf S
    have htstar_mem : tstar ∈ S :=
      hS_closed.csInf_mem ⟨t, ⟨ht, le_rfl⟩, hnot⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
    have hlt_Ico : ∀ s ∈ Ico 0 tstar, 0 < h (q s) := fun s hs ↦ by
      by_contra hle
      exact (not_le_of_gt hs.2)
        (csInf_le ⟨0, fun _ hr ↦ hr.1.1⟩ ⟨⟨hs.1, hs.2.le.trans htstar_mem.1.2⟩, not_lt.mp hle⟩)
    have hbar_nn_Icc : ∀ s ∈ Icc 0 tstar, 0 ≤ jointAuxBarrier h D₁ L β lam (q s) (μ s) := by
      intro s hs
      have hneg := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := γ)
        (V := fun r ↦ -jointAuxBarrier h D₁ L β lam (q r) (μ r))
        (V' := fun r ↦ -(⟪jointAuxGradVec h β lam (q r) (μ r),
            μ r + virtualTrackingError (ωHat r) (μ r) + velocityUncertainty (ω r) (ωHat r)⟫ +
          ⟪jointCbfPsi1 h (q r), ν r⟫))
        (hbar_cont.neg.mono fun _ hr ↦ hr.1)
        (fun r hr ↦ (hbar_deriv r hr.1).neg)
        (fun r hr ↦ by
          have hineq := jointAuxBarrier_deriv_ge_neg_mul (he_bd r hr.1)
            (hν_of_pos r hr.1 (hlt_Ico r hr))
          linarith) hs
      have hexp0 :
          -jointAuxBarrier h D₁ L β lam (q 0) (μ 0) * Real.exp (-(γ * (s - 0))) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hbar0) (Real.exp_pos _).le
      linarith
    have hh_pos_Icc : ∀ s ∈ Icc 0 tstar, 0 < h (q s) :=
      fun s hs ↦ (ODE.pos_of_hasDerivWithinAt_ge_neg_mul (L := lam)
        (hh_cont.mono fun _ r ↦ r.1) hq0 (fun r hr ↦ hh_deriv r hr.1)
        (fun r hr ↦ by
          have hle := jointAuxBarrier_le_inner_add_lam_mul (h := h) (lam := lam) hβ (he_bd r hr.1)
            (q := q r) (μ := μ r)
          rw [← add_assoc] at hle
          linarith [hbar_nn_Icc r (Ico_subset_Icc_self hr)]) s hs).2
    linarith [hh_pos_Icc tstar ⟨htstar_mem.1.1, le_rfl⟩, htstar_mem.2]
  have hbar_nn : ∀ t, 0 ≤ t → 0 ≤ jointAuxBarrier h D₁ L β lam (q t) (μ t) := fun t ht ↦ by
    have hneg := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := γ)
      (V := fun r ↦ -jointAuxBarrier h D₁ L β lam (q r) (μ r))
      (V' := fun r ↦ -(⟪jointAuxGradVec h β lam (q r) (μ r),
          μ r + virtualTrackingError (ωHat r) (μ r) + velocityUncertainty (ω r) (ωHat r)⟫ +
        ⟪jointCbfPsi1 h (q r), ν r⟫))
      (hbar_cont.mono Icc_subset_Ici_self).neg
      (fun r hr ↦ (hbar_deriv r hr.1).neg)
      (fun r hr ↦ by
        have hineq := jointAuxBarrier_deriv_ge_neg_mul (he_bd r hr.1)
          (hν_of_pos r hr.1 (hpos_h r hr.1))
        linarith) ⟨ht, le_rfl⟩
    have hexp0 : -jointAuxBarrier h D₁ L β lam (q 0) (μ 0) * Real.exp (-(γ * (t - 0))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hbar0) (Real.exp_pos _).le
    linarith
  refine ⟨isSafeTrajectory_iff.mpr fun t ht ↦ (hpos_h t ht).le,
    fun t ht ↦ ⟨hpos_h t ht, hbar_nn t ht⟩, fun t ht ↦ ?_⟩
  simpa only [virtualTrackingError_apply] using hblf t ht

/-- Strict interior version of `theorem_joint_cbf_qp_closed_loop` when
`0 < jointAuxBarrier h D₁ L β lam (q 0) (μ 0)`. -/
theorem theorem_joint_cbf_qp_strict_closed_loop {n : ℕ}
    {sys : EulerLagrangeDynamics n} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {q ω ωHat μ τ τd ξDot ν νd : ℝ → EuclideanSpace ℝ (Fin n)} {θHat₁ θHat₂ : ℝ → ℝ}
    {L k₁ ε ε₁ ε₂ γθ D₀ D₁ D₂ lam₁ lam₂ ζc ζg lam γ β : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hγθ : 0 < γθ)
    (hk₁ : blfDampingSum ε ε₁ ε₂ / L ^ 2 < k₁) (hβ : 0 < β)
    (hh : ContDiff ℝ 2 h) (hq0 : 0 < h (q 0))
    (hbar0 : 0 < jointAuxBarrier h D₁ L β lam (q 0) (μ 0))
    (hcond2 : ∀ q0 ∈ Dynamics.safeSet h, ∀ μ0,
      (jointCbfAdmissibleSet h D₁ L β lam γ q0 μ0).Nonempty)
    (hτd : IsBoundedDisturbance τd D₀)
    (hξ : IsBoundedVelocityNoise (fun s ↦ velocityUncertainty (ω s) (ωHat s)) ξDot D₁ D₂)
    (hM : IsUniformlyPosDefInertia sys.inertia lam₁ lam₂)
    (hCG : IsBoundedCoriolisGravity sys.coriolis sys.gravity ζc ζg)
    (hel : IsEulerLagrangeTrajectory sys q ω τ τd)
    (hμ : ∀ t, 0 ≤ t → HasDerivWithinAt μ (ν t) (Ici 0) t)
    (hν_qp : ∀ t, 0 ≤ t → ν t = jointCbfQpControl h D₁ L β lam γ (q t) (μ t) (νd t))
    (hadapt : IsAdaptiveThetaLaw L γθ D₁ (fun s ↦ virtualTrackingError (ωHat s) (μ s))
      ωHat θHat₁ θHat₂)
    (hτ : ∀ t, 0 ≤ t → τ t = adaptiveBlfTorque lam₂ k₁ ε ε₁ ε₂ (θHat₁ t) (θHat₂ t)
      (blfRegressor (ωHat t) D₁) (virtualTrackingError (ωHat t) (μ t)) (ν t))
    (hθ₁0 : 0 < θHat₁ 0) (hθ₂0 : 0 < θHat₂ 0)
    (heq0 : ‖virtualTrackingError (ωHat 0) (μ 0)‖ < L) :
    IsSafeTrajectory h q ∧
      (∀ t, 0 ≤ t → 0 < h (q t) ∧ 0 < jointAuxBarrier h D₁ L β lam (q t) (μ t)) ∧
      (∀ t, 0 ≤ t → ‖ωHat t - μ t‖ < L) := by
  have hcl := theorem_joint_cbf_qp_closed_loop hL hε hε₁ hε₂ hγθ hk₁ hβ hh hq0 hbar0.le hcond2
    hτd hξ hM hCG hel hμ hν_qp hadapt hτ hθ₁0 hθ₂0 heq0
  have hξ' := isBoundedVelocityNoise_iff.mp hξ
  obtain ⟨hjp, _⟩ := (isEulerLagrangeTrajectory_iff_jointProxy_and_virtualTracking sys
    (fun t ht ↦ (hξ'.2.2 t ht).1)).mp ⟨hel, hμ⟩
  have hq_cont : ContinuousOn q (Ici 0) :=
    continuousOn_Ici_of_hasDerivWithinAt fun t ht ↦ (isJointProxyTrajectory_iff.mp hjp t ht).1
  have hμ_cont : ContinuousOn μ (Ici 0) :=
    continuousOn_Ici_of_hasDerivWithinAt fun t ht ↦ (isJointProxyTrajectory_iff.mp hjp t ht).2
  have hbar_cont := continuousOn_jointAuxBarrier (D₁ := D₁) (L := L) (β := β) (lam := lam)
    hh hq_cont hμ_cont
  have hpos_bar : ∀ t, 0 ≤ t → 0 < jointAuxBarrier h D₁ L β lam (q t) (μ t) := fun t ht ↦
    (ODE.pos_of_hasDerivWithinAt_ge_neg_mul (L := γ)
      (hbar_cont.mono Icc_subset_Ici_self) hbar0
      (fun r hr ↦ hasDerivWithinAt_jointAuxBarrier (hh.contDiffAt (x := q r))
        ((isJointProxyTrajectory_iff.mp hjp r hr.1).1.mono (Ici_subset_Ici.mpr hr.1))
        ((isJointProxyTrajectory_iff.mp hjp r hr.1).2.mono (Ici_subset_Ici.mpr hr.1)))
      (fun r hr ↦ by
        have he_r : ‖virtualTrackingError (ωHat r) (μ r) +
            velocityUncertainty (ω r) (ωHat r)‖ ≤ D₁ + L := by
          have heq_r : ‖virtualTrackingError (ωHat r) (μ r)‖ < L := by
            simpa only [virtualTrackingError_apply] using hcl.2.2 r hr.1
          exact (norm_add_le _ _).trans (by linarith [(hξ'.2.2 r hr.1).2.1])
        have hν_r : ν r ∈ jointCbfAdmissibleSet h D₁ L β lam γ (q r) (μ r) := by
          rw [hν_qp r hr.1]
          exact jointCbfQpControl_mem_admissible
            (hcond2 (q r) ((Dynamics.mem_safeSet_iff h (q r)).mpr (hcl.2.1 r hr.1).1.le) (μ r))
        exact jointAuxBarrier_deriv_ge_neg_mul he_r hν_r) t ⟨ht, le_rfl⟩).2
  exact ⟨hcl.1, fun t ht ↦ ⟨(hcl.2.1 t ht).1, hpos_bar t ht⟩, hcl.2.2⟩

/-! ### Remarks 1–4 -/

/-- **Remarks 1 and 4**: initializing `μ 0 = ω̂ 0` gives `virtualTrackingError (ω̂ 0) (μ 0) = 0`,
so `‖virtualTrackingError (ω̂ 0) (μ 0)‖ < L` holds for every `L > 0`. -/
theorem remark_zero_initial_error {n : ℕ} {ωHat μ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hinit : μ 0 = ωHat 0) :
    ∀ L > (0 : ℝ), ‖virtualTrackingError (ωHat 0) (μ 0)‖ < L := fun L hL ↦ by
  simpa [hinit, virtualTrackingError_apply] using hL

private lemma hurwitz_companion_step {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (y : Fin 2 → ℝ) (d : ℝ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦
        match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => -α₁ | 1, 1 => -α₂
    let Q := ODE.planarHurwitzLyapunov A
    let Kd := (Q 0 0 ^ 2 + Q 1 0 ^ 2) / (α₁ * α₂)
    (A *ᵥ y + ![d, 0]) ⬝ᵥ (Q *ᵥ y) + y ⬝ᵥ (Q *ᵥ (A *ᵥ y + ![d, 0])) ≤
      -(α₁ * α₂) * (y 0 ^ 2 + y 1 ^ 2) + Kd * d ^ 2 := by
  intro A Q Kd
  have hQ01 : Q 0 1 = Q 1 0 := congrFun (congrFun (ODE.planarHurwitzLyapunov_transpose A) 1) 0
  have hlyap : (A *ᵥ y) ⬝ᵥ (Q *ᵥ y) + y ⬝ᵥ (Q *ᵥ (A *ᵥ y)) =
      -2 * α₁ * α₂ * (y 0 ^ 2 + y 1 ^ 2) := by
    have hbil : (A *ᵥ y) ⬝ᵥ (Q *ᵥ y) + y ⬝ᵥ (Q *ᵥ (A *ᵥ y)) =
        y ⬝ᵥ ((Q * A + Aᵀ * Q) *ᵥ y) := by
      simp [dotProduct, mulVec, Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [hbil, show Q = ODE.planarHurwitzLyapunov A from rfl,
      ODE.planarHurwitzLyapunov_mul_add_transpose_mul A]
    simp [A, Matrix.det_fin_two, Matrix.trace_fin_two, dotProduct, mulVec, Fin.sum_univ_two]; ring
  have hpert : ![d, 0] ⬝ᵥ (Q *ᵥ y) + y ⬝ᵥ (Q *ᵥ ![d, 0]) =
      2 * (Q 0 0 * y 0 + Q 1 0 * y 1) * d := by
    simp [dotProduct, mulVec, Fin.sum_univ_two, hQ01]; ring
  have hsplit : (A *ᵥ y + ![d, 0]) ⬝ᵥ (Q *ᵥ y) + y ⬝ᵥ (Q *ᵥ (A *ᵥ y + ![d, 0])) =
      ((A *ᵥ y) ⬝ᵥ (Q *ᵥ y) + y ⬝ᵥ (Q *ᵥ (A *ᵥ y))) +
        (![d, 0] ⬝ᵥ (Q *ᵥ y) + y ⬝ᵥ (Q *ᵥ ![d, 0])) := by
    simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add]; ring
  have hr : 0 < α₁ * α₂ := mul_pos hα₁ hα₂
  have hdiff : (α₁ * α₂) * (y 0 ^ 2 + y 1 ^ 2) + Kd * d ^ 2 -
        2 * (Q 0 0 * y 0 + Q 1 0 * y 1) * d =
      ((α₁ * α₂ * y 0 - Q 0 0 * d) ^ 2 + (α₁ * α₂ * y 1 - Q 1 0 * d) ^ 2) / (α₁ * α₂) := by
    dsimp [Kd]; field_simp [hr.ne']; ring
  have hquad : 2 * (Q 0 0 * y 0 + Q 1 0 * y 1) * d ≤
      (α₁ * α₂) * (y 0 ^ 2 + y 1 ^ 2) + Kd * d ^ 2 :=
    sub_nonneg.mp (by rw [hdiff]; positivity)
  rw [hsplit, hlyap, hpert]; linarith

/-- **Remark 2 (repaired)**: Under the nominal tracking law
`ν = -α₁ • (q - qd) - α₂ • (μ - qdDot) + qdDDot` with arbitrary `α₁, α₂ > 0`, both tracking
errors `q - qd` and `μ - qdDot` are uniformly ultimately bounded. Uses `ODE.planarHurwitzLyapunov`
on each coordinate pair `(q i - qd i, μ i - qdDot i)`. -/
theorem remark2_hurwitz_nominal_uub {n : ℕ}
    {q μ eq ξ ν qd qdDot qdDDot : ℝ → EuclideanSpace ℝ (Fin n)} {D₁ L α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hproxy : IsJointProxyTrajectory q μ eq ξ ν)
    (hqd : ∀ t, 0 ≤ t →
      HasDerivWithinAt qd (qdDot t) (Ici 0) t ∧ HasDerivWithinAt qdDot (qdDDot t) (Ici 0) t)
    (hν : ∀ t, 0 ≤ t → ν t = -α₁ • (q t - qd t) - α₂ • (μ t - qdDot t) + qdDDot t)
    (heq : ∀ t, 0 ≤ t → ‖eq t‖ < L) (hξ : ∀ t, 0 ≤ t → ‖ξ t‖ ≤ D₁) :
    IsUniformlyUltimatelyBounded (fun t ↦ q t - qd t) ∧
      IsUniformlyUltimatelyBounded (fun t ↦ μ t - qdDot t) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦
      match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => -α₁ | 1, 1 => -α₂
  let Q := ODE.planarHurwitzLyapunov A
  let C : ℝ := A.det + (Aᵀ * A).trace
  have hAdet : A.det = α₁ := by simp [A, Matrix.det_fin_two]
  have hC_pos : 0 < C := by
    have hAtrF : (Aᵀ * A).trace = 1 + α₁ ^ 2 + α₂ ^ 2 := by
      rw [ODE.trace_transpose_mul_self_finTwo]; simp [A]
    dsimp [C]; rw [hAdet, hAtrF]; positivity
  let Eq : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ q t - qd t
  let Eμ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ μ t - qdDot t
  let y : Fin n → ℝ → Fin 2 → ℝ := fun i t j ↦ match j with | 0 => Eq t i | 1 => Eμ t i
  let V : ℝ → ℝ := fun t ↦ ∑ i : Fin n, y i t ⬝ᵥ (Q *ᵥ y i t)
  have hEq_d : ∀ t, 0 ≤ t → HasDerivWithinAt Eq (Eμ t + (eq t + ξ t)) (Ici 0) t := fun t ht ↦ by
    refine ((isJointProxyTrajectory_iff.mp hproxy t ht).1.sub (hqd t ht).1).congr_deriv ?_
    dsimp [Eμ]; abel
  have hEμ_d : ∀ t, 0 ≤ t → HasDerivWithinAt Eμ (-α₁ • Eq t - α₂ • Eμ t) (Ici 0) t :=
    fun t ht ↦ by
      refine ((isJointProxyTrajectory_iff.mp hproxy t ht).2.sub (hqd t ht).2).congr_deriv ?_
      rw [hν t ht]; dsimp [Eq, Eμ]; abel
  have hy_d : ∀ i t, 0 ≤ t →
      HasDerivWithinAt (y i) (A *ᵥ y i t + ![eq t i + ξ t i, 0]) (Ici t) t := by
    intro i t ht; rw [hasDerivWithinAt_pi]; intro j
    have h0 := (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivWithinAt t
      ((hEq_d t ht).mono (Ici_subset_Ici.mpr ht))
    have h1 := (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivWithinAt t
      ((hEμ_d t ht).mono (Ici_subset_Ici.mpr ht))
    fin_cases j
    · refine h0.congr_deriv ?_
      simp [A, y, mulVec, dotProduct, Fin.sum_univ_two, PiLp.add_apply]
    · refine h1.congr_deriv ?_
      simp [A, y, mulVec, dotProduct, Fin.sum_univ_two, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul]; ring
  have hV_cont : ContinuousOn V (Ici 0) := by
    have hEq_c := continuousOn_Ici_of_hasDerivWithinAt hEq_d
    have hEμ_c := continuousOn_Ici_of_hasDerivWithinAt hEμ_d
    refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
    have hy0 := (EuclideanSpace.proj i).continuous.comp_continuousOn hEq_c
    have hy1 := (EuclideanSpace.proj i).continuous.comp_continuousOn hEμ_c
    rw [show (fun t ↦ y i t ⬝ᵥ (Q *ᵥ y i t)) = fun t ↦
        Eq t i * (Q 0 0 * Eq t i + Q 0 1 * Eμ t i) +
          Eμ t i * (Q 1 0 * Eq t i + Q 1 1 * Eμ t i) by
      ext t; simp [dotProduct, mulVec, Fin.sum_univ_two, y]]
    exact (hy0.mul ((continuousOn_const.mul hy0).add (continuousOn_const.mul hy1))).add
      (hy1.mul ((continuousOn_const.mul hy0).add (continuousOn_const.mul hy1)))
  let Kd : ℝ := (Q 0 0 ^ 2 + Q 1 0 ^ 2) / (α₁ * α₂)
  let V' : ℝ → ℝ := fun t ↦ ∑ i : Fin n,
    ((A *ᵥ y i t + ![eq t i + ξ t i, 0]) ⬝ᵥ (Q *ᵥ y i t) +
      y i t ⬝ᵥ (Q *ᵥ (A *ᵥ y i t + ![eq t i + ξ t i, 0])))
  have hV_d : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' t) (Ici t) t := fun t ht ↦ by
    have hsum := HasDerivWithinAt.sum (u := Finset.univ)
      (A := fun i r ↦ y i r ⬝ᵥ (Q *ᵥ y i r))
      fun i _ ↦ ODE.hasDerivWithinAt_dotProduct_mulVec_finTwo Q (hy_d i t ht)
    rwa [show (∑ i : Fin n, fun r ↦ y i r ⬝ᵥ (Q *ᵥ y i r)) = V from by
      ext r; simp only [V, Finset.sum_apply]] at hsum
  have hsum_sq : ∀ t, ∑ i : Fin n, (y i t 0 ^ 2 + y i t 1 ^ 2) = ‖Eq t‖ ^ 2 + ‖Eμ t‖ ^ 2 :=
    fun t ↦ by simp [y, Finset.sum_add_distrib, EuclideanSpace.real_norm_sq_eq]
  have hV_low : ∀ t, α₁ * (‖Eq t‖ ^ 2 + ‖Eμ t‖ ^ 2) ≤ V t := fun t ↦ by
    rw [← hsum_sq t, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa only [hAdet] using ODE.planarHurwitzLyapunov_quadForm_lower A (y i t)
  have hV_up : ∀ t, V t ≤ C * (‖Eq t‖ ^ 2 + ‖Eμ t‖ ^ 2) := fun t ↦ by
    rw [← hsum_sq t, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ ODE.planarHurwitzLyapunov_quadForm_upper A (y i t)
  have hV'_le : ∀ t ∈ Ici (0 : ℝ), V' t ≤ -((α₁ * α₂) / C) * V t + Kd * (D₁ + L) ^ 2 := by
    intro t ht
    have he_bd : ‖eq t + ξ t‖ ≤ D₁ + L :=
      (norm_add_le (eq t) (ξ t)).trans (by linarith [heq t ht, hξ t ht])
    have he_sq : ∑ i : Fin n, (eq t i + ξ t i) ^ 2 ≤ (D₁ + L) ^ 2 := by
      rw [show ∑ i : Fin n, (eq t i + ξ t i) ^ 2 = ‖eq t + ξ t‖ ^ 2 from by
        rw [EuclideanSpace.real_norm_sq_eq]; simp [PiLp.add_apply]]
      exact sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans he_bd) |>.mpr he_bd
    have hV'_sum : V' t ≤ -(α₁ * α₂) * (‖Eq t‖ ^ 2 + ‖Eμ t‖ ^ 2) + Kd * (D₁ + L) ^ 2 := by
      calc V' t ≤ ∑ i : Fin n, (-(α₁ * α₂) * (y i t 0 ^ 2 + y i t 1 ^ 2) +
            Kd * (eq t i + ξ t i) ^ 2) := Finset.sum_le_sum fun i _ ↦
              hurwitz_companion_step hα₁ hα₂ (y i t) (eq t i + ξ t i)
        _ = -(α₁ * α₂) * (‖Eq t‖ ^ 2 + ‖Eμ t‖ ^ 2) + Kd * ∑ i : Fin n, (eq t i + ξ t i) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_sq t]
        _ ≤ -(α₁ * α₂) * (‖Eq t‖ ^ 2 + ‖Eμ t‖ ^ 2) + Kd * (D₁ + L) ^ 2 := by
            have hKd_nn : 0 ≤ Kd := by dsimp [Kd]; positivity
            linarith [mul_le_mul_of_nonneg_left he_sq hKd_nn]
    have hV_div : V t / C ≤ ‖Eq t‖ ^ 2 + ‖Eμ t‖ ^ 2 :=
      (div_le_iff₀ hC_pos).mpr (by rw [mul_comm]; exact hV_up t)
    linarith [mul_le_mul_of_nonpos_left hV_div (by nlinarith : -(α₁ * α₂) ≤ 0),
      show -(α₁ * α₂) * (V t / C) = -((α₁ * α₂) / C) * V t from by ring]
  let μRate : ℝ := (α₁ * α₂) / C
  let Rsq : ℝ := (Kd * (D₁ + L) ^ 2 / μRate + 1) / α₁
  have hμRate_pos : 0 < μRate := div_pos (mul_pos hα₁ hα₂) hC_pos
  have hB_pos : 0 < Real.sqrt Rsq := Real.sqrt_pos.mpr (by dsimp [Rsq, Kd]; positivity)
  let T : ℝ := max 0 (Real.log (V 0) / μRate)
  have hT_nn : 0 ≤ T := le_max_left _ _
  have hbound_all : ∀ t, T ≤ t → ‖Eq t‖ ≤ Real.sqrt Rsq ∧ ‖Eμ t‖ ≤ Real.sqrt Rsq := by
    intro t ht
    have hVt := ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg hμRate_pos hV_cont hV_d hV'_le
      (hT_nn.trans ht)
    have hV0_nn : 0 ≤ V 0 := (hV_low 0).trans' (by positivity)
    have hV0_exp : V 0 * Real.exp (-μRate * t) ≤ 1 := by
      rcases hV0_nn.eq_or_lt with h0 | hpos
      · simp [← h0]
      · have hmul : Real.log (V 0) ≤ μRate * t := by
          have := (div_le_iff₀ hμRate_pos).mp ((le_max_right _ _).trans ht)
          linarith
        calc V 0 * Real.exp (-μRate * t) ≤ V 0 * Real.exp (-Real.log (V 0)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hpos.le
          _ = 1 := by rw [Real.exp_neg, Real.exp_log hpos, mul_inv_cancel₀ hpos.ne']
    have hk_nn : 0 ≤ Kd * (D₁ + L) ^ 2 / μRate := by dsimp [Kd]; positivity
    have hVt_le : V t ≤ Kd * (D₁ + L) ^ 2 / μRate + 1 := by nlinarith [Real.exp_pos (-μRate * t)]
    have hsq_sum : ‖Eq t‖ ^ 2 + ‖Eμ t‖ ^ 2 ≤ Rsq :=
      (le_div_iff₀ hα₁).mpr (by linarith [(hV_low t).trans hVt_le])
    exact ⟨by simpa only [Real.sqrt_sq (norm_nonneg _)] using
        Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖Eμ t‖] : ‖Eq t‖ ^ 2 ≤ Rsq),
      by simpa only [Real.sqrt_sq (norm_nonneg _)] using
        Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖Eq t‖] : ‖Eμ t‖ ^ 2 ≤ Rsq)⟩
  exact ⟨isUniformlyUltimatelyBounded_iff.mpr ⟨_, hB_pos, T, hT_nn, fun t ht ↦
      (hbound_all t ht).1⟩,
    isUniformlyUltimatelyBounded_iff.mpr ⟨_, hB_pos, T, hT_nn, fun t ht ↦
      (hbound_all t ht).2⟩⟩

/-- **Remark 3 (finite zero set)**: if `0 < h q0` and the zeros of `Ψ₁ = ∇ h` inside `safeSet h`
lie in a finite set `S` on which `0 < h q*` and `Hess h(q*) ≻ a I` for some `a > 0`, then there
exist `γ, β, lam > 0` fulfilling both Condition `(i)` at `(q0, μ0)` and Condition `(ii)` on all
of `safeSet h`. -/
theorem remark3_finite_zeros_feasible {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {h : E → ℝ} {q0 μ0 : E} {S : Set E} {D₁ L : ℝ}
    (hq0 : 0 < h q0) (hS_fin : S.Finite)
    (hzeros : {q ∈ Dynamics.safeSet h | jointCbfPsi1 h q = 0} ⊆ S)
    (hS_cond : ∀ qstar ∈ S, 0 < h qstar ∧
      ∃ a > (0 : ℝ), ∀ v : E, a * ‖v‖ ^ 2 ≤ ⟪v, TauCeti.hessianOperator h qstar v⟫) :
    ∃ γ > (0 : ℝ), ∃ β > (0 : ℝ), ∃ lam > (0 : ℝ),
      0 ≤ jointAuxBarrier h D₁ L β lam q0 μ0 ∧
      ∀ q ∈ Dynamics.safeSet h, ∀ μ : E,
        (jointCbfAdmissibleSet h D₁ L β lam γ q μ).Nonempty := by
  classical
  let F : Finset E := hS_fin.toFinset
  have hmem_F : ∀ qstar, qstar ∈ F ↔ qstar ∈ S := fun _ ↦ hS_fin.mem_toFinset
  choose a_fn ha_pos ha_hess using fun qstar (hq : qstar ∈ F) ↦
    (hS_cond qstar ((hmem_F qstar).mp hq)).2
  let Dsum : ℝ := (D₁ + L) ^ 2 / 2
  let lam0 : ℝ := (|⟪∇ h q0, μ0⟫| + ‖∇ h q0‖ ^ 2 / 2 + Dsum) / h q0
  let lam : ℝ := max 1 (lam0 + F.sum fun qstar ↦ (Dsum + 1) / h qstar)
  let γ : ℝ := 1 + F.attach.sum fun qstar ↦
    ‖TauCeti.hessianOperator h qstar.1‖ ^ 2 * (D₁ + L) ^ 2 / (4 * a_fn qstar.1 qstar.2)
  have hlam_pos : 0 < lam := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hF_sum_nn : 0 ≤ F.sum fun qstar ↦ (Dsum + 1) / h qstar :=
    Finset.sum_nonneg fun qstar hq ↦
      div_nonneg (by dsimp [Dsum]; positivity) (hS_cond qstar ((hmem_F qstar).mp hq)).1.le
  have hγ_pos : 0 < γ := by
    have hγ_nn : 0 ≤ F.attach.sum fun qstar ↦
        ‖TauCeti.hessianOperator h qstar.1‖ ^ 2 * (D₁ + L) ^ 2 / (4 * a_fn qstar.1 qstar.2) :=
      Finset.sum_nonneg fun qstar _ ↦
        div_nonneg (by positivity) (by linarith [ha_pos qstar.1 qstar.2])
    dsimp [γ]; linarith
  refine ⟨γ, hγ_pos, 1, one_pos, lam, hlam_pos, ?_, ?_⟩
  · have hlam0_le : lam0 ≤ lam := (le_add_of_nonneg_right hF_sum_nn).trans (le_max_right _ _)
    have hid : lam0 * h q0 = |⟪∇ h q0, μ0⟫| + ‖∇ h q0‖ ^ 2 / 2 + Dsum := by
      dsimp [lam0]; field_simp [hq0.ne']
    have hmul : |⟪∇ h q0, μ0⟫| + ‖∇ h q0‖ ^ 2 / 2 + Dsum ≤ lam * h q0 := by
      linarith [mul_le_mul_of_nonneg_right hlam0_le hq0.le]
    rw [jointAuxBarrier_apply]; dsimp [Dsum] at hmul ⊢; linarith [neg_abs_le ⟪∇ h q0, μ0⟫]
  · intro q hq μ
    by_cases hψ : jointCbfPsi1 h q = 0
    · have hq_F : q ∈ F := (hmem_F q).mpr (hzeros ⟨hq, hψ⟩)
      have hq_pos : 0 < h q := (hS_cond q ((hmem_F q).mp hq_F)).1
      have hq_sum_le : (Dsum + 1) / h q ≤ F.sum fun qstar ↦ (Dsum + 1) / h qstar :=
        Finset.single_le_sum (f := fun qstar ↦ (Dsum + 1) / h qstar)
          (fun qstar hqs ↦ div_nonneg (by dsimp [Dsum]; positivity)
            (hS_cond qstar ((hmem_F qstar).mp hqs)).1.le) hq_F
      have hlam_ge : (Dsum + 1) / h q ≤ lam :=
        (hq_sum_le.trans (le_add_of_nonneg_left (by dsimp [lam0, Dsum]; positivity))).trans
          (le_max_right _ _)
      have hgrad0 : ∇ h q = 0 := by simpa [jointCbfPsi1_apply] using hψ
      have hbar_ge1 : 1 ≤ jointAuxBarrier h D₁ L 1 lam q μ := by
        have hmul : Dsum + 1 ≤ lam * h q := (div_le_iff₀ hq_pos).mp hlam_ge
        rw [jointAuxBarrier_apply, hgrad0]
        simp only [inner_zero_left, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, mul_zero, sub_zero, zero_sub]
        dsimp [Dsum] at hmul ⊢; linarith
      let Hq := TauCeti.hessianOperator h q
      have hγ_ge : ‖Hq‖ ^ 2 * (D₁ + L) ^ 2 / (4 * a_fn q hq_F) ≤ γ := by
        have hs := Finset.single_le_sum (f := fun qstar : {x // x ∈ F} ↦
            ‖TauCeti.hessianOperator h qstar.1‖ ^ 2 * (D₁ + L) ^ 2 / (4 * a_fn qstar.1 qstar.2))
          (fun qstar _ ↦ div_nonneg (by positivity) (by linarith [ha_pos qstar.1 qstar.2]))
          (Finset.mem_attach F ⟨q, hq_F⟩)
        dsimp [γ, Hq]; linarith
      have haq_pos : 0 < a_fn q hq_F := ha_pos q hq_F
      have hquad_pos : 0 ≤ a_fn q hq_F * ‖μ‖ ^ 2 - ‖Hq‖ * |D₁ + L| * ‖μ‖ +
          ‖Hq‖ ^ 2 * (D₁ + L) ^ 2 / (4 * a_fn q hq_F) := by
        have hid : a_fn q hq_F * ‖μ‖ ^ 2 - ‖Hq‖ * |D₁ + L| * ‖μ‖ +
              ‖Hq‖ ^ 2 * (D₁ + L) ^ 2 / (4 * a_fn q hq_F) =
            (2 * a_fn q hq_F * ‖μ‖ - ‖Hq‖ * |D₁ + L|) ^ 2 / (4 * a_fn q hq_F) := by
          rw [← sq_abs (D₁ + L)]; field_simp [haq_pos.ne']; ring
        rw [hid]; exact div_nonneg (sq_nonneg _) (by positivity)
      have hnorm_Hq : ‖Hq μ‖ * (D₁ + L) ≤ ‖Hq‖ * |D₁ + L| * ‖μ‖ := by
        calc ‖Hq μ‖ * (D₁ + L) ≤ ‖Hq μ‖ * |D₁ + L| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (norm_nonneg _)
          _ ≤ (‖Hq‖ * ‖μ‖) * |D₁ + L| :=
              mul_le_mul_of_nonneg_right (Hq.le_opNorm μ) (abs_nonneg _)
          _ = ‖Hq‖ * |D₁ + L| * ‖μ‖ := by ring
      have hM_eq : jointAuxGradVec h 1 lam q μ = Hq μ := by
        rw [jointAuxGradVec_apply, hgrad0]; simp [Hq]
      have hsym_μ : ⟪Hq μ, μ⟫ = ⟪μ, Hq μ⟫ := real_inner_comm _ _
      refine ⟨0, ?_⟩
      rw [mem_jointCbfAdmissibleSet_iff, hψ, inner_zero_left, add_zero, jointCbfPsi0_apply,
        hM_eq, hsym_μ]
      linarith [ha_hess q hq_F μ, hγ_ge.trans (le_mul_of_one_le_right hγ_pos.le hbar_ge1)]
    · refine ⟨(-jointCbfPsi0 h D₁ L 1 lam γ q μ / ‖jointCbfPsi1 h q‖ ^ 2) • jointCbfPsi1 h q, ?_⟩
      rw [mem_jointCbfAdmissibleSet_iff, inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hψ))]
      linarith

/-- **Remark 3 (unique zero)**: specialization of `remark3_finite_zeros_feasible` when `Ψ₁ = ∇ h`
has a unique zero `qstar` in `safeSet h` satisfying `0 < h qstar` and `Hess h(qstar) ≻ a I`. -/
theorem remark3_unique_zero_feasible {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {h : E → ℝ} {q0 μ0 qstar : E} {D₁ L a : ℝ}
    (hq0 : 0 < h q0) (huniq : {q ∈ Dynamics.safeSet h | jointCbfPsi1 h q = 0} = {qstar})
    (ha : 0 < a) (hhess : ∀ v : E, a * ‖v‖ ^ 2 ≤ ⟪v, TauCeti.hessianOperator h qstar v⟫)
    (hpos : 0 < h qstar) :
    ∃ γ > (0 : ℝ), ∃ β > (0 : ℝ), ∃ lam > (0 : ℝ),
      0 ≤ jointAuxBarrier h D₁ L β lam q0 μ0 ∧
      ∀ q ∈ Dynamics.safeSet h, ∀ μ : E,
        (jointCbfAdmissibleSet h D₁ L β lam γ q μ).Nonempty :=
  remark3_finite_zeros_feasible hq0 (Set.finite_singleton qstar)
    (by rw [huniq]) (fun q hq ↦ by rw [Set.mem_singleton_iff.mp hq]; exact ⟨hpos, a, ha, hhess⟩)

end Papers.arxiv_2309_04839
