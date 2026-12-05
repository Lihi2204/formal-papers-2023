module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto de A. Capistrano-Filho, Boumediène
   Chentouf, Victor H. Gonzalez Martinez, Juan Ricardo Muñoz, "On the boundary stabilization of
   the KdV-KdV system with time-dependent delay", arXiv:2305.15532 (arXiv:2305.15532v1),
   https://arxiv.org/abs/2305.15532, DOI: https://doi.org/10.1016/j.nonrwa2024.104122. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2305.15532/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2305_15532.Spaces

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Core Predicates, Boundary Dissipation Matrices, and Operators for the KdV--KdV System

This module formalizes the standing delay and feedback-gain conditions, the boundary dissipation
matrices $\Phi_{\alpha,\beta}$ and $\Psi_{\mu_1,\mu_2}$, the dissipative shift rate $\kappa(t)$,
and the unbounded spatial-delay operators $A(t)$ and $\hat{A}$ from Capistrano-Filho, Chentouf,
Gonzalez Martinez, and Muñoz (`arXiv:2305.15532v1`). The underlying function and Sobolev spaces are
imported and re-exported from `Papers.«arxiv-2305.15532».Spaces`.

## Main declarations

* `IsAdmissibleDelay`, `isAdmissibleDelay_const`: admissibility of a time-varying delay $\tau$
  satisfying bounds $0 < \tau(0) \le \tau(t) \le M$, $\dot\tau(t) \le d < 1$, $C^1$ regularity on
  $[0, \infty)$, and $W^{2,\infty}(0, T)$ regularity for all $T > 0$.
* `IsFeedbackGain`, `isFeedbackGain_iff_alpha_gt`: the feedback-gain constraint
  $(2\alpha - |\beta|)(1 - d) > |\beta|$ for $0 \le d < 1$.
* `phiMatrixAt`, `phiMatrix`, `quadForm2`, `phiGap`, `quadForm2_phiMatrix_nonpos`,
  `det_phiMatrix_pos`, `exists_coercive_phiMatrix`: the boundary dissipation matrix
  $\Phi_{\alpha,\beta}$ and its negative (semi)definiteness.
* `psiMatrix`, `exists_mu_quadForm2_psiMatrix_nonpos`: the Lyapunov boundary matrix
  $\Psi_{\mu_1,\mu_2}$ and existence of small $\mu_1, \mu_2 > 0$ with $\max(\mu_1 L, \mu_2) < 1$
  making $\Psi_{\mu_1,\mu_2}$ negative semidefinite.
* `kappaRate`: the dissipative shift rate $\kappa(t) = \sqrt{\dot\tau(t)^2 + 1} / (2 \tau(t))$.
* `delayTransportMulL`, `kdvDelayOp`, `kdvDelayOp_domain_eq`: the unbounded delay operator $A(t)$
  and time-independence of its domain $D(A(t)) = D(A(0))$.
* `kdvDampedOp`: the undelayed damped KdV--KdV operator $\hat{A}$ on $X_0$.

## Source correspondence

* `KdV-KdV-Boundary-time-dep-delay.tex` (`arXiv:2305.15532v1`):
  * Delay conditions (`\label{eq:TauCond}`): `IsAdmissibleDelay`.
  * Feedback gain condition (`\label{eq:CCond}`): `IsFeedbackGain`, `isFeedbackGain_iff_alpha_gt`.
  * Operator $A(t)$ and domain $D(A(t))$ (`\label{eq:A}`, `\label{DAA}`): `kdvDelayOp`,
    `kdvDelayOp_domain_eq`.
  * Dissipativity rate $\kappa(t)$ and matrix $\Phi_{\alpha,\beta}$ (Section 2.1): `kappaRate`,
    `phiMatrixAt`, `phiMatrix`.
  * Undelayed operator $\hat{A}$ (Section 2.1): `kdvDampedOp`.
  * Lyapunov boundary matrix $\Psi_{\mu_1,\mu_2}$ (`\label{psi}`, Section 3): `psiMatrix`.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2305_15532

/-! ### Section 1: Delay and Feedback-Gain Conditions -/

/-- Admissibility condition for the time-dependent delay function `τ : ℝ → ℝ` with upper bound
`M > 0` and derivative upper bound `d ∈ [0, 1)`. -/
def IsAdmissibleDelay (M d : ℝ) (τ : ℝ → ℝ) : Prop :=
  0 < M ∧ 0 ≤ d ∧ d < 1 ∧ 0 < τ 0 ∧
    (∀ t : ℝ, 0 ≤ t → τ 0 ≤ τ t ∧ τ t ≤ M) ∧
    ContDiffOn ℝ 1 τ (Ici (0 : ℝ)) ∧
    (∀ t : ℝ, 0 ≤ t → derivWithin τ (Ici (0 : ℝ)) t ≤ d) ∧
    ∀ T : ℝ, 0 < T →
      ∃ w : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ ⊤ 2,
        TauCeti.Wkp.value 2 w =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] τ

/-- Definitional characterization of `IsAdmissibleDelay`. -/
theorem isAdmissibleDelay_def (M d : ℝ) (τ : ℝ → ℝ) :
    IsAdmissibleDelay M d τ ↔
      0 < M ∧ 0 ≤ d ∧ d < 1 ∧ 0 < τ 0 ∧
        (∀ t : ℝ, 0 ≤ t → τ 0 ≤ τ t ∧ τ t ≤ M) ∧
        ContDiffOn ℝ 1 τ (Ici (0 : ℝ)) ∧
        (∀ t : ℝ, 0 ≤ t → derivWithin τ (Ici (0 : ℝ)) t ≤ d) ∧
        ∀ T : ℝ, 0 < T →
          ∃ w : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ ⊤ 2,
            TauCeti.Wkp.value 2 w =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] τ := by
  rfl

namespace IsAdmissibleDelay

/-- Positivity of the delay upper bound `M`. -/
theorem M_pos {M d : ℝ} {τ : ℝ → ℝ} (h : IsAdmissibleDelay M d τ) : 0 < M := h.1

/-- Nonnegativity of the delay derivative bound `d`. -/
theorem d_nonneg {M d : ℝ} {τ : ℝ → ℝ} (h : IsAdmissibleDelay M d τ) : 0 ≤ d := h.2.1

/-- Strict upper bound `d < 1` on the delay derivative bound. -/
theorem d_lt_one {M d : ℝ} {τ : ℝ → ℝ} (h : IsAdmissibleDelay M d τ) : d < 1 := h.2.2.1

/-- Positivity of the initial delay `τ 0`. -/
theorem tau_zero_pos {M d : ℝ} {τ : ℝ → ℝ} (h : IsAdmissibleDelay M d τ) : 0 < τ 0 := h.2.2.2.1

/-- Uniform lower bound `τ 0 ≤ τ t` for `t ≥ 0`. -/
theorem tau_zero_le {M d : ℝ} {τ : ℝ → ℝ} (h : IsAdmissibleDelay M d τ) {t : ℝ} (ht : 0 ≤ t) :
    τ 0 ≤ τ t :=
  (h.2.2.2.2.1 t ht).1

/-- Positivity `0 < τ t` for all `t ≥ 0`. -/
theorem tau_pos {M d : ℝ} {τ : ℝ → ℝ} (h : IsAdmissibleDelay M d τ) {t : ℝ} (ht : 0 ≤ t) :
    0 < τ t :=
  lt_of_lt_of_le h.tau_zero_pos (h.tau_zero_le ht)

/-- Uniform upper bound `τ t ≤ M` for all `t ≥ 0`. -/
theorem tau_le_M {M d : ℝ} {τ : ℝ → ℝ} (h : IsAdmissibleDelay M d τ) {t : ℝ} (ht : 0 ≤ t) :
    τ t ≤ M :=
  (h.2.2.2.2.1 t ht).2

/-- `C¹` regularity of `τ` on `[0, ∞)`. -/
theorem contDiffOn {M d : ℝ} {τ : ℝ → ℝ} (h : IsAdmissibleDelay M d τ) :
    ContDiffOn ℝ 1 τ (Ici (0 : ℝ)) :=
  h.2.2.2.2.2.1

/-- Derivative bound `derivWithin τ [0, ∞) t ≤ d` for all `t ≥ 0`. -/
theorem derivWithin_le {M d : ℝ} {τ : ℝ → ℝ} (h : IsAdmissibleDelay M d τ) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin τ (Ici (0 : ℝ)) t ≤ d :=
  h.2.2.2.2.2.2.1 t ht

/-- Local `W^{2,∞}(0, T)` regularity of `τ` for every `T > 0`. -/
theorem exists_w2inf {M d : ℝ} {τ : ℝ → ℝ} (h : IsAdmissibleDelay M d τ) {T : ℝ} (hT : 0 < T) :
    ∃ w : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ ⊤ 2,
      TauCeti.Wkp.value 2 w =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] τ :=
  h.2.2.2.2.2.2.2 T hT

/-- Uniform positive lower bound `1 - d ≤ 1 - τ'(t) ρ` for `t ≥ 0` and `ρ ∈ [0, 1]`. -/
theorem one_sub_d_le_one_sub_derivWithin_mul {M d : ℝ} {τ : ℝ → ℝ} (h : IsAdmissibleDelay M d τ)
    {t ρ : ℝ} (ht : 0 ≤ t) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    1 - d ≤ 1 - derivWithin τ (Ici (0 : ℝ)) t * ρ := by
  have hd_le : derivWithin τ (Ici (0 : ℝ)) t ≤ d := h.derivWithin_le ht
  have hd_nn : 0 ≤ d := h.d_nonneg
  nlinarith

/-- Strict positivity `0 < 1 - τ'(t) ρ` for `t ≥ 0` and `ρ ∈ [0, 1]`. -/
theorem one_sub_derivWithin_mul_pos {M d : ℝ} {τ : ℝ → ℝ} (h : IsAdmissibleDelay M d τ)
    {t ρ : ℝ} (ht : 0 ≤ t) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    0 < 1 - derivWithin τ (Ici (0 : ℝ)) t * ρ := by
  have h1 := h.one_sub_d_le_one_sub_derivWithin_mul ht hρ0 hρ1
  linarith [h.d_lt_one]

end IsAdmissibleDelay

/-- Any positive constant delay `τ(t) = τ₀` with `0 < τ₀ ≤ M` and `0 ≤ d < 1` is admissible. -/
theorem isAdmissibleDelay_const {M d τ₀ : ℝ} (hτ₀ : 0 < τ₀) (hτM : τ₀ ≤ M)
    (hd0 : 0 ≤ d) (hd1 : d < 1) :
    IsAdmissibleDelay M d (fun _ ↦ τ₀) := by
  refine ⟨lt_of_lt_of_le hτ₀ hτM, hd0, hd1, hτ₀, fun _ _ ↦ ⟨le_rfl, hτM⟩, contDiffOn_const, ?_, ?_⟩
  · intro t _
    have hconst : derivWithin (fun _ : ℝ ↦ τ₀) (Ici (0 : ℝ)) t = 0 :=
      congrFun (derivWithin_const (Ici (0 : ℝ)) τ₀) t
    rw [hconst]
    exact hd0
  · intro T _
    have hcd : ContDiffOn ℝ 2 (fun _ : ℝ ↦ τ₀) (Ioo (0 : ℝ) T) := contDiffOn_const
    have h0 : MemLp (fun _ : ℝ ↦ τ₀) ⊤ (volume.restrict (Ioo (0 : ℝ) T)) := memLp_top_const τ₀
    have h1 : MemLp (deriv (fun _ : ℝ ↦ τ₀)) ⊤ (volume.restrict (Ioo (0 : ℝ) T)) := by
      have : deriv (fun _ : ℝ ↦ τ₀) = fun _ ↦ (0 : ℝ) := by ext; exact deriv_const _ _
      rw [this]
      exact memLp_top_const 0
    have h2 : MemLp (iteratedDeriv 2 (fun _ : ℝ ↦ τ₀)) ⊤ (volume.restrict (Ioo (0 : ℝ) T)) := by
      have : iteratedDeriv 2 (fun _ : ℝ ↦ τ₀) = fun _ ↦ (0 : ℝ) := by
        ext x
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        have h' : deriv (fun _ : ℝ ↦ τ₀) = fun _ ↦ (0 : ℝ) := by ext; exact deriv_const _ _
        rw [h', deriv_const]
      rw [this]
      exact memLp_top_const 0
    obtain ⟨w, hw, _, _⟩ := TauCeti.Wkp.exists_two_of_contDiffOn hcd h0 h1 h2
    exact ⟨w, hw⟩

/-- The feedback-gain condition `(2 α - |β|)(1 - d) > |β|` for `0 ≤ d < 1`. -/
def IsFeedbackGain (α β d : ℝ) : Prop :=
  0 ≤ d ∧ d < 1 ∧ |β| < (2 * α - |β|) * (1 - d)

/-- Definitional characterization of `IsFeedbackGain`. -/
theorem isFeedbackGain_def (α β d : ℝ) :
    IsFeedbackGain α β d ↔ 0 ≤ d ∧ d < 1 ∧ |β| < (2 * α - |β|) * (1 - d) := by
  rfl

/-- Equivalent explicit lower bound `(|β| / 2) * ((2 - d) / (1 - d)) < α` on the damping gain. -/
theorem isFeedbackGain_iff_alpha_gt (α β d : ℝ) :
    IsFeedbackGain α β d ↔ 0 ≤ d ∧ d < 1 ∧ (|β| / 2) * ((2 - d) / (1 - d)) < α := by
  constructor
  · rintro ⟨hd0, hd1, hgain⟩
    refine ⟨hd0, hd1, ?_⟩
    have h1d : 0 < 1 - d := sub_pos.mpr hd1
    have hmul : |β| * (2 - d) < 2 * α * (1 - d) := by linarith
    rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]
    linarith
  · rintro ⟨hd0, hd1, hα⟩
    refine ⟨hd0, hd1, ?_⟩
    have h1d : 0 < 1 - d := sub_pos.mpr hd1
    rw [div_mul_div_comm, div_lt_iff₀ (by positivity)] at hα
    linarith

namespace IsFeedbackGain

/-- Nonnegativity of `d` in `IsFeedbackGain`. -/
theorem d_nonneg {α β d : ℝ} (h : IsFeedbackGain α β d) : 0 ≤ d := h.1

/-- Strict bound `d < 1` in `IsFeedbackGain`. -/
theorem d_lt_one {α β d : ℝ} (h : IsFeedbackGain α β d) : d < 1 := h.2.1

/-- Strict inequality `|β| < (2 α - |β|)(1 - d)`. -/
theorem gain_gt {α β d : ℝ} (h : IsFeedbackGain α β d) : |β| < (2 * α - |β|) * (1 - d) := h.2.2

/-- Strict positivity `0 < α` of the damping gain under `IsFeedbackGain`. -/
theorem alpha_pos {α β d : ℝ} (h : IsFeedbackGain α β d) : 0 < α := by
  have h1d : 0 < 1 - d := sub_pos.mpr h.d_lt_one
  have habs : 0 ≤ |β| := abs_nonneg β
  nlinarith [h.gain_gt]

/-- Weak bound `|β| ≤ α` (strict whenever `β ≠ 0`) under `IsFeedbackGain`. -/
theorem abs_beta_le_alpha {α β d : ℝ} (h : IsFeedbackGain α β d) : |β| ≤ α := by
  have hd0 : 0 ≤ d := h.d_nonneg
  have h1d : 0 < 1 - d := sub_pos.mpr h.d_lt_one
  have habs : 0 ≤ |β| := abs_nonneg β
  nlinarith [h.gain_gt]

/-- Strict dominance `|β| < α` under `IsFeedbackGain` (holds for all `β`, since `0 < α` when
`β = 0`). -/
theorem alpha_gt_abs_beta {α β d : ℝ} (h : IsFeedbackGain α β d) : |β| < α := by
  have hd0 : 0 ≤ d := h.d_nonneg
  have h1d : 0 < 1 - d := sub_pos.mpr h.d_lt_one
  have habs : 0 ≤ |β| := abs_nonneg β
  nlinarith [h.gain_gt]

end IsFeedbackGain

/-! ### Section 2: Boundary Dissipation Matrices `Φ_{α,β}`, `Ψ_{μ₁,μ₂}`, and Rate `κ(t)` -/

/-- The `2 × 2` symmetric boundary dissipation matrix evaluated at a delay slope `r`:
`[[-2 α + |β|, β], [β, |β| (r - 1)]]`. -/
def phiMatrixAt (α β r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-2 * α + |β|, β], ![β, |β| * (r - 1)]]

/-- The boundary dissipation matrix `Φ_{α,β}` evaluated at the slope bound `d`. -/
def phiMatrix (α β d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  phiMatrixAt α β d

/-- The quadratic form `![a, b] ⬝ᵥ (M *ᵥ ![a, b])` of a `2 × 2` real matrix `M`. -/
def quadForm2 (M : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) : ℝ :=
  ![a, b] ⬝ᵥ (M *ᵥ ![a, b])

/-- Explicit polynomial expansion of `quadForm2`. -/
@[simp]
theorem quadForm2_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) :
    quadForm2 M a b =
      M 0 0 * a ^ 2 + (M 0 1 + M 1 0) * a * b + M 1 1 * b ^ 2 := by
  simp only [quadForm2, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Expansion of `quadForm2 (phiMatrixAt α β r) a b`. -/
theorem quadForm2_phiMatrixAt (α β r a b : ℝ) :
    quadForm2 (phiMatrixAt α β r) a b =
      (-2 * α + |β|) * a ^ 2 + 2 * β * a * b + |β| * (r - 1) * b ^ 2 := by
  simp only [quadForm2_apply, phiMatrixAt, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Expansion of `quadForm2 (phiMatrix α β d) a b`. -/
theorem quadForm2_phiMatrix (α β d a b : ℝ) :
    quadForm2 (phiMatrix α β d) a b =
      (-2 * α + |β|) * a ^ 2 + 2 * β * a * b + |β| * (d - 1) * b ^ 2 :=
  quadForm2_phiMatrixAt α β d a b

/-- Monotonicity of `phiMatrixAt` in the slope parameter: for `r ≤ d`, the boundary dissipation
quadratic form is bounded above by that of `phiMatrix α β d`. -/
theorem quadForm2_phiMatrixAt_le_phiMatrix {α β r d : ℝ} (hrd : r ≤ d) (a b : ℝ) :
    (1 / 2 : ℝ) * quadForm2 (phiMatrixAt α β r) a b ≤
      (1 / 2 : ℝ) * quadForm2 (phiMatrix α β d) a b := by
  rw [quadForm2_phiMatrixAt, quadForm2_phiMatrix]
  have h1 : 0 ≤ |β| * b ^ 2 := mul_nonneg (abs_nonneg β) (sq_nonneg b)
  nlinarith

/-- Determinant formula for `phiMatrix α β d`. -/
theorem det_phiMatrix (α β d : ℝ) :
    (phiMatrix α β d).det = |β| * ((2 * α - |β|) * (1 - d) - |β|) := by
  rw [Matrix.det_fin_two]
  simp only [phiMatrix, phiMatrixAt, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have hsq : |β| * |β| = β * β := by
    rw [← sq, ← sq, sq_abs]
  nlinarith

/-- Under `IsFeedbackGain α β d` and `β ≠ 0`, `det (phiMatrix α β d) > 0`. -/
theorem det_phiMatrix_pos {α β d : ℝ} (h : IsFeedbackGain α β d) (hβ : β ≠ 0) :
    0 < (phiMatrix α β d).det := by
  rw [det_phiMatrix]
  have h1 : 0 < |β| := abs_pos.mpr hβ
  have h2 : 0 < (2 * α - |β|) * (1 - d) - |β| := sub_pos.mpr h.gain_gt
  exact mul_pos h1 h2

/-- Negative semidefiniteness of `phiMatrix α β d` under `IsFeedbackGain α β d` for every `β : ℝ`
(including `β = 0`). -/
theorem quadForm2_phiMatrix_nonpos {α β d : ℝ} (h : IsFeedbackGain α β d) (a b : ℝ) :
    quadForm2 (phiMatrix α β d) a b ≤ 0 := by
  rw [quadForm2_phiMatrix]
  by_cases hβ : β = 0
  · subst hβ
    have hα : 0 < α := h.alpha_pos
    simp only [abs_zero, add_zero, mul_zero, zero_mul]
    nlinarith [sq_nonneg a]
  · have hpos : 0 < |β| * (1 - d) := mul_pos (abs_pos.mpr hβ) (sub_pos.mpr h.d_lt_one)
    have hdet : 0 < (phiMatrix α β d).det := det_phiMatrix_pos h hβ
    rw [det_phiMatrix] at hdet
    have hsq : |β| ^ 2 = β ^ 2 := sq_abs β
    have hid :
        (|β| * (1 - d)) * ((-2 * α + |β|) * a ^ 2 + 2 * β * a * b + |β| * (d - 1) * b ^ 2) =
          -(|β| * (1 - d) * b - β * a) ^ 2 -
            |β| * ((2 * α - |β|) * (1 - d) - |β|) * a ^ 2 := by
      nlinarith [hsq]
    have hle :
        (|β| * (1 - d)) * ((-2 * α + |β|) * a ^ 2 + 2 * β * a * b + |β| * (d - 1) * b ^ 2) ≤ 0 := by
      rw [hid]
      nlinarith [sq_nonneg (|β| * (1 - d) * b - β * a), sq_nonneg a]
    exact nonpos_of_mul_nonpos_right hle hpos

/-- Explicit coercivity gap constant `c > 0` for `(1 / 2) * quadForm2 (phiMatrix α β d)` when
`IsFeedbackGain α β d` and `β ≠ 0`. -/
def phiGap (α β d : ℝ) : ℝ :=
  (|β| * ((2 * α - |β|) * (1 - d) - |β|)) / (2 * ((2 * α - |β|) + |β| * (1 - d)))

/-- Positivity of `phiGap α β d` under `IsFeedbackGain α β d` and `β ≠ 0`. -/
theorem phiGap_pos {α β d : ℝ} (h : IsFeedbackGain α β d) (hβ : β ≠ 0) :
    0 < phiGap α β d := by
  have h1d : 0 < 1 - d := sub_pos.mpr h.d_lt_one
  have hβp : 0 < |β| := abs_pos.mpr hβ
  have hnum : 0 < |β| * ((2 * α - |β|) * (1 - d) - |β|) :=
    mul_pos hβp (sub_pos.mpr h.gain_gt)
  have hA : 0 < 2 * α - |β| := by nlinarith [h.gain_gt]
  have hB : 0 < |β| * (1 - d) := mul_pos hβp h1d
  rw [phiGap]
  exact div_pos hnum (by linarith)

/-- Strict negative-definiteness coercivity estimate for `phiMatrix α β d` when
`IsFeedbackGain α β d` and `β ≠ 0`:
`(1 / 2) * quadForm2 (phiMatrix α β d) a b ≤ -phiGap α β d * (a ^ 2 + b ^ 2)`. -/
theorem exists_coercive_phiMatrix {α β d : ℝ} (h : IsFeedbackGain α β d) (hβ : β ≠ 0) :
    0 < phiGap α β d ∧
      ∀ a b : ℝ,
        (1 / 2 : ℝ) * quadForm2 (phiMatrix α β d) a b ≤ -phiGap α β d * (a ^ 2 + b ^ 2) := by
  refine ⟨phiGap_pos h hβ, fun a b ↦ ?_⟩
  have h1d : 0 < 1 - d := sub_pos.mpr h.d_lt_one
  have hβp : 0 < |β| := abs_pos.mpr hβ
  set A : ℝ := 2 * α - |β|
  set B : ℝ := |β| * (1 - d)
  have hA : 0 < A := by dsimp [A]; nlinarith [h.gain_gt]
  have hB : 0 < B := mul_pos hβp h1d
  have hdet : 0 < A * B - β ^ 2 := by
    have hsq : β ^ 2 = |β| ^ 2 := (sq_abs β).symm
    have hmul : A * B - |β| ^ 2 = |β| * ((2 * α - |β|) * (1 - d) - |β|) := by
      dsimp [A, B]; ring
    rw [hsq, hmul]
    exact mul_pos hβp (sub_pos.mpr h.gain_gt)
  set c : ℝ := (A * B - β ^ 2) / (A + B)
  have hAB : 0 < A + B := add_pos hA hB
  have hc_pos : 0 < c := div_pos hdet hAB
  have hc_lt_B : c < B := by
    dsimp [c]
    rw [div_lt_iff₀ hAB]
    nlinarith [sq_nonneg β, sq_nonneg B]
  have hB_sub_c : 0 < B - c := sub_pos.mpr hc_lt_B
  have hgap : phiGap α β d = (1 / 2 : ℝ) * c := by
    have hsq : β ^ 2 = |β| ^ 2 := (sq_abs β).symm
    have hnum : A * B - β ^ 2 = |β| * ((2 * α - |β|) * (1 - d) - |β|) := by
      rw [hsq]; dsimp [A, B]; ring
    rw [phiGap, one_div_mul_eq_div, div_div, mul_comm (A + B) 2, hnum]
  have hdet_shift : 0 ≤ (A - c) * (B - c) - β ^ 2 := by
    have hmul_c : c * (A + B) = A * B - β ^ 2 := div_mul_cancel₀ _ hAB.ne'
    have hid : (A - c) * (B - c) - β ^ 2 = c ^ 2 := by
      nlinarith [hmul_c]
    rw [hid]
    exact sq_nonneg c
  have hquad_id :
      (B - c) * ((-A * a ^ 2 + 2 * β * a * b - B * b ^ 2) + c * (a ^ 2 + b ^ 2)) =
        -((B - c) * b - β * a) ^ 2 - ((A - c) * (B - c) - β ^ 2) * a ^ 2 := by
    ring
  have hmain : (-A * a ^ 2 + 2 * β * a * b - B * b ^ 2) + c * (a ^ 2 + b ^ 2) ≤ 0 := by
    refine nonpos_of_mul_nonpos_right ?_ hB_sub_c
    rw [hquad_id]
    nlinarith [sq_nonneg ((B - c) * b - β * a), sq_nonneg a]
  rw [quadForm2_phiMatrix, hgap]
  have hrewrite :
      (-2 * α + |β|) * a ^ 2 + 2 * β * a * b + |β| * (d - 1) * b ^ 2 =
        -A * a ^ 2 + 2 * β * a * b - B * b ^ 2 := by
    dsimp [A, B]
    ring
  rw [hrewrite]
  linarith

/-- The Lyapunov boundary matrix `Ψ_{μ₁,μ₂}` from Section 3 (`\label{psi}`). -/
def psiMatrix (α β d L μ₁ μ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  phiMatrix α β d +
    (L * μ₁) • Matrix.of ![![α ^ 2 + 1, -(α * β)], ![-(α * β), β ^ 2]] +
    (|β| * μ₂) • Matrix.of ![![(1 : ℝ), 0], ![0, 0]]

/-- Explicit polynomial expansion of `quadForm2 (psiMatrix α β d L μ₁ μ₂) a b`. -/
theorem quadForm2_psiMatrix (α β d L μ₁ μ₂ a b : ℝ) :
    quadForm2 (psiMatrix α β d L μ₁ μ₂) a b =
      quadForm2 (phiMatrix α β d) a b +
        L * μ₁ * ((α ^ 2 + 1) * a ^ 2 - 2 * α * β * a * b + β ^ 2 * b ^ 2) +
        |β| * μ₂ * a ^ 2 := by
  simp only [quadForm2_apply, psiMatrix, phiMatrix, phiMatrixAt, Matrix.add_apply,
    Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, smul_eq_mul]
  ring

/-- Symmetry of `psiMatrix`. -/
theorem psiMatrix_transpose (α β d L μ₁ μ₂ : ℝ) :
    (psiMatrix α β d L μ₁ μ₂)ᵀ = psiMatrix α β d L μ₁ μ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [psiMatrix, phiMatrix, phiMatrixAt]

/-- Existence of small positive parameters `μ₁, μ₂ > 0` with `max (μ₁ * L) μ₂ < 1` making
`psiMatrix α β d L μ₁ μ₂` negative semidefinite, under `IsFeedbackGain α β d` and `0 < L`
(for all `β : ℝ`, including `β = 0`). -/
theorem exists_mu_quadForm2_psiMatrix_nonpos {α β d L : ℝ}
    (h : IsFeedbackGain α β d) (hL : 0 < L) :
    ∃ μ₁ μ₂ : ℝ, 0 < μ₁ ∧ 0 < μ₂ ∧ max (μ₁ * L) μ₂ < 1 ∧
      ∀ a b : ℝ, quadForm2 (psiMatrix α β d L μ₁ μ₂) a b ≤ 0 := by
  by_cases hβ : β = 0
  · subst hβ
    have hα : 0 < α := h.alpha_pos
    set μ₁ : ℝ := min (1 / (2 * L)) (α / (L * (α ^ 2 + 1)))
    have hμ₁_pos : 0 < μ₁ := lt_min (by positivity) (by positivity)
    have hμ₁L : μ₁ * L < 1 := by
      have h1 : μ₁ ≤ 1 / (2 * L) := min_le_left _ _
      have h2 : μ₁ * L ≤ (1 / (2 * L)) * L := mul_le_mul_of_nonneg_right h1 hL.le
      have h3 : (1 / (2 * L)) * L = 1 / 2 := by field_simp [hL.ne']
      linarith
    have hμ₁_bound : L * μ₁ * (α ^ 2 + 1) ≤ α := by
      have h1 : μ₁ ≤ α / (L * (α ^ 2 + 1)) := min_le_right _ _
      have hden : 0 < L * (α ^ 2 + 1) := by positivity
      have h2 : μ₁ * (L * (α ^ 2 + 1)) ≤ α := (le_div_iff₀ hden).mp h1
      linarith
    refine ⟨μ₁, 1 / 2, hμ₁_pos, by norm_num, max_lt hμ₁L (by norm_num), fun a b ↦ ?_⟩
    rw [quadForm2_psiMatrix, quadForm2_phiMatrix]
    simp only [abs_zero, add_zero, mul_zero, zero_mul, sq]
    nlinarith [sq_nonneg a]
  · obtain ⟨hgap_pos, hcoerc⟩ := exists_coercive_phiMatrix h hβ
    set K : ℝ := α ^ 2 + 1 + β ^ 2 + |α * β|
    have hK_pos : 0 < K := by positivity
    set μ₁ : ℝ := min (1 / (2 * L)) (phiGap α β d / (L * K))
    set μ₂ : ℝ := min (1 / 2) (phiGap α β d / |β|)
    have hβp : 0 < |β| := abs_pos.mpr hβ
    have hμ₁_pos : 0 < μ₁ := lt_min (by positivity) (by positivity)
    have hμ₂_pos : 0 < μ₂ := lt_min (by norm_num) (div_pos hgap_pos hβp)
    have hμ₁L : μ₁ * L < 1 := by
      have h1 : μ₁ ≤ 1 / (2 * L) := min_le_left _ _
      have h2 : μ₁ * L ≤ (1 / (2 * L)) * L := mul_le_mul_of_nonneg_right h1 hL.le
      have h3 : (1 / (2 * L)) * L = 1 / 2 := by field_simp [hL.ne']
      linarith
    have hμ₂_lt : μ₂ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    refine ⟨μ₁, μ₂, hμ₁_pos, hμ₂_pos, max_lt hμ₁L hμ₂_lt, fun a b ↦ ?_⟩
    rw [quadForm2_psiMatrix]
    have hphi : quadForm2 (phiMatrix α β d) a b ≤ -(2 * phiGap α β d) * (a ^ 2 + b ^ 2) := by
      linarith [hcoerc a b]
    have hcross : -2 * α * β * a * b ≤ |α * β| * (a ^ 2 + b ^ 2) := by
      have h1 : -(2 * α * β * a * b) ≤ 2 * |α * β| * |a| * |b| := by
        have hab : -(α * β * a * b) ≤ |α * β * a * b| := neg_le_abs _
        rw [abs_mul, abs_mul] at hab
        linarith
      have h2 : 2 * |a| * |b| ≤ a ^ 2 + b ^ 2 := by
        nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
      nlinarith [abs_nonneg (α * β)]
    have hterm1 :
        (α ^ 2 + 1) * a ^ 2 - 2 * α * β * a * b + β ^ 2 * b ^ 2 ≤ K * (a ^ 2 + b ^ 2) := by
      dsimp [K]
      nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg α, sq_nonneg β]
    have hμ₁K : L * μ₁ * K ≤ phiGap α β d := by
      have h1 : μ₁ ≤ phiGap α β d / (L * K) := min_le_right _ _
      have h2 : μ₁ * (L * K) ≤ phiGap α β d := (le_div_iff₀ (mul_pos hL hK_pos)).mp h1
      linarith
    have hμ₂β : |β| * μ₂ ≤ phiGap α β d := by
      have h1 : μ₂ ≤ phiGap α β d / |β| := min_le_right _ _
      have h2 : μ₂ * |β| ≤ phiGap α β d := (le_div_iff₀ hβp).mp h1
      linarith
    have hLμ₁_nn : 0 ≤ L * μ₁ := mul_nonneg hL.le hμ₁_pos.le
    have h1_le :
        L * μ₁ * ((α ^ 2 + 1) * a ^ 2 - 2 * α * β * a * b + β ^ 2 * b ^ 2) ≤
          phiGap α β d * (a ^ 2 + b ^ 2) := by
      calc
        L * μ₁ * ((α ^ 2 + 1) * a ^ 2 - 2 * α * β * a * b + β ^ 2 * b ^ 2)
            ≤ L * μ₁ * (K * (a ^ 2 + b ^ 2)) := mul_le_mul_of_nonneg_left hterm1 hLμ₁_nn
        _ = (L * μ₁ * K) * (a ^ 2 + b ^ 2) := by ring
        _ ≤ phiGap α β d * (a ^ 2 + b ^ 2) :=
          mul_le_mul_of_nonneg_right hμ₁K (add_nonneg (sq_nonneg a) (sq_nonneg b))
    have h2_le : |β| * μ₂ * a ^ 2 ≤ phiGap α β d * (a ^ 2 + b ^ 2) := by
      nlinarith [sq_nonneg a, sq_nonneg b, hμ₂β, hgap_pos]
    linarith

/-- The dissipative shift rate `κ(t) = √(τ'(t)² + 1) / (2 τ(t))` used in Kato's stability proof. -/
def kappaRate (τ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (derivWithin τ (Ici (0 : ℝ)) t ^ 2 + 1) / (2 * τ t)

/-- Definitional formula for `kappaRate`. -/
theorem kappaRate_def (τ : ℝ → ℝ) (t : ℝ) :
    kappaRate τ t = Real.sqrt (derivWithin τ (Ici (0 : ℝ)) t ^ 2 + 1) / (2 * τ t) := by
  rfl

/-- Strict positivity of `kappaRate τ t` whenever `0 < τ t`. -/
theorem kappaRate_pos {τ : ℝ → ℝ} {t : ℝ} (hτ : 0 < τ t) : 0 < kappaRate τ t := by
  rw [kappaRate_def]
  positivity

/-! ### Section 3: The Unbounded KdV--KdV Operators `A(t)` and `Â` -/

/-- The bounded linear multiplication operator `f ↦ (ρ ↦ ((dτ_t * ρ - 1) / τ_t) * f ρ)` on
`L²(0, 1)`. -/
def delayTransportMulL (τ_t dτ_t : ℝ) : DelayL2 →L[ℝ] DelayL2 :=
  let w : ℝ → ℝ := fun ρ ↦ (dτ_t * ρ - 1) / τ_t
  let B : ℝ := (|dτ_t| + 1) / |τ_t|
  have hB_nn : 0 ≤ B := by positivity
  have hbound : ∀ ρ ∈ Ioo (0 : ℝ) 1, |w ρ| ≤ B := fun ρ hρ ↦ by
    dsimp [w, B]
    rw [abs_div]
    by_cases hτ : τ_t = 0
    · simp [hτ]
    · refine div_le_div_of_nonneg_right ?_ (abs_nonneg τ_t)
      calc
        |dτ_t * ρ - 1| ≤ |dτ_t * ρ| + |1| := abs_sub _ _
        _ = |dτ_t| * |ρ| + 1 := by rw [abs_mul, abs_one]
        _ ≤ |dτ_t| * 1 + 1 := by
          gcongr
          rw [abs_of_pos hρ.1]
          exact hρ.2.le
        _ = |dτ_t| + 1 := by ring
  have hw_meas : Measurable w := by
    dsimp [w]
    fun_prop
  have hmem : ∀ f : DelayL2, MemLp (fun ρ ↦ w ρ * f ρ) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    fun f ↦ by
      refine MemLp.mono' ((Lp.memLp f).norm.const_smul B)
        (hw_meas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
      simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hbound ρ hρ) (abs_nonneg _)
  LinearMap.mkContinuous
    { toFun := fun f ↦ (hmem f).toLp (fun ρ ↦ w ρ * f ρ)
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [(hmem (f + g)).coeFn_toLp, Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _),
          (hmem f).coeFn_toLp, (hmem g).coeFn_toLp, Lp.coeFn_add f g]
          with ρ hfg hadd hf hg hfg'
        rw [hfg, hadd, Pi.add_apply, hf, hg, hfg', Pi.add_apply]
        ring
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [(hmem (c • f)).coeFn_toLp, Lp.coeFn_smul c ((hmem f).toLp _),
          (hmem f).coeFn_toLp, Lp.coeFn_smul c f] with ρ hcf hsmul hf hcf'
        rw [RingHom.id_apply, hcf, hsmul, Pi.smul_apply, hf, hcf', Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]
        ring }
    B fun f ↦ by
      have hnorm : ‖(hmem f).toLp (fun ρ ↦ w ρ * f ρ)‖ ≤ ‖B • f‖ := by
        refine Lp.norm_le_norm_of_ae_le ?_
        filter_upwards [(hmem f).coeFn_toLp, Lp.coeFn_smul B f,
          ae_restrict_mem measurableSet_Ioo] with ρ h1 h2 hρ
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
          abs_mul, abs_of_nonneg hB_nn]
        exact mul_le_mul_of_nonneg_right (hbound ρ hρ) (abs_nonneg _)
      calc
        ‖(hmem f).toLp (fun ρ ↦ w ρ * f ρ)‖ ≤ ‖B • f‖ := hnorm
        _ = B * ‖f‖ := by rw [norm_smul, Real.norm_of_nonneg hB_nn]

/-- Almost-everywhere evaluation formula for `delayTransportMulL`. -/
theorem delayTransportMulL_ae (τ_t dτ_t : ℝ) (f : DelayL2) :
    (delayTransportMulL τ_t dτ_t f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun ρ ↦ ((dτ_t * ρ - 1) / τ_t) * f ρ := by
  dsimp [delayTransportMulL]
  exact MemLp.coeFn_toLp _

/-- The time-independent domain `D(A(t))` of the KdV--KdV delay operator as a submodule of
`PhaseSpace L`. -/
def kdvDelayDomain {L : ℝ} (hL : 0 < L) (α β : ℝ) : Submodule ℝ (PhaseSpace L) where
  carrier :=
    { u | ∃ (η ω : SpatialH3 L) (z : DelayH1),
        h3ValueL η = u.fst.fst ∧
        h3ValueL ω = u.fst.snd ∧
        delayValueL z = u.snd ∧
        h3ToH1L η ∈ SpatialH01Submodule L ∧
        h3ToH1L ω ∈ SpatialH01Submodule L ∧
        h3DerivTrace0 hL η = 0 ∧
        delayTrace0 z = h3DerivTraceL hL η ∧
        h3DerivTraceL hL ω = -α * h3DerivTraceL hL η + β * delayTrace1 z }
  zero_mem' :=
    ⟨0, 0, 0, map_zero _, map_zero _, map_zero _, by rw [map_zero]; exact Submodule.zero_mem _,
      by rw [map_zero]; exact Submodule.zero_mem _, map_zero _, by simp, by simp⟩
  add_mem' := by
    rintro u v ⟨η₁, ω₁, z₁, hη₁, hω₁, hz₁, h0η₁, h0ω₁, hd0₁, htr₁, hbc₁⟩
      ⟨η₂, ω₂, z₂, hη₂, hω₂, hz₂, h0η₂, h0ω₂, hd0₂, htr₂, hbc₂⟩
    refine ⟨η₁ + η₂, ω₁ + ω₂, z₁ + z₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [map_add, hη₁, hη₂]; rfl
    · rw [map_add, hω₁, hω₂]; rfl
    · rw [map_add, hz₁, hz₂]; rfl
    · rw [map_add]; exact Submodule.add_mem _ h0η₁ h0η₂
    · rw [map_add]; exact Submodule.add_mem _ h0ω₁ h0ω₂
    · rw [map_add, hd0₁, hd0₂, add_zero]
    · rw [map_add, map_add, htr₁, htr₂]
    · rw [map_add, map_add, map_add, hbc₁, hbc₂]; ring
  smul_mem' := by
    rintro c u ⟨η, ω, z, hη, hω, hz, h0η, h0ω, hd0, htr, hbc⟩
    refine ⟨c • η, c • ω, c • z, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [map_smul, hη]; rfl
    · rw [map_smul, hω]; rfl
    · rw [map_smul, hz]; rfl
    · rw [map_smul]; exact Submodule.smul_mem _ c h0η
    · rw [map_smul]; exact Submodule.smul_mem _ c h0ω
    · rw [map_smul, hd0, smul_zero]
    · rw [map_smul, map_smul, htr]
    · rw [map_smul, map_smul, map_smul, hbc, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring

/-- Membership characterization for `kdvDelayDomain`. -/
theorem mem_kdvDelayDomain_iff {L : ℝ} (hL : 0 < L) (α β : ℝ) (u : PhaseSpace L) :
    u ∈ kdvDelayDomain hL α β ↔
      ∃ (η ω : SpatialH3 L) (z : DelayH1),
        h3ValueL η = u.fst.fst ∧
        h3ValueL ω = u.fst.snd ∧
        delayValueL z = u.snd ∧
        h3ToH1L η ∈ SpatialH01Submodule L ∧
        h3ToH1L ω ∈ SpatialH01Submodule L ∧
        h3DerivTrace0 hL η = 0 ∧
        delayTrace0 z = h3DerivTraceL hL η ∧
        h3DerivTraceL hL ω = -α * h3DerivTraceL hL η + β * delayTrace1 z := by
  rfl

private def kdvDelayEval {L : ℝ} (τ_t dτ_t : ℝ)
    (η ω : SpatialH3 L) (z : DelayH1) : PhaseSpace L :=
  WithLp.toLp 2
    (WithLp.toLp 2 (-h3Deriv1L2L ω - h3Deriv3L2L ω, -h3Deriv1L2L η - h3Deriv3L2L η),
      delayTransportMulL τ_t dτ_t (delayDerivL z))

private theorem kdvDelayEval_add {L : ℝ} (τ_t dτ_t : ℝ)
    (η₁ ω₁ η₂ ω₂ : SpatialH3 L) (z₁ z₂ : DelayH1) :
    kdvDelayEval τ_t dτ_t (η₁ + η₂) (ω₁ + ω₂) (z₁ + z₂) =
      kdvDelayEval τ_t dτ_t η₁ ω₁ z₁ + kdvDelayEval τ_t dτ_t η₂ ω₂ z₂ := by
  apply WithLp.ofLp_injective 2
  refine Prod.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)) ?_
  · change -h3Deriv1L2L (ω₁ + ω₂) - h3Deriv3L2L (ω₁ + ω₂) =
        (-h3Deriv1L2L ω₁ - h3Deriv3L2L ω₁) + (-h3Deriv1L2L ω₂ - h3Deriv3L2L ω₂)
    rw [map_add, map_add]; abel
  · change -h3Deriv1L2L (η₁ + η₂) - h3Deriv3L2L (η₁ + η₂) =
        (-h3Deriv1L2L η₁ - h3Deriv3L2L η₁) + (-h3Deriv1L2L η₂ - h3Deriv3L2L η₂)
    rw [map_add, map_add]; abel
  · change delayTransportMulL τ_t dτ_t (delayDerivL (z₁ + z₂)) =
        delayTransportMulL τ_t dτ_t (delayDerivL z₁) +
          delayTransportMulL τ_t dτ_t (delayDerivL z₂)
    rw [map_add, map_add]

private theorem kdvDelayEval_smul {L : ℝ} (τ_t dτ_t c : ℝ)
    (η ω : SpatialH3 L) (z : DelayH1) :
    kdvDelayEval τ_t dτ_t (c • η) (c • ω) (c • z) =
      c • kdvDelayEval τ_t dτ_t η ω z := by
  apply WithLp.ofLp_injective 2
  refine Prod.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)) ?_
  · change -h3Deriv1L2L (c • ω) - h3Deriv3L2L (c • ω) =
        c • (-h3Deriv1L2L ω - h3Deriv3L2L ω)
    rw [map_smul, map_smul, smul_sub, smul_neg]
  · change -h3Deriv1L2L (c • η) - h3Deriv3L2L (c • η) =
        c • (-h3Deriv1L2L η - h3Deriv3L2L η)
    rw [map_smul, map_smul, smul_sub, smul_neg]
  · change delayTransportMulL τ_t dτ_t (delayDerivL (c • z)) =
        c • delayTransportMulL τ_t dτ_t (delayDerivL z)
    rw [map_smul, map_smul]

/-- The unbounded linearized KdV--KdV delay operator `A(t) : D(A(t)) ⊂ H → H` with time parameters
`(τ_t, dτ_t)` corresponding to `(τ(t), τ'(t))`. -/
def kdvDelayOp {L : ℝ} (hL : 0 < L) (α β τ_t dτ_t : ℝ) : PhaseSpace L →ₗ.[ℝ] PhaseSpace L where
  domain := kdvDelayDomain hL α β
  toFun :=
    { toFun := fun u ↦
        let η : SpatialH3 L := u.2.choose
        let ω : SpatialH3 L := u.2.choose_spec.choose
        let z : DelayH1 := u.2.choose_spec.choose_spec.choose
        kdvDelayEval τ_t dτ_t η ω z
      map_add' := fun u v ↦ by
        rcases u with ⟨u, hu⟩
        rcases v with ⟨v, hv⟩
        let η₁ := hu.choose; let ω₁ := hu.choose_spec.choose
        let z₁ := hu.choose_spec.choose_spec.choose
        have h₁ := hu.choose_spec.choose_spec.choose_spec
        let η₂ := hv.choose; let ω₂ := hv.choose_spec.choose
        let z₂ := hv.choose_spec.choose_spec.choose
        have h₂ := hv.choose_spec.choose_spec.choose_spec
        have hsum : u + v ∈ kdvDelayDomain hL α β := Submodule.add_mem _ hu hv
        let η₃ := hsum.choose; let ω₃ := hsum.choose_spec.choose
        let z₃ := hsum.choose_spec.choose_spec.choose
        have h₃ := hsum.choose_spec.choose_spec.choose_spec
        have hη : η₃ = η₁ + η₂ := h3ValueL_injective (by
          rw [h₃.1, map_add, h₁.1, h₂.1]; rfl)
        have hω : ω₃ = ω₁ + ω₂ := h3ValueL_injective (by
          rw [h₃.2.1, map_add, h₁.2.1, h₂.2.1]; rfl)
        have hz : z₃ = z₁ + z₂ := delayValueL_injective (by
          rw [h₃.2.2.1, map_add, h₁.2.2.1, h₂.2.2.1]; rfl)
        change kdvDelayEval τ_t dτ_t η₃ ω₃ z₃ =
          kdvDelayEval τ_t dτ_t η₁ ω₁ z₁ + kdvDelayEval τ_t dτ_t η₂ ω₂ z₂
        rw [hη, hω, hz, kdvDelayEval_add]
      map_smul' := fun c u ↦ by
        rcases u with ⟨u, hu⟩
        let η₁ := hu.choose; let ω₁ := hu.choose_spec.choose
        let z₁ := hu.choose_spec.choose_spec.choose
        have h₁ := hu.choose_spec.choose_spec.choose_spec
        have hsm : c • u ∈ kdvDelayDomain hL α β := Submodule.smul_mem _ c hu
        let η₂ := hsm.choose; let ω₂ := hsm.choose_spec.choose
        let z₂ := hsm.choose_spec.choose_spec.choose
        have h₂ := hsm.choose_spec.choose_spec.choose_spec
        have hη : η₂ = c • η₁ := h3ValueL_injective (by
          rw [h₂.1, map_smul, h₁.1]; rfl)
        have hω : ω₂ = c • ω₁ := h3ValueL_injective (by
          rw [h₂.2.1, map_smul, h₁.2.1]; rfl)
        have hz : z₂ = c • z₁ := delayValueL_injective (by
          rw [h₂.2.2.1, map_smul, h₁.2.2.1]; rfl)
        change kdvDelayEval τ_t dτ_t η₂ ω₂ z₂ =
          c • kdvDelayEval τ_t dτ_t η₁ ω₁ z₁
        rw [hη, hω, hz, kdvDelayEval_smul] }

/-- The domain of `kdvDelayOp` is `kdvDelayDomain hL α β`, independent of `(τ_t, dτ_t)`. -/
@[simp]
theorem kdvDelayOp_domain {L : ℝ} (hL : 0 < L) (α β τ_t dτ_t : ℝ) :
    (kdvDelayOp hL α β τ_t dτ_t).domain = kdvDelayDomain hL α β := by
  rfl

/-- Domain time-independence: `D(A(t)) = D(A(0))` for all delay values and slopes. -/
theorem kdvDelayOp_domain_eq {L : ℝ} (hL : 0 < L) (α β τ₁ dτ₁ τ₂ dτ₂ : ℝ) :
    (kdvDelayOp hL α β τ₁ dτ₁).domain = (kdvDelayOp hL α β τ₂ dτ₂).domain := by
  rfl

/-- Evaluation formula for `kdvDelayOp` in terms of the unique `(η, ω, z)` Sobolev lift. -/
theorem kdvDelayOp_apply_of_lift {L : ℝ} (hL : 0 < L) (α β τ_t dτ_t : ℝ)
    (u : (kdvDelayOp hL α β τ_t dτ_t).domain) (η ω : SpatialH3 L) (z : DelayH1)
    (hη : h3ValueL η = u.1.fst.fst) (hω : h3ValueL ω = u.1.fst.snd)
    (hz : delayValueL z = u.1.snd) :
    kdvDelayOp hL α β τ_t dτ_t u =
      WithLp.toLp 2
        (WithLp.toLp 2 (-h3Deriv1L2L ω - h3Deriv3L2L ω, -h3Deriv1L2L η - h3Deriv3L2L η),
          delayTransportMulL τ_t dτ_t (delayDerivL z)) := by
  rcases u with ⟨u, hu⟩
  change u ∈ kdvDelayDomain hL α β at hu
  let η₀ := hu.choose
  let ω₀ := hu.choose_spec.choose
  let z₀ := hu.choose_spec.choose_spec.choose
  have h₀ := hu.choose_spec.choose_spec.choose_spec
  have hη' : η₀ = η := h3ValueL_injective (h₀.1.trans hη.symm)
  have hω' : ω₀ = ω := h3ValueL_injective (h₀.2.1.trans hω.symm)
  have hz' : z₀ = z := delayValueL_injective (h₀.2.2.1.trans hz.symm)
  change kdvDelayEval τ_t dτ_t η₀ ω₀ z₀ = kdvDelayEval τ_t dτ_t η ω z
  rw [hη', hω', hz']

/-- The domain `D(Â)` of the undelayed damped KdV--KdV operator `Â` inside `X₀ = PairL2 L`. -/
def kdvDampedDomain {L : ℝ} (hL : 0 < L) (αHat : ℝ) : Submodule ℝ (PairL2 L) where
  carrier :=
    { w | ∃ (η ω : SpatialH3 L),
        h3ValueL η = w.fst ∧
        h3ValueL ω = w.snd ∧
        h3ToH1L η ∈ SpatialH01Submodule L ∧
        h3ToH1L ω ∈ SpatialH01Submodule L ∧
        h3DerivTrace0 hL η = 0 ∧
        h3DerivTraceL hL ω = -αHat * h3DerivTraceL hL η }
  zero_mem' :=
    ⟨0, 0, map_zero _, map_zero _, by rw [map_zero]; exact Submodule.zero_mem _,
      by rw [map_zero]; exact Submodule.zero_mem _, map_zero _, by simp⟩
  add_mem' := by
    rintro u v ⟨η₁, ω₁, hη₁, hω₁, h0η₁, h0ω₁, hd0₁, hbc₁⟩
      ⟨η₂, ω₂, hη₂, hω₂, h0η₂, h0ω₂, hd0₂, hbc₂⟩
    refine ⟨η₁ + η₂, ω₁ + ω₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [map_add, hη₁, hη₂]; rfl
    · rw [map_add, hω₁, hω₂]; rfl
    · rw [map_add]; exact Submodule.add_mem _ h0η₁ h0η₂
    · rw [map_add]; exact Submodule.add_mem _ h0ω₁ h0ω₂
    · rw [map_add, hd0₁, hd0₂, add_zero]
    · rw [map_add, map_add, hbc₁, hbc₂]; ring
  smul_mem' := by
    rintro c u ⟨η, ω, hη, hω, h0η, h0ω, hd0, hbc⟩
    refine ⟨c • η, c • ω, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [map_smul, hη]; rfl
    · rw [map_smul, hω]; rfl
    · rw [map_smul]; exact Submodule.smul_mem _ c h0η
    · rw [map_smul]; exact Submodule.smul_mem _ c h0ω
    · rw [map_smul, hd0, smul_zero]
    · rw [map_smul, map_smul, hbc, smul_eq_mul, smul_eq_mul]; ring

/-- Membership characterization for `kdvDampedDomain`. -/
theorem mem_kdvDampedDomain_iff {L : ℝ} (hL : 0 < L) (αHat : ℝ) (w : PairL2 L) :
    w ∈ kdvDampedDomain hL αHat ↔
      ∃ (η ω : SpatialH3 L),
        h3ValueL η = w.fst ∧
        h3ValueL ω = w.snd ∧
        h3ToH1L η ∈ SpatialH01Submodule L ∧
        h3ToH1L ω ∈ SpatialH01Submodule L ∧
        h3DerivTrace0 hL η = 0 ∧
        h3DerivTraceL hL ω = -αHat * h3DerivTraceL hL η := by
  rfl

private def kdvDampedEval {L : ℝ} (η ω : SpatialH3 L) : PairL2 L :=
  WithLp.toLp 2 (-h3Deriv1L2L ω - h3Deriv3L2L ω, -h3Deriv1L2L η - h3Deriv3L2L η)

private theorem kdvDampedEval_add {L : ℝ} (η₁ ω₁ η₂ ω₂ : SpatialH3 L) :
    kdvDampedEval (η₁ + η₂) (ω₁ + ω₂) =
      kdvDampedEval η₁ ω₁ + kdvDampedEval η₂ ω₂ := by
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ ?_
  · change -h3Deriv1L2L (ω₁ + ω₂) - h3Deriv3L2L (ω₁ + ω₂) =
        (-h3Deriv1L2L ω₁ - h3Deriv3L2L ω₁) + (-h3Deriv1L2L ω₂ - h3Deriv3L2L ω₂)
    rw [map_add, map_add]; abel
  · change -h3Deriv1L2L (η₁ + η₂) - h3Deriv3L2L (η₁ + η₂) =
        (-h3Deriv1L2L η₁ - h3Deriv3L2L η₁) + (-h3Deriv1L2L η₂ - h3Deriv3L2L η₂)
    rw [map_add, map_add]; abel

private theorem kdvDampedEval_smul {L : ℝ} (c : ℝ) (η ω : SpatialH3 L) :
    kdvDampedEval (c • η) (c • ω) = c • kdvDampedEval η ω := by
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ ?_
  · change -h3Deriv1L2L (c • ω) - h3Deriv3L2L (c • ω) =
        c • (-h3Deriv1L2L ω - h3Deriv3L2L ω)
    rw [map_smul, map_smul, smul_sub, smul_neg]
  · change -h3Deriv1L2L (c • η) - h3Deriv3L2L (c • η) =
        c • (-h3Deriv1L2L η - h3Deriv3L2L η)
    rw [map_smul, map_smul, smul_sub, smul_neg]

/-- The undelayed damped KdV--KdV operator `Â(η, ω) = (-ω_x - ω_{xxx}, -η_x - η_{xxx})` on
`X₀ = PairL2 L`. -/
def kdvDampedOp {L : ℝ} (hL : 0 < L) (αHat : ℝ) : PairL2 L →ₗ.[ℝ] PairL2 L where
  domain := kdvDampedDomain hL αHat
  toFun :=
    { toFun := fun w ↦
        let η : SpatialH3 L := w.2.choose
        let ω : SpatialH3 L := w.2.choose_spec.choose
        kdvDampedEval η ω
      map_add' := fun u v ↦ by
        rcases u with ⟨u, hu⟩
        rcases v with ⟨v, hv⟩
        let η₁ := hu.choose; let ω₁ := hu.choose_spec.choose
        have h₁ := hu.choose_spec.choose_spec
        let η₂ := hv.choose; let ω₂ := hv.choose_spec.choose
        have h₂ := hv.choose_spec.choose_spec
        have hsum : u + v ∈ kdvDampedDomain hL αHat := Submodule.add_mem _ hu hv
        let η₃ := hsum.choose; let ω₃ := hsum.choose_spec.choose
        have h₃ := hsum.choose_spec.choose_spec
        have hη : η₃ = η₁ + η₂ := h3ValueL_injective (by
          rw [h₃.1, map_add, h₁.1, h₂.1]; rfl)
        have hω : ω₃ = ω₁ + ω₂ := h3ValueL_injective (by
          rw [h₃.2.1, map_add, h₁.2.1, h₂.2.1]; rfl)
        change kdvDampedEval η₃ ω₃ = kdvDampedEval η₁ ω₁ + kdvDampedEval η₂ ω₂
        rw [hη, hω, kdvDampedEval_add]
      map_smul' := fun c u ↦ by
        rcases u with ⟨u, hu⟩
        let η₁ := hu.choose; let ω₁ := hu.choose_spec.choose
        have h₁ := hu.choose_spec.choose_spec
        have hsm : c • u ∈ kdvDampedDomain hL αHat := Submodule.smul_mem _ c hu
        let η₂ := hsm.choose; let ω₂ := hsm.choose_spec.choose
        have h₂ := hsm.choose_spec.choose_spec
        have hη : η₂ = c • η₁ := h3ValueL_injective (by
          rw [h₂.1, map_smul, h₁.1]; rfl)
        have hω : ω₂ = c • ω₁ := h3ValueL_injective (by
          rw [h₂.2.1, map_smul, h₁.2.1]; rfl)
        change kdvDampedEval η₂ ω₂ = c • kdvDampedEval η₁ ω₁
        rw [hη, hω, kdvDampedEval_smul] }

/-- The domain of `kdvDampedOp hL αHat` is `kdvDampedDomain hL αHat`. -/
@[simp]
theorem kdvDampedOp_domain {L : ℝ} (hL : 0 < L) (αHat : ℝ) :
    (kdvDampedOp hL αHat).domain = kdvDampedDomain hL αHat := by
  rfl

/-- Evaluation formula for `kdvDampedOp` in terms of the unique `(η, ω)` Sobolev lift. -/
theorem kdvDampedOp_apply_of_lift {L : ℝ} (hL : 0 < L) (αHat : ℝ)
    (w : (kdvDampedOp hL αHat).domain) (η ω : SpatialH3 L)
    (hη : h3ValueL η = w.1.fst) (hω : h3ValueL ω = w.1.snd) :
    kdvDampedOp hL αHat w =
      WithLp.toLp 2 (-h3Deriv1L2L ω - h3Deriv3L2L ω, -h3Deriv1L2L η - h3Deriv3L2L η) := by
  rcases w with ⟨w, hw⟩
  change w ∈ kdvDampedDomain hL αHat at hw
  let η₀ := hw.choose
  let ω₀ := hw.choose_spec.choose
  have h₀ := hw.choose_spec.choose_spec
  have hη' : η₀ = η := h3ValueL_injective (h₀.1.trans hη.symm)
  have hω' : ω₀ = ω := h3ValueL_injective (h₀.2.1.trans hω.symm)
  change kdvDampedEval η₀ ω₀ = kdvDampedEval η ω
  rw [hη', hω']

end Papers.arxiv_2305_15532

end
