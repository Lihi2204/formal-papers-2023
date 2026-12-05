module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Du, Jingzhe Wang, Xiaohua Zhou, Yijie
   Mao, "A Bi-level Globalization Strategy for Non-convex Consensus ADMM and ALADIN",
   arXiv:2309.02660, https://arxiv.org/abs/2309.02660. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_02660/README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Papers.arxiv_2309_02660.Problem
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Bi-level Consensus ADMM and ALADIN: Local Updates, Consensus QP, and Algorithms

Formalization of Section 3 and Appendix A of
Xu Du, Jingzhe Wang, Xiaohua Zhou, and Yijie Mao, *"A Bi-level Globalization Strategy for
Non-convex Consensus ADMM and ALADIN"* (`arXiv:2309.02660`):

1. **Quadratic form calculus & positive definite helpers**: `quadForm_add_eq`,
   `hasGradientAt_half_quadForm_sub`, `posDef_add_smul_one`, `posDef_sum_add_smul_one`, and
   scalar-identity inverse formulas.
2. **Local primal updates**: linearized CALADIN-Prox step `localStepCaladin`
   (`\eqref{eq: local update}`), CADMM-Prox specialization `localStepCadmm`
   (`\eqref{eq: local update3}`), exact-proximal linearized update `localStepCaladinExactProx`
   (`\eqref{eq: local update0}`), multi-iteration versions `localStepCaladinIter`
   (`\eqref{eq: multi1}`), `localStepCadmmExactProx` (`\eqref{eq: local update2}`), and
   `localStepCadmmIter` (`\eqref{eq: multi2}`), together with subproblem optimality and uniqueness
   theorems.
3. **Consensus QP & closed-form global updates**: approximate subgradient `approxSubgrad`
   (`\eqref{eq: BFGS}`), consensus QP objective `consensusQPObj` (`\eqref{eq: consensus QP1}`),
   closed-form solution `consensusStepCaladin` (`\eqref{eq: y_ALADIN}`), dual multiplier
   `consensusDualCaladin`, unique QP optimality `isMinOn_consensusQPObj_caladin`, dual balance
   identity `sum_consensusDualCaladin`, and CADMM-Prox specialization `consensusStepCadmm`
   (`\eqref{eq: ADMM global}`).
4. **Full bi-level algorithms**: penalty update `updatePenaltySigma`, upper-level acceptance rule
   `upperGlobalUpdate`, `IsCaladinProxLowerStep` (Algorithm 1), and `IsCadmmProxLowerStep`
   (Algorithm 2).

## Main declarations

- `localStepCaladin`, `localStepCaladin_optimality_eq`, `isMinOn_localStepCaladin_subproblem`,
  `localStepCadmm`, `localStepCaladin_smul_one_eq_localStepCadmm`.
- `localStepCaladinExactProx`, `localStepCaladinIter`, `localStepCadmmExactProx`,
  `localStepCadmmIter`.
- `approxSubgrad`, `approxSubgrad_eq_gradient_of_isLocalMin`, `consensusQPObj`,
  `consensusStepCaladin`, `consensusDualCaladin`, `isMinOn_consensusQPObj_caladin`,
  `consensusStepCadmm`, `consensusStepCaladin_smul_one_eq_consensusStepCadmm`.
- `updatePenaltySigma`, `upperGlobalUpdate`, `meritFun_const_lt_iff_lowerLevelObj_lt`,
  `IsCaladinProxLowerStep`, `IsCadmmProxLowerStep`.

## Source correspondence

- `\label{eq: local update}`, `\label{eq: local update3}`:
  `localStepCaladin`, `localStepCaladin_optimality_eq`, `localStepCadmm`.
- `\label{app: cmt}` (`\eqref{eq: local update0}`–`\eqref{eq: multi2}`):
  `localStepCaladinExactProx`, `localStepCaladinIter`, `localStepCadmmExactProx`,
  `localStepCadmmIter`.
- `\label{eq: BFGS}`,
  `\label{eq: ADMM global}`: `approxSubgrad`, `consensusQPObj`, `consensusStepCaladin`,
  `consensusDualCaladin`, `isMinOn_consensusQPObj_caladin`, `consensusStepCadmm`.
- `\label{alg: Globalization of ALADIN}`, `\label{alg: Globalization of ADMM}`:
  `IsCaladinProxLowerStep`, `IsCadmmProxLowerStep`, `upperGlobalUpdate`.
-/

@[expose] public section

namespace Papers.arxiv_2309_02660

open Filter Matrix Set
open scoped BigOperators Gradient InnerProductSpace Topology

/-! ### 1. Matrix Positive Definiteness and Quadratic Form Calculus -/

section MatrixAndQuadHelpers

section FintypeHelpers

variable {ι κ : Type*} [Fintype κ]

@[simp, grind =] lemma mulVecLp_neg (B : Matrix κ κ ℝ) (x : EuclideanSpace ℝ κ) :
    mulVecLp B (-x) = -mulVecLp B x := by
  ext j; simp [mulVecLp_def, mulVec_neg]

lemma quadForm_add_eq {B : Matrix κ κ ℝ} (hB : B.IsSymm) (a b : EuclideanSpace ℝ κ) :
    quadForm B (a + b) = quadForm B a + 2 * ⟪a, mulVecLp B b⟫_ℝ + quadForm B b := by
  have h := quadForm_sub_eq hB a (-b)
  rw [sub_neg_eq_add, mulVecLp_neg, inner_neg_right, quadForm_neg] at h
  linarith

private lemma norm_mulVecLp_le (B : Matrix κ κ ℝ) (h : EuclideanSpace ℝ κ) :
    ‖mulVecLp B h‖ ≤ (∑ i : κ, ∑ j : κ, |B i j|) * ‖h‖ := by
  let C : ℝ := ∑ i : κ, ∑ j : κ, |B i j|
  have hcoord : ∀ j : κ, |h.ofLp j| ≤ ‖h‖ := fun j ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h j
  have hsq : ‖mulVecLp B h‖ ^ 2 ≤ (C * ‖h‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcomp : ∀ i : κ, ‖(mulVecLp B h) i‖ ^ 2 ≤
        ((∑ j : κ, |B i j|) * ‖h‖) ^ 2 := fun i ↦ by
      rw [Real.norm_eq_abs]
      have hrow : |(mulVecLp B h) i| ≤ (∑ j : κ, |B i j|) * ‖h‖ := by
        change |(B *ᵥ h.ofLp) i| ≤ _
        rw [mulVec, dotProduct, Finset.sum_mul]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hcoord j) (abs_nonneg _))
      have hnn : 0 ≤ (∑ j : κ, |B i j|) * ‖h‖ :=
        mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (norm_nonneg h)
      nlinarith [abs_nonneg ((mulVecLp B h) i)]
    calc ∑ i : κ, ‖(mulVecLp B h) i‖ ^ 2
        ≤ ∑ i : κ, ((∑ j : κ, |B i j|) * ‖h‖) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcomp i
      _ = (∑ i : κ, (∑ j : κ, |B i j|) ^ 2) * ‖h‖ ^ 2 := by
          simp only [mul_pow, ← Finset.sum_mul]
      _ ≤ (∑ i : κ, ∑ j : κ, |B i j|) ^ 2 * ‖h‖ ^ 2 := by
          gcongr
          exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦
            Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      _ = (C * ‖h‖) ^ 2 := by ring
  have hCnn : 0 ≤ C * ‖h‖ :=
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (norm_nonneg h)
  nlinarith [norm_nonneg (mulVecLp B h)]

lemma hasGradientAt_half_quadForm_sub {B : Matrix κ κ ℝ} (hB : B.IsSymm)
    (y x : EuclideanSpace ℝ κ) :
    HasGradientAt (fun w : EuclideanSpace ℝ κ ↦ (1 / 2 : ℝ) * quadForm B (w - y))
      (mulVecLp B (x - y)) x := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let C : ℝ := (1 / 2 : ℝ) * ∑ i : κ, ∑ j : κ, |B i j|
  have hCnn : 0 ≤ C :=
    mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hC1 : (0 : ℝ) < C + 1 := by linarith
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : EuclideanSpace ℝ κ)
    (div_pos hε hC1)) fun h hh ↦ ?_
  have hh_lt : ‖h‖ < ε / (C + 1) := by simpa [Metric.mem_ball, dist_zero_right] using hh
  have hrem : (1 / 2 : ℝ) * quadForm B (x + h - y) - (1 / 2 : ℝ) * quadForm B (x - y) -
      ⟪mulVecLp B (x - y), h⟫_ℝ = (1 / 2 : ℝ) * quadForm B h := by
    rw [show x + h - y = (x - y) + h by abel, quadForm_add_eq hB,
      real_inner_comm h (mulVecLp B (x - y)), inner_mulVecLp_comm hB h (x - y)]
    ring
  have hquad_bd : |(1 / 2 : ℝ) * quadForm B h| ≤ C * ‖h‖ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), quadForm_eq_inner]
    have hcs := (abs_real_inner_le_norm h (mulVecLp B h)).trans
      (mul_le_mul_of_nonneg_left (norm_mulVecLp_le B h) (norm_nonneg h))
    have hmul : (1 / 2 : ℝ) * (‖h‖ * ((∑ i : κ, ∑ j : κ, |B i j|) * ‖h‖)) = C * ‖h‖ ^ 2 := by
      dsimp only [C]; ring
    linarith [mul_le_mul_of_nonneg_left hcs (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hC_lt : C * ‖h‖ ≤ ε := by
    have h1 := mul_le_mul_of_nonneg_left hh_lt.le hCnn
    have h2 : C * (ε / (C + 1)) ≤ ε := by
      rw [mul_div_assoc']; exact (div_le_iff₀ hC1).2 (by nlinarith)
    exact h1.trans h2
  rw [Set.mem_ofPred_eq, hrem, Real.norm_eq_abs]
  calc |(1 / 2 : ℝ) * quadForm B h|
      ≤ C * ‖h‖ ^ 2 := hquad_bd
    _ = (C * ‖h‖) * ‖h‖ := by ring
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hC_lt (norm_nonneg h)

lemma inv_smul_one_eq [DecidableEq κ] {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix κ κ ℝ))⁻¹ = c⁻¹ • (1 : Matrix κ κ ℝ) := by
  let A : Matrix κ κ ℝ := c • (1 : Matrix κ κ ℝ)
  let B : Matrix κ κ ℝ := c⁻¹ • (1 : Matrix κ κ ℝ)
  have hAB : A * B = 1 := by
    dsimp only [A, B]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ hc, one_smul]
  have hdet : IsUnit A.det :=
    isUnit_iff_exists_inv.mpr ⟨B.det, by rw [← Matrix.det_mul, hAB, Matrix.det_one]⟩
  calc A⁻¹ = (A⁻¹ * A) * B := by rw [Matrix.mul_assoc, hAB, Matrix.mul_one]
    _ = B := by rw [Matrix.nonsing_inv_mul A hdet, Matrix.one_mul]

lemma mulVecLp_smul_one_inv [DecidableEq κ] {c : ℝ} (hc : c ≠ 0) (x : EuclideanSpace ℝ κ) :
    mulVecLp (c • (1 : Matrix κ κ ℝ))⁻¹ x = c⁻¹ • x := by
  rw [inv_smul_one_eq hc, mulVecLp_smul_matrix, mulVecLp_one]

end FintypeHelpers

section DecEqHelpers

variable {ι κ : Type*} [DecidableEq κ]

private lemma sum_smul_one_add_smul_one [Fintype ι] (ρ β : ℝ) :
    (∑ _i : ι, ρ • (1 : Matrix κ κ ℝ)) + β • (1 : Matrix κ κ ℝ) =
      ((Fintype.card ι : ℝ) * ρ + β) • (1 : Matrix κ κ ℝ) := by
  ext a b
  simp only [Matrix.add_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Matrix.smul_apply, smul_eq_mul]
  ring

lemma posDef_add_smul_one {B : Matrix κ κ ℝ} (hB : B.PosDef) {γ : ℝ} (hγ : 0 ≤ γ) :
    (B + γ • (1 : Matrix κ κ ℝ)).PosDef :=
  hB.add_posSemidef (Matrix.PosSemidef.one.smul hγ)

lemma posDef_sum_add_smul_one [Fintype ι] [Nonempty ι] {B : ι → Matrix κ κ ℝ}
    (hB : ∀ i, (B i).PosDef) {β : ℝ} (hβ : 0 ≤ β) :
    ((∑ i : ι, B i) + β • (1 : Matrix κ κ ℝ)).PosDef :=
  (Matrix.posDef_sum Finset.univ_nonempty fun i _ ↦ hB i).add_posSemidef
    (Matrix.PosSemidef.one.smul hβ)

end DecEqHelpers

end MatrixAndQuadHelpers

/-! ### 2. Local Primal Variable Updates -/

section LocalPrimalUpdates

section CadmmLocal

variable {ι κ : Type*} [Fintype κ]

/-- Linearized CADMM-Prox local primal update `\eqref{eq: local update3}`:
$x_i^+ = y + \frac{1}{\rho}(\gamma(z - y) - \lambda_i - \nabla f_i(y))$. -/
noncomputable def localStepCadmm (f : ι → EuclideanSpace ℝ κ → ℝ) (z : EuclideanSpace ℝ κ)
    (γ ρ : ℝ) (y : EuclideanSpace ℝ κ) (lam : ι → EuclideanSpace ℝ κ) :
    ι → EuclideanSpace ℝ κ :=
  fun i ↦ y + ρ⁻¹ • (γ • (z - y) - lam i - ∇ (f i) y)

lemma localStepCadmm_def (f : ι → EuclideanSpace ℝ κ → ℝ) (z : EuclideanSpace ℝ κ)
    (γ ρ : ℝ) (y : EuclideanSpace ℝ κ) (lam : ι → EuclideanSpace ℝ κ) :
    localStepCadmm f z γ ρ y lam =
      fun i ↦ y + ρ⁻¹ • (γ • (z - y) - lam i - ∇ (f i) y) := rfl

@[simp, grind =] lemma localStepCadmm_apply (f : ι → EuclideanSpace ℝ κ → ℝ)
    (z : EuclideanSpace ℝ κ) (γ ρ : ℝ) (y : EuclideanSpace ℝ κ)
    (lam : ι → EuclideanSpace ℝ κ) (i : ι) :
    localStepCadmm f z γ ρ y lam i = y + ρ⁻¹ • (γ • (z - y) - lam i - ∇ (f i) y) := rfl

/-- Appendix A CADMM-Prox local update `\eqref{eq: local update2}`:
$\frac{1}{\gamma + \rho}(\gamma z + \rho y - \lambda_i - \nabla f_i(y))$. -/
noncomputable def localStepCadmmExactProx (f : ι → EuclideanSpace ℝ κ → ℝ)
    (z : EuclideanSpace ℝ κ) (γ ρ : ℝ) (y : EuclideanSpace ℝ κ)
    (lam : ι → EuclideanSpace ℝ κ) : ι → EuclideanSpace ℝ κ :=
  fun i ↦ (γ + ρ)⁻¹ • (γ • z + ρ • y - lam i - ∇ (f i) y)

lemma localStepCadmmExactProx_def (f : ι → EuclideanSpace ℝ κ → ℝ) (z : EuclideanSpace ℝ κ)
    (γ ρ : ℝ) (y : EuclideanSpace ℝ κ) (lam : ι → EuclideanSpace ℝ κ) :
    localStepCadmmExactProx f z γ ρ y lam =
      fun i ↦ (γ + ρ)⁻¹ • (γ • z + ρ • y - lam i - ∇ (f i) y) := rfl

@[simp, grind =] lemma localStepCadmmExactProx_apply (f : ι → EuclideanSpace ℝ κ → ℝ)
    (z : EuclideanSpace ℝ κ) (γ ρ : ℝ) (y : EuclideanSpace ℝ κ)
    (lam : ι → EuclideanSpace ℝ κ) (i : ι) :
    localStepCadmmExactProx f z γ ρ y lam i =
      (γ + ρ)⁻¹ • (γ • z + ρ • y - lam i - ∇ (f i) y) := rfl

/-- Multi-iteration Appendix A CADMM-Prox local update `\eqref{eq: multi2}` starting at `y`. -/
noncomputable def localStepCadmmIter (f : ι → EuclideanSpace ℝ κ → ℝ) (z : EuclideanSpace ℝ κ)
    (γ ρ : ℝ) (y : EuclideanSpace ℝ κ) (lam : ι → EuclideanSpace ℝ κ) (n : ℕ) :
    ι → EuclideanSpace ℝ κ :=
  fun i ↦ (fun xPrev ↦ (γ + ρ)⁻¹ • (γ • z + ρ • y - lam i - ∇ (f i) xPrev))^[n] y

lemma localStepCadmmIter_one (f : ι → EuclideanSpace ℝ κ → ℝ) (z : EuclideanSpace ℝ κ)
    (γ ρ : ℝ) (y : EuclideanSpace ℝ κ) (lam : ι → EuclideanSpace ℝ κ) :
    localStepCadmmIter f z γ ρ y lam 1 = localStepCadmmExactProx f z γ ρ y lam := rfl

end CadmmLocal

section CaladinLocal

variable {ι κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Linearized CALADIN-Prox local primal update `\eqref{eq: local update}`:
$x_i^+ = y + B_i^{-1}(\gamma(z - y) - \lambda_i - \nabla f_i(y))$. -/
noncomputable def localStepCaladin (f : ι → EuclideanSpace ℝ κ → ℝ) (z : EuclideanSpace ℝ κ)
    (γ : ℝ) (B : ι → Matrix κ κ ℝ) (y : EuclideanSpace ℝ κ)
    (lam : ι → EuclideanSpace ℝ κ) : ι → EuclideanSpace ℝ κ :=
  fun i ↦ y + mulVecLp (B i)⁻¹ (γ • (z - y) - lam i - ∇ (f i) y)

lemma localStepCaladin_def (f : ι → EuclideanSpace ℝ κ → ℝ) (z : EuclideanSpace ℝ κ)
    (γ : ℝ) (B : ι → Matrix κ κ ℝ) (y : EuclideanSpace ℝ κ) (lam : ι → EuclideanSpace ℝ κ) :
    localStepCaladin f z γ B y lam =
      fun i ↦ y + mulVecLp (B i)⁻¹ (γ • (z - y) - lam i - ∇ (f i) y) := rfl

@[simp, grind =] lemma localStepCaladin_apply (f : ι → EuclideanSpace ℝ κ → ℝ)
    (z : EuclideanSpace ℝ κ) (γ : ℝ) (B : ι → Matrix κ κ ℝ) (y : EuclideanSpace ℝ κ)
    (lam : ι → EuclideanSpace ℝ κ) (i : ι) :
    localStepCaladin f z γ B y lam i =
      y + mulVecLp (B i)⁻¹ (γ • (z - y) - lam i - ∇ (f i) y) := rfl

/-- First-order optimality condition `\eqref{eq: equality}` for the linearized CALADIN-Prox
local update `\eqref{eq: local update}`: $\nabla F_i^z(y) + \lambda_i + B_i \Delta x_i = 0$. -/
theorem localStepCaladin_optimality_eq {f : ι → EuclideanSpace ℝ κ → ℝ}
    {z y : EuclideanSpace ℝ κ} {γ : ℝ} {B : ι → Matrix κ κ ℝ} {lam : ι → EuclideanSpace ℝ κ}
    {i : ι} (hB : (B i).PosDef) (hf : DifferentiableAt ℝ (f i) y) :
    ∇ (proxObj (f i) z γ) y + lam i +
      mulVecLp (B i) (localStepCaladin f z γ B y lam i - y) = 0 := by
  rw [localStepCaladin_apply, add_sub_cancel_left, mulVecLp_mulVecLp_inv hB,
    gradient_proxObj γ hf]
  have hsmul : γ • (y - z) + γ • (z - y) = 0 := by
    rw [← smul_add, sub_add_sub_cancel, sub_self, smul_zero]
  calc ∇ (f i) y + γ • (y - z) + lam i + (γ • (z - y) - lam i - ∇ (f i) y)
      = (γ • (y - z) + γ • (z - y)) := by abel
    _ = 0 := hsmul

/-- The linearized CALADIN-Prox local update `\eqref{eq: local update}` uniquely minimizes the
linearized quadratic subproblem on `Set.univ` when `(B i).PosDef`. -/
theorem isMinOn_localStepCaladin_subproblem {f : ι → EuclideanSpace ℝ κ → ℝ}
    {z y : EuclideanSpace ℝ κ} {γ : ℝ} {B : ι → Matrix κ κ ℝ} {lam : ι → EuclideanSpace ℝ κ}
    {i : ι} (hB : (B i).PosDef) (hf : DifferentiableAt ℝ (f i) y) :
    let xPlus := localStepCaladin f z γ B y lam i
    let obj : EuclideanSpace ℝ κ → ℝ := fun w ↦
      ⟪∇ (proxObj (f i) z γ) y, w - y⟫_ℝ + ⟪lam i, w⟫_ℝ +
        (1 / 2 : ℝ) * quadForm (B i) (w - y)
    IsMinOn obj Set.univ xPlus ∧ ∀ w, obj w = obj xPlus → w = xPlus := by
  dsimp only
  set xPlus := localStepCaladin f z γ B y lam i
  have hstat : ∇ (proxObj (f i) z γ) y + lam i = -mulVecLp (B i) (xPlus - y) :=
    eq_neg_of_add_eq_zero_left (localStepCaladin_optimality_eq hB hf)
  have hdiff : ∀ w : EuclideanSpace ℝ κ,
      (⟪∇ (proxObj (f i) z γ) y, w - y⟫_ℝ + ⟪lam i, w⟫_ℝ +
          (1 / 2 : ℝ) * quadForm (B i) (w - y)) -
        (⟪∇ (proxObj (f i) z γ) y, xPlus - y⟫_ℝ + ⟪lam i, xPlus⟫_ℝ +
          (1 / 2 : ℝ) * quadForm (B i) (xPlus - y)) =
        (1 / 2 : ℝ) * quadForm (B i) (w - xPlus) := fun w ↦ by
    have hlin : (⟪∇ (proxObj (f i) z γ) y, w - y⟫_ℝ + ⟪lam i, w⟫_ℝ) -
        (⟪∇ (proxObj (f i) z γ) y, xPlus - y⟫_ℝ + ⟪lam i, xPlus⟫_ℝ) =
        ⟪∇ (proxObj (f i) z γ) y + lam i, w - xPlus⟫_ℝ := by
      have h1 : ⟪∇ (proxObj (f i) z γ) y, w - y⟫_ℝ - ⟪∇ (proxObj (f i) z γ) y, xPlus - y⟫_ℝ =
          ⟪∇ (proxObj (f i) z γ) y, w - xPlus⟫_ℝ := by
        rw [← inner_sub_right]; congr 1; abel
      have h2 : ⟪lam i, w⟫_ℝ - ⟪lam i, xPlus⟫_ℝ = ⟪lam i, w - xPlus⟫_ℝ := by
        rw [← inner_sub_right]
      rw [inner_add_left]
      linarith
    have hquad : quadForm (B i) (w - y) - quadForm (B i) (xPlus - y) =
        2 * ⟪xPlus - y, mulVecLp (B i) (w - xPlus)⟫_ℝ + quadForm (B i) (w - xPlus) := by
      rw [show w - y = (xPlus - y) + (w - xPlus) by abel,
        quadForm_add_eq hB.isHermitian.isSymm]
      ring
    have hcross : ⟪mulVecLp (B i) (xPlus - y), w - xPlus⟫_ℝ =
        ⟪xPlus - y, mulVecLp (B i) (w - xPlus)⟫_ℝ := by
      rw [real_inner_comm (w - xPlus) (mulVecLp (B i) (xPlus - y)),
        inner_mulVecLp_comm hB.isHermitian.isSymm, real_inner_comm]
    rw [show (⟪∇ (proxObj (f i) z γ) y, w - y⟫_ℝ + ⟪lam i, w⟫_ℝ +
          (1 / 2 : ℝ) * quadForm (B i) (w - y)) -
        (⟪∇ (proxObj (f i) z γ) y, xPlus - y⟫_ℝ + ⟪lam i, xPlus⟫_ℝ +
          (1 / 2 : ℝ) * quadForm (B i) (xPlus - y)) =
        ((⟪∇ (proxObj (f i) z γ) y, w - y⟫_ℝ + ⟪lam i, w⟫_ℝ) -
          (⟪∇ (proxObj (f i) z γ) y, xPlus - y⟫_ℝ + ⟪lam i, xPlus⟫_ℝ)) +
          (1 / 2 : ℝ) * (quadForm (B i) (w - y) - quadForm (B i) (xPlus - y)) by ring,
      hlin, hstat, inner_neg_left, hcross, hquad]
    ring
  refine ⟨fun w _ ↦ ?_, fun w hw ↦ ?_⟩
  · have hd := hdiff w
    have hnn : 0 ≤ (1 / 2 : ℝ) * quadForm (B i) (w - xPlus) :=
      mul_nonneg (by norm_num) (quadForm_nonneg_of_posSemidef hB.posSemidef _)
    exact sub_nonneg.mp (by linarith)
  · have hd := hdiff w
    by_contra hne
    have hpos : 0 < (1 / 2 : ℝ) * quadForm (B i) (w - xPlus) :=
      mul_pos (by norm_num) (quadForm_pos_of_posDef hB (sub_ne_zero.mpr hne))
    linarith

/-- Specialization of `localStepCaladin` to $B_i = \rho I$ ($\rho \ne 0$) yields
`localStepCadmm` (`\eqref{eq: local update3}`). -/
theorem localStepCaladin_smul_one_eq_localStepCadmm (f : ι → EuclideanSpace ℝ κ → ℝ)
    (z : EuclideanSpace ℝ κ) (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (y : EuclideanSpace ℝ κ)
    (lam : ι → EuclideanSpace ℝ κ) :
    localStepCaladin f z γ (fun _ ↦ ρ • (1 : Matrix κ κ ℝ)) y lam =
      localStepCadmm f z γ ρ y lam := by
  ext i j
  simp [localStepCaladin_apply, localStepCadmm_apply, mulVecLp_smul_one_inv hρ]

/-- Appendix A CALADIN-Prox local update `\eqref{eq: local update0}` retaining the exact
proximal quadratic term: $(B_i + \gamma I)^{-1}(\gamma z + B_i y - \lambda_i - \nabla f_i(y))$. -/
noncomputable def localStepCaladinExactProx (f : ι → EuclideanSpace ℝ κ → ℝ)
    (z : EuclideanSpace ℝ κ) (γ : ℝ) (B : ι → Matrix κ κ ℝ) (y : EuclideanSpace ℝ κ)
    (lam : ι → EuclideanSpace ℝ κ) : ι → EuclideanSpace ℝ κ :=
  fun i ↦ mulVecLp (B i + γ • (1 : Matrix κ κ ℝ))⁻¹
    (γ • z + mulVecLp (B i) y - lam i - ∇ (f i) y)

lemma localStepCaladinExactProx_def (f : ι → EuclideanSpace ℝ κ → ℝ) (z : EuclideanSpace ℝ κ)
    (γ : ℝ) (B : ι → Matrix κ κ ℝ) (y : EuclideanSpace ℝ κ) (lam : ι → EuclideanSpace ℝ κ) :
    localStepCaladinExactProx f z γ B y lam = fun i ↦
      mulVecLp (B i + γ • (1 : Matrix κ κ ℝ))⁻¹
        (γ • z + mulVecLp (B i) y - lam i - ∇ (f i) y) := rfl

@[simp, grind =] lemma localStepCaladinExactProx_apply (f : ι → EuclideanSpace ℝ κ → ℝ)
    (z : EuclideanSpace ℝ κ) (γ : ℝ) (B : ι → Matrix κ κ ℝ) (y : EuclideanSpace ℝ κ)
    (lam : ι → EuclideanSpace ℝ κ) (i : ι) :
    localStepCaladinExactProx f z γ B y lam i =
      mulVecLp (B i + γ • (1 : Matrix κ κ ℝ))⁻¹
        (γ • z + mulVecLp (B i) y - lam i - ∇ (f i) y) := rfl

/-- First-order optimality equation for the Appendix A exact-proximal update
`\eqref{eq: local update0}`: $\nabla f_i(y) + \gamma(x_i^+ - z) + \lambda_i + B_i(x_i^+ - y) = 0$.
-/
theorem localStepCaladinExactProx_optimality_eq {f : ι → EuclideanSpace ℝ κ → ℝ}
    {z y : EuclideanSpace ℝ κ} {γ : ℝ} {B : ι → Matrix κ κ ℝ} {lam : ι → EuclideanSpace ℝ κ}
    {i : ι} (hB : (B i).PosDef) (hγ : 0 ≤ γ) :
    let xPlus := localStepCaladinExactProx f z γ B y lam i
    ∇ (f i) y + γ • (xPlus - z) + lam i + mulVecLp (B i) (xPlus - y) = 0 := by
  dsimp only
  set xPlus := localStepCaladinExactProx f z γ B y lam i
  have hBg : (B i + γ • (1 : Matrix κ κ ℝ)).PosDef := posDef_add_smul_one hB hγ
  have hmul : mulVecLp (B i + γ • (1 : Matrix κ κ ℝ)) xPlus =
      γ • z + mulVecLp (B i) y - lam i - ∇ (f i) y := by
    rw [show xPlus = localStepCaladinExactProx f z γ B y lam i from rfl,
      localStepCaladinExactProx_apply, mulVecLp_mulVecLp_inv hBg]
  rw [mulVecLp_add_matrix, mulVecLp_smul_matrix, mulVecLp_one] at hmul
  rw [smul_sub, mulVecLp_sub]
  have hmove : mulVecLp (B i) xPlus + γ • xPlus =
      γ • z + mulVecLp (B i) y - lam i - ∇ (f i) y := hmul
  calc ∇ (f i) y + (γ • xPlus - γ • z) + lam i + (mulVecLp (B i) xPlus - mulVecLp (B i) y)
      = (mulVecLp (B i) xPlus + γ • xPlus) -
          (γ • z + mulVecLp (B i) y - lam i - ∇ (f i) y) := by abel
    _ = 0 := sub_eq_zero.mpr hmove

/-- Multi-iteration Appendix A CALADIN-Prox local update `\eqref{eq: multi1}` starting at `y`. -/
noncomputable def localStepCaladinIter (f : ι → EuclideanSpace ℝ κ → ℝ) (z : EuclideanSpace ℝ κ)
    (γ : ℝ) (B : ι → Matrix κ κ ℝ) (y : EuclideanSpace ℝ κ)
    (lam : ι → EuclideanSpace ℝ κ) (n : ℕ) : ι → EuclideanSpace ℝ κ :=
  fun i ↦ (fun xPrev ↦ mulVecLp (B i + γ • (1 : Matrix κ κ ℝ))⁻¹
    (γ • z + mulVecLp (B i) y - lam i - ∇ (f i) xPrev))^[n] y

lemma localStepCaladinIter_one (f : ι → EuclideanSpace ℝ κ → ℝ) (z : EuclideanSpace ℝ κ)
    (γ : ℝ) (B : ι → Matrix κ κ ℝ) (y : EuclideanSpace ℝ κ) (lam : ι → EuclideanSpace ℝ κ) :
    localStepCaladinIter f z γ B y lam 1 = localStepCaladinExactProx f z γ B y lam := rfl

theorem localStepCaladinExactProx_smul_one (f : ι → EuclideanSpace ℝ κ → ℝ)
    (z : EuclideanSpace ℝ κ) {γ ρ : ℝ} (hsum : γ + ρ ≠ 0) (y : EuclideanSpace ℝ κ)
    (lam : ι → EuclideanSpace ℝ κ) :
    localStepCaladinExactProx f z γ (fun _ ↦ ρ • (1 : Matrix κ κ ℝ)) y lam =
      localStepCadmmExactProx f z γ ρ y lam := by
  ext i j
  have hmat : ρ • (1 : Matrix κ κ ℝ) + γ • (1 : Matrix κ κ ℝ) = (γ + ρ) • 1 := by
    rw [← add_smul, add_comm]
  simp only [localStepCaladinExactProx_apply, localStepCadmmExactProx_apply, hmat,
    mulVecLp_smul_one_inv hsum, mulVecLp_smul_matrix, mulVecLp_one]

end CaladinLocal

end LocalPrimalUpdates

/-! ### 3. Consensus Quadratic Program and Closed-Form Global Updates -/

section ConsensusStep

section ApproxSubgradAndDual

variable {ι κ : Type*} [Fintype κ]

/-- Approximate subgradient formula from `\eqref{eq: BFGS}` and Step 2 of Algorithm 1:
$g_i = B_i(y - x_i^+) - \lambda_i$. -/
def approxSubgrad (B : ι → Matrix κ κ ℝ) (y : EuclideanSpace ℝ κ)
    (xPlus lam : ι → EuclideanSpace ℝ κ) : ι → EuclideanSpace ℝ κ :=
  fun i ↦ mulVecLp (B i) (y - xPlus i) - lam i

lemma approxSubgrad_def (B : ι → Matrix κ κ ℝ) (y : EuclideanSpace ℝ κ)
    (xPlus lam : ι → EuclideanSpace ℝ κ) :
    approxSubgrad B y xPlus lam = fun i ↦ mulVecLp (B i) (y - xPlus i) - lam i := rfl

@[simp, grind =] lemma approxSubgrad_apply (B : ι → Matrix κ κ ℝ) (y : EuclideanSpace ℝ κ)
    (xPlus lam : ι → EuclideanSpace ℝ κ) (i : ι) :
    approxSubgrad B y xPlus lam i = mulVecLp (B i) (y - xPlus i) - lam i := rfl

/-- When $x_i^+$ is a local minimizer of the exact proximal local subproblem
$F_i^z(x_i) + \langle \lambda_i, x_i \rangle + \frac{1}{2}\|x_i - y\|_{B_i}^2$ with symmetric
$B_i$, `approxSubgrad B y xPlus lam i` coincides exactly with $\nabla F_i^z(x_i^+)$. -/
theorem approxSubgrad_eq_gradient_of_isLocalMin {f : ι → EuclideanSpace ℝ κ → ℝ}
    {z y : EuclideanSpace ℝ κ} {γ : ℝ} {B : ι → Matrix κ κ ℝ} {xPlus lam : ι → EuclideanSpace ℝ κ}
    {i : ι} (hB : (B i).IsSymm) (hf : DifferentiableAt ℝ (f i) (xPlus i))
    (hmin : IsLocalMin (fun w : EuclideanSpace ℝ κ ↦
      proxObj (f i) z γ w + ⟪lam i, w⟫_ℝ + (1 / 2 : ℝ) * quadForm (B i) (w - y)) (xPlus i)) :
    approxSubgrad B y xPlus lam i = ∇ (proxObj (f i) z γ) (xPlus i) := by
  have h1 : HasGradientAt (proxObj (f i) z γ) (∇ (proxObj (f i) z γ) (xPlus i)) (xPlus i) :=
    (differentiableAt_proxObj γ hf).hasGradientAt
  have h2 : HasGradientAt (fun w : EuclideanSpace ℝ κ ↦ ⟪lam i, w⟫_ℝ) (lam i) (xPlus i) := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ) (lam i)).hasFDerivAt
  have h3 := hasGradientAt_half_quadForm_sub hB y (xPlus i)
  have htot : HasGradientAt (fun w : EuclideanSpace ℝ κ ↦
      proxObj (f i) z γ w + ⟪lam i, w⟫_ℝ + (1 / 2 : ℝ) * quadForm (B i) (w - y))
      (∇ (proxObj (f i) z γ) (xPlus i) + lam i + mulVecLp (B i) (xPlus i - y)) (xPlus i) := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add, map_add]
    exact (h1.hasFDerivAt.add h2.hasFDerivAt).add h3.hasFDerivAt
  have hfderiv : fderiv ℝ (fun w : EuclideanSpace ℝ κ ↦
      proxObj (f i) z γ w + ⟪lam i, w⟫_ℝ + (1 / 2 : ℝ) * quadForm (B i) (w - y)) (xPlus i) = 0 :=
    hmin.fderiv_eq_zero
  have hgrad0 : ∇ (proxObj (f i) z γ) (xPlus i) + lam i + mulVecLp (B i) (xPlus i - y) = 0 := by
    rw [← htot.gradient, gradient, hfderiv, map_zero]
  rw [approxSubgrad_apply, show y - xPlus i = -(xPlus i - y) by abel, mulVecLp_neg]
  exact eq_of_sub_eq_zero (by rw [show -mulVecLp (B i) (xPlus i - y) - lam i -
    ∇ (proxObj (f i) z γ) (xPlus i) = -(∇ (proxObj (f i) z γ) (xPlus i) + lam i +
    mulVecLp (B i) (xPlus i - y)) by abel, hgrad0, neg_zero])

/-- Consensus QP dual multiplier from Step 4 of Algorithm 1 and Appendix D:
$\lambda_i^+ = B_i(x_i^+ - y^+) - g_i$, equivalently $B_i(y^+ - x_i^+) + g_i + \lambda_i^+ = 0$.
-/
def consensusDualCaladin (B : ι → Matrix κ κ ℝ) (g : ι → EuclideanSpace ℝ κ)
    (xPlus : ι → EuclideanSpace ℝ κ) (yPlus : EuclideanSpace ℝ κ) :
    ι → EuclideanSpace ℝ κ :=
  fun i ↦ mulVecLp (B i) (xPlus i - yPlus) - g i

lemma consensusDualCaladin_def (B : ι → Matrix κ κ ℝ) (g : ι → EuclideanSpace ℝ κ)
    (xPlus : ι → EuclideanSpace ℝ κ) (yPlus : EuclideanSpace ℝ κ) :
    consensusDualCaladin B g xPlus yPlus =
      fun i ↦ mulVecLp (B i) (xPlus i - yPlus) - g i := rfl

@[simp, grind =] lemma consensusDualCaladin_apply (B : ι → Matrix κ κ ℝ)
    (g : ι → EuclideanSpace ℝ κ) (xPlus : ι → EuclideanSpace ℝ κ)
    (yPlus : EuclideanSpace ℝ κ) (i : ι) :
    consensusDualCaladin B g xPlus yPlus i = mulVecLp (B i) (xPlus i - yPlus) - g i := rfl

lemma consensusDualCaladin_smul_one [DecidableEq κ] (ρ : ℝ) (xPlus lam : ι → EuclideanSpace ℝ κ)
    (yPlus : EuclideanSpace ℝ κ) (i : ι) :
    consensusDualCaladin (fun _ ↦ ρ • (1 : Matrix κ κ ℝ)) (fun j ↦ -lam j) xPlus yPlus i =
      lam i + ρ • (xPlus i - yPlus) := by
  rw [consensusDualCaladin_apply, mulVecLp_smul_matrix, mulVecLp_one, sub_neg_eq_add, add_comm]

end ApproxSubgradAndDual

section CadmmGlobal

variable {ι κ : Type*} [Fintype ι]

/-- Closed-form global consensus update `\eqref{eq: ADMM global}` of CADMM-Prox:
$y^+ = \frac{1}{N\rho + \beta}(\beta y^- + \sum_i (\rho x_i^+ + \lambda_i))$. -/
noncomputable def consensusStepCadmm (ρ β : ℝ) (yPrev : EuclideanSpace ℝ κ)
    (xPlus lam : ι → EuclideanSpace ℝ κ) : EuclideanSpace ℝ κ :=
  ((Fintype.card ι : ℝ) * ρ + β)⁻¹ • (β • yPrev + ∑ i : ι, (ρ • xPlus i + lam i))

lemma consensusStepCadmm_def (ρ β : ℝ) (yPrev : EuclideanSpace ℝ κ)
    (xPlus lam : ι → EuclideanSpace ℝ κ) :
    consensusStepCadmm ρ β yPrev xPlus lam =
      ((Fintype.card ι : ℝ) * ρ + β)⁻¹ • (β • yPrev + ∑ i : ι, (ρ • xPlus i + lam i)) := rfl

end CadmmGlobal

section CaladinGlobal

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Objective of the CALADIN-Prox consensus QP `\eqref{eq: consensus QP1}`:
$\sum_i (\frac{1}{2}\Delta\bar{x}_i^\top B_i \Delta\bar{x}_i + g_i^\top \Delta\bar{x}_i) +
\frac{\beta}{2}\|y - y^-\|^2$. -/
noncomputable def consensusQPObj (B : ι → Matrix κ κ ℝ) (g : ι → EuclideanSpace ℝ κ) (β : ℝ)
    (yPrev : EuclideanSpace ℝ κ) (p : (ι → EuclideanSpace ℝ κ) × EuclideanSpace ℝ κ) : ℝ :=
  ∑ i : ι, ((1 / 2 : ℝ) * quadForm (B i) (p.1 i) + ⟪g i, p.1 i⟫_ℝ) +
    (β / 2) * ‖p.2 - yPrev‖ ^ 2

lemma consensusQPObj_def (B : ι → Matrix κ κ ℝ) (g : ι → EuclideanSpace ℝ κ) (β : ℝ)
    (yPrev : EuclideanSpace ℝ κ) (p : (ι → EuclideanSpace ℝ κ) × EuclideanSpace ℝ κ) :
    consensusQPObj B g β yPrev p =
      ∑ i : ι, ((1 / 2 : ℝ) * quadForm (B i) (p.1 i) + ⟪g i, p.1 i⟫_ℝ) +
        (β / 2) * ‖p.2 - yPrev‖ ^ 2 := rfl

variable [DecidableEq κ]

/-- Closed-form global consensus update `\eqref{eq: y_ALADIN}` of CALADIN-Prox:
$y^+ = (\sum_i B_i + \beta I)^{-1}(\beta y^- + \sum_i (B_i x_i^+ - g_i))$. -/
noncomputable def consensusStepCaladin (B : ι → Matrix κ κ ℝ) (g : ι → EuclideanSpace ℝ κ)
    (β : ℝ) (yPrev : EuclideanSpace ℝ κ) (xPlus : ι → EuclideanSpace ℝ κ) :
    EuclideanSpace ℝ κ :=
  mulVecLp ((∑ i : ι, B i) + β • (1 : Matrix κ κ ℝ))⁻¹
    (β • yPrev + ∑ i : ι, (mulVecLp (B i) (xPlus i) - g i))

lemma consensusStepCaladin_def (B : ι → Matrix κ κ ℝ) (g : ι → EuclideanSpace ℝ κ)
    (β : ℝ) (yPrev : EuclideanSpace ℝ κ) (xPlus : ι → EuclideanSpace ℝ κ) :
    consensusStepCaladin B g β yPrev xPlus =
      mulVecLp ((∑ i : ι, B i) + β • (1 : Matrix κ κ ℝ))⁻¹
        (β • yPrev + ∑ i : ι, (mulVecLp (B i) (xPlus i) - g i)) := rfl

/-- First-order optimality and dual sum identity for the consensus QP `\eqref{eq: consensus QP1}`
and closed-form solution `\eqref{eq: y_ALADIN}`:
$B_i(y^+ - x_i^+) + g_i + \lambda_i^+ = 0$ and $\sum_i \lambda_i^+ = \beta(y^+ - y^-)$. -/
theorem consensusStepCaladin_stationarity [Nonempty ι] {B : ι → Matrix κ κ ℝ}
    (hB : ∀ i, (B i).PosDef) (g : ι → EuclideanSpace ℝ κ) {β : ℝ} (hβ : 0 ≤ β)
    (yPrev : EuclideanSpace ℝ κ) (xPlus : ι → EuclideanSpace ℝ κ) :
    let yPlus := consensusStepCaladin B g β yPrev xPlus
    let lamPlus := consensusDualCaladin B g xPlus yPlus
    (∀ i : ι, mulVecLp (B i) (yPlus - xPlus i) + g i + lamPlus i = 0) ∧
      ∑ i : ι, lamPlus i = β • (yPlus - yPrev) := by
  dsimp only
  set yPlus := consensusStepCaladin B g β yPrev xPlus
  set lamPlus := consensusDualCaladin B g xPlus yPlus
  have hsum_pd : ((∑ i : ι, B i) + β • (1 : Matrix κ κ ℝ)).PosDef :=
    posDef_sum_add_smul_one hB hβ
  have hmul : mulVecLp ((∑ i : ι, B i) + β • (1 : Matrix κ κ ℝ)) yPlus =
      β • yPrev + ∑ i : ι, (mulVecLp (B i) (xPlus i) - g i) := by
    rw [show yPlus = consensusStepCaladin B g β yPrev xPlus from rfl,
      consensusStepCaladin_def, mulVecLp_mulVecLp_inv hsum_pd]
  rw [mulVecLp_add_matrix, mulVecLp_sum, mulVecLp_smul_matrix, mulVecLp_one] at hmul
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [show lamPlus = consensusDualCaladin B g xPlus yPlus from rfl,
      consensusDualCaladin_apply, show xPlus i - yPlus = -(yPlus - xPlus i) by abel,
      mulVecLp_neg]
    abel
  · have hsum_lam : ∑ i : ι, lamPlus i =
        (∑ i : ι, (mulVecLp (B i) (xPlus i) - g i)) - ∑ i : ι, mulVecLp (B i) yPlus := by
      simp only [lamPlus, consensusDualCaladin_apply, mulVecLp_sub, Finset.sum_sub_distrib]
      abel
    rw [hsum_lam, smul_sub]
    exact eq_of_sub_eq_zero (by rw [show (∑ i : ι, (mulVecLp (B i) (xPlus i) - g i)) -
      (∑ i : ι, mulVecLp (B i) yPlus) - (β • yPlus - β • yPrev) =
      (β • yPrev + ∑ i : ι, (mulVecLp (B i) (xPlus i) - g i)) -
      ((∑ i : ι, mulVecLp (B i) yPlus) + β • yPlus) by abel, hmul, sub_self])

/-- The pair `(fun i ↦ yPlus - xPlus i, yPlus)` generated by `consensusStepCaladin` is the
unique global minimizer of `consensusQPObj B g β yPrev` over the consensus constraint set. -/
theorem isMinOn_consensusQPObj_caladin [Nonempty ι] {B : ι → Matrix κ κ ℝ}
    (hB : ∀ i, (B i).PosDef) (g : ι → EuclideanSpace ℝ κ) {β : ℝ} (hβ : 0 ≤ β)
    (yPrev : EuclideanSpace ℝ κ) (xPlus : ι → EuclideanSpace ℝ κ) :
    let yPlus := consensusStepCaladin B g β yPrev xPlus
    let pStar : (ι → EuclideanSpace ℝ κ) × EuclideanSpace ℝ κ := (fun i ↦ yPlus - xPlus i, yPlus)
    IsMinOn (consensusQPObj B g β yPrev) {p | ∀ i, p.1 i + xPlus i = p.2} pStar ∧
      ∀ p, p ∈ {p : (ι → EuclideanSpace ℝ κ) × EuclideanSpace ℝ κ | ∀ i, p.1 i + xPlus i = p.2} →
        consensusQPObj B g β yPrev p = consensusQPObj B g β yPrev pStar → p = pStar := by
  dsimp only
  set yPlus := consensusStepCaladin B g β yPrev xPlus
  set pStar : (ι → EuclideanSpace ℝ κ) × EuclideanSpace ℝ κ := (fun i ↦ yPlus - xPlus i, yPlus)
  obtain ⟨hstat, hlam_sum⟩ := consensusStepCaladin_stationarity hB g hβ yPrev xPlus
  set lamPlus := consensusDualCaladin B g xPlus yPlus
  have hdiff : ∀ p : (ι → EuclideanSpace ℝ κ) × EuclideanSpace ℝ κ,
      (∀ i, p.1 i + xPlus i = p.2) →
      consensusQPObj B g β yPrev p - consensusQPObj B g β yPrev pStar =
        (1 / 2 : ℝ) * ∑ i : ι, quadForm (B i) (p.2 - yPlus) +
          (β / 2) * ‖p.2 - yPlus‖ ^ 2 := fun p hp ↦ by
    set d := p.2 - yPlus
    have hp1 : ∀ i, p.1 i = (yPlus - xPlus i) + d := fun i ↦ by
      have hi := hp i
      dsimp only [d]
      exact eq_of_sub_eq_zero (by rw [← hi]; abel)
    have hsum_i : ∀ i : ι,
        ((1 / 2 : ℝ) * quadForm (B i) (p.1 i) + ⟪g i, p.1 i⟫_ℝ) -
          ((1 / 2 : ℝ) * quadForm (B i) (yPlus - xPlus i) + ⟪g i, yPlus - xPlus i⟫_ℝ) =
          (1 / 2 : ℝ) * quadForm (B i) d - ⟪lamPlus i, d⟫_ℝ := fun i ↦ by
      have hg : g i = -(mulVecLp (B i) (yPlus - xPlus i) + lamPlus i) :=
        eq_neg_of_add_eq_zero_left (by rw [← hstat i]; abel)
      rw [hp1 i, quadForm_add_eq (hB i).isHermitian.isSymm, inner_add_right,
        real_inner_comm (yPlus - xPlus i), hg, inner_neg_left, inner_add_left,
        inner_mulVecLp_comm (hB i).isHermitian.isSymm (yPlus - xPlus i) d,
        real_inner_comm d (mulVecLp (B i) (yPlus - xPlus i))]
      ring
    have hsum_tot : ∑ i : ι, ((1 / 2 : ℝ) * quadForm (B i) (p.1 i) + ⟪g i, p.1 i⟫_ℝ) -
        ∑ i : ι, ((1 / 2 : ℝ) * quadForm (B i) (yPlus - xPlus i) + ⟪g i, yPlus - xPlus i⟫_ℝ) =
        (1 / 2 : ℝ) * (∑ i : ι, quadForm (B i) d) - β * ⟪yPlus - yPrev, d⟫_ℝ := by
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ ↦ hsum_i i,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_inner, hlam_sum, real_inner_smul_left]
    have hbeta : (β / 2) * ‖p.2 - yPrev‖ ^ 2 - (β / 2) * ‖yPlus - yPrev‖ ^ 2 =
        β * ⟪yPlus - yPrev, d⟫_ℝ + (β / 2) * ‖d‖ ^ 2 := by
      rw [show p.2 - yPrev = (yPlus - yPrev) + d by dsimp only [d]; abel, norm_add_sq_real]
      ring
    rw [consensusQPObj_def, consensusQPObj_def]
    dsimp only [pStar]
    linarith [hsum_tot, hbeta]
  refine ⟨fun p hp ↦ ?_, fun p hp hpeq ↦ ?_⟩
  · have hd := hdiff p hp
    have hnn1 : 0 ≤ (1 / 2 : ℝ) * ∑ i : ι, quadForm (B i) (p.2 - yPlus) :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦
        quadForm_nonneg_of_posSemidef (hB i).posSemidef _)
    have hnn2 : 0 ≤ (β / 2) * ‖p.2 - yPlus‖ ^ 2 := by positivity
    exact sub_nonneg.mp (by linarith)
  · have hd := hdiff p hp
    have h2_eq : p.2 = yPlus := by
      by_contra hne
      obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
      have hpos_i₀ : 0 < quadForm (B i₀) (p.2 - yPlus) :=
        quadForm_pos_of_posDef (hB i₀) (sub_ne_zero.mpr hne)
      have hsum_pos : 0 < ∑ i : ι, quadForm (B i) (p.2 - yPlus) :=
        Finset.sum_pos' (fun i _ ↦ quadForm_nonneg_of_posSemidef (hB i).posSemidef _)
          ⟨i₀, Finset.mem_univ i₀, hpos_i₀⟩
      have hnn2 : 0 ≤ (β / 2) * ‖p.2 - yPlus‖ ^ 2 := by positivity
      linarith
    dsimp only [pStar]
    ext1
    · ext i; have hi := hp i; rw [h2_eq] at hi; exact eq_of_sub_eq_zero (by rw [← hi]; abel_nf)
    · exact h2_eq

/-- Specialization of `consensusStepCaladin` to $B_i = \rho I$ and $g_i = -\lambda_i$
yields `consensusStepCadmm` (`\eqref{eq: ADMM global}`). -/
theorem consensusStepCaladin_smul_one_eq_consensusStepCadmm {ρ β : ℝ}
    (hden : (Fintype.card ι : ℝ) * ρ + β ≠ 0) (yPrev : EuclideanSpace ℝ κ)
    (xPlus lam : ι → EuclideanSpace ℝ κ) :
    consensusStepCaladin (fun _ ↦ ρ • (1 : Matrix κ κ ℝ)) (fun i ↦ -lam i) β yPrev xPlus =
      consensusStepCadmm ρ β yPrev xPlus lam := by
  rw [consensusStepCaladin_def, sum_smul_one_add_smul_one, mulVecLp_smul_one_inv hden,
    consensusStepCadmm_def]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mulVecLp_smul_matrix, mulVecLp_one, sub_neg_eq_add]

end CaladinGlobal

end ConsensusStep

/-! ### 4. Bi-level Globalization Algorithms: CALADIN-Prox and CADMM-Prox -/

section Algorithms

section PenaltyAndUpper

variable {ι κ : Type*} [Fintype κ]

/-- Monotone $\ell_\infty$ dual-norm penalty update (Step 4 of Algorithm 1 and Step 3 of
Algorithm 2): $\sigma_i^+ = \max(\sigma_i, \|\lambda_i^+\|_\infty)$. -/
noncomputable def updatePenaltySigma (σ : ι → ℝ) (lamPlus : ι → EuclideanSpace ℝ κ) :
    ι → ℝ :=
  fun i ↦ if σ i < lInfNorm (lamPlus i) then lInfNorm (lamPlus i) else σ i

lemma updatePenaltySigma_def (σ : ι → ℝ) (lamPlus : ι → EuclideanSpace ℝ κ) :
    updatePenaltySigma σ lamPlus =
      fun i ↦ if σ i < lInfNorm (lamPlus i) then lInfNorm (lamPlus i) else σ i := rfl

@[simp, grind =] lemma updatePenaltySigma_apply (σ : ι → ℝ)
    (lamPlus : ι → EuclideanSpace ℝ κ) (i : ι) :
    updatePenaltySigma σ lamPlus i = max (σ i) (lInfNorm (lamPlus i)) := by
  rw [updatePenaltySigma_def]
  dsimp only
  split_ifs with h
  · exact (max_eq_right h.le).symm
  · exact (max_eq_left (not_lt.mp h)).symm

lemma lInfNorm_le_updatePenaltySigma (σ : ι → ℝ) (lamPlus : ι → EuclideanSpace ℝ κ) (i : ι) :
    lInfNorm (lamPlus i) ≤ updatePenaltySigma σ lamPlus i := by
  simp only [updatePenaltySigma_apply, le_max_right]

lemma le_updatePenaltySigma (σ : ι → ℝ) (lamPlus : ι → EuclideanSpace ℝ κ) (i : ι) :
    σ i ≤ updatePenaltySigma σ lamPlus i := by
  simp only [updatePenaltySigma_apply, le_max_left]

variable [Fintype ι]

/-- Upper-level global variable update (Step 5 of Algorithm 1 and Step 4 of Algorithm 2):
set $z^+ = y^+$ when $\Phi^{(z, y^+)}(y^+) < \Phi^{(z, y)}(y)$, otherwise keep $z^+ = z$. -/
noncomputable def upperGlobalUpdate (f : ι → EuclideanSpace ℝ κ → ℝ) (z : EuclideanSpace ℝ κ)
    (γ : ℝ) (σ : ι → ℝ) (y yPlus : EuclideanSpace ℝ κ) : EuclideanSpace ℝ κ :=
  if meritFun f z γ σ yPlus (fun _ ↦ yPlus) < meritFun f z γ σ y (fun _ ↦ y) then yPlus else z

lemma upperGlobalUpdate_def (f : ι → EuclideanSpace ℝ κ → ℝ) (z : EuclideanSpace ℝ κ)
    (γ : ℝ) (σ : ι → ℝ) (y yPlus : EuclideanSpace ℝ κ) :
    upperGlobalUpdate f z γ σ y yPlus =
      if meritFun f z γ σ yPlus (fun _ ↦ yPlus) < meritFun f z γ σ y (fun _ ↦ y) then
        yPlus else z := rfl

/-- The merit-function acceptance test $\Phi^{(z, y^+)}(y^+) < \Phi^{(z, y)}(y)$ in Algorithms 1
and 2 is equivalent to strict descent of `lowerLevelObj f z γ`. -/
theorem meritFun_const_lt_iff_lowerLevelObj_lt (f : ι → EuclideanSpace ℝ κ → ℝ)
    (z : EuclideanSpace ℝ κ) (γ : ℝ) (σ : ι → ℝ) (y yPlus : EuclideanSpace ℝ κ) :
    meritFun f z γ σ yPlus (fun _ ↦ yPlus) < meritFun f z γ σ y (fun _ ↦ y) ↔
      lowerLevelObj f z γ yPlus < lowerLevelObj f z γ y := by
  simp only [meritFun_const]

/-- One lower-level iteration of **CADMM-Prox** (Steps 1–3 of Algorithm
`\ref{alg: Globalization of ADMM}`), using `\eqref{eq: local update3}` and
`\eqref{eq: ADMM global}`. -/
noncomputable def IsCadmmProxLowerStep (f : ι → EuclideanSpace ℝ κ → ℝ)
    (z : EuclideanSpace ℝ κ) (γ ρ β : ℝ) (y : EuclideanSpace ℝ κ)
    (lam : ι → EuclideanSpace ℝ κ) (σ : ι → ℝ) (xPlus : ι → EuclideanSpace ℝ κ)
    (yPlus : EuclideanSpace ℝ κ) (lamPlus : ι → EuclideanSpace ℝ κ) (σPlus : ι → ℝ) : Prop :=
  xPlus = localStepCadmm f z γ ρ y lam ∧
    yPlus = consensusStepCadmm ρ β y xPlus lam ∧
    (∀ i : ι, lamPlus i = lam i + ρ • (xPlus i - yPlus)) ∧
    σPlus = updatePenaltySigma σ lamPlus

lemma isCadmmProxLowerStep_def (f : ι → EuclideanSpace ℝ κ → ℝ)
    (z : EuclideanSpace ℝ κ) (γ ρ β : ℝ) (y : EuclideanSpace ℝ κ)
    (lam : ι → EuclideanSpace ℝ κ) (σ : ι → ℝ) (xPlus : ι → EuclideanSpace ℝ κ)
    (yPlus : EuclideanSpace ℝ κ) (lamPlus : ι → EuclideanSpace ℝ κ) (σPlus : ι → ℝ) :
    IsCadmmProxLowerStep f z γ ρ β y lam σ xPlus yPlus lamPlus σPlus =
      (xPlus = localStepCadmm f z γ ρ y lam ∧
        yPlus = consensusStepCadmm ρ β y xPlus lam ∧
        (∀ i : ι, lamPlus i = lam i + ρ • (xPlus i - yPlus)) ∧
        σPlus = updatePenaltySigma σ lamPlus) := rfl

end PenaltyAndUpper

section CaladinStepSec

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- One lower-level iteration of **CALADIN-Prox** (Steps 1–4 of Algorithm
`\ref{alg: Globalization of ALADIN}`), using the linearized local step `\eqref{eq: local update}`.
-/
noncomputable def IsCaladinProxLowerStep (f : ι → EuclideanSpace ℝ κ → ℝ)
    (z : EuclideanSpace ℝ κ) (γ β : ℝ) (B : ι → Matrix κ κ ℝ) (y : EuclideanSpace ℝ κ)
    (lam : ι → EuclideanSpace ℝ κ) (σ : ι → ℝ) (xPlus : ι → EuclideanSpace ℝ κ)
    (g : ι → EuclideanSpace ℝ κ) (yPlus : EuclideanSpace ℝ κ)
    (lamPlus : ι → EuclideanSpace ℝ κ) (σPlus : ι → ℝ) : Prop :=
  xPlus = localStepCaladin f z γ B y lam ∧
    g = approxSubgrad B y xPlus lam ∧
    yPlus = consensusStepCaladin B g β y xPlus ∧
    lamPlus = consensusDualCaladin B g xPlus yPlus ∧
    σPlus = updatePenaltySigma σ lamPlus

lemma isCaladinProxLowerStep_def (f : ι → EuclideanSpace ℝ κ → ℝ)
    (z : EuclideanSpace ℝ κ) (γ β : ℝ) (B : ι → Matrix κ κ ℝ) (y : EuclideanSpace ℝ κ)
    (lam : ι → EuclideanSpace ℝ κ) (σ : ι → ℝ) (xPlus : ι → EuclideanSpace ℝ κ)
    (g : ι → EuclideanSpace ℝ κ) (yPlus : EuclideanSpace ℝ κ)
    (lamPlus : ι → EuclideanSpace ℝ κ) (σPlus : ι → ℝ) :
    IsCaladinProxLowerStep f z γ β B y lam σ xPlus g yPlus lamPlus σPlus =
      (xPlus = localStepCaladin f z γ B y lam ∧
        g = approxSubgrad B y xPlus lam ∧
        yPlus = consensusStepCaladin B g β y xPlus ∧
        lamPlus = consensusDualCaladin B g xPlus yPlus ∧
        σPlus = updatePenaltySigma σ lamPlus) := rfl

/-- Under $B_i = \rho I$ and dual substitution $g_i = -\lambda_i$, the CALADIN-Prox primal
consensus update `consensusStepCaladin` coincides with CADMM-Prox `consensusStepCadmm`, whereas
with Algorithm 1 Step 2's $g_i = \rho(y - x_i^+) - \lambda_i$ the two updates differ by the
local gradient residual (Remark 2). -/
theorem caladinProx_smul_one_yPlus_eq_cadmmProx {ρ β : ℝ}
    (hden : (Fintype.card ι : ℝ) * ρ + β ≠ 0) (y : EuclideanSpace ℝ κ)
    (xPlus lam : ι → EuclideanSpace ℝ κ) :
    consensusStepCaladin (fun _ ↦ ρ • (1 : Matrix κ κ ℝ)) (fun i ↦ -lam i) β y xPlus =
      consensusStepCadmm ρ β y xPlus lam :=
  consensusStepCaladin_smul_one_eq_consensusStepCadmm hden y xPlus lam

end CaladinStepSec

end Algorithms

end Papers.arxiv_2309_02660
