module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengjing Wang, Peipei Tang, Wenling He,
   Meixia Lin, "Learning the Hub Graphical Lasso Model with the Structured Sparsity via an
   Efficient Algorithm", arXiv:2308.08852, https://arxiv.org/abs/2308.08852, DOI:
   https://doi.org/10.1007/s10915-025-02922-0. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2308_08852/README.md.
-/

public import PaperLib.Optimization.FirstOrder.SemismoothChainRule
public import Papers.arxiv_2308_08852.SpectralProx
public import Papers.arxiv_2308_08852.ProximalAndJacobians

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Compact

/-!
# Semismooth Newton Method for the ALM Subproblem and Superlinear Convergence

This module formalizes the reduced Semismooth Newton (`SSN`) subproblem `Φ(Y)`, its gradient
`∇Φ(Y)`, its symmetrized surrogate generalized Jacobian multifunction `V(Y)`, symmetry
counterexamples for the unsymmetrized expressions in Section 3.2.3, Lipschitz-gradient smoothness,
uniform positive definiteness and strong convexity on bounded balls, coercivity and unique
minimizer existence, strong semismoothness of `∇Φ` with respect to `V`, the repaired Algorithm 3
(`IsSsnSeq`) with Theorem 3 global and local Q-superlinear convergence (`ssn_convergence`), and an
explicit `2 × 2` joint non-vacuity witness. All declarations and proofs rely solely on standard
Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_08852

open Filter Set Optimization TauCeti
open scoped Matrix InnerProductSpace Matrix.Norms.Frobenius NNReal Topology Gradient Pointwise

private lemma projLinfBall_coord {d : Type*} (L : ℝ) (x : EuclideanSpace ℝ d) (i : d) :
    projLinfBall L x i = max (-L) (min L (x i)) := rfl

private lemma projClosedBallJacobian_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (L : ℝ) (x : H) :
    projClosedBallJacobian L x =
      if ‖x‖ < L then {ContinuousLinearMap.id ℝ H}
      else if ‖x‖ = L then
        {ContinuousLinearMap.id ℝ H - (t / L ^ 2) • rankOneCLM x x | t ∈ Icc (0 : ℝ) 1}
      else {(L / ‖x‖) • (ContinuousLinearMap.id ℝ H -
        (1 / ‖x‖ ^ 2) • rankOneCLM x x)} := rfl

private lemma hasGradientAt_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f₁ f₂ : E → ℝ} {g₁ g₂ x : E}
    (h₁ : HasGradientAt f₁ g₁ x) (h₂ : HasGradientAt f₂ g₂ x) :
    HasGradientAt (fun y ↦ f₁ y + f₂ y) (g₁ + g₂) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact (hasGradientAt_iff_hasFDerivAt.mp h₁).add (hasGradientAt_iff_hasFDerivAt.mp h₂)

private lemma hasGradientAt_sub_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {g x : E} (c : ℝ) (h : HasGradientAt f g x) :
    HasGradientAt (fun y ↦ f y - c) g x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (hasGradientAt_iff_hasFDerivAt.mp h).sub_const c

private lemma mem_closedBall_zero {E : Type*} [SeminormedAddCommGroup E] {x : E} {r : ℝ} :
    x ∈ Metric.closedBall (0 : E) r ↔ ‖x‖ ≤ r := by
  rw [Metric.mem_closedBall, dist_zero_right]

section
variable {p : ℕ}

/-! ### Reduced SSN Subproblem, Gradient, and Surrogate Generalized Jacobian -/

/-- Reduced unconstrained SSN subproblem objective `Φ(Y)` on `SymMatrix p`. -/
def ssnSubproblemObj (S : SymMatrix p) (D : Finset (Fin p))
    (lam₁ lam₂ lam₃ lam₄ lam₅ σ : ℝ) (ΘBar ZBar : SymMatrix p)
    (VBar : Matrix (Fin p) (Fin p) ℝ) (Y : SymMatrix p) : ℝ :=
  σ * (TauCeti.moreauEnvelope
        (fun Ω : SymMatrix p ↦ ((σ⁻¹ : ℝ) : EReal) * symNegLogDet Ω) 1 (S + Y - σ⁻¹ • ΘBar) +
      TauCeti.moreauEnvelope
        (fun Γ : SymMatrix p ↦ ((σ⁻¹ : ℝ) : EReal) * glConjugate lam₁ Γ) 1 (Y + σ⁻¹ • ZBar) +
      TauCeti.moreauEnvelope
        (fun Λ : Matrix (Fin p) (Fin p) ℝ ↦
          ((σ⁻¹ : ℝ) : EReal) * hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ) 1
        (symSumAdjCLM p Y + σ⁻¹ • VBar)) -
    (1 / (2 * σ)) * (‖ΘBar‖ ^ 2 + ‖ZBar‖ ^ 2 + ‖VBar‖ ^ 2) - (p : ℝ)

theorem ssnSubproblemObj_def (S : SymMatrix p) (D : Finset (Fin p))
    (lam₁ lam₂ lam₃ lam₄ lam₅ σ : ℝ) (ΘBar ZBar : SymMatrix p)
    (VBar : Matrix (Fin p) (Fin p) ℝ) (Y : SymMatrix p) :
    ssnSubproblemObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar Y =
      σ * (TauCeti.moreauEnvelope
            (fun Ω : SymMatrix p ↦ ((σ⁻¹ : ℝ) : EReal) * symNegLogDet Ω) 1 (S + Y - σ⁻¹ • ΘBar) +
          TauCeti.moreauEnvelope
            (fun Γ : SymMatrix p ↦ ((σ⁻¹ : ℝ) : EReal) * glConjugate lam₁ Γ) 1 (Y + σ⁻¹ • ZBar) +
          TauCeti.moreauEnvelope
            (fun Λ : Matrix (Fin p) (Fin p) ℝ ↦
              ((σ⁻¹ : ℝ) : EReal) * hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ) 1
            (symSumAdjCLM p Y + σ⁻¹ • VBar)) -
        (1 / (2 * σ)) * (‖ΘBar‖ ^ 2 + ‖ZBar‖ ^ 2 + ‖VBar‖ ^ 2) - (p : ℝ) := by rfl

/-- Exact symmetric gradient `∇Φ(Y)` of `ssnSubproblemObj` in `SymMatrix p`, repairing the
unsymmetrized `2 prox_{σR}(2σY + VBar)` term via `symSumCLM p`. -/
def gradSsnObj (S : SymMatrix p) (D : Finset (Fin p))
    (lam₁ lam₂ lam₃ lam₄ lam₅ σ : ℝ) (ΘBar ZBar : SymMatrix p)
    (VBar : Matrix (Fin p) (Fin p) ℝ) (Y : SymMatrix p) : SymMatrix p :=
  -phiPlus σ (-(σ • (S + Y)) + ΘBar) +
    proxGlPenalty (σ * lam₁) (σ • Y + ZBar) +
    symSumCLM p (proxHubGroup (σ • hubWeight1 D lam₂ lam₄) (σ • hubWeight2 D lam₃ lam₅)
      (symSumAdjCLM p (σ • Y) + VBar))

theorem gradSsnObj_def (S : SymMatrix p) (D : Finset (Fin p))
    (lam₁ lam₂ lam₃ lam₄ lam₅ σ : ℝ) (ΘBar ZBar : SymMatrix p)
    (VBar : Matrix (Fin p) (Fin p) ℝ) (Y : SymMatrix p) :
    gradSsnObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar Y =
      -phiPlus σ (-(σ • (S + Y)) + ΘBar) +
        proxGlPenalty (σ * lam₁) (σ • Y + ZBar) +
        symSumCLM p (proxHubGroup (σ • hubWeight1 D lam₂ lam₄) (σ • hubWeight2 D lam₃ lam₅)
          (symSumAdjCLM p (σ • Y) + VBar)) := by rfl

/-- Symmetrized surrogate generalized Jacobian multifunction `V(Y)` of `gradSsnObj` on
`SymMatrix p`, repairing the unsymmetrized `W^Q + 4 W^R` expression via `symSurrogateJacProxQ`
and `symSumCLM p ∘ WR ∘ symSumAdjCLM p`. -/
def ssnSurrogateJac (S : SymMatrix p) (D : Finset (Fin p))
    (lam₁ lam₂ lam₃ lam₄ lam₅ σ : ℝ) (ΘBar ZBar : SymMatrix p)
    (VBar : Matrix (Fin p) (Fin p) ℝ) (Y : SymMatrix p) :
    Set (SymMatrix p →L[ℝ] SymMatrix p) :=
  {W | ∃ WsQ ∈ symSurrogateJacProxQ (σ * lam₁) (σ • Y + ZBar),
    ∃ WR ∈ surrogateJacProxR (σ • hubWeight1 D lam₂ lam₄) (σ • hubWeight2 D lam₃ lam₅)
      (symSumAdjCLM p (σ • Y) + VBar),
    σ • (phiPlusDerivCLM σ (-(σ • (S + Y)) + ΘBar) + WsQ +
      (symSumCLM p).comp (WR.comp (symSumAdjCLM p))) = W}

theorem ssnSurrogateJac_def (S : SymMatrix p) (D : Finset (Fin p))
    (lam₁ lam₂ lam₃ lam₄ lam₅ σ : ℝ) (ΘBar ZBar : SymMatrix p)
    (VBar : Matrix (Fin p) (Fin p) ℝ) (Y : SymMatrix p) :
    ssnSurrogateJac S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar Y =
      {W | ∃ WsQ ∈ symSurrogateJacProxQ (σ * lam₁) (σ • Y + ZBar),
        ∃ WR ∈ surrogateJacProxR (σ • hubWeight1 D lam₂ lam₄) (σ • hubWeight2 D lam₃ lam₅)
          (symSumAdjCLM p (σ • Y) + VBar),
        σ • (phiPlusDerivCLM σ (-(σ • (S + Y)) + ΘBar) + WsQ +
          (symSumCLM p).comp (WR.comp (symSumAdjCLM p))) = W} := by rfl

@[simp, grind =]
theorem mem_ssnSurrogateJac_iff {S : SymMatrix p} {D : Finset (Fin p)}
    {lam₁ lam₂ lam₃ lam₄ lam₅ σ : ℝ} {ΘBar ZBar : SymMatrix p}
    {VBar : Matrix (Fin p) (Fin p) ℝ} {Y : SymMatrix p} {W : SymMatrix p →L[ℝ] SymMatrix p} :
    W ∈ ssnSurrogateJac S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar Y ↔
      ∃ WsQ ∈ symSurrogateJacProxQ (σ * lam₁) (σ • Y + ZBar),
        ∃ WR ∈ surrogateJacProxR (σ • hubWeight1 D lam₂ lam₄) (σ • hubWeight2 D lam₃ lam₅)
          (symSumAdjCLM p (σ • Y) + VBar),
        σ • (phiPlusDerivCLM σ (-(σ • (S + Y)) + ΘBar) + WsQ +
          (symSumCLM p).comp (WR.comp (symSumAdjCLM p))) = W := by rfl

/-- Uniform strong-convexity and coercivity modulus of `ssnSubproblemObj` and `ssnSurrogateJac`
on the closed ball `Metric.closedBall (0 : SymMatrix p) R`. -/
def ssnBallModulus (S ΘBar : SymMatrix p) (σ R : ℝ) : ℝ :=
  σ * (phiPlusScalar σ (-(σ * (‖S‖ + R) + ‖ΘBar‖)) /
    Real.sqrt ((σ * (‖S‖ + R) + ‖ΘBar‖) ^ 2 + 4 * σ))

theorem ssnBallModulus_def (S ΘBar : SymMatrix p) (σ R : ℝ) :
    ssnBallModulus S ΘBar σ R =
      σ * (phiPlusScalar σ (-(σ * (‖S‖ + R) + ‖ΘBar‖)) /
        Real.sqrt ((σ * (‖S‖ + R) + ‖ΘBar‖) ^ 2 + 4 * σ)) := by rfl

theorem ssnBallModulus_pos (S ΘBar : SymMatrix p) {σ R : ℝ} (hσ : 0 < σ) :
    0 < ssnBallModulus S ΘBar σ R := by
  rw [ssnBallModulus_def]
  exact mul_pos hσ (div_pos (phiPlusScalar_pos hσ _) (Real.sqrt_pos.mpr (by positivity)))

/-! ### Symmetry Errata Witnesses for Section 3.2.3 -/

/-- Counterexample showing that the paper's unsymmetrized gradient expression
`-phiPlus σ (-(σ • (S + Y)) + ΘBar) + proxGlPenalty (σ * lam₁) (σ • Y + ZBar) +
  2 • proxHubGroup ... (2σY + VBar)`
fails to be symmetric even on a `2 × 2` symmetric instance with `VBar = 0` when hub and non-hub
columns carry distinct penalties `D = {0}`. -/
theorem exists_nonsym_paper_gradSsnObj :
    ∃ (S ΘBar ZBar Y : SymMatrix 2) (VBar : Matrix (Fin 2) (Fin 2) ℝ) (D : Finset (Fin 2))
      (lam₁ lam₂ lam₃ lam₄ lam₅ σ : ℝ),
      0 < lam₁ ∧ 0 < lam₂ ∧ 0 < lam₃ ∧ 0 < lam₄ ∧ 0 < lam₅ ∧ lam₄ ≤ lam₂ ∧ lam₅ ≤ lam₃ ∧ 0 < σ ∧
      (S : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧ VBar.IsSymm ∧
      ¬ (((-phiPlus σ (-(σ • (S + Y)) + ΘBar) +
            proxGlPenalty (σ * lam₁) (σ • Y + ZBar) : SymMatrix 2) : Matrix (Fin 2) (Fin 2) ℝ) +
          (2 : ℝ) • proxHubGroup (σ • hubWeight1 D lam₂ lam₄) (σ • hubWeight2 D lam₃ lam₅)
            (symSumAdjCLM 2 (σ • Y) + VBar)).IsSymm := by
  let Ymat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 2
  have hYsym : Ymat.IsSymm := by ext i j; simp [Ymat, eq_comm]
  let Y : SymMatrix 2 := symOfIsSymm hYsym
  let D : Finset (Fin 2) := {0}
  refine ⟨symOne 2, 0, 0, Y, 0, D, 1, 1, 1, 1 / 2, 1 / 2, 1, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by simpa using Matrix.PosDef.one.posSemidef, Matrix.isSymm_zero, ?_⟩
  let w₁ : Fin 2 → ℝ := (1 : ℝ) • hubWeight1 D 1 (1 / 2)
  let w₂ : Fin 2 → ℝ := (1 : ℝ) • hubWeight2 D 1 (1 / 2)
  let M : Matrix (Fin 2) (Fin 2) ℝ := symSumAdjCLM 2 ((1 : ℝ) • Y) + 0
  have hM01 : M 0 1 = 4 := by simp [M, Y, Ymat]; norm_num
  have hM10 : M 1 0 = 4 := by simp [M, Y, Ymat]; norm_num
  have hw₁0 : w₁ 0 = 1 / 2 := by simp [w₁, D]
  have hw₁1 : w₁ 1 = 1 := by simp [w₁, D]
  have hw₂0 : w₂ 0 = 1 / 2 := by simp [w₂, D]
  have hw₂1 : w₂ 1 = 1 := by simp [w₂, D]
  let P : Matrix (Fin 2) (Fin 2) ℝ := proxPsi w₁ M
  have hP10 : P 1 0 = 7 / 2 := by
    simp only [P, proxPsi_apply, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      projBlockLinf_apply, offDiagStackCLM_apply, projLinfBall_coord, offDiagColCLM_apply,
      hM10, hw₁0]
    norm_num
  have hP01 : P 0 1 = 3 := by
    simp only [P, proxPsi_apply, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte,
      projBlockLinf_apply, offDiagStackCLM_apply, projLinfBall_coord, offDiagColCLM_apply,
      hM01, hw₁1]
    norm_num
  have hcol0 : ‖offDiagColCLM 0 P‖ = 7 / 2 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [hP10]
  have hcol1 : ‖offDiagColCLM 1 P‖ = 3 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [hP01]
  have hR10 : proxHubGroup w₁ w₂ M 1 0 = 3 := by
    rw [proxHubGroup_apply, proxPhi_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide : (1 : Fin 2) ≠ 0)),
      projBlockL2_apply_ite, offDiagStackCLM_apply, hcol0, hw₂0]
    have hlt : (1 / 2 : ℝ) < 7 / 2 := by norm_num
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
    simp only [P, PiLp.smul_apply, smul_eq_mul, offDiagColCLM_apply,
      show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at hP10 ⊢
    rw [hP10]; norm_num
  have hR01 : proxHubGroup w₁ w₂ M 0 1 = 2 := by
    rw [proxHubGroup_apply, proxPhi_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide : (0 : Fin 2) ≠ 1)),
      projBlockL2_apply_ite, offDiagStackCLM_apply, hcol1, hw₂1]
    have hlt : (1 : ℝ) < 3 := by norm_num
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
    simp only [P, PiLp.smul_apply, smul_eq_mul, offDiagColCLM_apply,
      show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte] at hP01 ⊢
    rw [hP01]; norm_num
  intro hsym
  have heq := congrFun (congrFun hsym 0) 1
  simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at heq
  dsimp only [w₁, w₂, M] at hR10 hR01
  rw [selfAdjoint.coe_apply_comm _ 1 0, hR10, hR01] at heq
  norm_num at heq

/-- Counterexample showing that the paper's unsymmetrized surrogate Hessian operator
`σ • ((phiPlusDerivCLM σ ...) H + WQ H + 4 • WR H)` in Section 3.2.3 fails to preserve symmetry
even on a `2 × 2` symmetric instance with `VBar = 0` and for every `WQ ∈ surrogateJacProxQ`,
`WR ∈ surrogateJacProxR`. -/
theorem exists_nonsym_paper_ssnHessian :
    ∃ (S ΘBar ZBar Y H : SymMatrix 2) (VBar : Matrix (Fin 2) (Fin 2) ℝ) (D : Finset (Fin 2))
      (lam₁ lam₂ lam₃ lam₄ lam₅ σ : ℝ),
      0 < lam₁ ∧ 0 < lam₂ ∧ 0 < lam₃ ∧ 0 < lam₄ ∧ 0 < lam₅ ∧ lam₄ ≤ lam₂ ∧ lam₅ ≤ lam₃ ∧ 0 < σ ∧
      (S : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧ VBar.IsSymm ∧
      (surrogateJacProxQ (σ * lam₁)
        ((σ • Y + ZBar : SymMatrix 2) : Matrix (Fin 2) (Fin 2) ℝ)).Nonempty ∧
      (surrogateJacProxR (σ • hubWeight1 D lam₂ lam₄) (σ • hubWeight2 D lam₃ lam₅)
        (symSumAdjCLM 2 (σ • Y) + VBar)).Nonempty ∧
      ∀ WQ ∈ surrogateJacProxQ (σ * lam₁)
          ((σ • Y + ZBar : SymMatrix 2) : Matrix (Fin 2) (Fin 2) ℝ),
        ∀ WR ∈ surrogateJacProxR (σ • hubWeight1 D lam₂ lam₄) (σ • hubWeight2 D lam₃ lam₅)
          (symSumAdjCLM 2 (σ • Y) + VBar),
        ¬ (σ • (((phiPlusDerivCLM σ (-(σ • (S + Y)) + ΘBar) H : SymMatrix 2) :
              Matrix (Fin 2) (Fin 2) ℝ) +
            WQ (H : Matrix (Fin 2) (Fin 2) ℝ) +
            (4 : ℝ) • WR (H : Matrix (Fin 2) (Fin 2) ℝ))).IsSymm := by
  let Ymat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 3 / 4
  let Hmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hYsym : Ymat.IsSymm := by ext i j; simp [Ymat, eq_comm]
  have hHsym : Hmat.IsSymm := by ext i j; simp [Hmat, eq_comm]
  let Y : SymMatrix 2 := symOfIsSymm hYsym
  let H : SymMatrix 2 := symOfIsSymm hHsym
  let D : Finset (Fin 2) := {0}
  let w₁ : Fin 2 → ℝ := (1 : ℝ) • hubWeight1 D 1 (1 / 2)
  let w₂ : Fin 2 → ℝ := (1 : ℝ) • hubWeight2 D 1 (1 / 2)
  let M : Matrix (Fin 2) (Fin 2) ℝ := symSumAdjCLM 2 ((1 : ℝ) • Y) + 0
  have hw₁0 : w₁ 0 = 1 / 2 := by simp [w₁, D]
  have hw₁1 : w₁ 1 = 1 := by simp [w₁, D]
  have hw₂0 : w₂ 0 = 1 / 2 := by simp [w₂, D]
  have hw₂1 : w₂ 1 = 1 := by simp [w₂, D]
  have hM01 : M 0 1 = 3 / 2 := by simp [M, Y, Ymat]; norm_num
  have hM10 : M 1 0 = 3 / 2 := by simp [M, Y, Ymat]; norm_num
  let P : Matrix (Fin 2) (Fin 2) ℝ := proxPsi w₁ M
  have hP10 : P 1 0 = 1 := by
    simp only [P, proxPsi_apply, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      projBlockLinf_apply, offDiagStackCLM_apply, projLinfBall_coord, offDiagColCLM_apply,
      hM10, hw₁0]
    norm_num
  have hP01 : P 0 1 = 1 / 2 := by
    simp only [P, proxPsi_apply, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte,
      projBlockLinf_apply, offDiagStackCLM_apply, projLinfBall_coord, offDiagColCLM_apply,
      hM01, hw₁1]
    norm_num
  have hcol0 : ‖offDiagColCLM 0 P‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [hP10]
  have hcol1 : ‖offDiagColCLM 1 P‖ = 1 / 2 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [hP01]
  have hneQ : (surrogateJacProxQ (1 * 1)
      (((1 : ℝ) • Y + 0 : SymMatrix 2) : Matrix (Fin 2) (Fin 2) ℝ)).Nonempty := by
    have h := (isStronglySemismoothWrtAt_proxGlPenalty (p := 2) (lam₁ := 1 * 1) (by norm_num)
      ((1 : ℝ) • Y + 0)).2.1.nonempty
    obtain ⟨Ws, hWs⟩ := h
    obtain ⟨W, hW, _⟩ := (mem_symSurrogateJacProxQ_iff).mp hWs
    exact ⟨W, hW⟩
  have hneR : (surrogateJacProxR w₁ w₂ M).Nonempty :=
    (isStronglySemismoothWrtAt_proxHubGroup (p := 2) (w₁ := w₁) (w₂ := w₂)
      (fun j ↦ by fin_cases j <;> norm_num [hw₁0, hw₁1])
      (fun j ↦ by fin_cases j <;> norm_num [hw₂0, hw₂1]) M).2.1.nonempty
  refine ⟨symOne 2, 0, 0, Y, H, 0, D, 1, 1, 1, 1 / 2, 1 / 2, 1, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by simpa using Matrix.PosDef.one.posSemidef, Matrix.isSymm_zero, hneQ, hneR, ?_⟩
  intro WQ hWQ WR hWR hsym
  have hWQ_zero : WQ (H : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
    obtain ⟨S_Q, hSQ, rfl⟩ := mem_surrogateJacProxQ_iff.mp hWQ
    obtain ⟨Mc, hMc, rfl⟩ := mem_blockDiagSet_iff.mp hSQ
    have hMc_id (j : Fin 2) : Mc j = ContinuousLinearMap.id ℝ _ := by
      have hm := hMc j
      rw [projLinfBallJacobian_eq_projBoxJacobian (by norm_num)] at hm
      obtain ⟨q, hq, hMc_eq⟩ := hm
      rw [← hMc_eq]
      ext v i
      simp only [diagCLM_apply, ContinuousLinearMap.id_apply]
      have hqi := hq i
      have hlt : |offDiagStackCLM 2 (((1 : ℝ) • Y + 0 : SymMatrix 2) :
          Matrix (Fin 2) (Fin 2) ℝ) j i| < 1 * 1 := by
        fin_cases j <;> fin_cases i <;> simp [Y, Ymat] <;> norm_num
      have hq1 : q i = 1 := by
        have hltL : -(1 * 1 : ℝ) < offDiagStackCLM 2 (((1 : ℝ) • Y + 0 : SymMatrix 2) :
            Matrix (Fin 2) (Fin 2) ℝ) j i := (abs_lt.mp hlt).1
        have hltU : offDiagStackCLM 2 (((1 : ℝ) • Y + 0 : SymMatrix 2) :
            Matrix (Fin 2) (Fin 2) ℝ) j i < 1 * 1 := (abs_lt.mp hlt).2
        split_ifs at hqi with h1 h2
        · rcases h1 with h1 | h1 <;> linarith
        · rcases h2 with h2 | h2 <;> linarith
        · exact mem_singleton_iff.mp hqi
      rw [hq1, one_mul]
    ext i j
    simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      Matrix.sub_apply, offDiagStackAdjCLM_apply, piLpBlockDiagCLM_apply, hMc_id,
      offDiagStackCLM_apply, offDiagColCLM_apply, Matrix.zero_apply]
    fin_cases i <;> fin_cases j <;> simp [H, Hmat]
  obtain ⟨Δ, hΔ, Ξ, hΞ, rfl⟩ := mem_surrogateJacProxR_iff.mp hWR
  obtain ⟨Δc, hΔc, rfl⟩ := mem_blockDiagSet_iff.mp hΔ
  obtain ⟨Ξc, hΞc, rfl⟩ := mem_blockDiagSet_iff.mp hΞ
  have hΞ0_1 : Ξc 0 (offDiagColCLM 0 (H : Matrix (Fin 2) (Fin 2) ℝ)) 1 = 0 := by
    have hm := hΞc 0
    have hw₁0_nn : 0 ≤ ((1 : ℝ) • hubWeight1 D 1 (1 / 2)) 0 := by simp [D]
    rw [projLinfBallJacobian_eq_projBoxJacobian hw₁0_nn] at hm
    obtain ⟨q, hq, hΞ_eq⟩ := hm
    rw [← hΞ_eq]
    have hq1 := hq 1
    have hgt : ((1 : ℝ) • hubWeight1 D 1 (1 / 2)) 0 < offDiagStackCLM 2 M 0 1 := by
      simp [offDiagStackCLM_apply, offDiagColCLM_apply, hM10, D]; norm_num
    dsimp only [M] at hgt
    have hq10 : q 1 = 0 := by
      split_ifs at hq1 with h1
      · exact mem_singleton_iff.mp hq1
      · exact absurd (Or.inr hgt) h1
      · exact absurd (Or.inr hgt) h1
    simp [diagCLM_apply, hq10]
  have hΔ0 : Δc 0 = (w₂ 0 / ‖offDiagColCLM 0 P‖) •
      (ContinuousLinearMap.id ℝ _ -
        (1 / ‖offDiagColCLM 0 P‖ ^ 2) • rankOneCLM (offDiagColCLM 0 P) (offDiagColCLM 0 P)) := by
    have hm := hΔc 0
    rw [offDiagStackCLM_apply] at hm
    change Δc 0 ∈ projClosedBallJacobian (w₂ 0) (offDiagColCLM 0 P) at hm
    rw [projClosedBallJacobian_eq, hcol0, hw₂0] at hm
    simp only [show ¬ ((1 : ℝ) < 1 / 2) by norm_num, show (1 : ℝ) ≠ 1 / 2 by norm_num, ↓reduceIte,
      mem_singleton_iff] at hm
    rw [hcol0, hw₂0]; exact hm
  have hΔ1 : Δc 1 = ContinuousLinearMap.id ℝ _ := by
    have hm := hΔc 1
    rw [offDiagStackCLM_apply] at hm
    change Δc 1 ∈ projClosedBallJacobian (w₂ 1) (offDiagColCLM 1 P) at hm
    rw [projClosedBallJacobian_eq, hcol1, hw₂1] at hm
    simp only [show (1 / 2 : ℝ) < 1 by norm_num, ↓reduceIte, mem_singleton_iff] at hm
    exact hm
  let W1 := ContinuousLinearMap.id ℝ (Matrix (Fin 2) (Fin 2) ℝ) -
    (offDiagStackAdjCLM 2).comp ((piLpBlockDiagCLM Ξc).comp (offDiagStackCLM 2))
  let W2 := ContinuousLinearMap.id ℝ (Matrix (Fin 2) (Fin 2) ℝ) -
    (offDiagStackAdjCLM 2).comp ((piLpBlockDiagCLM Δc).comp (offDiagStackCLM 2))
  have hW1_col0 : offDiagColCLM 0 (W1 (H : Matrix (Fin 2) (Fin 2) ℝ)) =
      offDiagColCLM 0 P := by
    have hH10 : (H : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1 := by simp [H, Hmat]
    ext i; fin_cases i
    · simp
    · change offDiagColCLM 0 (W1 (H : Matrix (Fin 2) (Fin 2) ℝ)) 1 = offDiagColCLM 0 P 1
      simp only [W1, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
        Matrix.sub_apply, offDiagColCLM_apply, offDiagStackAdjCLM_apply, piLpBlockDiagCLM_apply,
        offDiagStackCLM_apply, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, hΞ0_1, sub_zero, hP10,
        hH10]
  have hWR10 : (W2.comp W1) (H : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1 := by
    simp only [ContinuousLinearMap.comp_apply, W2, sub_apply, ContinuousLinearMap.id_apply,
      Matrix.sub_apply, offDiagStackAdjCLM_apply, piLpBlockDiagCLM_apply, offDiagStackCLM_apply,
      show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, hW1_col0, hΔ0, smul_apply, rankOneCLM_apply,
      real_inner_self_eq_norm_sq, hcol0]
    have hW1_10 : W1 (H : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1 := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hW1_col0
      simpa [offDiagColCLM_apply, hP10] using h
    rw [hW1_10]; simp
  have hWR01 : (W2.comp W1) (H : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by
    simp only [ContinuousLinearMap.comp_apply, W2, sub_apply, ContinuousLinearMap.id_apply,
      Matrix.sub_apply, offDiagStackAdjCLM_apply, piLpBlockDiagCLM_apply, offDiagStackCLM_apply,
      show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, hΔ1, offDiagColCLM_apply, sub_self]
  have heq := congrFun (congrFun hsym 0) 1
  simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, one_mul,
    hWQ_zero, add_zero] at heq
  dsimp only [W1, W2] at hWR10 hWR01
  rw [selfAdjoint.coe_apply_comm _ 1 0, hWR10, hWR01] at heq
  norm_num at heq

/-! ### Smoothness, Positive Definiteness, Strong Convexity, and Coercivity of `Φ` -/

private lemma norm_transpose_eq (A : Matrix (Fin p) (Fin p) ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_matrix_apply,
    inner_matrix_apply, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ rfl

private lemma norm_symSumCLM_le (A : Matrix (Fin p) (Fin p) ℝ) :
    ‖symSumCLM p A‖ ≤ 2 * ‖A‖ := by
  rw [← norm_coe_symMatrix, coe_symSumCLM_apply]
  calc ‖A + Aᵀ‖ ≤ ‖A‖ + ‖Aᵀ‖ := norm_add_le A Aᵀ
    _ = 2 * ‖A‖ := by rw [norm_transpose_eq]; ring

private lemma opNorm_le_of_symm_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} {M : ℝ} (hM : 0 ≤ M)
    (hsym : ∀ u v, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ)
    (hlo : ∀ v, 0 ≤ ⟪T v, v⟫_ℝ) (hhi : ∀ v, ⟪T v, v⟫_ℝ ≤ M * ‖v‖ ^ 2) :
    ‖T‖ ≤ M := by
  let S : E →L[ℝ] E := T - (M / 2) • ContinuousLinearMap.id ℝ E
  have hS_sym (u v : E) : ⟪S u, v⟫_ℝ = ⟪u, S v⟫_ℝ := by
    simp only [S, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, hsym]
  have hS_abs (v : E) : |⟪S v, v⟫_ℝ| ≤ (M / 2) * ‖v‖ ^ 2 := by
    simp only [S, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact abs_le.mpr ⟨by linarith [hlo v], by linarith [hhi v]⟩
  have hS_norm : ‖S‖ ≤ M / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound S (by positivity) fun x ↦ ?_
    by_cases hSx : S x = 0
    · rw [hSx, norm_zero]; positivity
    · have hSx_pos : 0 < ‖S x‖ := norm_pos_iff.mpr hSx
      by_cases hx : x = 0
      · simp [hx]
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        let y : E := (‖x‖ / ‖S x‖) • S x
        have hy_norm : ‖y‖ = ‖x‖ := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hx_pos.le hSx_pos.le),
            div_mul_cancel₀ _ hSx_pos.ne']
        have hpol : 4 * ⟪S x, y⟫_ℝ = ⟪S (x + y), x + y⟫_ℝ - ⟪S (x - y), x - y⟫_ℝ := by
          simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
            inner_sub_right, hS_sym y x, real_inner_comm y (S x)]; ring
        have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
          rw [norm_add_sq_real, norm_sub_sq_real]; ring
        have h4 : 4 * ⟪S x, y⟫_ℝ ≤ (M / 2) * (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) := by
          linarith [le_abs_self (⟪S (x + y), x + y⟫_ℝ), neg_le_abs (⟪S (x - y), x - y⟫_ℝ),
            hS_abs (x + y), hS_abs (x - y)]
        have hxy : ⟪S x, y⟫_ℝ = ‖x‖ * ‖S x‖ := by
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp [hSx_pos.ne']
        rw [hxy, hpar, hy_norm] at h4
        nlinarith
  have hT_eq : T = S + (M / 2) • ContinuousLinearMap.id ℝ E := by simp [S]
  rw [hT_eq]
  calc ‖S + (M / 2) • ContinuousLinearMap.id ℝ E‖
      ≤ ‖S‖ + ‖(M / 2) • ContinuousLinearMap.id ℝ E‖ := norm_add_le _ _
    _ ≤ M / 2 + (M / 2) * 1 := by
        refine add_le_add hS_norm ?_
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by positivity)
    _ = M := by ring

theorem hasGradientAt_ssnSubproblemObj {S : SymMatrix p} {D : Finset (Fin p)}
    {lam₁ lam₂ lam₃ lam₄ lam₅ σ : ℝ} (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃)
    (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅) (hσ : 0 < σ)
    (ΘBar ZBar : SymMatrix p) (VBar : Matrix (Fin p) (Fin p) ℝ) (Y : SymMatrix p) :
    HasGradientAt (ssnSubproblemObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar)
      (gradSsnObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar Y) Y := by
  have heq : ssnSubproblemObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar =
      fun Y' : SymMatrix p ↦
        (σ * TauCeti.moreauEnvelope
            (fun Ω : SymMatrix p ↦ ((σ⁻¹ : ℝ) : EReal) * symNegLogDet Ω) 1 (S + Y' - σ⁻¹ • ΘBar) +
          σ * TauCeti.moreauEnvelope
            (fun Γ : SymMatrix p ↦ ((σ⁻¹ : ℝ) : EReal) * glConjugate lam₁ Γ) 1 (Y' + σ⁻¹ • ZBar) +
          σ * TauCeti.moreauEnvelope
            (fun Λ : Matrix (Fin p) (Fin p) ℝ ↦
              ((σ⁻¹ : ℝ) : EReal) * hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ) 1
            (symSumAdjCLM p Y' + σ⁻¹ • VBar)) -
        ((1 / (2 * σ)) * (‖ΘBar‖ ^ 2 + ‖ZBar‖ ^ 2 + ‖VBar‖ ^ 2) + (p : ℝ)) := by
    ext Y'; rw [ssnSubproblemObj_def]; ring
  rw [heq, gradSsnObj_def]
  have h1 := hasGradientAt_smul_moreauEnvelope_symNegLogDet hσ S ΘBar Y
  have h2 := hasGradientAt_moreauEnvelope_glConjugate h₁ hσ ZBar Y
  have h3 := hasGradientAt_moreauEnvelope_hubGroupConjugate D h₂ h₃ h₄ h₅ hσ VBar Y
  exact hasGradientAt_sub_const _ (hasGradientAt_add (hasGradientAt_add h1 h2) h3)

theorem hasLipschitzGrad_ssnSubproblemObj {S : SymMatrix p} {D : Finset (Fin p)}
    {lam₁ lam₂ lam₃ lam₄ lam₅ σ : ℝ} (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃)
    (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅) (hσ : 0 < σ)
    (ΘBar ZBar : SymMatrix p) (VBar : Matrix (Fin p) (Fin p) ℝ) :
    TauCeti.HasLipschitzGrad (6 * σ)
      (ssnSubproblemObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar)
      (gradSsnObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by positivity, fun Y ↦ hasGradientAt_iff_hasFDerivAt.mp
    (hasGradientAt_ssnSubproblemObj h₁ h₂ h₃ h₄ h₅ hσ ΘBar ZBar VBar Y), fun Y₁ Y₂ ↦ ?_⟩
  have hlipQ : LipschitzWith 1 (proxGlPenalty (p := p) (σ * lam₁)) := by
    have heq : proxGlPenalty (p := p) (σ * lam₁) =
        TauCeti.proximalMap (fun Z : SymMatrix p ↦ (glPenalty lam₁ Z : EReal)) (Real.toNNReal σ) :=
      funext fun Y ↦ (proximalMap_glPenalty_toNNReal h₁ hσ Y).symm
    rw [heq]
    exact TauCeti.lipschitzWith_proximalMap (isProper_glPenalty lam₁)
      (convex_epigraph_glPenalty h₁) (lowerSemicontinuous_glPenalty lam₁) (Real.toNNReal_pos.mpr hσ)
  have hlipR : LipschitzWith 1
      (proxHubGroup (σ • hubWeight1 D lam₂ lam₄) (σ • hubWeight2 D lam₃ lam₅)) := by
    have heq : proxHubGroup (σ • hubWeight1 D lam₂ lam₄) (σ • hubWeight2 D lam₃ lam₅) =
        TauCeti.proximalMap
          (fun V : Matrix (Fin p) (Fin p) ℝ ↦ (hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V : EReal))
          (Real.toNNReal σ) :=
      funext fun Y ↦ (proximalMap_hubGroupPenalty_toNNReal D h₂ h₃ h₄ h₅ hσ Y).symm
    rw [heq]
    exact TauCeti.lipschitzWith_proximalMap (isProper_hubGroupPenalty D lam₂ lam₃ lam₄ lam₅)
      (convex_epigraph_hubGroupPenalty h₂ h₃ h₄ h₅)
      (lowerSemicontinuous_hubGroupPenalty D lam₂ lam₃ lam₄ lam₅) (Real.toNNReal_pos.mpr hσ)
  have ht1 : ‖(-phiPlus σ (-(σ • (S + Y₁)) + ΘBar)) - (-phiPlus σ (-(σ • (S + Y₂)) + ΘBar))‖ ≤
      σ * ‖Y₁ - Y₂‖ := by
    have h := lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_phiPlus (p := p) hσ)
      (-(σ • (S + Y₂)) + ΘBar) (-(σ • (S + Y₁)) + ΘBar)
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul] at h
    have hdiff : (-(σ • (S + Y₂)) + ΘBar) - (-(σ • (S + Y₁)) + ΘBar) = σ • (Y₁ - Y₂) := by
      rw [smul_add, smul_add, smul_sub]; abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg hσ.le] at h
    have hneg : (-phiPlus σ (-(σ • (S + Y₁)) + ΘBar)) - (-phiPlus σ (-(σ • (S + Y₂)) + ΘBar)) =
        phiPlus σ (-(σ • (S + Y₂)) + ΘBar) - phiPlus σ (-(σ • (S + Y₁)) + ΘBar) := by abel
    rw [hneg]; exact h
  have ht2 : ‖proxGlPenalty (σ * lam₁) (σ • Y₁ + ZBar) -
      proxGlPenalty (σ * lam₁) (σ • Y₂ + ZBar)‖ ≤ σ * ‖Y₁ - Y₂‖ := by
    have h := lipschitzWith_iff_dist_le_mul.mp hlipQ (σ • Y₁ + ZBar) (σ • Y₂ + ZBar)
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, add_sub_add_right_eq_sub, ← smul_sub,
      norm_smul, Real.norm_of_nonneg hσ.le] at h
    exact h
  have ht3 : ‖symSumCLM p (proxHubGroup (σ • hubWeight1 D lam₂ lam₄) (σ • hubWeight2 D lam₃ lam₅)
        (symSumAdjCLM p (σ • Y₁) + VBar)) -
      symSumCLM p (proxHubGroup (σ • hubWeight1 D lam₂ lam₄) (σ • hubWeight2 D lam₃ lam₅)
        (symSumAdjCLM p (σ • Y₂) + VBar))‖ ≤ 4 * σ * ‖Y₁ - Y₂‖ := by
    rw [← map_sub]
    have h := lipschitzWith_iff_dist_le_mul.mp hlipR
      (symSumAdjCLM p (σ • Y₁) + VBar) (symSumAdjCLM p (σ • Y₂) + VBar)
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, add_sub_add_right_eq_sub, ← map_sub,
      ← smul_sub, norm_symSumAdjCLM, norm_smul, Real.norm_of_nonneg hσ.le] at h
    exact (norm_symSumCLM_le _).trans (by linarith)
  have hsplit : gradSsnObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar Y₁ -
      gradSsnObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar Y₂ =
      ((-phiPlus σ (-(σ • (S + Y₁)) + ΘBar)) - (-phiPlus σ (-(σ • (S + Y₂)) + ΘBar))) +
      (proxGlPenalty (σ * lam₁) (σ • Y₁ + ZBar) - proxGlPenalty (σ * lam₁) (σ • Y₂ + ZBar)) +
      (symSumCLM p (proxHubGroup (σ • hubWeight1 D lam₂ lam₄) (σ • hubWeight2 D lam₃ lam₅)
          (symSumAdjCLM p (σ • Y₁) + VBar)) -
        symSumCLM p (proxHubGroup (σ • hubWeight1 D lam₂ lam₄) (σ • hubWeight2 D lam₃ lam₅)
          (symSumAdjCLM p (σ • Y₂) + VBar))) := by
    simp only [gradSsnObj_def]; abel
  rw [hsplit]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)

theorem ssnSurrogateJac_symm_posDef_on_ball {S : SymMatrix p} {D : Finset (Fin p)}
    {lam₁ lam₂ lam₃ lam₄ lam₅ σ R : ℝ} (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 < lam₃)
    (h₄ : 0 ≤ lam₄) (h₅ : 0 < lam₅) (hσ : 0 < σ) (hR : 0 ≤ R)
    {ΘBar ZBar : SymMatrix p} {VBar : Matrix (Fin p) (Fin p) ℝ}
    {Y : SymMatrix p} (hY : ‖Y‖ ≤ R) {W : SymMatrix p →L[ℝ] SymMatrix p}
    (hW : W ∈ ssnSurrogateJac S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar Y) :
    0 < ssnBallModulus S ΘBar σ R ∧
      (∀ H₁ H₂ : SymMatrix p, ⟪W H₁, H₂⟫_ℝ = ⟪H₁, W H₂⟫_ℝ) ∧
      (∀ H : SymMatrix p, ssnBallModulus S ΘBar σ R * ‖H‖ ^ 2 ≤ ⟪W H, H⟫_ℝ ∧
        ⟪W H, H⟫_ℝ ≤ (6 * σ) * ‖H‖ ^ 2) ∧
      ‖W‖ ≤ 6 * σ := by
  obtain ⟨WsQ, hWsQ, WR, hWR, rfl⟩ := mem_ssnSurrogateJac_iff.mp hW
  have hw₁ : ∀ j : Fin p, 0 ≤ (σ • hubWeight1 D lam₂ lam₄) j := fun j ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, hubWeight1_apply]
    split_ifs <;> positivity
  have hw₂ : ∀ j : Fin p, 0 < (σ • hubWeight2 D lam₃ lam₅) j := fun j ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, hubWeight2_apply]
    split_ifs <;> positivity
  let R' : ℝ := σ * (‖S‖ + R) + ‖ΘBar‖
  have harg : ‖-(σ • (S + Y)) + ΘBar‖ ≤ R' :=
    (norm_add_le _ _).trans <| add_le_add (by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hσ.le]
      exact mul_le_mul_of_nonneg_left ((norm_add_le S Y).trans (add_le_add le_rfl hY)) hσ.le) le_rfl
  have hsym (H₁ H₂ : SymMatrix p) :
      ⟪(σ • (phiPlusDerivCLM σ (-(σ • (S + Y)) + ΘBar) + WsQ +
          (symSumCLM p).comp (WR.comp (symSumAdjCLM p)))) H₁, H₂⟫_ℝ =
        ⟪H₁, (σ • (phiPlusDerivCLM σ (-(σ • (S + Y)) + ΘBar) + WsQ +
          (symSumCLM p).comp (WR.comp (symSumAdjCLM p)))) H₂⟫_ℝ := by
    simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, real_inner_smul_left,
      real_inner_smul_right, inner_add_left, inner_add_right]
    have hRsym : ⟪symSumCLM p (WR (symSumAdjCLM p H₁)), H₂⟫_ℝ =
        ⟪H₁, symSumCLM p (WR (symSumAdjCLM p H₂))⟫_ℝ := by
      rw [inner_symSumCLM_eq, (surrogateJacProxR_symm_psd hw₁ hw₂ hWR _ _ 0).1,
        real_inner_comm, ← inner_symSumCLM_eq, real_inner_comm]
    rw [inner_phiPlusDerivCLM_symm hσ,
      (symSurrogateJacProxQ_symm_psd (mul_nonneg hσ.le h₁) hWsQ H₁ H₂ 0).1, hRsym]
  have hquad (H : SymMatrix p) :
      ssnBallModulus S ΘBar σ R * ‖H‖ ^ 2 ≤
        ⟪(σ • (phiPlusDerivCLM σ (-(σ • (S + Y)) + ΘBar) + WsQ +
          (symSumCLM p).comp (WR.comp (symSumAdjCLM p)))) H, H⟫_ℝ ∧
      ⟪(σ • (phiPlusDerivCLM σ (-(σ • (S + Y)) + ΘBar) + WsQ +
          (symSumCLM p).comp (WR.comp (symSumAdjCLM p)))) H, H⟫_ℝ ≤ (6 * σ) * ‖H‖ ^ 2 := by
    simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, real_inner_smul_left,
      inner_add_left]
    have hphi_lo := (inner_phiPlusDerivCLM_ge_of_norm_le hσ (by positivity : 0 ≤ R') harg H).2
    have hphi_hi := inner_phiPlusDerivCLM_le_norm_sq hσ (-(σ • (S + Y)) + ΘBar) H
    have hQ := (symSurrogateJacProxQ_symm_psd (mul_nonneg hσ.le h₁) hWsQ 0 0 H).2
    have hR := (surrogateJacProxR_symm_psd hw₁ hw₂ hWR 0 0 (symSumAdjCLM p H)).2
    rw [inner_symSumCLM_eq]
    rw [norm_symSumAdjCLM] at hR
    refine ⟨?_, ?_⟩
    · rw [ssnBallModulus_def, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) hσ.le
    · have hsum : ⟪phiPlusDerivCLM σ (-(σ • (S + Y)) + ΘBar) H, H⟫_ℝ + ⟪WsQ H, H⟫_ℝ +
          ⟪WR (symSumAdjCLM p H), symSumAdjCLM p H⟫_ℝ ≤ 6 * ‖H‖ ^ 2 := by
        nlinarith [hphi_hi, hQ.2, hR.2]
      exact (mul_le_mul_of_nonneg_left hsum hσ.le).trans_eq (by ring)
  refine ⟨ssnBallModulus_pos S ΘBar hσ, hsym, hquad,
    opNorm_le_of_symm_bounds (by positivity) hsym
      (fun H ↦ (mul_nonneg (ssnBallModulus_pos S ΘBar hσ).le (sq_nonneg _)).trans (hquad H).1)
      (fun H ↦ (hquad H).2)⟩

private lemma strongConvexOn_of_grad_mono {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {s : Set E} {f : E → ℝ} {g : E → E} {m : ℝ}
    (hs : Convex ℝ s) (hf : ∀ x, HasGradientAt f (g x) x)
    (hmono : ∀ x ∈ s, ∀ y ∈ s, m * ‖y - x‖ ^ 2 ≤ ⟪g y - g x, y - x⟫_ℝ) :
    StrongConvexOn s m f := by
  have hlow (z x : E) (hz : z ∈ s) (hx : x ∈ s) :
      f z + ⟪g z, x - z⟫_ℝ + (m / 2) * ‖x - z‖ ^ 2 ≤ f x := by
    let u : E := x - z
    let ψ : ℝ → ℝ := fun t ↦ f (z + t • u) - t * ⟪g z, u⟫_ℝ - (m / 2) * t ^ 2 * ‖u‖ ^ 2
    have hψ_deriv (t : ℝ) : HasDerivAt ψ (⟪g (z + t • u) - g z, u⟫_ℝ - m * t * ‖u‖ ^ 2) t := by
      have hline : HasDerivAt (fun s : ℝ ↦ z + s • u) u t := by
        simpa using ((hasDerivAt_id t).smul_const u).const_add z
      have h1 : HasDerivAt (fun s : ℝ ↦ f (z + s • u)) ⟪g (z + t • u), u⟫_ℝ t := by
        simpa [Function.comp_def, innerSL_apply_apply] using
          (hasGradientAt_iff_hasFDerivAt.mp (hf (z + t • u))).comp_hasDerivAt t hline
      have h2 : HasDerivAt (fun s : ℝ ↦ s * ⟪g z, u⟫_ℝ) ⟪g z, u⟫_ℝ t := by
        simpa using (hasDerivAt_id t).mul_const ⟪g z, u⟫_ℝ
      have h3 : HasDerivAt (fun s : ℝ ↦ (m / 2) * s ^ 2 * ‖u‖ ^ 2) (m * t * ‖u‖ ^ 2) t := by
        have hp := (((hasDerivAt_pow 2 t).const_mul (m / 2)).mul_const (‖u‖ ^ 2))
        exact hp.congr_deriv (by ring)
      exact ((h1.sub h2).sub h3).congr_deriv (by rw [inner_sub_left])
    have hmono_ψ : MonotoneOn ψ (Icc (0 : ℝ) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hψ_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      rw [(hψ_deriv t).deriv]
      have hmem : z + t • u ∈ s := by
        have heq : z + t • u = (1 - t) • z + t • x := by
          dsimp [u]; rw [smul_sub, sub_smul, one_smul]; abel
        rw [heq]; exact hs hz hx (by linarith [ht.2]) ht.1.le (by ring)
      have hm := hmono z hz (z + t • u) hmem
      rw [add_sub_cancel_left, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg ht.1.le, mul_pow] at hm
      exact sub_nonneg.mpr (le_of_mul_le_mul_left (by linarith) ht.1)
    have h01 := hmono_ψ (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
    simp only [ψ, zero_smul, add_zero, zero_mul, zero_pow two_ne_zero, mul_zero, sub_zero,
      one_smul, one_mul, one_pow, show z + u = x by simp [u]] at h01
    linarith
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let z : E := a • x + b • y
  have hz : z ∈ s := hs hx hy ha hb hab
  have h1 := hlow z x hz hx
  have h2 := hlow z y hz hy
  have hxz : x - z = b • (x - y) := by
    have : x = (a + b) • x := by rw [hab, one_smul]
    conv_lhs => rw [this]
    dsimp [z]; rw [add_smul, smul_sub]; abel
  have hyz : y - z = -(a • (x - y)) := by
    have : y = (a + b) • y := by rw [hab, one_smul]
    conv_lhs => rw [this]
    dsimp [z]; rw [add_smul, smul_sub]; abel
  have hlin : a * ⟪g z, x - z⟫_ℝ + b * ⟪g z, y - z⟫_ℝ = 0 := by
    rw [hxz, hyz, real_inner_smul_right, inner_neg_right, real_inner_smul_right]; ring
  have hquad : a * ‖x - z‖ ^ 2 + b * ‖y - z‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
    rw [hxz, hyz, norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg hb,
      Real.norm_of_nonneg ha, mul_pow, mul_pow]
    linear_combination (a * b * ‖x - y‖ ^ 2) * hab
  have hcomb : a * (f z + ⟪g z, x - z⟫_ℝ + (m / 2) * ‖x - z‖ ^ 2) +
      b * (f z + ⟪g z, y - z⟫_ℝ + (m / 2) * ‖y - z‖ ^ 2) ≤ a * f x + b * f y :=
    add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have hcomb_eq : a * (f z + ⟪g z, x - z⟫_ℝ + (m / 2) * ‖x - z‖ ^ 2) +
      b * (f z + ⟪g z, y - z⟫_ℝ + (m / 2) * ‖y - z‖ ^ 2) =
      (a + b) * f z + (a * ⟪g z, x - z⟫_ℝ + b * ⟪g z, y - z⟫_ℝ) +
        (m / 2) * (a * ‖x - z‖ ^ 2 + b * ‖y - z‖ ^ 2) := by ring
  rw [hcomb_eq, hab, one_mul, hlin, add_zero, hquad] at hcomb
  simp only [smul_eq_mul]; linarith

private lemma convexOn_moreauEnvelope_comp_affine {E H : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {φ : H → EReal} (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) {σ : ℝ} (hσ : 0 < σ)
    (A : E →L[ℝ] H) (b : H) :
    ConvexOn ℝ Set.univ (fun Y : E ↦ σ * TauCeti.moreauEnvelope φ 1 (A Y + b)) := by
  have hme := TauCeti.convexOn_moreauEnvelope hφ hconv hlsc zero_lt_one
  refine ⟨convex_univ, fun x _ y _ a b' ha hb' hab ↦ ?_⟩
  have haff : A (a • x + b' • y) + b = a • (A x + b) + b' • (A y + b) := by
    rw [map_add, map_smul, map_smul, smul_add, smul_add]
    have hb_eq : a • b + b' • b = b := by rw [← add_smul, hab, one_smul]
    conv_lhs => rw [← hb_eq]
    abel
  have hle := hme.2 (mem_univ (A x + b)) (mem_univ (A y + b)) ha hb' hab
  simp only [smul_eq_mul] at hle ⊢
  rw [haff]
  exact (mul_le_mul_of_nonneg_left hle hσ.le).trans_eq (by ring)

private lemma inv_mul_glConjugate_eq {lam₁ σ : ℝ} (hσ : 0 < σ) :
    (fun Γ : SymMatrix p ↦ ((σ⁻¹ : ℝ) : EReal) * glConjugate lam₁ Γ) = glConjugate lam₁ := by
  classical
  ext Γ; rw [glConjugate_eq_ite lam₁ Γ]
  split_ifs <;> simp [EReal.coe_mul_top_of_pos (inv_pos.mpr hσ)]

private lemma inv_mul_hubGroupConjugate_eq (D : Finset (Fin p)) {lam₂ lam₃ lam₄ lam₅ σ : ℝ}
    (hσ : 0 < σ) :
    (fun Λ : Matrix (Fin p) (Fin p) ℝ ↦
      ((σ⁻¹ : ℝ) : EReal) * hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ) =
      hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ := by
  classical
  ext Λ; rw [hubGroupConjugate_eq_ite]
  split_ifs <;> simp [EReal.coe_mul_top_of_pos (inv_pos.mpr hσ)]

theorem strongConvexOn_closedBall_ssnSubproblemObj {S : SymMatrix p} {D : Finset (Fin p)}
    {lam₁ lam₂ lam₃ lam₄ lam₅ σ R : ℝ} (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃)
    (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅) (hσ : 0 < σ) (hR : 0 ≤ R)
    (ΘBar ZBar : SymMatrix p) (VBar : Matrix (Fin p) (Fin p) ℝ) :
    StrongConvexOn (Metric.closedBall (0 : SymMatrix p) R) (ssnBallModulus S ΘBar σ R)
      (ssnSubproblemObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar) := by
  let f₁ : SymMatrix p → ℝ := fun Y ↦ σ * TauCeti.moreauEnvelope
    (fun Ω : SymMatrix p ↦ ((σ⁻¹ : ℝ) : EReal) * symNegLogDet Ω) 1 (S + Y - σ⁻¹ • ΘBar)
  let g₁ : SymMatrix p → SymMatrix p := fun Y ↦ -phiPlus σ (-(σ • (S + Y)) + ΘBar)
  have hf₁_sc : StrongConvexOn (Metric.closedBall (0 : SymMatrix p) R)
      (ssnBallModulus S ΘBar σ R) f₁ := by
    refine strongConvexOn_of_grad_mono (convex_closedBall 0 R)
      (fun Y ↦ hasGradientAt_smul_moreauEnvelope_symNegLogDet hσ S ΘBar Y) fun x hx y hy ↦ ?_
    let d : SymMatrix p := y - x
    let ψ : ℝ → ℝ := fun t ↦ ⟪g₁ (x + t • d), d⟫_ℝ - ssnBallModulus S ΘBar σ R * t * ‖d‖ ^ 2
    have hψ_deriv (t : ℝ) : HasDerivAt ψ
        (σ * ⟪phiPlusDerivCLM σ (-(σ • (S + (x + t • d))) + ΘBar) d, d⟫_ℝ -
          ssnBallModulus S ΘBar σ R * ‖d‖ ^ 2) t := by
      have harg_deriv : HasDerivAt (fun s : ℝ ↦ -(σ • (S + (x + s • d))) + ΘBar) (-(σ • d)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ x + s • d) d t :=
          (((hasDerivAt_id t).smul_const d).const_add x).congr_deriv (one_smul ℝ d)
        exact (((h1.const_add S).const_smul σ).neg).add_const ΘBar
      have hphi_deriv : HasDerivAt (fun s : ℝ ↦ g₁ (x + s • d))
          (σ • phiPlusDerivCLM σ (-(σ • (S + (x + t • d))) + ΘBar) d) t := by
        have hcomp :=
          ((-ContinuousLinearMap.id ℝ (SymMatrix p)).hasFDerivAt.comp _
            (hasFDerivAt_phiPlus hσ _)).comp_hasDerivAt t harg_deriv
        have hfun : ((⇑(-ContinuousLinearMap.id ℝ (SymMatrix p)) ∘ phiPlus σ) ∘
            fun s : ℝ ↦ -(σ • (S + (x + s • d))) + ΘBar) = fun s : ℝ ↦ g₁ (x + s • d) :=
          funext fun s ↦ by
            simp only [Function.comp_def, g₁, neg_apply, ContinuousLinearMap.id_apply]
        rw [hfun] at hcomp
        refine hcomp.congr_deriv ?_
        simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
          map_neg, map_smul, smul_neg, neg_neg]
      have h1 : HasDerivAt (fun s : ℝ ↦ ⟪g₁ (x + s • d), d⟫_ℝ)
          (σ * ⟪phiPlusDerivCLM σ (-(σ • (S + (x + t • d))) + ΘBar) d, d⟫_ℝ) t := by
        have hinner := (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt t hphi_deriv
        have hfun : (innerSL ℝ d ∘ fun s : ℝ ↦ g₁ (x + s • d)) =
            fun s : ℝ ↦ ⟪g₁ (x + s • d), d⟫_ℝ :=
          funext fun s ↦ by simp only [Function.comp_def, innerSL_apply_apply, real_inner_comm]
        rw [hfun] at hinner
        exact hinner.congr_deriv (by
          rw [innerSL_apply_apply, real_inner_comm, real_inner_smul_left])
      have h2 : HasDerivAt (fun s : ℝ ↦ ssnBallModulus S ΘBar σ R * s * ‖d‖ ^ 2)
          (ssnBallModulus S ΘBar σ R * ‖d‖ ^ 2) t :=
        (((hasDerivAt_id t).const_mul (ssnBallModulus S ΘBar σ R)).mul_const
          (‖d‖ ^ 2)).congr_deriv (by ring)
      exact h1.sub h2
    have hmono : MonotoneOn ψ (Icc (0 : ℝ) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hψ_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      rw [(hψ_deriv t).deriv]
      have hmem : x + t • d ∈ Metric.closedBall (0 : SymMatrix p) R := by
        have heq : x + t • d = (1 - t) • x + t • y := by
          dsimp [d]; rw [smul_sub, sub_smul, one_smul]; abel
        rw [heq]; exact convex_closedBall 0 R hx hy (by linarith [ht.2]) ht.1.le (by ring)
      have hnorm : ‖x + t • d‖ ≤ R := mem_closedBall_zero.mp hmem
      let R' : ℝ := σ * (‖S‖ + R) + ‖ΘBar‖
      have harg_le : ‖-(σ • (S + (x + t • d))) + ΘBar‖ ≤ R' :=
        (norm_add_le _ _).trans <| add_le_add (by
          rw [norm_neg, norm_smul, Real.norm_of_nonneg hσ.le]
          exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl hnorm)) hσ.le)
          le_rfl
      have hge := (inner_phiPlusDerivCLM_ge_of_norm_le hσ (by positivity : 0 ≤ R') harg_le d).2
      rw [ssnBallModulus_def, sub_nonneg, mul_assoc]
      exact mul_le_mul_of_nonneg_left hge hσ.le
    have h01 := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
    simp only [ψ, zero_smul, add_zero, mul_zero, zero_mul, sub_zero, one_smul, mul_one,
      show x + d = y by simp [d]] at h01
    rw [inner_sub_left]; linarith
  have hf₂_cv : ConvexOn ℝ Set.univ (fun Y : SymMatrix p ↦ σ * TauCeti.moreauEnvelope
      (fun Γ : SymMatrix p ↦ ((σ⁻¹ : ℝ) : EReal) * glConjugate lam₁ Γ) 1 (Y + σ⁻¹ • ZBar)) := by
    rw [inv_mul_glConjugate_eq hσ]
    exact convexOn_moreauEnvelope_comp_affine (isProper_glConjugate h₁)
      (convex_epigraph_glConjugate lam₁) (lowerSemicontinuous_glConjugate lam₁) hσ
      (ContinuousLinearMap.id ℝ _) (σ⁻¹ • ZBar)
  have hf₃_cv : ConvexOn ℝ Set.univ (fun Y : SymMatrix p ↦ σ * TauCeti.moreauEnvelope
      (fun Λ : Matrix (Fin p) (Fin p) ℝ ↦
        ((σ⁻¹ : ℝ) : EReal) * hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ) 1
      (symSumAdjCLM p Y + σ⁻¹ • VBar)) := by
    rw [inv_mul_hubGroupConjugate_eq D hσ]
    exact convexOn_moreauEnvelope_comp_affine (isProper_hubGroupConjugate h₂ h₃ h₄ h₅)
      (convex_epigraph_hubGroupConjugate D lam₂ lam₃ lam₄ lam₅)
      (lowerSemicontinuous_hubGroupConjugate D lam₂ lam₃ lam₄ lam₅) hσ
      (symSumAdjCLM p) (σ⁻¹ • VBar)
  refine ⟨convex_closedBall 0 R, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 := hf₁_sc.2 hx hy ha hb hab
  have h2 := hf₂_cv.2 (mem_univ x) (mem_univ y) ha hb hab
  have h3 := hf₃_cv.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [ssnSubproblemObj_def, smul_eq_mul] at h1 h2 h3 ⊢
  set c : ℝ := (1 / (2 * σ)) * (‖ΘBar‖ ^ 2 + ‖ZBar‖ ^ 2 + ‖VBar‖ ^ 2) + (p : ℝ)
  have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  linarith [h1, h2, h3, hc]

theorem tendsto_ssnSubproblemObj_atTop {S : SymMatrix p} {D : Finset (Fin p)}
    {lam₁ lam₂ lam₃ lam₄ lam₅ σ : ℝ} (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃)
    (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅) (hσ : 0 < σ)
    (ΘBar ZBar : SymMatrix p) (VBar : Matrix (Fin p) (Fin p) ℝ) :
    Tendsto (ssnSubproblemObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar)
      (cocompact (SymMatrix p)) atTop := by
  obtain ⟨BQ, hBQ⟩ :=
    isBounded_iff_forall_norm_le.mp (isCompact_dom_glConjugate (p := p) h₁).isBounded
  let B : ℝ := max 0 BQ
  have hB_nonneg : 0 ≤ B := le_max_left 0 BQ
  have hBQ_le : ∀ Γ : SymMatrix p, glConjugate lam₁ Γ < ⊤ → ‖Γ‖ ≤ B :=
    fun Γ hΓ ↦ (hBQ Γ hΓ).trans (le_max_right 0 BQ)
  have hterm2 (Y : SymMatrix p) :
      (σ / 4) * ‖Y‖ ^ 2 - (σ / 2) * (B + σ⁻¹ * ‖ZBar‖) ^ 2 ≤
        σ * TauCeti.moreauEnvelope
          (fun Γ : SymMatrix p ↦ ((σ⁻¹ : ℝ) : EReal) * glConjugate lam₁ Γ) 1 (Y + σ⁻¹ • ZBar) := by
    rw [inv_mul_glConjugate_eq hσ]
    set W : SymMatrix p := Y + σ⁻¹ • ZBar
    set P : SymMatrix p := TauCeti.proximalMap (glConjugate lam₁) 1 W
    have hP_ne_top : glConjugate lam₁ P ≠ ⊤ :=
      TauCeti.apply_proximalMap_ne_top (isProper_glConjugate h₁)
        (convex_epigraph_glConjugate lam₁) (lowerSemicontinuous_glConjugate lam₁) zero_lt_one W
    have hP_zero : glConjugate lam₁ P = 0 := by
      classical
      rw [glConjugate_eq_ite lam₁ P] at hP_ne_top ⊢
      split_ifs at hP_ne_top ⊢ <;> [rfl; exact absurd rfl hP_ne_top]
    have hP_norm : ‖P‖ ≤ B := hBQ_le P (lt_top_iff_ne_top.mpr hP_ne_top)
    have hme : TauCeti.moreauEnvelope (glConjugate lam₁) 1 W = ‖W - P‖ ^ 2 / 2 := by
      rw [TauCeti.moreauEnvelope_eq_toReal_add_div (isProper_glConjugate h₁)
        (convex_epigraph_glConjugate lam₁) (lowerSemicontinuous_glConjugate lam₁) zero_lt_one W,
        hP_zero]
      simp only [EReal.toReal_zero, zero_add, NNReal.coe_one, mul_one]; rfl
    rw [hme]
    have hY_le : ‖Y‖ ≤ ‖W - P‖ + (B + σ⁻¹ * ‖ZBar‖) := by
      have hsplit : Y = (W - P) + (P - σ⁻¹ • ZBar) := by dsimp [W]; abel
      calc ‖Y‖ = ‖(W - P) + (P - σ⁻¹ • ZBar)‖ := by rw [hsplit]
        _ ≤ ‖W - P‖ + ‖P - σ⁻¹ • ZBar‖ := norm_add_le _ _
        _ ≤ ‖W - P‖ + (‖P‖ + ‖σ⁻¹ • ZBar‖) := add_le_add le_rfl (norm_sub_le _ _)
        _ ≤ ‖W - P‖ + (B + σ⁻¹ * ‖ZBar‖) := by
            rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hσ).le]; linarith
    have hsq : ‖Y‖ ^ 2 ≤ 2 * ‖W - P‖ ^ 2 + 2 * (B + σ⁻¹ * ‖ZBar‖) ^ 2 := by
      have h1 : ‖Y‖ ^ 2 ≤ (‖W - P‖ + (B + σ⁻¹ * ‖ZBar‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hY_le 2
      nlinarith [sq_nonneg (‖W - P‖ - (B + σ⁻¹ * ‖ZBar‖))]
    have hdiv : ‖Y‖ ^ 2 / 4 - (B + σ⁻¹ * ‖ZBar‖) ^ 2 / 2 ≤ ‖W - P‖ ^ 2 / 2 := by linarith
    exact (by ring : (σ / 4) * ‖Y‖ ^ 2 - (σ / 2) * (B + σ⁻¹ * ‖ZBar‖) ^ 2 =
      σ * (‖Y‖ ^ 2 / 4 - (B + σ⁻¹ * ‖ZBar‖) ^ 2 / 2)) ▸
      mul_le_mul_of_nonneg_left hdiv hσ.le
  have hterm3 (Y : SymMatrix p) :
      0 ≤ σ * TauCeti.moreauEnvelope
        (fun Λ : Matrix (Fin p) (Fin p) ℝ ↦
          ((σ⁻¹ : ℝ) : EReal) * hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ) 1
        (symSumAdjCLM p Y + σ⁻¹ • VBar) := by
    rw [inv_mul_hubGroupConjugate_eq D hσ]
    set W := symSumAdjCLM p Y + σ⁻¹ • VBar
    set P := TauCeti.proximalMap (hubGroupConjugate D lam₂ lam₃ lam₄ lam₅) 1 W
    have hP_ne_top : hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ P ≠ ⊤ :=
      TauCeti.apply_proximalMap_ne_top (isProper_hubGroupConjugate h₂ h₃ h₄ h₅)
        (convex_epigraph_hubGroupConjugate D lam₂ lam₃ lam₄ lam₅)
        (lowerSemicontinuous_hubGroupConjugate D lam₂ lam₃ lam₄ lam₅) zero_lt_one W
    have hP_zero : hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ P = 0 := by
      classical
      rw [hubGroupConjugate_eq_ite] at hP_ne_top ⊢
      split_ifs at hP_ne_top ⊢ <;> [rfl; exact absurd rfl hP_ne_top]
    rw [TauCeti.moreauEnvelope_eq_toReal_add_div (isProper_hubGroupConjugate h₂ h₃ h₄ h₅)
      (convex_epigraph_hubGroupConjugate D lam₂ lam₃ lam₄ lam₅)
      (lowerSemicontinuous_hubGroupConjugate D lam₂ lam₃ lam₄ lam₅) zero_lt_one W, hP_zero]
    simp only [EReal.toReal_zero, zero_add, NNReal.coe_one, mul_one]
    positivity
  have hterm1 (Y : SymMatrix p) :
      (p : ℝ) - ‖symOne p‖ * (‖phiPlus σ⁻¹ (0 : SymMatrix p)‖ + ‖S - σ⁻¹ • ΘBar‖) -
        ‖symOne p‖ * ‖Y‖ ≤
      σ * TauCeti.moreauEnvelope
        (fun Ω : SymMatrix p ↦ ((σ⁻¹ : ℝ) : EReal) * symNegLogDet Ω) 1 (S + Y - σ⁻¹ • ΘBar) := by
    set G : SymMatrix p := S + Y - σ⁻¹ • ΘBar
    set Ω : SymMatrix p := phiPlus σ⁻¹ G
    have hΩ_pd : (Ω : Matrix (Fin p) (Fin p) ℝ).PosDef := posDef_phiPlus (inv_pos.mpr hσ) G
    have hlog := Matrix.log_det_le_add_trace_mul_sub Matrix.PosDef.one hΩ_pd
    simp only [Matrix.det_one, Real.log_one, zero_add, inv_one, one_mul, Matrix.trace_sub,
      Matrix.trace_one, Fintype.card_fin] at hlog
    have htr_le : (Ω : Matrix (Fin p) (Fin p) ℝ).trace ≤ ‖symOne p‖ * ‖Ω‖ := by
      have htr : (Ω : Matrix (Fin p) (Fin p) ℝ).trace = ⟪symOne p, Ω⟫_ℝ := by
        rw [selfAdjoint.inner_eq_trace_mul, coe_symOne, mul_one]
      rw [htr]; exact real_inner_le_norm (symOne p) Ω
    have hΩ_le : ‖Ω‖ ≤ ‖phiPlus σ⁻¹ (0 : SymMatrix p)‖ + ‖S - σ⁻¹ • ΘBar‖ + ‖Y‖ := by
      have hlip := lipschitzWith_iff_dist_le_mul.mp
        (lipschitzWith_phiPlus (p := p) (inv_pos.mpr hσ)) G 0
      rw [dist_eq_norm, dist_eq_norm, sub_zero, NNReal.coe_one, one_mul] at hlip
      have hG_le : ‖G‖ ≤ ‖S - σ⁻¹ • ΘBar‖ + ‖Y‖ := by
        have hG_eq : G = (S - σ⁻¹ • ΘBar) + Y := by dsimp [G]; abel
        rw [hG_eq]; exact norm_add_le _ _
      linarith [norm_sub_norm_le Ω (phiPlus σ⁻¹ (0 : SymMatrix p))]
    rw [moreauEnvelope_inv_smul_symNegLogDet hσ G]
    have h1 : σ * (-σ⁻¹ * Real.log (Ω : Matrix (Fin p) (Fin p) ℝ).det +
        ‖phiMinus σ⁻¹ G‖ ^ 2 / 2) =
        -Real.log (Ω : Matrix (Fin p) (Fin p) ℝ).det + σ * (‖phiMinus σ⁻¹ G‖ ^ 2 / 2) := by
      rw [mul_add, ← mul_assoc, mul_neg, mul_inv_cancel₀ hσ.ne', neg_one_mul]
    rw [h1]
    have hnn : 0 ≤ σ * (‖phiMinus σ⁻¹ G‖ ^ 2 / 2) := by positivity
    nlinarith [norm_nonneg (symOne p)]
  let A : ℝ := ‖symOne p‖
  let C₀ : ℝ :=
    (σ / 2) * (B + σ⁻¹ * ‖ZBar‖) ^ 2 +
      ‖symOne p‖ * (‖phiPlus σ⁻¹ (0 : SymMatrix p)‖ + ‖S - σ⁻¹ • ΘBar‖) +
      (1 / (2 * σ)) * (‖ΘBar‖ ^ 2 + ‖ZBar‖ ^ 2 + ‖VBar‖ ^ 2)
  have hlower (Y : SymMatrix p) :
      (σ / 4) * ‖Y‖ ^ 2 - A * ‖Y‖ - C₀ ≤
        ssnSubproblemObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar Y := by
    rw [ssnSubproblemObj_def, mul_add, mul_add]
    dsimp only [A, C₀]
    linarith [hterm1 Y, hterm2 Y, hterm3 Y]
  have hquad_tend : Tendsto (fun r : ℝ ↦ (σ / 4) * r ^ 2 - A * r - C₀) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    refine Filter.eventually_atTop.mpr ⟨max 1 ((4 / σ) * (A + max 0 (M + C₀))), fun r hr ↦ ?_⟩
    have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
    have hr2 : (4 / σ) * (A + max 0 (M + C₀)) ≤ r := (le_max_right _ _).trans hr
    have h1 : A + max 0 (M + C₀) ≤ (σ / 4) * r := by
      have hm := mul_le_mul_of_nonneg_left hr2 (by positivity : 0 ≤ σ / 4)
      have hmul : (σ / 4) * (4 / σ) = 1 := by field_simp [hσ.ne']
      rwa [← mul_assoc, hmul, one_mul] at hm
    have h2 : (A + max 0 (M + C₀)) * r ≤ (σ / 4) * r ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ r)
      linarith [show (σ / 4) * r * r = (σ / 4) * r ^ 2 by ring]
    nlinarith [le_max_left (0 : ℝ) (M + C₀), le_max_right (0 : ℝ) (M + C₀)]
  exact tendsto_atTop_mono hlower (hquad_tend.comp tendsto_norm_cocompact_atTop)

theorem existsUnique_isMinOn_ssnSubproblemObj {S : SymMatrix p} {D : Finset (Fin p)}
    {lam₁ lam₂ lam₃ lam₄ lam₅ σ : ℝ} (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃)
    (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅) (hσ : 0 < σ)
    (ΘBar ZBar : SymMatrix p) (VBar : Matrix (Fin p) (Fin p) ℝ) :
    ∃! YBar : SymMatrix p,
      IsMinOn (ssnSubproblemObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar) Set.univ YBar := by
  let Φ := ssnSubproblemObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar
  have hsmooth := hasLipschitzGrad_ssnSubproblemObj (S := S) (D := D) h₁ h₂ h₃ h₄ h₅ hσ
    ΘBar ZBar VBar
  have hcoerc := tendsto_ssnSubproblemObj_atTop (S := S) (D := D) h₁ h₂ h₃ h₄ h₅ hσ
    ΘBar ZBar VBar
  have hev := (hcoerc.eventually (eventually_ge_atTop (Φ 0)))
  obtain ⟨K, hK_comp, hK_ge⟩ := Filter.mem_cocompact.mp hev
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hK_comp.isBounded
  let R : ℝ := max 0 R₀
  have hR : 0 ≤ R := le_max_left 0 R₀
  have hsub_ball : ∀ Y : SymMatrix p, R < ‖Y‖ → Φ 0 ≤ Φ Y := fun Y hY ↦
    hK_ge fun hYK ↦ not_le_of_gt hY ((hR₀ Y hYK).trans (le_max_right 0 R₀))
  obtain ⟨YBar, hYBar_mem, hYBar_min⟩ :=
    (isCompact_closedBall (0 : SymMatrix p) R).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self hR⟩ hsmooth.continuous.continuousOn
  have hmin_univ : IsMinOn Φ Set.univ YBar := fun Y _ ↦ by
    by_cases hY : ‖Y‖ ≤ R
    · exact hYBar_min (mem_closedBall_zero.mpr hY)
    · exact (hYBar_min (Metric.mem_closedBall_self hR)).trans (hsub_ball Y (not_le.mp hY))
  refine ⟨YBar, hmin_univ, fun Y' hY'_min ↦ ?_⟩
  let R' : ℝ := max ‖Y'‖ ‖YBar‖
  have hsc := strongConvexOn_closedBall_ssnSubproblemObj (S := S) (D := D) (R := R')
    h₁ h₂ h₃ h₄ h₅ hσ (le_trans (norm_nonneg Y') (le_max_left ‖Y'‖ ‖YBar‖)) ΘBar ZBar VBar
  have hY'_mem : Y' ∈ Metric.closedBall (0 : SymMatrix p) R' :=
    mem_closedBall_zero.mpr (le_max_left ‖Y'‖ ‖YBar‖)
  have hYBar_mem' : YBar ∈ Metric.closedBall (0 : SymMatrix p) R' :=
    mem_closedBall_zero.mpr (le_max_right ‖Y'‖ ‖YBar‖)
  have hmid := hsc.2 hY'_mem hYBar_mem' (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hle1 : Φ YBar ≤ Φ ((1 / 2 : ℝ) • Y' + (1 / 2 : ℝ) • YBar) := hmin_univ (mem_univ _)
  have heq_val : Φ Y' = Φ YBar := le_antisymm (hY'_min (mem_univ _)) (hmin_univ (mem_univ _))
  have hm_pos := ssnBallModulus_pos S ΘBar hσ (R := R')
  simp only [smul_eq_mul] at hmid
  have hsq0 : ‖Y' - YBar‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))))

/-! ### Strong Semismoothness of `∇Φ` with Respect to `V` -/

theorem isStronglySemismoothWrtAt_gradSsnObj {S : SymMatrix p} {D : Finset (Fin p)}
    {lam₁ lam₂ lam₃ lam₄ lam₅ σ : ℝ} (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 < lam₃)
    (h₄ : 0 ≤ lam₄) (h₅ : 0 < lam₅) (hσ : 0 < σ)
    (ΘBar ZBar : SymMatrix p) (VBar : Matrix (Fin p) (Fin p) ℝ) (Y : SymMatrix p) :
    IsStronglySemismoothWrtAt
      (gradSsnObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar)
      (ssnSurrogateJac S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar) Y := by
  have hw₁ : ∀ j : Fin p, 0 ≤ (σ • hubWeight1 D lam₂ lam₄) j := fun j ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, hubWeight1_apply]; split_ifs <;> positivity
  have hw₂ : ∀ j : Fin p, 0 < (σ • hubWeight2 D lam₃ lam₅) j := fun j ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, hubWeight2_apply]; split_ifs <;> positivity
  let idS : SymMatrix p →L[ℝ] SymMatrix p := ContinuousLinearMap.id ℝ (SymMatrix p)
  have h1 := (isStronglySemismoothWrtAt_phiPlus hσ (((-σ) • idS) Y + (-(σ • S) + ΘBar))).comp_affine
    ((-1 : ℝ) • idS) ((-σ) • idS) (-(σ • S) + ΘBar)
  have h2 := (isStronglySemismoothWrtAt_proxGlPenalty (mul_nonneg hσ.le h₁)
    ((σ • idS) Y + ZBar)).comp_affine idS (σ • idS) ZBar
  have h3 := (isStronglySemismoothWrtAt_proxHubGroup hw₁ hw₂
    ((σ • symSumAdjCLM p) Y + VBar)).comp_affine (symSumCLM p) (σ • symSumAdjCLM p) VBar
  have hsum := (h1.add h2).add h3
  have hfun : (fun y : SymMatrix p ↦
      ((-1 : ℝ) • idS) (phiPlus σ (((-σ) • idS) y + (-(σ • S) + ΘBar))) +
      idS (proxGlPenalty (σ * lam₁) ((σ • idS) y + ZBar)) +
      symSumCLM p (proxHubGroup (σ • hubWeight1 D lam₂ lam₄) (σ • hubWeight2 D lam₃ lam₅)
        ((σ • symSumAdjCLM p) y + VBar))) =
      gradSsnObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar := by
    ext y : 1
    simp only [gradSsnObj_def, idS, neg_smul, one_smul, neg_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul]
    congr 4
    rw [smul_add, neg_add, add_comm (-(σ • S)) (-(σ • y)), add_assoc]
  have hset : (fun y : SymMatrix p ↦
      (((fun M ↦ ((-1 : ℝ) • idS).comp (M.comp ((-σ) • idS))) ''
          {phiPlusDerivCLM σ (((-σ) • idS) y + (-(σ • S) + ΘBar))}) +
        ((fun M ↦ idS.comp (M.comp (σ • idS))) ''
          symSurrogateJacProxQ (σ * lam₁) ((σ • idS) y + ZBar))) +
      ((fun M ↦ (symSumCLM p).comp (M.comp (σ • symSumAdjCLM p))) ''
        surrogateJacProxR (σ • hubWeight1 D lam₂ lam₄) (σ • hubWeight2 D lam₃ lam₅)
          ((σ • symSumAdjCLM p) y + VBar))) =
      ssnSurrogateJac S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar := by
    ext y W
    have harg1 : ((-σ) • idS) y + (-(σ • S) + ΘBar) = -(σ • (S + y)) + ΘBar := by
      simp only [idS, neg_smul, neg_apply, smul_apply, ContinuousLinearMap.id_apply, smul_add]; abel
    have harg2 : (σ • idS) y + ZBar = σ • y + ZBar := rfl
    have harg3 : (σ • symSumAdjCLM p) y + VBar = symSumAdjCLM p (σ • y) + VBar := by
      simp [map_smul]
    simp only [harg1, harg2, harg3, mem_ssnSurrogateJac_iff, Set.mem_add, Set.mem_image,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨_, ⟨_, rfl, rfl⟩, _, ⟨WsQ, hWsQ, rfl⟩, rfl⟩, _, ⟨WR, hWR, rfl⟩, rfl⟩
      refine ⟨WsQ, hWsQ, WR, hWR, ?_⟩
      ext H : 1
      simp only [idS, neg_smul, one_smul, neg_apply, smul_apply, add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul, map_neg, smul_neg,
        neg_neg, smul_add]
    · rintro ⟨WsQ, hWsQ, WR, hWR, rfl⟩
      refine ⟨_, ⟨_, ⟨_, rfl, rfl⟩, _, ⟨WsQ, hWsQ, rfl⟩, rfl⟩, _, ⟨WR, hWR, rfl⟩, ?_⟩
      ext H : 1
      simp only [idS, neg_smul, one_smul, neg_apply, smul_apply, add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul, map_neg, smul_neg,
        neg_neg, smul_add]
  rw [← hfun, ← hset]
  exact hsum

/-! ### Algorithm 3 (`IsSsnSeq`) and Theorem 3 (`ssn_convergence`) -/

/-- Repaired Algorithm 3 iterate predicate for the PCG Semismooth Newton method minimizing
`ssnSubproblemObj`: each step selects a symmetric surrogate Jacobian `W j ∈ ssnSurrogateJac`,
computes a PCG direction `H j` satisfying the residual tolerance
`‖W j (H j) + ∇Φ(Y j)‖ ≤ min η (‖∇Φ(Y j)‖ ^ (1 + β))` and Galerkin orthogonality inequality
`⟪W j (H j) + ∇Φ(Y j), H j⟫_ℝ ≤ 0`, and performs Armijo backtracking line search. -/
def IsSsnSeq (S : SymMatrix p) (D : Finset (Fin p))
    (lam₁ lam₂ lam₃ lam₄ lam₅ σ η β μ δ : ℝ) (ΘBar ZBar : SymMatrix p)
    (VBar : Matrix (Fin p) (Fin p) ℝ)
    (Y H : ℕ → SymMatrix p) (W : ℕ → SymMatrix p →L[ℝ] SymMatrix p) : Prop :=
  let Φ := ssnSubproblemObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar
  let g := gradSsnObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar
  ∀ j : ℕ,
    W j ∈ ssnSurrogateJac S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar (Y j) ∧
    ‖W j (H j) + g (Y j)‖ ≤ min η (‖g (Y j)‖ ^ (1 + β)) ∧
    ⟪W j (H j) + g (Y j), H j⟫_ℝ ≤ 0 ∧
    Y (j + 1) = Y j + δ ^ (Optimization.armijoExp Φ g δ μ (Y j) (H j)) • H j

@[simp, grind =]
theorem isSsnSeq_iff (S : SymMatrix p) (D : Finset (Fin p))
    (lam₁ lam₂ lam₃ lam₄ lam₅ σ η β μ δ : ℝ) (ΘBar ZBar : SymMatrix p)
    (VBar : Matrix (Fin p) (Fin p) ℝ)
    (Y H : ℕ → SymMatrix p) (W : ℕ → SymMatrix p →L[ℝ] SymMatrix p) :
    IsSsnSeq S D lam₁ lam₂ lam₃ lam₄ lam₅ σ η β μ δ ΘBar ZBar VBar Y H W ↔
      ∀ j : ℕ,
        W j ∈ ssnSurrogateJac S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar (Y j) ∧
        ‖W j (H j) + gradSsnObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar (Y j)‖ ≤
          min η (‖gradSsnObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar (Y j)‖ ^ (1 + β)) ∧
        ⟪W j (H j) + gradSsnObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar (Y j), H j⟫_ℝ ≤ 0 ∧
        Y (j + 1) = Y j +
          δ ^ (Optimization.armijoExp
            (ssnSubproblemObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar)
            (gradSsnObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar) δ μ (Y j) (H j)) • H j := by
  rfl

/-- **Theorem 3 (Global and local Q-superlinear convergence of the SSN method):**
every sequence generated by the repaired Algorithm 3 (`IsSsnSeq`) converges globally to the unique
minimizer `YBar` of `ssnSubproblemObj`, eventually accepts unit steps `α_j = 1`, and achieves
Q-superlinear convergence rate `‖Y (j + 1) - YBar‖ = O(‖Y j - YBar‖ ^ (1 + β))`. -/
theorem ssn_convergence {S : SymMatrix p} {D : Finset (Fin p)}
    {lam₁ lam₂ lam₃ lam₄ lam₅ σ η β μ δ : ℝ}
    (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 < lam₃) (h₄ : 0 ≤ lam₄) (h₅ : 0 < lam₅) (hσ : 0 < σ)
    (hη0 : 0 < η) (hη1 : η < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hμ0 : 0 < μ) (hμ12 : μ < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {ΘBar ZBar : SymMatrix p} {VBar : Matrix (Fin p) (Fin p) ℝ}
    {Y H : ℕ → SymMatrix p} {W : ℕ → SymMatrix p →L[ℝ] SymMatrix p}
    (hseq : IsSsnSeq S D lam₁ lam₂ lam₃ lam₄ lam₅ σ η β μ δ ΘBar ZBar VBar Y H W) :
    ∃! YBar : SymMatrix p,
      IsMinOn (ssnSubproblemObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar) Set.univ YBar ∧
      gradSsnObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar YBar = 0 ∧
      Tendsto Y atTop (𝓝 YBar) ∧
      (∀ᶠ j in atTop, Y (j + 1) = Y j + H j) ∧
      (fun j ↦ ‖Y (j + 1) - YBar‖) =O[atTop] (fun j ↦ ‖Y j - YBar‖ ^ (1 + β)) ∧
      ∃ C > 0, ∀ᶠ j in atTop, ‖Y (j + 1) - YBar‖ ≤ C * ‖Y j - YBar‖ ^ (1 + β) := by
  let Φ := ssnSubproblemObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar
  let g := gradSsnObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar
  let V := ssnSurrogateJac S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar
  have hsmooth := hasLipschitzGrad_ssnSubproblemObj (S := S) (D := D) h₁ h₂ h₃.le h₄ h₅.le hσ
    ΘBar ZBar VBar
  have hcoerc := tendsto_ssnSubproblemObj_atTop (S := S) (D := D) h₁ h₂ h₃.le h₄ h₅.le hσ
    ΘBar ZBar VBar
  obtain ⟨YBar, hmin, huniq⟩ := existsUnique_isMinOn_ssnSubproblemObj (S := S) (D := D)
    h₁ h₂ h₃.le h₄ h₅.le hσ ΘBar ZBar VBar
  have hgBar : g YBar = 0 := hsmooth.grad_eq_zero_of_isMin hmin
  have hev := hcoerc.eventually (eventually_gt_atTop (Φ (Y 0)))
  obtain ⟨K, hK_comp, hK_gt⟩ := Filter.mem_cocompact.mp hev
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hK_comp.isBounded
  let R : ℝ := max 0 R₀
  have hR : 0 ≤ R := le_max_left 0 R₀
  have hsub : {y : SymMatrix p | Φ y ≤ Φ (Y 0)} ⊆ Metric.closedBall (0 : SymMatrix p) R := by
    intro y hy
    have hyK : y ∈ K := by
      by_contra hnot; exact not_lt_of_ge hy (hK_gt hnot)
    exact mem_closedBall_zero.mpr ((hR₀ y hyK).trans (le_max_right 0 R₀))
  let m : ℝ := ssnBallModulus S ΘBar σ R
  have hm : 0 < m := ssnBallModulus_pos S ΘBar hσ
  have hconv := strongConvexOn_closedBall_ssnSubproblemObj (S := S) (D := D) h₁ h₂ h₃.le h₄ h₅.le hσ
    hR ΘBar ZBar VBar
  have hinv := armijo_sublevel_invariant hsmooth hsub hδ0 hδ1 hμ0 (by linarith) hm
    (fun j hj ↦ by
      have hY_norm : ‖Y j‖ ≤ R := mem_closedBall_zero.mp hj
      have hpos := ssnSurrogateJac_symm_posDef_on_ball h₁ h₂ h₃ h₄ h₅ hσ hR hY_norm (hseq j).1
      exact inner_grad_le_of_galerkin (fun v ↦ (hpos.2.2.1 v).1) (hseq j).2.2.1)
    (fun j ↦ (hseq j).2.2.2)
  have hW_props (j : ℕ) := ssnSurrogateJac_symm_posDef_on_ball h₁ h₂ h₃ h₄ h₅ hσ hR
    (mem_closedBall_zero.mp (hinv.2.2 j)) (hseq j).1
  have hss := isStronglySemismoothWrtAt_gradSsnObj (S := S) (D := D) h₁ h₂ h₃ h₄ h₅ hσ
    ΘBar ZBar VBar YBar
  obtain ⟨htend, hunit, hbigO⟩ := ssn_superlinear_convergence_galerkin_sublevel
    hm hsub hconv hsmooth hmin hss hδ0 hδ1 hμ0 hμ12 hη0 hη1 hβ0 hβ1 hm (by positivity)
    (fun j ↦ (hseq j).1) (fun j v ↦ ((hW_props j).2.2.1 v).1) (fun j ↦ (hW_props j).2.2.2)
    (fun j ↦ (hseq j).2.1) (fun j ↦ (hseq j).2.2.1) (fun j ↦ (hseq j).2.2.2)
  obtain ⟨C₀, hC₀⟩ := Asymptotics.isBigO_iff.mp hbigO
  refine ⟨YBar, ⟨hmin, hgBar, htend, hunit, hbigO, max 1 C₀, by positivity, ?_⟩,
    fun Y' hY' ↦ huniq Y' hY'.1⟩
  filter_upwards [hC₀] with j hj
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity)] at hj
  exact hj.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C₀) (by positivity))

/-! ### Existence of SSN Sequences and Explicit `p = 2` Joint Non-Vacuity Witness -/

/-- Every valid instance of the reduced SSN subproblem admits an Algorithm 3 sequence (`IsSsnSeq`)
starting from any initial point `Y₀`, obtained by exact linear solves of the symmetric positive
definite Newton systems `W j (H j) = -∇Φ(Y j)`. -/
theorem exists_isSsnSeq {S : SymMatrix p} {D : Finset (Fin p)}
    {lam₁ lam₂ lam₃ lam₄ lam₅ σ η β μ δ : ℝ}
    (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 < lam₃) (h₄ : 0 ≤ lam₄) (h₅ : 0 < lam₅) (hσ : 0 < σ)
    (hη0 : 0 < η)
    (ΘBar ZBar : SymMatrix p) (VBar : Matrix (Fin p) (Fin p) ℝ) (Y₀ : SymMatrix p) :
    ∃ (Y H : ℕ → SymMatrix p) (W : ℕ → SymMatrix p →L[ℝ] SymMatrix p),
      Y 0 = Y₀ ∧ IsSsnSeq S D lam₁ lam₂ lam₃ lam₄ lam₅ σ η β μ δ ΘBar ZBar VBar Y H W := by
  let Φ := ssnSubproblemObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar
  let g := gradSsnObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar
  let V := ssnSurrogateJac S D lam₁ lam₂ lam₃ lam₄ lam₅ σ ΘBar ZBar VBar
  have hVne (X : SymMatrix p) : (V X).Nonempty :=
    (isStronglySemismoothWrtAt_gradSsnObj (S := S) (D := D) h₁ h₂ h₃ h₄ h₅ hσ
      ΘBar ZBar VBar X).2.1.nonempty
  let pickW (X : SymMatrix p) : SymMatrix p →L[ℝ] SymMatrix p := (hVne X).choose
  have hpickW (X : SymMatrix p) : pickW X ∈ V X := (hVne X).choose_spec
  have hpickW_coerc (X : SymMatrix p) :
      0 < ssnBallModulus S ΘBar σ ‖X‖ ∧
        ∀ v, ssnBallModulus S ΘBar σ ‖X‖ * ‖v‖ ^ 2 ≤ ⟪pickW X v, v⟫_ℝ := by
    have h := ssnSurrogateJac_symm_posDef_on_ball h₁ h₂ h₃ h₄ h₅ hσ (norm_nonneg X) le_rfl
      (hpickW X)
    exact ⟨h.1, fun v ↦ (h.2.2.1 v).1⟩
  let pickH (X : SymMatrix p) : SymMatrix p :=
    -(Optimization.posDefEquiv (pickW X) (hpickW_coerc X).1 (hpickW_coerc X).2).symm (g X)
  have hpickH_eq (X : SymMatrix p) : pickW X (pickH X) + g X = 0 := by
    have heq : pickW X ((Optimization.posDefEquiv (pickW X) (hpickW_coerc X).1
        (hpickW_coerc X).2).symm (g X)) = g X := by
      rw [← Optimization.posDefEquiv_apply (pickW X) (hpickW_coerc X).1 (hpickW_coerc X).2]
      exact ContinuousLinearEquiv.apply_symm_apply _ _
    simp only [pickH, map_neg, heq, neg_add_cancel]
  let Y : ℕ → SymMatrix p :=
    Nat.rec Y₀ fun _ Yj ↦ Yj + δ ^ (Optimization.armijoExp Φ g δ μ Yj (pickH Yj)) • pickH Yj
  refine ⟨Y, fun j ↦ pickH (Y j), fun j ↦ pickW (Y j), rfl, fun j ↦ ?_⟩
  refine ⟨hpickW (Y j), ?_, ?_, rfl⟩
  · rw [hpickH_eq (Y j), norm_zero]
    exact le_min hη0.le (Real.rpow_nonneg (norm_nonneg _) _)
  · rw [hpickH_eq (Y j), inner_zero_left]

/-- **Joint `p = 2` Non-Vacuity Witness:**
on the concrete `2 × 2` discriminated hub graphical lasso instance `S = I₂`, `D = {0}`,
`lam₁ = lam₂ = lam₃ = 1`, `lam₄ = lam₅ = 1 / 2`, `σ = 1`, `ΘBar = ZBar = I₂`, `VBar = 0`, all
standing assumptions hold simultaneously: `HasDualSlaterCQ`, explicit KKT solution
`(Θ, Z, V, Y, Ω) = (I₂, I₂, 0, 0, I₂)`, unique `ssnSubproblemObj` minimizer `YBar = 0` with
`∇Φ(0) = 0`, and a non-stationary Algorithm 3 sequence (`Y 0 = I₂ ≠ 0`) converging globally and
Q-superlinearly to `0`. -/
theorem exists_dhgl_fin2_nonvacuity_witness :
    let S : SymMatrix 2 := symOne 2
    let D : Finset (Fin 2) := {0}
    let lam₁ : ℝ := 1
    let lam₂ : ℝ := 1
    let lam₃ : ℝ := 1
    let lam₄ : ℝ := 1 / 2
    let lam₅ : ℝ := 1 / 2
    let σ : ℝ := 1
    HasDualSlaterCQ S D lam₁ lam₂ lam₃ lam₄ lam₅ ∧
      IsDhglKKT S D lam₁ lam₂ lam₃ lam₄ lam₅ (symOne 2) (symOne 2) 0 0 (symOne 2) ∧
      IsMinOn (ssnSubproblemObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ (symOne 2) (symOne 2) 0)
        Set.univ 0 ∧
      (∀ Y' : SymMatrix 2,
        IsMinOn (ssnSubproblemObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ (symOne 2) (symOne 2) 0)
          Set.univ Y' → Y' = 0) ∧
      gradSsnObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ (symOne 2) (symOne 2) 0 0 = 0 ∧
      ∃ (Y H : ℕ → SymMatrix 2) (W : ℕ → SymMatrix 2 →L[ℝ] SymMatrix 2),
        Y 0 = symOne 2 ∧ Y 0 ≠ 0 ∧
        IsSsnSeq S D lam₁ lam₂ lam₃ lam₄ lam₅ σ (1 / 2) 1 (1 / 4) (1 / 2)
          (symOne 2) (symOne 2) 0 Y H W ∧
        Tendsto Y atTop (𝓝 0) ∧
        (fun j ↦ ‖Y (j + 1) - 0‖) =O[atTop] (fun j ↦ ‖Y j - 0‖ ^ (1 + (1 : ℝ))) := by
  intro S D lam₁ lam₂ lam₃ lam₄ lam₅ σ
  have hslater : HasDualSlaterCQ S D lam₁ lam₂ lam₃ lam₄ lam₅ :=
    hasDualSlaterCQ_of_posSemidef_pos_diag (S := S) (D := D)
      (by simpa [S] using Matrix.PosDef.one.posSemidef)
      (fun i ↦ by simp [S]) (by norm_num [lam₁]) (by norm_num [lam₂]) (by norm_num [lam₄])
      (by norm_num [lam₂, lam₃]) (by norm_num [lam₄, lam₅])
  have hkkt : IsDhglKKT S D lam₁ lam₂ lam₃ lam₄ lam₅ (symOne 2) (symOne 2) 0 0 (symOne 2) := by
    rw [isDhglKKT_iff]
    refine ⟨by simp, by simp [S], by simp, ?_, ?_, by simpa using Matrix.PosDef.one.posSemidef,
      by simpa using Matrix.PosDef.one.posSemidef⟩
    · rw [TauCeti.mem_subdifferential_coe_iff]
      intro Z'
      have hoff : offDiagMatrix ((symOne 2 : SymMatrix 2) : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [glPenalty_def, hoff, Matrix.entryL1Norm_zero, mul_zero, innerₗ_apply_apply,
        inner_zero_right, add_zero]
      exact glPenalty_nonneg (by norm_num [lam₁]) Z'
    · rw [map_zero, TauCeti.mem_subdifferential_coe_iff]
      intro V'
      rw [hubGroupPenalty_zero, innerₗ_apply_apply, inner_zero_right, add_zero]
      exact hubGroupPenalty_nonneg (by norm_num [lam₂]) (by norm_num [lam₃])
        (by norm_num [lam₄]) (by norm_num [lam₅]) V'
  have hphi0 : phiPlus (p := 2) 1 0 = symOne 2 := by
    apply Subtype.ext
    have h0 : ((0 : SymMatrix 2) : Matrix (Fin 2) (Fin 2) ℝ) =
        1 * Matrix.diagonal 0 * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by simp
    rw [coe_phiPlus_of_orth_eigendecomp (P := 1) (d := 0) (by simp) h0, coe_symOne]
    ext i j
    simp only [one_mul, Matrix.transpose_one, mul_one, Matrix.diagonal_apply, Matrix.one_apply,
      phiPlusVec_apply, Pi.zero_apply, phiPlusScalar_def]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte, zero_add, zero_pow two_ne_zero,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    · simp [hij]
  have hproxQ : proxGlPenalty (p := 2) (1 * 1) (symOne 2) = symOne 2 := by
    apply Subtype.ext; rw [coe_proxGlPenalty]
    ext i j
    simp only [Matrix.sub_apply, offDiagStackAdjCLM_apply, projBlockLinf_apply,
      offDiagStackCLM_apply, coe_symOne]
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte, projLinfBall_coord]
      simp [hij]
  have hproxR : proxHubGroup (p := 2) ((1 : ℝ) • hubWeight1 D lam₂ lam₄)
      ((1 : ℝ) • hubWeight2 D lam₃ lam₅) 0 = 0 := by
    have hpsi0 : proxPsi ((1 : ℝ) • hubWeight1 D lam₂ lam₄) (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
      ext i j; simp only [proxPsi_apply, Matrix.zero_apply, projBlockLinf_apply,
        offDiagStackCLM_apply]
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ↓reduceIte, projLinfBall_coord, map_zero, PiLp.zero_apply]
        fin_cases j <;> simp [D, lam₂, lam₄]
    rw [proxHubGroup_apply, hpsi0]
    ext i j; simp only [proxPhi_apply, Matrix.zero_apply, projBlockL2_apply_ite, map_zero]
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte]
      simp
  have hgrad0 : gradSsnObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ (symOne 2) (symOne 2) 0 0 = 0 := by
    rw [gradSsnObj_def]
    have h1 : -phiPlus σ (-(σ • (S + 0)) + symOne 2) = -symOne 2 := by
      simp only [S, σ, add_zero, one_smul, neg_add_cancel, hphi0]
    have h2 : proxGlPenalty (σ * lam₁) (σ • (0 : SymMatrix 2) + symOne 2) = symOne 2 := by
      simp only [σ, lam₁, smul_zero, zero_add, hproxQ]
    have h3 : symSumCLM 2 (proxHubGroup (σ • hubWeight1 D lam₂ lam₄)
        (σ • hubWeight2 D lam₃ lam₅) (symSumAdjCLM 2 (σ • (0 : SymMatrix 2)) + 0)) = 0 := by
      simp only [σ, smul_zero, map_zero, add_zero, hproxR]
    rw [h1, h2, h3, neg_add_cancel, add_zero]
  have hmin0 : IsMinOn (ssnSubproblemObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ (symOne 2) (symOne 2) 0)
      Set.univ 0 := by
    intro Y _
    let Φ := ssnSubproblemObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ (symOne 2) (symOne 2) 0
    have hsc := strongConvexOn_closedBall_ssnSubproblemObj (S := S) (D := D)
      (lam₁ := lam₁) (lam₂ := lam₂) (lam₃ := lam₃) (lam₄ := lam₄) (lam₅ := lam₅) (σ := σ)
      (R := ‖Y‖) (by norm_num [lam₁]) (by norm_num [lam₂]) (by norm_num [lam₃])
      (by norm_num [lam₄]) (by norm_num [lam₅]) (by norm_num [σ]) (norm_nonneg Y)
      (symOne 2) (symOne 2) 0
    have hd0 := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_ssnSubproblemObj (S := S) (D := D)
      (lam₁ := lam₁) (lam₂ := lam₂) (lam₃ := lam₃) (lam₄ := lam₄) (lam₅ := lam₅) (σ := σ)
      (by norm_num [lam₁]) (by norm_num [lam₂]) (by norm_num [lam₃])
      (by norm_num [lam₄]) (by norm_num [lam₅]) (by norm_num [σ])
      (symOne 2) (symOne 2) 0 0)
    have hline : HasDerivAt (fun t : ℝ ↦ t • Y) Y 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const Y).congr_deriv (one_smul ℝ Y)
    have hderiv : HasDerivAt (fun t : ℝ ↦ Φ (t • Y)) 0 0 := by
      have hd0' : HasFDerivAt Φ
          ((InnerProductSpace.toDual ℝ (SymMatrix 2))
            (gradSsnObj S D lam₁ lam₂ lam₃ lam₄ lam₅ σ (symOne 2) (symOne 2) 0 0))
          ((0 : ℝ) • Y) := by
        simpa only [zero_smul] using hd0
      have hc := hd0'.comp_hasDerivAt (0 : ℝ) hline
      exact hc.congr_deriv (by simp only [hgrad0, map_zero, zero_apply])
    have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (Φ (t • Y) - Φ 0)) (𝓝[>] 0) (𝓝 0) := by
      have hs := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
      have hsub := hs.mono_left (nhdsWithin_mono 0 fun t ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
      simpa only [zero_add, zero_smul, smul_eq_mul] using hsub
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (Φ (t • Y) - Φ 0) ≤ Φ Y - Φ 0 := by
      refine Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_
      have hconv := hsc.2 (Metric.mem_closedBall_self (norm_nonneg Y))
        (mem_closedBall_zero.mpr le_rfl) (by linarith [ht.2] : 0 ≤ 1 - t) ht.1.le (by ring)
      simp only [smul_zero, zero_add, smul_eq_mul] at hconv
      have hnn : 0 ≤ (1 - t) * t * (ssnBallModulus S (symOne 2) σ ‖Y‖ / 2 * ‖0 - Y‖ ^ 2) :=
        mul_nonneg (mul_nonneg (by linarith [ht.2]) ht.1.le)
          (mul_nonneg (div_nonneg (ssnBallModulus_pos S (symOne 2) (by norm_num [σ])).le
            (by norm_num)) (sq_nonneg _))
      have hle : Φ (t • Y) - Φ 0 ≤ t * (Φ Y - Φ 0) := by linarith
      have hm := mul_le_mul_of_nonneg_left hle (inv_pos.mpr ht.1).le
      rwa [← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul] at hm
    have h0le : 0 ≤ Φ Y - Φ 0 := le_of_tendsto htend hev
    change Φ 0 ≤ Φ Y
    linarith
  obtain ⟨YBar, hYBar_min, hYBar_uniq⟩ := existsUnique_isMinOn_ssnSubproblemObj (S := S) (D := D)
    (lam₁ := lam₁) (lam₂ := lam₂) (lam₃ := lam₃) (lam₄ := lam₄) (lam₅ := lam₅) (σ := σ)
    (by norm_num [lam₁]) (by norm_num [lam₂]) (by norm_num [lam₃])
    (by norm_num [lam₄]) (by norm_num [lam₅]) (by norm_num [σ]) (symOne 2) (symOne 2) 0
  have hYBar0 : YBar = 0 := (hYBar_uniq 0 hmin0).symm
  obtain ⟨Y, H, W, hY0, hseq⟩ := exists_isSsnSeq (S := S) (D := D)
    (lam₁ := lam₁) (lam₂ := lam₂) (lam₃ := lam₃) (lam₄ := lam₄) (lam₅ := lam₅) (σ := σ)
    (η := 1 / 2) (β := 1) (μ := 1 / 4) (δ := 1 / 2)
    (by norm_num [lam₁]) (by norm_num [lam₂]) (by norm_num [lam₃])
    (by norm_num [lam₄]) (by norm_num [lam₅]) (by norm_num [σ]) (by norm_num)
    (symOne 2) (symOne 2) 0 (symOne 2)
  obtain ⟨YBar', ⟨hmin', _, htend', _, hbigO', _⟩, _⟩ := ssn_convergence
    (by norm_num [lam₁]) (by norm_num [lam₂]) (by norm_num [lam₃])
    (by norm_num [lam₄]) (by norm_num [lam₅]) (by norm_num [σ])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hseq
  have hYBar'0 : YBar' = 0 := (hYBar_uniq YBar' hmin').trans hYBar0
  rw [hYBar'0] at htend' hbigO'
  have hne0 : (symOne 2 : SymMatrix 2) ≠ 0 := fun h ↦ by
    have h00 := congrArg (fun M : SymMatrix 2 ↦ (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h
    simp at h00
  exact ⟨hslater, hkkt, hmin0, fun Y' hY' ↦ (hYBar_uniq Y' hY').trans hYBar0, hgrad0,
    Y, H, W, hY0, hY0 ▸ hne0, hseq, htend', hbigO'⟩

end
end Papers.arxiv_2308_08852
