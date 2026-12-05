module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Nesterov, "Primal subgradient methods
   with predefined stepsizes", arXiv:2311.13838 (v1), https://arxiv.org/abs/2311.13838v1. Original
   paper copyright (c) 2023 Yurii Nesterov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2311_13838.CompositeSmoothRate
public import Papers.arxiv_2311_13838.DivergenceDelay
public import Papers.arxiv_2311_13838.DualStep
public import Papers.arxiv_2311_13838.QuasiConvex

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Double-Step Subgradient Method for Semi-Composite Constrained Minimization

Section 5 (`\label{sc-Cons}`, lines 765–990) of Yurii Nesterov, *Primal subgradient methods with
predefined stepsizes* (`arXiv:2311.13838v1`), formalized under standard Lean axioms. Unifies the
composite sublevel projection step (improving feasibility of `F(x) = max_i f_i(x) + ψ(x) ≤ 0`) and
the indirectly controlled dual subgradient step (improving optimality of `f_0(x)` on `Q`) into the
double-step switching scheme, proving active-window nonemptiness, directional proximity convergence,
Hölder constraint-infeasibility rates, growth-modulus objective rates, and inverse-square-root
specializations.

## Main declarations

- `Papers.arxiv_2311_13838.semiStepSeq`: primal step-size schedule `h_k = √(2 * D) * τ_k`.
- `Papers.arxiv_2311_13838.IsMethodSGM2Traj`, `Papers.arxiv_2311_13838.semiStepDir`:
  double-step switching trajectory predicate and normalized optimality-step displacement direction,
  together with feasible fixed-point characterizations, iterate membership in `Q`, non-vanishing
  directional descent on optimality steps, and compact-domain trajectory existence
  `exists_isMethodSGM2Traj_of_isCompact`.
- `Papers.arxiv_2311_13838.semiActiveSet`,
  `Papers.arxiv_2311_13838.semiActiveSet_nonempty`,
  `Papers.arxiv_2311_13838.exists_mem_semiActiveSet_dirProximity_lt`,
  `Papers.arxiv_2311_13838.compositeObj_le_of_mem_semiActiveSet`: active optimality-step index
  set `F_N`, nonemptiness for `N ≥ 1 + a(0)`, strict directional proximity bound `δ_N^* < h_{k(N)}`,
  and Hölder-smooth constraint residual bound `F(y_k) ≤ (L_ν / (1 + ν)) * h_{k(N)} ^ (1 + ν)`.
- `Papers.arxiv_2311_13838.exists_mem_semiActiveSet_sub_le_growthModulus_of_quasiconvex`,
  `Papers.arxiv_2311_13838.exists_mem_semiActiveSet_sub_le_growthModulus`,
  `Papers.arxiv_2311_13838.compositeObj_le_of_mem_semiActiveSet_harmonicSqrtTauSeq`,
  `Papers.arxiv_2311_13838.exists_mem_semiActiveSet_harmonicSqrtTauSeq_sub_le_growthModulus`,
  `Papers.arxiv_2311_13838.exists_methodSGM2_harmonicSqrt_witness`: objective convergence rates
  in growth-modulus form, even-horizon `N = 2 * M` inverse-square-root specializations, and a
  concrete constrained non-vacuity witness.

## Source correspondence

- `main.tex`, Section 5 (`\label{sc-Cons}`, lines 765–990):
  - `\label{prob-Semi}` `(5.1)`, `\label{eq-DBound}` `(5.2)`, `\label{eq-LInfeas}` `(5.3)`,
    line 796 (`F(x_k) ≤ 0 → λ_k = 0 ∧ \hat T_{x_k}(λ_k) = x_k`), `\label{def-HConst}` `(5.4)`,
    `\label{met-SGM2}` `(5.5)`: `compStepRule_zero_of_compositeObj_nonpos`, `IsMethodSGM2Traj`,
    `IsMethodSGM2Traj.y_eq_x_of_compositeObj_nonpos`, `semiStepDir`,
    `IsMethodSGM2Traj.isRecessionDir_semiStepDir`, `exists_isMethodSGM2Traj_of_isCompact`.
  - `\label{def-HStep2}` `(5.10)`, `\label{def-KN}` `(5.11)`, `\label{th-Main}` (Theorem 3),
    `\label{eq-FSmall}` `(5.12)`: `semiStepSeq`, `semiActiveSet`, `semiActiveSet_nonempty`,
    `exists_mem_semiActiveSet_dirProximity_lt`, `compositeObj_le_of_mem_semiActiveSet`.
  - `\label{eq-Rate2}` `(5.13)`, `\label{eq-HRate}` `(5.14)`:
    `exists_mem_semiActiveSet_sub_le_growthModulus_of_quasiconvex`,
    `exists_mem_semiActiveSet_sub_le_growthModulus`,
    `semiActiveSet_harmonicSqrtTauSeq_nonempty`,
    `compositeObj_le_of_mem_semiActiveSet_harmonicSqrtTauSeq`,
    `exists_mem_semiActiveSet_harmonicSqrtTauSeq_sub_le_growthModulus`,
    `exists_methodSGM2_harmonicSqrt_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_13838

open Filter Finset Optimization Set
open scoped Topology

/-! ### Primal step schedule and double-step switching trajectory -/

section StepSchedule

/-- Primal step-size schedule `h_k = √(2 * D) * τ_k` scaled by Bregman diameter bound `D`. -/
noncomputable def semiStepSeq (D : ℝ) (τ : ℕ → ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (2 * D) * τ k

/-- Unapplied definitional unfolding of `semiStepSeq`. -/
theorem semiStepSeq_def (D : ℝ) (τ : ℕ → ℝ) :
    semiStepSeq D τ = fun k ↦ Real.sqrt (2 * D) * τ k := by rfl

@[simp, grind =]
theorem semiStepSeq_apply (D : ℝ) (τ : ℕ → ℝ) (k : ℕ) :
    semiStepSeq D τ k = Real.sqrt (2 * D) * τ k := by rfl

/-- Strict positivity of `semiStepSeq D τ k` when `0 < D` and `IsSecondOrderDivergent τ`. -/
theorem semiStepSeq_pos {D : ℝ} (hD : 0 < D) {τ : ℕ → ℝ} (hτ : IsSecondOrderDivergent τ)
    (k : ℕ) : 0 < semiStepSeq D τ k :=
  mul_pos (Real.sqrt_pos.mpr (by positivity)) (hτ.pos k)

/-- Antitonicity of `semiStepSeq D τ` under `IsSecondOrderDivergent τ`. -/
theorem semiStepSeq_antitone (D : ℝ) {τ : ℕ → ℝ} (hτ : IsSecondOrderDivergent τ) :
    Antitone (semiStepSeq D τ) :=
  fun _ _ hab ↦ mul_le_mul_of_nonneg_left (hτ.antitone hab) (Real.sqrt_nonneg _)

end StepSchedule

section Trajectory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} [NeZero m]

/-- Feasible fixed-point property of the target-zero composite step rule: when `xBar ∈ Q` satisfies
`compositeObj f ψ xBar ≤ 0`, `λ = 0` minimizes `mu ↦ compStepVal ... mu - mu * F(xBar)` on
`Set.Ici 0`, and both `compStepPoint ... 0` and `sublevelBregmanProj ... 0` equal `xBar`. -/
theorem compStepRule_zero_of_compositeObj_nonpos {Q : Set E} {f : Fin m → E → ℝ}
    {df : Fin m → E → StrongDual ℝ E} {ψ d : E → ℝ} {xBar : E}
    (hψ : ConvexOn ℝ Q ψ) (hd : StrongConvexOn Q 1 d) (hxBar : xBar ∈ Q)
    (hdiff : DifferentiableAt ℝ d xBar)
    (hex : ∀ mu : ℝ, 0 ≤ mu → ∃ z ∈ Q, IsMinOn (compProxObj f df ψ d xBar mu) Q z)
    (hle : compositeObj f ψ xBar ≤ 0) :
    IsMinOn (fun mu ↦ compStepVal f df ψ d Q xBar mu - mu * compositeObj f ψ xBar)
      (Set.Ici (0 : ℝ)) 0 ∧
    compStepPoint f df ψ d Q xBar 0 = xBar ∧
    sublevelBregmanProj f df ψ d Q xBar 0 = xBar := by
  have hd_conv : ConvexOn ℝ Q d := strongConvexOn_zero.mp (hd.mono zero_le_one)
  refine ⟨fun mu (hmu : 0 ≤ mu) ↦ ?_, compStepPoint_zero f df hψ hd hxBar hdiff,
    sublevelBregmanProj_eq_self_of_le hψ hd hxBar hdiff hle⟩
  change compStepVal f df ψ d Q xBar 0 - 0 * compositeObj f ψ xBar ≤
    compStepVal f df ψ d Q xBar mu - mu * compositeObj f ψ xBar
  rw [compStepVal_zero f df hd_conv hxBar hdiff, zero_mul, sub_zero]
  have hnn := compStepVal_nonneg hxBar (hex mu hmu)
  have hmul : mu * compositeObj f ψ xBar ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hmu hle
  linarith

/-- Trajectory predicate for the double-step switching subgradient method solving the semi-composite
problem `min_{x ∈ Q} {f0 x : compositeObj f ψ x ≤ 0}`: at each iteration `k`, `y k` is the
target-zero linearized-sublevel Bregman projection of `x k`, taking feasibility step
`x (k + 1) = y k` when `β_d(x k, y k) ≥ (1 / 2) * (h k) ^ 2` (`isOptStep k = false`) and taking
indirectly controlled optimality step `x (k + 1) = dualStepPoint Q d (df0 (y k)) (y k) (lam k)` with
`dualStepVal = (1 / 2) * (h k) ^ 2` when `β_d(x k, y k) < (1 / 2) * (h k) ^ 2`
(`isOptStep k = true`). -/
def IsMethodSGM2Traj (Q : Set E) (f : Fin m → E → ℝ) (df : Fin m → E → StrongDual ℝ E)
    (df0 : E → StrongDual ℝ E) (ψ d : E → ℝ) (h : ℕ → ℝ) (x y : ℕ → E) (lam : ℕ → ℝ)
    (isOptStep : ℕ → Bool) : Prop :=
  x 0 ∈ Q ∧
    ∀ k : ℕ,
      (∃ z ∈ compLinearSublevel f df ψ Q (x k) 0,
        IsMinOn (nesterovBregman d (x k)) (compLinearSublevel f df ψ Q (x k) 0) z) ∧
      y k = sublevelBregmanProj f df ψ d Q (x k) 0 ∧
      (isOptStep k = false →
        (1 / 2 : ℝ) * (h k) ^ 2 ≤ nesterovBregman d (x k) (y k) ∧ x (k + 1) = y k) ∧
      (isOptStep k = true →
        nesterovBregman d (x k) (y k) < (1 / 2 : ℝ) * (h k) ^ 2 ∧
        0 ≤ lam k ∧
        (∃ z ∈ Q, IsMinOn (bregmanProxObj d (lam k • df0 (y k)) 1 (y k)) Q z) ∧
        dualStepVal Q d (df0 (y k)) (y k) (lam k) = (1 / 2 : ℝ) * (h k) ^ 2 ∧
        x (k + 1) = dualStepPoint Q d (df0 (y k)) (y k) (lam k))

/-- Definitional unfolding of `IsMethodSGM2Traj`. -/
theorem isMethodSGM2Traj_def (Q : Set E) (f : Fin m → E → ℝ) (df : Fin m → E → StrongDual ℝ E)
    (df0 : E → StrongDual ℝ E) (ψ d : E → ℝ) (h : ℕ → ℝ) (x y : ℕ → E) (lam : ℕ → ℝ)
    (isOptStep : ℕ → Bool) :
    IsMethodSGM2Traj Q f df df0 ψ d h x y lam isOptStep =
      (x 0 ∈ Q ∧
        ∀ k : ℕ,
          (∃ z ∈ compLinearSublevel f df ψ Q (x k) 0,
            IsMinOn (nesterovBregman d (x k)) (compLinearSublevel f df ψ Q (x k) 0) z) ∧
          y k = sublevelBregmanProj f df ψ d Q (x k) 0 ∧
          (isOptStep k = false →
            (1 / 2 : ℝ) * (h k) ^ 2 ≤ nesterovBregman d (x k) (y k) ∧ x (k + 1) = y k) ∧
          (isOptStep k = true →
            nesterovBregman d (x k) (y k) < (1 / 2 : ℝ) * (h k) ^ 2 ∧
            0 ≤ lam k ∧
            (∃ z ∈ Q, IsMinOn (bregmanProxObj d (lam k • df0 (y k)) 1 (y k)) Q z) ∧
            dualStepVal Q d (df0 (y k)) (y k) (lam k) = (1 / 2 : ℝ) * (h k) ^ 2 ∧
            x (k + 1) = dualStepPoint Q d (df0 (y k)) (y k) (lam k))) := by rfl

@[simp, grind =]
theorem isMethodSGM2Traj_iff {Q : Set E} {f : Fin m → E → ℝ} {df : Fin m → E → StrongDual ℝ E}
    {df0 : E → StrongDual ℝ E} {ψ d : E → ℝ} {h : ℕ → ℝ} {x y : ℕ → E} {lam : ℕ → ℝ}
    {isOptStep : ℕ → Bool} :
    IsMethodSGM2Traj Q f df df0 ψ d h x y lam isOptStep ↔
      x 0 ∈ Q ∧
        ∀ k : ℕ,
          (∃ z ∈ compLinearSublevel f df ψ Q (x k) 0,
            IsMinOn (nesterovBregman d (x k)) (compLinearSublevel f df ψ Q (x k) 0) z) ∧
          y k = sublevelBregmanProj f df ψ d Q (x k) 0 ∧
          (isOptStep k = false →
            (1 / 2 : ℝ) * (h k) ^ 2 ≤ nesterovBregman d (x k) (y k) ∧ x (k + 1) = y k) ∧
          (isOptStep k = true →
            nesterovBregman d (x k) (y k) < (1 / 2 : ℝ) * (h k) ^ 2 ∧
            0 ≤ lam k ∧
            (∃ z ∈ Q, IsMinOn (bregmanProxObj d (lam k • df0 (y k)) 1 (y k)) Q z) ∧
            dualStepVal Q d (df0 (y k)) (y k) (lam k) = (1 / 2 : ℝ) * (h k) ^ 2 ∧
            x (k + 1) = dualStepPoint Q d (df0 (y k)) (y k) (lam k)) := by rfl

/-- Every iterate `x k` of `IsMethodSGM2Traj` belongs to `Q`. -/
theorem IsMethodSGM2Traj.mem_x {Q : Set E} {f : Fin m → E → ℝ} {df : Fin m → E → StrongDual ℝ E}
    {df0 : E → StrongDual ℝ E} {ψ d : E → ℝ} {h : ℕ → ℝ} {x y : ℕ → E} {lam : ℕ → ℝ}
    {isOptStep : ℕ → Bool} (htraj : IsMethodSGM2Traj Q f df df0 ψ d h x y lam isOptStep)
    (k : ℕ) : x k ∈ Q := by
  induction k with
  | zero => exact htraj.1
  | succ n _ =>
      obtain ⟨hex_sub, hy_eq, hfalse, htrue⟩ := htraj.2 n
      have hy_mem : y n ∈ Q := hy_eq ▸ (sublevelBregmanProj_mem_of_exists hex_sub).1
      cases hopt : isOptStep n
      · exact (hfalse hopt).2 ▸ hy_mem
      · obtain ⟨-, -, hex_dual, -, hx_succ⟩ := htrue hopt
        exact hx_succ ▸ dualStepPoint_mem_of_exists hex_dual

/-- Every projected test point `y k` of `IsMethodSGM2Traj` belongs to `Q`. -/
theorem IsMethodSGM2Traj.mem_y {Q : Set E} {f : Fin m → E → ℝ} {df : Fin m → E → StrongDual ℝ E}
    {df0 : E → StrongDual ℝ E} {ψ d : E → ℝ} {h : ℕ → ℝ} {x y : ℕ → E} {lam : ℕ → ℝ}
    {isOptStep : ℕ → Bool} (htraj : IsMethodSGM2Traj Q f df df0 ψ d h x y lam isOptStep)
    (k : ℕ) : y k ∈ Q := by
  obtain ⟨hex_sub, hy_eq, -, -⟩ := htraj.2 k
  exact hy_eq ▸ (sublevelBregmanProj_mem_of_exists hex_sub).1

/-- Linearized constraint feasibility `maxLinearModel f df (x k) (y k) + ψ (y k) ≤ 0` at every
iteration `k`. -/
theorem IsMethodSGM2Traj.model_add_le_zero {Q : Set E} {f : Fin m → E → ℝ}
    {df : Fin m → E → StrongDual ℝ E} {df0 : E → StrongDual ℝ E} {ψ d : E → ℝ} {h : ℕ → ℝ}
    {x y : ℕ → E} {lam : ℕ → ℝ} {isOptStep : ℕ → Bool}
    (htraj : IsMethodSGM2Traj Q f df df0 ψ d h x y lam isOptStep) (k : ℕ) :
    maxLinearModel f df (x k) (y k) + ψ (y k) ≤ 0 := by
  obtain ⟨hex_sub, hy_eq, -, -⟩ := htraj.2 k
  exact hy_eq ▸ (sublevelBregmanProj_mem_of_exists hex_sub).2

/-- When `compositeObj f ψ (x k) ≤ 0`, the feasibility projection leaves `x k` unchanged
(`y k = x k`), and if `0 < h k` the method automatically takes an optimality step
(`isOptStep k = true`). -/
theorem IsMethodSGM2Traj.y_eq_x_of_compositeObj_nonpos {Q : Set E} {f : Fin m → E → ℝ}
    {df : Fin m → E → StrongDual ℝ E} {df0 : E → StrongDual ℝ E} {ψ d : E → ℝ} {h : ℕ → ℝ}
    {x y : ℕ → E} {lam : ℕ → ℝ} {isOptStep : ℕ → Bool}
    (hψ : ConvexOn ℝ Q ψ) (hd : StrongConvexOn Q 1 d)
    (hdiff : ∀ u ∈ Q, DifferentiableAt ℝ d u)
    (htraj : IsMethodSGM2Traj Q f df df0 ψ d h x y lam isOptStep) {k : ℕ}
    (hle : compositeObj f ψ (x k) ≤ 0) :
    y k = x k ∧ (0 < h k → isOptStep k = true) := by
  obtain ⟨-, hy_eq, hfalse, -⟩ := htraj.2 k
  have hyx : y k = x k :=
    hy_eq.trans (sublevelBregmanProj_eq_self_of_le hψ hd (htraj.mem_x k)
      (hdiff _ (htraj.mem_x k)) hle)
  refine ⟨hyx, fun hhk ↦ ?_⟩
  cases hopt : isOptStep k
  · have hb := (hfalse hopt).1
    rw [hyx, nesterovBregman_self] at hb
    linarith [sq_pos_of_pos hhk]
  · rfl

/-- Normalized optimality-step displacement direction
`d_k = ‖y k - x (k + 1)‖⁻¹ • (y k - x (k + 1))`. -/
noncomputable def semiStepDir (y x : ℕ → E) (k : ℕ) : E :=
  ‖y k - x (k + 1)‖⁻¹ • (y k - x (k + 1))

/-- Unapplied definitional unfolding of `semiStepDir`. -/
theorem semiStepDir_def (y x : ℕ → E) :
    semiStepDir y x = fun k ↦ ‖y k - x (k + 1)‖⁻¹ • (y k - x (k + 1)) := by rfl

@[simp, grind =]
theorem semiStepDir_apply (y x : ℕ → E) (k : ℕ) :
    semiStepDir y x k = ‖y k - x (k + 1)‖⁻¹ • (y k - x (k + 1)) := by rfl

/-- On any optimality step (`isOptStep k = true`) with `0 < h k`, `y k ≠ x (k + 1)`. -/
theorem IsMethodSGM2Traj.y_ne_succ {Q : Set E} {f : Fin m → E → ℝ}
    {df : Fin m → E → StrongDual ℝ E} {df0 : E → StrongDual ℝ E} {ψ d : E → ℝ} {h : ℕ → ℝ}
    {x y : ℕ → E} {lam : ℕ → ℝ} {isOptStep : ℕ → Bool}
    (htraj : IsMethodSGM2Traj Q f df df0 ψ d h x y lam isOptStep) {k : ℕ}
    (hopt : isOptStep k = true) (hhk : 0 < h k) :
    y k ≠ x (k + 1) := by
  obtain ⟨-, -, -, hval, hx_succ⟩ := (htraj.2 k).2.2.2 hopt
  exact hx_succ ▸ (dualStepPoint_ne_of_dualStepVal_eq_pos (by positivity) hval).symm

/-- On any optimality step (`isOptStep k = true`) with `0 < h k`, `0 < lam k`. -/
theorem IsMethodSGM2Traj.lam_pos {Q : Set E} {f : Fin m → E → ℝ}
    {df : Fin m → E → StrongDual ℝ E} {df0 : E → StrongDual ℝ E} {ψ d : E → ℝ} {h : ℕ → ℝ}
    {x y : ℕ → E} {lam : ℕ → ℝ} {isOptStep : ℕ → Bool}
    (hd : StrongConvexOn Q 1 d) (hdiff : ∀ u ∈ Q, DifferentiableAt ℝ d u)
    (htraj : IsMethodSGM2Traj Q f df df0 ψ d h x y lam isOptStep) {k : ℕ}
    (hopt : isOptStep k = true) (hhk : 0 < h k) :
    0 < lam k := by
  obtain ⟨-, hlam, -, hval, -⟩ := (htraj.2 k).2.2.2 hopt
  exact pos_of_dualStepVal_eq_pos hd (htraj.mem_y k) (hdiff _ (htraj.mem_y k)) hlam
    (by positivity) hval

/-- On any optimality step (`isOptStep k = true`) with `0 < h k`,
`0 < df0 (y k) (y k - x (k + 1))`. -/
theorem IsMethodSGM2Traj.apply_sub_succ_pos {Q : Set E} {f : Fin m → E → ℝ}
    {df : Fin m → E → StrongDual ℝ E} {df0 : E → StrongDual ℝ E} {ψ d : E → ℝ} {h : ℕ → ℝ}
    {x y : ℕ → E} {lam : ℕ → ℝ} {isOptStep : ℕ → Bool}
    (hd : StrongConvexOn Q 1 d) (hdiff : ∀ u ∈ Q, DifferentiableAt ℝ d u)
    (htraj : IsMethodSGM2Traj Q f df df0 ψ d h x y lam isOptStep) {k : ℕ}
    (hopt : isOptStep k = true) (hhk : 0 < h k) :
    0 < df0 (y k) (y k - x (k + 1)) := by
  obtain ⟨-, hlam, hex, hval, hx_succ⟩ := (htraj.2 k).2.2.2 hopt
  exact hx_succ ▸ apply_sub_dualStepPoint_pos hd (htraj.mem_y k) (hdiff _ (htraj.mem_y k)) hex
    hlam (by positivity) hval

/-- On any optimality step (`isOptStep k = true`) with `0 < h k`, `df0 (y k) ≠ 0`. -/
theorem IsMethodSGM2Traj.df0_ne_zero {Q : Set E} {f : Fin m → E → ℝ}
    {df : Fin m → E → StrongDual ℝ E} {df0 : E → StrongDual ℝ E} {ψ d : E → ℝ} {h : ℕ → ℝ}
    {x y : ℕ → E} {lam : ℕ → ℝ} {isOptStep : ℕ → Bool}
    (hd : StrongConvexOn Q 1 d) (hdiff : ∀ u ∈ Q, DifferentiableAt ℝ d u)
    (htraj : IsMethodSGM2Traj Q f df df0 ψ d h x y lam isOptStep) {k : ℕ}
    (hopt : isOptStep k = true) (hhk : 0 < h k) :
    df0 (y k) ≠ 0 := by
  have hpos := htraj.apply_sub_succ_pos hd hdiff hopt hhk
  intro h0
  rw [h0, zero_apply] at hpos
  exact lt_irrefl 0 hpos

/-- On any optimality step (`isOptStep k = true`) with `0 < h k`, `semiStepDir y x k` is a recession
direction for `df0 (y k)`. -/
theorem IsMethodSGM2Traj.isRecessionDir_semiStepDir {Q : Set E} {f : Fin m → E → ℝ}
    {df : Fin m → E → StrongDual ℝ E} {df0 : E → StrongDual ℝ E} {ψ d : E → ℝ} {h : ℕ → ℝ}
    {x y : ℕ → E} {lam : ℕ → ℝ} {isOptStep : ℕ → Bool}
    (hd : StrongConvexOn Q 1 d) (hdiff : ∀ u ∈ Q, DifferentiableAt ℝ d u)
    (htraj : IsMethodSGM2Traj Q f df df0 ψ d h x y lam isOptStep) {k : ℕ}
    (hopt : isOptStep k = true) (hhk : 0 < h k) :
    IsRecessionDir (df0 (y k)) (semiStepDir y x k) := by
  have hnorm_pos : 0 < ‖y k - x (k + 1)‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (htraj.y_ne_succ hopt hhk))
  have hg_pos := htraj.apply_sub_succ_pos hd hdiff hopt hhk
  rw [isRecessionDir_iff, semiStepDir_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne', map_smul, smul_eq_mul]
  exact ⟨rfl, mul_pos (inv_pos.mpr hnorm_pos) hg_pos⟩

/-- Compact-domain existence of a complete double-step trajectory `IsMethodSGM2Traj` from any
`x_0 ∈ Q` whenever a feasible point `x_star ∈ Q` (`compositeObj f ψ x_star ≤ 0`) exists, `h k > 0`,
and `df0` admits a strict descent direction in `Q` at every sublevel-projected point. -/
theorem exists_isMethodSGM2Traj_of_isCompact {Q : Set E} (hQ_comp : IsCompact Q)
    {f : Fin m → E → ℝ} {df : Fin m → E → StrongDual ℝ E} {df0 : E → StrongDual ℝ E}
    {ψ d : E → ℝ} {h : ℕ → ℝ} {x_0 x_star : E}
    (hx_0 : x_0 ∈ Q) (hx_star : x_star ∈ Q) (hfeas : compositeObj f ψ x_star ≤ 0)
    (hψ_cont : ContinuousOn ψ Q) (hd_cont : ContinuousOn d Q) (hd : StrongConvexOn Q 1 d)
    (hdiff : ∀ u ∈ Q, DifferentiableAt ℝ d u)
    (hsub : ∀ i : Fin m, ∀ u ∈ Q, IsSubgradOn Q (f i) (df i u) u)
    (hh_pos : ∀ k : ℕ, 0 < h k)
    (hdesc : ∀ xBar ∈ Q,
      ∃ z ∈ Q, 0 < df0 (sublevelBregmanProj f df ψ d Q xBar 0)
        (sublevelBregmanProj f df ψ d Q xBar 0 - z)) :
    ∃ (x y : ℕ → E) (lam : ℕ → ℝ) (isOptStep : ℕ → Bool),
      x 0 = x_0 ∧ IsMethodSGM2Traj Q f df df0 ψ d h x y lam isOptStep := by
  classical
  have hne_sub : ∀ u ∈ Q, (compLinearSublevel f df ψ Q u 0).Nonempty := fun u hu ↦ by
    refine ⟨x_star, mem_compLinearSublevel_iff.mpr ⟨hx_star, ?_⟩⟩
    have hle := maxLinearModel_le_maxCompObj (fun i ↦ hsub i u hu) hx_star
    rw [compositeObj_apply] at hfeas
    linarith
  let yOf : E → E := fun u ↦ sublevelBregmanProj f df ψ d Q u 0
  have hyOf_mem : ∀ u ∈ Q, yOf u ∈ Q := fun u hu ↦
    (sublevelBregmanProj_mem_of_exists
      (exists_isMinOn_sublevelBregman f df u 0 hQ_comp hψ_cont hd_cont (hne_sub u hu))).1
  have hex_lam : ∀ k : ℕ, ∀ u ∈ Q,
      ∃ mu : ℝ, 0 ≤ mu ∧
        dualStepVal Q d (df0 (yOf u)) (yOf u) mu = (1 / 2 : ℝ) * (h k) ^ 2 := by
    intro k u hu
    have hc_pos : 0 < (1 / 2 : ℝ) * (h k) ^ 2 := by have := hh_pos k; positivity
    exact ((existsUnique_dualStepVal_eq_iff_of_isCompact hQ_comp hd_cont hd
      (hyOf_mem u hu) (hdiff _ (hyOf_mem u hu)) hc_pos).mpr (hdesc u hu)).exists
  let lamStep : ℕ → E → ℝ := fun k u ↦
    if hu : u ∈ Q then Classical.choose (hex_lam k u hu) else 0
  let optFlag : ℕ → E → Bool := fun k u ↦
    decide (nesterovBregman d u (yOf u) < (1 / 2 : ℝ) * (h k) ^ 2)
  let nextX : ℕ → E → E := fun k u ↦
    if optFlag k u = true then dualStepPoint Q d (df0 (yOf u)) (yOf u) (lamStep k u) else yOf u
  let x : ℕ → E := fun k ↦ Nat.rec x_0 (fun n xn ↦ nextX n xn) k
  have hx_mem : ∀ k : ℕ, x k ∈ Q := by
    intro k
    induction k with
    | zero => exact hx_0
    | succ n ih =>
        change nextX n (x n) ∈ Q
        dsimp only [nextX]
        split_ifs with hflag
        · exact dualStepPoint_mem (df0 (yOf (x n))) (yOf (x n)) (lamStep n (x n))
            hQ_comp ⟨x_0, hx_0⟩ hd_cont
        · exact hyOf_mem (x n) ih
  let y : ℕ → E := fun k ↦ yOf (x k)
  let lam : ℕ → ℝ := fun k ↦ lamStep k (x k)
  let isOptStep : ℕ → Bool := fun k ↦ optFlag k (x k)
  refine ⟨x, y, lam, isOptStep, rfl, ⟨hx_0, fun k ↦ ?_⟩⟩
  have hxk : x k ∈ Q := hx_mem k
  have hex_sub_k := exists_isMinOn_sublevelBregman f df (x k) 0 hQ_comp hψ_cont hd_cont
    (hne_sub (x k) hxk)
  refine ⟨hex_sub_k, rfl, fun hfalse ↦ ?_, fun htrue ↦ ?_⟩
  · have hnot_lt : ¬ nesterovBregman d (x k) (y k) < (1 / 2 : ℝ) * (h k) ^ 2 := by
      simpa [isOptStep, optFlag, y] using hfalse
    have hx_succ : x (k + 1) = y k := by
      change nextX k (x k) = y k
      simp [nextX, isOptStep, hfalse, y]
    exact ⟨not_lt.mp hnot_lt, hx_succ⟩
  · have hlt : nesterovBregman d (x k) (y k) < (1 / 2 : ℝ) * (h k) ^ 2 := by
      simpa [isOptStep, optFlag, y] using htrue
    have hlam_eq : lam k = Classical.choose (hex_lam k (x k) hxk) := by
      simp [lam, lamStep, hxk]
    obtain ⟨hlam_nn, hval_eq⟩ := Classical.choose_spec (hex_lam k (x k) hxk)
    rw [← hlam_eq] at hlam_nn hval_eq
    have hex_dual_k : ∃ z ∈ Q, IsMinOn (bregmanProxObj d (lam k • df0 (y k)) 1 (y k)) Q z :=
      hQ_comp.exists_isMinOn ⟨x_0, hx_0⟩
        (continuousOn_bregmanProxObj (lam k • df0 (y k)) 1 (y k) hd_cont)
    have hx_succ : x (k + 1) = dualStepPoint Q d (df0 (y k)) (y k) (lam k) := by
      change nextX k (x k) = _
      simp [nextX, isOptStep, htrue, y, lam]
    exact ⟨hlt, hlam_nn, hex_dual_k, hval_eq, hx_succ⟩

end Trajectory

/-! ### Active optimality-step set and convergence theorems -/

section MainTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} [NeZero m]

/-- Active optimality-step index set `F_N = {k ∈ [windowStart τ N, N) | isOptStep k = true}`. -/
noncomputable def semiActiveSet (isOptStep : ℕ → Bool) (τ : ℕ → ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.Ico (windowStart τ N) N).filter fun k ↦ isOptStep k = true

/-- Unapplied definitional unfolding of `semiActiveSet`. -/
theorem semiActiveSet_def (isOptStep : ℕ → Bool) (τ : ℕ → ℝ) :
    semiActiveSet isOptStep τ =
      fun N ↦ (Finset.Ico (windowStart τ N) N).filter fun k ↦ isOptStep k = true := by rfl

@[simp, grind =]
theorem mem_semiActiveSet_iff {isOptStep : ℕ → Bool} {τ : ℕ → ℝ} {N k : ℕ} :
    k ∈ semiActiveSet isOptStep τ N ↔
      (windowStart τ N ≤ k ∧ k < N) ∧ isOptStep k = true := by
  simp [semiActiveSet_def]

/-- Feasibility-projection Bregman contraction at iteration `k`: for any `x_star ∈ Q` with
`compositeObj f ψ x_star ≤ 0`,
`β_d(y k, x_star) ≤ β_d(x k, x_star) - β_d(x k, y k)`. -/
theorem nesterovBregman_y_le_of_isMethodSGM2Traj {Q : Set E} {f : Fin m → E → ℝ}
    {df : Fin m → E → StrongDual ℝ E} {df0 : E → StrongDual ℝ E} {ψ d : E → ℝ} {h : ℕ → ℝ}
    {x y : ℕ → E} {lam : ℕ → ℝ} {isOptStep : ℕ → Bool} {x_star : E}
    (hψ : ConvexOn ℝ Q ψ) (hd : ConvexOn ℝ Q d) (hdiff : ∀ u ∈ Q, DifferentiableAt ℝ d u)
    (hsub : ∀ i : Fin m, ∀ u ∈ Q, IsSubgradOn Q (f i) (df i u) u)
    (htraj : IsMethodSGM2Traj Q f df df0 ψ d h x y lam isOptStep)
    (hx_star : x_star ∈ Q) (hfeas : compositeObj f ψ x_star ≤ 0) (k : ℕ) :
    nesterovBregman d (y k) x_star ≤
      nesterovBregman d (x k) x_star - nesterovBregman d (x k) (y k) := by
  obtain ⟨hex_sub, hy_eq, -, -⟩ := htraj.2 k
  have hx_star_sub : x_star ∈ compLinearSublevel f df ψ Q (x k) 0 := by
    rw [mem_compLinearSublevel_iff]
    have hle := maxLinearModel_le_maxCompObj (fun i ↦ hsub i (x k) (htraj.mem_x k)) hx_star
    rw [compositeObj_apply] at hfeas
    exact ⟨hx_star, by linarith⟩
  rw [hy_eq]
  exact nesterovBregman_sublevelBregmanProj_le_of_exists hψ hd hex_sub
    (hy_eq ▸ hdiff _ (htraj.mem_y k)) hx_star_sub

/-- One-step Bregman decrease on a feasibility step (`isOptStep k = false`):
`β_d(x (k + 1), x_star) ≤ β_d(x k, x_star) - (1 / 2) * (h k) ^ 2`. -/
theorem nesterovBregman_succ_le_of_isOptStep_false {Q : Set E} {f : Fin m → E → ℝ}
    {df : Fin m → E → StrongDual ℝ E} {df0 : E → StrongDual ℝ E} {ψ d : E → ℝ} {h : ℕ → ℝ}
    {x y : ℕ → E} {lam : ℕ → ℝ} {isOptStep : ℕ → Bool} {x_star : E}
    (hψ : ConvexOn ℝ Q ψ) (hd : ConvexOn ℝ Q d) (hdiff : ∀ u ∈ Q, DifferentiableAt ℝ d u)
    (hsub : ∀ i : Fin m, ∀ u ∈ Q, IsSubgradOn Q (f i) (df i u) u)
    (htraj : IsMethodSGM2Traj Q f df df0 ψ d h x y lam isOptStep)
    (hx_star : x_star ∈ Q) (hfeas : compositeObj f ψ x_star ≤ 0) {k : ℕ}
    (hfalse : isOptStep k = false) :
    nesterovBregman d (x (k + 1)) x_star ≤
      nesterovBregman d (x k) x_star - (1 / 2 : ℝ) * (h k) ^ 2 := by
  obtain ⟨hbreg_ge, hx_succ⟩ := (htraj.2 k).2.2.1 hfalse
  have hy_le := nesterovBregman_y_le_of_isMethodSGM2Traj hψ hd hdiff hsub htraj hx_star hfeas k
  rw [hx_succ]
  linarith

/-- One-step Bregman recurrence on an optimality step (`isOptStep k = true`) when `0 < h k` and
`0 ≤ df0 (y k) (y k - x_star)`:
`β_d(x (k + 1), x_star) ≤ β_d(x k, x_star) - h k * δ_k + (1 / 2) * (h k) ^ 2`. -/
theorem nesterovBregman_succ_le_of_isOptStep_true {Q : Set E} {f : Fin m → E → ℝ}
    {df : Fin m → E → StrongDual ℝ E} {df0 : E → StrongDual ℝ E} {ψ d : E → ℝ} {h : ℕ → ℝ}
    {x y : ℕ → E} {lam : ℕ → ℝ} {isOptStep : ℕ → Bool} {x_star : E}
    (hψ : ConvexOn ℝ Q ψ) (hd : StrongConvexOn Q 1 d) (hdiff : ∀ u ∈ Q, DifferentiableAt ℝ d u)
    (hsub : ∀ i : Fin m, ∀ u ∈ Q, IsSubgradOn Q (f i) (df i u) u)
    (htraj : IsMethodSGM2Traj Q f df df0 ψ d h x y lam isOptStep)
    (hx_star : x_star ∈ Q) (hfeas : compositeObj f ψ x_star ≤ 0) {k : ℕ}
    (htrue : isOptStep k = true) (hhk : 0 < h k) (hnn : 0 ≤ df0 (y k) (y k - x_star)) :
    nesterovBregman d (x (k + 1)) x_star ≤
      nesterovBregman d (x k) x_star -
        h k * dirProximity (df0 (y k)) x_star (y k) (semiStepDir y x k) +
        (1 / 2 : ℝ) * (h k) ^ 2 := by
  have hd_conv : ConvexOn ℝ Q d := strongConvexOn_zero.mp (hd.mono zero_le_one)
  obtain ⟨-, -, hex_dual, hval, hx_succ⟩ := (htraj.2 k).2.2.2 htrue
  have hdual_step := nesterovBregman_dualStepPoint_le_of_exists hd_conv hex_dual
    (hx_succ ▸ hdiff _ (htraj.mem_x (k + 1))) hx_star
  rw [← hx_succ, hval] at hdual_step
  have hy_le := nesterovBregman_y_le_of_isMethodSGM2Traj hψ hd_conv hdiff hsub htraj hx_star
    hfeas k
  have hbreg_xy_nn : 0 ≤ nesterovBregman d (x k) (y k) :=
    nesterovBregman_nonneg hd_conv (htraj.mem_x k) (htraj.mem_y k) (hdiff _ (htraj.mem_x k))
  have hnorm_pos : 0 < ‖y k - x (k + 1)‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (htraj.y_ne_succ htrue hhk))
  have hlow := sqrt_two_mul_mul_norm_le_mul_apply hd (htraj.mem_y k) (hdiff _ (htraj.mem_y k))
    hex_dual (by positivity) hval
  rw [← hx_succ, show 2 * ((1 / 2 : ℝ) * (h k) ^ 2) = (h k) ^ 2 by ring,
    Real.sqrt_sq hhk.le] at hlow
  have hstep_le : h k ≤ lam k * df0 (y k) (semiStepDir y x k) := by
    have hmul := mul_le_mul_of_nonneg_right hlow (inv_pos.mpr hnorm_pos).le
    rw [mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', mul_one] at hmul
    exact hmul.trans_eq (by rw [semiStepDir_apply, map_smul, smul_eq_mul]; ring)
  have hrec := htraj.isRecessionDir_semiStepDir hd hdiff htrue hhk
  have hdiv : h k / df0 (y k) (semiStepDir y x k) ≤ lam k :=
    (div_le_iff₀ (isRecessionDir_iff.mp hrec).2).mpr hstep_le
  have hprod : h k * dirProximity (df0 (y k)) x_star (y k) (semiStepDir y x k) ≤
      lam k * df0 (y k) (y k - x_star) := by
    rw [dirProximity_def, ← mul_div_assoc]
    simpa only [mul_div_right_comm] using mul_le_mul_of_nonneg_right hdiv hnn
  linarith

private lemma sum_Ico_sub_telescope (r : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (r k - r (k + 1)) = r a - r b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top hn, ih]
      ring

/-- **Nonemptiness of the active optimality-step set `semiActiveSet`** for every horizon
`N ≥ 1 + divDelay τ 0` under bounded Bregman diameter `β_d(u, v) < D` and step schedule
`semiStepSeq D τ`. -/
theorem semiActiveSet_nonempty {Q : Set E} {f : Fin m → E → ℝ} {df : Fin m → E → StrongDual ℝ E}
    {df0 : E → StrongDual ℝ E} {ψ d : E → ℝ} {τ : ℕ → ℝ} {D : ℝ}
    {x y : ℕ → E} {lam : ℕ → ℝ} {isOptStep : ℕ → Bool} {x_star : E} {N : ℕ}
    (hτ : IsSecondOrderDivergent τ) (hD_pos : 0 < D)
    (hD_bound : ∀ u ∈ Q, ∀ v ∈ Q, nesterovBregman d u v < D)
    (hψ : ConvexOn ℝ Q ψ) (hd : StrongConvexOn Q 1 d) (hdiff : ∀ u ∈ Q, DifferentiableAt ℝ d u)
    (hsub : ∀ i : Fin m, ∀ u ∈ Q, IsSubgradOn Q (f i) (df i u) u)
    (htraj : IsMethodSGM2Traj Q f df df0 ψ d (semiStepSeq D τ) x y lam isOptStep)
    (hx_star : x_star ∈ Q) (hfeas : compositeObj f ψ x_star ≤ 0)
    (hN : 1 + divDelay τ 0 ≤ N) :
    (semiActiveSet isOptStep τ N).Nonempty := by
  have hd_conv : ConvexOn ℝ Q d := strongConvexOn_zero.mp (hd.mono zero_le_one)
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hall_false : ∀ k ∈ Finset.Ico (windowStart τ N) N, isOptStep k = false := by
    intro k hk
    cases hopt : isOptStep k
    · rfl
    · exfalso
      have hmem : k ∈ semiActiveSet isOptStep τ N :=
        mem_semiActiveSet_iff.mpr ⟨Finset.mem_Ico.mp hk, hopt⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty k hmem
  have hsum_step : (1 / 2 : ℝ) *
        ∑ k ∈ Finset.Ico (windowStart τ N) N, (semiStepSeq D τ k) ^ 2 ≤
      nesterovBregman d (x (windowStart τ N)) x_star - nesterovBregman d (x N) x_star := by
    rw [Finset.mul_sum, ← sum_Ico_sub_telescope (fun k ↦ nesterovBregman d (x k) x_star)
      (windowStart_lt τ hN).le]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    linarith [nesterovBregman_succ_le_of_isOptStep_false hψ hd_conv hdiff hsub htraj hx_star
      hfeas (hall_false k hk)]
  have hD_le := le_sum_half_step_sq_Ico_windowStart hτ hD_pos.le hN
  simp only [← semiStepSeq_apply] at hD_le
  have hr_lt : nesterovBregman d (x (windowStart τ N)) x_star < D :=
    hD_bound _ (htraj.mem_x _) x_star hx_star
  have hrN_nn : 0 ≤ nesterovBregman d (x N) x_star :=
    nesterovBregman_nonneg hd_conv (htraj.mem_x N) hx_star (hdiff _ (htraj.mem_x N))
  linarith

/-- **Strict directional proximity convergence rate (`δ_N^* < h_{k(N)}`)** for the double-step
method: for every `N ≥ 1 + divDelay τ 0`, there exists `k ∈ semiActiveSet isOptStep τ N` with
`dirProximity (df0 (y k)) x_star (y k) (semiStepDir y x k) < semiStepSeq D τ (windowStart τ N)`. -/
theorem exists_mem_semiActiveSet_dirProximity_lt {Q : Set E} {f : Fin m → E → ℝ}
    {df : Fin m → E → StrongDual ℝ E} {df0 : E → StrongDual ℝ E} {ψ d : E → ℝ} {τ : ℕ → ℝ}
    {D : ℝ} {x y : ℕ → E} {lam : ℕ → ℝ} {isOptStep : ℕ → Bool} {x_star : E} {N : ℕ}
    (hτ : IsSecondOrderDivergent τ) (hD_pos : 0 < D)
    (hD_bound : ∀ u ∈ Q, ∀ v ∈ Q, nesterovBregman d u v < D)
    (hψ : ConvexOn ℝ Q ψ) (hd : StrongConvexOn Q 1 d) (hdiff : ∀ u ∈ Q, DifferentiableAt ℝ d u)
    (hsub : ∀ i : Fin m, ∀ u ∈ Q, IsSubgradOn Q (f i) (df i u) u)
    (htraj : IsMethodSGM2Traj Q f df df0 ψ d (semiStepSeq D τ) x y lam isOptStep)
    (hx_star : x_star ∈ Q) (hfeas : compositeObj f ψ x_star ≤ 0)
    (hN : 1 + divDelay τ 0 ≤ N) :
    ∃ k ∈ semiActiveSet isOptStep τ N,
      dirProximity (df0 (y k)) x_star (y k) (semiStepDir y x k) <
        semiStepSeq D τ (windowStart τ N) := by
  have hd_conv : ConvexOn ℝ Q d := strongConvexOn_zero.mp (hd.mono zero_le_one)
  by_cases hex_neg : ∃ k ∈ semiActiveSet isOptStep τ N, df0 (y k) (y k - x_star) < 0
  · obtain ⟨k, hk, hneg⟩ := hex_neg
    have hopt : isOptStep k = true := (mem_semiActiveSet_iff.mp hk).2
    have hrec := htraj.isRecessionDir_semiStepDir hd hdiff hopt (semiStepSeq_pos hD_pos hτ k)
    refine ⟨k, hk, ?_⟩
    have hδ_neg : dirProximity (df0 (y k)) x_star (y k) (semiStepDir y x k) < 0 := by
      rw [dirProximity_def]
      exact div_neg_of_neg_of_pos hneg (isRecessionDir_iff.mp hrec).2
    exact hδ_neg.trans (semiStepSeq_pos hD_pos hτ (windowStart τ N))
  · push Not at hex_neg
    by_contra! hge
    have hstep_dec : ∀ k ∈ Finset.Ico (windowStart τ N) N,
        (1 / 2 : ℝ) * (semiStepSeq D τ k) ^ 2 ≤
          nesterovBregman d (x k) x_star - nesterovBregman d (x (k + 1)) x_star := by
      intro k hk
      cases hopt : isOptStep k
      · linarith [nesterovBregman_succ_le_of_isOptStep_false hψ hd_conv hdiff hsub htraj hx_star
          hfeas hopt]
      · have hk_act : k ∈ semiActiveSet isOptStep τ N :=
          mem_semiActiveSet_iff.mpr ⟨Finset.mem_Ico.mp hk, hopt⟩
        have hhk_pos : 0 < semiStepSeq D τ k := semiStepSeq_pos hD_pos hτ k
        have hhk_le : semiStepSeq D τ k ≤
            dirProximity (df0 (y k)) x_star (y k) (semiStepDir y x k) :=
          (semiStepSeq_antitone D hτ (Finset.mem_Ico.mp hk).1).trans (hge k hk_act)
        have hsq_le : (semiStepSeq D τ k) ^ 2 ≤
            semiStepSeq D τ k * dirProximity (df0 (y k)) x_star (y k) (semiStepDir y x k) := by
          simpa [sq] using mul_le_mul_of_nonneg_left hhk_le hhk_pos.le
        have hrec_step := nesterovBregman_succ_le_of_isOptStep_true hψ hd hdiff hsub htraj
          hx_star hfeas hopt hhk_pos (hex_neg k hk_act)
        linarith
    have hsum_step : (1 / 2 : ℝ) *
          ∑ k ∈ Finset.Ico (windowStart τ N) N, (semiStepSeq D τ k) ^ 2 ≤
        nesterovBregman d (x (windowStart τ N)) x_star - nesterovBregman d (x N) x_star := by
      rw [Finset.mul_sum, ← sum_Ico_sub_telescope (fun k ↦ nesterovBregman d (x k) x_star)
        (windowStart_lt τ hN).le]
      exact Finset.sum_le_sum hstep_dec
    have hD_le := le_sum_half_step_sq_Ico_windowStart hτ hD_pos.le hN
    simp only [← semiStepSeq_apply] at hD_le
    have hr_lt : nesterovBregman d (x (windowStart τ N)) x_star < D :=
      hD_bound _ (htraj.mem_x _) x_star hx_star
    have hrN_nn : 0 ≤ nesterovBregman d (x N) x_star :=
      nesterovBregman_nonneg hd_conv (htraj.mem_x N) hx_star (hdiff _ (htraj.mem_x N))
    linarith

/-- **Constraint infeasibility bound on `semiActiveSet`** under `IsHolderSmoothComp`: for
`ν ∈ Set.Icc (0 : ℝ) 1`, `0 ≤ L_ν`, and every `k ∈ semiActiveSet isOptStep τ N`,
`compositeObj f ψ (y k) ≤ (L_ν / (1 + ν)) * (semiStepSeq D τ (windowStart τ N)) ^ (1 + ν)`. -/
theorem compositeObj_le_of_mem_semiActiveSet {Q : Set E} {f : Fin m → E → ℝ}
    {df : Fin m → E → StrongDual ℝ E} {df0 : E → StrongDual ℝ E} {ψ d : E → ℝ} {τ : ℕ → ℝ}
    {D ν L_ν : ℝ} {x y : ℕ → E} {lam : ℕ → ℝ} {isOptStep : ℕ → Bool} {N k : ℕ}
    (hτ : IsSecondOrderDivergent τ) (hD_pos : 0 < D)
    (hν : ν ∈ Set.Icc (0 : ℝ) 1) (hL : 0 ≤ L_ν)
    (hd : StrongConvexOn Q 1 d) (hdiff : ∀ u ∈ Q, DifferentiableAt ℝ d u)
    (hhol : IsHolderSmoothComp Q f df ν L_ν)
    (htraj : IsMethodSGM2Traj Q f df df0 ψ d (semiStepSeq D τ) x y lam isOptStep)
    (hk : k ∈ semiActiveSet isOptStep τ N) :
    compositeObj f ψ (y k) ≤
      (L_ν / (1 + ν)) * (semiStepSeq D τ (windowStart τ N)) ^ (1 + ν) := by
  obtain ⟨⟨hk_ge, -⟩, hopt⟩ := mem_semiActiveSet_iff.mp hk
  have hbreg_lt := ((htraj.2 k).2.2.2 hopt).1
  have hbreg_low := nesterovBregman_ge_half_norm_sq hd (htraj.mem_x k) (htraj.mem_y k)
    (hdiff _ (htraj.mem_x k))
  have hh_le : semiStepSeq D τ k ≤ semiStepSeq D τ (windowStart τ N) :=
    semiStepSeq_antitone D hτ hk_ge
  have hh_pos : 0 < semiStepSeq D τ (windowStart τ N) := semiStepSeq_pos hD_pos hτ _
  have hhk_pos : 0 < semiStepSeq D τ k := semiStepSeq_pos hD_pos hτ k
  have hnorm_sq : ‖y k - x k‖ ^ 2 ≤ (semiStepSeq D τ (windowStart τ N)) ^ 2 := by
    rw [norm_sub_rev (y k) (x k)]
    have hsq_step : (semiStepSeq D τ k) ^ 2 ≤ (semiStepSeq D τ (windowStart τ N)) ^ 2 :=
      pow_le_pow_left₀ hhk_pos.le hh_le 2
    linarith
  have hnorm_le : ‖y k - x k‖ ≤ semiStepSeq D τ (windowStart τ N) :=
    (abs_le_of_sq_le_sq' hnorm_sq hh_pos.le).2
  have h1ν_pos : 0 < 1 + ν := by linarith [hν.1]
  have hpow_le : ‖y k - x k‖ ^ (1 + ν) ≤ (semiStepSeq D τ (windowStart τ N)) ^ (1 + ν) :=
    Real.rpow_le_rpow (norm_nonneg _) hnorm_le h1ν_pos.le
  have hF_up := compositeObj_le_maxLinearModel_add_of_holder ψ hhol (htraj.mem_x k) (htraj.mem_y k)
  have hmod := htraj.model_add_le_zero k
  have hmul := mul_le_mul_of_nonneg_left hpow_le (div_nonneg hL h1ν_pos.le)
  linarith

/-! ### Growth-modulus objective rates, inverse-square-root specialization, and witness -/

/-- **Quasi-convex growth-modulus objective rate** for `IsMethodSGM2Traj`: when `Q ⊆ dom_f0` and
`df0` satisfies the sublevel implication `0 ≤ df0 u (z - u) → f0 u ≤ f0 z` on `Q × dom_f0`
(with `df0 (y k) ≠ 0` automatic on `semiActiveSet`), for every `N ≥ 1 + divDelay τ 0` there exists
`k ∈ semiActiveSet isOptStep τ N` such that
`((f0 (y k) - f0 x_star : ℝ) : EReal) ≤
  growthModulus dom_f0 f0 x_star (semiStepSeq D τ (windowStart τ N))`. -/
theorem exists_mem_semiActiveSet_sub_le_growthModulus_of_quasiconvex {dom_f0 Q : Set E}
    {f0 : E → ℝ} {f : Fin m → E → ℝ} {df : Fin m → E → StrongDual ℝ E}
    {df0 : E → StrongDual ℝ E} {ψ d : E → ℝ} {τ : ℕ → ℝ} {D : ℝ}
    {x y : ℕ → E} {lam : ℕ → ℝ} {isOptStep : ℕ → Bool} {x_star : E} {N : ℕ}
    (hQ : Q ⊆ dom_f0) (hτ : IsSecondOrderDivergent τ) (hD_pos : 0 < D)
    (hD_bound : ∀ u ∈ Q, ∀ v ∈ Q, nesterovBregman d u v < D)
    (hψ : ConvexOn ℝ Q ψ) (hd : StrongConvexOn Q 1 d) (hdiff : ∀ u ∈ Q, DifferentiableAt ℝ d u)
    (hsub : ∀ i : Fin m, ∀ u ∈ Q, IsSubgradOn Q (f i) (df i u) u)
    (hqconv : ∀ u ∈ Q, ∀ z ∈ dom_f0, 0 ≤ df0 u (z - u) → f0 u ≤ f0 z)
    (htraj : IsMethodSGM2Traj Q f df df0 ψ d (semiStepSeq D τ) x y lam isOptStep)
    (hx_star : x_star ∈ Q) (hfeas : compositeObj f ψ x_star ≤ 0)
    (hN : 1 + divDelay τ 0 ≤ N) :
    ∃ k ∈ semiActiveSet isOptStep τ N,
      ((f0 (y k) - f0 x_star : ℝ) : EReal) ≤
        growthModulus dom_f0 f0 x_star (semiStepSeq D τ (windowStart τ N)) := by
  have hh_pos : 0 < semiStepSeq D τ (windowStart τ N) := semiStepSeq_pos hD_pos hτ _
  by_cases hex_le : ∃ k ∈ semiActiveSet isOptStep τ N, f0 (y k) ≤ f0 x_star
  · obtain ⟨k, hk, hle⟩ := hex_le
    exact ⟨k, hk,
      (EReal.coe_le_coe_iff.mpr (sub_nonpos.mpr hle)).trans (growthModulus_nonneg hh_pos.le)⟩
  · push Not at hex_le
    obtain ⟨k, hk, hδ_lt⟩ := exists_mem_semiActiveSet_dirProximity_lt hτ hD_pos hD_bound hψ hd
      hdiff hsub htraj hx_star hfeas hN
    have hopt : isOptStep k = true := (mem_semiActiveSet_iff.mp hk).2
    have hhk_pos : 0 < semiStepSeq D τ k := semiStepSeq_pos hD_pos hτ k
    have horacle : IsQuasiGradOracle dom_f0 f0 (df0 (y k)) (y k) :=
      isQuasiGradOracle_iff.mpr ⟨htraj.df0_ne_zero hd hdiff hopt hhk_pos,
        hqconv (y k) (htraj.mem_y k)⟩
    have hrec := htraj.isRecessionDir_semiStepDir hd hdiff hopt hhk_pos
    exact ⟨k, hk,
      (sub_le_growthModulus_dirProximity_of_lt horacle hrec (hQ hx_star) (hex_le k hk)).trans
        (growthModulus_mono hδ_lt.le)⟩

/-- **Convex-subgradient growth-modulus objective rate** for `IsMethodSGM2Traj`: when `Q ⊆ dom_f0`
and `∀ u ∈ Q, IsSubgradOn dom_f0 f0 (df0 u) u`, there exists `k ∈ semiActiveSet isOptStep τ N` with
`((f0 (y k) - f0 x_star : ℝ) : EReal) ≤
  growthModulus dom_f0 f0 x_star (semiStepSeq D τ (windowStart τ N))`. -/
theorem exists_mem_semiActiveSet_sub_le_growthModulus {dom_f0 Q : Set E}
    {f0 : E → ℝ} {f : Fin m → E → ℝ} {df : Fin m → E → StrongDual ℝ E}
    {df0 : E → StrongDual ℝ E} {ψ d : E → ℝ} {τ : ℕ → ℝ} {D : ℝ}
    {x y : ℕ → E} {lam : ℕ → ℝ} {isOptStep : ℕ → Bool} {x_star : E} {N : ℕ}
    (hQ : Q ⊆ dom_f0) (hτ : IsSecondOrderDivergent τ) (hD_pos : 0 < D)
    (hD_bound : ∀ u ∈ Q, ∀ v ∈ Q, nesterovBregman d u v < D)
    (hψ : ConvexOn ℝ Q ψ) (hd : StrongConvexOn Q 1 d) (hdiff : ∀ u ∈ Q, DifferentiableAt ℝ d u)
    (hsub : ∀ i : Fin m, ∀ u ∈ Q, IsSubgradOn Q (f i) (df i u) u)
    (hsub0 : ∀ u ∈ Q, IsSubgradOn dom_f0 f0 (df0 u) u)
    (htraj : IsMethodSGM2Traj Q f df df0 ψ d (semiStepSeq D τ) x y lam isOptStep)
    (hx_star : x_star ∈ Q) (hfeas : compositeObj f ψ x_star ≤ 0)
    (hN : 1 + divDelay τ 0 ≤ N) :
    ∃ k ∈ semiActiveSet isOptStep τ N,
      ((f0 (y k) - f0 x_star : ℝ) : EReal) ≤
        growthModulus dom_f0 f0 x_star (semiStepSeq D τ (windowStart τ N)) :=
  exists_mem_semiActiveSet_sub_le_growthModulus_of_quasiconvex hQ hτ hD_pos hD_bound hψ hd hdiff
    hsub (fun u hu z hz hgz ↦ by linarith [isSubgradOn_iff.mp (hsub0 u hu) z hz]) htraj hx_star
    hfeas hN

/-- Even-horizon nonemptiness of `semiActiveSet` under `harmonicSqrtTauSeq` at `N = 2 * M`
(`1 ≤ M`). -/
theorem semiActiveSet_harmonicSqrtTauSeq_nonempty {Q : Set E} {f : Fin m → E → ℝ}
    {df : Fin m → E → StrongDual ℝ E} {df0 : E → StrongDual ℝ E} {ψ d : E → ℝ} {D : ℝ}
    {x y : ℕ → E} {lam : ℕ → ℝ} {isOptStep : ℕ → Bool} {x_star : E} {M : ℕ}
    (hD_pos : 0 < D) (hD_bound : ∀ u ∈ Q, ∀ v ∈ Q, nesterovBregman d u v < D)
    (hψ : ConvexOn ℝ Q ψ) (hd : StrongConvexOn Q 1 d) (hdiff : ∀ u ∈ Q, DifferentiableAt ℝ d u)
    (hsub : ∀ i : Fin m, ∀ u ∈ Q, IsSubgradOn Q (f i) (df i u) u)
    (htraj : IsMethodSGM2Traj Q f df df0 ψ d (semiStepSeq D harmonicSqrtTauSeq) x y lam isOptStep)
    (hx_star : x_star ∈ Q) (hfeas : compositeObj f ψ x_star ≤ 0) (hM : 1 ≤ M) :
    (semiActiveSet isOptStep harmonicSqrtTauSeq (2 * M)).Nonempty :=
  semiActiveSet_nonempty isSecondOrderDivergent_harmonicSqrtTauSeq hD_pos hD_bound hψ hd hdiff
    hsub htraj hx_star hfeas (by rw [divDelay_harmonicSqrtTauSeq_zero]; omega)

/-- Even-horizon `O((M + 1) ^ (-(1 + ν) / 2))` constraint-infeasibility bound under
`harmonicSqrtTauSeq` at `N = 2 * M` (`1 ≤ M`): for every
`k ∈ semiActiveSet isOptStep harmonicSqrtTauSeq (2 * M)`,
`compositeObj f ψ (y k) ≤ (L_ν / (1 + ν)) * (2 * √D / √(M + 1)) ^ (1 + ν)`. -/
theorem compositeObj_le_of_mem_semiActiveSet_harmonicSqrtTauSeq {Q : Set E} {f : Fin m → E → ℝ}
    {df : Fin m → E → StrongDual ℝ E} {df0 : E → StrongDual ℝ E} {ψ d : E → ℝ} {D ν L_ν : ℝ}
    {x y : ℕ → E} {lam : ℕ → ℝ} {isOptStep : ℕ → Bool} {M k : ℕ}
    (hD_pos : 0 < D) (hν : ν ∈ Set.Icc (0 : ℝ) 1) (hL : 0 ≤ L_ν)
    (hd : StrongConvexOn Q 1 d) (hdiff : ∀ u ∈ Q, DifferentiableAt ℝ d u)
    (hhol : IsHolderSmoothComp Q f df ν L_ν)
    (htraj : IsMethodSGM2Traj Q f df df0 ψ d (semiStepSeq D harmonicSqrtTauSeq) x y lam isOptStep)
    (hM : 1 ≤ M) (hk : k ∈ semiActiveSet isOptStep harmonicSqrtTauSeq (2 * M)) :
    compositeObj f ψ (y k) ≤
      (L_ν / (1 + ν)) * (2 * Real.sqrt D / Real.sqrt ((M : ℝ) + 1)) ^ (1 + ν) := by
  have h1 := compositeObj_le_of_mem_semiActiveSet isSecondOrderDivergent_harmonicSqrtTauSeq hD_pos
    hν hL hd hdiff hhol htraj hk
  have hstep_le : semiStepSeq D harmonicSqrtTauSeq (windowStart harmonicSqrtTauSeq (2 * M)) ≤
      2 * Real.sqrt D / Real.sqrt ((M : ℝ) + 1) := by
    simpa only [semiStepSeq_apply] using harmonicSqrt_step_windowStart_two_mul_le D hM
  have hh_nn : 0 ≤ semiStepSeq D harmonicSqrtTauSeq (windowStart harmonicSqrtTauSeq (2 * M)) :=
    (semiStepSeq_pos hD_pos isSecondOrderDivergent_harmonicSqrtTauSeq _).le
  have h1ν_pos : 0 < 1 + ν := by linarith [hν.1]
  have hpow := Real.rpow_le_rpow hh_nn hstep_le h1ν_pos.le
  exact h1.trans (mul_le_mul_of_nonneg_left hpow (div_nonneg hL h1ν_pos.le))

/-- Even-horizon objective growth-modulus bound under `harmonicSqrtTauSeq` at `N = 2 * M`
(`1 ≤ M`): there exists `k ∈ semiActiveSet isOptStep harmonicSqrtTauSeq (2 * M)` such that
`((f0 (y k) - f0 x_star : ℝ) : EReal) ≤
  growthModulus dom_f0 f0 x_star (2 * √D / √(M + 1))`. -/
theorem exists_mem_semiActiveSet_harmonicSqrtTauSeq_sub_le_growthModulus {dom_f0 Q : Set E}
    {f0 : E → ℝ} {f : Fin m → E → ℝ} {df : Fin m → E → StrongDual ℝ E}
    {df0 : E → StrongDual ℝ E} {ψ d : E → ℝ} {D : ℝ}
    {x y : ℕ → E} {lam : ℕ → ℝ} {isOptStep : ℕ → Bool} {x_star : E} {M : ℕ}
    (hQ : Q ⊆ dom_f0) (hD_pos : 0 < D) (hD_bound : ∀ u ∈ Q, ∀ v ∈ Q, nesterovBregman d u v < D)
    (hψ : ConvexOn ℝ Q ψ) (hd : StrongConvexOn Q 1 d) (hdiff : ∀ u ∈ Q, DifferentiableAt ℝ d u)
    (hsub : ∀ i : Fin m, ∀ u ∈ Q, IsSubgradOn Q (f i) (df i u) u)
    (hsub0 : ∀ u ∈ Q, IsSubgradOn dom_f0 f0 (df0 u) u)
    (htraj : IsMethodSGM2Traj Q f df df0 ψ d (semiStepSeq D harmonicSqrtTauSeq) x y lam isOptStep)
    (hx_star : x_star ∈ Q) (hfeas : compositeObj f ψ x_star ≤ 0) (hM : 1 ≤ M) :
    ∃ k ∈ semiActiveSet isOptStep harmonicSqrtTauSeq (2 * M),
      ((f0 (y k) - f0 x_star : ℝ) : EReal) ≤
        growthModulus dom_f0 f0 x_star (2 * Real.sqrt D / Real.sqrt ((M : ℝ) + 1)) := by
  have hN : 1 + divDelay harmonicSqrtTauSeq 0 ≤ 2 * M := by
    rw [divDelay_harmonicSqrtTauSeq_zero]; omega
  obtain ⟨k, hk, hle⟩ := exists_mem_semiActiveSet_sub_le_growthModulus hQ
    isSecondOrderDivergent_harmonicSqrtTauSeq hD_pos hD_bound hψ hd hdiff hsub hsub0 htraj
    hx_star hfeas hN
  have hstep_le : semiStepSeq D harmonicSqrtTauSeq (windowStart harmonicSqrtTauSeq (2 * M)) ≤
      2 * Real.sqrt D / Real.sqrt ((M : ℝ) + 1) := by
    simpa only [semiStepSeq_apply] using harmonicSqrt_step_windowStart_two_mul_le D hM
  exact ⟨k, hk, hle.trans (growthModulus_mono hstep_le)⟩

end MainTheorem

section ConcreteWitness

/-- Concrete constrained semi-composite witness on `Q = Set.Icc (-2 : ℝ) 2` minimizing `f0(z) = z`
subject to `-z ≤ 0` (`x_star = 0`) from an infeasible start `x 0 = -1` under `harmonicSqrtTauSeq`
and `D = 9`, verifying trajectory existence, active-set nonemptiness, constraint feasibility, and
`O(1 / √(M + 1))` objective convergence for every `M ≥ 1`. -/
theorem exists_methodSGM2_harmonicSqrt_witness :
    let Q : Set ℝ := Set.Icc (-2 : ℝ) 2
    let f0 : ℝ → ℝ := fun z ↦ z
    let df0 : ℝ → StrongDual ℝ ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let f : Fin 1 → ℝ → ℝ := fun _ z ↦ -z
    let df : Fin 1 → ℝ → StrongDual ℝ ℝ := fun _ _ ↦ -ContinuousLinearMap.id ℝ ℝ
    let ψ : ℝ → ℝ := fun _ ↦ 0
    let d : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    ∃ (x y : ℕ → ℝ) (lam : ℕ → ℝ) (isOptStep : ℕ → Bool),
      x 0 = -1 ∧
      IsMethodSGM2Traj Q f df df0 ψ d (semiStepSeq 9 harmonicSqrtTauSeq) x y lam isOptStep ∧
      ∀ M : ℕ, 1 ≤ M →
        (semiActiveSet isOptStep harmonicSqrtTauSeq (2 * M)).Nonempty ∧
        (∀ k ∈ semiActiveSet isOptStep harmonicSqrtTauSeq (2 * M), compositeObj f ψ (y k) ≤ 0) ∧
        ∃ k ∈ semiActiveSet isOptStep harmonicSqrtTauSeq (2 * M),
          f0 (y k) - f0 0 ≤ 6 / Real.sqrt ((M : ℝ) + 1) := by
  intro Q f0 df0 f df ψ d
  have hQ_comp : IsCompact Q := isCompact_Icc
  have hQ_conv : Convex ℝ Q := convex_Icc (-2) 2
  have hψ_cont : ContinuousOn ψ Q := continuousOn_const
  have hψ_conv : ConvexOn ℝ Q ψ := convexOn_const 0 hQ_conv
  have hd_cont : ContinuousOn d Q := (continuous_norm.pow 2).const_mul (1 / 2 : ℝ) |>.continuousOn
  have hd_sc : StrongConvexOn Q 1 d := strongConvexOn_half_norm_sq hQ_conv
  have hd_fderiv : ∀ z : ℝ, HasFDerivAt d (z • ContinuousLinearMap.id ℝ ℝ) z := by
    intro z
    have hd_eq : d = fun w : ℝ ↦ (1 / 2 : ℝ) * w ^ 2 := by
      ext w; simp [d, Real.norm_eq_abs, sq_abs]
    rw [hd_eq]
    have hd1 : HasDerivAt (fun w : ℝ ↦ (1 / 2 : ℝ) * w ^ 2) z z := by
      simpa using ((hasDerivAt_pow 2 z).const_mul (1 / 2 : ℝ))
    have hclm : ContinuousLinearMap.toSpanSingleton ℝ z = z • ContinuousLinearMap.id ℝ ℝ := by
      ext; simp [mul_comm]
    exact hclm ▸ hd1.hasFDerivAt
  have hd_diff : ∀ u ∈ Q, DifferentiableAt ℝ d u := fun u _ ↦ (hd_fderiv u).differentiableAt
  have hbreg_eval : ∀ u v : ℝ, nesterovBregman d u v = (1 / 2 : ℝ) * (u - v) ^ 2 := by
    intro u v
    rw [nesterovBregman_eq_of_hasFDerivAt (hd_fderiv u) v]
    simp only [d, Real.norm_eq_abs, sq_abs, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    ring
  have hD_pos : (0 : ℝ) < 9 := by norm_num
  have hD_bound : ∀ u ∈ Q, ∀ v ∈ Q, nesterovBregman d u v < 9 := by
    intro u hu v hv
    rw [hbreg_eval]
    nlinarith [hu.1, hu.2, hv.1, hv.2]
  have hsub : ∀ i : Fin 1, ∀ u ∈ Q, IsSubgradOn Q (f i) (df i u) u := by
    intro i u _; rw [isSubgradOn_iff]; intro v _; fin_cases i
    simp only [f, df, neg_apply, ContinuousLinearMap.id_apply]
    linarith
  have hsub0 : ∀ u ∈ Q, IsSubgradOn Set.univ f0 (df0 u) u := by
    intro u _; rw [isSubgradOn_iff]; intro v _
    simp only [f0, df0, ContinuousLinearMap.id_apply]
    linarith
  have hhol : IsHolderSmoothComp Q f df 1 0 := by
    rw [isHolderSmoothComp_iff]; intro i u _ v _; fin_cases i
    simp only [f, df, neg_apply, ContinuousLinearMap.id_apply, zero_div, zero_mul, add_zero]
    linarith
  have hx0 : (-1 : ℝ) ∈ Q := by norm_num [Q]
  have hx_star : (0 : ℝ) ∈ Q := by norm_num [Q]
  have hfeas : compositeObj f ψ 0 ≤ 0 := by
    rw [compositeObj_apply, maxCompObj_apply]
    simp [f, ψ]
  have hdesc : ∀ xBar ∈ Q,
      ∃ z ∈ Q, 0 < df0 (sublevelBregmanProj f df ψ d Q xBar 0)
        (sublevelBregmanProj f df ψ d Q xBar 0 - z) := by
    intro xBar hxBar
    have hne : (compLinearSublevel f df ψ Q xBar 0).Nonempty := by
      refine ⟨0, mem_compLinearSublevel_iff.mpr ⟨hx_star, ?_⟩⟩
      rw [maxLinearModel_apply]
      simp [f, df, ψ]
    have hmem := sublevelBregmanProj_mem_of_exists
      (exists_isMinOn_sublevelBregman f df xBar 0 hQ_comp hψ_cont hd_cont hne)
    have hlin : maxLinearModel f df xBar (sublevelBregmanProj f df ψ d Q xBar 0) =
        -sublevelBregmanProj f df ψ d Q xBar 0 := by
      rw [maxLinearModel_apply]
      have huniv : (Finset.univ : Finset (Fin 1)) = {0} := rfl
      simp only [huniv, Finset.sup'_singleton, f, df, neg_apply, ContinuousLinearMap.id_apply]
      ring
    have hy_nn : 0 ≤ sublevelBregmanProj f df ψ d Q xBar 0 := by
      have h2 := hmem.2
      rw [hlin] at h2
      simp only [ψ, add_zero] at h2
      linarith
    refine ⟨-2, by norm_num [Q], ?_⟩
    simp only [df0, ContinuousLinearMap.id_apply]
    linarith
  have hh_pos : ∀ k : ℕ, 0 < semiStepSeq 9 harmonicSqrtTauSeq k :=
    semiStepSeq_pos hD_pos isSecondOrderDivergent_harmonicSqrtTauSeq
  obtain ⟨x, y, lam, isOptStep, hx0_eq, htraj⟩ :=
    exists_isMethodSGM2Traj_of_isCompact hQ_comp hx0 hx_star hfeas hψ_cont hd_cont hd_sc hd_diff
      hsub hh_pos hdesc
  refine ⟨x, y, lam, isOptStep, hx0_eq, htraj, fun M hM ↦ ?_⟩
  have hne_act := semiActiveSet_harmonicSqrtTauSeq_nonempty hD_pos hD_bound hψ_conv hd_sc
    hd_diff hsub htraj hx_star hfeas hM
  have hfeas_act : ∀ k ∈ semiActiveSet isOptStep harmonicSqrtTauSeq (2 * M),
      compositeObj f ψ (y k) ≤ 0 := by
    intro k hk
    have h := compositeObj_le_of_mem_semiActiveSet_harmonicSqrtTauSeq hD_pos
      ⟨zero_le_one, le_rfl⟩ le_rfl hd_sc hd_diff hhol htraj hM hk
    simpa using h
  obtain ⟨k, hk, hgm⟩ := exists_mem_semiActiveSet_harmonicSqrtTauSeq_sub_le_growthModulus
    (subset_univ Q) hD_pos hD_bound hψ_conv hd_sc hd_diff hsub hsub0 htraj hx_star hfeas hM
  let R : ℝ := 2 * Real.sqrt 9 / Real.sqrt ((M : ℝ) + 1)
  have hR_eq : R = 6 / Real.sqrt ((M : ℝ) + 1) := by
    dsimp only [R]
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ring
  have hgm_le : growthModulus Set.univ f0 0 R ≤ ((R : ℝ) : EReal) := by
    classical
    rw [growthModulus_apply]
    refine iSup₂_le fun z hz ↦ ?_
    simp only [Set.mem_univ, ↓reduceIte, EReal.coe_le_coe_iff, f0, sub_zero]
    rw [Real.norm_eq_abs, sub_zero] at hz
    exact (le_abs_self z).trans hz
  have hreal_le : f0 (y k) - f0 0 ≤ 6 / Real.sqrt ((M : ℝ) + 1) := by
    have hcomb : ((f0 (y k) - f0 0 : ℝ) : EReal) ≤ ((R : ℝ) : EReal) := hgm.trans hgm_le
    rw [← hR_eq]
    exact EReal.coe_le_coe_iff.mp hcomb
  exact ⟨hne_act, hfeas_act, k, hk, hreal_le⟩

end ConcreteWitness

end Papers.arxiv_2311_13838
