module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2307_04581.SemiDiscreteODE

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Backward-Difference Time Discretization, Stability, and Picard Iteration

Formalizes the backward-difference time discretization, $\alpha$-family one-step matrices,
coupled block algebraic system, unconditional linear $L^2$ energy dissipation, negative-reaction
instability sharpness counterexamples, and Picard contraction convergence theorem for Sections 2–3
and the Conclusion of Hazrat Ali, Nilormy Gupta Trisha, and Md. Shafiqul Islam,
*Galerkin-Bernstein Approximations of the System of Time Dependent Nonlinear Parabolic PDEs*
(`arXiv:2307.04581`).

## Main declarations

- Step matrices & $\alpha$-family: `Papers.arxiv_2307_04581.stepMatOne`,
  `Papers.arxiv_2307_04581.stepMatTwo`,
  `Papers.arxiv_2307_04581.stepMatOne_eq_smul_stiffness_add_smul_gram`,
  `Papers.arxiv_2307_04581.stepMatTwo_eq_smul_stiffness_add_smul_gram`,
  `Papers.arxiv_2307_04581.posDef_stepMatOne`, `Papers.arxiv_2307_04581.isUnit_stepMatOne`,
  `Papers.arxiv_2307_04581.posDef_stepMatTwo`, `Papers.arxiv_2307_04581.isUnit_stepMatTwo`,
  `Papers.arxiv_2307_04581.posDef_stepMatOne_of_gt`,
  `Papers.arxiv_2307_04581.posDef_stepMatTwo_of_gt`,
  `Papers.arxiv_2307_04581.posDef_stepMatOne_of_nonneg_pos`,
  `Papers.arxiv_2307_04581.posDef_stepMatTwo_of_nonneg_pos`,
  `Papers.arxiv_2307_04581.alphaStepMatOne`, `Papers.arxiv_2307_04581.alphaStepMatTwo`,
  `Papers.arxiv_2307_04581.alphaStepMatOne_one`, `Papers.arxiv_2307_04581.alphaStepMatTwo_one`,
  `Papers.arxiv_2307_04581.alphaStepMatOne_zero`,
  `Papers.arxiv_2307_04581.alphaStepMatTwo_zero`,
  `Papers.arxiv_2307_04581.posDef_alphaStepMatOne`,
  `Papers.arxiv_2307_04581.posDef_alphaStepMatTwo`.
- Coupled system: `Papers.arxiv_2307_04581.backwardDiffOne_iff`,
  `Papers.arxiv_2307_04581.backwardDiffTwo_iff`, `Papers.arxiv_2307_04581.IsBackwardDiffStep`,
  `Papers.arxiv_2307_04581.coupledStepMatrix`, `Papers.arxiv_2307_04581.coupledStepRHS`,
  `Papers.arxiv_2307_04581.isBackwardDiffStep_iff_block`.
- Energy & sharpness: `Papers.arxiv_2307_04581.backwardEuler_linear_energy_identity`,
  `Papers.arxiv_2307_04581.backwardEuler_linear_energy_identity_two`,
  `Papers.arxiv_2307_04581.backwardEuler_linear_energy_decay_one`,
  `Papers.arxiv_2307_04581.backwardEuler_linear_energy_decay_one_of_ne_zero`,
  `Papers.arxiv_2307_04581.backwardEuler_linear_energy_decay_two`,
  `Papers.arxiv_2307_04581.backwardEuler_linear_energy_decay_two_of_ne_zero`,
  `Papers.arxiv_2307_04581.not_isUnit_stepMatOne_unit_zero_neg_reaction`,
  `Papers.arxiv_2307_04581.stepMatOne_unit_zero_amplification_witness`.
- Picard & Gray-Scott: `Papers.arxiv_2307_04581.IsPicardBlockStep`,
  `Papers.arxiv_2307_04581.isPicardBlockStep_self_iff`, `Papers.arxiv_2307_04581.picardMap`,
  `Papers.arxiv_2307_04581.picardMap_fixedPoint_iff`,
  `Papers.arxiv_2307_04581.picardMap_fixedPoint_iff_of_posDef`,
  `Papers.arxiv_2307_04581.exists_pos_mul_sum_sq_le_massMatrix`,
  `Papers.arxiv_2307_04581.sum_sq_inv_stepMatOne_mulVec_le`,
  `Papers.arxiv_2307_04581.sum_sq_inv_stepMatTwo_mulVec_le`,
  `Papers.arxiv_2307_04581.picardForcing`, `Papers.arxiv_2307_04581.picardOp`,
  `Papers.arxiv_2307_04581.contractingWith_picardOp`,
  `Papers.arxiv_2307_04581.existsUnique_backwardDiffStep_of_coercive`,
  `Papers.arxiv_2307_04581.existsUnique_backwardDiffStep_and_tendsto_picard`,
  `Papers.arxiv_2307_04581.isBackwardDiffStep_grayScott_equilibrium`,
  `Papers.arxiv_2307_04581.picardMap_grayScott_equilibrium`.

## Source correspondence

From `main.tex`: `eq:31.10`, `eq:3.15` (lines 193-198, 234-238:
`stepMatOne`, `stepMatTwo`, `backwardDiffOne_iff`, `backwardDiffTwo_iff`), `eq:3.16` (lines
239-249: `IsBackwardDiffStep`, `coupledStepMatrix`, `coupledStepRHS`,
`isBackwardDiffStep_iff_block`), Test Problem 1 (line 307: `alphaStepMatOne`, `alphaStepMatTwo`,
`IsPicardBlockStep`, `picardMap`), Test Problem 2 & Conclusion (lines 521, 617-618:
`backwardEuler_linear_energy_identity`, `backwardEuler_linear_energy_decay_one`,
`backwardEuler_linear_energy_decay_two`, `not_isUnit_stepMatOne_unit_zero_neg_reaction`,
`stepMatOne_unit_zero_amplification_witness`, `contractingWith_picardOp`,
`existsUnique_backwardDiffStep_and_tendsto_picard`,
`isBackwardDiffStep_grayScott_equilibrium`, `picardMap_grayScott_equilibrium`).

## Formalization Notes

- Lines 195-245 (`eq:31.10`, `eq:3.15`, `eq:3.16`) reuse $j$ for the discrete time level
  $\{c_j\}, \{d_j\}$ after using $j$ for the basis index; one-step updates here use explicit
  `c_old`, `d_old`, `c_new`, `d_new`.
- Line 307 mentions the $\alpha$-family without displaying it; Section 2 gives $\alpha = 1$.
- Line 618 claims unconditional stability without sign hypotheses; when
  $\varepsilon_1, \varepsilon_2 > 0$ and $p, p + q \ge 0$, linear backward Euler is
  unconditionally $L^2$-dissipative, whereas negative reaction rates yield singularity
  (`not_isUnit_stepMatOne_unit_zero_neg_reaction`) or exponential growth
  (`stepMatOne_unit_zero_amplification_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2307_04581

open PaperLib.NumericalAnalysis
open scoped Matrix NNReal

section StepMatrices

/-- Backward-difference one-step matrix $\frac{1}{\Delta t} C_1 + K_1$. -/
noncomputable def stepMatOne (a b ε₁ p Δt : ℝ) (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  (1 / Δt) • massMatrix a b m + stiffnessOne a b ε₁ p m

/-- Definitional unfolding of `Papers.arxiv_2307_04581.stepMatOne`. -/
lemma stepMatOne_def (a b ε₁ p Δt : ℝ) (m : ℕ) :
    stepMatOne a b ε₁ p Δt m = (1 / Δt) • massMatrix a b m + stiffnessOne a b ε₁ p m := rfl

@[simp, grind =] theorem stepMatOne_apply (a b ε₁ p Δt : ℝ) (m : ℕ) (i j : Fin (m + 1)) :
    stepMatOne a b ε₁ p Δt m i j =
      (1 / Δt) * massMatrix a b m i j + stiffnessOne a b ε₁ p m i j := rfl

/-- Backward-difference one-step matrix $\frac{1}{\Delta t} C_2 + K_4$. -/
noncomputable def stepMatTwo (a b ε₂ p q Δt : ℝ) (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  (1 / Δt) • massMatrix a b m + stiffnessTwo a b ε₂ p q m

/-- Definitional unfolding of `Papers.arxiv_2307_04581.stepMatTwo`. -/
lemma stepMatTwo_def (a b ε₂ p q Δt : ℝ) (m : ℕ) :
    stepMatTwo a b ε₂ p q Δt m = (1 / Δt) • massMatrix a b m + stiffnessTwo a b ε₂ p q m := rfl

@[simp, grind =] theorem stepMatTwo_apply (a b ε₂ p q Δt : ℝ) (m : ℕ) (i j : Fin (m + 1)) :
    stepMatTwo a b ε₂ p q Δt m i j =
      (1 / Δt) * massMatrix a b m i j + stiffnessTwo a b ε₂ p q m i j := rfl

/-- Symmetry `(massMatrix a b m)ᵀ = massMatrix a b m`. -/
@[simp, grind =] theorem massMatrix_transpose (a b : ℝ) (m : ℕ) :
    (massMatrix a b m)ᵀ = massMatrix a b m := by
  rw [massMatrix_def, modifiedBernsteinGram_transpose]

/-- Basis expansion `stepMatOne a b ε₁ p Δt m = ε₁ • S + (1 / Δt + p) • C`. -/
theorem stepMatOne_eq_smul_stiffness_add_smul_gram (a b ε₁ p Δt : ℝ) (m : ℕ) :
    stepMatOne a b ε₁ p Δt m =
      ε₁ • modifiedBernsteinStiffness a b m + (1 / Δt + p) • modifiedBernsteinGram a b m := by
  rw [stepMatOne_def, massMatrix_def, stiffnessOne_def, add_smul]; abel

/-- Basis expansion `stepMatTwo a b ε₂ p q Δt m = ε₂ • S + (1 / Δt + (p + q)) • C`. -/
theorem stepMatTwo_eq_smul_stiffness_add_smul_gram (a b ε₂ p q Δt : ℝ) (m : ℕ) :
    stepMatTwo a b ε₂ p q Δt m =
      ε₂ • modifiedBernsteinStiffness a b m +
        (1 / Δt + (p + q)) • modifiedBernsteinGram a b m := by
  rw [stepMatTwo_def, massMatrix_def, stiffnessTwo_def]; simp only [add_smul]; abel

/-- Positivity of `stepMatOne` for $a < b$, $\Delta t > 0$, $\varepsilon_1 > 0$, $p \ge 0$. -/
theorem posDef_stepMatOne {a b ε₁ p Δt : ℝ} (hab : a < b) (m : ℕ) (hΔt : 0 < Δt)
    (hε : 0 < ε₁) (hp : 0 ≤ p) : (stepMatOne a b ε₁ p Δt m).PosDef := by
  rw [stepMatOne_eq_smul_stiffness_add_smul_gram]
  exact posDef_smul_stiffness_add_smul_gram hab m hε (by positivity)

/-- Invertibility of `stepMatOne` for $a < b$, $\Delta t > 0$, $\varepsilon_1 > 0$, $p \ge 0$. -/
theorem isUnit_stepMatOne {a b ε₁ p Δt : ℝ} (hab : a < b) (m : ℕ) (hΔt : 0 < Δt)
    (hε : 0 < ε₁) (hp : 0 ≤ p) : IsUnit (stepMatOne a b ε₁ p Δt m) :=
  (posDef_stepMatOne hab m hΔt hε hp).isUnit

/-- Positivity of `stepMatTwo` for $a < b$, $\Delta t > 0$, $\varepsilon_2 > 0$, $p + q \ge 0$. -/
theorem posDef_stepMatTwo {a b ε₂ p q Δt : ℝ} (hab : a < b) (m : ℕ) (hΔt : 0 < Δt)
    (hε : 0 < ε₂) (hpq : 0 ≤ p + q) : (stepMatTwo a b ε₂ p q Δt m).PosDef := by
  rw [stepMatTwo_eq_smul_stiffness_add_smul_gram]
  exact posDef_smul_stiffness_add_smul_gram hab m hε (by positivity)

/-- Invertibility of `stepMatTwo` for $a < b$, $\Delta t > 0$, $\varepsilon_2 > 0$, $p+q \ge 0$. -/
theorem isUnit_stepMatTwo {a b ε₂ p q Δt : ℝ} (hab : a < b) (m : ℕ) (hΔt : 0 < Δt)
    (hε : 0 < ε₂) (hpq : 0 ≤ p + q) : IsUnit (stepMatTwo a b ε₂ p q Δt m) :=
  (posDef_stepMatTwo hab m hΔt hε hpq).isUnit

/-- Sharp Poincaré positivity of `stepMatOne` for $1 / \Delta t + p > -4\varepsilon_1/(b-a)^2$. -/
theorem posDef_stepMatOne_of_gt {a b ε₁ p Δt : ℝ} (hab : a < b) (m : ℕ) (hε : 0 < ε₁)
    (h : -(4 * ε₁ / (b - a) ^ 2) < 1 / Δt + p) : (stepMatOne a b ε₁ p Δt m).PosDef := by
  rw [stepMatOne_eq_smul_stiffness_add_smul_gram]
  exact posDef_smul_stiffness_add_smul_gram_of_gt hab m hε h

/-- Sharp Poincaré positivity of `stepMatTwo` for
$1 / \Delta t + (p + q) > -4\varepsilon_2 / (b - a)^2$. -/
theorem posDef_stepMatTwo_of_gt {a b ε₂ p q Δt : ℝ} (hab : a < b) (m : ℕ) (hε : 0 < ε₂)
    (h : -(4 * ε₂ / (b - a) ^ 2) < 1 / Δt + (p + q)) : (stepMatTwo a b ε₂ p q Δt m).PosDef := by
  rw [stepMatTwo_eq_smul_stiffness_add_smul_gram]
  exact posDef_smul_stiffness_add_smul_gram_of_gt hab m hε h

/-- Positivity of `stepMatOne` for $a < b$, $\varepsilon_1 \ge 0$, $1 / \Delta t + p > 0$. -/
theorem posDef_stepMatOne_of_nonneg_pos {a b ε₁ p Δt : ℝ} (hab : a < b) (m : ℕ) (hε : 0 ≤ ε₁)
    (h : 0 < 1 / Δt + p) : (stepMatOne a b ε₁ p Δt m).PosDef := by
  rw [stepMatOne_eq_smul_stiffness_add_smul_gram]
  exact posDef_smul_stiffness_add_smul_gram_of_nonneg_pos hab m hε h

/-- Positivity of `stepMatTwo` for $a < b$, $\varepsilon_2 \ge 0$, $1 / \Delta t + (p + q) > 0$. -/
theorem posDef_stepMatTwo_of_nonneg_pos {a b ε₂ p q Δt : ℝ} (hab : a < b) (m : ℕ) (hε : 0 ≤ ε₂)
    (h : 0 < 1 / Δt + (p + q)) : (stepMatTwo a b ε₂ p q Δt m).PosDef := by
  rw [stepMatTwo_eq_smul_stiffness_add_smul_gram]
  exact posDef_smul_stiffness_add_smul_gram_of_nonneg_pos hab m hε h

/-- $\alpha$-family one-step matrix $\frac{1}{\Delta t} C_1 + \alpha K_1$. -/
noncomputable def alphaStepMatOne (a b ε₁ p Δt α : ℝ) (m : ℕ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  (1 / Δt) • massMatrix a b m + α • stiffnessOne a b ε₁ p m

/-- Definitional unfolding of `Papers.arxiv_2307_04581.alphaStepMatOne`. -/
lemma alphaStepMatOne_def (a b ε₁ p Δt α : ℝ) (m : ℕ) :
    alphaStepMatOne a b ε₁ p Δt α m =
      (1 / Δt) • massMatrix a b m + α • stiffnessOne a b ε₁ p m := rfl

@[simp, grind =] theorem alphaStepMatOne_apply (a b ε₁ p Δt α : ℝ) (m : ℕ) (i j : Fin (m + 1)) :
    alphaStepMatOne a b ε₁ p Δt α m i j =
      (1 / Δt) * massMatrix a b m i j + α * stiffnessOne a b ε₁ p m i j := rfl

/-- $\alpha$-family one-step matrix $\frac{1}{\Delta t} C_2 + \alpha K_4$. -/
noncomputable def alphaStepMatTwo (a b ε₂ p q Δt α : ℝ) (m : ℕ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  (1 / Δt) • massMatrix a b m + α • stiffnessTwo a b ε₂ p q m

/-- Definitional unfolding of `Papers.arxiv_2307_04581.alphaStepMatTwo`. -/
lemma alphaStepMatTwo_def (a b ε₂ p q Δt α : ℝ) (m : ℕ) :
    alphaStepMatTwo a b ε₂ p q Δt α m =
      (1 / Δt) • massMatrix a b m + α • stiffnessTwo a b ε₂ p q m := rfl

@[simp, grind =] theorem alphaStepMatTwo_apply (a b ε₂ p q Δt α : ℝ) (m : ℕ) (i j : Fin (m + 1)) :
    alphaStepMatTwo a b ε₂ p q Δt α m i j =
      (1 / Δt) * massMatrix a b m i j + α * stiffnessTwo a b ε₂ p q m i j := rfl

/-- At $\alpha = 1$, `alphaStepMatOne` reduces to `stepMatOne`. -/
theorem alphaStepMatOne_one (a b ε₁ p Δt : ℝ) (m : ℕ) :
    alphaStepMatOne a b ε₁ p Δt 1 m = stepMatOne a b ε₁ p Δt m := by
  rw [alphaStepMatOne_def, one_smul, stepMatOne_def]

/-- At $\alpha = 1$, `alphaStepMatTwo` reduces to `stepMatTwo`. -/
theorem alphaStepMatTwo_one (a b ε₂ p q Δt : ℝ) (m : ℕ) :
    alphaStepMatTwo a b ε₂ p q Δt 1 m = stepMatTwo a b ε₂ p q Δt m := by
  rw [alphaStepMatTwo_def, one_smul, stepMatTwo_def]

/-- At $\alpha = 0$, `alphaStepMatOne` reduces to `(1 / Δt) • massMatrix a b m`. -/
theorem alphaStepMatOne_zero (a b ε₁ p Δt : ℝ) (m : ℕ) :
    alphaStepMatOne a b ε₁ p Δt 0 m = (1 / Δt) • massMatrix a b m := by
  rw [alphaStepMatOne_def, zero_smul, add_zero]

/-- At $\alpha = 0$, `alphaStepMatTwo` reduces to `(1 / Δt) • massMatrix a b m`. -/
theorem alphaStepMatTwo_zero (a b ε₂ p q Δt : ℝ) (m : ℕ) :
    alphaStepMatTwo a b ε₂ p q Δt 0 m = (1 / Δt) • massMatrix a b m := by
  rw [alphaStepMatTwo_def, zero_smul, add_zero]

/-- Positivity of `alphaStepMatOne` when $a < b$, $\Delta t > 0$, $\alpha,\varepsilon_1,p \ge 0$. -/
theorem posDef_alphaStepMatOne {a b ε₁ p Δt α : ℝ} (hab : a < b) (m : ℕ) (hΔt : 0 < Δt)
    (hα : 0 ≤ α) (hε : 0 ≤ ε₁) (hp : 0 ≤ p) : (alphaStepMatOne a b ε₁ p Δt α m).PosDef := by
  have hdecomp : alphaStepMatOne a b ε₁ p Δt α m = (α * ε₁) • modifiedBernsteinStiffness a b m +
      (1 / Δt + α * p) • modifiedBernsteinGram a b m := by
    rw [alphaStepMatOne_def, massMatrix_def, stiffnessOne_def, smul_add, smul_smul, smul_smul,
      add_smul]; abel
  rw [hdecomp]
  exact posDef_smul_stiffness_add_smul_gram_of_nonneg_pos hab m (by positivity) (by positivity)

/-- Positivity of `alphaStepMatTwo` when $a < b$, $\Delta t > 0$, $\alpha,\varepsilon_2 \ge 0$,
$p + q \ge 0$. -/
theorem posDef_alphaStepMatTwo {a b ε₂ p q Δt α : ℝ} (hab : a < b) (m : ℕ) (hΔt : 0 < Δt)
    (hα : 0 ≤ α) (hε : 0 ≤ ε₂) (hpq : 0 ≤ p + q) :
    (alphaStepMatTwo a b ε₂ p q Δt α m).PosDef := by
  have hdecomp : alphaStepMatTwo a b ε₂ p q Δt α m = (α * ε₂) • modifiedBernsteinStiffness a b m +
      (1 / Δt + α * (p + q)) • modifiedBernsteinGram a b m := by
    rw [alphaStepMatTwo_def, massMatrix_def, stiffnessTwo_def, smul_add, smul_smul, smul_smul,
      add_smul]; abel
  rw [hdecomp]
  exact posDef_smul_stiffness_add_smul_gram_of_nonneg_pos hab m (by positivity) (by positivity)

end StepMatrices

section CoupledBackwardDiff

private lemma backwardDiff_rearrange_iff {n : Type*} [Fintype n] (C K : Matrix n n ℝ)
    {Δt : ℝ} (hΔt : Δt ≠ 0) (u_old u_new w rhs : n → ℝ) :
    C *ᵥ ((1 / Δt) • (u_new - u_old)) + K *ᵥ u_new + w = rhs ↔
      ((1 / Δt) • C + K) *ᵥ u_new + w = (1 / Δt) • (C *ᵥ u_old) + rhs := by
  have hsmul : ∀ a b : n → ℝ, a = b ↔ Δt • a = Δt • b := fun a b ↦
    ⟨congrArg (Δt • ·), fun h ↦ by
      have h' := congrArg ((1 / Δt) • ·) h
      rwa [smul_smul, smul_smul, one_div_mul_cancel hΔt, one_smul, one_smul] at h'⟩
  have hcancel : ∀ v : n → ℝ, Δt • ((1 / Δt) • v) = v := fun v ↦ by
    rw [smul_smul, mul_one_div_cancel hΔt, one_smul]
  rw [hsmul, hsmul (((1 / Δt) • C + K) *ᵥ u_new + w)]
  simp_rw [smul_add, Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.smul_mulVec, smul_add, hcancel,
    Matrix.mulVec_sub]
  have hlhs : C *ᵥ u_new - C *ᵥ u_old + Δt • (K *ᵥ u_new) + Δt • w =
      (C *ᵥ u_new + Δt • (K *ᵥ u_new) + Δt • w) - C *ᵥ u_old := by abel
  rw [hlhs, sub_eq_iff_eq_add']

/-- Exact algebraic equivalence between the backward-difference discretization of the first
semi-discrete ODE and the rearranged one-step equation with `stepMatOne`. -/
theorem backwardDiffOne_iff {a b θ₀ γ₀ ε₁ p Δt : ℝ} {Γ Ω : ℝ → ℝ → ℝ → ℝ → ℝ}
    {m : ℕ} {c_old c_new d_new : Fin (m + 1) → ℝ} (hΔt : Δt ≠ 0) :
    massMatrix a b m *ᵥ ((1 / Δt) • (c_new - c_old)) + stiffnessOne a b ε₁ p m *ᵥ c_new +
        nonlinearMatOne a b θ₀ γ₀ Ω m c_new d_new *ᵥ d_new =
      loadVecOne a b p θ₀ γ₀ Γ m c_new d_new ↔
    stepMatOne a b ε₁ p Δt m *ᵥ c_new +
        nonlinearMatOne a b θ₀ γ₀ Ω m c_new d_new *ᵥ d_new =
      (1 / Δt) • (massMatrix a b m *ᵥ c_old) + loadVecOne a b p θ₀ γ₀ Γ m c_new d_new := by
  rw [stepMatOne_def]; exact backwardDiff_rearrange_iff _ _ hΔt c_old c_new _ _

/-- Exact algebraic equivalence between the backward-difference discretization of the second
semi-discrete ODE and the rearranged one-step equation with `stepMatTwo`. -/
theorem backwardDiffTwo_iff {a b θ₀ γ₀ ε₂ p q Δt : ℝ} {«Π» : ℝ → ℝ → ℝ → ℝ}
    {Φ : ℝ → ℝ → ℝ} {m : ℕ} {d_old c_new d_new : Fin (m + 1) → ℝ} (hΔt : Δt ≠ 0) :
    massMatrix a b m *ᵥ ((1 / Δt) • (d_new - d_old)) +
        nonlinearMatTwo a b γ₀ Φ m d_new *ᵥ c_new + stiffnessTwo a b ε₂ p q m *ᵥ d_new =
      loadVecTwo a b p q θ₀ γ₀ «Π» m d_new ↔
    nonlinearMatTwo a b γ₀ Φ m d_new *ᵥ c_new + stepMatTwo a b ε₂ p q Δt m *ᵥ d_new =
      (1 / Δt) • (massMatrix a b m *ᵥ d_old) + loadVecTwo a b p q θ₀ γ₀ «Π» m d_new := by
  rw [stepMatTwo_def, add_assoc (massMatrix a b m *ᵥ _),
    add_comm (nonlinearMatTwo _ _ _ _ _ _ *ᵥ _), ← add_assoc,
    add_comm (nonlinearMatTwo _ _ _ _ _ _ *ᵥ _) ((((1 / Δt) • _) + _) *ᵥ _)]
  exact backwardDiff_rearrange_iff _ _ hΔt d_old d_new _ _

/-- Coupled backward-difference step predicate (`eq:3.16`). -/
def IsBackwardDiffStep (a b θ₀ γ₀ ε₁ ε₂ p q Δt : ℝ) (Γ Ω : ℝ → ℝ → ℝ → ℝ → ℝ)
    («Π» : ℝ → ℝ → ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (m : ℕ)
    (c_old d_old c_new d_new : Fin (m + 1) → ℝ) : Prop :=
  stepMatOne a b ε₁ p Δt m *ᵥ c_new + nonlinearMatOne a b θ₀ γ₀ Ω m c_new d_new *ᵥ d_new =
      (1 / Δt) • (massMatrix a b m *ᵥ c_old) + loadVecOne a b p θ₀ γ₀ Γ m c_new d_new ∧
    nonlinearMatTwo a b γ₀ Φ m d_new *ᵥ c_new + stepMatTwo a b ε₂ p q Δt m *ᵥ d_new =
      (1 / Δt) • (massMatrix a b m *ᵥ d_old) + loadVecTwo a b p q θ₀ γ₀ «Π» m d_new

/-- Definitional unfolding of `Papers.arxiv_2307_04581.IsBackwardDiffStep`. -/
lemma isBackwardDiffStep_def (a b θ₀ γ₀ ε₁ ε₂ p q Δt : ℝ) (Γ Ω : ℝ → ℝ → ℝ → ℝ → ℝ)
    («Π» : ℝ → ℝ → ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (m : ℕ)
    (c_old d_old c_new d_new : Fin (m + 1) → ℝ) :
    IsBackwardDiffStep a b θ₀ γ₀ ε₁ ε₂ p q Δt Γ Ω «Π» Φ m c_old d_old c_new d_new ↔
      stepMatOne a b ε₁ p Δt m *ᵥ c_new + nonlinearMatOne a b θ₀ γ₀ Ω m c_new d_new *ᵥ d_new =
          (1 / Δt) • (massMatrix a b m *ᵥ c_old) + loadVecOne a b p θ₀ γ₀ Γ m c_new d_new ∧
        nonlinearMatTwo a b γ₀ Φ m d_new *ᵥ c_new + stepMatTwo a b ε₂ p q Δt m *ᵥ d_new =
          (1 / Δt) • (massMatrix a b m *ᵥ d_old) + loadVecTwo a b p q θ₀ γ₀ «Π» m d_new := Iff.rfl

@[simp, grind =] theorem isBackwardDiffStep_iff (a b θ₀ γ₀ ε₁ ε₂ p q Δt : ℝ)
    (Γ Ω : ℝ → ℝ → ℝ → ℝ → ℝ) («Π» : ℝ → ℝ → ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (m : ℕ)
    (c_old d_old c_new d_new : Fin (m + 1) → ℝ) :
    IsBackwardDiffStep a b θ₀ γ₀ ε₁ ε₂ p q Δt Γ Ω «Π» Φ m c_old d_old c_new d_new ↔
      stepMatOne a b ε₁ p Δt m *ᵥ c_new + nonlinearMatOne a b θ₀ γ₀ Ω m c_new d_new *ᵥ d_new =
          (1 / Δt) • (massMatrix a b m *ᵥ c_old) + loadVecOne a b p θ₀ γ₀ Γ m c_new d_new ∧
        nonlinearMatTwo a b γ₀ Φ m d_new *ᵥ c_new + stepMatTwo a b ε₂ p q Δt m *ᵥ d_new =
          (1 / Δt) • (massMatrix a b m *ᵥ d_old) + loadVecTwo a b p q θ₀ γ₀ «Π» m d_new := Iff.rfl

/-- Equivalence between `IsBackwardDiffStep` and the backward-difference quotient equations
when $\Delta t \ne 0$. -/
theorem isBackwardDiffStep_iff_backwardDiff {a b θ₀ γ₀ ε₁ ε₂ p q Δt : ℝ}
    {Γ Ω : ℝ → ℝ → ℝ → ℝ → ℝ} {«Π» : ℝ → ℝ → ℝ → ℝ} {Φ : ℝ → ℝ → ℝ}
    {m : ℕ} {c_old d_old c_new d_new : Fin (m + 1) → ℝ} (hΔt : Δt ≠ 0) :
    IsBackwardDiffStep a b θ₀ γ₀ ε₁ ε₂ p q Δt Γ Ω «Π» Φ m c_old d_old c_new d_new ↔
      (massMatrix a b m *ᵥ ((1 / Δt) • (c_new - c_old)) + stiffnessOne a b ε₁ p m *ᵥ c_new +
          nonlinearMatOne a b θ₀ γ₀ Ω m c_new d_new *ᵥ d_new =
        loadVecOne a b p θ₀ γ₀ Γ m c_new d_new) ∧
      (massMatrix a b m *ᵥ ((1 / Δt) • (d_new - d_old)) +
          nonlinearMatTwo a b γ₀ Φ m d_new *ᵥ c_new + stiffnessTwo a b ε₂ p q m *ᵥ d_new =
        loadVecTwo a b p q θ₀ γ₀ «Π» m d_new) := by
  rw [isBackwardDiffStep_def, backwardDiffOne_iff hΔt, backwardDiffTwo_iff hΔt]

/-- Coupled $2 \times 2$ block matrix for `eq:3.16`, evaluated at `(c, d)`. -/
noncomputable def coupledStepMatrix (a b θ₀ γ₀ ε₁ ε₂ p q Δt : ℝ)
    (Ω : ℝ → ℝ → ℝ → ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (m : ℕ) (c d : Fin (m + 1) → ℝ) :
    Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) ℝ :=
  Matrix.fromBlocks (stepMatOne a b ε₁ p Δt m) (nonlinearMatOne a b θ₀ γ₀ Ω m c d)
    (nonlinearMatTwo a b γ₀ Φ m d) (stepMatTwo a b ε₂ p q Δt m)

/-- Definitional unfolding of `Papers.arxiv_2307_04581.coupledStepMatrix`. -/
lemma coupledStepMatrix_def (a b θ₀ γ₀ ε₁ ε₂ p q Δt : ℝ) (Ω : ℝ → ℝ → ℝ → ℝ → ℝ)
    (Φ : ℝ → ℝ → ℝ) (m : ℕ) (c d : Fin (m + 1) → ℝ) :
    coupledStepMatrix a b θ₀ γ₀ ε₁ ε₂ p q Δt Ω Φ m c d =
      Matrix.fromBlocks (stepMatOne a b ε₁ p Δt m) (nonlinearMatOne a b θ₀ γ₀ Ω m c d)
        (nonlinearMatTwo a b γ₀ Φ m d) (stepMatTwo a b ε₂ p q Δt m) := rfl

@[simp, grind =] theorem coupledStepMatrix_apply (a b θ₀ γ₀ ε₁ ε₂ p q Δt : ℝ)
    (Ω : ℝ → ℝ → ℝ → ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (m : ℕ) (c d : Fin (m + 1) → ℝ)
    (i j : Fin (m + 1) ⊕ Fin (m + 1)) :
    coupledStepMatrix a b θ₀ γ₀ ε₁ ε₂ p q Δt Ω Φ m c d i j =
      Matrix.fromBlocks (stepMatOne a b ε₁ p Δt m) (nonlinearMatOne a b θ₀ γ₀ Ω m c d)
        (nonlinearMatTwo a b γ₀ Φ m d) (stepMatTwo a b ε₂ p q Δt m) i j := rfl

/-- Coupled block right-hand side vector for `eq:3.16`. -/
noncomputable def coupledStepRHS (a b θ₀ γ₀ p q Δt : ℝ) (Γ : ℝ → ℝ → ℝ → ℝ → ℝ)
    («Π» : ℝ → ℝ → ℝ → ℝ) (m : ℕ) (c_old d_old c d : Fin (m + 1) → ℝ) :
    Fin (m + 1) ⊕ Fin (m + 1) → ℝ :=
  Sum.elim ((1 / Δt) • (massMatrix a b m *ᵥ c_old) + loadVecOne a b p θ₀ γ₀ Γ m c d)
    ((1 / Δt) • (massMatrix a b m *ᵥ d_old) + loadVecTwo a b p q θ₀ γ₀ «Π» m d)

/-- Definitional unfolding of `Papers.arxiv_2307_04581.coupledStepRHS`. -/
lemma coupledStepRHS_def (a b θ₀ γ₀ p q Δt : ℝ) (Γ : ℝ → ℝ → ℝ → ℝ → ℝ)
    («Π» : ℝ → ℝ → ℝ → ℝ) (m : ℕ) (c_old d_old c d : Fin (m + 1) → ℝ) :
    coupledStepRHS a b θ₀ γ₀ p q Δt Γ «Π» m c_old d_old c d =
      Sum.elim ((1 / Δt) • (massMatrix a b m *ᵥ c_old) + loadVecOne a b p θ₀ γ₀ Γ m c d)
        ((1 / Δt) • (massMatrix a b m *ᵥ d_old) + loadVecTwo a b p q θ₀ γ₀ «Π» m d) := rfl

@[simp, grind =] theorem coupledStepRHS_apply (a b θ₀ γ₀ p q Δt : ℝ) (Γ : ℝ → ℝ → ℝ → ℝ → ℝ)
    («Π» : ℝ → ℝ → ℝ → ℝ) (m : ℕ) (c_old d_old c d : Fin (m + 1) → ℝ)
    (i : Fin (m + 1) ⊕ Fin (m + 1)) :
    coupledStepRHS a b θ₀ γ₀ p q Δt Γ «Π» m c_old d_old c d i =
      Sum.elim ((1 / Δt) • (massMatrix a b m *ᵥ c_old) + loadVecOne a b p θ₀ γ₀ Γ m c d)
        ((1 / Δt) • (massMatrix a b m *ᵥ d_old) + loadVecTwo a b p q θ₀ γ₀ «Π» m d) i := rfl

/-- Equivalence between `IsBackwardDiffStep` and the $2 \times 2$ block matrix equation
`coupledStepMatrix ... *ᵥ Sum.elim c_new d_new = coupledStepRHS ...`. -/
theorem isBackwardDiffStep_iff_block (a b θ₀ γ₀ ε₁ ε₂ p q Δt : ℝ) (Γ Ω : ℝ → ℝ → ℝ → ℝ → ℝ)
    («Π» : ℝ → ℝ → ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (m : ℕ)
    (c_old d_old c_new d_new : Fin (m + 1) → ℝ) :
    IsBackwardDiffStep a b θ₀ γ₀ ε₁ ε₂ p q Δt Γ Ω «Π» Φ m c_old d_old c_new d_new ↔
      coupledStepMatrix a b θ₀ γ₀ ε₁ ε₂ p q Δt Ω Φ m c_new d_new *ᵥ Sum.elim c_new d_new =
        coupledStepRHS a b θ₀ γ₀ p q Δt Γ «Π» m c_old d_old c_new d_new := by
  rw [isBackwardDiffStep_def, coupledStepMatrix_def, coupledStepRHS_def, Matrix.fromBlocks_mulVec]
  simp [funext_iff]

end CoupledBackwardDiff

section EnergyStability

private lemma backwardEuler_symm_energy_identity {n : Type*} [Fintype n]
    {C K : Matrix n n ℝ} (hC : Cᵀ = C) {Δt : ℝ} (hΔt : Δt ≠ 0) {u₀ u : n → ℝ}
    (hstep : ((1 / Δt) • C + K) *ᵥ u = (1 / Δt) • (C *ᵥ u₀)) :
    dotProduct u (C *ᵥ u) + dotProduct (u - u₀) (C *ᵥ (u - u₀)) +
        2 * Δt * dotProduct u (K *ᵥ u) = dotProduct u₀ (C *ᵥ u₀) := by
  have hdot := congrArg (dotProduct u) hstep
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul] at hdot
  have hsym : dotProduct u₀ (C *ᵥ u) = dotProduct u (C *ᵥ u₀) := calc
    dotProduct u₀ (C *ᵥ u) = dotProduct (C *ᵥ u) u₀ := dotProduct_comm _ _
    _ = dotProduct (Cᵀ *ᵥ u) u₀ := by rw [hC]
    _ = dotProduct (u ᵥ* C) u₀ := by rw [Matrix.mulVec_transpose]
    _ = dotProduct u (C *ᵥ u₀) := (Matrix.dotProduct_mulVec u C u₀).symm
  have hmul : 2 * dotProduct u (C *ᵥ u) + 2 * Δt * dotProduct u (K *ᵥ u) =
      2 * dotProduct u (C *ᵥ u₀) := by
    have h2 : 2 * Δt * ((1 / Δt) * dotProduct u (C *ᵥ u) + dotProduct u (K *ᵥ u)) =
        2 * Δt * ((1 / Δt) * dotProduct u (C *ᵥ u₀)) := congrArg (fun r ↦ 2 * Δt * r) hdot
    field_simp [hΔt] at h2; linarith
  have hpol : dotProduct (u - u₀) (C *ᵥ (u - u₀)) =
      dotProduct u (C *ᵥ u) - 2 * dotProduct u (C *ᵥ u₀) + dotProduct u₀ (C *ᵥ u₀) := by
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hsym]; ring
  linarith

/-- Discrete $L^2$ energy identity for the first linear backward-Euler step ($\Delta t \ne 0$). -/
theorem backwardEuler_linear_energy_identity {a b ε₁ p Δt : ℝ} {m : ℕ}
    {u₀ u : Fin (m + 1) → ℝ} (hΔt : Δt ≠ 0)
    (hstep : stepMatOne a b ε₁ p Δt m *ᵥ u = (1 / Δt) • (massMatrix a b m *ᵥ u₀)) :
    dotProduct u (massMatrix a b m *ᵥ u) + dotProduct (u - u₀) (massMatrix a b m *ᵥ (u - u₀)) +
        2 * Δt * dotProduct u (stiffnessOne a b ε₁ p m *ᵥ u) =
      dotProduct u₀ (massMatrix a b m *ᵥ u₀) := by
  rw [stepMatOne_def] at hstep
  exact backwardEuler_symm_energy_identity (massMatrix_transpose a b m) hΔt hstep

/-- Discrete $L^2$ energy identity for the second linear backward-Euler step ($\Delta t \ne 0$). -/
theorem backwardEuler_linear_energy_identity_two {a b ε₂ p q Δt : ℝ} {m : ℕ}
    {u₀ u : Fin (m + 1) → ℝ} (hΔt : Δt ≠ 0)
    (hstep : stepMatTwo a b ε₂ p q Δt m *ᵥ u = (1 / Δt) • (massMatrix a b m *ᵥ u₀)) :
    dotProduct u (massMatrix a b m *ᵥ u) + dotProduct (u - u₀) (massMatrix a b m *ᵥ (u - u₀)) +
        2 * Δt * dotProduct u (stiffnessTwo a b ε₂ p q m *ᵥ u) =
      dotProduct u₀ (massMatrix a b m *ᵥ u₀) := by
  rw [stepMatTwo_def] at hstep
  exact backwardEuler_symm_energy_identity (massMatrix_transpose a b m) hΔt hstep

private lemma backwardEuler_energy_decay_of_posDef {a b Δt : ℝ} {m : ℕ}
    {K : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hab : a < b) (hΔt : 0 < Δt) (hK : K.PosDef)
    {u₀ u : Fin (m + 1) → ℝ}
    (hid : dotProduct u (massMatrix a b m *ᵥ u) +
        dotProduct (u - u₀) (massMatrix a b m *ᵥ (u - u₀)) +
        2 * Δt * dotProduct u (K *ᵥ u) = dotProduct u₀ (massMatrix a b m *ᵥ u₀)) :
    dotProduct u (massMatrix a b m *ᵥ u) ≤ dotProduct u₀ (massMatrix a b m *ᵥ u₀) ∧
      (u ≠ 0 → dotProduct u (massMatrix a b m *ᵥ u) < dotProduct u₀ (massMatrix a b m *ᵥ u₀)) := by
  have hC : 0 ≤ dotProduct (u - u₀) (massMatrix a b m *ᵥ (u - u₀)) := by
    rw [massMatrix_def]
    simpa [star_trivial] using
      (modifiedBernsteinGram_posSemidef hab.le m).dotProduct_mulVec_nonneg (u - u₀)
  have hKu_nn : 0 ≤ dotProduct u (K *ᵥ u) := by
    simpa [star_trivial] using hK.posSemidef.dotProduct_mulVec_nonneg u
  refine ⟨by nlinarith, fun hu ↦ ?_⟩
  have hKu_pos : 0 < dotProduct u (K *ᵥ u) := by
    simpa [star_trivial] using hK.dotProduct_mulVec_pos hu
  nlinarith

/-- Unconditional $L^2$ dissipation for the first linear backward-Euler step. -/
theorem backwardEuler_linear_energy_decay_one {a b ε₁ p Δt : ℝ} {m : ℕ}
    {u₀ u : Fin (m + 1) → ℝ} (hab : a < b) (hΔt : 0 < Δt) (hε : 0 < ε₁) (hp : 0 ≤ p)
    (hstep : stepMatOne a b ε₁ p Δt m *ᵥ u = (1 / Δt) • (massMatrix a b m *ᵥ u₀)) :
    dotProduct u (massMatrix a b m *ᵥ u) ≤ dotProduct u₀ (massMatrix a b m *ᵥ u₀) :=
  (backwardEuler_energy_decay_of_posDef hab hΔt (posDef_stiffnessOne hab m hε hp)
    (backwardEuler_linear_energy_identity hΔt.ne' hstep)).1

/-- Strict $L^2$ dissipation for nonzero states in the first linear backward-Euler step. -/
theorem backwardEuler_linear_energy_decay_one_of_ne_zero {a b ε₁ p Δt : ℝ} {m : ℕ}
    {u₀ u : Fin (m + 1) → ℝ} (hab : a < b) (hΔt : 0 < Δt) (hε : 0 < ε₁) (hp : 0 ≤ p)
    (hu : u ≠ 0)
    (hstep : stepMatOne a b ε₁ p Δt m *ᵥ u = (1 / Δt) • (massMatrix a b m *ᵥ u₀)) :
    dotProduct u (massMatrix a b m *ᵥ u) < dotProduct u₀ (massMatrix a b m *ᵥ u₀) :=
  (backwardEuler_energy_decay_of_posDef hab hΔt (posDef_stiffnessOne hab m hε hp)
    (backwardEuler_linear_energy_identity hΔt.ne' hstep)).2 hu

/-- Unconditional $L^2$ dissipation for the second linear backward-Euler step. -/
theorem backwardEuler_linear_energy_decay_two {a b ε₂ p q Δt : ℝ} {m : ℕ}
    {u₀ u : Fin (m + 1) → ℝ} (hab : a < b) (hΔt : 0 < Δt) (hε : 0 < ε₂) (hpq : 0 ≤ p + q)
    (hstep : stepMatTwo a b ε₂ p q Δt m *ᵥ u = (1 / Δt) • (massMatrix a b m *ᵥ u₀)) :
    dotProduct u (massMatrix a b m *ᵥ u) ≤ dotProduct u₀ (massMatrix a b m *ᵥ u₀) :=
  (backwardEuler_energy_decay_of_posDef hab hΔt (posDef_stiffnessTwo hab m hε hpq)
    (backwardEuler_linear_energy_identity_two hΔt.ne' hstep)).1

/-- Strict $L^2$ dissipation for nonzero states in the second linear backward-Euler step. -/
theorem backwardEuler_linear_energy_decay_two_of_ne_zero {a b ε₂ p q Δt : ℝ} {m : ℕ}
    {u₀ u : Fin (m + 1) → ℝ} (hab : a < b) (hΔt : 0 < Δt) (hε : 0 < ε₂) (hpq : 0 ≤ p + q)
    (hu : u ≠ 0)
    (hstep : stepMatTwo a b ε₂ p q Δt m *ᵥ u = (1 / Δt) • (massMatrix a b m *ᵥ u₀)) :
    dotProduct u (massMatrix a b m *ᵥ u) < dotProduct u₀ (massMatrix a b m *ᵥ u₀) :=
  (backwardEuler_energy_decay_of_posDef hab hΔt (posDef_stiffnessTwo hab m hε hpq)
    (backwardEuler_linear_energy_identity_two hΔt.ne' hstep)).2 hu

/-- Parameter-sign sharpness witness on $[0, 1]$ at $m = 0$: for $\varepsilon_1 = 1$,
$\Delta t = 1$, and $p = -11$, `stepMatOne 0 1 1 (-11) 1 0 = 0`, so the step matrix is singular. -/
theorem not_isUnit_stepMatOne_unit_zero_neg_reaction :
    stepMatOne 0 1 1 (-11) 1 0 = 0 ∧ ¬ IsUnit (stepMatOne 0 1 1 (-11) 1 0) := by
  have hzero : stepMatOne 0 1 1 (-11) 1 0 = 0 := by
    rw [stepMatOne_eq_smul_stiffness_add_smul_gram, show (1 / 1 + (-11) : ℝ) = -10 by norm_num]
    exact smul_stiffness_add_smul_gram_unit_zero_eq_zero
  exact ⟨hzero, by rw [hzero]; exact not_isUnit_zero⟩

/-- Instability sharpness witness on $[0, 1]$ at $m = 0$ for $p = -11$, $\varepsilon_1 = 1$,
$\Delta t = 1/2$: `stepMatOne` is invertible, yet $u_k = 2^k$ amplifies energy as $4^k / 30$. -/
theorem stepMatOne_unit_zero_amplification_witness :
    IsUnit (stepMatOne 0 1 1 (-11) (1 / 2) 0) ∧
      (∀ k : ℕ, stepMatOne 0 1 1 (-11) (1 / 2) 0 *ᵥ ![(2 : ℝ) ^ (k + 1)] =
        (1 / (1 / 2 : ℝ)) • (massMatrix 0 1 0 *ᵥ ![(2 : ℝ) ^ k])) ∧
      (∀ k : ℕ, dotProduct ![(2 : ℝ) ^ k] (massMatrix 0 1 0 *ᵥ ![(2 : ℝ) ^ k]) =
        (4 : ℝ) ^ k / 30) ∧
      dotProduct ![1] (massMatrix 0 1 0 *ᵥ ![1]) <
        dotProduct ![2] (massMatrix 0 1 0 *ᵥ ![2]) := by
  have hmass00 : massMatrix 0 1 0 0 0 = 1 / 30 := by
    rw [massMatrix_def, modifiedBernsteinGram_unit_zero_zero]
  have hstep00 : stepMatOne 0 1 1 (-11) (1 / 2) 0 0 0 = 1 / 30 := by
    rw [stepMatOne_eq_smul_stiffness_add_smul_gram]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      modifiedBernsteinStiffness_unit_zero_zero, modifiedBernsteinGram_unit_zero_zero]; norm_num
  have hunit : IsUnit (stepMatOne 0 1 1 (-11) (1 / 2) 0) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one, hstep00]; norm_num
  refine ⟨hunit, fun k ↦ ?_, fun k ↦ ?_, ?_⟩
  · ext i; obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero, Fin.isValue, Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul]
    change stepMatOne 0 1 1 (-11) (1 / 2) 0 0 0 * (2 : ℝ) ^ (k + 1) =
      1 / (1 / 2 : ℝ) * (massMatrix 0 1 0 0 0 * (2 : ℝ) ^ k)
    rw [hstep00, hmass00]; ring
  · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero, Fin.isValue, Matrix.cons_val_fin_one]
    change (2 : ℝ) ^ k * (massMatrix 0 1 0 0 0 * (2 : ℝ) ^ k) = (4 : ℝ) ^ k / 30
    rw [hmass00]; have h4 : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    linarith [h4]
  · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero, Fin.isValue, Matrix.cons_val_fin_one]
    change (1 : ℝ) * (massMatrix 0 1 0 0 0 * 1) < (2 : ℝ) * (massMatrix 0 1 0 0 0 * 2)
    rw [hmass00]; norm_num

end EnergyStability

section PicardIteration

/-- Block-coupled Picard step freezing nonlinear coefficients at `(c_k, d_k)`. -/
def IsPicardBlockStep (a b θ₀ γ₀ ε₁ ε₂ p q Δt : ℝ) (Γ Ω : ℝ → ℝ → ℝ → ℝ → ℝ)
    («Π» : ℝ → ℝ → ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (m : ℕ)
    (c_old d_old c_k d_k c_next d_next : Fin (m + 1) → ℝ) : Prop :=
  coupledStepMatrix a b θ₀ γ₀ ε₁ ε₂ p q Δt Ω Φ m c_k d_k *ᵥ Sum.elim c_next d_next =
    coupledStepRHS a b θ₀ γ₀ p q Δt Γ «Π» m c_old d_old c_k d_k

/-- Definitional unfolding of `Papers.arxiv_2307_04581.IsPicardBlockStep`. -/
lemma isPicardBlockStep_def (a b θ₀ γ₀ ε₁ ε₂ p q Δt : ℝ) (Γ Ω : ℝ → ℝ → ℝ → ℝ → ℝ)
    («Π» : ℝ → ℝ → ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (m : ℕ)
    (c_old d_old c_k d_k c_next d_next : Fin (m + 1) → ℝ) :
    IsPicardBlockStep a b θ₀ γ₀ ε₁ ε₂ p q Δt Γ Ω «Π» Φ m c_old d_old c_k d_k c_next d_next ↔
      coupledStepMatrix a b θ₀ γ₀ ε₁ ε₂ p q Δt Ω Φ m c_k d_k *ᵥ Sum.elim c_next d_next =
        coupledStepRHS a b θ₀ γ₀ p q Δt Γ «Π» m c_old d_old c_k d_k := Iff.rfl

@[simp, grind =] theorem isPicardBlockStep_iff (a b θ₀ γ₀ ε₁ ε₂ p q Δt : ℝ)
    (Γ Ω : ℝ → ℝ → ℝ → ℝ → ℝ) («Π» : ℝ → ℝ → ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (m : ℕ)
    (c_old d_old c_k d_k c_next d_next : Fin (m + 1) → ℝ) :
    IsPicardBlockStep a b θ₀ γ₀ ε₁ ε₂ p q Δt Γ Ω «Π» Φ m c_old d_old c_k d_k c_next d_next ↔
      coupledStepMatrix a b θ₀ γ₀ ε₁ ε₂ p q Δt Ω Φ m c_k d_k *ᵥ Sum.elim c_next d_next =
        coupledStepRHS a b θ₀ γ₀ p q Δt Γ «Π» m c_old d_old c_k d_k := Iff.rfl

/-- A fixed point `(c, d)` of `IsPicardBlockStep` is equivalent to `IsBackwardDiffStep`. -/
theorem isPicardBlockStep_self_iff (a b θ₀ γ₀ ε₁ ε₂ p q Δt : ℝ) (Γ Ω : ℝ → ℝ → ℝ → ℝ → ℝ)
    («Π» : ℝ → ℝ → ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (m : ℕ) (c_old d_old c d : Fin (m + 1) → ℝ) :
    IsPicardBlockStep a b θ₀ γ₀ ε₁ ε₂ p q Δt Γ Ω «Π» Φ m c_old d_old c d c d ↔
      IsBackwardDiffStep a b θ₀ γ₀ ε₁ ε₂ p q Δt Γ Ω «Π» Φ m c_old d_old c d := by
  rw [isPicardBlockStep_def, isBackwardDiffStep_iff_block]

/-- Decoupled SPD-preconditioned Picard iteration map on
`(Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)`. -/
noncomputable def picardMap (a b θ₀ γ₀ ε₁ ε₂ p q Δt : ℝ) (Γ Ω : ℝ → ℝ → ℝ → ℝ → ℝ)
    («Π» : ℝ → ℝ → ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (m : ℕ) (c_old d_old : Fin (m + 1) → ℝ)
    (z : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) :=
  ((stepMatOne a b ε₁ p Δt m)⁻¹ *ᵥ ((1 / Δt) • (massMatrix a b m *ᵥ c_old) +
      loadVecOne a b p θ₀ γ₀ Γ m z.1 z.2 - nonlinearMatOne a b θ₀ γ₀ Ω m z.1 z.2 *ᵥ z.2),
    (stepMatTwo a b ε₂ p q Δt m)⁻¹ *ᵥ ((1 / Δt) • (massMatrix a b m *ᵥ d_old) +
      loadVecTwo a b p q θ₀ γ₀ «Π» m z.2 - nonlinearMatTwo a b γ₀ Φ m z.2 *ᵥ z.1))

/-- Definitional unfolding of `Papers.arxiv_2307_04581.picardMap`. -/
lemma picardMap_def (a b θ₀ γ₀ ε₁ ε₂ p q Δt : ℝ) (Γ Ω : ℝ → ℝ → ℝ → ℝ → ℝ)
    («Π» : ℝ → ℝ → ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (m : ℕ) (c_old d_old : Fin (m + 1) → ℝ) :
    picardMap a b θ₀ γ₀ ε₁ ε₂ p q Δt Γ Ω «Π» Φ m c_old d_old = fun z ↦
      ((stepMatOne a b ε₁ p Δt m)⁻¹ *ᵥ ((1 / Δt) • (massMatrix a b m *ᵥ c_old) +
          loadVecOne a b p θ₀ γ₀ Γ m z.1 z.2 - nonlinearMatOne a b θ₀ γ₀ Ω m z.1 z.2 *ᵥ z.2),
        (stepMatTwo a b ε₂ p q Δt m)⁻¹ *ᵥ ((1 / Δt) • (massMatrix a b m *ᵥ d_old) +
          loadVecTwo a b p q θ₀ γ₀ «Π» m z.2 - nonlinearMatTwo a b γ₀ Φ m z.2 *ᵥ z.1)) := rfl

@[simp, grind =] theorem picardMap_apply (a b θ₀ γ₀ ε₁ ε₂ p q Δt : ℝ)
    (Γ Ω : ℝ → ℝ → ℝ → ℝ → ℝ) («Π» : ℝ → ℝ → ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (m : ℕ)
    (c_old d_old : Fin (m + 1) → ℝ) (z : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    picardMap a b θ₀ γ₀ ε₁ ε₂ p q Δt Γ Ω «Π» Φ m c_old d_old z =
      ((stepMatOne a b ε₁ p Δt m)⁻¹ *ᵥ ((1 / Δt) • (massMatrix a b m *ᵥ c_old) +
          loadVecOne a b p θ₀ γ₀ Γ m z.1 z.2 - nonlinearMatOne a b θ₀ γ₀ Ω m z.1 z.2 *ᵥ z.2),
        (stepMatTwo a b ε₂ p q Δt m)⁻¹ *ᵥ ((1 / Δt) • (massMatrix a b m *ᵥ d_old) +
          loadVecTwo a b p q θ₀ γ₀ «Π» m z.2 - nonlinearMatTwo a b γ₀ Φ m z.2 *ᵥ z.1)) := rfl

private lemma inv_mulVec_eq_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) {x y : n → ℝ} : A⁻¹ *ᵥ y = x ↔ A *ᵥ x = y := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  constructor <;> intro h
  · calc A *ᵥ x = A *ᵥ (A⁻¹ *ᵥ y) := by rw [h]
      _ = (A * A⁻¹) *ᵥ y := Matrix.mulVec_mulVec y A A⁻¹
      _ = y := by rw [Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  · calc A⁻¹ *ᵥ y = A⁻¹ *ᵥ (A *ᵥ x) := by rw [h]
      _ = (A⁻¹ * A) *ᵥ x := Matrix.mulVec_mulVec x A⁻¹ A
      _ = x := by rw [Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]

/-- Fixed points of `picardMap` coincide with solutions of `IsBackwardDiffStep` whenever both
diagonal step matrices are invertible. -/
theorem picardMap_fixedPoint_iff {a b θ₀ γ₀ ε₁ ε₂ p q Δt : ℝ}
    {Γ Ω : ℝ → ℝ → ℝ → ℝ → ℝ} {«Π» : ℝ → ℝ → ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} {m : ℕ}
    {c_old d_old : Fin (m + 1) → ℝ} {z : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)}
    (h₁ : IsUnit (stepMatOne a b ε₁ p Δt m)) (h₂ : IsUnit (stepMatTwo a b ε₂ p q Δt m)) :
    picardMap a b θ₀ γ₀ ε₁ ε₂ p q Δt Γ Ω «Π» Φ m c_old d_old z = z ↔
      IsBackwardDiffStep a b θ₀ γ₀ ε₁ ε₂ p q Δt Γ Ω «Π» Φ m c_old d_old z.1 z.2 := by
  rw [picardMap_apply, Prod.ext_iff, inv_mulVec_eq_iff h₁, inv_mulVec_eq_iff h₂,
    isBackwardDiffStep_def, eq_sub_iff_add_eq, eq_sub_iff_add_eq,
    add_comm (nonlinearMatTwo a b γ₀ Φ m z.2 *ᵥ z.1)]

/-- Fixed points of `picardMap` coincide with solutions of `IsBackwardDiffStep` for $a < b$,
$\Delta t > 0$, $\varepsilon_1, \varepsilon_2 > 0$, $p \ge 0$, $p + q \ge 0$. -/
theorem picardMap_fixedPoint_iff_of_posDef {a b θ₀ γ₀ ε₁ ε₂ p q Δt : ℝ}
    {Γ Ω : ℝ → ℝ → ℝ → ℝ → ℝ} {«Π» : ℝ → ℝ → ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} {m : ℕ}
    {c_old d_old : Fin (m + 1) → ℝ} {z : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)}
    (hab : a < b) (hΔt : 0 < Δt) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hp : 0 ≤ p)
    (hpq : 0 ≤ p + q) :
    picardMap a b θ₀ γ₀ ε₁ ε₂ p q Δt Γ Ω «Π» Φ m c_old d_old z = z ↔
      IsBackwardDiffStep a b θ₀ γ₀ ε₁ ε₂ p q Δt Γ Ω «Π» Φ m c_old d_old z.1 z.2 :=
  picardMap_fixedPoint_iff (isUnit_stepMatOne hab m hΔt hε₁ hp)
    (isUnit_stepMatTwo hab m hΔt hε₂ hpq)

/-- Uniform $L^2$ coercivity of `massMatrix a b m` when $a < b$. -/
theorem exists_pos_mul_sum_sq_le_massMatrix {a b : ℝ} (hab : a < b) (m : ℕ) :
    ∃ μ > 0, ∀ x : Fin (m + 1) → ℝ,
      μ * ∑ i : Fin (m + 1), x i ^ 2 ≤ dotProduct x (massMatrix a b m *ᵥ x) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let S : Set E := Metric.sphere (0 : E) 1
  let q : E → ℝ := fun u ↦ dotProduct (WithLp.ofLp u) (massMatrix a b m *ᵥ WithLp.ofLp u)
  let u₀ : E := WithLp.toLp 2 (Pi.single 0 (1 : ℝ))
  have hu₀_norm : ‖u₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [u₀, Pi.single_apply]
  have hq_cont : Continuous q := by
    have hcomp : ∀ i : Fin (m + 1), Continuous (fun u : E ↦ u i) :=
      fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) i
    simp only [q, dotProduct, Matrix.mulVec]
    exact continuous_finsetSum Finset.univ fun i _ ↦
      (hcomp i).mul (continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (hcomp j))
  obtain ⟨umin, humin_mem, humin_min⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
    ⟨u₀, by simp [hu₀_norm]⟩ hq_cont.continuousOn
  have humin_norm : ‖umin‖ = 1 := by simpa [S] using humin_mem
  have humin_ne : WithLp.ofLp umin ≠ 0 := fun hz ↦ by
    have heq : umin = 0 := (WithLp.equiv 2 (Fin (m + 1) → ℝ)).injective hz
    rw [heq, norm_zero] at humin_norm; norm_num at humin_norm
  have hmass_pos : (massMatrix a b m).PosDef := by
    rw [massMatrix_def]; exact posDef_modifiedBernsteinGram hab m
  refine ⟨q umin, by simpa [q, star_trivial] using hmass_pos.dotProduct_mulVec_pos humin_ne,
    fun x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx; simp
  · let u : E := WithLp.toLp 2 x
    have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr fun h ↦ hx (congrArg WithLp.ofLp h)
    have hle : q umin ≤ q (‖u‖⁻¹ • u) :=
      humin_min (by simp [norm_smul, inv_mul_cancel₀ hu_norm_pos.ne'])
    have hqv : q (‖u‖⁻¹ • u) = (‖u‖ ^ 2)⁻¹ * q u := by
      change (‖u‖⁻¹ • WithLp.ofLp u) ⬝ᵥ (massMatrix a b m *ᵥ (‖u‖⁻¹ • WithLp.ofLp u)) =
        (‖u‖ ^ 2)⁻¹ * (WithLp.ofLp u ⬝ᵥ (massMatrix a b m *ᵥ WithLp.ofLp u))
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
    have hnorm_sq : ‖u‖ ^ 2 = ∑ i : Fin (m + 1), x i ^ 2 := by
      simpa [u] using EuclideanSpace.real_norm_sq_eq u
    rw [hqv, hnorm_sq] at hle
    exact ((le_inv_mul_iff₀ (hnorm_sq ▸ sq_pos_of_pos hu_norm_pos)).mp hle).trans_eq'
      (mul_comm _ _)

private lemma sum_sq_inv_step_mulVec_le {a b Δt μ : ℝ} {m : ℕ}
    {K : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hΔt : 0 < Δt) (hμ : 0 < μ) (hK : K.PosDef)
    (hunit : IsUnit ((1 / Δt) • massMatrix a b m + K))
    (hcoerc : ∀ x : Fin (m + 1) → ℝ, μ * ∑ i, x i ^ 2 ≤ dotProduct x (massMatrix a b m *ᵥ x))
    (y : Fin (m + 1) → ℝ) :
    ∑ i, (((1 / Δt) • massMatrix a b m + K)⁻¹ *ᵥ y) i ^ 2 ≤ (Δt / μ) ^ 2 * ∑ i, y i ^ 2 := by
  let A := (1 / Δt) • massMatrix a b m + K
  let z : Fin (m + 1) → ℝ := A⁻¹ *ᵥ y
  have hAz : A *ᵥ z = y := (inv_mulVec_eq_iff hunit).mp rfl
  have hcoercA : (μ / Δt) * ∑ i, z i ^ 2 ≤ dotProduct z (A *ᵥ z) := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hS : 0 ≤ dotProduct z (K *ᵥ z) := by
      simpa [star_trivial] using hK.posSemidef.dotProduct_mulVec_nonneg z
    have hC := mul_le_mul_of_nonneg_left (hcoerc z) (one_div_nonneg.mpr hΔt.le)
    calc (μ / Δt) * ∑ i, z i ^ 2 = (1 / Δt) * (μ * ∑ i, z i ^ 2) := by ring
      _ ≤ (1 / Δt) * dotProduct z (massMatrix a b m *ᵥ z) := hC
      _ ≤ (1 / Δt) * dotProduct z (massMatrix a b m *ᵥ z) + dotProduct z (K *ᵥ z) :=
        le_add_of_nonneg_right hS
  have hlow : (μ / Δt) * ∑ i, z i ^ 2 ≤ dotProduct z y := hAz ▸ hcoercA
  have hsum_nn : 0 ≤ ∑ i, z i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hsum_nn with hzero | hpos
  · rw [← hzero]; exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · have hc : 0 < μ / Δt := div_pos hμ hΔt
    have hcs : (dotProduct z y) ^ 2 ≤ (∑ i, z i ^ 2) * ∑ i, y i ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z y
    have hsq := sq_le_sq' (by linarith [mul_nonneg hc.le hsum_nn]) hlow
    have hstep : (μ / Δt) ^ 2 * (∑ i, z i ^ 2) ^ 2 ≤ (∑ i, z i ^ 2) * ∑ i, y i ^ 2 := by
      linarith [hsq, hcs, show ((μ / Δt) * ∑ i, z i ^ 2) ^ 2 =
        (μ / Δt) ^ 2 * (∑ i, z i ^ 2) ^ 2 by ring]
    have hcancel : (μ / Δt) ^ 2 * ∑ i, z i ^ 2 ≤ ∑ i, y i ^ 2 := by nlinarith [hstep, hpos]
    calc ∑ i, z i ^ 2 = (Δt / μ) ^ 2 * ((μ / Δt) ^ 2 * ∑ i, z i ^ 2) := by
          field_simp [hc.ne', hΔt.ne', hμ.ne']
      _ ≤ (Δt / μ) ^ 2 * ∑ i, y i ^ 2 := mul_le_mul_of_nonneg_left hcancel (sq_nonneg _)

/-- $O(\Delta t)$ inverse operator bound for `stepMatOne`. -/
theorem sum_sq_inv_stepMatOne_mulVec_le {a b ε₁ p Δt μ : ℝ} {m : ℕ}
    (hab : a < b) (hΔt : 0 < Δt) (hε : 0 < ε₁) (hp : 0 ≤ p) (hμ : 0 < μ)
    (hcoerc : ∀ x : Fin (m + 1) → ℝ, μ * ∑ i, x i ^ 2 ≤ dotProduct x (massMatrix a b m *ᵥ x))
    (y : Fin (m + 1) → ℝ) :
    ∑ i, ((stepMatOne a b ε₁ p Δt m)⁻¹ *ᵥ y) i ^ 2 ≤ (Δt / μ) ^ 2 * ∑ i, y i ^ 2 := by
  rw [stepMatOne_def]
  exact sum_sq_inv_step_mulVec_le hΔt hμ (posDef_stiffnessOne hab m hε hp)
    (stepMatOne_def a b ε₁ p Δt m ▸ isUnit_stepMatOne hab m hΔt hε hp) hcoerc y

/-- $O(\Delta t)$ inverse operator bound for `stepMatTwo`. -/
theorem sum_sq_inv_stepMatTwo_mulVec_le {a b ε₂ p q Δt μ : ℝ} {m : ℕ}
    (hab : a < b) (hΔt : 0 < Δt) (hε : 0 < ε₂) (hpq : 0 ≤ p + q) (hμ : 0 < μ)
    (hcoerc : ∀ x : Fin (m + 1) → ℝ, μ * ∑ i, x i ^ 2 ≤ dotProduct x (massMatrix a b m *ᵥ x))
    (y : Fin (m + 1) → ℝ) :
    ∑ i, ((stepMatTwo a b ε₂ p q Δt m)⁻¹ *ᵥ y) i ^ 2 ≤ (Δt / μ) ^ 2 * ∑ i, y i ^ 2 := by
  rw [stepMatTwo_def]
  exact sum_sq_inv_step_mulVec_le hΔt hμ (posDef_stiffnessTwo hab m hε hpq)
    (stepMatTwo_def a b ε₂ p q Δt m ▸ isUnit_stepMatTwo hab m hΔt hε hpq) hcoerc y

/-- Nonlinear forcing pair `(F₁(c, d) - K₂(c, d) d, F₂(d) - K₃(d) c)` in product Euclidean space. -/
noncomputable def picardForcing (a b θ₀ γ₀ p q : ℝ) (Γ Ω : ℝ → ℝ → ℝ → ℝ → ℝ)
    («Π» : ℝ → ℝ → ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (m : ℕ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1)))) :
    WithLp 2 (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) :=
  let c := WithLp.equiv 2 (Fin (m + 1) → ℝ) z.fst
  let d := WithLp.equiv 2 (Fin (m + 1) → ℝ) z.snd
  WithLp.toLp 2 ((WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm
      (loadVecOne a b p θ₀ γ₀ Γ m c d - nonlinearMatOne a b θ₀ γ₀ Ω m c d *ᵥ d),
    (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm
      (loadVecTwo a b p q θ₀ γ₀ «Π» m d - nonlinearMatTwo a b γ₀ Φ m d *ᵥ c))

/-- Definitional unfolding of `Papers.arxiv_2307_04581.picardForcing`. -/
lemma picardForcing_def (a b θ₀ γ₀ p q : ℝ) (Γ Ω : ℝ → ℝ → ℝ → ℝ → ℝ)
    («Π» : ℝ → ℝ → ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (m : ℕ) :
    picardForcing a b θ₀ γ₀ p q Γ Ω «Π» Φ m = fun z ↦
      let c := WithLp.equiv 2 (Fin (m + 1) → ℝ) z.fst
      let d := WithLp.equiv 2 (Fin (m + 1) → ℝ) z.snd
      WithLp.toLp 2 ((WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm
          (loadVecOne a b p θ₀ γ₀ Γ m c d - nonlinearMatOne a b θ₀ γ₀ Ω m c d *ᵥ d),
        (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm
          (loadVecTwo a b p q θ₀ γ₀ «Π» m d - nonlinearMatTwo a b γ₀ Φ m d *ᵥ c)) := rfl

@[simp, grind =] theorem picardForcing_apply (a b θ₀ γ₀ p q : ℝ) (Γ Ω : ℝ → ℝ → ℝ → ℝ → ℝ)
    («Π» : ℝ → ℝ → ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (m : ℕ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1)))) :
    picardForcing a b θ₀ γ₀ p q Γ Ω «Π» Φ m z =
      let c := WithLp.equiv 2 (Fin (m + 1) → ℝ) z.fst
      let d := WithLp.equiv 2 (Fin (m + 1) → ℝ) z.snd
      WithLp.toLp 2 ((WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm
          (loadVecOne a b p θ₀ γ₀ Γ m c d - nonlinearMatOne a b θ₀ γ₀ Ω m c d *ᵥ d),
        (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm
          (loadVecTwo a b p q θ₀ γ₀ «Π» m d - nonlinearMatTwo a b γ₀ Φ m d *ᵥ c)) := rfl

/-- Euclidean-space Picard operator transporting `picardMap` via `WithLp.equiv 2`. -/
noncomputable def picardOp (a b θ₀ γ₀ ε₁ ε₂ p q Δt : ℝ) (Γ Ω : ℝ → ℝ → ℝ → ℝ → ℝ)
    («Π» : ℝ → ℝ → ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (m : ℕ) (c_old d_old : Fin (m + 1) → ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1)))) :
    WithLp 2 (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) :=
  let r := picardMap a b θ₀ γ₀ ε₁ ε₂ p q Δt Γ Ω «Π» Φ m c_old d_old
    (WithLp.equiv 2 (Fin (m + 1) → ℝ) z.fst, WithLp.equiv 2 (Fin (m + 1) → ℝ) z.snd)
  WithLp.toLp 2
    ((WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm r.1, (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm r.2)

/-- Definitional unfolding of `Papers.arxiv_2307_04581.picardOp`. -/
lemma picardOp_def (a b θ₀ γ₀ ε₁ ε₂ p q Δt : ℝ) (Γ Ω : ℝ → ℝ → ℝ → ℝ → ℝ)
    («Π» : ℝ → ℝ → ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (m : ℕ) (c_old d_old : Fin (m + 1) → ℝ) :
    picardOp a b θ₀ γ₀ ε₁ ε₂ p q Δt Γ Ω «Π» Φ m c_old d_old = fun z ↦
      let r := picardMap a b θ₀ γ₀ ε₁ ε₂ p q Δt Γ Ω «Π» Φ m c_old d_old
        (WithLp.equiv 2 (Fin (m + 1) → ℝ) z.fst, WithLp.equiv 2 (Fin (m + 1) → ℝ) z.snd)
      WithLp.toLp 2 ((WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm r.1,
        (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm r.2) := rfl

@[simp, grind =] theorem picardOp_apply (a b θ₀ γ₀ ε₁ ε₂ p q Δt : ℝ) (Γ Ω : ℝ → ℝ → ℝ → ℝ → ℝ)
    («Π» : ℝ → ℝ → ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (m : ℕ) (c_old d_old : Fin (m + 1) → ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1)))) :
    picardOp a b θ₀ γ₀ ε₁ ε₂ p q Δt Γ Ω «Π» Φ m c_old d_old z =
      let r := picardMap a b θ₀ γ₀ ε₁ ε₂ p q Δt Γ Ω «Π» Φ m c_old d_old
        (WithLp.equiv 2 (Fin (m + 1) → ℝ) z.fst, WithLp.equiv 2 (Fin (m + 1) → ℝ) z.snd)
      WithLp.toLp 2 ((WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm r.1,
        (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm r.2) := rfl

private lemma picardOp_iterate (a b θ₀ γ₀ ε₁ ε₂ p q Δt : ℝ) (Γ Ω : ℝ → ℝ → ℝ → ℝ → ℝ)
    («Π» : ℝ → ℝ → ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (m : ℕ) (c_old d_old : Fin (m + 1) → ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1)))) (k : ℕ) :
    (WithLp.equiv 2 (Fin (m + 1) → ℝ)
        (((picardOp a b θ₀ γ₀ ε₁ ε₂ p q Δt Γ Ω «Π» Φ m c_old d_old)^[k] z).fst),
      WithLp.equiv 2 (Fin (m + 1) → ℝ)
        (((picardOp a b θ₀ γ₀ ε₁ ε₂ p q Δt Γ Ω «Π» Φ m c_old d_old)^[k] z).snd)) =
      (picardMap a b θ₀ γ₀ ε₁ ε₂ p q Δt Γ Ω «Π» Φ m c_old d_old)^[k]
        (WithLp.equiv 2 (Fin (m + 1) → ℝ) z.fst,
          WithLp.equiv 2 (Fin (m + 1) → ℝ) z.snd) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]; simp

private lemma dist_sq_inv_step_le {m : ℕ} {Δt μ : ℝ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {u₁ u₂ v₁ v₂ : EuclideanSpace ℝ (Fin (m + 1))}
    (hvec : WithLp.ofLp u₁ - WithLp.ofLp u₂ = A⁻¹ *ᵥ (fun i ↦ v₁ i - v₂ i))
    (hbound : ∀ y : Fin (m + 1) → ℝ, ∑ i, (A⁻¹ *ᵥ y) i ^ 2 ≤ (Δt / μ) ^ 2 * ∑ i, y i ^ 2) :
    dist u₁ u₂ ^ 2 ≤ (Δt / μ) ^ 2 * dist v₁ v₂ ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]; simp only [Real.dist_eq, sq_abs]
  calc ∑ i, (u₁ i - u₂ i) ^ 2 = ∑ i, (A⁻¹ *ᵥ (fun j ↦ v₁ j - v₂ j)) i ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [← congrFun hvec i]; rfl
    _ ≤ (Δt / μ) ^ 2 * ∑ i, (v₁ i - v₂ i) ^ 2 := hbound _

/-- Contraction mapping property of `picardOp` in the product Euclidean norm whenever
`picardForcing` is `L`-Lipschitz and `Δt * L < μ`. -/
theorem contractingWith_picardOp {a b θ₀ γ₀ ε₁ ε₂ p q Δt μ L : ℝ}
    {Γ Ω : ℝ → ℝ → ℝ → ℝ → ℝ} {«Π» : ℝ → ℝ → ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} {m : ℕ}
    (c_old d_old : Fin (m + 1) → ℝ) (hab : a < b) (hΔt : 0 < Δt) (hε₁ : 0 < ε₁)
    (hε₂ : 0 < ε₂) (hp : 0 ≤ p) (hpq : 0 ≤ p + q) (hμ : 0 < μ)
    (hcoerc : ∀ x : Fin (m + 1) → ℝ, μ * ∑ i, x i ^ 2 ≤ dotProduct x (massMatrix a b m *ᵥ x))
    (hL : 0 ≤ L) (hcontr : Δt * L < μ)
    (hLip : ∀ z₁ z₂,
      dist (picardForcing a b θ₀ γ₀ p q Γ Ω «Π» Φ m z₁)
        (picardForcing a b θ₀ γ₀ p q Γ Ω «Π» Φ m z₂) ≤ L * dist z₁ z₂) :
    ContractingWith ⟨Δt * L / μ, div_nonneg (mul_nonneg hΔt.le hL) hμ.le⟩
      (picardOp a b θ₀ γ₀ ε₁ ε₂ p q Δt Γ Ω «Π» Φ m c_old d_old) := by
  refine ⟨NNReal.coe_lt_coe.mp ((div_lt_one hμ).mpr hcontr),
    LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
  let f₁ := picardForcing a b θ₀ γ₀ p q Γ Ω «Π» Φ m z₁
  let f₂ := picardForcing a b θ₀ γ₀ p q Γ Ω «Π» Φ m z₂
  let p₁ := picardOp a b θ₀ γ₀ ε₁ ε₂ p q Δt Γ Ω «Π» Φ m c_old d_old z₁
  let p₂ := picardOp a b θ₀ γ₀ ε₁ ε₂ p q Δt Γ Ω «Π» Φ m c_old d_old z₂
  have hp1_vec : WithLp.ofLp p₁.fst - WithLp.ofLp p₂.fst =
      (stepMatOne a b ε₁ p Δt m)⁻¹ *ᵥ (fun i ↦ f₁.fst i - f₂.fst i) := by
    simp only [p₁, p₂, picardOp_apply, picardMap_apply, WithLp.toLp_fst, WithLp.equiv_symm_apply]
    rw [← Matrix.mulVec_sub]; congr 1; ext j
    simp only [Pi.sub_apply, Pi.add_apply, f₁, f₂, picardForcing_apply, WithLp.toLp_fst,
      WithLp.equiv_symm_apply, PiLp.toLp_apply]; ring
  have hp2_vec : WithLp.ofLp p₁.snd - WithLp.ofLp p₂.snd =
      (stepMatTwo a b ε₂ p q Δt m)⁻¹ *ᵥ (fun i ↦ f₁.snd i - f₂.snd i) := by
    simp only [p₁, p₂, picardOp_apply, picardMap_apply, WithLp.toLp_snd, WithLp.equiv_symm_apply]
    rw [← Matrix.mulVec_sub]; congr 1; ext j
    simp only [Pi.sub_apply, Pi.add_apply, f₁, f₂, picardForcing_apply, WithLp.toLp_snd,
      WithLp.equiv_symm_apply, PiLp.toLp_apply]; ring
  have hsq₁ := dist_sq_inv_step_le hp1_vec
    (sum_sq_inv_stepMatOne_mulVec_le hab hΔt hε₁ hp hμ hcoerc)
  have hsq₂ := dist_sq_inv_step_le hp2_vec
    (sum_sq_inv_stepMatTwo_mulVec_le hab hΔt hε₂ hpq hμ hcoerc)
  have hL2 : ∀ u v : WithLp 2 (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))),
      dist u v ^ 2 = dist u.fst v.fst ^ 2 + dist u.snd v.snd ^ 2 := fun u v ↦ by
    simp only [dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd]
  have hdist_sq : dist p₁ p₂ ^ 2 ≤ ((Δt * L / μ) * dist z₁ z₂) ^ 2 := calc
    dist p₁ p₂ ^ 2 = dist p₁.fst p₂.fst ^ 2 + dist p₁.snd p₂.snd ^ 2 := hL2 p₁ p₂
    _ ≤ (Δt / μ) ^ 2 * dist f₁.fst f₂.fst ^ 2 + (Δt / μ) ^ 2 * dist f₁.snd f₂.snd ^ 2 :=
      add_le_add hsq₁ hsq₂
    _ = (Δt / μ) ^ 2 * dist f₁ f₂ ^ 2 := by rw [hL2 f₁ f₂]; ring
    _ ≤ (Δt / μ) ^ 2 * (L * dist z₁ z₂) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (hLip z₁ z₂) 2) (sq_nonneg _)
    _ = ((Δt * L / μ) * dist z₁ z₂) ^ 2 := by ring
  exact le_of_sq_le_sq hdist_sq
    (mul_nonneg (div_nonneg (mul_nonneg hΔt.le hL) hμ.le) dist_nonneg)

/-- Picard contraction convergence under explicit mass-matrix coercivity constant $\mu > 0$:
when `picardForcing` is `L`-Lipschitz and `Δt * L < μ`, there exists a unique solution `sol` of
`IsBackwardDiffStep`, and `picardMap^[k] z₀` converges to `sol` from every initial guess `z₀`. -/
theorem existsUnique_backwardDiffStep_of_coercive {a b θ₀ γ₀ ε₁ ε₂ p q Δt μ L : ℝ}
    {Γ Ω : ℝ → ℝ → ℝ → ℝ → ℝ} {«Π» : ℝ → ℝ → ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} {m : ℕ}
    (c_old d_old : Fin (m + 1) → ℝ) (hab : a < b) (hΔt : 0 < Δt) (hε₁ : 0 < ε₁)
    (hε₂ : 0 < ε₂) (hp : 0 ≤ p) (hpq : 0 ≤ p + q) (hμ : 0 < μ)
    (hcoerc : ∀ x : Fin (m + 1) → ℝ, μ * ∑ i, x i ^ 2 ≤ dotProduct x (massMatrix a b m *ᵥ x))
    (hL : 0 ≤ L) (hcontr : Δt * L < μ)
    (hLip : ∀ z₁ z₂, dist (picardForcing a b θ₀ γ₀ p q Γ Ω «Π» Φ m z₁)
      (picardForcing a b θ₀ γ₀ p q Γ Ω «Π» Φ m z₂) ≤ L * dist z₁ z₂) :
    ∃ sol : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ),
      IsBackwardDiffStep a b θ₀ γ₀ ε₁ ε₂ p q Δt Γ Ω «Π» Φ m c_old d_old sol.1 sol.2 ∧
        (∀ c' d', IsBackwardDiffStep a b θ₀ γ₀ ε₁ ε₂ p q Δt Γ Ω «Π» Φ m c_old d_old c' d' →
          (c', d') = sol) ∧
        ∀ z₀ : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ), Filter.Tendsto
          (fun k ↦ (picardMap a b θ₀ γ₀ ε₁ ε₂ p q Δt Γ Ω «Π» Φ m c_old d_old)^[k] z₀)
          Filter.atTop (nhds sol) := by
  have hcw := contractingWith_picardOp c_old d_old hab hΔt hε₁ hε₂ hp hpq hμ hcoerc hL hcontr hLip
  let op := picardOp a b θ₀ γ₀ ε₁ ε₂ p q Δt Γ Ω «Π» Φ m c_old d_old
  let toProd : WithLp 2 (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) →
      (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) :=
    fun u ↦ (WithLp.equiv 2 (Fin (m + 1) → ℝ) u.fst, WithLp.equiv 2 (Fin (m + 1) → ℝ) u.snd)
  let xstar := hcw.fixedPoint op
  let sol := toProd xstar
  have hmap_fix : picardMap a b θ₀ γ₀ ε₁ ε₂ p q Δt Γ Ω «Π» Φ m c_old d_old sol = sol := by
    simpa [op, sol, toProd, picardOp_apply] using congrArg toProd hcw.fixedPoint_isFixedPt
  have hsol_step := (picardMap_fixedPoint_iff_of_posDef hab hΔt hε₁ hε₂ hp hpq).mp hmap_fix
  have huniq : ∀ c' d', IsBackwardDiffStep a b θ₀ γ₀ ε₁ ε₂ p q Δt Γ Ω «Π» Φ m c_old d_old c' d' →
      (c', d') = sol := fun c' d' hc'd' ↦ by
    let x' := WithLp.toLp 2 ((WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm c',
      (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm d')
    have hx'fix : op x' = x' := by
      simp only [op, picardOp_apply, x', WithLp.toLp_fst, WithLp.toLp_snd, Equiv.apply_symm_apply]
      rw [(picardMap_fixedPoint_iff_of_posDef (z := (c', d')) hab hΔt hε₁ hε₂ hp hpq).mpr hc'd']
    simpa [x', sol, toProd] using congrArg toProd (hcw.fixedPoint_unique hx'fix)
  have hcont_toProd : Continuous toProd :=
    ((PiLp.continuous_ofLp 2 (fun _ : Fin (m + 1) ↦ ℝ)).comp (WithLp.continuous_fst 2 _ _)).prodMk
      ((PiLp.continuous_ofLp 2 (fun _ : Fin (m + 1) ↦ ℝ)).comp (WithLp.continuous_snd 2 _ _))
  refine ⟨sol, hsol_step, huniq, fun z₀ ↦ ?_⟩
  let x₀ := WithLp.toLp 2 ((WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm z₀.1,
    (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm z₀.2)
  refine ((hcont_toProd.tendsto xstar).comp (hcw.tendsto_iterate_fixedPoint x₀)).congr fun k ↦ ?_
  dsimp [toProd]; rw [picardOp_iterate]; simp [x₀]

/-- Picard contraction convergence theorem (`eq:3.16`): for $a < b$ and $L$-Lipschitz
`picardForcing`, there exists $\mu > 0$ such that whenever $0 < \Delta t$ and $\Delta t L < \mu$,
`IsBackwardDiffStep` has a unique solution `sol` and `picardMap^[k] z₀` converges to `sol`. -/
theorem existsUnique_backwardDiffStep_and_tendsto_picard {a b θ₀ γ₀ ε₁ ε₂ p q L : ℝ}
    {Γ Ω : ℝ → ℝ → ℝ → ℝ → ℝ} {«Π» : ℝ → ℝ → ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} {m : ℕ}
    (hab : a < b) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hp : 0 ≤ p) (hpq : 0 ≤ p + q) (hL : 0 ≤ L)
    (hLip : ∀ z₁ z₂, dist (picardForcing a b θ₀ γ₀ p q Γ Ω «Π» Φ m z₁)
      (picardForcing a b θ₀ γ₀ p q Γ Ω «Π» Φ m z₂) ≤ L * dist z₁ z₂) :
    ∃ μ > 0, ∀ (Δt : ℝ) (c_old d_old : Fin (m + 1) → ℝ), 0 < Δt → Δt * L < μ →
      ∃ sol : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ),
        IsBackwardDiffStep a b θ₀ γ₀ ε₁ ε₂ p q Δt Γ Ω «Π» Φ m c_old d_old sol.1 sol.2 ∧
          (∀ c' d', IsBackwardDiffStep a b θ₀ γ₀ ε₁ ε₂ p q Δt Γ Ω «Π» Φ m c_old d_old c' d' →
            (c', d') = sol) ∧
          ∀ z₀ : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ), Filter.Tendsto
            (fun k ↦ (picardMap a b θ₀ γ₀ ε₁ ε₂ p q Δt Γ Ω «Π» Φ m c_old d_old)^[k] z₀)
            Filter.atTop (nhds sol) := by
  obtain ⟨μ, hμ, hcoerc⟩ := exists_pos_mul_sum_sq_le_massMatrix hab m
  exact ⟨μ, hμ, fun Δt c_old d_old hΔt hcontr ↦
    existsUnique_backwardDiffStep_of_coercive c_old d_old hab hΔt hε₁ hε₂ hp hpq hμ hcoerc hL
      hcontr hLip⟩

end PicardIteration

section GrayScottWitness

/-- Exact homogeneous equilibrium witness for the Gray-Scott backward-difference system (`eq:4.5`,
`eq:4.6`): at $\theta_0 = 1$, $\gamma_0 = 0$, `c_old = 0`, `d_old = 0`, `(0, 0)` solves
`IsBackwardDiffStep`. -/
theorem isBackwardDiffStep_grayScott_equilibrium (a b ε₁ ε₂ p q Δt : ℝ) (m : ℕ) :
    IsBackwardDiffStep a b 1 0 ε₁ ε₂ p q Δt
      grayScottGamma grayScottOmega grayScottPi grayScottPhi m 0 0 0 0 := by
  rw [isBackwardDiffStep_def]; constructor <;> ext i <;>
    simp [loadVecOne_apply, grayScottGamma_apply, loadVecTwo_apply, grayScottPi_apply]

/-- Exact fixed-point witness for the Gray-Scott Picard map at $\theta_0 = 1$, $\gamma_0 = 0$. -/
theorem picardMap_grayScott_equilibrium (a b ε₁ ε₂ p q Δt : ℝ) (m : ℕ) :
    picardMap a b 1 0 ε₁ ε₂ p q Δt
      grayScottGamma grayScottOmega grayScottPi grayScottPhi m 0 0 (0, 0) = (0, 0) := by
  have h1 : loadVecOne a b p 1 0 grayScottGamma m 0 0 = 0 := by
    ext j; simp [loadVecOne_apply, grayScottGamma_apply]
  have h2 : loadVecTwo a b p q 1 0 grayScottPi m 0 = 0 := by
    ext j; simp [loadVecTwo_apply, grayScottPi_apply]
  rw [picardMap_apply]; simp [h1, h2]

end GrayScottWitness

end Papers.arxiv_2307_04581
