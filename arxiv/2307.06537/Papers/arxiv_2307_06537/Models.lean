module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mickaël D. Chekroun, Honghu Liu, James C.
   McWilliams, "Optimal Parameterizing Manifolds for Anticipating Tipping Points and
   Higher-order Critical Transitions", arXiv:2307.06537v2, https://arxiv.org/abs/2307.06537v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06537.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

/-!
# Dynamical Models: Stommel–Cessi Circulation and 9D Rayleigh–Bénard Convection

This module formalizes the two physical application models studied in `arXiv:2307.06537v2`
(`OPM_transitions_arXiv_v2.tex`, Sections 4–5 and Appendix D) under standard Lean axioms:

1. **Stommel–Cessi thermohaline circulation model** (Eqs. `Cessi_model`, `Cessi_model_fluc`,
   `Eq_A`, `Eq_yapp`, `Eq_X_using_y_app`, `Eq_z_param`, `Eq_param_z`, `Eq_differential_relation`,
   `Eq_Cessi_reduced_v2`, `Eq_Cessi_reduced3`, and `Table_param_values`):
   - Exact Taylor decomposition `cessiRHS_taylor_expansion` around any steady state `(yb, zb)` into
     the Jacobian `cessiLinearMat`, homogeneous quadratic map `cessiG2`, and homogeneous cubic map
     `cessiG3`.
   - Reduction of equilibria to the scalar exchange-rate equation `cessiEquilPoly` and a rigorous
     proof `cessi_exists_three_steady_states` of bistability (three distinct ordered steady states)
     at the benchmark parameters `F = 171 / 200`, `μ = 31 / 5`, `ε = 1 / 10`.
   - Invertibility (`cessiAlpha_eq_of_yapp`, `cessiPhiInv_left_inv`, `cessiPhiInv_right_inv`,
     `cessiPsiParam_eq_of_yapp`), time differentiation (`hasDerivAt_cessiPhiInv`), and equivalence
     between the eigenmode and original-coordinate OPM reduced ODEs (`cessi_reduced_coord_equiv`).
2. **9D Rayleigh–Bénard convection system** (Eqs. `Eq_9DRBC`, `B_term_RBC`, `Eq_RBC_fluct`,
   `RB_Linear_part_perturbed`, `Eq_RBC_eigenbasis`, `Eq_forcing`, `Eq_RBC_reduced`, `Eq_C_approx`,
   `Eq_A_forFMT`, `Eq_RBC_eigenbasis2`, `Eq_CIM`):
   - Geometric coefficients `rbB1`–`rbB6` and their exact values at `a = 1 / 2`
     (`rbCoeffs_at_half`).
   - Exact equivalence `rbFullRHS_eq_linear_add_bilinear` between the 9 scalar ODEs `rbFullRHS` and
     the quadratic operator form `L C + B(C, C)`, together with bilinearity of `rbBilinear` and
     fluctuation reformulations around an arbitrary mean state (`rb_fluctuation_identity`) and a
     steady state (`rb_steady_state_fluctuation_identity`).
   - Continuous linear/bilinear packaging on `EuclideanSpace ℂ (Fin 9)` (`rbPerturbedLinearCLM`,
     `rbBilinearCLM`) and the general biorthogonal eigenbasis projection
     (`eigenbasis_quad_system_coord`) and five-term OPM reduced expansion
     (`opm_reduced_quad_expansion`).
-/

public section

open scoped InnerProductSpace
open Set

noncomputable section

namespace Papers.arxiv_2307_06537

/-! ### Part 1: Stommel–Cessi Thermohaline Circulation Model -/

section StommelCessi

/-- The right-hand side of the dimensionless two-box Stommel–Cessi thermohaline circulation ODE
system for salinity difference `y` and temperature difference `z`. -/
def cessiRHS (F μ ε : ℝ) (y z : ℝ) : ℝ × ℝ :=
  (F - y * (1 + μ * (z - y) ^ 2), -(1 / ε) * (z - 1) - z * (1 + μ * (z - y) ^ 2))

lemma cessiRHS_def (F μ ε : ℝ) :
    cessiRHS F μ ε = fun y z ↦
      (F - y * (1 + μ * (z - y) ^ 2), -(1 / ε) * (z - 1) - z * (1 + μ * (z - y) ^ 2)) := by
  rfl

@[simp]
lemma cessiRHS_apply (F μ ε y z : ℝ) :
    cessiRHS F μ ε y z =
      (F - y * (1 + μ * (z - y) ^ 2), -(1 / ε) * (z - 1) - z * (1 + μ * (z - y) ^ 2)) := by
  rfl

/-- The Jacobian matrix `A` of the Stommel–Cessi model linearized around a reference state
`(yb, zb)`. -/
def cessiLinearMat (μ ε yb zb : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
  | 0, 0 => -1 - μ * (zb - yb) ^ 2 + 2 * μ * yb * (zb - yb)
  | 0, 1 => -2 * μ * yb * (zb - yb)
  | 1, 0 => 2 * μ * zb * (zb - yb)
  | 1, 1 => -(1 / ε) - 1 - μ * (zb - yb) ^ 2 - 2 * μ * zb * (zb - yb)

@[simp]
lemma cessiLinearMat_apply (μ ε yb zb : ℝ) (i j : Fin 2) :
    cessiLinearMat μ ε yb zb i j = match i, j with
      | 0, 0 => -1 - μ * (zb - yb) ^ 2 + 2 * μ * yb * (zb - yb)
      | 0, 1 => -2 * μ * yb * (zb - yb)
      | 1, 0 => 2 * μ * zb * (zb - yb)
      | 1, 1 => -(1 / ε) - 1 - μ * (zb - yb) ^ 2 - 2 * μ * zb * (zb - yb) := by
  rfl

/-- The homogeneous quadratic nonlinearity `G₂(y', z')` in the Stommel–Cessi fluctuation system
around `(yb, zb)`. -/
def cessiG2 (μ yb zb : ℝ) (y' z' : ℝ) : ℝ × ℝ :=
  (-μ * yb * (z' - y') ^ 2 - 2 * μ * (zb - yb) * y' * (z' - y'),
   -μ * zb * (z' - y') ^ 2 - 2 * μ * (zb - yb) * z' * (z' - y'))

lemma cessiG2_def (μ yb zb : ℝ) :
    cessiG2 μ yb zb = fun y' z' ↦
      (-μ * yb * (z' - y') ^ 2 - 2 * μ * (zb - yb) * y' * (z' - y'),
       -μ * zb * (z' - y') ^ 2 - 2 * μ * (zb - yb) * z' * (z' - y')) := by
  rfl

@[simp]
lemma cessiG2_apply (μ yb zb y' z' : ℝ) :
    cessiG2 μ yb zb y' z' =
      (-μ * yb * (z' - y') ^ 2 - 2 * μ * (zb - yb) * y' * (z' - y'),
       -μ * zb * (z' - y') ^ 2 - 2 * μ * (zb - yb) * z' * (z' - y')) := by
  rfl

/-- The homogeneous cubic nonlinearity `G₃(y', z')` in the Stommel–Cessi fluctuation system. -/
def cessiG3 (μ : ℝ) (y' z' : ℝ) : ℝ × ℝ :=
  (-μ * y' * (z' - y') ^ 2, -μ * z' * (z' - y') ^ 2)

lemma cessiG3_def (μ : ℝ) :
    cessiG3 μ = fun y' z' ↦ (-μ * y' * (z' - y') ^ 2, -μ * z' * (z' - y') ^ 2) := by
  rfl

@[simp]
lemma cessiG3_apply (μ y' z' : ℝ) :
    cessiG3 μ y' z' = (-μ * y' * (z' - y') ^ 2, -μ * z' * (z' - y') ^ 2) := by
  rfl

/-- Exact Taylor expansion of the Stommel–Cessi vector field around any steady state `(yb, zb)`:
the fluctuation vector field decomposes exactly into linear (`A`), quadratic (`G₂`), and cubic
(`G₃`) parts. -/
theorem cessiRHS_taylor_expansion (F μ ε yb zb y' z' : ℝ)
    (hss : cessiRHS F μ ε yb zb = (0, 0)) :
    cessiRHS F μ ε (yb + y') (zb + z') =
      (cessiLinearMat μ ε yb zb 0 0 * y' + cessiLinearMat μ ε yb zb 0 1 * z',
        cessiLinearMat μ ε yb zb 1 0 * y' + cessiLinearMat μ ε yb zb 1 1 * z') +
      cessiG2 μ yb zb y' z' + cessiG3 μ y' z' := by
  have h1 : F - yb * (1 + μ * (zb - yb) ^ 2) = 0 := congrArg Prod.fst hss
  have h2 : -(1 / ε) * (zb - 1) - zb * (1 + μ * (zb - yb) ^ 2) = 0 := congrArg Prod.snd hss
  apply Prod.ext
  · simp only [cessiRHS_apply, cessiLinearMat_apply, cessiG2_apply, cessiG3_apply, Prod.fst_add]
    linear_combination h1
  · simp only [cessiRHS_apply, cessiLinearMat_apply, cessiG2_apply, cessiG3_apply, Prod.snd_add]
    linear_combination h2

/-- Degree-2 homogeneity of the quadratic Stommel–Cessi nonlinearity `cessiG2`. -/
theorem cessiG2_smul (μ yb zb c y' z' : ℝ) :
    cessiG2 μ yb zb (c * y') (c * z') =
      (c ^ 2 * (cessiG2 μ yb zb y' z').1, c ^ 2 * (cessiG2 μ yb zb y' z').2) := by
  apply Prod.ext <;> simp only [cessiG2_apply] <;> ring

/-- Degree-3 homogeneity of the cubic Stommel–Cessi nonlinearity `cessiG3`. -/
theorem cessiG3_smul (μ c y' z' : ℝ) :
    cessiG3 μ (c * y') (c * z') =
      (c ^ 3 * (cessiG3 μ y' z').1, c ^ 3 * (cessiG3 μ y' z').2) := by
  apply Prod.ext <;> simp only [cessiG3_apply] <;> ring

/-- The scalar exchange-rate equilibrium function `q ↦ q - 1 - μ (1 / (1 + ε q) - F / q)²`
whose positive zeros determine steady states `(F / q, 1 / (1 + ε q))` of the Stommel–Cessi
system. -/
def cessiEquilPoly (F μ ε q : ℝ) : ℝ :=
  q - 1 - μ * (1 / (1 + ε * q) - F / q) ^ 2

lemma cessiEquilPoly_def (F μ ε : ℝ) :
    cessiEquilPoly F μ ε = fun q ↦ q - 1 - μ * (1 / (1 + ε * q) - F / q) ^ 2 := by
  rfl

@[simp]
lemma cessiEquilPoly_apply (F μ ε q : ℝ) :
    cessiEquilPoly F μ ε q = q - 1 - μ * (1 / (1 + ε * q) - F / q) ^ 2 := by
  rfl

/-- Every positive zero `q` of `cessiEquilPoly F μ ε` (with `1 + ε q ≠ 0` and `ε ≠ 0`) yields an
exact steady state `(F / q, 1 / (1 + ε q))` of `cessiRHS F μ ε`. -/
theorem cessiRHS_eq_zero_of_equilPoly {F μ ε q : ℝ} (hq : 0 < q) (hden : 1 + ε * q ≠ 0)
    (hε : ε ≠ 0) (hroot : cessiEquilPoly F μ ε q = 0) :
    cessiRHS F μ ε (F / q) (1 / (1 + ε * q)) = (0, 0) := by
  have hq0 : q ≠ 0 := hq.ne'
  have hquad : 1 + μ * (1 / (1 + ε * q) - F / q) ^ 2 = q := by
    rw [cessiEquilPoly_apply] at hroot
    linarith
  apply Prod.ext
  · simp only [cessiRHS_apply, hquad]
    field_simp [hq0]
    ring
  · simp only [cessiRHS_apply, hquad]
    field_simp [hε, hden]
    ring

/-- Continuity of `cessiEquilPoly F μ ε` on any closed interval `[a, b]` with `0 < a` and
`0 ≤ ε`. -/
lemma continuousOn_cessiEquilPoly (F μ ε a b : ℝ) (ha : 0 < a) (hε : 0 ≤ ε) :
    ContinuousOn (cessiEquilPoly F μ ε) (Icc a b) := by
  have hcont1 : ContinuousOn (fun q : ℝ ↦ q - 1) (Icc a b) :=
    continuousOn_id.fun_sub continuousOn_const
  have hden : ∀ q ∈ Icc a b, 1 + ε * q ≠ 0 := by
    intro q hq
    have hqpos : 0 < q := lt_of_lt_of_le ha hq.1
    linarith [mul_nonneg hε hqpos.le]
  have hq0 : ∀ q ∈ Icc a b, q ≠ 0 := fun q hq ↦ (lt_of_lt_of_le ha hq.1).ne'
  have hfrac1 : ContinuousOn (fun q : ℝ ↦ 1 / (1 + ε * q)) (Icc a b) :=
    continuousOn_const.div (continuousOn_const.fun_add (continuousOn_const.mul continuousOn_id))
      hden
  have hfrac2 : ContinuousOn (fun q : ℝ ↦ F / q) (Icc a b) :=
    continuousOn_const.div continuousOn_id hq0
  have hsq : ContinuousOn (fun q : ℝ ↦ μ * (1 / (1 + ε * q) - F / q) ^ 2) (Icc a b) :=
    continuousOn_const.mul ((hfrac1.fun_sub hfrac2).pow 2)
  rw [cessiEquilPoly_def]
  exact hcont1.fun_sub hsq

/-- Bistability of the Stommel–Cessi model at the benchmark parameter values
`F = 171 / 200 = 0.855`, `μ = 31 / 5 = 6.2`, `ε = 1 / 10 = 0.1`: there exist three distinct
steady states `(y₁, z₁)`, `(y₂, z₂)`, `(y₃, z₃)` strictly ordered by `y₃ < y₂ < y₁`. -/
theorem cessi_exists_three_steady_states :
    ∃ y₁ z₁ y₂ z₂ y₃ z₃ : ℝ,
      y₃ < y₂ ∧ y₂ < y₁ ∧
      cessiRHS (171 / 200) (31 / 5) (1 / 10) y₁ z₁ = (0, 0) ∧
      cessiRHS (171 / 200) (31 / 5) (1 / 10) y₂ z₂ = (0, 0) ∧
      cessiRHS (171 / 200) (31 / 5) (1 / 10) y₃ z₃ = (0, 0) := by
  let f : ℝ → ℝ := cessiEquilPoly (171 / 200) (31 / 5) (1 / 10)
  have hf1 : f 1 < 0 := by norm_num [f, cessiEquilPoly_apply]
  have hf2 : 0 < f (11 / 10) := by norm_num [f, cessiEquilPoly_apply]
  have hf3 : f (6 / 5) < 0 := by norm_num [f, cessiEquilPoly_apply]
  have hf4 : f 2 < 0 := by norm_num [f, cessiEquilPoly_apply]
  have hf5 : 0 < f (5 / 2) := by norm_num [f, cessiEquilPoly_apply]
  have hcont1 : ContinuousOn f (Icc (1 : ℝ) (11 / 10)) :=
    continuousOn_cessiEquilPoly _ _ _ 1 (11 / 10) (by norm_num) (by norm_num)
  have hcont2 : ContinuousOn f (Icc (11 / 10 : ℝ) (6 / 5)) :=
    continuousOn_cessiEquilPoly _ _ _ (11 / 10) (6 / 5) (by norm_num) (by norm_num)
  have hcont3 : ContinuousOn f (Icc (2 : ℝ) (5 / 2)) :=
    continuousOn_cessiEquilPoly _ _ _ 2 (5 / 2) (by norm_num) (by norm_num)
  obtain ⟨q₁, hq₁_mem, hq₁_zero⟩ :=
    intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 11 / 10) hcont1 ⟨hf1.le, hf2.le⟩
  obtain ⟨q₂, hq₂_mem, hq₂_zero⟩ :=
    intermediate_value_Icc' (by norm_num : (11 / 10 : ℝ) ≤ 6 / 5) hcont2 ⟨hf3.le, hf2.le⟩
  obtain ⟨q₃, hq₃_mem, hq₃_zero⟩ :=
    intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 5 / 2) hcont3 ⟨hf4.le, hf5.le⟩
  have hq₁_lt : q₁ < 11 / 10 := by
    refine lt_of_le_of_ne hq₁_mem.2 ?_
    intro heq
    rw [heq] at hq₁_zero
    linarith
  have hq₂_gt : 11 / 10 < q₂ := by
    refine lt_of_le_of_ne hq₂_mem.1 ?_
    intro heq
    rw [← heq] at hq₂_zero
    linarith
  have hq₁_pos : 0 < q₁ := lt_of_lt_of_le (by norm_num) hq₁_mem.1
  have hq₂_pos : 0 < q₂ := lt_of_lt_of_le (by norm_num) hq₂_mem.1
  have hq₃_pos : 0 < q₃ := lt_of_lt_of_le (by norm_num) hq₃_mem.1
  have hq₁₂ : q₁ < q₂ := lt_trans hq₁_lt hq₂_gt
  have hq₂₃ : q₂ < q₃ := lt_of_le_of_lt hq₂_mem.2 (lt_of_lt_of_le (by norm_num) hq₃_mem.1)
  refine ⟨(171 / 200) / q₁, 1 / (1 + (1 / 10) * q₁),
    (171 / 200) / q₂, 1 / (1 + (1 / 10) * q₂),
    (171 / 200) / q₃, 1 / (1 + (1 / 10) * q₃), ?_, ?_, ?_, ?_, ?_⟩
  · exact div_lt_div_of_pos_left (by norm_num) hq₂_pos hq₂₃
  · exact div_lt_div_of_pos_left (by norm_num) hq₁_pos hq₁₂
  · exact cessiRHS_eq_zero_of_equilPoly hq₁_pos (by linarith) (by norm_num) hq₁_zero
  · exact cessiRHS_eq_zero_of_equilPoly hq₂_pos (by linarith) (by norm_num) hq₂_zero
  · exact cessiRHS_eq_zero_of_equilPoly hq₃_pos (by linarith) (by norm_num) hq₃_zero

/-- The square-root discriminant factor `α(Y) = √(e₁₁² - 4 γ (e₂₁ Z + yb - Y))` appearing in the
coordinate transformation of the Stommel–Cessi OPM reduced equation. -/
def cessiAlpha (e11 e21 γ yb Z Y : ℝ) : ℝ :=
  Real.sqrt (e11 ^ 2 - 4 * γ * (e21 * Z + yb - Y))

lemma cessiAlpha_def (e11 e21 γ yb Z : ℝ) :
    cessiAlpha e11 e21 γ yb Z = fun Y ↦ Real.sqrt (e11 ^ 2 - 4 * γ * (e21 * Z + yb - Y)) := by
  rfl

@[simp]
lemma cessiAlpha_apply (e11 e21 γ yb Z Y : ℝ) :
    cessiAlpha e11 e21 γ yb Z Y = Real.sqrt (e11 ^ 2 - 4 * γ * (e21 * Z + yb - Y)) := by
  rfl

/-- The positive-branch inverse coordinate map `φ(y_app)` recovering the coarse eigenmode coordinate
`X` from the original salinity coordinate `y_app`. -/
def cessiPhiInv (e11 e21 γ yb Z yapp : ℝ) : ℝ :=
  (-e11 + Real.sqrt (e11 ^ 2 - 4 * γ * (e21 * Z + yb - yapp))) / (2 * γ)

lemma cessiPhiInv_def (e11 e21 γ yb Z : ℝ) :
    cessiPhiInv e11 e21 γ yb Z =
      fun yapp ↦ (-e11 + Real.sqrt (e11 ^ 2 - 4 * γ * (e21 * Z + yb - yapp))) / (2 * γ) := by
  rfl

@[simp]
lemma cessiPhiInv_apply (e11 e21 γ yb Z yapp : ℝ) :
    cessiPhiInv e11 e21 γ yb Z yapp =
      (-e11 + Real.sqrt (e11 ^ 2 - 4 * γ * (e21 * Z + yb - yapp))) / (2 * γ) := by
  rfl

/-- The induced parameterization `Ψ(Y)` expressing the temperature variable `z` directly as a
function of the salinity variable `Y` and memory process `Z`. -/
def cessiPsiParam (e11 e12 e21 e22 γ γ2 yb zb Z Y : ℝ) : ℝ :=
  zb + γ2 * (cessiPhiInv e11 e21 γ yb Z Y) ^ 2 +
    e12 * cessiPhiInv e11 e21 γ yb Z Y + e22 * Z

lemma cessiPsiParam_def (e11 e12 e21 e22 γ γ2 yb zb Z : ℝ) :
    cessiPsiParam e11 e12 e21 e22 γ γ2 yb zb Z =
      fun Y ↦ zb + γ2 * (cessiPhiInv e11 e21 γ yb Z Y) ^ 2 +
        e12 * cessiPhiInv e11 e21 γ yb Z Y + e22 * Z := by
  rfl

@[simp]
lemma cessiPsiParam_apply (e11 e12 e21 e22 γ γ2 yb zb Z Y : ℝ) :
    cessiPsiParam e11 e12 e21 e22 γ γ2 yb zb Z Y =
      zb + γ2 * (cessiPhiInv e11 e21 γ yb Z Y) ^ 2 +
        e12 * cessiPhiInv e11 e21 γ yb Z Y + e22 * Z := by
  rfl

/-- Evaluation of the discriminant square root `cessiAlpha` on the quadratic coordinate image
`yapp = e₁₁ X + γ X² + e₂₁ Z + yb` along the branch `0 ≤ 2 γ X + e₁₁`. -/
theorem cessiAlpha_eq_of_yapp {e11 e21 γ yb Z X yapp : ℝ}
    (hy : yapp = e11 * X + γ * X ^ 2 + e21 * Z + yb) (hbranch : 0 ≤ 2 * γ * X + e11) :
    cessiAlpha e11 e21 γ yb Z yapp = 2 * γ * X + e11 := by
  rw [cessiAlpha_apply, hy]
  have hdisc : e11 ^ 2 - 4 * γ * (e21 * Z + yb - (e11 * X + γ * X ^ 2 + e21 * Z + yb)) =
      (2 * γ * X + e11) ^ 2 := by
    ring
  rw [hdisc, Real.sqrt_sq hbranch]

/-- Left-inverse identity: on the branch `0 ≤ 2 γ X + e₁₁` with `γ ≠ 0`, `cessiPhiInv` recovers
`X` from `yapp = e₁₁ X + γ X² + e₂₁ Z + yb`. -/
theorem cessiPhiInv_left_inv {e11 e21 γ yb Z X yapp : ℝ}
    (hy : yapp = e11 * X + γ * X ^ 2 + e21 * Z + yb) (hγ : γ ≠ 0)
    (hbranch : 0 ≤ 2 * γ * X + e11) :
    cessiPhiInv e11 e21 γ yb Z yapp = X := by
  have hα := cessiAlpha_eq_of_yapp hy hbranch
  rw [cessiPhiInv_apply, ← cessiAlpha_apply, hα]
  field_simp [hγ]
  ring

/-- Evaluation of `cessiPsiParam` at `yapp = e₁₁ X + γ X² + e₂₁ Z + yb` recovers the eigenmode
reconstruction `e₁₂ X + γ₂ X² + e₂₂ Z + zb`. -/
theorem cessiPsiParam_eq_of_yapp {e11 e12 e21 e22 γ γ2 yb zb Z X yapp : ℝ}
    (hy : yapp = e11 * X + γ * X ^ 2 + e21 * Z + yb) (hγ : γ ≠ 0)
    (hbranch : 0 ≤ 2 * γ * X + e11) :
    cessiPsiParam e11 e12 e21 e22 γ γ2 yb zb Z yapp =
      e12 * X + γ2 * X ^ 2 + e22 * Z + zb := by
  rw [cessiPsiParam_apply, cessiPhiInv_left_inv hy hγ hbranch]
  ring

/-- Right-inverse identity: whenever the discriminant is nonnegative and `γ ≠ 0`,
`X = cessiPhiInv e₁₁ e₂₁ γ yb Z Y` solves `e₁₁ X + γ X² + e₂₁ Z + yb = Y`. -/
theorem cessiPhiInv_right_inv {e11 e21 γ yb Z Y : ℝ} (hγ : γ ≠ 0)
    (hdisc : 0 ≤ e11 ^ 2 - 4 * γ * (e21 * Z + yb - Y)) :
    e11 * cessiPhiInv e11 e21 γ yb Z Y + γ * (cessiPhiInv e11 e21 γ yb Z Y) ^ 2 +
      e21 * Z + yb = Y := by
  set α : ℝ := Real.sqrt (e11 ^ 2 - 4 * γ * (e21 * Z + yb - Y))
  have hαsq : α ^ 2 = e11 ^ 2 - 4 * γ * (e21 * Z + yb - Y) := Real.sq_sqrt hdisc
  rw [cessiPhiInv_apply]
  change e11 * ((-e11 + α) / (2 * γ)) + γ * ((-e11 + α) / (2 * γ)) ^ 2 + e21 * Z + yb = Y
  field_simp [hγ]
  linear_combination hαsq

/-- Chain-rule differentiation of `s ↦ cessiPhiInv e₁₁ e₂₁ γ yb (Z s) (yapp s)` with respect to
time on the non-degenerate discriminant locus. -/
theorem hasDerivAt_cessiPhiInv {e11 e21 γ yb t yapp' Z' : ℝ} {yapp Z : ℝ → ℝ}
    (hy : HasDerivAt yapp yapp' t) (hZ : HasDerivAt Z Z' t) (hγ : γ ≠ 0)
    (hdisc : 0 < e11 ^ 2 - 4 * γ * (e21 * Z t + yb - yapp t)) :
    HasDerivAt (fun s ↦ cessiPhiInv e11 e21 γ yb (Z s) (yapp s))
      ((-e21 * Z' + yapp') / cessiAlpha e11 e21 γ yb (Z t) (yapp t)) t := by
  have hinner :
      HasDerivAt (fun s ↦ e11 ^ 2 - 4 * γ * (e21 * Z s + yb - yapp s))
        (-(4 * γ * (e21 * Z' - yapp'))) t := by
    have h1 : HasDerivAt (fun s ↦ e21 * Z s + yb - yapp s) (e21 * Z' - yapp') t :=
      ((hZ.const_mul e21).add_const yb).fun_sub hy
    have h2 : HasDerivAt (fun s ↦ 4 * γ * (e21 * Z s + yb - yapp s))
        (4 * γ * (e21 * Z' - yapp')) t := h1.const_mul (4 * γ)
    exact h2.const_sub (e11 ^ 2)
  have hsqrt :
      HasDerivAt (fun s ↦ Real.sqrt (e11 ^ 2 - 4 * γ * (e21 * Z s + yb - yapp s)))
        (-(4 * γ * (e21 * Z' - yapp')) /
          (2 * Real.sqrt (e11 ^ 2 - 4 * γ * (e21 * Z t + yb - yapp t)))) t :=
    hinner.sqrt hdisc.ne'
  have hnum :
      HasDerivAt (fun s ↦ -e11 + Real.sqrt (e11 ^ 2 - 4 * γ * (e21 * Z s + yb - yapp s)))
        (-(4 * γ * (e21 * Z' - yapp')) /
          (2 * Real.sqrt (e11 ^ 2 - 4 * γ * (e21 * Z t + yb - yapp t)))) t :=
    hsqrt.const_add (-e11)
  have hdiv := hnum.div_const (2 * γ)
  have hαpos : 0 < Real.sqrt (e11 ^ 2 - 4 * γ * (e21 * Z t + yb - yapp t)) :=
    Real.sqrt_pos.mpr hdisc
  have hval :
      -(4 * γ * (e21 * Z' - yapp')) /
          (2 * Real.sqrt (e11 ^ 2 - 4 * γ * (e21 * Z t + yb - yapp t))) / (2 * γ) =
        (-e21 * Z' + yapp') / cessiAlpha e11 e21 γ yb (Z t) (yapp t) := by
    rw [cessiAlpha_apply]
    have hαne : Real.sqrt (e11 ^ 2 - 4 * γ * (e21 * Z t + yb - yapp t)) ≠ 0 := hαpos.ne'
    field_simp [hγ, hαne]
    ring
  rw [← hval]
  exact hdiv

/-- Coordinate equivalence between the eigenmode OPM reduced ODE and the original-coordinate OPM
reduced ODE for `y_app`. -/
theorem cessi_reduced_coord_equiv {e11 e21 γ yb t yapp' Z' rhsX : ℝ} {yapp Z : ℝ → ℝ}
    (hy : HasDerivAt yapp yapp' t) (hZ : HasDerivAt Z Z' t) (hγ : γ ≠ 0)
    (hdisc : 0 < e11 ^ 2 - 4 * γ * (e21 * Z t + yb - yapp t)) :
    HasDerivAt (fun s ↦ cessiPhiInv e11 e21 γ yb (Z s) (yapp s)) rhsX t ↔
      yapp' = cessiAlpha e11 e21 γ yb (Z t) (yapp t) * rhsX + e21 * Z' := by
  have hX := hasDerivAt_cessiPhiInv hy hZ hγ hdisc
  have hαpos : 0 < cessiAlpha e11 e21 γ yb (Z t) (yapp t) := Real.sqrt_pos.mpr hdisc
  have hαne : cessiAlpha e11 e21 γ yb (Z t) (yapp t) ≠ 0 := hαpos.ne'
  constructor
  · intro hX'
    have heq : (-e21 * Z' + yapp') / cessiAlpha e11 e21 γ yb (Z t) (yapp t) = rhsX :=
      hX.unique hX'
    rw [div_eq_iff hαne] at heq
    linarith
  · intro hy'
    have heq : (-e21 * Z' + yapp') / cessiAlpha e11 e21 γ yb (Z t) (yapp t) = rhsX := by
      rw [hy']
      field_simp [hαne]
      ring
    rwa [heq] at hX

end StommelCessi

/-! ### Part 2: 9D Rayleigh–Bénard Convection System -/

section RayleighBenard

/-- Geometric coefficient `b₁ = 4(1 + a²) / (1 + 2a²)` of the 9D Rayleigh–Bénard system. -/
def rbB1 (a : ℝ) : ℝ := 4 * (1 + a ^ 2) / (1 + 2 * a ^ 2)

/-- Geometric coefficient `b₂ = (1 + 2a²) / (2(1 + a²))` of the 9D Rayleigh–Bénard system. -/
def rbB2 (a : ℝ) : ℝ := (1 + 2 * a ^ 2) / (2 * (1 + a ^ 2))

/-- Geometric coefficient `b₃ = 2(1 - a²) / (1 + a²)` of the 9D Rayleigh–Bénard system. -/
def rbB3 (a : ℝ) : ℝ := 2 * (1 - a ^ 2) / (1 + a ^ 2)

/-- Geometric coefficient `b₄ = a² / (1 + a²)` of the 9D Rayleigh–Bénard system. -/
def rbB4 (a : ℝ) : ℝ := a ^ 2 / (1 + a ^ 2)

/-- Geometric coefficient `b₅ = 8a² / (1 + 2a²)` of the 9D Rayleigh–Bénard system. -/
def rbB5 (a : ℝ) : ℝ := 8 * a ^ 2 / (1 + 2 * a ^ 2)

/-- Geometric coefficient `b₆ = 4 / (1 + 2a²)` of the 9D Rayleigh–Bénard system. -/
def rbB6 (a : ℝ) : ℝ := 4 / (1 + 2 * a ^ 2)

lemma rbB1_def (a : ℝ) : rbB1 a = 4 * (1 + a ^ 2) / (1 + 2 * a ^ 2) := by rfl
lemma rbB2_def (a : ℝ) : rbB2 a = (1 + 2 * a ^ 2) / (2 * (1 + a ^ 2)) := by rfl
lemma rbB3_def (a : ℝ) : rbB3 a = 2 * (1 - a ^ 2) / (1 + a ^ 2) := by rfl
lemma rbB4_def (a : ℝ) : rbB4 a = a ^ 2 / (1 + a ^ 2) := by rfl
lemma rbB5_def (a : ℝ) : rbB5 a = 8 * a ^ 2 / (1 + 2 * a ^ 2) := by rfl
lemma rbB6_def (a : ℝ) : rbB6 a = 4 / (1 + 2 * a ^ 2) := by rfl

/-- Exact rational values of the geometric coefficients `b₁`–`b₆` at the critical horizontal
wavenumber `a = 1 / 2`. -/
theorem rbCoeffs_at_half :
    rbB1 (1 / 2) = 10 / 3 ∧ rbB2 (1 / 2) = 3 / 5 ∧ rbB3 (1 / 2) = 6 / 5 ∧
    rbB4 (1 / 2) = 1 / 5 ∧ rbB5 (1 / 2) = 4 / 3 ∧ rbB6 (1 / 2) = 8 / 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [rbB1, rbB2, rbB3, rbB4, rbB5, rbB6]

/-- The `9 × 9` linear operator matrix `L` of the 9D Rayleigh–Bénard convection model with
Prandtl number `σ`, reduced Rayleigh number `r`, and wavenumber `a`. -/
def rbLinearMat (σ r a : ℝ) : Matrix (Fin 9) (Fin 9) ℂ :=
  Matrix.of fun i j ↦ match i, j with
  | 0, 0 => -((σ : ℂ) * (rbB1 a : ℂ))
  | 0, 6 => -((σ : ℂ) * (rbB2 a : ℂ))
  | 1, 1 => -(σ : ℂ)
  | 1, 8 => -((σ : ℂ) / 2)
  | 2, 2 => -((σ : ℂ) * (rbB1 a : ℂ))
  | 2, 7 => (σ : ℂ) * (rbB2 a : ℂ)
  | 3, 3 => -(σ : ℂ)
  | 3, 8 => (σ : ℂ) / 2
  | 4, 4 => -((σ : ℂ) * (rbB5 a : ℂ))
  | 5, 5 => -(rbB6 a : ℂ)
  | 6, 0 => -(r : ℂ)
  | 6, 6 => -(rbB1 a : ℂ)
  | 7, 2 => (r : ℂ)
  | 7, 7 => -(rbB1 a : ℂ)
  | 8, 1 => -(r : ℂ)
  | 8, 3 => (r : ℂ)
  | 8, 8 => -1
  | _, _ => 0

@[simp]
lemma rbLinearMat_apply (σ r a : ℝ) (i j : Fin 9) :
    rbLinearMat σ r a i j = match i, j with
      | 0, 0 => -((σ : ℂ) * (rbB1 a : ℂ))
      | 0, 6 => -((σ : ℂ) * (rbB2 a : ℂ))
      | 1, 1 => -(σ : ℂ)
      | 1, 8 => -((σ : ℂ) / 2)
      | 2, 2 => -((σ : ℂ) * (rbB1 a : ℂ))
      | 2, 7 => (σ : ℂ) * (rbB2 a : ℂ)
      | 3, 3 => -(σ : ℂ)
      | 3, 8 => (σ : ℂ) / 2
      | 4, 4 => -((σ : ℂ) * (rbB5 a : ℂ))
      | 5, 5 => -(rbB6 a : ℂ)
      | 6, 0 => -(r : ℂ)
      | 6, 6 => -(rbB1 a : ℂ)
      | 7, 2 => (r : ℂ)
      | 7, 7 => -(rbB1 a : ℂ)
      | 8, 1 => -(r : ℂ)
      | 8, 3 => (r : ℂ)
      | 8, 8 => -1
      | _, _ => 0 := by
  rfl

/-- The quadratic bilinear advection/coupling map `B(φ, ψ)` of the 9D Rayleigh–Bénard system. -/
def rbBilinear (a : ℝ) (φ ψ : Fin 9 → ℂ) : Fin 9 → ℂ := fun i ↦
  match i with
  | 0 => -(φ 1 * ψ 3) + (rbB4 a : ℂ) * φ 3 * ψ 3 + (rbB3 a : ℂ) * φ 2 * ψ 4
  | 1 => φ 0 * ψ 3 - φ 1 * ψ 4 + φ 3 * ψ 4
  | 2 => φ 1 * ψ 3 - (rbB4 a : ℂ) * φ 1 * ψ 1 - (rbB3 a : ℂ) * φ 0 * ψ 4
  | 3 => -(φ 1 * ψ 2) - φ 1 * ψ 4 + φ 3 * ψ 4
  | 4 => (1 / 2 : ℂ) * φ 1 * ψ 1 - (1 / 2 : ℂ) * φ 3 * ψ 3
  | 5 => φ 1 * ψ 8 - φ 3 * ψ 8
  | 6 => 2 * φ 4 * ψ 7 - φ 3 * ψ 8
  | 7 => -(2 * φ 4 * ψ 6) + φ 1 * ψ 8
  | 8 => -(2 * φ 1 * ψ 5) - φ 1 * ψ 7 + 2 * φ 3 * ψ 5 + φ 3 * ψ 6

lemma rbBilinear_apply (a : ℝ) (φ ψ : Fin 9 → ℂ) (i : Fin 9) :
    rbBilinear a φ ψ i = match i with
      | 0 => -(φ 1 * ψ 3) + (rbB4 a : ℂ) * φ 3 * ψ 3 + (rbB3 a : ℂ) * φ 2 * ψ 4
      | 1 => φ 0 * ψ 3 - φ 1 * ψ 4 + φ 3 * ψ 4
      | 2 => φ 1 * ψ 3 - (rbB4 a : ℂ) * φ 1 * ψ 1 - (rbB3 a : ℂ) * φ 0 * ψ 4
      | 3 => -(φ 1 * ψ 2) - φ 1 * ψ 4 + φ 3 * ψ 4
      | 4 => (1 / 2 : ℂ) * φ 1 * ψ 1 - (1 / 2 : ℂ) * φ 3 * ψ 3
      | 5 => φ 1 * ψ 8 - φ 3 * ψ 8
      | 6 => 2 * φ 4 * ψ 7 - φ 3 * ψ 8
      | 7 => -(2 * φ 4 * ψ 6) + φ 1 * ψ 8
      | 8 => -(2 * φ 1 * ψ 5) - φ 1 * ψ 7 + 2 * φ 3 * ψ 5 + φ 3 * ψ 6 := by
  rfl

/-- Left additivity of `rbBilinear`. -/
theorem rbBilinear_add_left (a : ℝ) (φ₁ φ₂ ψ : Fin 9 → ℂ) :
    rbBilinear a (φ₁ + φ₂) ψ = rbBilinear a φ₁ ψ + rbBilinear a φ₂ ψ := by
  funext i
  fin_cases i <;> simp [rbBilinear_apply] <;> ring

/-- Left `ℂ`-homogeneity of `rbBilinear`. -/
theorem rbBilinear_smul_left (a : ℝ) (c : ℂ) (φ ψ : Fin 9 → ℂ) :
    rbBilinear a (c • φ) ψ = c • rbBilinear a φ ψ := by
  funext i
  fin_cases i <;> simp [rbBilinear_apply] <;> ring

/-- Right additivity of `rbBilinear`. -/
theorem rbBilinear_add_right (a : ℝ) (φ ψ₁ ψ₂ : Fin 9 → ℂ) :
    rbBilinear a φ (ψ₁ + ψ₂) = rbBilinear a φ ψ₁ + rbBilinear a φ ψ₂ := by
  funext i
  fin_cases i <;> simp [rbBilinear_apply] <;> ring

/-- Right `ℂ`-homogeneity of `rbBilinear`. -/
theorem rbBilinear_smul_right (a : ℝ) (c : ℂ) (φ ψ : Fin 9 → ℂ) :
    rbBilinear a φ (c • ψ) = c • rbBilinear a φ ψ := by
  funext i
  fin_cases i <;> simp [rbBilinear_apply] <;> ring

/-- The full 9-component scalar right-hand side of the 9D Rayleigh–Bénard convection ODE system. -/
def rbFullRHS (σ r a : ℝ) (C : Fin 9 → ℂ) : Fin 9 → ℂ := fun i ↦
  match i with
  | 0 => -((σ : ℂ) * (rbB1 a : ℂ)) * C 0 - C 1 * C 3 + (rbB4 a : ℂ) * C 3 ^ 2 +
      (rbB3 a : ℂ) * C 2 * C 4 - (σ : ℂ) * (rbB2 a : ℂ) * C 6
  | 1 => -(σ : ℂ) * C 1 + C 0 * C 3 - C 1 * C 4 + C 3 * C 4 - ((σ : ℂ) / 2) * C 8
  | 2 => -((σ : ℂ) * (rbB1 a : ℂ)) * C 2 + C 1 * C 3 - (rbB4 a : ℂ) * C 1 ^ 2 -
      (rbB3 a : ℂ) * C 0 * C 4 + (σ : ℂ) * (rbB2 a : ℂ) * C 7
  | 3 => -(σ : ℂ) * C 3 - C 1 * C 2 - C 1 * C 4 + C 3 * C 4 + ((σ : ℂ) / 2) * C 8
  | 4 => -((σ : ℂ) * (rbB5 a : ℂ)) * C 4 + (1 / 2 : ℂ) * C 1 ^ 2 - (1 / 2 : ℂ) * C 3 ^ 2
  | 5 => -(rbB6 a : ℂ) * C 5 + C 1 * C 8 - C 3 * C 8
  | 6 => -(rbB1 a : ℂ) * C 6 - (r : ℂ) * C 0 + 2 * C 4 * C 7 - C 3 * C 8
  | 7 => -(rbB1 a : ℂ) * C 7 + (r : ℂ) * C 2 - 2 * C 4 * C 6 + C 1 * C 8
  | 8 => -C 8 - C 1 * ((r : ℂ) + 2 * C 5 + C 7) + C 3 * ((r : ℂ) + 2 * C 5 + C 6)

lemma rbFullRHS_apply (σ r a : ℝ) (C : Fin 9 → ℂ) (i : Fin 9) :
    rbFullRHS σ r a C i = match i with
      | 0 => -((σ : ℂ) * (rbB1 a : ℂ)) * C 0 - C 1 * C 3 + (rbB4 a : ℂ) * C 3 ^ 2 +
          (rbB3 a : ℂ) * C 2 * C 4 - (σ : ℂ) * (rbB2 a : ℂ) * C 6
      | 1 => -(σ : ℂ) * C 1 + C 0 * C 3 - C 1 * C 4 + C 3 * C 4 - ((σ : ℂ) / 2) * C 8
      | 2 => -((σ : ℂ) * (rbB1 a : ℂ)) * C 2 + C 1 * C 3 - (rbB4 a : ℂ) * C 1 ^ 2 -
          (rbB3 a : ℂ) * C 0 * C 4 + (σ : ℂ) * (rbB2 a : ℂ) * C 7
      | 3 => -(σ : ℂ) * C 3 - C 1 * C 2 - C 1 * C 4 + C 3 * C 4 + ((σ : ℂ) / 2) * C 8
      | 4 => -((σ : ℂ) * (rbB5 a : ℂ)) * C 4 + (1 / 2 : ℂ) * C 1 ^ 2 - (1 / 2 : ℂ) * C 3 ^ 2
      | 5 => -(rbB6 a : ℂ) * C 5 + C 1 * C 8 - C 3 * C 8
      | 6 => -(rbB1 a : ℂ) * C 6 - (r : ℂ) * C 0 + 2 * C 4 * C 7 - C 3 * C 8
      | 7 => -(rbB1 a : ℂ) * C 7 + (r : ℂ) * C 2 - 2 * C 4 * C 6 + C 1 * C 8
      | 8 => -C 8 - C 1 * ((r : ℂ) + 2 * C 5 + C 7) + C 3 * ((r : ℂ) + 2 * C 5 + C 6) := by
  rfl

/-- Compact operator form of the 9D Rayleigh–Bénard system: `rbFullRHS σ r a C = L C + B(C, C)`. -/
theorem rbFullRHS_eq_linear_add_bilinear (σ r a : ℝ) (C : Fin 9 → ℂ) :
    rbFullRHS σ r a C = Matrix.mulVec (rbLinearMat σ r a) C + rbBilinear a C C := by
  funext i
  fin_cases i <;>
    simp [rbFullRHS_apply, rbBilinear_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      rbLinearMat_apply] <;>
    ring

/-- The purely conductive zero state `C = 0` is a steady state of the 9D Rayleigh–Bénard system
for all parameter values `(σ, r, a)`. -/
theorem rbFullRHS_zero (σ r a : ℝ) : rbFullRHS σ r a 0 = 0 := by
  funext i
  fin_cases i <;> simp [rbFullRHS]

/-- The perturbed linear operator `A δ = L δ + B(Cbar, δ) + B(δ, Cbar)` arising from shifting
the 9D Rayleigh–Bénard system around a reference state `Cbar`. -/
def rbPerturbedLinear (σ r a : ℝ) (Cbar δ : Fin 9 → ℂ) : Fin 9 → ℂ :=
  Matrix.mulVec (rbLinearMat σ r a) δ + rbBilinear a Cbar δ + rbBilinear a δ Cbar

lemma rbPerturbedLinear_def (σ r a : ℝ) (Cbar : Fin 9 → ℂ) :
    rbPerturbedLinear σ r a Cbar = fun δ ↦
      Matrix.mulVec (rbLinearMat σ r a) δ + rbBilinear a Cbar δ + rbBilinear a δ Cbar := by
  rfl

@[simp]
lemma rbPerturbedLinear_apply (σ r a : ℝ) (Cbar δ : Fin 9 → ℂ) :
    rbPerturbedLinear σ r a Cbar δ =
      Matrix.mulVec (rbLinearMat σ r a) δ + rbBilinear a Cbar δ + rbBilinear a δ Cbar := by
  rfl

/-- Additivity of the perturbed linear operator `rbPerturbedLinear`. -/
theorem rbPerturbedLinear_add (σ r a : ℝ) (Cbar δ₁ δ₂ : Fin 9 → ℂ) :
    rbPerturbedLinear σ r a Cbar (δ₁ + δ₂) =
      rbPerturbedLinear σ r a Cbar δ₁ + rbPerturbedLinear σ r a Cbar δ₂ := by
  simp only [rbPerturbedLinear_apply, Matrix.mulVec_add, rbBilinear_add_right, rbBilinear_add_left]
  abel

/-- Scalar homogeneity of the perturbed linear operator `rbPerturbedLinear`. -/
theorem rbPerturbedLinear_smul (σ r a : ℝ) (Cbar : Fin 9 → ℂ) (c : ℂ) (δ : Fin 9 → ℂ) :
    rbPerturbedLinear σ r a Cbar (c • δ) = c • rbPerturbedLinear σ r a Cbar δ := by
  simp only [rbPerturbedLinear_apply, Matrix.mulVec_smul, rbBilinear_smul_right,
    rbBilinear_smul_left, smul_add]

/-- Fluctuation reformulation of the 9D Rayleigh–Bénard system around an arbitrary mean state
`Cbar`: `rbFullRHS (Cbar + δ) = A δ + B(δ, δ) + (L Cbar + B(Cbar, Cbar))`. -/
theorem rb_fluctuation_identity (σ r a : ℝ) (Cbar δ : Fin 9 → ℂ) :
    rbFullRHS σ r a (Cbar + δ) =
      rbPerturbedLinear σ r a Cbar δ + rbBilinear a δ δ +
        (Matrix.mulVec (rbLinearMat σ r a) Cbar + rbBilinear a Cbar Cbar) := by
  rw [rbFullRHS_eq_linear_add_bilinear, Matrix.mulVec_add, rbBilinear_add_left,
    rbBilinear_add_right, rbBilinear_add_right, rbPerturbedLinear_apply]
  abel

/-- Steady-state fluctuation reformulation of the 9D Rayleigh–Bénard system: when `Ybar` is a
steady state (`rbFullRHS σ r a Ybar = 0`), the constant forcing term vanishes. -/
theorem rb_steady_state_fluctuation_identity (σ r a : ℝ) (Ybar δ : Fin 9 → ℂ)
    (hss : rbFullRHS σ r a Ybar = 0) :
    rbFullRHS σ r a (Ybar + δ) =
      rbPerturbedLinear σ r a Ybar δ + rbBilinear a δ δ := by
  rw [rb_fluctuation_identity, ← rbFullRHS_eq_linear_add_bilinear, hss, add_zero]

/-- Continuous linear operator packaging of `rbPerturbedLinear σ r a Cbar` on
`EuclideanSpace ℂ (Fin 9)`. -/
def rbPerturbedLinearCLM (σ r a : ℝ) (Cbar : EuclideanSpace ℂ (Fin 9)) :
    EuclideanSpace ℂ (Fin 9) →L[ℂ] EuclideanSpace ℂ (Fin 9) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun δ ↦ WithLp.toLp 2 (rbPerturbedLinear σ r a Cbar.ofLp δ.ofLp)
      map_add' := fun δ₁ δ₂ ↦ by
        apply WithLp.ofLp_injective 2
        exact rbPerturbedLinear_add σ r a Cbar.ofLp δ₁.ofLp δ₂.ofLp
      map_smul' := fun c δ ↦ by
        apply WithLp.ofLp_injective 2
        exact rbPerturbedLinear_smul σ r a Cbar.ofLp c δ.ofLp }

@[simp]
lemma rbPerturbedLinearCLM_apply (σ r a : ℝ) (Cbar δ : EuclideanSpace ℂ (Fin 9)) :
    (rbPerturbedLinearCLM σ r a Cbar δ).ofLp = rbPerturbedLinear σ r a Cbar.ofLp δ.ofLp := by
  rfl

/-- Continuous bilinear operator packaging of `rbBilinear a` on `EuclideanSpace ℂ (Fin 9)`. -/
def rbBilinearCLM (a : ℝ) :
    EuclideanSpace ℂ (Fin 9) →L[ℂ] EuclideanSpace ℂ (Fin 9) →L[ℂ] EuclideanSpace ℂ (Fin 9) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun φ ↦
        LinearMap.toContinuousLinearMap
          { toFun := fun ψ ↦ WithLp.toLp 2 (rbBilinear a φ.ofLp ψ.ofLp)
            map_add' := fun ψ₁ ψ₂ ↦ by
              apply WithLp.ofLp_injective 2
              exact rbBilinear_add_right a φ.ofLp ψ₁.ofLp ψ₂.ofLp
            map_smul' := fun c ψ ↦ by
              apply WithLp.ofLp_injective 2
              exact rbBilinear_smul_right a c φ.ofLp ψ.ofLp }
      map_add' := fun φ₁ φ₂ ↦ by
        ext ψ i
        exact congrFun (rbBilinear_add_left a φ₁.ofLp φ₂.ofLp ψ.ofLp) i
      map_smul' := fun c φ ↦ by
        ext ψ i
        exact congrFun (rbBilinear_smul_left a c φ.ofLp ψ.ofLp) i }

@[simp]
lemma rbBilinearCLM_apply (a : ℝ) (φ ψ : EuclideanSpace ℂ (Fin 9)) :
    (rbBilinearCLM a φ ψ).ofLp = rbBilinear a φ.ofLp ψ.ofLp := by
  rfl

end RayleighBenard

/-! ### Eigenbasis Projection and OPM Reduced Quadratic System Expansion -/

section EigenbasisProjection

/-- Projection of a general quadratic forced system `A δ + B(δ, δ) + F` onto the `j`-th mode of
a biorthogonal eigenbasis `(e, eStar, lam)` of `A`. -/
theorem eigenbasis_quad_system_coord {N : ℕ}
    {A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)}
    {lam : Fin N → ℂ} {e eStar : Fin N → EuclideanSpace ℂ (Fin N)}
    (hEig : IsBiorthogonalEigenbasis A lam e eStar)
    (B : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) →L[ℂ]
      EuclideanSpace ℂ (Fin N))
    (F δ : EuclideanSpace ℂ (Fin N)) (j : Fin N) :
    inner ℂ (eStar j) (A δ + B δ δ + F) =
      lam j * inner ℂ (eStar j) δ +
      (∑ k : Fin N, ∑ l : Fin N,
        inner ℂ (eStar j) (B (e k) (e l)) *
          inner ℂ (eStar k) δ * inner ℂ (eStar l) δ) +
      inner ℂ (eStar j) F := by
  rw [isBiorthogonalEigenbasis_iff] at hEig
  rcases hEig with ⟨hA, hBiorth, hExpand⟩
  rw [inner_add_right, inner_add_right]
  congr 1
  congr 1
  · conv_lhs => rw [hExpand δ]
    rw [map_sum, inner_sum]
    have hterm : ∀ k : Fin N,
        inner ℂ (eStar j) (A (inner ℂ (eStar k) δ • e k)) =
          if k = j then lam j * inner ℂ (eStar j) δ else 0 := by
      intro k
      rw [map_smul, hA k, inner_smul_right, inner_smul_right, hBiorth k j]
      split_ifs with hkj
      · subst hkj; ring
      · simp
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
    simp
  · have hB : B δ δ = ∑ k : Fin N, ∑ l : Fin N,
        (inner ℂ (eStar k) δ * inner ℂ (eStar l) δ) • B (e k) (e l) := by
      calc B δ δ
          = B (∑ k : Fin N, inner ℂ (eStar k) δ • e k) δ := by
              conv_lhs => arg 1; rw [hExpand δ]
        _ = ∑ k : Fin N, inner ℂ (eStar k) δ • B (e k) δ := by
              rw [map_sum, sum_apply]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [map_smul, smul_apply]
        _ = ∑ k : Fin N, ∑ l : Fin N,
              (inner ℂ (eStar k) δ * inner ℂ (eStar l) δ) • B (e k) (e l) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              calc inner ℂ (eStar k) δ • B (e k) δ
                  = inner ℂ (eStar k) δ • B (e k) (∑ l : Fin N, inner ℂ (eStar l) δ • e l) := by
                      conv_lhs => arg 2; rw [hExpand δ]
                _ = ∑ l : Fin N,
                      (inner ℂ (eStar k) δ * inner ℂ (eStar l) δ) • B (e k) (e l) := by
                      rw [map_sum, Finset.smul_sum]
                      refine Finset.sum_congr rfl fun l _ ↦ ?_
                      rw [map_smul, smul_smul]
    rw [hB, inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [inner_smul_right]
    ring

/-- Steady-state specialization of `eigenbasis_quad_system_coord` with zero constant forcing
(`F = 0`). -/
theorem eigenbasis_quad_system_coord_unforced {N : ℕ}
    {A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)}
    {lam : Fin N → ℂ} {e eStar : Fin N → EuclideanSpace ℂ (Fin N)}
    (hEig : IsBiorthogonalEigenbasis A lam e eStar)
    (B : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) →L[ℂ]
      EuclideanSpace ℂ (Fin N))
    (δ : EuclideanSpace ℂ (Fin N)) (j : Fin N) :
    inner ℂ (eStar j) (A δ + B δ δ) =
      lam j * inner ℂ (eStar j) δ +
      ∑ k : Fin N, ∑ l : Fin N,
        inner ℂ (eStar j) (B (e k) (e l)) *
          inner ℂ (eStar k) δ * inner ℂ (eStar l) δ := by
  simpa using eigenbasis_quad_system_coord hEig B 0 δ j

/-- Coarse-small state reconstruction `Cbar + ∑_{k<mc} X_k e_k + ∑_{k≥mc} Φ_k e_k` used to lift
reduced OPM or invariant-manifold trajectories back to full state space. -/
def opmStateApprox {N : ℕ} (Cbar : EuclideanSpace ℂ (Fin N))
    (e : Fin N → EuclideanSpace ℂ (Fin N)) (mc : ℕ) (X Φ : Fin N → ℂ) :
    EuclideanSpace ℂ (Fin N) :=
  Cbar +
    (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val < mc), X k • e k) +
    (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ mc ≤ k.val), Φ k • e k)

lemma opmStateApprox_def {N : ℕ} (Cbar : EuclideanSpace ℂ (Fin N))
    (e : Fin N → EuclideanSpace ℂ (Fin N)) (mc : ℕ) (X Φ : Fin N → ℂ) :
    opmStateApprox Cbar e mc X Φ =
      Cbar +
        (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val < mc), X k • e k) +
        (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ mc ≤ k.val), Φ k • e k) := by
  rfl

lemma opmStateApprox_sub_ref {N : ℕ} (Cbar : EuclideanSpace ℂ (Fin N))
    (e : Fin N → EuclideanSpace ℂ (Fin N)) (mc : ℕ) (X Φ : Fin N → ℂ) :
    opmStateApprox Cbar e mc X Φ - Cbar =
      (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val < mc), X k • e k) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ mc ≤ k.val), Φ k • e k) := by
  rw [opmStateApprox_def]
  abel

private lemma finset_sum_split_lt_le {N : ℕ} {M : Type*} [AddCommMonoid M] (mc : ℕ)
    (f : Fin N → M) :
    (∑ k : Fin N, f k) =
      (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val < mc), f k) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ mc ≤ k.val), f k) := by
  have hnot : Finset.univ.filter (fun k : Fin N ↦ mc ≤ k.val) =
      Finset.univ.filter (fun k : Fin N ↦ ¬ k.val < mc) := by
    ext k
    simp
  rw [hnot, Finset.sum_filter_add_sum_filter_not]

/-- Five-term OPM reduced system expansion for a coarse mode `j` (`j.val < mc`): substituting
coarse coordinates `X` on `k.val < mc` and parameterized small-mode coordinates `Φ` on
`mc ≤ k.val` splits the quadratic interaction sum into coarse-coarse, symmetrized coarse-small,
and small-small contributions. -/
theorem opm_reduced_quad_expansion {N : ℕ}
    {A : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)}
    {lam : Fin N → ℂ} {e eStar : Fin N → EuclideanSpace ℂ (Fin N)}
    (hEig : IsBiorthogonalEigenbasis A lam e eStar)
    (B : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) →L[ℂ]
      EuclideanSpace ℂ (Fin N))
    (F δ : EuclideanSpace ℂ (Fin N)) (mc : ℕ) (X Φ : Fin N → ℂ)
    (hδ : δ =
      (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val < mc), X k • e k) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ mc ≤ k.val), Φ k • e k))
    {j : Fin N} (hj : j.val < mc) :
    inner ℂ (eStar j) (A δ + B δ δ + F) =
      lam j * X j +
      (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val < mc),
        ∑ l ∈ Finset.univ.filter (fun l : Fin N ↦ l.val < mc),
          inner ℂ (eStar j) (B (e k) (e l)) * X k * X l) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val < mc),
        ∑ l ∈ Finset.univ.filter (fun l : Fin N ↦ mc ≤ l.val),
          (inner ℂ (eStar j) (B (e k) (e l)) + inner ℂ (eStar j) (B (e l) (e k))) *
            X k * Φ l) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ mc ≤ k.val),
        ∑ l ∈ Finset.univ.filter (fun l : Fin N ↦ mc ≤ l.val),
          inner ℂ (eStar j) (B (e k) (e l)) * Φ k * Φ l) +
      inner ℂ (eStar j) F := by
  have hBiorth : ∀ i m : Fin N, inner ℂ (eStar m) (e i) = if i = m then 1 else 0 :=
    ((isBiorthogonalEigenbasis_iff A lam e eStar).mp hEig).2.1
  let Sc : Finset (Fin N) := Finset.univ.filter (fun k : Fin N ↦ k.val < mc)
  let Ss : Finset (Fin N) := Finset.univ.filter (fun k : Fin N ↦ mc ≤ k.val)
  have hsum_eval : ∀ (S : Finset (Fin N)) (c : Fin N → ℂ) (m : Fin N),
      (∑ k ∈ S, inner ℂ (eStar m) (c k • e k)) = if m ∈ S then c m else 0 := by
    intro S c m
    have hterm : ∀ k ∈ S, inner ℂ (eStar m) (c k • e k) = if k = m then c k else 0 := by
      intro k _
      rw [inner_smul_right, hBiorth k m]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  have hcoord_lt : ∀ {m : Fin N}, m.val < mc → inner ℂ (eStar m) δ = X m := by
    intro m hm
    rw [hδ, inner_add_right, inner_sum, inner_sum, hsum_eval Sc X m, hsum_eval Ss Φ m]
    have h1 : m ∈ Sc := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩
    have h2 : m ∉ Ss := by simp [Ss, not_le.mpr hm]
    simp [h1, h2]
  have hcoord_ge : ∀ {m : Fin N}, mc ≤ m.val → inner ℂ (eStar m) δ = Φ m := by
    intro m hm
    rw [hδ, inner_add_right, inner_sum, inner_sum, hsum_eval Sc X m, hsum_eval Ss Φ m]
    have h1 : m ∉ Sc := by simp [Sc, not_lt.mpr hm]
    have h2 : m ∈ Ss := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩
    simp [h1, h2]
  rw [eigenbasis_quad_system_coord hEig B F δ j, hcoord_lt hj]
  set Bij : Fin N → Fin N → ℂ := fun k l ↦ inner ℂ (eStar j) (B (e k) (e l))
  have hsum :
      (∑ k : Fin N, ∑ l : Fin N,
        Bij k l * inner ℂ (eStar k) δ * inner ℂ (eStar l) δ) =
      (∑ k ∈ Sc, ∑ l ∈ Sc, Bij k l * X k * X l) +
      (∑ k ∈ Sc, ∑ l ∈ Ss, (Bij k l + Bij l k) * X k * Φ l) +
      (∑ k ∈ Ss, ∑ l ∈ Ss, Bij k l * Φ k * Φ l) := by
    rw [finset_sum_split_lt_le mc]
    have hrow : ∀ k : Fin N,
        (∑ l : Fin N, Bij k l * inner ℂ (eStar k) δ * inner ℂ (eStar l) δ) =
          (∑ l ∈ Sc, Bij k l * inner ℂ (eStar k) δ * X l) +
          (∑ l ∈ Ss, Bij k l * inner ℂ (eStar k) δ * Φ l) := by
      intro k
      rw [finset_sum_split_lt_le mc]
      congr 1
      · exact Finset.sum_congr rfl fun l hl ↦ by rw [hcoord_lt (Finset.mem_filter.mp hl).2]
      · exact Finset.sum_congr rfl fun l hl ↦ by rw [hcoord_ge (Finset.mem_filter.mp hl).2]
    simp_rw [hrow, Finset.sum_add_distrib]
    have hcc :
        (∑ k ∈ Sc, ∑ l ∈ Sc, Bij k l * inner ℂ (eStar k) δ * X l) =
          ∑ k ∈ Sc, ∑ l ∈ Sc, Bij k l * X k * X l :=
      Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun l _ ↦ by
        rw [hcoord_lt (Finset.mem_filter.mp hk).2]
    have hcs :
        (∑ k ∈ Sc, ∑ l ∈ Ss, Bij k l * inner ℂ (eStar k) δ * Φ l) =
          ∑ k ∈ Sc, ∑ l ∈ Ss, Bij k l * X k * Φ l :=
      Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun l _ ↦ by
        rw [hcoord_lt (Finset.mem_filter.mp hk).2]
    have hsc :
        (∑ k ∈ Ss, ∑ l ∈ Sc, Bij k l * inner ℂ (eStar k) δ * X l) =
          ∑ k ∈ Sc, ∑ l ∈ Ss, Bij l k * X k * Φ l := by
      have hsc1 :
          (∑ k ∈ Ss, ∑ l ∈ Sc, Bij k l * inner ℂ (eStar k) δ * X l) =
            ∑ k ∈ Ss, ∑ l ∈ Sc, Bij k l * Φ k * X l :=
        Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun l _ ↦ by
          rw [hcoord_ge (Finset.mem_filter.mp hk).2]
      rw [hsc1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    have hss :
        (∑ k ∈ Ss, ∑ l ∈ Ss, Bij k l * inner ℂ (eStar k) δ * Φ l) =
          ∑ k ∈ Ss, ∑ l ∈ Ss, Bij k l * Φ k * Φ l :=
      Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun l _ ↦ by
        rw [hcoord_ge (Finset.mem_filter.mp hk).2]
    rw [hcc, hcs, hsc, hss]
    have hcross :
        (∑ k ∈ Sc, ∑ l ∈ Ss, Bij k l * X k * Φ l) +
          (∑ k ∈ Sc, ∑ l ∈ Ss, Bij l k * X k * Φ l) =
          ∑ k ∈ Sc, ∑ l ∈ Ss, (Bij k l + Bij l k) * X k * Φ l := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [← hcross]
    ring
  rw [hsum]
  ring

end EigenbasisProjection

end Papers.arxiv_2307_06537

end
