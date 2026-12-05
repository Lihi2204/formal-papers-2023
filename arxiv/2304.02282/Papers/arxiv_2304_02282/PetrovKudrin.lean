module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasiliy A. Es'kin, Danil V. Davydov,
   Ekaterina D. Egorova, Alexey O. Malkhanov, Mikhail A. Akhukov, Mikhail E. Smorkalov, "About
   optimal loss function for training physics-informed neural networks under respecting
   causality", arXiv:2304.02282, https://arxiv.org/abs/2304.02282, DOI:
   https://doi.org/10.1134/S106456242460194X. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Petrov–Kudrin System, Implicit Solution, and Local Nonlinear Smooth Existence

Lean 4 formalization (under standard Lean axioms) of the Petrov–Kudrin nonlinear cylindrical
electromagnetic wave system, its implicit initial radial profile, its implicit exact wave
solution, and local smooth nonlinear existence via the two-dimensional implicit function theorem
in Vasiliy A. Es'kin, Danil V. Davydov, Ekaterina D. Egorova, Alexey O. Malkhanov, Mikhail A.
Akhukov, and Mikhail E. Smorkalov, *About optimal loss function for training physics-informed
neural networks under respecting causality* (`arXiv:2304.02282v1`).

## Main declarations

* **Petrov–Kudrin PDE system and initial conditions**: `petrovKudrinResidual₁`,
  `petrovKudrinResidual₁_def`, `petrovKudrinResidual₂`, `petrovKudrinResidual₂_def`,
  `SatisfiesPetrovKudrin`, `SatisfiesPetrovKudrinIC`.
* **Initial radial profile**: `existsUnique_petrovKudrinInitE`, `petrovKudrinInitE`,
  `petrovKudrinInitE_spec`, `petrovKudrinInitE_eq_of_eq`, `petrovKudrinInitE_zero`,
  `petrovKudrinInitE_pos`, `petrovKudrinInitE_le_one`, `petrovKudrinInitE_even`,
  `petrovKudrinInitE_strictAntiOn_nonneg`, `petrovKudrinInitE_antitoneOn_nonneg`,
  `contDiff_petrovKudrinInitE`, `hasDerivAt_petrovKudrinInitE_zero`,
  `hasDerivAt_deriv_petrovKudrinInitE_zero`, `iteratedDeriv_two_petrovKudrinInitE_zero`.
* **Implicit exact solution, PDE verification, and nonlinear smooth existence**:
  `petrovKudrinTheta`, `petrovKudrinArg`, `SatisfiesPetrovKudrinImplicit`,
  `satisfiesPetrovKudrinImplicit_zero_iff_ic`, `petrovKudrinAxisE`,
  `satisfiesPetrovKudrinImplicit_rho_zero_iff`, `petrovKudrinWaveF`, `petrovKudrinWaveG`,
  `petrovKudrinJacA`, `petrovKudrinJacB`, `one_le_petrovKudrinJacA_zero_theta`,
  `one_le_petrovKudrinJac_det_zero_theta`, `satisfiesPetrovKudrin_of_implicit`,
  `satisfiesPetrovKudrin_linearWave`, `petrovKudrin_benchmark_nondegeneracy`,
  `contDiffAt_petrovKudrinWaveFG`, `exists_smooth_petrovKudrin_solution_nhds_init`,
  `petrovKudrin_nonlinear_benchmark_witness`.

## Source correspondence

* `Eskin_PINN_2023.tex`, Section 4.3 (lines 768–806):
  * `\label{eq75}`: `petrovKudrinResidual₁`, `petrovKudrinResidual₂`, `SatisfiesPetrovKudrin`,
    `satisfiesPetrovKudrin_of_implicit`, `exists_smooth_petrovKudrin_solution_nhds_init`,
    `petrovKudrin_nonlinear_benchmark_witness`.
  * `\label{eq76}`: `SatisfiesPetrovKudrinIC`, `existsUnique_petrovKudrinInitE`,
    `petrovKudrinInitE`, `contDiff_petrovKudrinInitE`, `hasDerivAt_petrovKudrinInitE_zero`,
    `hasDerivAt_deriv_petrovKudrinInitE_zero`, `iteratedDeriv_two_petrovKudrinInitE_zero`.
  * `\label{eq77}`: `petrovKudrinTheta`, `petrovKudrinArg`, `SatisfiesPetrovKudrinImplicit`,
    `satisfiesPetrovKudrinImplicit_zero_iff_ic`, `petrovKudrinAxisE`,
    `satisfiesPetrovKudrinImplicit_rho_zero_iff`, `petrovKudrinWaveF`, `petrovKudrinWaveG`,
    `petrovKudrinJacA`, `petrovKudrinJacB`, `one_le_petrovKudrinJacA_zero_theta`,
    `one_le_petrovKudrinJac_det_zero_theta`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_02282

open Filter Set
open scoped ContDiff Topology

/-! ### 1. Petrov–Kudrin PDE System and Implicit Initial Profile -/

section PDESystem

/-- First Petrov–Kudrin cylindrical PDE residual `E_ρ - ε₁^(-1/2) H_τ`. -/
noncomputable def petrovKudrinResidual₁ (ε₁ : ℝ) (E H : ℝ → ℝ → ℝ) (τ ρ : ℝ) : ℝ :=
  deriv (E τ) ρ - (Real.sqrt ε₁)⁻¹ * deriv (fun s ↦ H s ρ) τ

/-- Definitional expansion of `petrovKudrinResidual₁`. -/
theorem petrovKudrinResidual₁_def (ε₁ : ℝ) (E H : ℝ → ℝ → ℝ) (τ ρ : ℝ) :
    petrovKudrinResidual₁ ε₁ E H τ ρ =
      deriv (E τ) ρ - (Real.sqrt ε₁)⁻¹ * deriv (fun s ↦ H s ρ) τ := by rfl

/-- Second Petrov–Kudrin cylindrical PDE residual `H_ρ + ρ⁻¹ H - ε₁^(1/2) exp(α E) E_τ`. -/
noncomputable def petrovKudrinResidual₂ (α ε₁ : ℝ) (E H : ℝ → ℝ → ℝ) (τ ρ : ℝ) : ℝ :=
  deriv (H τ) ρ + ρ⁻¹ * H τ ρ - Real.sqrt ε₁ * Real.exp (α * E τ ρ) * deriv (fun s ↦ E s ρ) τ

/-- Definitional expansion of `petrovKudrinResidual₂`. -/
theorem petrovKudrinResidual₂_def (α ε₁ : ℝ) (E H : ℝ → ℝ → ℝ) (τ ρ : ℝ) :
    petrovKudrinResidual₂ α ε₁ E H τ ρ = deriv (H τ) ρ + ρ⁻¹ * H τ ρ -
      Real.sqrt ε₁ * Real.exp (α * E τ ρ) * deriv (fun s ↦ E s ρ) τ := by rfl

/-- Pointwise satisfaction of the Petrov–Kudrin cylindrical PDE system at `(τ, ρ)`. -/
def SatisfiesPetrovKudrin (α ε₁ : ℝ) (E H : ℝ → ℝ → ℝ) (τ ρ : ℝ) : Prop :=
  petrovKudrinResidual₁ ε₁ E H τ ρ = 0 ∧ petrovKudrinResidual₂ α ε₁ E H τ ρ = 0

/-- Definitional expansion of `SatisfiesPetrovKudrin`. -/
theorem satisfiesPetrovKudrin_def (α ε₁ : ℝ) (E H : ℝ → ℝ → ℝ) (τ ρ : ℝ) :
    SatisfiesPetrovKudrin α ε₁ E H τ ρ =
      (petrovKudrinResidual₁ ε₁ E H τ ρ = 0 ∧ petrovKudrinResidual₂ α ε₁ E H τ ρ = 0) := by rfl

/-- Pointwise equivalence for `SatisfiesPetrovKudrin`. -/
@[simp, grind =]
theorem satisfiesPetrovKudrin_iff (α ε₁ : ℝ) (E H : ℝ → ℝ → ℝ) (τ ρ : ℝ) :
    SatisfiesPetrovKudrin α ε₁ E H τ ρ ↔
      petrovKudrinResidual₁ ε₁ E H τ ρ = 0 ∧ petrovKudrinResidual₂ α ε₁ E H τ ρ = 0 := by
  exact Iff.rfl

/-- Pointwise satisfaction of the Petrov–Kudrin implicit initial conditions at radius `ρ`. -/
def SatisfiesPetrovKudrinIC (α : ℝ) (E H : ℝ → ℝ → ℝ) (ρ : ℝ) : Prop :=
  E 0 ρ = (1 + ρ ^ 2 * Real.exp (α * E 0 ρ)) ^ (-(3 / 2 : ℝ)) ∧ H 0 ρ = 0

/-- Definitional expansion of `SatisfiesPetrovKudrinIC`. -/
theorem satisfiesPetrovKudrinIC_def (α : ℝ) (E H : ℝ → ℝ → ℝ) (ρ : ℝ) :
    SatisfiesPetrovKudrinIC α E H ρ =
      (E 0 ρ = (1 + ρ ^ 2 * Real.exp (α * E 0 ρ)) ^ (-(3 / 2 : ℝ)) ∧ H 0 ρ = 0) := by rfl

/-- Pointwise equivalence for `SatisfiesPetrovKudrinIC`. -/
@[simp, grind =]
theorem satisfiesPetrovKudrinIC_iff (α : ℝ) (E H : ℝ → ℝ → ℝ) (ρ : ℝ) :
    SatisfiesPetrovKudrinIC α E H ρ ↔
      E 0 ρ = (1 + ρ ^ 2 * Real.exp (α * E 0 ρ)) ^ (-(3 / 2 : ℝ)) ∧ H 0 ρ = 0 := by
  exact Iff.rfl

end PDESystem

section InitProfile

private lemma one_le_initBase (α ρ e : ℝ) : 1 ≤ 1 + ρ ^ 2 * Real.exp (α * e) :=
  le_add_of_nonneg_right (mul_nonneg (sq_nonneg ρ) (Real.exp_pos _).le)

private lemma zero_lt_initBase (α ρ e : ℝ) : 0 < 1 + ρ ^ 2 * Real.exp (α * e) :=
  lt_of_lt_of_le zero_lt_one (one_le_initBase α ρ e)

/-- Existence and uniqueness of the implicit Petrov–Kudrin initial profile `E(0, ρ)` solving
`e = (1 + ρ^2 exp(α e))^(-3/2)` for every `α ≥ 0` and `ρ : ℝ`. -/
theorem existsUnique_petrovKudrinInitE {α : ℝ} (hα : 0 ≤ α) (ρ : ℝ) :
    ∃! e : ℝ, e = (1 + ρ ^ 2 * Real.exp (α * e)) ^ (-(3 / 2 : ℝ)) := by
  let g : ℝ → ℝ := fun e ↦ e - (1 + ρ ^ 2 * Real.exp (α * e)) ^ (-(3 / 2 : ℝ))
  have hg_cont : Continuous g := continuous_id.sub ((continuous_const.add
    (continuous_const.mul (continuous_const.mul continuous_id).rexp)).rpow_const fun e ↦
      Or.inl (zero_lt_initBase α ρ e).ne')
  have hg0 : g 0 ≤ 0 := by
    have hpos := Real.rpow_pos_of_pos (zero_lt_initBase α ρ 0) (-(3 / 2 : ℝ)); dsimp [g]; linarith
  have hg1 : 0 ≤ g 1 := by
    have hle : (1 + ρ ^ 2 * Real.exp (α * 1)) ^ (-(3 / 2 : ℝ)) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (one_le_initBase α ρ 1) (by norm_num)
    dsimp [g]; linarith
  obtain ⟨e₀, _, he₀⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    hg_cont.continuousOn ⟨hg0, hg1⟩
  have hg_strictMono : StrictMono g := fun e₁ e₂ he ↦ by
    have hexp : Real.exp (α * e₁) ≤ Real.exp (α * e₂) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left he.le hα)
    have hbase : 1 + ρ ^ 2 * Real.exp (α * e₁) ≤ 1 + ρ ^ 2 * Real.exp (α * e₂) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hexp (sq_nonneg ρ)) 1
    have hrpow := Real.rpow_le_rpow_of_nonpos (zero_lt_initBase α ρ e₁) hbase
      (show -(3 / 2 : ℝ) ≤ 0 by norm_num)
    dsimp [g]; linarith
  exact ⟨e₀, sub_eq_zero.mp he₀, fun e he ↦
    hg_strictMono.injective (by rw [he₀]; exact sub_eq_zero.mpr he)⟩

/-- Canonical real solution `E(0, ρ)` to the implicit Petrov–Kudrin initial profile equation. -/
noncomputable def petrovKudrinInitE (α ρ : ℝ) : ℝ :=
  Classical.epsilon fun e : ℝ ↦ e = (1 + ρ ^ 2 * Real.exp (α * e)) ^ (-(3 / 2 : ℝ))

/-- Definitional expansion of `petrovKudrinInitE`. -/
theorem petrovKudrinInitE_def (α ρ : ℝ) : petrovKudrinInitE α ρ =
    Classical.epsilon fun e : ℝ ↦ e = (1 + ρ ^ 2 * Real.exp (α * e)) ^ (-(3 / 2 : ℝ)) := by rfl

/-- Fixed-point equation satisfied by `petrovKudrinInitE α ρ` for `α ≥ 0`. -/
theorem petrovKudrinInitE_spec {α : ℝ} (hα : 0 ≤ α) (ρ : ℝ) : petrovKudrinInitE α ρ =
    (1 + ρ ^ 2 * Real.exp (α * petrovKudrinInitE α ρ)) ^ (-(3 / 2 : ℝ)) :=
  Classical.epsilon_spec (existsUnique_petrovKudrinInitE hα ρ).exists

/-- Uniqueness characterization: for `α ≥ 0`, any solution `e` of the initial profile equation
equals `petrovKudrinInitE α ρ`. -/
theorem petrovKudrinInitE_eq_of_eq {α : ℝ} (hα : 0 ≤ α) {ρ e : ℝ}
    (he : e = (1 + ρ ^ 2 * Real.exp (α * e)) ^ (-(3 / 2 : ℝ))) : petrovKudrinInitE α ρ = e :=
  (existsUnique_petrovKudrinInitE hα ρ).unique (petrovKudrinInitE_spec hα ρ) he

/-- Symmetry-axis value `petrovKudrinInitE α 0 = 1` for every `α : ℝ`. -/
@[simp, grind =]
theorem petrovKudrinInitE_zero (α : ℝ) : petrovKudrinInitE α 0 = 1 := by
  have hpred : (fun e : ℝ ↦ e = (1 + (0 : ℝ) ^ 2 * Real.exp (α * e)) ^ (-(3 / 2 : ℝ))) =
      fun e : ℝ ↦ e = 1 := by ext e; simp
  rw [petrovKudrinInitE_def, hpred]; exact Classical.epsilon_spec (p := fun e : ℝ ↦ e = 1) ⟨1, rfl⟩

/-- Strict positivity `0 < petrovKudrinInitE α ρ` for `α ≥ 0`. -/
theorem petrovKudrinInitE_pos {α : ℝ} (hα : 0 ≤ α) (ρ : ℝ) : 0 < petrovKudrinInitE α ρ := by
  rw [petrovKudrinInitE_spec hα ρ]; exact Real.rpow_pos_of_pos (zero_lt_initBase α ρ _) _

/-- Upper bound `petrovKudrinInitE α ρ ≤ 1` for `α ≥ 0`. -/
theorem petrovKudrinInitE_le_one {α : ℝ} (hα : 0 ≤ α) (ρ : ℝ) : petrovKudrinInitE α ρ ≤ 1 := by
  rw [petrovKudrinInitE_spec hα ρ]
  simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (one_le_initBase α ρ _) (by norm_num)

/-- Even radial symmetry `petrovKudrinInitE α (-ρ) = petrovKudrinInitE α ρ`. -/
@[simp, grind =]
theorem petrovKudrinInitE_even (α ρ : ℝ) : petrovKudrinInitE α (-ρ) = petrovKudrinInitE α ρ := by
  simp only [petrovKudrinInitE_def, neg_sq]

/-- Strict radial decay of `petrovKudrinInitE α` on `[0, ∞)` for `α ≥ 0`. -/
theorem petrovKudrinInitE_strictAntiOn_nonneg {α : ℝ} (hα : 0 ≤ α) :
    StrictAntiOn (petrovKudrinInitE α) (Set.Ici 0) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt; by_contra! hle
  have hsq : ρ₁ ^ 2 < ρ₂ ^ 2 := by nlinarith [Set.mem_Ici.mp hρ₁, Set.mem_Ici.mp hρ₂]
  have hexp : Real.exp (α * petrovKudrinInitE α ρ₁) ≤ Real.exp (α * petrovKudrinInitE α ρ₂) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hα)
  have hprod : ρ₁ ^ 2 * Real.exp (α * petrovKudrinInitE α ρ₁) <
      ρ₂ ^ 2 * Real.exp (α * petrovKudrinInitE α ρ₂) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hexp (sq_nonneg ρ₁))
      (mul_lt_mul_of_pos_right hsq (Real.exp_pos _))
  have hrpow := Real.rpow_lt_rpow_of_neg (zero_lt_initBase α ρ₁ _)
    (add_lt_add_right hprod 1) (show -(3 / 2 : ℝ) < 0 by norm_num)
  rw [← petrovKudrinInitE_spec hα ρ₁, ← petrovKudrinInitE_spec hα ρ₂] at hrpow; linarith

/-- Radial monotonicity: `petrovKudrinInitE α` is antitone on `[0, ∞)` for `α ≥ 0`. -/
theorem petrovKudrinInitE_antitoneOn_nonneg {α : ℝ} (hα : 0 ≤ α) :
    AntitoneOn (petrovKudrinInitE α) (Set.Ici 0) :=
  (petrovKudrinInitE_strictAntiOn_nonneg hα).antitoneOn

private lemma isInvertible_real_of_apply_one_ne_zero {L : ℝ →L[ℝ] ℝ} (hL : L 1 ≠ 0) :
    L.IsInvertible := by
  refine ⟨{ toFun := fun x ↦ L 1 * x, invFun := fun x ↦ (L 1)⁻¹ * x
            map_add' := mul_add (L 1), map_smul' := fun r x ↦ by simp [smul_eq_mul]; ring
            left_inv := inv_mul_cancel_left₀ hL, right_inv := mul_inv_cancel_left₀ hL
            continuous_toFun := continuous_const.mul continuous_id
            continuous_invFun := continuous_const.mul continuous_id }, ?_⟩
  ext; change L 1 * 1 = L 1; rw [mul_one]

/-- Infinite smoothness (`ContDiff ℝ ∞`) of the implicit initial profile `petrovKudrinInitE α`
for every `α ≥ 0`. -/
theorem contDiff_petrovKudrinInitE {α : ℝ} (hα : 0 ≤ α) :
    ContDiff ℝ ∞ (petrovKudrinInitE α) := by
  rw [contDiff_iff_contDiffAt]; intro ρ₀
  let e₀ := petrovKudrinInitE α ρ₀
  let F : ℝ × ℝ → ℝ := fun p ↦ p.2 - (1 + p.1 ^ 2 * Real.exp (α * p.2)) ^ (-(3 / 2 : ℝ))
  have hF_cd : ContDiff ℝ ∞ F := contDiff_snd.sub <| contDiffOn_univ.mp <|
    ContDiffOn.rpow_const_of_ne ((contDiff_const.add
      ((contDiff_fst.pow 2).mul (contDiff_const.mul contDiff_snd).exp)).contDiffOn)
      fun p _ ↦ (zero_lt_initBase α p.1 p.2).ne'
  have hb_deriv : HasFDerivAt (fun p : ℝ × ℝ ↦ 1 + p.1 ^ 2 * Real.exp (α * p.2))
      ((2 * ρ₀ * Real.exp (α * e₀)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (α * ρ₀ ^ 2 * Real.exp (α * e₀)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (ρ₀, e₀) := by
    have hfst2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2)
        ((2 * ρ₀) • ContinuousLinearMap.fst ℝ ℝ ℝ) (ρ₀, e₀) := by
      simpa using (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (ρ₀, e₀))).pow 2
    have hexp : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.exp (α * p.2))
        ((Real.exp (α * e₀) * α) • ContinuousLinearMap.snd ℝ ℝ ℝ) (ρ₀, e₀) := by
      simpa [smul_smul, mul_comm] using
        ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (ρ₀, e₀))).const_mul α).exp
    convert (hasFDerivAt_const (1 : ℝ) (ρ₀, e₀)).add (hfst2.mul hexp) using 1
    exact ContinuousLinearMap.ext fun p ↦ by simp [smul_eq_mul]; ring
  have hF_deriv : HasFDerivAt F
      (ContinuousLinearMap.snd ℝ ℝ ℝ -
        ((-(3 / 2 : ℝ)) * (1 + ρ₀ ^ 2 * Real.exp (α * e₀)) ^ (-(3 / 2 : ℝ) - 1)) •
          ((2 * ρ₀ * Real.exp (α * e₀)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (α * ρ₀ ^ 2 * Real.exp (α * e₀)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (ρ₀, e₀) :=
    hasFDerivAt_snd.sub (hb_deriv.rpow_const (Or.inl (zero_lt_initBase α ρ₀ e₀).ne'))
  have hinv : (fderiv ℝ F (ρ₀, e₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    refine isInvertible_real_of_apply_one_ne_zero ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hF_deriv.fderiv]
    have h1 := Real.rpow_pos_of_pos (zero_lt_initBase α ρ₀ e₀) (-(3 / 2 : ℝ) - 1)
    have hpos : 0 ≤ (3 / 2 : ℝ) * (1 + ρ₀ ^ 2 * Real.exp (α * e₀)) ^ (-(3 / 2 : ℝ) - 1) *
        (α * ρ₀ ^ 2 * Real.exp (α * e₀)) := by positivity
    have hval : (ContinuousLinearMap.snd ℝ ℝ ℝ -
        ((-(3 / 2 : ℝ)) * (1 + ρ₀ ^ 2 * Real.exp (α * e₀)) ^ (-(3 / 2 : ℝ) - 1)) •
          ((2 * ρ₀ * Real.exp (α * e₀)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (α * ρ₀ ^ 2 * Real.exp (α * e₀)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 1) =
        1 + (3 / 2 : ℝ) * (1 + ρ₀ ^ 2 * Real.exp (α * e₀)) ^ (-(3 / 2 : ℝ) - 1) *
          (α * ρ₀ ^ 2 * Real.exp (α * e₀)) := by simp [smul_eq_mul]
    rw [hval]; linarith
  have hcd_at := hF_cd.contDiffAt (x := (ρ₀, e₀))
  let ψ := hcd_at.implicitFunction (by simp) hinv
  have hev : (fun ρ ↦ petrovKudrinInitE α ρ) =ᶠ[𝓝 ρ₀] ψ := by
    filter_upwards [hcd_at.eventually_apply_implicitFunction (by simp) hinv] with ρ hρ
    change ψ ρ - (1 + ρ ^ 2 * Real.exp (α * ψ ρ)) ^ (-(3 / 2 : ℝ)) =
      e₀ - (1 + ρ₀ ^ 2 * Real.exp (α * e₀)) ^ (-(3 / 2 : ℝ)) at hρ
    rw [sub_eq_zero.mpr (petrovKudrinInitE_spec hα ρ₀)] at hρ
    exact petrovKudrinInitE_eq_of_eq hα (sub_eq_zero.mp hρ)
  exact (hcd_at.contDiffAt_implicitFunction (by simp) hinv).congr_of_eventuallyEq hev

private lemma deriv_petrovKudrinInitE_eq_mul {α : ℝ} (hα : 0 ≤ α) (ρ : ℝ) :
    deriv (petrovKudrinInitE α) ρ = ρ * (-(3 / 2 : ℝ) *
      (1 + ρ ^ 2 * Real.exp (α * petrovKudrinInitE α ρ)) ^ (-(3 / 2 : ℝ) - 1) *
      (2 + ρ * α * deriv (petrovKudrinInitE α) ρ) * Real.exp (α * petrovKudrinInitE α ρ)) := by
  have hE_has : HasDerivAt (petrovKudrinInitE α) (deriv (petrovKudrinInitE α) ρ) ρ :=
    ((contDiff_petrovKudrinInitE hα).differentiable (by simp) ρ).hasDerivAt
  have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * ρ) ρ := by
    simpa [Nat.cast_ofNat] using (hasDerivAt_id ρ).fun_pow 2
  have hbase : HasDerivAt (fun r ↦ 1 + r ^ 2 * Real.exp (α * petrovKudrinInitE α r))
      ((2 * ρ + ρ ^ 2 * α * deriv (petrovKudrinInitE α) ρ) *
        Real.exp (α * petrovKudrinInitE α ρ)) ρ := by
    convert (hasDerivAt_const ρ (1 : ℝ)).add (hsq.mul (hE_has.const_mul α).exp) using 1; ring
  have hrhs := hbase.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl (zero_lt_initBase α ρ _).ne')
  have heq : (fun r ↦ (1 + r ^ 2 * Real.exp (α * petrovKudrinInitE α r)) ^ (-(3 / 2 : ℝ))) =
      petrovKudrinInitE α := (funext (petrovKudrinInitE_spec hα)).symm
  have hderiv_eq : deriv (petrovKudrinInitE α) ρ =
      (2 * ρ + ρ ^ 2 * α * deriv (petrovKudrinInitE α) ρ) *
        Real.exp (α * petrovKudrinInitE α ρ) * -(3 / 2 : ℝ) *
        (1 + ρ ^ 2 * Real.exp (α * petrovKudrinInitE α ρ)) ^ (-(3 / 2 : ℝ) - 1) := by
    simpa only [heq] using hrhs.deriv
  conv_lhs => rw [hderiv_eq]
  ring

/-- Vanishing first radial derivative of `petrovKudrinInitE α` on the symmetry axis `ρ = 0` for
`α ≥ 0`. -/
theorem hasDerivAt_petrovKudrinInitE_zero {α : ℝ} (hα : 0 ≤ α) :
    HasDerivAt (petrovKudrinInitE α) 0 0 := by
  have h0 : deriv (petrovKudrinInitE α) 0 = 0 := by
    rw [deriv_petrovKudrinInitE_eq_mul hα 0, zero_mul]
  simpa [h0] using ((contDiff_petrovKudrinInitE hα).differentiable (by simp) 0).hasDerivAt

/-- Value `deriv (petrovKudrinInitE α) 0 = 0` for `α ≥ 0`. -/
@[simp, grind =]
theorem deriv_petrovKudrinInitE_zero {α : ℝ} (hα : 0 ≤ α) : deriv (petrovKudrinInitE α) 0 = 0 :=
  (hasDerivAt_petrovKudrinInitE_zero hα).deriv

/-- Second radial derivative `E_{ρρ}(0, 0) = -3 exp α` of `petrovKudrinInitE α` at `ρ = 0` for
`α ≥ 0`. -/
theorem hasDerivAt_deriv_petrovKudrinInitE_zero {α : ℝ} (hα : 0 ≤ α) :
    HasDerivAt (deriv (petrovKudrinInitE α)) (-3 * Real.exp α) 0 := by
  let W : ℝ → ℝ := fun ρ ↦ -(3 / 2 : ℝ) *
    (1 + ρ ^ 2 * Real.exp (α * petrovKudrinInitE α ρ)) ^ (-(3 / 2 : ℝ) - 1) *
    (2 + ρ * α * deriv (petrovKudrinInitE α) ρ) * Real.exp (α * petrovKudrinInitE α ρ)
  have hE_diff : DifferentiableAt ℝ (petrovKudrinInitE α) 0 :=
    (contDiff_petrovKudrinInitE hα).differentiable (by simp) 0
  have hE'_diff : DifferentiableAt ℝ (deriv (petrovKudrinInitE α)) 0 :=
    ((contDiff_petrovKudrinInitE hα).of_le (by simp) |>.differentiable_deriv_two) 0
  have hW_diff : DifferentiableAt ℝ W 0 := by
    have hbase : DifferentiableAt ℝ
        (fun ρ ↦ 1 + ρ ^ 2 * Real.exp (α * petrovKudrinInitE α ρ)) 0 :=
      (differentiableAt_const _).add ((differentiableAt_id.pow 2).mul ((hE_diff.const_mul α).exp))
    have hrpow := hbase.rpow_const (p := -(3 / 2 : ℝ) - 1) (Or.inl (zero_lt_initBase α 0 _).ne')
    have hfac : DifferentiableAt ℝ (fun ρ ↦ 2 + ρ * α * deriv (petrovKudrinInitE α) ρ) 0 :=
      (differentiableAt_const _).add ((differentiableAt_id.mul_const α).mul hE'_diff)
    exact ((hrpow.const_mul _).mul hfac).mul ((hE_diff.const_mul α).exp)
  have hprod := (hasDerivAt_id 0).mul hW_diff.hasDerivAt
  have hW0 : 1 * W 0 + 0 * deriv W 0 = -3 * Real.exp α := by
    dsimp [W]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero,
      petrovKudrinInitE_zero, mul_one, Real.one_rpow]
    ring
  rw [funext (deriv_petrovKudrinInitE_eq_mul hα), ← hW0]; exact hprod

/-- Second iterated derivative `iteratedDeriv 2 (petrovKudrinInitE α) 0 = -3 * Real.exp α` for
`α ≥ 0`. -/
@[simp, grind =]
theorem iteratedDeriv_two_petrovKudrinInitE_zero {α : ℝ} (hα : 0 ≤ α) :
    iteratedDeriv 2 (petrovKudrinInitE α) 0 = -3 * Real.exp α := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_petrovKudrinInitE_zero hα).deriv

end InitProfile

/-! ### 2. Exact Implicit Solution, PDE Verification, and Local Smooth Existence -/

section ImplicitSolution

/-- Nonlinear characteristic phase variable `θ(τ, ρ) := τ + α ρ H(τ, ρ) / (2 √ε₁)`. -/
noncomputable def petrovKudrinTheta (α ε₁ : ℝ) (H : ℝ → ℝ → ℝ) (τ ρ : ℝ) : ℝ :=
  τ + α * ρ * H τ ρ / (2 * Real.sqrt ε₁)

/-- Definitional expansion of `petrovKudrinTheta`. -/
theorem petrovKudrinTheta_def (α ε₁ : ℝ) (H : ℝ → ℝ → ℝ) (τ ρ : ℝ) :
    petrovKudrinTheta α ε₁ H τ ρ = τ + α * ρ * H τ ρ / (2 * Real.sqrt ε₁) := by rfl

/-- Complex argument `(1 - i θ)^2 + ρ^2 exp(α e)` inside the `-3/2` complex power of the implicit
wave representation. -/
noncomputable def petrovKudrinArg (α e θ ρ : ℝ) : ℂ :=
  ((1 : ℂ) - Complex.I * (θ : ℂ)) ^ 2 + ((ρ ^ 2 * Real.exp (α * e) : ℝ) : ℂ)

/-- Definitional expansion of `petrovKudrinArg`. -/
theorem petrovKudrinArg_def (α e θ ρ : ℝ) : petrovKudrinArg α e θ ρ =
    ((1 : ℂ) - Complex.I * (θ : ℂ)) ^ 2 + ((ρ ^ 2 * Real.exp (α * e) : ℝ) : ℂ) := by rfl

/-- Pointwise satisfaction of the implicit Petrov–Kudrin wave formulas at `(τ, ρ)`. -/
def SatisfiesPetrovKudrinImplicit (α ε₁ : ℝ) (E H : ℝ → ℝ → ℝ) (τ ρ : ℝ) : Prop :=
  let θ := petrovKudrinTheta α ε₁ H τ ρ
  let z := petrovKudrinArg α (E τ ρ) θ ρ
  E τ ρ = (z ^ (-(3 / 2 : ℂ)) * ((1 : ℂ) - Complex.I * (θ : ℂ))).re ∧
    H τ ρ = Real.sqrt ε₁ * ρ * Real.exp (α * E τ ρ) * (Complex.I * z ^ (-(3 / 2 : ℂ))).re

/-- Definitional expansion of `SatisfiesPetrovKudrinImplicit`. -/
theorem satisfiesPetrovKudrinImplicit_def (α ε₁ : ℝ) (E H : ℝ → ℝ → ℝ) (τ ρ : ℝ) :
    SatisfiesPetrovKudrinImplicit α ε₁ E H τ ρ =
      (let θ := petrovKudrinTheta α ε₁ H τ ρ; let z := petrovKudrinArg α (E τ ρ) θ ρ
      E τ ρ = (z ^ (-(3 / 2 : ℂ)) * ((1 : ℂ) - Complex.I * (θ : ℂ))).re ∧
        H τ ρ = Real.sqrt ε₁ * ρ * Real.exp (α * E τ ρ) *
          (Complex.I * z ^ (-(3 / 2 : ℂ))).re) := by rfl

/-- Pointwise equivalence for `SatisfiesPetrovKudrinImplicit`. -/
@[simp, grind =]
theorem satisfiesPetrovKudrinImplicit_iff (α ε₁ : ℝ) (E H : ℝ → ℝ → ℝ) (τ ρ : ℝ) :
    SatisfiesPetrovKudrinImplicit α ε₁ E H τ ρ ↔
      let θ := petrovKudrinTheta α ε₁ H τ ρ; let z := petrovKudrinArg α (E τ ρ) θ ρ
      E τ ρ = (z ^ (-(3 / 2 : ℂ)) * ((1 : ℂ) - Complex.I * (θ : ℂ))).re ∧
        H τ ρ = Real.sqrt ε₁ * ρ * Real.exp (α * E τ ρ) *
          (Complex.I * z ^ (-(3 / 2 : ℂ))).re := by exact Iff.rfl

/-- At `τ = 0` with `H 0 ρ = 0`, the implicit wave system reduces identically to the implicit
initial condition `SatisfiesPetrovKudrinIC`. -/
theorem satisfiesPetrovKudrinImplicit_zero_iff_ic {α ε₁ : ℝ} {E H : ℝ → ℝ → ℝ} {ρ : ℝ}
    (hH0 : H 0 ρ = 0) :
    SatisfiesPetrovKudrinImplicit α ε₁ E H 0 ρ ↔ SatisfiesPetrovKudrinIC α E H ρ := by
  have hθ : petrovKudrinTheta α ε₁ H 0 ρ = 0 := by simp [petrovKudrinTheta_def, hH0]
  have hz : petrovKudrinArg α (E 0 ρ) (petrovKudrinTheta α ε₁ H 0 ρ) ρ =
      ((1 + ρ ^ 2 * Real.exp (α * E 0 ρ) : ℝ) : ℂ) := by
    rw [petrovKudrinArg_def, hθ]; push_cast; ring
  have hcpow_real : (petrovKudrinArg α (E 0 ρ) (petrovKudrinTheta α ε₁ H 0 ρ) ρ) ^ (-(3 / 2 : ℂ)) =
      (((1 + ρ ^ 2 * Real.exp (α * E 0 ρ)) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [hz, show (-(3 / 2 : ℂ)) = ((-(3 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (zero_lt_initBase α ρ (E 0 ρ)).le]
  rw [satisfiesPetrovKudrinImplicit_iff, satisfiesPetrovKudrinIC_iff]; dsimp only
  rw [hcpow_real, hθ, hH0]
  simp only [Complex.ofReal_zero, mul_zero, sub_zero, mul_one, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, eq_self, and_true]

/-- Closed-form axial electric field `E(τ, 0) = (1 - τ^2) / (1 + τ^2)^2` along `ρ = 0`. -/
noncomputable def petrovKudrinAxisE (τ : ℝ) : ℝ := (1 - τ ^ 2) / (1 + τ ^ 2) ^ 2

/-- Definitional expansion of `petrovKudrinAxisE`. -/
theorem petrovKudrinAxisE_def (τ : ℝ) : petrovKudrinAxisE τ = (1 - τ ^ 2) / (1 + τ ^ 2) ^ 2 := by
  rfl

/-- Initial axis value `petrovKudrinAxisE 0 = 1`. -/
@[simp, grind =]
theorem petrovKudrinAxisE_zero : petrovKudrinAxisE 0 = 1 := by simp [petrovKudrinAxisE_def]

private lemma cpow_neg_three_halves_sq_one_sub_re (τ : ℝ) :
    ((((1 : ℂ) - Complex.I * (τ : ℂ)) ^ 2) ^ (-(3 / 2 : ℂ)) *
      ((1 : ℂ) - Complex.I * (τ : ℂ))).re = (1 - τ ^ 2) / (1 + τ ^ 2) ^ 2 := by
  let w : ℂ := (1 : ℂ) - Complex.I * (τ : ℂ)
  have hw_re : 0 < w.re := by simp [w]
  have hw_ne : w ≠ 0 := fun hw0 ↦ by have hre := congrArg Complex.re hw0; simp [w] at hre
  have harg1 : -(Real.pi / 2) < w.arg := Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hw_re)
  have harg2 : w.arg ≤ Real.pi / 2 := (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hw_re)).le
  have hcpow_sq : (w ^ (2 : ℕ)) ^ (-(3 / 2 : ℂ)) = w ^ (-3 : ℂ) := by
    rw [show (-3 : ℂ) = (2 : ℕ) * (-(3 / 2 : ℂ)) by norm_num,
      Complex.cpow_nat_mul' (by push_cast; linarith) (by push_cast; linarith)]
  have hmul_pow : w ^ (-3 : ℂ) * w = (w ^ 2)⁻¹ := by
    rw [show w ^ (-3 : ℂ) * w = w ^ ((-3 : ℂ) + 1) by
      rw [Complex.cpow_add _ _ hw_ne, Complex.cpow_one],
      show (-3 : ℂ) + 1 = -(2 : ℕ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast]
  have hden : w ^ 2 = ((1 - τ ^ 2 : ℝ) : ℂ) + (-2 * τ : ℝ) * Complex.I := by
    dsimp [w]; apply Complex.ext <;> simp [pow_two]; ring
  have hsum : (1 - τ ^ 2) ^ 2 + (-2 * τ) ^ 2 = (1 + τ ^ 2) ^ 2 := by ring
  rw [show ((1 : ℂ) - Complex.I * (τ : ℂ)) = w from rfl, hcpow_sq, hmul_pow, hden,
    Complex.inv_re, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one, zero_add]
  rw [← pow_two, ← pow_two, hsum]

/-- Closed form on the symmetry axis `ρ = 0` for the implicit Petrov–Kudrin wave formulas:
`E(τ, 0) = (1 - τ^2) / (1 + τ^2)^2` and `H(τ, 0) = 0`. -/
theorem satisfiesPetrovKudrinImplicit_rho_zero_iff (α ε₁ : ℝ) (E H : ℝ → ℝ → ℝ) (τ : ℝ) :
    SatisfiesPetrovKudrinImplicit α ε₁ E H τ 0 ↔ E τ 0 = petrovKudrinAxisE τ ∧ H τ 0 = 0 := by
  have hθ : petrovKudrinTheta α ε₁ H τ 0 = τ := by simp [petrovKudrinTheta_def]
  have hz : ∀ e, petrovKudrinArg α e (petrovKudrinTheta α ε₁ H τ 0) 0 =
      ((1 : ℂ) - Complex.I * (τ : ℂ)) ^ 2 := fun _ ↦ by simp [petrovKudrinArg_def, hθ]
  rw [satisfiesPetrovKudrinImplicit_iff]; dsimp only
  rw [hz (E τ 0), hθ, cpow_neg_three_halves_sq_one_sub_re τ]; simp [petrovKudrinAxisE_def]

/-- Vanishing first temporal derivative of `petrovKudrinAxisE` at `τ = 0`. -/
theorem hasDerivAt_petrovKudrinAxisE_zero : HasDerivAt petrovKudrinAxisE 0 0 := by
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 :=
    ((hasDerivAt_id' (0 : ℝ)).fun_pow 2).congr_deriv (by norm_num)
  exact (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hsq).fun_div
    (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add hsq).fun_pow 2) (by norm_num)).congr_deriv
      (by norm_num)

/-- Value `deriv petrovKudrinAxisE 0 = 0`. -/
@[simp, grind =]
theorem deriv_petrovKudrinAxisE_zero : deriv petrovKudrinAxisE 0 = 0 :=
  hasDerivAt_petrovKudrinAxisE_zero.deriv

/-- Second temporal derivative `E_{ττ}(0, 0) = -6` of the exact symmetry-axis electric field. -/
theorem hasDerivAt_deriv_petrovKudrinAxisE_zero : HasDerivAt (deriv petrovKudrinAxisE) (-6) 0 := by
  have hderiv_eq :
      deriv petrovKudrinAxisE = fun t : ℝ ↦ (-2 * t * (3 - t ^ 2)) / (1 + t ^ 2) ^ 3 := by
    ext t; have hden_ne : 1 + t ^ 2 ≠ 0 := by positivity
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t :=
      ((hasDerivAt_id' t).fun_pow 2).congr_deriv (by push_cast; ring)
    have hnum : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_sub hsq).congr_deriv (by ring)
    have hden : HasDerivAt (fun s : ℝ ↦ (1 + s ^ 2) ^ 2) (4 * t * (1 + t ^ 2)) t :=
      (((hasDerivAt_const t (1 : ℝ)).fun_add hsq).fun_pow 2).congr_deriv (by push_cast; ring)
    change deriv (fun s : ℝ ↦ (1 - s ^ 2) / (1 + s ^ 2) ^ 2) t = _
    rw [(hnum.fun_div hden (pow_ne_zero 2 hden_ne)).deriv]; field_simp [hden_ne]; ring
  rw [hderiv_eq]
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 :=
    ((hasDerivAt_id' (0 : ℝ)).fun_pow 2).congr_deriv (by norm_num)
  have hnum : HasDerivAt (fun t : ℝ ↦ -2 * t * (3 - t ^ 2)) (-6) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).const_mul (-2)).fun_mul
      ((hasDerivAt_const (0 : ℝ) (3 : ℝ)).fun_sub hsq)).congr_deriv (by norm_num)
  exact (hnum.fun_div (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add hsq).fun_pow 3)
    (by norm_num)).congr_deriv (by norm_num)

/-- Second iterated derivative `iteratedDeriv 2 petrovKudrinAxisE 0 = -6`. -/
@[simp, grind =]
theorem iteratedDeriv_two_petrovKudrinAxisE_zero : iteratedDeriv 2 petrovKudrinAxisE 0 = -6 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hasDerivAt_deriv_petrovKudrinAxisE_zero.deriv

/-- Auxiliary cylindrical wave component `F(θ, ξ) := Re((1 - i θ) ((1 - i θ)^2 + ξ^2)^(-3/2))`. -/
noncomputable def petrovKudrinWaveF (θ ξ : ℝ) : ℝ :=
  ((((1 : ℂ) - Complex.I * (θ : ℂ)) ^ 2 + ((ξ ^ 2 : ℝ) : ℂ)) ^ (-(3 / 2 : ℂ)) *
    ((1 : ℂ) - Complex.I * (θ : ℂ))).re

/-- Definitional expansion of `petrovKudrinWaveF`. -/
theorem petrovKudrinWaveF_def (θ ξ : ℝ) : petrovKudrinWaveF θ ξ =
    ((((1 : ℂ) - Complex.I * (θ : ℂ)) ^ 2 + ((ξ ^ 2 : ℝ) : ℂ)) ^ (-(3 / 2 : ℂ)) *
      ((1 : ℂ) - Complex.I * (θ : ℂ))).re := by rfl

/-- Auxiliary cylindrical wave component `G(θ, ξ) := ξ Re(i ((1 - i θ)^2 + ξ^2)^(-3/2))`. -/
noncomputable def petrovKudrinWaveG (θ ξ : ℝ) : ℝ :=
  ξ * (Complex.I * (((1 : ℂ) - Complex.I * (θ : ℂ)) ^ 2 + ((ξ ^ 2 : ℝ) : ℂ)) ^ (-(3 / 2 : ℂ))).re

/-- Definitional expansion of `petrovKudrinWaveG`. -/
theorem petrovKudrinWaveG_def (θ ξ : ℝ) : petrovKudrinWaveG θ ξ =
    ξ * (Complex.I * (((1 : ℂ) - Complex.I * (θ : ℂ)) ^ 2 + ((ξ ^ 2 : ℝ) : ℂ)) ^
      (-(3 / 2 : ℂ))).re := by rfl

private lemma cpow_neg_three_halves_sub_one (z : ℂ) (hz : z ≠ 0) :
    z ^ (-(3 / 2 : ℂ) - 1) = z ^ (-(3 / 2 : ℂ)) / z := by
  rw [Complex.cpow_sub _ _ hz, Complex.cpow_one]

private lemma petrovKudrinWave_zeta_hasDerivAt_theta (θ₀ ξ : ℝ)
    (hz : ((1 : ℂ) - Complex.I * (θ₀ : ℂ)) ^ 2 + ((ξ ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane) :
    HasDerivAt (fun θ : ℝ ↦
        (((1 : ℂ) - Complex.I * (θ : ℂ)) ^ 2 + ((ξ ^ 2 : ℝ) : ℂ)) ^ (-(3 / 2 : ℂ)))
      (3 * Complex.I * ((1 : ℂ) - Complex.I * (θ₀ : ℂ)) *
        ((((1 : ℂ) - Complex.I * (θ₀ : ℂ)) ^ 2 + ((ξ ^ 2 : ℝ) : ℂ)) ^ (-(3 / 2 : ℂ) - 1))) θ₀ := by
  let w : ℝ → ℂ := fun θ ↦ (1 : ℂ) - Complex.I * (θ : ℂ)
  let Z : ℝ → ℂ := fun θ ↦ w θ ^ 2 + ((ξ ^ 2 : ℝ) : ℂ)
  have hw : HasDerivAt w (-Complex.I) θ₀ := ((hasDerivAt_const θ₀ (1 : ℂ)).fun_sub
    ((hasDerivAt_id' θ₀).ofReal_comp.const_mul Complex.I)).congr_deriv (by simp)
  have hZ : HasDerivAt Z (-2 * Complex.I * w θ₀) θ₀ :=
    ((hw.fun_pow 2).fun_add (hasDerivAt_const θ₀ (((ξ ^ 2 : ℝ) : ℂ)))).congr_deriv
      (by push_cast; ring)
  change HasDerivAt ((fun z : ℂ ↦ z ^ (-(3 / 2 : ℂ))) ∘ Z) _ θ₀
  exact ((Complex.hasStrictDerivAt_cpow_const (c := -(3 / 2 : ℂ)) hz).hasDerivAt.scomp θ₀
    hZ).congr_deriv (by simp only [smul_eq_mul]; dsimp [Z, w]; ring)

private lemma petrovKudrinWave_zeta_hasDerivAt_xi (θ ξ₀ : ℝ)
    (hz : ((1 : ℂ) - Complex.I * (θ : ℂ)) ^ 2 + ((ξ₀ ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane) :
    HasDerivAt (fun ξ : ℝ ↦
        (((1 : ℂ) - Complex.I * (θ : ℂ)) ^ 2 + ((ξ ^ 2 : ℝ) : ℂ)) ^ (-(3 / 2 : ℂ)))
      (-3 * (ξ₀ : ℂ) *
        ((((1 : ℂ) - Complex.I * (θ : ℂ)) ^ 2 + ((ξ₀ ^ 2 : ℝ) : ℂ)) ^ (-(3 / 2 : ℂ) - 1))) ξ₀ := by
  let Z : ℝ → ℂ := fun ξ ↦ ((1 : ℂ) - Complex.I * (θ : ℂ)) ^ 2 + ((ξ ^ 2 : ℝ) : ℂ)
  have hsq : HasDerivAt (fun ξ : ℝ ↦ ((ξ ^ 2 : ℝ) : ℂ)) ((2 * ξ₀ : ℝ) : ℂ) ξ₀ :=
    (((hasDerivAt_id' ξ₀).fun_pow 2).congr_deriv (by push_cast; ring)).ofReal_comp
  have hZ : HasDerivAt Z (2 * (ξ₀ : ℂ)) ξ₀ :=
    ((hasDerivAt_const ξ₀ (((1 : ℂ) - Complex.I * (θ : ℂ)) ^ 2)).fun_add hsq).congr_deriv
      (by push_cast; ring)
  change HasDerivAt ((fun z : ℂ ↦ z ^ (-(3 / 2 : ℂ))) ∘ Z) _ ξ₀
  exact ((Complex.hasStrictDerivAt_cpow_const (c := -(3 / 2 : ℂ)) hz).hasDerivAt.scomp ξ₀
    hZ).congr_deriv (by simp only [smul_eq_mul]; ring)

private lemma hasDerivAt_re_of_real {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ (f t).re) f'.re x :=
  (Complex.reCLM.hasFDerivAt.comp x hf.hasFDerivAt).hasDerivAt.congr_deriv (by simp)

/-- Partial derivatives of `petrovKudrinWaveF` in `θ` and `ξ` whenever
`z = (1 - i θ)^2 + ξ^2 ∈ Complex.slitPlane`. -/
theorem hasDerivAt_petrovKudrinWaveF {θ ξ : ℝ}
    (hz : ((1 : ℂ) - Complex.I * (θ : ℂ)) ^ 2 + ((ξ ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane) :
    HasDerivAt (fun t ↦ petrovKudrinWaveF t ξ)
      (Complex.I * (((1 : ℂ) - Complex.I * (θ : ℂ)) ^ 2 + ((ξ ^ 2 : ℝ) : ℂ)) ^ (-(3 / 2 : ℂ) - 1) *
        (2 * ((1 : ℂ) - Complex.I * (θ : ℂ)) ^ 2 - ((ξ ^ 2 : ℝ) : ℂ))).re θ ∧
      HasDerivAt (fun s ↦ petrovKudrinWaveF θ s)
        (-3 * (ξ : ℂ) * (((1 : ℂ) - Complex.I * (θ : ℂ)) ^ 2 + ((ξ ^ 2 : ℝ) : ℂ)) ^
          (-(3 / 2 : ℂ) - 1) * ((1 : ℂ) - Complex.I * (θ : ℂ))).re ξ := by
  let w : ℝ → ℂ := fun t ↦ (1 : ℂ) - Complex.I * (t : ℂ)
  let Z : ℂ := w θ ^ 2 + ((ξ ^ 2 : ℝ) : ℂ)
  have hZne : Z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hw_θ : HasDerivAt w (-Complex.I) θ := ((hasDerivAt_const θ (1 : ℂ)).fun_sub
    ((hasDerivAt_id' θ).ofReal_comp.const_mul Complex.I)).congr_deriv (by simp)
  have hF_θ : HasDerivAt (fun t ↦ petrovKudrinWaveF t ξ)
      ((3 * Complex.I * w θ * Z ^ (-(3 / 2 : ℂ) - 1)) * w θ +
        Z ^ (-(3 / 2 : ℂ)) * (-Complex.I)).re θ :=
    hasDerivAt_re_of_real ((petrovKudrinWave_zeta_hasDerivAt_theta θ ξ hz).fun_mul hw_θ)
  have hpow : Z ^ (-(3 / 2 : ℂ)) = Z ^ (-(3 / 2 : ℂ) - 1) * Z := by
    rw [cpow_neg_three_halves_sub_one Z hZne, div_mul_cancel₀ _ hZne]
  have halg_θ : (3 * Complex.I * w θ * Z ^ (-(3 / 2 : ℂ) - 1)) * w θ +
      Z ^ (-(3 / 2 : ℂ)) * (-Complex.I) =
      Complex.I * Z ^ (-(3 / 2 : ℂ) - 1) * (2 * w θ ^ 2 - ((ξ ^ 2 : ℝ) : ℂ)) := by
    rw [hpow]; dsimp [Z]; ring
  rw [halg_θ] at hF_θ
  exact ⟨hF_θ,
    hasDerivAt_re_of_real ((petrovKudrinWave_zeta_hasDerivAt_xi θ ξ hz).mul_const (w θ))⟩

/-- Partial derivatives of `petrovKudrinWaveG` in `θ` and `ξ` whenever
`z = (1 - i θ)^2 + ξ^2 ∈ Complex.slitPlane`. -/
theorem hasDerivAt_petrovKudrinWaveG {θ ξ : ℝ}
    (hz : ((1 : ℂ) - Complex.I * (θ : ℂ)) ^ 2 + ((ξ ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane) :
    HasDerivAt (fun t ↦ petrovKudrinWaveG t ξ)
      (-3 * (ξ : ℂ) * (((1 : ℂ) - Complex.I * (θ : ℂ)) ^ 2 + ((ξ ^ 2 : ℝ) : ℂ)) ^
        (-(3 / 2 : ℂ) - 1) * ((1 : ℂ) - Complex.I * (θ : ℂ))).re θ ∧
      HasDerivAt (fun s ↦ petrovKudrinWaveG θ s)
        (Complex.I * (((1 : ℂ) - Complex.I * (θ : ℂ)) ^ 2 + ((ξ ^ 2 : ℝ) : ℂ)) ^ (-(3 / 2 : ℂ)) +
          (ξ : ℂ) * (-3 * Complex.I * (ξ : ℂ) * (((1 : ℂ) - Complex.I * (θ : ℂ)) ^ 2 +
            ((ξ ^ 2 : ℝ) : ℂ)) ^ (-(3 / 2 : ℂ) - 1))).re ξ := by
  let Z : ℂ := ((1 : ℂ) - Complex.I * (θ : ℂ)) ^ 2 + ((ξ ^ 2 : ℝ) : ℂ)
  have hG_θ_c := (hasDerivAt_re_of_real
    ((petrovKudrinWave_zeta_hasDerivAt_theta θ ξ hz).const_mul Complex.I)).const_mul ξ
  have hG_θ : HasDerivAt (fun t ↦ petrovKudrinWaveG t ξ)
      (-3 * (ξ : ℂ) * Z ^ (-(3 / 2 : ℂ) - 1) * ((1 : ℂ) - Complex.I * (θ : ℂ))).re θ := by
    refine hG_θ_c.congr_deriv ?_
    rw [← Complex.re_ofReal_mul]; congr 1
    calc (ξ : ℂ) * (Complex.I * (3 * Complex.I * ((1 : ℂ) - Complex.I * (θ : ℂ)) *
          Z ^ (-(3 / 2 : ℂ) - 1)))
        = 3 * (Complex.I * Complex.I) * (ξ : ℂ) * Z ^ (-(3 / 2 : ℂ) - 1) *
            ((1 : ℂ) - Complex.I * (θ : ℂ)) := by ring
      _ = -3 * (ξ : ℂ) * Z ^ (-(3 / 2 : ℂ) - 1) * ((1 : ℂ) - Complex.I * (θ : ℂ)) := by
            rw [Complex.I_mul_I]; ring
  have hG_ξ_r := (hasDerivAt_id' ξ).fun_mul (hasDerivAt_re_of_real
    ((petrovKudrinWave_zeta_hasDerivAt_xi θ ξ hz).const_mul Complex.I))
  refine ⟨hG_θ, hG_ξ_r.congr_deriv ?_⟩
  rw [one_mul, ← Complex.re_ofReal_mul, ← Complex.add_re]; congr 2; ring

/-- First cylindrical-wave identity `∂_ξ F(θ, ξ) = ∂_θ G(θ, ξ)` for `petrovKudrinWaveF` and
`petrovKudrinWaveG`. -/
theorem deriv_petrovKudrinWaveF_xi_eq_deriv_waveG_theta {θ ξ : ℝ}
    (hz : ((1 : ℂ) - Complex.I * (θ : ℂ)) ^ 2 + ((ξ ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane) :
    deriv (fun s ↦ petrovKudrinWaveF θ s) ξ = deriv (fun t ↦ petrovKudrinWaveG t ξ) θ := by
  rw [(hasDerivAt_petrovKudrinWaveF hz).2.deriv, (hasDerivAt_petrovKudrinWaveG hz).1.deriv]

/-- Second cylindrical-wave identity `∂_ξ G(θ, ξ) + ξ⁻¹ G(θ, ξ) = ∂_θ F(θ, ξ)` whenever `ξ ≠ 0`
and `z ∈ Complex.slitPlane`. -/
theorem deriv_petrovKudrinWaveG_xi_add_inv_mul_eq_deriv_waveF_theta {θ ξ : ℝ} (hξ : ξ ≠ 0)
    (hz : ((1 : ℂ) - Complex.I * (θ : ℂ)) ^ 2 + ((ξ ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane) :
    deriv (fun s ↦ petrovKudrinWaveG θ s) ξ + ξ⁻¹ * petrovKudrinWaveG θ ξ =
      deriv (fun t ↦ petrovKudrinWaveF t ξ) θ := by
  let w : ℂ := (1 : ℂ) - Complex.I * (θ : ℂ); let Z : ℂ := w ^ 2 + ((ξ ^ 2 : ℝ) : ℂ)
  have hZne : Z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hinv : ξ⁻¹ * (ξ * (Complex.I * Z ^ (-(3 / 2 : ℂ))).re) =
      (Complex.I * Z ^ (-(3 / 2 : ℂ))).re := inv_mul_cancel_left₀ hξ _
  rw [(hasDerivAt_petrovKudrinWaveG hz).2.deriv, (hasDerivAt_petrovKudrinWaveF hz).1.deriv,
    petrovKudrinWaveG_def, hinv, ← Complex.add_re]
  have hpow : Z ^ (-(3 / 2 : ℂ)) = Z ^ (-(3 / 2 : ℂ) - 1) * Z := by
    rw [cpow_neg_three_halves_sub_one Z hZne, div_mul_cancel₀ _ hZne]
  congr 1; rw [hpow]; dsimp [Z]; push_cast; ring

/-- Diagonal characteristic Jacobian entry `A(α, θ, ξ) := 1 - (α / 2) ξ ∂_ξ F(θ, ξ)`. -/
noncomputable def petrovKudrinJacA (α θ ξ : ℝ) : ℝ :=
  1 - (α / 2) * ξ * deriv (fun s ↦ petrovKudrinWaveF θ s) ξ

/-- Definitional expansion of `petrovKudrinJacA`. -/
theorem petrovKudrinJacA_def (α θ ξ : ℝ) :
    petrovKudrinJacA α θ ξ = 1 - (α / 2) * ξ * deriv (fun s ↦ petrovKudrinWaveF θ s) ξ := by rfl

/-- Off-diagonal characteristic Jacobian entry `B(α, θ, ξ) := -(α / 2) ξ ∂_θ F(θ, ξ)`. -/
noncomputable def petrovKudrinJacB (α θ ξ : ℝ) : ℝ :=
  -(α / 2) * ξ * deriv (fun t ↦ petrovKudrinWaveF t ξ) θ

/-- Definitional expansion of `petrovKudrinJacB`. -/
theorem petrovKudrinJacB_def (α θ ξ : ℝ) :
    petrovKudrinJacB α θ ξ = -(α / 2) * ξ * deriv (fun t ↦ petrovKudrinWaveF t ξ) θ := by rfl

/-- Value of `petrovKudrinJacA` in the linear limit `α = 0`. -/
@[simp, grind =]
theorem petrovKudrinJacA_zero_left (θ ξ : ℝ) : petrovKudrinJacA 0 θ ξ = 1 := by
  simp [petrovKudrinJacA_def]

/-- Value of `petrovKudrinJacB` in the linear limit `α = 0`. -/
@[simp, grind =]
theorem petrovKudrinJacB_zero_left (θ ξ : ℝ) : petrovKudrinJacB 0 θ ξ = 0 := by
  simp [petrovKudrinJacB_def]

/-- Value of `petrovKudrinJacA` on the symmetry axis `ξ = 0`. -/
@[simp, grind =]
theorem petrovKudrinJacA_zero_right (α θ : ℝ) : petrovKudrinJacA α θ 0 = 1 := by
  simp [petrovKudrinJacA_def]

/-- Value of `petrovKudrinJacB` on the symmetry axis `ξ = 0`. -/
@[simp, grind =]
theorem petrovKudrinJacB_zero_right (α θ : ℝ) : petrovKudrinJacB α θ 0 = 0 := by
  simp [petrovKudrinJacB_def]

private lemma zero_theta_arg_eq (ξ : ℝ) :
    ((1 : ℂ) - Complex.I * ((0 : ℝ) : ℂ)) ^ 2 + ((ξ ^ 2 : ℝ) : ℂ) = ((1 + ξ ^ 2 : ℝ) : ℂ) := by
  push_cast; ring

private lemma zero_theta_arg_mem_slitPlane (ξ : ℝ) :
    ((1 : ℂ) - Complex.I * ((0 : ℝ) : ℂ)) ^ 2 + ((ξ ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane := by
  rw [zero_theta_arg_eq, Complex.ofReal_mem_slitPlane]; positivity

private lemma zero_theta_cpow_eq (ξ r : ℝ) :
    (((1 : ℂ) - Complex.I * ((0 : ℝ) : ℂ)) ^ 2 + ((ξ ^ 2 : ℝ) : ℂ)) ^ (r : ℂ) =
      (((1 + ξ ^ 2) ^ r : ℝ) : ℂ) := by
  rw [zero_theta_arg_eq, ← Complex.ofReal_cpow (by positivity)]

/-- Initial-phase evaluation `petrovKudrinWaveF 0 ξ = (1 + ξ^2)^(-3/2)`. -/
@[simp, grind =]
theorem petrovKudrinWaveF_zero_left (ξ : ℝ) :
    petrovKudrinWaveF 0 ξ = (1 + ξ ^ 2) ^ (-(3 / 2 : ℝ)) := by
  rw [petrovKudrinWaveF_def, show (-(3 / 2 : ℂ)) = ((-(3 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
    zero_theta_cpow_eq]; simp

/-- Initial-phase evaluation `petrovKudrinWaveG 0 ξ = 0`. -/
@[simp, grind =]
theorem petrovKudrinWaveG_zero_left (ξ : ℝ) : petrovKudrinWaveG 0 ξ = 0 := by
  rw [petrovKudrinWaveG_def, show (-(3 / 2 : ℂ)) = ((-(3 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
    zero_theta_cpow_eq]; simp

/-- Vanishing phase partial derivative `∂_θ F(0, ξ) = 0`. -/
@[simp]
theorem deriv_petrovKudrinWaveF_theta_zero (ξ : ℝ) :
    deriv (fun t ↦ petrovKudrinWaveF t ξ) 0 = 0 := by
  rw [(hasDerivAt_petrovKudrinWaveF (zero_theta_arg_mem_slitPlane ξ)).1.deriv,
    show (-(3 / 2 : ℂ) - 1) = ((-(3 / 2 : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring,
    zero_theta_cpow_eq]; simp [pow_two]

/-- Radial partial derivative `∂_ξ F(0, ξ) = -3 ξ (1 + ξ^2)^(-5/2)` at `θ = 0`. -/
theorem deriv_petrovKudrinWaveF_xi_zero_left (ξ : ℝ) :
    deriv (fun s ↦ petrovKudrinWaveF 0 s) ξ = -3 * ξ * (1 + ξ ^ 2) ^ (-(3 / 2 : ℝ) - 1) := by
  rw [(hasDerivAt_petrovKudrinWaveF (zero_theta_arg_mem_slitPlane ξ)).2.deriv,
    show (-(3 / 2 : ℂ) - 1) = ((-(3 / 2 : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring,
    zero_theta_cpow_eq]; simp

/-- Vanishing radial partial derivative `∂_ξ G(0, ξ) = 0` at `θ = 0`. -/
theorem deriv_petrovKudrinWaveG_xi_zero_left (ξ : ℝ) :
    deriv (fun s ↦ petrovKudrinWaveG 0 s) ξ = 0 := by simp [petrovKudrinWaveG_zero_left]

/-- Phase partial derivative `∂_θ G(0, ξ) = -3 ξ (1 + ξ^2)^(-5/2)` at `θ = 0`. -/
theorem deriv_petrovKudrinWaveG_theta_zero (ξ : ℝ) :
    deriv (fun t ↦ petrovKudrinWaveG t ξ) 0 = -3 * ξ * (1 + ξ ^ 2) ^ (-(3 / 2 : ℝ) - 1) := by
  rw [← deriv_petrovKudrinWaveF_xi_eq_deriv_waveG_theta (zero_theta_arg_mem_slitPlane ξ),
    deriv_petrovKudrinWaveF_xi_zero_left]

/-- Vanishing off-diagonal Jacobian entry `petrovKudrinJacB α 0 ξ = 0` at `θ = 0`. -/
@[simp, grind =]
theorem petrovKudrinJacB_zero_theta (α ξ : ℝ) : petrovKudrinJacB α 0 ξ = 0 := by
  simp [petrovKudrinJacB_def]

/-- Explicit formula for the diagonal Jacobian entry `petrovKudrinJacA α 0 ξ` at `θ = 0`. -/
theorem petrovKudrinJacA_zero_theta (α ξ : ℝ) :
    petrovKudrinJacA α 0 ξ = 1 + (3 / 2) * α * ξ ^ 2 * (1 + ξ ^ 2) ^ (-(3 / 2 : ℝ) - 1) := by
  rw [petrovKudrinJacA_def, deriv_petrovKudrinWaveF_xi_zero_left]; ring

/-- Uniform lower bound `1 ≤ petrovKudrinJacA α 0 ξ` at `θ = 0` for every `α ≥ 0`. -/
theorem one_le_petrovKudrinJacA_zero_theta {α : ℝ} (hα : 0 ≤ α) (ξ : ℝ) :
    1 ≤ petrovKudrinJacA α 0 ξ := by
  rw [petrovKudrinJacA_zero_theta]
  have hrpow : 0 < (1 + ξ ^ 2) ^ (-(3 / 2 : ℝ) - 1) := Real.rpow_pos_of_pos (by positivity) _
  linarith [show 0 ≤ (3 / 2) * α * ξ ^ 2 * (1 + ξ ^ 2) ^ (-(3 / 2 : ℝ) - 1) by positivity]

/-- Uniform lower bound `1 ≤ A^2 - B^2` on the characteristic Jacobian determinant at `θ = 0` for
every `α ≥ 0`. -/
theorem one_le_petrovKudrinJac_det_zero_theta {α : ℝ} (hα : 0 ≤ α) (ξ : ℝ) :
    1 ≤ petrovKudrinJacA α 0 ξ ^ 2 - petrovKudrinJacB α 0 ξ ^ 2 := by
  rw [petrovKudrinJacB_zero_theta]; nlinarith [one_le_petrovKudrinJacA_zero_theta hα ξ]

/-- Joint infinite smoothness (`ContDiffAt ℝ ∞`) of `petrovKudrinWaveF` and `petrovKudrinWaveG`
at every point `(θ, ξ)` in the slit-plane regularity domain. -/
theorem contDiffAt_petrovKudrinWaveFG {p : ℝ × ℝ}
    (hz : ((1 : ℂ) - Complex.I * (p.1 : ℂ)) ^ 2 + ((p.2 ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ petrovKudrinWaveF q.1 q.2) p ∧
      ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ petrovKudrinWaveG q.1 q.2) p := by
  let w : ℝ × ℝ → ℂ := fun q ↦ (1 : ℂ) - Complex.I * (q.1 : ℂ)
  let Z : ℝ × ℝ → ℂ := fun q ↦ w q ^ 2 + ((q.2 ^ 2 : ℝ) : ℂ)
  have hw : ContDiff ℝ ∞ w :=
    contDiff_const.sub (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst))
  have hZ : ContDiff ℝ ∞ Z := (hw.pow 2).add (Complex.ofRealCLM.contDiff.comp (contDiff_snd.pow 2))
  have hcpow : ContDiffAt ℝ ∞ (fun z : ℂ ↦ z ^ (-(3 / 2 : ℂ))) (Z p) :=
    ((analyticAt_id.cpow analyticAt_const hz).restrictScalars).contDiffAt
  have hζ : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ (Z q) ^ (-(3 / 2 : ℂ))) p := hcpow.comp p hZ.contDiffAt
  exact ⟨Complex.reCLM.contDiff.contDiffAt.comp p (hζ.mul hw.contDiffAt),
    contDiffAt_snd.mul (Complex.reCLM.contDiff.contDiffAt.comp p (contDiffAt_const.mul hζ))⟩

private lemma hasDerivAt_petrovKudrinWaveFG_comp {θ' ξ' t₀ : ℝ} {θ ξ : ℝ → ℝ}
    (hθ : HasDerivAt θ θ' t₀) (hξ : HasDerivAt ξ ξ' t₀)
    (hz : ((1 : ℂ) - Complex.I * (θ t₀ : ℂ)) ^ 2 + ((ξ t₀ ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane) :
    HasDerivAt (fun t ↦ petrovKudrinWaveF (θ t) (ξ t))
      (deriv (fun t ↦ petrovKudrinWaveF t (ξ t₀)) (θ t₀) * θ' +
        deriv (fun s ↦ petrovKudrinWaveF (θ t₀) s) (ξ t₀) * ξ') t₀ ∧
      HasDerivAt (fun t ↦ petrovKudrinWaveG (θ t) (ξ t))
        (deriv (fun t ↦ petrovKudrinWaveG t (ξ t₀)) (θ t₀) * θ' +
          deriv (fun s ↦ petrovKudrinWaveG (θ t₀) s) (ξ t₀) * ξ') t₀ := by
  let p₀ : ℝ × ℝ := (θ t₀, ξ t₀)
  obtain ⟨hFc, hGc⟩ := contDiffAt_petrovKudrinWaveFG (p := p₀) hz
  have hFd := hFc.differentiableAt (by simp); have hGd := hGc.differentiableAt (by simp)
  let L_F := fderiv ℝ (fun p : ℝ × ℝ ↦ petrovKudrinWaveF p.1 p.2) p₀
  let L_G := fderiv ℝ (fun p : ℝ × ℝ ↦ petrovKudrinWaveG p.1 p.2) p₀
  have hinl := hasFDerivAt_prodMk_left (𝕜 := ℝ) (θ t₀) (ξ t₀)
  have hinr := hasFDerivAt_prodMk_right (𝕜 := ℝ) (θ t₀) (ξ t₀)
  have hLF_inl : L_F (1, 0) = deriv (fun t ↦ petrovKudrinWaveF t (ξ t₀)) (θ t₀) :=
    ((hFd.hasFDerivAt.comp (θ t₀) hinl).hasDerivAt.congr_deriv (by simp; rfl)).deriv.symm
  have hLF_inr : L_F (0, 1) = deriv (fun s ↦ petrovKudrinWaveF (θ t₀) s) (ξ t₀) :=
    ((hFd.hasFDerivAt.comp (ξ t₀) hinr).hasDerivAt.congr_deriv (by simp; rfl)).deriv.symm
  have hLG_inl : L_G (1, 0) = deriv (fun t ↦ petrovKudrinWaveG t (ξ t₀)) (θ t₀) :=
    ((hGd.hasFDerivAt.comp (θ t₀) hinl).hasDerivAt.congr_deriv (by simp; rfl)).deriv.symm
  have hLG_inr : L_G (0, 1) = deriv (fun s ↦ petrovKudrinWaveG (θ t₀) s) (ξ t₀) :=
    ((hGd.hasFDerivAt.comp (ξ t₀) hinr).hasDerivAt.congr_deriv (by simp; rfl)).deriv.symm
  let Lθ := ContinuousLinearMap.toSpanSingleton ℝ θ'
  let Lξ := ContinuousLinearMap.toSpanSingleton ℝ ξ'
  have hpair : HasFDerivAt (fun t : ℝ ↦ (θ t, ξ t)) (Lθ.prod Lξ) t₀ :=
    hθ.hasFDerivAt.prodMk hξ.hasFDerivAt
  have hsplit : (Lθ.prod Lξ) 1 = θ' • ((1 : ℝ), (0 : ℝ)) + ξ' • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp [Lθ, Lξ]
  constructor
  · refine (hFd.hasFDerivAt.comp t₀ hpair).hasDerivAt.congr_deriv ?_
    change L_F ((Lθ.prod Lξ) 1) = _
    rw [hsplit, map_add, map_smul, map_smul, hLF_inl, hLF_inr]; simp [smul_eq_mul, mul_comm]
  · refine (hGd.hasFDerivAt.comp t₀ hpair).hasDerivAt.congr_deriv ?_
    change L_G ((Lθ.prod Lξ) 1) = _
    rw [hsplit, map_add, map_smul, map_smul, hLG_inl, hLG_inr]; simp [smul_eq_mul, mul_comm]

/-- Verification that any locally differentiable solution `(E, H)` of the implicit Petrov–Kudrin
wave formulas satisfies the nonlinear Petrov–Kudrin cylindrical PDE system at every off-axis point
`(τ₀, ρ₀)` (`ρ₀ ≠ 0`) in the slit-plane regularity region with non-degenerate characteristic
Jacobian `A^2 - B^2 ≠ 0`. -/
theorem satisfiesPetrovKudrin_of_implicit {α ε₁ τ₀ ρ₀ : ℝ} {E H : ℝ → ℝ → ℝ}
    (hε₁ : 0 < ε₁) (hρ₀ : ρ₀ ≠ 0)
    (hEτ : DifferentiableAt ℝ (fun t ↦ E t ρ₀) τ₀) (hEρ : DifferentiableAt ℝ (E τ₀) ρ₀)
    (hHτ : DifferentiableAt ℝ (fun t ↦ H t ρ₀) τ₀) (hHρ : DifferentiableAt ℝ (H τ₀) ρ₀)
    (himp_τ : ∀ᶠ t in 𝓝 τ₀, SatisfiesPetrovKudrinImplicit α ε₁ E H t ρ₀)
    (himp_ρ : ∀ᶠ r in 𝓝 ρ₀, SatisfiesPetrovKudrinImplicit α ε₁ E H τ₀ r)
    (hz : petrovKudrinArg α (E τ₀ ρ₀) (petrovKudrinTheta α ε₁ H τ₀ ρ₀) ρ₀ ∈ Complex.slitPlane)
    (hjac : petrovKudrinJacA α (petrovKudrinTheta α ε₁ H τ₀ ρ₀)
        (ρ₀ * Real.exp (α * E τ₀ ρ₀ / 2)) ^ 2 -
      petrovKudrinJacB α (petrovKudrinTheta α ε₁ H τ₀ ρ₀)
        (ρ₀ * Real.exp (α * E τ₀ ρ₀ / 2)) ^ 2 ≠ 0) :
    SatisfiesPetrovKudrin α ε₁ E H τ₀ ρ₀ := by
  let sε := Real.sqrt ε₁; have hsε_ne : sε ≠ 0 := (Real.sqrt_pos.mpr hε₁).ne'
  let θf : ℝ → ℝ → ℝ := petrovKudrinTheta α ε₁ H
  let ξf : ℝ → ℝ → ℝ := fun t r ↦ r * Real.exp (α * E t r / 2)
  let θ₀ := θf τ₀ ρ₀; let ξ₀ := ξf τ₀ ρ₀; let q₀ := Real.exp (α * E τ₀ ρ₀ / 2)
  have hq₀_ne : q₀ ≠ 0 := (Real.exp_pos _).ne'; have hξ₀_ne : ξ₀ ≠ 0 := mul_ne_zero hρ₀ hq₀_ne
  have hq₀_sq : q₀ ^ 2 = Real.exp (α * E τ₀ ρ₀) := by
    dsimp [q₀]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hξ_sq : ∀ t r, (ξf t r) ^ 2 = r ^ 2 * Real.exp (α * E t r) := fun t r ↦ by
    dsimp [ξf]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  have hz_wave : ((1 : ℂ) - Complex.I * (θ₀ : ℂ)) ^ 2 + ((ξ₀ ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane := by
    rw [hξ_sq]; exact hz
  have hFG_eq : ∀ {t r}, SatisfiesPetrovKudrinImplicit α ε₁ E H t r →
      E t r = petrovKudrinWaveF (θf t r) (ξf t r) ∧
        H t r = sε * Real.exp (α * E t r / 2) * petrovKudrinWaveG (θf t r) (ξf t r) := fun h ↦ by
    rcases (satisfiesPetrovKudrinImplicit_iff α ε₁ E H _ _).mp h with ⟨hE_eq, hH_eq⟩
    refine ⟨by rw [hE_eq, petrovKudrinWaveF_def, hξ_sq]; rfl, ?_⟩
    rw [hH_eq, petrovKudrinWaveG_def, hξ_sq]; dsimp [sε, ξf, petrovKudrinArg]
    rw [show Real.exp (α * E _ _) = Real.exp (α * E _ _ / 2) * Real.exp (α * E _ _ / 2) by
      rw [← Real.exp_add]; congr 1; ring]; ring
  let Eτ := deriv (fun t ↦ E t ρ₀) τ₀; let Eρ := deriv (E τ₀) ρ₀
  let Hτ := deriv (fun t ↦ H t ρ₀) τ₀; let Hρ := deriv (H τ₀) ρ₀
  let Fθ := deriv (fun t ↦ petrovKudrinWaveF t ξ₀) θ₀
  let Fξ := deriv (fun s ↦ petrovKudrinWaveF θ₀ s) ξ₀
  let G₀ := petrovKudrinWaveG θ₀ ξ₀; let A := petrovKudrinJacA α θ₀ ξ₀
  let B := petrovKudrinJacB α θ₀ ξ₀
  have hH₀ : H τ₀ ρ₀ = sε * q₀ * G₀ := (hFG_eq himp_τ.self_of_nhds).2
  have hGθ_eq : deriv (fun t ↦ petrovKudrinWaveG t ξ₀) θ₀ = Fξ :=
    (deriv_petrovKudrinWaveF_xi_eq_deriv_waveG_theta hz_wave).symm
  have hGξ_eq : deriv (fun s ↦ petrovKudrinWaveG θ₀ s) ξ₀ = Fθ - ξ₀⁻¹ * G₀ :=
    eq_sub_of_add_eq (deriv_petrovKudrinWaveG_xi_add_inv_mul_eq_deriv_waveF_theta hξ₀_ne hz_wave)
  let θτ := 1 + α * ρ₀ * Hτ / (2 * sε); let ξτ := (α / 2) * ξ₀ * Eτ
  have hθ_has_τ : HasDerivAt (fun t ↦ θf t ρ₀) θτ τ₀ := (hasDerivAt_id' τ₀).fun_add
    (((hHτ.hasDerivAt.const_mul (α * ρ₀)).div_const (2 * sε)).congr_deriv (by ring))
  have hq_has_τ : HasDerivAt (fun t ↦ Real.exp (α * E t ρ₀ / 2)) (q₀ * (α * Eτ / 2)) τ₀ :=
    ((hEτ.hasDerivAt.const_mul α).div_const 2).exp
  have hξ_has_τ : HasDerivAt (fun t ↦ ξf t ρ₀) ξτ τ₀ :=
    (hq_has_τ.const_mul ρ₀).congr_deriv (by dsimp [ξτ, ξ₀, ξf, q₀]; ring)
  obtain ⟨hF_comp_τ, hG_comp_τ⟩ := hasDerivAt_petrovKudrinWaveFG_comp hθ_has_τ hξ_has_τ hz_wave
  have hEτ_eq : Eτ = Fθ * θτ + Fξ * ξτ :=
    hEτ.hasDerivAt.unique (hF_comp_τ.congr_of_eventuallyEq (himp_τ.mono fun _ ht ↦ (hFG_eq ht).1))
  have hHτ_eq : Hτ = sε * q₀ * (α * Eτ / 2) * G₀ +
      sε * q₀ * (Fξ * θτ + (Fθ - ξ₀⁻¹ * G₀) * ξτ) := by
    dsimp only [Hτ]
    rw [hHτ.hasDerivAt.unique (((hq_has_τ.const_mul sε).fun_mul hG_comp_τ).congr_of_eventuallyEq
      (himp_τ.mono fun _ ht ↦ (hFG_eq ht).2))]
    change sε * (q₀ * (α * Eτ / 2)) * G₀ + sε * q₀ *
      (deriv (fun t ↦ petrovKudrinWaveG t ξ₀) θ₀ * θτ +
        deriv (fun s ↦ petrovKudrinWaveG θ₀ s) ξ₀ * ξτ) = _
    rw [hGθ_eq, hGξ_eq]; ring
  let θρ := α * (H τ₀ ρ₀ + ρ₀ * Hρ) / (2 * sε); let ξρ := q₀ + (α / 2) * ξ₀ * Eρ
  have hθ_has_ρ : HasDerivAt (θf τ₀) θρ ρ₀ := by
    have h1 : HasDerivAt (fun r ↦ α * r * H τ₀ r / (2 * sε)) θρ ρ₀ :=
      (((((hasDerivAt_id' ρ₀).fun_mul hHρ.hasDerivAt).const_mul α).div_const
        (2 * sε)).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by dsimp; ring)).congr_deriv
          (by dsimp [θρ]; ring)
    exact ((hasDerivAt_const ρ₀ τ₀).fun_add h1).congr_deriv (by ring)
  have hq_has_ρ : HasDerivAt (fun r ↦ Real.exp (α * E τ₀ r / 2)) (q₀ * (α * Eρ / 2)) ρ₀ :=
    ((hEρ.hasDerivAt.const_mul α).div_const 2).exp
  have hξ_has_ρ : HasDerivAt (ξf τ₀) ξρ ρ₀ :=
    ((hasDerivAt_id' ρ₀).fun_mul hq_has_ρ).congr_deriv (by dsimp [ξρ, ξ₀, ξf, q₀]; ring)
  obtain ⟨hF_comp_ρ, hG_comp_ρ⟩ := hasDerivAt_petrovKudrinWaveFG_comp hθ_has_ρ hξ_has_ρ hz_wave
  have hEρ_eq : Eρ = Fθ * θρ + Fξ * ξρ :=
    hEρ.hasDerivAt.unique (hF_comp_ρ.congr_of_eventuallyEq (himp_ρ.mono fun _ hr ↦ (hFG_eq hr).1))
  have hHρ_eq : Hρ = sε * q₀ * (α * Eρ / 2) * G₀ +
      sε * q₀ * (Fξ * θρ + (Fθ - ξ₀⁻¹ * G₀) * ξρ) := by
    dsimp only [Hρ]
    rw [hHρ.hasDerivAt.unique (((hq_has_ρ.const_mul sε).fun_mul hG_comp_ρ).congr_of_eventuallyEq
      (himp_ρ.mono fun _ hr ↦ (hFG_eq hr).2))]
    change sε * (q₀ * (α * Eρ / 2)) * G₀ + sε * q₀ *
      (deriv (fun t ↦ petrovKudrinWaveG t ξ₀) θ₀ * θρ +
        deriv (fun s ↦ petrovKudrinWaveG θ₀ s) ξ₀ * ξρ) = _
    rw [hGθ_eq, hGξ_eq]; ring
  have hξ₀_def : ξ₀ = ρ₀ * q₀ := rfl; have hξτ_def : ξτ = (α / 2) * ξ₀ * Eτ := rfl
  have hsys_τ1 : B * θτ + A * ξτ = 0 := by
    change (-(α / 2) * ξ₀ * Fθ) * θτ + (1 - (α / 2) * ξ₀ * Fξ) * ξτ = 0
    linear_combination hξτ_def + (α / 2) * ξ₀ * hEτ_eq
  have hHτ_simp : Hτ = sε * q₀ * (Fξ * θτ + Fθ * ξτ) := by
    have hcancel : ξ₀⁻¹ * G₀ * ξτ = (α * Eτ / 2) * G₀ := by rw [hξτ_def]; field_simp [hξ₀_ne]
    rw [hHτ_eq]; linear_combination -sε * q₀ * hcancel
  have hsys_τ2 : A * θτ + B * ξτ = 1 := by
    have hθτ_simp : θτ = 1 + (α / 2) * ξ₀ * (Fξ * θτ + Fθ * ξτ) := by
      have hθτ_def : θτ = 1 + α * ρ₀ * Hτ / (2 * sε) := rfl
      conv_lhs => rw [hθτ_def]
      rw [hHτ_simp, hξ₀_def]; field_simp [hsε_ne]
    change (1 - (α / 2) * ξ₀ * Fξ) * θτ + (-(α / 2) * ξ₀ * Fθ) * ξτ = 1
    linear_combination hθτ_simp
  have hξρ_def : ξρ = q₀ + (α / 2) * ξ₀ * Eρ := rfl
  have hsys_ρ1 : B * θρ + A * ξρ = q₀ := by
    change (-(α / 2) * ξ₀ * Fθ) * θρ + (1 - (α / 2) * ξ₀ * Fξ) * ξρ = q₀
    linear_combination hξρ_def + (α / 2) * ξ₀ * hEρ_eq
  have hHρ_plus : Hρ + ρ₀⁻¹ * H τ₀ ρ₀ = sε * q₀ * (Fξ * θρ + Fθ * ξρ) := by
    rw [hHρ_eq, hH₀, hξρ_def, hξ₀_def]; field_simp [hρ₀, hq₀_ne]; ring
  have hsys_ρ2 : A * θρ + B * ξρ = 0 := by
    have hθρ_simp : θρ = (α / 2) * ξ₀ * (Fξ * θρ + Fθ * ξρ) := by
      have hθρ_eq : θρ = α * ρ₀ * (Hρ + ρ₀⁻¹ * H τ₀ ρ₀) / (2 * sε) := by
        dsimp [θρ]; field_simp [hρ₀, hsε_ne]; ring
      conv_lhs => rw [hθρ_eq]
      rw [hHρ_plus, hξ₀_def]; field_simp [hsε_ne]
    change (1 - (α / 2) * ξ₀ * Fξ) * θρ + (-(α / 2) * ξ₀ * Fθ) * ξρ = 0
    linear_combination hθρ_simp
  have hθρ_rel : (A ^ 2 - B ^ 2) * θρ = -B * q₀ := by linear_combination A * hsys_ρ2 - B * hsys_ρ1
  have hξρ_rel : (A ^ 2 - B ^ 2) * ξρ = A * q₀ := by linear_combination A * hsys_ρ1 - B * hsys_ρ2
  have hθτ_rel : (A ^ 2 - B ^ 2) * θτ = A := by linear_combination A * hsys_τ2 - B * hsys_τ1
  have hξτ_rel : (A ^ 2 - B ^ 2) * ξτ = -B := by linear_combination A * hsys_τ1 - B * hsys_τ2
  rw [satisfiesPetrovKudrin_iff, petrovKudrinResidual₁_def, petrovKudrinResidual₂_def]
  change Eρ - sε⁻¹ * Hτ = 0 ∧ Hρ + ρ₀⁻¹ * H τ₀ ρ₀ - sε * Real.exp (α * E τ₀ ρ₀) * Eτ = 0
  refine ⟨(mul_eq_zero.mp ?_).resolve_left hjac, (mul_eq_zero.mp ?_).resolve_left hjac⟩
  · have hHτ_div : sε⁻¹ * Hτ = q₀ * (Fξ * θτ + Fθ * ξτ) := by rw [hHτ_simp]; field_simp [hsε_ne]
    rw [hEρ_eq, hHτ_div]
    linear_combination Fθ * hθρ_rel + Fξ * hξρ_rel - q₀ * Fξ * hθτ_rel - q₀ * Fθ * hξτ_rel
  · rw [hHρ_plus, hEτ_eq, ← hq₀_sq]
    linear_combination sε * q₀ * Fξ * hθρ_rel + sε * q₀ * Fθ * hξρ_rel -
      sε * q₀ ^ 2 * Fθ * hθτ_rel - sε * q₀ ^ 2 * Fξ * hξτ_rel

/-- Unconditional explicit linear-limit (`α = 0`) Petrov–Kudrin wave solution satisfying both the
implicit wave formulas everywhere and the Petrov–Kudrin PDE system at every off-axis point `(τ, ρ)`
in the slit-plane region. -/
theorem satisfiesPetrovKudrin_linearWave {ε₁ τ ρ : ℝ} (hε₁ : 0 < ε₁) (hρ : ρ ≠ 0)
    (hz : ((1 : ℂ) - Complex.I * (τ : ℂ)) ^ 2 + ((ρ ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane) :
    SatisfiesPetrovKudrinImplicit 0 ε₁ petrovKudrinWaveF
        (fun t r ↦ Real.sqrt ε₁ * petrovKudrinWaveG t r) τ ρ ∧
      SatisfiesPetrovKudrin 0 ε₁ petrovKudrinWaveF
        (fun t r ↦ Real.sqrt ε₁ * petrovKudrinWaveG t r) τ ρ := by
  let E₀ : ℝ → ℝ → ℝ := petrovKudrinWaveF
  let H₀ : ℝ → ℝ → ℝ := fun t r ↦ Real.sqrt ε₁ * petrovKudrinWaveG t r
  have himp_all : ∀ t r, SatisfiesPetrovKudrinImplicit 0 ε₁ E₀ H₀ t r := fun t r ↦ by
    rw [satisfiesPetrovKudrinImplicit_iff]; dsimp only
    rw [show petrovKudrinTheta 0 ε₁ H₀ t r = t by simp [petrovKudrinTheta_def],
      show petrovKudrinArg 0 (E₀ t r) t r =
        ((1 : ℂ) - Complex.I * (t : ℂ)) ^ 2 + ((r ^ 2 : ℝ) : ℂ) by simp [petrovKudrinArg_def]]
    refine ⟨rfl, ?_⟩; simp only [zero_mul, Real.exp_zero, mul_one, H₀, petrovKudrinWaveG_def]; ring
  obtain ⟨hFτ, hFρ⟩ := hasDerivAt_petrovKudrinWaveF hz
  obtain ⟨hGτ, hGρ⟩ := hasDerivAt_petrovKudrinWaveG hz
  exact ⟨himp_all τ ρ, satisfiesPetrovKudrin_of_implicit hε₁ hρ hFτ.differentiableAt
    hFρ.differentiableAt (hGτ.const_mul (Real.sqrt ε₁)).differentiableAt
    (hGρ.const_mul (Real.sqrt ε₁)).differentiableAt (Eventually.of_forall fun t ↦ himp_all t ρ)
    (Eventually.of_forall fun r ↦ himp_all τ r)
    (by simpa [petrovKudrinArg_def, petrovKudrinTheta_def] using hz) (by simp)⟩

/-- Linear wave PDE satisfaction at `(τ, ρ) = (1, 1)` for `ε₁ = 2` together with unit Jacobian
determinant `Δ = 1` at `(θ, ξ) = (0, 0)` for `α = 1`. -/
theorem petrovKudrin_benchmark_nondegeneracy :
    SatisfiesPetrovKudrin 0 2 petrovKudrinWaveF
        (fun t r ↦ Real.sqrt 2 * petrovKudrinWaveG t r) 1 1 ∧
      petrovKudrinJacA 1 0 0 ^ 2 - petrovKudrinJacB 1 0 0 ^ 2 = 1 := by
  refine ⟨(satisfiesPetrovKudrin_linearWave (by norm_num) one_ne_zero ?_).2, by simp⟩
  rw [Complex.mem_slitPlane_iff]; left; simp [pow_two]

private lemma isInvertible_fderiv_inr_of_partial_deriv
    {Φ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ} {u₀ : ℝ × ℝ} {e₀ h₀ A : ℝ} (hA : A ≠ 0)
    (hΦ : DifferentiableAt ℝ Φ (u₀, (e₀, h₀)))
    (he : HasDerivAt (fun e : ℝ ↦ Φ (u₀, (e, h₀))) (A, 0) e₀)
    (hh : HasDerivAt (fun h : ℝ ↦ Φ (u₀, (e₀, h))) (0, A) h₀) :
    (fderiv ℝ Φ (u₀, (e₀, h₀)) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)).IsInvertible := by
  let L := fderiv ℝ Φ (u₀, (e₀, h₀)) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)
  have hg : HasFDerivAt (fun y : ℝ × ℝ ↦ Φ (u₀, y)) L (e₀, h₀) :=
    hΦ.hasFDerivAt.comp (e₀, h₀) (hasFDerivAt_prodMk_right u₀ (e₀, h₀))
  have h10 : L (1, 0) = (A, 0) := by
    simpa using ((HasFDerivAt.comp (f := fun e : ℝ ↦ (e, h₀)) e₀ hg
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) e₀ h₀)).hasDerivAt).unique he
  have h01 : L (0, 1) = (0, A) := by
    simpa using ((HasFDerivAt.comp (f := fun h : ℝ ↦ (e₀, h)) h₀ hg
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) e₀ h₀)).hasDerivAt).unique hh
  let eqv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toFun := fun v ↦ A • v, invFun := fun v ↦ A⁻¹ • v, map_add' := smul_add A
      map_smul' := fun r v ↦ by simp [smul_smul, mul_comm]
      left_inv := inv_smul_smul₀ hA, right_inv := smul_inv_smul₀ hA
      continuous_toFun := continuous_id.const_smul A
      continuous_invFun := continuous_id.const_smul A⁻¹ }
  refine ⟨eqv, ContinuousLinearMap.ext fun v ↦ ?_⟩
  conv_rhs => rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp]
  rw [map_add, map_smul, map_smul, h10, h01]; ext <;> simp [eqv, mul_comm]

private lemma continuousAt_petrovKudrinJac_det (α : ℝ) {q₀ : ℝ × ℝ}
    (hz : ((1 : ℂ) - Complex.I * (q₀.1 : ℂ)) ^ 2 + ((q₀.2 ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane) :
    ContinuousAt
      (fun q : ℝ × ℝ ↦ petrovKudrinJacA α q.1 q.2 ^ 2 - petrovKudrinJacB α q.1 q.2 ^ 2) q₀ := by
  let F2 : ℝ × ℝ → ℝ := fun q ↦ petrovKudrinWaveF q.1 q.2
  have hFc : ContDiffAt ℝ ∞ F2 q₀ := (contDiffAt_petrovKudrinWaveFG hz).1
  have hfd_cont : ContinuousAt (fderiv ℝ F2) q₀ := hFc.continuousAt_fderiv (by simp)
  have hev_diff : ∀ᶠ q in 𝓝 q₀, DifferentiableAt ℝ F2 q :=
    ((hFc.of_le (m := 1) (by simp)).eventually (by simp)).mono fun _ hq ↦
      hq.differentiableAt one_ne_zero
  have hFθ_cont : ContinuousAt (fun q : ℝ × ℝ ↦ deriv (fun t ↦ petrovKudrinWaveF t q.2) q.1) q₀ :=
    ((((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.continuousAt).comp
      hfd_cont).congr <| hev_diff.mono fun q hq ↦
        ((hq.hasFDerivAt.comp q.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 q.2)).hasDerivAt
          |>.congr_deriv (by simp)).deriv.symm)
  have hFξ_cont : ContinuousAt (fun q : ℝ × ℝ ↦ deriv (fun s ↦ petrovKudrinWaveF q.1 s) q.2) q₀ :=
    ((((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.continuousAt).comp
      hfd_cont).congr <| hev_diff.mono fun q hq ↦
        ((hq.hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)).hasDerivAt
          |>.congr_deriv (by simp)).deriv.symm)
  exact ((continuousAt_const.sub ((continuousAt_const.mul continuousAt_snd).mul hFξ_cont)).pow 2)
    |>.sub (((continuousAt_const.mul continuousAt_snd).mul hFθ_cont).pow 2)

/-- Local smooth nonlinear existence and PDE satisfaction around `(0, ρ₀)` for every `α ≥ 0`,
`ε₁ > 0`, and off-axis radius `ρ₀ ≠ 0`: the two-dimensional implicit function theorem yields joint
`C^∞` fields `(E, H)` on a neighborhood of `(0, ρ₀)` matching the implicit initial data on `τ = 0`,
satisfying the implicit wave representation locally, and solving the nonlinear Petrov–Kudrin PDE
system at `(0, ρ₀)` and throughout a neighborhood of `(0, ρ₀)`. -/
theorem exists_smooth_petrovKudrin_solution_nhds_init {α ε₁ ρ₀ : ℝ}
    (hα : 0 ≤ α) (hε₁ : 0 < ε₁) (hρ₀ : ρ₀ ≠ 0) :
    ∃ E H : ℝ → ℝ → ℝ,
      ContDiffAt ℝ ∞ (Function.uncurry E) (0, ρ₀) ∧
      ContDiffAt ℝ ∞ (Function.uncurry H) (0, ρ₀) ∧
      SatisfiesPetrovKudrinIC α E H ρ₀ ∧ (∀ᶠ ρ in 𝓝 ρ₀, SatisfiesPetrovKudrinIC α E H ρ) ∧
      (∀ᶠ p in 𝓝 (0, ρ₀), SatisfiesPetrovKudrinImplicit α ε₁ E H p.1 p.2) ∧
      (∀ᶠ p in 𝓝 (0, ρ₀), SatisfiesPetrovKudrin α ε₁ E H p.1 p.2) ∧
      SatisfiesPetrovKudrin α ε₁ E H 0 ρ₀ := by
  let sε := Real.sqrt ε₁; have hsε_ne : sε ≠ 0 := (Real.sqrt_pos.mpr hε₁).ne'
  let e₀ := petrovKudrinInitE α ρ₀; let q₀ := Real.exp (α * e₀ / 2); let ξ₀ := ρ₀ * q₀
  let u₀ : ℝ × ℝ := (0, ρ₀); let p₀ : (ℝ × ℝ) × (ℝ × ℝ) := (u₀, (e₀, 0))
  let θ_map : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦ p.1.1 + α * p.1.2 * p.2.2 / (2 * sε)
  let q_map : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦ Real.exp (α * p.2.1 / 2)
  let ζ_map : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := fun p ↦ (θ_map p, p.1.2 * q_map p)
  let Φ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := fun p ↦
    (p.2.1 - petrovKudrinWaveF (ζ_map p).1 (ζ_map p).2,
      p.2.2 - sε * q_map p * petrovKudrinWaveG (ζ_map p).1 (ζ_map p).2)
  have hθ_cd : ContDiff ℝ ∞ θ_map := (contDiff_fst.comp contDiff_fst).add
    (((contDiff_const.mul (contDiff_snd.comp contDiff_fst)).mul
      (contDiff_snd.comp contDiff_snd)).div_const (2 * sε))
  have hq_cd : ContDiff ℝ ∞ q_map :=
    ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).div_const 2).exp
  have hζ_cd : ContDiff ℝ ∞ ζ_map := hθ_cd.prodMk ((contDiff_snd.comp contDiff_fst).mul hq_cd)
  have hζ_p₀ : ζ_map p₀ = (0, ξ₀) := by ext <;> simp [ζ_map, θ_map, q_map, p₀, u₀, ξ₀, q₀]
  obtain ⟨hF_cd, hG_cd⟩ := contDiffAt_petrovKudrinWaveFG (p := ζ_map p₀)
    (by rw [hζ_p₀]; exact zero_theta_arg_mem_slitPlane ξ₀)
  have hΦ_cd : ContDiffAt ℝ ∞ Φ p₀ :=
    ((contDiff_fst.comp contDiff_snd).contDiffAt.sub (hF_cd.comp p₀ hζ_cd.contDiffAt)).prodMk
      ((contDiff_snd.comp contDiff_snd).contDiffAt.sub
        ((contDiffAt_const.mul hq_cd.contDiffAt).mul (hG_cd.comp p₀ hζ_cd.contDiffAt)))
  let A := petrovKudrinJacA α 0 ξ₀
  have hA_ne : A ≠ 0 := by linarith [one_le_petrovKudrinJacA_zero_theta hα ξ₀]
  have he_deriv : HasDerivAt (fun e : ℝ ↦ Φ (u₀, (e, 0))) (A, 0) e₀ := by
    have hξ_e : HasDerivAt (fun e : ℝ ↦ ρ₀ * Real.exp (α * e / 2)) ((α / 2) * ξ₀) e₀ :=
      ((((hasDerivAt_id' e₀).const_mul α).div_const 2).exp.const_mul ρ₀).congr_deriv
        (by dsimp [ξ₀, q₀]; ring)
    obtain ⟨hF_e, _⟩ := hasDerivAt_petrovKudrinWaveFG_comp (hasDerivAt_const e₀ (0 : ℝ)) hξ_e
      (zero_theta_arg_mem_slitPlane ξ₀)
    have h1 : HasDerivAt (fun e : ℝ ↦ e - petrovKudrinWaveF 0 (ρ₀ * Real.exp (α * e / 2))) A e₀ :=
      ((hasDerivAt_id' e₀).fun_sub hF_e).congr_deriv (by dsimp [A, petrovKudrinJacA, ξ₀, q₀]; ring)
    exact (h1.prodMk (hasDerivAt_const e₀ (0 : ℝ))).congr_of_eventuallyEq
      (Eventually.of_forall fun e ↦ by ext <;> simp [Φ, ζ_map, θ_map, q_map, u₀])
  have hh_deriv : HasDerivAt (fun h : ℝ ↦ Φ (u₀, (e₀, h))) (0, A) 0 := by
    have hθ_h : HasDerivAt (fun h : ℝ ↦ α * ρ₀ * h / (2 * sε)) (α * ρ₀ / (2 * sε)) 0 :=
      (((hasDerivAt_id' (0 : ℝ)).const_mul (α * ρ₀)).div_const (2 * sε)).congr_deriv (by ring)
    have hθ_0 : α * ρ₀ * (0 : ℝ) / (2 * sε) = 0 := by simp
    obtain ⟨hF_h, hG_h⟩ := hasDerivAt_petrovKudrinWaveFG_comp hθ_h (hasDerivAt_const (0 : ℝ) ξ₀)
      (by rw [hθ_0]; exact zero_theta_arg_mem_slitPlane ξ₀)
    have h1 : HasDerivAt (fun h : ℝ ↦ e₀ - petrovKudrinWaveF (α * ρ₀ * h / (2 * sε)) ξ₀) 0 0 :=
      ((hasDerivAt_const (0 : ℝ) e₀).fun_sub hF_h).congr_deriv
        (by rw [hθ_0, deriv_petrovKudrinWaveF_theta_zero]; ring)
    have h2 : HasDerivAt
        (fun h : ℝ ↦ h - sε * q₀ * petrovKudrinWaveG (α * ρ₀ * h / (2 * sε)) ξ₀) A 0 :=
      ((hasDerivAt_id' (0 : ℝ)).fun_sub (hG_h.const_mul (sε * q₀))).congr_deriv (by
        rw [hθ_0, ← deriv_petrovKudrinWaveF_xi_eq_deriv_waveG_theta
          (zero_theta_arg_mem_slitPlane ξ₀)]
        dsimp [A, petrovKudrinJacA, ξ₀]; field_simp [hsε_ne]; ring)
    exact (h1.prodMk h2).congr_of_eventuallyEq
      (Eventually.of_forall fun h ↦ by ext <;> simp [Φ, ζ_map, θ_map, q_map, u₀, ξ₀, q₀])
  have hinv := isInvertible_fderiv_inr_of_partial_deriv hA_ne (hΦ_cd.differentiableAt (by simp))
    he_deriv hh_deriv
  let ψ := hΦ_cd.implicitFunction (by simp) hinv
  let E : ℝ → ℝ → ℝ := fun τ ρ ↦ (ψ (τ, ρ)).1; let H : ℝ → ℝ → ℝ := fun τ ρ ↦ (ψ (τ, ρ)).2
  have hψ_cd : ContDiffAt ℝ ∞ ψ u₀ := hΦ_cd.contDiffAt_implicitFunction (by simp) hinv
  have hE_cd : ContDiffAt ℝ ∞ (Function.uncurry E) u₀ := contDiffAt_fst.comp u₀ hψ_cd
  have hH_cd : ContDiffAt ℝ ∞ (Function.uncurry H) u₀ := contDiffAt_snd.comp u₀ hψ_cd
  have hΦ_init : ∀ ρ : ℝ, Φ ((0, ρ), (petrovKudrinInitE α ρ, 0)) = (0, 0) := fun ρ ↦ by
    have hsq : (ρ * Real.exp (α * petrovKudrinInitE α ρ / 2)) ^ 2 =
        ρ ^ 2 * Real.exp (α * petrovKudrinInitE α ρ) := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    ext
    · dsimp only [Φ, ζ_map, θ_map, q_map, Prod.fst_zero]
      rw [show (0 : ℝ) + α * ρ * 0 / (2 * sε) = 0 by ring, petrovKudrinWaveF_zero_left, hsq,
        sub_eq_zero]
      exact petrovKudrinInitE_spec hα ρ
    · simp [Φ, ζ_map, θ_map, q_map]
  have hΦ_p₀ : Φ p₀ = (0, 0) := hΦ_init ρ₀
  have hIC_nhds : ∀ᶠ ρ in 𝓝 ρ₀, SatisfiesPetrovKudrinIC α E H ρ := by
    have hcont_curve :
        ContinuousAt (fun ρ : ℝ ↦ (((0 : ℝ), ρ), (petrovKudrinInitE α ρ, (0 : ℝ)))) ρ₀ :=
      (continuousAt_const.prodMk continuousAt_id).prodMk
        (((contDiff_petrovKudrinInitE hα).continuous.continuousAt).prodMk continuousAt_const)
    filter_upwards [hcont_curve.eventually
      (hΦ_cd.eventually_apply_eq_iff_implicitFunction (by simp) hinv)] with ρ hρ
    have hψ_ρ : ψ (0, ρ) = (petrovKudrinInitE α ρ, 0) := hρ.mp (by rw [hΦ_init ρ, hΦ_p₀])
    rw [satisfiesPetrovKudrinIC_iff]; dsimp only [E, H]
    rw [congrArg Prod.fst hψ_ρ, congrArg Prod.snd hψ_ρ]
    exact ⟨petrovKudrinInitE_spec hα ρ, rfl⟩
  have himp_nhds : ∀ᶠ p in 𝓝 u₀, SatisfiesPetrovKudrinImplicit α ε₁ E H p.1 p.2 := by
    filter_upwards [hΦ_cd.eventually_apply_implicitFunction (by simp) hinv] with p hp
    rw [hΦ_p₀] at hp
    have hp1 : E p.1 p.2 = petrovKudrinWaveF (petrovKudrinTheta α ε₁ H p.1 p.2)
        (p.2 * Real.exp (α * E p.1 p.2 / 2)) := sub_eq_zero.mp (congrArg Prod.fst hp)
    have hp2 : H p.1 p.2 = sε * Real.exp (α * E p.1 p.2 / 2) *
        petrovKudrinWaveG (petrovKudrinTheta α ε₁ H p.1 p.2)
          (p.2 * Real.exp (α * E p.1 p.2 / 2)) := sub_eq_zero.mp (congrArg Prod.snd hp)
    have hsq : (p.2 * Real.exp (α * E p.1 p.2 / 2)) ^ 2 = p.2 ^ 2 * Real.exp (α * E p.1 p.2) := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    rw [satisfiesPetrovKudrinImplicit_iff]; dsimp only; refine ⟨?_, ?_⟩
    · conv_lhs => rw [hp1]
      rw [petrovKudrinWaveF_def, hsq, petrovKudrinArg_def]
    · conv_lhs => rw [hp2]
      rw [petrovKudrinWaveG_def, hsq, petrovKudrinArg_def]; dsimp [sε]
      rw [show Real.exp (α * E p.1 p.2) =
        Real.exp (α * E p.1 p.2 / 2) * Real.exp (α * E p.1 p.2 / 2) by
          rw [← Real.exp_add]; congr 1; ring]; ring
  have hψ_u₀ : ψ u₀ = (e₀, 0) := hΦ_cd.implicitFunction_apply_self (by simp) hinv
  have hE_u₀ : E 0 ρ₀ = e₀ := congrArg Prod.fst hψ_u₀
  have hH_u₀ : H 0 ρ₀ = 0 := congrArg Prod.snd hψ_u₀
  let ζ_sol : ℝ × ℝ → ℝ × ℝ := fun p ↦
    (petrovKudrinTheta α ε₁ H p.1 p.2, p.2 * Real.exp (α * E p.1 p.2 / 2))
  have hζ_sol_u₀ : ζ_sol u₀ = (0, ξ₀) := by
    ext <;> simp [ζ_sol, petrovKudrinTheta_def, u₀, hE_u₀, hH_u₀, ξ₀, q₀]
  have hζ_sol_cont : ContinuousAt ζ_sol u₀ :=
    (continuousAt_fst.add
      (((continuousAt_const.mul continuousAt_snd).mul hH_cd.continuousAt).div_const
        (2 * sε))).prodMk
      (continuousAt_snd.mul (((continuousAt_const.mul hE_cd.continuousAt).div_const 2).rexp))
  have hz_nhds : ∀ᶠ p in 𝓝 u₀,
      petrovKudrinArg α (E p.1 p.2) (petrovKudrinTheta α ε₁ H p.1 p.2) p.2 ∈
        Complex.slitPlane := by
    have harg_cont : ContinuousAt
        (fun p : ℝ × ℝ ↦ petrovKudrinArg α (E p.1 p.2) (petrovKudrinTheta α ε₁ H p.1 p.2) p.2)
        u₀ :=
      ((continuousAt_const.sub (continuousAt_const.mul
        (Complex.continuous_ofReal.continuousAt.comp (continuousAt_fst.comp hζ_sol_cont)))).pow
          2).add (Complex.continuous_ofReal.continuousAt.comp
            ((continuousAt_snd.pow 2).mul ((continuousAt_const.mul hE_cd.continuousAt).rexp)))
    refine harg_cont.eventually (Complex.isOpen_slitPlane.mem_nhds ?_); dsimp only [u₀]
    have hsq : ξ₀ ^ 2 = ρ₀ ^ 2 * Real.exp (α * e₀) := by
      dsimp [ξ₀, q₀]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    rw [show petrovKudrinArg α (E 0 ρ₀) (petrovKudrinTheta α ε₁ H 0 ρ₀) ρ₀ =
      ((1 : ℂ) - Complex.I * ((0 : ℝ) : ℂ)) ^ 2 + ((ξ₀ ^ 2 : ℝ) : ℂ) by
        simp [petrovKudrinArg_def, petrovKudrinTheta_def, hE_u₀, hH_u₀, hsq]]
    exact zero_theta_arg_mem_slitPlane ξ₀
  have hjac_nhds : ∀ᶠ p in 𝓝 u₀,
      petrovKudrinJacA α (petrovKudrinTheta α ε₁ H p.1 p.2)
          (p.2 * Real.exp (α * E p.1 p.2 / 2)) ^ 2 -
        petrovKudrinJacB α (petrovKudrinTheta α ε₁ H p.1 p.2)
          (p.2 * Real.exp (α * E p.1 p.2 / 2)) ^ 2 ≠ 0 := by
    have hz_u₀ :
        ((1 : ℂ) - Complex.I * ((ζ_sol u₀).1 : ℂ)) ^ 2 + (((ζ_sol u₀).2 ^ 2 : ℝ) : ℂ) ∈
          Complex.slitPlane := by
      rw [hζ_sol_u₀]; exact zero_theta_arg_mem_slitPlane ξ₀
    have hcont_det := (continuousAt_petrovKudrinJac_det α hz_u₀).comp hζ_sol_cont
    refine hcont_det.eventually_ne ?_
    change petrovKudrinJacA α (ζ_sol u₀).1 (ζ_sol u₀).2 ^ 2 -
      petrovKudrinJacB α (ζ_sol u₀).1 (ζ_sol u₀).2 ^ 2 ≠ 0
    rw [hζ_sol_u₀]; linarith [one_le_petrovKudrinJac_det_zero_theta hα ξ₀]
  have hpde_nhds : ∀ᶠ p in 𝓝 u₀, SatisfiesPetrovKudrin α ε₁ E H p.1 p.2 := by
    filter_upwards [continuous_snd.continuousAt.eventually_ne hρ₀,
      (hψ_cd.of_le (m := 1) (by simp)).eventually (by simp),
      eventually_eventually_nhds.mpr himp_nhds, hz_nhds, hjac_nhds]
      with p hp_ne hψp himp_p hzp hjacp
    have hψd := hψp.differentiableAt one_ne_zero
    have hψt : DifferentiableAt ℝ (fun t : ℝ ↦ ψ (t, p.2)) p.1 :=
      hψd.comp p.1 (differentiableAt_fun_id.prodMk (differentiableAt_const p.2))
    have hψr : DifferentiableAt ℝ (fun r : ℝ ↦ ψ (p.1, r)) p.2 :=
      hψd.comp p.2 ((differentiableAt_const p.1).prodMk differentiableAt_fun_id)
    exact satisfiesPetrovKudrin_of_implicit hε₁ hp_ne (differentiableAt_fst.comp p.1 hψt)
      (differentiableAt_fst.comp p.2 hψr) (differentiableAt_snd.comp p.1 hψt)
      (differentiableAt_snd.comp p.2 hψr)
      ((continuous_id.prodMk continuous_const).continuousAt.eventually himp_p)
      ((continuous_const.prodMk continuous_id).continuousAt.eventually himp_p) hzp hjacp
  exact ⟨E, H, hE_cd, hH_cd, hIC_nhds.self_of_nhds, hIC_nhds, himp_nhds, hpde_nhds,
    hpde_nhds.self_of_nhds⟩

/-- Nonlinear local smooth solution witness at `(τ, ρ) = (0, 1)` for the genuine nonlinear
parameters `α = 1` and `ε₁ = 2`. -/
theorem petrovKudrin_nonlinear_benchmark_witness :
    ∃ E H : ℝ → ℝ → ℝ,
      ContDiffAt ℝ ∞ (Function.uncurry E) (0, 1) ∧ ContDiffAt ℝ ∞ (Function.uncurry H) (0, 1) ∧
      SatisfiesPetrovKudrinIC 1 E H 1 ∧
      (∀ᶠ p in 𝓝 (0, 1), SatisfiesPetrovKudrinImplicit 1 2 E H p.1 p.2) ∧
      (∀ᶠ p in 𝓝 (0, 1), SatisfiesPetrovKudrin 1 2 E H p.1 p.2) ∧
      SatisfiesPetrovKudrin 1 2 E H 0 1 := by
  obtain ⟨E, H, hEc, hHc, hIC, _, himp, hpde_nhds, hpde0⟩ :=
    exists_smooth_petrovKudrin_solution_nhds_init (α := 1) (ε₁ := 2) (ρ₀ := 1)
      zero_le_one two_pos one_ne_zero
  exact ⟨E, H, hEc, hHc, hIC, himp, hpde_nhds, hpde0⟩

end ImplicitSolution

end Papers.arxiv_2304_02282

end
