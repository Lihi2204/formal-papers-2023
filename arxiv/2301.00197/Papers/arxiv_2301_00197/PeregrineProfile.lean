module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daria Bolbot, Dimitrios Mitsotakis,
   Athanasios E. Tzavaras, "Dispersive shocks in diffusive-dispersive approximations of
   elasticity and quantum-hydrodynamics", arXiv:2301.00197, https://arxiv.org/abs/2301.00197.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2301_00197.BistableForce

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Dissipative Peregrine–Boussinesq Undular Bores, Potential Geometry, and Existence

Formalizes Section 5 of Bolbot–Mitsotakis–Tzavaras (`arXiv:2301.00197`, lines 1486–1549):
dissipative Peregrine–Boussinesq PDE `\eqref{eq:boussinesqs2b}`, reflection symmetry, shallow-water
Rankine–Hugoniot and Lax 2-shock admissibility (`s > 1`), traveling-wave ODE reduction, logarithmic
potential `Φ₀(u)`, inflection `u_c = s - s^{1/3}`, extrema, outer barrier `u_s ∈ (u_+, s)`,
`HasBistableForceHyp`, existence/uniqueness, tail dichotomy (`ε² < 4 δ s α(s)` vs.
`4 δ s α(s) ≤ ε²`), `s < -1`, `s = 2`.

## Formalization Notes
None.
-/

public section
noncomputable section
open Filter MeasureTheory Set Topology
namespace Papers.arxiv_2301_00197

private lemma hasDerivAt_self {f : ℝ → ℝ} {d x : ℝ} (h : HasDerivAt f d x) :
    HasDerivAt f (deriv f x) x := by rwa [h.deriv]

/-! ### 1. Dissipative Peregrine–Boussinesq System, Symmetry, and Shallow-Water Shocks -/
section PeregrinePDE
/-- Pointwise classical solution predicate at `(t, x)` for `\eqref{eq:boussinesqs2b}`. -/
def IsPeregrineBoussinesqSolAt (ε δ : ℝ) (η u : ℝ → ℝ → ℝ) (t x : ℝ) : Prop :=
  HasDerivAt (η t) (deriv (η t) x) x ∧
    HasDerivAt (u t) (deriv (u t) x) x ∧ HasDerivAt (deriv (u t)) (deriv (deriv (u t)) x) x ∧
    HasDerivAt (fun t' ↦ deriv (deriv (u t')) x) (deriv (fun t' ↦ deriv (deriv (u t')) x) t) t ∧
    HasDerivAt (fun t' ↦ η t' x) (-deriv (u t) x - deriv (fun y ↦ η t y * u t y) x) t ∧
    HasDerivAt (fun t' ↦ u t' x) (-deriv (η t) x - u t x * deriv (u t) x +
      δ * deriv (fun t' ↦ deriv (deriv (u t')) x) t + ε * deriv (deriv (u t)) x) t
theorem isPeregrineBoussinesqSolAt_def (ε δ : ℝ) (η u : ℝ → ℝ → ℝ) (t x : ℝ) :
    IsPeregrineBoussinesqSolAt ε δ η u t x = (HasDerivAt (η t) (deriv (η t) x) x ∧
      HasDerivAt (u t) (deriv (u t) x) x ∧ HasDerivAt (deriv (u t)) (deriv (deriv (u t)) x) x ∧
      HasDerivAt (fun t' ↦ deriv (deriv (u t')) x) (deriv (fun t' ↦ deriv (deriv (u t')) x) t) t ∧
      HasDerivAt (fun t' ↦ η t' x) (-deriv (u t) x - deriv (fun y ↦ η t y * u t y) x) t ∧
      HasDerivAt (fun t' ↦ u t' x) (-deriv (η t) x - u t x * deriv (u t) x +
        δ * deriv (fun t' ↦ deriv (deriv (u t')) x) t + ε * deriv (deriv (u t)) x) t) := by rfl
@[simp, grind =] theorem isPeregrineBoussinesqSolAt_iff {ε δ : ℝ} {η u : ℝ → ℝ → ℝ} {t x : ℝ} :
    IsPeregrineBoussinesqSolAt ε δ η u t x ↔ HasDerivAt (η t) (deriv (η t) x) x ∧
      HasDerivAt (u t) (deriv (u t) x) x ∧ HasDerivAt (deriv (u t)) (deriv (deriv (u t)) x) x ∧
      HasDerivAt (fun t' ↦ deriv (deriv (u t')) x) (deriv (fun t' ↦ deriv (deriv (u t')) x) t) t ∧
      HasDerivAt (fun t' ↦ η t' x) (-deriv (u t) x - deriv (fun y ↦ η t y * u t y) x) t ∧
      HasDerivAt (fun t' ↦ u t' x) (-deriv (η t) x - u t x * deriv (u t) x +
        δ * deriv (fun t' ↦ deriv (deriv (u t')) x) t + ε * deriv (deriv (u t)) x) t := by rfl
/-- Global classical solution predicate on `ℝ × ℝ` for `\eqref{eq:boussinesqs2b}`. -/
def IsPeregrineBoussinesqSol (ε δ : ℝ) (η u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t x : ℝ, IsPeregrineBoussinesqSolAt ε δ η u t x
theorem isPeregrineBoussinesqSol_def (ε δ : ℝ) (η u : ℝ → ℝ → ℝ) :
    IsPeregrineBoussinesqSol ε δ η u = (∀ t x : ℝ, IsPeregrineBoussinesqSolAt ε δ η u t x) := by rfl
@[simp, grind =] theorem isPeregrineBoussinesqSol_iff {ε δ : ℝ} {η u : ℝ → ℝ → ℝ} :
    IsPeregrineBoussinesqSol ε δ η u ↔ ∀ t x : ℝ, IsPeregrineBoussinesqSolAt ε δ η u t x := by rfl
private lemma peregrine_sol_reflect {ε δ : ℝ} {η u : ℝ → ℝ → ℝ}
    (h : IsPeregrineBoussinesqSol ε δ η u) :
    IsPeregrineBoussinesqSol ε δ (fun t x ↦ η t (-x)) (fun t x ↦ -u t (-x)) := fun t x ↦ by
  have hdη : ∀ t' y, HasDerivAt (fun z ↦ η t' (-z)) (-deriv (η t') (-y)) y := fun t' y ↦ by
    simpa [Function.comp_def] using ((h t' (-y)).1.comp y (hasDerivAt_id y).neg)
  have hdu : ∀ t' y, HasDerivAt (fun z ↦ -u t' (-z)) (deriv (u t') (-y)) y := fun t' y ↦
    (((h t' (-y)).2.1.comp y (hasDerivAt_id y).neg).neg).congr_deriv (by ring)
  have hddu : ∀ t' y, HasDerivAt (deriv (fun z ↦ -u t' (-z))) (-deriv (deriv (u t')) (-y)) y :=
    fun t' y ↦ by rw [funext fun z ↦ (hdu t' z).deriv]; simpa [Function.comp_def] using
      ((h t' (-y)).2.2.1.comp y (hasDerivAt_id y).neg)
  have hddut : HasDerivAt (fun t' ↦ deriv (deriv (fun z ↦ -u t' (-z))) x)
      (-deriv (fun t' ↦ deriv (deriv (u t')) (-x)) t) t := by
    rw [funext fun t' ↦ (hddu t' x).deriv]; exact (h t (-x)).2.2.2.1.neg
  have hpo : HasDerivAt (fun y ↦ η t y * u t y) _ (-x) := (h t (-x)).1.mul (h t (-x)).2.1
  have hpr : HasDerivAt (fun y ↦ η t (-y) * -u t (-y)) (deriv (fun y ↦ η t y * u t y) (-x)) x :=
    ((hdη t x).mul (hdu t x)).congr_deriv (by rw [hpo.deriv]; ring)
  exact ⟨hasDerivAt_self (hdη t x), hasDerivAt_self (hdu t x), hasDerivAt_self (hddu t x),
    hasDerivAt_self hddut, (h t (-x)).2.2.2.2.1.congr_deriv
      (by dsimp only; rw [(hdu t x).deriv, hpr.deriv]), ((h t (-x)).2.2.2.2.2.neg).congr_deriv
      (by dsimp only; rw [(hdη t x).deriv, (hddu t x).deriv, (hdu t x).deriv, hddut.deriv]; ring)⟩
/-- Spatial and velocity reflection symmetry `(η(t, x), u(t, x)) ↔ (η(t, -x), -u(t, -x))`. -/
theorem peregrine_reflection_symmetry {ε δ : ℝ} {η u : ℝ → ℝ → ℝ} :
    IsPeregrineBoussinesqSol ε δ (fun t x ↦ η t (-x)) (fun t x ↦ -u t (-x)) ↔
      IsPeregrineBoussinesqSol ε δ η u := by
  exact ⟨fun h ↦ by simpa [neg_neg] using peregrine_sol_reflect h, peregrine_sol_reflect⟩
/-- Asymptotic fluid velocity `u_+ = (3 s - √(s² + 8)) / 2` behind a bore of speed `s > 1`. -/
def pbVelPlus (s : ℝ) : ℝ := (3 * s - Real.sqrt (s ^ 2 + 8)) / 2
theorem pbVelPlus_def : pbVelPlus = fun s ↦ (3 * s - Real.sqrt (s ^ 2 + 8)) / 2 := by rfl
@[simp, grind =] theorem pbVelPlus_apply (s : ℝ) :
    pbVelPlus s = (3 * s - Real.sqrt (s ^ 2 + 8)) / 2 := by rfl
/-- Physical free-surface elevation `η_+^{ε,δ} = u_+ / (s - u_+)` behind a bore of speed `s > 1`. -/
def pbElevPlus (s : ℝ) : ℝ := pbVelPlus s / (s - pbVelPlus s)
theorem pbElevPlus_def : pbElevPlus = fun s ↦ pbVelPlus s / (s - pbVelPlus s) := by rfl
@[simp, grind =] theorem pbElevPlus_apply (s : ℝ) :
    pbElevPlus s = pbVelPlus s / (s - pbVelPlus s) := by rfl
/-- Linearized threshold `α(s) = (s - √(s² + 8)) / 2 + 4 s / (s - √(s² + 8))²`. -/
def pbAlpha (s : ℝ) : ℝ := (s - Real.sqrt (s ^ 2 + 8)) / 2 + 4 * s / (s - Real.sqrt (s ^ 2 + 8)) ^ 2
theorem pbAlpha_def : pbAlpha = fun s ↦
    (s - Real.sqrt (s ^ 2 + 8)) / 2 + 4 * s / (s - Real.sqrt (s ^ 2 + 8)) ^ 2 := by rfl
@[simp, grind =] theorem pbAlpha_apply (s : ℝ) : pbAlpha s =
    (s - Real.sqrt (s ^ 2 + 8)) / 2 + 4 * s / (s - Real.sqrt (s ^ 2 + 8)) ^ 2 := by rfl
/-- Potential inflection point `u_c = s - s^{1/3}` where `Φ''(u_c) = φ'(u_c) = 0`. -/
def pbInflection (s : ℝ) : ℝ := s - s ^ ((1 : ℝ) / 3)
theorem pbInflection_def : pbInflection = fun s ↦ s - s ^ ((1 : ℝ) / 3) := by rfl
@[simp, grind =] theorem pbInflection_apply (s : ℝ) :
    pbInflection s = s - s ^ ((1 : ℝ) / 3) := by rfl
theorem pbVelPlus_quad_id (s : ℝ) : (s - pbVelPlus s) * (2 * s - pbVelPlus s) = 2 := by
  rw [pbVelPlus_apply]; linear_combination (Real.sq_sqrt (by positivity : 0 ≤ s ^ 2 + 8)) / 4
theorem pbVelPlus_lt_self (s : ℝ) : pbVelPlus s < s := by
  have hlt : s < Real.sqrt (s ^ 2 + 8) := (le_or_gt s 0).elim
    (fun hs ↦ hs.trans_lt (Real.sqrt_pos.mpr (by positivity)))
    (fun hs ↦ (Real.sqrt_sq hs.le).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg s) (by linarith)))
  rw [pbVelPlus_apply]; linarith
theorem pbVelPlus_pos {s : ℝ} (hs : 1 < s) : 0 < pbVelPlus s := by
  have h := (Real.sqrt_lt_sqrt (by positivity) (by nlinarith : s ^ 2 + 8 < (3 * s) ^ 2)).trans_eq
    (Real.sqrt_sq (by linarith)); rw [pbVelPlus_apply]; linarith
private lemma sub_pbVelPlus_lt_one {s : ℝ} (hs : 1 < s) : s - pbVelPlus s < 1 := by
  have h := (Real.sqrt_lt_sqrt (by positivity) (by nlinarith : s ^ 2 + 8 < (s + 2) ^ 2)).trans_eq
    (Real.sqrt_sq (by linarith)); rw [pbVelPlus_apply]; linarith
theorem pbElevPlus_pos {s : ℝ} (hs : 1 < s) : 0 < pbElevPlus s := by
  rw [pbElevPlus_apply]; exact div_pos (pbVelPlus_pos hs) (sub_pos.mpr (pbVelPlus_lt_self s))
theorem one_add_pbElevPlus (s : ℝ) : 1 + pbElevPlus s = s / (s - pbVelPlus s) := by
  rw [pbElevPlus_apply, one_add_div (sub_pos.mpr (pbVelPlus_lt_self s)).ne']; ring
theorem pbInflection_pos {s : ℝ} (hs : 1 < s) : 0 < pbInflection s := by
  rw [pbInflection_apply, sub_pos]; exact (Real.rpow_lt_rpow_of_exponent_lt hs
    (by norm_num : (1 : ℝ) / 3 < 1)).trans_eq (Real.rpow_one s)
theorem pbInflection_lt_pbVelPlus {s : ℝ} (hs : 1 < s) : pbInflection s < pbVelPlus s := by
  rw [pbInflection_apply]; linarith [sub_pbVelPlus_lt_one hs, (Real.one_rpow ((1 : ℝ) / 3)).symm
    |>.trans_lt (Real.rpow_lt_rpow zero_le_one hs (by norm_num))]
theorem pbAlpha_eq (s : ℝ) : pbAlpha s = ((pbVelPlus s - s) ^ 3 + s) / (pbVelPlus s - s) ^ 2 := by
  have hsub : pbVelPlus s - s = (s - Real.sqrt (s ^ 2 + 8)) / 2 := by rw [pbVelPlus_apply]; ring
  have hne : s - Real.sqrt (s ^ 2 + 8) ≠ 0 := by
    have hlt := pbVelPlus_lt_self s; rw [pbVelPlus_apply] at hlt; linarith
  rw [pbAlpha_apply, hsub]; field_simp [hne]; ring
theorem pbAlpha_pos {s : ℝ} (hs : 1 < s) : 0 < pbAlpha s := by
  have h0 : 0 < s - pbVelPlus s := sub_pos.mpr (pbVelPlus_lt_self s)
  rw [pbAlpha_eq]; refine div_pos ?_ (sq_pos_of_ne_zero (sub_ne_zero.mpr (pbVelPlus_lt_self s).ne))
  nlinarith [sub_pbVelPlus_lt_one hs, sq_nonneg (s - pbVelPlus s), h0]
/-- Rankine–Hugoniot jump relations for the shallow-water (St. Venant) equations. -/
def IsShallowWaterRankineHugoniot (ηₗ uₗ ηᵣ uᵣ s : ℝ) : Prop :=
  s * (ηᵣ - ηₗ) = uᵣ * (1 + ηᵣ) - uₗ * (1 + ηₗ) ∧
    s * (uᵣ - uₗ) = (ηᵣ + uᵣ ^ 2 / 2) - (ηₗ + uₗ ^ 2 / 2)
theorem isShallowWaterRankineHugoniot_def (ηₗ uₗ ηᵣ uᵣ s : ℝ) :
    IsShallowWaterRankineHugoniot ηₗ uₗ ηᵣ uᵣ s = (s * (ηᵣ - ηₗ) = uᵣ * (1 + ηᵣ) - uₗ * (1 + ηₗ) ∧
      s * (uᵣ - uₗ) = (ηᵣ + uᵣ ^ 2 / 2) - (ηₗ + uₗ ^ 2 / 2)) := by rfl
@[simp, grind =] theorem isShallowWaterRankineHugoniot_iff {ηₗ uₗ ηᵣ uᵣ s : ℝ} :
    IsShallowWaterRankineHugoniot ηₗ uₗ ηᵣ uᵣ s ↔ s * (ηᵣ - ηₗ) = uᵣ * (1 + ηᵣ) - uₗ * (1 + ηₗ) ∧
      s * (uᵣ - uₗ) = (ηᵣ + uᵣ ^ 2 / 2) - (ηₗ + uₗ ^ 2 / 2) := by rfl
/-- Lax 2-shock entropy inequalities for the shallow-water system with speeds `u ± √(1 + η)`. -/
def IsShallowWaterLaxTwoShock (ηₗ uₗ ηᵣ uᵣ s : ℝ) : Prop :=
  0 < 1 + ηₗ ∧ 0 < 1 + ηᵣ ∧ uᵣ + Real.sqrt (1 + ηᵣ) < s ∧
    s < uₗ + Real.sqrt (1 + ηₗ) ∧ uₗ - Real.sqrt (1 + ηₗ) < s
theorem isShallowWaterLaxTwoShock_def (ηₗ uₗ ηᵣ uᵣ s : ℝ) :
    IsShallowWaterLaxTwoShock ηₗ uₗ ηᵣ uᵣ s = (0 < 1 + ηₗ ∧ 0 < 1 + ηᵣ ∧
      uᵣ + Real.sqrt (1 + ηᵣ) < s ∧ s < uₗ + Real.sqrt (1 + ηₗ) ∧
      uₗ - Real.sqrt (1 + ηₗ) < s) := by rfl
@[simp, grind =] theorem isShallowWaterLaxTwoShock_iff {ηₗ uₗ ηᵣ uᵣ s : ℝ} :
    IsShallowWaterLaxTwoShock ηₗ uₗ ηᵣ uᵣ s ↔ 0 < 1 + ηₗ ∧ 0 < 1 + ηᵣ ∧
      uᵣ + Real.sqrt (1 + ηᵣ) < s ∧ s < uₗ + Real.sqrt (1 + ηₗ) ∧
      uₗ - Real.sqrt (1 + ηₗ) < s := by rfl
/-- For `s > 1`, `(pbElevPlus s, pbVelPlus s)` and `(0, 0)` form a shallow-water Lax 2-shock. -/
theorem shallowWater_rh_and_lax_of_gt_one {s : ℝ} (hs : 1 < s) :
    IsShallowWaterRankineHugoniot (pbElevPlus s) (pbVelPlus s) 0 0 s ∧
      IsShallowWaterLaxTwoShock (pbElevPlus s) (pbVelPlus s) 0 0 s := by
  have hsub_pos : 0 < s - pbVelPlus s := sub_pos.mpr (pbVelPlus_lt_self s)
  have hsub_lt : s - pbVelPlus s < 1 := sub_pbVelPlus_lt_one hs
  have hd : 0 < 1 + pbElevPlus s := by rw [one_add_pbElevPlus]; exact div_pos (by linarith) hsub_pos
  have hsq_lt : (s - pbVelPlus s) ^ 2 < 1 + pbElevPlus s := by
    rw [one_add_pbElevPlus]
    exact (by nlinarith : (s - pbVelPlus s) ^ 2 < 1).trans ((one_lt_div hsub_pos).mpr (by linarith))
  have hrt : s - pbVelPlus s < Real.sqrt (1 + pbElevPlus s) :=
    (Real.sqrt_sq hsub_pos.le).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt)
  exact ⟨⟨by rw [one_add_pbElevPlus, pbElevPlus_apply]; field_simp [hsub_pos.ne']; ring, by
      rw [pbElevPlus_apply]; field_simp [hsub_pos.ne']
      linear_combination -pbVelPlus s * pbVelPlus_quad_id s⟩, hd, by norm_num,
    by simpa using hs, by linarith, by linarith [pbVelPlus_lt_self s, Real.sqrt_pos.mpr hd]⟩
end PeregrinePDE

/-! ### 2. Reduced Forcing `φ(u)`, Logarithmic Potential `Φ(u)`, Barrier, and ODE–PDE Reduction -/
section PotentialAndReduction
/-- Reduced Peregrine–Boussinesq forcing `φ(u) = -s u + u / (s - u) + u² / 2`. -/
def pbForce (s u : ℝ) : ℝ := -s * u + u / (s - u) + (1 / 2) * u ^ 2
theorem pbForce_def (s : ℝ) : pbForce s = fun u ↦ -s * u + u / (s - u) + (1 / 2) * u ^ 2 := by rfl
@[simp, grind =] theorem pbForce_apply (s u : ℝ) :
    pbForce s u = -s * u + u / (s - u) + (1 / 2) * u ^ 2 := by rfl
/-- Zero-normalized potential `Φ₀(u) = u³ / 6 - s u² / 2 - u + s log(s / (s - u))`. -/
def pbPotentialZero (s u : ℝ) : ℝ :=
  (1 / 6) * u ^ 3 - (s / 2) * u ^ 2 - u + s * Real.log (s / (s - u))
theorem pbPotentialZero_def (s : ℝ) : pbPotentialZero s =
    fun u ↦ (1 / 6) * u ^ 3 - (s / 2) * u ^ 2 - u + s * Real.log (s / (s - u)) := by rfl
@[simp, grind =] theorem pbPotentialZero_apply (s u : ℝ) : pbPotentialZero s u =
    (1 / 6) * u ^ 3 - (s / 2) * u ^ 2 - u + s * Real.log (s / (s - u)) := by rfl
theorem pbForce_zero (s : ℝ) : pbForce s 0 = 0 := by simp [pbForce_apply]
theorem pbForce_factor {s u : ℝ} (hu : u ≠ s) : pbForce s u =
    u * (u - pbVelPlus s) * ((3 * s + Real.sqrt (s ^ 2 + 8)) / 2 - u) / (2 * (s - u)) := by
  rw [pbForce_apply, pbVelPlus_apply]; field_simp [sub_ne_zero.mpr hu.symm]
  linear_combination -u * Real.sq_sqrt (by positivity : 0 ≤ s ^ 2 + 8)
theorem pbForce_pbVelPlus (s : ℝ) : pbForce s (pbVelPlus s) = 0 := by
  rw [pbForce_factor (pbVelPlus_lt_self s).ne, sub_self, mul_zero, zero_mul, zero_div]
private lemma pbForce_sign {s : ℝ} (hs : 1 < s) : (∀ u < 0, 0 < pbForce s u) ∧
    (∀ u ∈ Ioo 0 (pbVelPlus s), pbForce s u < 0) ∧
    (∀ u ∈ Ioo (pbVelPlus s) s, 0 < pbForce s u) := by
  have hup : ∀ u < s, 0 < (3 * s + Real.sqrt (s ^ 2 + 8)) / 2 - u := fun u hu ↦ by
    linarith [Real.sqrt_pos.mpr (by positivity : 0 < s ^ 2 + 8)]
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · have hus : u < s := hu.trans (zero_lt_one.trans hs); rw [pbForce_factor hus.ne]
    exact div_pos (mul_pos (mul_pos_of_neg_of_neg hu (by linarith [pbVelPlus_pos hs]))
      (hup u hus)) (by linarith)
  · have hus : u < s := hu.2.trans (pbVelPlus_lt_self s); rw [pbForce_factor hus.ne]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg hu.1 (sub_neg.mpr hu.2)) (hup u hus)) (by linarith)
  · obtain ⟨h1, h2⟩ := hu; rw [pbForce_factor h2.ne]; exact div_pos (mul_pos
      (mul_pos ((pbVelPlus_pos hs).trans h1) (sub_pos.mpr h1)) (hup u h2)) (by linarith)
theorem contDiffOn_pbForce (s : ℝ) : ContDiffOn ℝ 1 (pbForce s) (Set.Iio s) := by
  rw [pbForce_def]; exact ((contDiffOn_const.mul contDiffOn_id).add (contDiffOn_id.div
    (contDiffOn_const.sub contDiffOn_id) fun u hu ↦ sub_ne_zero.mpr (ne_of_gt hu))).add
    (contDiffOn_const.mul (contDiffOn_id.pow 2))
theorem hasDerivAt_pbForce {s u : ℝ} (hu : u < s) :
    HasDerivAt (pbForce s) (((u - s) ^ 3 + s) / (u - s) ^ 2) u := by
  have hne : s - u ≠ 0 := sub_ne_zero.mpr hu.ne'
  have hd2 : HasDerivAt (fun z ↦ z / (s - z)) (s / (s - u) ^ 2) u :=
    ((hasDerivAt_id u).div ((hasDerivAt_id u).const_sub s) hne).congr_deriv
      (by dsimp only [id_eq]; field_simp [hne]; ring)
  exact ((((hasDerivAt_id u).const_mul (-s)).add hd2).add
    (((hasDerivAt_id u).pow 2).const_mul (1 / 2 : ℝ))).congr_deriv (by
      simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      rw [show (s - u) ^ 2 = (u - s) ^ 2 by ring]; field_simp [sub_ne_zero.mpr hu.ne]; ring)
theorem deriv_pbForce {s u : ℝ} (hu : u < s) :
    deriv (pbForce s) u = ((u - s) ^ 3 + s) / (u - s) ^ 2 := by exact (hasDerivAt_pbForce hu).deriv
/-- Strict sign change of `Φ₀''(u) = deriv (pbForce s) u` across `pbInflection s = s - s^{1/3}`. -/
theorem deriv_pbForce_sign_iff {s u : ℝ} (hs : 0 < s) (hu : u < s) :
    (deriv (pbForce s) u < 0 ↔ u < pbInflection s) ∧
      (deriv (pbForce s) u = 0 ↔ u = pbInflection s) ∧
      (0 < deriv (pbForce s) u ↔ pbInflection s < u) := by
  have hc : (s - pbInflection s) ^ 3 = s := by
    rw [pbInflection_apply, sub_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
  have hden : 0 < (u - s) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hu.ne)
  have hm : StrictMono fun x : ℝ ↦ x ^ 3 := Odd.strictMono_pow (by decide)
  rw [deriv_pbForce hu, show (u - s) ^ 3 + s = (u - s) ^ 3 - (pbInflection s - s) ^ 3 by
    linear_combination -hc]
  exact ⟨by rw [div_lt_iff₀ hden, zero_mul, sub_lt_zero, hm.lt_iff_lt, sub_lt_sub_iff_right],
    by rw [div_eq_iff hden.ne', zero_mul, sub_eq_zero, hm.injective.eq_iff, sub_left_inj],
    by rw [lt_div_iff₀ hden, zero_mul, sub_pos, hm.lt_iff_lt, sub_lt_sub_iff_right]⟩
theorem deriv_pbForce_zero {s : ℝ} (hs : 0 < s) : deriv (pbForce s) 0 = (1 - s) * (1 + s) / s := by
  rw [deriv_pbForce hs]; field_simp [hs.ne']; ring
theorem deriv_pbForce_zero_neg {s : ℝ} (hs : 1 < s) : deriv (pbForce s) 0 < 0 := by
  exact ((deriv_pbForce_sign_iff (by linarith) (by linarith)).1).mpr (pbInflection_pos hs)
theorem deriv_pbForce_pbInflection {s : ℝ} (hs : 0 < s) :
    deriv (pbForce s) (pbInflection s) = 0 := by
  refine ((deriv_pbForce_sign_iff hs ?_).2.1).mpr rfl
  rw [pbInflection_apply]; linarith [Real.rpow_pos_of_pos hs ((1 : ℝ) / 3)]
theorem deriv_pbForce_pbVelPlus (s : ℝ) : deriv (pbForce s) (pbVelPlus s) = pbAlpha s := by
  rw [deriv_pbForce (pbVelPlus_lt_self s), pbAlpha_eq]
theorem sq_bistableCritDamping_pbForce {s : ℝ} (hs : 1 < s) :
    (bistableCritDamping (pbForce s) (pbVelPlus s)) ^ 2 = 4 * pbAlpha s := by
  rw [bistableCritDamping_apply, deriv_pbForce_pbVelPlus, mul_pow, Real.sq_sqrt (pbAlpha_pos hs).le]
  norm_num
/-- Underdamped and overdamped regime equivalences (`s > 1`, `ε, δ > 0`). -/
theorem damping_lt_bistableCritDamping_iff {s ε δ : ℝ} (hs : 1 < s) (hε : 0 < ε) (hδ : 0 < δ) :
    ε / Real.sqrt (s * δ) < bistableCritDamping (pbForce s) (pbVelPlus s) ↔
      ε ^ 2 < 4 * δ * s * pbAlpha s := by
  have hsd := mul_pos (zero_lt_one.trans hs) hδ
  rw [← sq_lt_sq₀ (by positivity) (by rw [bistableCritDamping_apply]; positivity),
    sq_bistableCritDamping_pbForce hs, div_pow, Real.sq_sqrt hsd.le, div_lt_iff₀ hsd]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
theorem bistableCritDamping_lt_damping_iff {s ε δ : ℝ} (hs : 1 < s) (hε : 0 < ε) (hδ : 0 < δ) :
    bistableCritDamping (pbForce s) (pbVelPlus s) < ε / Real.sqrt (s * δ) ↔
      4 * δ * s * pbAlpha s < ε ^ 2 := by
  have hsd := mul_pos (zero_lt_one.trans hs) hδ
  rw [← sq_lt_sq₀ (by rw [bistableCritDamping_apply]; positivity) (by positivity),
    sq_bistableCritDamping_pbForce hs, div_pow, Real.sq_sqrt hsd.le, lt_div_iff₀ hsd]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
theorem pbPotentialZero_zero {s : ℝ} (hs : 0 < s) : pbPotentialZero s 0 = 0 := by
  simp [pbPotentialZero_apply, div_self hs.ne']
theorem hasDerivAt_pbPotentialZero {s u : ℝ} (hs : 0 < s) (hu : u < s) :
    HasDerivAt (pbPotentialZero s) (pbForce s u) u := by
  have hsub : 0 < s - u := sub_pos.mpr hu
  have hd_quot : HasDerivAt (fun z ↦ s / (s - z)) (s / (s - u) ^ 2) u :=
    ((hasDerivAt_const u s).div ((hasDerivAt_id u).const_sub s) hsub.ne').congr_deriv
      (by dsimp only [id_eq]; field_simp [hsub.ne']; ring)
  exact ((((((hasDerivAt_id u).pow 3).const_mul (1 / 6 : ℝ)).sub
    (((hasDerivAt_id u).pow 2).const_mul (s / 2))).sub (hasDerivAt_id u)).add
    ((hd_quot.log (div_pos hs hsub).ne').const_mul s)).congr_deriv (by
      simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pbForce_apply]
      field_simp [hs.ne', hsub.ne']; ring)
private lemma integral_pbForce_eq {s a u : ℝ} (hs : 0 < s) (ha : a < s) (hu : u < s) :
    ∫ z in a..u, pbForce s z = pbPotentialZero s u - pbPotentialZero s a := by
  have hsub : Set.uIcc a u ⊆ Set.Iio s := fun z hz ↦
    (Set.mem_uIcc.mp hz).elim (fun h ↦ lt_of_le_of_lt h.2 hu) (fun h ↦ lt_of_le_of_lt h.2 ha)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z hz ↦ hasDerivAt_pbPotentialZero hs (hsub hz))
    ((contDiffOn_pbForce s).continuousOn.mono hsub).intervalIntegrable
/-- Closed-form potential integral `∫_0^u pbForce s z dz = pbPotentialZero s u` (`u < s`). -/
theorem integral_pbForce_zero {s u : ℝ} (hs : 0 < s) (hu : u < s) :
    ∫ z in (0 : ℝ)..u, pbForce s z = pbPotentialZero s u := by
  rw [integral_pbForce_eq hs hs hu, pbPotentialZero_zero hs, sub_zero]
theorem bistablePotential_pbForce_eq {s u : ℝ} (hs : 0 < s) (hu : u < s) :
    bistablePotential (pbForce s) (pbVelPlus s) u =
      pbPotentialZero s u - pbPotentialZero s (pbVelPlus s) := by
  rw [bistablePotential_apply, integral_pbForce_eq hs (pbVelPlus_lt_self s) hu]
private lemma pbPotentialZero_mono {s : ℝ} (hs : 1 < s) :
    StrictMonoOn (pbPotentialZero s) (Set.Iic 0) ∧
      StrictAntiOn (pbPotentialZero s) (Set.Icc 0 (pbVelPlus s)) ∧
      StrictMonoOn (pbPotentialZero s) (Set.Ico (pbVelPlus s) s) := by
  have hs0 := zero_lt_one.trans hs
  have hc : ContinuousOn (pbPotentialZero s) (Set.Iio s) := fun u hu ↦
    (hasDerivAt_pbPotentialZero hs0 hu).continuousAt.continuousWithinAt
  refine ⟨strictMonoOn_of_deriv_pos (convex_Iic 0)
    (hc.mono fun _ hu ↦ lt_of_le_of_lt hu hs0) fun u hu ↦ ?_,
    strictAntiOn_of_deriv_neg (convex_Icc 0 (pbVelPlus s))
      (hc.mono fun _ hu ↦ lt_of_le_of_lt hu.2 (pbVelPlus_lt_self s)) fun u hu ↦ ?_,
    strictMonoOn_of_deriv_pos (convex_Ico (pbVelPlus s) s) (hc.mono fun _ hu ↦ hu.2) fun u hu ↦ ?_⟩
  · rw [interior_Iic] at hu; rw [(hasDerivAt_pbPotentialZero hs0 (hu.trans hs0)).deriv]
    exact (pbForce_sign hs).1 u hu
  · rw [interior_Icc] at hu
    rw [(hasDerivAt_pbPotentialZero hs0 (hu.2.trans (pbVelPlus_lt_self s))).deriv]
    exact (pbForce_sign hs).2.1 u hu
  · rw [interior_Ico] at hu; rw [(hasDerivAt_pbPotentialZero hs0 hu.2).deriv]
    exact (pbForce_sign hs).2.2 u hu
theorem strictMonoOn_pbPotentialZero {s : ℝ} (hs : 1 < s) :
    StrictMonoOn (pbPotentialZero s) (Ico (pbVelPlus s) s) := by exact (pbPotentialZero_mono hs).2.2
theorem tendsto_pbPotentialZero_atTop {s : ℝ} (hs : 0 < s) :
    Tendsto (pbPotentialZero s) (𝓝[<] s) atTop := by
  have hc_sub : Continuous (fun u : ℝ ↦ s - u) := continuous_const.sub continuous_id
  have hsub : Tendsto (fun u ↦ s - u) (𝓝[<] s) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa [sub_self] using (hc_sub.tendsto s).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun u hu ↦ sub_pos.mpr hu⟩
  have hlog : Tendsto (fun u ↦ s * Real.log (s / (s - u))) (𝓝[<] s) atTop := by
    simpa [div_eq_mul_inv] using Tendsto.const_mul_atTop hs (Real.tendsto_log_atTop.comp
      (Tendsto.const_mul_atTop hs (tendsto_inv_nhdsGT_zero.comp hsub)))
  have hc_poly : Continuous (fun u : ℝ ↦ (1 / 6 : ℝ) * u ^ 3 - (s / 2) * u ^ 2 - u) :=
    ((continuous_const.mul (continuous_id.pow 3)).sub
      (continuous_const.mul (continuous_id.pow 2))).sub continuous_id
  rw [pbPotentialZero_def]; exact ((hc_poly.tendsto s).mono_left nhdsWithin_le_nhds).add_atTop hlog
/-- Existence and uniqueness of the outer potential barrier `u_s ∈ (pbVelPlus s, s)` (`s > 1`). -/
theorem existsUnique_pbPotentialZero_eq_zero {s : ℝ} (hs : 1 < s) :
    ∃! u : ℝ, u ∈ Set.Ioo (pbVelPlus s) s ∧ pbPotentialZero s u = 0 := by
  have hs0 := zero_lt_one.trans hs
  have hneg : pbPotentialZero s (pbVelPlus s) < 0 := by
    simpa [pbPotentialZero_zero hs0] using (pbPotentialZero_mono hs).2.1
      ⟨le_rfl, (pbVelPlus_pos hs).le⟩ ⟨(pbVelPlus_pos hs).le, le_rfl⟩ (pbVelPlus_pos hs)
  obtain ⟨w, hw_Ioo, hw_pos⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT (pbVelPlus_lt_self s))
    ((tendsto_pbPotentialZero_atTop hs0).eventually (Ioi_mem_atTop 0))).exists
  have hcont : ContinuousOn (pbPotentialZero s) (Set.Icc (pbVelPlus s) w) := fun u hu ↦
    (hasDerivAt_pbPotentialZero hs0 (lt_of_le_of_lt hu.2 hw_Ioo.2)).continuousAt.continuousWithinAt
  obtain ⟨u_s, hu_mem, hu_zero⟩ := intermediate_value_Ioo hw_Ioo.1.le hcont ⟨hneg, hw_pos⟩
  have hu_Ioo : u_s ∈ Set.Ioo (pbVelPlus s) s := ⟨hu_mem.1, hu_mem.2.trans hw_Ioo.2⟩
  exact ⟨u_s, ⟨hu_Ioo, hu_zero⟩, fun y ⟨hy_Ioo, hy_zero⟩ ↦ (strictMonoOn_pbPotentialZero hs).injOn
    ⟨hy_Ioo.1.le, hy_Ioo.2⟩ ⟨hu_Ioo.1.le, hu_Ioo.2⟩ (hy_zero.trans hu_zero.symm)⟩
/-- Outer potential barrier `pbBarrier s ∈ (pbVelPlus s, s)` where `pbPotentialZero s` vanishes. -/
def pbBarrier (s : ℝ) : ℝ := sInf {u ∈ Set.Ioo (pbVelPlus s) s | pbPotentialZero s u = 0}
theorem pbBarrier_def :
    pbBarrier = fun s ↦ sInf {u ∈ Set.Ioo (pbVelPlus s) s | pbPotentialZero s u = 0} := by rfl
@[simp, grind =] theorem pbBarrier_apply (s : ℝ) :
    pbBarrier s = sInf {u ∈ Set.Ioo (pbVelPlus s) s | pbPotentialZero s u = 0} := by rfl
theorem pbBarrier_spec {s : ℝ} (hs : 1 < s) :
    pbBarrier s ∈ Set.Ioo (pbVelPlus s) s ∧ pbPotentialZero s (pbBarrier s) = 0 := by
  obtain ⟨u₀, hu₀, huniq⟩ := existsUnique_pbPotentialZero_eq_zero hs
  rw [pbBarrier_apply, show {u ∈ Set.Ioo (pbVelPlus s) s | pbPotentialZero s u = 0} = {u₀} from
    Set.ext fun u ↦ ⟨fun h ↦ huniq u h, fun h ↦ by rwa [Set.mem_singleton_iff.mp h]⟩,
    csInf_singleton]; exact hu₀
/-- Strict potential maximum at `0` on `(-∞, pbBarrier s)` and strict minimum at `pbVelPlus s`
on `[0, s)` (`s > 1`). -/
theorem pbPotentialZero_extrema {s : ℝ} (hs : 1 < s) :
    (∀ u < pbBarrier s, u ≠ 0 → pbPotentialZero s u < pbPotentialZero s 0) ∧
      (∀ u ∈ Set.Ico 0 s, u ≠ pbVelPlus s →
        pbPotentialZero s (pbVelPlus s) < pbPotentialZero s u) := by
  obtain ⟨hm_ic, ha_cc, hm_co⟩ := pbPotentialZero_mono hs; obtain ⟨hb, hbz⟩ := pbBarrier_spec hs
  refine ⟨fun u hu hne ↦ (lt_or_gt_of_ne hne).elim (fun h ↦ hm_ic h.le le_rfl h) fun h ↦
    (le_or_gt u (pbVelPlus s)).elim
      (fun huv ↦ ha_cc ⟨le_rfl, (pbVelPlus_pos hs).le⟩ ⟨h.le, huv⟩ h) fun huv ↦ ?_,
    fun u hu hne ↦ (lt_or_gt_of_ne hne).elim
      (fun h ↦ ha_cc ⟨hu.1, h.le⟩ ⟨(pbVelPlus_pos hs).le, le_rfl⟩ h)
      fun h ↦ hm_co ⟨le_rfl, pbVelPlus_lt_self s⟩ ⟨h.le, hu.2⟩ h⟩
  rw [pbPotentialZero_zero (zero_lt_one.trans hs), ← hbz]
  exact hm_co ⟨huv.le, hu.trans hb.2⟩ ⟨hb.1.le, hb.2⟩ hu
/-- Verification of `(H_{φ0})`–`(H_{φ3})` (`HasBistableForceHyp`) for `pbForce s` (`s > 1`). -/
theorem hasBistableForceHyp_pbForce {s : ℝ} (hs : 1 < s) :
    HasBistableForceHyp (pbForce s) 0 (pbVelPlus s) (pbBarrier s) := by
  have hs0 : 0 < s := zero_lt_one.trans hs; obtain ⟨hb, hbz⟩ := pbBarrier_spec hs
  rw [hasBistableForceHyp_iff]
  refine ⟨pbVelPlus_pos hs, hb.1, pbForce_zero s, pbForce_pbVelPlus s, (pbForce_sign hs).2.1,
    fun u hu ↦ (pbForce_sign hs).2.2 u ⟨hu.1, lt_of_le_of_lt hu.2 hb.2⟩,
    deriv_pbForce_zero_neg hs, by rw [deriv_pbForce_pbVelPlus]; exact pbAlpha_pos hs, ?_⟩
  rw [← bistablePotential_apply, ← bistablePotential_apply, bistablePotential_pbForce_eq hs0 hb.2,
    bistablePotential_pbForce_eq hs0 hs0, hbz, pbPotentialZero_zero hs0]
private lemma pb_ode_bounds {s c : ℝ} {u_p : ℝ → ℝ} (hs : 1 < s) (hc : 0 < c)
    (hode : ODE.IsDampedSecondOrderSolution (pbForce s) c u_p) (hu_lt : ∀ τ, u_p τ < s)
    (hu_bot : Tendsto u_p atBot (𝓝 0)) (hu_top : Tendsto u_p atTop (𝓝 (pbVelPlus s))) :
    ODE.IsDampedSecondOrderSolution
        (twForce (phiStress (pbForce s) 0 (pbVelPlus s)) 0 (phiSpeed (pbForce s) (pbVelPlus s)))
        c u_p ∧ (∀ τ, u_p τ ∈ Set.Ioo 0 (pbBarrier s)) ∧
      Tendsto (deriv u_p) atBot (𝓝 0) ∧ Tendsto (deriv u_p) atTop (𝓝 0) ∧
      Tendsto (deriv (deriv u_p)) atBot (𝓝 0) ∧ Tendsto (deriv (deriv u_p)) atTop (𝓝 0) := by
  have hB := hasBistableForceHyp_pbForce hs; obtain ⟨hrh, _, _, hoE, _⟩ := hB.elasticity_embedding
  have htw := (twForce_phiStress (pbForce_zero s) (pbVelPlus s)).symm ▸ hode
  obtain ⟨hIoo, _, _, hd1, hd2, hdd1, hdd2⟩ := range_mem_Ioo_of_isDampedSecondOrderSolution
    isOpen_Iio (convex_Iio s) (fun _ hu ↦ lt_of_le_of_lt hu.2 (pbBarrier_spec hs).1.2)
    (contDiffOn_phiStress 0 (pbVelPlus s) (contDiffOn_pbForce s))
    hB.lt_mid hrh hoE hc htw hu_lt hu_bot hu_top; exact ⟨htw, hIoo, hd1, hd2, hdd1, hdd2⟩
/-- Right-moving Peregrine–Boussinesq traveling-wave predicate (`s > 1`). -/
def IsPeregrineTravelingWave (ε δ s : ℝ) (η_p u_p : ℝ → ℝ) : Prop := 0 < ε ∧ 0 < δ ∧
  IsPeregrineBoussinesqSol ε δ (fun t x ↦ -η_p (-(x - s * t) / Real.sqrt (s * δ)))
    (fun t x ↦ u_p (-(x - s * t) / Real.sqrt (s * δ))) ∧ (∀ τ, u_p τ < s) ∧
  Tendsto η_p atBot (𝓝 0) ∧ Tendsto η_p atTop (𝓝 (-pbElevPlus s)) ∧ Tendsto u_p atBot (𝓝 0) ∧
  Tendsto u_p atTop (𝓝 (pbVelPlus s)) ∧ Tendsto (deriv u_p) atBot (𝓝 0) ∧
  Tendsto (deriv u_p) atTop (𝓝 0) ∧ Tendsto (deriv (deriv u_p)) atBot (𝓝 0) ∧
  Tendsto (deriv (deriv u_p)) atTop (𝓝 0)
theorem isPeregrineTravelingWave_def (ε δ s : ℝ) (η_p u_p : ℝ → ℝ) :
    IsPeregrineTravelingWave ε δ s η_p u_p = (0 < ε ∧ 0 < δ ∧
      IsPeregrineBoussinesqSol ε δ (fun t x ↦ -η_p (-(x - s * t) / Real.sqrt (s * δ)))
        (fun t x ↦ u_p (-(x - s * t) / Real.sqrt (s * δ))) ∧ (∀ τ, u_p τ < s) ∧
      Tendsto η_p atBot (𝓝 0) ∧ Tendsto η_p atTop (𝓝 (-pbElevPlus s)) ∧ Tendsto u_p atBot (𝓝 0) ∧
      Tendsto u_p atTop (𝓝 (pbVelPlus s)) ∧ Tendsto (deriv u_p) atBot (𝓝 0) ∧
      Tendsto (deriv u_p) atTop (𝓝 0) ∧ Tendsto (deriv (deriv u_p)) atBot (𝓝 0) ∧
      Tendsto (deriv (deriv u_p)) atTop (𝓝 0)) := by rfl
@[simp, grind =] theorem isPeregrineTravelingWave_iff {ε δ s : ℝ} {η_p u_p : ℝ → ℝ} :
    IsPeregrineTravelingWave ε δ s η_p u_p ↔ 0 < ε ∧ 0 < δ ∧
      IsPeregrineBoussinesqSol ε δ (fun t x ↦ -η_p (-(x - s * t) / Real.sqrt (s * δ)))
        (fun t x ↦ u_p (-(x - s * t) / Real.sqrt (s * δ))) ∧ (∀ τ, u_p τ < s) ∧
      Tendsto η_p atBot (𝓝 0) ∧ Tendsto η_p atTop (𝓝 (-pbElevPlus s)) ∧ Tendsto u_p atBot (𝓝 0) ∧
      Tendsto u_p atTop (𝓝 (pbVelPlus s)) ∧ Tendsto (deriv u_p) atBot (𝓝 0) ∧
      Tendsto (deriv u_p) atTop (𝓝 0) ∧ Tendsto (deriv (deriv u_p)) atBot (𝓝 0) ∧
      Tendsto (deriv (deriv u_p)) atTop (𝓝 0) := by rfl
/-- Equivalence between `-s η - u + η u = 0` and `u < s ∧ η = -u / (s - u)` (`s > 0`). -/
theorem pb_elevation_rel_iff {s : ℝ} {η_p u_p : ℝ → ℝ} (hs : 0 < s) (hu_cont : Continuous u_p)
    (hu_bot : Tendsto u_p atBot (𝓝 0)) : (∀ τ, -s * η_p τ - u_p τ + η_p τ * u_p τ = 0) ↔
      (∀ τ, u_p τ < s) ∧ (∀ τ, η_p τ = -u_p τ / (s - u_p τ)) := by
  refine ⟨fun hrel ↦ ?_, fun ⟨hlt, heq⟩ τ ↦ ?_⟩
  · have hne : ∀ τ, u_p τ ≠ s := fun τ heq ↦ by have h := hrel τ; rw [heq] at h; linarith
    have hlt : ∀ τ, u_p τ < s := fun τ ↦ by
      by_contra hge; obtain ⟨τ₀, hτ₀⟩ := (hu_bot.eventually (Iio_mem_nhds hs)).exists
      obtain ⟨τ₁, _, hτ₁⟩ := intermediate_value_uIcc hu_cont.continuousOn
        ⟨min_le_iff.mpr (Or.inl hτ₀.le), le_max_iff.mpr (Or.inr (not_lt.mp hge))⟩; exact hne τ₁ hτ₁
    exact ⟨hlt, fun τ ↦
      (eq_div_iff (sub_ne_zero.mpr (hlt τ).ne')).mpr (by linear_combination -(hrel τ))⟩
  · rw [heq τ]; field_simp [sub_ne_zero.mpr (hlt τ).ne']; ring
private lemma hasDerivAt_pb_x {f : ℝ → ℝ} {s t r : ℝ} (hr : r ≠ 0) (hf : Differentiable ℝ f)
    (x : ℝ) : HasDerivAt (fun z ↦ f (-(z - s * t) / r)) (-deriv f (-(x - s * t) / r) * r⁻¹) x := by
  have hlin : HasDerivAt (fun z ↦ -(z - s * t) / r) (-r⁻¹) x :=
    ((((hasDerivAt_id x).sub_const (s * t)).neg).div_const r).congr_deriv (by field_simp [hr])
  exact ((hf _).hasDerivAt.comp x hlin).congr_deriv (by ring)
private lemma hasDerivAt_pb_t {f : ℝ → ℝ} {s x r : ℝ} (hf : Differentiable ℝ f) (t : ℝ) :
    HasDerivAt (fun t' ↦ f (-(x - s * t') / r)) (deriv f (-(x - s * t) / r) * (s / r)) t := by
  have hlin : HasDerivAt (fun t' ↦ -(x - s * t') / r) (s / r) t :=
    (((((hasDerivAt_id t).const_mul s).const_sub x).neg).div_const r).congr_deriv (by ring)
  exact (hf _).hasDerivAt.comp t hlin
private lemma diff_of_ansatz0 {f : ℝ → ℝ} {s r : ℝ} (hr : r ≠ 0)
    (h : ∀ x, DifferentiableAt ℝ (fun z ↦ f (-(z - s * 0) / r)) x) : Differentiable ℝ f :=
  fun τ ↦ ((h (-τ * r)).comp τ (differentiableAt_id.neg.mul_const r)).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ by dsimp [Function.comp_def]; congr 1; field_simp [hr]; ring)
private lemma ansatz_sol_iff {ε δ s r : ℝ} {η_p u_p : ℝ → ℝ}
    (hr_ne : r ≠ 0) (hr_sq : r ^ 2 = s * δ) (hη : Differentiable ℝ η_p) (hu : Differentiable ℝ u_p)
    (hdu : Differentiable ℝ (deriv u_p)) (hddu : Differentiable ℝ (deriv (deriv u_p))) :
    IsPeregrineBoussinesqSol ε δ (fun t x ↦ -η_p (-(x - s * t) / r))
        (fun t x ↦ u_p (-(x - s * t) / r)) ↔
      (∀ τ, -s * deriv η_p τ - deriv u_p τ + (deriv η_p τ * u_p τ + η_p τ * deriv u_p τ) = 0) ∧
        (∀ τ, deriv (deriv (deriv u_p)) τ + (ε / r) * deriv (deriv u_p) τ -
          s * deriv u_p τ - deriv η_p τ + u_p τ * deriv u_p τ = 0) := by
  have hdr : δ * (s / r ^ 3) = r⁻¹ := by rw [← mul_div_assoc, mul_comm δ s, ← hr_sq]; field_simp
  have hdr' : ∀ a : ℝ, δ * (a * (s / r ^ 3)) = a * r⁻¹ := fun a ↦ by
    rw [← mul_assoc, mul_comm δ a, mul_assoc, hdr]
  have htau0 : ∀ τ, -(-τ * r - s * 0) / r = τ := fun τ ↦ by field_simp [hr_ne]; ring
  have hEx : ∀ t x, HasDerivAt (fun z ↦ -η_p (-(z - s * t) / r))
      (deriv η_p (-(x - s * t) / r) * r⁻¹) x := fun t x ↦
    ((hasDerivAt_pb_x hr_ne hη x).neg).congr_deriv (by ring)
  have hUx : ∀ t x, HasDerivAt (fun z ↦ u_p (-(z - s * t) / r))
      (-deriv u_p (-(x - s * t) / r) * r⁻¹) x := fun t x ↦ hasDerivAt_pb_x hr_ne hu x
  have hUxx : ∀ t x, HasDerivAt (deriv (fun z ↦ u_p (-(z - s * t) / r)))
      (deriv (deriv u_p) (-(x - s * t) / r) * (r ^ 2)⁻¹) x := fun t x ↦ by
    rw [funext fun y ↦ (hUx t y).deriv]
    exact (((hasDerivAt_pb_x hr_ne hdu x).neg).mul_const r⁻¹).congr_deriv (by field_simp [hr_ne])
  have hUxxt : ∀ t x, HasDerivAt (fun t' ↦ deriv (deriv (fun z ↦ u_p (-(z - s * t') / r))) x)
      (deriv (deriv (deriv u_p)) (-(x - s * t) / r) * (s / r ^ 3)) t := fun t x ↦ by
    rw [funext fun t' ↦ (hUxx t' x).deriv]
    exact ((hasDerivAt_pb_t hddu t).mul_const (r ^ 2)⁻¹).congr_deriv (by field_simp [hr_ne])
  have hprod : ∀ t x, HasDerivAt (fun y ↦ -η_p (-(y - s * t) / r) * u_p (-(y - s * t) / r))
      ((deriv η_p (-(x - s * t) / r) * u_p (-(x - s * t) / r) +
        η_p (-(x - s * t) / r) * deriv u_p (-(x - s * t) / r)) * r⁻¹) x := fun t x ↦
    ((hEx t x).mul (hUx t x)).congr_deriv (by ring)
  refine ⟨fun hsol ↦ ⟨fun τ ↦ ?_, fun τ ↦ ?_⟩, fun ⟨h1, h2⟩ t x ↦ ?_⟩
  · have heq := ((hasDerivAt_pb_t (s := s) (x := -τ * r) (r := r) hη 0).neg).unique
      (hsol 0 (-τ * r)).2.2.2.2.1; dsimp only at heq
    rw [(hUx 0 (-τ * r)).deriv, (hprod 0 (-τ * r)).deriv, htau0] at heq
    have hm := congrArg (· * r) heq; field_simp [hr_ne] at hm; linarith
  · have heq := (hasDerivAt_pb_t (s := s) (x := -τ * r) (r := r) hu 0).unique
      (hsol 0 (-τ * r)).2.2.2.2.2; dsimp only at heq
    rw [(hEx 0 (-τ * r)).deriv, (hUxx 0 (-τ * r)).deriv, (hUx 0 (-τ * r)).deriv,
      (hUxxt 0 (-τ * r)).deriv, htau0, hdr'] at heq
    have hm := congrArg (· * r) heq; field_simp [hr_ne] at hm ⊢; linarith
  · refine ⟨hasDerivAt_self (hEx t x), hasDerivAt_self (hUx t x), hasDerivAt_self (hUxx t x),
      hasDerivAt_self (hUxxt t x), ((hasDerivAt_pb_t hη t).neg).congr_deriv ?_,
      (hasDerivAt_pb_t hu t).congr_deriv ?_⟩
    · dsimp only; rw [(hUx t x).deriv, (hprod t x).deriv]
      have h1τ := congrArg (· * r⁻¹) (h1 (-(x - s * t) / r)); field_simp [hr_ne] at h1τ ⊢; linarith
    · dsimp only; rw [(hEx t x).deriv, (hUxx t x).deriv, (hUx t x).deriv, (hUxxt t x).deriv, hdr']
      have h2τ := congrArg (· * r⁻¹) (h2 (-(x - s * t) / r)); field_simp [hr_ne] at h2τ ⊢; linarith
private lemma eq_zero_of_hasDerivAt_zero {F : ℝ → ℝ} (hF : ∀ τ, HasDerivAt F 0 τ)
    (h0 : Tendsto F atBot (𝓝 0)) (τ : ℝ) : F τ = 0 :=
  tendsto_nhds_unique (tendsto_const_nhds.congr fun z ↦
    is_const_of_deriv_eq_zero (fun w ↦ (hF w).differentiableAt) (fun w ↦ (hF w).deriv) τ z) h0
/-- Bidirectional ODE–PDE reduction (`s > 1`, `ε > 0`, `δ > 0`): `(η_p, u_p)` is a
Peregrine–Boussinesq traveling wave iff `u_p < s`, `η_p = -u_p / (s - u_p)`, and `u_p` solves
`u_p'' + (ε / √(s δ)) u_p' + pbForce s (u_p) = 0` with `u_p(-∞) = 0`, `u_p(+∞) = pbVelPlus s`. -/
theorem isPeregrineTravelingWave_iff_ode {ε δ s : ℝ} {η_p u_p : ℝ → ℝ}
    (hs : 1 < s) (hε : 0 < ε) (hδ : 0 < δ) : IsPeregrineTravelingWave ε δ s η_p u_p ↔
      (∀ τ, u_p τ < s) ∧ (∀ τ, η_p τ = -u_p τ / (s - u_p τ)) ∧
        ODE.IsDampedSecondOrderSolution (pbForce s) (ε / Real.sqrt (s * δ)) u_p ∧
        Tendsto u_p atBot (𝓝 0) ∧ Tendsto u_p atTop (𝓝 (pbVelPlus s)) := by
  have hs0 : 0 < s := zero_lt_one.trans hs; have hsd : 0 < s * δ := mul_pos hs0 hδ
  let r : ℝ := Real.sqrt (s * δ); have hr_pos : 0 < r := Real.sqrt_pos.mpr hsd
  have hr_ne : r ≠ 0 := hr_pos.ne'; let c : ℝ := ε / r
  refine ⟨fun htw ↦ ?_, fun ⟨hu_lt, hη_eq, hode, hu_bot, hu_top⟩ ↦ ?_⟩
  · rcases htw with ⟨_, _, hsol, hu_lt, hη_bot, _, hu_bot, hu_top, hdu_bot, _, hddu_bot, _⟩
    have hη_diff : Differentiable ℝ η_p := by simpa using
      (diff_of_ansatz0 (f := fun z ↦ -η_p z) hr_ne fun x ↦ (hsol 0 x).1.differentiableAt).neg
    have hu_diff := diff_of_ansatz0 hr_ne fun x ↦ (hsol 0 x).2.1.differentiableAt
    have hdu_diff : Differentiable ℝ (deriv u_p) := by
      have h := (diff_of_ansatz0 (f := fun z ↦ -deriv u_p z * r⁻¹) (s := s) hr_ne fun x ↦ by
        have hx := (hsol 0 x).2.2.1.differentiableAt
        rwa [funext fun y ↦ (hasDerivAt_pb_x (s := s) (t := 0) hr_ne hu_diff y).deriv]
          at hx).mul_const (-r)
      exact fun τ ↦ (h τ).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
        dsimp; field_simp [hr_ne])
    have hddu_diff : Differentiable ℝ (deriv (deriv u_p)) := fun τ ↦ by
      have hUdd : ∀ t, deriv (deriv (fun x ↦ u_p (-(x - s * t) / r))) 0 =
          (r ^ 2)⁻¹ * deriv (deriv u_p) (s * t / r) := fun t ↦ by
        have h1 := (((hasDerivAt_pb_x (s := s) (t := t) hr_ne hdu_diff 0).neg).mul_const r⁻¹)
          |>.congr_of_eventuallyEq (Eventually.of_forall fun y ↦
            (hasDerivAt_pb_x (s := s) (t := t) hr_ne hu_diff y).deriv)
        rw [h1.deriv, show -(0 - s * t) / r = s * t / r by ring]; field_simp [hr_ne]
      exact ((((hsol (τ * r / s) 0).2.2.2.1.differentiableAt.comp τ
        ((differentiableAt_id.mul_const r).div_const s)).const_mul (r ^ 2))).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by dsimp [Function.comp_def]; rw [hUdd (z * r / s),
          show s * (z * r / s) / r = z by field_simp [hs0.ne', hr_ne]]; field_simp [hr_ne])
    obtain ⟨hrel_d, hG_d⟩ := (ansatz_sol_iff hr_ne (Real.sq_sqrt hsd.le) hη_diff hu_diff hdu_diff
      hddu_diff).mp hsol
    have hrel_zero : ∀ τ, -s * η_p τ - u_p τ + η_p τ * u_p τ = 0 :=
      eq_zero_of_hasDerivAt_zero (fun τ ↦
        ((((hη_diff τ).hasDerivAt.const_mul (-s)).sub (hu_diff τ).hasDerivAt).add
          ((hη_diff τ).hasDerivAt.mul (hu_diff τ).hasDerivAt)).congr_deriv (hrel_d τ))
        (by simpa using ((hη_bot.const_mul (-s)).sub hu_bot).add (hη_bot.mul hu_bot))
    have hη_eq := ((pb_elevation_rel_iff hs0 hu_diff.continuous hu_bot).mp hrel_zero).2
    let G (z : ℝ) : ℝ := deriv (deriv u_p) z + c * deriv u_p z - s * u_p z - η_p z + u_p z ^ 2 / 2
    have hG_zero : ∀ τ, G τ = 0 := eq_zero_of_hasDerivAt_zero (F := G)
      (fun τ ↦ (((((hddu_diff τ).hasDerivAt.add ((hdu_diff τ).hasDerivAt.const_mul c)).sub
        ((hu_diff τ).hasDerivAt.const_mul s)).sub (hη_diff τ).hasDerivAt).add
        (((hu_diff τ).hasDerivAt.pow 2).div_const 2)).congr_deriv
        (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; linear_combination hG_d τ))
      (by simpa using ((((hddu_bot.add (hdu_bot.const_mul c)).sub
        (hu_bot.const_mul s)).sub hη_bot).add ((hu_bot.pow 2).div_const 2)))
    refine ⟨hu_lt, hη_eq, fun τ ↦ ⟨(hu_diff τ).hasDerivAt, ?_⟩, hu_bot, hu_top⟩
    have hGτ := hG_zero τ; rw [show -c * deriv u_p τ - pbForce s (u_p τ) = deriv (deriv u_p) τ by
      rw [pbForce_apply]; dsimp [G] at hGτ; rw [hη_eq τ] at hGτ; linear_combination -hGτ]
    exact (hdu_diff τ).hasDerivAt
  · obtain ⟨_, _, hdu_bot, hdu_top, hddu_bot, hddu_top⟩ :=
      pb_ode_bounds hs (div_pos hε hr_pos) hode hu_lt hu_bot hu_top
    have hη_fun : η_p = fun τ ↦ -u_p τ / (s - u_p τ) := funext hη_eq
    have hη_has : ∀ τ, HasDerivAt η_p (-s * deriv u_p τ / (s - u_p τ) ^ 2) τ := fun τ ↦ by
      have hsub_ne : s - u_p τ ≠ 0 := sub_ne_zero.mpr (hu_lt τ).ne'; rw [hη_fun]
      exact (((hode.hasDerivAt τ).neg).div ((hode.hasDerivAt τ).const_sub s) hsub_ne).congr_deriv
        (by dsimp only [Pi.neg_apply]; field_simp [hsub_ne]; ring)
    have hddu_fun : deriv (deriv u_p) = fun z ↦
        -c * deriv u_p z + s * u_p z + η_p z - (1 / 2) * (u_p z) ^ 2 :=
      funext fun z ↦ by rw [hode.deriv_deriv_eq z, pbForce_apply, hη_eq z]; ring
    have hdddu_has : ∀ τ, HasDerivAt (deriv (deriv u_p))
        (-c * deriv (deriv u_p) τ + s * deriv u_p τ + deriv η_p τ - u_p τ * deriv u_p τ) τ := by
      intro τ
      have h1 : HasDerivAt (fun z ↦ -c * deriv u_p z) (-c * deriv (deriv u_p) τ) τ := by
        have hd := (hode.hasDerivAt_deriv τ).const_mul (-c); rwa [← hode.deriv_deriv_eq τ] at hd
      exact ((((h1.add ((hode.hasDerivAt τ).const_mul s)).add (hη_has τ)).sub
        (((hode.hasDerivAt τ).pow 2).const_mul (1 / 2))).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by dsimp; rw [hddu_fun])).congr_deriv
        (by rw [(hη_has τ).deriv]; simp; ring)
    have hsol := (ansatz_sol_iff hr_ne (Real.sq_sqrt hsd.le) (fun τ ↦ (hη_has τ).differentiableAt)
      hode.differentiable (fun τ ↦ (hode.hasDerivAt_deriv τ).differentiableAt)
      (fun τ ↦ (hdddu_has τ).differentiableAt)).mpr ⟨fun τ ↦ by
        rw [(hη_has τ).deriv, hη_eq τ]; field_simp [sub_ne_zero.mpr (hu_lt τ).ne']; ring,
      fun τ ↦ by rw [(hdddu_has τ).deriv]; dsimp [c]; ring⟩
    have hη_lim : ∀ {l : Filter ℝ} {a : ℝ}, a < s → Tendsto u_p l (𝓝 a) →
        Tendsto η_p l (𝓝 (-a / (s - a))) := fun ha hlim ↦ by
      rw [hη_fun]; exact (hlim.neg).div ((tendsto_const_nhds (x := s)).sub hlim)
        (sub_ne_zero.mpr ha.ne')
    exact ⟨hε, hδ, hsol, hu_lt, by simpa using hη_lim hs0 hu_bot,
      by simpa [pbElevPlus_apply, neg_div] using hη_lim (pbVelPlus_lt_self s) hu_top,
      hu_bot, hu_top, hdu_bot, hdu_top, hddu_bot, hddu_top⟩
end PotentialAndReduction

/-! ### 3. Existence, Uniqueness, Regime Dichotomy, `s < -1` Symmetry, and `s = 2` Witness -/
section ExistenceAndDichotomy

private lemma abs_saddleAlphaRight_pbForce {s : ℝ} (hs : 1 < s) :
    |saddleAlphaRight (phiStress (pbForce s) 0 (pbVelPlus s)) (pbVelPlus s)
      (phiSpeed (pbForce s) (pbVelPlus s))| = pbAlpha s := by
  have hd_diff := (hasDerivAt_pbForce (pbVelPlus_lt_self s)).differentiableAt
  rw [saddleAlphaRight_apply, deriv_phiStress hd_diff, deriv_pbForce_pbVelPlus,
    show phiSpeed (pbForce s) (pbVelPlus s) ^ 2 - pbAlpha s -
      phiSpeed (pbForce s) (pbVelPlus s) ^ 2 = -pbAlpha s by ring,
    abs_neg, abs_of_pos (pbAlpha_pos hs)]
private lemma pb_tw_embed {ε δ s : ℝ} {η_p u_p : ℝ → ℝ} (hs : 1 < s)
    (htw : IsPeregrineTravelingWave ε δ s η_p u_p) : 0 < s * δ ∧ 0 < ε / Real.sqrt (s * δ) ∧
      ODE.IsDampedSecondOrderSolution (twForce (phiStress (pbForce s) 0 (pbVelPlus s)) 0
        (phiSpeed (pbForce s) (pbVelPlus s))) (ε / Real.sqrt (s * δ)) u_p ∧
      Tendsto u_p atBot (𝓝 0) ∧ Tendsto u_p atTop (𝓝 (pbVelPlus s)) := by
  obtain ⟨hu_lt, _, hode, hu_bot, hu_top⟩ :=
    (isPeregrineTravelingWave_iff_ode hs htw.1 htw.2.1).mp htw
  have hsd := mul_pos (zero_lt_one.trans hs) htw.2.1
  have hc := div_pos htw.1 (Real.sqrt_pos.mpr hsd)
  exact ⟨hsd, hc, (pb_ode_bounds hs hc hode hu_lt hu_bot hu_top).1, hu_bot, hu_top⟩
/-- Underdamped undular-bore regime (`ε² < 4 δ s α(s)`): oscillatory tail as `τ → +∞`. -/
theorem oscillatory_tail_of_peregrine_underdamped {ε δ s : ℝ} {η_p u_p : ℝ → ℝ}
    (hs : 1 < s) (htw : IsPeregrineTravelingWave ε δ s η_p u_p)
    (hunder : ε ^ 2 < 4 * δ * s * pbAlpha s) :
    ∀ T : ℝ, (∃ τ₁ > T, pbVelPlus s < u_p τ₁) ∧ (∃ τ₂ > T, u_p τ₂ < pbVelPlus s) := by
  obtain ⟨hsd, _, hode, hu_bot, hu_top⟩ := pb_tw_embed hs htw
  have hB := hasBistableForceHyp_pbForce hs; obtain ⟨hrh, hL, _, _, _⟩ := hB.elasticity_embedding
  refine oscillatory_tail_of_underdamped_twoShock isOpen_Iio (pbVelPlus_lt_self s)
    (contDiffOn_phiStress 0 (pbVelPlus s) (contDiffOn_pbForce s)) hB.lt_mid hrh hL ?_ hode hu_bot
    hu_top; rw [abs_saddleAlphaRight_pbForce hs, div_pow, Real.sq_sqrt hsd.le, div_lt_iff₀ hsd]
  linarith
private lemma strictMonoOn_deriv_pbForce {s : ℝ} (hs : 0 < s) :
    StrictMonoOn (deriv (pbForce s)) (Set.Iio s) := by
  intro u₁ hu₁ u₂ hu₂ h12
  rw [deriv_pbForce hu₁, deriv_pbForce hu₂]
  have hdiff1 : 0 < s - u₁ := sub_pos.mpr hu₁
  have hdiff2 : 0 < s - u₂ := sub_pos.mpr hu₂
  have heq : ∀ u : ℝ, u ≠ s → ((u - s) ^ 3 + s) / (u - s) ^ 2 = (u - s) + s / (s - u) ^ 2 := by
    intro u hu
    have hne : s - u ≠ 0 := sub_ne_zero.mpr hu.symm
    have hne' : u - s ≠ 0 := sub_ne_zero.mpr hu
    field_simp [hne, hne']; ring
  rw [heq u₁ (ne_of_lt hu₁), heq u₂ (ne_of_lt hu₂)]
  have hsq : (s - u₂) ^ 2 < (s - u₁) ^ 2 := by nlinarith
  have hdiv : s / (s - u₁) ^ 2 < s / (s - u₂) ^ 2 :=
    div_lt_div_of_pos_left hs (sq_pos_of_pos hdiff2) hsq
  linarith

private lemma neg_pbForce_lt_pbAlpha_mul {s u : ℝ} (hs : 1 < s) (hu : u < pbVelPlus s) :
    -pbForce s u < pbAlpha s * (pbVelPlus s - u) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hup_lt : pbVelPlus s < s := pbVelPlus_lt_self s
  have hcont : ContinuousOn (pbForce s) (Set.Icc u (pbVelPlus s)) :=
    (contDiffOn_pbForce s).continuousOn.mono fun x hx ↦ hx.2.trans_lt hup_lt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (pbForce s) (deriv (pbForce s)) hu hcont
    fun x hx ↦ hasDerivAt_self (hasDerivAt_pbForce (hx.2.trans hup_lt))
  have hmono : deriv (pbForce s) ξ < pbAlpha s := by
    rw [← deriv_pbForce_pbVelPlus s]
    exact strictMonoOn_deriv_pbForce hs0 (hξ.2.trans hup_lt) hup_lt hξ.2
  rw [pbForce_pbVelPlus, zero_sub] at hslope
  have hsub_pos : 0 < pbVelPlus s - u := sub_pos.mpr hu
  have hlt : -pbForce s u / (pbVelPlus s - u) < pbAlpha s := by linarith [hslope, hmono]
  exact (div_lt_iff₀ hsub_pos).mp hlt

private lemma pb_deriv_ne_zero_at_velPlus {s c : ℝ} {u_p : ℝ → ℝ} (hs : 1 < s)
    (hu_ode : ODE.IsDampedSecondOrderSolution (pbForce s) c u_p)
    (hu_bot : Tendsto u_p atBot (𝓝 0)) {τ₀ : ℝ} (h0 : u_p τ₀ = pbVelPlus s) :
    deriv u_p τ₀ ≠ 0 := by
  intro h1
  let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.2, -c * p.2 - pbForce s p.1)
  have hφ_at : ContDiffAt ℝ 1 (pbForce s) (pbVelPlus s) :=
    (contDiffOn_pbForce s).contDiffAt (isOpen_Iio.mem_nhds (pbVelPlus_lt_self s))
  have hF_cd : ContDiffAt ℝ 1 F (pbVelPlus s, (0 : ℝ)) :=
    contDiffAt_snd.prodMk ((contDiffAt_const.mul contDiffAt_snd).sub
      (hφ_at.comp (pbVelPlus s, (0 : ℝ)) contDiffAt_fst))
  obtain ⟨K, t, ht_mem, hF_lip⟩ := hF_cd.exists_lipschitzOnWith
  let B : Set ℝ := {τ : ℝ | u_p τ = pbVelPlus s ∧ deriv u_p τ = 0}
  have hB_open : IsOpen B := by
    rw [isOpen_iff_mem_nhds]; intro τ₁ hτ₁
    have hγ_t : ∀ᶠ τ in 𝓝 τ₁, (u_p τ, deriv u_p τ) ∈ t :=
      (hu_ode.continuous.prodMk hu_ode.continuous_deriv).continuousAt.eventually
        (by simpa [hτ₁.1, hτ₁.2] using ht_mem)
    exact (ODE_solution_unique_of_eventually (v := fun _ ↦ F) (s := fun _ ↦ t)
      (Eventually.of_forall fun _ ↦ hF_lip)
      (hγ_t.mono fun τ hτ ↦ ⟨by
        simpa [F] using
          ((hu_ode.hasDerivAt τ).hasFDerivAt.prodMk
            (hu_ode.hasDerivAt_deriv τ).hasFDerivAt).hasDerivAt, hτ⟩)
      (Eventually.of_forall fun τ ↦ ⟨by
        have hF0 : F (pbVelPlus s, (0 : ℝ)) = 0 :=
          Prod.ext rfl (by simp only [F, mul_zero, zero_sub, neg_zero, pbForce_pbVelPlus,
            Prod.snd_zero])
        rw [hF0]; exact hasDerivAt_const τ (pbVelPlus s, (0 : ℝ)), mem_of_mem_nhds ht_mem⟩)
      (Prod.ext hτ₁.1 hτ₁.2)).mono fun τ hτ ↦ ⟨congrArg Prod.fst hτ, congrArg Prod.snd hτ⟩
  have hall : ∀ τ : ℝ, u_p τ = pbVelPlus s := fun τ ↦
    ((isClopen_iff.mp ⟨(isClosed_eq hu_ode.continuous continuous_const).inter
      (isClosed_eq hu_ode.continuous_deriv continuous_const), hB_open⟩).resolve_left
      (Set.Nonempty.ne_empty ⟨τ₀, h0, h1⟩) ▸ Set.mem_univ τ).1
  linarith [tendsto_nhds_unique hu_bot (tendsto_const_nhds.congr fun q ↦ (hall q).symm),
    pbVelPlus_pos hs]

private lemma pb_stay_below_of_cross_neg {s c : ℝ} {u_p : ℝ → ℝ} (hs : 1 < s)
    (hc_ge : 4 * pbAlpha s ≤ c ^ 2) (hu_ode : ODE.IsDampedSecondOrderSolution (pbForce s) c u_p)
    {s₀ : ℝ} (hs₀ : u_p s₀ = pbVelPlus s) (hds₀ : deriv u_p s₀ < 0) :
    ∀ t > s₀, u_p t < pbVelPlus s := by
  intro t₂ ht₂
  by_contra hge
  push Not at hge
  let z : ℝ → ℝ := fun t ↦ pbVelPlus s - u_p t
  have hz_d : ∀ t, HasDerivAt z (-deriv u_p t) t := fun t ↦ (hu_ode.hasDerivAt t).const_sub _
  have hdz_eq : deriv z = fun t ↦ -deriv u_p t := funext fun t ↦ (hz_d t).deriv
  have hdz_d : ∀ t, HasDerivAt (deriv z) (c * deriv u_p t + pbForce s (u_p t)) t := fun t ↦ by
    rw [hdz_eq]
    exact ((hu_ode.hasDerivAt_deriv t).neg).congr_deriv (by ring)
  have hdz_cont : Continuous (deriv z) := by rw [hdz_eq]; exact hu_ode.continuous_deriv.neg
  have hdz_pos0 : 0 < deriv z s₀ := by rw [hdz_eq]; linarith
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.continuousAt_iff.mp (hdz_cont.continuousAt (x := s₀)) (deriv z s₀ / 2)
      (half_pos hdz_pos0)
  let t₀ : ℝ := s₀ + min (δ / 2) ((t₂ - s₀) / 2)
  have ht₀_gt : s₀ < t₀ := by
    dsimp [t₀]; linarith [lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr ht₂))]
  have ht₀_lt : t₀ < t₂ := by
    dsimp [t₀]; linarith [min_le_right (δ / 2) ((t₂ - s₀) / 2)]
  have hz_mono0 : StrictMonoOn z (Set.Icc s₀ t₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc s₀ t₀)
      (fun t _ ↦ (hz_d t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hdist : dist t s₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
      have hm : min (δ / 2) ((t₂ - s₀) / 2) ≤ δ / 2 := min_le_left _ _
      dsimp [t₀] at ht; linarith [ht.2]
    have hb := hδ_ball hdist
    rw [Real.dist_eq, abs_lt] at hb
    linarith
  have hz_pos_Ioc : ∀ t ∈ Set.Ioc s₀ t₀, 0 < z t := fun t ht ↦ by
    have hz0 : z s₀ = 0 := by dsimp [z]; linarith
    rw [← hz0]
    exact hz_mono0 (left_mem_Icc.mpr ht₀_gt.le) ⟨ht.1.le, ht.2⟩ ht.1
  let w : ℝ → ℝ := fun t ↦ Real.exp (c * t / 2) * z t
  let w' : ℝ → ℝ := fun t ↦ Real.exp (c * t / 2) * (deriv z t + (c / 2) * z t)
  have hexp_d : ∀ t, HasDerivAt (fun x ↦ Real.exp (c * x / 2))
      ((c / 2) * Real.exp (c * t / 2)) t := fun t ↦ by
    have h1 : HasDerivAt (fun x ↦ c * x / 2) (c / 2) t := by
      simpa using ((hasDerivAt_id t).const_mul c).div_const 2
    exact (h1.exp).congr_deriv (by ring)
  have hw_d : ∀ t, HasDerivAt w (w' t) t := fun t ↦ by
    have hmul := (hexp_d t).mul (hz_d t)
    refine hmul.congr_deriv ?_
    dsimp [w']
    rw [hdz_eq]
    ring
  have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun t ↦ (hw_d t).continuousAt
  have hw'_d : ∀ t, HasDerivAt w'
      (Real.exp (c * t / 2) * (pbForce s (u_p t) + (c ^ 2 / 4) * z t)) t := fun t ↦ by
    have hd_lin : HasDerivAt (fun x ↦ deriv z x + (c / 2) * z x)
        (c * deriv u_p t + pbForce s (u_p t) + (c / 2) * (-deriv u_p t)) t :=
      (hdz_d t).add (((hz_d t).const_mul (c / 2)).congr_deriv (by ring))
    have hmul := (hexp_d t).mul hd_lin
    refine hmul.congr_deriv ?_
    rw [hdz_eq]
    ring
  have hw'_cont : Continuous w' := continuous_iff_continuousAt.mpr fun t ↦ (hw'_d t).continuousAt
  let S : Set ℝ := {t ∈ Set.Icc t₀ t₂ | w t ≤ 0}
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le hw_cont continuous_const)
  have hS_ne : S.Nonempty := ⟨t₂, ⟨ht₀_lt.le, le_rfl⟩, by
    dsimp [w, z]; exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)⟩
  let t₁ : ℝ := sInf S
  have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne (bddBelow_Icc.mono fun _ h ↦ h.1)
  have ht₁_gt0 : t₀ < t₁ := by
    rcases eq_or_lt_of_le ht₁_mem.1.1 with h_eq | h_lt
    · have hw0 : 0 < w t₀ :=
        mul_pos (Real.exp_pos _) (hz_pos_Ioc t₀ ⟨ht₀_gt, le_rfl⟩)
      linarith [ht₁_mem.2, h_eq ▸ hw0]
    · exact h_lt
  have hbdd_below : ∀ t ∈ Set.Ioo s₀ t₁, 0 < z t := fun t ht ↦ by
    rcases le_or_gt t t₀ with hle | hgt
    · exact hz_pos_Ioc t ⟨ht.1, hle⟩
    · have ht_not : t ∉ S := notMem_of_lt_csInf ht.2 (bddBelow_Icc.mono fun _ h ↦ h.1)
      have ht_icc : t ∈ Set.Icc t₀ t₂ := ⟨hgt.le, ht.2.le.trans ht₁_mem.1.2⟩
      have hw_pos : 0 < w t := by
        by_contra hle; push Not at hle; exact ht_not ⟨ht_icc, hle⟩
      exact pos_of_mul_pos_right hw_pos (Real.exp_pos _).le
  have hw'_mono : StrictMonoOn w' (Set.Icc s₀ t₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc s₀ t₁) hw'_cont.continuousOn fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hw'_d t).deriv]
    have hz_pos : 0 < z t := hbdd_below t ht
    have hu_lt : u_p t < pbVelPlus s := by dsimp [z] at hz_pos; linarith
    have hforce := neg_pbForce_lt_pbAlpha_mul hs hu_lt
    have hc_gap : 0 ≤ (c ^ 2 / 4 - pbAlpha s) * z t :=
      mul_nonneg (by linarith) hz_pos.le
    have hsum : 0 < pbForce s (u_p t) + (c ^ 2 / 4) * z t := by
      dsimp [z] at hforce ⊢; linarith
    exact mul_pos (Real.exp_pos _) hsum
  have hw_mono : StrictMonoOn w (Set.Icc s₀ t₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc s₀ t₁) hw_cont.continuousOn fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hw_d t).deriv]
    have hw'_0 : 0 < w' s₀ := by
      have hz0 : z s₀ = 0 := by dsimp [z]; linarith
      dsimp [w']; rw [hz0, mul_zero, add_zero]
      exact mul_pos (Real.exp_pos _) hdz_pos0
    exact hw'_0.trans (hw'_mono ⟨le_rfl, (ht₀_gt.trans ht₁_gt0).le⟩ (Ioo_subset_Icc_self ht) ht.1)
  have hw0 : w s₀ = 0 := by dsimp [w, z]; rw [hs₀]; ring
  have hw1 : w s₀ < w t₁ :=
    hw_mono ⟨le_rfl, (ht₀_gt.trans ht₁_gt0).le⟩ ⟨(ht₀_gt.trans ht₁_gt0).le, le_rfl⟩
      (ht₀_gt.trans ht₁_gt0)
  linarith [ht₁_mem.2]

private lemma pb_tail_monotone_of_above {s c T₀ : ℝ} {u_p : ℝ → ℝ} (hs : 1 < s)
    (hu_ode : ODE.IsDampedSecondOrderSolution (pbForce s) c u_p)
    (hu_Ioo : ∀ τ, u_p τ ∈ Ioo 0 (pbBarrier s)) (hu_top : Tendsto u_p atTop (𝓝 (pbVelPlus s)))
    (habove : ∀ t ≥ T₀, pbVelPlus s < u_p t) :
    ∃ T₁ : ℝ, ∀ t ≥ T₁, pbVelPlus s < u_p t ∧ deriv u_p t < 0 := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (c * t) * deriv u_p t
  have hg_anti : StrictAntiOn g (Set.Ici T₀) := strictAntiOn_of_deriv_neg (convex_Ici T₀)
    ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).mul hu_ode.continuous_deriv).continuousOn
      fun t ht ↦ by
    rw [interior_Ici] at ht
    have hd : HasDerivAt g (Real.exp (c * t) * (-pbForce s (u_p t))) t :=
      ((by simpa [mul_comm] using ((hasDerivAt_id t).const_mul c).exp :
        HasDerivAt (fun r ↦ Real.exp (c * r)) (c * Real.exp (c * t)) t).mul
        (hu_ode.hasDerivAt_deriv t)).congr_deriv (by ring)
    rw [hd.deriv]
    have hf_pos : 0 < pbForce s (u_p t) := (pbForce_sign hs).2.2 (u_p t)
      ⟨habove t ht.le, (hu_Ioo t).2.trans (pbBarrier_spec hs).1.2⟩
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (neg_lt_zero.mpr hf_pos)
  obtain ⟨T₁, hT₁, hdu₁⟩ : ∃ T₁ ≥ T₀, deriv u_p T₁ < 0 := by
    by_contra hno; push Not at hno
    have hmono := monotoneOn_of_deriv_nonneg (convex_Ici T₀)
      hu_ode.continuous.continuousOn hu_ode.differentiable.differentiableOn fun t ht ↦ by
      rw [interior_Ici] at ht; exact hno t ht.le
    linarith [ge_of_tendsto hu_top
      (eventually_ge_atTop T₀ |>.mono fun t ht ↦ hmono self_mem_Ici ht ht), habove T₀ le_rfl]
  refine ⟨T₁, fun t ht ↦ ⟨habove t (hT₁.trans ht), (eq_or_lt_of_le ht).elim (· ▸ hdu₁)
    fun hlt ↦ neg_of_mul_neg_right
      ((hg_anti hT₁ (hT₁.trans ht) hlt).trans (mul_neg_of_pos_of_neg (Real.exp_pos _) hdu₁))
      (Real.exp_pos _).le⟩⟩

private lemma pb_tail_monotone_of_below {s c T₀ : ℝ} {u_p : ℝ → ℝ} (hs : 1 < s)
    (hu_ode : ODE.IsDampedSecondOrderSolution (pbForce s) c u_p)
    (hu_Ioo : ∀ τ, u_p τ ∈ Ioo 0 (pbBarrier s)) (hu_top : Tendsto u_p atTop (𝓝 (pbVelPlus s)))
    (hbelow : ∀ t ≥ T₀, u_p t < pbVelPlus s) :
    ∃ T₁ : ℝ, ∀ t ≥ T₁, u_p t < pbVelPlus s ∧ 0 < deriv u_p t := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (c * t) * (-deriv u_p t)
  have hg_anti : StrictAntiOn g (Set.Ici T₀) := strictAntiOn_of_deriv_neg (convex_Ici T₀)
    ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).mul hu_ode.continuous_deriv.neg).continuousOn
      fun t ht ↦ by
    rw [interior_Ici] at ht
    have hd : HasDerivAt g (Real.exp (c * t) * pbForce s (u_p t)) t :=
      ((by simpa [mul_comm] using ((hasDerivAt_id t).const_mul c).exp :
        HasDerivAt (fun r ↦ Real.exp (c * r)) (c * Real.exp (c * t)) t).mul
        (hu_ode.hasDerivAt_deriv t).neg).congr_deriv (by simp only [Pi.neg_apply]; ring)
    rw [hd.deriv]
    have hf_neg : pbForce s (u_p t) < 0 := (pbForce_sign hs).2.1 (u_p t)
      ⟨(hu_Ioo t).1, hbelow t ht.le⟩
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) hf_neg
  obtain ⟨T₁, hT₁, hdu₁⟩ : ∃ T₁ ≥ T₀, 0 < deriv u_p T₁ := by
    by_contra hno; push Not at hno
    have hanti := antitoneOn_of_deriv_nonpos (convex_Ici T₀)
      hu_ode.continuous.continuousOn hu_ode.differentiable.differentiableOn fun t ht ↦ by
      rw [interior_Ici] at ht; exact hno t ht.le
    linarith [le_of_tendsto hu_top
      (eventually_ge_atTop T₀ |>.mono fun t ht ↦ hanti self_mem_Ici ht ht), hbelow T₀ le_rfl]
  refine ⟨T₁, fun t ht ↦ ⟨hbelow t (hT₁.trans ht), (eq_or_lt_of_le ht).elim (· ▸ hdu₁)
    fun hlt ↦ by
      have hg_lt := hg_anti hT₁ (hT₁.trans ht) hlt
      have hg_neg : g T₁ < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith)
      exact by linarith [neg_of_mul_neg_right (hg_lt.trans hg_neg) (Real.exp_pos _).le]⟩⟩

/-- Monotone-tail regime (`4 δ s α(s) ≤ ε²`, including critical damping equality): monotone tail
as `τ → +∞`. -/
theorem eventually_monotone_of_peregrine_overdamped {ε δ s : ℝ} {η_p u_p : ℝ → ℝ}
    (hs : 1 < s) (htw : IsPeregrineTravelingWave ε δ s η_p u_p)
    (hover : 4 * δ * s * pbAlpha s ≤ ε ^ 2) :
    ∃ T : ℝ, (∀ τ ≥ T, pbVelPlus s < u_p τ ∧ deriv u_p τ < 0) ∨
      (∀ τ ≥ T, u_p τ < pbVelPlus s ∧ 0 < deriv u_p τ) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hε := htw.1; have hδ := htw.2.1
  have hsd : 0 < s * δ := mul_pos hs0 hδ
  let c : ℝ := ε / Real.sqrt (s * δ)
  have hc : 0 < c := div_pos hε (Real.sqrt_pos.mpr hsd)
  obtain ⟨hu_lt, _, hu_ode, hu_bot, hu_top⟩ :=
    (isPeregrineTravelingWave_iff_ode hs hε hδ).mp htw
  have hu_Ioo := (pb_ode_bounds hs hc hu_ode hu_lt hu_bot hu_top).2.1
  have hc_ge : 4 * pbAlpha s ≤ c ^ 2 := by
    dsimp [c]; rw [div_pow, Real.sq_sqrt hsd.le, le_div_iff₀ hsd]; linarith
  by_cases hcross : ∃ s₀ : ℝ, u_p s₀ = pbVelPlus s ∧ deriv u_p s₀ < 0
  · obtain ⟨s₀, hs₀, hds₀⟩ := hcross
    have hbelow : ∀ t ≥ s₀ + 1, u_p t < pbVelPlus s := fun t ht ↦
      pb_stay_below_of_cross_neg hs hc_ge hu_ode hs₀ hds₀ t (by linarith)
    exact (pb_tail_monotone_of_below hs hu_ode hu_Ioo hu_top hbelow).imp fun _ h ↦ Or.inr h
  · by_cases habove_ex : ∃ t₀ : ℝ, pbVelPlus s < u_p t₀
    · obtain ⟨t₀, ht₀⟩ := habove_ex
      have habove : ∀ t ≥ t₀, pbVelPlus s < u_p t := by
        intro t ht
        by_contra hle; push Not at hle
        let S : Set ℝ := {τ ∈ Set.Icc t₀ t | u_p τ ≤ pbVelPlus s}
        have hS_closed : IsClosed S :=
          isClosed_Icc.inter (isClosed_le hu_ode.continuous continuous_const)
        have hS_ne : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, hle⟩
        let t₁ : ℝ := sInf S
        have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne (bddBelow_Icc.mono fun _ h ↦ h.1)
        have ht₁_gt : t₀ < t₁ := by
          rcases eq_or_lt_of_le ht₁_mem.1.1 with heq | hlt
          · linarith [ht₁_mem.2, heq ▸ ht₀]
          · exact hlt
        have hleft_gt : ∀ τ ∈ Set.Ico t₀ t₁, pbVelPlus s < u_p τ := fun τ hτ ↦ by
          by_contra hτ_le; push Not at hτ_le
          have hmem : τ ∈ S := ⟨⟨hτ.1, hτ.2.le.trans ht₁_mem.1.2⟩, hτ_le⟩
          exact hτ.2.not_ge (csInf_le (bddBelow_Icc.mono fun _ h ↦ h.1) hmem)
        have hut₁_ge : pbVelPlus s ≤ u_p t₁ := by
          have hev : ∀ᶠ τ in 𝓝[<] t₁, pbVelPlus s ≤ u_p τ :=
            Filter.Eventually.mono (Ico_mem_nhdsLT ht₁_gt) fun τ hτ ↦ (hleft_gt τ hτ).le
          exact ge_of_tendsto (hu_ode.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
            hev
        have hut₁_eq : u_p t₁ = pbVelPlus s := le_antisymm ht₁_mem.2 hut₁_ge
        have hslope_lim : Tendsto (fun τ ↦ (u_p τ - u_p t₁) / (τ - t₁)) (𝓝[<] t₁)
            (𝓝 (deriv u_p t₁)) :=
          ((hasDerivAt_iff_tendsto_slope.mp (hu_ode.hasDerivAt t₁)).mono_left
            (nhdsWithin_mono t₁ (s := Set.Iio t₁) fun _ hx ↦ ne_of_lt hx)).congr'
            (Eventually.of_forall fun τ ↦ slope_def_field u_p t₁ τ)
        have hslope_neg : ∀ᶠ τ in 𝓝[<] t₁, (u_p τ - u_p t₁) / (τ - t₁) ≤ 0 :=
          Filter.Eventually.mono (Ico_mem_nhdsLT ht₁_gt) fun τ hτ ↦
            div_nonpos_of_nonneg_of_nonpos (by linarith [hleft_gt τ hτ, hut₁_eq])
              (sub_neg.mpr hτ.2).le
        have hderiv_le : deriv u_p t₁ ≤ 0 := le_of_tendsto hslope_lim hslope_neg
        have hderiv_ne : deriv u_p t₁ ≠ 0 := pb_deriv_ne_zero_at_velPlus hs hu_ode hu_bot hut₁_eq
        exact hcross ⟨t₁, hut₁_eq, lt_of_le_of_ne hderiv_le hderiv_ne⟩
      exact (pb_tail_monotone_of_above hs hu_ode hu_Ioo hu_top habove).imp fun _ h ↦ Or.inl h
    · push Not at habove_ex
      have hbelow : ∀ t ≥ (0 : ℝ), u_p t < pbVelPlus s := fun t _ ↦ by
        refine lt_of_le_of_ne (habove_ex t) fun heq ↦ ?_
        have hne : deriv u_p t ≠ 0 := pb_deriv_ne_zero_at_velPlus hs hu_ode hu_bot heq
        have hpos : 0 < deriv u_p t := lt_of_le_of_ne
          (by by_contra hlt; push Not at hlt; exact hcross ⟨t, heq, hlt⟩) hne.symm
        obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
          Metric.continuousAt_iff.mp (hu_ode.continuous_deriv.continuousAt (x := t))
            (deriv u_p t / 2) (half_pos hpos)
        have hmono : StrictMonoOn u_p (Set.Icc t (t + δ / 2)) :=
          strictMonoOn_of_deriv_pos (convex_Icc t (t + δ / 2)) hu_ode.continuous.continuousOn
            fun x hx ↦ by
              rw [interior_Icc] at hx
              have hdist : dist x t < δ := by
                rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]; linarith [hx.2]
              have hb := hδ_ball hdist; rw [Real.dist_eq, abs_lt] at hb; linarith
        have hgt := hmono ⟨le_rfl, (by linarith)⟩ ⟨(by linarith), le_rfl⟩
          (by linarith : t < t + δ / 2)
        linarith [habove_ex (t + δ / 2)]
      exact (pb_tail_monotone_of_below hs hu_ode hu_Ioo hu_top hbelow).imp fun _ h ↦ Or.inr h
/-- Existence, shift uniqueness, and tail dichotomy for right-moving Peregrine waves (`s > 1`). -/
theorem exists_unique_peregrine_travelingWave {ε δ s : ℝ} (hs : 1 < s) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ η_p u_p : ℝ → ℝ, IsPeregrineTravelingWave ε δ s η_p u_p ∧
      (∀ τ, u_p τ ∈ Ioo 0 (pbBarrier s)) ∧ (∀ τ, η_p τ = -u_p τ / (s - u_p τ)) ∧
      (ε ^ 2 < 4 * δ * s * pbAlpha s →
        ∀ T : ℝ, (∃ τ₁ > T, pbVelPlus s < u_p τ₁) ∧ (∃ τ₂ > T, u_p τ₂ < pbVelPlus s)) ∧
      (4 * δ * s * pbAlpha s ≤ ε ^ 2 → ∃ T : ℝ, (∀ τ ≥ T, pbVelPlus s < u_p τ ∧ deriv u_p τ < 0) ∨
        (∀ τ ≥ T, u_p τ < pbVelPlus s ∧ 0 < deriv u_p τ)) ∧
      ∀ η_p' u_p' : ℝ → ℝ, IsPeregrineTravelingWave ε δ s η_p' u_p' →
        ∃! τ₀ : ℝ, ∀ τ, η_p' τ = η_p (τ + τ₀) ∧ u_p' τ = u_p (τ + τ₀) := by
  have hc := div_pos hε (Real.sqrt_pos.mpr (mul_pos (zero_lt_one.trans hs) hδ))
  obtain ⟨u_p, hu_ode, hu_Ioo, hu_bot, hu_top, _, _, _, _, huniq_ode⟩ :=
    exists_unique_bistable_heteroclinic isOpen_Iio
      (fun _ hu ↦ lt_of_le_of_lt hu.2 (pbBarrier_spec hs).1.2) (contDiffOn_pbForce s)
      (hasBistableForceHyp_pbForce hs) hc
  let η_p (τ : ℝ) : ℝ := -u_p τ / (s - u_p τ)
  have hu_lt : ∀ τ, u_p τ < s := fun τ ↦ (hu_Ioo τ).2.trans (pbBarrier_spec hs).1.2
  have htw := (isPeregrineTravelingWave_iff_ode hs hε hδ).mpr ⟨hu_lt, fun _ ↦ rfl, hu_ode,
    hu_bot, hu_top⟩
  refine ⟨η_p, u_p, htw, hu_Ioo, fun _ ↦ rfl, oscillatory_tail_of_peregrine_underdamped hs htw,
    eventually_monotone_of_peregrine_overdamped hs htw, fun η_p' u_p' htw' ↦ ?_⟩
  obtain ⟨hu'_lt, hη'_eq, hu'_ode, hu'_bot, hu'_top⟩ :=
    (isPeregrineTravelingWave_iff_ode hs hε hδ).mp htw'
  have hu'_Ioo := (pb_ode_bounds hs hc hu'_ode hu'_lt hu'_bot hu'_top).2.1
  obtain ⟨τ₀, hτ₀, huniq₀⟩ := huniq_ode u_p' hu'_ode
    (fun τ ↦ Ioo_subset_Icc_self (hu'_Ioo τ)) hu'_bot hu'_top
  exact ⟨τ₀, fun τ ↦ ⟨by rw [hη'_eq τ, hτ₀ τ], hτ₀ τ⟩,
    fun τ₀' hτ₀' ↦ huniq₀ τ₀' fun τ ↦ (hτ₀' τ).2⟩
private lemma deriv_neg_fn (f : ℝ → ℝ) : deriv (fun ξ ↦ -f ξ) = fun ξ ↦ -deriv f ξ := by
  exact funext fun _ ↦ deriv.neg
/-- Reflected existence, shift uniqueness, and tail dichotomy for left-moving waves (`s < -1`). -/
theorem exists_unique_left_peregrine_travelingWave {ε δ s : ℝ}
    (hs : s < -1) (hε : 0 < ε) (hδ : 0 < δ) : ∃ η_p u_p : ℝ → ℝ,
      IsPeregrineBoussinesqSol ε δ (fun t x ↦ -η_p ((x - s * t) / Real.sqrt (-s * δ)))
        (fun t x ↦ u_p ((x - s * t) / Real.sqrt (-s * δ))) ∧
      (∀ ξ, u_p ξ ∈ Ioo (-pbBarrier (-s)) 0) ∧ (∀ ξ, η_p ξ = u_p ξ / (-s + u_p ξ)) ∧
      Tendsto η_p atBot (𝓝 0) ∧ Tendsto η_p atTop (𝓝 (-pbElevPlus (-s))) ∧
      Tendsto u_p atBot (𝓝 0) ∧ Tendsto u_p atTop (𝓝 (-pbVelPlus (-s))) ∧
      (ε ^ 2 < 4 * δ * (-s) * pbAlpha (-s) →
        ∀ T : ℝ, (∃ ξ₁ > T, u_p ξ₁ < -pbVelPlus (-s)) ∧ (∃ ξ₂ > T, -pbVelPlus (-s) < u_p ξ₂)) ∧
      (4 * δ * (-s) * pbAlpha (-s) ≤ ε ^ 2 → ∃ T : ℝ,
        (∀ ξ ≥ T, u_p ξ < -pbVelPlus (-s) ∧ 0 < deriv u_p ξ) ∨
          (∀ ξ ≥ T, -pbVelPlus (-s) < u_p ξ ∧ deriv u_p ξ < 0)) ∧
      ∀ η_p' u_p' : ℝ → ℝ, IsPeregrineTravelingWave ε δ (-s) η_p' (fun ξ ↦ -u_p' ξ) →
        ∃! ξ₀ : ℝ, ∀ ξ, η_p' ξ = η_p (ξ + ξ₀) ∧ u_p' ξ = u_p (ξ + ξ₀) := by
  obtain ⟨η_r, u_r, htw_r, hu_Ioo, hη_eq, hosc, hmono, huniq⟩ :=
    exists_unique_peregrine_travelingWave (by linarith : 1 < -s) hε hδ
  let u_p (ξ : ℝ) : ℝ := -u_r ξ
  have hsol : IsPeregrineBoussinesqSol ε δ (fun t x ↦ -η_r ((x - s * t) / Real.sqrt (-s * δ)))
      (fun t x ↦ u_p ((x - s * t) / Real.sqrt (-s * δ))) := by
    simpa only [u_p, show ∀ t x : ℝ, -(-x - -s * t) = x - s * t from fun _ _ ↦ by ring] using
      peregrine_reflection_symmetry.mpr htw_r.2.2.1
  refine ⟨η_r, u_p, hsol, fun ξ ↦ ⟨neg_lt_neg (hu_Ioo ξ).2, neg_lt_zero.mpr (hu_Ioo ξ).1⟩,
    fun ξ ↦ by rw [hη_eq ξ]; dsimp [u_p]; ring, htw_r.2.2.2.2.1, htw_r.2.2.2.2.2.1,
    by simpa [u_p] using htw_r.2.2.2.2.2.2.1.neg, htw_r.2.2.2.2.2.2.2.1.neg,
    fun hunder T ↦ ⟨((hosc hunder T).1).imp fun _ ⟨h1, h2⟩ ↦ ⟨h1, neg_lt_neg h2⟩,
      ((hosc hunder T).2).imp fun _ ⟨h1, h2⟩ ↦ ⟨h1, neg_lt_neg h2⟩⟩,
    fun hover ↦ (hmono hover).imp fun T hT ↦ hT.imp
      (fun h ξ hξ ↦ ⟨neg_lt_neg (h ξ hξ).1, by rw [deriv_neg_fn u_r]; linarith [(h ξ hξ).2]⟩)
      (fun h ξ hξ ↦ ⟨neg_lt_neg (h ξ hξ).1, by rw [deriv_neg_fn u_r]; linarith [(h ξ hξ).2]⟩),
    fun η_p' u_p' htw' ↦ ?_⟩
  obtain ⟨ξ₀, hξ₀, huniq₀⟩ := huniq η_p' (fun ξ ↦ -u_p' ξ) htw'
  exact ⟨ξ₀, fun ξ ↦ ⟨(hξ₀ ξ).1, by have h := (hξ₀ ξ).2; dsimp [u_p]; linarith⟩,
    fun ξ₀' hξ₀' ↦ huniq₀ ξ₀' fun ξ ↦ ⟨(hξ₀' ξ).1, by simp [u_p, (hξ₀' ξ).2]⟩⟩
/-- Concrete non-vacuity benchmark witness at `s = 2`. -/
theorem peregrine_s_eq_two_witness :
    pbVelPlus 2 = 3 - Real.sqrt 3 ∧ pbElevPlus 2 = Real.sqrt 3 ∧ pbAlpha 2 = 3 ∧
      IsShallowWaterRankineHugoniot (Real.sqrt 3) (3 - Real.sqrt 3) 0 0 2 ∧
      IsShallowWaterLaxTwoShock (Real.sqrt 3) (3 - Real.sqrt 3) 0 0 2 ∧
      HasBistableForceHyp (pbForce 2) 0 (3 - Real.sqrt 3) (pbBarrier 2) ∧
      (∃ η₁ u₁ : ℝ → ℝ, IsPeregrineTravelingWave 1 1 2 η₁ u₁ ∧
        ∀ T : ℝ, (∃ τ₁ > T, 3 - Real.sqrt 3 < u₁ τ₁) ∧ (∃ τ₂ > T, u₁ τ₂ < 3 - Real.sqrt 3)) ∧
      (∃ η₂ u₂ : ℝ → ℝ, IsPeregrineTravelingWave 5 1 2 η₂ u₂ ∧ ∃ T : ℝ,
        (∀ τ ≥ T, 3 - Real.sqrt 3 < u₂ τ ∧ deriv u₂ τ < 0) ∨
          (∀ τ ≥ T, u₂ τ < 3 - Real.sqrt 3 ∧ 0 < deriv u₂ τ)) := by
  have hs : (1 : ℝ) < 2 := by norm_num
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsub_ne : (Real.sqrt 3 - 1 : ℝ) ≠ 0 := fun h ↦ by nlinarith [hsq3, sub_eq_zero.mp h]
  have hvel : pbVelPlus 2 = 3 - Real.sqrt 3 := by
    rw [pbVelPlus_apply, show (2 : ℝ) ^ 2 + 8 = 2 ^ 2 * 3 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
  have helev : pbElevPlus 2 = Real.sqrt 3 := by
    rw [pbElevPlus_apply, hvel, show 2 - (3 - Real.sqrt 3) = Real.sqrt 3 - 1 by ring]
    exact (div_eq_iff hsub_ne).mpr (by linear_combination -hsq3)
  have halpha : pbAlpha 2 = 3 := by
    rw [pbAlpha_eq, hvel]; exact (div_eq_iff (pow_ne_zero 2 (by intro h; apply hsub_ne; linarith)))
      |>.mpr (by linear_combination -Real.sqrt 3 * hsq3)
  obtain ⟨hrh, hlax⟩ := shallowWater_rh_and_lax_of_gt_one hs; rw [hvel, helev] at hrh hlax
  have hB := hasBistableForceHyp_pbForce hs; rw [hvel] at hB
  obtain ⟨η₁, u₁, htw₁, _, _, hosc₁, _⟩ := exists_unique_peregrine_travelingWave hs one_pos one_pos
  obtain ⟨η₂, u₂, htw₂, _, _, _, hmono₂, _⟩ :=
    exists_unique_peregrine_travelingWave hs (by norm_num : (0 : ℝ) < 5) one_pos
  exact ⟨hvel, helev, halpha, hrh, hlax, hB,
    ⟨η₁, u₁, htw₁, by rw [← hvel]; exact hosc₁ (by rw [halpha]; norm_num)⟩,
    ⟨η₂, u₂, htw₂, by rw [← hvel]; exact hmono₂ (by rw [halpha]; norm_num)⟩⟩
end ExistenceAndDichotomy
end Papers.arxiv_2301_00197
