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

public import Papers.arxiv_2301_00197.BistableForce

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Quantum Hydrodynamics Shock Theory, Bohm Potential Identity, and Bistable ODE Reduction
Section 4 of `arXiv:2301.00197`: isentropic Euler shocks & Lagrangian correspondence, Bohm
potential identity, QHD PDE, Galilean boost, ODE reduction, Theorem 7 (`TQHD`), and Fig. 4 witness.
## Formalization Notes
* L1290 writes `m = ρ u - s u` where `\eqref{massflux}` (L1296) uses `m = ρ (u - s)`.
* L1306/L1319 print `p'(ρ_+)` on the RHS of Lax shock inequalities instead of `p'(ρ_-)`.
* L1449 states `f > 0` on `(0, ∞) - (w_-, w_+)` whereas `σ'' < 0` gives `f > 0` on `(w_-, w_+)`.
* L1438 & Theorem 7 (`TQHD`, L1457–1463) state fixed-`ε` Galilean invariance (`x̂ = x - κ t`)
  and QHD traveling-wave existence for any Lax 2-shock/1-shock, whereas fixed-frame QHD
  traveling waves fail to exist for 2-shocks with `s ≤ 0` and 1-shocks with `s ≥ 0`
  (`ErrataQHD.lean`, repaired by `0 < s`/`s < 0` here and Galilean viscosity rescaling in
  `QHDGalileanConvergence.lean`).
-/

public section
noncomputable section
open Filter MeasureTheory Set Topology
namespace Papers.arxiv_2301_00197

/-! ### 1. Isentropic Gas Dynamics: Hyperbolicity, Genuine Nonlinearity, and Shocks -/
section EulerShocks

/-- First characteristic speed `λ_- = u - √(p'(ρ))` of 1D isentropic Euler gas dynamics. -/
def eulerEigMinus (p : ℝ → ℝ) (ρ u : ℝ) : ℝ := u - Real.sqrt (deriv p ρ)
theorem eulerEigMinus_def (p : ℝ → ℝ) (ρ u : ℝ) :
    eulerEigMinus p ρ u = u - Real.sqrt (deriv p ρ) := by rfl
@[simp, grind =] theorem eulerEigMinus_apply (p : ℝ → ℝ) (ρ u : ℝ) :
    eulerEigMinus p ρ u = u - Real.sqrt (deriv p ρ) := by rfl
/-- Second characteristic speed `λ_+ = u + √(p'(ρ))` of 1D isentropic Euler gas dynamics. -/
def eulerEigPlus (p : ℝ → ℝ) (ρ u : ℝ) : ℝ := u + Real.sqrt (deriv p ρ)
theorem eulerEigPlus_def (p : ℝ → ℝ) (ρ u : ℝ) :
    eulerEigPlus p ρ u = u + Real.sqrt (deriv p ρ) := by rfl
@[simp, grind =] theorem eulerEigPlus_apply (p : ℝ → ℝ) (ρ u : ℝ) :
    eulerEigPlus p ρ u = u + Real.sqrt (deriv p ρ) := by rfl
/-- Strict hyperbolicity `λ_- < λ_+` when `p'(ρ) > 0`. -/
theorem eulerEigMinus_lt_eulerEigPlus {p : ℝ → ℝ} {ρ : ℝ} (hp : 0 < deriv p ρ) (u : ℝ) :
    eulerEigMinus p ρ u < eulerEigPlus p ρ u := by
  simp only [eulerEigMinus_apply, eulerEigPlus_apply]; linarith [Real.sqrt_pos.mpr hp]
/-- First right eigenvector `r_- = (-ρ, √(p'(ρ)))` in `(ρ, u)` coordinates. -/
def eulerRightVecMinus (p : ℝ → ℝ) (ρ : ℝ) : ℝ × ℝ := (-ρ, Real.sqrt (deriv p ρ))
theorem eulerRightVecMinus_def (p : ℝ → ℝ) (ρ : ℝ) :
    eulerRightVecMinus p ρ = (-ρ, Real.sqrt (deriv p ρ)) := by rfl
@[simp, grind =] theorem eulerRightVecMinus_apply (p : ℝ → ℝ) (ρ : ℝ) :
    eulerRightVecMinus p ρ = (-ρ, Real.sqrt (deriv p ρ)) := by rfl
/-- Second right eigenvector `r_+ = (ρ, √(p'(ρ)))` in `(ρ, u)` coordinates. -/
def eulerRightVecPlus (p : ℝ → ℝ) (ρ : ℝ) : ℝ × ℝ := (ρ, Real.sqrt (deriv p ρ))
theorem eulerRightVecPlus_def (p : ℝ → ℝ) (ρ : ℝ) :
    eulerRightVecPlus p ρ = (ρ, Real.sqrt (deriv p ρ)) := by rfl
@[simp, grind =] theorem eulerRightVecPlus_apply (p : ℝ → ℝ) (ρ : ℝ) :
    eulerRightVecPlus p ρ = (ρ, Real.sqrt (deriv p ρ)) := by rfl
/-- Genuine nonlinearity condition `p'(ρ) > 0` and `(ρ² p'(ρ))' > 0` on `(0, ∞)`. -/
def HasEulerGenuineNonlinearity (p : ℝ → ℝ) : Prop :=
  ∀ ρ > 0, 0 < deriv p ρ ∧ 0 < deriv (fun r ↦ r ^ 2 * deriv p r) ρ
theorem hasEulerGenuineNonlinearity_def (p : ℝ → ℝ) : HasEulerGenuineNonlinearity p =
    (∀ ρ > 0, 0 < deriv p ρ ∧ 0 < deriv (fun r ↦ r ^ 2 * deriv p r) ρ) := by rfl
@[simp, grind =] theorem hasEulerGenuineNonlinearity_iff {p : ℝ → ℝ} :
    HasEulerGenuineNonlinearity p ↔
      ∀ ρ > 0, 0 < deriv p ρ ∧ 0 < deriv (fun r ↦ r ^ 2 * deriv p r) ρ := by rfl

private lemma diffAt_deriv_two {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Ioi 0)) {x : ℝ}
    (hx : 0 < x) : DifferentiableAt ℝ (deriv f) x :=
  (((hf.derivWithin isOpen_Ioi.uniqueDiffOn (by norm_num)).congr fun _ hr ↦
    (derivWithin_of_isOpen isOpen_Ioi hr).symm).differentiableOn one_ne_zero x hx).differentiableAt
    (isOpen_Ioi.mem_nhds hx)

/-- Directional derivatives `r_± · ∇λ_±(ρ, u) = (ρ² p'(ρ))' / (2 ρ √(p'(ρ))) > 0` for `ρ > 0`. -/
theorem euler_genuinely_nonlinear_directional_deriv {p : ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ioi 0)) (hgn : HasEulerGenuineNonlinearity p) {ρ : ℝ}
    (hρ : 0 < ρ) (u : ℝ) :
    let dMinus := (eulerRightVecMinus p ρ).1 * deriv (fun r ↦ eulerEigMinus p r u) ρ +
      (eulerRightVecMinus p ρ).2 * deriv (eulerEigMinus p ρ) u
    let dPlus := (eulerRightVecPlus p ρ).1 * deriv (fun r ↦ eulerEigPlus p r u) ρ +
      (eulerRightVecPlus p ρ).2 * deriv (eulerEigPlus p ρ) u
    dMinus = deriv (fun r ↦ r ^ 2 * deriv p r) ρ / (2 * ρ * Real.sqrt (deriv p ρ)) ∧
      dPlus = deriv (fun r ↦ r ^ 2 * deriv p r) ρ / (2 * ρ * Real.sqrt (deriv p ρ)) ∧
      0 < dMinus ∧ 0 < dPlus := by
  intro dM dP; obtain ⟨hp', hgn'⟩ := hgn ρ hρ; have hdp := diffAt_deriv_two hp hρ
  have hsrt : HasDerivAt (fun r ↦ Real.sqrt (deriv p r))
      (deriv (deriv p) ρ / (2 * Real.sqrt (deriv p ρ))) ρ :=
    ((Real.hasDerivAt_sqrt hp'.ne').comp ρ hdp.hasDerivAt).congr_deriv (by ring)
  have hdr2 : deriv (fun r ↦ r ^ 2 * deriv p r) ρ =
      2 * ρ * deriv p ρ + ρ ^ 2 * deriv (deriv p) ρ :=
    ((((hasDerivAt_pow 2 ρ).mul hdp.hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring :
      2 * ρ ^ (2 - 1) * deriv p ρ + ρ ^ 2 * deriv (deriv p) ρ =
        2 * ρ * deriv p ρ + ρ ^ 2 * deriv (deriv p) ρ)).deriv
  have hdm : deriv (fun r ↦ eulerEigMinus p r u) ρ =
      -(deriv (deriv p) ρ / (2 * Real.sqrt (deriv p ρ))) := by
    simp only [eulerEigMinus_apply]
    exact (hsrt.const_sub u).deriv
  have hdp_r : deriv (fun r ↦ eulerEigPlus p r u) ρ =
      deriv (deriv p) ρ / (2 * Real.sqrt (deriv p ρ)) := by
    simp only [eulerEigPlus_apply]
    exact (hsrt.const_add u).deriv
  have hduM : deriv (eulerEigMinus p ρ) u = 1 :=
    ((hasDerivAt_id u).sub_const (Real.sqrt (deriv p ρ))).deriv
  have hduP : deriv (eulerEigPlus p ρ) u = 1 :=
    ((hasDerivAt_id u).add_const (Real.sqrt (deriv p ρ))).deriv
  have hrt : 0 < Real.sqrt (deriv p ρ) := Real.sqrt_pos.mpr hp'
  have h1 : dM = deriv (fun r ↦ r ^ 2 * deriv p r) ρ / (2 * ρ * Real.sqrt (deriv p ρ)) := by
    dsimp [dM]; rw [eulerRightVecMinus_apply, hdm, hdr2, hduM]
    field_simp [hρ.ne', hrt.ne']; rw [Real.sq_sqrt hp'.le]; ring
  have h2 : dP = deriv (fun r ↦ r ^ 2 * deriv p r) ρ / (2 * ρ * Real.sqrt (deriv p ρ)) := by
    dsimp [dP]; rw [eulerRightVecPlus_apply, hdp_r, hdr2, hduP]
    field_simp [hρ.ne', hrt.ne']; rw [Real.sq_sqrt hp'.le]; ring
  have hpos := div_pos hgn' (by positivity : 0 < 2 * ρ * Real.sqrt (deriv p ρ))
  exact ⟨h1, h2, h1 ▸ hpos, h2 ▸ hpos⟩

/-- Lagrangian stress `σ(w) = -p(w⁻¹)` associated to pressure `p(ρ)` (`w = ρ⁻¹`). -/
def lagrangianStressOfPressure (p : ℝ → ℝ) (w : ℝ) : ℝ := -p w⁻¹
theorem lagrangianStressOfPressure_def (p : ℝ → ℝ) :
    lagrangianStressOfPressure p = fun w ↦ -p w⁻¹ := by rfl
@[simp, grind =] theorem lagrangianStressOfPressure_apply (p : ℝ → ℝ) (w : ℝ) :
    lagrangianStressOfPressure p w = -p w⁻¹ := by rfl
/-- First derivative `σ'(w) = w⁻² p'(w⁻¹)` of `lagrangianStressOfPressure p` at `w ≠ 0`. -/
theorem deriv_lagrangianStressOfPressure {p : ℝ → ℝ} {w : ℝ} (hw : w ≠ 0) :
    deriv (lagrangianStressOfPressure p) w = w⁻¹ ^ 2 * deriv p w⁻¹ := by
  by_cases hp : DifferentiableAt ℝ p w⁻¹
  · exact (((hp.hasDerivAt.comp w (hasDerivAt_inv hw)).neg).congr_deriv (by field_simp [hw])).deriv
  · have hnp : ¬ DifferentiableAt ℝ (lagrangianStressOfPressure p) w := fun hd ↦ hp (by
      simpa [Function.comp_def, lagrangianStressOfPressure_apply, inv_inv] using
        ((show DifferentiableAt ℝ (fun z ↦ -lagrangianStressOfPressure p z) (w⁻¹)⁻¹ by
          rw [inv_inv]; exact hd.neg).comp w⁻¹ (differentiableAt_inv (inv_ne_zero hw))))
    rw [deriv_zero_of_not_differentiableAt hnp, deriv_zero_of_not_differentiableAt hp, mul_zero]
/-- Second derivative `σ''(w) = -w⁻² (r² p'(r))'|_{r = w⁻¹}` of `lagrangianStressOfPressure p`. -/
theorem deriv_deriv_lagrangianStressOfPressure {p : ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ioi 0)) {w : ℝ} (hw : 0 < w) :
    deriv (deriv (lagrangianStressOfPressure p)) w =
      -w⁻¹ ^ 2 * deriv (fun r ↦ r ^ 2 * deriv p r) w⁻¹ := by
  have hF : HasDerivAt (fun r ↦ r ^ 2 * deriv p r) (deriv (fun r ↦ r ^ 2 * deriv p r) w⁻¹) w⁻¹ :=
    ((differentiableAt_pow 2).mul (diffAt_deriv_two hp (inv_pos.mpr hw))).hasDerivAt
  have heq : deriv (lagrangianStressOfPressure p) =ᶠ[𝓝 w] fun z ↦ (fun r ↦ r ^ 2 * deriv p r) z⁻¹ :=
    eventually_of_mem (Ioi_mem_nhds hw) fun z hz ↦ deriv_lagrangianStressOfPressure hz.ne'
  exact (((hF.comp w (hasDerivAt_inv hw.ne')).congr_deriv
    (by field_simp [hw.ne'])).congr_of_eventuallyEq heq).deriv
/-- Equivalence between Eulerian genuine nonlinearity and Lagrangian `σ' > 0`, `σ'' < 0`. -/
theorem hasEulerGenuineNonlinearity_iff_lagrangian {p : ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ioi 0)) :
    HasEulerGenuineNonlinearity p ↔ ∀ w > 0, 0 < deriv (lagrangianStressOfPressure p) w ∧
      deriv (deriv (lagrangianStressOfPressure p)) w < 0 := by
  rw [hasEulerGenuineNonlinearity_iff]; refine ⟨fun h w hw ↦ ?_, fun h ρ hρ ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := h w⁻¹ (inv_pos.mpr hw); have hw2 := sq_pos_of_pos (inv_pos.mpr hw)
    rw [deriv_lagrangianStressOfPressure hw.ne', deriv_deriv_lagrangianStressOfPressure hp hw]
    exact ⟨mul_pos hw2 h1, mul_neg_of_neg_of_pos (neg_neg_of_pos hw2) h2⟩
  · obtain ⟨h1, h2⟩ := h ρ⁻¹ (inv_pos.mpr hρ)
    rw [deriv_lagrangianStressOfPressure (inv_ne_zero hρ.ne'), inv_inv] at h1
    rw [deriv_deriv_lagrangianStressOfPressure hp (inv_pos.mpr hρ), inv_inv] at h2
    exact ⟨pos_of_mul_pos_right h1 (sq_nonneg ρ),
      pos_of_mul_neg_right h2 (neg_nonpos.mpr (sq_nonneg ρ))⟩
/-- Rankine-Hugoniot jump relations for 1D isentropic gas dynamics. -/
def IsEulerRankineHugoniot (p : ℝ → ℝ) (ρₗ uₗ ρᵣ uᵣ s : ℝ) : Prop :=
  0 < ρₗ ∧ 0 < ρᵣ ∧ -s * (ρᵣ - ρₗ) + (ρᵣ * uᵣ - ρₗ * uₗ) = 0 ∧
    -s * (ρᵣ * uᵣ - ρₗ * uₗ) + (ρᵣ * uᵣ ^ 2 + p ρᵣ - (ρₗ * uₗ ^ 2 + p ρₗ)) = 0
theorem isEulerRankineHugoniot_def (p : ℝ → ℝ) (ρₗ uₗ ρᵣ uᵣ s : ℝ) :
    IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s =
      (0 < ρₗ ∧ 0 < ρᵣ ∧ -s * (ρᵣ - ρₗ) + (ρᵣ * uᵣ - ρₗ * uₗ) = 0 ∧
        -s * (ρᵣ * uᵣ - ρₗ * uₗ) + (ρᵣ * uᵣ ^ 2 + p ρᵣ - (ρₗ * uₗ ^ 2 + p ρₗ)) = 0) := by rfl
@[simp, grind =] theorem isEulerRankineHugoniot_iff {p : ℝ → ℝ} {ρₗ uₗ ρᵣ uᵣ s : ℝ} :
    IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s ↔
      0 < ρₗ ∧ 0 < ρᵣ ∧ -s * (ρᵣ - ρₗ) + (ρᵣ * uᵣ - ρₗ * uₗ) = 0 ∧
        -s * (ρᵣ * uᵣ - ρₗ * uₗ) + (ρᵣ * uᵣ ^ 2 + p ρᵣ - (ρₗ * uₗ ^ 2 + p ρₗ)) = 0 := by rfl
/-- Relative mass flux `m = ρ (u - s)` across a shock moving with speed `s`. -/
def eulerMassFlux (ρ u s : ℝ) : ℝ := ρ * (u - s)
theorem eulerMassFlux_def (ρ u s : ℝ) : eulerMassFlux ρ u s = ρ * (u - s) := by rfl
@[simp, grind =] theorem eulerMassFlux_apply (ρ u s : ℝ) :
    eulerMassFlux ρ u s = ρ * (u - s) := by rfl
/-- Mass-flux invariance `[m] = 0` (`ρᵣ (uᵣ - s) = ρₗ (uₗ - s)`) under Rankine-Hugoniot. -/
theorem eulerMassFlux_eq_of_rh {p : ℝ → ℝ} {ρₗ uₗ ρᵣ uᵣ s : ℝ}
    (hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s) :
    eulerMassFlux ρᵣ uᵣ s = eulerMassFlux ρₗ uₗ s := by
  rw [isEulerRankineHugoniot_iff] at hrh; simp only [eulerMassFlux_apply]; linarith [hrh.2.2.1]
/-- Momentum-pressure jump relation `m (uᵣ - uₗ) + (p(ρᵣ) - p(ρₗ)) = 0` under Rankine-Hugoniot. -/
theorem eulerMassFlux_mul_vel_jump {p : ℝ → ℝ} {ρₗ uₗ ρᵣ uᵣ s : ℝ}
    (hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s) :
    eulerMassFlux ρₗ uₗ s * (uᵣ - uₗ) + (p ρᵣ - p ρₗ) = 0 := by
  have hm := eulerMassFlux_eq_of_rh hrh
  rw [isEulerRankineHugoniot_iff] at hrh; simp only [eulerMassFlux_apply] at hm ⊢
  calc ρₗ * (uₗ - s) * (uᵣ - uₗ) + (p ρᵣ - p ρₗ)
      = ρᵣ * (uᵣ - s) * uᵣ - ρₗ * (uₗ - s) * uₗ + (p ρᵣ - p ρₗ) := by rw [hm]; ring
    _ = 0 := by linarith [hrh.2.2.2]
/-- Formula `m = -(p(ρᵣ) - p(ρₗ)) / (uᵣ - uₗ)` when `uᵣ ≠ uₗ`. -/
theorem eulerMassFlux_eq_neg_pressure_div_vel {p : ℝ → ℝ} {ρₗ uₗ ρᵣ uᵣ s : ℝ}
    (hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s) (hu : uᵣ ≠ uₗ) :
    eulerMassFlux ρₗ uₗ s = -(p ρᵣ - p ρₗ) / (uᵣ - uₗ) := by
  exact (eq_div_iff (sub_ne_zero.mpr hu)).mpr (by linarith [eulerMassFlux_mul_vel_jump hrh])
/-- Specific-volume velocity jump `uᵣ - uₗ = m (ρᵣ⁻¹ - ρₗ⁻¹)` under Rankine-Hugoniot. -/
theorem euler_vel_jump_eq_massFlux_mul_inv_sub {p : ℝ → ℝ} {ρₗ uₗ ρᵣ uᵣ s : ℝ}
    (hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s) :
    uᵣ - uₗ = eulerMassFlux ρₗ uₗ s * (ρᵣ⁻¹ - ρₗ⁻¹) := by
  have hm := eulerMassFlux_eq_of_rh hrh
  rcases isEulerRankineHugoniot_iff.mp hrh with ⟨hρₗ, hρᵣ, _⟩
  simp only [eulerMassFlux_apply] at hm ⊢
  have h1 : uₗ - s = ρₗ * (uₗ - s) * ρₗ⁻¹ := by field_simp [hρₗ.ne']
  have h2 : uᵣ - s = ρₗ * (uₗ - s) * ρᵣ⁻¹ := by rw [← hm]; field_simp [hρᵣ.ne']
  linarith
/-- Unconditional product form `m² (ρᵣ⁻¹ - ρₗ⁻¹) = -(p(ρᵣ) - p(ρₗ))` of squared mass flux. -/
theorem eulerMassFlux_sq_mul_inv_sub {p : ℝ → ℝ} {ρₗ uₗ ρᵣ uᵣ s : ℝ}
    (hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s) :
    eulerMassFlux ρₗ uₗ s ^ 2 * (ρᵣ⁻¹ - ρₗ⁻¹) = -(p ρᵣ - p ρₗ) := by
  have hv := euler_vel_jump_eq_massFlux_mul_inv_sub hrh; have hp := eulerMassFlux_mul_vel_jump hrh
  calc eulerMassFlux ρₗ uₗ s ^ 2 * (ρᵣ⁻¹ - ρₗ⁻¹)
      = eulerMassFlux ρₗ uₗ s * (eulerMassFlux ρₗ uₗ s * (ρᵣ⁻¹ - ρₗ⁻¹)) := by ring
    _ = -(p ρᵣ - p ρₗ) := by rw [← hv]; linarith
/-- Squared relative mass-flux formula `m² = -(p(ρᵣ) - p(ρₗ)) / (ρᵣ⁻¹ - ρₗ⁻¹)` when `ρᵣ ≠ ρₗ`. -/
theorem eulerMassFlux_sq_eq {p : ℝ → ℝ} {ρₗ uₗ ρᵣ uᵣ s : ℝ}
    (hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s) (hρ : ρᵣ ≠ ρₗ) :
    eulerMassFlux ρₗ uₗ s ^ 2 = -(p ρᵣ - p ρₗ) / (ρᵣ⁻¹ - ρₗ⁻¹) := by
  exact (eq_div_iff (sub_ne_zero.mpr (inv_injective.ne hρ))).mpr (eulerMassFlux_sq_mul_inv_sub hrh)
/-- Equivalence between Eulerian `IsEulerRankineHugoniot` and Lagrangian `IsRankineHugoniot`. -/
theorem isEulerRankineHugoniot_iff_lagrangian {p : ℝ → ℝ} {ρₗ uₗ ρᵣ uᵣ s : ℝ} :
    IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s ↔ 0 < ρₗ ∧ 0 < ρᵣ ∧
      IsRankineHugoniot (lagrangianStressOfPressure p) ρₗ⁻¹ uₗ ρᵣ⁻¹ uᵣ
        (-eulerMassFlux ρₗ uₗ s) := by
  refine ⟨fun hrh ↦ ?_, fun ⟨hρₗ, hρᵣ, hrhL⟩ ↦ ?_⟩
  · have hv := euler_vel_jump_eq_massFlux_mul_inv_sub hrh
    have hpj := eulerMassFlux_mul_vel_jump hrh
    rw [isEulerRankineHugoniot_iff] at hrh; refine ⟨hrh.1, hrh.2.1, ?_⟩
    simp only [isRankineHugoniot_iff, lagrangianStressOfPressure_apply, inv_inv]
    exact ⟨by linarith, by linarith⟩
  · simp only [isRankineHugoniot_iff, lagrangianStressOfPressure_apply, inv_inv,
      eulerMassFlux_apply, neg_neg] at hrhL
    have hm1 : ρᵣ * (uᵣ - s) = ρₗ * (uₗ - s) := by
      have hsub : uᵣ - s = (uₗ - s) + ρₗ * (uₗ - s) * (ρᵣ⁻¹ - ρₗ⁻¹) := by linarith [hrhL.1]
      rw [hsub]; field_simp [hρₗ.ne', hρᵣ.ne']; ring
    rw [isEulerRankineHugoniot_iff]; refine ⟨hρₗ, hρᵣ, by linarith, ?_⟩
    calc -s * (ρᵣ * uᵣ - ρₗ * uₗ) + (ρᵣ * uᵣ ^ 2 + p ρᵣ - (ρₗ * uₗ ^ 2 + p ρₗ))
        = ρᵣ * (uᵣ - s) * uᵣ - ρₗ * (uₗ - s) * uₗ + (p ρᵣ - p ρₗ) := by ring
      _ = ρₗ * (uₗ - s) * (uᵣ - uₗ) + (p ρᵣ - p ρₗ) := by rw [hm1]; ring
      _ = 0 := by linarith [hrhL.2]
/-- Lax admissibility condition `uᵣ - √(p'(ρᵣ)) < s < uₗ - √(p'(ρₗ))` for an Eulerian 1-shock. -/
def IsEulerLaxOneShock (p : ℝ → ℝ) (ρₗ uₗ ρᵣ uᵣ s : ℝ) : Prop :=
  0 < deriv p ρₗ ∧ 0 < deriv p ρᵣ ∧ uᵣ - Real.sqrt (deriv p ρᵣ) < s ∧
    s < uₗ - Real.sqrt (deriv p ρₗ)
theorem isEulerLaxOneShock_def (p : ℝ → ℝ) (ρₗ uₗ ρᵣ uᵣ s : ℝ) :
    IsEulerLaxOneShock p ρₗ uₗ ρᵣ uᵣ s = (0 < deriv p ρₗ ∧ 0 < deriv p ρᵣ ∧
      uᵣ - Real.sqrt (deriv p ρᵣ) < s ∧ s < uₗ - Real.sqrt (deriv p ρₗ)) := by rfl
@[simp, grind =] theorem isEulerLaxOneShock_iff {p : ℝ → ℝ} {ρₗ uₗ ρᵣ uᵣ s : ℝ} :
    IsEulerLaxOneShock p ρₗ uₗ ρᵣ uᵣ s ↔ 0 < deriv p ρₗ ∧ 0 < deriv p ρᵣ ∧
      uᵣ - Real.sqrt (deriv p ρᵣ) < s ∧ s < uₗ - Real.sqrt (deriv p ρₗ) := by rfl
/-- Lax admissibility condition `uᵣ + √(p'(ρᵣ)) < s < uₗ + √(p'(ρₗ))` for an Eulerian 2-shock. -/
def IsEulerLaxTwoShock (p : ℝ → ℝ) (ρₗ uₗ ρᵣ uᵣ s : ℝ) : Prop :=
  0 < deriv p ρₗ ∧ 0 < deriv p ρᵣ ∧ uᵣ + Real.sqrt (deriv p ρᵣ) < s ∧
    s < uₗ + Real.sqrt (deriv p ρₗ)
theorem isEulerLaxTwoShock_def (p : ℝ → ℝ) (ρₗ uₗ ρᵣ uᵣ s : ℝ) :
    IsEulerLaxTwoShock p ρₗ uₗ ρᵣ uᵣ s = (0 < deriv p ρₗ ∧ 0 < deriv p ρᵣ ∧
      uᵣ + Real.sqrt (deriv p ρᵣ) < s ∧ s < uₗ + Real.sqrt (deriv p ρₗ)) := by rfl
@[simp, grind =] theorem isEulerLaxTwoShock_iff {p : ℝ → ℝ} {ρₗ uₗ ρᵣ uᵣ s : ℝ} :
    IsEulerLaxTwoShock p ρₗ uₗ ρᵣ uᵣ s ↔ 0 < deriv p ρₗ ∧ 0 < deriv p ρᵣ ∧
      uᵣ + Real.sqrt (deriv p ρᵣ) < s ∧ s < uₗ + Real.sqrt (deriv p ρₗ) := by rfl

/-- Spatial-velocity reflection `(ρₗ, uₗ, ρᵣ, uᵣ, s) ↦ (ρᵣ, -uᵣ, ρₗ, -uₗ, -s)` preserves Euler
Rankine–Hugoniot conditions. -/
theorem euler_rh_reflect {p : ℝ → ℝ} {ρₗ uₗ ρᵣ uᵣ s : ℝ}
    (hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s) :
    IsEulerRankineHugoniot p ρᵣ (-uᵣ) ρₗ (-uₗ) (-s) := by
  rw [isEulerRankineHugoniot_iff] at hrh ⊢; simp only [neg_sq, neg_mul, mul_neg]
  exact ⟨hrh.2.1, hrh.1, by linarith [hrh.2.2.1], by linarith [hrh.2.2.2]⟩

/-- Spatial-velocity reflection maps Eulerian Lax 1-shocks identically to Lax 2-shocks. -/
theorem euler_laxOneShock_iff_reflect {p : ℝ → ℝ} {ρₗ uₗ ρᵣ uᵣ s : ℝ} :
    IsEulerLaxOneShock p ρₗ uₗ ρᵣ uᵣ s ↔ IsEulerLaxTwoShock p ρᵣ (-uᵣ) ρₗ (-uₗ) (-s) := by
  simp only [isEulerLaxOneShock_iff, isEulerLaxTwoShock_iff]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h2, h1, by linarith, by linarith⟩,
    fun ⟨h2, h1, h3, h4⟩ ↦ ⟨h1, h2, by linarith, by linarith⟩⟩

private lemma sqrt_lagStress_deriv {p : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) :
    Real.sqrt (deriv (lagrangianStressOfPressure p) ρ⁻¹) = Real.sqrt (ρ ^ 2 * deriv p ρ) ∧
      Real.sqrt (ρ ^ 2 * deriv p ρ) = ρ * Real.sqrt (deriv p ρ) := by
  rw [deriv_lagrangianStressOfPressure (inv_ne_zero hρ.ne'), inv_inv]
  exact ⟨rfl, by rw [Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ.le]⟩

/-- Under Rankine-Hugoniot, `IsEulerLaxTwoShock` is equivalent to `IsLaxTwoShock` at `-m`. -/
theorem isEulerLaxTwoShock_iff_lagrangian {p : ℝ → ℝ} {ρₗ uₗ ρᵣ uᵣ s : ℝ}
    (hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s) :
    IsEulerLaxTwoShock p ρₗ uₗ ρᵣ uᵣ s ↔
      IsLaxTwoShock (lagrangianStressOfPressure p) ρₗ⁻¹ ρᵣ⁻¹ (-eulerMassFlux ρₗ uₗ s) := by
  have hm := eulerMassFlux_eq_of_rh hrh; rcases isEulerRankineHugoniot_iff.mp hrh with ⟨hρₗ, hρᵣ, _⟩
  obtain ⟨hs1ₗ, hs2ₗ⟩ := sqrt_lagStress_deriv (p := p) hρₗ
  obtain ⟨hs1ᵣ, hs2ᵣ⟩ := sqrt_lagStress_deriv (p := p) hρᵣ
  rw [isEulerLaxTwoShock_iff, isLaxTwoShock_iff, hs1ₗ, hs2ₗ, hs1ᵣ, hs2ᵣ,
    deriv_lagrangianStressOfPressure (inv_ne_zero hρₗ.ne'),
    deriv_lagrangianStressOfPressure (inv_ne_zero hρᵣ.ne'), inv_inv, inv_inv]
  simp only [eulerMassFlux_apply] at hm ⊢
  refine ⟨fun ⟨hpₗ, hpᵣ, _⟩ ↦ ⟨by nlinarith [Real.sqrt_pos.mpr hpᵣ],
    mul_pos (sq_pos_of_pos hρₗ) hpₗ, mul_pos (sq_pos_of_pos hρᵣ) hpᵣ, by nlinarith, by nlinarith⟩,
    fun ⟨_, hdₗ, hdᵣ, _⟩ ↦ ⟨pos_of_mul_pos_right hdₗ (sq_nonneg ρₗ),
      pos_of_mul_pos_right hdᵣ (sq_nonneg ρᵣ), by nlinarith, by nlinarith⟩⟩

/-- Under Rankine-Hugoniot, `IsEulerLaxOneShock` is equivalent to `IsLaxOneShock` at `-m`. -/
theorem isEulerLaxOneShock_iff_lagrangian {p : ℝ → ℝ} {ρₗ uₗ ρᵣ uᵣ s : ℝ}
    (hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s) :
    IsEulerLaxOneShock p ρₗ uₗ ρᵣ uᵣ s ↔
      IsLaxOneShock (lagrangianStressOfPressure p) ρₗ⁻¹ ρᵣ⁻¹ (-eulerMassFlux ρₗ uₗ s) := by
  have hm : eulerMassFlux ρᵣ (-uᵣ) (-s) = -eulerMassFlux ρₗ uₗ s := by
    rw [← eulerMassFlux_eq_of_rh hrh]; simp only [eulerMassFlux_apply]; ring
  rw [euler_laxOneShock_iff_reflect, isEulerLaxTwoShock_iff_lagrangian (euler_rh_reflect hrh),
    isLaxOneShock_iff_twoShock_swap, hm, neg_neg]

private lemma contDiffOn_lagStress {p : ℝ → ℝ} (hp : ContDiffOn ℝ 2 p (Set.Ioi 0)) :
    ContDiffOn ℝ 2 (lagrangianStressOfPressure p) (Set.Ioi 0) :=
  (hp.comp (fun w (hw : w ∈ Set.Ioi (0 : ℝ)) ↦ (contDiffAt_inv ℝ (ne_of_gt hw)).contDiffWithinAt)
    fun _ hw ↦ inv_pos.mpr hw).neg

private lemma strictAntiOn_deriv_lagStress {p : ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ioi 0)) (hgn : HasEulerGenuineNonlinearity p) :
    StrictAntiOn (deriv (lagrangianStressOfPressure p)) (Set.Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ))
    (((contDiffOn_lagStress hp).continuousOn_derivWithin isOpen_Ioi.uniqueDiffOn
      (by norm_num)).congr fun w hw ↦ (derivWithin_of_isOpen isOpen_Ioi hw).symm)
    fun w (hw : w ∈ interior (Set.Ioi (0 : ℝ))) ↦
      ((hasEulerGenuineNonlinearity_iff_lagrangian hp).mp hgn w
        (by rwa [interior_Ioi] at hw)).2

/-- Characterization and ordering consequences for Lax 2-shocks under `C²` genuine nonlinearity. -/
theorem euler_lax_twoShock_consequences {p : ℝ → ℝ} {ρₗ uₗ ρᵣ uᵣ s : ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ioi 0)) (hgn : HasEulerGenuineNonlinearity p)
    (hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s) :
    (IsEulerLaxTwoShock p ρₗ uₗ ρᵣ uᵣ s ↔ ρᵣ < ρₗ ∧ eulerMassFlux ρₗ uₗ s < 0) ∧
      (IsEulerLaxTwoShock p ρₗ uₗ ρᵣ uᵣ s →
        0 < Real.sqrt (ρᵣ ^ 2 * deriv p ρᵣ) ∧
          Real.sqrt (ρᵣ ^ 2 * deriv p ρᵣ) < -eulerMassFlux ρₗ uₗ s ∧
          -eulerMassFlux ρₗ uₗ s < Real.sqrt (ρₗ ^ 2 * deriv p ρₗ) ∧
          ρᵣ < ρₗ ∧ eulerMassFlux ρₗ uₗ s < 0 ∧ uᵣ < uₗ ∧ uₗ < s) := by
  obtain ⟨hρₗ, hρᵣ, hrhL⟩ := isEulerRankineHugoniot_iff_lagrangian.mp hrh
  let σ := lagrangianStressOfPressure p; let sL : ℝ := -eulerMassFlux ρₗ uₗ s
  have hlag := (hasEulerGenuineNonlinearity_iff_lagrangian hp).mp hgn
  have hanti := strictAntiOn_deriv_lagStress hp hgn
  obtain ⟨hs1, _⟩ := sqrt_lagStress_deriv (p := p) hρₗ
  obtain ⟨hs2, _⟩ := sqrt_lagStress_deriv (p := p) hρᵣ
  have hfwd : IsLaxTwoShock σ ρₗ⁻¹ ρᵣ⁻¹ sL → 0 < Real.sqrt (ρᵣ ^ 2 * deriv p ρᵣ) ∧
      Real.sqrt (ρᵣ ^ 2 * deriv p ρᵣ) < sL ∧ sL < Real.sqrt (ρₗ ^ 2 * deriv p ρₗ) ∧
      ρᵣ < ρₗ ∧ 0 < sL := fun hL ↦ by
    rcases isLaxTwoShock_iff.mp hL with ⟨hsL, _, hd₂, h1, h2⟩
    change Real.sqrt (deriv σ ρᵣ⁻¹) < sL at h1; change sL < Real.sqrt (deriv σ ρₗ⁻¹) at h2
    rw [hs2] at h1; rw [hs1] at h2
    have hd_lt : deriv σ ρᵣ⁻¹ < deriv σ ρₗ⁻¹ :=
      (Real.sqrt_lt_sqrt_iff hd₂.le).mp (by dsimp [σ]; rw [hs1, hs2]; exact h1.trans h2)
    have hw_lt : ρₗ⁻¹ < ρᵣ⁻¹ := by_contra fun hge ↦
      hd_lt.not_ge (hanti.antitoneOn (inv_pos.mpr hρᵣ) (inv_pos.mpr hρₗ) (not_lt.mp hge))
    exact ⟨Real.sqrt_pos.mpr (mul_pos (sq_pos_of_pos hρᵣ) (hgn ρᵣ hρᵣ).1), h1, h2,
      (inv_lt_inv₀ hρₗ hρᵣ).mp hw_lt, hsL⟩
  have hiff : IsLaxTwoShock σ ρₗ⁻¹ ρᵣ⁻¹ sL ↔ ρᵣ < ρₗ ∧ 0 < sL := by
    refine ⟨fun hL ↦ ⟨(hfwd hL).2.2.2.1, (hfwd hL).2.2.2.2⟩, fun ⟨hρ_lt, hsL⟩ ↦ ?_⟩
    have hw₁ : 0 < ρₗ⁻¹ := inv_pos.mpr hρₗ
    have hw_lt : ρₗ⁻¹ < ρᵣ⁻¹ := (inv_lt_inv₀ hρₗ hρᵣ).mpr hρ_lt
    have hσ_d : ∀ w ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ σ w := fun w hw ↦
      differentiableAt_of_deriv_ne_zero (hlag w hw).1.ne'
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope σ hw_lt
      (fun w hw ↦ (hσ_d w (hw₁.trans_le hw.1)).continuousAt.continuousWithinAt)
      (fun w hw ↦ (hσ_d w (hw₁.trans_le hw.1.le)).differentiableWithinAt)
    have hs_sq : sL ^ 2 = deriv σ ξ := (rh_sq_speed hrhL hw_lt.ne').trans hslope.symm
    rw [isLaxTwoShock_iff]
    refine ⟨hsL, (hlag ρₗ⁻¹ hw₁).1, (hlag ρᵣ⁻¹ (inv_pos.mpr hρᵣ)).1, ?_, ?_⟩
    · rw [← Real.sqrt_sq hsL.le]; exact Real.sqrt_lt_sqrt (hlag ρᵣ⁻¹ (inv_pos.mpr hρᵣ)).1.le
        (hs_sq ▸ hanti (hw₁.trans hξ.1) (inv_pos.mpr hρᵣ) hξ.2)
    · rw [← Real.sqrt_sq hsL.le]; exact Real.sqrt_lt_sqrt (sq_nonneg sL)
        (hs_sq ▸ hanti hw₁ (hw₁.trans hξ.1) hξ.1)
  rw [isEulerLaxTwoShock_iff_lagrangian hrh]
  refine ⟨hiff.trans (and_congr_right fun _ ↦ neg_pos), fun hL ↦ ?_⟩
  obtain ⟨hrt, hlt1, hlt2, hρ_lt, hm_pos⟩ := hfwd hL
  have hm_neg : eulerMassFlux ρₗ uₗ s < 0 := by linarith
  exact ⟨hrt, hlt1, hlt2, hρ_lt, hm_neg,
    by linarith [euler_vel_jump_eq_massFlux_mul_inv_sub hrh,
      mul_neg_of_neg_of_pos hm_neg (sub_pos.mpr ((inv_lt_inv₀ hρₗ hρᵣ).mpr hρ_lt))],
    by linarith [neg_of_mul_neg_right (hm_neg : ρₗ * (uₗ - s) < 0) hρₗ.le]⟩

/-- Characterization and ordering consequences for Lax 1-shocks under `C²` genuine nonlinearity. -/
theorem euler_lax_oneShock_consequences {p : ℝ → ℝ} {ρₗ uₗ ρᵣ uᵣ s : ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ioi 0)) (hgn : HasEulerGenuineNonlinearity p)
    (hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s) :
    (IsEulerLaxOneShock p ρₗ uₗ ρᵣ uᵣ s ↔ ρₗ < ρᵣ ∧ 0 < eulerMassFlux ρₗ uₗ s) ∧
      (IsEulerLaxOneShock p ρₗ uₗ ρᵣ uᵣ s →
        0 < Real.sqrt (ρₗ ^ 2 * deriv p ρₗ) ∧
          Real.sqrt (ρₗ ^ 2 * deriv p ρₗ) < eulerMassFlux ρₗ uₗ s ∧
          eulerMassFlux ρₗ uₗ s < Real.sqrt (ρᵣ ^ 2 * deriv p ρᵣ) ∧
          ρₗ < ρᵣ ∧ 0 < eulerMassFlux ρₗ uₗ s ∧ s < uᵣ ∧ uᵣ < uₗ) := by
  have hm : eulerMassFlux ρᵣ (-uᵣ) (-s) = -eulerMassFlux ρₗ uₗ s := by
    rw [← eulerMassFlux_eq_of_rh hrh]; simp only [eulerMassFlux_apply]; ring
  obtain ⟨hiff, hcons⟩ := euler_lax_twoShock_consequences hp hgn (euler_rh_reflect hrh)
  rw [euler_laxOneShock_iff_reflect]; rw [hm] at hiff hcons
  refine ⟨hiff.trans (and_congr_right fun _ ↦ neg_lt_zero), fun hL ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hcons hL
  exact ⟨h1, by linarith, by linarith, h4, by linarith, by linarith, by linarith⟩

end EulerShocks

/-! ### 2. Bohm Potential Identity, QHD PDE, Galilean Invariance, and ODE Reduction -/
section BohmAndODE

/-- Bohm (quantum) dispersive force density `ρ ((√ρ)'' / √ρ)'` evaluated at `x`. -/
def bohmDispersion (R : ℝ → ℝ) (x : ℝ) : ℝ :=
  R x * deriv (fun y ↦ deriv (deriv (fun z ↦ Real.sqrt (R z))) y / Real.sqrt (R y)) x
theorem bohmDispersion_def (R : ℝ → ℝ) (x : ℝ) : bohmDispersion R x =
    R x * deriv (fun y ↦ deriv (deriv (fun z ↦ Real.sqrt (R z))) y / Real.sqrt (R y)) x := by rfl
@[simp, grind =] theorem bohmDispersion_apply (R : ℝ → ℝ) (x : ℝ) : bohmDispersion R x =
    R x * deriv (fun y ↦ deriv (deriv (fun z ↦ Real.sqrt (R z))) y / Real.sqrt (R y)) x := by rfl

/-- **Bohm potential identity**: `R(x) ((√R)'' / √R)'(x) = (1 / 2) (R (ln R)'')'(x)`. -/
theorem bohmDispersion_eq_half_deriv_log {R : ℝ → ℝ} (hR : ContDiff ℝ 3 R)
    (hpos : ∀ x, 0 < R x) (x : ℝ) :
    bohmDispersion R x =
      (1 / 2) * deriv (fun y ↦ R y * deriv (deriv (fun z ↦ Real.log (R z))) y) x := by
  let L : ℝ → ℝ := fun z ↦ Real.log (R z); have hdR := fun z ↦ hR.differentiable (by norm_num) z
  have hR1_cd : ContDiff ℝ 2 (deriv R) := (contDiff_succ_iff_deriv.mp hR).2.2
  have hddR := fun z ↦ hR1_cd.differentiable (by norm_num) z
  have hd_s : deriv (fun z ↦ Real.sqrt (R z)) = fun z ↦ deriv R z / (2 * Real.sqrt (R z)) :=
    funext fun z ↦ (((Real.hasDerivAt_sqrt (hpos z).ne').comp z (hdR z).hasDerivAt).congr_deriv
      (by ring)).deriv
  have hd_l : deriv L = fun z ↦ deriv R z / R z := funext fun z ↦
    (((hdR z).hasDerivAt.log (hpos z).ne').congr_deriv (by ring)).deriv
  have hq_eq : (fun y ↦ deriv (deriv (fun z ↦ Real.sqrt (R z))) y / Real.sqrt (R y)) =
      fun y ↦ (1 / 2) * deriv (deriv L) y + (1 / 4) * (deriv L y) ^ 2 := funext fun y ↦ by
    have hrt : 0 < Real.sqrt (R y) := Real.sqrt_pos.mpr (hpos y)
    have h2rt : HasDerivAt (fun z ↦ 2 * Real.sqrt (R z)) (deriv R y / Real.sqrt (R y)) y :=
      (((Real.hasDerivAt_sqrt (hpos y).ne').comp y (hdR y).hasDerivAt).const_mul 2).congr_deriv
        (by ring)
    have hdds : deriv (deriv (fun z ↦ Real.sqrt (R z))) y =
        (deriv (deriv R) y * (2 * Real.sqrt (R y)) - deriv R y * (deriv R y / Real.sqrt (R y))) /
          (2 * Real.sqrt (R y)) ^ 2 := by
      rw [hd_s]; exact ((hddR y).hasDerivAt.div h2rt (by positivity)).deriv
    have hddl : deriv (deriv L) y =
        (deriv (deriv R) y * R y - deriv R y * deriv R y) / (R y) ^ 2 := by
      rw [hd_l]; exact ((hddR y).hasDerivAt.div (hdR y).hasDerivAt (hpos y).ne').deriv
    rw [hdds, hddl, hd_l]; field_simp [(hpos y).ne', hrt.ne']
    rw [show Real.sqrt (R y) ^ 4 = (Real.sqrt (R y) ^ 2) ^ 2 by ring, Real.sq_sqrt (hpos y).le]
    ring
  have hL1_cd : ContDiff ℝ 2 (deriv L) :=
    (contDiff_succ_iff_deriv.mp (hR.log fun z ↦ (hpos z).ne')).2.2
  have hdL1 := (hL1_cd.differentiable (by norm_num) x).hasDerivAt
  have hdL2 := (((contDiff_succ_iff_deriv.mp hL1_cd).2.2).differentiable one_ne_zero x).hasDerivAt
  have hq_der : HasDerivAt (fun y ↦ (1 / 2) * deriv (deriv L) y + (1 / 4) * (deriv L y) ^ 2)
      ((1 / 2) * deriv (deriv (deriv L)) x + (1 / 2) * deriv L x * deriv (deriv L) x) x :=
    ((hdL2.const_mul (1 / 2)).add ((hdL1.pow 2).const_mul (1 / 4))).congr_deriv (by ring)
  have hrhs := (hdR x).hasDerivAt.mul hdL2
  change HasDerivAt (fun y ↦ R y * deriv (deriv L) y)
    (deriv R x * deriv (deriv L) x + R x * deriv (deriv (deriv L)) x) x at hrhs
  rw [bohmDispersion_apply, hq_eq, hq_der.deriv, show (fun y ↦ R y * deriv (deriv fun z ↦
    Real.log (R z)) y) = fun y ↦ R y * deriv (deriv L) y from rfl, hrhs.deriv, hd_l]
  dsimp only; field_simp [(hpos x).ne']; ring

/-- Pointwise classical solution predicate at `(t, x)` for the 1D QHD system with viscosity. -/
def IsQHDSolAt (p : ℝ → ℝ) (ε δ : ℝ) (ρ j : ℝ → ℝ → ℝ) (t x : ℝ) : Prop :=
  0 < ρ t x ∧ HasDerivAt (fun τ ↦ ρ τ x) (-deriv (j t) x) t ∧ HasDerivAt (j t) (deriv (j t) x) x ∧
    HasDerivAt (deriv (j t)) (deriv (deriv (j t)) x) x ∧ HasDerivAt (ρ t) (deriv (ρ t) x) x ∧
    HasDerivAt (fun y ↦ Real.sqrt (ρ t y)) (deriv (fun y ↦ Real.sqrt (ρ t y)) x) x ∧
    HasDerivAt (deriv (fun y ↦ Real.sqrt (ρ t y)))
      (deriv (deriv (fun y ↦ Real.sqrt (ρ t y))) x) x ∧
    HasDerivAt (fun y ↦ deriv (deriv (fun z ↦ Real.sqrt (ρ t z))) y / Real.sqrt (ρ t y))
      (deriv (fun y ↦ deriv (deriv (fun z ↦ Real.sqrt (ρ t z))) y / Real.sqrt (ρ t y)) x) x ∧
    HasDerivAt (fun y ↦ (j t y) ^ 2 / ρ t y + p (ρ t y))
      (deriv (fun y ↦ (j t y) ^ 2 / ρ t y + p (ρ t y)) x) x ∧
    HasDerivAt (fun τ ↦ j τ x) (-deriv (fun y ↦ (j t y) ^ 2 / ρ t y + p (ρ t y)) x +
      ε * deriv (deriv (j t)) x + δ * bohmDispersion (ρ t) x) t
theorem isQHDSolAt_def (p : ℝ → ℝ) (ε δ : ℝ) (ρ j : ℝ → ℝ → ℝ) (t x : ℝ) :
    IsQHDSolAt p ε δ ρ j t x = (0 < ρ t x ∧ HasDerivAt (fun τ ↦ ρ τ x) (-deriv (j t) x) t ∧
      HasDerivAt (j t) (deriv (j t) x) x ∧ HasDerivAt (deriv (j t)) (deriv (deriv (j t)) x) x ∧
      HasDerivAt (ρ t) (deriv (ρ t) x) x ∧
      HasDerivAt (fun y ↦ Real.sqrt (ρ t y)) (deriv (fun y ↦ Real.sqrt (ρ t y)) x) x ∧
      HasDerivAt (deriv (fun y ↦ Real.sqrt (ρ t y)))
        (deriv (deriv (fun y ↦ Real.sqrt (ρ t y))) x) x ∧
      HasDerivAt (fun y ↦ deriv (deriv (fun z ↦ Real.sqrt (ρ t z))) y / Real.sqrt (ρ t y))
        (deriv (fun y ↦ deriv (deriv (fun z ↦ Real.sqrt (ρ t z))) y / Real.sqrt (ρ t y)) x) x ∧
      HasDerivAt (fun y ↦ (j t y) ^ 2 / ρ t y + p (ρ t y))
        (deriv (fun y ↦ (j t y) ^ 2 / ρ t y + p (ρ t y)) x) x ∧
      HasDerivAt (fun τ ↦ j τ x) (-deriv (fun y ↦ (j t y) ^ 2 / ρ t y + p (ρ t y)) x +
        ε * deriv (deriv (j t)) x + δ * bohmDispersion (ρ t) x) t) := by rfl
@[simp, grind =] theorem isQHDSolAt_iff {p : ℝ → ℝ} {ε δ : ℝ} {ρ j : ℝ → ℝ → ℝ} {t x : ℝ} :
    IsQHDSolAt p ε δ ρ j t x ↔ 0 < ρ t x ∧ HasDerivAt (fun τ ↦ ρ τ x) (-deriv (j t) x) t ∧
      HasDerivAt (j t) (deriv (j t) x) x ∧ HasDerivAt (deriv (j t)) (deriv (deriv (j t)) x) x ∧
      HasDerivAt (ρ t) (deriv (ρ t) x) x ∧
      HasDerivAt (fun y ↦ Real.sqrt (ρ t y)) (deriv (fun y ↦ Real.sqrt (ρ t y)) x) x ∧
      HasDerivAt (deriv (fun y ↦ Real.sqrt (ρ t y)))
        (deriv (deriv (fun y ↦ Real.sqrt (ρ t y))) x) x ∧
      HasDerivAt (fun y ↦ deriv (deriv (fun z ↦ Real.sqrt (ρ t z))) y / Real.sqrt (ρ t y))
        (deriv (fun y ↦ deriv (deriv (fun z ↦ Real.sqrt (ρ t z))) y / Real.sqrt (ρ t y)) x) x ∧
      HasDerivAt (fun y ↦ (j t y) ^ 2 / ρ t y + p (ρ t y))
        (deriv (fun y ↦ (j t y) ^ 2 / ρ t y + p (ρ t y)) x) x ∧
      HasDerivAt (fun τ ↦ j τ x) (-deriv (fun y ↦ (j t y) ^ 2 / ρ t y + p (ρ t y)) x +
        ε * deriv (deriv (j t)) x + δ * bohmDispersion (ρ t) x) t := by rfl
/-- Classical solution predicate on `ℝ × ℝ` for the 1D QHD system with viscosity. -/
def IsQHDSol (p : ℝ → ℝ) (ε δ : ℝ) (ρ j : ℝ → ℝ → ℝ) : Prop := ∀ t x : ℝ, IsQHDSolAt p ε δ ρ j t x
theorem isQHDSol_def (p : ℝ → ℝ) (ε δ : ℝ) (ρ j : ℝ → ℝ → ℝ) :
    IsQHDSol p ε δ ρ j = ∀ t x : ℝ, IsQHDSolAt p ε δ ρ j t x := by rfl
@[simp, grind =] theorem isQHDSol_iff {p : ℝ → ℝ} {ε δ : ℝ} {ρ j : ℝ → ℝ → ℝ} :
    IsQHDSol p ε δ ρ j ↔ ∀ t x : ℝ, IsQHDSolAt p ε δ ρ j t x := by rfl
/-- Classical QHD traveling-wave profile `(ρ(τ), j(τ))` in `τ = (x - s t) / √δ`. -/
def IsQHDTravelingWave (p : ℝ → ℝ) (ε δ s ρₗ uₗ ρᵣ uᵣ : ℝ) (ρ j : ℝ → ℝ) : Prop :=
  0 < ε ∧ 0 < δ ∧ 0 < ρₗ ∧ 0 < ρᵣ ∧ ContDiff ℝ 3 ρ ∧ (∀ τ, 0 < ρ τ) ∧
    IsQHDSol p ε δ (fun t x ↦ ρ ((x - s * t) / Real.sqrt δ))
      (fun t x ↦ j ((x - s * t) / Real.sqrt δ)) ∧
    Tendsto ρ atBot (𝓝 ρₗ) ∧ Tendsto ρ atTop (𝓝 ρᵣ) ∧ Tendsto j atBot (𝓝 (ρₗ * uₗ)) ∧
    Tendsto j atTop (𝓝 (ρᵣ * uᵣ)) ∧ Tendsto (deriv ρ) atBot (𝓝 0) ∧
    Tendsto (deriv ρ) atTop (𝓝 0) ∧
    Tendsto (deriv (deriv (fun τ ↦ Real.log (ρ τ)))) atBot (𝓝 0) ∧
    Tendsto (deriv (deriv (fun τ ↦ Real.log (ρ τ)))) atTop (𝓝 0)
theorem isQHDTravelingWave_def (p : ℝ → ℝ) (ε δ s ρₗ uₗ ρᵣ uᵣ : ℝ) (ρ j : ℝ → ℝ) :
    IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ j =
      (0 < ε ∧ 0 < δ ∧ 0 < ρₗ ∧ 0 < ρᵣ ∧ ContDiff ℝ 3 ρ ∧ (∀ τ, 0 < ρ τ) ∧
        IsQHDSol p ε δ (fun t x ↦ ρ ((x - s * t) / Real.sqrt δ))
          (fun t x ↦ j ((x - s * t) / Real.sqrt δ)) ∧
        Tendsto ρ atBot (𝓝 ρₗ) ∧ Tendsto ρ atTop (𝓝 ρᵣ) ∧ Tendsto j atBot (𝓝 (ρₗ * uₗ)) ∧
        Tendsto j atTop (𝓝 (ρᵣ * uᵣ)) ∧ Tendsto (deriv ρ) atBot (𝓝 0) ∧
        Tendsto (deriv ρ) atTop (𝓝 0) ∧
        Tendsto (deriv (deriv (fun τ ↦ Real.log (ρ τ)))) atBot (𝓝 0) ∧
        Tendsto (deriv (deriv (fun τ ↦ Real.log (ρ τ)))) atTop (𝓝 0)) := by rfl
@[simp, grind =] theorem isQHDTravelingWave_iff
    {p : ℝ → ℝ} {ε δ s ρₗ uₗ ρᵣ uᵣ : ℝ} {ρ j : ℝ → ℝ} :
    IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ j ↔
      0 < ε ∧ 0 < δ ∧ 0 < ρₗ ∧ 0 < ρᵣ ∧ ContDiff ℝ 3 ρ ∧ (∀ τ, 0 < ρ τ) ∧
        IsQHDSol p ε δ (fun t x ↦ ρ ((x - s * t) / Real.sqrt δ))
          (fun t x ↦ j ((x - s * t) / Real.sqrt δ)) ∧
        Tendsto ρ atBot (𝓝 ρₗ) ∧ Tendsto ρ atTop (𝓝 ρᵣ) ∧ Tendsto j atBot (𝓝 (ρₗ * uₗ)) ∧
        Tendsto j atTop (𝓝 (ρᵣ * uᵣ)) ∧ Tendsto (deriv ρ) atBot (𝓝 0) ∧
        Tendsto (deriv ρ) atTop (𝓝 0) ∧
        Tendsto (deriv (deriv (fun τ ↦ Real.log (ρ τ)))) atBot (𝓝 0) ∧
        Tendsto (deriv (deriv (fun τ ↦ Real.log (ρ τ)))) atTop (𝓝 0) := by rfl
/-- Logarithmic QHD traveling-wave forcing `ψ(x)`. -/
def qhdLogForce (p : ℝ → ℝ) (ρₗ m x : ℝ) : ℝ :=
  -(2 / Real.exp x) * (p (Real.exp x) - p ρₗ + m ^ 2 * ((Real.exp x)⁻¹ - ρₗ⁻¹))
theorem qhdLogForce_def (p : ℝ → ℝ) (ρₗ m : ℝ) : qhdLogForce p ρₗ m = fun x ↦
    -(2 / Real.exp x) * (p (Real.exp x) - p ρₗ + m ^ 2 * ((Real.exp x)⁻¹ - ρₗ⁻¹)) := by rfl
@[simp, grind =] theorem qhdLogForce_apply (p : ℝ → ℝ) (ρₗ m x : ℝ) : qhdLogForce p ρₗ m x =
    -(2 / Real.exp x) * (p (Real.exp x) - p ρₗ + m ^ 2 * ((Real.exp x)⁻¹ - ρₗ⁻¹)) := by rfl
/-- Specific-volume QHD forcing `f(w) = 2 w (σ(w) - σ(wₗ) - m² (w - wₗ))`. -/
def qhdSpecVolForce (σ : ℝ → ℝ) (wₗ m w : ℝ) : ℝ := 2 * w * (σ w - σ wₗ - m ^ 2 * (w - wₗ))
theorem qhdSpecVolForce_def (σ : ℝ → ℝ) (wₗ m : ℝ) :
    qhdSpecVolForce σ wₗ m = fun w ↦ 2 * w * (σ w - σ wₗ - m ^ 2 * (w - wₗ)) := by rfl
@[simp, grind =] theorem qhdSpecVolForce_apply (σ : ℝ → ℝ) (wₗ m w : ℝ) :
    qhdSpecVolForce σ wₗ m w = 2 * w * (σ w - σ wₗ - m ^ 2 * (w - wₗ)) := by rfl
/-- Normalized logarithmic potential `Ψ(x) = ∫_{ln ρᵣ}^x ψ(z) dz`. -/
def qhdLogPotential (p : ℝ → ℝ) (ρₗ ρᵣ m x : ℝ) : ℝ :=
  ∫ z in Real.log ρᵣ..x, qhdLogForce p ρₗ m z
theorem qhdLogPotential_def (p : ℝ → ℝ) (ρₗ ρᵣ m : ℝ) :
    qhdLogPotential p ρₗ ρᵣ m = fun x ↦ ∫ z in Real.log ρᵣ..x, qhdLogForce p ρₗ m z := by rfl
@[simp, grind =] theorem qhdLogPotential_apply (p : ℝ → ℝ) (ρₗ ρᵣ m x : ℝ) :
    qhdLogPotential p ρₗ ρᵣ m x = ∫ z in Real.log ρᵣ..x, qhdLogForce p ρₗ m z := by rfl
/-- Equivalence `ψ(x) = f(e^{-x})` between Eulerian `qhdLogForce` and `qhdSpecVolForce`. -/
theorem qhdLogForce_eq_specVolForce (p : ℝ → ℝ) (ρₗ m x : ℝ) :
    qhdLogForce p ρₗ m x =
      qhdSpecVolForce (lagrangianStressOfPressure p) ρₗ⁻¹ m (Real.exp (-x)) := by
  simp only [qhdLogForce_apply, qhdSpecVolForce_apply, lagrangianStressOfPressure_apply,
    Real.exp_neg, inv_inv]; field_simp [(Real.exp_pos x).ne']; ring
/-- Symmetry `qhdLogForce p ρₗ m = qhdLogForce p ρᵣ m` across Rankine-Hugoniot end states. -/
theorem qhdLogForce_eq_of_rh {p : ℝ → ℝ} {ρₗ uₗ ρᵣ uᵣ s : ℝ}
    (hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s) :
    qhdLogForce p ρₗ (eulerMassFlux ρₗ uₗ s) = qhdLogForce p ρᵣ (eulerMassFlux ρₗ uₗ s) := by
  ext x; simp only [qhdLogForce_apply]; have hsq := eulerMassFlux_sq_mul_inv_sub hrh
  rw [show p (Real.exp x) - p ρₗ + eulerMassFlux ρₗ uₗ s ^ 2 * ((Real.exp x)⁻¹ - ρₗ⁻¹) =
    p (Real.exp x) - p ρᵣ + eulerMassFlux ρₗ uₗ s ^ 2 * ((Real.exp x)⁻¹ - ρᵣ⁻¹) by linarith]
/-- Derivative `f'(w₀) = 2 w₀ (σ'(w₀) - m²)` at any root `σ(w₀) - σ(wₗ) - m² (w₀ - wₗ) = 0`. -/
theorem deriv_qhdSpecVolForce_at_root {σ : ℝ → ℝ} {wₗ m w₀ : ℝ}
    (hσ : DifferentiableAt ℝ σ w₀) (hroot : σ w₀ - σ wₗ - m ^ 2 * (w₀ - wₗ) = 0) :
    deriv (qhdSpecVolForce σ wₗ m) w₀ = 2 * w₀ * (deriv σ w₀ - m ^ 2) := by
  have hd1 : HasDerivAt (fun w : ℝ ↦ 2 * w) (2 : ℝ) w₀ := by
    simpa using (hasDerivAt_id w₀).const_mul (2 : ℝ)
  have hd2 : HasDerivAt (fun w ↦ σ w - σ wₗ - m ^ 2 * (w - wₗ)) (deriv σ w₀ - m ^ 2) w₀ :=
    ((hσ.hasDerivAt.sub_const (σ wₗ)).sub
      (((hasDerivAt_id w₀).sub_const wₗ).const_mul (m ^ 2))).congr_deriv (by ring)
  exact ((hd1.mul hd2).congr_deriv (by rw [hroot]; ring)).deriv

private lemma contDiff_qhdLogForce {p : ℝ → ℝ} {n : WithTop ℕ∞}
    (hp : ContDiffOn ℝ n p (Set.Ioi 0)) (ρₗ m : ℝ) : ContDiff ℝ n (qhdLogForce p ρₗ m) := by
  rw [qhdLogForce_def]
  have hinv_exp : ContDiff ℝ n (fun x ↦ (Real.exp x)⁻¹) := contDiff_iff_contDiffAt.mpr fun x ↦
    (contDiffAt_inv ℝ (Real.exp_pos x).ne').comp x Real.contDiff_exp.contDiffAt
  exact ((contDiff_const.div Real.contDiff_exp fun x ↦ (Real.exp_pos x).ne').neg).mul
    (((hp.comp_contDiff Real.contDiff_exp Real.exp_pos).sub contDiff_const).add
      (contDiff_const.mul (hinv_exp.sub contDiff_const)))

/-- Derivative `dΨ/dx = ψ(x)` and specific-volume integral representation `\eqref{formpsi}`. -/
theorem qhdLogPotential_eq_specVol_integral {p : ℝ → ℝ} (hp : ContinuousOn p (Set.Ioi 0))
    {ρᵣ : ℝ} (hρᵣ : 0 < ρᵣ) (ρₗ m x : ℝ) :
    HasDerivAt (qhdLogPotential p ρₗ ρᵣ m) (qhdLogForce p ρₗ m x) x ∧
      qhdLogPotential p ρₗ ρᵣ m x =
        -2 * ∫ z in ρᵣ⁻¹..Real.exp (-x),
          (lagrangianStressOfPressure p z - lagrangianStressOfPressure p ρₗ⁻¹ -
            m ^ 2 * (z - ρₗ⁻¹)) := by
  have hψ_c : Continuous (qhdLogForce p ρₗ m) :=
    contDiff_zero.mp (contDiff_qhdLogForce (contDiffOn_zero.mpr hp) ρₗ m)
  have hdΨ : ∀ y, HasDerivAt (qhdLogPotential p ρₗ ρᵣ m) (qhdLogForce p ρₗ m y) y := fun y ↦
    qhdLogPotential_def p ρₗ ρᵣ m ▸ intervalIntegral.integral_hasDerivAt_right
      (hψ_c.intervalIntegrable _ _) hψ_c.aestronglyMeasurable.stronglyMeasurableAtFilter
      hψ_c.continuousAt
  let g : ℝ → ℝ := fun z ↦ lagrangianStressOfPressure p z - lagrangianStressOfPressure p ρₗ⁻¹ -
    m ^ 2 * (z - ρₗ⁻¹)
  have hg_c : ContinuousOn g (Set.Ioi 0) :=
    (((hp.comp (continuousOn_inv₀.mono fun _ (hz : _ ∈ Set.Ioi (0 : ℝ)) ↦ hz.ne')
      fun _ hz ↦ inv_pos.mpr hz).neg).sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  let R : ℝ → ℝ := fun y ↦ -2 * ∫ z in ρᵣ⁻¹..Real.exp (-y), g z
  have hR_d : ∀ y, HasDerivAt R (qhdLogForce p ρₗ m y) y := fun y ↦ by
    have hgi : IntervalIntegrable g volume ρᵣ⁻¹ (Real.exp (-y)) :=
      (hg_c.mono fun z (hz : z ∈ Set.uIcc _ _) ↦
        lt_of_lt_of_le (lt_min (inv_pos.mpr hρᵣ) (Real.exp_pos _)) hz.1).intervalIntegrable
    have h1 := intervalIntegral.integral_hasDerivAt_right hgi
      (hg_c.stronglyMeasurableAtFilter isOpen_Ioi _ (Real.exp_pos _))
      (hg_c.continuousAt (isOpen_Ioi.mem_nhds (Real.exp_pos _)))
    have h2 : HasDerivAt (fun t ↦ Real.exp (-t)) (-Real.exp (-y)) y := by
      simpa using ((hasDerivAt_id y).neg).exp
    refine ((h1.comp y h2).const_mul (-2)).congr_deriv ?_
    rw [qhdLogForce_eq_specVolForce, qhdSpecVolForce_apply]; dsimp [g]; ring
  have h0 := is_const_of_deriv_eq_zero (fun y ↦ ((hdΨ y).sub (hR_d y)).differentiableAt)
    (fun y ↦ by rw [((hdΨ y).sub (hR_d y)).deriv]; ring) x (Real.log ρᵣ)
  have hR0 : R (Real.log ρᵣ) = 0 := by
    dsimp [R]; rw [Real.exp_neg, Real.exp_log hρᵣ, intervalIntegral.integral_same, mul_zero]
  have hΨ0 : qhdLogPotential p ρₗ ρᵣ m (Real.log ρᵣ) = 0 := by simp [qhdLogPotential_apply]
  exact ⟨hdΨ x, by dsimp [R, g] at h0 hR0; linarith⟩

private lemma hasDerivAt_tw_spatial {f : ℝ → ℝ} {s t r : ℝ}
    (hf : ∀ τ, HasDerivAt f (deriv f τ) τ) (y : ℝ) :
    HasDerivAt (fun z ↦ f ((z - s * t) / r)) (deriv f ((y - s * t) / r) * r⁻¹) y :=
  (hf ((y - s * t) / r)).comp y
    (by simpa [div_eq_mul_inv] using ((hasDerivAt_id y).sub_const (s * t)).div_const r)

private lemma unscale_spatial_deriv {F G : ℝ → ℝ} {r k : ℝ} (hr : r ≠ 0) (hk : k ≠ 0)
    (hF : ∀ x, HasDerivAt F (deriv F x) x) (hFG : ∀ z, F (z * r) = G z / k) :
    (∀ τ, HasDerivAt G (deriv F (τ * r) * (r * k)) τ) ∧
      (∀ x, deriv F x = deriv G (x / r) / (r * k)) := by
  have hG : ∀ τ, HasDerivAt G (deriv F (τ * r) * (r * k)) τ := fun τ ↦ by
    have hc := ((hF (τ * r)).comp τ (by simpa using (hasDerivAt_id τ).mul_const r)).const_mul k
    change HasDerivAt (fun z ↦ k * F (z * r)) (k * (deriv F (τ * r) * r)) τ at hc
    rw [show (fun z ↦ k * F (z * r)) = G from funext fun z ↦ by rw [hFG z, mul_div_cancel₀ _ hk]]
      at hc
    exact hc.congr_deriv (by ring)
  exact ⟨hG, fun x ↦ (eq_div_iff (mul_ne_zero hr hk)).mpr
    (by have h1 := (hG (x / r)).deriv; rw [div_mul_cancel₀ x hr] at h1; exact h1.symm)⟩

private lemma bohm_spatial_derivatives {R : ℝ → ℝ} (hR : ContDiff ℝ 3 R) (hpos : ∀ τ, 0 < R τ)
    (s t r x : ℝ) :
    let Rtx := fun y ↦ R ((y - s * t) / r); let τ := (x - s * t) / r
    HasDerivAt (fun y ↦ Real.sqrt (Rtx y)) (deriv (fun y ↦ Real.sqrt (Rtx y)) x) x ∧
      HasDerivAt (deriv (fun y ↦ Real.sqrt (Rtx y)))
        (deriv (deriv (fun y ↦ Real.sqrt (Rtx y))) x) x ∧
      HasDerivAt (fun y ↦ deriv (deriv (fun z ↦ Real.sqrt (Rtx z))) y / Real.sqrt (Rtx y))
        (deriv (fun y ↦ deriv (deriv (fun z ↦ Real.sqrt (Rtx z))) y / Real.sqrt (Rtx y)) x) x ∧
      bohmDispersion Rtx x = (1 / 2) *
        deriv (fun y ↦ R y * deriv (deriv (fun z ↦ Real.log (R z))) y) τ * (r⁻¹) ^ 3 := by
  intro Rtx τ; let S : ℝ → ℝ := fun z ↦ Real.sqrt (R z)
  have hS_cd : ContDiff ℝ 3 S := contDiff_iff_contDiffAt.mpr fun z ↦
    (Real.contDiffAt_sqrt (hpos z).ne').comp z hR.contDiffAt
  have hS1_cd : ContDiff ℝ 2 (deriv S) := (contDiff_succ_iff_deriv.mp hS_cd).2.2
  have hS2_cd : ContDiff ℝ 1 (deriv (deriv S)) := (contDiff_succ_iff_deriv.mp hS1_cd).2.2
  have hd1_all := hasDerivAt_tw_spatial (s := s) (t := t) (r := r)
    fun z ↦ (hS_cd.differentiable (by norm_num) z).hasDerivAt
  have hd1_eq : deriv (fun w ↦ Real.sqrt (Rtx w)) = fun y ↦ deriv S ((y - s * t) / r) * r⁻¹ :=
    funext fun y ↦ (hd1_all y).deriv
  have hd2_all : ∀ y, HasDerivAt (deriv (fun w ↦ Real.sqrt (Rtx w)))
      (deriv (deriv S) ((y - s * t) / r) * r⁻¹ * r⁻¹) y := fun y ↦ by
    rw [hd1_eq]; exact (hasDerivAt_tw_spatial
      (fun z ↦ (hS1_cd.differentiable (by norm_num) z).hasDerivAt) y).mul_const r⁻¹
  have hd2_eq : deriv (deriv (fun w ↦ Real.sqrt (Rtx w))) =
      fun y ↦ deriv (deriv S) ((y - s * t) / r) * (r⁻¹ * r⁻¹) :=
    funext fun y ↦ by rw [(hd2_all y).deriv]; ring
  have hd3 : HasDerivAt (fun y ↦ deriv (deriv (fun w ↦ Real.sqrt (Rtx w))) y / Real.sqrt (Rtx y))
      (deriv (fun w ↦ deriv (deriv S) w / S w) τ * r⁻¹ * (r⁻¹ * r⁻¹)) x := by
    rw [show (fun y ↦ deriv (deriv (fun w ↦ Real.sqrt (Rtx w))) y / Real.sqrt (Rtx y)) =
      fun y ↦ ((fun w ↦ deriv (deriv S) w / S w) ((y - s * t) / r)) * (r⁻¹ * r⁻¹) from
      funext fun y ↦ by rw [hd2_eq]; dsimp [S, Rtx]; ring]
    exact (hasDerivAt_tw_spatial (fun z ↦ (((hS2_cd.differentiable one_ne_zero z).div
      (hS_cd.differentiable (by norm_num) z) (Real.sqrt_pos.mpr (hpos z)).ne')).hasDerivAt)
      x).mul_const (r⁻¹ * r⁻¹)
  refine ⟨(hd1_all x).congr_deriv (hd1_all x).deriv.symm,
    (hd2_all x).congr_deriv (hd2_all x).deriv.symm, hd3.congr_deriv hd3.deriv.symm, ?_⟩
  rw [bohmDispersion_apply, hd3.deriv, ← bohmDispersion_eq_half_deriv_log hR hpos τ,
    bohmDispersion_apply]; dsimp [Rtx, τ, S]; ring

/-- **Bidirectional QHD traveling-wave ODE reduction** (`\eqref{twsystem}`–`\eqref{secondorder}`).
-/
theorem isQHDTravelingWave_iff_logODE {p : ℝ → ℝ} (hp : ContDiffOn ℝ 1 p (Set.Ioi 0))
    {ε δ s ρₗ uₗ ρᵣ uᵣ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {ρ j : ℝ → ℝ} :
    IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ j ↔
      IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s ∧ (∀ τ, 0 < ρ τ) ∧
        (∀ τ, j τ = s * ρ τ + eulerMassFlux ρₗ uₗ s) ∧
        ODE.IsDampedSecondOrderSolution (qhdLogForce p ρₗ (eulerMassFlux ρₗ uₗ s))
          (2 * s * ε / Real.sqrt δ) (fun τ ↦ Real.log (ρ τ)) ∧
        Tendsto (fun τ ↦ Real.log (ρ τ)) atBot (𝓝 (Real.log ρₗ)) ∧
        Tendsto (fun τ ↦ Real.log (ρ τ)) atTop (𝓝 (Real.log ρᵣ)) ∧
        Tendsto (deriv (fun τ ↦ Real.log (ρ τ))) atBot (𝓝 0) ∧
        Tendsto (deriv (fun τ ↦ Real.log (ρ τ))) atTop (𝓝 0) := by
  let r : ℝ := Real.sqrt δ; have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
  have hr_sq : r ^ 2 = δ := Real.sq_sqrt hδ.le
  let m : ℝ := eulerMassFlux ρₗ uₗ s; let c : ℝ := s * ε / r
  let X : ℝ → ℝ := fun τ ↦ Real.log (ρ τ)
  refine ⟨fun htw ↦ ?_, fun ⟨hrh, hpos, hj_eq, hode, hx_bot, hx_top, hdx_bot, hdx_top⟩ ↦ ?_⟩
  · rcases isQHDTravelingWave_iff.mp htw with ⟨_, _, hρₗ, hρᵣ, hρ_cd, hpos, hsol, hρ_bot, hρ_top,
      hj_bot, hj_top, hdρ_bot, hdρ_top, hddX_bot, hddX_top⟩
    have hX_cd : ContDiff ℝ 3 X := hρ_cd.log fun τ ↦ (hpos τ).ne'
    have hX1_cd : ContDiff ℝ 2 (deriv X) := (contDiff_succ_iff_deriv.mp hX_cd).2.2
    have hX2_cd : ContDiff ℝ 1 (deriv (deriv X)) := (contDiff_succ_iff_deriv.mp hX1_cd).2.2
    have hρ1_cd : ContDiff ℝ 2 (deriv ρ) := (contDiff_succ_iff_deriv.mp hρ_cd).2.2
    have hρ_d := fun τ ↦ (hρ_cd.differentiable (by norm_num) τ).hasDerivAt
    have hρ1_d := fun τ ↦ (hρ1_cd.differentiable (by norm_num) τ).hasDerivAt
    have u0 : ∀ {G : ℝ → ℝ} (hF : ∀ x, HasDerivAt (fun y ↦ G ((y - s * 0) / Real.sqrt δ))
        (deriv (fun y ↦ G ((y - s * 0) / Real.sqrt δ)) x) x),
        (∀ τ, HasDerivAt G (deriv (fun y ↦ G ((y - s * 0) / Real.sqrt δ)) (τ * r) * (r * 1)) τ) ∧
        (∀ x, deriv (fun y ↦ G ((y - s * 0) / Real.sqrt δ)) x = deriv G (x / r) / (r * 1)) :=
      fun {G} hF ↦ unscale_spatial_deriv hr_ne one_ne_zero hF fun z ↦ by
        rw [mul_zero, sub_zero, show Real.sqrt δ = r from rfl, mul_div_cancel_right₀ z hr_ne,
          div_one]
    obtain ⟨hj_has, hJd_eq⟩ := u0 fun x ↦ (hsol 0 x).2.2.1
    have hj_diff : Differentiable ℝ j := fun τ ↦ (hj_has τ).differentiableAt
    obtain ⟨_, hJdd_eq⟩ := unscale_spatial_deriv (G := deriv j) hr_ne hr_ne
      (fun x ↦ (hsol 0 x).2.2.2.1) fun z ↦ by rw [hJd_eq, mul_div_cancel_right₀ z hr_ne, mul_one]
    let flux : ℝ → ℝ := fun τ ↦ (j τ) ^ 2 / ρ τ + p (ρ τ)
    obtain ⟨hflux_has, hFd_eq⟩ := u0 (G := flux) fun x ↦ (hsol 0 x).2.2.2.2.2.2.2.2.1
    have hlin_t : ∀ τ, HasDerivAt (fun t' ↦ (τ * r - s * t') / r) (-s / r) 0 := fun τ ↦
      (((hasDerivAt_const 0 (τ * r)).sub ((hasDerivAt_id 0).const_mul s)).div_const r).congr_deriv
        (by ring)
    have hdj_eq : ∀ τ, deriv j τ = s * deriv ρ τ := fun τ ↦ by
      have hRt : HasDerivAt (fun t' ↦ ρ ((τ * r - s * t') / r)) (deriv ρ τ * (-s / r)) 0 := by
        have h0 := (hρ_d ((τ * r - s * 0) / r)).comp 0 (hlin_t τ)
        rwa [mul_zero, sub_zero, mul_div_cancel_right₀ τ hr_ne] at h0
      have heq := hRt.unique (hsol 0 (τ * r)).2.1
      rw [hJd_eq, mul_div_cancel_right₀ τ hr_ne, mul_one] at heq
      have hmul := congrArg (· * r) heq; field_simp [hr_ne] at hmul; linarith
    have hj_rel : ∀ τ, j τ = s * ρ τ + m := fun τ ↦ by
      have hd_sub : ∀ z, HasDerivAt (fun w ↦ j w - s * ρ w) (deriv j z - s * deriv ρ z) z :=
        fun z ↦ (hj_diff z).hasDerivAt.sub ((hρ_d z).const_mul s)
      have hconst := is_const_of_deriv_eq_zero (fun z ↦ (hd_sub z).differentiableAt)
        fun z ↦ by rw [(hd_sub z).deriv, hdj_eq z]; ring
      have heq := tendsto_nhds_unique (tendsto_const_nhds.congr fun z ↦ hconst τ z)
        (hj_bot.sub (hρ_bot.const_mul s))
      dsimp [m]; rw [eulerMassFlux_apply]; linarith
    have hrh1 : -s * (ρᵣ - ρₗ) + (ρᵣ * uᵣ - ρₗ * uₗ) = 0 := by
      have hjeq := tendsto_nhds_unique (hj_top.congr fun z ↦ hj_rel z)
        ((hρ_top.const_mul s).add tendsto_const_nhds)
      dsimp [m] at hjeq; rw [eulerMassFlux_apply] at hjeq; linarith
    have hddj_eq : ∀ τ, deriv (deriv j) τ = s * deriv (deriv ρ) τ := fun τ ↦ by
      rw [show deriv j = fun z ↦ s * deriv ρ z from funext hdj_eq]
      exact ((hρ1_d τ).const_mul s).deriv
    let H : ℝ → ℝ := fun z ↦ (1 / 2) * (ρ z * deriv (deriv X) z) + c * deriv ρ z -
      (-s * j z + flux z - (-s * (ρₗ * uₗ) + ρₗ * uₗ ^ 2 + p ρₗ))
    have hHd_all : ∀ τ, HasDerivAt H ((1 / 2) * deriv (fun y ↦ ρ y * deriv (deriv X) y) τ +
        c * deriv (deriv ρ) τ - (-s * (s * deriv ρ τ) + deriv flux τ)) τ := fun τ ↦ by
      have hB_d : HasDerivAt (fun y ↦ (1 / 2) * (ρ y * deriv (deriv X) y))
          ((1 / 2) * deriv (fun y ↦ ρ y * deriv (deriv X) y) τ) τ :=
        ((hρ_cd.differentiable (by norm_num) τ).mul
          (hX2_cd.differentiable one_ne_zero τ)).hasDerivAt.const_mul (1 / 2)
      have h3 : HasDerivAt (fun z ↦ -s * j z) (-s * (s * deriv ρ τ)) τ := by
        rw [← hdj_eq τ]; exact (hj_diff τ).hasDerivAt.const_mul (-s)
      have hfl := (hflux_has τ).congr_deriv (hflux_has τ).deriv.symm
      exact ((hB_d.add ((hρ1_d τ).const_mul c)).sub
        ((h3.add hfl).sub_const _)).congr_deriv (by ring)
    have hH_const := is_const_of_deriv_eq_zero (fun z ↦ (hHd_all z).differentiableAt) fun τ ↦ by
      have hJt : HasDerivAt (fun t' ↦ j ((τ * r - s * t') / r)) (deriv j τ * (-s / r)) 0 := by
        have h0 := (hj_diff ((τ * r - s * 0) / r)).hasDerivAt.comp 0 (hlin_t τ)
        rwa [mul_zero, sub_zero, mul_div_cancel_right₀ τ hr_ne] at h0
      have heq := hJt.unique (hsol 0 (τ * r)).2.2.2.2.2.2.2.2.2
      obtain ⟨_, _, _, hbohm_sc⟩ := bohm_spatial_derivatives hρ_cd hpos s 0 r (τ * r)
      have hbohm_sc' : bohmDispersion (fun y ↦ ρ ((y - s * 0) / r)) (τ * r) =
          (1 / 2) * deriv (fun y ↦ ρ y * deriv (deriv X) y) τ * r⁻¹ ^ 3 := by
        simpa [X, mul_zero, sub_zero, mul_div_cancel_right₀ τ hr_ne] using hbohm_sc
      rw [hFd_eq, hJdd_eq, show Real.sqrt δ = r from rfl, hbohm_sc',
        mul_div_cancel_right₀ τ hr_ne, mul_one, hdj_eq τ, hddj_eq τ] at heq
      have hmul := congrArg (· * r) heq
      have heq2 : -s ^ 2 * deriv ρ τ = -deriv flux τ + c * deriv (deriv ρ) τ +
          (1 / 2) * deriv (fun y ↦ ρ y * deriv (deriv X) y) τ := by
        dsimp [c, X] at hmul ⊢; rw [show δ = r ^ 2 from hr_sq.symm] at hmul
        field_simp [hr_ne] at hmul ⊢; linarith
      rw [(hHd_all τ).deriv]; linarith
    have tend_H : ∀ {l : Filter ℝ} {ρ₀ u₀ : ℝ}, 0 < ρ₀ → Tendsto ρ l (𝓝 ρ₀) →
        Tendsto j l (𝓝 (ρ₀ * u₀)) → Tendsto (deriv ρ) l (𝓝 0) →
        Tendsto (deriv (deriv X)) l (𝓝 0) →
        Tendsto H l (𝓝 (-(-s * (ρ₀ * u₀) + ρ₀ * u₀ ^ 2 + p ρ₀ -
          (-s * (ρₗ * uₗ) + ρₗ * uₗ ^ 2 + p ρₗ)))) := fun {l ρ₀ u₀} hρ₀ hρl hjl hdρl hddXl ↦ by
      have hp_l := (hp.continuousOn.continuousAt (isOpen_Ioi.mem_nhds hρ₀)).tendsto.comp hρl
      have h1 : Tendsto (fun z ↦ (1 / 2) * (ρ z * deriv (deriv X) z)) l (𝓝 0) := by
        simpa using (hρl.mul hddXl).const_mul (1 / 2 : ℝ)
      have h3 := ((hjl.const_mul (-s)).add (((hjl.pow 2).div hρl hρ₀.ne').add hp_l)).sub_const
        (-s * (ρₗ * uₗ) + ρₗ * uₗ ^ 2 + p ρₗ)
      rw [show (ρ₀ * u₀) ^ 2 / ρ₀ = ρ₀ * u₀ ^ 2 by field_simp [hρ₀.ne']] at h3
      have h0 := (h1.add (by simpa using hdρl.const_mul c)).sub h3
      rw [show (0 : ℝ) + 0 - (-s * (ρ₀ * u₀) + (ρ₀ * u₀ ^ 2 + p ρ₀) -
        (-s * (ρₗ * uₗ) + ρₗ * uₗ ^ 2 + p ρₗ)) = -(-s * (ρ₀ * u₀) + ρ₀ * u₀ ^ 2 + p ρ₀ -
          (-s * (ρₗ * uₗ) + ρₗ * uₗ ^ 2 + p ρₗ)) by ring] at h0
      exact h0.congr fun z ↦ by dsimp [H, flux]
    have hH_bot : Tendsto H atBot (𝓝 0) := by
      have ht := tend_H hρₗ hρ_bot hj_bot hdρ_bot hddX_bot; rwa [sub_self, neg_zero] at ht
    have hH_zero : ∀ τ, H τ = 0 := fun τ ↦
      tendsto_nhds_unique (tendsto_const_nhds.congr fun z ↦ hH_const τ z) hH_bot
    have hrh2 : -s * (ρᵣ * uᵣ - ρₗ * uₗ) + (ρᵣ * uᵣ ^ 2 + p ρᵣ - (ρₗ * uₗ ^ 2 + p ρₗ)) = 0 := by
      have h0 := tendsto_nhds_unique (tend_H hρᵣ hρ_top hj_top hdρ_top hddX_top)
        ((tendsto_const_nhds (x := (0 : ℝ))).congr fun z ↦ (hH_zero z).symm)
      linarith
    have hdX_eq : ∀ τ, deriv X τ = deriv ρ τ / ρ τ := fun τ ↦
      (((hρ_d τ).log (hpos τ).ne').congr_deriv (by ring)).deriv
    have hode : ODE.IsDampedSecondOrderSolution (qhdLogForce p ρₗ m) (2 * s * ε / r) X := fun τ ↦ by
      refine ⟨(hX_cd.differentiable (by norm_num) τ).hasDerivAt, ?_⟩
      have hHτ := hH_zero τ; dsimp [H, flux, c] at hHτ
      have hj_simp : -s * j τ + ((j τ) ^ 2 / ρ τ + p (ρ τ)) -
          (-s * (ρₗ * uₗ) + ρₗ * uₗ ^ 2 + p ρₗ) = p (ρ τ) - p ρₗ + m ^ 2 * ((ρ τ)⁻¹ - ρₗ⁻¹) := by
        rw [hj_rel τ]; dsimp [m]; rw [eulerMassFlux_apply]; field_simp [(hpos τ).ne', hρₗ.ne']; ring
      rw [hj_simp] at hHτ
      have hdd_val :
          -(2 * s * ε / r) * deriv X τ - qhdLogForce p ρₗ m (X τ) = deriv (deriv X) τ := by
        rw [qhdLogForce_apply, Real.exp_log (hpos τ), hdX_eq τ]
        have hmul : 2 * ((1 / 2) * (ρ τ * deriv (deriv X) τ) + s * ε / r * deriv ρ τ -
            (p (ρ τ) - p ρₗ + m ^ 2 * ((ρ τ)⁻¹ - ρₗ⁻¹))) / ρ τ = 0 := by rw [hHτ]; simp
        field_simp [(hpos τ).ne', hr_ne] at hmul ⊢; linarith
      rw [hdd_val]; exact (hX1_cd.differentiable (by norm_num) τ).hasDerivAt
    exact ⟨⟨hρₗ, hρᵣ, hrh1, hrh2⟩, hpos, hj_rel, hode,
      (Real.continuousAt_log hρₗ.ne').tendsto.comp hρ_bot,
      (Real.continuousAt_log hρᵣ.ne').tendsto.comp hρ_top,
      by rw [funext hdX_eq]; have ht := hdρ_bot.div hρ_bot hρₗ.ne'; rwa [zero_div] at ht,
      by rw [funext hdX_eq]; have ht := hdρ_top.div hρ_top hρᵣ.ne'; rwa [zero_div] at ht⟩
  · obtain ⟨hρₗ, hρᵣ, _, _⟩ := isEulerRankineHugoniot_iff.mp hrh
    have hX_cd2 : ContDiff ℝ 2 X := ODE.contDiff_two_of_isDampedSecondOrderSolution
      (contDiff_qhdLogForce hp ρₗ m).continuous hode
    have hX2_cd1 : ContDiff ℝ 1 (deriv (deriv X)) := by
      rw [show deriv (deriv X) = fun τ ↦ -(2 * s * ε / r) * deriv X τ - qhdLogForce p ρₗ m (X τ)
        from funext hode.deriv_deriv_eq]
      exact (contDiff_const.mul (contDiff_succ_iff_deriv.mp hX_cd2).2.2).sub
        ((contDiff_qhdLogForce hp ρₗ m).comp (hX_cd2.of_le (by norm_num)))
    have hX_cd3 : ContDiff ℝ 3 X := by
      have h2 : ContDiff ℝ 2 (deriv X) := by
        rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
        exact ⟨hode.differentiable_deriv, fun h ↦ absurd h (by simp), hX2_cd1⟩
      rw [show (3 : WithTop ℕ∞) = ((2 : ℕ∞) : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
      exact ⟨hode.differentiable, fun h ↦ absurd h (by simp), h2⟩
    have hρ_exp : ρ = fun τ ↦ Real.exp (X τ) := funext fun τ ↦ (Real.exp_log (hpos τ)).symm
    have hρ_cd3 : ContDiff ℝ 3 ρ := by rw [hρ_exp]; exact Real.contDiff_exp.comp hX_cd3
    have hdρ_has : ∀ τ, HasDerivAt ρ (ρ τ * deriv X τ) τ := fun τ ↦ by
      have h := (hode.hasDerivAt τ).exp; rw [Real.exp_log (hpos τ)] at h
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ (Real.exp_log (hpos z)).symm)
    have hdρ_pt := fun τ ↦ (hdρ_has τ).deriv
    have hdρ_eq : deriv ρ = fun τ ↦ ρ τ * deriv X τ := funext hdρ_pt
    have hdρ_self := fun τ ↦ (hdρ_has τ).congr_deriv (hdρ_pt τ).symm
    have hddρ_has : ∀ τ, HasDerivAt (deriv ρ) (ρ τ * (deriv X τ) ^ 2 + ρ τ * deriv (deriv X) τ) τ :=
      fun τ ↦ by rw [hdρ_eq]; exact ((hdρ_has τ).mul
        ((hode.hasDerivAt_deriv τ).congr_deriv (hode.deriv_deriv_eq τ).symm)).congr_deriv (by ring)
    have hddX_lim : ∀ {l : Filter ℝ} {ρ₀ : ℝ}, qhdLogForce p ρₗ m (Real.log ρ₀) = 0 →
        Tendsto X l (𝓝 (Real.log ρ₀)) → Tendsto (deriv X) l (𝓝 0) →
        Tendsto (deriv (deriv X)) l (𝓝 0) := fun {l ρ₀} hz hXl hdXl ↦ by
      rw [funext hode.deriv_deriv_eq]
      have h1 := ((contDiff_qhdLogForce hp ρₗ m).continuous.tendsto (Real.log ρ₀)).comp hXl
      rw [hz] at h1; simpa [r, m] using (hdXl.const_mul (-(2 * s * ε / r))).sub h1
    have hddX_bot := hddX_lim (by simp [qhdLogForce_apply, Real.exp_log hρₗ]) hx_bot hdx_bot
    have hddX_top := hddX_lim (by
      rw [show qhdLogForce p ρₗ m = qhdLogForce p ρᵣ m from qhdLogForce_eq_of_rh hrh]
      simp [qhdLogForce_apply, Real.exp_log hρᵣ]) hx_top hdx_top
    have hρ_bot : Tendsto ρ atBot (𝓝 ρₗ) := by
      rw [hρ_exp, ← Real.exp_log hρₗ]; exact Real.continuous_exp.tendsto _ |>.comp hx_bot
    have hρ_top : Tendsto ρ atTop (𝓝 ρᵣ) := by
      rw [hρ_exp, ← Real.exp_log hρᵣ]; exact Real.continuous_exp.tendsto _ |>.comp hx_top
    have hj_fun : j = fun τ ↦ s * ρ τ + m := funext hj_eq
    have hdj_self : ∀ τ, HasDerivAt j (deriv j τ) τ := fun τ ↦
      have h := (hdρ_self τ).const_mul s |>.add_const m
      by rw [hj_fun]; exact h.congr_deriv h.deriv.symm
    have hdj_pt : ∀ τ, deriv j τ = s * deriv ρ τ := fun τ ↦ by
      rw [hj_fun]; exact ((hdρ_self τ).const_mul s |>.add_const m).deriv
    have hddj_has : ∀ τ, HasDerivAt (deriv j) (s * deriv (deriv ρ) τ) τ := fun τ ↦ by
      rw [show deriv j = fun z ↦ s * deriv ρ z from funext hdj_pt]
      exact ((hddρ_has τ).const_mul s).congr_deriv (by rw [(hddρ_has τ).deriv])
    have hp_diff : ∀ τ, DifferentiableAt ℝ p (ρ τ) := fun τ ↦
      (hp.differentiableOn one_ne_zero _ (hpos τ)).differentiableAt (isOpen_Ioi.mem_nhds (hpos τ))
    have hbasic : ∀ τ, (1 / 2) * (ρ τ * deriv (deriv X) τ) + c * deriv ρ τ =
        p (ρ τ) - p ρₗ + m ^ 2 * ((ρ τ)⁻¹ - ρₗ⁻¹) := fun τ ↦ by
      have h1 := hode.deriv_deriv_eq τ; rw [qhdLogForce_apply, Real.exp_log (hpos τ)] at h1
      rw [hdρ_pt τ]; dsimp only [c]; field_simp [(hpos τ).ne', hr_ne] at h1 ⊢; linarith
    have hflux_tau : ∀ τ, HasDerivAt (fun z ↦ (j z) ^ 2 / ρ z + p (ρ z))
        ((s ^ 2 - m ^ 2 * (ρ τ)⁻¹ ^ 2 + deriv p (ρ τ)) * deriv ρ τ) τ := fun τ ↦ by
      rw [show (fun z ↦ (j z) ^ 2 / ρ z + p (ρ z)) =
        fun z ↦ s ^ 2 * ρ z + 2 * s * m + m ^ 2 * (ρ z)⁻¹ + p (ρ z) from funext fun z ↦ by
          rw [hj_eq z]; field_simp [(hpos z).ne']; ring]
      have hd1 := ((hdρ_self τ).const_mul (s ^ 2)).add_const (2 * s * m)
      have hd2 : HasDerivAt (fun z ↦ m ^ 2 * (ρ z)⁻¹) (-m ^ 2 * (ρ τ)⁻¹ ^ 2 * deriv ρ τ) τ :=
        (((hdρ_self τ).inv (hpos τ).ne').const_mul (m ^ 2)).congr_deriv
          (by field_simp [(hpos τ).ne'])
      exact ((hd1.add hd2).add ((hp_diff τ).hasDerivAt.comp τ (hdρ_self τ))).congr_deriv (by ring)
    have hbohm_tau : ∀ τ, (1 / 2) * deriv (fun y ↦ ρ y * deriv (deriv X) y) τ =
        (deriv p (ρ τ) - m ^ 2 * (ρ τ)⁻¹ ^ 2) * deriv ρ τ - c * deriv (deriv ρ) τ := fun τ ↦ by
      have hdL : HasDerivAt (fun y ↦ (1 / 2) * (ρ y * deriv (deriv X) y))
          ((1 / 2) * deriv (fun y ↦ ρ y * deriv (deriv X) y) τ) τ :=
        ((hρ_cd3.differentiable (by norm_num) τ).mul
          (hX2_cd1.differentiable one_ne_zero τ)).hasDerivAt.const_mul (1 / 2)
      have hp1 := ((hp_diff τ).hasDerivAt.comp τ (hdρ_self τ)).sub_const (p ρₗ)
      have hm1 : HasDerivAt (fun y ↦ m ^ 2 * ((ρ y)⁻¹ - ρₗ⁻¹))
          (-m ^ 2 * (ρ τ)⁻¹ ^ 2 * deriv ρ τ) τ :=
        ((((hdρ_self τ).inv (hpos τ).ne').sub_const ρₗ⁻¹).const_mul (m ^ 2)).congr_deriv
          (by field_simp [(hpos τ).ne'])
      have hc1 : HasDerivAt (fun y ↦ c * deriv ρ y) (c * deriv (deriv ρ) τ) τ := by
        simpa only [(hddρ_has τ).deriv] using (hddρ_has τ).const_mul c
      have hdL' : HasDerivAt (fun y ↦ p (ρ y) - p ρₗ + m ^ 2 * ((ρ y)⁻¹ - ρₗ⁻¹) - c * deriv ρ y)
          ((1 / 2) * deriv (fun y ↦ ρ y * deriv (deriv X) y) τ) τ :=
        hdL.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
          have hby := hbasic y; dsimp only; linarith)
      exact hdL'.unique (((hp1.add hm1).sub hc1).congr_deriv (by ring))
    have hsol : IsQHDSol p ε δ (fun t x ↦ ρ ((x - s * t) / r)) (fun t x ↦ j ((x - s * t) / r)) :=
      fun t x ↦ by
      let τ : ℝ := (x - s * t) / r
      have hlin_t : HasDerivAt (fun t' ↦ (x - s * t') / r) (-s / r) t :=
        (((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul s)).div_const r).congr_deriv
          (by ring)
      have hRx_all := hasDerivAt_tw_spatial (s := s) (t := t) (r := r) hdρ_self
      have hJx_all := hasDerivAt_tw_spatial (s := s) (t := t) (r := r) hdj_self
      have hJd_eq : deriv (fun z ↦ j ((z - s * t) / r)) = fun y ↦ deriv j ((y - s * t) / r) * r⁻¹ :=
        funext fun y ↦ (hJx_all y).deriv
      have hJxx : HasDerivAt (deriv (fun z ↦ j ((z - s * t) / r)))
          (deriv (deriv j) τ * r⁻¹ * r⁻¹) x := by
        rw [hJd_eq]
        exact (hasDerivAt_tw_spatial (fun z ↦ (hddj_has z).congr_deriv (hddj_has z).deriv.symm)
          x).mul_const r⁻¹
      obtain ⟨hS1, hS2, hS3, hbohm_sc⟩ := bohm_spatial_derivatives hρ_cd3 hpos s t r x
      have hFx := hasDerivAt_tw_spatial (s := s) (t := t) (r := r)
        (fun z ↦ (hflux_tau z).congr_deriv (hflux_tau z).deriv.symm) x
      refine ⟨hpos τ, ((hdρ_self τ).comp t hlin_t).congr_deriv
          (by rw [hJd_eq]; dsimp only [τ]; rw [hdj_pt]; ring),
        (hJx_all x).congr_deriv (hJx_all x).deriv.symm, hJxx.congr_deriv hJxx.deriv.symm,
        (hRx_all x).congr_deriv (hRx_all x).deriv.symm, hS1, hS2, hS3,
        hFx.congr_deriv hFx.deriv.symm, ((hdj_self τ).comp t hlin_t).congr_deriv ?_⟩
      dsimp only at hbohm_sc ⊢
      rw [hFx.deriv, hJxx.deriv, hbohm_sc, (hflux_tau τ).deriv, (hddj_has τ).deriv, hdj_pt]
      have hbt := hbohm_tau τ; dsimp [X, τ, c] at hbt ⊢; rw [hbt]
      field_simp [hr_ne]; rw [show r ^ 3 = r * r ^ 2 by ring, hr_sq]; ring
    refine ⟨hε, hδ, hρₗ, hρᵣ, hρ_cd3, hpos, hsol, hρ_bot, hρ_top, ?_, ?_,
      by rw [hdρ_eq]; simpa using hρ_bot.mul hdx_bot,
      by rw [hdρ_eq]; simpa using hρ_top.mul hdx_top, hddX_bot, hddX_top⟩
    · rw [hj_fun, show ρₗ * uₗ = s * ρₗ + m by dsimp [m]; rw [eulerMassFlux_apply]; ring]
      exact (hρ_bot.const_mul s).add tendsto_const_nhds
    · rw [hj_fun, show ρᵣ * uᵣ = s * ρᵣ + m by
        dsimp [m]; rw [← eulerMassFlux_eq_of_rh hrh, eulerMassFlux_apply]; ring]
      exact (hρ_top.const_mul s).add tendsto_const_nhds

/-- **Galilean invariance of Euler shocks** (Section 4.3, lines 1436–1441). -/
theorem euler_galilean_invariance {p : ℝ → ℝ} (κ : ℝ) {ρₗ uₗ ρᵣ uᵣ s : ℝ} :
    eulerMassFlux ρₗ (uₗ + κ) (s + κ) = eulerMassFlux ρₗ uₗ s ∧
      (IsEulerRankineHugoniot p ρₗ (uₗ + κ) ρᵣ (uᵣ + κ) (s + κ) ↔
        IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s) ∧
      (IsEulerLaxOneShock p ρₗ (uₗ + κ) ρᵣ (uᵣ + κ) (s + κ) ↔
        IsEulerLaxOneShock p ρₗ uₗ ρᵣ uᵣ s) ∧
      (IsEulerLaxTwoShock p ρₗ (uₗ + κ) ρᵣ (uᵣ + κ) (s + κ) ↔
        IsEulerLaxTwoShock p ρₗ uₗ ρᵣ uᵣ s) := by
  have hm : eulerMassFlux ρₗ (uₗ + κ) (s + κ) = eulerMassFlux ρₗ uₗ s := by
    simp only [eulerMassFlux_apply]; ring
  have hrh : IsEulerRankineHugoniot p ρₗ (uₗ + κ) ρᵣ (uᵣ + κ) (s + κ) ↔
      IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s := by
    rw [isEulerRankineHugoniot_iff_lagrangian, isEulerRankineHugoniot_iff_lagrangian, hm]
    simp only [isRankineHugoniot_iff]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, by linarith, by linarith⟩,
      fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, by linarith, by linarith⟩⟩
  refine ⟨hm, hrh, ?_, ?_⟩ <;>
    · simp only [isEulerLaxOneShock_iff, isEulerLaxTwoShock_iff]
      exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, by linarith, by linarith⟩,
        fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, by linarith, by linarith⟩⟩

/-- Galilean boost of QHD traveling-wave solutions `(ρ, j) ↦ (ρ, j + κ ρ)`. -/
theorem isQHDTravelingWave_galilean_iff {p : ℝ → ℝ} (hp : ContDiffOn ℝ 1 p (Set.Ioi 0))
    {ε₁ ε₂ δ s κ ρₗ uₗ ρᵣ uᵣ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hδ : 0 < δ)
    (hdamp : (s + κ) * ε₂ = s * ε₁) {ρ j : ℝ → ℝ} :
    IsQHDTravelingWave p ε₂ δ (s + κ) ρₗ (uₗ + κ) ρᵣ (uᵣ + κ) ρ (fun τ ↦ j τ + κ * ρ τ) ↔
      IsQHDTravelingWave p ε₁ δ s ρₗ uₗ ρᵣ uᵣ ρ j := by
  obtain ⟨hm, hrh_iff, _, _⟩ := euler_galilean_invariance (p := p) κ
    (ρₗ := ρₗ) (uₗ := uₗ) (ρᵣ := ρᵣ) (uᵣ := uᵣ) (s := s)
  rw [isQHDTravelingWave_iff_logODE hp hε₂ hδ, isQHDTravelingWave_iff_logODE hp hε₁ hδ,
    hrh_iff, hm, show 2 * (s + κ) * ε₂ / Real.sqrt δ = 2 * s * ε₁ / Real.sqrt δ by
      rw [mul_assoc 2, mul_assoc 2, hdamp]]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, fun τ ↦ by linarith [h3 τ], h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, fun τ ↦ by linarith [h3 τ], h4⟩⟩

end BohmAndODE

/-! ### 3. Reflected Bistable Verification, Theorem 7 (`TQHD`), and Polytropic Witness -/
section ExistenceAndUniqueness

private lemma qhd_logForce_barrier {p : ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ioi 0)) (hgn : HasEulerGenuineNonlinearity p)
    {ρₐ ρᵦ m : ℝ} (hρₐ : 0 < ρₐ) (hρ_lt : ρₐ < ρᵦ)
    (hsec : lagrangianStressOfPressure p ρᵦ⁻¹ - lagrangianStressOfPressure p ρₐ⁻¹ -
      m ^ 2 * (ρᵦ⁻¹ - ρₐ⁻¹) = 0) :
    ∃! x_s, x_s < Real.log ρₐ ∧
      HasReflectedBistableForceHyp (qhdLogForce p ρₐ m) x_s (Real.log ρₐ) (Real.log ρᵦ) := by
  have hρᵦ : 0 < ρᵦ := hρₐ.trans hρ_lt
  let ψ := qhdLogForce p ρₐ m; let σ := lagrangianStressOfPressure p
  let wᵦ : ℝ := ρᵦ⁻¹; let wₐ : ℝ := ρₐ⁻¹
  have hwᵦ : 0 < wᵦ := inv_pos.mpr hρᵦ; have hwₐ : 0 < wₐ := inv_pos.mpr hρₐ
  have hw_lt : wᵦ < wₐ := (inv_lt_inv₀ hρᵦ hρₐ).mpr hρ_lt
  have hlag := (hasEulerGenuineNonlinearity_iff_lagrangian hp).mp hgn
  have hanti := strictAntiOn_deriv_lagStress hp hgn
  have hσ_cd := contDiffOn_lagStress hp
  have hσ_d : ∀ w > 0, DifferentiableAt ℝ σ w := fun w hw ↦
    differentiableAt_of_deriv_ne_zero (hlag w hw).1.ne'
  obtain ⟨ξ₀, hξ₀, hsl₀⟩ := exists_deriv_eq_slope σ hw_lt
    (hσ_cd.continuousOn.mono fun w hw ↦ hwᵦ.trans_le hw.1)
    fun w hw ↦ (hσ_d w (hwᵦ.trans hw.1)).differentiableWithinAt
  have hm_sq : m ^ 2 = deriv σ ξ₀ := by
    rw [hsl₀, eq_div_iff (sub_ne_zero.mpr hw_lt.ne')]; linarith [hsec]
  have hm_ne : m ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hm_sq; linarith [(hlag ξ₀ (hwᵦ.trans hξ₀.1)).1]
  have hrhL : IsRankineHugoniot σ wᵦ 0 wₐ (-|m| * (wₐ - wᵦ)) |m| := by
    rw [isRankineHugoniot_iff]; refine ⟨by ring, ?_⟩
    rw [show -|m| * (-|m| * (wₐ - wᵦ) - 0) = |m| ^ 2 * (wₐ - wᵦ) by ring, sq_abs]; linarith [hsec]
  obtain ⟨hLax, hsE, _, w_s, hoB, _⟩ := shock_hypotheses_of_gn
    (hσ_cd.mono fun _ hw ↦ hwᵦ.trans_le hw)
    (fun w hw ↦ (hlag w (hwᵦ.trans_le hw)).2)
    (fun w hw ↦ (hlag w (hwᵦ.trans_le hw)).1) hw_lt hrhL (abs_pos.mpr hm_ne)
  have hsec_eq : ∀ z, σ z - σ wᵦ - |m| ^ 2 * (z - wᵦ) = σ z - σ wₐ - m ^ 2 * (z - wₐ) :=
    fun z ↦ by rw [sq_abs]; linarith [hsec]
  have hd_a : deriv σ wₐ < m ^ 2 := by simpa [sq_abs] using hLax.deriv_right_lt_sq
  have hd_b : m ^ 2 < deriv σ wᵦ := by simpa [sq_abs] using hLax.sq_lt_deriv_left
  have hψ_eq : ∀ x, ψ x =
      2 * Real.exp (-x) * (σ (Real.exp (-x)) - σ wₐ - m ^ 2 * (Real.exp (-x) - wₐ)) :=
    fun x ↦ by dsimp [ψ, σ, wₐ]; rw [qhdLogForce_eq_specVolForce, qhdSpecVolForce_apply]
  have hwa_e : wₐ = Real.exp (-Real.log ρₐ) := by rw [Real.exp_neg, Real.exp_log hρₐ]
  have hwb_e : wᵦ = Real.exp (-Real.log ρᵦ) := by rw [Real.exp_neg, Real.exp_log hρᵦ]
  have hψ_pos : ∀ x ∈ Set.Ioo (Real.log ρₐ) (Real.log ρᵦ), 0 < ψ x := fun x hx ↦ by
    rw [hψ_eq, ← hsec_eq]; exact mul_pos (by positivity) (hsE _
      ⟨hwb_e ▸ Real.exp_lt_exp.mpr (neg_lt_neg hx.2),
       hwa_e ▸ Real.exp_lt_exp.mpr (neg_lt_neg hx.1)⟩)
  have hψ_neg : ∀ x < Real.log ρₐ, ψ x < 0 := fun x hx ↦ by
    have hw_gt : wₐ < Real.exp (-x) := hwa_e ▸ Real.exp_lt_exp.mpr (neg_lt_neg hx)
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope σ hw_gt
      (hσ_cd.continuousOn.mono fun w hw ↦ hwₐ.trans_le hw.1)
      fun w hw ↦ (hσ_d w (hwₐ.trans hw.1)).differentiableWithinAt
    have hlt := hanti hwₐ (hwₐ.trans hξ.1) hξ.1
    have hnum : σ (Real.exp (-x)) - σ wₐ < m ^ 2 * (Real.exp (-x) - wₐ) :=
      (div_lt_iff₀ (sub_pos.mpr hw_gt)).mp (by rw [← hslope]; linarith)
    rw [hψ_eq]; exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
  have hdψ_root : ∀ {ρ₀ : ℝ}, 0 < ρ₀ → σ ρ₀⁻¹ - σ wₐ - m ^ 2 * (ρ₀⁻¹ - wₐ) = 0 →
      deriv ψ (Real.log ρ₀) = -2 * (ρ₀⁻¹) ^ 2 * (deriv σ ρ₀⁻¹ - m ^ 2) := fun {ρ₀} hρ₀ hg0 ↦ by
    have hdiff_f : DifferentiableAt ℝ (qhdSpecVolForce σ wₐ m) ρ₀⁻¹ := by
      rw [qhdSpecVolForce_def]; exact (differentiableAt_id.const_mul 2).mul
        (((hσ_d ρ₀⁻¹ (inv_pos.mpr hρ₀)).sub_const _).sub
          ((differentiableAt_id.sub_const _).const_mul _))
    have hf_d : HasDerivAt (qhdSpecVolForce σ wₐ m) (2 * ρ₀⁻¹ * (deriv σ ρ₀⁻¹ - m ^ 2))
        (Real.exp (-Real.log ρ₀)) := by
      rw [Real.exp_neg, Real.exp_log hρ₀]
      exact hdiff_f.hasDerivAt.congr_deriv
        (deriv_qhdSpecVolForce_at_root (hσ_d ρ₀⁻¹ (inv_pos.mpr hρ₀)) hg0)
    have hexp_d : HasDerivAt (fun x ↦ Real.exp (-x)) (-ρ₀⁻¹) (Real.log ρ₀) := by
      have h1 := ((hasDerivAt_id (Real.log ρ₀)).neg).exp
      change HasDerivAt (fun x ↦ Real.exp (-x)) (Real.exp (-Real.log ρ₀) * -1) (Real.log ρ₀) at h1
      rw [Real.exp_neg, Real.exp_log hρ₀] at h1; exact h1.congr_deriv (by ring)
    have hcomp : HasDerivAt (fun z ↦ qhdSpecVolForce σ wₐ m (Real.exp (-z)))
        ((2 * ρ₀⁻¹ * (deriv σ ρ₀⁻¹ - m ^ 2)) * (-ρ₀⁻¹)) (Real.log ρ₀) := by
      simpa [Function.comp_def] using hf_d.comp (Real.log ρ₀) hexp_d
    rw [(hcomp.congr_of_eventuallyEq (Eventually.of_forall fun z ↦
      qhdLogForce_eq_specVolForce p ρₐ m z)).deriv]; ring
  have hdψ_a : 0 < deriv ψ (Real.log ρₐ) := by
    rw [hdψ_root hρₐ (by simp [wₐ])]
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hwₐ))
      (by linarith)
  have hdψ_b : deriv ψ (Real.log ρᵦ) < 0 := by
    rw [hdψ_root hρᵦ hsec]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hwᵦ))
      (by linarith)
  have hw_s_pos : 0 < w_s := hwₐ.trans hoB.1; let x_s : ℝ := -Real.log w_s
  have hx_s_lt : x_s < Real.log ρₐ := by
    dsimp [x_s]; rw [← neg_neg (Real.log ρₐ), neg_lt_neg_iff, ← Real.log_inv]
    exact Real.log_lt_log hwₐ hoB.1
  have hpot_eq : ∀ x, qhdLogPotential p ρₐ ρₐ m x = 2 * twPotential σ wᵦ wₐ |m| (Real.exp (-x)) :=
    fun x ↦ by
      rw [(qhdLogPotential_eq_specVol_integral hp.continuousOn hρₐ ρₐ m x).2,
        twPotential_eq_neg_integral, show (fun z ↦ σ z - σ wᵦ - |m| ^ 2 * (z - wᵦ)) =
          fun z ↦ σ z - σ wₐ - m ^ 2 * (z - wₐ) from funext hsec_eq]
      dsimp [σ, wₐ]; ring
  have hx_s_pot : ∫ z in Real.log ρₐ..x_s, ψ z = ∫ z in Real.log ρₐ..Real.log ρᵦ, ψ z := by
    change qhdLogPotential p ρₐ ρₐ m x_s = qhdLogPotential p ρₐ ρₐ m (Real.log ρᵦ)
    rw [hpot_eq, hpot_eq, show Real.exp (-x_s) = w_s by
      dsimp [x_s]; rw [neg_neg, Real.exp_log hw_s_pos], ← hwb_e, hoB.2.1]
  have hΦ_anti : StrictAntiOn (qhdLogPotential p ρₐ ρₐ m) (Set.Iic (Real.log ρₐ)) :=
    strictAntiOn_of_deriv_neg (convex_Iic _)
      (fun x _ ↦ ((qhdLogPotential_eq_specVol_integral hp.continuousOn
        hρₐ ρₐ m x).1).continuousAt.continuousWithinAt)
      fun x hx ↦ by
        rw [interior_Iic] at hx
        rw [((qhdLogPotential_eq_specVol_integral hp.continuousOn hρₐ ρₐ m x).1).deriv]
        exact hψ_neg x hx
  refine ⟨x_s, ⟨hx_s_lt, hasReflectedBistableForceHyp_iff.mpr ⟨hx_s_lt, Real.log_lt_log hρₐ hρ_lt,
    by dsimp [ψ] at hψ_eq; rw [hψ_eq, ← hwb_e, hsec, mul_zero],
    by simp [qhdLogForce_apply, Real.exp_log hρₐ],
    hψ_pos, fun u hu ↦ hψ_neg u hu.2, hdψ_b, hdψ_a, hx_s_pot⟩⟩, fun y ⟨hy_lt, hy_h⟩ ↦ ?_⟩
  have hΦy : qhdLogPotential p ρₐ ρₐ m y = qhdLogPotential p ρₐ ρₐ m x_s :=
    (hasReflectedBistableForceHyp_iff.mp hy_h).2.2.2.2.2.2.2.2.trans hx_s_pot.symm
  rcases lt_trichotomy y x_s with hlt | rfl | hgt
  · exact absurd hΦy (hΦ_anti hy_lt.le hx_s_lt.le hlt).ne'
  · rfl
  · exact absurd hΦy (hΦ_anti hx_s_lt.le hy_lt.le hgt).ne

private lemma qhd_ode_trajectory_in_Ioo {ψ : ℝ → ℝ} {x_s xₐ xᵦ c : ℝ} {X : ℝ → ℝ}
    (hψ_cd : ContDiff ℝ 1 ψ) (hB : HasReflectedBistableForceHyp ψ x_s xₐ xᵦ) (hc : 0 < c)
    (hode : ODE.IsDampedSecondOrderSolution ψ c X)
    (hbot : Tendsto X atBot (𝓝 xᵦ)) (htop : Tendsto X atTop (𝓝 xₐ)) :
    ∀ τ, X τ ∈ Set.Ioo x_s xᵦ := by
  let φ : ℝ → ℝ := fun z ↦ -ψ (-z); have hBf := hasReflectedBistableForceHyp_iff_neg.mp hB
  obtain ⟨hrh, _, _, hoE, _⟩ := hBf.elasticity_embedding
  have hY_ode : ODE.IsDampedSecondOrderSolution
      (twForce (phiStress φ (-xᵦ) (-xₐ)) (-xᵦ) (phiSpeed φ (-xₐ))) c (fun τ ↦ -X τ) := by
    rw [twForce_phiStress (φ := φ) hBf.left_zero (-xₐ)]
    exact isDampedSecondOrderSolution_neg_state_iff.mpr hode
  have hY_Ioo := (range_mem_Ioo_of_isDampedSecondOrderSolution isOpen_univ convex_univ
    (subset_univ _) (contDiffOn_phiStress (-xᵦ) (-xₐ) ((hψ_cd.comp contDiff_neg).neg).contDiffOn)
    hBf.lt_mid hrh hoE hc hY_ode (fun _ ↦ trivial) hbot.neg htop.neg).1
  exact fun τ ↦ ⟨neg_lt_neg_iff.mp (hY_Ioo τ).2, neg_lt_neg_iff.mp (hY_Ioo τ).1⟩

private lemma isDampedSecondOrderSolution_rev {φ : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ} :
    ODE.IsDampedSecondOrderSolution φ (-c) (fun τ ↦ u (-τ)) ↔
      ODE.IsDampedSecondOrderSolution φ c u := by
  have fwd : ∀ (d : ℝ) (v : ℝ → ℝ), ODE.IsDampedSecondOrderSolution φ d v →
      ODE.IsDampedSecondOrderSolution φ (-d) (fun τ ↦ v (-τ)) := fun d v hv ↦ by
    have hd1 : ∀ τ, HasDerivAt (fun z ↦ v (-z)) (-deriv v (-τ)) τ := fun τ ↦
      ((hv.hasDerivAt (-τ)).comp τ (hasDerivAt_id τ).neg).congr_deriv (by ring)
    have hd_eq : deriv (fun z ↦ v (-z)) = fun z ↦ -deriv v (-z) := funext fun z ↦ (hd1 z).deriv
    intro τ; refine ⟨(hd1 τ).congr_deriv (hd1 τ).deriv.symm, ?_⟩
    rw [hd_eq]; exact (((hv.hasDerivAt_deriv (-τ)).comp τ (hasDerivAt_id τ).neg).neg).congr_deriv
      (by ring)
  exact ⟨fun h ↦ by simpa only [neg_neg] using fwd (-c) (fun τ ↦ u (-τ)) h, fwd c u⟩

/-- **Theorem 7 (`TQHD`) for Lax 2-shocks** (`s > 0`; see `ErrataQHD.lean` for `s ≤ 0`). -/
theorem exists_qhd_twoShock_reflectedBistable {p : ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ioi 0)) (hgn : HasEulerGenuineNonlinearity p)
    {ρₗ uₗ ρᵣ uᵣ s : ℝ} (hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s)
    (hL : IsEulerLaxTwoShock p ρₗ uₗ ρᵣ uᵣ s) :
    (∃! x_s, x_s < Real.log ρᵣ ∧
        HasReflectedBistableForceHyp (qhdLogForce p ρₗ (eulerMassFlux ρₗ uₗ s))
          x_s (Real.log ρᵣ) (Real.log ρₗ)) ∧
      ∀ {ε δ : ℝ}, 0 < s → 0 < ε → 0 < δ →
        ∃ ρ j : ℝ → ℝ, IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ j ∧
          (∀ ρ' j' : ℝ → ℝ, IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ' j' →
            ∃! τ₀ : ℝ, ∀ τ, ρ' τ = ρ (τ + τ₀) ∧ j' τ = j (τ + τ₀)) := by
  obtain ⟨_, hρᵣ, hrhL⟩ := isEulerRankineHugoniot_iff_lagrangian.mp hrh
  have hρ_lt : ρᵣ < ρₗ := ((euler_lax_twoShock_consequences hp hgn hrh).2 hL).2.2.2.1
  let m : ℝ := eulerMassFlux ρₗ uₗ s
  have hsec : lagrangianStressOfPressure p ρₗ⁻¹ - lagrangianStressOfPressure p ρᵣ⁻¹ -
      m ^ 2 * (ρₗ⁻¹ - ρᵣ⁻¹) = 0 := by
    have hsq := rh_sq_mul_sub hrhL; simp only [neg_sq] at hsq; linarith
  have hex_xs := qhd_logForce_barrier hp hgn hρᵣ hρ_lt hsec
  rw [← qhdLogForce_eq_of_rh hrh] at hex_xs
  refine ⟨hex_xs, fun {ε δ} hs hε hδ ↦ ?_⟩
  obtain ⟨x_s, ⟨_, hB⟩, _⟩ := hex_xs; have hc : 0 < 2 * s * ε / Real.sqrt δ := by positivity
  have hψ_cd1 : ContDiff ℝ 1 (qhdLogForce p ρₗ m) :=
    (contDiff_qhdLogForce hp ρₗ m).of_le (by norm_num)
  obtain ⟨X, hX_ode, _, hX_bot, hX_top, hdX_bot, hdX_top, _, _, huniq_X⟩ :=
    exists_unique_reflected_bistable_heteroclinic
      isOpen_univ (subset_univ _) hψ_cd1.contDiffOn hB hc
  let ρ : ℝ → ℝ := fun τ ↦ Real.exp (X τ); let j : ℝ → ℝ := fun τ ↦ s * ρ τ + m
  have hlog_ρ : (fun τ ↦ Real.log (ρ τ)) = X := funext fun τ ↦ Real.log_exp (X τ)
  refine ⟨ρ, j, (isQHDTravelingWave_iff_logODE (hp.of_le (by norm_num)) hε hδ).mpr
      ⟨hrh, fun τ ↦ Real.exp_pos (X τ), fun _ ↦ rfl, by rwa [hlog_ρ],
        by rwa [hlog_ρ], by rwa [hlog_ρ], by rwa [hlog_ρ], by rwa [hlog_ρ]⟩,
    fun ρ' j' htw' ↦ ?_⟩
  obtain ⟨_, hpos', hj'_eq, hX'_ode, hX'_bot, hX'_top, _, _⟩ :=
    (isQHDTravelingWave_iff_logODE (hp.of_le (by norm_num)) hε hδ).mp htw'
  obtain ⟨τ₀, hτ₀, huniq₀⟩ := huniq_X (fun τ ↦ Real.log (ρ' τ)) hX'_ode
    (fun τ ↦ Ioo_subset_Icc_self
      (qhd_ode_trajectory_in_Ioo hψ_cd1 hB hc hX'_ode hX'_bot hX'_top τ))
    hX'_bot hX'_top
  refine ⟨τ₀, fun τ ↦ ?_, fun τ₀' hτ₀' ↦ huniq₀ τ₀' fun τ ↦ by rw [(hτ₀' τ).1, Real.log_exp]⟩
  have hρ_shift : ρ' τ = ρ (τ + τ₀) := by rw [← Real.exp_log (hpos' τ), hτ₀ τ]
  exact ⟨hρ_shift, by rw [hj'_eq τ, hρ_shift]⟩

private lemma qhdLogForce_reflect_eq {p : ℝ → ℝ} {ρₗ uₗ ρᵣ uᵣ s : ℝ}
    (hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s) :
    qhdLogForce p ρᵣ (eulerMassFlux ρᵣ (-uᵣ) (-s)) = qhdLogForce p ρₗ (eulerMassFlux ρₗ uₗ s) := by
  rw [show eulerMassFlux ρᵣ (-uᵣ) (-s) = -eulerMassFlux ρᵣ uᵣ s by
    simp only [eulerMassFlux_apply]; ring, eulerMassFlux_eq_of_rh hrh]
  ext x; simp only [qhdLogForce_apply, neg_sq]
  simpa only [qhdLogForce_apply] using congrFun (qhdLogForce_eq_of_rh hrh).symm x

/-- Spatial-time reflection `(τ ↦ -τ, s ↦ -s, u ↦ -u)` preserves QHD traveling-wave solutions
under `ContDiffOn ℝ 1 p (Set.Ioi 0)` and `ε, δ > 0`. -/
theorem isQHDTravelingWave_reflect_iff {p : ℝ → ℝ} (hp : ContDiffOn ℝ 1 p (Set.Ioi 0))
    {ε δ s ρₗ uₗ ρᵣ uᵣ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s) {ρ j : ℝ → ℝ} :
    IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ j ↔
      IsQHDTravelingWave p ε δ (-s) ρᵣ (-uᵣ) ρₗ (-uₗ) (fun τ ↦ ρ (-τ)) (fun τ ↦ -j (-τ)) := by
  have hm' : eulerMassFlux ρᵣ (-uᵣ) (-s) = -eulerMassFlux ρₗ uₗ s := by
    rw [← eulerMassFlux_eq_of_rh hrh]; simp only [eulerMassFlux_apply]; ring
  have hc' : 2 * (-s) * ε / Real.sqrt δ = -(2 * s * ε / Real.sqrt δ) := by ring
  have deriv_neg_of_diff : ∀ {f : ℝ → ℝ}, Differentiable ℝ f →
      deriv (fun τ ↦ f (-τ)) = fun τ ↦ -deriv f (-τ) := fun hdf ↦ funext fun τ ↦
    (((hdf (-τ)).hasDerivAt.comp τ (hasDerivAt_id τ).neg).congr_deriv (by ring)).deriv
  rw [isQHDTravelingWave_iff_logODE hp hε hδ, isQHDTravelingWave_iff_logODE hp hε hδ,
    qhdLogForce_reflect_eq hrh, hc']
  refine ⟨fun ⟨_, hpos, hj, hode, hbot, htop, hdbot, hdtop⟩ ↦ ?_,
    fun ⟨_, hpos, hj, hode, hbot, htop, hdbot, hdtop⟩ ↦ ?_⟩
  · have hd_eq := deriv_neg_of_diff hode.differentiable
    refine ⟨euler_rh_reflect hrh, fun τ ↦ hpos (-τ), fun τ ↦ by rw [hj (-τ), hm']; ring,
      isDampedSecondOrderSolution_rev.mpr hode,
      htop.comp tendsto_neg_atBot_atTop, hbot.comp tendsto_neg_atTop_atBot,
      by rw [hd_eq]; simpa using (hdtop.comp tendsto_neg_atBot_atTop).neg,
      by rw [hd_eq]; simpa using (hdbot.comp tendsto_neg_atTop_atBot).neg⟩
  · have hd_eq := deriv_neg_of_diff (f := fun τ ↦ Real.log (ρ (-τ))) hode.differentiable
    have hd_orig : deriv (fun z ↦ Real.log (ρ z)) =
        fun z ↦ -deriv (fun τ ↦ Real.log (ρ (-τ))) (-z) := funext fun z ↦ by
      simpa only [neg_neg] using congrFun hd_eq z
    refine ⟨hrh, fun τ ↦ by simpa using hpos (-τ), fun τ ↦ by
        have h1 := hj (-τ); rw [neg_neg, hm'] at h1; linarith,
      isDampedSecondOrderSolution_rev.mp hode,
      by simpa [Function.comp_def] using htop.comp tendsto_neg_atBot_atTop,
      by simpa [Function.comp_def] using hbot.comp tendsto_neg_atTop_atBot,
      by rw [hd_orig]; simpa using (hdtop.comp tendsto_neg_atBot_atTop).neg,
      by rw [hd_orig]; simpa using (hdbot.comp tendsto_neg_atTop_atBot).neg⟩

/-- **Theorem 7 (`TQHD`) for Lax 1-shocks** (`s < 0`; see `ErrataQHD.lean` for `s ≥ 0`). -/
theorem exists_qhd_oneShock_reflectedBistable {p : ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ioi 0)) (hgn : HasEulerGenuineNonlinearity p)
    {ρₗ uₗ ρᵣ uᵣ s : ℝ} (hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s)
    (hL : IsEulerLaxOneShock p ρₗ uₗ ρᵣ uᵣ s) :
    (∃! x_s, x_s < Real.log ρₗ ∧
        HasReflectedBistableForceHyp (qhdLogForce p ρₗ (eulerMassFlux ρₗ uₗ s))
          x_s (Real.log ρₗ) (Real.log ρᵣ)) ∧
      ∀ {ε δ : ℝ}, s < 0 → 0 < ε → 0 < δ →
        ∃ ρ j : ℝ → ℝ, IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ j ∧
          (∀ ρ' j' : ℝ → ℝ, IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ' j' →
            ∃! τ₀ : ℝ, ∀ τ, ρ' τ = ρ (τ + τ₀) ∧ j' τ = j (τ + τ₀)) := by
  obtain ⟨hex_xs, hex_tw⟩ := exists_qhd_twoShock_reflectedBistable hp hgn (euler_rh_reflect hrh)
    (euler_laxOneShock_iff_reflect.mp hL)
  rw [qhdLogForce_reflect_eq hrh] at hex_xs
  refine ⟨hex_xs, fun {ε δ} hs hε hδ ↦ ?_⟩
  obtain ⟨ρ₂, j₂, htw₂, huniq₂⟩ := hex_tw (neg_pos.mpr hs) hε hδ
  have hp1 : ContDiffOn ℝ 1 p (Set.Ioi 0) := hp.of_le (by norm_num)
  let ρ : ℝ → ℝ := fun τ ↦ ρ₂ (-τ); let j : ℝ → ℝ := fun τ ↦ -j₂ (-τ)
  refine ⟨ρ, j, (isQHDTravelingWave_reflect_iff hp1 hε hδ hrh).mpr (by simpa [ρ, j] using htw₂),
    fun ρ' j' htw' ↦ ?_⟩
  obtain ⟨σ₀, hσ₀, huniq₀⟩ := huniq₂ _ _ ((isQHDTravelingWave_reflect_iff hp1 hε hδ hrh).mp htw')
  refine ⟨-σ₀, fun τ ↦ ?_, fun τ₀' hτ₀' ↦ ?_⟩
  · have h1 := hσ₀ (-τ); have hidx : -(τ + -σ₀) = -τ + σ₀ := by ring
    exact ⟨by dsimp [ρ]; rw [hidx, ← h1.1, neg_neg],
      by dsimp [j]; rw [hidx, ← h1.2, neg_neg, neg_neg]⟩
  · have h1 : -τ₀' = σ₀ := huniq₀ (-τ₀') fun τ ↦ by
      have h := hτ₀' (-τ); dsimp [ρ, j] at h
      rw [show -(-τ + τ₀') = τ + -τ₀' by ring] at h; exact ⟨h.1, by linarith [h.2]⟩
    linarith

/-- Polytropic γ-law pressure `p(ρ) = ρ^γ` (`γ > 0`) is `C²` on `(0, ∞)` and genuinely nonlinear. -/
theorem hasEulerGenuineNonlinearity_rpow {γ : ℝ} (hγ : 0 < γ) :
    ContDiffOn ℝ 2 (fun ρ : ℝ ↦ ρ ^ γ) (Set.Ioi 0) ∧
      HasEulerGenuineNonlinearity (fun ρ : ℝ ↦ ρ ^ γ) := by
  refine ⟨contDiffOn_id.rpow_const_of_ne fun ρ hρ ↦ ne_of_gt hρ, ?_⟩
  rw [hasEulerGenuineNonlinearity_iff]; intro ρ hρ
  have h1 : 0 < deriv (fun r : ℝ ↦ r ^ γ) ρ := by
    rw [Real.deriv_rpow_const]; exact mul_pos hγ (Real.rpow_pos_of_pos hρ _)
  have heq : (fun r : ℝ ↦ r ^ 2 * deriv (fun z : ℝ ↦ z ^ γ) r) =ᶠ[𝓝 ρ]
      fun r : ℝ ↦ γ * r ^ (γ + 1) := eventually_of_mem (Ioi_mem_nhds hρ) fun r hr ↦ by
    dsimp only; rw [Real.deriv_rpow_const]
    have hpow : r ^ (2 : ℕ) * r ^ (γ - 1) = r ^ (γ + 1) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr]; push_cast; ring_nf
    calc r ^ 2 * (γ * r ^ (γ - 1)) = γ * (r ^ 2 * r ^ (γ - 1)) := by ring
      _ = γ * r ^ (γ + 1) := by rw [hpow]
  have hd2 : HasDerivAt (fun r : ℝ ↦ γ * r ^ (γ + 1)) (γ * ((γ + 1) * ρ ^ γ)) ρ := by
    simpa [add_sub_cancel_right] using
      (Real.hasDerivAt_rpow_const (p := γ + 1) (Or.inl hρ.ne')).const_mul γ
  refine ⟨h1, ?_⟩; rw [(hd2.congr_of_eventuallyEq heq).deriv]
  exact mul_pos hγ (mul_pos (by linarith) (Real.rpow_pos_of_pos hρ γ))

/-- Non-vacuity witness matching Figure 4: `p(ρ) = ρ^{7/5}`, `ρₗ = 3/2`, `ρᵣ = 1`, `uᵣ = 0`. -/
theorem qhd_polytropic_twoShock_witness :
    let p : ℝ → ℝ := fun ρ ↦ ρ ^ (7 / 5 : ℝ)
    let ρₗ : ℝ := 3 / 2; let ρᵣ : ℝ := 1; let uᵣ : ℝ := 0
    ∃ uₗ s : ℝ, 0 < uₗ ∧ uₗ < s ∧
      IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s ∧
      IsEulerLaxTwoShock p ρₗ uₗ ρᵣ uᵣ s ∧
      (∃! x_s, x_s < Real.log ρᵣ ∧
        HasReflectedBistableForceHyp (qhdLogForce p ρₗ (eulerMassFlux ρₗ uₗ s))
          x_s (Real.log ρᵣ) (Real.log ρₗ)) ∧
      ∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
        ∃ ρ j : ℝ → ℝ, IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ j ∧
          (∀ ρ' j' : ℝ → ℝ, IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ' j' →
            ∃! τ₀ : ℝ, ∀ τ, ρ' τ = ρ (τ + τ₀) ∧ j' τ = j (τ + τ₀)) := by
  intro p ρₗ ρᵣ uᵣ
  obtain ⟨hp_cd, hgn⟩ := hasEulerGenuineNonlinearity_rpow (by norm_num : (0 : ℝ) < 7 / 5)
  have hp_pos : p ρᵣ < p ρₗ := by
    dsimp [p, ρₗ, ρᵣ]; exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  let M : ℝ := Real.sqrt ((p ρₗ - p ρᵣ) / (ρᵣ⁻¹ - ρₗ⁻¹))
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hp_pos) (by norm_num [ρₗ, ρᵣ]))
  have hM_sq : M ^ 2 = (p ρₗ - p ρᵣ) / (ρᵣ⁻¹ - ρₗ⁻¹) :=
    Real.sq_sqrt (div_pos (sub_pos.mpr hp_pos) (by norm_num [ρₗ, ρᵣ])).le
  let s : ℝ := M / ρᵣ; let uₗ : ℝ := s - M / ρₗ
  have hs_eq : s = M := by dsimp [s, ρᵣ]; ring
  have hm_eq : eulerMassFlux ρₗ uₗ s = -M := by rw [eulerMassFlux_apply]; dsimp [uₗ, ρₗ]; ring
  have hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s := by
    rw [isEulerRankineHugoniot_iff_lagrangian]; refine ⟨by norm_num [ρₗ], by norm_num [ρᵣ], ?_⟩
    rw [isRankineHugoniot_iff, hm_eq, neg_neg, lagrangianStressOfPressure_apply,
      lagrangianStressOfPressure_apply, inv_inv, inv_inv]
    refine ⟨by dsimp [uₗ, uᵣ, s, ρₗ, ρᵣ]; ring, ?_⟩
    have hmul : M ^ 2 * (ρᵣ⁻¹ - ρₗ⁻¹) = p ρₗ - p ρᵣ := by
      rw [hM_sq, div_mul_cancel₀ _ (by norm_num [ρₗ, ρᵣ])]
    calc -M * (uᵣ - uₗ) = M ^ 2 * (ρᵣ⁻¹ - ρₗ⁻¹) := by dsimp [uₗ, uᵣ, s, ρₗ, ρᵣ]; ring
      _ = -p ρᵣ - -p ρₗ := by linarith
  have hL : IsEulerLaxTwoShock p ρₗ uₗ ρᵣ uᵣ s :=
    (euler_lax_twoShock_consequences hp_cd hgn hrh).1.mpr
      ⟨by norm_num [ρₗ, ρᵣ], by rw [hm_eq]; linarith⟩
  have hcons := (euler_lax_twoShock_consequences hp_cd hgn hrh).2 hL
  obtain ⟨hxs, hex_tw⟩ := exists_qhd_twoShock_reflectedBistable hp_cd hgn hrh hL
  exact ⟨uₗ, s, by dsimp [uᵣ] at hcons; exact hcons.2.2.2.2.2.1, hcons.2.2.2.2.2.2,
    hrh, hL, hxs, fun hε hδ ↦ hex_tw (hs_eq ▸ hM_pos) hε hδ⟩

/-- **Nonexistence of fixed-frame QHD traveling waves for Lax 2-shocks with `s ≤ 0`**
(`mod-disp.tex` Theorem 7 `\label{TQHD}`, lines 1457–1463): the traveling-wave logarithmic ODE
has damping `2 s ε / √δ ≤ 0`, so mechanical energy `E(τ) = (X')²/2 + Ψ(X)` satisfies `E'(τ) ≥ 0`
and is monotone, contradicting `E(-∞) = Ψ(log ρₗ) > 0 = E(+∞)`. -/
theorem qhd_twoShock_nonexistence_of_nonpos_speed {p : ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ioi 0)) (hgn : HasEulerGenuineNonlinearity p)
    {ρₗ uₗ ρᵣ uᵣ s : ℝ} (hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s)
    (hL : IsEulerLaxTwoShock p ρₗ uₗ ρᵣ uᵣ s) (hs : s ≤ 0)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ¬ ∃ ρ j : ℝ → ℝ, IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ j := by
  rintro ⟨ρ, j, htw⟩
  have hcons := (euler_lax_twoShock_consequences hp hgn hrh).2 hL
  have hρᵣ : 0 < ρᵣ := (isEulerRankineHugoniot_iff.mp hrh).2.1
  have hρ_lt : ρᵣ < ρₗ := hcons.2.2.2.1
  have hlog_lt : Real.log ρᵣ < Real.log ρₗ := Real.log_lt_log hρᵣ hρ_lt
  let m : ℝ := eulerMassFlux ρₗ uₗ s
  obtain ⟨_, ⟨_, hB⟩, _⟩ := (exists_qhd_twoShock_reflectedBistable hp hgn hrh hL).1
  have hΦ_d : ∀ x : ℝ, HasDerivAt (qhdLogPotential p ρₗ ρᵣ m) (qhdLogForce p ρₗ m x) x :=
    fun x ↦ (qhdLogPotential_eq_specVol_integral hp.continuousOn hρᵣ ρₗ m x).1
  have hΦ_mono : StrictMonoOn (qhdLogPotential p ρₗ ρᵣ m) (Set.Icc (Real.log ρᵣ) (Real.log ρₗ)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x _ ↦ (hΦ_d x).continuousAt.continuousWithinAt) fun x hx ↦ by
        rw [interior_Icc] at hx
        rw [(hΦ_d x).deriv]
        exact (hasReflectedBistableForceHyp_iff.mp hB).2.2.2.2.1 x hx
  have hΦl_pos : 0 < qhdLogPotential p ρₗ ρᵣ m (Real.log ρₗ) := by
    have hΦr : qhdLogPotential p ρₗ ρᵣ m (Real.log ρᵣ) = 0 := by simp [qhdLogPotential_apply]
    rw [← hΦr]
    exact hΦ_mono (left_mem_Icc.mpr hlog_lt.le) (right_mem_Icc.mpr hlog_lt.le) hlog_lt
  obtain ⟨_, _, _, hode, hx_bot, hx_top, hdx_bot, hdx_top⟩ :=
    (isQHDTravelingWave_iff_logODE (hp.of_le (by norm_num)) hε hδ).mp htw
  let X : ℝ → ℝ := fun τ ↦ Real.log (ρ τ)
  let c : ℝ := 2 * s * ε / Real.sqrt δ
  let E : ℝ → ℝ := fun τ ↦ (deriv X τ) ^ 2 / 2 + qhdLogPotential p ρₗ ρᵣ m (X τ)
  have hE_d : ∀ τ : ℝ, HasDerivAt E (-c * (deriv X τ) ^ 2) τ := fun τ ↦ by
    have hd1 : HasDerivAt (fun t ↦ (deriv X t) ^ 2 / 2)
        (deriv X τ * (-c * deriv X τ - qhdLogForce p ρₗ m (X τ))) τ :=
      (((hode.hasDerivAt_deriv τ).pow 2).div_const 2).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t ↦ qhdLogPotential p ρₗ ρᵣ m (X t))
        (qhdLogForce p ρₗ m (X τ) * deriv X τ) τ :=
      (hΦ_d (X τ)).comp τ (hode.hasDerivAt τ)
    exact (hd1.add hd2).congr_deriv (by ring)
  have hc_nonpos : c ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      zero_le_two hs) hε.le) (Real.sqrt_pos.mpr hδ).le
  have hE_mono : Monotone E := monotone_of_deriv_nonneg (fun τ ↦ (hE_d τ).differentiableAt)
    fun τ ↦ by rw [(hE_d τ).deriv]; exact mul_nonneg (neg_nonneg.mpr hc_nonpos) (sq_nonneg _)
  have hE_bot : Tendsto E atBot (𝓝 (qhdLogPotential p ρₗ ρᵣ m (Real.log ρₗ))) := by
    have h1 := ((hdx_bot.pow 2).div_const 2).add
      ((hΦ_d (Real.log ρₗ)).continuousAt.tendsto.comp hx_bot)
    simpa [E, X] using h1
  have hE_top : Tendsto E atTop (𝓝 (0 : ℝ)) := by
    have hΦr : qhdLogPotential p ρₗ ρᵣ m (Real.log ρᵣ) = 0 := by simp [qhdLogPotential_apply]
    have h1 := ((hdx_top.pow 2).div_const 2).add
      ((hΦ_d (Real.log ρᵣ)).continuousAt.tendsto.comp hx_top)
    simpa [E, X, hΦr] using h1
  have hle0 : qhdLogPotential p ρₗ ρᵣ m (Real.log ρₗ) ≤ E 0 :=
    le_of_tendsto hE_bot ((eventually_le_atBot 0).mono fun τ hτ ↦ hE_mono hτ)
  have h0le : E 0 ≤ 0 :=
    ge_of_tendsto hE_top ((eventually_ge_atTop 0).mono fun τ hτ ↦ hE_mono hτ)
  linarith

/-- **Nonexistence of fixed-frame QHD traveling waves for Lax 1-shocks with `s ≥ 0`**
(`mod-disp.tex` Theorem 7 `\label{TQHD}`, lines 1457–1463), derived from
`qhd_twoShock_nonexistence_of_nonpos_speed` via `isQHDTravelingWave_reflect_iff`. -/
theorem qhd_oneShock_nonexistence_of_nonneg_speed {p : ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ioi 0)) (hgn : HasEulerGenuineNonlinearity p)
    {ρₗ uₗ ρᵣ uᵣ s : ℝ} (hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s)
    (hL : IsEulerLaxOneShock p ρₗ uₗ ρᵣ uᵣ s) (hs : 0 ≤ s)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ¬ ∃ ρ j : ℝ → ℝ, IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ j := by
  rintro ⟨ρ, j, htw⟩
  have htw_ref := (isQHDTravelingWave_reflect_iff (hp.of_le (by norm_num)) hε hδ hrh).mp htw
  exact qhd_twoShock_nonexistence_of_nonpos_speed hp hgn (euler_rh_reflect hrh)
    (euler_laxOneShock_iff_reflect.mp hL) (neg_nonpos.mpr hs) hε hδ ⟨_, _, htw_ref⟩

end ExistenceAndUniqueness
end Papers.arxiv_2301_00197
