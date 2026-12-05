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

public import Papers.arxiv_2301_00197.WeakFrictionEnvelope
public import Papers.arxiv_2301_00197.QHDReduction

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Direct Strong Convergence of QHD Dispersive Shock Profiles in the Moderate-Dispersion Regime

This module proves the direct-frame convergence theory of Section 4.3 (`Theorem 7`, lines
1419–1473) of Bolbot–Mitsotakis–Tzavaras (`arXiv:2301.00197`), transferring
uniform two-sided exponential envelopes for the logarithmic density `X = log ρ`
(`WeakFrictionEnvelope.lean`) to the physical QHD state variables `(ρ, j, u = j / ρ)` via
Lipschitz bounds on `exp` and `ρ⁻¹`:

1. **Direct Lax 2-shocks (`s > 0`)**: `qhd_twoShock_midpoint_convergence` (all `ε, δ > 0`,
   midpoint normalization `ρ 0 = √(ρₗ ρᵣ)`) and `qhd_twoShock_firstMax_convergence` (weak-friction
   `0 < 2 s ε / √δ < c₀`, first-minimum normalization `ρ' 0 = 0`, `ρ 0 < ρᵣ`), giving uniform
   pointwise and `L^q_loc` bounds with rate `R_md = min (2 s ε / δ) (1 / (2 s ε))` and strong
   `δ = o(ε)` convergence to `elShockWave`.
2. **Direct Lax 1-shocks (`s < 0`)**: `qhd_oneShock_midpoint_convergence`, obtained via time
   reversal of reflected midpoint waves and `reflected_bistable_rev_midpoint_uniform_envelope`.

Arbitrary-speed Galilean-boosted convergence and the Figure 4 polytropic witness are formalized
in `QHDGalileanConvergence.lean`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* Source: `mod-disp.tex` (Section 4.3, lines 1419–1473).
* Theorem 7 (`\label{TQHD}`, direct cases): `qhd_twoShock_midpoint_tendsto`,
  `qhd_twoShock_midpoint_convergence`, `qhd_twoShock_firstMax_tendsto`,
  `qhd_twoShock_firstMax_convergence`, `qhd_oneShock_midpoint_tendsto`,
  `qhd_oneShock_midpoint_convergence`.

## Formalization Notes

* Fixed-frame Theorem 7 (`TQHD`, lines 1457–1463) requires `0 < s` (2-shocks) and `s < 0`
  (1-shocks); literal fixed-frame existence fails for `s ≤ 0` 2-shocks and `s ≥ 0` 1-shocks
  (`ErrataQHD.lean`, `QHDReduction.lean`; see `QHDGalileanConvergence.lean` for the boosted-frame
  reduction). See `QHDReduction.lean` for Section 4.1–4.3 errata.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2301_00197

/-! ### 1. Logarithmic-to-Physical Lipschitz Transfer and Asymptotic Rate Helpers -/

section QHDTransferHelpers

private lemma contDiff_qhdLogForce_local {p : ℝ → ℝ} {n : WithTop ℕ∞}
    (hp : ContDiffOn ℝ n p (Set.Ioi 0)) (ρₗ m : ℝ) : ContDiff ℝ n (qhdLogForce p ρₗ m) := by
  rw [qhdLogForce_def]
  have hinv_exp : ContDiff ℝ n (fun x ↦ (Real.exp x)⁻¹) := contDiff_iff_contDiffAt.mpr fun x ↦
    (contDiffAt_inv ℝ (Real.exp_pos x).ne').comp x Real.contDiff_exp.contDiffAt
  exact ((contDiff_const.div Real.contDiff_exp fun x ↦ (Real.exp_pos x).ne').neg).mul
    (((hp.comp_contDiff Real.contDiff_exp Real.exp_pos).sub contDiff_const).add
      (contDiff_const.mul (hinv_exp.sub contDiff_const)))

private lemma reflected_heteroclinic_deriv_tendsto {φ : ℝ → ℝ} {u_s uᵣ uₗ c : ℝ}
    {u : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (h : HasReflectedBistableForceHyp φ u_s uᵣ uₗ)
    (hc : 0 < c) (hu : ODE.IsDampedSecondOrderSolution φ c u)
    (hu_mem : ∀ τ, u τ ∈ Set.Ioo u_s uₗ)
    (hbot : Tendsto u atBot (𝓝 uₗ)) (htop : Tendsto u atTop (𝓝 uᵣ)) :
    Tendsto (deriv u) atBot (𝓝 0) ∧ Tendsto (deriv u) atTop (𝓝 0) := by
  let y : ℝ → ℝ := fun τ ↦ -u τ
  have hdy : deriv y = fun τ ↦ -deriv u τ := funext fun τ ↦ (hu.hasDerivAt τ).neg.deriv
  have hclim := bistable_heteroclinic_confinement_and_limits isOpen_univ (subset_univ _)
    ((hφ.comp contDiff_neg).neg).contDiffOn (hasReflectedBistableForceHyp_iff_neg.mp h) hc
    (isDampedSecondOrderSolution_neg_state_iff.mpr hu)
    (fun τ ↦ ⟨neg_le_neg (hu_mem τ).2.le, neg_le_neg (hu_mem τ).1.le⟩) hbot.neg htop.neg
  have h1 : Tendsto (fun τ ↦ -deriv u τ) atBot (𝓝 0) := by simpa [hdy] using hclim.2.2.1
  have h2 : Tendsto (fun τ ↦ -deriv u τ) atTop (𝓝 0) := by simpa [hdy] using hclim.2.2.2.1
  exact ⟨by simpa using h1.neg, by simpa using h2.neg⟩

private lemma abs_exp_sub_exp_le {a b x y : ℝ}
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    |Real.exp x - Real.exp y| ≤ Real.exp b * |x - y| := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope Real.exp hlt
      Real.continuous_exp.continuousOn fun z _ ↦ Real.differentiableAt_exp.differentiableWithinAt
    have hd : deriv Real.exp ξ = Real.exp ξ := Real.hasDerivAt_exp ξ |>.deriv
    have hξb : Real.exp ξ ≤ Real.exp b := Real.exp_le_exp.mpr (hξ.2.le.trans hy.2)
    have hpos : 0 < Real.exp y - Real.exp x := sub_pos.mpr (Real.exp_lt_exp.mpr hlt)
    have heq : Real.exp y - Real.exp x = Real.exp ξ * (y - x) := by
      rw [← hd, hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    rw [abs_sub_comm, abs_of_pos hpos, abs_sub_comm, abs_of_pos (sub_pos.mpr hlt), heq]
    exact mul_le_mul_of_nonneg_right hξb (sub_pos.mpr hlt).le
  · simp
  · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope Real.exp hgt
      Real.continuous_exp.continuousOn fun z _ ↦ Real.differentiableAt_exp.differentiableWithinAt
    have hd : deriv Real.exp ξ = Real.exp ξ := Real.hasDerivAt_exp ξ |>.deriv
    have hξb : Real.exp ξ ≤ Real.exp b := Real.exp_le_exp.mpr (hξ.2.le.trans hx.2)
    have hpos : 0 < Real.exp x - Real.exp y := sub_pos.mpr (Real.exp_lt_exp.mpr hgt)
    have heq : Real.exp x - Real.exp y = Real.exp ξ * (x - y) := by
      rw [← hd, hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')]
    rw [abs_of_pos hpos, abs_of_pos (sub_pos.mpr hgt), heq]
    exact mul_le_mul_of_nonneg_right hξb (sub_pos.mpr hgt).le

private lemma abs_inv_sub_inv_le {ρ₁ ρ₂ ρ_min : ℝ} (hmin : 0 < ρ_min)
    (h₁ : ρ_min ≤ ρ₁) (h₂ : ρ_min ≤ ρ₂) :
    |ρ₁⁻¹ - ρ₂⁻¹| ≤ ρ_min⁻¹ ^ 2 * |ρ₁ - ρ₂| := by
  have hρ₁ : 0 < ρ₁ := hmin.trans_le h₁
  have hρ₂ : 0 < ρ₂ := hmin.trans_le h₂
  have hid : ρ₁⁻¹ - ρ₂⁻¹ = (ρ₂ - ρ₁) / (ρ₁ * ρ₂) := by field_simp [hρ₁.ne', hρ₂.ne']
  have hprod : ρ_min ^ 2 ≤ ρ₁ * ρ₂ := by nlinarith only [hmin, h₁, h₂]
  rw [hid, abs_div, abs_sub_comm, abs_of_pos (mul_pos hρ₁ hρ₂), div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((inv_anti₀ (sq_pos_of_pos hmin) hprod).trans_eq (inv_pow ρ_min 2).symm) (abs_nonneg _)

private lemma exp_log_midpoint_eq_sqrt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.exp ((Real.log a + Real.log b) / 2) = Real.sqrt (a * b) := by
  have hsq : Real.exp ((Real.log a + Real.log b) / 2) ^ 2 = a * b := by
    rw [← Real.exp_nat_mul]; push_cast
    rw [show 2 * ((Real.log a + Real.log b) / 2) = Real.log a + Real.log b by ring,
      Real.exp_add, Real.exp_log ha, Real.exp_log hb]
  rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]

private lemma log_sqrt_mul_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log (Real.sqrt (a * b)) = (Real.log a + Real.log b) / 2 := by
  rw [← exp_log_midpoint_eq_sqrt ha hb, Real.log_exp]

private lemma qhd_envelope_to_shock_bounds {p : ℝ → ℝ} {ρₗ uₗ ρᵣ uᵣ s : ℝ}
    (hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s) {ρ j : ℝ → ℝ}
    (hpos : ∀ τ, 0 < ρ τ) (hρ_cont : Continuous ρ)
    (hj_eq : ∀ τ, j τ = s * ρ τ + eulerMassFlux ρₗ uₗ s)
    {x_min x_max δ C_X αₗ αᵣ kₗ kᵣ R : ℝ}
    (hxmin_l : x_min ≤ Real.log ρₗ) (hxmax_l : Real.log ρₗ ≤ x_max)
    (hxmin_r : x_min ≤ Real.log ρᵣ) (hxmax_r : Real.log ρᵣ ≤ x_max)
    (hx_mem : ∀ τ, Real.log (ρ τ) ∈ Set.Icc x_min x_max)
    (hδ : 0 < δ) (hCX : 0 ≤ C_X)
    (hkₗ : 0 < kₗ) (hkᵣ : 0 < kᵣ) (hR : 0 < R)
    (hrate_l : kₗ * R ≤ αₗ / Real.sqrt δ) (hrate_r : kᵣ * R ≤ αᵣ / Real.sqrt δ)
    (hleft : ∀ τ ≤ 0, |Real.log (ρ τ) - Real.log ρₗ| ≤ C_X * Real.exp (αₗ * τ))
    (hright : ∀ τ ≥ 0, |Real.log (ρ τ) - Real.log ρᵣ| ≤ C_X * Real.exp (-αᵣ * τ)) :
    let m := eulerMassFlux ρₗ uₗ s
    let C_ρ := Real.exp x_max * C_X
    let C_j := |s| * C_ρ
    let C_u := |m| * (Real.exp x_min)⁻¹ ^ 2 * C_ρ
    (∀ x t : ℝ,
      |ρ ((x - s * t) / Real.sqrt δ) - elShockWave ρₗ ρᵣ s x t| ≤
        (if x < s * t then C_ρ * Real.exp (kₗ * R * (x - s * t))
        else C_ρ * Real.exp (-kᵣ * R * (x - s * t))) ∧
      |j ((x - s * t) / Real.sqrt δ) - elShockWave (ρₗ * uₗ) (ρᵣ * uᵣ) s x t| ≤
        (if x < s * t then C_j * Real.exp (kₗ * R * (x - s * t))
        else C_j * Real.exp (-kᵣ * R * (x - s * t))) ∧
      |j ((x - s * t) / Real.sqrt δ) / ρ ((x - s * t) / Real.sqrt δ) -
          elShockWave uₗ uᵣ s x t| ≤
        (if x < s * t then C_u * Real.exp (kₗ * R * (x - s * t))
        else C_u * Real.exp (-kᵣ * R * (x - s * t)))) ∧
    (∀ {q a b t : ℝ}, 1 ≤ q → a ≤ b →
      (∫ x in a..b, |ρ ((x - s * t) / Real.sqrt δ) - elShockWave ρₗ ρᵣ s x t| ^ q ≤
        C_ρ ^ q * (1 / (q * kₗ * R) + 1 / (q * kᵣ * R))) ∧
      (∫ x in a..b,
          |j ((x - s * t) / Real.sqrt δ) - elShockWave (ρₗ * uₗ) (ρᵣ * uᵣ) s x t| ^ q ≤
        C_j ^ q * (1 / (q * kₗ * R) + 1 / (q * kᵣ * R))) ∧
      (∫ x in a..b, |j ((x - s * t) / Real.sqrt δ) / ρ ((x - s * t) / Real.sqrt δ) -
          elShockWave uₗ uᵣ s x t| ^ q ≤
        C_u ^ q * (1 / (q * kₗ * R) + 1 / (q * kᵣ * R)))) := by
  intro m C_ρ C_j C_u
  rcases isEulerRankineHugoniot_iff.mp hrh with ⟨hρₗ, hρᵣ, _⟩
  have hm_eq := eulerMassFlux_eq_of_rh hrh
  have hj_cont : Continuous j := by
    rw [show j = fun τ ↦ s * ρ τ + m from funext hj_eq]
    exact (continuous_const.mul hρ_cont).add continuous_const
  have hu_cont : Continuous (fun τ ↦ j τ / ρ τ) :=
    hj_cont.div hρ_cont fun τ ↦ (hpos τ).ne'
  let r : ℝ := Real.sqrt δ
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hδ
  let βₗ : ℝ := kₗ * R * r
  let βᵣ : ℝ := kᵣ * R * r
  have hβₗ : 0 < βₗ := by positivity
  have hβᵣ : 0 < βᵣ := by positivity
  have hβₗ_le : βₗ ≤ αₗ := (le_div_iff₀ hr_pos).mp hrate_l
  have hβᵣ_le : βᵣ ≤ αᵣ := (le_div_iff₀ hr_pos).mp hrate_r
  have hρ_left : ∀ τ ≤ 0, |ρ τ - ρₗ| ≤ C_ρ * Real.exp (βₗ * τ) := fun τ hτ ↦ by
    have h1 := abs_exp_sub_exp_le (hx_mem τ) ⟨hxmin_l, hxmax_l⟩
    rw [Real.exp_log (hpos τ), Real.exp_log hρₗ] at h1
    have h2 := (hleft τ hτ).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hβₗ_le hτ)) hCX)
    calc |ρ τ - ρₗ| ≤ Real.exp x_max * |Real.log (ρ τ) - Real.log ρₗ| := h1
      _ ≤ Real.exp x_max * (C_X * Real.exp (βₗ * τ)) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = C_ρ * Real.exp (βₗ * τ) := by dsimp [C_ρ]; ring
  have hρ_right : ∀ τ ≥ 0, |ρ τ - ρᵣ| ≤ C_ρ * Real.exp (-βᵣ * τ) := fun τ hτ ↦ by
    have h1 := abs_exp_sub_exp_le (hx_mem τ) ⟨hxmin_r, hxmax_r⟩
    rw [Real.exp_log (hpos τ), Real.exp_log hρᵣ] at h1
    have hexp : -αᵣ * τ ≤ -βᵣ * τ := by nlinarith only [hβᵣ_le, hτ]
    have h2 := (hright τ hτ).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hCX)
    calc |ρ τ - ρᵣ| ≤ Real.exp x_max * |Real.log (ρ τ) - Real.log ρᵣ| := h1
      _ ≤ Real.exp x_max * (C_X * Real.exp (-βᵣ * τ)) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = C_ρ * Real.exp (-βᵣ * τ) := by dsimp [C_ρ]; ring
  have hj_diff_eq : ∀ {ρ₀ u₀ : ℝ}, eulerMassFlux ρ₀ u₀ s = m →
      ∀ τ, |j τ - ρ₀ * u₀| = |s| * |ρ τ - ρ₀| := fun {ρ₀ u₀} hm₀ τ ↦ by
    have heq : j τ - ρ₀ * u₀ = s * (ρ τ - ρ₀) := by
      rw [hj_eq τ, show eulerMassFlux ρₗ uₗ s = m from rfl, ← hm₀, eulerMassFlux_apply]; ring
    rw [heq, abs_mul]
  have hj_left : ∀ τ ≤ 0, |j τ - ρₗ * uₗ| ≤ C_j * Real.exp (βₗ * τ) := fun τ hτ ↦ by
    rw [hj_diff_eq rfl]
    calc |s| * |ρ τ - ρₗ| ≤ |s| * (C_ρ * Real.exp (βₗ * τ)) :=
        mul_le_mul_of_nonneg_left (hρ_left τ hτ) (abs_nonneg s)
      _ = C_j * Real.exp (βₗ * τ) := by dsimp [C_j]; ring
  have hj_right : ∀ τ ≥ 0, |j τ - ρᵣ * uᵣ| ≤ C_j * Real.exp (-βᵣ * τ) := fun τ hτ ↦ by
    rw [hj_diff_eq hm_eq]
    calc |s| * |ρ τ - ρᵣ| ≤ |s| * (C_ρ * Real.exp (-βᵣ * τ)) :=
        mul_le_mul_of_nonneg_left (hρ_right τ hτ) (abs_nonneg s)
      _ = C_j * Real.exp (-βᵣ * τ) := by dsimp [C_j]; ring
  have hu_diff_le : ∀ {ρ₀ u₀ : ℝ}, 0 < ρ₀ → eulerMassFlux ρ₀ u₀ s = m →
      x_min ≤ Real.log ρ₀ → ∀ τ,
      |j τ / ρ τ - u₀| ≤ |m| * (Real.exp x_min)⁻¹ ^ 2 * |ρ τ - ρ₀| :=
    fun {ρ₀ u₀} hρ₀ hm₀ hx₀ τ ↦ by
    have heq : j τ / ρ τ - u₀ = m * ((ρ τ)⁻¹ - ρ₀⁻¹) := by
      have h1 : j τ / ρ τ = s + m * (ρ τ)⁻¹ := by
        rw [hj_eq τ]; dsimp only [m]; field_simp [(hpos τ).ne']
      have h2 : u₀ = s + m * ρ₀⁻¹ := by
        rw [← hm₀, eulerMassFlux_apply]; field_simp [hρ₀.ne']; ring
      rw [h1, h2]; ring
    have hinv := abs_inv_sub_inv_le (Real.exp_pos x_min)
      (by simpa [Real.exp_log (hpos τ)] using Real.exp_le_exp.mpr (hx_mem τ).1)
      (by simpa [Real.exp_log hρ₀] using Real.exp_le_exp.mpr hx₀)
    rw [heq, abs_mul]
    calc |m| * |(ρ τ)⁻¹ - ρ₀⁻¹| ≤ |m| * ((Real.exp x_min)⁻¹ ^ 2 * |ρ τ - ρ₀|) :=
        mul_le_mul_of_nonneg_left hinv (abs_nonneg m)
      _ = |m| * (Real.exp x_min)⁻¹ ^ 2 * |ρ τ - ρ₀| := by ring
  have hu_left : ∀ τ ≤ 0, |j τ / ρ τ - uₗ| ≤ C_u * Real.exp (βₗ * τ) := fun τ hτ ↦ by
    calc |j τ / ρ τ - uₗ| ≤ |m| * (Real.exp x_min)⁻¹ ^ 2 * |ρ τ - ρₗ| :=
        hu_diff_le hρₗ rfl hxmin_l τ
      _ ≤ |m| * (Real.exp x_min)⁻¹ ^ 2 * (C_ρ * Real.exp (βₗ * τ)) :=
        mul_le_mul_of_nonneg_left (hρ_left τ hτ) (by positivity)
      _ = C_u * Real.exp (βₗ * τ) := by dsimp [C_u]; ring
  have hu_right : ∀ τ ≥ 0, |j τ / ρ τ - uᵣ| ≤ C_u * Real.exp (-βᵣ * τ) := fun τ hτ ↦ by
    calc |j τ / ρ τ - uᵣ| ≤ |m| * (Real.exp x_min)⁻¹ ^ 2 * |ρ τ - ρᵣ| :=
        hu_diff_le hρᵣ hm_eq hxmin_r τ
      _ ≤ |m| * (Real.exp x_min)⁻¹ ^ 2 * (C_ρ * Real.exp (-βᵣ * τ)) :=
        mul_le_mul_of_nonneg_left (hρ_right τ hτ) (by positivity)
      _ = C_u * Real.exp (-βᵣ * τ) := by dsimp [C_u]; ring
  have hCρ : 0 ≤ C_ρ := mul_nonneg (Real.exp_pos _).le hCX
  have hCj : 0 ≤ C_j := mul_nonneg (abs_nonneg s) hCρ
  have hCu : 0 ≤ C_u := by dsimp [C_u]; positivity
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have heq_l : ∀ z : ℝ, βₗ * z / r = kₗ * R * z := fun z ↦ by dsimp [βₗ]; field_simp [hr_ne]
  have heq_r : ∀ z : ℝ, -βᵣ * z / r = -kᵣ * R * z := fun z ↦ by dsimp [βᵣ]; field_simp [hr_ne]
  refine ⟨fun x t ↦ ⟨?_, ?_, ?_⟩, fun {q a b t} hq hab ↦ ⟨?_, ?_, ?_⟩⟩
  · simpa only [heq_l (x - s * t), heq_r (x - s * t)] using
      pointwise_rescaled_shock_le (s := s) (x := x) (t := t) hr_pos hρ_left hρ_right
  · simpa only [heq_l (x - s * t), heq_r (x - s * t)] using
      pointwise_rescaled_shock_le (s := s) (x := x) (t := t) hr_pos hj_left hj_right
  · simpa only [heq_l (x - s * t), heq_r (x - s * t)] using
      pointwise_rescaled_shock_le (s := s) (x := x) (t := t) hr_pos hu_left hu_right
  · have hl := lp_loc_rescaled_shock_le (s := s) (t := t)
      hρ_cont hr_pos hCρ hβₗ hβᵣ hq hab hρ_left hρ_right
    rwa [show r / (q * βₗ) + r / (q * βᵣ) = 1 / (q * kₗ * R) + 1 / (q * kᵣ * R) by
      dsimp [βₗ, βᵣ]; field_simp [hr_ne]] at hl
  · have hl := lp_loc_rescaled_shock_le (s := s) (t := t)
      hj_cont hr_pos hCj hβₗ hβᵣ hq hab hj_left hj_right
    rwa [show r / (q * βₗ) + r / (q * βᵣ) = 1 / (q * kₗ * R) + 1 / (q * kᵣ * R) by
      dsimp [βₗ, βᵣ]; field_simp [hr_ne]] at hl
  · have hl := lp_loc_rescaled_shock_le (s := s) (t := t)
      hu_cont hr_pos hCu hβₗ hβᵣ hq hab hu_left hu_right
    rwa [show r / (q * βₗ) + r / (q * βᵣ) = 1 / (q * kₗ * R) + 1 / (q * kᵣ * R) by
      dsimp [βₗ, βᵣ]; field_simp [hr_ne]] at hl

private lemma tendsto_qhd_moderate_rate_atTop {ι : Type*} {l : Filter ι} {ε δ : ι → ℝ}
    {α : ℝ} (hα : 0 < α) (hpos : ∀ᶠ i in l, 0 < ε i ∧ 0 < δ i)
    (hε_lim : Tendsto ε l (𝓝 0)) (hδ_o : Tendsto (fun i ↦ δ i / ε i) l (𝓝 0)) :
    Tendsto (fun i ↦ min (α * (ε i / δ i)) (1 / (α * ε i))) l atTop := by
  have hq_nhds : Tendsto (fun i ↦ δ i / ε i) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hδ_o, hpos.mono fun i hi ↦ div_pos hi.2 hi.1⟩
  have h1 : Tendsto (fun i ↦ α * (ε i / δ i)) l atTop :=
    ((tendsto_inv_nhdsGT_zero.comp hq_nhds).congr fun i ↦ by
      simp [inv_div]).const_mul_atTop hα
  have hαε : Tendsto (fun i ↦ α * ε i) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using hε_lim.const_mul α, hpos.mono fun i hi ↦ mul_pos hα hi.1⟩
  have h2 : Tendsto (fun i ↦ 1 / (α * ε i)) l atTop :=
    (tendsto_inv_nhdsGT_zero.comp hαε).congr fun i ↦ by simp [one_div]
  rw [tendsto_atTop]
  intro b
  exact ((tendsto_atTop.mp h1 b).and (tendsto_atTop.mp h2 b)).mono fun _ hi ↦ le_min hi.1 hi.2

private lemma qhd_asymptotic_convergence_of_rate {ι : Type*} {l : Filter ι}
    {w : ι → ℝ → ℝ} {δ R : ι → ℝ} {aₗ aᵣ s C kₗ kᵣ : ℝ}
    (hkₗ : 0 < kₗ) (hkᵣ : 0 < kᵣ) (hR_top : Tendsto R l atTop)
    (hpt : ∀ᶠ i in l, ∀ x t : ℝ,
      |w i ((x - s * t) / Real.sqrt (δ i)) - elShockWave aₗ aᵣ s x t| ≤
        if x < s * t then C * Real.exp (kₗ * R i * (x - s * t))
        else C * Real.exp (-kᵣ * R i * (x - s * t)))
    (hlp : ∀ᶠ i in l, ∀ {q a b t : ℝ}, 1 ≤ q → a ≤ b →
      ∫ x in a..b, |w i ((x - s * t) / Real.sqrt (δ i)) - elShockWave aₗ aᵣ s x t| ^ q ≤
        C ^ q * (1 / (q * kₗ * R i) + 1 / (q * kᵣ * R i))) :
    (∀ {x t : ℝ}, x ≠ s * t →
      Tendsto (fun i ↦ w i ((x - s * t) / Real.sqrt (δ i))) l
        (𝓝 (elShockWave aₗ aᵣ s x t))) ∧
    (∀ {q a b t : ℝ}, 1 ≤ q → a ≤ b →
      Tendsto (fun i ↦ ∫ x in a..b,
          |w i ((x - s * t) / Real.sqrt (δ i)) - elShockWave aₗ aᵣ s x t| ^ q)
        l (𝓝 0)) := by
  refine ⟨fun {x t} hne ↦ ?_, fun {q a b t} hq hab ↦ ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hbd : (fun i ↦ ‖w i ((x - s * t) / Real.sqrt (δ i)) - elShockWave aₗ aᵣ s x t‖) ≤ᶠ[l]
          fun i ↦ C * Real.exp (kₗ * R i * (x - s * t)) :=
        hpt.mono fun i hi ↦ by
          simpa only [Real.norm_eq_abs, hlt, ↓reduceIte] using hi x t
      have hrate : Tendsto (fun i ↦ (kₗ * (x - s * t)) * R i) l atBot :=
        hR_top.const_mul_atTop_of_neg (mul_neg_of_pos_of_neg hkₗ (sub_neg.mpr hlt))
      have hzero : Tendsto (fun i ↦ C * Real.exp (kₗ * R i * (x - s * t))) l (𝓝 0) := by
        simpa [Function.comp_def, mul_assoc, mul_left_comm, mul_comm] using
          (Real.tendsto_exp_atBot.comp hrate).const_mul C
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd
    · have hnl : ¬ x < s * t := not_lt.mpr hgt.le
      have hbd : (fun i ↦ ‖w i ((x - s * t) / Real.sqrt (δ i)) - elShockWave aₗ aᵣ s x t‖) ≤ᶠ[l]
          fun i ↦ C * Real.exp (-kᵣ * R i * (x - s * t)) :=
        hpt.mono fun i hi ↦ by
          simpa only [Real.norm_eq_abs, hnl, ↓reduceIte] using hi x t
      have hrate : Tendsto (fun i ↦ (-kᵣ * (x - s * t)) * R i) l atBot :=
        hR_top.const_mul_atTop_of_neg (mul_neg_of_neg_of_pos (neg_neg_of_pos hkᵣ) (sub_pos.mpr hgt))
      have hzero : Tendsto (fun i ↦ C * Real.exp (-kᵣ * R i * (x - s * t))) l (𝓝 0) := by
        simpa [Function.comp_def, mul_assoc, mul_left_comm, mul_comm] using
          (Real.tendsto_exp_atBot.comp hrate).const_mul C
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd
  · have hq_pos : 0 < q := zero_lt_one.trans_le hq
    have hlo : (fun _ : ι ↦ (0 : ℝ)) ≤ᶠ[l] fun i ↦
        ∫ x in a..b, |w i ((x - s * t) / Real.sqrt (δ i)) - elShockWave aₗ aᵣ s x t| ^ q :=
      Eventually.of_forall fun i ↦ intervalIntegral.integral_nonneg hab
        fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) q
    have hhi : (fun i ↦ ∫ x in a..b,
          |w i ((x - s * t) / Real.sqrt (δ i)) - elShockWave aₗ aᵣ s x t| ^ q) ≤ᶠ[l]
        fun i ↦ C ^ q * (1 / (q * kₗ * R i) + 1 / (q * kᵣ * R i)) :=
      hlp.mono fun i hi ↦ hi hq hab
    have h1 : Tendsto (fun i ↦ 1 / (q * kₗ * R i)) l (𝓝 0) := by
      have h := tendsto_inv_atTop_zero.comp (hR_top.const_mul_atTop (mul_pos hq_pos hkₗ))
      simpa [Function.comp_def, one_div, mul_assoc] using h
    have h2 : Tendsto (fun i ↦ 1 / (q * kᵣ * R i)) l (𝓝 0) := by
      have h := tendsto_inv_atTop_zero.comp (hR_top.const_mul_atTop (mul_pos hq_pos hkᵣ))
      simpa [Function.comp_def, one_div, mul_assoc] using h
    have hzero : Tendsto (fun i ↦ C ^ q * (1 / (q * kₗ * R i) + 1 / (q * kᵣ * R i))) l (𝓝 0) := by
      simpa using ((h1.add h2).const_mul (C ^ q))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero hlo hhi

private lemma qhd_asymptotic_triple_convergence_of_rate {ι : Type*} {l : Filter ι}
    {ρ j : ι → ℝ → ℝ} {δ R : ι → ℝ} {ρₗ uₗ ρᵣ uᵣ s C_ρ C_j C_u kₗ kᵣ : ℝ}
    (hkₗ : 0 < kₗ) (hkᵣ : 0 < kᵣ) (hR_top : Tendsto R l atTop)
    (hpt : ∀ᶠ i in l, ∀ x t : ℝ,
      |ρ i ((x - s * t) / Real.sqrt (δ i)) - elShockWave ρₗ ρᵣ s x t| ≤
        (if x < s * t then C_ρ * Real.exp (kₗ * R i * (x - s * t))
        else C_ρ * Real.exp (-kᵣ * R i * (x - s * t))) ∧
      |j i ((x - s * t) / Real.sqrt (δ i)) -
          elShockWave (ρₗ * uₗ) (ρᵣ * uᵣ) s x t| ≤
        (if x < s * t then C_j * Real.exp (kₗ * R i * (x - s * t))
        else C_j * Real.exp (-kᵣ * R i * (x - s * t))) ∧
      |j i ((x - s * t) / Real.sqrt (δ i)) / ρ i ((x - s * t) / Real.sqrt (δ i)) -
          elShockWave uₗ uᵣ s x t| ≤
        (if x < s * t then C_u * Real.exp (kₗ * R i * (x - s * t))
        else C_u * Real.exp (-kᵣ * R i * (x - s * t))))
    (hlp : ∀ᶠ i in l, ∀ {q a b t : ℝ}, 1 ≤ q → a ≤ b →
      (∫ x in a..b, |ρ i ((x - s * t) / Real.sqrt (δ i)) -
          elShockWave ρₗ ρᵣ s x t| ^ q ≤
        C_ρ ^ q * (1 / (q * kₗ * R i) + 1 / (q * kᵣ * R i))) ∧
      (∫ x in a..b, |j i ((x - s * t) / Real.sqrt (δ i)) -
          elShockWave (ρₗ * uₗ) (ρᵣ * uᵣ) s x t| ^ q ≤
        C_j ^ q * (1 / (q * kₗ * R i) + 1 / (q * kᵣ * R i))) ∧
      (∫ x in a..b, |j i ((x - s * t) / Real.sqrt (δ i)) /
          ρ i ((x - s * t) / Real.sqrt (δ i)) - elShockWave uₗ uᵣ s x t| ^ q ≤
        C_u ^ q * (1 / (q * kₗ * R i) + 1 / (q * kᵣ * R i)))) :
    (∀ {x t : ℝ}, x ≠ s * t →
      Tendsto (fun i ↦ ρ i ((x - s * t) / Real.sqrt (δ i))) l
        (𝓝 (elShockWave ρₗ ρᵣ s x t)) ∧
      Tendsto (fun i ↦ j i ((x - s * t) / Real.sqrt (δ i))) l
        (𝓝 (elShockWave (ρₗ * uₗ) (ρᵣ * uᵣ) s x t)) ∧
      Tendsto (fun i ↦ j i ((x - s * t) / Real.sqrt (δ i)) /
          ρ i ((x - s * t) / Real.sqrt (δ i))) l
        (𝓝 (elShockWave uₗ uᵣ s x t))) ∧
    (∀ {q a b t : ℝ}, 1 ≤ q → a ≤ b →
      Tendsto (fun i ↦ ∫ x in a..b,
          |ρ i ((x - s * t) / Real.sqrt (δ i)) - elShockWave ρₗ ρᵣ s x t| ^ q) l (𝓝 0) ∧
      Tendsto (fun i ↦ ∫ x in a..b,
          |j i ((x - s * t) / Real.sqrt (δ i)) -
            elShockWave (ρₗ * uₗ) (ρᵣ * uᵣ) s x t| ^ q) l (𝓝 0) ∧
      Tendsto (fun i ↦ ∫ x in a..b,
          |j i ((x - s * t) / Real.sqrt (δ i)) /
              ρ i ((x - s * t) / Real.sqrt (δ i)) - elShockWave uₗ uᵣ s x t| ^ q)
        l (𝓝 0)) := by
  have hρ_c := qhd_asymptotic_convergence_of_rate (w := ρ) hkₗ hkᵣ hR_top
    (hpt.mono fun i hi x t ↦ (hi x t).1)
    (hlp.mono fun i hi {q a b t} hq hab ↦ (hi (t := t) hq hab).1)
  have hj_c := qhd_asymptotic_convergence_of_rate (w := j) hkₗ hkᵣ hR_top
    (hpt.mono fun i hi x t ↦ (hi x t).2.1)
    (hlp.mono fun i hi {q a b t} hq hab ↦ (hi (t := t) hq hab).2.1)
  have hu_c := qhd_asymptotic_convergence_of_rate (w := fun i τ ↦ j i τ / ρ i τ)
    hkₗ hkᵣ hR_top (hpt.mono fun i hi x t ↦ (hi x t).2.2)
    (hlp.mono fun i hi {q a b t} hq hab ↦ (hi (t := t) hq hab).2.2)
  exact ⟨fun hne ↦ ⟨hρ_c.1 hne, hj_c.1 hne, hu_c.1 hne⟩,
    fun hq hab ↦ ⟨hρ_c.2 hq hab, hj_c.2 hq hab, hu_c.2 hq hab⟩⟩

private lemma isQHDTravelingWave_of_logODE_sol {p : ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ioi 0)) {ρₗ uₗ ρᵣ uᵣ s ε δ : ℝ}
    (hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s) (hε : 0 < ε) (hδ : 0 < δ)
    {X : ℝ → ℝ}
    (hX_ode : ODE.IsDampedSecondOrderSolution
      (qhdLogForce p ρₗ (eulerMassFlux ρₗ uₗ s)) (2 * s * ε / Real.sqrt δ) X)
    (hX_bot : Tendsto X atBot (𝓝 (Real.log ρₗ)))
    (hX_top : Tendsto X atTop (𝓝 (Real.log ρᵣ)))
    (hdx_bot : Tendsto (deriv X) atBot (𝓝 0))
    (hdx_top : Tendsto (deriv X) atTop (𝓝 0)) :
    IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ (fun τ ↦ Real.exp (X τ))
        (fun τ ↦ s * Real.exp (X τ) + eulerMassFlux ρₗ uₗ s) ∧
      ∀ τ, deriv (fun z ↦ Real.exp (X z)) τ = Real.exp (X τ) * deriv X τ := by
  have hlog : (fun τ ↦ Real.log (Real.exp (X τ))) = X := funext fun τ ↦ Real.log_exp (X τ)
  refine ⟨(isQHDTravelingWave_iff_logODE (hp.of_le (by norm_num)) hε hδ).mpr
      ⟨hrh, fun τ ↦ Real.exp_pos (X τ), fun _ ↦ rfl, by rwa [hlog],
        by rwa [hlog], by rwa [hlog], by rwa [hlog], by rwa [hlog]⟩,
    fun τ ↦ ((hX_ode.hasDerivAt τ).exp).deriv⟩

private lemma qhd_log_eq_shifted_of_uniq {p : ℝ → ℝ} {ε δ s ρₗ uₗ ρᵣ uᵣ : ℝ}
    {ρ_m j_m ρ j : ℝ → ℝ}
    (huniq_tw : ∃ ρ₀ j₀ : ℝ → ℝ, IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ₀ j₀ ∧
      ∀ ρ' j' : ℝ → ℝ, IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ' j' →
        ∃! τ₀ : ℝ, ∀ τ, ρ' τ = ρ₀ (τ + τ₀) ∧ j' τ = j₀ (τ + τ₀))
    (htw_m : IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ_m j_m)
    (htw : IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ j) :
    ∃ δτ : ℝ, ∀ τ, ρ τ = ρ_m (τ + δτ) := by
  obtain ⟨_, _, _, huniq⟩ := huniq_tw
  obtain ⟨τ₁, hτ₁, _⟩ := huniq ρ_m j_m htw_m
  obtain ⟨τ₂, hτ₂, _⟩ := huniq ρ j htw
  exact ⟨τ₂ - τ₁, fun τ ↦ by
    rw [(hτ₂ τ).1, ← show τ + (τ₂ - τ₁) + τ₁ = τ + τ₂ by ring, ← (hτ₁ _).1]⟩

private lemma qhd_tw_log_deriv_data {p : ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ioi 0)) {ε δ s ρₗ uₗ ρᵣ uᵣ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) {ρ j : ℝ → ℝ}
    (htw : IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ j) :
    (∀ τ, 0 < ρ τ) ∧ Differentiable ℝ ρ ∧
      (∀ τ, j τ = s * ρ τ + eulerMassFlux ρₗ uₗ s) ∧
      ODE.IsDampedSecondOrderSolution
        (qhdLogForce p ρₗ (eulerMassFlux ρₗ uₗ s)) (2 * s * ε / Real.sqrt δ)
        (fun τ ↦ Real.log (ρ τ)) ∧
      Tendsto (fun τ ↦ Real.log (ρ τ)) atBot (𝓝 (Real.log ρₗ)) ∧
      Tendsto (fun τ ↦ Real.log (ρ τ)) atTop (𝓝 (Real.log ρᵣ)) ∧
      (∀ τ, deriv (fun z ↦ Real.log (ρ z)) τ = deriv ρ τ / ρ τ) := by
  obtain ⟨_, hpos, hj_eq, hX_ode, hX_bot, hX_top, _, _⟩ :=
    (isQHDTravelingWave_iff_logODE (hp.of_le (by norm_num)) hε hδ).mp htw
  have hρ_cd : ContDiff ℝ 3 ρ := (isQHDTravelingWave_iff.mp htw).2.2.2.2.1
  have hρ_diff : Differentiable ℝ ρ := hρ_cd.differentiable (by norm_num)
  have hdX : ∀ τ, deriv (fun z ↦ Real.log (ρ z)) τ = deriv ρ τ / ρ τ := fun τ ↦
    (((hρ_diff τ).hasDerivAt.log (hpos τ).ne').congr_deriv (by ring)).deriv
  exact ⟨hpos, hρ_diff, hj_eq, hX_ode, hX_bot, hX_top, hdX⟩

private lemma qhd_tw_eq_of_log_eq {s m : ℝ} {ρ' j' X : ℝ → ℝ}
    (hpos' : ∀ τ, 0 < ρ' τ) (hj'eq : ∀ τ, j' τ = s * ρ' τ + m)
    (hX'_eq : (fun τ ↦ Real.log (ρ' τ)) = X) :
    ρ' = (fun τ ↦ Real.exp (X τ)) ∧ j' = (fun τ ↦ s * Real.exp (X τ) + m) := by
  have hρ'_eq : ρ' = fun τ ↦ Real.exp (X τ) := funext fun τ ↦ by
    have h := congrFun hX'_eq τ
    rw [← h, Real.exp_log (hpos' τ)]
  exact ⟨hρ'_eq, funext fun τ ↦ by rw [hj'eq τ, hρ'_eq]⟩

private lemma qhd_twoShock_log_mem_Ioo {p : ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ioi 0)) (hgn : HasEulerGenuineNonlinearity p)
    {ρₗ uₗ ρᵣ uᵣ s x_s ε δ : ℝ} (hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s)
    (hL : IsEulerLaxTwoShock p ρₗ uₗ ρᵣ uᵣ s) (hs : 0 < s) (hε : 0 < ε) (hδ : 0 < δ)
    (hB : HasReflectedBistableForceHyp (qhdLogForce p ρₗ (eulerMassFlux ρₗ uₗ s))
      x_s (Real.log ρᵣ) (Real.log ρₗ))
    {ρ j : ℝ → ℝ} (htw : IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ j) :
    ∀ τ, Real.log (ρ τ) ∈ Set.Ioo x_s (Real.log ρₗ) := by
  let m := eulerMassFlux ρₗ uₗ s
  let c := 2 * s * ε / Real.sqrt δ
  have hc : 0 < c := by positivity
  have hψ_cd1 : ContDiff ℝ 1 (qhdLogForce p ρₗ m) :=
    (contDiff_qhdLogForce_local hp ρₗ m).of_le (by norm_num)
  obtain ⟨X, ⟨hX_ode, hX_Ioo, hX_bot, hX_top, _⟩, _⟩ :=
    exists_unique_midpoint_reflected_bistable_heteroclinic
      isOpen_univ (subset_univ _) hψ_cd1.contDiffOn hB hc
  obtain ⟨hdx_bot, hdx_top⟩ := reflected_heteroclinic_deriv_tendsto hψ_cd1 hB hc hX_ode
    hX_Ioo hX_bot hX_top
  obtain ⟨htw_m, _⟩ := isQHDTravelingWave_of_logODE_sol hp hrh hε hδ
    hX_ode hX_bot hX_top hdx_bot hdx_top
  obtain ⟨_, hex⟩ := exists_qhd_twoShock_reflectedBistable hp hgn hrh hL
  obtain ⟨δτ, hδτ⟩ := qhd_log_eq_shifted_of_uniq (hex hs hε hδ) htw_m htw
  intro τ
  rw [hδτ τ, Real.log_exp]
  exact hX_Ioo (τ + δτ)

private lemma qhd_oneShock_log_mem_Ioo {p : ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ioi 0)) (hgn : HasEulerGenuineNonlinearity p)
    {ρₗ uₗ ρᵣ uᵣ s x_s ε δ : ℝ} (hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s)
    (hL : IsEulerLaxOneShock p ρₗ uₗ ρᵣ uᵣ s) (hs : s < 0) (hε : 0 < ε) (hδ : 0 < δ)
    (hB : HasReflectedBistableForceHyp (qhdLogForce p ρₗ (eulerMassFlux ρₗ uₗ s))
      x_s (Real.log ρₗ) (Real.log ρᵣ))
    {ρ j : ℝ → ℝ} (htw : IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ j) :
    ∀ τ, Real.log (ρ τ) ∈ Set.Ioo x_s (Real.log ρᵣ) := by
  let m := eulerMassFlux ρₗ uₗ s
  have hns : 0 < -s := neg_pos.mpr hs
  let c := 2 * (-s) * ε / Real.sqrt δ
  have hc : 0 < c := by positivity
  have hψ_cd1 : ContDiff ℝ 1 (qhdLogForce p ρₗ m) :=
    (contDiff_qhdLogForce_local hp ρₗ m).of_le (by norm_num)
  obtain ⟨Y, ⟨hY_ode, hY_Ioo, hY_bot, hY_top, _⟩, _⟩ :=
    exists_unique_midpoint_reflected_bistable_heteroclinic
      isOpen_univ (subset_univ _) hψ_cd1.contDiffOn hB hc
  obtain ⟨hdy_bot, hdy_top⟩ := reflected_heteroclinic_deriv_tendsto hψ_cd1 hB hc hY_ode
    hY_Ioo hY_bot hY_top
  let X : ℝ → ℝ := fun τ ↦ Y (-τ)
  have hX_ode : ODE.IsDampedSecondOrderSolution (qhdLogForce p ρₗ m)
      (2 * s * ε / Real.sqrt δ) X := by
    rw [show 2 * s * ε / Real.sqrt δ = -c by dsimp [c]; ring]
    exact isDampedSecondOrderSolution_rev_iff.mpr hY_ode
  have hdX : deriv X = fun τ ↦ -deriv Y (-τ) := funext fun τ ↦
    congrFun (deriv_neg_time_eq hY_ode.differentiable) τ
  obtain ⟨htw_m, _⟩ := isQHDTravelingWave_of_logODE_sol hp hrh hε hδ hX_ode
    (hY_top.comp tendsto_neg_atBot_atTop) (hY_bot.comp tendsto_neg_atTop_atBot)
    (by rw [hdX]; simpa using (hdy_top.comp tendsto_neg_atBot_atTop).neg)
    (by rw [hdX]; simpa using (hdy_bot.comp tendsto_neg_atTop_atBot).neg)
  obtain ⟨_, hex⟩ := exists_qhd_oneShock_reflectedBistable hp hgn hrh hL
  obtain ⟨δτ, hδτ⟩ := qhd_log_eq_shifted_of_uniq (hex hs hε hδ) htw_m htw
  intro τ
  rw [hδτ τ, Real.log_exp]
  exact hY_Ioo (-(τ + δτ))

end QHDTransferHelpers

/-! ### 2. Direct Lax 2-Shock QHD Convergence (`s > 0`) -/

section DirectTwoShockConvergence

private lemma qhd_twoShock_midpoint_log_props {p : ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ioi 0)) (hgn : HasEulerGenuineNonlinearity p)
    {ρₗ uₗ ρᵣ uᵣ s x_s ε δ : ℝ} (hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s)
    (hL : IsEulerLaxTwoShock p ρₗ uₗ ρᵣ uᵣ s) (hs : 0 < s) (hε : 0 < ε) (hδ : 0 < δ)
    (hB : HasReflectedBistableForceHyp (qhdLogForce p ρₗ (eulerMassFlux ρₗ uₗ s))
      x_s (Real.log ρᵣ) (Real.log ρₗ))
    {ρ j : ℝ → ℝ} (htw : IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ j)
    (hρ0 : ρ 0 = Real.sqrt (ρₗ * ρᵣ)) (hdρ_neg : ∀ τ ≤ 0, deriv ρ τ < 0) :
    (∀ τ, 0 < ρ τ) ∧ Continuous ρ ∧ (∀ τ, j τ = s * ρ τ + eulerMassFlux ρₗ uₗ s) ∧
      ODE.IsDampedSecondOrderSolution (qhdLogForce p ρₗ (eulerMassFlux ρₗ uₗ s))
        (2 * s * ε / Real.sqrt δ) (fun τ ↦ Real.log (ρ τ)) ∧
      (∀ τ, Real.log (ρ τ) ∈ Set.Ioo x_s (Real.log ρₗ)) ∧
      Tendsto (fun τ ↦ Real.log (ρ τ)) atBot (𝓝 (Real.log ρₗ)) ∧
      Tendsto (fun τ ↦ Real.log (ρ τ)) atTop (𝓝 (Real.log ρᵣ)) ∧
      (fun τ ↦ Real.log (ρ τ)) 0 = (Real.log ρₗ + Real.log ρᵣ) / 2 ∧
      (∀ τ ≤ 0, (Real.log ρₗ + Real.log ρᵣ) / 2 ≤ Real.log (ρ τ)) ∧
      (∀ τ ≤ 0, deriv (fun z ↦ Real.log (ρ z)) τ < 0) := by
  rcases isEulerRankineHugoniot_iff.mp hrh with ⟨hρₗ, hρᵣ, _⟩
  obtain ⟨hpos, hρ_diff, hj_eq, hX_ode, hX_bot, hX_top, hdX⟩ :=
    qhd_tw_log_deriv_data hp hε hδ htw
  have hX_Ioo := qhd_twoShock_log_mem_Ioo hp hgn hrh hL hs hε hδ hB htw
  have hanti : StrictAntiOn ρ (Iic 0) := strictAntiOn_of_deriv_neg (convex_Iic 0)
    hρ_diff.continuous.continuousOn fun t ht ↦ hdρ_neg t (interior_subset ht)
  have hX_ge : ∀ τ ≤ 0, (Real.log ρₗ + Real.log ρᵣ) / 2 ≤ Real.log (ρ τ) := fun τ hτ ↦ by
    rw [← log_sqrt_mul_eq hρₗ hρᵣ, ← hρ0]
    exact Real.log_le_log (hpos 0) (hanti.antitoneOn hτ le_rfl hτ)
  have hX0 : (fun τ ↦ Real.log (ρ τ)) 0 = (Real.log ρₗ + Real.log ρᵣ) / 2 := by
    dsimp only; rw [hρ0, log_sqrt_mul_eq hρₗ hρᵣ]
  have hdX_neg : ∀ τ ≤ 0, deriv (fun z ↦ Real.log (ρ z)) τ < 0 := fun τ hτ ↦ by
    rw [hdX τ]; exact div_neg_of_neg_of_pos (hdρ_neg τ hτ) (hpos τ)
  exact ⟨hpos, hρ_diff.continuous, hj_eq, hX_ode, hX_Ioo, hX_bot, hX_top, hX0, hX_ge, hdX_neg⟩

private lemma qhd_twoShock_midpoint_bounds_core {p : ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ioi 0)) (hgn : HasEulerGenuineNonlinearity p)
    {ρₗ uₗ ρᵣ uᵣ s : ℝ} (hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s)
    (hL : IsEulerLaxTwoShock p ρₗ uₗ ρᵣ uᵣ s) (hs : 0 < s) :
    ∃ C_ρ C_j C_u kₗ kᵣ : ℝ, 0 < C_ρ ∧ 0 < C_j ∧ 0 < C_u ∧ 0 < kₗ ∧ 0 < kᵣ ∧
      (∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
        ∃ ρ j : ℝ → ℝ, IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ j ∧
          ρ 0 = Real.sqrt (ρₗ * ρᵣ) ∧ (∀ τ ≤ 0, Real.sqrt (ρₗ * ρᵣ) ≤ ρ τ) ∧
          (∀ τ ≤ 0, deriv ρ τ < 0) ∧
          (∀ ρ' j' : ℝ → ℝ, IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ' j' →
            ρ' 0 = Real.sqrt (ρₗ * ρᵣ) → (∀ τ ≤ 0, deriv ρ' τ < 0) → ρ' = ρ ∧ j' = j)) ∧
      (∀ {ε δ : ℝ} {ρ j : ℝ → ℝ}, 0 < ε → 0 < δ →
        IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ j →
        ρ 0 = Real.sqrt (ρₗ * ρᵣ) → (∀ τ ≤ 0, deriv ρ τ < 0) →
        let R_md := min (2 * s * (ε / δ)) (1 / (2 * s * ε))
        (∀ x t : ℝ,
          |ρ ((x - s * t) / Real.sqrt δ) - elShockWave ρₗ ρᵣ s x t| ≤
            (if x < s * t then C_ρ * Real.exp (kₗ * R_md * (x - s * t))
            else C_ρ * Real.exp (-kᵣ * R_md * (x - s * t))) ∧
          |j ((x - s * t) / Real.sqrt δ) - elShockWave (ρₗ * uₗ) (ρᵣ * uᵣ) s x t| ≤
            (if x < s * t then C_j * Real.exp (kₗ * R_md * (x - s * t))
            else C_j * Real.exp (-kᵣ * R_md * (x - s * t))) ∧
          |j ((x - s * t) / Real.sqrt δ) / ρ ((x - s * t) / Real.sqrt δ) -
              elShockWave uₗ uᵣ s x t| ≤
            (if x < s * t then C_u * Real.exp (kₗ * R_md * (x - s * t))
            else C_u * Real.exp (-kᵣ * R_md * (x - s * t)))) ∧
        (∀ {q a b t : ℝ}, 1 ≤ q → a ≤ b →
          (∫ x in a..b, |ρ ((x - s * t) / Real.sqrt δ) - elShockWave ρₗ ρᵣ s x t| ^ q ≤
            C_ρ ^ q * (1 / (q * kₗ * R_md) + 1 / (q * kᵣ * R_md))) ∧
          (∫ x in a..b, |j ((x - s * t) / Real.sqrt δ) -
              elShockWave (ρₗ * uₗ) (ρᵣ * uᵣ) s x t| ^ q ≤
            C_j ^ q * (1 / (q * kₗ * R_md) + 1 / (q * kᵣ * R_md))) ∧
          (∫ x in a..b, |j ((x - s * t) / Real.sqrt δ) / ρ ((x - s * t) / Real.sqrt δ) -
              elShockWave uₗ uᵣ s x t| ^ q ≤
            C_u ^ q * (1 / (q * kₗ * R_md) + 1 / (q * kᵣ * R_md))))) := by
  rcases isEulerRankineHugoniot_iff.mp hrh with ⟨hρₗ, hρᵣ, _⟩
  have hcons := (euler_lax_twoShock_consequences hp hgn hrh).2 hL
  have hρ_lt : ρᵣ < ρₗ := hcons.2.2.2.1
  have hm_neg : eulerMassFlux ρₗ uₗ s < 0 := hcons.2.2.2.2.1
  let m := eulerMassFlux ρₗ uₗ s
  obtain ⟨⟨x_s, ⟨hx_s_lt, hB⟩, _⟩, _⟩ := exists_qhd_twoShock_reflectedBistable hp hgn hrh hL
  have hψ_cd1 : ContDiff ℝ 1 (qhdLogForce p ρₗ m) :=
    (contDiff_qhdLogForce_local hp ρₗ m).of_le (by norm_num)
  obtain ⟨C_X, kₗ, kᵣ, hCX, hkₗ, hkᵣ, henv⟩ :=
    reflected_bistable_midpoint_uniform_envelope isOpen_univ (subset_univ _) hψ_cd1.contDiffOn hB
  let C_ρ := ρₗ * C_X
  let C_j := |s| * C_ρ
  let C_u := |m| * (Real.exp x_s)⁻¹ ^ 2 * C_ρ
  have hCρ : 0 < C_ρ := mul_pos hρₗ hCX
  have hCj : 0 < C_j := mul_pos (abs_pos.mpr hs.ne') hCρ
  have hCu : 0 < C_u := mul_pos (mul_pos (abs_pos.mpr hm_neg.ne) (by positivity)) hCρ
  refine ⟨C_ρ, C_j, C_u, kₗ, kᵣ, hCρ, hCj, hCu, hkₗ, hkᵣ, fun {ε δ} hε hδ ↦ ?_,
    fun {ε δ ρ j} hε hδ htw hρ0 hdρ_neg ↦ ?_⟩
  · let c := 2 * s * ε / Real.sqrt δ
    have hc : 0 < c := by positivity
    obtain ⟨X, ⟨hX_ode, hX_Ioo, hX_bot, hX_top, hX0, hX_ge, hdX_neg⟩, hX_uniq⟩ :=
      exists_unique_midpoint_reflected_bistable_heteroclinic
        isOpen_univ (subset_univ _) hψ_cd1.contDiffOn hB hc
    obtain ⟨hdx_bot, hdx_top⟩ :=
      reflected_heteroclinic_deriv_tendsto hψ_cd1 hB hc hX_ode hX_Ioo hX_bot hX_top
    obtain ⟨htw, hdρ_eq⟩ := isQHDTravelingWave_of_logODE_sol hp hrh hε hδ
      hX_ode hX_bot hX_top hdx_bot hdx_top
    refine ⟨_, _, htw, by rw [hX0, exp_log_midpoint_eq_sqrt hρₗ hρᵣ],
      fun τ hτ ↦ by rw [← exp_log_midpoint_eq_sqrt hρₗ hρᵣ]; exact Real.exp_le_exp.mpr (hX_ge τ hτ),
      fun τ hτ ↦ by rw [hdρ_eq τ]; exact mul_neg_of_pos_of_neg (Real.exp_pos _) (hdX_neg τ hτ),
      fun ρ' j' htw' hρ'0 hd' ↦ ?_⟩
    obtain ⟨hpos', _, hj'eq, hX'ode, hX'Ioo, hX'bot, hX'top, hX'0, hX'ge, hdX'neg⟩ :=
      qhd_twoShock_midpoint_log_props hp hgn hrh hL hs hε hδ hB htw' hρ'0 hd'
    exact qhd_tw_eq_of_log_eq hpos' hj'eq (hX_uniq _
      ⟨hX'ode, hX'Ioo, hX'bot, hX'top, hX'0, hX'ge, hdX'neg⟩)
  · obtain ⟨hpos, hρ_cont, hj_eq, hX_ode, hX_Ioo, hX_bot, hX_top, hX0, hX_ge, hdX_neg⟩ :=
      qhd_twoShock_midpoint_log_props hp hgn hrh hL hs hε hδ hB htw hρ0 hdρ_neg
    let c := 2 * s * ε / Real.sqrt δ
    have hc : 0 < c := by positivity
    obtain ⟨hl, hr⟩ := henv hc hX_ode hX_Ioo hX_bot hX_top hX0 hX_ge hdX_neg
    obtain ⟨hR_pos, hrate_r, hrate_l⟩ :=
      moderate_dispersion_rate_ge (by positivity : 0 < 2 * s) one_pos hkₗ hkᵣ hε hδ
    have hR_eq : min (2 * s / 1 * (ε / δ)) (1 / (2 * s * 1) * (1 / ε)) =
        min (2 * s * (ε / δ)) (1 / (2 * s * ε)) := by
      congr 1
      · ring
      · field_simp
    rw [hR_eq] at hR_pos
    rw [hR_eq, one_mul] at hrate_r hrate_l
    have hbd := qhd_envelope_to_shock_bounds hrh hpos hρ_cont hj_eq
      (hx_s_lt.le.trans (Real.log_lt_log hρᵣ hρ_lt).le) le_rfl hx_s_lt.le
      (Real.log_lt_log hρᵣ hρ_lt).le (fun τ ↦ Set.Ioo_subset_Icc_self (hX_Ioo τ))
      hδ hCX.le hkₗ hkᵣ hR_pos hrate_l hrate_r
      (fun τ hτ ↦ (hl τ hτ).2) (fun τ hτ ↦ by simpa only [neg_mul] using hr τ hτ)
    simpa only [C_ρ, C_j, C_u, m, Real.exp_log hρₗ] using hbd

/-- **Filter-polymorphic strong `δ = o(ε)` convergence** for midpoint-normalized QHD 2-shock
traveling waves (`s > 0`). -/
theorem qhd_twoShock_midpoint_tendsto {ι : Type*} {l : Filter ι} {p : ℝ → ℝ}
    {ρₗ uₗ ρᵣ uᵣ s : ℝ} {ε δ : ι → ℝ} {ρ j : ι → ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ioi 0)) (hgn : HasEulerGenuineNonlinearity p)
    (hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s)
    (hL : IsEulerLaxTwoShock p ρₗ uₗ ρᵣ uᵣ s) (hs : 0 < s)
    (hpos : ∀ᶠ i in l, 0 < ε i ∧ 0 < δ i)
    (hw : ∀ᶠ i in l, IsQHDTravelingWave p (ε i) (δ i) s ρₗ uₗ ρᵣ uᵣ (ρ i) (j i) ∧
      ρ i 0 = Real.sqrt (ρₗ * ρᵣ) ∧ (∀ τ ≤ 0, deriv (ρ i) τ < 0))
    (hε_lim : Tendsto ε l (𝓝 0)) (hδ_o : Tendsto (fun i ↦ δ i / ε i) l (𝓝 0)) :
    (∀ {x t : ℝ}, x ≠ s * t →
      Tendsto (fun i ↦ ρ i ((x - s * t) / Real.sqrt (δ i))) l
        (𝓝 (elShockWave ρₗ ρᵣ s x t)) ∧
      Tendsto (fun i ↦ j i ((x - s * t) / Real.sqrt (δ i))) l
        (𝓝 (elShockWave (ρₗ * uₗ) (ρᵣ * uᵣ) s x t)) ∧
      Tendsto (fun i ↦ j i ((x - s * t) / Real.sqrt (δ i)) /
          ρ i ((x - s * t) / Real.sqrt (δ i))) l
        (𝓝 (elShockWave uₗ uᵣ s x t))) ∧
    (∀ {q a b t : ℝ}, 1 ≤ q → a ≤ b →
      Tendsto (fun i ↦ ∫ x in a..b,
          |ρ i ((x - s * t) / Real.sqrt (δ i)) - elShockWave ρₗ ρᵣ s x t| ^ q) l (𝓝 0) ∧
      Tendsto (fun i ↦ ∫ x in a..b,
          |j i ((x - s * t) / Real.sqrt (δ i)) -
            elShockWave (ρₗ * uₗ) (ρᵣ * uᵣ) s x t| ^ q) l (𝓝 0) ∧
      Tendsto (fun i ↦ ∫ x in a..b,
          |j i ((x - s * t) / Real.sqrt (δ i)) /
              ρ i ((x - s * t) / Real.sqrt (δ i)) - elShockWave uₗ uᵣ s x t| ^ q)
        l (𝓝 0)) := by
  obtain ⟨_, _, _, kₗ, kᵣ, _, _, _, hkₗ, hkᵣ, _, hbd⟩ :=
    qhd_twoShock_midpoint_bounds_core hp hgn hrh hL hs
  let R : ι → ℝ := fun i ↦ min (2 * s * (ε i / δ i)) (1 / (2 * s * ε i))
  have hR_top : Tendsto R l atTop :=
    tendsto_qhd_moderate_rate_atTop (by positivity : 0 < 2 * s) hpos hε_lim hδ_o
  have hev := hpos.and hw
  exact qhd_asymptotic_triple_convergence_of_rate hkₗ hkᵣ hR_top
    (hev.mono fun i ⟨hp', hw'⟩ ↦ (hbd hp'.1 hp'.2 hw'.1 hw'.2.1 hw'.2.2).1)
    (hev.mono fun i ⟨hp', hw'⟩ {q a b t} hq hab ↦ (hbd hp'.1 hp'.2 hw'.1 hw'.2.1 hw'.2.2).2 hq hab)

/-- **Direct Theorem 7 (`TQHD`) for Lax 2-shocks (`s > 0`), midpoint normalization**: for every
`ε, δ > 0`, there is a unique midpoint-normalized QHD traveling wave `(ρ, j)`, satisfying uniform
pointwise and `L^q_loc` exponential bounds with rate `min (2 s ε / δ) (1 / (2 s ε))` and strong
pointwise (`x ≠ s t`) and `L^q_loc` convergence as `ε, δ → 0` with `δ = o(ε)`. -/
theorem qhd_twoShock_midpoint_convergence {p : ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ioi 0)) (hgn : HasEulerGenuineNonlinearity p)
    {ρₗ uₗ ρᵣ uᵣ s : ℝ} (hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s)
    (hL : IsEulerLaxTwoShock p ρₗ uₗ ρᵣ uᵣ s) (hs : 0 < s) :
    ∃ C_ρ C_j C_u kₗ kᵣ : ℝ, 0 < C_ρ ∧ 0 < C_j ∧ 0 < C_u ∧ 0 < kₗ ∧ 0 < kᵣ ∧
      (∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
        ∃ ρ j : ℝ → ℝ, IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ j ∧
          ρ 0 = Real.sqrt (ρₗ * ρᵣ) ∧ (∀ τ ≤ 0, Real.sqrt (ρₗ * ρᵣ) ≤ ρ τ) ∧
          (∀ τ ≤ 0, deriv ρ τ < 0) ∧
          (∀ ρ' j' : ℝ → ℝ, IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ' j' →
            ρ' 0 = Real.sqrt (ρₗ * ρᵣ) → (∀ τ ≤ 0, deriv ρ' τ < 0) → ρ' = ρ ∧ j' = j)) ∧
      (∀ {ε δ : ℝ} {ρ j : ℝ → ℝ}, 0 < ε → 0 < δ →
        IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ j →
        ρ 0 = Real.sqrt (ρₗ * ρᵣ) → (∀ τ ≤ 0, deriv ρ τ < 0) →
        let R_md := min (2 * s * (ε / δ)) (1 / (2 * s * ε))
        (∀ x t : ℝ,
          |ρ ((x - s * t) / Real.sqrt δ) - elShockWave ρₗ ρᵣ s x t| ≤
            (if x < s * t then C_ρ * Real.exp (kₗ * R_md * (x - s * t))
            else C_ρ * Real.exp (-kᵣ * R_md * (x - s * t))) ∧
          |j ((x - s * t) / Real.sqrt δ) - elShockWave (ρₗ * uₗ) (ρᵣ * uᵣ) s x t| ≤
            (if x < s * t then C_j * Real.exp (kₗ * R_md * (x - s * t))
            else C_j * Real.exp (-kᵣ * R_md * (x - s * t))) ∧
          |j ((x - s * t) / Real.sqrt δ) / ρ ((x - s * t) / Real.sqrt δ) -
              elShockWave uₗ uᵣ s x t| ≤
            (if x < s * t then C_u * Real.exp (kₗ * R_md * (x - s * t))
            else C_u * Real.exp (-kᵣ * R_md * (x - s * t)))) ∧
        (∀ {q a b t : ℝ}, 1 ≤ q → a ≤ b →
          (∫ x in a..b, |ρ ((x - s * t) / Real.sqrt δ) - elShockWave ρₗ ρᵣ s x t| ^ q ≤
            C_ρ ^ q * (1 / (q * kₗ * R_md) + 1 / (q * kᵣ * R_md))) ∧
          (∫ x in a..b, |j ((x - s * t) / Real.sqrt δ) -
              elShockWave (ρₗ * uₗ) (ρᵣ * uᵣ) s x t| ^ q ≤
            C_j ^ q * (1 / (q * kₗ * R_md) + 1 / (q * kᵣ * R_md))) ∧
          (∫ x in a..b, |j ((x - s * t) / Real.sqrt δ) / ρ ((x - s * t) / Real.sqrt δ) -
              elShockWave uₗ uᵣ s x t| ^ q ≤
            C_u ^ q * (1 / (q * kₗ * R_md) + 1 / (q * kᵣ * R_md))))) ∧
      (∀ {l : Filter (ℝ × ℝ)} {ρ j : ℝ × ℝ → ℝ → ℝ},
        (∀ᶠ z in l, 0 < z.1 ∧ 0 < z.2 ∧
          IsQHDTravelingWave p z.1 z.2 s ρₗ uₗ ρᵣ uᵣ (ρ z) (j z) ∧
          ρ z 0 = Real.sqrt (ρₗ * ρᵣ) ∧ (∀ τ ≤ 0, deriv (ρ z) τ < 0)) →
        Tendsto Prod.fst l (𝓝 0) → Tendsto (fun z : ℝ × ℝ ↦ z.2 / z.1) l (𝓝 0) →
        (∀ {x t : ℝ}, x ≠ s * t →
          Tendsto (fun z ↦ ρ z ((x - s * t) / Real.sqrt z.2))
            l (𝓝 (elShockWave ρₗ ρᵣ s x t)) ∧
          Tendsto (fun z ↦ j z ((x - s * t) / Real.sqrt z.2))
            l (𝓝 (elShockWave (ρₗ * uₗ) (ρᵣ * uᵣ) s x t)) ∧
          Tendsto (fun z ↦ j z ((x - s * t) / Real.sqrt z.2) /
              ρ z ((x - s * t) / Real.sqrt z.2))
            l (𝓝 (elShockWave uₗ uᵣ s x t))) ∧
        (∀ {q a b t : ℝ}, 1 ≤ q → a ≤ b →
          Tendsto (fun z ↦ ∫ x in a..b,
              |ρ z ((x - s * t) / Real.sqrt z.2) - elShockWave ρₗ ρᵣ s x t| ^ q) l (𝓝 0) ∧
          Tendsto (fun z ↦ ∫ x in a..b,
              |j z ((x - s * t) / Real.sqrt z.2) -
                elShockWave (ρₗ * uₗ) (ρᵣ * uᵣ) s x t| ^ q) l (𝓝 0) ∧
          Tendsto (fun z ↦ ∫ x in a..b,
              |j z ((x - s * t) / Real.sqrt z.2) / ρ z ((x - s * t) / Real.sqrt z.2) -
                elShockWave uₗ uᵣ s x t| ^ q) l (𝓝 0))) := by
  obtain ⟨C_ρ, C_j, C_u, kₗ, kᵣ, hCρ, hCj, hCu, hkₗ, hkᵣ, hex, hbd⟩ :=
    qhd_twoShock_midpoint_bounds_core hp hgn hrh hL hs
  refine ⟨C_ρ, C_j, C_u, kₗ, kᵣ, hCρ, hCj, hCu, hkₗ, hkᵣ, hex, hbd,
    fun {l ρ j} hev hε hδ ↦ qhd_twoShock_midpoint_tendsto hp hgn hrh hL hs
      (hev.mono fun _ h ↦ ⟨h.1, h.2.1⟩) (hev.mono fun _ h ↦ h.2.2) hε hδ⟩

private lemma qhd_twoShock_firstMax_log_props {p : ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ioi 0)) (hgn : HasEulerGenuineNonlinearity p)
    {ρₗ uₗ ρᵣ uᵣ s x_s ε δ : ℝ} (hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s)
    (hL : IsEulerLaxTwoShock p ρₗ uₗ ρᵣ uᵣ s) (hs : 0 < s) (hε : 0 < ε) (hδ : 0 < δ)
    (hB : HasReflectedBistableForceHyp (qhdLogForce p ρₗ (eulerMassFlux ρₗ uₗ s))
      x_s (Real.log ρᵣ) (Real.log ρₗ))
    {ρ j : ℝ → ℝ} (htw : IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ j)
    (hd0 : deriv ρ 0 = 0) (hρ0 : ρ 0 < ρᵣ) (hd_neg : ∀ τ < 0, deriv ρ τ < 0) :
    (∀ τ, 0 < ρ τ) ∧ Continuous ρ ∧ (∀ τ, j τ = s * ρ τ + eulerMassFlux ρₗ uₗ s) ∧
      ODE.IsDampedSecondOrderSolution (qhdLogForce p ρₗ (eulerMassFlux ρₗ uₗ s))
        (2 * s * ε / Real.sqrt δ) (fun τ ↦ Real.log (ρ τ)) ∧
      (∀ τ, Real.log (ρ τ) ∈ Set.Ioo x_s (Real.log ρₗ)) ∧
      Tendsto (fun τ ↦ Real.log (ρ τ)) atBot (𝓝 (Real.log ρₗ)) ∧
      Tendsto (fun τ ↦ Real.log (ρ τ)) atTop (𝓝 (Real.log ρᵣ)) ∧
      deriv (fun τ ↦ Real.log (ρ τ)) 0 = 0 ∧
      Real.log (ρ 0) ∈ Set.Ioo x_s (Real.log ρᵣ) ∧
      (∀ τ < 0, deriv (fun z ↦ Real.log (ρ z)) τ < 0) := by
  obtain ⟨hpos, hρ_diff, hj_eq, hX_ode, hX_bot, hX_top, hdX⟩ :=
    qhd_tw_log_deriv_data hp hε hδ htw
  have hX_Ioo := qhd_twoShock_log_mem_Ioo hp hgn hrh hL hs hε hδ hB htw
  exact ⟨hpos, hρ_diff.continuous, hj_eq, hX_ode, hX_Ioo, hX_bot, hX_top,
    by rw [hdX 0, hd0, zero_div], ⟨(hX_Ioo 0).1, Real.log_lt_log (hpos 0) hρ0⟩,
    fun τ hτ ↦ by rw [hdX τ]; exact div_neg_of_neg_of_pos (hd_neg τ hτ) (hpos τ)⟩

private lemma qhd_twoShock_firstMax_bounds_core {p : ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ioi 0)) (hgn : HasEulerGenuineNonlinearity p)
    {ρₗ uₗ ρᵣ uᵣ s : ℝ} (hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s)
    (hL : IsEulerLaxTwoShock p ρₗ uₗ ρᵣ uᵣ s) (hs : 0 < s) :
    ∃ c₀ C_ρ C_j C_u kₗ kᵣ : ℝ, 0 < c₀ ∧ 0 < C_ρ ∧ 0 < C_j ∧ 0 < C_u ∧ 0 < kₗ ∧ 0 < kᵣ ∧
      (∀ {ε δ : ℝ}, 0 < ε → 0 < δ → 2 * s * ε / Real.sqrt δ < c₀ →
        ∃ ρ j : ℝ → ℝ, IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ j ∧
          deriv ρ 0 = 0 ∧ ρ 0 < ρᵣ ∧ (∀ τ < 0, deriv ρ τ < 0) ∧
          (∀ ρ' j' : ℝ → ℝ, IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ' j' →
            deriv ρ' 0 = 0 → ρ' 0 < ρᵣ → (∀ τ < 0, deriv ρ' τ < 0) → ρ' = ρ ∧ j' = j)) ∧
      (∀ {ε δ : ℝ} {ρ j : ℝ → ℝ}, 0 < ε → 0 < δ → 2 * s * ε / Real.sqrt δ < c₀ →
        IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ j →
        deriv ρ 0 = 0 → ρ 0 < ρᵣ → (∀ τ < 0, deriv ρ τ < 0) →
        let R_md := min (2 * s * (ε / δ)) (1 / (2 * s * ε))
        (∀ x t : ℝ,
          |ρ ((x - s * t) / Real.sqrt δ) - elShockWave ρₗ ρᵣ s x t| ≤
            (if x < s * t then C_ρ * Real.exp (kₗ * R_md * (x - s * t))
            else C_ρ * Real.exp (-kᵣ * R_md * (x - s * t))) ∧
          |j ((x - s * t) / Real.sqrt δ) - elShockWave (ρₗ * uₗ) (ρᵣ * uᵣ) s x t| ≤
            (if x < s * t then C_j * Real.exp (kₗ * R_md * (x - s * t))
            else C_j * Real.exp (-kᵣ * R_md * (x - s * t))) ∧
          |j ((x - s * t) / Real.sqrt δ) / ρ ((x - s * t) / Real.sqrt δ) -
              elShockWave uₗ uᵣ s x t| ≤
            (if x < s * t then C_u * Real.exp (kₗ * R_md * (x - s * t))
            else C_u * Real.exp (-kᵣ * R_md * (x - s * t)))) ∧
        (∀ {q a b t : ℝ}, 1 ≤ q → a ≤ b →
          (∫ x in a..b, |ρ ((x - s * t) / Real.sqrt δ) - elShockWave ρₗ ρᵣ s x t| ^ q ≤
            C_ρ ^ q * (1 / (q * kₗ * R_md) + 1 / (q * kᵣ * R_md))) ∧
          (∫ x in a..b, |j ((x - s * t) / Real.sqrt δ) -
              elShockWave (ρₗ * uₗ) (ρᵣ * uᵣ) s x t| ^ q ≤
            C_j ^ q * (1 / (q * kₗ * R_md) + 1 / (q * kᵣ * R_md))) ∧
          (∫ x in a..b, |j ((x - s * t) / Real.sqrt δ) / ρ ((x - s * t) / Real.sqrt δ) -
              elShockWave uₗ uᵣ s x t| ^ q ≤
            C_u ^ q * (1 / (q * kₗ * R_md) + 1 / (q * kᵣ * R_md))))) := by
  rcases isEulerRankineHugoniot_iff.mp hrh with ⟨hρₗ, hρᵣ, _⟩
  have hcons := (euler_lax_twoShock_consequences hp hgn hrh).2 hL
  have hρ_lt : ρᵣ < ρₗ := hcons.2.2.2.1
  have hm_neg : eulerMassFlux ρₗ uₗ s < 0 := hcons.2.2.2.2.1
  let m := eulerMassFlux ρₗ uₗ s
  obtain ⟨⟨x_s, ⟨hx_s_lt, hB⟩, _⟩, _⟩ := exists_qhd_twoShock_reflectedBistable hp hgn hrh hL
  have hψ_cd1 : ContDiff ℝ 1 (qhdLogForce p ρₗ m) :=
    (contDiff_qhdLogForce_local hp ρₗ m).of_le (by norm_num)
  obtain ⟨c₀, hc₀, C_X, kₗ_X, kᵣ_X, hCX, hkₗ_X, hkᵣ_X, henv⟩ :=
    reflected_bistable_firstMin_uniform_envelope isOpen_univ (subset_univ _) hψ_cd1.contDiffOn hB
  have hc₀_pos : 0 < c₀ := hc₀.1
  let C_ρ := ρₗ * C_X
  let C_j := |s| * C_ρ
  let C_u := |m| * (Real.exp x_s)⁻¹ ^ 2 * C_ρ
  let kₗ := kₗ_X / c₀
  let kᵣ := kᵣ_X
  have hCρ : 0 < C_ρ := mul_pos hρₗ hCX
  have hCj : 0 < C_j := mul_pos (abs_pos.mpr hs.ne') hCρ
  have hCu : 0 < C_u := mul_pos (mul_pos (abs_pos.mpr hm_neg.ne) (by positivity)) hCρ
  have hkₗ : 0 < kₗ := div_pos hkₗ_X hc₀_pos
  refine ⟨c₀, C_ρ, C_j, C_u, kₗ, kᵣ, hc₀_pos, hCρ, hCj, hCu, hkₗ, hkᵣ_X,
    fun {ε δ} hε hδ hc_lt ↦ ?_, fun {ε δ ρ j} hε hδ hc_lt htw hd0 hρ0 hd_neg ↦ ?_⟩
  · let c := 2 * s * ε / Real.sqrt δ
    have hc_mem : c ∈ Ioo 0 (bistableCritDamping (fun z ↦ -(qhdLogForce p ρₗ m) (-z))
        (-Real.log ρᵣ)) := ⟨by positivity, hc_lt.trans hc₀.2⟩
    obtain ⟨X, ⟨hX_ode, hX_Ioo, hX_bot, hX_top, hdX0, hX0, hdX_neg⟩, hX_uniq⟩ :=
      exists_unique_firstMin_reflected_bistable_heteroclinic
        isOpen_univ (subset_univ _) hψ_cd1.contDiffOn hB hc_mem
    obtain ⟨hdx_bot, hdx_top⟩ :=
      reflected_heteroclinic_deriv_tendsto hψ_cd1 hB hc_mem.1 hX_ode hX_Ioo hX_bot hX_top
    obtain ⟨htw, hdρ_eq⟩ := isQHDTravelingWave_of_logODE_sol hp hrh hε hδ
      hX_ode hX_bot hX_top hdx_bot hdx_top
    refine ⟨_, _, htw, by rw [hdρ_eq 0, hdX0, mul_zero],
      by rw [← Real.exp_log hρᵣ]; exact Real.exp_lt_exp.mpr hX0.2,
      fun τ hτ ↦ by rw [hdρ_eq τ]; exact mul_neg_of_pos_of_neg (Real.exp_pos _) (hdX_neg τ hτ),
      fun ρ' j' htw' hd'0 hρ'0 hd'neg ↦ ?_⟩
    obtain ⟨hpos', _, hj'eq, hX'ode, hX'Ioo, hX'bot, hX'top, hdX'0, hX'0, hdX'neg⟩ :=
      qhd_twoShock_firstMax_log_props hp hgn hrh hL hs hε hδ hB htw' hd'0 hρ'0 hd'neg
    exact qhd_tw_eq_of_log_eq hpos' hj'eq (hX_uniq _
      ⟨hX'ode, hX'Ioo, hX'bot, hX'top, hdX'0, hX'0, hdX'neg⟩)
  · obtain ⟨hpos, hρ_cont, hj_eq, hX_ode, hX_Ioo, hX_bot, hX_top, hdX0, hX0, hdX_neg⟩ :=
      qhd_twoShock_firstMax_log_props hp hgn hrh hL hs hε hδ hB htw hd0 hρ0 hd_neg
    let c := 2 * s * ε / Real.sqrt δ
    have hc_pos : 0 < c := by positivity
    obtain ⟨hl, hr⟩ := henv ⟨hc_pos, hc_lt⟩ hX_ode hX_Ioo hX_bot hX_top hdX0 hX0 hdX_neg
    let R_md := min (2 * s * (ε / δ)) (1 / (2 * s * ε))
    have hR_pos : 0 < R_md := lt_min (by positivity) (by positivity)
    have hr_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
    have hc_div_r : 2 * s * (ε / δ) = c / Real.sqrt δ := by
      dsimp [c]; field_simp [hr_pos.ne']; rw [Real.sq_sqrt hδ.le]
    have hrate_l : kₗ * R_md ≤ kₗ_X / Real.sqrt δ := by
      have h1 : R_md ≤ c₀ / Real.sqrt δ := (min_le_left _ _).trans
        (by rw [hc_div_r]; exact div_le_div_of_nonneg_right hc_lt.le hr_pos.le)
      calc kₗ * R_md ≤ (kₗ_X / c₀) * (c₀ / Real.sqrt δ) := mul_le_mul_of_nonneg_left h1 hkₗ.le
        _ = kₗ_X / Real.sqrt δ := by field_simp [hc₀_pos.ne']
    have hrate_r : kᵣ * R_md ≤ (kᵣ_X * c) / Real.sqrt δ := by
      have h1 : R_md ≤ c / Real.sqrt δ := (min_le_left _ _).trans_eq hc_div_r
      calc kᵣ * R_md ≤ kᵣ_X * (c / Real.sqrt δ) := mul_le_mul_of_nonneg_left h1 hkᵣ_X.le
        _ = (kᵣ_X * c) / Real.sqrt δ := by ring
    have hbd := qhd_envelope_to_shock_bounds hrh hpos hρ_cont hj_eq
      (hx_s_lt.le.trans (Real.log_lt_log hρᵣ hρ_lt).le) le_rfl hx_s_lt.le
      (Real.log_lt_log hρᵣ hρ_lt).le (fun τ ↦ Set.Ioo_subset_Icc_self (hX_Ioo τ))
      hδ hCX.le hkₗ hkᵣ_X hR_pos hrate_l hrate_r
      (fun τ hτ ↦ (hl τ hτ).2) (fun τ hτ ↦ by simpa only [neg_mul] using hr τ hτ)
    simpa only [C_ρ, C_j, C_u, m, Real.exp_log hρₗ] using hbd

/-- **Filter-polymorphic strong `δ = o(ε)` convergence** for `firstMin`-normalized QHD 2-shock
traveling waves (`s > 0`, `ε = o(√δ)` and `δ = o(ε)`). -/
theorem qhd_twoShock_firstMax_tendsto {ι : Type*} {l : Filter ι} {p : ℝ → ℝ}
    {ρₗ uₗ ρᵣ uᵣ s : ℝ} {ε δ : ι → ℝ} {ρ j : ι → ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ioi 0)) (hgn : HasEulerGenuineNonlinearity p)
    (hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s)
    (hL : IsEulerLaxTwoShock p ρₗ uₗ ρᵣ uᵣ s) (hs : 0 < s)
    (hpos : ∀ᶠ i in l, 0 < ε i ∧ 0 < δ i)
    (hw : ∀ᶠ i in l, IsQHDTravelingWave p (ε i) (δ i) s ρₗ uₗ ρᵣ uᵣ (ρ i) (j i) ∧
      deriv (ρ i) 0 = 0 ∧ ρ i 0 < ρᵣ ∧ (∀ τ < 0, deriv (ρ i) τ < 0))
    (hε_lim : Tendsto ε l (𝓝 0)) (hδ_o : Tendsto (fun i ↦ δ i / ε i) l (𝓝 0))
    (hweak : Tendsto (fun i ↦ ε i / Real.sqrt (δ i)) l (𝓝 0)) :
    (∀ {x t : ℝ}, x ≠ s * t →
      Tendsto (fun i ↦ ρ i ((x - s * t) / Real.sqrt (δ i))) l
        (𝓝 (elShockWave ρₗ ρᵣ s x t)) ∧
      Tendsto (fun i ↦ j i ((x - s * t) / Real.sqrt (δ i))) l
        (𝓝 (elShockWave (ρₗ * uₗ) (ρᵣ * uᵣ) s x t)) ∧
      Tendsto (fun i ↦ j i ((x - s * t) / Real.sqrt (δ i)) /
          ρ i ((x - s * t) / Real.sqrt (δ i))) l
        (𝓝 (elShockWave uₗ uᵣ s x t))) ∧
    (∀ {q a b t : ℝ}, 1 ≤ q → a ≤ b →
      Tendsto (fun i ↦ ∫ x in a..b,
          |ρ i ((x - s * t) / Real.sqrt (δ i)) - elShockWave ρₗ ρᵣ s x t| ^ q) l (𝓝 0) ∧
      Tendsto (fun i ↦ ∫ x in a..b,
          |j i ((x - s * t) / Real.sqrt (δ i)) -
            elShockWave (ρₗ * uₗ) (ρᵣ * uᵣ) s x t| ^ q) l (𝓝 0) ∧
      Tendsto (fun i ↦ ∫ x in a..b,
          |j i ((x - s * t) / Real.sqrt (δ i)) /
              ρ i ((x - s * t) / Real.sqrt (δ i)) - elShockWave uₗ uᵣ s x t| ^ q)
        l (𝓝 0)) := by
  obtain ⟨c₀, _, _, _, kₗ, kᵣ, hc₀, _, _, _, hkₗ, hkᵣ, _, hbd⟩ :=
    qhd_twoShock_firstMax_bounds_core hp hgn hrh hL hs
  have hc_lt : ∀ᶠ i in l, 2 * s * ε i / Real.sqrt (δ i) < c₀ := by
    have hlim : Tendsto (fun i ↦ 2 * s * (ε i / Real.sqrt (δ i))) l (𝓝 0) := by
      simpa using hweak.const_mul (2 * s)
    exact (hlim.eventually (Iio_mem_nhds hc₀)).mono fun i hi ↦ by
      simpa [mul_div_assoc] using hi
  let R : ι → ℝ := fun i ↦ min (2 * s * (ε i / δ i)) (1 / (2 * s * ε i))
  have hR_top : Tendsto R l atTop :=
    tendsto_qhd_moderate_rate_atTop (by positivity : 0 < 2 * s) hpos hε_lim hδ_o
  have hev := (hpos.and hc_lt).and hw
  exact qhd_asymptotic_triple_convergence_of_rate hkₗ hkᵣ hR_top
    (hev.mono fun i ⟨⟨hp', hc'⟩, hw'⟩ ↦
      (hbd hp'.1 hp'.2 hc' hw'.1 hw'.2.1 hw'.2.2.1 hw'.2.2.2).1)
    (hev.mono fun i ⟨⟨hp', hc'⟩, hw'⟩ {q a b t} hq hab ↦
      (hbd hp'.1 hp'.2 hc' hw'.1 hw'.2.1 hw'.2.2.1 hw'.2.2.2).2 hq hab)

/-- **Direct Theorem 7 (`TQHD`) for Lax 2-shocks (`s > 0`), `firstMin` normalization**: for
`0 < 2 s ε / √δ < c₀`, there is a unique first-minimum-normalized QHD traveling wave `(ρ, j)`,
satisfying uniform pointwise and `L^q_loc` exponential bounds with rate
`min (2 s ε / δ) (1 / (2 s ε))` and strong convergence as `ε, δ → 0` with `δ = o(ε)`. -/
theorem qhd_twoShock_firstMax_convergence {p : ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ioi 0)) (hgn : HasEulerGenuineNonlinearity p)
    {ρₗ uₗ ρᵣ uᵣ s : ℝ} (hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s)
    (hL : IsEulerLaxTwoShock p ρₗ uₗ ρᵣ uᵣ s) (hs : 0 < s) :
    ∃ c₀ C_ρ C_j C_u kₗ kᵣ : ℝ, 0 < c₀ ∧ 0 < C_ρ ∧ 0 < C_j ∧ 0 < C_u ∧ 0 < kₗ ∧ 0 < kᵣ ∧
      (∀ {ε δ : ℝ}, 0 < ε → 0 < δ → 2 * s * ε / Real.sqrt δ < c₀ →
        ∃ ρ j : ℝ → ℝ, IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ j ∧
          deriv ρ 0 = 0 ∧ ρ 0 < ρᵣ ∧ (∀ τ < 0, deriv ρ τ < 0) ∧
          (∀ ρ' j' : ℝ → ℝ, IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ' j' →
            deriv ρ' 0 = 0 → ρ' 0 < ρᵣ → (∀ τ < 0, deriv ρ' τ < 0) → ρ' = ρ ∧ j' = j)) ∧
      (∀ {ε δ : ℝ} {ρ j : ℝ → ℝ}, 0 < ε → 0 < δ → 2 * s * ε / Real.sqrt δ < c₀ →
        IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ j →
        deriv ρ 0 = 0 → ρ 0 < ρᵣ → (∀ τ < 0, deriv ρ τ < 0) →
        let R_md := min (2 * s * (ε / δ)) (1 / (2 * s * ε))
        (∀ x t : ℝ,
          |ρ ((x - s * t) / Real.sqrt δ) - elShockWave ρₗ ρᵣ s x t| ≤
            (if x < s * t then C_ρ * Real.exp (kₗ * R_md * (x - s * t))
            else C_ρ * Real.exp (-kᵣ * R_md * (x - s * t))) ∧
          |j ((x - s * t) / Real.sqrt δ) - elShockWave (ρₗ * uₗ) (ρᵣ * uᵣ) s x t| ≤
            (if x < s * t then C_j * Real.exp (kₗ * R_md * (x - s * t))
            else C_j * Real.exp (-kᵣ * R_md * (x - s * t))) ∧
          |j ((x - s * t) / Real.sqrt δ) / ρ ((x - s * t) / Real.sqrt δ) -
              elShockWave uₗ uᵣ s x t| ≤
            (if x < s * t then C_u * Real.exp (kₗ * R_md * (x - s * t))
            else C_u * Real.exp (-kᵣ * R_md * (x - s * t)))) ∧
        (∀ {q a b t : ℝ}, 1 ≤ q → a ≤ b →
          (∫ x in a..b, |ρ ((x - s * t) / Real.sqrt δ) - elShockWave ρₗ ρᵣ s x t| ^ q ≤
            C_ρ ^ q * (1 / (q * kₗ * R_md) + 1 / (q * kᵣ * R_md))) ∧
          (∫ x in a..b, |j ((x - s * t) / Real.sqrt δ) -
              elShockWave (ρₗ * uₗ) (ρᵣ * uᵣ) s x t| ^ q ≤
            C_j ^ q * (1 / (q * kₗ * R_md) + 1 / (q * kᵣ * R_md))) ∧
          (∫ x in a..b, |j ((x - s * t) / Real.sqrt δ) / ρ ((x - s * t) / Real.sqrt δ) -
              elShockWave uₗ uᵣ s x t| ^ q ≤
            C_u ^ q * (1 / (q * kₗ * R_md) + 1 / (q * kᵣ * R_md))))) ∧
      (∀ {l : Filter (ℝ × ℝ)} {ρ j : ℝ × ℝ → ℝ → ℝ},
        (∀ᶠ z in l, 0 < z.1 ∧ 0 < z.2 ∧ 2 * s * z.1 / Real.sqrt z.2 < c₀ ∧
          IsQHDTravelingWave p z.1 z.2 s ρₗ uₗ ρᵣ uᵣ (ρ z) (j z) ∧
          deriv (ρ z) 0 = 0 ∧ ρ z 0 < ρᵣ ∧ (∀ τ < 0, deriv (ρ z) τ < 0)) →
        Tendsto Prod.fst l (𝓝 0) → Tendsto (fun z : ℝ × ℝ ↦ z.2 / z.1) l (𝓝 0) →
        (∀ {x t : ℝ}, x ≠ s * t →
          Tendsto (fun z ↦ ρ z ((x - s * t) / Real.sqrt z.2))
            l (𝓝 (elShockWave ρₗ ρᵣ s x t)) ∧
          Tendsto (fun z ↦ j z ((x - s * t) / Real.sqrt z.2))
            l (𝓝 (elShockWave (ρₗ * uₗ) (ρᵣ * uᵣ) s x t)) ∧
          Tendsto (fun z ↦ j z ((x - s * t) / Real.sqrt z.2) /
              ρ z ((x - s * t) / Real.sqrt z.2))
            l (𝓝 (elShockWave uₗ uᵣ s x t))) ∧
        (∀ {q a b t : ℝ}, 1 ≤ q → a ≤ b →
          Tendsto (fun z ↦ ∫ x in a..b,
              |ρ z ((x - s * t) / Real.sqrt z.2) - elShockWave ρₗ ρᵣ s x t| ^ q) l (𝓝 0) ∧
          Tendsto (fun z ↦ ∫ x in a..b,
              |j z ((x - s * t) / Real.sqrt z.2) -
                elShockWave (ρₗ * uₗ) (ρᵣ * uᵣ) s x t| ^ q) l (𝓝 0) ∧
          Tendsto (fun z ↦ ∫ x in a..b,
              |j z ((x - s * t) / Real.sqrt z.2) / ρ z ((x - s * t) / Real.sqrt z.2) -
                elShockWave uₗ uᵣ s x t| ^ q) l (𝓝 0))) := by
  obtain ⟨c₀, C_ρ, C_j, C_u, kₗ, kᵣ, hc₀, hCρ, hCj, hCu, hkₗ, hkᵣ, hex, hbd⟩ :=
    qhd_twoShock_firstMax_bounds_core hp hgn hrh hL hs
  refine ⟨c₀, C_ρ, C_j, C_u, kₗ, kᵣ, hc₀, hCρ, hCj, hCu, hkₗ, hkᵣ, hex, hbd,
    fun {l ρ j} hev hε hδ ↦ ?_⟩
  let R : ℝ × ℝ → ℝ := fun z ↦ min (2 * s * (z.1 / z.2)) (1 / (2 * s * z.1))
  have hR_top : Tendsto R l atTop :=
    tendsto_qhd_moderate_rate_atTop (by positivity : 0 < 2 * s)
      (hev.mono fun _ h ↦ ⟨h.1, h.2.1⟩) hε hδ
  exact qhd_asymptotic_triple_convergence_of_rate hkₗ hkᵣ hR_top
    (hev.mono fun z h ↦
      (hbd h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2).1)
    (hev.mono fun z h {q a b t} hq hab ↦
      (hbd h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2).2 hq hab)

end DirectTwoShockConvergence

/-! ### 3. Direct Lax 1-Shock QHD Convergence (`s < 0`) -/

section DirectOneShockConvergence

private lemma qhd_oneShock_midpoint_log_props {p : ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ioi 0)) (hgn : HasEulerGenuineNonlinearity p)
    {ρₗ uₗ ρᵣ uᵣ s x_s ε δ : ℝ} (hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s)
    (hL : IsEulerLaxOneShock p ρₗ uₗ ρᵣ uᵣ s) (hs : s < 0) (hε : 0 < ε) (hδ : 0 < δ)
    (hB : HasReflectedBistableForceHyp (qhdLogForce p ρₗ (eulerMassFlux ρₗ uₗ s))
      x_s (Real.log ρₗ) (Real.log ρᵣ))
    {ρ j : ℝ → ℝ} (htw : IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ j)
    (hρ0 : ρ 0 = Real.sqrt (ρₗ * ρᵣ)) (hdρ_pos : ∀ τ ≥ 0, 0 < deriv ρ τ) :
    (∀ τ, 0 < ρ τ) ∧ Continuous ρ ∧ (∀ τ, j τ = s * ρ τ + eulerMassFlux ρₗ uₗ s) ∧
      ODE.IsDampedSecondOrderSolution (qhdLogForce p ρₗ (eulerMassFlux ρₗ uₗ s))
        (-(2 * (-s) * ε / Real.sqrt δ)) (fun τ ↦ Real.log (ρ τ)) ∧
      (∀ τ, Real.log (ρ τ) ∈ Set.Ioo x_s (Real.log ρᵣ)) ∧
      Tendsto (fun τ ↦ Real.log (ρ τ)) atBot (𝓝 (Real.log ρₗ)) ∧
      Tendsto (fun τ ↦ Real.log (ρ τ)) atTop (𝓝 (Real.log ρᵣ)) ∧
      (fun τ ↦ Real.log (ρ τ)) 0 = (Real.log ρᵣ + Real.log ρₗ) / 2 ∧
      (∀ τ ≥ 0, (Real.log ρᵣ + Real.log ρₗ) / 2 ≤ Real.log (ρ τ)) ∧
      (∀ τ ≥ 0, 0 < deriv (fun z ↦ Real.log (ρ z)) τ) := by
  rcases isEulerRankineHugoniot_iff.mp hrh with ⟨hρₗ, hρᵣ, _⟩
  obtain ⟨hpos, hρ_diff, hj_eq, hX_ode, hX_bot, hX_top, hdX⟩ :=
    qhd_tw_log_deriv_data hp hε hδ htw
  have hX_Ioo := qhd_oneShock_log_mem_Ioo hp hgn hrh hL hs hε hδ hB htw
  have hX_ode_neg : ODE.IsDampedSecondOrderSolution (qhdLogForce p ρₗ (eulerMassFlux ρₗ uₗ s))
      (-(2 * (-s) * ε / Real.sqrt δ)) (fun τ ↦ Real.log (ρ τ)) := by
    rwa [show -(2 * (-s) * ε / Real.sqrt δ) = 2 * s * ε / Real.sqrt δ by ring]
  have hmono : StrictMonoOn ρ (Ici 0) := strictMonoOn_of_deriv_pos (convex_Ici 0)
    hρ_diff.continuous.continuousOn fun t ht ↦ hdρ_pos t (interior_subset ht)
  have hX_ge : ∀ τ ≥ 0, (Real.log ρᵣ + Real.log ρₗ) / 2 ≤ Real.log (ρ τ) := fun τ hτ ↦ by
    rw [add_comm, ← log_sqrt_mul_eq hρₗ hρᵣ, ← hρ0]
    exact Real.log_le_log (hpos 0) (hmono.monotoneOn le_rfl hτ hτ)
  have hX0 : (fun τ ↦ Real.log (ρ τ)) 0 = (Real.log ρᵣ + Real.log ρₗ) / 2 := by
    dsimp only; rw [hρ0, log_sqrt_mul_eq hρₗ hρᵣ, add_comm]
  have hdX_pos : ∀ τ ≥ 0, 0 < deriv (fun z ↦ Real.log (ρ z)) τ := fun τ hτ ↦ by
    rw [hdX τ]; exact div_pos (hdρ_pos τ hτ) (hpos τ)
  exact ⟨hpos, hρ_diff.continuous, hj_eq, hX_ode_neg, hX_Ioo, hX_bot, hX_top, hX0, hX_ge, hdX_pos⟩

private lemma qhd_oneShock_midpoint_bounds_core {p : ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ioi 0)) (hgn : HasEulerGenuineNonlinearity p)
    {ρₗ uₗ ρᵣ uᵣ s : ℝ} (hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s)
    (hL : IsEulerLaxOneShock p ρₗ uₗ ρᵣ uᵣ s) (hs : s < 0) :
    ∃ C_ρ C_j C_u kₗ kᵣ : ℝ, 0 < C_ρ ∧ 0 < C_j ∧ 0 < C_u ∧ 0 < kₗ ∧ 0 < kᵣ ∧
      (∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
        ∃ ρ j : ℝ → ℝ, IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ j ∧
          ρ 0 = Real.sqrt (ρₗ * ρᵣ) ∧ (∀ τ ≥ 0, Real.sqrt (ρₗ * ρᵣ) ≤ ρ τ) ∧
          (∀ τ ≥ 0, 0 < deriv ρ τ) ∧
          (∀ ρ' j' : ℝ → ℝ, IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ' j' →
            ρ' 0 = Real.sqrt (ρₗ * ρᵣ) → (∀ τ ≥ 0, 0 < deriv ρ' τ) → ρ' = ρ ∧ j' = j)) ∧
      (∀ {ε δ : ℝ} {ρ j : ℝ → ℝ}, 0 < ε → 0 < δ →
        IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ j →
        ρ 0 = Real.sqrt (ρₗ * ρᵣ) → (∀ τ ≥ 0, 0 < deriv ρ τ) →
        let R_md := min (2 * (-s) * (ε / δ)) (1 / (2 * (-s) * ε))
        (∀ x t : ℝ,
          |ρ ((x - s * t) / Real.sqrt δ) - elShockWave ρₗ ρᵣ s x t| ≤
            (if x < s * t then C_ρ * Real.exp (kₗ * R_md * (x - s * t))
            else C_ρ * Real.exp (-kᵣ * R_md * (x - s * t))) ∧
          |j ((x - s * t) / Real.sqrt δ) - elShockWave (ρₗ * uₗ) (ρᵣ * uᵣ) s x t| ≤
            (if x < s * t then C_j * Real.exp (kₗ * R_md * (x - s * t))
            else C_j * Real.exp (-kᵣ * R_md * (x - s * t))) ∧
          |j ((x - s * t) / Real.sqrt δ) / ρ ((x - s * t) / Real.sqrt δ) -
              elShockWave uₗ uᵣ s x t| ≤
            (if x < s * t then C_u * Real.exp (kₗ * R_md * (x - s * t))
            else C_u * Real.exp (-kᵣ * R_md * (x - s * t)))) ∧
        (∀ {q a b t : ℝ}, 1 ≤ q → a ≤ b →
          (∫ x in a..b, |ρ ((x - s * t) / Real.sqrt δ) - elShockWave ρₗ ρᵣ s x t| ^ q ≤
            C_ρ ^ q * (1 / (q * kₗ * R_md) + 1 / (q * kᵣ * R_md))) ∧
          (∫ x in a..b, |j ((x - s * t) / Real.sqrt δ) -
              elShockWave (ρₗ * uₗ) (ρᵣ * uᵣ) s x t| ^ q ≤
            C_j ^ q * (1 / (q * kₗ * R_md) + 1 / (q * kᵣ * R_md))) ∧
          (∫ x in a..b, |j ((x - s * t) / Real.sqrt δ) / ρ ((x - s * t) / Real.sqrt δ) -
              elShockWave uₗ uᵣ s x t| ^ q ≤
            C_u ^ q * (1 / (q * kₗ * R_md) + 1 / (q * kᵣ * R_md))))) := by
  rcases isEulerRankineHugoniot_iff.mp hrh with ⟨hρₗ, hρᵣ, _⟩
  have hcons := (euler_lax_oneShock_consequences hp hgn hrh).2 hL
  have hρ_lt : ρₗ < ρᵣ := hcons.2.2.2.1
  have hm_pos : 0 < eulerMassFlux ρₗ uₗ s := hcons.2.2.2.2.1
  let m := eulerMassFlux ρₗ uₗ s
  obtain ⟨⟨x_s, ⟨hx_s_lt, hB⟩, _⟩, _⟩ := exists_qhd_oneShock_reflectedBistable hp hgn hrh hL
  have hψ_cd1 : ContDiff ℝ 1 (qhdLogForce p ρₗ m) :=
    (contDiff_qhdLogForce_local hp ρₗ m).of_le (by norm_num)
  obtain ⟨C_X, k_top, k_bot, hCX, hk_top, hk_bot, henv⟩ :=
    reflected_bistable_rev_midpoint_uniform_envelope isOpen_univ (subset_univ _)
      hψ_cd1.contDiffOn hB
  let C_ρ := ρᵣ * C_X
  let C_j := |s| * C_ρ
  let C_u := |m| * (Real.exp x_s)⁻¹ ^ 2 * C_ρ
  have hCρ : 0 < C_ρ := mul_pos hρᵣ hCX
  have hCj : 0 < C_j := mul_pos (abs_pos.mpr hs.ne) hCρ
  have hCu : 0 < C_u := mul_pos (mul_pos (abs_pos.mpr hm_pos.ne') (by positivity)) hCρ
  have hns : 0 < -s := neg_pos.mpr hs
  refine ⟨C_ρ, C_j, C_u, k_bot, k_top, hCρ, hCj, hCu, hk_bot, hk_top,
    fun {ε δ} hε hδ ↦ ?_, fun {ε δ ρ j} hε hδ htw hρ0 hdρ_pos ↦ ?_⟩
  · let c := 2 * (-s) * ε / Real.sqrt δ
    have hc : 0 < c := by positivity
    obtain ⟨Y, ⟨hY_ode, hY_Ioo, hY_bot, hY_top, hY0, hY_ge, hdY_neg⟩, hY_uniq⟩ :=
      exists_unique_midpoint_reflected_bistable_heteroclinic
        isOpen_univ (subset_univ _) hψ_cd1.contDiffOn hB hc
    obtain ⟨hdy_bot, hdy_top⟩ :=
      reflected_heteroclinic_deriv_tendsto hψ_cd1 hB hc hY_ode hY_Ioo hY_bot hY_top
    let X : ℝ → ℝ := fun τ ↦ Y (-τ)
    have hX_ode : ODE.IsDampedSecondOrderSolution (qhdLogForce p ρₗ m)
        (2 * s * ε / Real.sqrt δ) X := by
      rw [show 2 * s * ε / Real.sqrt δ = -c by dsimp [c]; ring]
      exact isDampedSecondOrderSolution_rev_iff.mpr hY_ode
    have hdX_eq : deriv X = fun τ ↦ -deriv Y (-τ) := funext fun τ ↦
      congrFun (deriv_neg_time_eq hY_ode.differentiable) τ
    obtain ⟨htw, hdρ_eq⟩ := isQHDTravelingWave_of_logODE_sol hp hrh hε hδ hX_ode
      (hY_top.comp tendsto_neg_atBot_atTop) (hY_bot.comp tendsto_neg_atTop_atBot)
      (by rw [hdX_eq]; simpa using (hdy_top.comp tendsto_neg_atBot_atTop).neg)
      (by rw [hdX_eq]; simpa using (hdy_bot.comp tendsto_neg_atTop_atBot).neg)
    have hρ0_eq : (fun τ ↦ Real.exp (X τ)) 0 = Real.sqrt (ρₗ * ρᵣ) := by
      dsimp only [X]; rw [neg_zero, hY0, add_comm (Real.log ρᵣ), exp_log_midpoint_eq_sqrt hρₗ hρᵣ]
    refine ⟨_, _, htw, hρ0_eq,
      fun τ hτ ↦ by
        rw [← exp_log_midpoint_eq_sqrt hρₗ hρᵣ, add_comm (Real.log ρₗ)]
        exact Real.exp_le_exp.mpr (hY_ge (-τ) (neg_nonpos.mpr hτ)),
      fun τ hτ ↦ by
        rw [hdρ_eq τ, hdX_eq]
        exact mul_pos (Real.exp_pos _) (neg_pos.mpr (hdY_neg (-τ) (neg_nonpos.mpr hτ))),
      fun ρ' j' htw' hρ'0 hd' ↦ ?_⟩
    obtain ⟨hpos', _, hj'eq, hX'ode, hX'Ioo, hX'bot, hX'top, _, hY'ge_src, hdX'pos⟩ :=
      qhd_oneShock_midpoint_log_props hp hgn hrh hL hs hε hδ hB htw' hρ'0 hd'
    let Y' : ℝ → ℝ := fun τ ↦ Real.log (ρ' (-τ))
    have hY'rev : (fun τ ↦ Y' (-τ)) = fun τ ↦ Real.log (ρ' τ) :=
      funext fun τ ↦ by dsimp only [Y']; rw [neg_neg]
    have hY'ode : ODE.IsDampedSecondOrderSolution (qhdLogForce p ρₗ m) c Y' := by
      change ODE.IsDampedSecondOrderSolution (qhdLogForce p ρₗ (eulerMassFlux ρₗ uₗ s))
        (-(2 * (-s) * ε / Real.sqrt δ)) (fun τ ↦ Real.log (ρ' τ)) at hX'ode
      rw [← hY'rev] at hX'ode
      exact isDampedSecondOrderSolution_rev_iff.mp hX'ode
    have hdY' : deriv Y' = fun τ ↦ -deriv (fun t ↦ Real.log (ρ' t)) (-τ) :=
      deriv_neg_time_eq hX'ode.differentiable
    have hY'_eq : Y' = Y := hY_uniq Y' ⟨hY'ode, fun τ ↦ hX'Ioo (-τ),
      hX'top.comp tendsto_neg_atBot_atTop, hX'bot.comp tendsto_neg_atTop_atBot,
      by dsimp only [Y']; rw [neg_zero, hρ'0, log_sqrt_mul_eq hρₗ hρᵣ, add_comm],
      fun τ hτ ↦ hY'ge_src (-τ) (neg_nonneg.mpr hτ),
      fun τ hτ ↦ by
        rw [hdY']; dsimp only; exact neg_neg_of_pos (hdX'pos (-τ) (neg_nonneg.mpr hτ))⟩
    have hX'_eq : (fun τ ↦ Real.log (ρ' τ)) = X := funext fun τ ↦ by
      have h := congrFun hY'_eq (-τ)
      dsimp only [Y', X] at h ⊢
      rwa [neg_neg] at h
    exact qhd_tw_eq_of_log_eq hpos' hj'eq hX'_eq
  · obtain ⟨hpos, hρ_cont, hj_eq, hX_ode_neg, hX_Ioo, hX_bot, hX_top, hX0, hX_ge, hdX_pos⟩ :=
      qhd_oneShock_midpoint_log_props hp hgn hrh hL hs hε hδ hB htw hρ0 hdρ_pos
    let c := 2 * (-s) * ε / Real.sqrt δ
    have hc : 0 < c := by positivity
    obtain ⟨hl, hr⟩ := henv hc hX_ode_neg hX_Ioo hX_bot hX_top hX0 hX_ge hdX_pos
    obtain ⟨hR_pos, hrate_l, hrate_r⟩ :=
      moderate_dispersion_rate_ge (by positivity : 0 < 2 * (-s)) one_pos hk_top hk_bot hε hδ
    have hR_eq : min (2 * (-s) / 1 * (ε / δ)) (1 / (2 * (-s) * 1) * (1 / ε)) =
        min (2 * (-s) * (ε / δ)) (1 / (2 * (-s) * ε)) := by
      congr 1
      · ring
      · field_simp
    rw [hR_eq] at hR_pos
    rw [hR_eq, one_mul] at hrate_l hrate_r
    have hbd := qhd_envelope_to_shock_bounds hrh hpos hρ_cont hj_eq
      hx_s_lt.le (Real.log_lt_log hρₗ hρ_lt).le
      (hx_s_lt.le.trans (Real.log_lt_log hρₗ hρ_lt).le) le_rfl
      (fun τ ↦ Set.Ioo_subset_Icc_self (hX_Ioo τ))
      hδ hCX.le hk_bot hk_top hR_pos hrate_l hrate_r
      hl (fun τ hτ ↦ by simpa only [neg_mul] using (hr τ hτ).2)
    simpa only [C_ρ, C_j, C_u, m, Real.exp_log hρᵣ] using hbd

/-- **Filter-polymorphic strong `δ = o(ε)` convergence** for midpoint-normalized QHD 1-shock
traveling waves (`s < 0`). -/
theorem qhd_oneShock_midpoint_tendsto {ι : Type*} {l : Filter ι} {p : ℝ → ℝ}
    {ρₗ uₗ ρᵣ uᵣ s : ℝ} {ε δ : ι → ℝ} {ρ j : ι → ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ioi 0)) (hgn : HasEulerGenuineNonlinearity p)
    (hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s)
    (hL : IsEulerLaxOneShock p ρₗ uₗ ρᵣ uᵣ s) (hs : s < 0)
    (hpos : ∀ᶠ i in l, 0 < ε i ∧ 0 < δ i)
    (hw : ∀ᶠ i in l, IsQHDTravelingWave p (ε i) (δ i) s ρₗ uₗ ρᵣ uᵣ (ρ i) (j i) ∧
      ρ i 0 = Real.sqrt (ρₗ * ρᵣ) ∧ (∀ τ ≥ 0, 0 < deriv (ρ i) τ))
    (hε_lim : Tendsto ε l (𝓝 0)) (hδ_o : Tendsto (fun i ↦ δ i / ε i) l (𝓝 0)) :
    (∀ {x t : ℝ}, x ≠ s * t →
      Tendsto (fun i ↦ ρ i ((x - s * t) / Real.sqrt (δ i))) l
        (𝓝 (elShockWave ρₗ ρᵣ s x t)) ∧
      Tendsto (fun i ↦ j i ((x - s * t) / Real.sqrt (δ i))) l
        (𝓝 (elShockWave (ρₗ * uₗ) (ρᵣ * uᵣ) s x t)) ∧
      Tendsto (fun i ↦ j i ((x - s * t) / Real.sqrt (δ i)) /
          ρ i ((x - s * t) / Real.sqrt (δ i))) l
        (𝓝 (elShockWave uₗ uᵣ s x t))) ∧
    (∀ {q a b t : ℝ}, 1 ≤ q → a ≤ b →
      Tendsto (fun i ↦ ∫ x in a..b,
          |ρ i ((x - s * t) / Real.sqrt (δ i)) - elShockWave ρₗ ρᵣ s x t| ^ q) l (𝓝 0) ∧
      Tendsto (fun i ↦ ∫ x in a..b,
          |j i ((x - s * t) / Real.sqrt (δ i)) -
            elShockWave (ρₗ * uₗ) (ρᵣ * uᵣ) s x t| ^ q) l (𝓝 0) ∧
      Tendsto (fun i ↦ ∫ x in a..b,
          |j i ((x - s * t) / Real.sqrt (δ i)) /
              ρ i ((x - s * t) / Real.sqrt (δ i)) - elShockWave uₗ uᵣ s x t| ^ q)
        l (𝓝 0)) := by
  obtain ⟨_, _, _, kₗ, kᵣ, _, _, _, hkₗ, hkᵣ, _, hbd⟩ :=
    qhd_oneShock_midpoint_bounds_core hp hgn hrh hL hs
  have hns : 0 < -s := neg_pos.mpr hs
  let R : ι → ℝ := fun i ↦ min (2 * (-s) * (ε i / δ i)) (1 / (2 * (-s) * ε i))
  have hR_top : Tendsto R l atTop :=
    tendsto_qhd_moderate_rate_atTop (by positivity : 0 < 2 * (-s)) hpos hε_lim hδ_o
  have hev := hpos.and hw
  exact qhd_asymptotic_triple_convergence_of_rate hkₗ hkᵣ hR_top
    (hev.mono fun i ⟨hp', hw'⟩ ↦ (hbd hp'.1 hp'.2 hw'.1 hw'.2.1 hw'.2.2).1)
    (hev.mono fun i ⟨hp', hw'⟩ {q a b t} hq hab ↦ (hbd hp'.1 hp'.2 hw'.1 hw'.2.1 hw'.2.2).2 hq hab)

/-- **Direct Theorem 7 (`TQHD`) for Lax 1-shocks (`s < 0`), midpoint normalization**: for every
`ε, δ > 0`, there is a unique midpoint-normalized QHD traveling wave `(ρ, j)`, satisfying uniform
pointwise and `L^q_loc` exponential bounds with rate `min (2 (-s) ε / δ) (1 / (2 (-s) ε))` and
strong convergence as `ε, δ → 0` with `δ = o(ε)`. -/
theorem qhd_oneShock_midpoint_convergence {p : ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ioi 0)) (hgn : HasEulerGenuineNonlinearity p)
    {ρₗ uₗ ρᵣ uᵣ s : ℝ} (hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s)
    (hL : IsEulerLaxOneShock p ρₗ uₗ ρᵣ uᵣ s) (hs : s < 0) :
    ∃ C_ρ C_j C_u kₗ kᵣ : ℝ, 0 < C_ρ ∧ 0 < C_j ∧ 0 < C_u ∧ 0 < kₗ ∧ 0 < kᵣ ∧
      (∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
        ∃ ρ j : ℝ → ℝ, IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ j ∧
          ρ 0 = Real.sqrt (ρₗ * ρᵣ) ∧ (∀ τ ≥ 0, Real.sqrt (ρₗ * ρᵣ) ≤ ρ τ) ∧
          (∀ τ ≥ 0, 0 < deriv ρ τ) ∧
          (∀ ρ' j' : ℝ → ℝ, IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ' j' →
            ρ' 0 = Real.sqrt (ρₗ * ρᵣ) → (∀ τ ≥ 0, 0 < deriv ρ' τ) → ρ' = ρ ∧ j' = j)) ∧
      (∀ {ε δ : ℝ} {ρ j : ℝ → ℝ}, 0 < ε → 0 < δ →
        IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ j →
        ρ 0 = Real.sqrt (ρₗ * ρᵣ) → (∀ τ ≥ 0, 0 < deriv ρ τ) →
        let R_md := min (2 * (-s) * (ε / δ)) (1 / (2 * (-s) * ε))
        (∀ x t : ℝ,
          |ρ ((x - s * t) / Real.sqrt δ) - elShockWave ρₗ ρᵣ s x t| ≤
            (if x < s * t then C_ρ * Real.exp (kₗ * R_md * (x - s * t))
            else C_ρ * Real.exp (-kᵣ * R_md * (x - s * t))) ∧
          |j ((x - s * t) / Real.sqrt δ) - elShockWave (ρₗ * uₗ) (ρᵣ * uᵣ) s x t| ≤
            (if x < s * t then C_j * Real.exp (kₗ * R_md * (x - s * t))
            else C_j * Real.exp (-kᵣ * R_md * (x - s * t))) ∧
          |j ((x - s * t) / Real.sqrt δ) / ρ ((x - s * t) / Real.sqrt δ) -
              elShockWave uₗ uᵣ s x t| ≤
            (if x < s * t then C_u * Real.exp (kₗ * R_md * (x - s * t))
            else C_u * Real.exp (-kᵣ * R_md * (x - s * t)))) ∧
        (∀ {q a b t : ℝ}, 1 ≤ q → a ≤ b →
          (∫ x in a..b, |ρ ((x - s * t) / Real.sqrt δ) - elShockWave ρₗ ρᵣ s x t| ^ q ≤
            C_ρ ^ q * (1 / (q * kₗ * R_md) + 1 / (q * kᵣ * R_md))) ∧
          (∫ x in a..b, |j ((x - s * t) / Real.sqrt δ) -
              elShockWave (ρₗ * uₗ) (ρᵣ * uᵣ) s x t| ^ q ≤
            C_j ^ q * (1 / (q * kₗ * R_md) + 1 / (q * kᵣ * R_md))) ∧
          (∫ x in a..b, |j ((x - s * t) / Real.sqrt δ) / ρ ((x - s * t) / Real.sqrt δ) -
              elShockWave uₗ uᵣ s x t| ^ q ≤
            C_u ^ q * (1 / (q * kₗ * R_md) + 1 / (q * kᵣ * R_md))))) ∧
      (∀ {l : Filter (ℝ × ℝ)} {ρ j : ℝ × ℝ → ℝ → ℝ},
        (∀ᶠ z in l, 0 < z.1 ∧ 0 < z.2 ∧
          IsQHDTravelingWave p z.1 z.2 s ρₗ uₗ ρᵣ uᵣ (ρ z) (j z) ∧
          ρ z 0 = Real.sqrt (ρₗ * ρᵣ) ∧ (∀ τ ≥ 0, 0 < deriv (ρ z) τ)) →
        Tendsto Prod.fst l (𝓝 0) → Tendsto (fun z : ℝ × ℝ ↦ z.2 / z.1) l (𝓝 0) →
        (∀ {x t : ℝ}, x ≠ s * t →
          Tendsto (fun z ↦ ρ z ((x - s * t) / Real.sqrt z.2))
            l (𝓝 (elShockWave ρₗ ρᵣ s x t)) ∧
          Tendsto (fun z ↦ j z ((x - s * t) / Real.sqrt z.2))
            l (𝓝 (elShockWave (ρₗ * uₗ) (ρᵣ * uᵣ) s x t)) ∧
          Tendsto (fun z ↦ j z ((x - s * t) / Real.sqrt z.2) /
              ρ z ((x - s * t) / Real.sqrt z.2))
            l (𝓝 (elShockWave uₗ uᵣ s x t))) ∧
        (∀ {q a b t : ℝ}, 1 ≤ q → a ≤ b →
          Tendsto (fun z ↦ ∫ x in a..b,
              |ρ z ((x - s * t) / Real.sqrt z.2) - elShockWave ρₗ ρᵣ s x t| ^ q) l (𝓝 0) ∧
          Tendsto (fun z ↦ ∫ x in a..b,
              |j z ((x - s * t) / Real.sqrt z.2) -
                elShockWave (ρₗ * uₗ) (ρᵣ * uᵣ) s x t| ^ q) l (𝓝 0) ∧
          Tendsto (fun z ↦ ∫ x in a..b,
              |j z ((x - s * t) / Real.sqrt z.2) / ρ z ((x - s * t) / Real.sqrt z.2) -
                elShockWave uₗ uᵣ s x t| ^ q) l (𝓝 0))) := by
  obtain ⟨C_ρ, C_j, C_u, kₗ, kᵣ, hCρ, hCj, hCu, hkₗ, hkᵣ, hex, hbd⟩ :=
    qhd_oneShock_midpoint_bounds_core hp hgn hrh hL hs
  refine ⟨C_ρ, C_j, C_u, kₗ, kᵣ, hCρ, hCj, hCu, hkₗ, hkᵣ, hex, hbd,
    fun {l ρ j} hev hε hδ ↦ qhd_oneShock_midpoint_tendsto hp hgn hrh hL hs
      (hev.mono fun _ h ↦ ⟨h.1, h.2.1⟩) (hev.mono fun _ h ↦ h.2.2) hε hδ⟩

end DirectOneShockConvergence

end Papers.arxiv_2301_00197
