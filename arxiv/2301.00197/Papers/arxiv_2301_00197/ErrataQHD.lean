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

public import Papers.arxiv_2301_00197.QHDReduction

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Hydrodynamics Statement Discrepancy Counterexamples (`arXiv:2301.00197`)

This module formalizes disproofs and sharp repairs under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) for the mathematical discrepancies in Section 4 of
`mod-disp.tex` (see `Errata.lean` for Sections 2–3, items 1–7),
on genuine canonical carriers satisfying all standing and local hypotheses of the paper:

8. `erratum_euler_mass_flux_disproof` (Section 4.1, line 1290): `m = ρ u - s u` violates
   `[m] = 0` and `m [u] + [p] = 0` on the Figure 4 polytropic shock (`p(ρ) = ρ^{7/5}, ρ_- = 3/2,
   ρ_+ = 1`), whereas `eulerMassFlux` (`m = ρ (u - s)`) satisfies both identities.
9. `erratum_euler_lax_oneShock_disproof`, `erratum_euler_lax_twoShock_disproof` (Section 4.1,
   lines 1306, 1319): replacing `p'(ρ_-)` with `p'(ρ_+)` on the right-hand side of the Eulerian
   Lax 1-shock and 2-shock inequalities is refuted by smooth `C²` genuinely nonlinear `p(ρ) = ρ⁵`
   Rankine–Hugoniot Lax shocks.
10. `erratum_qhd_specVolForce_sign_disproof`, `erratum_qhd_specVolForce_fig4_disproof` (Section 4.3,
   line 1449): under `σ'' < 0`, `f(w) = 2 w (σ(w) - σ(w_-) - m² (w - w_-))` is strictly negative
   on `(0, w_-) ∪ (w_+, ∞)` (and vanishes at `w_±`), opposite to line 1449's `f(w) > 0`.
11. `erratum_qhd_galilean_coord_sign_disproof` (Section 4.3, line 1438): on every Figure 4 QHD
   traveling wave (`ε, δ > 0`) and boost `κ ≠ 0`, the literal transformation `x̂ = x - κ t,
   û = u + κ` violates the continuity equation (`∂_t ρ̂ + ∂_y ĵ ≠ 0`) and thus `IsQHDSol`, while
   the corrected coordinate `x̃ = x + κ t, û = u + κ` preserves continuity but still breaks
   fixed-`ε` viscous QHD invariance unless `(s + κ) ε₂ = s ε₁` (`isQHDTravelingWave_galilean_iff`).
12. `erratum_qhd_tqhd_speed_sign_disproof`, `erratum_qhd_tqhd_fig4_boost_disproof` (Section 4.3,
   Theorem 7 `\label{TQHD}`, lines 1457–1463): literal fixed-frame `TQHD` omits any speed-sign
   constraint, yet fixed-frame QHD traveling waves do not exist (`¬ ∃ ρ j, IsQHDTravelingWave ...`
   for all `ε, δ > 0`) for any Lax 2-shock with `s ≤ 0` or Lax 1-shock with `s ≥ 0`; concrete
   Galilean boosts of the Figure 4 polytropic shock (`p(ρ) = ρ^{7/5}`) realize all four cases
   (`s = 0` and `s = -1` for 2-shocks; `s = 0` and `s = 1` for 1-shocks), backing the `0 < s` /
   `s < 0` speed-sign condition in `QHDReduction.lean` and `QHDConvergence.lean`.
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2301_00197

/-! ### 8. Section 4.1 Erratum: Euler Mass Flux `m = ρ u - s u` (Line 1290) -/

section EulerMassFluxErratum

/-- **Disproof and repair of `mod-disp.tex` line 1290 (`m = ρ u - s u`)** on the Figure 4
polytropic 2-shock (`p(ρ) = ρ^{7/5}`, `ρₗ = 3/2`, `ρᵣ = 1`, `uᵣ = 0`): `m_typo ρ u s = ρ u - s u`
violates `[m_typo] = 0` and both left/right forms of `m_typo [u] + [p] = 0`, whereas `eulerMassFlux`
(`m = ρ (u - s)`) satisfies both Rankine–Hugoniot flux laws. -/
theorem erratum_euler_mass_flux_disproof :
    let p : ℝ → ℝ := fun ρ ↦ ρ ^ (7 / 5 : ℝ)
    let ρₗ : ℝ := 3 / 2
    let ρᵣ : ℝ := 1
    let uᵣ : ℝ := 0
    let m_typo : ℝ → ℝ → ℝ → ℝ := fun ρ u s ↦ ρ * u - s * u
    ∃ uₗ s : ℝ, 0 < uₗ ∧ uₗ < s ∧
      IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s ∧
      IsEulerLaxTwoShock p ρₗ uₗ ρᵣ uᵣ s ∧
      m_typo ρᵣ uᵣ s ≠ m_typo ρₗ uₗ s ∧
      m_typo ρᵣ uᵣ s * (uᵣ - uₗ) + (p ρᵣ - p ρₗ) ≠ 0 ∧
      m_typo ρₗ uₗ s * (uᵣ - uₗ) + (p ρᵣ - p ρₗ) ≠ 0 ∧
      eulerMassFlux ρᵣ uᵣ s = eulerMassFlux ρₗ uₗ s ∧
      eulerMassFlux ρₗ uₗ s * (uᵣ - uₗ) + (p ρᵣ - p ρₗ) = 0 := by
  intro p ρₗ ρᵣ uᵣ m_typo
  obtain ⟨uₗ, s, huₗ, hls, hrh, hLax, _, _⟩ := qhd_polytropic_twoShock_witness
  have hm_eq := eulerMassFlux_eq_of_rh hrh
  have hm_jump := eulerMassFlux_mul_vel_jump hrh
  have hm_sq := eulerMassFlux_sq_mul_inv_sub hrh
  have hm_eval : eulerMassFlux ρᵣ uᵣ s = -s := by
    simp only [eulerMassFlux_apply, ρᵣ, uᵣ]; ring
  have hs_sq : s ^ 2 = 3 * (p ρₗ - p ρᵣ) := by
    rw [← hm_eq, hm_eval, neg_sq] at hm_sq
    have hinv : ρᵣ⁻¹ - ρₗ⁻¹ = (1 / 3 : ℝ) := by norm_num [ρₗ, ρᵣ]
    rw [hinv] at hm_sq
    dsimp [p, ρₗ, ρᵣ]
    linarith
  have hp_lo : (7 / 4 : ℝ) < p ρₗ := by
    dsimp [p, ρₗ]
    have hpow : (7 / 4 : ℝ) ^ (5 : ℝ) < (3 / 2 : ℝ) ^ (7 : ℝ) := by norm_num
    have h75 : ((3 / 2 : ℝ) ^ (7 / 5 : ℝ)) = ((3 / 2 : ℝ) ^ (7 : ℝ)) ^ (1 / 5 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    rw [h75, ← show ((7 / 4 : ℝ) ^ (5 : ℝ)) ^ (1 / 5 : ℝ) = 7 / 4 by
      rw [← Real.rpow_mul (by norm_num)]; norm_num]
    exact Real.rpow_lt_rpow (by positivity) hpow (by norm_num)
  have hp_hi : p ρₗ < 2 := by
    dsimp [p, ρₗ]
    have hpow : (3 / 2 : ℝ) ^ (7 : ℝ) < (2 : ℝ) ^ (5 : ℝ) := by norm_num
    have h75 : ((3 / 2 : ℝ) ^ (7 / 5 : ℝ)) = ((3 / 2 : ℝ) ^ (7 : ℝ)) ^ (1 / 5 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    rw [h75]
    conv_rhs => rw [← show ((2 : ℝ) ^ (5 : ℝ)) ^ (1 / 5 : ℝ) = 2 by
      rw [← Real.rpow_mul (by norm_num)]; norm_num]
    exact Real.rpow_lt_rpow (by positivity) hpow (by norm_num)
  have hp1 : p ρᵣ = 1 := by simp [p, ρᵣ]
  have hs_pos : 0 < s := huₗ.trans hls
  have hs_gt : (3 / 2 : ℝ) < s := by
    have hsq : (3 / 2 : ℝ) ^ 2 < s ^ 2 := by rw [hs_sq, hp1]; linarith
    nlinarith
  have hs_lt : s < 3 := by
    have hsq : s ^ 2 < 3 ^ 2 := by rw [hs_sq, hp1]; linarith
    nlinarith
  have hmr : m_typo ρᵣ uᵣ s = 0 := by simp [m_typo, uᵣ]
  have hml_neg : m_typo ρₗ uₗ s < 0 := by
    dsimp [m_typo, ρₗ]
    nlinarith
  have huₗ_eq : uₗ = s / 3 := by
    rw [hm_eval] at hm_eq
    simp only [eulerMassFlux_apply] at hm_eq
    linarith
  have hprod_neg : m_typo ρₗ uₗ s * (uᵣ - uₗ) + (p ρᵣ - p ρₗ) < 0 := by
    have hp_jump : p ρᵣ - p ρₗ = -s * uₗ := by
      rw [← hm_eq, hm_eval] at hm_jump
      dsimp [p, ρₗ, ρᵣ]
      linarith
    rw [hp_jump]
    dsimp [m_typo, ρₗ, uᵣ]
    rw [huₗ_eq]
    have hfact : (3 / 2 * (s / 3) - s * (s / 3)) * (0 - s / 3) + -s * (s / 3) =
        -(s ^ 2 * (9 / 2 - s) / 9) := by ring
    rw [hfact]
    have hpos_num : 0 < s ^ 2 * (9 / 2 - s) / 9 :=
      div_pos (mul_pos (sq_pos_of_pos hs_pos) (by linarith)) (by norm_num)
    linarith
  refine ⟨uₗ, s, huₗ, hls, hrh, hLax, by linarith, ?_, by linarith, hm_eq, hm_jump⟩
  rw [hmr, zero_mul, zero_add, hp1]
  linarith

end EulerMassFluxErratum

/-! ### 9. Section 4.1 Errata: Eulerian Lax Shock RHS `p'(ρ_+)` (Lines 1306, 1319) -/

section EulerLaxConditionErratum

private lemma rpow5_eq_pow5 {x : ℝ} : x ^ (5 : ℝ) = x ^ (5 : ℕ) := by
  exact_mod_cast Real.rpow_natCast x 5

private lemma deriv_rpow5 {ρ : ℝ} :
    deriv (fun r : ℝ ↦ r ^ (5 : ℝ)) ρ = 5 * ρ ^ (4 : ℕ) := by
  rw [Real.deriv_rpow_const]
  have heq : ρ ^ ((5 : ℝ) - 1) = ρ ^ (4 : ℕ) := by
    rw [show (5 : ℝ) - 1 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [heq]

/-- **Disproof of `mod-disp.tex` line 1306 (Eulerian Lax 1-shock RHS `p'(ρ_+)` typo)**: on the
smooth genuinely nonlinear `p(ρ) = ρ⁵`, `(ρₗ, uₗ, ρᵣ, uᵣ, s) = (1, √62/2, 2, 0, -√62/2)` satisfies
all Rankine–Hugoniot and true Lax 1-shock conditions (`uᵣ - √(p'(ρᵣ)) < s < uₗ - √(p'(ρₗ))`),
while violating `s < uₗ - √(p'(ρᵣ))` (`√80 > √62`). -/
theorem erratum_euler_lax_oneShock_disproof :
    let p : ℝ → ℝ := fun ρ ↦ ρ ^ (5 : ℝ)
    let ρₗ : ℝ := 1
    let ρᵣ : ℝ := 2
    let uᵣ : ℝ := 0
    let s : ℝ := -Real.sqrt 62 / 2
    let uₗ : ℝ := Real.sqrt 62 / 2
    ContDiffOn ℝ 2 p (Set.Ioi 0) ∧ HasEulerGenuineNonlinearity p ∧
      IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s ∧
      IsEulerLaxOneShock p ρₗ uₗ ρᵣ uᵣ s ∧
      ¬ (s < uₗ - Real.sqrt (deriv p ρᵣ)) := by
  intro p ρₗ ρᵣ uᵣ s uₗ
  obtain ⟨hp_cd, hgn⟩ := hasEulerGenuineNonlinearity_rpow (by norm_num : (0 : ℝ) < 5)
  have hsq62 : Real.sqrt 62 ^ 2 = 62 := Real.sq_sqrt (by norm_num)
  have hp1 : p ρₗ = 1 := by simp [p, ρₗ]
  have hp2 : p ρᵣ = 32 := by dsimp [p, ρᵣ]; rw [rpow5_eq_pow5]; norm_num
  have hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s := by
    rw [isEulerRankineHugoniot_iff]
    refine ⟨by norm_num [ρₗ], by norm_num [ρᵣ], by dsimp [ρₗ, ρᵣ, uₗ, uᵣ, s]; ring, ?_⟩
    rw [hp1, hp2]
    dsimp [ρₗ, ρᵣ, uₗ, uᵣ, s]
    linear_combination -(1 / 2 : ℝ) * hsq62
  have hm : eulerMassFlux ρₗ uₗ s = Real.sqrt 62 := by
    simp only [eulerMassFlux_apply, ρₗ, uₗ, s]; ring
  have hLax : IsEulerLaxOneShock p ρₗ uₗ ρᵣ uᵣ s :=
    (euler_lax_oneShock_consequences hp_cd hgn hrh).1.mpr
      ⟨by norm_num [ρₗ, ρᵣ], hm ▸ Real.sqrt_pos.mpr (by norm_num)⟩
  have hdp2 : deriv p ρᵣ = 80 := by
    dsimp [p, ρᵣ]; rw [deriv_rpow5]; norm_num
  have hsqrt_lt : Real.sqrt 62 < Real.sqrt 80 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨hp_cd, hgn, hrh, hLax, ?_⟩
  rw [hdp2]
  dsimp [s, uₗ]
  linarith

/-- **Disproof of `mod-disp.tex` line 1319 (Eulerian Lax 2-shock RHS `p'(ρ_+)` typo)**: on the
smooth genuinely nonlinear `p(ρ) = ρ⁵`, `(ρₗ, uₗ, ρᵣ, uᵣ, s) = (2, 0, 1, -√62/2, √62/2)` satisfies
all Rankine–Hugoniot and true Lax 2-shock conditions (`uᵣ + √(p'(ρᵣ)) < s < uₗ + √(p'(ρₗ))`),
while violating `s < uₗ + √(p'(ρᵣ))` (`√(62/4) > √5`). -/
theorem erratum_euler_lax_twoShock_disproof :
    let p : ℝ → ℝ := fun ρ ↦ ρ ^ (5 : ℝ)
    let ρₗ : ℝ := 2
    let ρᵣ : ℝ := 1
    let uₗ : ℝ := 0
    let s : ℝ := Real.sqrt 62 / 2
    let uᵣ : ℝ := -Real.sqrt 62 / 2
    ContDiffOn ℝ 2 p (Set.Ioi 0) ∧ HasEulerGenuineNonlinearity p ∧
      IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s ∧
      IsEulerLaxTwoShock p ρₗ uₗ ρᵣ uᵣ s ∧
      ¬ (s < uₗ + Real.sqrt (deriv p ρᵣ)) := by
  intro p ρₗ ρᵣ uₗ s uᵣ
  obtain ⟨hp_cd, hgn⟩ := hasEulerGenuineNonlinearity_rpow (by norm_num : (0 : ℝ) < 5)
  have hsq62 : Real.sqrt 62 ^ 2 = 62 := Real.sq_sqrt (by norm_num)
  have hp1 : p ρᵣ = 1 := by simp [p, ρᵣ]
  have hp2 : p ρₗ = 32 := by dsimp [p, ρₗ]; rw [rpow5_eq_pow5]; norm_num
  have hrh : IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s := by
    rw [isEulerRankineHugoniot_iff]
    refine ⟨by norm_num [ρₗ], by norm_num [ρᵣ], by dsimp [ρₗ, ρᵣ, uₗ, uᵣ, s]; ring, ?_⟩
    rw [hp1, hp2]
    dsimp [ρₗ, ρᵣ, uₗ, uᵣ, s]
    linear_combination (1 / 2 : ℝ) * hsq62
  have hm : eulerMassFlux ρₗ uₗ s = -Real.sqrt 62 := by
    simp only [eulerMassFlux_apply, ρₗ, uₗ, s]; ring
  have hLax : IsEulerLaxTwoShock p ρₗ uₗ ρᵣ uᵣ s :=
    (euler_lax_twoShock_consequences hp_cd hgn hrh).1.mpr
      ⟨by norm_num [ρₗ, ρᵣ], by rw [hm]; exact neg_neg_of_pos (Real.sqrt_pos.mpr (by norm_num))⟩
  have hdp1 : deriv p ρᵣ = 5 := by
    dsimp [p, ρᵣ]; rw [deriv_rpow5]; norm_num
  have h20 : Real.sqrt 20 = 2 * Real.sqrt 5 := by
    rw [show (20 : ℝ) = 2 ^ 2 * 5 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hsqrt_lt : Real.sqrt 20 < Real.sqrt 62 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨hp_cd, hgn, hrh, hLax, ?_⟩
  rw [hdp1]
  dsimp [s, uₗ]
  linarith

end EulerLaxConditionErratum

/-! ### 10. Section 4.3 Erratum: Sign of `f(w)` Outside `(w_-, w_+)` (Line 1449) -/

section QHDSpecVolForceErratum

/-- **Disproof and sharp repair of `mod-disp.tex` line 1449 (`f(w) > 0` on `(0, ∞) \ (w_-,
w_+)`)**: whenever `σ` is `C²` and strictly concave (`σ'' < 0`) on `(0, ∞)` with secant chord
`σ(wᵣ) - σ(wₗ) = m² (wᵣ - wₗ)` (`0 < wₗ < wᵣ`), `f(w) = qhdSpecVolForce σ wₗ m w` vanishes at
`wₗ, wᵣ`, is strictly positive on `(wₗ, wᵣ)`, and is strictly negative on `(0, wₗ) ∪ (wᵣ, ∞)`
(hence `¬ (0 < f(w))` on `(0, ∞) \ (wₗ, wᵣ)`). -/
theorem erratum_qhd_specVolForce_sign_disproof {σ : ℝ → ℝ} {wₗ wᵣ m : ℝ}
    (hwₗ : 0 < wₗ) (hww : wₗ < wᵣ) (hσ : ContDiffOn ℝ 2 σ (Set.Ioi 0))
    (hσ'' : ∀ w > 0, deriv (deriv σ) w < 0) (hsec : σ wᵣ - σ wₗ = m ^ 2 * (wᵣ - wₗ)) :
    qhdSpecVolForce σ wₗ m wₗ = 0 ∧
      qhdSpecVolForce σ wₗ m wᵣ = 0 ∧
      (∀ w ∈ Set.Ioo wₗ wᵣ, 0 < qhdSpecVolForce σ wₗ m w) ∧
      (∀ w ∈ Set.Ioo 0 wₗ, qhdSpecVolForce σ wₗ m w < 0) ∧
      (∀ w ∈ Set.Ioi wᵣ, qhdSpecVolForce σ wₗ m w < 0) ∧
      ∀ w ∈ Set.Ioi 0 \ Set.Ioo wₗ wᵣ, ¬ (0 < qhdSpecVolForce σ wₗ m w) := by
  have hσ_d : ∀ w > 0, DifferentiableAt ℝ σ w := fun w hw ↦
    (hσ.differentiableOn (by norm_num) w hw).differentiableAt (isOpen_Ioi.mem_nhds hw)
  have hanti : StrictAntiOn (deriv σ) (Set.Ioi 0) :=
    strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ))
      (((hσ.continuousOn_derivWithin isOpen_Ioi.uniqueDiffOn (by norm_num)).congr fun w hw ↦
        (derivWithin_of_isOpen isOpen_Ioi hw).symm))
      fun w hw ↦ by rw [interior_Ioi] at hw; exact hσ'' w hw
  obtain ⟨ξ₀, hξ₀, hsl₀⟩ := exists_deriv_eq_slope σ hww
    (hσ.continuousOn.mono fun w hw ↦ hwₗ.trans_le hw.1)
    fun w hw ↦ (hσ_d w (hwₗ.trans hw.1)).differentiableWithinAt
  have hm_sq : deriv σ ξ₀ = m ^ 2 := by
    rw [hsl₀, div_eq_iff (sub_ne_zero.mpr hww.ne')]; linarith
  let g : ℝ → ℝ := fun w ↦ σ w - σ wₗ - m ^ 2 * (w - wₗ)
  have hg_d : ∀ w > 0, HasDerivAt g (deriv σ w - m ^ 2) w := fun w hw ↦
    (((hσ_d w hw).hasDerivAt.sub_const (σ wₗ)).sub
      (((hasDerivAt_id w).sub_const wₗ).const_mul (m ^ 2))).congr_deriv (by ring)
  have hgl : g wₗ = 0 := by simp [g]
  have hgr : g wᵣ = 0 := by dsimp [g]; linarith
  have hmid : ∀ w ∈ Set.Ioo wₗ wᵣ, 0 < qhdSpecVolForce σ wₗ m w := fun w hw ↦ by
    obtain ⟨ξ₁, hξ₁, hsl₁⟩ := exists_hasDerivAt_eq_slope g (fun x ↦ deriv σ x - m ^ 2) hw.1
      (fun x hx ↦ (hg_d x (hwₗ.trans_le hx.1)).continuousAt.continuousWithinAt)
      fun x hx ↦ hg_d x (hwₗ.trans hx.1)
    obtain ⟨ξ₂, hξ₂, hsl₂⟩ := exists_hasDerivAt_eq_slope g (fun x ↦ deriv σ x - m ^ 2) hw.2
      (fun x hx ↦ (hg_d x (hwₗ.trans_le (hw.1.le.trans hx.1))).continuousAt.continuousWithinAt)
      fun x hx ↦ hg_d x (hwₗ.trans (hw.1.trans hx.1))
    have hlt := hanti (hwₗ.trans hξ₁.1) (hwₗ.trans (hw.1.trans hξ₂.1)) (hξ₁.2.trans hξ₂.1)
    rw [hgl, sub_zero] at hsl₁
    rw [hgr, zero_sub] at hsl₂
    have hg_pos : 0 < g w := by
      by_contra hle; push Not at hle
      have h1 : g w / (w - wₗ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle (sub_pos.mpr hw.1).le
      have h2 : 0 ≤ -g w / (wᵣ - w) := div_nonneg (neg_nonneg.mpr hle) (sub_pos.mpr hw.2).le
      linarith
    rw [qhdSpecVolForce_apply]
    exact mul_pos (mul_pos two_pos (hwₗ.trans hw.1)) hg_pos
  have hleft : ∀ w ∈ Set.Ioo 0 wₗ, qhdSpecVolForce σ wₗ m w < 0 := fun w hw ↦ by
    obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope g (fun x ↦ deriv σ x - m ^ 2) hw.2
      (fun x hx ↦ (hg_d x (hw.1.trans_le hx.1)).continuousAt.continuousWithinAt)
      fun x hx ↦ hg_d x (hw.1.trans hx.1)
    have hgt := hanti (hw.1.trans hξ.1) (hwₗ.trans hξ₀.1) (hξ.2.trans hξ₀.1)
    rw [hgl, zero_sub] at hsl
    rw [hm_sq] at hgt
    have hg_neg : g w < 0 := by
      have h1 : 0 < -g w / (wₗ - w) := by linarith
      have h2 : 0 < -g w := (div_pos_iff_of_pos_right (sub_pos.mpr hw.2)).mp h1
      linarith
    rw [qhdSpecVolForce_apply]
    exact mul_neg_of_pos_of_neg (mul_pos two_pos hw.1) hg_neg
  have hright : ∀ w ∈ Set.Ioi wᵣ, qhdSpecVolForce σ wₗ m w < 0 := fun w hw ↦ by
    obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope g (fun x ↦ deriv σ x - m ^ 2) hw
      (fun x hx ↦ (hg_d x (hwₗ.trans_le (hww.le.trans hx.1))).continuousAt.continuousWithinAt)
      fun x hx ↦ hg_d x (hwₗ.trans (hww.trans hx.1))
    have hlt := hanti (hwₗ.trans hξ₀.1) (hwₗ.trans (hww.trans hξ.1)) (hξ₀.2.trans hξ.1)
    rw [hgr, sub_zero] at hsl
    rw [hm_sq] at hlt
    have hg_neg : g w < 0 := by
      have h1 : g w / (w - wᵣ) < 0 := by linarith
      have hmul := mul_neg_of_neg_of_pos h1 (sub_pos.mpr hw)
      rwa [div_mul_cancel₀ _ (sub_pos.mpr hw).ne'] at hmul
    rw [qhdSpecVolForce_apply]
    exact mul_neg_of_pos_of_neg (mul_pos two_pos (hwₗ.trans (hww.trans hw))) hg_neg
  have hf_l : qhdSpecVolForce σ wₗ m wₗ = 0 := by simp [qhdSpecVolForce_apply]
  have hf_r : qhdSpecVolForce σ wₗ m wᵣ = 0 := by
    rw [qhdSpecVolForce_apply, show σ wᵣ - σ wₗ - m ^ 2 * (wᵣ - wₗ) = 0 by linarith [hsec],
      mul_zero]
  refine ⟨hf_l, hf_r, hmid, hleft, hright, fun w hw hpos ↦ ?_⟩
  rcases lt_trichotomy w wₗ with h1 | rfl | h1
  · linarith [hleft w ⟨hw.1, h1⟩]
  · linarith
  · rcases lt_trichotomy w wᵣ with h2 | rfl | h2
    · exact hw.2 ⟨h1, h2⟩
    · linarith
    · linarith [hright w h2]

/-- Concrete Figure 4 disproof of `mod-disp.tex` line 1449 (`p(ρ) = ρ^{7/5}`, `ρₗ = 3/2`,
`ρᵣ = 1`): `f(1/3) < 0` on `(0, wₗ)` and `f(2) < 0` on `(wᵣ, ∞)` while `f(5/6) > 0` on
`(wₗ, wᵣ)`. -/
theorem erratum_qhd_specVolForce_fig4_disproof :
    let p : ℝ → ℝ := fun ρ ↦ ρ ^ (7 / 5 : ℝ)
    let ρₗ : ℝ := 3 / 2
    let ρᵣ : ℝ := 1
    let σ := lagrangianStressOfPressure p
    let wₗ : ℝ := ρₗ⁻¹
    let wᵣ : ℝ := ρᵣ⁻¹
    ∃ uₗ s : ℝ,
      IsEulerRankineHugoniot p ρₗ uₗ ρᵣ 0 s ∧
      IsEulerLaxTwoShock p ρₗ uₗ ρᵣ 0 s ∧
      qhdSpecVolForce σ wₗ (eulerMassFlux ρₗ uₗ s) wₗ = 0 ∧
      qhdSpecVolForce σ wₗ (eulerMassFlux ρₗ uₗ s) wᵣ = 0 ∧
      qhdSpecVolForce σ wₗ (eulerMassFlux ρₗ uₗ s) (1 / 3) < 0 ∧
      0 < qhdSpecVolForce σ wₗ (eulerMassFlux ρₗ uₗ s) (5 / 6) ∧
      qhdSpecVolForce σ wₗ (eulerMassFlux ρₗ uₗ s) 2 < 0 := by
  intro p ρₗ ρᵣ σ wₗ wᵣ
  obtain ⟨uₗ, s, _, _, hrh, hLax, _, _⟩ := qhd_polytropic_twoShock_witness
  obtain ⟨hp_cd, hgn⟩ := hasEulerGenuineNonlinearity_rpow (by norm_num : (0 : ℝ) < 7 / 5)
  have hlag := (hasEulerGenuineNonlinearity_iff_lagrangian hp_cd).mp hgn
  have hσ_cd : ContDiffOn ℝ 2 σ (Set.Ioi 0) := by
    have hσ_eq : σ = fun w ↦ -p w⁻¹ := funext (lagrangianStressOfPressure_apply p)
    rw [hσ_eq]
    exact (hp_cd.comp (fun w (hw : w ∈ Set.Ioi (0 : ℝ)) ↦
      (contDiffAt_inv ℝ (ne_of_gt hw)).contDiffWithinAt) fun _ hw ↦ inv_pos.mpr hw).neg
  have hm_sq := eulerMassFlux_sq_mul_inv_sub hrh
  have hsec : σ wᵣ - σ wₗ = (eulerMassFlux ρₗ uₗ s) ^ 2 * (wᵣ - wₗ) := by
    simp only [σ, lagrangianStressOfPressure_apply, wₗ, wᵣ, inv_inv]
    linarith
  obtain ⟨hf_l, hf_r, hmid, hleft, hright, _⟩ := erratum_qhd_specVolForce_sign_disproof
    (by norm_num [wₗ, ρₗ]) (by norm_num [wₗ, wᵣ, ρₗ, ρᵣ]) hσ_cd
    (fun w hw ↦ (hlag w hw).2) hsec
  exact ⟨uₗ, s, hrh, hLax, hf_l, hf_r,
    hleft (1 / 3) ⟨by norm_num, by norm_num [wₗ, ρₗ]⟩,
    hmid (5 / 6) ⟨by norm_num [wₗ, ρₗ], by norm_num [wᵣ, ρᵣ]⟩,
    hright 2 (by norm_num [wᵣ, ρᵣ])⟩

end QHDSpecVolForceErratum

/-! ### 11. Section 4.3 Erratum: Galilean Coordinate Sign and Viscosity Scaling (Line 1438) -/

section QHDGalileanSignErratum

/-- **Disproof of `mod-disp.tex` line 1438 (`x̂ = x - κ t, û = u + κ` invariance of `\eqref{QHDDD}`)
and sharp repairs**: on **every** genuine Figure 4 QHD traveling wave `(ρ_tw, j_tw)` (`ε > 0`,
`δ > 0`) and every boost `κ ≠ 0`:
1. The literal coordinate change `x̂ = x - κ t, û = u + κ` (`ρ̂(t, y) = ρ_tw(t, y + κ t)`,
   `ĵ(t, y) = j_tw(t, y + κ t) + κ ρ_tw(t, y + κ t)`) violates the QHD continuity equation
   `∂_t ρ̂ + ∂_y ĵ = 0` at some `(0, y₀)` (specifically `∂_t ρ̂ + ∂_y ĵ = (2 κ / √δ) ρ'(τ) ≠ 0`),
   hence `¬ IsQHDSol p ε δ ρ̂ ĵ`.
2. Even under the sign-corrected Galilean frame `x̃ = x + κ t` (`ρ̃(t, y) = ρ_tw(t, y - κ t)`,
   `j̃(t, y) = j_tw(t, y - κ t) + κ ρ_tw(t, y - κ t)`), the continuity equation holds everywhere,
   yet fixed-`ε` viscous QHD invariance (`IsQHDSol p ε δ ρ̃ j̃`) still fails for every `κ ≠ 0`.
3. Sharp repairs: inviscid Euler Rankine–Hugoniot and Lax shock conditions are invariant for all `κ`
   (`euler_galilean_invariance`), and QHD traveling waves transform cleanly when artificial
   viscosity is rescaled by `(s + κ) ε₂ = s ε₁` (`isQHDTravelingWave_galilean_iff`). -/
theorem erratum_qhd_galilean_coord_sign_disproof :
    let p : ℝ → ℝ := fun ρ ↦ ρ ^ (7 / 5 : ℝ)
    let ρₗ : ℝ := 3 / 2
    let ρᵣ : ℝ := 1
    ∃ uₗ s : ℝ,
      IsEulerRankineHugoniot p ρₗ uₗ ρᵣ 0 s ∧
      IsEulerLaxTwoShock p ρₗ uₗ ρᵣ 0 s ∧
      ∀ {ε δ κ : ℝ}, 0 < ε → 0 < δ → κ ≠ 0 →
        ∃ ρ j : ℝ → ℝ, IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ 0 ρ j ∧
          let ρ_tw : ℝ → ℝ → ℝ := fun t x ↦ ρ ((x - s * t) / Real.sqrt δ)
          let j_tw : ℝ → ℝ → ℝ := fun t x ↦ j ((x - s * t) / Real.sqrt δ)
          let ρ_hat : ℝ → ℝ → ℝ := fun t y ↦ ρ_tw t (y + κ * t)
          let j_hat : ℝ → ℝ → ℝ := fun t y ↦ j_tw t (y + κ * t) + κ * ρ_tw t (y + κ * t)
          let ρ_tilde : ℝ → ℝ → ℝ := fun t y ↦ ρ_tw t (y - κ * t)
          let j_tilde : ℝ → ℝ → ℝ := fun t y ↦ j_tw t (y - κ * t) + κ * ρ_tw t (y - κ * t)
          IsQHDSol p ε δ ρ_tw j_tw ∧
            (∃ y₀ : ℝ, ¬ HasDerivAt (fun t ↦ ρ_hat t y₀) (-deriv (j_hat 0) y₀) 0) ∧
            ¬ IsQHDSol p ε δ ρ_hat j_hat ∧
            (∀ t y : ℝ, HasDerivAt (fun τ ↦ ρ_tilde τ y) (-deriv (j_tilde t) y) t) ∧
            ¬ IsQHDSol p ε δ ρ_tilde j_tilde ∧
            (IsEulerRankineHugoniot p ρₗ (uₗ + κ) ρᵣ κ (s + κ) ∧
              IsEulerLaxTwoShock p ρₗ (uₗ + κ) ρᵣ κ (s + κ)) ∧
            ∀ {ε₂ : ℝ}, 0 < ε₂ → (s + κ) * ε₂ = s * ε →
              IsQHDTravelingWave p ε₂ δ (s + κ) ρₗ (uₗ + κ) ρᵣ κ ρ (fun τ ↦ j τ + κ * ρ τ) := by
  intro p ρₗ ρᵣ
  obtain ⟨uₗ, s, _, _, hrh, hLax, _, hex_tw⟩ := qhd_polytropic_twoShock_witness
  obtain ⟨hp_cd, _⟩ := hasEulerGenuineNonlinearity_rpow (by norm_num : (0 : ℝ) < 7 / 5)
  have hp1 : ContDiffOn ℝ 1 p (Set.Ioi 0) := hp_cd.of_le (by norm_num)
  refine ⟨uₗ, s, hrh, hLax, fun {ε δ κ} hε hδ hκ ↦ ?_⟩
  obtain ⟨ρ, j, htw, _⟩ := hex_tw hε hδ
  refine ⟨ρ, j, htw, ?_⟩
  intro ρ_tw j_tw ρ_hat j_hat ρ_tilde j_tilde
  obtain ⟨_, _, hρₗ_pos, hρᵣ_pos, hρ_cd3, _, hsol_orig, hρ_bot, hρ_top, hj_bot, hj_top,
    hdρ_bot, hdρ_top, hddX_bot, hddX_top⟩ := isQHDTravelingWave_iff.mp htw
  obtain ⟨_, hpos, hj_rel, hode, hx_bot, hx_top, _, _⟩ :=
    (isQHDTravelingWave_iff_logODE hp1 hε hδ).mp htw
  let r : ℝ := Real.sqrt δ
  have hr : 0 < r := Real.sqrt_pos.mpr hδ
  have hr_ne : r ≠ 0 := hr.ne'
  have hρ_diff : Differentiable ℝ ρ := hρ_cd3.differentiable (by norm_num)
  have hτ_hat : ∃ τ₀ : ℝ, deriv ρ τ₀ ≠ 0 := by
    by_contra hno; push Not at hno
    have hconst := is_const_of_deriv_eq_zero hρ_diff hno
    have h1 : ρₗ = ρ 0 :=
      tendsto_nhds_unique hρ_bot (tendsto_const_nhds.congr fun τ ↦ (hconst τ 0).symm)
    have h2 : ρᵣ = ρ 0 :=
      tendsto_nhds_unique hρ_top (tendsto_const_nhds.congr fun τ ↦ (hconst τ 0).symm)
    norm_num [ρₗ, ρᵣ] at h1 h2
    linarith
  obtain ⟨τ₀, hτ₀_ne⟩ := hτ_hat
  have hcont_hat : ∃ y₀ : ℝ, ¬ HasDerivAt (fun t ↦ ρ_hat t y₀) (-deriv (j_hat 0) y₀) 0 := by
    refine ⟨τ₀ * r, fun hd ↦ ?_⟩
    have harg_t : HasDerivAt (fun t ↦ (τ₀ * r + (κ - s) * t) / r) ((κ - s) / r) 0 := by
      have h1 := ((hasDerivAt_const 0 (τ₀ * r)).add ((hasDerivAt_id 0).const_mul (κ - s))).div_const
        r
      exact h1.congr_deriv (by ring)
    have hρ_t : HasDerivAt (fun t ↦ ρ_hat t (τ₀ * r)) (deriv ρ τ₀ * ((κ - s) / r)) 0 := by
      have heq_fn : (fun t ↦ ρ_hat t (τ₀ * r)) = fun t ↦ ρ ((τ₀ * r + (κ - s) * t) / r) :=
        funext fun t ↦ by dsimp [ρ_hat, ρ_tw, r]; ring_nf
      rw [heq_fn]
      have hcomp := (hρ_diff _).hasDerivAt.comp 0 harg_t
      change HasDerivAt (fun t ↦ ρ ((τ₀ * r + (κ - s) * t) / r))
        (deriv ρ ((τ₀ * r + (κ - s) * 0) / r) * ((κ - s) / r)) 0 at hcomp
      rwa [mul_zero, add_zero, mul_div_cancel_right₀ τ₀ hr_ne] at hcomp
    have hj0_d : HasDerivAt (j_hat 0) ((s + κ) * deriv ρ τ₀ * r⁻¹) (τ₀ * r) := by
      have heq_fn : j_hat 0 =
          fun y ↦ (s + κ) * ρ (y / r) + eulerMassFlux ρₗ uₗ s := funext fun y ↦ by
        dsimp [j_hat, j_tw, ρ_tw, r]
        rw [hj_rel]
        dsimp [ρₗ]
        simp only [mul_zero, add_zero, sub_zero]
        ring
      rw [heq_fn]
      have harg_y : HasDerivAt (fun y ↦ y / r) r⁻¹ (τ₀ * r) := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id (τ₀ * r)).div_const r
      have hc := (((hρ_diff _).hasDerivAt.comp (τ₀ * r) harg_y).const_mul (s + κ)).add_const
        (eulerMassFlux ρₗ uₗ s)
      rw [mul_div_cancel_right₀ τ₀ hr_ne] at hc
      exact hc.congr_deriv (by ring)
    have huniq := hρ_t.unique hd
    rw [hj0_d.deriv] at huniq
    have hzero : 2 * κ / r * deriv ρ τ₀ = 0 := by
      calc 2 * κ / r * deriv ρ τ₀
          = deriv ρ τ₀ * ((κ - s) / r) + (s + κ) * deriv ρ τ₀ * r⁻¹ := by ring
        _ = 0 := by linarith
    have h2kr : 2 * κ / r ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hκ) hr_ne
    exact hτ₀_ne ((mul_eq_zero.mp hzero).resolve_left h2kr)
  have hnot_hat : ¬ IsQHDSol p ε δ ρ_hat j_hat := fun hsol ↦
    let ⟨y₀, hy₀⟩ := hcont_hat
    hy₀ (isQHDSolAt_iff.mp (isQHDSol_iff.mp hsol 0 y₀)).2.1
  have hcont_tilde : ∀ t y : ℝ, HasDerivAt (fun τ ↦ ρ_tilde τ y) (-deriv (j_tilde t) y) t :=
    fun t y ↦ by
      have heq_r : (fun τ ↦ ρ_tilde τ y) = fun τ ↦ ρ ((y - (s + κ) * τ) / r) :=
        funext fun τ ↦ by dsimp [ρ_tilde, ρ_tw, r]; ring_nf
      have harg_t : HasDerivAt (fun τ ↦ (y - (s + κ) * τ) / r) (-(s + κ) / r) t := by
        have h1 := ((hasDerivAt_const t y).sub ((hasDerivAt_id t).const_mul (s + κ))).div_const r
        exact h1.congr_deriv (by ring)
      have hρ_t : HasDerivAt (fun τ ↦ ρ_tilde τ y)
          (deriv ρ ((y - (s + κ) * t) / r) * (-(s + κ) / r)) t := by
        rw [heq_r]
        exact (hρ_diff _).hasDerivAt.comp t harg_t
      have hj_x : HasDerivAt (j_tilde t)
          ((s + κ) * deriv ρ ((y - (s + κ) * t) / r) * r⁻¹) y := by
        have heq_j : j_tilde t =
            fun z ↦ (s + κ) * ρ ((z - (s + κ) * t) / r) + eulerMassFlux ρₗ uₗ s :=
          funext fun z ↦ by
            dsimp [j_tilde, j_tw, ρ_tw, r]
            rw [hj_rel]
            dsimp [ρₗ]
            ring_nf
        rw [heq_j]
        have harg_x : HasDerivAt (fun z ↦ (z - (s + κ) * t) / r) r⁻¹ y := by
          simpa [div_eq_mul_inv] using ((hasDerivAt_id y).sub_const ((s + κ) * t)).div_const r
        exact ((((hρ_diff _).hasDerivAt.comp y harg_x).const_mul (s + κ)).add_const
          (eulerMassFlux ρₗ uₗ s)).congr_deriv (by ring)
      rw [hj_x.deriv]
      exact hρ_t.congr_deriv (by ring)
  have hnot_tilde : ¬ IsQHDSol p ε δ ρ_tilde j_tilde := fun hsol_tilde ↦ by
    have htw_tilde : IsQHDTravelingWave p ε δ (s + κ) ρₗ (uₗ + κ) ρᵣ κ ρ
        (fun τ ↦ j τ + κ * ρ τ) := by
      have hρ_fn : (fun t y ↦ ρ ((y - (s + κ) * t) / Real.sqrt δ)) = ρ_tilde :=
        funext fun t ↦ funext fun y ↦ by dsimp [ρ_tilde, ρ_tw]; ring_nf
      have hj_fn : (fun t y ↦ j ((y - (s + κ) * t) / Real.sqrt δ) +
          κ * ρ ((y - (s + κ) * t) / Real.sqrt δ)) = j_tilde :=
        funext fun t ↦ funext fun y ↦ by dsimp [j_tilde, j_tw, ρ_tw]; ring_nf
      refine isQHDTravelingWave_iff.mpr ⟨hε, hδ, hρₗ_pos, hρᵣ_pos, hρ_cd3, hpos, ?_,
        hρ_bot, hρ_top, ?_, ?_, hdρ_bot, hdρ_top, hddX_bot, hddX_top⟩
      · rwa [hρ_fn, hj_fn]
      · have h1 := hj_bot.add (hρ_bot.const_mul κ)
        rwa [show ρₗ * uₗ + κ * ρₗ = ρₗ * (uₗ + κ) by ring] at h1
      · have h1 := hj_top.add (hρ_top.const_mul κ)
        rwa [mul_zero, zero_add, mul_comm κ ρᵣ] at h1
    obtain ⟨_, _, _, hode_tilde, _, _, _, _⟩ :=
      (isQHDTravelingWave_iff_logODE hp1 hε hδ).mp htw_tilde
    have hm_eq : eulerMassFlux ρₗ (uₗ + κ) (s + κ) = eulerMassFlux ρₗ uₗ s := by
      simp only [eulerMassFlux_apply]; ring
    rw [hm_eq] at hode_tilde
    let X : ℝ → ℝ := fun τ ↦ Real.log (ρ τ)
    have hdX_zero : ∀ τ : ℝ, deriv X τ = 0 := fun τ ↦ by
      have h1 := hode.deriv_deriv_eq τ
      have h2 := hode_tilde.deriv_deriv_eq τ
      have hdiff : (2 * κ * ε / Real.sqrt δ) * deriv X τ = 0 := by
        calc (2 * κ * ε / Real.sqrt δ) * deriv X τ
            = -(2 * s * ε / Real.sqrt δ) * deriv X τ -
                qhdLogForce p ρₗ (eulerMassFlux ρₗ uₗ s) (X τ) -
              (-(2 * (s + κ) * ε / Real.sqrt δ) * deriv X τ -
                qhdLogForce p ρₗ (eulerMassFlux ρₗ uₗ s) (X τ)) := by ring
          _ = deriv (deriv X) τ - deriv (deriv X) τ := by rw [← h1, ← h2]
          _ = 0 := sub_self _
      have hc_ne : 2 * κ * ε / Real.sqrt δ ≠ 0 :=
        div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hκ) hε.ne') hr_ne
      exact (mul_eq_zero.mp hdiff).resolve_left hc_ne
    have hX_const := is_const_of_deriv_eq_zero hode.differentiable hdX_zero
    have hlog_l : Real.log ρₗ = X 0 :=
      tendsto_nhds_unique hx_bot (tendsto_const_nhds.congr fun τ ↦ (hX_const τ 0).symm)
    have hlog_r : Real.log ρᵣ = X 0 :=
      tendsto_nhds_unique hx_top (tendsto_const_nhds.congr fun τ ↦ (hX_const τ 0).symm)
    have heq_log : Real.log ρₗ = Real.log ρᵣ := hlog_l.trans hlog_r.symm
    have hρ_eq := Real.log_injOn_pos (by norm_num [ρₗ]) (by norm_num [ρᵣ]) heq_log
    norm_num [ρₗ, ρᵣ] at hρ_eq
  obtain ⟨_, hrh_iff, _, hL_iff⟩ := euler_galilean_invariance (p := p) κ
    (ρₗ := ρₗ) (uₗ := uₗ) (ρᵣ := ρᵣ) (uᵣ := (0 : ℝ)) (s := s)
  rw [zero_add] at hrh_iff hL_iff
  refine ⟨hsol_orig, hcont_hat, hnot_hat, hcont_tilde, hnot_tilde,
    ⟨hrh_iff.mpr hrh, hL_iff.mpr hLax⟩, fun {ε₂} hε₂ hdamp ↦ ?_⟩
  simpa only [zero_add] using (isQHDTravelingWave_galilean_iff hp1 hε hε₂ hδ hdamp
    (uᵣ := (0 : ℝ))).mpr htw

end QHDGalileanSignErratum

/-! ### 12. Section 4.3 Erratum: `TQHD` Speed-Sign Requirement `s > 0` / `s < 0` (L1457–1463) -/

section QHDTQHDNonexistenceErratum

/-- **General disproof of fixed-frame `Theorem 7` (`TQHD`, lines 1457–1463) without speed-sign
constraints**: for any `C²` genuinely nonlinear pressure `p`, **zero** fixed-frame QHD traveling
waves exist (`¬ ∃ ρ j, IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ j` for all `ε, δ > 0`) for any
Euler Lax 2-shock with `s ≤ 0` or any Euler Lax 1-shock with `s ≥ 0`. Backs the sharp speed-sign
conditions `0 < s` and `s < 0` in `QHDReduction.lean`, `QHDConvergence.lean`, and the boosted
rest-frame formulation in `QHDGalileanConvergence.lean`. -/
theorem erratum_qhd_tqhd_speed_sign_disproof {p : ℝ → ℝ}
    (hp : ContDiffOn ℝ 2 p (Set.Ioi 0)) (hgn : HasEulerGenuineNonlinearity p) :
    (∀ {ρₗ uₗ ρᵣ uᵣ s : ℝ}, IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s →
      IsEulerLaxTwoShock p ρₗ uₗ ρᵣ uᵣ s → s ≤ 0 →
      ∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
        ¬ ∃ ρ j : ℝ → ℝ, IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ j) ∧
    (∀ {ρₗ uₗ ρᵣ uᵣ s : ℝ}, IsEulerRankineHugoniot p ρₗ uₗ ρᵣ uᵣ s →
      IsEulerLaxOneShock p ρₗ uₗ ρᵣ uᵣ s → 0 ≤ s →
      ∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
        ¬ ∃ ρ j : ℝ → ℝ, IsQHDTravelingWave p ε δ s ρₗ uₗ ρᵣ uᵣ ρ j) :=
  ⟨fun {_ _ _ _ _} hrh hL hs {_ _} hε hδ ↦
      qhd_twoShock_nonexistence_of_nonpos_speed hp hgn hrh hL hs hε hδ,
   fun {_ _ _ _ _} hrh hL hs {_ _} hε hδ ↦
      qhd_oneShock_nonexistence_of_nonneg_speed hp hgn hrh hL hs hε hδ⟩

/-- **Concrete Figure 4 disproof of fixed-frame `Theorem 7` (`TQHD`, lines 1457–1463)** across all
four forbidden speed signs (`s = 0` and `s = -1` for Lax 2-shocks; `s = 0` and `s = 1` for Lax
1-shocks): on polytropic `p(ρ) = ρ^{7/5}` (`ρₗ = 3/2, ρᵣ = 1` and reflected `1 → 3/2`),
Galilean-boosted Euler shocks satisfy genuine nonlinearity, Rankine–Hugoniot, and Lax
admissibility, yet admit **no** fixed-frame QHD traveling wave for any `ε, δ > 0`, whereas the
rest frame admits traveling waves for every `ε, δ > 0`. -/
theorem erratum_qhd_tqhd_fig4_boost_disproof :
    let p : ℝ → ℝ := fun ρ ↦ ρ ^ (7 / 5 : ℝ)
    let ρₗ : ℝ := 3 / 2
    let ρᵣ : ℝ := 1
    ContDiffOn ℝ 2 p (Set.Ioi 0) ∧ HasEulerGenuineNonlinearity p ∧
      ∃ uₗ₀ s₀ : ℝ, 0 < uₗ₀ ∧ uₗ₀ < s₀ ∧
        IsEulerRankineHugoniot p ρₗ uₗ₀ ρᵣ 0 s₀ ∧
        IsEulerLaxTwoShock p ρₗ uₗ₀ ρᵣ 0 s₀ ∧
        IsEulerRankineHugoniot p ρₗ (uₗ₀ - s₀) ρᵣ (-s₀) 0 ∧
        IsEulerLaxTwoShock p ρₗ (uₗ₀ - s₀) ρᵣ (-s₀) 0 ∧
        IsEulerRankineHugoniot p ρₗ (uₗ₀ - (s₀ + 1)) ρᵣ (-(s₀ + 1)) (-1) ∧
        IsEulerLaxTwoShock p ρₗ (uₗ₀ - (s₀ + 1)) ρᵣ (-(s₀ + 1)) (-1) ∧
        IsEulerRankineHugoniot p ρᵣ 0 ρₗ (-uₗ₀) (-s₀) ∧
        IsEulerLaxOneShock p ρᵣ 0 ρₗ (-uₗ₀) (-s₀) ∧
        IsEulerRankineHugoniot p ρᵣ s₀ ρₗ (s₀ - uₗ₀) 0 ∧
        IsEulerLaxOneShock p ρᵣ s₀ ρₗ (s₀ - uₗ₀) 0 ∧
        IsEulerRankineHugoniot p ρᵣ (s₀ + 1) ρₗ (s₀ + 1 - uₗ₀) 1 ∧
        IsEulerLaxOneShock p ρᵣ (s₀ + 1) ρₗ (s₀ + 1 - uₗ₀) 1 ∧
        ∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
          (∃ ρ j : ℝ → ℝ, IsQHDTravelingWave p ε δ s₀ ρₗ uₗ₀ ρᵣ 0 ρ j) ∧
          (¬ ∃ ρ j : ℝ → ℝ, IsQHDTravelingWave p ε δ 0 ρₗ (uₗ₀ - s₀) ρᵣ (-s₀) ρ j) ∧
          (¬ ∃ ρ j : ℝ → ℝ,
            IsQHDTravelingWave p ε δ (-1) ρₗ (uₗ₀ - (s₀ + 1)) ρᵣ (-(s₀ + 1)) ρ j) ∧
          (∃ ρ j : ℝ → ℝ, IsQHDTravelingWave p ε δ (-s₀) ρᵣ 0 ρₗ (-uₗ₀) ρ j) ∧
          (¬ ∃ ρ j : ℝ → ℝ, IsQHDTravelingWave p ε δ 0 ρᵣ s₀ ρₗ (s₀ - uₗ₀) ρ j) ∧
          (¬ ∃ ρ j : ℝ → ℝ, IsQHDTravelingWave p ε δ 1 ρᵣ (s₀ + 1) ρₗ (s₀ + 1 - uₗ₀) ρ j) := by
  intro p ρₗ ρᵣ
  obtain ⟨hp_cd, hgn⟩ := hasEulerGenuineNonlinearity_rpow (by norm_num : (0 : ℝ) < 7 / 5)
  obtain ⟨uₗ₀, s₀, huₗ₀, huls₀, hrh0, hL0, _, hex_tw⟩ := qhd_polytropic_twoShock_witness
  have hp1 : ContDiffOn ℝ 1 p (Set.Ioi 0) := hp_cd.of_le (by norm_num)
  have h2_0 := euler_galilean_invariance (p := p) (-s₀)
    (ρₗ := ρₗ) (uₗ := uₗ₀) (ρᵣ := ρᵣ) (uᵣ := (0 : ℝ)) (s := s₀)
  simp only [← sub_eq_add_neg, zero_sub, sub_self] at h2_0
  have h2_neg1 := euler_galilean_invariance (p := p) (-(s₀ + 1))
    (ρₗ := ρₗ) (uₗ := uₗ₀) (ρᵣ := ρᵣ) (uᵣ := (0 : ℝ)) (s := s₀)
  have hsub1 : s₀ + -(s₀ + 1) = -1 := by ring
  simp only [← sub_eq_add_neg, zero_sub, hsub1] at h2_neg1
  have hrh2_0 : IsEulerRankineHugoniot p ρₗ (uₗ₀ - s₀) ρᵣ (-s₀) 0 := h2_0.2.1.mpr hrh0
  have hL2_0 : IsEulerLaxTwoShock p ρₗ (uₗ₀ - s₀) ρᵣ (-s₀) 0 := h2_0.2.2.2.mpr hL0
  have hrh2_n1 : IsEulerRankineHugoniot p ρₗ (uₗ₀ - (s₀ + 1)) ρᵣ (-(s₀ + 1)) (-1) :=
    h2_neg1.2.1.mpr hrh0
  have hL2_n1 : IsEulerLaxTwoShock p ρₗ (uₗ₀ - (s₀ + 1)) ρᵣ (-(s₀ + 1)) (-1) :=
    h2_neg1.2.2.2.mpr hL0
  have hrh1_neg : IsEulerRankineHugoniot p ρᵣ 0 ρₗ (-uₗ₀) (-s₀) := by
    simpa only [neg_zero] using euler_rh_reflect hrh0
  have hL1_neg : IsEulerLaxOneShock p ρᵣ 0 ρₗ (-uₗ₀) (-s₀) := by
    have hiff := euler_laxOneShock_iff_reflect (p := p)
      (ρₗ := ρᵣ) (uₗ := (0 : ℝ)) (ρᵣ := ρₗ) (uᵣ := -uₗ₀) (s := -s₀)
    simp only [neg_neg, neg_zero] at hiff
    exact hiff.mpr hL0
  have h1_0 := euler_galilean_invariance (p := p) s₀
    (ρₗ := ρᵣ) (uₗ := (0 : ℝ)) (ρᵣ := ρₗ) (uᵣ := -uₗ₀) (s := -s₀)
  simp only [zero_add, neg_add_cancel, show -uₗ₀ + s₀ = s₀ - uₗ₀ from by ring] at h1_0
  have h1_pos1 := euler_galilean_invariance (p := p) (s₀ + 1)
    (ρₗ := ρᵣ) (uₗ := (0 : ℝ)) (ρᵣ := ρₗ) (uᵣ := -uₗ₀) (s := -s₀)
  simp only [zero_add, show -s₀ + (s₀ + 1) = 1 from by ring,
    show -uₗ₀ + (s₀ + 1) = s₀ + 1 - uₗ₀ from by ring] at h1_pos1
  have hrh1_0 : IsEulerRankineHugoniot p ρᵣ s₀ ρₗ (s₀ - uₗ₀) 0 := h1_0.2.1.mpr hrh1_neg
  have hL1_0 : IsEulerLaxOneShock p ρᵣ s₀ ρₗ (s₀ - uₗ₀) 0 := h1_0.2.2.1.mpr hL1_neg
  have hrh1_p1 : IsEulerRankineHugoniot p ρᵣ (s₀ + 1) ρₗ (s₀ + 1 - uₗ₀) 1 :=
    h1_pos1.2.1.mpr hrh1_neg
  have hL1_p1 : IsEulerLaxOneShock p ρᵣ (s₀ + 1) ρₗ (s₀ + 1 - uₗ₀) 1 :=
    h1_pos1.2.2.1.mpr hL1_neg
  refine ⟨hp_cd, hgn, uₗ₀, s₀, huₗ₀, huls₀, hrh0, hL0, hrh2_0, hL2_0, hrh2_n1, hL2_n1,
    hrh1_neg, hL1_neg, hrh1_0, hL1_0, hrh1_p1, hL1_p1, fun {ε δ} hε hδ ↦ ?_⟩
  obtain ⟨ρ, j, htw, _⟩ := hex_tw hε hδ
  refine ⟨⟨ρ, j, htw⟩,
    qhd_twoShock_nonexistence_of_nonpos_speed hp_cd hgn hrh2_0 hL2_0 le_rfl hε hδ,
    qhd_twoShock_nonexistence_of_nonpos_speed hp_cd hgn hrh2_n1 hL2_n1 (by norm_num) hε hδ,
    ?_,
    qhd_oneShock_nonexistence_of_nonneg_speed hp_cd hgn hrh1_0 hL1_0 le_rfl hε hδ,
    qhd_oneShock_nonexistence_of_nonneg_speed hp_cd hgn hrh1_p1 hL1_p1 (by norm_num) hε hδ⟩
  refine ⟨fun τ ↦ ρ (-τ), fun τ ↦ -j (-τ), ?_⟩
  simpa only [neg_zero] using (isQHDTravelingWave_reflect_iff hp1 hε hδ hrh0).mp htw

end QHDTQHDNonexistenceErratum

end Papers.arxiv_2301_00197
