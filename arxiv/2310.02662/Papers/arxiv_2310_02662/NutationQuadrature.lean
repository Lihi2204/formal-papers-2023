module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shilun Li, "Dynamics and Probability in the
   Toss of a Coin with Symmetric Inhomogeneous Density", arXiv:2310.02662,
   https://arxiv.org/abs/2310.02662. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02662.Equidistribution

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Elementary
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Addition

/-!
# Nutation Quadrature, Period-Integral Negativity, and Non-Resonance Existence

Formalization of the energy-sphere quartic ODE (Eq. (27) and Eqs. (28)–(31)), the quarter-period
and full-period
quadrature formulas on $[0, \pi/2]$ for non-uniform acute trajectories, the strict negativity of
$\int_0^{T_1} \cos(2\varphi_1(t))\,dt$, and the unconditional existence of non-resonant acute
initial angles in Section 4 (`\label{sec::probability}`) of Shilun Li, *"Dynamics and Probability
in the Toss of a Coin with Symmetric Inhomogeneous Density"* (`arXiv:2310.02662v1`), in Lean with
standard axioms.

## Main declarations

- `coinQuarticA`, `coinQuarticBRepaired`, `coinQuarticCRepaired`, `repaired_eq24_lx_ly_sq`,
  `repaired_eq25_dz_sq`, `literal_eq24_eq25_quartic_false`: repaired energy-sphere elimination and
  quartic ODE for $l_z^b$, together with an explicit physical counterexample to the unshifted $a_0$
  coefficients in Eq. (27) and Eqs. (29)–(31).
- `coinD`, `coinRadicand`, `coinWeight`, `strictMonoOn_coinWeight`,
  `coinAngMomUnit_zero_phi_eq`, `hasDerivAt_coinPhi_and_quarterPeriod`,
  `quarterPeriod_integral_eq`, `fullPeriod_cos_two_integral_eq`,
  `coinPsi_coinPeriod_eq_quadrature`: exact quarter-period and full-period quadrature on
  $[0, \pi/2]$ for non-uniform acute trajectories.
- `cos_two_coinPhi_period_integral_neg`: for every non-uniform coin and every acute initial state
  $(\varphi_0, \theta_0)$ with $\theta_0 \in (0, \pi/2)$ and $0 < c_1$, the period integral
  $\int_0^{T_1} \cos(2\varphi_1(t))\,dt$ is strictly negative.
- `thetaCrit`, `thetaCrit_mem_Ioo`, `nutationC1_pos_of_lt_thetaCrit`,
  `exists_theta0_irrational_freqRatio`: unconditional existence of acute initial angles
  $\theta_0 \in (0, \pi/2)$ with $0 < c_1$ and irrational precession-to-nutation frequency ratio
  $\Delta_\psi / (2\pi)$ for every non-uniform coin.

## Source correspondence

- Section 4 (`\label{sec::probability}`):
  - Eq. (27) and Eqs. (28)–(31) (lines 440–451): `repaired_eq24_lx_ly_sq`, `repaired_eq25_dz_sq`,
    `literal_eq24_eq25_quartic_false`.
  - Non-resonance discussion (line 461): `exists_theta0_irrational_freqRatio`.
  - Non-uniform phase sojourn weight underlying the Section 4 limit analysis:
    `quarterPeriod_integral_eq`, `fullPeriod_cos_two_integral_eq`,
    `cos_two_coinPhi_period_integral_neg`.

## Formalization notes

- **Section 4, Eq. (27) and Eqs. (29)–(31) (lines 440, 449–451)**: after defining
  $a_0 = \sin^2\theta_0[I_x^{-1} - I_z^{-1} - (I_x^{-1} - I_y^{-1})\sin^2\varphi_0] =
  2E/\|\bm{L}\|^2 - I_z^{-1}$ in line 438, line 440 and lines 449–450 substitute $a_0$ where
  $2E/\|\bm{L}\|^2 = a_0 + I_z^{-1}$ is required, making the literal expressions for $(l_x^b)^2$
  and $(dl_z^b/dt)^2$ strictly negative at physical initial states
  (`literal_eq24_eq25_quartic_false`). See `Papers/arxiv-2310.02662/ProbabilityHeads.lean` and
  `README.md#formalization-notes` for the distributional counterexamples to Lemmas 4.2 and 4.3
  built on `cos_two_coinPhi_period_integral_neg`.
-/

@[expose] public section

namespace Papers.arxiv_2310_02662

open Filter Function MeasureTheory Set
open scoped Real Topology

/-! ### 1. Repaired Energy-Sphere Elimination and Eq. (27) / Eqs. (29)–(31) Counterexample -/

section QuarticIdentities

/-- Repaired quartic coefficient $A = -(I_x^{-1} - I_z^{-1})(I_y^{-1} - I_z^{-1})$. -/
noncomputable def coinQuarticA (c : CoinInertia) : ℝ :=
  -(c.Ix⁻¹ - c.Iz⁻¹) * (c.Iy⁻¹ - c.Iz⁻¹)

/-- Repaired quartic coefficient
$B = 2(I_x^{-1} - I_z^{-1})(I_y^{-1} - I_z^{-1}) - a_0(I_x^{-1} + I_y^{-1} - 2 I_z^{-1})$. -/
noncomputable def coinQuarticBRepaired (c : CoinInertia) (φ₀ θ₀ : ℝ) : ℝ :=
  2 * (c.Ix⁻¹ - c.Iz⁻¹) * (c.Iy⁻¹ - c.Iz⁻¹) -
    coinA0 c φ₀ θ₀ * (c.Ix⁻¹ + c.Iy⁻¹ - 2 * c.Iz⁻¹)

/-- Repaired quartic constant term
$C = -(a_0 - (I_x^{-1} - I_z^{-1}))(a_0 - (I_y^{-1} - I_z^{-1}))$. -/
noncomputable def coinQuarticCRepaired (c : CoinInertia) (φ₀ θ₀ : ℝ) : ℝ :=
  -(coinA0 c φ₀ θ₀ - (c.Ix⁻¹ - c.Iz⁻¹)) * (coinA0 c φ₀ θ₀ - (c.Iy⁻¹ - c.Iz⁻¹))

theorem coinQuarticA_def (c : CoinInertia) :
    coinQuarticA c = -(c.Ix⁻¹ - c.Iz⁻¹) * (c.Iy⁻¹ - c.Iz⁻¹) := rfl

theorem coinQuarticBRepaired_def (c : CoinInertia) (φ₀ θ₀ : ℝ) :
    coinQuarticBRepaired c φ₀ θ₀ =
      2 * (c.Ix⁻¹ - c.Iz⁻¹) * (c.Iy⁻¹ - c.Iz⁻¹) -
        coinA0 c φ₀ θ₀ * (c.Ix⁻¹ + c.Iy⁻¹ - 2 * c.Iz⁻¹) := rfl

theorem coinQuarticCRepaired_def (c : CoinInertia) (φ₀ θ₀ : ℝ) :
    coinQuarticCRepaired c φ₀ θ₀ =
      -(coinA0 c φ₀ θ₀ - (c.Ix⁻¹ - c.Iz⁻¹)) * (coinA0 c φ₀ θ₀ - (c.Iy⁻¹ - c.Iz⁻¹)) := rfl

/-- **Repaired Eq. (27)**: exact expression of $(l_x^b)^2$ and $(l_y^b)^2$ in terms of $z = l_z^b$
and $a_0 = 2E/\|\bm{L}\|^2 - I_z^{-1}$ along `coinAngMomUnit`. -/
theorem repaired_eq24_lx_ly_sq {c : CoinInertia} (hc : c.IsNonUniform)
    (normL φ₀ θ₀ t : ℝ) :
    let l := coinAngMomUnit c normL φ₀ θ₀ t
    l 0 ^ 2 =
        (coinA0 c φ₀ θ₀ + c.Iz⁻¹ - c.Iy⁻¹ + (c.Iy⁻¹ - c.Iz⁻¹) * l 2 ^ 2) /
          (c.Ix⁻¹ - c.Iy⁻¹) ∧
      l 1 ^ 2 =
        (-coinA0 c φ₀ θ₀ - c.Iz⁻¹ + c.Ix⁻¹ - (c.Ix⁻¹ - c.Iz⁻¹) * l 2 ^ 2) /
          (c.Ix⁻¹ - c.Iy⁻¹) := by
  intro l
  obtain ⟨hl_sol, _, hl_unit⟩ := isBodyAngMomSolution_smul_coinAngMomUnit (Or.inr hc) 1 φ₀ θ₀
  have hl1_sol : IsBodyAngMomSolution c (coinAngMomUnit c 1 φ₀ θ₀) := by
    simpa [one_smul] using hl_sol
  have hscale : l = coinAngMomUnit c 1 φ₀ θ₀ (normL * t) :=
    coinAngMomUnit_eq_one_mul c normL φ₀ θ₀ t
  have hunit : l 0 ^ 2 + l 1 ^ 2 + l 2 ^ 2 = 1 := by
    have hd := hl_unit (normL * t)
    rw [← hscale] at hd
    simp only [dotProduct, Fin.sum_univ_three] at hd
    linarith [show l 0 * l 0 = l 0 ^ 2 by ring, show l 1 * l 1 = l 1 ^ 2 by ring,
      show l 2 * l 2 = l 2 ^ 2 by ring]
  have hE : l 0 ^ 2 * c.Ix⁻¹ + l 1 ^ 2 * c.Iy⁻¹ + l 2 ^ 2 * c.Iz⁻¹ =
      coinA0 c φ₀ θ₀ + c.Iz⁻¹ := by
    have hconst := hl1_sol.rotEnergy_const (normL * t) 0
    rw [← hscale, coinAngMomUnit_zero] at hconst
    simp only [rotEnergy_apply, div_eq_mul_inv, unitAngMomBody_zero, unitAngMomBody_one,
      unitAngMomBody_two, mul_pow, Real.cos_sq' φ₀, Real.cos_sq' θ₀] at hconst
    rw [coinA0_def]
    linarith
  have hne : c.Ix⁻¹ - c.Iy⁻¹ ≠ 0 := hc.inv_ix_sub_inv_iy_pos.ne'
  refine ⟨?_, ?_⟩
  · rw [eq_div_iff hne]
    linear_combination hE - c.Iy⁻¹ * hunit
  · rw [eq_div_iff hne]
    linear_combination c.Ix⁻¹ * hunit - hE

/-- **Repaired Eqs. (28)–(31)**: along `coinAngMomUnit c normL φ₀ θ₀`, the vertical component
$z(t) = l_z^b(t)$ satisfies
$(\dot{z}(t))^2 = \|\bm{L}\|^2 (A z(t)^4 + B_{\mathrm{rep}} z(t)^2 + C_{\mathrm{rep}})$. -/
theorem repaired_eq25_dz_sq {c : CoinInertia} (hc : c.IsNonUniform)
    (normL φ₀ θ₀ t : ℝ) :
    let z : ℝ → ℝ := fun s ↦ coinAngMomUnit c normL φ₀ θ₀ s 2
    deriv z t ^ 2 =
      normL ^ 2 * (coinQuarticA c * z t ^ 4 +
        coinQuarticBRepaired c φ₀ θ₀ * z t ^ 2 + coinQuarticCRepaired c φ₀ θ₀) := by
  intro z
  obtain ⟨hl_sol, _, _⟩ := isBodyAngMomSolution_smul_coinAngMomUnit (Or.inr hc) 1 φ₀ θ₀
  have hl1_sol : IsBodyAngMomSolution c (coinAngMomUnit c 1 φ₀ θ₀) := by
    simpa [one_smul] using hl_sol
  have hz_eq : z = fun s ↦ coinAngMomUnit c 1 φ₀ θ₀ (normL * s) 2 := by
    ext s; exact congrFun (coinAngMomUnit_eq_one_mul c normL φ₀ θ₀ s) 2
  have hd1 := (hl1_sol (normL * t)).2.2
  have hdz : HasDerivAt z (normL * ((c.Iy⁻¹ - c.Ix⁻¹) *
      coinAngMomUnit c normL φ₀ θ₀ t 0 * coinAngMomUnit c normL φ₀ θ₀ t 1)) t := by
    rw [hz_eq]
    have hc_d := hd1.comp t ((hasDerivAt_id t).const_mul normL)
    refine hc_d.congr_deriv ?_
    rw [← coinAngMomUnit_eq_one_mul c normL φ₀ θ₀ t]
    ring
  rw [hdz.deriv]
  obtain ⟨hx2, hy2⟩ := repaired_eq24_lx_ly_sq hc normL φ₀ θ₀ t
  set lx := coinAngMomUnit c normL φ₀ θ₀ t 0
  set ly := coinAngMomUnit c normL φ₀ θ₀ t 1
  have hprod : (c.Iy⁻¹ - c.Ix⁻¹) ^ 2 * lx ^ 2 * ly ^ 2 =
      (coinA0 c φ₀ θ₀ + c.Iz⁻¹ - c.Iy⁻¹ + (c.Iy⁻¹ - c.Iz⁻¹) * z t ^ 2) *
        (-coinA0 c φ₀ θ₀ - c.Iz⁻¹ + c.Ix⁻¹ - (c.Ix⁻¹ - c.Iz⁻¹) * z t ^ 2) := by
    have hne : c.Ix⁻¹ - c.Iy⁻¹ ≠ 0 := hc.inv_ix_sub_inv_iy_pos.ne'
    rw [hx2, hy2]
    field_simp [hne]; ring
  calc
    (normL * ((c.Iy⁻¹ - c.Ix⁻¹) * lx * ly)) ^ 2
      = normL ^ 2 * ((c.Iy⁻¹ - c.Ix⁻¹) ^ 2 * lx ^ 2 * ly ^ 2) := by ring
    _ = normL ^ 2 * (coinQuarticA c * z t ^ 4 +
          coinQuarticBRepaired c φ₀ θ₀ * z t ^ 2 + coinQuarticCRepaired c φ₀ θ₀) := by
        rw [hprod, coinQuarticA_def, coinQuarticBRepaired_def, coinQuarticCRepaired_def]
        ring

/-- **Compiled-source counterexample to literal Eq. (27) and Eqs. (29)–(31) (`main.tex` lines
440, 449–451)**:
for the physical non-uniform coin $c = (1, 2, 3)$ and initial angles
$(\varphi_0, \theta_0) = (0, \pi/4) \in \mathbb{R} \times (0, \pi)$, the literal right-hand side of
Eq. (27) for $(l_x^b(0))^2$ evaluates to $-1/6 < 0$ (whereas $(l_x^b(0))^2 = 1/2$), and the literal
quartic $A z^4 + B_{\mathrm{lit}} z^2 + C_{\mathrm{lit}}$ of Eqs. (29)–(31) at $z = l_z^b(0)$
evaluates
to $-1/36 < 0$ (whereas $(\dot{l}_z^b(0))^2 = 0$). -/
theorem literal_eq24_eq25_quartic_false :
    ∃ (c : CoinInertia) (φ₀ θ₀ : ℝ),
      c.IsNonUniform ∧ θ₀ ∈ Set.Ioo 0 Real.pi ∧
        let a₀ := coinA0 c φ₀ θ₀
        let z := coinAngMomUnit c 1 φ₀ θ₀ 0 2
        let lx_sq_lit := (a₀ - c.Iy⁻¹ + (c.Iy⁻¹ - c.Iz⁻¹) * z ^ 2) / (c.Ix⁻¹ - c.Iy⁻¹)
        let A := -(c.Ix⁻¹ - c.Iz⁻¹) * (c.Iy⁻¹ - c.Iz⁻¹)
        let B_lit := (2 * c.Iz - c.Ix - c.Iy) / (c.Ix * c.Iy * c.Iz) -
          a₀ * (c.Ix⁻¹ + c.Iy⁻¹ - 2 * c.Iz⁻¹)
        let C_lit := -(a₀ - c.Ix⁻¹) * (a₀ - c.Iy⁻¹)
        lx_sq_lit < 0 ∧ lx_sq_lit ≠ coinAngMomUnit c 1 φ₀ θ₀ 0 0 ^ 2 ∧
          A * z ^ 4 + B_lit * z ^ 2 + C_lit < 0 := by
  refine ⟨⟨1, 2, 3⟩, 0, Real.pi / 4, ?_, ?_, ?_⟩
  · rw [CoinInertia.isNonUniform_iff]; norm_num
  · constructor <;> linarith [Real.pi_pos]
  · have hsin : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
      rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hcos : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
      rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hz2 : coinAngMomUnit ⟨1, 2, 3⟩ 1 0 (Real.pi / 4) 0 2 ^ 2 = 1 / 2 := by
      rw [coinAngMomUnit_zero, unitAngMomBody_two, hcos]
    have hx2 : coinAngMomUnit ⟨1, 2, 3⟩ 1 0 (Real.pi / 4) 0 0 ^ 2 = 1 / 2 := by
      rw [coinAngMomUnit_zero, unitAngMomBody_zero, Real.cos_zero, one_mul, hsin]
    have ha0 : coinA0 ⟨1, 2, 3⟩ 0 (Real.pi / 4) = 1 / 3 := by
      rw [coinA0_def, hsin, Real.sin_zero]; norm_num
    have hz4 : coinAngMomUnit ⟨1, 2, 3⟩ 1 0 (Real.pi / 4) 0 2 ^ 4 = 1 / 4 := by
      calc coinAngMomUnit ⟨1, 2, 3⟩ 1 0 (Real.pi / 4) 0 2 ^ 4
          = (coinAngMomUnit ⟨1, 2, 3⟩ 1 0 (Real.pi / 4) 0 2 ^ 2) ^ 2 := by ring
        _ = 1 / 4 := by rw [hz2]; norm_num
    dsimp only
    rw [ha0, hz2, hx2, hz4]
    norm_num

end QuarticIdentities

/-! ### 2. Quarter-Period Quadrature and Strict Negativity of $\int_0^{T_1} \cos(2\varphi_1)$ -/

section QuarterPeriodQuadrature

private lemma coin_twoK_eq {c : CoinInertia} (hc : c.IsNonUniform) (φ₀ θ₀ : ℝ) :
    Dynamics.rotKineticEnergyTwo c.vec (fun i ↦ coinAngMomUnit c 1 φ₀ θ₀ 0 i / c.vec i) =
      2 * rotEnergy c (unitAngMomBody φ₀ θ₀) := by
  obtain ⟨hx, hy, hz⟩ := hc.isPhysical
  simp only [Dynamics.rotKineticEnergyTwo_apply, CoinInertia.vec_zero, CoinInertia.vec_one,
    CoinInertia.vec_two, rotEnergy_apply, coinAngMomUnit_zero, div_eq_mul_inv]
  field_simp [hx.ne', hy.ne', hz.ne']

private lemma nutationC1_mul_eq_rotEnergy {c : CoinInertia} (hc : c.IsNonUniform)
    (φ₀ θ₀ : ℝ) :
    (c.Iy⁻¹ - c.Iz⁻¹) * nutationC1 c φ₀ θ₀ =
      c.Iy⁻¹ - 2 * rotEnergy c (unitAngMomBody φ₀ θ₀) := by
  rw [nutationC1_def, rotEnergy_apply, unitAngMomBody_zero, unitAngMomBody_one,
    unitAngMomBody_two, mul_pow, mul_pow, Real.cos_sq' φ₀, Real.cos_sq' θ₀]
  field_simp [hc.inv_iy_sub_inv_iz_pos.ne', hc.isPhysical.1.ne', hc.isPhysical.2.1.ne',
    hc.isPhysical.2.2.ne', (sub_pos.mpr hc.2.2).ne']
  ring

/-- Positive denominator $D(u) = I_x^{-1} - I_z^{-1} - (I_x^{-1} - I_y^{-1})\sin^2 u =
\cos^2 u / I_x + \sin^2 u / I_y - 1 / I_z$. -/
noncomputable def coinD (c : CoinInertia) (u : ℝ) : ℝ :=
  c.Ix⁻¹ - c.Iz⁻¹ - (c.Ix⁻¹ - c.Iy⁻¹) * Real.sin u ^ 2

/-- Radicand $R(u) = D(u)\,(D(u) - a_0(0, \theta_0))$ governing
$\dot{\varphi}_1 = \sqrt{R(\varphi_1)}$ along acute trajectories with $\varphi_0 = 0$. -/
noncomputable def coinRadicand (c : CoinInertia) (θ₀ u : ℝ) : ℝ :=
  coinD c u * (coinD c u - coinA0 c 0 θ₀)

/-- Quarter-period sojourn weight $w(u) = (\sqrt{R(u)})^{-1}$ on $[0, \pi/2]$. -/
noncomputable def coinWeight (c : CoinInertia) (θ₀ u : ℝ) : ℝ :=
  (Real.sqrt (coinRadicand c θ₀ u))⁻¹

theorem coinD_def (c : CoinInertia) (u : ℝ) :
    coinD c u = c.Ix⁻¹ - c.Iz⁻¹ - (c.Ix⁻¹ - c.Iy⁻¹) * Real.sin u ^ 2 := rfl

theorem coinRadicand_def (c : CoinInertia) (θ₀ u : ℝ) :
    coinRadicand c θ₀ u = coinD c u * (coinD c u - coinA0 c 0 θ₀) := rfl

theorem coinWeight_def (c : CoinInertia) (θ₀ u : ℝ) :
    coinWeight c θ₀ u = (Real.sqrt (coinRadicand c θ₀ u))⁻¹ := rfl

theorem coinD_eq_trig (c : CoinInertia) (u : ℝ) :
    Real.cos u ^ 2 / c.Ix + Real.sin u ^ 2 / c.Iy - c.Iz⁻¹ = coinD c u := by
  rw [coinD_def, Real.cos_sq' u, div_eq_mul_inv, div_eq_mul_inv]; ring

theorem coinD_ge_inv_iy_sub_inv_iz {c : CoinInertia} (hc : c.IsNonUniform) (u : ℝ) :
    c.Iy⁻¹ - c.Iz⁻¹ ≤ coinD c u := by
  rw [coinD_def]
  have hle := mul_le_of_le_one_right hc.inv_ix_sub_inv_iy_pos.le (Real.sin_sq_le_one u)
  linarith

theorem coinD_pos {c : CoinInertia} (hc : c.IsNonUniform) (u : ℝ) : 0 < coinD c u :=
  hc.inv_iy_sub_inv_iz_pos.trans_le (coinD_ge_inv_iy_sub_inv_iz hc u)

theorem coinD_sub_coinA0_ge {c : CoinInertia} (hc : c.IsNonUniform) (θ₀ : ℝ) (u : ℝ) :
    (c.Iy⁻¹ - c.Iz⁻¹) * nutationC1 c 0 θ₀ ≤ coinD c u - coinA0 c 0 θ₀ := by
  have h1 : coinA0 c 0 θ₀ = (c.Iy⁻¹ - c.Iz⁻¹) * (1 - nutationC1 c 0 θ₀) := by
    rw [nutationC1_def, coinA0_def, Real.cos_zero, Real.sin_zero, Real.cos_sq' θ₀]
    field_simp [hc.inv_iy_sub_inv_iz_pos.ne']
    ring
  linarith [coinD_ge_inv_iy_sub_inv_iz hc u]

theorem coinRadicand_pos {c : CoinInertia} (hc : c.IsNonUniform) {θ₀ : ℝ}
    (hc1 : 0 < nutationC1 c 0 θ₀) (u : ℝ) : 0 < coinRadicand c θ₀ u := by
  rw [coinRadicand_def]
  have hsub : 0 < coinD c u - coinA0 c 0 θ₀ :=
    lt_of_lt_of_le (mul_pos hc.inv_iy_sub_inv_iz_pos hc1) (coinD_sub_coinA0_ge hc θ₀ u)
  exact mul_pos (coinD_pos hc u) hsub

theorem coinWeight_pos {c : CoinInertia} (hc : c.IsNonUniform) {θ₀ : ℝ}
    (hc1 : 0 < nutationC1 c 0 θ₀) (u : ℝ) : 0 < coinWeight c θ₀ u :=
  inv_pos.mpr (Real.sqrt_pos.mpr (coinRadicand_pos hc hc1 u))

theorem continuous_coinWeight {c : CoinInertia} (hc : c.IsNonUniform) {θ₀ : ℝ}
    (hc1 : 0 < nutationC1 c 0 θ₀) : Continuous (coinWeight c θ₀) := by
  have hD : Continuous (coinD c) := by unfold coinD; fun_prop
  have hR : Continuous (coinRadicand c θ₀) := hD.mul (hD.sub continuous_const)
  exact (Real.continuous_sqrt.comp hR).inv₀ fun u ↦
    (Real.sqrt_pos.mpr (coinRadicand_pos hc hc1 u)).ne'

/-- Strict increase of `coinWeight c θ₀` on $[0, \pi/2]$ in the non-uniform acute regime:
the precession-nutation orbit lingers strictly longer near $\varphi = \pi/2$ than near
$\varphi = 0$. -/
theorem strictMonoOn_coinWeight {c : CoinInertia} (hc : c.IsNonUniform) {θ₀ : ℝ}
    (hc1 : 0 < nutationC1 c 0 θ₀) :
    StrictMonoOn (coinWeight c θ₀) (Set.Icc 0 (Real.pi / 2)) := by
  intro u hu v hv huv
  have hsin_lt : Real.sin u < Real.sin v :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hu.1, Real.pi_pos]) hv.2 huv
  have hsin_nn : 0 ≤ Real.sin u :=
    Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (by linarith [hu.2, Real.pi_pos])
  have hsq_lt : Real.sin u ^ 2 < Real.sin v ^ 2 :=
    (sq_lt_sq₀ hsin_nn (hsin_nn.trans hsin_lt.le)).mpr hsin_lt
  have hD_lt : coinD c v < coinD c u := by
    rw [coinD_def, coinD_def]
    linarith [mul_lt_mul_of_pos_left hsq_lt hc.inv_ix_sub_inv_iy_pos]
  have hDv_pos : 0 < coinD c v := coinD_pos hc v
  have hsub_pos : 0 < coinD c v - coinA0 c 0 θ₀ :=
    lt_of_lt_of_le (mul_pos hc.inv_iy_sub_inv_iz_pos hc1) (coinD_sub_coinA0_ge hc θ₀ v)
  have hR_lt : coinRadicand c θ₀ v < coinRadicand c θ₀ u := by
    rw [coinRadicand_def, coinRadicand_def]
    exact mul_lt_mul'' hD_lt (by linarith) hDv_pos.le hsub_pos.le
  exact inv_strictAnti₀ (Real.sqrt_pos.mpr (coinRadicand_pos hc hc1 v))
    (Real.sqrt_lt_sqrt (coinRadicand_pos hc hc1 v).le hR_lt)

/-- Explicit phase-eliminated Jacobi representation of `coinAngMomUnit c 1 0 θ₀` when
$\theta_0 \in (0, \pi/2)$ and $0 < c_1$: $u_0$ and sign ambiguities cancel identically, giving
$(I_x A_0 \mathrm{cn}(\alpha_0 t, k),\; I_y A_1 \mathrm{sn}(\alpha_0 t, k),\;
I_z A_2 \mathrm{dn}(\alpha_0 t, k))$. -/
theorem coinAngMomUnit_zero_phi_eq {c : CoinInertia} (hc : c.IsNonUniform)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 (Real.pi / 2)) (hc1 : 0 < nutationC1 c 0 θ₀) (t : ℝ) :
    let twoK := 2 * rotEnergy c (unitAngMomBody 0 θ₀)
    let k := Dynamics.ellipticModulus c.vec twoK 1
    let α₀ := Dynamics.eulerRate c.vec twoK 1
    coinAngMomUnit c 1 0 θ₀ t 0 =
        c.Ix * Dynamics.eulerAmp₀ c.vec twoK 1 * TauCeti.Real.jacobiCn k (α₀ * t) ∧
      coinAngMomUnit c 1 0 θ₀ t 1 =
        c.Iy * Dynamics.eulerAmp₁ c.vec twoK 1 * TauCeti.Real.jacobiSn k (α₀ * t) ∧
      coinAngMomUnit c 1 0 θ₀ t 2 =
        c.Iz * Dynamics.eulerAmp₂ c.vec twoK 1 * TauCeti.Real.jacobiDn k (α₀ * t) := by
  intro twoK k α₀
  have hθ_pi : θ₀ ∈ Set.Ioo 0 Real.pi := ⟨hθ₀.1, by linarith [hθ₀.2, Real.pi_pos]⟩
  have hc2 : 0 < nutationC2 c 0 θ₀ :=
    hc1.trans_le ((nutationC1_le_nutationC2 hc 0 θ₀).1.trans
      (nutationC1_le_nutationC2 hc 0 θ₀).2.1)
  obtain ⟨sx, sz, u₀, hsx, hsz, hlow, hhigh, _, hk_lt, _, hcurve⟩ :=
    coinAngMomUnit_eulerJacobiCurve hc 0 θ₀ hθ_pi hc1.ne' hc2
  obtain ⟨hx, hy, hz⟩ := hc.isPhysical
  have h2K : Dynamics.rotKineticEnergyTwo c.vec
      (fun i ↦ coinAngMomUnit c 1 0 θ₀ 0 i / c.vec i) = twoK := coin_twoK_eq hc 0 θ₀
  rw [h2K] at hlow hhigh hk_lt
  have hk2 : k ^ 2 < 1 := hk_lt.mp hc1
  have hA0_pos := Dynamics.eulerAmp₀_pos (I := c.vec) hx hc.2.1 hc.2.2 hhigh
  have hA1_pos := Dynamics.eulerAmp₁_pos (I := c.vec) hx hc.2.1 hc.2.2 hhigh
  have hA2_pos := Dynamics.eulerAmp₂_pos (I := c.vec) hx hc.2.1 hc.2.2 hlow
  have hl_curve : ∀ s i, coinAngMomUnit c 1 0 θ₀ s i =
      c.vec i * Dynamics.eulerJacobiCurve c.vec twoK 1 sx sz u₀ s i := fun s i ↦ by
    have h := congrFun (hcurve s) i
    dsimp only at h
    rw [h2K] at h
    have hi : c.vec i ≠ 0 := by fin_cases i <;> [exact hx.ne'; exact hy.ne'; exact hz.ne']
    rw [(div_eq_iff hi).mp h, mul_comm]
  have hsn0 : TauCeti.Real.jacobiSn k u₀ = 0 := by
    have h1 := hl_curve 0 1
    rw [coinAngMomUnit_zero, unitAngMomBody_one, Real.sin_zero, zero_mul, CoinInertia.vec_one,
      Dynamics.eulerJacobiCurve_apply_one, mul_zero, zero_add,
      TauCeti.Real.jacobiSnExt_of_sq_lt_one hk2] at h1
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_left hy.ne')).resolve_left hA1_pos.ne'
  have hdn0 : TauCeti.Real.jacobiDn k u₀ = 1 := by
    have hd_sq := TauCeti.Real.jacobiDn_sq hk2.le u₀
    rw [hsn0, zero_pow two_ne_zero, mul_zero, sub_zero] at hd_sq
    have hd_pos := TauCeti.Real.jacobiDn_pos hk2 u₀
    nlinarith [sq_eq_one_iff.mp hd_sq]
  have hsz1 : sz = 1 := by
    have h2 := hl_curve 0 2
    rw [coinAngMomUnit_zero, unitAngMomBody_two, CoinInertia.vec_two,
      Dynamics.eulerJacobiCurve_apply_two, mul_zero, zero_add,
      TauCeti.Real.jacobiDnExt_of_sq_lt_one hk2, hdn0, mul_one] at h2
    have hcos_pos : 0 < Real.cos θ₀ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ₀.1, Real.pi_pos], hθ₀.2⟩
    have hpos : 0 < sz := by
      have hm : 0 < c.Iz * (sz * Dynamics.eulerAmp₂ c.vec twoK 1) := h2 ▸ hcos_pos
      have hm2 : 0 < sz * Dynamics.eulerAmp₂ c.vec twoK 1 := (mul_pos_iff_of_pos_left hz).mp hm
      exact (mul_pos_iff_of_pos_right hA2_pos).mp hm2
    rcases sq_eq_one_iff.mp hsz with rfl | rfl
    · rfl
    · linarith
  have hcn0_sq : TauCeti.Real.jacobiCn k u₀ ^ 2 = 1 := by
    have hsc := TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq k u₀
    rw [hsn0, zero_pow two_ne_zero, zero_add] at hsc; exact hsc
  have hsx_cn0 : sx * TauCeti.Real.jacobiCn k u₀ = 1 := by
    have h0 := hl_curve 0 0
    rw [coinAngMomUnit_zero, unitAngMomBody_zero, Real.cos_zero, one_mul, CoinInertia.vec_zero,
      Dynamics.eulerJacobiCurve_apply_zero, mul_zero, zero_add,
      TauCeti.Real.jacobiCnExt_of_sq_lt_one hk2] at h0
    have hsin_pos : 0 < Real.sin θ₀ := Real.sin_pos_of_pos_of_lt_pi hθ_pi.1 hθ_pi.2
    have hprod_sq : (sx * TauCeti.Real.jacobiCn k u₀) ^ 2 = 1 := by
      rw [mul_pow, hsx, hcn0_sq, one_mul]
    have hprod_pos : 0 < sx * TauCeti.Real.jacobiCn k u₀ := by
      have hrew : c.Ix * (sx * Dynamics.eulerAmp₀ c.vec twoK 1 * TauCeti.Real.jacobiCn k u₀) =
          (c.Ix * Dynamics.eulerAmp₀ c.vec twoK 1) * (sx * TauCeti.Real.jacobiCn k u₀) := by ring
      rw [hrew] at h0
      exact (mul_pos_iff_of_pos_left (mul_pos hx hA0_pos)).mp (h0 ▸ hsin_pos)
    rcases sq_eq_one_iff.mp hprod_sq with h1 | hm1
    · exact h1
    · linarith
  have hcn_sx : ∀ w, TauCeti.Real.jacobiCn k (sx * w) = TauCeti.Real.jacobiCn k w := fun w ↦ by
    rcases sq_eq_one_iff.mp hsx with h1 | hm1
    · rw [h1, one_mul]
    · rw [hm1, neg_one_mul, TauCeti.Real.jacobiCn_neg]
  have hsn_sx : ∀ w, TauCeti.Real.jacobiSn k (sx * w) = sx * TauCeti.Real.jacobiSn k w := fun w ↦ by
    rcases sq_eq_one_iff.mp hsx with h1 | hm1
    · rw [h1, one_mul, one_mul]
    · rw [hm1, neg_one_mul, neg_one_mul, TauCeti.Real.jacobiSn_neg]
  have hdn_sx : ∀ w, TauCeti.Real.jacobiDn k (sx * w) = TauCeti.Real.jacobiDn k w := fun w ↦ by
    rcases sq_eq_one_iff.mp hsx with h1 | hm1
    · rw [h1, one_mul]
    · rw [hm1, neg_one_mul, TauCeti.Real.jacobiDn_neg]
  refine ⟨?_, ?_, ?_⟩
  · rw [hl_curve t 0, CoinInertia.vec_zero, Dynamics.eulerJacobiCurve_apply_zero, hsz1, mul_one,
      TauCeti.Real.jacobiCnExt_of_sq_lt_one hk2, add_comm _ u₀, TauCeti.Real.jacobiCn_add hk2]
    change c.Ix * (sx * Dynamics.eulerAmp₀ c.vec twoK 1 *
      ((TauCeti.Real.jacobiCn k u₀ * TauCeti.Real.jacobiCn k (sx * α₀ * t) -
        TauCeti.Real.jacobiSn k u₀ * TauCeti.Real.jacobiDn k u₀ *
          TauCeti.Real.jacobiSn k (sx * α₀ * t) * TauCeti.Real.jacobiDn k (sx * α₀ * t)) /
        (1 - k ^ 2 * TauCeti.Real.jacobiSn k u₀ ^ 2 *
          TauCeti.Real.jacobiSn k (sx * α₀ * t) ^ 2))) = _
    simp only [hsn0, hdn0, zero_pow two_ne_zero, mul_zero, zero_mul, sub_zero, div_one,
      mul_assoc sx α₀ t, hcn_sx]
    linear_combination c.Ix * Dynamics.eulerAmp₀ c.vec twoK 1 *
      TauCeti.Real.jacobiCn k (α₀ * t) * hsx_cn0
  · rw [hl_curve t 1, CoinInertia.vec_one, Dynamics.eulerJacobiCurve_apply_one, hsz1, mul_one,
      TauCeti.Real.jacobiSnExt_of_sq_lt_one hk2, add_comm _ u₀, TauCeti.Real.jacobiSn_add hk2]
    change c.Iy * (Dynamics.eulerAmp₁ c.vec twoK 1 *
      ((TauCeti.Real.jacobiSn k u₀ * TauCeti.Real.jacobiCn k (sx * α₀ * t) *
          TauCeti.Real.jacobiDn k (sx * α₀ * t) +
        TauCeti.Real.jacobiSn k (sx * α₀ * t) * TauCeti.Real.jacobiCn k u₀ *
          TauCeti.Real.jacobiDn k u₀) /
        (1 - k ^ 2 * TauCeti.Real.jacobiSn k u₀ ^ 2 *
          TauCeti.Real.jacobiSn k (sx * α₀ * t) ^ 2))) = _
    simp only [hsn0, hdn0, zero_pow two_ne_zero, mul_zero, zero_mul, sub_zero, zero_add, div_one,
      mul_one, mul_assoc sx α₀ t, hsn_sx]
    linear_combination c.Iy * Dynamics.eulerAmp₁ c.vec twoK 1 *
      TauCeti.Real.jacobiSn k (α₀ * t) * hsx_cn0
  · rw [hl_curve t 2, CoinInertia.vec_two, Dynamics.eulerJacobiCurve_apply_two, hsz1, mul_one,
      one_mul, TauCeti.Real.jacobiDnExt_of_sq_lt_one hk2, add_comm _ u₀,
      TauCeti.Real.jacobiDn_add hk2]
    change c.Iz * (Dynamics.eulerAmp₂ c.vec twoK 1 *
      ((TauCeti.Real.jacobiDn k u₀ * TauCeti.Real.jacobiDn k (sx * α₀ * t) -
        k ^ 2 * TauCeti.Real.jacobiSn k u₀ * TauCeti.Real.jacobiCn k u₀ *
          TauCeti.Real.jacobiSn k (sx * α₀ * t) * TauCeti.Real.jacobiCn k (sx * α₀ * t)) /
        (1 - k ^ 2 * TauCeti.Real.jacobiSn k u₀ ^ 2 *
          TauCeti.Real.jacobiSn k (sx * α₀ * t) ^ 2))) = _
    simp only [hsn0, hdn0, zero_pow two_ne_zero, mul_zero, zero_mul, sub_zero, div_one, one_mul,
      mul_assoc sx α₀ t, hdn_sx]
    ring

/-- Autonomous first-order ODE $\dot{\varphi}_1(t) = \sqrt{R(\varphi_1(t))}$ and quarter-period
endpoint $\varphi_1(T_1 / 4) = \pi / 2$ when $\varphi_0 = 0$, $\theta_0 \in (0, \pi/2)$, and
$0 < c_1$. -/
theorem hasDerivAt_coinPhi_and_quarterPeriod {c : CoinInertia} (hc : c.IsNonUniform)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 (Real.pi / 2)) (hc1 : 0 < nutationC1 c 0 θ₀) :
    (∀ t, HasDerivAt (coinPhi c 1 0 θ₀)
      (Real.sqrt (coinRadicand c θ₀ (coinPhi c 1 0 θ₀ t))) t) ∧
      coinPhi c 1 0 θ₀ 0 = 0 ∧
      coinPhi c 1 0 θ₀ (coinPeriod c 0 θ₀ / 4) = Real.pi / 2 := by
  have hθ_pi : θ₀ ∈ Set.Ioo 0 Real.pi := ⟨hθ₀.1, by linarith [hθ₀.2, Real.pi_pos]⟩
  obtain ⟨hsol, hθ_mem, hrecon⟩ := isEulerAngleSolution_coinAngles (Or.inr hc) 1 0 hθ_pi 0
  have hderiv : ∀ t, HasDerivAt (coinPhi c 1 0 θ₀)
      (Real.sqrt (coinRadicand c θ₀ (coinPhi c 1 0 θ₀ t))) t := fun t ↦ by
    have hd := hsol.2.1 t
    refine hd.congr_deriv ?_
    rw [one_mul, one_div, coinD_eq_trig]
    set φt := coinPhi c 1 0 θ₀ t
    set θt := coinTheta c 1 0 θ₀ t
    have hθ_bds := (coinTheta_mem_Icc hc 1 0 hθ_pi t).1
    have hmax_lt : thetaMax c 0 θ₀ < Real.pi / 2 := by
      rw [thetaMax_def]
      have hnot_neg : ¬ nutationC1 c 0 θ₀ < 0 := not_lt.mpr hc1.le
      simp only [hnot_neg, ↓reduceIte, hθ₀.2.le]
      exact Real.arccos_lt_pi_div_two.mpr (Real.sqrt_pos.mpr hc1)
    have hcos_pos : 0 < Real.cos θt :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(hθ_mem t).1, Real.pi_pos], hθ_bds.2.trans_lt hmax_lt⟩
    have hid := sin_sq_coinTheta_mul_eq_coinA0 (Or.inr hc) 1 0 hθ_pi t
    change Real.sin θt ^ 2 * coinD c φt = coinA0 c 0 θ₀ at hid
    have hD_pos : 0 < coinD c φt := coinD_pos hc φt
    have hsq_eq : (Real.cos θt * coinD c φt) ^ 2 = coinRadicand c θ₀ φt := by
      rw [coinRadicand_def, mul_pow, Real.cos_sq' θt]
      linear_combination -coinD c φt * hid
    rw [← hsq_eq, Real.sqrt_sq (mul_pos hcos_pos hD_pos).le]
  have hφ0 : coinPhi c 1 0 θ₀ 0 = 0 := (coinAngles_zero c 1 0 ⟨hθ_pi.1.le, hθ_pi.2.le⟩ 0).1
  refine ⟨hderiv, hφ0, ?_⟩
  have hstrict : StrictMono (coinPhi c 1 0 θ₀) :=
    strictMono_of_deriv_pos fun t ↦ by
      rw [(hderiv t).deriv]
      exact Real.sqrt_pos.mpr (coinRadicand_pos hc hc1 _)
  have hc2 : 0 < nutationC2 c 0 θ₀ :=
    hc1.trans_le ((nutationC1_le_nutationC2 hc 0 θ₀).1.trans
      (nutationC1_le_nutationC2 hc 0 θ₀).2.1)
  have hT_pos : 0 < coinPeriod c 0 θ₀ := coinPeriod_pos hc 0 hθ_pi hc1.ne' hc2
  set twoK := 2 * rotEnergy c (unitAngMomBody 0 θ₀)
  set k := Dynamics.ellipticModulus c.vec twoK 1
  set α₀ := Dynamics.eulerRate c.vec twoK 1
  obtain ⟨_, _, _, _, _, hlow, hhigh, _, hk_lt, _, _⟩ :=
    coinAngMomUnit_eulerJacobiCurve hc 0 θ₀ hθ_pi hc1.ne' hc2
  obtain ⟨hx, _, _⟩ := hc.isPhysical
  have h2K : Dynamics.rotKineticEnergyTwo c.vec
      (fun i ↦ coinAngMomUnit c 1 0 θ₀ 0 i / c.vec i) = twoK := coin_twoK_eq hc 0 θ₀
  rw [h2K] at hlow hhigh hk_lt
  have hk2 : k ^ 2 < 1 := hk_lt.mp hc1
  have hα_pos : 0 < α₀ := Dynamics.eulerRate_pos hx hc.2.1 hc.2.2 hlow
  have hA0_pos := Dynamics.eulerAmp₀_pos (I := c.vec) hx hc.2.1 hc.2.2 hhigh
  have hT_eq : coinPeriod c 0 θ₀ / 4 = TauCeti.Real.legendreK k / α₀ := by
    rw [coinPeriod_def]
    simp only [twoK, k, α₀, hc1, ↓reduceIte]
    ring
  have ham_mono : StrictMono (TauCeti.Real.jacobiAm k) :=
    strictMono_of_deriv_pos fun u ↦ by
      rw [(TauCeti.Real.hasDerivAt_jacobiAm hk2 u).deriv]
      exact TauCeti.Real.jacobiDn_pos hk2 u
  have ham0 : TauCeti.Real.jacobiAm k 0 = 0 := by
    rw [TauCeti.Real.jacobiAm_eq_iff hk2, TauCeti.Real.legendreF_zero]
  have hcos_pos_on : ∀ t ∈ Set.Ioo 0 (coinPeriod c 0 θ₀ / 4),
      0 < Real.cos (coinPhi c 1 0 θ₀ t) := fun t ht ↦ by
    have hu_pos : 0 < α₀ * t := mul_pos hα_pos ht.1
    have hu_lt : α₀ * t < TauCeti.Real.legendreK k := by
      have hlt := ht.2
      rw [hT_eq, lt_div_iff₀' hα_pos] at hlt
      exact hlt
    have ham_in : TauCeti.Real.jacobiAm k (α₀ * t) ∈ Set.Ioo 0 (Real.pi / 2) := by
      refine ⟨ham0 ▸ ham_mono hu_pos, ?_⟩
      simpa only [TauCeti.Real.jacobiAm_legendreK hk2] using ham_mono hu_lt
    have hcn_pos : 0 < TauCeti.Real.jacobiCn k (α₀ * t) := by
      rw [TauCeti.Real.jacobiCn_def]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [ham_in.1, Real.pi_pos], ham_in.2⟩
    have hl0 := (coinAngMomUnit_zero_phi_eq hc hθ₀ hc1 t).1
    have hrec0 := congrFun (hrecon t) 0
    rw [unitAngMomBody_zero, hl0] at hrec0
    have hsinθ_pos : 0 < Real.sin (coinTheta c 1 0 θ₀ t) :=
      Real.sin_pos_of_pos_of_lt_pi (hθ_mem t).1 (hθ_mem t).2
    exact (mul_pos_iff_of_pos_right hsinθ_pos).mp
      (hrec0.symm ▸ mul_pos (mul_pos hx hA0_pos) hcn_pos)
  have hcos_q : Real.cos (coinPhi c 1 0 θ₀ (coinPeriod c 0 θ₀ / 4)) = 0 := by
    have hl0 := (coinAngMomUnit_zero_phi_eq hc hθ₀ hc1 (coinPeriod c 0 θ₀ / 4)).1
    have harg : α₀ * (coinPeriod c 0 θ₀ / 4) = TauCeti.Real.legendreK k := by
      rw [hT_eq, mul_div_cancel₀ _ hα_pos.ne']
    rw [harg, TauCeti.Real.jacobiCn_legendreK hk2, mul_zero] at hl0
    have hrec0 := congrFun (hrecon (coinPeriod c 0 θ₀ / 4)) 0
    rw [unitAngMomBody_zero, hl0] at hrec0
    exact (mul_eq_zero.mp hrec0).resolve_right
      (Real.sin_pos_of_pos_of_lt_pi (hθ_mem _).1 (hθ_mem _).2).ne'
  have hq_pos : 0 < coinPhi c 1 0 θ₀ (coinPeriod c 0 θ₀ / 4) := by
    have hlt0 := hstrict (div_pos hT_pos (by norm_num : (0 : ℝ) < 4))
    rwa [hφ0] at hlt0
  rcases lt_trichotomy (coinPhi c 1 0 θ₀ (coinPeriod c 0 θ₀ / 4)) (Real.pi / 2) with
    hlt | heq | hgt
  · exfalso
    have hc_pos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hq_pos, Real.pi_pos], hlt⟩
    exact hc_pos.ne' hcos_q
  · exact heq
  · exfalso
    have hcont : Continuous (coinPhi c 1 0 θ₀) :=
      continuous_iff_continuousAt.mpr fun s ↦ (hderiv s).continuousAt
    obtain ⟨t', ht'_mem, ht'_eq⟩ :=
      intermediate_value_Ioo (by positivity : (0 : ℝ) ≤ coinPeriod c 0 θ₀ / 4)
        hcont.continuousOn ⟨by rw [hφ0]; exact Real.pi_div_two_pos, hgt⟩
    have hc_pos := hcos_pos_on t' ht'_mem
    rw [ht'_eq, Real.cos_pi_div_two] at hc_pos
    exact lt_irrefl 0 hc_pos

/-- **Quarter-period quadrature on $[0, \pi/2]$**: for any continuous $H : \mathbb{R} \to
\mathbb{R}$ and any acute trajectory with $\varphi_0 = 0$, $\theta_0 \in (0, \pi/2)$, and
$0 < c_1$, $\int_0^{T_1 / 4} H(\varphi_1(t))\,dt = \int_0^{\pi/2} H(u)\,w(u)\,du$. -/
theorem quarterPeriod_integral_eq {c : CoinInertia} (hc : c.IsNonUniform)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 (Real.pi / 2)) (hc1 : 0 < nutationC1 c 0 θ₀)
    {H : ℝ → ℝ} (hH : Continuous H) :
    (∫ t in (0 : ℝ)..coinPeriod c 0 θ₀ / 4, H (coinPhi c 1 0 θ₀ t)) =
      ∫ u in (0 : ℝ)..Real.pi / 2, H u * coinWeight c θ₀ u := by
  obtain ⟨hderiv, hφ0, hφq⟩ := hasDerivAt_coinPhi_and_quarterPeriod hc hθ₀ hc1
  let F : ℝ → ℝ := fun u ↦ H u * coinWeight c θ₀ u
  have hF_cont : Continuous F := hH.mul (continuous_coinWeight hc hc1)
  have hderiv_cont : Continuous (fun t ↦ Real.sqrt (coinRadicand c θ₀ (coinPhi c 1 0 θ₀ t))) := by
    have hcont_φ : Continuous (coinPhi c 1 0 θ₀) :=
      continuous_iff_continuousAt.mpr fun s ↦ (hderiv s).continuousAt
    have hD : Continuous (coinD c) := by unfold coinD; fun_prop
    exact Real.continuous_sqrt.comp ((hD.mul (hD.sub continuous_const)).comp hcont_φ)
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (f := coinPhi c 1 0 θ₀)
    (f' := fun t ↦ Real.sqrt (coinRadicand c θ₀ (coinPhi c 1 0 θ₀ t)))
    (a := 0) (b := coinPeriod c 0 θ₀ / 4)
    (fun t _ ↦ hderiv t) hderiv_cont.continuousOn hF_cont
  rw [hφ0, hφq] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  dsimp only [F, Function.comp_apply]
  rw [coinWeight_def, mul_assoc, inv_mul_cancel₀
    (Real.sqrt_pos.mpr (coinRadicand_pos hc hc1 _)).ne', mul_one]

/-- **Full-period quadrature for functions of $\cos(2\varphi_1)$**: by evenness and half-period
invariance of $\cos(2\varphi_1(t))$ when $\varphi_0 = 0$,
$\int_0^{T_1} G(\cos(2\varphi_1(t)))\,dt = 4 \int_0^{\pi/2} G(\cos(2 u))\,w(u)\,du$. -/
theorem fullPeriod_cos_two_integral_eq {c : CoinInertia} (hc : c.IsNonUniform)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 (Real.pi / 2)) (hc1 : 0 < nutationC1 c 0 θ₀)
    {G : ℝ → ℝ} (hG : Continuous G) :
    (∫ t in (0 : ℝ)..coinPeriod c 0 θ₀, G (Real.cos (2 * coinPhi c 1 0 θ₀ t))) =
      4 * ∫ u in (0 : ℝ)..Real.pi / 2, G (Real.cos (2 * u)) * coinWeight c θ₀ u := by
  have hθ_pi : θ₀ ∈ Set.Ioo 0 Real.pi := ⟨hθ₀.1, by linarith [hθ₀.2, Real.pi_pos]⟩
  obtain ⟨_, hθ_mem, hrecon⟩ := isEulerAngleSolution_coinAngles (Or.inr hc) 1 0 hθ_pi 0
  have hc2 : 0 < nutationC2 c 0 θ₀ :=
    hc1.trans_le ((nutationC1_le_nutationC2 hc 0 θ₀).1.trans
      (nutationC1_le_nutationC2 hc 0 θ₀).2.1)
  obtain ⟨_, _, _, _, _, hlow, hhigh, _, hk_lt, _, _⟩ :=
    coinAngMomUnit_eulerJacobiCurve hc 0 θ₀ hθ_pi hc1.ne' hc2
  obtain ⟨hx, _, _⟩ := hc.isPhysical
  have h2K := coin_twoK_eq hc 0 θ₀
  rw [h2K] at hlow hhigh hk_lt
  set twoK := 2 * rotEnergy c (unitAngMomBody 0 θ₀)
  set k := Dynamics.ellipticModulus c.vec twoK 1
  set α₀ := Dynamics.eulerRate c.vec twoK 1
  have hk2 : k ^ 2 < 1 := hk_lt.mp hc1
  have hα_pos : 0 < α₀ := Dynamics.eulerRate_pos hx hc.2.1 hc.2.2 hlow
  set T₁ := coinPeriod c 0 θ₀
  have hT1_eq : T₁ = 4 * TauCeti.Real.legendreK k / α₀ := by
    simp only [T₁, coinPeriod_def, twoK, k, α₀, hc1, ↓reduceIte]
  have hcos2_l : ∀ t, Real.cos (2 * coinPhi c 1 0 θ₀ t) =
      1 - 2 * (coinAngMomUnit c 1 0 θ₀ t 1) ^ 2 /
        (1 - (coinAngMomUnit c 1 0 θ₀ t 2) ^ 2) := fun t ↦ by
    have h1 := congrFun (hrecon t) 1
    have h2 := congrFun (hrecon t) 2
    rw [unitAngMomBody_one] at h1
    rw [unitAngMomBody_two] at h2
    have hs_ne : Real.sin (coinTheta c 1 0 θ₀ t) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (hθ_mem t).1 (hθ_mem t).2).ne'
    have h1_z2 : 1 - (coinAngMomUnit c 1 0 θ₀ t 2) ^ 2 = Real.sin (coinTheta c 1 0 θ₀ t) ^ 2 := by
      rw [← h2, ← Real.sin_sq]
    rw [h1_z2, ← h1, mul_pow, Real.cos_two_mul, Real.cos_sq']
    field_simp [hs_ne]; ring
  let f : ℝ → ℝ := fun t ↦ G (Real.cos (2 * coinPhi c 1 0 θ₀ t))
  have hf_cont : Continuous f := by
    have hcont_φ : Continuous (coinPhi c 1 0 θ₀) :=
      continuous_iff_continuousAt.mpr fun s ↦
        ((hasDerivAt_coinPhi_and_quarterPeriod hc hθ₀ hc1).1 s).continuousAt
    exact hG.comp (Real.continuous_cos.comp (continuous_const.mul hcont_φ))
  have hf_even : ∀ t, f (-t) = f t := fun t ↦ by
    dsimp only [f]
    congr 1
    rw [hcos2_l (-t), hcos2_l t, (coinAngMomUnit_zero_phi_eq hc hθ₀ hc1 (-t)).2.1,
      (coinAngMomUnit_zero_phi_eq hc hθ₀ hc1 (-t)).2.2,
      (coinAngMomUnit_zero_phi_eq hc hθ₀ hc1 t).2.1,
      (coinAngMomUnit_zero_phi_eq hc hθ₀ hc1 t).2.2,
      mul_neg, TauCeti.Real.jacobiSn_neg, TauCeti.Real.jacobiDn_neg]
    ring
  have hf_half : Function.Periodic f (T₁ / 2) := fun t ↦ by
    dsimp only [f]
    congr 1
    have harg : α₀ * (t + T₁ / 2) = α₀ * t + 2 * TauCeti.Real.legendreK k := by
      rw [hT1_eq]; field_simp [hα_pos.ne']; ring
    rw [hcos2_l (t + T₁ / 2), hcos2_l t,
      (coinAngMomUnit_zero_phi_eq hc hθ₀ hc1 (t + T₁ / 2)).2.1,
      (coinAngMomUnit_zero_phi_eq hc hθ₀ hc1 (t + T₁ / 2)).2.2,
      (coinAngMomUnit_zero_phi_eq hc hθ₀ hc1 t).2.1,
      (coinAngMomUnit_zero_phi_eq hc hθ₀ hc1 t).2.2, harg,
      TauCeti.Real.jacobiSn_antiperiodic hk2 (α₀ * t),
      TauCeti.Real.jacobiDn_periodic hk2 (α₀ * t)]
    ring
  have hsplit1 : (∫ t in (0 : ℝ)..T₁, f t) =
      (∫ t in (0 : ℝ)..T₁ / 2, f t) + ∫ t in T₁ / 2..T₁, f t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
  have hper_half : (∫ t in T₁ / 2..T₁, f t) = ∫ t in (0 : ℝ)..T₁ / 2, f t := by
    have h := hf_half.intervalIntegral_add_eq (T₁ / 2) 0
    simpa [add_halves] using h
  have hsplit2 : (∫ t in (0 : ℝ)..T₁ / 2, f t) =
      (∫ t in (0 : ℝ)..T₁ / 4, f t) + ∫ t in T₁ / 4..T₁ / 2, f t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
  have hrefl : (∫ t in T₁ / 4..T₁ / 2, f t) = ∫ t in (0 : ℝ)..T₁ / 4, f t := by
    have h1 := intervalIntegral.integral_comp_sub_left f (T₁ / 2) (a := 0) (b := T₁ / 4)
    have h1' : (∫ t in (0 : ℝ)..T₁ / 4, f (T₁ / 2 - t)) = ∫ t in T₁ / 4..T₁ / 2, f t := by
      convert h1 using 2 <;> ring
    rw [← h1']
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [show T₁ / 2 - t = (-t) + T₁ / 2 by ring, hf_half (-t), hf_even t]
  have h4 : (∫ t in (0 : ℝ)..T₁, f t) = 4 * ∫ t in (0 : ℝ)..T₁ / 4, f t := by
    rw [hsplit1, hper_half, hsplit2, hrefl]; ring
  have hq := quarterPeriod_integral_eq hc hθ₀ hc1 (H := fun u ↦ G (Real.cos (2 * u)))
    (hG.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  change (∫ t in (0 : ℝ)..T₁, f t) = _
  rw [h4]
  exact congrArg (4 * ·) hq

/-- Precession increment formula $\Delta_\psi = 4 \int_0^{\pi/2} (D(u) + I_z^{-1})\,w(u)\,du$ for
$\varphi_0 = 0$, $\theta_0 \in (0, \pi/2)$, and $0 < c_1$. -/
theorem coinPsi_coinPeriod_eq_quadrature {c : CoinInertia} (hc : c.IsNonUniform)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 (Real.pi / 2)) (hc1 : 0 < nutationC1 c 0 θ₀) :
    coinPsi c 1 0 θ₀ 0 (coinPeriod c 0 θ₀) =
      4 * ∫ u in (0 : ℝ)..Real.pi / 2, (coinD c u + c.Iz⁻¹) * coinWeight c θ₀ u := by
  let G : ℝ → ℝ := fun x ↦
    c.Ix⁻¹ - (c.Ix⁻¹ - c.Iy⁻¹) * ((1 - x) / 2)
  have hG_cont : Continuous G := by unfold G; fun_prop
  have hpsi_eq : coinPsi c 1 0 θ₀ 0 (coinPeriod c 0 θ₀) =
      ∫ t in (0 : ℝ)..coinPeriod c 0 θ₀, G (Real.cos (2 * coinPhi c 1 0 θ₀ t)) := by
    simp only [coinPsi_def, zero_add, one_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [G]
    rw [Real.cos_two_mul, Real.cos_sq' (coinPhi c 1 0 θ₀ t), div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [hpsi_eq, fullPeriod_cos_two_integral_eq hc hθ₀ hc1 hG_cont]
  congr 1
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  dsimp only [G]
  rw [coinD_def, Real.cos_two_mul, Real.cos_sq' u]
  ring

/-- **Strict negativity of the period integral of $\cos(2\varphi_1)$** across the entire acute
non-uniform regime: for every non-uniform coin $c$ and every $(\varphi_0, \theta_0)$ with
$\theta_0 \in (0, \pi/2)$ and $0 < c_1$, $\int_0^{T_1} \cos(2\varphi_1(t))\,dt < 0$. -/
theorem cos_two_coinPhi_period_integral_neg {c : CoinInertia} (hc : c.IsNonUniform)
    (φ₀ : ℝ) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 (Real.pi / 2))
    (hc1 : 0 < nutationC1 c φ₀ θ₀) :
    (∫ t in (0 : ℝ)..coinPeriod c φ₀ θ₀, Real.cos (2 * coinPhi c 1 φ₀ θ₀ t)) < 0 := by
  have hzero_case : ∀ {θ' : ℝ}, θ' ∈ Set.Ioo 0 (Real.pi / 2) → 0 < nutationC1 c 0 θ' →
      (∫ t in (0 : ℝ)..coinPeriod c 0 θ', Real.cos (2 * coinPhi c 1 0 θ' t)) < 0 := by
    intro θ' hθ' hc1'
    have hfull := fullPeriod_cos_two_integral_eq hc hθ' hc1' (G := id) continuous_id
    dsimp only [id_eq] at hfull
    rw [hfull]
    have hsplit : (∫ u in (0 : ℝ)..Real.pi / 2, Real.cos (2 * u) * coinWeight c θ' u) =
        (∫ u in (0 : ℝ)..Real.pi / 4, Real.cos (2 * u) * coinWeight c θ' u) +
          ∫ u in Real.pi / 4..Real.pi / 2, Real.cos (2 * u) * coinWeight c θ' u :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
          (continuous_coinWeight hc hc1') |>.intervalIntegrable _ _)
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
          (continuous_coinWeight hc hc1') |>.intervalIntegrable _ _)).symm
    have hfold : (∫ u in Real.pi / 4..Real.pi / 2, Real.cos (2 * u) * coinWeight c θ' u) =
        ∫ u in (0 : ℝ)..Real.pi / 4, -Real.cos (2 * u) * coinWeight c θ' (Real.pi / 2 - u) := by
      have h1 := intervalIntegral.integral_comp_sub_left
        (fun u ↦ Real.cos (2 * u) * coinWeight c θ' u) (Real.pi / 2) (a := 0) (b := Real.pi / 4)
      have h1' : (∫ u in (0 : ℝ)..Real.pi / 4,
          Real.cos (2 * (Real.pi / 2 - u)) * coinWeight c θ' (Real.pi / 2 - u)) =
          ∫ u in Real.pi / 4..Real.pi / 2, Real.cos (2 * u) * coinWeight c θ' u := by
        convert h1 using 2 <;> ring
      rw [← h1']
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [show 2 * (Real.pi / 2 - u) = Real.pi - 2 * u by ring, Real.cos_pi_sub]
    have hcomb : (∫ u in (0 : ℝ)..Real.pi / 2, Real.cos (2 * u) * coinWeight c θ' u) =
        -(∫ u in (0 : ℝ)..Real.pi / 4,
          Real.cos (2 * u) * (coinWeight c θ' (Real.pi / 2 - u) - coinWeight c θ' u)) := by
      let f₁ : ℝ → ℝ := fun u ↦ Real.cos (2 * u) * coinWeight c θ' u
      let f₂ : ℝ → ℝ := fun u ↦ -Real.cos (2 * u) * coinWeight c θ' (Real.pi / 2 - u)
      have hf₁ : IntervalIntegrable f₁ volume 0 (Real.pi / 4) :=
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
          (continuous_coinWeight hc hc1')).intervalIntegrable _ _
      have hf₂ : IntervalIntegrable f₂ volume 0 (Real.pi / 4) :=
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).neg.mul
          ((continuous_coinWeight hc hc1').comp
            (continuous_const.sub continuous_id))).intervalIntegrable _ _
      rw [hsplit, hfold]
      change (∫ u in (0 : ℝ)..Real.pi / 4, f₁ u) + (∫ u in (0 : ℝ)..Real.pi / 4, f₂ u) = _
      rw [← intervalIntegral.integral_add hf₁ hf₂, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      dsimp only [f₁, f₂]
      ring
    rw [hcomb]
    have hpos_int : 0 < ∫ u in (0 : ℝ)..Real.pi / 4,
        Real.cos (2 * u) * (coinWeight c θ' (Real.pi / 2 - u) - coinWeight c θ' u) := by
      have hcont_ig : Continuous (fun u ↦
          Real.cos (2 * u) * (coinWeight c θ' (Real.pi / 2 - u) - coinWeight c θ' u)) :=
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
          (((continuous_coinWeight hc hc1').comp (continuous_const.sub continuous_id)).sub
            (continuous_coinWeight hc hc1'))
      refine intervalIntegral.integral_pos (by positivity : (0 : ℝ) < Real.pi / 4)
        hcont_ig.continuousOn (fun u hu ↦ ?_) ⟨Real.pi / 8, ?_, ?_⟩
      · have hcos_nn : 0 ≤ Real.cos (2 * u) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2]⟩
        have hw_le : coinWeight c θ' u ≤ coinWeight c θ' (Real.pi / 2 - u) := by
          rcases (show u ≤ Real.pi / 2 - u by linarith [hu.2]).eq_or_lt with heq | hlt
          · rw [← heq]
          · exact (strictMonoOn_coinWeight hc hc1'
              ⟨hu.1.le, by linarith [hu.2, Real.pi_pos]⟩
              ⟨by linarith [hu.2, Real.pi_pos], by linarith [hu.1, Real.pi_pos]⟩ hlt).le
        exact mul_nonneg hcos_nn (sub_nonneg.mpr hw_le)
      · constructor <;> linarith [Real.pi_pos]
      · have hcos_p : 0 < Real.cos (2 * (Real.pi / 8)) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        have hw_lt : coinWeight c θ' (Real.pi / 8) <
            coinWeight c θ' (Real.pi / 2 - Real.pi / 8) :=
          strictMonoOn_coinWeight hc hc1'
            ⟨by positivity, by linarith [Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            (by linarith [Real.pi_pos])
        exact mul_pos hcos_p (sub_pos.mpr hw_lt)
    linarith
  have hθ_pi : θ₀ ∈ Set.Ioo 0 Real.pi := ⟨hθ₀.1, by linarith [hθ₀.2, Real.pi_pos]⟩
  have hc2 : 0 < nutationC2 c φ₀ θ₀ :=
    hc1.trans_le ((nutationC1_le_nutationC2 hc φ₀ θ₀).1.trans
      (nutationC1_le_nutationC2 hc φ₀ θ₀).2.1)
  obtain ⟨sx, sz, u₀, hsx, hsz, hlow, hhigh, _, hk_lt, _, hcurve⟩ :=
    coinAngMomUnit_eulerJacobiCurve hc φ₀ θ₀ hθ_pi hc1.ne' hc2
  obtain ⟨hx, hy, hz⟩ := hc.isPhysical
  have h2K := coin_twoK_eq hc φ₀ θ₀
  rw [h2K] at hlow hhigh hk_lt
  set twoK := 2 * rotEnergy c (unitAngMomBody φ₀ θ₀)
  set k := Dynamics.ellipticModulus c.vec twoK 1
  set α₀ := Dynamics.eulerRate c.vec twoK 1
  have hk2 : k ^ 2 < 1 := hk_lt.mp hc1
  have hα_pos : 0 < α₀ := Dynamics.eulerRate_pos hx hc.2.1 hc.2.2 hlow
  have hA0_pos := Dynamics.eulerAmp₀_pos (I := c.vec) hx hc.2.1 hc.2.2 hhigh
  have hsx_ne : sx ≠ 0 := by intro h0; rw [h0, zero_pow two_ne_zero] at hsx; norm_num at hsx
  have hsz_ne : sz ≠ 0 := by intro h0; rw [h0, zero_pow two_ne_zero] at hsz; norm_num at hsz
  let v₀ : ℝ := if sx = 1 then 0 else 2 * TauCeti.Real.legendreK k
  let t₀ : ℝ := (v₀ - u₀) / (sx * sz * α₀)
  have harg0 : sx * sz * α₀ * t₀ + u₀ = v₀ := by
    dsimp only [t₀]
    field_simp [hsx_ne, hsz_ne, hα_pos.ne']; ring
  have hl_curve : ∀ s i, coinAngMomUnit c 1 φ₀ θ₀ s i =
      c.vec i * Dynamics.eulerJacobiCurve c.vec twoK 1 sx sz u₀ s i := fun s i ↦ by
    have h := congrFun (hcurve s) i
    dsimp only at h
    rw [h2K] at h
    have hi : c.vec i ≠ 0 := by fin_cases i <;> [exact hx.ne'; exact hy.ne'; exact hz.ne']
    rw [(div_eq_iff hi).mp h, mul_comm]
  have hl0_pos : 0 < coinAngMomUnit c 1 φ₀ θ₀ t₀ 0 := by
    rw [hl_curve t₀ 0, CoinInertia.vec_zero, Dynamics.eulerJacobiCurve_apply_zero, harg0,
      TauCeti.Real.jacobiCnExt_of_sq_lt_one hk2]
    rcases sq_eq_one_iff.mp hsx with h1 | hm1
    · simp only [v₀, h1, ↓reduceIte, TauCeti.Real.jacobiCn_zero, one_mul, mul_one]
      exact mul_pos hx hA0_pos
    · have hne1 : sx ≠ 1 := by linarith
      simp only [v₀, hne1, ↓reduceIte]
      have hcn2K : TauCeti.Real.jacobiCn k (2 * TauCeti.Real.legendreK k) = -1 := by
        simpa using TauCeti.Real.jacobiCn_antiperiodic hk2 0
      rw [hm1, hcn2K]
      linarith [mul_pos hx hA0_pos]
  have hl1_zero : coinAngMomUnit c 1 φ₀ θ₀ t₀ 1 = 0 := by
    rw [hl_curve t₀ 1, CoinInertia.vec_one, Dynamics.eulerJacobiCurve_apply_one, harg0,
      TauCeti.Real.jacobiSnExt_of_sq_lt_one hk2]
    by_cases hs1 : sx = 1
    · simp [v₀, hs1, TauCeti.Real.jacobiSn_zero]
    · simp only [v₀, hs1, ↓reduceIte]
      have hsn2K : TauCeti.Real.jacobiSn k (2 * TauCeti.Real.legendreK k) = 0 := by
        simpa using TauCeti.Real.jacobiSn_antiperiodic hk2 0
      rw [hsn2K, mul_zero, mul_zero]
  set θ_star := coinTheta c 1 φ₀ θ₀ t₀
  obtain ⟨_, hθ_mem, hrecon⟩ := isEulerAngleSolution_coinAngles (Or.inr hc) 1 φ₀ hθ_pi 0
  have hθ_star_acute : θ_star ∈ Set.Ioo 0 (Real.pi / 2) := by
    refine ⟨(hθ_mem t₀).1, ?_⟩
    have hbds := (coinTheta_mem_Icc hc 1 φ₀ hθ_pi t₀).1
    have hmax_lt : thetaMax c φ₀ θ₀ < Real.pi / 2 := by
      rw [thetaMax_def]
      have hnot_neg : ¬ nutationC1 c φ₀ θ₀ < 0 := not_lt.mpr hc1.le
      simp only [hnot_neg, ↓reduceIte, hθ₀.2.le]
      exact Real.arccos_lt_pi_div_two.mpr (Real.sqrt_pos.mpr hc1)
    exact hbds.2.trans_lt hmax_lt
  have hθ_star_pi : θ_star ∈ Set.Ioo 0 Real.pi :=
    ⟨hθ_star_acute.1, by linarith [hθ_star_acute.2, Real.pi_pos]⟩
  have hl_t0_eq : coinAngMomUnit c 1 φ₀ θ₀ t₀ = unitAngMomBody 0 θ_star := by
    have hrec := hrecon t₀
    have hsin_pos : 0 < Real.sin θ_star :=
      Real.sin_pos_of_pos_of_lt_pi hθ_star_pi.1 hθ_star_pi.2
    have hsin_φ : Real.sin (coinPhi c 1 φ₀ θ₀ t₀) = 0 := by
      have h1 := congrFun hrec 1
      rw [unitAngMomBody_one, hl1_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_right hsin_pos.ne'
    have hcos_φ : Real.cos (coinPhi c 1 φ₀ θ₀ t₀) = 1 := by
      have hsc := Real.cos_sq_add_sin_sq (coinPhi c 1 φ₀ θ₀ t₀)
      rw [hsin_φ, zero_pow two_ne_zero, add_zero] at hsc
      have h0 := congrFun hrec 0
      rw [unitAngMomBody_zero] at h0
      have hcos_pos : 0 < Real.cos (coinPhi c 1 φ₀ θ₀ t₀) :=
        (mul_pos_iff_of_pos_right hsin_pos).mp (h0.symm ▸ hl0_pos)
      rcases sq_eq_one_iff.mp hsc with h1 | hm1
      · exact h1
      · linarith
    ext i
    rw [← hrec]
    fin_cases i
    · simp [unitAngMomBody_zero, hcos_φ, θ_star]
    · simp [unitAngMomBody_one, hsin_φ]
    · simp [unitAngMomBody_two, θ_star]
  obtain ⟨hl_sol1, _, _⟩ := isBodyAngMomSolution_smul_coinAngMomUnit (Or.inr hc) 1 φ₀ θ₀
  have hl_sol' : IsBodyAngMomSolution c (coinAngMomUnit c 1 φ₀ θ₀) := by
    simpa [one_smul] using hl_sol1
  obtain ⟨hl_sol_s, _, _⟩ := isBodyAngMomSolution_smul_coinAngMomUnit (Or.inr hc) 1 0 θ_star
  have hl_sol_s' : IsBodyAngMomSolution c (coinAngMomUnit c 1 0 θ_star) := by
    simpa [one_smul] using hl_sol_s
  have hl_shift_sol : IsBodyAngMomSolution c (fun s ↦ coinAngMomUnit c 1 φ₀ θ₀ (t₀ + s)) :=
    fun s ↦ ⟨((hl_sol' (t₀ + s)).1.comp s ((hasDerivAt_id s).const_add t₀)).congr_deriv (by ring),
      ((hl_sol' (t₀ + s)).2.1.comp s ((hasDerivAt_id s).const_add t₀)).congr_deriv (by ring),
      ((hl_sol' (t₀ + s)).2.2.comp s ((hasDerivAt_id s).const_add t₀)).congr_deriv (by ring)⟩
  have hl_shift : ∀ s, coinAngMomUnit c 1 φ₀ θ₀ (t₀ + s) = coinAngMomUnit c 1 0 θ_star s :=
    eq_of_isBodyAngMomSolution_eq_at hc.isPhysical hl_shift_sol hl_sol_s' (t₀ := 0) (by
      simpa [add_zero, coinAngMomUnit_zero] using hl_t0_eq)
  have hE_eq : rotEnergy c (unitAngMomBody 0 θ_star) = rotEnergy c (unitAngMomBody φ₀ θ₀) := by
    rw [← hl_t0_eq, ← coinAngMomUnit_zero c 1 φ₀ θ₀]
    exact hl_sol'.rotEnergy_const t₀ 0
  have hc1_eq : nutationC1 c 0 θ_star = nutationC1 c φ₀ θ₀ := by
    have h1_s := nutationC1_mul_eq_rotEnergy hc 0 θ_star
    have h1_0 := nutationC1_mul_eq_rotEnergy hc φ₀ θ₀
    rw [hE_eq] at h1_s
    exact mul_left_cancel₀ hc.inv_iy_sub_inv_iz_pos.ne' (h1_s.trans h1_0.symm)
  have hT_eq : coinPeriod c 0 θ_star = coinPeriod c φ₀ θ₀ := by
    simp only [coinPeriod_def, hE_eq, hc1_eq]
  obtain ⟨_, hθ_mem_s, hrecon_s⟩ := isEulerAngleSolution_coinAngles (Or.inr hc) 1 0 hθ_star_pi 0
  have hcos2_shift : ∀ s, Real.cos (2 * coinPhi c 1 φ₀ θ₀ (t₀ + s)) =
      Real.cos (2 * coinPhi c 1 0 θ_star s) := fun s ↦ by
    have hθ_eq : coinTheta c 1 φ₀ θ₀ (t₀ + s) = coinTheta c 1 0 θ_star s := by
      rw [coinTheta_def, coinTheta_def, hl_shift s]
    have ha := congrFun (hrecon (t₀ + s)) 0
    have hb := congrFun (hrecon_s s) 0
    rw [unitAngMomBody_zero, hθ_eq, hl_shift s, ← hb, unitAngMomBody_zero] at ha
    have hcos_eq := mul_right_cancel₀
      (Real.sin_pos_of_pos_of_lt_pi (hθ_mem_s s).1 (hθ_mem_s s).2).ne' ha
    rw [Real.cos_two_mul, Real.cos_two_mul, hcos_eq]
  have hper_cos2 := (coinTheta_and_trigPhi_periodic hc φ₀ hθ_pi hc1.ne' hc2).2.2.2.1
  have hshift_int : (∫ t in (0 : ℝ)..coinPeriod c φ₀ θ₀, Real.cos (2 * coinPhi c 1 φ₀ θ₀ t)) =
      ∫ s in (0 : ℝ)..coinPeriod c 0 θ_star, Real.cos (2 * coinPhi c 1 0 θ_star s) := by
    have hp := (hper_cos2.intervalIntegral_add_eq t₀ 0).symm
    rw [zero_add] at hp
    have hcomp := intervalIntegral.integral_comp_add_left
      (fun t ↦ Real.cos (2 * coinPhi c 1 φ₀ θ₀ t)) t₀ (a := 0) (b := coinPeriod c φ₀ θ₀)
    rw [add_zero] at hcomp
    rw [hp, ← hcomp, hT_eq]
    exact intervalIntegral.integral_congr fun s _ ↦ hcos2_shift s
  rw [hshift_int]
  exact hzero_case hθ_star_acute (hc1_eq.symm ▸ hc1)

end QuarterPeriodQuadrature

/-! ### 3. Unconditional Existence of Non-Resonant Acute Parameters -/

section NonResonanceExistence

/-- Separatrix angle $\theta_{\mathrm{crit}}(c) = \arccos\sqrt{\frac{I_x^{-1} - I_y^{-1}}
{I_x^{-1} - I_z^{-1}}} \in (0, \pi/2)$ at $\varphi_0 = 0$: for $\theta_0 \in (0,
\theta_{\mathrm{crit}}(c))$ one has $0 < c_1(c, 0, \theta_0)$, and as
$\theta_0 \to \theta_{\mathrm{crit}}(c)^-$ the period and precession increment diverge. -/
noncomputable def thetaCrit (c : CoinInertia) : ℝ :=
  Real.arccos (Real.sqrt ((c.Ix⁻¹ - c.Iy⁻¹) / (c.Ix⁻¹ - c.Iz⁻¹)))

theorem thetaCrit_def (c : CoinInertia) :
    thetaCrit c = Real.arccos (Real.sqrt ((c.Ix⁻¹ - c.Iy⁻¹) / (c.Ix⁻¹ - c.Iz⁻¹))) := rfl

theorem thetaCrit_mem_Ioo {c : CoinInertia} (hc : c.IsNonUniform) :
    thetaCrit c ∈ Set.Ioo 0 (Real.pi / 2) := by
  have hnum_lt : c.Ix⁻¹ - c.Iy⁻¹ < c.Ix⁻¹ - c.Iz⁻¹ := by
    linarith [hc.inv_iy_sub_inv_iz_pos]
  have hdiv_pos : 0 < (c.Ix⁻¹ - c.Iy⁻¹) / (c.Ix⁻¹ - c.Iz⁻¹) :=
    div_pos hc.inv_ix_sub_inv_iy_pos hc.inv_ix_sub_inv_iz_pos
  have hdiv_lt1 : (c.Ix⁻¹ - c.Iy⁻¹) / (c.Ix⁻¹ - c.Iz⁻¹) < 1 :=
    (div_lt_one hc.inv_ix_sub_inv_iz_pos).mpr hnum_lt
  rw [thetaCrit_def]
  exact ⟨Real.arccos_pos.mpr (Real.sqrt_lt' one_pos |>.mpr (by simpa using hdiv_lt1)),
    Real.arccos_lt_pi_div_two.mpr (Real.sqrt_pos.mpr hdiv_pos)⟩

theorem nutationC1_pos_of_lt_thetaCrit {c : CoinInertia} (hc : c.IsNonUniform)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 (thetaCrit c)) : 0 < nutationC1 c 0 θ₀ := by
  have hcrit := thetaCrit_mem_Ioo hc
  have hdiv_pos : 0 < (c.Ix⁻¹ - c.Iy⁻¹) / (c.Ix⁻¹ - c.Iz⁻¹) :=
    div_pos hc.inv_ix_sub_inv_iy_pos hc.inv_ix_sub_inv_iz_pos
  have hdiv_lt1 : (c.Ix⁻¹ - c.Iy⁻¹) / (c.Ix⁻¹ - c.Iz⁻¹) < 1 :=
    (div_lt_one hc.inv_ix_sub_inv_iz_pos).mpr (by linarith [hc.inv_iy_sub_inv_iz_pos])
  have hnn : -1 ≤ Real.sqrt ((c.Ix⁻¹ - c.Iy⁻¹) / (c.Ix⁻¹ - c.Iz⁻¹)) :=
    (by norm_num : (-1 : ℝ) ≤ 0).trans (Real.sqrt_nonneg _)
  have hcos_gt : Real.sqrt ((c.Ix⁻¹ - c.Iy⁻¹) / (c.Ix⁻¹ - c.Iz⁻¹)) < Real.cos θ₀ := by
    have hlt := Real.strictAntiOn_cos ⟨hθ₀.1.le, by linarith [hθ₀.2, hcrit.2, Real.pi_pos]⟩
      ⟨hcrit.1.le, by linarith [hcrit.2, Real.pi_pos]⟩ hθ₀.2
    rwa [thetaCrit_def, Real.cos_arccos hnn
      (Real.sqrt_lt' one_pos |>.mpr (by simpa using hdiv_lt1)).le] at hlt
  have hcos2_gt : (c.Ix⁻¹ - c.Iy⁻¹) / (c.Ix⁻¹ - c.Iz⁻¹) < Real.cos θ₀ ^ 2 := by
    have hsq := (sq_lt_sq₀ (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _ |>.trans hcos_gt.le)).mpr hcos_gt
    rwa [Real.sq_sqrt hdiv_pos.le] at hsq
  rw [div_lt_iff₀ hc.inv_ix_sub_inv_iz_pos] at hcos2_gt
  have hc1_id : (c.Iy⁻¹ - c.Iz⁻¹) * nutationC1 c 0 θ₀ =
      Real.cos θ₀ ^ 2 * (c.Ix⁻¹ - c.Iz⁻¹) - (c.Ix⁻¹ - c.Iy⁻¹) := by
    rw [nutationC1_def, Real.cos_zero, Real.sin_sq]
    field_simp [hc.inv_iy_sub_inv_iz_pos.ne']
    ring
  exact (mul_pos_iff_of_pos_left hc.inv_iy_sub_inv_iz_pos).mp (by linarith [hc1_id])

/-- **Unconditional existence of non-resonant acute parameters**: for every non-uniform coin $c$,
there exists $\theta_0 \in (0, \pi/2)$ with $0 < c_1(c, 0, \theta_0)$ and irrational frequency ratio
$\Delta_\psi(c, 0, \theta_0) / (2\pi)$, inhabiting all hypotheses of
`tendstoInDistribution_coinPsi_and_timeMod_of_irrational`. -/
theorem exists_theta0_irrational_freqRatio {c : CoinInertia} (hc : c.IsNonUniform) :
    ∃ θ₀ ∈ Set.Ioo 0 (Real.pi / 2), 0 < nutationC1 c 0 θ₀ ∧ 0 < nutationC2 c 0 θ₀ ∧
      Irrational (coinPsi c 1 0 θ₀ 0 (coinPeriod c 0 θ₀) / (2 * Real.pi)) := by
  have hcrit := thetaCrit_mem_Ioo hc
  obtain ⟨hx, hy, hz⟩ := hc.isPhysical
  let R : ℝ → ℝ := fun θ₀ ↦
    (4 * ∫ u in (0 : ℝ)..Real.pi / 2, (coinD c u + c.Iz⁻¹) * coinWeight c θ₀ u) / (2 * Real.pi)
  have hR_eq : ∀ θ₀ ∈ Set.Ioo 0 (thetaCrit c),
      coinPsi c 1 0 θ₀ 0 (coinPeriod c 0 θ₀) / (2 * Real.pi) = R θ₀ := fun θ₀ hθ₀ ↦ by
    rw [coinPsi_coinPeriod_eq_quadrature hc ⟨hθ₀.1, hθ₀.2.trans hcrit.2⟩
      (nutationC1_pos_of_lt_thetaCrit hc hθ₀)]
  have hR_cont : ContinuousOn R (Set.Ioo 0 (thetaCrit c)) := by
    refine ContinuousOn.div_const (continuousOn_const.mul ?_) (2 * Real.pi)
    intro θ₀ hθ₀
    let a := θ₀ / 2
    let b := (θ₀ + thetaCrit c) / 2
    have hab_sub : Set.Icc a b ⊆ Set.Ioo 0 (thetaCrit c) := fun x hx ↦ by
      dsimp only [a, b] at hx
      exact ⟨by linarith [hθ₀.1, hx.1], by linarith [hθ₀.2, hx.2]⟩
    have hcont_sub : Continuous (fun p : Set.Icc a b × ℝ ↦
        (coinD c p.2 + c.Iz⁻¹) * coinWeight c (p.1 : ℝ) p.2) := by
      have hD : Continuous (fun p : Set.Icc a b × ℝ ↦ coinD c p.2) := by
        unfold coinD; fun_prop
      have ha0 : Continuous (fun p : Set.Icc a b × ℝ ↦ coinA0 c 0 (p.1 : ℝ)) := by
        simp only [coinA0_def]; fun_prop
      have hrad : Continuous (fun p : Set.Icc a b × ℝ ↦ coinRadicand c (p.1 : ℝ) p.2) :=
        hD.mul (hD.sub ha0)
      have hrad_pos : ∀ p : Set.Icc a b × ℝ, 0 < Real.sqrt (coinRadicand c (p.1 : ℝ) p.2) :=
        fun p ↦ Real.sqrt_pos.mpr
          (coinRadicand_pos hc (nutationC1_pos_of_lt_thetaCrit hc (hab_sub p.1.2)) p.2)
      exact (hD.add continuous_const).mul
        ((Real.continuous_sqrt.comp hrad).inv₀ fun p ↦ (hrad_pos p).ne')
    have hparam : Continuous (fun x : Set.Icc a b ↦
        ∫ u in (0 : ℝ)..Real.pi / 2, (coinD c u + c.Iz⁻¹) * coinWeight c (x : ℝ) u) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hcont_sub 0 (Real.pi / 2)
    have hcont_on_ab : ContinuousOn (fun x : ℝ ↦
        ∫ u in (0 : ℝ)..Real.pi / 2, (coinD c u + c.Iz⁻¹) * coinWeight c x u) (Set.Icc a b) :=
      continuousOn_iff_continuous_domRestrict.mpr hparam
    have hnhds : Set.Icc a b ∈ 𝓝 θ₀ :=
      Icc_mem_nhds (by dsimp [a]; linarith [hθ₀.1]) (by dsimp [b]; linarith [hθ₀.2])
    exact (hcont_on_ab.continuousAt hnhds).continuousWithinAt
  have htwoK_crit : 2 * rotEnergy c (unitAngMomBody 0 (thetaCrit c)) = c.Iy⁻¹ := by
    have hdiv_pos : 0 < (c.Ix⁻¹ - c.Iy⁻¹) / (c.Ix⁻¹ - c.Iz⁻¹) :=
      div_pos hc.inv_ix_sub_inv_iy_pos hc.inv_ix_sub_inv_iz_pos
    have hdiv_lt1 : (c.Ix⁻¹ - c.Iy⁻¹) / (c.Ix⁻¹ - c.Iz⁻¹) < 1 :=
      (div_lt_one hc.inv_ix_sub_inv_iz_pos).mpr (by linarith [hc.inv_iy_sub_inv_iz_pos])
    have hnn : -1 ≤ Real.sqrt ((c.Ix⁻¹ - c.Iy⁻¹) / (c.Ix⁻¹ - c.Iz⁻¹)) :=
      (by norm_num : (-1 : ℝ) ≤ 0).trans (Real.sqrt_nonneg _)
    have hcos : Real.cos (thetaCrit c) ^ 2 = (c.Ix⁻¹ - c.Iy⁻¹) / (c.Ix⁻¹ - c.Iz⁻¹) := by
      rw [thetaCrit_def, Real.cos_arccos hnn
        (Real.sqrt_lt' one_pos |>.mpr (by simpa using hdiv_lt1)).le, Real.sq_sqrt hdiv_pos.le]
    have hsin : Real.sin (thetaCrit c) ^ 2 = (c.Iy⁻¹ - c.Iz⁻¹) / (c.Ix⁻¹ - c.Iz⁻¹) := by
      rw [Real.sin_sq, hcos, sub_div' hc.inv_ix_sub_inv_iz_pos.ne']
      congr 1; ring
    simp only [rotEnergy_apply, unitAngMomBody_zero, unitAngMomBody_one, unitAngMomBody_two,
      Real.cos_zero, Real.sin_zero, one_mul, zero_mul, div_eq_mul_inv]
    rw [hsin, hcos]
    have hzx : c.Iz - c.Ix ≠ 0 := by linarith [hc.2.1, hc.2.2]
    field_simp [hc.inv_ix_sub_inv_iz_pos.ne', hx.ne', hy.ne', hz.ne', hzx]; ring
  have hR_atTop : Tendsto R (𝓝[<] (thetaCrit c)) atTop := by
    let twoKf : ℝ → ℝ := fun θ₀ ↦ 2 * rotEnergy c (unitAngMomBody 0 θ₀)
    let kf : ℝ → ℝ := fun θ₀ ↦ Dynamics.ellipticModulus c.vec (twoKf θ₀) 1
    let αf : ℝ → ℝ := fun θ₀ ↦ Dynamics.eulerRate c.vec (twoKf θ₀) 1
    have hcont_twoK : Continuous twoKf := by
      dsimp only [twoKf]
      simp only [rotEnergy_apply, unitAngMomBody_zero, unitAngMomBody_one, unitAngMomBody_two]
      fun_prop
    have hlow_crit : c.vec 0 * c.Iy⁻¹ < 1 := by
      rw [CoinInertia.vec_zero, ← div_eq_mul_inv]
      exact (div_lt_one hy).mpr hc.2.1
    have hksq_crit : Dynamics.ellipticModulusSq c.vec c.Iy⁻¹ 1 = 1 :=
      (Dynamics.ellipticModulusSq_eq_one_iff (I := c.vec) hc.2.1 hc.2.2 hlow_crit).mpr
        (by rw [CoinInertia.vec_one, mul_inv_cancel₀ hy.ne'])
    have hk_crit : Dynamics.ellipticModulus c.vec c.Iy⁻¹ 1 = 1 := by
      rw [Dynamics.ellipticModulus_def, hksq_crit, Real.sqrt_one]
    have hk_tendsto : Tendsto kf (𝓝[<] (thetaCrit c)) (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont_k : ContinuousAt (fun tk ↦ Dynamics.ellipticModulus c.vec tk 1) c.Iy⁻¹ := by
          simp only [Dynamics.ellipticModulus_def, Dynamics.ellipticModulusSq_def]
          refine Real.continuous_sqrt.continuousAt.comp ?_
          have hden_ne : (c.vec 2 - c.vec 1) * (1 - c.vec 0 * c.Iy⁻¹) ≠ 0 :=
            (mul_pos (sub_pos.mpr hc.2.2) (sub_pos.mpr hlow_crit)).ne'
          exact ((continuous_const.mul ((continuous_const.mul continuous_id).sub
            continuous_const)).continuousAt).div
            ((continuous_const.mul (continuous_const.sub
              (continuous_const.mul continuous_id))).continuousAt) hden_ne
        have h1 := hcont_k.tendsto.comp
          (hcont_twoK.tendsto' (thetaCrit c) c.Iy⁻¹ htwoK_crit)
        rw [hk_crit] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT hcrit.1] with θ₀ hθ₀
        have hc1_p := nutationC1_pos_of_lt_thetaCrit hc hθ₀
        have hc2_p : 0 < nutationC2 c 0 θ₀ :=
          hc1_p.trans_le ((nutationC1_le_nutationC2 hc 0 θ₀).1.trans
            (nutationC1_le_nutationC2 hc 0 θ₀).2.1)
        obtain ⟨_, _, _, _, _, hlow, hhigh, _, hk_lt, _, _⟩ :=
          coinAngMomUnit_eulerJacobiCurve hc 0 θ₀
            ⟨hθ₀.1, by linarith [hθ₀.2, hcrit.2, Real.pi_pos]⟩ hc1_p.ne' hc2_p
        have h2K : Dynamics.rotKineticEnergyTwo c.vec
            (fun i ↦ coinAngMomUnit c 1 0 θ₀ 0 i / c.vec i) = twoKf θ₀ := coin_twoK_eq hc 0 θ₀
        rw [h2K] at hlow hhigh hk_lt
        have hk2_lt : kf θ₀ ^ 2 < 1 := hk_lt.mp hc1_p
        have hk_pos := Dynamics.ellipticModulus_pos (I := c.vec) hc.2.1 hc.2.2 hlow hhigh
        rw [mem_Iio]
        nlinarith
    have hα_pos_crit : 0 < Dynamics.eulerRate c.vec c.Iy⁻¹ 1 :=
      Dynamics.eulerRate_pos hx hc.2.1 hc.2.2 hlow_crit
    have hα_tendsto : Tendsto αf (𝓝[<] (thetaCrit c)) (𝓝 (Dynamics.eulerRate c.vec c.Iy⁻¹ 1)) := by
      have hcont_α : Continuous αf := by
        dsimp only [αf]
        simp only [Dynamics.eulerRate_def]
        exact Real.continuous_sqrt.comp (((continuous_const.mul (continuous_const.sub
          (continuous_const.mul hcont_twoK)))).div_const _)
      exact (hcont_α.tendsto' (thetaCrit c) _
        (by dsimp only [αf, twoKf]; rw [htwoK_crit])).mono_left nhdsWithin_le_nhds
    have hdiv_atTop : Tendsto (fun θ₀ ↦
        (4 * c.Iy⁻¹ / (2 * Real.pi)) * (TauCeti.Real.legendreK (kf θ₀) / αf θ₀))
        (𝓝[<] (thetaCrit c)) atTop := by
      have hK_top := TauCeti.Real.tendsto_legendreK_nhdsLT_one.comp hk_tendsto
      have hquot := Filter.Tendsto.atTop_mul_pos (inv_pos.mpr hα_pos_crit) hK_top
        (hα_tendsto.inv₀ hα_pos_crit.ne')
      dsimp only [Function.comp_def] at hquot
      have hc_pos : 0 < 4 * c.Iy⁻¹ / (2 * Real.pi) :=
        div_pos (mul_pos (by norm_num) (inv_pos.mpr hy)) Real.two_pi_pos
      simpa only [div_eq_mul_inv] using hquot.const_mul_atTop hc_pos
    refine tendsto_atTop_mono' _ ?_ hdiv_atTop
    filter_upwards [Ioo_mem_nhdsLT hcrit.1] with θ₀ hθ₀
    have hc1_p := nutationC1_pos_of_lt_thetaCrit hc hθ₀
    have hθ_acute : θ₀ ∈ Set.Ioo 0 (Real.pi / 2) := ⟨hθ₀.1, hθ₀.2.trans hcrit.2⟩
    have hT_eq : coinPeriod c 0 θ₀ = 4 * TauCeti.Real.legendreK (kf θ₀) / αf θ₀ := by
      simp only [coinPeriod_def, twoKf, kf, αf, hc1_p, ↓reduceIte]
    rw [← hR_eq θ₀ hθ₀]
    have hpsi_ge : c.Iy⁻¹ * coinPeriod c 0 θ₀ ≤ coinPsi c 1 0 θ₀ 0 (coinPeriod c 0 θ₀) := by
      simp only [coinPsi_def, zero_add, one_mul]
      have hc2_p : 0 < nutationC2 c 0 θ₀ :=
        hc1_p.trans_le ((nutationC1_le_nutationC2 hc 0 θ₀).1.trans
          (nutationC1_le_nutationC2 hc 0 θ₀).2.1)
      have hT_pos := coinPeriod_pos hc 0 ⟨hθ_acute.1, by linarith [hθ_acute.2, Real.pi_pos]⟩
        hc1_p.ne' hc2_p
      have hconst_int : (∫ _ in (0 : ℝ)..coinPeriod c 0 θ₀, c.Iy⁻¹) =
          c.Iy⁻¹ * coinPeriod c 0 θ₀ := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
      rw [← hconst_int]
      have hcont_φ : Continuous (coinPhi c 1 0 θ₀) :=
        continuous_iff_continuousAt.mpr fun s ↦
          ((hasDerivAt_coinPhi_and_quarterPeriod hc hθ_acute hc1_p).1 s).continuousAt
      refine intervalIntegral.integral_mono_on hT_pos.le
        (continuous_const.intervalIntegrable _ _)
        ((((Real.continuous_cos.comp hcont_φ).pow 2).div_const c.Ix).add
          (((Real.continuous_sin.comp hcont_φ).pow 2).div_const c.Iy) |>.intervalIntegrable _ _)
        fun s _ ↦ ?_
      have hsc := Real.cos_sq_add_sin_sq (coinPhi c 1 0 θ₀ s)
      have hmul := congrArg (c.Iy⁻¹ * ·) hsc
      simp only [mul_add, mul_one] at hmul
      have hle_ix : c.Iy⁻¹ * Real.cos (coinPhi c 1 0 θ₀ s) ^ 2 ≤
          c.Ix⁻¹ * Real.cos (coinPhi c 1 0 θ₀ s) ^ 2 :=
        mul_le_mul_of_nonneg_right (inv_strictAnti₀ hx hc.2.1).le (sq_nonneg _)
      simp only [div_eq_mul_inv]
      linarith
    have hle_div := div_le_div_of_nonneg_right hpsi_ge Real.two_pi_pos.le
    refine le_trans (le_of_eq ?_) hle_div
    rw [hT_eq]; ring
  let θ₁ : ℝ := thetaCrit c / 2
  have hθ₁_mem : θ₁ ∈ Set.Ioo 0 (thetaCrit c) :=
    ⟨half_pos hcrit.1, half_lt_self hcrit.1⟩
  have hev : ∀ᶠ x in 𝓝[<] (thetaCrit c), R θ₁ + 1 ≤ R x ∧ x ∈ Set.Ioo θ₁ (thetaCrit c) :=
    (tendsto_atTop.mp hR_atTop (R θ₁ + 1)).and (Ioo_mem_nhdsLT hθ₁_mem.2)
  obtain ⟨θ₂, hR2, hθ₂_mem⟩ := hev.exists
  obtain ⟨r, hr_irr, hr1, hr2⟩ := exists_irrational_btwn (by linarith : R θ₁ < R θ₂)
  have hcont_Icc : ContinuousOn R (Set.Icc θ₁ θ₂) :=
    hR_cont.mono fun x hx ↦ ⟨lt_of_lt_of_le hθ₁_mem.1 hx.1, lt_of_le_of_lt hx.2 hθ₂_mem.2⟩
  obtain ⟨θ₀, hθ₀_Icc, hR0⟩ := intermediate_value_Icc hθ₂_mem.1.le hcont_Icc ⟨hr1.le, hr2.le⟩
  have hθ₀_crit : θ₀ ∈ Set.Ioo 0 (thetaCrit c) :=
    ⟨lt_of_lt_of_le hθ₁_mem.1 hθ₀_Icc.1, lt_of_le_of_lt hθ₀_Icc.2 hθ₂_mem.2⟩
  have hc1_0 := nutationC1_pos_of_lt_thetaCrit hc hθ₀_crit
  have hc2_0 : 0 < nutationC2 c 0 θ₀ :=
    hc1_0.trans_le ((nutationC1_le_nutationC2 hc 0 θ₀).1.trans
      (nutationC1_le_nutationC2 hc 0 θ₀).2.1)
  refine ⟨θ₀, ⟨hθ₀_crit.1, hθ₀_crit.2.trans hcrit.2⟩, hc1_0, hc2_0, ?_⟩
  rw [hR_eq θ₀ hθ₀_crit, hR0]
  exact hr_irr

end NonResonanceExistence

end Papers.arxiv_2310_02662
