module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Quesne,
   "Rational extensions of an oscillator-shaped quantum well potential in a position-dependent mass
   background", arXiv:2309.11364 (rat-ext-PDM-1-copie.tex; Phys. Scr. 98 (2023) 125264),
   https://arxiv.org/abs/2309.11364.
   Original paper copyright (c) 2023 C. Quesne, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   copyright holder is implied. See README.md. -/

public import Papers.arxiv_2309_11364.OscillatorPDM
public import Papers.arxiv_2309_11364.X1ScarfIExtension

import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact

/-!
# `X₁`-Jacobi Rational Extension of the Oscillator-Shaped PDM Quantum Well (`arXiv:2309.11364`)

Formalizes the `X₁`-Jacobi rationally extended oscillator-shaped position-dependent mass (PDM)
quantum well potential `V_eff,ext(x)` on `(a, b)` (`0 < a < b`) from Section 3, eqs. (3.5)–(3.10)
and Figs. 1–2, of C. Quesne, *Rational extensions of an oscillator-shaped quantum well potential in
a position-dependent mass background* (`arXiv:2309.11364`,
`rat-ext-PDM-1-copie.tex`), under standard Lean axioms.

## Main declarations

* Rational potential, infinite walls, and minimum displacement: `oscX1Rat`, `oscX1Potential`,
  `oscMinPoint`, `oscMinPoint_mem_Ioo`, `oscPotential_sub_minPoint`, `oscMinPoint_unique_min`,
  `oscX1Rat_neg_of_lt`, `oscX1Rat_zero_at_minPoint`, `oscX1Rat_pos_of_gt`,
  `hasDerivAt_oscX1Potential`, `deriv_oscX1Potential_minPoint`, `oscX1Potential_minPoint_lt_of_ge`,
  `exists_lt_oscMinPoint_min_oscX1Potential`, `tendsto_oscX1Potential_atTop_right`,
  `tendsto_oscX1Potential_atTop_left`.
* PCT bridge: `scarfIX1Denom_oscPctCoord_eq`, `pctPotential_oscX1_eq`, `oscX1Norm`,
  `oscX1Norm_pos`, `oscX1Norm_sq`, `oscX1Norm_eq_pct_scarfIX1Norm`, `oscX1Wave`,
  `contDiffAt_oscX1Wave`, `pctWave_scarfIX1Wave_eq_oscX1Wave`.
* PDM Schrödinger equation, boundary vanishing, `L²(a, b)` orthonormality, and completeness:
  `pdmSchrodingerOp_oscX1Wave`, `tendsto_oscX1Wave_right`, `tendsto_oscX1Wave_left`,
  `integrableOn_oscX1Wave_mul`, `integral_oscX1Wave_mul_Ioo`, `intervalIntegral_oscX1Wave_mul`,
  `ae_eq_zero_on_Ioo_of_forall_integral_oscX1Wave_mul_eq_zero`.
* Concrete benchmark & Figures 1–2 witness (`ω = a = 1, b = 3`): `oscX1_benchmark_witness`.

## Source correspondence

* `rat-ext-PDM-1-copie.tex`, Section 3, eqs. (3.5)–(3.10):
  - Eq. (3.5), eq. (3.6), and line 290: `oscX1Rat`, `oscX1Potential`,
    `oscMinPoint`, leftward shift of the potential minimum
    (`exists_lt_oscMinPoint_min_oscX1Potential`), and infinite-wall singularities
    (`tendsto_oscX1Potential_atTop_right`, `tendsto_oscX1Potential_atTop_left`).
  - Eq. (3.7), line 326, and Figs. 1–2: `oscX1_benchmark_witness`.
  - Eqs. (3.8)–(3.10): `oscX1Wave`, `oscX1Norm`, `oscX1Norm_eq_pct_scarfIX1Norm`,
    `pctWave_scarfIX1Wave_eq_oscX1Wave`, `pdmSchrodingerOp_oscX1Wave`, boundary vanishing,
    `L²(a, b)` orthonormality, and `L²(a, b)` completeness.

## Formalization Notes

None.
-/

public section

open ODE Polynomial Filter MeasureTheory Set
open scoped Nat Topology

namespace Papers.arxiv_2309_11364

/-! ### 1. Rational Potential and Leftward Displacement of Minimum -/

/-- The `X₁`-oscillator rational potential correction
`V_{eff,rat}(x) = ((a + b) x - 2 a b) / (a b x^2)`. -/
noncomputable def oscX1Rat (a b x : ℝ) : ℝ :=
  ((a + b) * x - 2 * a * b) / (a * b * x ^ 2)

/-- Definitional formula for `oscX1Rat`. -/
theorem oscX1Rat_def (a b : ℝ) :
    oscX1Rat a b = fun x ↦ ((a + b) * x - 2 * a * b) / (a * b * x ^ 2) := by rfl

/-- Pointwise evaluation formula for `oscX1Rat`. -/
@[simp, grind =]
theorem oscX1Rat_apply (a b x : ℝ) :
    oscX1Rat a b x = ((a + b) * x - 2 * a * b) / (a * b * x ^ 2) := by rfl

/-- The `X₁`-oscillator rationally extended PDM potential
`V_{eff,ext}(x) = V_{eff}(x) + V_{eff,rat}(x)`. -/
noncomputable def oscX1Potential (ω a b x : ℝ) : ℝ :=
  oscPotential ω a b x + oscX1Rat a b x

/-- Definitional formula for `oscX1Potential`. -/
theorem oscX1Potential_def (ω a b : ℝ) :
    oscX1Potential ω a b = fun x ↦ oscPotential ω a b x + oscX1Rat a b x := by rfl

/-- Pointwise evaluation formula for `oscX1Potential`. -/
@[simp, grind =]
theorem oscX1Potential_apply (ω a b x : ℝ) :
    oscX1Potential ω a b x = oscPotential ω a b x + oscX1Rat a b x := by rfl

/-- Minimum location `x_{min} = 2 a b / (a + b)` of the unextended potential `oscPotential`. -/
noncomputable def oscMinPoint (a b : ℝ) : ℝ :=
  2 * a * b / (a + b)

/-- Definitional formula for `oscMinPoint`. -/
theorem oscMinPoint_def (a b : ℝ) :
    oscMinPoint a b = 2 * a * b / (a + b) := by rfl

/-- Pointwise evaluation formula for `oscMinPoint`. -/
@[simp, grind =]
theorem oscMinPoint_apply (a b : ℝ) :
    oscMinPoint a b = 2 * a * b / (a + b) := by rfl

/-- For `0 < a < b`, the harmonic mean `oscMinPoint a b = 2ab/(a+b)` lies in `(a, b)`. -/
theorem oscMinPoint_mem_Ioo {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    oscMinPoint a b ∈ Ioo a b := by
  have hb : 0 < b := ha.trans hab
  have hs : 0 < a + b := by linarith
  rw [oscMinPoint_apply, mem_Ioo, lt_div_iff₀ hs, div_lt_iff₀ hs]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Exact square-completion identity for `oscPotential` around `oscMinPoint a b` on `(a, b)`. -/
theorem oscPotential_sub_minPoint {ω a b x : ℝ} (ha : 0 < a) (hab : a < b) (hx : x ∈ Ioo a b) :
    oscPotential ω a b x - oscPotential ω a b (oscMinPoint a b) =
      a * b * ω ^ 2 * ((a + b) * x - 2 * a * b) ^ 2 /
        (4 * (b - a) ^ 2 * (x - a) * (b - x)) := by
  have hb : 0 < b := ha.trans hab
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hs : a + b ≠ 0 := by linarith
  have hx1 : x - a ≠ 0 := (sub_pos.mpr hx.1).ne'
  have hx2 : b - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hVm : oscPotential ω a b (oscMinPoint a b) = a ^ 2 * b ^ 2 * ω ^ 2 / (b - a) ^ 2 := by
    rw [oscPotential_def, oscMinPoint_apply,
      show 2 * a * b / (a + b) - a = a * (b - a) / (a + b) by field_simp [hs]; ring,
      show b - 2 * a * b / (a + b) = b * (b - a) / (a + b) by field_simp [hs]; ring]
    field_simp [ha.ne', hb.ne', hba, hs]; ring
  rw [hVm, oscPotential_def]; field_simp [hba, hx1, hx2]; ring

/-- `oscMinPoint a b` is the unique global minimizer of `oscPotential ω a b` on `(a, b)`. -/
theorem oscMinPoint_unique_min {ω a b : ℝ} (hω : 0 < ω) (ha : 0 < a) (hab : a < b) :
    (∀ x ∈ Ioo a b, oscPotential ω a b (oscMinPoint a b) ≤ oscPotential ω a b x) ∧
      ∀ x ∈ Ioo a b, oscPotential ω a b x = oscPotential ω a b (oscMinPoint a b) →
        x = oscMinPoint a b := by
  have hb : 0 < b := ha.trans hab; have hba : 0 < b - a := sub_pos.mpr hab
  have hs : a + b ≠ 0 := by linarith
  refine ⟨fun x hx ↦ ?_, fun x hx heq ↦ ?_⟩
  · have hx1 : 0 < x - a := sub_pos.mpr hx.1; have hx2 : 0 < b - x := sub_pos.mpr hx.2
    linarith [oscPotential_sub_minPoint (ω := ω) ha hab hx,
      show 0 ≤ a * b * ω ^ 2 * ((a + b) * x - 2 * a * b) ^ 2 /
        (4 * (b - a) ^ 2 * (x - a) * (b - x)) by positivity]
  · have hx1 : 0 < x - a := sub_pos.mpr hx.1; have hx2 : 0 < b - x := sub_pos.mpr hx.2
    have hsub := oscPotential_sub_minPoint (ω := ω) ha hab hx
    rw [heq, sub_self] at hsub
    have hnum := (div_eq_zero_iff.mp hsub.symm).resolve_right (by positivity)
    have hsq := (mul_eq_zero.mp hnum).resolve_left (by positivity)
    have hlin : (a + b) * x - 2 * a * b = 0 := sq_eq_zero_iff.mp hsq
    rw [oscMinPoint_apply]; field_simp [hs]; linarith

/-- `oscX1Rat a b x < 0` for `0 < x < oscMinPoint a b`. -/
theorem oscX1Rat_neg_of_lt {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx0 : 0 < x)
    (hx : x < oscMinPoint a b) : oscX1Rat a b x < 0 := by
  have hs : 0 < a + b := by linarith
  rw [oscMinPoint_apply, lt_div_iff₀ hs] at hx
  rw [oscX1Rat_apply]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- `oscX1Rat a b (oscMinPoint a b) = 0` for `0 < a` and `0 < b`. -/
theorem oscX1Rat_zero_at_minPoint {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    oscX1Rat a b (oscMinPoint a b) = 0 := by
  have hs : a + b ≠ 0 := by linarith
  rw [oscX1Rat_apply, oscMinPoint_apply,
    show (a + b) * (2 * a * b / (a + b)) - 2 * a * b = 0 by field_simp [hs]; ring, zero_div]

/-- `0 < oscX1Rat a b x` for `oscMinPoint a b < x` when `0 < a` and `0 < b`. -/
theorem oscX1Rat_pos_of_gt {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : oscMinPoint a b < x) : 0 < oscX1Rat a b x := by
  have hs : 0 < a + b := by linarith
  have hm_pos : 0 < oscMinPoint a b := by rw [oscMinPoint_apply]; positivity
  have hx0 : 0 < x := hm_pos.trans hx
  rw [oscMinPoint_apply, div_lt_iff₀ hs] at hx
  rw [oscX1Rat_apply]; exact div_pos (by linarith) (by positivity)

/-- Exact first derivative of `oscX1Potential ω a b` at any `x ∈ (a, b)` when `0 < a < b`. -/
theorem hasDerivAt_oscX1Potential {ω a b x : ℝ} (ha : 0 < a) (hab : a < b) (hx : x ∈ Ioo a b) :
    HasDerivAt (oscX1Potential ω a b)
      (a * b * ω ^ 2 * x * ((a + b) * x - 2 * a * b) / (4 * (x - a) ^ 2 * (b - x) ^ 2) +
        (4 * a * b - (a + b) * x) / (a * b * x ^ 3)) x := by
  have hb : 0 < b := ha.trans hab; have hx0 : 0 < x := ha.trans hx.1
  have hx1 : x - a ≠ 0 := (sub_pos.mpr hx.1).ne'; have hx2 : b - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hd_osc : HasDerivAt (oscPotential ω a b)
      (a * b * ω ^ 2 * x * ((a + b) * x - 2 * a * b) / (4 * (x - a) ^ 2 * (b - x) ^ 2)) x := by
    rw [show oscPotential ω a b = fun t ↦ a * b * ω ^ 2 * t ^ 2 / (4 * (t - a) * (b - t)) from
      funext (oscPotential_def ω a b)]
    refine (((hasDerivAt_pow 2 x).const_mul (a * b * ω ^ 2)).fun_div
      ((((hasDerivAt_id' x).sub_const a).const_mul 4).fun_mul
        ((hasDerivAt_const x b).fun_sub (hasDerivAt_id' x))) (by positivity)).congr_deriv ?_
    field_simp [hx1, hx2]; ring
  have hd_rat : HasDerivAt (oscX1Rat a b) ((4 * a * b - (a + b) * x) / (a * b * x ^ 3)) x := by
    rw [oscX1Rat_def]
    refine (((((hasDerivAt_id' x).const_mul (a + b)).sub_const (2 * a * b))).fun_div
      ((hasDerivAt_pow 2 x).const_mul (a * b)) (by positivity)).congr_deriv ?_
    field_simp [ha.ne', hb.ne', hx0.ne']; ring
  rw [oscX1Potential_def]; exact hd_osc.add hd_rat

/-- Strict positivity of the derivative of `oscX1Potential` at `oscMinPoint a b`:
`deriv (oscX1Potential ω a b) (oscMinPoint a b) = 2 / oscMinPoint a b ^ 3 > 0`. -/
theorem deriv_oscX1Potential_minPoint {ω a b : ℝ} (ha : 0 < a) (hab : a < b) :
    deriv (oscX1Potential ω a b) (oscMinPoint a b) = 2 / oscMinPoint a b ^ 3 ∧
      0 < 2 / oscMinPoint a b ^ 3 := by
  have hb : 0 < b := ha.trans hab; have hm := oscMinPoint_mem_Ioo ha hab
  have hm_pos : 0 < oscMinPoint a b := ha.trans hm.1; have hs : a + b ≠ 0 := by linarith
  have halg : a * b * ω ^ 2 * oscMinPoint a b * ((a + b) * oscMinPoint a b - 2 * a * b) /
      (4 * (oscMinPoint a b - a) ^ 2 * (b - oscMinPoint a b) ^ 2) +
      (4 * a * b - (a + b) * oscMinPoint a b) / (a * b * oscMinPoint a b ^ 3) =
      2 / oscMinPoint a b ^ 3 := by
    rw [show (a + b) * oscMinPoint a b - 2 * a * b = 0 by
        rw [oscMinPoint_apply]; field_simp [hs]; ring, mul_zero, zero_div, zero_add,
      show 4 * a * b - (a + b) * oscMinPoint a b = 2 * a * b by
        rw [oscMinPoint_apply]; field_simp [hs]; ring]
    field_simp [ha.ne', hb.ne', hm_pos.ne']
  exact ⟨(hasDerivAt_oscX1Potential (ω := ω) ha hab hm).deriv.trans halg, by positivity⟩

/-- For all `x ∈ (oscMinPoint a b, b)`, `oscX1Potential ω a b (oscMinPoint a b) <`
`oscX1Potential ω a b x`. -/
theorem oscX1Potential_minPoint_lt_of_ge {ω a b x : ℝ} (hω : 0 < ω) (ha : 0 < a) (hab : a < b)
    (hx0 : oscMinPoint a b < x) (hx1 : x < b) :
    oscX1Potential ω a b (oscMinPoint a b) < oscX1Potential ω a b x := by
  have hb : 0 < b := ha.trans hab; have hm := oscMinPoint_mem_Ioo ha hab
  have hx_mem : x ∈ Ioo a b := ⟨hm.1.trans hx0, hx1⟩
  obtain ⟨hle, huniq⟩ := oscMinPoint_unique_min hω ha hab
  have hlt_osc : oscPotential ω a b (oscMinPoint a b) < oscPotential ω a b x :=
    lt_of_le_of_ne (hle x hx_mem) fun heq ↦ hx0.ne' (huniq x hx_mem heq.symm)
  have hrat0 := oscX1Rat_zero_at_minPoint ha hb; have hrat_pos := oscX1Rat_pos_of_gt ha hb hx0
  rw [oscX1Potential_apply, oscX1Potential_apply]; linarith

/-- Non-strict comparison for `x ∈ [oscMinPoint a b, b)`. -/
theorem oscX1Potential_minPoint_le_of_ge {ω a b x : ℝ} (hω : 0 < ω) (ha : 0 < a) (hab : a < b)
    (hx0 : oscMinPoint a b ≤ x) (hx1 : x < b) :
    oscX1Potential ω a b (oscMinPoint a b) ≤ oscX1Potential ω a b x :=
  (eq_or_lt_of_le hx0).elim (fun h ↦ h ▸ le_rfl) fun h ↦
    (oscX1Potential_minPoint_lt_of_ge hω ha hab h hx1).le

/-- **Leftward displacement of the global minimum** of `oscX1Potential` on `(a, b)`:
`oscX1Potential ω a b` attains a global minimum on `(a, b)` at a point strictly to the left of
`oscMinPoint a b = 2ab/(a+b)`. -/
theorem exists_lt_oscMinPoint_min_oscX1Potential {ω a b : ℝ} (hω : 0 < ω) (ha : 0 < a)
    (hab : a < b) :
    ∃ x₀ ∈ Ioo a (oscMinPoint a b),
      ∀ x ∈ Ioo a b, oscX1Potential ω a b x₀ ≤ oscX1Potential ω a b x := by
  have hb : 0 < b := ha.trans hab; have hba : 0 < b - a := sub_pos.mpr hab
  set m := oscMinPoint a b; have hm : m ∈ Ioo a b := oscMinPoint_mem_Ioo ha hab
  obtain ⟨hd_eq, hd_pos⟩ := deriv_oscX1Potential_minPoint (ω := ω) ha hab
  have hd_m : HasDerivAt (oscX1Potential ω a b) (2 / m ^ 3) m :=
    (hasDerivAt_oscX1Potential ha hab hm).congr_deriv
      ((hasDerivAt_oscX1Potential ha hab hm).deriv.symm.trans hd_eq)
  have hslope_lim : Tendsto (slope (oscX1Potential ω a b) m) (𝓝[<] m) (𝓝 (2 / m ^ 3)) :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp hd_m).1
  have hev_x1 : ∀ᶠ y in 𝓝[<] m, y ∈ Ioo a m ∧ 0 < slope (oscX1Potential ω a b) m y := by
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hm.1 hm.2),
      self_mem_nhdsWithin, hslope_lim (Ioi_mem_nhds hd_pos)] with y hy hy_lt hs
    exact ⟨⟨hy.1, hy_lt⟩, hs⟩
  obtain ⟨x₁, hx₁_mem, hsl_pos⟩ := hev_x1.exists
  have hVx₁_lt_Vm : oscX1Potential ω a b x₁ < oscX1Potential ω a b m := by
    rw [slope_def_field, div_pos_iff] at hsl_pos
    rcases hsl_pos with ⟨_, hpos⟩ | ⟨hneg, _⟩ <;> linarith [hx₁_mem.2]
  have hrat_lb : ∀ x ∈ Ioo a b, -(2 / a ^ 2) ≤ oscX1Rat a b x := fun x hx ↦ by
    have hx0 : 0 < x := ha.trans hx.1
    have hnum : -(2 * a * b) ≤ (a + b) * x - 2 * a * b := by
      have : 0 < (a + b) * x := by positivity
      linarith
    have hden2 : a * b * a ^ 2 ≤ a * b * x ^ 2 :=
      mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hx.1.le) (by positivity)
    calc -(2 / a ^ 2) = -(2 * a * b) / (a * b * a ^ 2) := by field_simp [ha.ne', hb.ne']
      _ ≤ -(2 * a * b) / (a * b * x ^ 2) := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden2
      _ ≤ ((a + b) * x - 2 * a * b) / (a * b * x ^ 2) :=
          div_le_div_of_nonneg_right hnum (by positivity)
  set K : ℝ := max (oscX1Potential ω a b x₁ + 2 / a ^ 2 + 1) 1
  have hK : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  set δ : ℝ := min ((x₁ - a) / 2) (a ^ 3 * b * ω ^ 2 / (4 * (b - a) * K))
  have hδ_pos : 0 < δ := lt_min (by linarith [hx₁_mem.1]) (by positivity)
  have hδ_le_x1 : a + δ ≤ x₁ := by
    linarith [min_le_left ((x₁ - a) / 2) (a ^ 3 * b * ω ^ 2 / (4 * (b - a) * K)), hx₁_mem.1]
  have hcont : ContinuousOn (oscX1Potential ω a b) (Icc (a + δ) m) := fun x hx ↦
    (hasDerivAt_oscX1Potential (ω := ω) ha hab
      ⟨by linarith [hx.1], hx.2.trans_lt hm.2⟩).continuousAt.continuousWithinAt
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨x₁, hδ_le_x1, hx₁_mem.2.le⟩ hcont
  have hx₀_Ioo : x₀ ∈ Ioo a m := by
    have hx₀_le_x1 : oscX1Potential ω a b x₀ ≤ oscX1Potential ω a b x₁ :=
      hx₀_min ⟨hδ_le_x1, hx₁_mem.2.le⟩
    exact ⟨by linarith [hx₀_mem.1],
      lt_of_le_of_ne hx₀_mem.2 fun heq ↦ by linarith [heq ▸ hx₀_le_x1]⟩
  refine ⟨x₀, hx₀_Ioo, fun x hx ↦ ?_⟩
  rcases lt_or_ge x (a + δ) with hx_left | hx_ge_aδ
  · have hx0 : 0 < x := ha.trans hx.1
    have hxa_pos : 0 < x - a := sub_pos.mpr hx.1; have hbx_pos : 0 < b - x := sub_pos.mpr hx.2
    have hδ_bound : δ ≤ a ^ 3 * b * ω ^ 2 / (4 * (b - a) * K) := min_le_right _ _
    have hosc_gt : K < oscPotential ω a b x := by
      have hx2_gt : a ^ 2 < x ^ 2 := sq_lt_sq' (by linarith) hx.1
      have hden_lt : 4 * (x - a) * (b - x) < 4 * δ * (b - a) := by nlinarith [hx.2, hx_left]
      have hK_le : K ≤ a ^ 3 * b * ω ^ 2 / (4 * δ * (b - a)) := by
        rw [le_div_iff₀ (by positivity)]; linarith [(le_div_iff₀ (by positivity)).mp hδ_bound]
      have h1 : a ^ 3 * b * ω ^ 2 / (4 * δ * (b - a)) <
          a * b * ω ^ 2 * x ^ 2 / (4 * (x - a) * (b - x)) :=
        calc a ^ 3 * b * ω ^ 2 / (4 * δ * (b - a))
            < a * b * ω ^ 2 * x ^ 2 / (4 * δ * (b - a)) := by
              refine div_lt_div_of_pos_right ?_ (by positivity)
              nlinarith [mul_pos ha (mul_pos hb (sq_pos_of_pos hω))]
          _ < a * b * ω ^ 2 * x ^ 2 / (4 * (x - a) * (b - x)) :=
              div_lt_div_of_pos_left (by positivity) (by positivity) hden_lt
      rw [oscPotential_def]; exact hK_le.trans_lt h1
    have hVx1_lt_Vx : oscX1Potential ω a b x₁ < oscX1Potential ω a b x := by
      have hK1 : oscX1Potential ω a b x₁ + 2 / a ^ 2 + 1 ≤ K := le_max_left _ _
      have hr := hrat_lb x hx; rw [oscX1Potential_apply ω a b x]; linarith
    exact (hx₀_min ⟨hδ_le_x1, hx₁_mem.2.le⟩).trans hVx1_lt_Vx.le
  · rcases le_or_gt x m with hx_le_m | hx_gt_m
    · exact hx₀_min ⟨hx_ge_aδ, hx_le_m⟩
    · exact (hx₀_min ⟨hδ_le_x1, hx₁_mem.2.le⟩).trans
        (hVx₁_lt_Vm.trans (oscX1Potential_minPoint_lt_of_ge hω ha hab hx_gt_m hx.2)).le

/-! ### 2. PCT Dictionary Equivalence (`scarfIX1` → `oscX1`) -/

/-- Exact PCT denominator identity on `[a, b]`:
`scarfIX1Denom (oscPctA ω a b) (oscPctB ω a b) (oscPctCoord a b x) = 2ωabx / (b - a)`. -/
theorem scarfIX1Denom_oscPctCoord_eq {ω a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b) :
    scarfIX1Denom (oscPctA ω a b) (oscPctB ω a b) (oscPctCoord a b x) =
      2 * ω * a * b * x / (b - a) := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [scarfIX1Denom_apply, oscPctCoord_sin hab hx, oscPctA_def, oscPctB_def]; field_simp [hba]; ring

/-- Exact PCT potential matching for the `X₁`-extended oscillator PDM potential on `(a, b)`:
`pctPotential (oscMass a b) (scarfIX1Potential (oscPctA ω a b) (oscPctB ω a b))
  (oscPctCoord a b) (oscPctABar a b) (oscPctCBar ω a b) x = oscX1Potential ω a b x`. -/
theorem pctPotential_oscX1_eq {ω a b x : ℝ} (hω : ω ≠ 0) (ha : 0 < a) (hab : a < b)
    (hx : x ∈ Ioo a b) :
    pctPotential (oscMass a b) (scarfIX1Potential (oscPctA ω a b) (oscPctB ω a b))
        (oscPctCoord a b) (oscPctABar a b) (oscPctCBar ω a b) x =
      oscX1Potential ω a b x := by
  have hb : 0 < b := ha.trans hab; have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hx0 : x ≠ 0 := (ha.trans hx.1).ne'
  have hD := scarfIX1Denom_oscPctCoord_eq (ω := ω) hab (Ioo_subset_Icc_self hx)
  have hD_ne : 2 * ω * a * b * x / (b - a) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hω) ha.ne')
      hb.ne') hx0) hba
  have haBar_sq : oscPctABar a b ^ 2 = 1 / (a * b) := by
    rw [oscPctABar_def, div_pow, neg_one_sq, Real.sq_sqrt (mul_pos ha hb).le]
  have hrat : oscPctABar a b ^ 2 *
      scarfIX1Rat (oscPctA ω a b) (oscPctB ω a b) (oscPctCoord a b x) = oscX1Rat a b x := by
    rw [haBar_sq, scarfIX1Rat_apply, hD, oscPctA_def, oscPctB_def, oscX1Rat_apply]
    field_simp [hω, ha.ne', hb.ne', hba, hx0, hD_ne]; ring
  rw [pctPotential_apply, scarfIX1Potential_apply,
    show oscPctABar a b ^ 2 * (scarfIPotential (oscPctA ω a b) (oscPctB ω a b) (oscPctCoord a b x)
          + scarfIX1Rat (oscPctA ω a b) (oscPctB ω a b) (oscPctCoord a b x)) +
        pctMassPotential (oscMass a b) x + oscPctCBar ω a b =
      pctPotential (oscMass a b) (scarfIPotential (oscPctA ω a b) (oscPctB ω a b))
        (oscPctCoord a b) (oscPctABar a b) (oscPctCBar ω a b) x +
        oscPctABar a b ^ 2 * scarfIX1Rat (oscPctA ω a b) (oscPctB ω a b) (oscPctCoord a b x) by
      rw [pctPotential_apply]; ring,
    pctPotential_osc_eq ha hab hx, hrat, oscX1Potential_apply]

/-! ### 3. Normalization Constants and Wavefunctions -/

/-- `L²(a, b)` normalization constant `N_n` of the `n`-th `X₁`-oscillator PDM eigenfunction. -/
noncomputable def oscX1Norm (ω a b : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt
    (((ω * a * b * (a + b) / (b - a) + 2 * n + 1) * (n ! : ℝ) *
        Real.Gamma (ω * a * b * (a + b) / (b - a) + n + 1)) /
      ((b - a) ^ (ω * a * b * (a + b) / (b - a) - 1) *
        (ω * (a * b ^ 2) / (b - a) + n + 1) *
        (ω * (a ^ 2 * b) / (b - a) + n + 1) *
        Real.Gamma (ω * (a * b ^ 2) / (b - a) + n) *
        Real.Gamma (ω * (a ^ 2 * b) / (b - a) + n)))

/-- Definitional formula for `oscX1Norm`. -/
theorem oscX1Norm_def (ω a b : ℝ) (n : ℕ) :
    oscX1Norm ω a b n =
      Real.sqrt
        (((ω * a * b * (a + b) / (b - a) + 2 * n + 1) * (n ! : ℝ) *
            Real.Gamma (ω * a * b * (a + b) / (b - a) + n + 1)) /
          ((b - a) ^ (ω * a * b * (a + b) / (b - a) - 1) *
            (ω * (a * b ^ 2) / (b - a) + n + 1) *
            (ω * (a ^ 2 * b) / (b - a) + n + 1) *
            Real.Gamma (ω * (a * b ^ 2) / (b - a) + n) *
            Real.Gamma (ω * (a ^ 2 * b) / (b - a) + n))) := by rfl

private lemma oscX1Norm_radicand_pos {ω a b : ℝ} (hω : 0 < ω) (ha : 0 < a) (hab : a < b)
    (n : ℕ) :
    0 < ((ω * a * b * (a + b) / (b - a) + 2 * n + 1) * (n ! : ℝ) *
        Real.Gamma (ω * a * b * (a + b) / (b - a) + n + 1)) /
      ((b - a) ^ (ω * a * b * (a + b) / (b - a) - 1) *
        (ω * (a * b ^ 2) / (b - a) + n + 1) *
        (ω * (a ^ 2 * b) / (b - a) + n + 1) *
        Real.Gamma (ω * (a * b ^ 2) / (b - a) + n) *
        Real.Gamma (ω * (a ^ 2 * b) / (b - a) + n)) := by
  have hb : 0 < b := ha.trans hab; have hba : 0 < b - a := sub_pos.mpr hab
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hp1 : 0 < ω * a * b * (a + b) / (b - a) := by positivity
  have hp2 : 0 < ω * (a * b ^ 2) / (b - a) := by positivity
  have hp3 : 0 < ω * (a ^ 2 * b) / (b - a) := by positivity
  exact div_pos
    (mul_pos (mul_pos (by linarith) (Nat.cast_pos.mpr n.factorial_pos))
      (Real.Gamma_pos_of_pos (by linarith)))
    (mul_pos (mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hba _) (by linarith)) (by linarith))
      (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by linarith)))

/-- Strict positivity of `oscX1Norm ω a b n` for `0 < ω` and `0 < a < b`. -/
theorem oscX1Norm_pos {ω a b : ℝ} (hω : 0 < ω) (ha : 0 < a) (hab : a < b) (n : ℕ) :
    0 < oscX1Norm ω a b n := by
  rw [oscX1Norm_def]; exact Real.sqrt_pos.mpr (oscX1Norm_radicand_pos hω ha hab n)

/-- Squared normalization constant `oscX1Norm ω a b n ^ 2` for `0 < ω` and `0 < a < b`. -/
theorem oscX1Norm_sq {ω a b : ℝ} (hω : 0 < ω) (ha : 0 < a) (hab : a < b) (n : ℕ) :
    oscX1Norm ω a b n ^ 2 =
      ((ω * a * b * (a + b) / (b - a) + 2 * n + 1) * (n ! : ℝ) *
          Real.Gamma (ω * a * b * (a + b) / (b - a) + n + 1)) /
        ((b - a) ^ (ω * a * b * (a + b) / (b - a) - 1) *
          (ω * (a * b ^ 2) / (b - a) + n + 1) *
          (ω * (a ^ 2 * b) / (b - a) + n + 1) *
          Real.Gamma (ω * (a * b ^ 2) / (b - a) + n) *
          Real.Gamma (ω * (a ^ 2 * b) / (b - a) + n)) := by
  rw [oscX1Norm_def]; exact Real.sq_sqrt (oscX1Norm_radicand_pos hω ha hab n).le

private lemma oscPct_scarfIX1_params {ω a b : ℝ} (hω : 0 < ω) (ha : 0 < a) (hab : a < b) :
    0 < oscPctB ω a b ∧ 1 / 2 < oscPctA ω a b - oscPctB ω a b := by
  have hb : 0 < b := ha.trans hab; have hba : 0 < b - a := sub_pos.mpr hab
  rw [oscPctA_def, oscPctB_def]
  refine ⟨by positivity, ?_⟩
  have halg : (ω * (a * b / (b - a)) * (a + b) + 1) / 2 - ω * a * b / 2 - 1 / 2 =
      ω * a ^ 2 * b / (b - a) := by field_simp [hba.ne']; ring
  linarith [show 0 < ω * a ^ 2 * b / (b - a) by positivity]

/-- Exact PCT normalization matching:
`oscX1Norm ω a b n = oscPctLam a b / ω * (a * b)^(-3/4) * (2 / (b - a))^((ωab(a+b)/(b-a)-1)/2) *
scarfIX1Norm (oscPctA ω a b) (oscPctB ω a b) n`. -/
theorem oscX1Norm_eq_pct_scarfIX1Norm {ω a b : ℝ} (hω : 0 < ω) (ha : 0 < a) (hab : a < b)
    (n : ℕ) :
    oscX1Norm ω a b n =
      oscPctLam a b / ω * (a * b) ^ (-(3 / 4 : ℝ)) *
        (2 / (b - a)) ^ ((ω * a * b * ((a + b) / (b - a)) - 1) / 2) *
        scarfIX1Norm (oscPctA ω a b) (oscPctB ω a b) n := by
  have hb : 0 < b := ha.trans hab; have hba : 0 < b - a := sub_pos.mpr hab
  have hab_pos : 0 < a * b := mul_pos ha hb
  obtain ⟨hB, hAB⟩ := oscPct_scarfIX1_params hω ha hab
  have hrhs : 0 ≤ oscPctLam a b / ω * (a * b) ^ (-(3 / 4 : ℝ)) *
      (2 / (b - a)) ^ ((ω * a * b * ((a + b) / (b - a)) - 1) / 2) *
      scarfIX1Norm (oscPctA ω a b) (oscPctB ω a b) n := by
    rw [oscPctLam_def]
    exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg hab_pos.le _) hω.le)
      (Real.rpow_nonneg hab_pos.le _)) (Real.rpow_nonneg (by positivity) _))
      (scarfIX1Norm_pos hB hAB n).le
  refine (sq_eq_sq₀ (oscX1Norm_pos hω ha hab n).le hrhs).mp ?_
  set p : ℝ := ω * a * b * (a + b) / (b - a) - 1
  have hlam_sq : (oscPctLam a b / ω * (a * b) ^ (-(3 / 4 : ℝ))) ^ 2 =
      1 / (ω ^ 2 * a ^ 2 * b ^ 2) := by
    rw [oscPctLam_def, div_mul_eq_mul_div, div_pow, ← mul_pow, ← Real.rpow_add hab_pos,
      show -(1 / 4 : ℝ) + -(3 / 4 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    field_simp [hω.ne', ha.ne', hb.ne']
  have h2ba_sq : ((2 / (b - a)) ^ (p / 2)) ^ 2 = (2 : ℝ) ^ p / (b - a) ^ p := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
      div_mul_cancel₀ _ two_ne_zero, Real.div_rpow (by norm_num) hba.le]
  rw [oscX1Norm_sq hω ha hab n, show ω * a * b * ((a + b) / (b - a)) - 1 = p by dsimp [p]; ring,
    mul_pow, mul_pow, hlam_sq, h2ba_sq, scarfIX1Norm_sq hB hAB n,
    show ω * a * b * (a + b) / (b - a) - 1 = p from rfl,
    show (2 : ℝ) ^ (2 * oscPctA ω a b - 4) = (2 : ℝ) ^ p / 4 by
      rw [show 2 * oscPctA ω a b - 4 = p - 2 by
          rw [oscPctA_def]; dsimp only [p]; field_simp [hba.ne']; ring,
        Real.rpow_sub two_pos, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num],
    show oscPctB ω a b ^ 2 = ω ^ 2 * (a * b) ^ 2 / 4 by rw [oscPctB_def]; ring,
    show 2 * oscPctA ω a b + 2 * (n : ℝ) = ω * a * b * (a + b) / (b - a) + 2 * n + 1 by
      rw [oscPctA_def]; field_simp [hba.ne']; ring,
    show 2 * oscPctA ω a b + (n : ℝ) = ω * a * b * (a + b) / (b - a) + n + 1 by
      rw [oscPctA_def]; field_simp [hba.ne']; ring,
    show oscPctA ω a b - oscPctB ω a b + (n : ℝ) + 1 / 2 = ω * (a ^ 2 * b) / (b - a) + n + 1 by
      rw [oscPctA_def, oscPctB_def]; field_simp [hba.ne']; ring,
    show oscPctA ω a b + oscPctB ω a b + (n : ℝ) + 1 / 2 = ω * (a * b ^ 2) / (b - a) + n + 1 by
      rw [oscPctA_def, oscPctB_def]; field_simp [hba.ne']; ring,
    show oscPctA ω a b - oscPctB ω a b + (n : ℝ) - 1 / 2 = ω * (a ^ 2 * b) / (b - a) + n by
      rw [oscPctA_def, oscPctB_def]; field_simp [hba.ne']; ring,
    show oscPctA ω a b + oscPctB ω a b + (n : ℝ) - 1 / 2 = ω * (a * b ^ 2) / (b - a) + n by
      rw [oscPctA_def, oscPctB_def]; field_simp [hba.ne']; ring]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2pow_ne : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hbapow_ne : (b - a) ^ p ≠ 0 := (Real.rpow_pos_of_pos hba _).ne'
  have hG1 : Real.Gamma (ω * (a * b ^ 2) / (b - a) + n) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG2 : Real.Gamma (ω * (a ^ 2 * b) / (b - a) + n) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hω.ne', ha.ne', hb.ne', hba.ne', h2pow_ne, hbapow_ne, hG1, hG2,
    (by positivity : 0 < ω * (a * b ^ 2) / (b - a) + n + 1).ne',
    (by positivity : 0 < ω * (a ^ 2 * b) / (b - a) + n + 1).ne']

/-- Normalized `n`-th bound-state wavefunction `ψ_n(x)` of the `X₁`-extended oscillator PDM well.
-/
noncomputable def oscX1Wave (ω a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  oscX1Norm ω a b n / x *
    (x - a) ^ (ω / 2 * (a ^ 2 * b / (b - a))) *
    (b - x) ^ (ω / 2 * (a * b ^ 2 / (b - a))) *
    (x1JacobiPoly (ω * (a * b ^ 2 / (b - a))) (ω * (a ^ 2 * b / (b - a))) n).eval
      ((2 * x - a - b) / (b - a))

/-- Definitional formula for `oscX1Wave`. -/
theorem oscX1Wave_def (ω a b : ℝ) (n : ℕ) :
    oscX1Wave ω a b n = fun x ↦
      oscX1Norm ω a b n / x *
        (x - a) ^ (ω / 2 * (a ^ 2 * b / (b - a))) *
        (b - x) ^ (ω / 2 * (a * b ^ 2 / (b - a))) *
        (x1JacobiPoly (ω * (a * b ^ 2 / (b - a))) (ω * (a ^ 2 * b / (b - a))) n).eval
          ((2 * x - a - b) / (b - a)) := by rfl

/-- Pointwise evaluation formula for `oscX1Wave`. -/
@[simp, grind =]
theorem oscX1Wave_apply (ω a b : ℝ) (n : ℕ) (x : ℝ) :
    oscX1Wave ω a b n x =
      oscX1Norm ω a b n / x *
        (x - a) ^ (ω / 2 * (a ^ 2 * b / (b - a))) *
        (b - x) ^ (ω / 2 * (a * b ^ 2 / (b - a))) *
        (x1JacobiPoly (ω * (a * b ^ 2 / (b - a))) (ω * (a ^ 2 * b / (b - a))) n).eval
          ((2 * x - a - b) / (b - a)) := by rfl

private lemma contDiffAt_poly_eval' (P : ℝ[X]) {k : WithTop ℕ∞} (y : ℝ) :
    ContDiffAt ℝ k (fun t ↦ P.eval t) y :=
  P.induction_on' (fun _ _ hp hq ↦ by simpa only [eval_add] using hp.add hq) fun m c ↦ by
    simpa only [eval_monomial] using
      (contDiffAt_const.mul (contDiffAt_id.pow m) : ContDiffAt ℝ k (fun t : ℝ ↦ c * t ^ m) y)

/-- Smoothness (`C^k` for every `k`) of `oscX1Wave ω a b n` at `x ∈ (a, b)` when `x ≠ 0`. -/
theorem contDiffAt_oscX1Wave (ω a b : ℝ) (n : ℕ) {k : WithTop ℕ∞} {x : ℝ}
    (hx : x ∈ Ioo a b) (hx0 : x ≠ 0) :
    ContDiffAt ℝ k (oscX1Wave ω a b n) x := by
  have hxa : x - a ≠ 0 := (sub_pos.mpr hx.1).ne'
  have hbx : b - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have haff : ContDiffAt ℝ k (fun t : ℝ ↦ (2 * t - a - b) / (b - a)) x :=
    (((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const).sub contDiffAt_const).div_const _
  rw [oscX1Wave_def]
  exact ((((contDiffAt_const.div contDiffAt_id hx0).mul
      ((contDiffAt_id.sub contDiffAt_const).rpow_const_of_ne hxa)).mul
      ((contDiffAt_const.sub contDiffAt_id).rpow_const_of_ne hbx)).mul
      ((contDiffAt_poly_eval' _ _).comp x haff))

/-- Exact wavefunction matching under PCT (`scarfIX1Wave` → `oscX1Wave`) on `(a, b)`:
`pctWave (oscMass a b) (scarfIX1Wave (oscPctA ω a b) (oscPctB ω a b) n) (oscPctCoord a b)
  (oscPctLam a b) x = (-1 : ℝ) ^ (n + 1) * oscX1Wave ω a b n x`. -/
theorem pctWave_scarfIX1Wave_eq_oscX1Wave {ω a b : ℝ} (hω : 0 < ω) (ha : 0 < a) (hab : a < b)
    (n : ℕ) {x : ℝ} (hx : x ∈ Ioo a b) :
    pctWave (oscMass a b) (scarfIX1Wave (oscPctA ω a b) (oscPctB ω a b) n) (oscPctCoord a b)
        (oscPctLam a b) x =
      (-1 : ℝ) ^ (n + 1) * oscX1Wave ω a b n x := by
  have hb : 0 < b := ha.trans hab; have hba : 0 < b - a := sub_pos.mpr hab
  have hx1 : 0 < x - a := sub_pos.mpr hx.1; have hx2 : 0 < b - x := sub_pos.mpr hx.2
  have hx0 : 0 < x := ha.trans hx.1
  have hM : oscMass a b x ^ (1 / 4 : ℝ) =
      (a * b) ^ (1 / 4 : ℝ) * (x - a) ^ (-(1 / 4 : ℝ)) * (b - x) ^ (-(1 / 4 : ℝ)) := by
    rw [oscMass_def, Real.div_rpow (mul_pos ha hb).le (mul_pos hx1 hx2).le,
      Real.mul_rpow hx1.le hx2.le, div_eq_mul_inv, mul_inv, ← Real.rpow_neg hx1.le,
      ← Real.rpow_neg hx2.le, mul_assoc]
  have hs_sub : 1 - Real.sin (oscPctCoord a b x) = 2 * (x - a) / (b - a) := by
    rw [oscPctCoord_sin hab (Ioo_subset_Icc_self hx)]; field_simp [hba.ne']; ring
  have hs_add : 1 + Real.sin (oscPctCoord a b x) = 2 * (b - x) / (b - a) := by
    rw [oscPctCoord_sin hab (Ioo_subset_Icc_self hx)]; field_simp [hba.ne']; ring
  have hp1 : (1 - Real.sin (oscPctCoord a b x)) ^ ((oscPctA ω a b - oscPctB ω a b) / 2) =
      (2 / (b - a)) ^ ((oscPctA ω a b - oscPctB ω a b) / 2) *
        (x - a) ^ ((oscPctA ω a b - oscPctB ω a b) / 2) := by
    rw [hs_sub, show 2 * (x - a) / (b - a) = (2 / (b - a)) * (x - a) by ring,
      Real.mul_rpow (by positivity) hx1.le]
  have hp2 : (1 + Real.sin (oscPctCoord a b x)) ^ ((oscPctA ω a b + oscPctB ω a b) / 2) =
      (2 / (b - a)) ^ ((oscPctA ω a b + oscPctB ω a b) / 2) *
        (b - x) ^ ((oscPctA ω a b + oscPctB ω a b) / 2) := by
    rw [hs_add, show 2 * (b - x) / (b - a) = (2 / (b - a)) * (b - x) by ring,
      Real.mul_rpow (by positivity) hx2.le]
  have hp2ba : (2 / (b - a)) ^ ((oscPctA ω a b - oscPctB ω a b) / 2) *
      (2 / (b - a)) ^ ((oscPctA ω a b + oscPctB ω a b) / 2) =
      (2 / (b - a)) ^ oscPctA ω a b := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
  have hxa : (x - a) ^ (-(1 / 4 : ℝ)) * (x - a) ^ ((oscPctA ω a b - oscPctB ω a b) / 2) =
      (x - a) ^ (ω / 2 * (a ^ 2 * b / (b - a))) := by
    rw [← Real.rpow_add hx1]; congr 1; rw [oscPctA_def, oscPctB_def]; field_simp [hba.ne']; ring
  have hbx : (b - x) ^ (-(1 / 4 : ℝ)) * (b - x) ^ ((oscPctA ω a b + oscPctB ω a b) / 2) =
      (b - x) ^ (ω / 2 * (a * b ^ 2 / (b - a))) := by
    rw [← Real.rpow_add hx2]; congr 1; rw [oscPctA_def, oscPctB_def]; field_simp [hba.ne']; ring
  have hD := scarfIX1Denom_oscPctCoord_eq (ω := ω) hab (Ioo_subset_Icc_self hx)
  have hpref : oscPctLam a b * (a * b) ^ (1 / 4 : ℝ) *
      scarfIX1Norm (oscPctA ω a b) (oscPctB ω a b) n * (2 / (b - a)) ^ oscPctA ω a b /
      (2 * ω * a * b * x / (b - a)) = oscX1Norm ω a b n / x := by
    rw [oscX1Norm_eq_pct_scarfIX1Norm hω ha hab n,
      show (2 / (b - a)) ^ oscPctA ω a b =
          (2 / (b - a)) ^ ((ω * a * b * ((a + b) / (b - a)) - 1) / 2) * (2 / (b - a)) by
        rw [show oscPctA ω a b = (ω * a * b * ((a + b) / (b - a)) - 1) / 2 + 1 by
            rw [oscPctA_def]; field_simp [hba.ne']; ring,
          Real.rpow_add (by positivity), Real.rpow_one],
      show (a * b) ^ (1 / 4 : ℝ) = (a * b) * (a * b) ^ (-(3 / 4 : ℝ)) by
        nth_rw 2 [← Real.rpow_one (a * b)]
        rw [← Real.rpow_add (mul_pos ha hb)]; congr 1; norm_num]
    field_simp [hω.ne', ha.ne', hb.ne', hba.ne', hx0.ne']
  have hjac : (x1JacobiPoly (oscPctA ω a b - oscPctB ω a b - 1 / 2)
        (oscPctA ω a b + oscPctB ω a b - 1 / 2) n).eval (Real.sin (oscPctCoord a b x)) =
      (-1 : ℝ) ^ (n + 1) * (x1JacobiPoly (ω * (a * b ^ 2 / (b - a)))
        (ω * (a ^ 2 * b / (b - a))) n).eval ((2 * x - a - b) / (b - a)) := by
    have hβα : ω * (a * b ^ 2 / (b - a)) ≠ ω * (a ^ 2 * b / (b - a)) := fun heq ↦ by
      have hsub : ω * a * b * (b - a) / (b - a) = 0 := by
        calc ω * a * b * (b - a) / (b - a)
            = ω * (a * b ^ 2 / (b - a)) - ω * (a ^ 2 * b / (b - a)) := by field_simp [hba.ne']
          _ = 0 := sub_eq_zero.mpr heq
      linarith [show 0 < ω * a * b * (b - a) / (b - a) by positivity]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [show oscPctA ω a b - oscPctB ω a b - 1 / 2 = ω * (a ^ 2 * b / (b - a)) by
        rw [oscPctA_def, oscPctB_def]; field_simp [hba.ne']; ring,
      show oscPctA ω a b + oscPctB ω a b - 1 / 2 = ω * (a * b ^ 2 / (b - a)) by
        rw [oscPctA_def, oscPctB_def]; field_simp [hba.ne']; ring,
      oscPctCoord_sin hab (Ioo_subset_Icc_self hx),
      x1JacobiPoly_eval_neg hβα (by positivity) (by positivity) ((2 * x - a - b) / (b - a))]
  rw [pctWave_apply, scarfIX1Wave_def, scarfIGround_def, hM, hp1, hp2, hD, hjac,
    oscX1Wave_apply]
  calc oscPctLam a b *
        ((a * b) ^ (1 / 4 : ℝ) * (x - a) ^ (-(1 / 4 : ℝ)) * (b - x) ^ (-(1 / 4 : ℝ))) *
        (scarfIX1Norm (oscPctA ω a b) (oscPctB ω a b) n *
          ((2 / (b - a)) ^ ((oscPctA ω a b - oscPctB ω a b) / 2) *
            (x - a) ^ ((oscPctA ω a b - oscPctB ω a b) / 2) *
            ((2 / (b - a)) ^ ((oscPctA ω a b + oscPctB ω a b) / 2) *
              (b - x) ^ ((oscPctA ω a b + oscPctB ω a b) / 2)) /
            (2 * ω * a * b * x / (b - a))) *
          ((-1 : ℝ) ^ (n + 1) * (x1JacobiPoly (ω * (a * b ^ 2 / (b - a)))
            (ω * (a ^ 2 * b / (b - a))) n).eval ((2 * x - a - b) / (b - a))))
      = (-1 : ℝ) ^ (n + 1) *
          ((oscPctLam a b * (a * b) ^ (1 / 4 : ℝ) *
              scarfIX1Norm (oscPctA ω a b) (oscPctB ω a b) n *
              ((2 / (b - a)) ^ ((oscPctA ω a b - oscPctB ω a b) / 2) *
                (2 / (b - a)) ^ ((oscPctA ω a b + oscPctB ω a b) / 2)) /
              (2 * ω * a * b * x / (b - a))) *
            ((x - a) ^ (-(1 / 4 : ℝ)) * (x - a) ^ ((oscPctA ω a b - oscPctB ω a b) / 2)) *
            ((b - x) ^ (-(1 / 4 : ℝ)) * (b - x) ^ ((oscPctA ω a b + oscPctB ω a b) / 2)) *
            (x1JacobiPoly (ω * (a * b ^ 2 / (b - a)))
              (ω * (a ^ 2 * b / (b - a))) n).eval ((2 * x - a - b) / (b - a))) := by ring
    _ = _ := by rw [hp2ba, hpref, hxa, hbx]

/-! ### 4. PDM Schrödinger Equation, Boundary Vanishing, `L²` Orthonormality, and Completeness -/

/-- **Main `X₁`-Oscillator PDM Schrödinger Eigenvalue Theorem**:
for `0 < ω`, `0 < a < b`, `n : ℕ`, and `x ∈ (a, b)`, `oscX1Wave ω a b n` solves the BenDaniel–Duke
PDM Schrödinger equation with potential `oscX1Potential ω a b` and eigenvalue `oscEnergy ω a b n`.
-/
theorem pdmSchrodingerOp_oscX1Wave {ω a b : ℝ} (hω : 0 < ω) (ha : 0 < a) (hab : a < b)
    (n : ℕ) {x : ℝ} (hx : x ∈ Ioo a b) :
    pdmSchrodingerOp (oscMass a b) (oscX1Potential ω a b) (oscX1Wave ω a b n) x =
      oscEnergy ω a b n * oscX1Wave ω a b n x := by
  obtain ⟨hB, hAB⟩ := oscPct_scarfIX1_params hω ha hab
  have hdu : deriv (oscPctCoord a b) =ᶠ[𝓝 x]
      fun t ↦ oscPctABar a b * Real.sqrt (oscMass a b t) :=
    eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ ht ↦ (hasDerivAt_oscPctCoord ha hab ht).deriv
  have hu := oscPctCoord_mem_Ioo hx
  have hD_ne : scarfIX1Denom (oscPctA ω a b) (oscPctB ω a b) (oscPctCoord a b x) ≠ 0 := by
    rw [scarfIX1Denom_oscPctCoord_eq hab (Ioo_subset_Icc_self hx)]
    have hb : 0 < b := ha.trans hab; have hba : 0 < b - a := sub_pos.mpr hab
    have hx0 : 0 < x := ha.trans hx.1; positivity
  have hpct := pdmSchrodingerOp_pctWave_eigen (contDiffAt_oscMass a b hx) (oscMass_pos ha hab hx)
    (contDiffAt_oscPctCoord a b hx) hdu (contDiffAt_scarfIX1Wave _ _ n hu hD_ne)
    (schrodingerOp_scarfIX1Wave hB hAB n hu) (cBar := oscPctCBar ω a b) (lam := oscPctLam a b)
  rw [oscPctABar_sq_mul_scarfIEnergy_add_cBar_eq ω ha hab n] at hpct
  have hpot_ev : pctPotential (oscMass a b) (scarfIX1Potential (oscPctA ω a b) (oscPctB ω a b))
      (oscPctCoord a b) (oscPctABar a b) (oscPctCBar ω a b) =ᶠ[𝓝 x] oscX1Potential ω a b :=
    eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ ht ↦ pctPotential_oscX1_eq hω.ne' ha hab ht
  have hwave_ev : pctWave (oscMass a b) (scarfIX1Wave (oscPctA ω a b) (oscPctB ω a b) n)
      (oscPctCoord a b) (oscPctLam a b) =ᶠ[𝓝 x]
      fun t ↦ (-1 : ℝ) ^ (n + 1) * oscX1Wave ω a b n t :=
    eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ ht ↦
      pctWave_scarfIX1Wave_eq_oscX1Wave hω ha hab n ht
  rw [pdmSchrodingerOp_congr EventuallyEq.rfl hpot_ev hwave_ev, pdmSchrodingerOp_const_mul,
    hwave_ev.eq_of_nhds] at hpct
  exact mul_left_cancel₀ (pow_ne_zero (n + 1) (by norm_num : (-1 : ℝ) ≠ 0))
    (by linear_combination hpct)

private lemma continuousAt_oscX1Wave_of_pos {ω a b x : ℝ} (hω : 0 < ω) (ha : 0 < a) (hab : a < b)
    (hx0 : 0 < x) (n : ℕ) : ContinuousAt (oscX1Wave ω a b n) x := by
  have hb : 0 < b := ha.trans hab; have hba : 0 < b - a := sub_pos.mpr hab
  have hp1 : 0 < ω / 2 * (a ^ 2 * b / (b - a)) := by positivity
  have hp2 : 0 < ω / 2 * (a * b ^ 2 / (b - a)) := by positivity
  rw [oscX1Wave_def]
  exact (((continuousAt_const.div continuousAt_id hx0.ne').mul
      ((continuous_id.sub continuous_const).continuousAt.rpow_const (Or.inr hp1.le))).mul
      ((continuous_const.sub continuous_id).continuousAt.rpow_const (Or.inr hp2.le))).mul
    ((x1JacobiPoly _ _ _).continuous.comp
      ((((continuous_const.mul continuous_id).sub continuous_const).sub
        continuous_const).div_const _)).continuousAt

/-- Dirichlet boundary vanishing `ψ_n(x) → 0` as `x → a` (in particular as `x → a⁺`) for
`0 < ω` and `0 < a < b`. -/
theorem tendsto_oscX1Wave_right {ω a b : ℝ} (hω : 0 < ω) (ha : 0 < a) (hab : a < b) (n : ℕ) :
    Tendsto (oscX1Wave ω a b n) (𝓝 a) (𝓝 0) := by
  have hb : 0 < b := ha.trans hab; have hba : 0 < b - a := sub_pos.mpr hab
  have hp1 : ω / 2 * (a ^ 2 * b / (b - a)) ≠ 0 :=
    (by positivity : 0 < ω / 2 * (a ^ 2 * b / (b - a))).ne'
  rw [← show oscX1Wave ω a b n a = 0 by
    rw [oscX1Wave_apply, sub_self, Real.zero_rpow hp1, mul_zero, zero_mul, zero_mul]]
  exact (continuousAt_oscX1Wave_of_pos hω ha hab ha n).tendsto

/-- Dirichlet boundary vanishing `ψ_n(x) → 0` as `x → b` (in particular as `x → b⁻`) for
`0 < ω` and `0 < a < b`. -/
theorem tendsto_oscX1Wave_left {ω a b : ℝ} (hω : 0 < ω) (ha : 0 < a) (hab : a < b) (n : ℕ) :
    Tendsto (oscX1Wave ω a b n) (𝓝 b) (𝓝 0) := by
  have hb : 0 < b := ha.trans hab; have hba : 0 < b - a := sub_pos.mpr hab
  have hp2 : ω / 2 * (a * b ^ 2 / (b - a)) ≠ 0 :=
    (by positivity : 0 < ω / 2 * (a * b ^ 2 / (b - a))).ne'
  rw [← show oscX1Wave ω a b n b = 0 by
    rw [oscX1Wave_apply, sub_self, Real.zero_rpow hp2, mul_zero, zero_mul]]
  exact (continuousAt_oscX1Wave_of_pos hω ha hab hb n).tendsto

private lemma oscX1Wave_mul_eq_pctWave_mul {ω a b : ℝ} (hω : 0 < ω) (ha : 0 < a) (hab : a < b)
    (m n : ℕ) :
    EqOn (fun x ↦ oscX1Wave ω a b m x * oscX1Wave ω a b n x)
      (fun x ↦ ((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (n + 1)) *
        (pctWave (oscMass a b) (scarfIX1Wave (oscPctA ω a b) (oscPctB ω a b) m)
          (oscPctCoord a b) (oscPctLam a b) x *
        pctWave (oscMass a b) (scarfIX1Wave (oscPctA ω a b) (oscPctB ω a b) n)
          (oscPctCoord a b) (oscPctLam a b) x))
      (Ioo a b) := fun x hx ↦ by
  dsimp only
  rw [pctWave_scarfIX1Wave_eq_oscX1Wave hω ha hab m hx,
    pctWave_scarfIX1Wave_eq_oscX1Wave hω ha hab n hx]
  have hm : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1) = 1 := by rw [← mul_pow]; norm_num
  have hn : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
  calc oscX1Wave ω a b m x * oscX1Wave ω a b n x
      = ((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1)) * ((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1)) *
          (oscX1Wave ω a b m x * oscX1Wave ω a b n x) := by rw [hm, hn, one_mul, one_mul]
    _ = _ := by ring

private lemma oscPctABar_ne_zero' {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : oscPctABar a b ≠ 0 := by
  rw [oscPctABar_def]; exact div_ne_zero (by norm_num) (Real.sqrt_pos.mpr (mul_pos ha hb)).ne'

private lemma oscPctLam_ne_zero' {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : oscPctLam a b ≠ 0 := by
  rw [oscPctLam_def]; exact (Real.rpow_pos_of_pos (mul_pos ha hb) _).ne'

private lemma oscPctLam_sq_eq_abs' {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    oscPctLam a b ^ 2 = |oscPctABar a b| := by
  have hab : 0 < a * b := mul_pos ha hb
  rw [oscPctLam_def, oscPctABar_def, abs_div, abs_neg, abs_one,
    abs_of_pos (Real.sqrt_pos.mpr hab), Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul hab.le, show -(1 / 4 : ℝ) * (2 : ℕ) = -(1 / 2 : ℝ) by norm_num,
    Real.rpow_neg hab.le, (one_div _).symm]

/-- Integrability of `x ↦ oscX1Wave ω a b m x * oscX1Wave ω a b n x` on `(a, b)` for `0 < ω`
and `0 < a < b`. -/
theorem integrableOn_oscX1Wave_mul {ω a b : ℝ} (hω : 0 < ω) (ha : 0 < a) (hab : a < b)
    (m n : ℕ) :
    IntegrableOn (fun x ↦ oscX1Wave ω a b m x * oscX1Wave ω a b n x) (Ioo a b) := by
  have hb : 0 < b := ha.trans hab; obtain ⟨hB, hAB⟩ := oscPct_scarfIX1_params hω ha hab
  have hint_pct : IntegrableOn
      (fun x ↦ pctWave (oscMass a b) (scarfIX1Wave (oscPctA ω a b) (oscPctB ω a b) m)
          (oscPctCoord a b) (oscPctLam a b) x *
        pctWave (oscMass a b) (scarfIX1Wave (oscPctA ω a b) (oscPctB ω a b) n)
          (oscPctCoord a b) (oscPctLam a b) x) (Ioo a b) := by
    rw [integrableOn_pctWave_mul_iff (oscPctABar_ne_zero' ha hb) (oscPctLam_ne_zero' ha hb)
      (fun _ hx ↦ oscMass_pos ha hab hx)
      (fun _ hx ↦ (hasDerivAt_oscPctCoord ha hab hx).hasDerivWithinAt)
      (oscPctCoord_injOn a b hab), oscPctCoord_image_Ioo hab]
    exact integrableOn_scarfIX1Wave_mul hB hAB m n
  exact IntegrableOn.congr_fun (hint_pct.const_mul ((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (n + 1)))
    (oscX1Wave_mul_eq_pctWave_mul hω ha hab m n).symm measurableSet_Ioo

/-- **Exact `L²(a, b)` orthonormality** of `oscX1Wave` for `0 < ω` and `0 < a < b`:
`∫ x in Ioo a b, ψ_m(x) ψ_n(x) = δ_{mn}`. -/
theorem integral_oscX1Wave_mul_Ioo {ω a b : ℝ} (hω : 0 < ω) (ha : 0 < a) (hab : a < b)
    (m n : ℕ) :
    ∫ x in Ioo a b, oscX1Wave ω a b m x * oscX1Wave ω a b n x = if m = n then 1 else 0 := by
  have hb : 0 < b := ha.trans hab; obtain ⟨hB, hAB⟩ := oscPct_scarfIX1_params hω ha hab
  rw [setIntegral_congr_fun measurableSet_Ioo (oscX1Wave_mul_eq_pctWave_mul hω ha hab m n),
    integral_const_mul,
    pct_orthonormal_transfer (oscPctABar_ne_zero' ha hb) (fun _ hx ↦ oscMass_pos ha hab hx)
      (fun _ hx ↦ (hasDerivAt_oscPctCoord ha hab hx).hasDerivWithinAt)
      (oscPctCoord_injOn a b hab) (oscPctCoord_image_Ioo hab) (oscPctLam_sq_eq_abs' ha hb),
    integral_scarfIX1Wave_mul_Ioo hB hAB m n]
  split_ifs with hmn
  · subst hmn; rw [← mul_pow]; norm_num
  · rw [mul_zero]

/-- Interval-integral form of `L²(a, b)` orthonormality of `oscX1Wave` for `0 < ω` and
`0 < a < b`. -/
theorem intervalIntegral_oscX1Wave_mul {ω a b : ℝ} (hω : 0 < ω) (ha : 0 < a) (hab : a < b)
    (m n : ℕ) :
    ∫ x in a..b, oscX1Wave ω a b m x * oscX1Wave ω a b n x = if m = n then 1 else 0 := by
  rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
    integral_oscX1Wave_mul_Ioo hω ha hab m n]

private lemma inv_oscPctCoord_left' {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b) :
    (a + b - (b - a) * Real.sin (oscPctCoord a b x)) / 2 = x := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [oscPctCoord_sin hab hx]; field_simp [hba.ne']; ring

private lemma inv_oscPctCoord_right' {a b y : ℝ} (hab : a < b)
    (hy : y ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (a + b - (b - a) * Real.sin y) / 2 ∈ Ioo a b ∧
      oscPctCoord a b ((a + b - (b - a) * Real.sin y) / 2) = y := by
  have hs : Real.sin y ∈ Ioo (-1 : ℝ) 1 := Real.sinPartialHomeomorph.map_source' hy
  have hba : 0 < b - a := sub_pos.mpr hab
  refine ⟨⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩, ?_⟩
  rw [oscPctCoord_def, show (2 * ((a + b - (b - a) * Real.sin y) / 2) - a - b) / (b - a) =
      -Real.sin y by field_simp [hba.ne']; ring,
    Real.arcsin_neg, neg_neg, Real.arcsin_sin hy.1.le hy.2.le]

/-- **Completeness of `oscX1Wave` in `L²(a, b)`**: for `0 < ω` and `0 < a < b`, any
`f ∈ L²(a, b)` orthogonal to every `oscX1Wave ω a b n` vanishes Lebesgue-almost everywhere on
`(a, b)`. -/
theorem ae_eq_zero_on_Ioo_of_forall_integral_oscX1Wave_mul_eq_zero {ω a b : ℝ} (hω : 0 < ω)
    (ha : 0 < a) (hab : a < b) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo a b)))
    (hzero : ∀ n : ℕ, ∫ x in Ioo a b, f x * oscX1Wave ω a b n x = 0) :
    f =ᵐ[volume.restrict (Ioo a b)] 0 := by
  have hb : 0 < b := ha.trans hab; obtain ⟨hB, hAB⟩ := oscPct_scarfIX1_params hω ha hab
  let S := Ioo a b; let T := Ioo (-(Real.pi / 2)) (Real.pi / 2)
  let xOfU : ℝ → ℝ := fun y ↦ (a + b - (b - a) * Real.sin y) / 2
  let g : ℝ → ℝ := fun y ↦ f (xOfU y) / (oscPctLam a b * oscMass a b (xOfU y) ^ (1 / 4 : ℝ))
  have haBar_ne := oscPctABar_ne_zero' ha hb; have hlam_ne := oscPctLam_ne_zero' ha hb
  have hdu_within : ∀ x ∈ S, HasDerivWithinAt (oscPctCoord a b)
      (oscPctABar a b * Real.sqrt (oscMass a b x)) S x := fun _ hx ↦
    (hasDerivAt_oscPctCoord ha hab hx).hasDerivWithinAt
  have hxOfU_cont : Continuous xOfU :=
    (continuous_const.sub (continuous_const.mul Real.continuous_sin)).div_const 2
  have hg_meas : AEStronglyMeasurable g (volume.restrict T) := by
    let f₀ : ℝ → ℝ := hf.aestronglyMeasurable.mk f; have hae_f := hf.aestronglyMeasurable.ae_eq_mk
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo, ae_iff] at hae_f
    simp only [not_imp] at hae_f
    have hnull_img : volume (oscPctCoord a b '' {x | x ∈ S ∧ f x ≠ f₀ x}) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        (fun x hx ↦ (hasDerivAt_oscPctCoord ha hab hx.1).differentiableAt.differentiableWithinAt)
        hae_f
    have hsub : {y | y ∈ T ∧ f (xOfU y) ≠ f₀ (xOfU y)} ⊆
        oscPctCoord a b '' {x | x ∈ S ∧ f x ≠ f₀ x} := fun y ⟨hyT, hyne⟩ ↦
      ⟨xOfU y, ⟨(inv_oscPctCoord_right' hab hyT).1, hyne⟩, (inv_oscPctCoord_right' hab hyT).2⟩
    have hae_comp : (fun y ↦ f (xOfU y)) =ᵐ[volume.restrict T] fun y ↦ f₀ (xOfU y) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo, ae_iff]; simp only [not_imp]
      exact measure_mono_null hsub hnull_img
    have hden_meas : Measurable (fun y ↦ oscPctLam a b * oscMass a b (xOfU y) ^ (1 / 4 : ℝ)) := by
      have hM : Measurable (oscMass a b) := by
        rw [show oscMass a b = fun x ↦ a * b / ((x - a) * (b - x)) from funext (oscMass_def a b)]
        exact measurable_const.div
          ((measurable_id.sub measurable_const).mul (measurable_const.sub measurable_id))
      exact measurable_const.mul ((hM.comp hxOfU_cont.measurable).pow_const _)
    rw [show g = fun y ↦ f (xOfU y) * (oscPctLam a b * oscMass a b (xOfU y) ^ (1 / 4 : ℝ))⁻¹ from
      funext fun _ ↦ div_eq_mul_inv _ _]
    exact ((hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp
      hxOfU_cont.measurable).stronglyMeasurable.aestronglyMeasurable.congr
      hae_comp.symm).mul hden_meas.inv.stronglyMeasurable.aestronglyMeasurable
  have hpct_g_eq : ∀ x ∈ S,
      pctWave (oscMass a b) g (oscPctCoord a b) (oscPctLam a b) x = f x := fun x hx ↦ by
    have hx_inv : xOfU (oscPctCoord a b x) = x :=
      inv_oscPctCoord_left' hab (Ioo_subset_Icc_self hx)
    have hM_ne : oscMass a b x ^ (1 / 4 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos (oscMass_pos ha hab hx) _).ne'
    rw [pctWave_apply]; dsimp only [g]; rw [hx_inv]; field_simp [hlam_ne, hM_ne]
  have hf_sq : IntegrableOn (fun x ↦ f x * f x) S := by
    have hsq := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
    exact IntegrableOn.congr_fun hsq (fun x _ ↦ sq (f x)) measurableSet_Ioo
  have hg_sq : IntegrableOn (fun y ↦ g y * g y) T := by
    rw [show T = Ioo (-(Real.pi / 2)) (Real.pi / 2) from rfl, ← oscPctCoord_image_Ioo hab,
      ← integrableOn_pctWave_mul_iff haBar_ne hlam_ne (fun _ hx ↦ oscMass_pos ha hab hx)
        hdu_within (oscPctCoord_injOn a b hab)]
    exact hf_sq.congr_fun (fun x hx ↦ by rw [hpct_g_eq x hx]) measurableSet_Ioo
  have hg_memLp : MemLp g 2 (volume.restrict T) :=
    (memLp_two_iff_integrable_sq hg_meas).mpr
      (hg_sq.congr_fun (fun y _ ↦ (sq (g y)).symm) measurableSet_Ioo)
  have hg_orth : ∀ n : ℕ,
      ∫ y in T, g y * scarfIX1Wave (oscPctA ω a b) (oscPctB ω a b) n y = 0 := fun n ↦ by
    rw [← pct_orthonormal_transfer haBar_ne (fun _ hx ↦ oscMass_pos ha hab hx)
      hdu_within (oscPctCoord_injOn a b hab) (oscPctCoord_image_Ioo hab)
      (oscPctLam_sq_eq_abs' ha hb)]
    have hcongr : ∫ x in S, pctWave (oscMass a b) g (oscPctCoord a b) (oscPctLam a b) x *
          pctWave (oscMass a b) (scarfIX1Wave (oscPctA ω a b) (oscPctB ω a b) n)
            (oscPctCoord a b) (oscPctLam a b) x =
        (-1 : ℝ) ^ (n + 1) * ∫ x in S, f x * oscX1Wave ω a b n x := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      rw [hpct_g_eq x hx, pctWave_scarfIX1Wave_eq_oscX1Wave hω ha hab n hx]; ring
    rw [hcongr, hzero n, mul_zero]
  have hg_zero :=
    ae_eq_zero_on_Ioo_of_forall_integral_scarfIX1Wave_mul_eq_zero hB hAB hg_memLp hg_orth
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo, ae_iff] at hg_zero
  simp only [Pi.zero_apply, not_imp] at hg_zero
  have hxOfU_diff : DifferentiableOn ℝ xOfU {y | y ∈ T ∧ g y ≠ 0} :=
    (((differentiable_const _).sub
      (Real.differentiable_sin.const_mul _)).div_const _).differentiableOn
  have hsub_S : {x | x ∈ S ∧ f x ≠ 0} ⊆ xOfU '' {y | y ∈ T ∧ g y ≠ 0} := by
    rintro x ⟨hxS, hfx⟩
    have hx_inv : xOfU (oscPctCoord a b x) = x :=
      inv_oscPctCoord_left' hab (Ioo_subset_Icc_self hxS)
    have hden_ne : oscPctLam a b * oscMass a b x ^ (1 / 4 : ℝ) ≠ 0 :=
      mul_ne_zero hlam_ne (Real.rpow_pos_of_pos (oscMass_pos ha hab hxS) _).ne'
    refine ⟨oscPctCoord a b x, ⟨oscPctCoord_mem_Ioo hxS, ?_⟩, hx_inv⟩
    change f (xOfU (oscPctCoord a b x)) /
      (oscPctLam a b * oscMass a b (xOfU (oscPctCoord a b x)) ^ (1 / 4 : ℝ)) ≠ 0
    rw [hx_inv]; exact div_ne_zero hfx hden_ne
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo, ae_iff]
  simp only [Pi.zero_apply, not_imp]
  exact measure_mono_null hsub_S
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hxOfU_diff hg_zero)

/-! ### 5. Concrete Benchmark Witness & Figures 1–2 (`ω = a = 1`, `b = 3`) -/

private lemma x1JacobiPoly_nine_halves_three_halves_zero_eval (z : ℝ) :
    (x1JacobiPoly (9 / 2) (3 / 2) 0).eval z = -(1 / 2) * z - 4 / 3 := by
  have h := x1JacobiPoly_eval_neg (α := 3 / 2) (β := 9 / 2) (n := 0)
    (by norm_num) (by norm_num) (by norm_num) z
  rw [x1JacobiPoly_three_halves_nine_halves_zero] at h
  simp only [eval_add, eval_mul, eval_C, eval_X, zero_add, pow_one] at h; linarith

private lemma x1JacobiPoly_nine_halves_three_halves_one_eval (z : ℝ) :
    (x1JacobiPoly (9 / 2) (3 / 2) 1).eval z = -2 * z ^ 2 - 23 / 4 * z - 2 := by
  have h := x1JacobiPoly_eval_neg (α := 3 / 2) (β := 9 / 2) (n := 1)
    (by norm_num) (by norm_num) (by norm_num) z
  rw [x1JacobiPoly_three_halves_nine_halves_one] at h
  simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_pow, eval_X] at h
  norm_num at h; linarith

private lemma x1JacobiPoly_nine_halves_three_halves_two_eval (z : ℝ) :
    (x1JacobiPoly (9 / 2) (3 / 2) 2).eval z = -(45 / 16) * z * (2 * z ^ 2 + 6 * z + 3) := by
  have h3 := congrArg (eval z) (jacobiPoly_three_term_cleared ℝ (9 / 2) (3 / 2) 0)
  simp only [Nat.cast_zero, zero_add, mul_zero, eval_sub, eval_mul, eval_add, eval_C, eval_X,
    jacobiPoly_one, jacobiPoly_zero, eval_one] at h3
  have hP2 : (jacobiPoly ℝ (9 / 2) (3 / 2) 2).eval z = 45 / 4 * z ^ 2 + 27 / 4 * z - 1 / 8 := by
    linarith
  have hgkm := congrArg (eval z)
    (x1JacobiPoly_eq_gkm (α := 9 / 2) (β := 3 / 2) (n := 1)
      (by norm_num) (by norm_num) (by norm_num))
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, jacobiPoly_one] at hgkm
  rw [x1JacobiPole_swap, x1JacobiPole_three_halves_nine_halves, hP2] at hgkm; linarith

/-- Infinite-wall singularity of `oscX1Potential ω a b` at the left wall `x → a⁺`
(`ω ≠ 0`, `0 < a < b`). -/
theorem tendsto_oscX1Potential_atTop_right {ω a b : ℝ} (hω : ω ≠ 0) (ha : 0 < a) (hab : a < b) :
    Tendsto (oscX1Potential ω a b) (𝓝[>] a) atTop := by
  have hb : 0 < b := ha.trans hab
  have hrat : Tendsto (oscX1Rat a b) (𝓝[>] a) (𝓝 (oscX1Rat a b a)) := by
    have hc : ContinuousAt (oscX1Rat a b) a := by
      rw [oscX1Rat_def]
      exact (((continuous_const.mul continuous_id).sub continuous_const).continuousAt.div
        ((continuous_const.mul (continuous_pow 2)).continuousAt) (by positivity))
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [oscX1Potential_def] using
    (tendsto_oscPotential_atTop_right hω ha hab).atTop_add hrat

/-- Infinite-wall singularity of `oscX1Potential ω a b` at the right wall `x → b⁻`
(`ω ≠ 0`, `0 < a < b`). -/
theorem tendsto_oscX1Potential_atTop_left {ω a b : ℝ} (hω : ω ≠ 0) (ha : 0 < a) (hab : a < b) :
    Tendsto (oscX1Potential ω a b) (𝓝[<] b) atTop := by
  have hb : 0 < b := ha.trans hab
  have hrat : Tendsto (oscX1Rat a b) (𝓝[<] b) (𝓝 (oscX1Rat a b b)) := by
    have hc : ContinuousAt (oscX1Rat a b) b := by
      rw [oscX1Rat_def]
      exact (((continuous_const.mul continuous_id).sub continuous_const).continuousAt.div
        ((continuous_const.mul (continuous_pow 2)).continuousAt) (by positivity))
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [oscX1Potential_def] using
    (tendsto_oscPotential_atTop_left hω ha hab).atTop_add hrat

/-- **Concrete benchmark witness (`ω = a = 1`, `b = 3`)**:
verifies `oscMinPoint 1 3 = 3 / 2`, explicit extended potential formula, leftward shift of the
global minimum `< 3 / 2`, energies `13 / 4, 71 / 12, 37 / 4`, PDM Schrödinger eigenvalue equations,
unit `L²(1, 3)` norms, and the sign and nodal structure of `ψ₀`, `ψ₁`, `ψ₂` on `(1, 3)`. -/
theorem oscX1_benchmark_witness :
    oscMinPoint 1 3 = 3 / 2 ∧
      (∀ x : ℝ,
        oscX1Potential 1 1 3 x =
          3 * x ^ 2 / (4 * (x - 1) * (3 - x)) + (4 * x - 6) / (3 * x ^ 2)) ∧
      (∃ x₀ ∈ Ioo (1 : ℝ) (3 / 2),
        ∀ x ∈ Ioo (1 : ℝ) 3, oscX1Potential 1 1 3 x₀ ≤ oscX1Potential 1 1 3 x) ∧
      (oscEnergy 1 1 3 0 = 13 / 4 ∧ oscEnergy 1 1 3 1 = 71 / 12 ∧ oscEnergy 1 1 3 2 = 37 / 4) ∧
      (∀ n : ℕ, ∀ x ∈ Ioo (1 : ℝ) 3,
        pdmSchrodingerOp (oscMass 1 3) (oscX1Potential 1 1 3) (oscX1Wave 1 1 3 n) x =
          oscEnergy 1 1 3 n * oscX1Wave 1 1 3 n x) ∧
      (∀ n : ℕ, ∫ x in Ioo (1 : ℝ) 3, oscX1Wave 1 1 3 n x * oscX1Wave 1 1 3 n x = 1) ∧
      (∀ x ∈ Ioo (1 : ℝ) 3, oscX1Wave 1 1 3 0 x < 0) ∧
      (0 < oscX1Wave 1 1 3 1 (3 / 2) ∧ oscX1Wave 1 1 3 1 2 < 0) ∧
      (oscX1Wave 1 1 3 2 (5 / 4) < 0 ∧ 0 < oscX1Wave 1 1 3 2 (7 / 4) ∧
        oscX1Wave 1 1 3 2 2 = 0 ∧ oscX1Wave 1 1 3 2 (5 / 2) < 0) := by
  have hm : oscMinPoint 1 3 = 3 / 2 := by rw [oscMinPoint_apply]; norm_num
  have hpot : ∀ x : ℝ,
      oscX1Potential 1 1 3 x =
        3 * x ^ 2 / (4 * (x - 1) * (3 - x)) + (4 * x - 6) / (3 * x ^ 2) := fun x ↦ by
    rw [oscX1Potential_apply, oscPotential_def, oscX1Rat_apply]; ring
  have hshift := hm ▸ exists_lt_oscMinPoint_min_oscX1Potential
    (ω := 1) (a := 1) (b := 3) (by norm_num) (by norm_num) (by norm_num)
  have hα : (1 : ℝ) * (1 * 3 ^ 2 / (3 - 1)) = 9 / 2 := by norm_num
  have hβ : (1 : ℝ) * (1 ^ 2 * 3 / (3 - 1)) = 3 / 2 := by norm_num
  have hpref : ∀ n : ℕ, ∀ x ∈ Ioo (1 : ℝ) 3,
      0 < oscX1Norm 1 1 3 n / x *
        (x - 1) ^ ((1 : ℝ) / 2 * (1 ^ 2 * 3 / (3 - 1))) *
        (3 - x) ^ ((1 : ℝ) / 2 * (1 * 3 ^ 2 / (3 - 1))) := fun n x hx ↦
    mul_pos (mul_pos (div_pos (oscX1Norm_pos (by norm_num) (by norm_num) (by norm_num) n)
      (by linarith [hx.1])) (Real.rpow_pos_of_pos (sub_pos.mpr hx.1) _))
      (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _)
  refine ⟨hm, hpot, hshift,
    ⟨by rw [oscEnergy_def]; norm_num, by rw [oscEnergy_def]; norm_num,
      by rw [oscEnergy_def]; norm_num⟩,
    fun n x hx ↦ pdmSchrodingerOp_oscX1Wave (by norm_num) (by norm_num) (by norm_num) n hx,
    fun n ↦ by
      simpa only [↓reduceIte] using integral_oscX1Wave_mul_Ioo
        (ω := 1) (a := 1) (b := 3) (by norm_num) (by norm_num) (by norm_num) n n,
    fun x hx ↦ ?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [oscX1Wave_apply, hα, hβ, x1JacobiPoly_nine_halves_three_halves_zero_eval]
    exact mul_neg_of_pos_of_neg (hpref 0 x hx) (by linarith [hx.1, hx.2])
  · rw [oscX1Wave_apply, hα, hβ, x1JacobiPoly_nine_halves_three_halves_one_eval]
    exact mul_pos (hpref 1 (3 / 2) (by norm_num)) (by norm_num)
  · rw [oscX1Wave_apply, hα, hβ, x1JacobiPoly_nine_halves_three_halves_one_eval]
    exact mul_neg_of_pos_of_neg (hpref 1 2 (by norm_num)) (by norm_num)
  · rw [oscX1Wave_apply, hα, hβ, x1JacobiPoly_nine_halves_three_halves_two_eval]
    exact mul_neg_of_pos_of_neg (hpref 2 (5 / 4) (by norm_num)) (by norm_num)
  · rw [oscX1Wave_apply, hα, hβ, x1JacobiPoly_nine_halves_three_halves_two_eval]
    exact mul_pos (hpref 2 (7 / 4) (by norm_num)) (by norm_num)
  · rw [oscX1Wave_apply, hα, hβ, x1JacobiPoly_nine_halves_three_halves_two_eval]; norm_num
  · rw [oscX1Wave_apply, hα, hβ, x1JacobiPoly_nine_halves_three_halves_two_eval]
    exact mul_neg_of_pos_of_neg (hpref 2 (5 / 2) (by norm_num)) (by norm_num)

end Papers.arxiv_2309_11364
