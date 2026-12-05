module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeraoulia Rafik, "Amazing behavior and
   transition to chaos of some sequences using Collatz like problems and Quibic duffing",
   arXiv:2302.01904 (v1), https://arxiv.org/abs/2302.01904v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2302_01904.CubicQuinticDuffing
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity

/-!
# Cubic-Quintic Duffing Energy, Explicit Homoclinic Separatrix, and Phase-Plane Separation

This module formalizes the Hamiltonian energy, explicit homoclinic separatrix orbits, exponential
saddle asymptotics, and phase-plane separation (Section 3 item 3, Section 5 equations `(r4)`–`(D6)`,
and Figure 5) of Zeraoulia Rafik, *"Amazing behavior and transition to chaos of some sequences using
Collatz like problems and Quibic duffing"* (`arXiv:2302.01904v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_01904.duffingPotential`, `Papers.arxiv_2302_01904.duffingEnergy`,
  `Papers.arxiv_2302_01904.hasDerivAt_duffingEnergy_of_sol`,
  `Papers.arxiv_2302_01904.duffingEnergy_eq_const_of_sol`,
  `Papers.arxiv_2302_01904.duffingEnergy_eq_zero_iff`,
  `Papers.arxiv_2302_01904.duffingEnergy_eq_zero_branches`.
- `Papers.arxiv_2302_01904.sech`, `Papers.arxiv_2302_01904.duffingHomoclinicProfile`,
  `Papers.arxiv_2302_01904.duffingHomoclinicDisc`,
  `Papers.arxiv_2302_01904.duffingHomoclinicAmp`,
  `Papers.arxiv_2302_01904.duffingHomoclinicLambda`,
  `Papers.arxiv_2302_01904.duffingHomoclinicPos`,
  `Papers.arxiv_2302_01904.duffingHomoclinicNeg`.
- `Papers.arxiv_2302_01904.duffingEnergy_duffingHomoclinicPos`,
  `Papers.arxiv_2302_01904.duffingEnergy_duffingHomoclinicNeg`,
  `Papers.arxiv_2302_01904.isCubicQuinticDuffingSol_duffingHomoclinicPos`,
  `Papers.arxiv_2302_01904.isCubicQuinticDuffingSol_duffingHomoclinicNeg`,
  `Papers.arxiv_2302_01904.tendsto_duffingHomoclinicPos_atTop`,
  `Papers.arxiv_2302_01904.tendsto_duffingHomoclinicPos_atBot`,
  `Papers.arxiv_2302_01904.tendsto_deriv_duffingHomoclinicPos_atTop`,
  `Papers.arxiv_2302_01904.tendsto_deriv_duffingHomoclinicPos_atBot`,
  `Papers.arxiv_2302_01904.tendsto_duffingHomoclinicNeg_atTop_atBot`.
- `Papers.arxiv_2302_01904.duffingMaxAmp`,
  `Papers.arxiv_2302_01904.duffingPotential_duffingMaxAmp`,
  `Papers.arxiv_2302_01904.duffingPotential_pos_sign`,
  `Papers.arxiv_2302_01904.duffingEquilPos_lt_duffingMaxAmp`,
  `Papers.arxiv_2302_01904.duffingRightLobe`, `Papers.arxiv_2302_01904.duffingLeftLobe`,
  `Papers.arxiv_2302_01904.duffingEnergy_neg_eq_right_union_left`,
  `Papers.arxiv_2302_01904.duffingEnergy_neg_mem_right_lobe_invariant`,
  `Papers.arxiv_2302_01904.duffingEnergy_neg_mem_left_lobe_invariant`,
  `Papers.arxiv_2302_01904.duffingEnergy_pos_not_mem_separatrix`,
  `Papers.arxiv_2302_01904.duffingEnergy_level_pos_eq_zero_velocity_iff`.

## Source correspondence

- `templateArxiv.tex` (`arXiv:2302.01904v1`):
  - Section 3 item 3 (lines 248–252): `duffingEnergy_neg_mem_right_lobe_invariant`,
    `duffingEnergy_neg_mem_left_lobe_invariant`, `duffingEnergy_level_pos_eq_zero_velocity_iff`.
  - Section 5, eqs. `(r4)`–`(D6)` & Figure 5 (`Alvaro5.PNG`, lines 462–523):
    `duffingPotential`, `duffingEnergy`, `duffingEnergy_eq_const_of_sol`,
    `duffingEnergy_eq_zero_iff`, `duffingHomoclinicProfile`, `duffingHomoclinicPos`,
    `duffingHomoclinicNeg`, `isCubicQuinticDuffingSol_duffingHomoclinicPos`,
    `duffingEnergy_duffingHomoclinicPos`, `tendsto_duffingHomoclinicPos_atTop`,
    `tendsto_deriv_duffingHomoclinicPos_atTop`, `duffingMaxAmp`,
    `duffingEnergy_neg_mem_right_lobe_invariant`, `duffingEnergy_pos_not_mem_separatrix`.

## Formalization Notes

None (parameters are kept in the double-well saddle regime `0 < a`, `0 < c`).
-/

@[expose] public section

namespace Papers.arxiv_2302_01904

open Filter Function Set TopologicalSpace
open scoped Topology

section DuffingEnergyAndHomoclinic

/-- Potential energy $V(x) = -\frac{1}{2} a x^2 + \frac{1}{4} b x^4 + \frac{1}{6} c x^6$ of the
unperturbed cubic-quintic Duffing oscillator. -/
noncomputable def duffingPotential (a b c x : ℝ) : ℝ :=
  -(1 / 2) * a * x ^ 2 + (1 / 4) * b * x ^ 4 + (1 / 6) * c * x ^ 6

/-- Definitional unfolding of `duffingPotential`. -/
lemma duffingPotential_def (a b c x : ℝ) :
    duffingPotential a b c x =
      -(1 / 2) * a * x ^ 2 + (1 / 4) * b * x ^ 4 + (1 / 6) * c * x ^ 6 := rfl

/-- Evaluation lemma for `duffingPotential`. -/
@[simp, grind =]
lemma duffingPotential_apply (a b c x : ℝ) :
    duffingPotential a b c x =
      -(1 / 2) * a * x ^ 2 + (1 / 4) * b * x ^ 4 + (1 / 6) * c * x ^ 6 := rfl

/-- Total Hamiltonian energy $E(x, y) = \frac{1}{2} y^2 + V(x)$ of the unperturbed cubic-quintic
Duffing oscillator. -/
noncomputable def duffingEnergy (a b c x y : ℝ) : ℝ :=
  (1 / 2) * y ^ 2 + duffingPotential a b c x

/-- Definitional unfolding of `duffingEnergy`. -/
lemma duffingEnergy_def (a b c x y : ℝ) :
    duffingEnergy a b c x y = (1 / 2) * y ^ 2 + duffingPotential a b c x := rfl

/-- Evaluation lemma for `duffingEnergy`. -/
@[simp, grind =]
lemma duffingEnergy_apply (a b c x y : ℝ) :
    duffingEnergy a b c x y =
      (1 / 2) * y ^ 2 - (1 / 2) * a * x ^ 2 + (1 / 4) * b * x ^ 4 + (1 / 6) * c * x ^ 6 := by
  simp only [duffingEnergy_def, duffingPotential_def]; ring

/-- Energy is a first integral of the cubic-quintic Duffing ODE: its time derivative vanishes
identically along every classical solution. -/
theorem hasDerivAt_duffingEnergy_of_sol {a b c : ℝ} {x : ℝ → ℝ}
    (hx : IsCubicQuinticDuffingSol a b c x) (t : ℝ) :
    HasDerivAt (fun s ↦ duffingEnergy a b c (x s) (deriv x s)) 0 t := by
  have hx_plan := hx.planar
  have hdx : HasDerivAt x (deriv x t) t :=
    (hx.1.differentiable (by norm_num) t).hasDerivAt
  have hddx : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
    (hx_plan.2.1.differentiable_one t).hasDerivAt
  have hpoly : HasDerivAt
      (fun s ↦ (1 / 2) * (deriv x s) ^ 2 - (1 / 2) * a * (x s) ^ 2 +
        (1 / 4) * b * (x s) ^ 4 + (1 / 6) * c * (x s) ^ 6)
      (deriv x t * (deriv (deriv x) t - a * x t + b * (x t) ^ 3 + c * (x t) ^ 5)) t := by
    have h1 := ((hddx.pow 2).const_mul (1 / 2 : ℝ))
    have h2 := ((hdx.pow 2).const_mul ((1 / 2 : ℝ) * a))
    have h3 := ((hdx.pow 4).const_mul ((1 / 4 : ℝ) * b))
    have h4 := ((hdx.pow 6).const_mul ((1 / 6 : ℝ) * c))
    convert ((h1.sub h2).add h3).add h4 using 1
    ring
  have hzero : deriv x t * (deriv (deriv x) t - a * x t + b * (x t) ^ 3 + c * (x t) ^ 5) = 0 := by
    rw [hx.2 t, mul_zero]
  simpa only [duffingEnergy_apply, hzero] using hpoly

/-- First-integral conservation: `duffingEnergy a b c (x t) (deriv x t)` is constant in `t` along
every classical solution `x` of the cubic-quintic Duffing equation. -/
theorem duffingEnergy_eq_const_of_sol {a b c : ℝ} {x : ℝ → ℝ}
    (hx : IsCubicQuinticDuffingSol a b c x) (t : ℝ) :
    duffingEnergy a b c (x t) (deriv x t) = duffingEnergy a b c (x 0) (deriv x 0) := by
  have hdiff : Differentiable ℝ (fun s ↦ duffingEnergy a b c (x s) (deriv x s)) :=
    fun s ↦ (hasDerivAt_duffingEnergy_of_sol hx s).differentiableAt
  have hderiv : ∀ s, deriv (fun u ↦ duffingEnergy a b c (x u) (deriv x u)) s = 0 :=
    fun s ↦ (hasDerivAt_duffingEnergy_of_sol hx s).deriv
  exact is_const_of_deriv_eq_zero hdiff hderiv t 0

/-- Exact `K = 0` velocity locus equation `(r5a)`–`(r5b)`: `duffingEnergy a b c x₀ y₀ = 0` iff
`y₀² = x₀² * ((6a - 3b x₀² - 2c x₀⁴) / 6)`. -/
theorem duffingEnergy_eq_zero_iff {a b c x₀ y₀ : ℝ} :
    duffingEnergy a b c x₀ y₀ = 0 ↔
      y₀ ^ 2 = x₀ ^ 2 * ((6 * a - 3 * b * x₀ ^ 2 - 2 * c * x₀ ^ 4) / 6) := by
  rw [duffingEnergy_apply]
  constructor <;> intro h <;> linarith

/-- Explicit signed velocity branches on the `K = 0` energy curve when
`0 ≤ 6 * a - 3 * b * x₀ ^ 2 - 2 * c * x₀ ^ 4`. -/
theorem duffingEnergy_eq_zero_branches {a b c x₀ y₀ : ℝ}
    (hnonneg : 0 ≤ 6 * a - 3 * b * x₀ ^ 2 - 2 * c * x₀ ^ 4) :
    duffingEnergy a b c x₀ y₀ = 0 ↔
      y₀ = x₀ * Real.sqrt ((6 * a - 3 * b * x₀ ^ 2 - 2 * c * x₀ ^ 4) / 6) ∨
        y₀ = -(x₀ * Real.sqrt ((6 * a - 3 * b * x₀ ^ 2 - 2 * c * x₀ ^ 4) / 6)) := by
  rw [duffingEnergy_eq_zero_iff]
  have hr : 0 ≤ (6 * a - 3 * b * x₀ ^ 2 - 2 * c * x₀ ^ 4) / 6 := by positivity
  set r := x₀ * Real.sqrt ((6 * a - 3 * b * x₀ ^ 2 - 2 * c * x₀ ^ 4) / 6)
  have hr_sq : r ^ 2 = x₀ ^ 2 * ((6 * a - 3 * b * x₀ ^ 2 - 2 * c * x₀ ^ 4) / 6) := by
    rw [mul_pow, Real.sq_sqrt hr]
  constructor
  · intro h
    have h0 : (y₀ - r) * (y₀ + r) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with hm | hp
    · exact Or.inl (sub_eq_zero.mp hm)
    · exact Or.inr (eq_neg_of_add_eq_zero_left hp)
  · rintro (rfl | rfl)
    · exact hr_sq
    · rw [neg_sq, hr_sq]

/-- Hyperbolic secant function `sech u = (Real.cosh u)⁻¹`. -/
noncomputable def sech (u : ℝ) : ℝ := (Real.cosh u)⁻¹

/-- Definitional unfolding of `sech`. -/
lemma sech_def (u : ℝ) : sech u = (Real.cosh u)⁻¹ := rfl

/-- Evaluation lemma for `sech`. -/
@[simp, grind =]
lemma sech_apply (u : ℝ) : sech u = (Real.cosh u)⁻¹ := rfl

/-- Positivity of `sech u`. -/
lemma sech_pos (u : ℝ) : 0 < sech u := inv_pos.mpr (Real.cosh_pos u)

/-- Upper bound `sech u ≤ 1`. -/
lemma sech_le_one (u : ℝ) : sech u ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_cosh u)

/-- Evenness of `sech`. -/
lemma sech_neg (u : ℝ) : sech (-u) = sech u := by
  simp only [sech_apply, Real.cosh_neg]

/-- General algebraic form of the Duffing homoclinic separatrix profile:
`A * sech(√k * t) / √(1 + lam * sech(√k * t)²)`. -/
noncomputable def duffingHomoclinicProfile (A k lam t : ℝ) : ℝ :=
  A * sech (Real.sqrt k * t) / Real.sqrt (1 + lam * (sech (Real.sqrt k * t)) ^ 2)

/-- Definitional unfolding of `duffingHomoclinicProfile`. -/
lemma duffingHomoclinicProfile_def (A k lam t : ℝ) :
    duffingHomoclinicProfile A k lam t =
      A * sech (Real.sqrt k * t) / Real.sqrt (1 + lam * (sech (Real.sqrt k * t)) ^ 2) := rfl

/-- Evaluation lemma for `duffingHomoclinicProfile`. -/
@[simp, grind =]
lemma duffingHomoclinicProfile_apply (A k lam t : ℝ) :
    duffingHomoclinicProfile A k lam t =
      A * sech (Real.sqrt k * t) / Real.sqrt (1 + lam * (sech (Real.sqrt k * t)) ^ 2) := rfl

/-- Reduced discriminant `D = (b / (2a))² + 4c / (3a)` appearing in the exact homoclinic
separatrix formula. -/
noncomputable def duffingHomoclinicDisc (a b c : ℝ) : ℝ :=
  (b / (2 * a)) ^ 2 + 4 * c / (3 * a)

/-- Definitional unfolding of `duffingHomoclinicDisc`. -/
lemma duffingHomoclinicDisc_def (a b c : ℝ) :
    duffingHomoclinicDisc a b c = (b / (2 * a)) ^ 2 + 4 * c / (3 * a) := rfl

/-- Evaluation lemma for `duffingHomoclinicDisc`. -/
@[simp, grind =]
lemma duffingHomoclinicDisc_apply (a b c : ℝ) :
    duffingHomoclinicDisc a b c = (b / (2 * a)) ^ 2 + 4 * c / (3 * a) := rfl

/-- Exact amplitude constant `A = 1 / √(√D)` for the Duffing homoclinic separatrix. -/
noncomputable def duffingHomoclinicAmp (a b c : ℝ) : ℝ :=
  1 / Real.sqrt (Real.sqrt (duffingHomoclinicDisc a b c))

/-- Definitional unfolding of `duffingHomoclinicAmp`. -/
lemma duffingHomoclinicAmp_def (a b c : ℝ) :
    duffingHomoclinicAmp a b c = 1 / Real.sqrt (Real.sqrt (duffingHomoclinicDisc a b c)) := rfl

/-- Evaluation lemma for `duffingHomoclinicAmp`. -/
@[simp, grind =]
lemma duffingHomoclinicAmp_apply (a b c : ℝ) :
    duffingHomoclinicAmp a b c = 1 / Real.sqrt (Real.sqrt (duffingHomoclinicDisc a b c)) := rfl

/-- Exact shape parameter `λ = (b/(2a) - √D) / (2 √D)` for the Duffing homoclinic separatrix. -/
noncomputable def duffingHomoclinicLambda (a b c : ℝ) : ℝ :=
  (b / (2 * a) - Real.sqrt (duffingHomoclinicDisc a b c)) /
    (2 * Real.sqrt (duffingHomoclinicDisc a b c))

/-- Definitional unfolding of `duffingHomoclinicLambda`. -/
lemma duffingHomoclinicLambda_def (a b c : ℝ) :
    duffingHomoclinicLambda a b c =
      (b / (2 * a) - Real.sqrt (duffingHomoclinicDisc a b c)) /
        (2 * Real.sqrt (duffingHomoclinicDisc a b c)) := rfl

/-- Evaluation lemma for `duffingHomoclinicLambda`. -/
@[simp, grind =]
lemma duffingHomoclinicLambda_apply (a b c : ℝ) :
    duffingHomoclinicLambda a b c =
      (b / (2 * a) - Real.sqrt (duffingHomoclinicDisc a b c)) /
        (2 * Real.sqrt (duffingHomoclinicDisc a b c)) := rfl

/-- Right homoclinic separatrix orbit $x_+^0(t)$ in the right half-plane `x > 0`. -/
noncomputable def duffingHomoclinicPos (a b c t : ℝ) : ℝ :=
  duffingHomoclinicProfile (duffingHomoclinicAmp a b c) a (duffingHomoclinicLambda a b c) t

/-- Definitional unfolding of `duffingHomoclinicPos`. -/
lemma duffingHomoclinicPos_def (a b c t : ℝ) :
    duffingHomoclinicPos a b c t =
      duffingHomoclinicProfile (duffingHomoclinicAmp a b c) a (duffingHomoclinicLambda a b c) t :=
  rfl

/-- Evaluation lemma for `duffingHomoclinicPos`. -/
@[simp, grind =]
lemma duffingHomoclinicPos_apply (a b c t : ℝ) :
    duffingHomoclinicPos a b c t =
      duffingHomoclinicProfile (duffingHomoclinicAmp a b c) a (duffingHomoclinicLambda a b c) t :=
  rfl

/-- Left homoclinic separatrix orbit $x_-^0(t) = -x_+^0(t)$ in the left half-plane `x < 0`. -/
noncomputable def duffingHomoclinicNeg (a b c t : ℝ) : ℝ :=
  -duffingHomoclinicPos a b c t

/-- Definitional unfolding of `duffingHomoclinicNeg`. -/
lemma duffingHomoclinicNeg_def (a b c t : ℝ) :
    duffingHomoclinicNeg a b c t = -duffingHomoclinicPos a b c t := rfl

/-- Evaluation lemma for `duffingHomoclinicNeg`. -/
@[simp, grind =]
lemma duffingHomoclinicNeg_apply (a b c t : ℝ) :
    duffingHomoclinicNeg a b c t = -duffingHomoclinicPos a b c t := rfl

lemma duffingHomoclinicDisc_pos {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    0 < duffingHomoclinicDisc a b c := by
  rw [duffingHomoclinicDisc_apply]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (div_pos (by positivity) (by positivity))

lemma duffingHomoclinicAmp_pos {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    0 < duffingHomoclinicAmp a b c := by
  rw [duffingHomoclinicAmp_apply]
  exact one_div_pos.mpr
    (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (duffingHomoclinicDisc_pos (b := b) ha hc)))

private lemma abs_b_div_lt_sqrt_disc {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    |b / (2 * a)| < Real.sqrt (duffingHomoclinicDisc a b c) := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
  rw [duffingHomoclinicDisc_apply]
  have hpos : 0 < 4 * c / (3 * a) := div_pos (by positivity) (by positivity)
  linarith

private lemma duffingHomoclinicLambda_neg {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    duffingHomoclinicLambda a b c < 0 := by
  rw [duffingHomoclinicLambda_apply]
  have hlt := abs_b_div_lt_sqrt_disc (b := b) ha hc
  have hnum : b / (2 * a) - Real.sqrt (duffingHomoclinicDisc a b c) < 0 := by
    linarith [le_abs_self (b / (2 * a))]
  have hS : 0 < Real.sqrt (duffingHomoclinicDisc a b c) :=
    Real.sqrt_pos.mpr (duffingHomoclinicDisc_pos (b := b) ha hc)
  exact div_neg_of_neg_of_pos hnum (by positivity)

lemma one_add_duffingHomoclinicLambda_pos {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    0 < 1 + duffingHomoclinicLambda a b c := by
  rw [duffingHomoclinicLambda_apply]
  have hS : 0 < Real.sqrt (duffingHomoclinicDisc a b c) :=
    Real.sqrt_pos.mpr (duffingHomoclinicDisc_pos (b := b) ha hc)
  have hlt := abs_b_div_lt_sqrt_disc (b := b) ha hc
  have hsum : 0 < b / (2 * a) + Real.sqrt (duffingHomoclinicDisc a b c) := by
    linarith [neg_le_abs (b / (2 * a))]
  have hcomb : 1 + (b / (2 * a) - Real.sqrt (duffingHomoclinicDisc a b c)) /
      (2 * Real.sqrt (duffingHomoclinicDisc a b c)) =
      (b / (2 * a) + Real.sqrt (duffingHomoclinicDisc a b c)) /
        (2 * Real.sqrt (duffingHomoclinicDisc a b c)) := by
    field_simp; ring
  rw [hcomb]
  exact div_pos hsum (by positivity)

private lemma cosh_sq_add_lambda_pos {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) (u : ℝ) :
    (1 + duffingHomoclinicLambda a b c) * (Real.cosh u) ^ 2 ≤
      (Real.cosh u) ^ 2 + duffingHomoclinicLambda a b c := by
  have hlam : duffingHomoclinicLambda a b c < 0 := duffingHomoclinicLambda_neg ha hc
  have hcosh : 1 ≤ (Real.cosh u) ^ 2 :=
    (one_le_sq_iff₀ (Real.cosh_pos u).le).mpr (Real.one_le_cosh u)
  nlinarith

lemma cosh_sq_add_lambda_strict_pos {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) (u : ℝ) :
    0 < (Real.cosh u) ^ 2 + duffingHomoclinicLambda a b c :=
  lt_of_lt_of_le
    (mul_pos (one_add_duffingHomoclinicLambda_pos ha hc) (sq_pos_of_pos (Real.cosh_pos u)))
    (cosh_sq_add_lambda_pos ha hc u)

private lemma duffingHomoclinicPos_eq_div_cosh {a b c t : ℝ} (ha : 0 < a) (hc : 0 < c) :
    duffingHomoclinicPos a b c t =
      duffingHomoclinicAmp a b c /
        Real.sqrt ((Real.cosh (Real.sqrt a * t)) ^ 2 + duffingHomoclinicLambda a b c) := by
  rw [duffingHomoclinicPos_apply, duffingHomoclinicProfile_apply, sech_apply]
  set u := Real.sqrt a * t
  set C := Real.cosh u
  set lam := duffingHomoclinicLambda a b c
  have hC : 0 < C := Real.cosh_pos u
  have hpos_den : 0 < C ^ 2 + lam := cosh_sq_add_lambda_strict_pos ha hc u
  have hinner : 1 + lam * (C⁻¹) ^ 2 = (C ^ 2 + lam) / C ^ 2 := by
    field_simp
  rw [hinner, Real.sqrt_div hpos_den.le, Real.sqrt_sq hC.le]
  field_simp

private lemma duffingHomoclinicAmp_sq {a b c : ℝ} :
    (duffingHomoclinicAmp a b c) ^ 2 = 1 / Real.sqrt (duffingHomoclinicDisc a b c) := by
  rw [duffingHomoclinicAmp_apply, div_pow, one_pow,
    Real.sq_sqrt (Real.sqrt_nonneg _)]

private lemma duffingHomoclinicAmp_pow_four {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    (duffingHomoclinicAmp a b c) ^ 4 = 1 / duffingHomoclinicDisc a b c := by
  have h2 := duffingHomoclinicAmp_sq (a := a) (b := b) (c := c)
  calc (duffingHomoclinicAmp a b c) ^ 4
      = ((duffingHomoclinicAmp a b c) ^ 2) ^ 2 := by ring
    _ = (1 / Real.sqrt (duffingHomoclinicDisc a b c)) ^ 2 := by rw [h2]
    _ = 1 / duffingHomoclinicDisc a b c := by
        rw [div_pow, one_pow, Real.sq_sqrt (duffingHomoclinicDisc_pos (b := b) ha hc).le]

private lemma duffingHomoclinic_param_rel_one {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    (duffingHomoclinicAmp a b c) ^ 2 *
        (2 * duffingHomoclinicLambda a b c + 1) =
      b / (2 * a) * (duffingHomoclinicAmp a b c) ^ 4 := by
  set D := duffingHomoclinicDisc a b c
  set S := Real.sqrt D
  have hS : 0 < S := Real.sqrt_pos.mpr (duffingHomoclinicDisc_pos (b := b) ha hc)
  have hS2 : S ^ 2 = D := Real.sq_sqrt (duffingHomoclinicDisc_pos (b := b) ha hc).le
  have hA2 : (duffingHomoclinicAmp a b c) ^ 2 = 1 / S := duffingHomoclinicAmp_sq
  have hA4 : (duffingHomoclinicAmp a b c) ^ 4 = 1 / D := duffingHomoclinicAmp_pow_four ha hc
  have hlam : 2 * duffingHomoclinicLambda a b c + 1 = b / (2 * a) / S := by
    rw [duffingHomoclinicLambda_apply]
    change 2 * ((b / (2 * a) - S) / (2 * S)) + 1 = b / (2 * a) / S
    field_simp [ha.ne', hS.ne']
    ring
  rw [hA2, hlam, hA4, ← hS2]
  field_simp

private lemma duffingHomoclinic_param_quad {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    duffingHomoclinicLambda a b c * (duffingHomoclinicLambda a b c + 1) =
      -(c / (3 * a)) * (duffingHomoclinicAmp a b c) ^ 4 := by
  set D := duffingHomoclinicDisc a b c
  set S := Real.sqrt D
  have hS : 0 < S := Real.sqrt_pos.mpr (duffingHomoclinicDisc_pos (b := b) ha hc)
  have hS2 : S ^ 2 = D := Real.sq_sqrt (duffingHomoclinicDisc_pos (b := b) ha hc).le
  have hA4 : (duffingHomoclinicAmp a b c) ^ 4 = 1 / D := duffingHomoclinicAmp_pow_four ha hc
  have hD : D = (b / (2 * a)) ^ 2 + 4 * c / (3 * a) := duffingHomoclinicDisc_apply a b c
  rw [duffingHomoclinicLambda_apply, hA4]
  have hnum : (b / (2 * a) - S) * (b / (2 * a) + S) = -(4 * c / (3 * a)) := by
    have : (b / (2 * a) - S) * (b / (2 * a) + S) = (b / (2 * a)) ^ 2 - S ^ 2 := by ring
    rw [this, hS2, hD]
    ring
  have hfact : ((b / (2 * a) - S) / (2 * S)) * ((b / (2 * a) - S) / (2 * S) + 1) =
      ((b / (2 * a) - S) * (b / (2 * a) + S)) / (4 * S ^ 2) := by
    field_simp; ring
  rw [hfact, hnum, hS2]
  field_simp

private lemma hasDerivAt_duffingHomoclinicPos {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) (t : ℝ) :
    HasDerivAt (duffingHomoclinicPos a b c)
      (-duffingHomoclinicAmp a b c * Real.sqrt a * Real.cosh (Real.sqrt a * t) *
        Real.sinh (Real.sqrt a * t) /
        (((Real.cosh (Real.sqrt a * t)) ^ 2 + duffingHomoclinicLambda a b c) *
          Real.sqrt ((Real.cosh (Real.sqrt a * t)) ^ 2 + duffingHomoclinicLambda a b c))) t := by
  have heq : duffingHomoclinicPos a b c = fun s ↦
      duffingHomoclinicAmp a b c *
        (Real.sqrt ((Real.cosh (Real.sqrt a * s)) ^ 2 + duffingHomoclinicLambda a b c))⁻¹ :=
    funext fun s ↦ by rw [duffingHomoclinicPos_eq_div_cosh ha hc, div_eq_mul_inv]
  rw [heq]
  set lam := duffingHomoclinicLambda a b c
  set A := duffingHomoclinicAmp a b c
  set u := Real.sqrt a * t
  have hden_pos : 0 < (Real.cosh u) ^ 2 + lam := cosh_sq_add_lambda_strict_pos ha hc u
  have hu : HasDerivAt (fun s ↦ Real.sqrt a * s) (Real.sqrt a) t := by
    simpa using (hasDerivAt_id t).const_mul (Real.sqrt a)
  have hcosh : HasDerivAt (fun s ↦ Real.cosh (Real.sqrt a * s))
      (Real.sinh u * Real.sqrt a) t :=
    (Real.hasDerivAt_cosh u).comp t hu
  have hinner : HasDerivAt (fun s ↦ (Real.cosh (Real.sqrt a * s)) ^ 2 + lam)
      (2 * Real.cosh u * (Real.sinh u * Real.sqrt a)) t := by
    simpa using (hcosh.pow 2).add_const lam
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt ((Real.cosh (Real.sqrt a * s)) ^ 2 + lam))
      ((2 * Real.cosh u * (Real.sinh u * Real.sqrt a)) /
        (2 * Real.sqrt ((Real.cosh u) ^ 2 + lam))) t :=
    hinner.sqrt hden_pos.ne'
  have hinv := (hsqrt.inv (Real.sqrt_pos.mpr hden_pos).ne').const_mul A
  have hval : A * (-(2 * Real.cosh u * (Real.sinh u * Real.sqrt a) /
      (2 * Real.sqrt (Real.cosh u ^ 2 + lam))) /
        Real.sqrt (Real.cosh u ^ 2 + lam) ^ 2) =
      -A * Real.sqrt a * Real.cosh u * Real.sinh u /
        ((Real.cosh u ^ 2 + lam) * Real.sqrt (Real.cosh u ^ 2 + lam)) := by
    have hsq : Real.sqrt (Real.cosh u ^ 2 + lam) ^ 2 = Real.cosh u ^ 2 + lam :=
      Real.sq_sqrt hden_pos.le
    rw [hsq]
    have hsr : Real.sqrt (Real.cosh u ^ 2 + lam) ≠ 0 := (Real.sqrt_pos.mpr hden_pos).ne'
    have hdp : Real.cosh u ^ 2 + lam ≠ 0 := hden_pos.ne'
    field_simp
  exact hval ▸ hinv

lemma deriv_duffingHomoclinicPos_eq {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) (t : ℝ) :
    deriv (duffingHomoclinicPos a b c) t =
      -duffingHomoclinicAmp a b c * Real.sqrt a * Real.cosh (Real.sqrt a * t) *
        Real.sinh (Real.sqrt a * t) /
        (((Real.cosh (Real.sqrt a * t)) ^ 2 + duffingHomoclinicLambda a b c) *
          Real.sqrt ((Real.cosh (Real.sqrt a * t)) ^ 2 + duffingHomoclinicLambda a b c)) :=
  (hasDerivAt_duffingHomoclinicPos ha hc t).deriv

lemma contDiff_duffingHomoclinicPos {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ContDiff ℝ 2 (duffingHomoclinicPos a b c) := by
  have heq : duffingHomoclinicPos a b c = fun s ↦
      duffingHomoclinicAmp a b c *
        (Real.sqrt ((Real.cosh (Real.sqrt a * s)) ^ 2 + duffingHomoclinicLambda a b c))⁻¹ :=
    funext fun s ↦ by rw [duffingHomoclinicPos_eq_div_cosh ha hc, div_eq_mul_inv]
  rw [heq]
  have hinner : ContDiff ℝ 2
      (fun s ↦ (Real.cosh (Real.sqrt a * s)) ^ 2 + duffingHomoclinicLambda a b c) :=
    ((Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).pow 2).add contDiff_const
  have hsqrt : ContDiff ℝ 2 (fun s ↦
      Real.sqrt ((Real.cosh (Real.sqrt a * s)) ^ 2 + duffingHomoclinicLambda a b c)) :=
    contDiff_iff_contDiffAt.mpr fun s ↦
      (Real.contDiffAt_sqrt (cosh_sq_add_lambda_strict_pos ha hc _).ne').comp s
        hinner.contDiffAt
  exact contDiff_const.mul (hsqrt.inv fun s ↦
    (Real.sqrt_pos.mpr (cosh_sq_add_lambda_strict_pos ha hc _)).ne')

/-- For `0 < a` and `0 < c`, the explicit right homoclinic profile `duffingHomoclinicPos a b c`
lies strictly inside `{x > 0}` for all `t : ℝ`. -/
theorem duffingHomoclinicPos_pos {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) (t : ℝ) :
    0 < duffingHomoclinicPos a b c t := by
  rw [duffingHomoclinicPos_eq_div_cosh ha hc]
  exact div_pos (duffingHomoclinicAmp_pos (b := b) ha hc)
    (Real.sqrt_pos.mpr (cosh_sq_add_lambda_strict_pos ha hc _))

/-- Symmetrically, `duffingHomoclinicNeg a b c t < 0` for all `t : ℝ`. -/
theorem duffingHomoclinicNeg_neg {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) (t : ℝ) :
    duffingHomoclinicNeg a b c t < 0 :=
  neg_neg_of_pos (duffingHomoclinicPos_pos ha hc t)

/-- Parity of `duffingHomoclinicPos`: it is an even function of `t`. -/
theorem duffingHomoclinicPos_neg (a b c t : ℝ) :
    duffingHomoclinicPos a b c (-t) = duffingHomoclinicPos a b c t := by
  simp only [duffingHomoclinicPos_apply, duffingHomoclinicProfile_apply, mul_neg, sech_neg]

/-- Parity of `deriv (duffingHomoclinicPos a b c)`: it is an odd function of `t`. -/
theorem deriv_duffingHomoclinicPos_neg {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) (t : ℝ) :
    deriv (duffingHomoclinicPos a b c) (-t) = -deriv (duffingHomoclinicPos a b c) t := by
  rw [deriv_duffingHomoclinicPos_eq ha hc (-t), deriv_duffingHomoclinicPos_eq ha hc t]
  simp only [mul_neg, Real.cosh_neg, Real.sinh_neg]
  ring

/-- The right homoclinic profile `duffingHomoclinicPos a b c` has zero Hamiltonian energy `K = 0`
at every time `t : ℝ`. -/
theorem duffingEnergy_duffingHomoclinicPos {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) (t : ℝ) :
    duffingEnergy a b c (duffingHomoclinicPos a b c t)
      (deriv (duffingHomoclinicPos a b c) t) = 0 := by
  set A := duffingHomoclinicAmp a b c
  set lam := duffingHomoclinicLambda a b c
  set C := Real.cosh (Real.sqrt a * t)
  set S := Real.sinh (Real.sqrt a * t)
  set D := C ^ 2 + lam
  have hD : 0 < D := cosh_sq_add_lambda_strict_pos ha hc (Real.sqrt a * t)
  have hS2 : S ^ 2 = C ^ 2 - 1 := by
    have := Real.cosh_sq_sub_sinh_sq (Real.sqrt a * t)
    linarith
  have hsqD : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt hD.le
  have hsqrt_a : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha.le
  have hx : duffingHomoclinicPos a b c t = A / Real.sqrt D :=
    duffingHomoclinicPos_eq_div_cosh ha hc
  have hdx : deriv (duffingHomoclinicPos a b c) t =
      -A * Real.sqrt a * C * S / (D * Real.sqrt D) :=
    deriv_duffingHomoclinicPos_eq ha hc t
  have hrel1 := duffingHomoclinic_param_rel_one (b := b) ha hc
  have hrel2 := duffingHomoclinic_param_quad (b := b) ha hc
  rw [duffingEnergy_apply, hx, hdx]
  have h1 : (A / Real.sqrt D) ^ 2 = A ^ 2 * D ^ 2 / D ^ 3 := by
    rw [div_pow, hsqD]; field_simp [hD.ne']
  have h2 : (A / Real.sqrt D) ^ 4 = A ^ 4 * D / D ^ 3 := by
    rw [div_pow, show Real.sqrt D ^ 4 = (Real.sqrt D ^ 2) ^ 2 by ring, hsqD]
    field_simp [hD.ne']
  have h3 : (A / Real.sqrt D) ^ 6 = A ^ 6 / D ^ 3 := by
    rw [div_pow, show Real.sqrt D ^ 6 = (Real.sqrt D ^ 2) ^ 3 by ring, hsqD]
  have h4 : (-A * Real.sqrt a * C * S / (D * Real.sqrt D)) ^ 2 =
      A ^ 2 * a * C ^ 2 * S ^ 2 / D ^ 3 := by
    rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, hsqrt_a, hsqD]
    ring
  rw [h1, h2, h3, h4]
  have hnum : (1 / 2 : ℝ) * (A ^ 2 * a * C ^ 2 * S ^ 2) -
      (1 / 2) * a * (A ^ 2 * D ^ 2) + (1 / 4) * b * (A ^ 4 * D) +
      (1 / 6) * c * A ^ 6 = 0 := by
    rw [hS2, show D = C ^ 2 + lam by rfl]
    have hcoeff2 : a * A ^ 2 * (2 * lam + 1) - (1 / 2) * b * A ^ 4 = 0 := by
      have hba : 2 * a * (b / (2 * a) * A ^ 4) = b * A ^ 4 := by
        field_simp [ha.ne']
      have h2a := congrArg (fun t : ℝ ↦ 2 * a * t) hrel1
      linarith
    have hcoeff0 : -(1 / 2) * a * A ^ 2 * lam ^ 2 + (1 / 4) * b * A ^ 4 * lam +
        (1 / 6) * c * A ^ 6 = 0 := by
      have hlam_b : b * A ^ 4 * lam = 2 * a * A ^ 2 * (2 * lam + 1) * lam := by
        have hba : 2 * a * lam * (b / (2 * a) * A ^ 4) = b * A ^ 4 * lam := by
          field_simp [ha.ne']
        have h2a := congrArg (fun t : ℝ ↦ 2 * a * lam * t) hrel1
        linarith
      have hcA : (1 / 6) * c * A ^ 6 = -(1 / 2) * a * A ^ 2 * (lam * (lam + 1)) := by
        have hmul : a * A ^ 2 * (lam * (lam + 1)) = -(c / 3) * A ^ 6 := by
          calc a * A ^ 2 * (lam * (lam + 1))
              = a * A ^ 2 * (-(c / (3 * a)) * A ^ 4) := by rw [hrel2]
            _ = -(a * (c / (3 * a))) * (A ^ 2 * A ^ 4) := by ring
            _ = -(c / 3) * A ^ 6 := by
              rw [show a * (c / (3 * a)) = c / 3 by field_simp [ha.ne'],
                show A ^ 2 * A ^ 4 = A ^ 6 by ring]
        linarith
      linarith
    linear_combination -(1 / 2 : ℝ) * C ^ 2 * hcoeff2 + hcoeff0
  calc (1 / 2 : ℝ) * (A ^ 2 * a * C ^ 2 * S ^ 2 / D ^ 3) -
      (1 / 2) * a * (A ^ 2 * D ^ 2 / D ^ 3) + (1 / 4) * b * (A ^ 4 * D / D ^ 3) +
      (1 / 6) * c * (A ^ 6 / D ^ 3)
      = ((1 / 2 : ℝ) * (A ^ 2 * a * C ^ 2 * S ^ 2) -
          (1 / 2) * a * (A ^ 2 * D ^ 2) + (1 / 4) * b * (A ^ 4 * D) +
          (1 / 6) * c * A ^ 6) / D ^ 3 := by ring
    _ = 0 := by rw [hnum, zero_div]

/-- Symmetrically, `duffingHomoclinicNeg a b c` has zero Hamiltonian energy `K = 0` everywhere. -/
theorem duffingEnergy_duffingHomoclinicNeg {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) (t : ℝ) :
    duffingEnergy a b c (duffingHomoclinicNeg a b c t)
      (deriv (duffingHomoclinicNeg a b c) t) = 0 := by
  have hneg : duffingHomoclinicNeg a b c = -duffingHomoclinicPos a b c := rfl
  have hd : deriv (duffingHomoclinicNeg a b c) t = -deriv (duffingHomoclinicPos a b c) t := by
    rw [hneg]; exact deriv.neg
  rw [duffingHomoclinicNeg_apply, hd, duffingEnergy_apply]
  have he := duffingEnergy_duffingHomoclinicPos (b := b) ha hc t
  rw [duffingEnergy_apply] at he
  have h1 : (-duffingHomoclinicPos a b c t) ^ 2 = (duffingHomoclinicPos a b c t) ^ 2 := by ring
  have h2 : (-duffingHomoclinicPos a b c t) ^ 4 = (duffingHomoclinicPos a b c t) ^ 4 := by ring
  have h3 : (-duffingHomoclinicPos a b c t) ^ 6 = (duffingHomoclinicPos a b c t) ^ 6 := by ring
  have h4 : (-deriv (duffingHomoclinicPos a b c) t) ^ 2 =
      (deriv (duffingHomoclinicPos a b c) t) ^ 2 := by ring
  linarith

/-- Unconditional verification that for `0 < a` and `0 < c`, the explicit homoclinic separatrix
`duffingHomoclinicPos a b c` is a classical $C^2$ solution of the unperturbed cubic-quintic
Duffing equation. -/
theorem isCubicQuinticDuffingSol_duffingHomoclinicPos {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    IsCubicQuinticDuffingSol a b c (duffingHomoclinicPos a b c) := by
  set x := duffingHomoclinicPos a b c
  have hx_c2 : ContDiff ℝ 2 x := contDiff_duffingHomoclinicPos ha hc
  have hx_c1 : ContDiff ℝ 1 x := hx_c2.of_le (by norm_num)
  have hdx_c1 : ContDiff ℝ 1 (deriv x) := ((contDiff_succ_iff_deriv (n := 1)).mp hx_c2).2.2
  have hzero : ∀ t : ℝ, deriv (fun s ↦ duffingEnergy a b c (x s) (deriv x s)) t =
      deriv x t * (deriv (deriv x) t - a * x t + b * (x t) ^ 3 + c * (x t) ^ 5) := fun t ↦ by
    have hdx : HasDerivAt x (deriv x t) t := (hx_c2.differentiable (by norm_num) t).hasDerivAt
    have hddx : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
      hdx_c1.differentiable_one t |>.hasDerivAt
    have hpoly : HasDerivAt
        (fun s ↦ (1 / 2) * (deriv x s) ^ 2 - (1 / 2) * a * (x s) ^ 2 +
          (1 / 4) * b * (x s) ^ 4 + (1 / 6) * c * (x s) ^ 6)
        (deriv x t * (deriv (deriv x) t - a * x t + b * (x t) ^ 3 + c * (x t) ^ 5)) t := by
      have h1 := ((hddx.pow 2).const_mul (1 / 2 : ℝ))
      have h2 := ((hdx.pow 2).const_mul ((1 / 2 : ℝ) * a))
      have h3 := ((hdx.pow 4).const_mul ((1 / 4 : ℝ) * b))
      have h4 := ((hdx.pow 6).const_mul ((1 / 6 : ℝ) * c))
      convert ((h1.sub h2).add h3).add h4 using 1
      ring
    have heq : (fun s ↦ duffingEnergy a b c (x s) (deriv x s)) =
        (fun s ↦ (1 / 2) * (deriv x s) ^ 2 - (1 / 2) * a * (x s) ^ 2 +
          (1 / 4) * b * (x s) ^ 4 + (1 / 6) * c * (x s) ^ 6) :=
      funext fun s ↦ duffingEnergy_apply a b c (x s) (deriv x s)
    rw [heq]
    exact hpoly.deriv
  have hconst_deriv : ∀ t : ℝ,
      deriv (fun s ↦ duffingEnergy a b c (x s) (deriv x s)) t = 0 := fun t ↦ by
    have h0 : (fun s ↦ duffingEnergy a b c (x s) (deriv x s)) = fun _ ↦ (0 : ℝ) :=
      funext (duffingEnergy_duffingHomoclinicPos ha hc)
    rw [h0, deriv_const']
  have hprod_zero : ∀ t : ℝ,
      deriv x t * (deriv (deriv x) t - a * x t + b * (x t) ^ 3 + c * (x t) ^ 5) = 0 :=
    fun t ↦ by rw [← hzero t, hconst_deriv t]
  have hodenz : ∀ t ≠ 0,
      deriv (deriv x) t - a * x t + b * (x t) ^ 3 + c * (x t) ^ 5 = 0 := by
    intro t ht
    have hdx_ne : deriv x t ≠ 0 := by
      rw [deriv_duffingHomoclinicPos_eq ha hc t]
      have hA : duffingHomoclinicAmp a b c ≠ 0 := (duffingHomoclinicAmp_pos (b := b) ha hc).ne'
      have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
      have hcosh : Real.cosh (Real.sqrt a * t) ≠ 0 := (Real.cosh_pos _).ne'
      have hsinh : Real.sinh (Real.sqrt a * t) ≠ 0 :=
        Real.sinh_eq_zero.not.mpr (mul_ne_zero hsa ht)
      have hden : ((Real.cosh (Real.sqrt a * t)) ^ 2 + duffingHomoclinicLambda a b c) *
          Real.sqrt ((Real.cosh (Real.sqrt a * t)) ^ 2 + duffingHomoclinicLambda a b c) ≠ 0 := by
        have hD := cosh_sq_add_lambda_strict_pos (b := b) ha hc (Real.sqrt a * t)
        exact mul_ne_zero hD.ne' (Real.sqrt_pos.mpr hD).ne'
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hA) hsa) hcosh)
        hsinh) hden
    exact (mul_eq_zero.mp (hprod_zero t)).resolve_left hdx_ne
  have hcont : Continuous (fun t ↦
      deriv (deriv x) t - a * x t + b * (x t) ^ 3 + c * (x t) ^ 5) := by
    have hddx_cont : Continuous (deriv (deriv x)) := hdx_c1.continuous_deriv le_rfl
    have hx_cont : Continuous x := hx_c1.continuous
    exact (((hddx_cont.sub (continuous_const.mul hx_cont)).add
      (continuous_const.mul (hx_cont.pow 3))).add (continuous_const.mul (hx_cont.pow 5)))
  refine ⟨hx_c2, fun t ↦ ?_⟩
  by_cases ht : t = 0
  · subst ht
    have htend : Tendsto
        (fun s ↦ deriv (deriv x) s - a * x s + b * (x s) ^ 3 + c * (x s) ^ 5)
        (𝓝[≠] 0) (𝓝 (deriv (deriv x) 0 - a * x 0 + b * (x 0) ^ 3 + c * (x 0) ^ 5)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have htend0 : Tendsto
        (fun s ↦ deriv (deriv x) s - a * x s + b * (x s) ^ 3 + c * (x s) ^ 5)
        (𝓝[≠] 0) (𝓝 0) :=
      tendsto_nhds_of_eventually_eq (eventually_nhdsWithin_of_forall fun s hs ↦ hodenz s hs)
    exact tendsto_nhds_unique htend htend0
  · exact hodenz t ht

/-- Symmetrically, `duffingHomoclinicNeg a b c` solves the cubic-quintic Duffing ODE for `0 < a`
and `0 < c`. -/
theorem isCubicQuinticDuffingSol_duffingHomoclinicNeg {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    IsCubicQuinticDuffingSol a b c (duffingHomoclinicNeg a b c) := by
  have hpos := isCubicQuinticDuffingSol_duffingHomoclinicPos (b := b) ha hc
  have hneg : duffingHomoclinicNeg a b c = -duffingHomoclinicPos a b c := rfl
  refine ⟨hpos.1.neg, fun t ↦ ?_⟩
  have hd1 : deriv (duffingHomoclinicNeg a b c) = -deriv (duffingHomoclinicPos a b c) := by
    rw [hneg]; exact deriv.neg'
  have hd2 : deriv (deriv (duffingHomoclinicNeg a b c)) t =
      -deriv (deriv (duffingHomoclinicPos a b c)) t := by
    rw [hd1]; exact deriv.neg
  rw [hd2, duffingHomoclinicNeg_apply]
  linear_combination -hpos.2 t

private lemma abs_duffingHomoclinicPos_le {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) (t : ℝ) :
    |duffingHomoclinicPos a b c t| ≤
      (duffingHomoclinicAmp a b c / Real.sqrt (1 + duffingHomoclinicLambda a b c)) *
        (2 * Real.exp (-(Real.sqrt a * |t|))) := by
  have hpos := duffingHomoclinicPos_pos (b := b) ha hc t
  rw [abs_of_pos hpos, duffingHomoclinicPos_eq_div_cosh ha hc]
  set u := Real.sqrt a * t
  set r := 1 + duffingHomoclinicLambda a b c
  have hr : 0 < r := one_add_duffingHomoclinicLambda_pos (b := b) ha hc
  have hC : 0 < Real.cosh u := Real.cosh_pos u
  have hden_ge : Real.sqrt r * Real.cosh u ≤
      Real.sqrt ((Real.cosh u) ^ 2 + duffingHomoclinicLambda a b c) := by
    have hmul : r * (Real.cosh u) ^ 2 ≤ (Real.cosh u) ^ 2 + duffingHomoclinicLambda a b c :=
      cosh_sq_add_lambda_pos ha hc u
    have hsqrt_le := Real.sqrt_le_sqrt hmul
    rw [Real.sqrt_mul hr.le, Real.sqrt_sq hC.le] at hsqrt_le
    exact hsqrt_le
  have hsech : (Real.cosh u)⁻¹ ≤ 2 * Real.exp (-|u|) := by
    have hge : Real.exp |u| / 2 ≤ Real.cosh u := by
      rw [← Real.cosh_abs, Real.cosh_eq]
      have : 0 < Real.exp (-|u|) := Real.exp_pos _
      linarith
    have hpos2 : 0 < Real.exp |u| / 2 := by positivity
    calc (Real.cosh u)⁻¹ ≤ (Real.exp |u| / 2)⁻¹ := inv_anti₀ hpos2 hge
      _ = 2 * Real.exp (-|u|) := by rw [Real.exp_neg]; field_simp
  have habs_u : |u| = Real.sqrt a * |t| := by
    rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr ha)]
  have hA : 0 < duffingHomoclinicAmp a b c := duffingHomoclinicAmp_pos (b := b) ha hc
  calc duffingHomoclinicAmp a b c /
        Real.sqrt ((Real.cosh u) ^ 2 + duffingHomoclinicLambda a b c)
      ≤ duffingHomoclinicAmp a b c / (Real.sqrt r * Real.cosh u) :=
        div_le_div_of_nonneg_left hA.le (mul_pos (Real.sqrt_pos.mpr hr) hC) hden_ge
    _ = (duffingHomoclinicAmp a b c / Real.sqrt r) * (Real.cosh u)⁻¹ := by ring
    _ ≤ (duffingHomoclinicAmp a b c / Real.sqrt r) * (2 * Real.exp (-(Real.sqrt a * |t|))) := by
        rw [← habs_u]
        exact mul_le_mul_of_nonneg_left hsech (div_nonneg hA.le (Real.sqrt_nonneg r))

/-- Exponential decay bound for `deriv (duffingHomoclinicPos a b c)` when `0 < a` and `0 < c`. -/
lemma abs_deriv_duffingHomoclinicPos_le {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) (t : ℝ) :
    |deriv (duffingHomoclinicPos a b c) t| ≤
      (duffingHomoclinicAmp a b c * Real.sqrt a /
          ((1 + duffingHomoclinicLambda a b c) *
            Real.sqrt (1 + duffingHomoclinicLambda a b c))) *
        (2 * Real.exp (-(Real.sqrt a * |t|))) := by
  rw [deriv_duffingHomoclinicPos_eq ha hc t]
  set u := Real.sqrt a * t
  set C := Real.cosh u
  set S := Real.sinh u
  set r := 1 + duffingHomoclinicLambda a b c
  set D := C ^ 2 + duffingHomoclinicLambda a b c
  have hr : 0 < r := one_add_duffingHomoclinicLambda_pos (b := b) ha hc
  have hC : 0 < C := Real.cosh_pos u
  have hD : 0 < D := cosh_sq_add_lambda_strict_pos (b := b) ha hc u
  have hD_ge : r * C ^ 2 ≤ D := cosh_sq_add_lambda_pos (b := b) ha hc u
  have hsqrt_D_ge : Real.sqrt r * C ≤ Real.sqrt D := by
    have hsqrt_le := Real.sqrt_le_sqrt hD_ge
    rw [Real.sqrt_mul hr.le, Real.sqrt_sq hC.le] at hsqrt_le
    exact hsqrt_le
  have hden_ge : r * Real.sqrt r * C ^ 3 ≤ D * Real.sqrt D := by
    have h1 : (r * C ^ 2) * (Real.sqrt r * C) ≤ D * Real.sqrt D :=
      mul_le_mul hD_ge hsqrt_D_ge (mul_nonneg (Real.sqrt_nonneg r) hC.le) hD.le
    linarith [show (r * C ^ 2) * (Real.sqrt r * C) = r * Real.sqrt r * C ^ 3 by ring]
  have hsinh_le : |S| ≤ C := by
    have hs1 : S < C := Real.sinh_lt_cosh u
    have hs2 : -C < S := by
      have hneg := Real.sinh_lt_cosh (-u)
      rw [Real.sinh_neg, Real.cosh_neg] at hneg
      linarith
    exact abs_le.mpr ⟨hs2.le, hs1.le⟩
  have hA : 0 < duffingHomoclinicAmp a b c := duffingHomoclinicAmp_pos (b := b) ha hc
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hnum_le : |-duffingHomoclinicAmp a b c * Real.sqrt a * C * S| ≤
      duffingHomoclinicAmp a b c * Real.sqrt a * C ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hA, abs_of_pos hsa, abs_of_pos hC]
    calc duffingHomoclinicAmp a b c * Real.sqrt a * C * |S|
        ≤ duffingHomoclinicAmp a b c * Real.sqrt a * C * C :=
          mul_le_mul_of_nonneg_left hsinh_le (by positivity)
      _ = duffingHomoclinicAmp a b c * Real.sqrt a * C ^ 2 := by ring
  have hsech : C⁻¹ ≤ 2 * Real.exp (-(Real.sqrt a * |t|)) := by
    have hge : Real.exp |u| / 2 ≤ Real.cosh u := by
      rw [← Real.cosh_abs, Real.cosh_eq]
      have : 0 < Real.exp (-|u|) := Real.exp_pos _
      linarith
    have habs_u : |u| = Real.sqrt a * |t| := by
      rw [abs_mul, abs_of_pos hsa]
    calc C⁻¹ ≤ (Real.exp |u| / 2)⁻¹ := inv_anti₀ (by positivity) hge
      _ = 2 * Real.exp (-|u|) := by rw [Real.exp_neg]; field_simp
      _ = 2 * Real.exp (-(Real.sqrt a * |t|)) := by rw [habs_u]
  rw [abs_div, abs_of_pos (mul_pos hD (Real.sqrt_pos.mpr hD))]
  calc |-duffingHomoclinicAmp a b c * Real.sqrt a * C * S| / (D * Real.sqrt D)
      ≤ (duffingHomoclinicAmp a b c * Real.sqrt a * C ^ 2) / (D * Real.sqrt D) :=
        div_le_div_of_nonneg_right hnum_le (by positivity)
    _ ≤ (duffingHomoclinicAmp a b c * Real.sqrt a * C ^ 2) / (r * Real.sqrt r * C ^ 3) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
    _ = (duffingHomoclinicAmp a b c * Real.sqrt a / (r * Real.sqrt r)) * C⁻¹ := by
        field_simp [hC.ne', hr.ne', (Real.sqrt_pos.mpr hr).ne']
    _ ≤ (duffingHomoclinicAmp a b c * Real.sqrt a / (r * Real.sqrt r)) *
          (2 * Real.exp (-(Real.sqrt a * |t|))) :=
        mul_le_mul_of_nonneg_left hsech (by positivity)

private lemma tendsto_abs_exp_neg_atTop {k : ℝ} (hk : 0 < k) :
    Tendsto (fun t : ℝ ↦ Real.exp (-(k * |t|))) atTop (𝓝 0) := by
  have hmul : Tendsto (fun t : ℝ ↦ -(k * |t|)) atTop atBot := by
    have h1 : Tendsto (fun t : ℝ ↦ k * |t|) atTop atTop :=
      (tendsto_abs_atTop_atTop).const_mul_atTop hk
    exact tendsto_neg_atTop_atBot.comp h1
  exact Real.tendsto_exp_atBot.comp hmul

private lemma tendsto_abs_exp_neg_atBot {k : ℝ} (hk : 0 < k) :
    Tendsto (fun t : ℝ ↦ Real.exp (-(k * |t|))) atBot (𝓝 0) := by
  have hmul : Tendsto (fun t : ℝ ↦ -(k * |t|)) atBot atBot := by
    have h1 : Tendsto (fun t : ℝ ↦ k * |t|) atBot atTop :=
      (tendsto_abs_atBot_atTop).const_mul_atTop hk
    exact tendsto_neg_atTop_atBot.comp h1
  exact Real.tendsto_exp_atBot.comp hmul

/-- The right homoclinic profile `duffingHomoclinicPos a b c` is asymptotic to the hyperbolic
saddle `0` as `t → +∞`. -/
theorem tendsto_duffingHomoclinicPos_atTop {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    Tendsto (duffingHomoclinicPos a b c) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  set K := duffingHomoclinicAmp a b c / Real.sqrt (1 + duffingHomoclinicLambda a b c) * 2
  have hbound : Tendsto (fun t : ℝ ↦ K * Real.exp (-(Real.sqrt a * |t|))) atTop (𝓝 0) := by
    simpa using (tendsto_abs_exp_neg_atTop (Real.sqrt_pos.mpr ha)).const_mul K
  refine squeeze_zero (fun t ↦ norm_nonneg _) (fun t ↦ ?_) hbound
  rw [Real.norm_eq_abs]
  linarith [abs_duffingHomoclinicPos_le (b := b) ha hc t]

/-- The right homoclinic profile `duffingHomoclinicPos a b c` is asymptotic to `0` as `t → -∞`. -/
theorem tendsto_duffingHomoclinicPos_atBot {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    Tendsto (duffingHomoclinicPos a b c) atBot (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  set K := duffingHomoclinicAmp a b c / Real.sqrt (1 + duffingHomoclinicLambda a b c) * 2
  have hbound : Tendsto (fun t : ℝ ↦ K * Real.exp (-(Real.sqrt a * |t|))) atBot (𝓝 0) := by
    simpa using (tendsto_abs_exp_neg_atBot (Real.sqrt_pos.mpr ha)).const_mul K
  refine squeeze_zero (fun t ↦ norm_nonneg _) (fun t ↦ ?_) hbound
  rw [Real.norm_eq_abs]
  linarith [abs_duffingHomoclinicPos_le (b := b) ha hc t]

/-- The velocity `deriv (duffingHomoclinicPos a b c)` converges to `0` as `t → +∞`. -/
theorem tendsto_deriv_duffingHomoclinicPos_atTop {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    Tendsto (deriv (duffingHomoclinicPos a b c)) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  set K := duffingHomoclinicAmp a b c * Real.sqrt a /
      ((1 + duffingHomoclinicLambda a b c) *
        Real.sqrt (1 + duffingHomoclinicLambda a b c)) * 2
  have hbound : Tendsto (fun t : ℝ ↦ K * Real.exp (-(Real.sqrt a * |t|))) atTop (𝓝 0) := by
    simpa using (tendsto_abs_exp_neg_atTop (Real.sqrt_pos.mpr ha)).const_mul K
  refine squeeze_zero (fun t ↦ norm_nonneg _) (fun t ↦ ?_) hbound
  rw [Real.norm_eq_abs]
  linarith [abs_deriv_duffingHomoclinicPos_le (b := b) ha hc t]

/-- The velocity `deriv (duffingHomoclinicPos a b c)` converges to `0` as `t → -∞`. -/
theorem tendsto_deriv_duffingHomoclinicPos_atBot {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    Tendsto (deriv (duffingHomoclinicPos a b c)) atBot (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  set K := duffingHomoclinicAmp a b c * Real.sqrt a /
      ((1 + duffingHomoclinicLambda a b c) *
        Real.sqrt (1 + duffingHomoclinicLambda a b c)) * 2
  have hbound : Tendsto (fun t : ℝ ↦ K * Real.exp (-(Real.sqrt a * |t|))) atBot (𝓝 0) := by
    simpa using (tendsto_abs_exp_neg_atBot (Real.sqrt_pos.mpr ha)).const_mul K
  refine squeeze_zero (fun t ↦ norm_nonneg _) (fun t ↦ ?_) hbound
  rw [Real.norm_eq_abs]
  linarith [abs_deriv_duffingHomoclinicPos_le (b := b) ha hc t]

/-- Symmetrically, `duffingHomoclinicNeg a b c` and its derivative converge to `(0, 0)` as
`t → ±∞`. -/
theorem tendsto_duffingHomoclinicNeg_atTop_atBot {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    Tendsto (duffingHomoclinicNeg a b c) atTop (𝓝 0) ∧
      Tendsto (duffingHomoclinicNeg a b c) atBot (𝓝 0) ∧
      Tendsto (deriv (duffingHomoclinicNeg a b c)) atTop (𝓝 0) ∧
      Tendsto (deriv (duffingHomoclinicNeg a b c)) atBot (𝓝 0) := by
  have hneg : duffingHomoclinicNeg a b c = fun t ↦ -duffingHomoclinicPos a b c t := rfl
  have hd : deriv (duffingHomoclinicNeg a b c) = fun t ↦ -deriv (duffingHomoclinicPos a b c) t :=
    funext fun t ↦ by rw [show duffingHomoclinicNeg a b c = -duffingHomoclinicPos a b c from rfl,
      deriv.neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hneg]
    have h := (tendsto_duffingHomoclinicPos_atTop (b := b) ha hc).neg
    rwa [neg_zero] at h
  · rw [hneg]
    have h := (tendsto_duffingHomoclinicPos_atBot (b := b) ha hc).neg
    rwa [neg_zero] at h
  · rw [hd]
    have h := (tendsto_deriv_duffingHomoclinicPos_atTop (b := b) ha hc).neg
    rwa [neg_zero] at h
  · rw [hd]
    have h := (tendsto_deriv_duffingHomoclinicPos_atBot (b := b) ha hc).neg
    rwa [neg_zero] at h

/-- Maximum horizontal excursion $x_{\max} = x_+^0(0)$ of the $K = 0$ homoclinic separatrix. -/
noncomputable def duffingMaxAmp (a b c : ℝ) : ℝ := duffingHomoclinicPos a b c 0

/-- Definitional unfolding of `duffingMaxAmp`. -/
lemma duffingMaxAmp_def (a b c : ℝ) : duffingMaxAmp a b c = duffingHomoclinicPos a b c 0 := rfl

/-- Evaluation lemma for `duffingMaxAmp`. -/
@[simp, grind =]
lemma duffingMaxAmp_apply (a b c : ℝ) : duffingMaxAmp a b c = duffingHomoclinicPos a b c 0 := rfl

/-- At `t = 0`, the right homoclinic velocity vanishes and `duffingMaxAmp a b c` is a positive
zero of the potential `duffingPotential a b c`. -/
theorem duffingPotential_duffingMaxAmp {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    0 < duffingMaxAmp a b c ∧ duffingPotential a b c (duffingMaxAmp a b c) = 0 := by
  have hpos := duffingHomoclinicPos_pos (b := b) ha hc 0
  have hd0 : deriv (duffingHomoclinicPos a b c) 0 = 0 := by
    rw [deriv_duffingHomoclinicPos_eq ha hc 0]
    simp
  have he := duffingEnergy_duffingHomoclinicPos (b := b) ha hc 0
  rw [duffingEnergy_def, hd0] at he
  refine ⟨hpos, ?_⟩
  rw [duffingMaxAmp_apply]
  linarith

/-- For `0 < a` and `0 < c`, the potential `duffingPotential a b c x` at any positive point `x > 0`
is strictly negative iff `x < duffingMaxAmp a b c`, vanishes iff `x = duffingMaxAmp a b c`, and
is strictly positive iff `duffingMaxAmp a b c < x`. -/
theorem duffingPotential_pos_sign {a b c x : ℝ} (ha : 0 < a) (hc : 0 < c) (hx : 0 < x) :
    (duffingPotential a b c x < 0 ↔ x < duffingMaxAmp a b c) ∧
      (duffingPotential a b c x = 0 ↔ x = duffingMaxAmp a b c) ∧
      (0 < duffingPotential a b c x ↔ duffingMaxAmp a b c < x) := by
  obtain ⟨hxmax_pos, hxmax_pot⟩ := duffingPotential_duffingMaxAmp (b := b) ha hc
  set Xm := duffingMaxAmp a b c
  have hpot_fac : ∀ t : ℝ, duffingPotential a b c t =
      t ^ 2 * ((1 / 6) * c * t ^ 4 + (1 / 4) * b * t ^ 2 - (1 / 2) * a) := fun t ↦ by
    rw [duffingPotential_apply]; ring
  have hXm_quad : (1 / 6) * c * Xm ^ 4 + (1 / 4) * b * Xm ^ 2 - (1 / 2) * a = 0 := by
    have h0 := hxmax_pot
    rw [hpot_fac Xm] at h0
    exact (mul_eq_zero.mp h0).resolve_left (sq_pos_of_pos hxmax_pos).ne'
  have hdiff : duffingPotential a b c x =
      x ^ 2 * (x ^ 2 - Xm ^ 2) * ((1 / 6) * c * (x ^ 2 + Xm ^ 2) + (1 / 4) * b) := by
    rw [hpot_fac x]
    linear_combination x ^ 2 * hXm_quad
  have hsum_pos : 0 < (1 / 6) * c * (x ^ 2 + Xm ^ 2) + (1 / 4) * b := by
    have h4b : (1 / 4) * b = (1 / 2) * a / Xm ^ 2 - (1 / 6) * c * Xm ^ 2 := by
      have : Xm ^ 2 * ((1 / 6) * c * Xm ^ 2 + (1 / 4) * b) = (1 / 2) * a := by
        linarith
      field_simp [(sq_pos_of_pos hxmax_pos).ne']
      linarith
    have hcomb : (1 / 6) * c * (x ^ 2 + Xm ^ 2) + (1 / 4) * b =
        (1 / 6) * c * x ^ 2 + (1 / 2) * a / Xm ^ 2 := by
      rw [h4b]; ring
    rw [hcomb]
    exact add_pos_of_nonneg_of_pos (by positivity)
      (div_pos (by positivity) (sq_pos_of_pos hxmax_pos))
  have hfac_pos : 0 < x ^ 2 * ((1 / 6) * c * (x ^ 2 + Xm ^ 2) + (1 / 4) * b) :=
    mul_pos (sq_pos_of_pos hx) hsum_pos
  have hsq_lt : x ^ 2 - Xm ^ 2 < 0 ↔ x < Xm := by
    constructor
    · intro h; nlinarith [hxmax_pos, hx]
    · intro h; nlinarith [hxmax_pos, hx]
  have hsq_eq : x ^ 2 - Xm ^ 2 = 0 ↔ x = Xm := by
    constructor
    · intro h; nlinarith [hxmax_pos, hx]
    · intro h; rw [h]; ring
  have hsq_gt : 0 < x ^ 2 - Xm ^ 2 ↔ Xm < x := by
    constructor
    · intro h; nlinarith [hxmax_pos, hx]
    · intro h; nlinarith [hxmax_pos, hx]
  have hrew : duffingPotential a b c x =
      (x ^ 2 - Xm ^ 2) * (x ^ 2 * ((1 / 6) * c * (x ^ 2 + Xm ^ 2) + (1 / 4) * b)) := by
    rw [hdiff]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hrew, mul_neg_iff]
    constructor
    · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · linarith
      · exact hsq_lt.mp h1
    · intro hlt; exact Or.inr ⟨hsq_lt.mpr hlt, hfac_pos⟩
  · rw [hrew, mul_eq_zero]
    constructor
    · rintro (h1 | h2)
      · exact hsq_eq.mp h1
      · linarith
    · intro heq; exact Or.inl (hsq_eq.mpr heq)
  · rw [hrew, mul_pos_iff]
    constructor
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · exact hsq_gt.mp h1
      · linarith
    · intro hgt; exact Or.inl ⟨hsq_gt.mpr hgt, hfac_pos⟩

/-- Complete geometric decomposition of the zero-energy level set `K = 0` for `0 < a` and
`0 < c`: `{(x, y) | duffingEnergy a b c x y = 0}` equals `{(0, 0)}` together with the two
homoclinic separatrix orbits `Γ₊⁰(ℝ)` and `Γ₋⁰(ℝ)`. -/
theorem setOf_duffingEnergy_eq_zero_eq {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    {p : ℝ × ℝ | duffingEnergy a b c p.1 p.2 = 0} =
      {(0, 0)} ∪
        Set.range (fun t ↦ (duffingHomoclinicPos a b c t, deriv (duffingHomoclinicPos a b c) t)) ∪
        Set.range (fun t ↦
          (duffingHomoclinicNeg a b c t, deriv (duffingHomoclinicNeg a b c) t)) := by
  ext ⟨x₀, y₀⟩
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · intro hE
    rcases lt_trichotomy x₀ 0 with hxneg | rfl | hxpos
    · have hpos_abs : 0 < -x₀ := neg_pos.mpr hxneg
      have hV_nonpos : duffingPotential a b c (-x₀) ≤ 0 := by
        rw [duffingEnergy_def] at hE
        have hVeq : duffingPotential a b c (-x₀) = duffingPotential a b c x₀ := by
          simp only [duffingPotential_apply]; ring
        nlinarith [sq_nonneg y₀]
      have hxle : -x₀ ≤ duffingMaxAmp a b c := by
        by_contra! hlt
        linarith [(duffingPotential_pos_sign ha hc hpos_abs).2.2.mpr hlt]
      have hxcont : Continuous (duffingHomoclinicPos a b c) :=
        ((contDiff_duffingHomoclinicPos (b := b) ha hc).of_le one_le_two).continuous
      obtain ⟨M, hM⟩ := eventually_atTop.mp
        ((tendsto_duffingHomoclinicPos_atTop (b := b) ha hc).eventually
          (eventually_lt_nhds hpos_abs))
      let T : ℝ := max M 0
      have h0T : (0 : ℝ) ≤ T := le_max_right M 0
      have hTlt : duffingHomoclinicPos a b c T < -x₀ := hM T (le_max_left M 0)
      have himg : -x₀ ∈ Icc (duffingHomoclinicPos a b c T) (duffingHomoclinicPos a b c 0) :=
        ⟨hTlt.le, hxle⟩
      obtain ⟨t, _, ht⟩ := intermediate_value_Icc' h0T hxcont.continuousOn himg
      have hdt_sq : (deriv (duffingHomoclinicPos a b c) t) ^ 2 = y₀ ^ 2 := by
        have hEt := duffingEnergy_duffingHomoclinicPos (b := b) ha hc t
        rw [duffingEnergy_def, ht] at hEt
        rw [duffingEnergy_def] at hE
        have hVeq : duffingPotential a b c (-x₀) = duffingPotential a b c x₀ := by
          simp only [duffingPotential_apply]; ring
        linarith
      have hneg_deriv : ∀ u : ℝ,
          deriv (duffingHomoclinicNeg a b c) u = -deriv (duffingHomoclinicPos a b c) u := fun u ↦ by
        rw [show duffingHomoclinicNeg a b c = -duffingHomoclinicPos a b c from rfl, deriv.neg]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdt_sq with hdy | hdy
      · refine Or.inr ⟨-t, Prod.ext ?_ ?_⟩
        · rw [duffingHomoclinicNeg_apply, duffingHomoclinicPos_neg, ht, neg_neg]
        · rw [hneg_deriv (-t), deriv_duffingHomoclinicPos_neg ha hc t, neg_neg, hdy]
      · refine Or.inr ⟨t, Prod.ext ?_ ?_⟩
        · rw [duffingHomoclinicNeg_apply, ht, neg_neg]
        · rw [hneg_deriv t, hdy, neg_neg]
    · have hy0 : y₀ = 0 := by
        rw [duffingEnergy_apply] at hE
        nlinarith
      exact Or.inl (Or.inl (Prod.ext rfl hy0))
    · have hV_nonpos : duffingPotential a b c x₀ ≤ 0 := by
        rw [duffingEnergy_def] at hE
        nlinarith [sq_nonneg y₀]
      have hxle : x₀ ≤ duffingMaxAmp a b c := by
        by_contra! hlt
        linarith [(duffingPotential_pos_sign ha hc hxpos).2.2.mpr hlt]
      have hxcont : Continuous (duffingHomoclinicPos a b c) :=
        ((contDiff_duffingHomoclinicPos (b := b) ha hc).of_le one_le_two).continuous
      obtain ⟨M, hM⟩ := eventually_atTop.mp
        ((tendsto_duffingHomoclinicPos_atTop (b := b) ha hc).eventually
          (eventually_lt_nhds hxpos))
      let T : ℝ := max M 0
      have h0T : (0 : ℝ) ≤ T := le_max_right M 0
      have hTlt : duffingHomoclinicPos a b c T < x₀ := hM T (le_max_left M 0)
      have himg : x₀ ∈ Icc (duffingHomoclinicPos a b c T) (duffingHomoclinicPos a b c 0) :=
        ⟨hTlt.le, hxle⟩
      obtain ⟨t, _, ht⟩ := intermediate_value_Icc' h0T hxcont.continuousOn himg
      have hdt_sq : (deriv (duffingHomoclinicPos a b c) t) ^ 2 = y₀ ^ 2 := by
        have hEt := duffingEnergy_duffingHomoclinicPos (b := b) ha hc t
        rw [duffingEnergy_def, ht] at hEt
        rw [duffingEnergy_def] at hE
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdt_sq with hdy | hdy
      · exact Or.inl (Or.inr ⟨t, Prod.ext ht hdy⟩)
      · refine Or.inl (Or.inr ⟨-t, Prod.ext ?_ ?_⟩)
        · rw [duffingHomoclinicPos_neg, ht]
        · rw [deriv_duffingHomoclinicPos_neg ha hc t, hdy, neg_neg]
  · rintro ((h0 | ⟨t, ht⟩) | ⟨t, ht⟩)
    · rcases Prod.ext_iff.mp h0 with ⟨rfl, rfl⟩
      simp [duffingEnergy_apply]
    · rcases Prod.ext_iff.mp ht with ⟨rfl, rfl⟩
      exact duffingEnergy_duffingHomoclinicPos ha hc t
    · rcases Prod.ext_iff.mp ht with ⟨rfl, rfl⟩
      exact duffingEnergy_duffingHomoclinicNeg ha hc t

/-- The positive equilibrium `x_e^+` lies strictly between `0` and `duffingMaxAmp a b c`, and the
potential energy attains a strictly negative value at `x_e^+`. -/
theorem duffingEquilPos_lt_duffingMaxAmp {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    duffingEquilPos a b c < duffingMaxAmp a b c ∧
      duffingPotential a b c (duffingEquilPos a b c) < 0 := by
  have hxe_pos := duffingEquilPos_pos (b := b) ha hc
  have hpot_neg : duffingPotential a b c (duffingEquilPos a b c) < 0 := by
    have hq := duffingEquilPos_quartic (b := b) ha hc
    have hV : duffingPotential a b c (duffingEquilPos a b c) =
        -((duffingEquilPos a b c) ^ 2) *
          (3 * a + (duffingEquilPos a b c) ^ 4 * c) / 12 := by
      rw [duffingPotential_apply]
      linear_combination (1 / 4 : ℝ) * (duffingEquilPos a b c) ^ 2 * hq
    rw [hV]
    have hnum : 0 < (duffingEquilPos a b c) ^ 2 * (3 * a + (duffingEquilPos a b c) ^ 4 * c) :=
      mul_pos (sq_pos_of_pos hxe_pos) (add_pos (by positivity) (by positivity))
    linarith
  exact ⟨(duffingPotential_pos_sign ha hc hxe_pos).1.mp hpot_neg, hpot_neg⟩

/-- The right open lobe `L₊ = {(x, y) | 0 < x ∧ duffingEnergy a b c x y < 0}` contains the center
`(x_e^+, 0)` and excludes `(0, 0)` and `(x_e^-, 0)`. -/
def duffingRightLobe (a b c : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.1 ∧ duffingEnergy a b c p.1 p.2 < 0}

/-- The left open lobe `L₋ = {(x, y) | x < 0 ∧ duffingEnergy a b c x y < 0}` contains the center
`(x_e^-, 0)` and excludes `(0, 0)` and `(x_e^+, 0)`. -/
def duffingLeftLobe (a b c : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 < 0 ∧ duffingEnergy a b c p.1 p.2 < 0}

/-- Exact topological separation of the negative-energy interior `{E < 0}` into two disjoint open
lobes `duffingRightLobe` and `duffingLeftLobe`, separated by `x = 0`. -/
theorem duffingEnergy_neg_eq_right_union_left (a b c : ℝ) :
    {p : ℝ × ℝ | duffingEnergy a b c p.1 p.2 < 0} =
        duffingRightLobe a b c ∪ duffingLeftLobe a b c ∧
      Disjoint (duffingRightLobe a b c) (duffingLeftLobe a b c) := by
  refine ⟨Set.ext fun p ↦ ?_, Set.disjoint_iff.mpr fun p ⟨hpR, hpL⟩ ↦ ?_⟩
  · constructor
    · intro hp
      rcases lt_trichotomy p.1 0 with hlt | heq | hgt
      · exact Or.inr ⟨hlt, hp⟩
      · exfalso
        have hp' : duffingEnergy a b c p.1 p.2 < 0 := hp
        rw [heq, duffingEnergy_apply] at hp'
        nlinarith [sq_nonneg p.2]
      · exact Or.inl ⟨hgt, hp⟩
    · rintro (⟨_, hp⟩ | ⟨_, hp⟩) <;> exact hp
  · linarith [hpR.1, hpL.1]

/-- Phase-plane interior trapping (right lobe): any classical trajectory starting inside
`duffingRightLobe a b c` remains strictly inside `duffingRightLobe a b c` with
`0 < x t < duffingMaxAmp a b c` for all `t : ℝ`, surrounding `(x_e^+, 0)` alone and never reaching
`x = 0`. -/
theorem duffingEnergy_neg_mem_right_lobe_invariant {a b c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {x : ℝ → ℝ} (hx : IsCubicQuinticDuffingSol a b c x)
    (hx0 : (x 0, deriv x 0) ∈ duffingRightLobe a b c) (t : ℝ) :
    (x t, deriv x t) ∈ duffingRightLobe a b c ∧ 0 < x t ∧ x t < duffingMaxAmp a b c := by
  have hE : duffingEnergy a b c (x t) (deriv x t) < 0 := by
    rw [duffingEnergy_eq_const_of_sol hx t]
    exact hx0.2
  have hne : ∀ s : ℝ, x s ≠ 0 := fun s hs0 ↦ by
    have hEs : duffingEnergy a b c (x s) (deriv x s) < 0 := by
      rw [duffingEnergy_eq_const_of_sol hx s]
      exact hx0.2
    rw [hs0, duffingEnergy_apply] at hEs
    nlinarith [sq_nonneg (deriv x s)]
  have hcont : Continuous x := (hx.1.of_le one_le_two).continuous
  have hpos : 0 < x t := by
    by_contra! hle
    have h0_lt : 0 < x 0 := hx0.1
    rcases lt_or_ge t 0 with ht | ht
    · obtain ⟨s, _, hs0⟩ := intermediate_value_Icc ht.le hcont.continuousOn
        (⟨hle, h0_lt.le⟩ : (0 : ℝ) ∈ Icc (x t) (x 0))
      exact hne s hs0
    · obtain ⟨s, _, hs0⟩ := intermediate_value_Icc' ht hcont.continuousOn
        (⟨hle, h0_lt.le⟩ : (0 : ℝ) ∈ Icc (x t) (x 0))
      exact hne s hs0
  have hV_neg : duffingPotential a b c (x t) < 0 := by
    rw [duffingEnergy_def] at hE
    nlinarith [sq_nonneg (deriv x t)]
  exact ⟨⟨hpos, hE⟩, hpos, (duffingPotential_pos_sign ha hc hpos).1.mp hV_neg⟩

/-- Phase-plane interior trapping (left lobe): any classical trajectory starting inside
`duffingLeftLobe a b c` remains strictly inside `duffingLeftLobe a b c` with
`-duffingMaxAmp a b c < x t < 0` for all `t : ℝ`. -/
theorem duffingEnergy_neg_mem_left_lobe_invariant {a b c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {x : ℝ → ℝ} (hx : IsCubicQuinticDuffingSol a b c x)
    (hx0 : (x 0, deriv x 0) ∈ duffingLeftLobe a b c) (t : ℝ) :
    (x t, deriv x t) ∈ duffingLeftLobe a b c ∧ -duffingMaxAmp a b c < x t ∧ x t < 0 := by
  have hx_neg : IsCubicQuinticDuffingSol a b c (-x) := by
    refine ⟨hx.1.neg, fun s ↦ ?_⟩
    have hd : deriv (-x) = -deriv x := deriv.neg'
    have hdd : deriv (deriv (-x)) s = -deriv (deriv x) s := by rw [hd]; exact deriv.neg
    rw [hdd]
    change -deriv (deriv x) s - a * (-x s) + b * (-x s) ^ 3 + c * (-x s) ^ 5 = 0
    linear_combination -hx.2 s
  have hx0' : ((-x) 0, deriv (-x) 0) ∈ duffingRightLobe a b c := by
    have hd0 : deriv (-x) 0 = -deriv x 0 := deriv.neg
    rw [hd0]
    refine ⟨neg_pos.mpr hx0.1, ?_⟩
    have hE0 := hx0.2
    rw [duffingEnergy_apply] at hE0 ⊢
    change 1 / 2 * (-deriv x 0) ^ 2 - 1 / 2 * a * (-x 0) ^ 2 +
        1 / 4 * b * (-x 0) ^ 4 + 1 / 6 * c * (-x 0) ^ 6 < 0
    linarith [show (-deriv x 0) ^ 2 = (deriv x 0) ^ 2 by ring,
      show (-x 0) ^ 2 = (x 0) ^ 2 by ring,
      show (-x 0) ^ 4 = (x 0) ^ 4 by ring,
      show (-x 0) ^ 6 = (x 0) ^ 6 by ring]
  have htr := duffingEnergy_neg_mem_right_lobe_invariant ha hc hx_neg hx0' t
  have hdt : deriv (-x) t = -deriv x t := deriv.neg
  have hpos' : 0 < -x t := htr.2.1
  have hlt' : -x t < duffingMaxAmp a b c := htr.2.2
  refine ⟨⟨by linarith, ?_⟩, by linarith, by linarith⟩
  have he := htr.1.2
  rw [hdt, duffingEnergy_apply] at he
  rw [duffingEnergy_apply]
  have h1 : (-deriv x t) ^ 2 = (deriv x t) ^ 2 := by ring
  have h2 : (-x t) ^ 2 = (x t) ^ 2 := by ring
  have h3 : (-x t) ^ 4 = (x t) ^ 4 := by ring
  have h4 : (-x t) ^ 6 = (x t) ^ 6 := by ring
  change 1 / 2 * (-deriv x t) ^ 2 - 1 / 2 * a * (-x t) ^ 2 +
      1 / 4 * b * (-x t) ^ 4 + 1 / 6 * c * (-x t) ^ 6 < 0 at he
  linarith

/-- Every classical trajectory with strictly positive energy `0 < E(x 0, x' 0)` remains outside
the `K = 0` homoclinic separatrix for all time `t : ℝ`. -/
theorem duffingEnergy_pos_not_mem_separatrix {a b c : ℝ} {x : ℝ → ℝ}
    (hx : IsCubicQuinticDuffingSol a b c x)
    (hK : 0 < duffingEnergy a b c (x 0) (deriv x 0)) (t : ℝ) :
    duffingEnergy a b c (x t) (deriv x t) ≠ 0 := by
  rw [duffingEnergy_eq_const_of_sol hx t]
  exact hK.ne'

/-- For any positive energy `K > 0`, the level set `{(x, y) | duffingEnergy a b c x y = K}`
intersects the `y`-axis at `(0, ±√(2K))` and intersects the `x`-axis at a unique positive abscissa
`x_K > duffingMaxAmp a b c > duffingEquilPos a b c > 0` (and its negation `-x_K`), so its
interior `{duffingEnergy < K}` simultaneously contains all three equilibria `(0, 0)`,
`(x_e^+, 0)`, and `(x_e^-, 0)`. -/
theorem duffingEnergy_level_pos_eq_zero_velocity_iff {a b c K : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hK : 0 < K) :
    duffingEnergy a b c 0 (Real.sqrt (2 * K)) = K ∧
      duffingEnergy a b c 0 (-Real.sqrt (2 * K)) = K ∧
      (∃! xK : ℝ, 0 < xK ∧ duffingEnergy a b c xK 0 = K ∧ duffingMaxAmp a b c < xK) ∧
      duffingEnergy a b c 0 0 < K ∧
      duffingEnergy a b c (duffingEquilPos a b c) 0 < K ∧
      duffingEnergy a b c (duffingEquilNeg a b c) 0 < K := by
  have hsqrt_sq : (Real.sqrt (2 * K)) ^ 2 = 2 * K := Real.sq_sqrt (by positivity)
  have hy_pos : duffingEnergy a b c 0 (Real.sqrt (2 * K)) = K := by
    rw [duffingEnergy_apply]
    nlinarith [hsqrt_sq]
  have hy_neg : duffingEnergy a b c 0 (-Real.sqrt (2 * K)) = K := by
    rw [duffingEnergy_apply]
    nlinarith [hsqrt_sq]
  obtain ⟨_, hxe_pot⟩ := duffingEquilPos_lt_duffingMaxAmp (b := b) ha hc
  have hE0 : duffingEnergy a b c 0 0 < K := by simpa [duffingEnergy_apply] using hK
  have hEp : duffingEnergy a b c (duffingEquilPos a b c) 0 < K := by
    rw [duffingEnergy_def]
    linarith
  have hEn : duffingEnergy a b c (duffingEquilNeg a b c) 0 < K := by
    have hEeq : duffingEnergy a b c (duffingEquilNeg a b c) 0 =
        duffingEnergy a b c (duffingEquilPos a b c) 0 := by
      rw [duffingEnergy_apply, duffingEnergy_apply, duffingEquilNeg_apply]
      ring
    linarith
  refine ⟨hy_pos, hy_neg, ?_, hE0, hEp, hEn⟩
  set Xm := duffingMaxAmp a b c
  have hXm_pos : 0 < Xm := (duffingPotential_duffingMaxAmp (b := b) ha hc).1
  have hXm_pot : duffingPotential a b c Xm = 0 :=
    (duffingPotential_duffingMaxAmp (b := b) ha hc).2
  have hcont_V : Continuous (duffingPotential a b c) := by
    have hVeq : duffingPotential a b c = fun x : ℝ ↦
        -(1 / 2) * a * x ^ 2 + (1 / 4) * b * x ^ 4 + (1 / 6) * c * x ^ 6 :=
      funext (duffingPotential_apply a b c)
    rw [hVeq]
    fun_prop
  have htend_V : Tendsto (duffingPotential a b c) atTop atTop := by
    have hge : ∀ᶠ x in atTop, (1 / 12) * c * x ^ 6 ≤ duffingPotential a b c x := by
      refine eventually_atTop.mpr ⟨max 1 (|a| * 12 / c + |b| * 6 / c + 1), fun x hx ↦ ?_⟩
      have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
      have hx_big : |a| * 12 / c + |b| * 6 / c + 1 ≤ x := le_trans (le_max_right _ _) hx
      have hx_pos : 0 < x := by linarith
      have hx2_le : x ^ 2 ≤ x ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
      have hx4_le : x ^ 4 ≤ x ^ 6 := pow_le_pow_right₀ hx1 (by norm_num)
      have hsub1 : (1 / 2) * a * x ^ 2 ≤ (1 / 24) * c * x ^ 6 := by
        have h1 : |a| ≤ (1 / 12) * c * x := by
          have hb_nn : 0 ≤ |b| * 6 / c := by positivity
          have : |a| * 12 / c ≤ x := by linarith
          calc |a| = (|a| * 12 / c) * c / 12 := by field_simp [hc.ne']
            _ ≤ x * c / 12 := div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right this hc.le) (by norm_num)
            _ = (1 / 12) * c * x := by ring
        have h2 : a * x ^ 2 ≤ (1 / 12) * c * x ^ 3 := by
          have : a ≤ (1 / 12) * c * x := le_trans (le_abs_self a) h1
          nlinarith [sq_nonneg x]
        have h3 : x ^ 3 ≤ x ^ 6 := pow_le_pow_right₀ hx1 (by norm_num)
        nlinarith [hc.le]
      have hsub2 : -(1 / 4) * b * x ^ 4 ≤ (1 / 24) * c * x ^ 6 := by
        have h1 : |b| ≤ (1 / 6) * c * x := by
          have ha_nn : 0 ≤ |a| * 12 / c := by positivity
          have : |b| * 6 / c ≤ x := by linarith
          calc |b| = (|b| * 6 / c) * c / 6 := by field_simp [hc.ne']
            _ ≤ x * c / 6 := div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right this hc.le) (by norm_num)
            _ = (1 / 6) * c * x := by ring
        have h2 : -b ≤ (1 / 6) * c * x := le_trans (neg_le_abs b) h1
        have h3 : x ^ 5 ≤ x ^ 6 := pow_le_pow_right₀ hx1 (by norm_num)
        have h4 : -b * x ^ 4 ≤ (1 / 6) * c * x ^ 5 := by
          have := mul_le_mul_of_nonneg_right h2 (pow_nonneg hx_pos.le 4)
          linarith [show (1 / 6) * c * x * x ^ 4 = (1 / 6) * c * x ^ 5 by ring]
        linarith [mul_le_mul_of_nonneg_left h3 (show 0 ≤ (1 / 6) * c by positivity)]
      rw [duffingPotential_apply]
      linarith
    have hlead2 : Tendsto (fun x : ℝ ↦ (1 / 12) * c * x ^ 6) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 6 ≠ 0)).const_mul_atTop (by positivity)
    exact tendsto_atTop_mono' atTop hge hlead2
  obtain ⟨R, hR⟩ := (tendsto_atTop.mp htend_V K).exists_forall_of_atTop
  set U := max Xm R
  have hVU : K ≤ duffingPotential a b c U := hR U (le_max_right _ _)
  have hXm_le_U : Xm ≤ U := le_max_left _ _
  have hK_mem : K ∈ Icc (duffingPotential a b c Xm) (duffingPotential a b c U) :=
    ⟨by rw [hXm_pot]; exact hK.le, hVU⟩
  obtain ⟨xK, hxK_mem, hxK_eq⟩ :=
    intermediate_value_Icc hXm_le_U hcont_V.continuousOn hK_mem
  have hxK_gt : Xm < xK := by
    by_contra! hle
    have : xK = Xm := le_antisymm hle hxK_mem.1
    rw [this, hXm_pot] at hxK_eq
    linarith
  have hxK_pos : 0 < xK := lt_trans hXm_pos hxK_gt
  have hstrict_mono : ∀ ⦃u v : ℝ⦄, Xm ≤ u → u < v →
      duffingPotential a b c u < duffingPotential a b c v := by
    intro u v hu huv
    have hderiv_V : ∀ t : ℝ, Xm ≤ t → 0 < -a * t + b * t ^ 3 + c * t ^ 5 := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hXm_pos ht
      have hV_nonneg : 0 ≤ duffingPotential a b c t := by
        rcases eq_or_lt_of_le ht with rfl | hlt
        · exact hXm_pot.ge
        · exact ((duffingPotential_pos_sign ha hc ht_pos).2.2.mpr hlt).le
      have hpot_ineq : c * t ^ 4 + b * t ^ 2 - a ≥
          (1 / 3) * c * t ^ 4 + (1 / 3) * a := by
        have h6 : 0 ≤ 6 * duffingPotential a b c t := by linarith
        rw [duffingPotential_apply] at h6
        have hsum : 0 ≤ t ^ 2 * ((3 / 2) * b * t ^ 2 + c * t ^ 4 - 3 * a) := by linarith
        have hnonneg : 0 ≤ (3 / 2) * b * t ^ 2 + c * t ^ 4 - 3 * a :=
          nonneg_of_mul_nonneg_right hsum (sq_pos_of_pos ht_pos)
        linarith
      have hquad_pos : 0 < c * t ^ 4 + b * t ^ 2 - a := by
        have h1 : 0 < (1 / 3) * c * t ^ 4 := by positivity
        have h2 : 0 < (1 / 3) * a := by positivity
        linarith
      calc 0 < t * (c * t ^ 4 + b * t ^ 2 - a) := mul_pos ht_pos hquad_pos
        _ = -a * t + b * t ^ 3 + c * t ^ 5 := by ring
    have hhas : ∀ t ∈ Icc u v,
        HasDerivAt (duffingPotential a b c) (-a * t + b * t ^ 3 + c * t ^ 5) t := fun t _ ↦ by
      have h1 := ((hasDerivAt_id t).pow 2).const_mul (-(1 / 2) * a)
      have h2 := ((hasDerivAt_id t).pow 4).const_mul ((1 / 4) * b)
      have h3 := ((hasDerivAt_id t).pow 6).const_mul ((1 / 6) * c)
      have hsum := (h1.add h2).add h3
      have hVeq : (fun y : ℝ ↦ -(1 / 2) * a * y ^ 2 + 1 / 4 * b * y ^ 4 + 1 / 6 * c * y ^ 6) =
          duffingPotential a b c := funext fun y ↦ (duffingPotential_apply a b c y).symm
      have hdval : -(1 / 2) * a * ((2 : ℕ) * t ^ (2 - 1) * 1) +
          1 / 4 * b * ((4 : ℕ) * t ^ (4 - 1) * 1) +
          1 / 6 * c * ((6 : ℕ) * t ^ (6 - 1) * 1) =
          -a * t + b * t ^ 3 + c * t ^ 5 := by
        norm_num; ring
      rw [← hVeq, ← hdval]
      exact hsum
    have hd_pos : ∀ t ∈ Ioo u v, 0 < -a * t + b * t ^ 3 + c * t ^ 5 :=
      fun t ht ↦ hderiv_V t (le_trans hu ht.1.le)
    obtain ⟨ξ, hξ_mem, hmv⟩ := exists_hasDerivAt_eq_slope (duffingPotential a b c)
      (fun t ↦ -a * t + b * t ^ 3 + c * t ^ 5) huv hcont_V.continuousOn
      (fun t ht ↦ hhas t ⟨ht.1.le, ht.2.le⟩)
    have hslope_pos : 0 < (duffingPotential a b c v - duffingPotential a b c u) / (v - u) := by
      rw [← hmv]
      exact hd_pos ξ hξ_mem
    have hdiff_pos : 0 < duffingPotential a b c v - duffingPotential a b c u :=
      (div_pos_iff_of_pos_right (sub_pos.mpr huv)).mp hslope_pos
    linarith
  refine ⟨xK, ⟨hxK_pos, by rw [duffingEnergy_def, zero_pow two_ne_zero, mul_zero, zero_add,
    hxK_eq], hxK_gt⟩, fun y ⟨_, hy_E, hy_gt⟩ ↦ ?_⟩
  have hy_V : duffingPotential a b c y = K := by
    simpa [duffingEnergy_def] using hy_E
  rcases lt_trichotomy y xK with hlt | rfl | hgt
  · exfalso
    have := hstrict_mono hy_gt.le hlt
    linarith
  · rfl
  · exfalso
    have := hstrict_mono hxK_gt.le hgt
    linarith

end DuffingEnergyAndHomoclinic

end Papers.arxiv_2302_01904
