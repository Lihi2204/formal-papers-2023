module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Navarro-Obregón, L. M. Nieto, J. M.
   Queiruga, "Inclusion of radiation in the CCM approach of the $\phi^4$ model", arXiv:2305.00497
   (v1), https://arxiv.org/abs/2305.00497, DOI: https://doi.org/10.1103/PhysRevE.108.044216.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00497.TranslationalLagrangian

import PaperLib.Analysis.SpecialFunctions.SechPowerFourier
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Lorentz-Boosted Kink, `O(v^2)` Contraction, and `O(A_q^3)` Momentum Transfer

This module formalizes the second part of Section 5 of
S. Navarro-Obregón, L. M. Nieto, and J. M. Queiruga, *Inclusion of radiation in the CCM approach
of the $\phi^4$ model* (`arXiv:2305.00497v1`, Phys. Rev. E 108, 044216 (2023)), covering Eqs.
`(5.12)–(5.18)` and the `O(A_q^3)` monochromatic momentum-transfer analysis:

- Exact relativistic Lorentz-boosted kink `(5.12)` (`boostedKink`) solving `(1+1)`D `ϕ^4`
  for `|v| < 1`.
- Stationary `O(v^2)` Lorentz-contraction solution `(5.13)–(5.17)` with corrected `+i` sign in
  `c_q`, disproofs of literal `-` prints in `(5.13)`, `(5.16)`, `(5.17)`, `O(v^4)` Taylor
  expansions `(5.14)` and `(5.17)`, spectral projections `(5.15)–(5.16)`, and `SchwartzMap`
  completeness `(5.17)`.
- Rice two-mode ansatz `(5.18)` and `O(A_q^2)` / `O(A_q^3)` monochromatic momentum-transfer
  cancellation in `(5.11)`, showing zero secular drift since `ω_{q₀} > ω_s`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_00497

open Filter MeasureTheory Set
open Real (sech)
open scoped BigOperators Interval SchwartzMap Topology

/-! ## Section 3: Exact Lorentz-Boosted Kink `(5.12)` -/

/-- Relativistic Lorentz-boosted kink `(5.12)` moving with velocity `v`:
`ϕ(x, t) = tanh((x - v * t) / √(1 - v^2))`. -/
noncomputable def boostedKink (v x t : ℝ) : ℝ := kink ((x - v * t) / Real.sqrt (1 - v ^ 2))
theorem boostedKink_def : boostedKink = fun v x t ↦ kink ((x - v * t) / Real.sqrt (1 - v ^ 2)) :=
  by rfl
@[simp] theorem boostedKink_apply (v x t : ℝ) :
    boostedKink v x t = kink ((x - v * t) / Real.sqrt (1 - v ^ 2)) := by rfl

theorem boostedKink_zero_v (x t : ℝ) : boostedKink 0 x t = kink x := by simp
theorem boostedKink_zero_t (v x : ℝ) :
    boostedKink v x 0 = kink (x / Real.sqrt (1 - v ^ 2)) := by simp

/-- Smoothness (`ContDiff`) of `Function.uncurry (boostedKink v)` in `(x, t)` for `|v| < 1`. -/
theorem contDiff_boostedKink {n : WithTop ℕ∞} (v : ℝ) (_hv : |v| < 1) :
    ContDiff ℝ n (Function.uncurry (boostedKink v)) := by
  rw [show Function.uncurry (boostedKink v) = fun p : ℝ × ℝ ↦ Real.tanh ((p.1 - v * p.2) /
    Real.sqrt (1 - v ^ 2)) from funext fun ⟨_, _⟩ ↦ by simp [Function.uncurry] ]
  exact Real.contDiff_tanh.comp ((contDiff_fst.sub (contDiff_const.mul contDiff_snd)).div_const _)

private lemma deriv2_comp_linear {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (a b t : ℝ) :
    deriv (deriv (fun s ↦ f (a * s + b))) t = a ^ 2 * deriv (deriv f) (a * t + b) := by
  have hl (s : ℝ) : HasDerivAt (fun r ↦ a * r + b) a s := by
    simpa using ((hasDerivAt_id s).const_mul a).add_const b
  have hd (s : ℝ) : deriv (fun r ↦ f (a * r + b)) s = a * deriv f (a * s + b) :=
    ((((hf.differentiable (by decide) (a * s + b)).hasDerivAt).scomp s (hl s)).congr_deriv
      (by simp [smul_eq_mul])).deriv
  rw [funext hd]
  exact (((((hf.differentiable_deriv_two (a * t + b)).hasDerivAt.scomp t (hl t)).const_mul
    a).congr_deriv (show a * a • deriv (deriv f) (a * t + b) =
      a ^ 2 * deriv (deriv f) (a * t + b) by simp [smul_eq_mul]; ring)).deriv)

/-- Exact relativistic `(1+1)`D `ϕ^4` solution `(5.12)`: for any velocity
`|v| < 1`, `boostedKink v` satisfies `phi4WaveOp (boostedKink v) x t = 0`. -/
theorem isPhi4Solution_boostedKink {v : ℝ} (hv : |v| < 1) :
    IsPhi4Solution (fun x t ↦ boostedKink v x t) := by
  rw [isPhi4Solution_iff]; refine ⟨contDiff_boostedKink v hv, fun x t ↦ ?_⟩
  have h1v : 0 < 1 - v ^ 2 := by have h := abs_lt.mp hv; nlinarith
  set γ := (Real.sqrt (1 - v ^ 2))⁻¹
  have hγ2 : γ ^ 2 * (1 - v ^ 2) = 1 := by
    dsimp only [γ]; rw [inv_pow, Real.sq_sqrt h1v.le, inv_mul_cancel₀ h1v.ne']
  have hkc : ContDiff ℝ 2 kink := by rw [kink_def]; exact Real.contDiff_tanh
  have hdt : deriv (deriv (fun s ↦ boostedKink v x s)) t =
      (γ ^ 2 * v ^ 2) * deriv (deriv kink) (γ * (x - v * t)) := by
    rw [show (fun s ↦ boostedKink v x s) = fun s ↦ kink (-(γ * v) * s + γ * x) from funext fun s ↦
      by rw [boostedKink_apply]; dsimp only [γ]; congr 1; ring,
      deriv2_comp_linear hkc (-(γ * v)) (γ * x) t]; congr 2 <;> ring
  have hdx : deriv (deriv (fun y ↦ boostedKink v y t)) x =
      γ ^ 2 * deriv (deriv kink) (γ * (x - v * t)) := by
    rw [show (fun y ↦ boostedKink v y t) = fun y ↦ kink (γ * y + -(γ * v * t)) from funext fun y ↦
      by rw [boostedKink_apply]; dsimp only [γ]; congr 1; ring,
      deriv2_comp_linear hkc γ (-(γ * v * t)) x]; congr 2; ring
  have hk_sol := ((isPhi4Solution_iff _).mp isPhi4Solution_kink).2 (γ * (x - v * t)) 0
  rw [phi4WaveOp_apply, show deriv (deriv (fun _ : ℝ ↦ kink (γ * (x - v * t)))) 0 = 0 by simp,
    zero_sub] at hk_sol
  have hk2 : deriv (deriv kink) (γ * (x - v * t)) =
      2 * kink (γ * (x - v * t)) * (kink (γ * (x - v * t)) ^ 2 - 1) := by linarith [hk_sol]
  rw [phi4WaveOp_apply, hdt, hdx, boostedKink_apply,
    show (x - v * t) / Real.sqrt (1 - v ^ 2) = γ * (x - v * t) by dsimp only [γ]; ring, hk2]
  linear_combination -(2 * kink (γ * (x - v * t)) * (kink (γ * (x - v * t)) ^ 2 - 1)) * hγ2

/-! ## Section 4: Stationary `O(v^2)` Lorentz Contraction `(5.13)–(5.17)` -/

/-- Shape-mode amplitude `c_s = π / (4 √6) v^2` from `(5.13)` and `(5.15)`. -/
noncomputable def lorentzShapeAmplitude (v : ℝ) : ℝ := Real.pi / (4 * Real.sqrt 6) * v ^ 2
theorem lorentzShapeAmplitude_def :
    lorentzShapeAmplitude = fun v ↦ Real.pi / (4 * Real.sqrt 6) * v ^ 2 := by rfl
@[simp] theorem lorentzShapeAmplitude_apply (v : ℝ) :
    lorentzShapeAmplitude v = Real.pi / (4 * Real.sqrt 6) * v ^ 2 := by rfl

/-- Corrected radiation amplitude `c_q = +i q^2 csch(π q / 2) / (8 √((q^2+1)(q^2+4))) v^2`
solving `(5.9)` at `O(v^2)` and matching `(5.16)–(5.17)`. -/
noncomputable def lorentzRadAmplitude (v q : ℝ) : ℂ :=
  Complex.I * ((q ^ 2 / (8 * Real.sinh (Real.pi * q / 2) *
    Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4))) * v ^ 2 : ℝ) : ℂ)
theorem lorentzRadAmplitude_def : lorentzRadAmplitude = fun v q ↦ Complex.I * ((q ^ 2 / (8 *
    Real.sinh (Real.pi * q / 2) * Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4))) * v ^ 2 : ℝ) : ℂ) := by
  rfl
@[simp] theorem lorentzRadAmplitude_apply (v q : ℝ) : lorentzRadAmplitude v q = Complex.I *
    ((q ^ 2 / (8 * Real.sinh (Real.pi * q / 2) * Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4))) * v ^ 2 :
      ℝ) : ℂ) := by rfl
theorem lorentzRadAmplitude_zero (v : ℝ) : lorentzRadAmplitude v 0 = 0 := by simp

theorem lorentzRadAmplitude_neg (v q : ℝ) :
    lorentzRadAmplitude v (-q) = -lorentzRadAmplitude v q := by
  rw [lorentzRadAmplitude_apply, lorentzRadAmplitude_apply,
    show Real.pi * -q / 2 = -(Real.pi * q / 2) by ring, Real.sinh_neg]
  simp only [neg_sq, mul_neg, div_neg, neg_mul, Complex.ofReal_neg]

theorem lorentzRadAmplitude_neg_eq_conj (v q : ℝ) :
    lorentzRadAmplitude v (-q) = starRingEnd ℂ (lorentzRadAmplitude v q) := by
  rw [lorentzRadAmplitude_neg, lorentzRadAmplitude_apply, map_mul, Complex.conj_I,
    Complex.conj_ofReal]; ring

/-- Literal printed radiation amplitude `-i q^2 csch(π q / 2) / (8 √((q^2+1)(q^2+4))) v^2` from
`(5.13)`. -/
noncomputable def lorentzRadAmplitudeLiteral (v q : ℝ) : ℂ := -lorentzRadAmplitude v q
theorem lorentzRadAmplitudeLiteral_def :
    lorentzRadAmplitudeLiteral = fun v q ↦ -lorentzRadAmplitude v q := by rfl
@[simp] theorem lorentzRadAmplitudeLiteral_apply (v q : ℝ) :
    lorentzRadAmplitudeLiteral v q = -lorentzRadAmplitude v q := by rfl

private lemma sinh_pi_div_two_ne_zero {q : ℝ} (hq : q ≠ 0) : Real.sinh (Real.pi * q / 2) ≠ 0 := by
  rcases lt_or_gt_of_ne hq with h | h
  · exact (Real.sinh_neg_iff.mpr (by nlinarith [Real.pi_pos])).ne
  · exact (Real.sinh_pos_iff.mpr (by nlinarith [Real.pi_pos])).ne'

/-- `O(v^2)` stationary shape-mode equation `(5.10)` for `a'(t) = v` solved by
`lorentzShapeAmplitude v`. -/
theorem lorentzShapeAmplitude_eom (v : ℝ) :
    omegaShape ^ 2 * lorentzShapeAmplitude v - Real.pi / 4 * Real.sqrt (3 / 2) * v ^ 2 = 0 := by
  rw [omegaShape_sq, lorentzShapeAmplitude_apply]
  have hsqrt : Real.sqrt (3 / 2) * Real.sqrt 6 = 3 := by
    rw [← Real.sqrt_mul (by norm_num), show (3 / 2 : ℝ) * 6 = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne']
  linear_combination -Real.pi * v ^ 2 * hsqrt

/-- `O(v^2)` stationary radiation-mode equation `(5.9)` for `a'(t) = v` solved by
`lorentzRadAmplitude v`. -/
theorem lorentzRadAmplitude_eom (v q : ℝ) :
    (omegaRad q ^ 2 : ℂ) * lorentzRadAmplitude v (-q) -
      (1 / (2 * (Real.pi : ℂ))) * (v : ℂ) ^ 2 * couplingFAA q = 0 := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · rw [← Complex.ofReal_pow, omegaRad_sq, lorentzRadAmplitude_neg, lorentzRadAmplitude_apply,
      couplingFAA_apply_of_ne_zero hq, show Real.sqrt ((q ^ 2 + 4) / (q ^ 2 + 1)) =
        Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) / (q ^ 2 + 1) by
        rw [show (q ^ 2 + 4) / (q ^ 2 + 1) = ((q ^ 2 + 1) * (q ^ 2 + 4)) / (q ^ 2 + 1) ^ 2 by
          field_simp, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)] ]
    have hN : (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    push_cast; field_simp [(by exact_mod_cast Real.pi_ne_zero : (Real.pi : ℂ) ≠ 0),
      Complex.ofReal_ne_zero.mpr (sinh_pi_div_two_ne_zero hq), hN,
      (by exact_mod_cast (by positivity : q ^ 2 + 1 ≠ 0) : (q : ℂ) ^ 2 + 1 ≠ 0)]
    rw [(by exact_mod_cast Real.sq_sqrt (by positivity) :
      (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ) ^ 2 = ((q : ℂ) ^ 2 + 1) * ((q : ℂ) ^ 2 + 4))]
    ring

private lemma lorentzRadAmplitude_one_one_ne_zero : lorentzRadAmplitude 1 1 ≠ 0 := by
  intro h; have him := congrArg Complex.im h; rw [lorentzRadAmplitude_apply] at him
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_im, zero_mul, one_mul, zero_add] at him
  have hsh : 0 < Real.sinh (Real.pi * 1 / 2) := Real.sinh_pos_iff.mpr (by positivity)
  exact (by positivity : 0 < 1 ^ 2 / (8 * Real.sinh (Real.pi * 1 / 2) *
    Real.sqrt ((1 ^ 2 + 1) * (1 ^ 2 + 4))) * 1 ^ 2).ne' him

/-- Counterexample showing the literal `-i` formula in `(5.13)` fails the `O(v^2)` radiation
equation `(5.9)` at `v = 1, q = 1`. -/
theorem lorentzRadAmplitudeLiteral_ne_eom_solution :
    (omegaRad 1 ^ 2 : ℂ) * lorentzRadAmplitudeLiteral 1 (-1) -
      (1 / (2 * (Real.pi : ℂ))) * (1 : ℂ) ^ 2 * couplingFAA 1 ≠ 0 := by
  intro h; have heom := lorentzRadAmplitude_eom 1 1; simp only [Complex.ofReal_one] at heom
  rw [lorentzRadAmplitudeLiteral_apply, lorentzRadAmplitude_neg] at h
  have h2 : 2 * (omegaRad 1 ^ 2 : ℂ) * lorentzRadAmplitude 1 1 = 0 := by
    linear_combination h - heom + (omegaRad 1 ^ 2 : ℂ) * lorentzRadAmplitude_neg 1 1
  rw [← Complex.ofReal_pow, omegaRad_sq] at h2
  exact lorentzRadAmplitude_one_one_ne_zero ((mul_eq_zero.mp h2).resolve_left (by norm_num))

/-- First-order `O(v^2)` Lorentz-contraction term `(5.14)`:
`ϕ^{(1)}(x) = 1 / 2 * (x - x * tanh(x)^2) * v^2`. -/
noncomputable def phi1LorentzContraction (v x : ℝ) : ℝ := 1 / 2 * (x - x * Real.tanh x ^ 2) * v ^ 2
theorem phi1LorentzContraction_def :
    phi1LorentzContraction = fun v x ↦ 1 / 2 * (x - x * Real.tanh x ^ 2) * v ^ 2 := by rfl
@[simp] theorem phi1LorentzContraction_apply (v x : ℝ) :
    phi1LorentzContraction v x = 1 / 2 * (x - x * Real.tanh x ^ 2) * v ^ 2 := by rfl

theorem phi1LorentzContraction_eq (v x : ℝ) :
    phi1LorentzContraction v x = 1 / 2 * x * sech x ^ 2 * v ^ 2 := by
  rw [phi1LorentzContraction_apply, show x - x * Real.tanh x ^ 2 = x * (1 - Real.tanh x ^ 2) by
    ring, Real.one_sub_tanh_sq_eq_sech_sq]; ring

private noncomputable def boostVelFactor (x w : ℝ) : ℝ :=
  x * sech (x / Real.sqrt (1 - w ^ 2)) ^ 2 / (Real.sqrt (1 - w ^ 2)) ^ 3

private lemma continuousAt_boostVelFactor (x : ℝ) : ContinuousAt (boostVelFactor x) 0 := by
  have hsqrt : ContinuousAt (fun w : ℝ ↦ Real.sqrt (1 - w ^ 2)) 0 := ContinuousAt.sqrt (by fun_prop)
  have hs0 : Real.sqrt (1 - (0 : ℝ) ^ 2) ≠ 0 := by norm_num
  exact (continuousAt_const.mul ((Real.continuous_sech.continuousAt.comp
    (continuousAt_const.div hsqrt hs0)).pow 2)).div (hsqrt.pow 3) (pow_ne_zero 3 hs0)

private lemma hasDerivAt_boostedKink_v_near_zero (x : ℝ) {w : ℝ} (hw : |w| < 1) :
    HasDerivAt (fun u ↦ boostedKink u x 0) (boostVelFactor x w * w) w := by
  have h1w : 0 < 1 - w ^ 2 := by have h := abs_lt.mp hw; nlinarith
  have hs : Real.sqrt (1 - w ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1w).ne'
  have h1sub : HasDerivAt (fun u ↦ 1 - u ^ 2) (-2 * w) w :=
    ((hasDerivAt_const w (1 : ℝ)).fun_sub (hasDerivAt_pow 2 w)).congr_deriv
      (show (0 : ℝ) - (2 : ℕ) * w ^ (2 - 1) = -2 * w by norm_num)
  have hinv : HasDerivAt (fun u ↦ (Real.sqrt (1 - u ^ 2))⁻¹) (w / (Real.sqrt (1 - w ^ 2)) ^ 3) w :=
    ((h1sub.sqrt h1w.ne').inv hs).congr_deriv (by field_simp [hs])
  have harg : HasDerivAt (fun u ↦ (x - u * 0) / Real.sqrt (1 - u ^ 2))
      (x * w / (Real.sqrt (1 - w ^ 2)) ^ 3) w := by
    simp_rw [mul_zero, sub_zero, div_eq_mul_inv]; exact (hinv.const_mul x).congr_deriv (by ring)
  simp_rw [boostedKink_apply, kink_apply]
  refine (harg.tanh).congr_deriv ?_
  dsimp only [boostVelFactor]; simp only [mul_zero, sub_zero]; ring

theorem hasDerivAt_boostedKink_v_zero (x : ℝ) : HasDerivAt (fun w ↦ boostedKink w x 0) 0 0 := by
  simpa using hasDerivAt_boostedKink_v_near_zero x (by norm_num : |(0 : ℝ)| < 1)

theorem hasDerivAt_deriv_boostedKink_v_zero (x : ℝ) :
    HasDerivAt (deriv (fun w ↦ boostedKink w x 0)) (x * sech x ^ 2) 0 := by
  refine (HasDerivAt.congr_of_eventuallyEq (f := fun w ↦ boostVelFactor x w * w) ?_ ?_)
  · rw [hasDerivAt_iff_tendsto_slope,
      (by simp [boostVelFactor] : x * sech x ^ 2 = boostVelFactor x 0)]
    refine ((continuousAt_boostVelFactor x).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [slope_def_field, sub_zero, mul_zero, sub_zero, mul_div_cancel_right₀ _ hw]
  · filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with w hw
    exact (hasDerivAt_boostedKink_v_near_zero x (abs_lt.mpr hw)).deriv

private lemma boosted_taylor_rem_bound (y : ℝ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    |Real.tanh (y / Real.sqrt (1 - u)) - Real.tanh y - 1 / 2 * y * sech y ^ 2 * u| ≤
      (4 * y ^ 2 + 24 * |y|) * u ^ 2 := by
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · simp
  let h : ℝ → ℝ := fun s ↦
    Real.tanh (y / Real.sqrt (1 - s)) - Real.tanh y - 1 / 2 * y * sech y ^ 2 * s
  let h' : ℝ → ℝ := fun s ↦
    y / 2 * (sech (y / Real.sqrt (1 - s)) ^ 2 * (Real.sqrt (1 - s))⁻¹ ^ 3) -
      1 / 2 * y * sech y ^ 2
  let h'' : ℝ → ℝ := fun s ↦
    -(y ^ 2 / 2) * sech (y / Real.sqrt (1 - s)) ^ 2 * Real.tanh (y / Real.sqrt (1 - s)) /
        (1 - s) ^ 3 +
      3 * y / 4 * sech (y / Real.sqrt (1 - s)) ^ 2 / Real.sqrt (1 - s) ^ 5
  have h1s_pos {s : ℝ} (hs : s < 1) : 0 < 1 - s := sub_pos.mpr hs
  have hderiv_arg {s : ℝ} (hs : s < 1) :
      HasDerivAt (fun r ↦ (Real.sqrt (1 - r))⁻¹) (1 / (2 * Real.sqrt (1 - s) ^ 3)) s ∧
        HasDerivAt (fun r ↦ y / Real.sqrt (1 - r)) (y / (2 * Real.sqrt (1 - s) ^ 3)) s := by
    have h1 := h1s_pos hs
    have hsq : Real.sqrt (1 - s) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
    have hsub : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) s := by
      simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
    have hinv : HasDerivAt (fun r ↦ (Real.sqrt (1 - r))⁻¹)
        (1 / (2 * Real.sqrt (1 - s) ^ 3)) s :=
      ((hsub.sqrt h1.ne').inv hsq).congr_deriv (by field_simp [hsq])
    refine ⟨hinv, ?_⟩
    simp_rw [div_eq_mul_inv]
    exact (hinv.const_mul y).congr_deriv (by ring)
  have hd_h {s : ℝ} (hs : s < 1) : HasDerivAt h (h' s) s := by
    obtain ⟨_, harg⟩ := hderiv_arg hs
    have hlin : HasDerivAt (fun r ↦ 1 / 2 * y * sech y ^ 2 * r) (1 / 2 * y * sech y ^ 2) s := by
      simpa using (hasDerivAt_id s).const_mul (1 / 2 * y * sech y ^ 2)
    refine ((harg.tanh.sub_const _).fun_sub hlin).congr_deriv ?_
    dsimp only [h']; ring
  have hd_h' {s : ℝ} (hs : s < 1) : HasDerivAt h' (h'' s) s := by
    obtain ⟨hinv, harg⟩ := hderiv_arg hs
    have h1 := h1s_pos hs
    have hsq : Real.sqrt (1 - s) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
    have hsech2 : HasDerivAt (fun r ↦ sech (y / Real.sqrt (1 - r)) ^ 2)
        (-y * sech (y / Real.sqrt (1 - s)) ^ 2 * Real.tanh (y / Real.sqrt (1 - s)) /
          Real.sqrt (1 - s) ^ 3) s :=
      ((harg.sech).pow 2).congr_deriv (by ring)
    have hinv3 : HasDerivAt (fun r ↦ (Real.sqrt (1 - r))⁻¹ ^ 3)
        (3 / (2 * Real.sqrt (1 - s) ^ 5)) s :=
      (hinv.pow 3).congr_deriv (by rw [inv_pow]; field_simp [hsq]; ring)
    refine (((hsech2.mul hinv3).const_mul (y / 2)).sub_const _).congr_deriv ?_
    dsimp only [h'']
    have hr6 : Real.sqrt (1 - s) ^ 6 = (1 - s) ^ 3 := by
      rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, Real.sq_sqrt h1.le]
    rw [inv_pow, ← hr6]
    field_simp [hsq]; ring
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope h h' hu_pos
    (fun s hs ↦ (hd_h (by linarith [hs.2])).continuousAt.continuousWithinAt)
    (fun s hs ↦ hd_h (by linarith [hs.2]))
  obtain ⟨d, hd, hdeq⟩ := exists_hasDerivAt_eq_slope h' h'' hc.1
    (fun s hs ↦ (hd_h' (by linarith [hs.2, hc.2])).continuousAt.continuousWithinAt)
    (fun s hs ↦ hd_h' (by linarith [hs.2, hc.2]))
  have hh0 : h 0 = 0 := by simp [h]
  have hh'0 : h' 0 = 0 := by simp [h']; ring
  have h1d : (1 / 2 : ℝ) ≤ 1 - d := by linarith [hd.2, hc.2]
  have hsqd : (1 / 2 : ℝ) ≤ Real.sqrt (1 - d) := Real.le_sqrt_of_sq_le (by linarith)
  have ht1 : |-(y ^ 2 / 2) * sech (y / Real.sqrt (1 - d)) ^ 2 *
      Real.tanh (y / Real.sqrt (1 - d)) / (1 - d) ^ 3| ≤ 4 * y ^ 2 := by
    rw [abs_div, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ y ^ 2 / 2),
      abs_of_nonneg (sq_nonneg _), abs_of_pos (by positivity : 0 < (1 - d) ^ 3)]
    have hnum : y ^ 2 / 2 * sech (y / Real.sqrt (1 - d)) ^ 2 *
        |Real.tanh (y / Real.sqrt (1 - d))| ≤ y ^ 2 / 2 := by
      calc y ^ 2 / 2 * sech (y / Real.sqrt (1 - d)) ^ 2 * |Real.tanh (y / Real.sqrt (1 - d))|
          ≤ y ^ 2 / 2 * 1 * 1 := by
            gcongr
            · exact Real.sech_sq_le_one _
            · exact Real.abs_tanh_le_one _
        _ = y ^ 2 / 2 := by ring
    have hden : (1 / 8 : ℝ) ≤ (1 - d) ^ 3 := by
      calc (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 := by norm_num
        _ ≤ (1 - d) ^ 3 := pow_le_pow_left₀ (by norm_num) h1d 3
    calc y ^ 2 / 2 * sech (y / Real.sqrt (1 - d)) ^ 2 * |Real.tanh (y / Real.sqrt (1 - d))| /
            (1 - d) ^ 3
        ≤ (y ^ 2 / 2) / (1 / 8) := div_le_div₀ (by positivity) hnum (by norm_num) hden
      _ = 4 * y ^ 2 := by ring
  have ht2 : |3 * y / 4 * sech (y / Real.sqrt (1 - d)) ^ 2 / Real.sqrt (1 - d) ^ 5| ≤
      24 * |y| := by
    rw [abs_div, abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_nonneg (sq_nonneg (sech (y / Real.sqrt (1 - d)))),
      abs_of_pos (by positivity : 0 < Real.sqrt (1 - d) ^ 5)]
    have hnum : 3 * |y| / 4 * sech (y / Real.sqrt (1 - d)) ^ 2 ≤ 3 * |y| / 4 :=
      mul_le_of_le_one_right (by positivity) (Real.sech_sq_le_one _)
    have hden : (1 / 32 : ℝ) ≤ Real.sqrt (1 - d) ^ 5 := by
      calc (1 / 32 : ℝ) = (1 / 2 : ℝ) ^ 5 := by norm_num
        _ ≤ Real.sqrt (1 - d) ^ 5 := pow_le_pow_left₀ (by norm_num) hsqd 5
    calc 3 * |y| / 4 * sech (y / Real.sqrt (1 - d)) ^ 2 / Real.sqrt (1 - d) ^ 5
        ≤ (3 * |y| / 4) / (1 / 32) := div_le_div₀ (by positivity) hnum (by norm_num) hden
      _ = 24 * |y| := by ring
  have hh'' : |h'' d| ≤ 4 * y ^ 2 + 24 * |y| := (abs_add_le _ _).trans (add_le_add ht1 ht2)
  have hhc : |h' c| ≤ (4 * y ^ 2 + 24 * |y|) * u := by
    have heq : h' c = h'' d * c := by
      rw [hh'0, sub_zero, sub_zero] at hdeq
      exact ((eq_div_iff hc.1.ne').mp hdeq).symm
    rw [heq, abs_mul, abs_of_pos hc.1]
    exact mul_le_mul hh'' hc.2.le hc.1.le (by positivity)
  have hhu : h u = h' c * u := by
    rw [hh0, sub_zero, sub_zero] at hceq
    exact ((eq_div_iff hu_pos.ne').mp hceq).symm
  change |h u| ≤ (4 * y ^ 2 + 24 * |y|) * u ^ 2
  rw [hhu, abs_mul, abs_of_pos hu_pos]
  calc |h' c| * u ≤ ((4 * y ^ 2 + 24 * |y|) * u) * u :=
        mul_le_mul_of_nonneg_right hhc hu_pos.le
    _ = (4 * y ^ 2 + 24 * |y|) * u ^ 2 := by ring

/-- Fourth-order Taylor expansion `(5.17)` for the moving boosted kink:
`boostedKink v x t - kink (x - v * t) - phi1LorentzContraction v (x - v * t) = O(v^4)`
as `v → 0`. -/
theorem boostedKink_sub_taylor_moving_isBigO (x t : ℝ) :
    (fun v ↦ boostedKink v x t - kink (x - v * t) - phi1LorentzContraction v (x - v * t))
      =O[𝓝 0] (fun v ↦ v ^ 4) := by
  let R : ℝ := |x| + |t| / 2
  rw [Asymptotics.isBigO_iff]
  refine ⟨4 * R ^ 2 + 24 * R, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with v hv
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hv
  have hv2_le : v ^ 2 ≤ 1 / 2 := by
    have h := abs_lt.mp hv; nlinarith
  have hy_le : |x - v * t| ≤ R := by
    have hvt : |v * t| ≤ |t| / 2 := by
      rw [abs_mul]
      calc |v| * |t| ≤ (1 / 2) * |t| := mul_le_mul_of_nonneg_right hv.le (abs_nonneg t)
        _ = |t| / 2 := by ring
    exact (abs_sub x (v * t)).trans (add_le_add le_rfl hvt)
  have hM : 4 * (x - v * t) ^ 2 + 24 * |x - v * t| ≤ 4 * R ^ 2 + 24 * R := by
    have hsq : (x - v * t) ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs (x - v * t)]
      exact pow_le_pow_left₀ (abs_nonneg _) hy_le 2
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ v ^ 4),
    boostedKink_apply, kink_apply, kink_apply, phi1LorentzContraction_eq]
  have hbd := boosted_taylor_rem_bound (x - v * t) (sq_nonneg v) hv2_le
  calc |Real.tanh ((x - v * t) / Real.sqrt (1 - v ^ 2)) - Real.tanh (x - v * t) -
          1 / 2 * (x - v * t) * sech (x - v * t) ^ 2 * v ^ 2|
      ≤ (4 * (x - v * t) ^ 2 + 24 * |x - v * t|) * (v ^ 2) ^ 2 := hbd
    _ ≤ (4 * R ^ 2 + 24 * R) * v ^ 4 := by
        rw [show (v ^ 2) ^ 2 = v ^ 4 by ring]
        exact mul_le_mul_of_nonneg_right hM (by positivity)

/-- Fourth-order Taylor expansion `(5.14)` at `t = 0`:
`boostedKink v x 0 - kink x - phi1LorentzContraction v x = O(v^4)` as `v → 0`. -/
theorem boostedKink_sub_taylor_isBigO (x : ℝ) :
    (fun v ↦ boostedKink v x 0 - kink x - phi1LorentzContraction v x) =O[𝓝 0] (fun v ↦ v ^ 4) := by
  simpa using boostedKink_sub_taylor_moving_isBigO x 0

/-- Second-order Taylor corollary of `(5.14)`:
`(boostedKink v x 0 - kink x - phi1LorentzContraction v x) / v^2 → 0` as `v → 0`. -/
theorem tendsto_boostedKink_sub_taylor_div_sq (x : ℝ) :
    Tendsto (fun v : ℝ ↦ (boostedKink v x 0 - kink x - phi1LorentzContraction v x) / v ^ 2)
      (𝓝 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := (Asymptotics.isBigO_iff.mp (boostedKink_sub_taylor_isBigO x))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using ((continuous_id.pow 2).tendsto (0 : ℝ)).const_mul C))
  filter_upwards [hC] with v hv
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg v)]
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ v ^ 4)] at hv
    exact (div_le_iff₀ (sq_pos_of_ne_zero hv0)).mpr (hv.trans_eq (by ring))

private lemma abs_mul_exp_neg_abs_le (m : ℕ) (x : ℝ) :
    |x| ^ m * Real.exp (-|x|) ≤ (m.factorial : ℝ) := by
  have hm := mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp |x| (abs_nonneg x) m)
    (Nat.cast_nonneg m.factorial)
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))] at hm
  have hmul := mul_le_mul_of_nonneg_right hm (Real.exp_pos (-|x|)).le
  rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul

private lemma tendsto_abs_mul_sech_sq_atTop :
    Tendsto (fun x : ℝ ↦ |x| * sech x ^ 2) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun x ↦ ?_) (by simpa using (Real.tendsto_exp_atBot.comp
    ((tendsto_neg_atTop_atBot.comp tendsto_abs_atTop_atTop).atBot_div_const
      (by norm_num : (0 : ℝ) < 2))).const_mul 4)
  rw [Real.norm_of_nonneg (by positivity)]
  calc |x| * sech x ^ 2 ≤ (2 * Real.exp (|x| / 2)) * (2 * Real.exp (-|x|)) := mul_le_mul
        (by linarith [Real.add_one_le_exp (|x| / 2), abs_nonneg x])
        ((by nlinarith [Real.sech_nonneg x, Real.sech_le_one x] : sech x ^ 2 ≤ sech x).trans
          (Real.sech_le_two_mul_exp_neg_abs x)) (by positivity) (by positivity)
    _ = 4 * Real.exp (-|x| / 2) := by rw [show (2 * Real.exp (|x| / 2)) * (2 * Real.exp (-|x|)) =
        4 * (Real.exp (|x| / 2) * Real.exp (-|x|)) by ring, ← Real.exp_add]; congr 2; ring

private lemma tendsto_abs_mul_sech_sq_atBot :
    Tendsto (fun x : ℝ ↦ |x| * sech x ^ 2) atBot (𝓝 0) := by
  rw [(funext fun x ↦ by simp [Real.sech_neg] :
    (fun x : ℝ ↦ |x| * sech x ^ 2) = fun x ↦ |-x| * sech (-x) ^ 2)]
  exact tendsto_abs_mul_sech_sq_atTop.comp tendsto_neg_atBot_atTop

private lemma integral_odd_eq_zero_C {f : ℝ → ℂ} (hodd : ∀ x : ℝ, f (-x) = -f x) :
    ∫ x : ℝ, f x = 0 := by
  have h1 := integral_neg_eq_self f volume
  have h2 : ∫ x : ℝ, f (-x) = -∫ x : ℝ, f x := by simp_rw [hodd]; exact integral_neg f
  exact (mul_eq_zero.mp (by linear_combination h2 - h1 : (2 : ℂ) * ∫ x, f x = 0)).resolve_left
    (by norm_num)

/-- Vanishing zero-mode spectral projection of `ϕ^{(1)}(x)`: `⟨ϕ^{(1)}, η₀⟩ = 0`. -/
theorem zeroModeCoeff_phi1LorentzContraction (v : ℝ) :
    zeroModeCoeff (fun x ↦ (phi1LorentzContraction v x : ℂ)) = 0 := by
  rw [zeroModeCoeff_apply]; exact integral_odd_eq_zero_C fun x ↦ by
    rw [phi1LorentzContraction_eq, phi1LorentzContraction_eq, Real.sech_neg,
      etaZero_neg]; push_cast; ring

/-- Exact shape-mode spectral projection `(5.15)`:
`⟨ϕ^{(1)}, η_s⟩ = π / (4 √6) v^2 = lorentzShapeAmplitude v`. -/
theorem shapeModeCoeff_phi1LorentzContraction (v : ℝ) :
    shapeModeCoeff (fun x ↦ (phi1LorentzContraction v x : ℂ)) = (lorentzShapeAmplitude v : ℂ) := by
  have hint3 : Integrable (fun x : ℝ ↦ sech x ^ 3) := by
    simpa [Real.sech_def] using Real.integrable_pow_mul_inv_cosh_pow 0 (by decide : 1 ≤ 3)
  have hint_xt : Integrable (fun x : ℝ ↦ x * Real.tanh x * sech x ^ 3) := by
    refine (by simpa using Real.integrable_abs_pow_mul_inv_cosh_pow 1 (by decide : 1 ≤ 3) :
      Integrable (fun x : ℝ ↦ |x| * (Real.cosh x)⁻¹ ^ 3)).mono' ((continuous_id.mul
      Real.continuous_tanh).mul (Real.continuous_sech.pow 3)).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    dsimp only [Pi.mul_apply, Pi.pow_apply, id_eq]; rw [Real.norm_eq_abs, abs_mul, abs_mul,
      Real.sech_def, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (Real.cosh_pos x).le) 3)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.abs_tanh_le_one x)
      (abs_nonneg x)) (by positivity)).trans_eq (by ring)
  have hlim {l : Filter ℝ} (hl : Tendsto (fun x : ℝ ↦ |x| * sech x ^ 2) l (𝓝 0)) :
      Tendsto (fun y : ℝ ↦ y * sech y ^ 3) l (𝓝 0) := squeeze_zero_norm (fun y ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (Real.sech_nonneg y) 3)]
    exact mul_le_mul_of_nonneg_left (by nlinarith [Real.sech_nonneg y, Real.sech_le_one y])
      (abs_nonneg y)) hl
  have hibp := MeasureTheory.integral_of_hasDerivAt_of_tendsto (fun x ↦
    ((hasDerivAt_id x).mul ((Real.hasDerivAt_sech x).pow 3)).congr_deriv (by
      dsimp only [Pi.pow_apply, id_eq]; simp only [Nat.cast_ofNat, Nat.add_one_sub_one]; ring) :
      ∀ x, HasDerivAt (fun y : ℝ ↦ y * sech y ^ 3)
        (sech x ^ 3 - 3 * (x * Real.tanh x * sech x ^ 3)) x)
    (hint3.sub (hint_xt.const_mul 3)) (hlim tendsto_abs_mul_sech_sq_atBot)
    (hlim tendsto_abs_mul_sech_sq_atTop)
  rw [integral_sub hint3 (hint_xt.const_mul 3), integral_const_mul, sub_zero] at hibp
  have h3 : ∫ x : ℝ, sech x ^ 3 = Real.pi / 2 := by
    have hre := congrArg Complex.re (Real.integral_inv_cosh_cube_mul_cexp 0)
    have hi : Integrable (fun x : ℝ ↦ ((Real.cosh x)⁻¹ ^ 3 : ℂ) *
        Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (x : ℂ))) := by
      simpa using Real.integrable_inv_cosh_pow_mul_cexp (by decide : 1 ≤ 3) 0
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hi, Complex.ofReal_re,
      show Real.pi * ((0 : ℝ) ^ 2 + 1) / (2 * Real.cosh (Real.pi * 0 / 2)) = Real.pi / 2 by
        simp [Real.cosh_zero] ] at hre
    rw [← hre]; exact integral_congr_ae (.of_forall fun x ↦ by
      simp only [Complex.reCLM_apply, Real.sech_def, Complex.ofReal_zero, mul_zero, zero_mul,
        Complex.exp_zero, mul_one]; rw [← Complex.ofReal_pow, Complex.ofReal_re])
  have hfn : (fun x : ℝ ↦ phi1LorentzContraction v x * etaShape x) =
      fun x ↦ (1 / 2 * Real.sqrt (3 / 2) * v ^ 2) * (x * Real.tanh x * sech x ^ 3) :=
    funext fun x ↦ by rw [phi1LorentzContraction_eq, etaShape_eq_tanh_mul_sech]; ring
  have hreal : (∫ x : ℝ, phi1LorentzContraction v x * etaShape x) = lorentzShapeAmplitude v := by
    have h6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsqrt : Real.sqrt (3 / 2) = 3 / Real.sqrt 6 := by rw [eq_div_iff h6,
      ← Real.sqrt_mul (by norm_num), show (3 / 2 : ℝ) * 6 = 3 ^ 2 by norm_num, Real.sqrt_sq
      (by norm_num)]
    rw [hfn, integral_const_mul, show ∫ x : ℝ, x * Real.tanh x * sech x ^ 3 = Real.pi / 6 by
      linarith, lorentzShapeAmplitude_apply, hsqrt]; field_simp [h6]; ring
  rw [shapeModeCoeff_apply, show (fun x : ℝ ↦ (phi1LorentzContraction v x : ℂ) * (etaShape x : ℂ))
      = fun x ↦ Complex.ofRealCLM (phi1LorentzContraction v x * etaShape x) from funext fun _ ↦
        by simp [Complex.ofRealCLM_apply], Complex.ofRealCLM.integral_comp_comm
      (by rw [hfn]; exact hint_xt.const_mul _), Complex.ofRealCLM_apply, hreal]

/-- Exact continuum spectral projection `(5.16)` with corrected `+i` sign:
`∫ x, ϕ^{(1)}(x) * conj(η_q(x)) = +i π q^2 csch(π q / 2) / (4 √((q^2+1)(q^2+4))) v^2 = 2π c_q`. -/
theorem integral_phi1LorentzContraction_mul_conj_etaRad (v q : ℝ) :
    (∫ x : ℝ, (phi1LorentzContraction v x : ℂ) * starRingEnd ℂ (etaRad q x)) =
      (2 * Real.pi : ℂ) * lorentzRadAmplitude v q := by
  let F : ℝ → ℂ := fun x ↦ -((Real.tanh x : ℂ) + Complex.I * (q : ℂ)) *
    ((x : ℂ) * ((sech x ^ 2 : ℝ) : ℂ)) * Complex.exp (-Complex.I * (q : ℂ) * (x : ℂ))
  let G : ℝ → ℂ := fun x ↦ (((2 - q ^ 2 : ℝ) : ℂ) - 3 * ((sech x ^ 2 : ℝ) : ℂ) + 3 * Complex.I *
    (q : ℂ) * (Real.tanh x : ℂ)) * ((x : ℂ) * ((sech x ^ 2 : ℝ) : ℂ)) *
    Complex.exp (-Complex.I * (q : ℂ) * (x : ℂ))
  let H : ℝ → ℂ := fun x ↦ ((Real.tanh x : ℂ) * ((sech x ^ 2 : ℝ) : ℂ) +
    Complex.I * (q : ℂ) * ((sech x ^ 2 : ℝ) : ℂ)) * Complex.exp (-Complex.I * (q : ℂ) * (x : ℂ))
  have hderiv (x : ℝ) : HasDerivAt F (G x - H x) x := by
    have hid : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x :=
      ((hasDerivAt_id x).ofReal_comp).congr_deriv (by simp)
    have hsechC : HasDerivAt (fun y : ℝ ↦ ((sech y ^ 2 : ℝ) : ℂ))
        ((-2 * Real.tanh x * sech x ^ 2 : ℝ) : ℂ) x :=
      (((Real.hasDerivAt_sech x).pow 2).congr_deriv (by ring)).ofReal_comp
    have htanhC : HasDerivAt (fun y : ℝ ↦ (Real.tanh y : ℂ)) ((sech x ^ 2 : ℝ) : ℂ) x :=
      (Real.hasDerivAt_tanh_sech_sq x).ofReal_comp
    have hprod : HasDerivAt (fun y : ℝ ↦ -((Real.tanh y : ℂ) + Complex.I * (q : ℂ)) *
          ((y : ℂ) * ((sech y ^ 2 : ℝ) : ℂ)))
        (-((sech x ^ 2 : ℝ) : ℂ) * ((x : ℂ) * ((sech x ^ 2 : ℝ) : ℂ)) - ((Real.tanh x : ℂ) +
          Complex.I * (q : ℂ)) * (((sech x ^ 2 : ℝ) : ℂ) + (x : ℂ) *
            ((-2 * Real.tanh x * sech x ^ 2 : ℝ) : ℂ))) x :=
      ((htanhC.add_const _).neg.mul (hid.mul hsechC)).congr_deriv
        (by simp only [Pi.neg_apply, Pi.mul_apply]; ring)
    have hexp : HasDerivAt (fun y : ℝ ↦ Complex.exp (-Complex.I * (q : ℂ) * (y : ℂ)))
        ((-Complex.I * (q : ℂ)) * Complex.exp (-Complex.I * (q : ℂ) * (x : ℂ))) x := by
      simpa [mul_comm] using (hid.const_mul (-Complex.I * (q : ℂ))).cexp
    refine (hprod.mul hexp).congr_deriv ?_
    dsimp only [G, H]; simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_ofNat, Complex.ofReal_pow]; ring_nf
    rw [show (Real.tanh x : ℂ) ^ 2 = 1 - (sech x : ℂ) ^ 2 by exact_mod_cast
      (by linarith [Real.one_sub_tanh_sq_eq_sech_sq x] : Real.tanh x ^ 2 = 1 - sech x ^ 2),
      Complex.I_sq]; ring
  have hxp_int : Integrable (fun x : ℝ ↦ |x| * sech x ^ 2) := by
    simpa [Real.sech_def] using Real.integrable_abs_pow_mul_inv_cosh_pow 1 (by decide : 1 ≤ 2)
  have hexp_norm (x : ℝ) : ‖Complex.exp (-Complex.I * (q : ℂ) * (x : ℂ))‖ = 1 := by
    rw [show -Complex.I * (q : ℂ) * (x : ℂ) = ((-(q * x) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hxs_norm (x : ℝ) : ‖(x : ℂ) * ((sech x ^ 2 : ℝ) : ℂ)‖ = |x| * sech x ^ 2 := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg (sech x))]
  have hG_int : Integrable G := by
    have hGc : Continuous G := by
      have := Complex.continuous_ofReal.comp (Real.continuous_sech.pow 2)
      have := Complex.continuous_ofReal.comp Real.continuous_tanh; dsimp only [G]; fun_prop
    refine (hxp_int.const_mul (|2 - q ^ 2| + 3 + 3 * |q|)).mono' hGc.aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    have hs2 : ‖3 * ((sech x ^ 2 : ℝ) : ℂ)‖ ≤ 3 := by
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg _)]
      nlinarith [Real.sech_nonneg x, Real.sech_le_one x]
    have ht : ‖3 * Complex.I * (q : ℂ) * (Real.tanh x : ℂ)‖ ≤ 3 * |q| := by
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (Real.abs_tanh_le_one x) (by positivity)).trans_eq
        (mul_one _)
    have h1 : ‖((2 - q ^ 2 : ℝ) : ℂ)‖ = |2 - q ^ 2| := by rw [Complex.norm_real, Real.norm_eq_abs]
    have hcoeff : ‖(((2 - q ^ 2 : ℝ) : ℂ) - 3 * ((sech x ^ 2 : ℝ) : ℂ) + 3 * Complex.I * (q : ℂ)
        * (Real.tanh x : ℂ))‖ ≤ |2 - q ^ 2| + 3 + 3 * |q| := by
      linarith [norm_add_le (((2 - q ^ 2 : ℝ) : ℂ) - 3 * ((sech x ^ 2 : ℝ) : ℂ))
        (3 * Complex.I * (q : ℂ) * (Real.tanh x : ℂ)),
        norm_sub_le ((2 - q ^ 2 : ℝ) : ℂ) (3 * ((sech x ^ 2 : ℝ) : ℂ))]
    dsimp only [G]; rw [norm_mul, norm_mul, hexp_norm x, mul_one, hxs_norm]
    exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have hHi1 : Integrable (fun x : ℝ ↦ (Real.tanh x : ℂ) * ((sech x ^ 2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((-q : ℝ) : ℂ) * (x : ℂ))) := by
    simpa [Real.sech_def] using
      Real.integrable_tanh_mul_inv_cosh_pow_mul_cexp (by decide : 1 ≤ 2) (-q)
  have hHi2 : Integrable (fun x : ℝ ↦ ((sech x ^ 2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((-q : ℝ) : ℂ) * (x : ℂ))) := by
    simpa [Real.sech_def] using Real.integrable_inv_cosh_pow_mul_cexp (by decide : 1 ≤ 2) (-q)
  have hH_eq : H = fun x : ℝ ↦ (Real.tanh x : ℂ) * ((sech x ^ 2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((-q : ℝ) : ℂ) * (x : ℂ)) + (Complex.I * (q : ℂ)) *
        (((sech x ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((-q : ℝ) : ℂ) * (x : ℂ))) := by
    ext x; dsimp only [H]; rw [show -Complex.I * (q : ℂ) * (x : ℂ) =
      Complex.I * ((-q : ℝ) : ℂ) * (x : ℂ) by push_cast; ring]; ring
  have hF_lim {l : Filter ℝ} (hl : Tendsto (fun x : ℝ ↦ |x| * sech x ^ 2) l (𝓝 0)) :
      Tendsto F l (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (g := fun x ↦ (1 + |q|) * (|x| * sech x ^ 2)) (fun x ↦ ?_)
      (by simpa only [mul_zero] using hl.const_mul (1 + |q|)))
    dsimp only [F]; rw [norm_mul, norm_mul, norm_neg, hexp_norm x, mul_one, hxs_norm]
    refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (by positivity)
    simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul]
    linarith [Real.abs_tanh_le_one x]
  have hGH : ∫ x : ℝ, G x = ∫ x : ℝ, H x := by
    have hH_int : Integrable H := by rw [hH_eq]; exact hHi1.add (hHi2.const_mul _)
    have hibp := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv (hG_int.sub hH_int)
      (hF_lim tendsto_abs_mul_sech_sq_atBot) (hF_lim tendsto_abs_mul_sech_sq_atTop)
    rw [integral_sub hG_int hH_int, sub_zero] at hibp; linear_combination hibp
  have hfac : (fun x : ℝ ↦ (phi1LorentzContraction v x : ℂ) * starRingEnd ℂ (etaRad q x)) =
      fun x : ℝ ↦ ((v ^ 2 / (2 * Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4))) : ℝ) : ℂ) * G x := by
    ext x; rw [← etaRad_neg_eq_conj, phi1LorentzContraction_eq, etaRad_apply,
      show 3 * Real.tanh x ^ 2 - (-q) ^ 2 - 1 = 2 - q ^ 2 - 3 * sech x ^ 2 by
        linarith [Real.one_sub_tanh_sq_eq_sech_sq x],
      show ((-q) ^ 2 + 1) * ((-q) ^ 2 + 4) = (q ^ 2 + 1) * (q ^ 2 + 4) by ring,
      show Complex.I * ((-q : ℝ) : ℂ) * (x : ℂ) = -Complex.I * (q : ℂ) * (x : ℂ) by push_cast; ring]
    dsimp only [G]; simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_one]; ring
  rw [hfac, integral_const_mul, hGH]; rcases eq_or_ne q 0 with rfl | hq
  · rw [integral_odd_eq_zero_C (fun x ↦ by dsimp only [H]; simp [Real.tanh_neg, Real.sech_neg]),
      mul_zero, lorentzRadAmplitude_zero, mul_zero]
  · have hI2 : (∫ x : ℝ, ((sech x ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((-q : ℝ) : ℂ) *
        (x : ℂ))) = ((Real.pi * (-q) / Real.sinh (Real.pi * (-q) / 2) : ℝ) : ℂ) := by
      simpa [Real.sech_def] using Real.integral_inv_cosh_sq_mul_cexp (neg_ne_zero.mpr hq)
    have hIt : (∫ x : ℝ, (Real.tanh x : ℂ) * ((sech x ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I *
        ((-q : ℝ) : ℂ) * (x : ℂ))) = (Complex.I * ((-q : ℝ) : ℂ) / 2) *
        ((Real.pi * (-q) / Real.sinh (Real.pi * (-q) / 2) : ℝ) : ℂ) := by
      rw [show (∫ x : ℝ, (Real.tanh x : ℂ) * ((sech x ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I *
          ((-q : ℝ) : ℂ) * (x : ℂ))) = (Complex.I * ((-q : ℝ) : ℂ) / (2 : ℕ)) * ∫ x : ℝ,
          ((sech x ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((-q : ℝ) : ℂ) * (x : ℂ)) by
        simpa [Real.sech_def] using
          Real.integral_tanh_mul_inv_cosh_pow_mul_cexp (n := 2) (by decide) (-q), hI2]; norm_num
    rw [hH_eq, integral_add hHi1 (hHi2.const_mul _), integral_const_mul, hIt, hI2,
      lorentzRadAmplitude_apply, show Real.sinh (Real.pi * (-q) / 2) = -Real.sinh (Real.pi * q / 2)
      by rw [show Real.pi * (-q) / 2 = -(Real.pi * q / 2) by ring, Real.sinh_neg] ]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    field_simp [Complex.ofReal_ne_zero.mpr (sinh_pi_div_two_ne_zero hq),
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity :
        0 < (q ^ 2 + 1) * (q ^ 2 + 4))).ne']; ring

theorem radModeCoeff_phi1LorentzContraction (v q : ℝ) :
    radModeCoeff (fun x ↦ (phi1LorentzContraction v x : ℂ)) q = lorentzRadAmplitude v q := by
  rw [radModeCoeff_apply, integral_phi1LorentzContraction_mul_conj_etaRad]
  field_simp [(by exact_mod_cast (by positivity : 2 * Real.pi ≠ 0) : (2 * Real.pi : ℂ) ≠ 0)]

/-- Counterexample showing the literal `-i` sign in `(5.16)` disagrees with the exact integral
at `v = 1, q = 1`. -/
theorem integral_phi1LorentzContraction_mul_conj_etaRad_literal_ne :
    (∫ x : ℝ, (phi1LorentzContraction 1 x : ℂ) * starRingEnd ℂ (etaRad 1 x)) ≠
      (2 * Real.pi : ℂ) * lorentzRadAmplitudeLiteral 1 1 := by
  rw [integral_phi1LorentzContraction_mul_conj_etaRad, lorentzRadAmplitudeLiteral_apply]; intro h
  exact lorentzRadAmplitude_one_one_ne_zero ((mul_eq_zero.mp (by linear_combination h :
    (4 * Real.pi : ℂ) * lorentzRadAmplitude 1 1 = 0)).resolve_left
    (by exact_mod_cast (by positivity : 4 * Real.pi ≠ 0)))

private lemma iteratedDeriv_x_mul_sech_sq : ∀ n : ℕ, ∃ P Q : Polynomial ℝ, ∀ x : ℝ,
    iteratedDeriv n (fun y : ℝ ↦ y * sech y ^ 2) x =
      sech x ^ 2 * (x * P.eval (Real.tanh x) + Q.eval (Real.tanh x))
  | 0 => ⟨1, 0, fun x ↦ by simp; ring⟩
  | n + 1 => by
    rcases iteratedDeriv_x_mul_sech_sq n with ⟨P, Q, hPQ⟩
    refine ⟨-2 * Polynomial.X * P + (1 - Polynomial.X ^ 2) * P.derivative,
      P - 2 * Polynomial.X * Q + (1 - Polynomial.X ^ 2) * Q.derivative, fun x ↦ ?_⟩
    rw [iteratedDeriv_succ, funext hPQ]
    have ht : HasDerivAt Real.tanh (sech x ^ 2) x := Real.hasDerivAt_tanh_sech_sq x
    have hsech2 : HasDerivAt (fun y : ℝ ↦ sech y ^ 2) (-2 * Real.tanh x * sech x ^ 2) x :=
      ((Real.hasDerivAt_sech x).pow 2).congr_deriv (by ring)
    have hP : HasDerivAt (fun y : ℝ ↦ y * P.eval (Real.tanh y))
        (P.eval (Real.tanh x) + x * (P.derivative.eval (Real.tanh x) * sech x ^ 2)) x :=
      ((hasDerivAt_id x).mul ((P.hasDerivAt (Real.tanh x)).scomp x ht)).congr_deriv
        (by dsimp only [Function.comp_def, id]; rw [smul_eq_mul]; ring)
    have hQ : HasDerivAt (fun y : ℝ ↦ Q.eval (Real.tanh y))
        (Q.derivative.eval (Real.tanh x) * sech x ^ 2) x :=
      ((Q.hasDerivAt (Real.tanh x)).scomp x ht).congr_deriv (by rw [smul_eq_mul, mul_comm])
    rw [(hsech2.fun_mul (hP.fun_add hQ)).deriv]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_neg,
      Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_pow]
    linear_combination -sech x ^ 2 *
      (x * P.derivative.eval (Real.tanh x) + Q.derivative.eval (Real.tanh x)) *
        Real.one_sub_tanh_sq_eq_sech_sq x

/-- `SchwartzMap ℝ ℝ` realization of `x * sech(x)^2`. -/
noncomputable def xSechSqSchwartz : SchwartzMap ℝ ℝ where
  toFun := fun x ↦ x * sech x ^ 2
  smooth' := contDiff_id.mul (Real.contDiff_sech.pow 2)
  decay' k n := by
    rcases iteratedDeriv_x_mul_sech_sq n with ⟨P, Q, hPQ⟩
    obtain ⟨xP, _, hxP⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
      ⟨0, by norm_num⟩ (Continuous.abs P.continuous).continuousOn
    obtain ⟨xQ, _, hxQ⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
      ⟨0, by norm_num⟩ (Continuous.abs Q.continuous).continuousOn
    refine ⟨2 * (((k + 1).factorial : ℝ) * |P.eval xP| + (k.factorial : ℝ) * |Q.eval xQ|),
      fun x ↦ ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hPQ x, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (sq_nonneg (sech x))]
    have hpow (m : ℕ) : |x| ^ m * sech x ^ 2 ≤ 2 * (m.factorial : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left ((by nlinarith [Real.sech_nonneg x, Real.sech_le_one x] :
        sech x ^ 2 ≤ sech x).trans (Real.sech_le_two_mul_exp_neg_abs x))
        (pow_nonneg (abs_nonneg x) m)
      nlinarith [abs_mul_exp_neg_abs_le m x]
    have hlin : |x * P.eval (Real.tanh x) + Q.eval (Real.tanh x)| ≤
        |x| * |P.eval xP| + |Q.eval xQ| := (abs_add_le _ _).trans (add_le_add
      ((abs_mul x (P.eval (Real.tanh x))).symm ▸ mul_le_mul_of_nonneg_left
        (hxP (abs_le.mp (Real.abs_tanh_le_one x))) (abs_nonneg x))
      (hxQ (abs_le.mp (Real.abs_tanh_le_one x))))
    calc |x| ^ k * (sech x ^ 2 * |x * P.eval (Real.tanh x) + Q.eval (Real.tanh x)|)
        ≤ |x| ^ k * (sech x ^ 2 * (|x| * |P.eval xP| + |Q.eval xQ|)) := by gcongr
      _ = (|x| ^ (k + 1) * sech x ^ 2) * |P.eval xP| + (|x| ^ k * sech x ^ 2) * |Q.eval xQ| := by
          rw [pow_succ]; ring
      _ ≤ (2 * ((k + 1).factorial : ℝ)) * |P.eval xP| + (2 * (k.factorial : ℝ)) * |Q.eval xQ| :=
          add_le_add (mul_le_mul_of_nonneg_right (hpow (k + 1)) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (hpow k) (abs_nonneg _))
      _ = _ := by ring
theorem xSechSqSchwartz_def : (xSechSqSchwartz : ℝ → ℝ) = fun x ↦ x * sech x ^ 2 := by rfl
@[simp] theorem xSechSqSchwartz_apply (x : ℝ) : xSechSqSchwartz x = x * sech x ^ 2 := by rfl

/-- `SchwartzMap ℝ ℂ` realization of the `O(v^2)` Lorentz contraction `ϕ^{(1)}(x)`. -/
noncomputable def phi1Schwartz (v : ℝ) : SchwartzMap ℝ ℂ :=
  ((1 / 2 * v ^ 2 : ℝ) : ℂ) • xSechSqSchwartz.postcompCLM Complex.ofRealCLM
theorem phi1Schwartz_def : phi1Schwartz = fun v ↦
    ((1 / 2 * v ^ 2 : ℝ) : ℂ) • xSechSqSchwartz.postcompCLM Complex.ofRealCLM := by rfl
@[simp] theorem phi1Schwartz_apply (v x : ℝ) :
    phi1Schwartz v x = (phi1LorentzContraction v x : ℂ) := by
  rw [phi1Schwartz_def, smul_apply, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
    smul_eq_mul, xSechSqSchwartz_apply, phi1LorentzContraction_eq]; push_cast; ring

/-- Spectral completeness expansion `(5.17)` for the `O(v^2)` Lorentz contraction `ϕ^{(1)}(x)`:
`ϕ^{(1)}(x) = c_s η_s(x) + ∫ dq c_q η_q(x)` with corrected `+` sign on the continuum integral. -/
theorem phi1LorentzContraction_spectral_expansion (v x : ℝ) :
    (phi1LorentzContraction v x : ℂ) =
      (lorentzShapeAmplitude v : ℂ) * (etaShape x : ℂ) +
      ∫ q : ℝ, lorentzRadAmplitude v q * etaRad q x := by
  have hexp := schwartz_spectral_expansion (phi1Schwartz v) x
  have hfn : (phi1Schwartz v : ℝ → ℂ) = fun y ↦ (phi1LorentzContraction v y : ℂ) :=
    funext (phi1Schwartz_apply v)
  rw [phi1Schwartz_apply, hfn, zeroModeCoeff_phi1LorentzContraction,
    shapeModeCoeff_phi1LorentzContraction, zero_mul, zero_add, radiationField_apply] at hexp
  simpa only [radModeCoeff_phi1LorentzContraction] using hexp

/-- Counterexample showing the literal `-` sign in `(5.17)` disagrees with `ϕ^{(1)}(x)` at
`v = 1, x = 1`. -/
theorem phi1LorentzContraction_spectral_expansion_literal_ne :
    (phi1LorentzContraction 1 1 : ℂ) ≠ (lorentzShapeAmplitude 1 : ℂ) * (etaShape 1 : ℂ) +
      ∫ q : ℝ, lorentzRadAmplitudeLiteral 1 q * etaRad q 1 := by
  intro h; have hexp := phi1LorentzContraction_spectral_expansion 1 1
  rw [show (∫ q : ℝ, lorentzRadAmplitudeLiteral 1 q * etaRad q 1) =
    -∫ q : ℝ, lorentzRadAmplitude 1 q * etaRad q 1 by
      simp_rw [lorentzRadAmplitudeLiteral_apply, neg_mul]; exact integral_neg _] at h
  have hre : phi1LorentzContraction 1 1 - lorentzShapeAmplitude 1 * etaShape 1 = 0 := by
    exact_mod_cast congrArg Complex.re (by linear_combination (h + hexp) / 2 :
      (phi1LorentzContraction 1 1 : ℂ) - (lorentzShapeAmplitude 1 : ℂ) * (etaShape 1 : ℂ) = 0)
  rw [phi1LorentzContraction_eq, lorentzShapeAmplitude_apply, etaShape_apply] at hre
  have h6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hcoeff : Real.pi / (4 * Real.sqrt 6) * Real.sqrt (3 / 2) = Real.pi / 8 := by
    rw [show Real.pi / (4 * Real.sqrt 6) * Real.sqrt (3 / 2) = Real.pi * (Real.sqrt (3 / 2) *
      Real.sqrt 6) / (4 * Real.sqrt 6 ^ 2) by field_simp [h6], show Real.sqrt (3 / 2) *
      Real.sqrt 6 = 3 by rw [← Real.sqrt_mul (by norm_num), show (3 / 2 : ℝ) * 6 = 3 ^ 2 by
      norm_num, Real.sqrt_sq (by norm_num)], Real.sq_sqrt (by norm_num)]; ring
  have hsinh : Real.pi / 8 * Real.sinh 1 = 1 / 2 := by
    linarith [(mul_eq_zero.mp (by linear_combination hre + Real.sinh 1 * sech 1 ^ 2 * hcoeff :
      (1 / 2 - Real.pi / 8 * Real.sinh 1) * sech 1 ^ 2 = 0)).resolve_right
      (pow_ne_zero 2 (Real.sech_pos 1).ne')]
  have hsh_lt : Real.sinh 1 < 1.2 := by
    have : 1 / 2.72 < Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num))
    rw [Real.sinh_eq]; linarith [Real.exp_one_lt_d9]
  nlinarith [Real.pi_pos, Real.pi_lt_d2, Real.sinh_pos_iff.mpr one_pos]

/-! ## Section 5: Rice Relativistic Ansatz `(5.18)` and `O(A_q^3)` Momentum Transfer -/

/-- Rice two-collective-coordinate relativistic ansatz `(5.18)`:
`ϕ(x, t) = ϕ_K((x - a(t)) / δ(t))`. -/
noncomputable def riceKinkAnsatz (a δ : ℝ → ℝ) (x t : ℝ) : ℝ := kink ((x - a t) / δ t)
theorem riceKinkAnsatz_def : riceKinkAnsatz = fun a δ x t ↦ kink ((x - a t) / δ t) := by rfl
@[simp] theorem riceKinkAnsatz_apply (a δ : ℝ → ℝ) (x t : ℝ) :
    riceKinkAnsatz a δ x t = kink ((x - a t) / δ t) := by rfl

/-- Specializing `riceKinkAnsatz` to `a(t) = v * t` and `δ(t) = √(1 - v^2)` recovers
`boostedKink v x t`. -/
theorem riceKinkAnsatz_boostedKink (v x t : ℝ) :
    riceKinkAnsatz (fun s ↦ v * s) (fun _ ↦ Real.sqrt (1 - v ^ 2)) x t = boostedKink v x t := by rfl

theorem isPhi4Solution_riceKinkAnsatz_boosted {v : ℝ} (hv : |v| < 1) :
    IsPhi4Solution (riceKinkAnsatz (fun s ↦ v * s) (fun _ ↦ Real.sqrt (1 - v ^ 2))) :=
  isPhi4Solution_boostedKink hv

/-- The regular coupling kernel `f_a^{reg}(q₁, q₂)` vanishes on the diagonal `q₁ = q₂` of
`{q₀, -q₀} × {q₀, -q₀}` (while on the anti-diagonal `q₁ = -q₂` it equals its continuous limit
`6 i q₁ (q₁^2 + 2) / ((q₁^2 + 1)(q₁^2 + 4))`). -/
theorem couplingFAReg_monochromatic_diag_zero (q₀ : ℝ) :
    ∀ q₁ ∈ ({q₀, -q₀} : Set ℝ), couplingFAReg q₁ q₁ = 0 :=
  fun q₁ _ ↦ couplingFAReg_diag q₁

/-- Radiation-mode momentum contribution to `(5.11)` on a discrete symmetric grid with
regular kernel `κ` (allowing either `couplingFAReg` or any smooth anti-diagonal limit). -/
noncomputable def monochromaticRadMomentum {N : ℕ} (κ : ℝ → ℝ → ℂ) (q w : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) (cq cqDot : Fin N → ℂ) : ℂ :=
  (∑ i, ∑ j, (w i : ℂ) * (w j : ℂ) * κ (q i) (q j) * cqDot i * cq j) +
    ∑ i, (w i : ℂ) * couplingFADeltaCoeff (q i) * cqDot (σ i) * cq i
theorem monochromaticRadMomentum_def {N : ℕ} : monochromaticRadMomentum (N := N) = fun κ q w σ cq
    cqDot ↦ (∑ i, ∑ j, (w i : ℂ) * (w j : ℂ) * κ (q i) (q j) * cqDot i * cq j) + ∑ i, (w i : ℂ) *
      couplingFADeltaCoeff (q i) * cqDot (σ i) * cq i := by rfl
@[simp] theorem monochromaticRadMomentum_apply {N : ℕ} (κ : ℝ → ℝ → ℂ) (q w : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) (cq cqDot : Fin N → ℂ) : monochromaticRadMomentum κ q w σ cq cqDot =
    (∑ i, ∑ j, (w i : ℂ) * (w j : ℂ) * κ (q i) (q j) * cqDot i * cq j) + ∑ i, (w i : ℂ) *
      couplingFADeltaCoeff (q i) * cqDot (σ i) * cq i := by rfl

private lemma mono_rad_vals {A q₀ : ℝ} (hq₀ : q₀ ≠ 0) (s : ℝ) :
    monochromaticRadMode A q₀ s q₀ = (A : ℂ) * Complex.exp (Complex.I * (omegaRad q₀ : ℂ) *
        (s : ℂ)) ∧ monochromaticRadMode A q₀ s (-q₀) = (A : ℂ) * Complex.exp (-(Complex.I *
        (omegaRad q₀ : ℂ) * (s : ℂ))) ∧ deriv (fun r ↦ monochromaticRadMode A q₀ r q₀) s =
        Complex.I * (omegaRad q₀ : ℂ) * (A : ℂ) * Complex.exp (Complex.I * (omegaRad q₀ : ℂ) *
        (s : ℂ)) ∧ deriv (fun r ↦ monochromaticRadMode A q₀ r (-q₀)) s = -(Complex.I *
        (omegaRad q₀ : ℂ) * (A : ℂ)) * Complex.exp (-(Complex.I * (omegaRad q₀ : ℂ) * (s : ℂ))) ∧
      deriv (deriv (fun r ↦ monochromaticRadMode A q₀ r q₀)) s = -(omegaRad q₀ ^ 2 : ℂ) *
        monochromaticRadMode A q₀ s q₀ ∧ deriv (deriv (fun r ↦ monochromaticRadMode A q₀ r (-q₀)))
        s = -(omegaRad q₀ ^ 2 : ℂ) * monochromaticRadMode A q₀ s (-q₀) := by
  have hc0 (r) : monochromaticRadMode A q₀ r q₀ = (A : ℂ) * Complex.exp (Complex.I *
      (omegaRad q₀ : ℂ) * (r : ℂ)) := by simp [monochromaticRadMode_apply]
  have hc1 (r) : monochromaticRadMode A q₀ r (-q₀) = (A : ℂ) * Complex.exp (-(Complex.I *
      (omegaRad q₀ : ℂ) * (r : ℂ))) := by
    simp [monochromaticRadMode_apply, show -q₀ ≠ q₀ from fun h ↦ hq₀ (by linarith)]
  have hd1 : HasDerivAt (fun r : ℝ ↦ Complex.I * (omegaRad q₀ : ℂ) * (r : ℂ))
      (Complex.I * (omegaRad q₀ : ℂ)) s := by
    simpa using ((hasDerivAt_id s).ofReal_comp).const_mul (Complex.I * (omegaRad q₀ : ℂ))
  have hdd1 := secondDeriv_monochromaticRadMode_ode A q₀ s (-q₀); rw [omegaRad_neg] at hdd1
  refine ⟨hc0 s, hc1 s, ?_, ?_, by rw [eq_neg_of_add_eq_zero_left
    (secondDeriv_monochromaticRadMode_ode A q₀ s q₀), neg_mul],
    by rw [eq_neg_of_add_eq_zero_left hdd1, neg_mul]⟩
  · rw [funext hc0]; exact ((hd1.cexp.const_mul (A : ℂ)).congr_deriv (by ring)).deriv
  · rw [funext hc1]; exact ((hd1.fun_neg.cexp.const_mul (A : ℂ)).congr_deriv (by ring)).deriv

/-- Exact `O(A_q^2)` monochromatic momentum cancellation in `(5.11)`: for any diagonal-vanishing
kernel `κ` (including `couplingFAReg`), the total radiation momentum of `monochromaticRadMode A q₀`
is constant in `t` (with the `δ`-part equal to `-4 π ω_{q₀} q₀ A^2`), so its time derivative
vanishes identically. -/
theorem monochromaticRadMomentum_const_of_diag_zero {A q₀ : ℝ} (hq₀ : q₀ ≠ 0)
    (κ : ℝ → ℝ → ℂ) (hκ : κ q₀ q₀ = 0 ∧ κ (-q₀) (-q₀) = 0) (t : ℝ) :
    let q : Fin 2 → ℝ := ![q₀, -q₀]
    let cq : Fin 2 → ℝ → ℂ := fun i s ↦ monochromaticRadMode A q₀ s (q i)
    let mom : ℝ → ℂ := fun s ↦ monochromaticRadMomentum κ q ![1, 1] (Equiv.swap 0 1)
      (fun i ↦ cq i s) (fun i ↦ deriv (cq i) s)
    mom t = ((-4 * Real.pi * omegaRad q₀ * q₀ * A ^ 2 : ℝ) : ℂ) +
      (κ q₀ (-q₀) - κ (-q₀) q₀) * (Complex.I * (omegaRad q₀ : ℂ) * (A : ℂ) ^ 2) ∧
      deriv mom t = 0 := by
  intro q cq mom
  have hmom_const (s : ℝ) : mom s = ((-4 * Real.pi * omegaRad q₀ * q₀ * A ^ 2 : ℝ) : ℂ) +
      (κ q₀ (-q₀) - κ (-q₀) q₀) * (Complex.I * (omegaRad q₀ : ℂ) * (A : ℂ) ^ 2) := by
    obtain ⟨hc0, hc1, hd0, hd1, _, _⟩ := mono_rad_vals (A := A) hq₀ s
    dsimp only [mom, cq, q]; simp only [monochromaticRadMomentum_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Complex.ofReal_one, one_mul, couplingFADeltaCoeff_apply, hκ.1, hκ.2, zero_mul, zero_add,
      add_zero]
    rw [hc0, hc1, hd0, hd1, Complex.exp_neg]; field_simp [Complex.exp_ne_zero _]
    push_cast; ring_nf; simp only [Complex.I_sq]; ring
  exact ⟨hmom_const t, by rw [funext hmom_const, deriv_const]⟩

/-- Specialization of `monochromaticRadMomentum_const_of_diag_zero` to `couplingFAReg`:
the total `f_a` radiation momentum equals the constant
`-(4 π + 12 (q₀^2 + 2) / ((q₀^2 + 1)(q₀^2 + 4))) ω_{q₀} q₀ A^2` (combining the `δ`-part and the
nonzero regular anti-diagonal limit at `(q₀, -q₀)` and `(-q₀, q₀)`) with zero time derivative. -/
theorem monochromaticRadMomentum_couplingFAReg_eq {A q₀ : ℝ} (hq₀ : q₀ ≠ 0) (t : ℝ) :
    let q : Fin 2 → ℝ := ![q₀, -q₀]
    let cq : Fin 2 → ℝ → ℂ := fun i s ↦ monochromaticRadMode A q₀ s (q i)
    let mom : ℝ → ℂ := fun s ↦ monochromaticRadMomentum couplingFAReg q ![1, 1] (Equiv.swap 0 1)
      (fun i ↦ cq i s) (fun i ↦ deriv (cq i) s)
    mom t = ((-4 * Real.pi * omegaRad q₀ * q₀ * A ^ 2 -
      12 * omegaRad q₀ * q₀ * (q₀ ^ 2 + 2) * A ^ 2 / ((q₀ ^ 2 + 1) * (q₀ ^ 2 + 4)) : ℝ) : ℂ) ∧
      deriv mom t = 0 := by
  obtain ⟨hmom, hderiv⟩ := monochromaticRadMomentum_const_of_diag_zero (A := A) hq₀ couplingFAReg
    ⟨couplingFAReg_diag q₀, couplingFAReg_diag (-q₀)⟩ t
  refine ⟨?_, hderiv⟩
  rw [hmom, couplingFAReg_swap q₀ (-q₀), couplingFAReg_neg_self q₀]
  have hden : (((q₀ ^ 2 + 1) * (q₀ ^ 2 + 4) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat]
  field_simp [hden]; ring_nf; simp only [Complex.I_sq]; ring

/-- At `a = 0` (`a' = 0`, `a'' = 0`), the zero-mode Euler–Lagrange residual `(5.11)` for
monochromatic radiation reduces purely to the `O(A_q^3)` `f_{as}` forcing term
`2 A f_{as}(q₀) (c_s'' + ω_{q₀}^2 c_s) cos(ω_{q₀} t)`. -/
theorem monochromatic_transZeroELResidual_eq {A q₀ : ℝ} (hq₀ : q₀ ≠ 0) (cs csDot csDdot t : ℝ) :
    let q : Fin 2 → ℝ := ![q₀, -q₀]
    let cq : Fin 2 → ℝ → ℂ := fun i s ↦ monochromaticRadMode A q₀ s (q i)
    transZeroELResidual 0 0 cs csDot csDdot (fun i ↦ cq i t) (fun i ↦ deriv (cq i) t)
        (fun i ↦ deriv (deriv (cq i)) t) q ![1, 1] (Equiv.swap 0 1) =
      ((2 * A * couplingFAS q₀ * (csDdot + omegaRad q₀ ^ 2 * cs) *
        Real.cos (omegaRad q₀ * t) : ℝ) : ℂ) := by
  intro q cq; obtain ⟨hc0, hc1, hd0, hd1, hdd0, hdd1⟩ := mono_rad_vals (A := A) hq₀ t
  have hcos : (Real.cos (omegaRad q₀ * t) : ℂ) = (Complex.exp (Complex.I * (omegaRad q₀ : ℂ) *
      (t : ℂ)) + (Complex.exp (Complex.I * (omegaRad q₀ : ℂ) * (t : ℂ)))⁻¹) / 2 := by
    rw [← Complex.exp_neg, show Complex.I * (omegaRad q₀ : ℂ) * (t : ℂ) = ((omegaRad q₀ * t : ℝ) :
        ℂ) * Complex.I by push_cast; ring, show -(((omegaRad q₀ * t : ℝ) : ℂ) * Complex.I) =
        ((-(omegaRad q₀ * t) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
      Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  dsimp only [cq, q]; simp only [transZeroELResidual_apply, Complex.ofReal_zero, mul_zero, zero_mul,
    add_zero, zero_add, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Equiv.swap_apply_left, Equiv.swap_apply_right, Complex.ofReal_one, one_mul, couplingFAReg_diag,
    couplingFAS_neg, couplingFADeltaCoeff_apply]
  rw [hdd0, hdd1, hc0, hc1, hd0, hd1, Complex.exp_neg]
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_ofNat]
  rw [hcos]; field_simp [Complex.exp_ne_zero _]; ring_nf
  rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring, Complex.I_sq]; ring

/-- Strict spectral separation `ω_s = √3 < 2 ≤ ω_{q₀}` for all `q₀ ∈ ℝ`, preventing secular
zero-mode resonance in the `O(A_q^3)` `f_{as}` forcing term. -/
theorem omegaShape_lt_omegaRad (q₀ : ℝ) : omegaShape < omegaRad q₀ :=
  lt_of_lt_of_le (by rw [omegaShape_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
                     exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)) (two_le_omegaRad q₀)

/-- Explicit `O(A_q^3)` oscillatory zero-mode displacement solving `(4 / 3) a''(t) + F_{as}(t) = 0`
for monochromatic illumination with `c_s = shapeExcitationApprox A q₀`. -/
noncomputable def monochromaticZeroOscillation (A q₀ t : ℝ) : ℝ :=
  let K := A ^ 2 * omegaExcitation q₀; let w2 := omegaRad q₀ ^ 2; let ws2 := omegaShape ^ 2
  let d₀ := 2 * A ^ 2 * couplingFSQ q₀ (-q₀) + (w2 - ws2) * (K / ws2)
  let d₂ := 2 * A ^ 2 * couplingFSQ q₀ q₀ +
    (w2 - ws2) * (K * sech (Real.pi * q₀) / (ws2 - 4 * w2))
  let d_s := (w2 - ws2) * (K * (4 * w2 - (sech (Real.pi * q₀) + 1) * ws2) /
    (ws2 * (ws2 - 4 * w2)))
  (3 / 2 * A * couplingFAS q₀) * ((d₀ + d₂ / 2) / w2 * Real.cos (omegaRad q₀ * t) +
    (d_s / 2) / (omegaRad q₀ + omegaShape) ^ 2 * Real.cos ((omegaRad q₀ + omegaShape) * t) +
    (d_s / 2) / (omegaRad q₀ - omegaShape) ^ 2 * Real.cos ((omegaRad q₀ - omegaShape) * t) +
    (d₂ / 2) / (3 * omegaRad q₀) ^ 2 * Real.cos (3 * omegaRad q₀ * t))
theorem monochromaticZeroOscillation_def :
    monochromaticZeroOscillation = fun A q₀ t ↦
      let K := A ^ 2 * omegaExcitation q₀
      let w2 := omegaRad q₀ ^ 2
      let ws2 := omegaShape ^ 2
      let d₀ := 2 * A ^ 2 * couplingFSQ q₀ (-q₀) + (w2 - ws2) * (K / ws2)
      let d₂ := 2 * A ^ 2 * couplingFSQ q₀ q₀ +
        (w2 - ws2) * (K * sech (Real.pi * q₀) / (ws2 - 4 * w2))
      let d_s := (w2 - ws2) * (K * (4 * w2 - (sech (Real.pi * q₀) + 1) * ws2) /
        (ws2 * (ws2 - 4 * w2)))
      (3 / 2 * A * couplingFAS q₀) * ((d₀ + d₂ / 2) / w2 * Real.cos (omegaRad q₀ * t) +
        (d_s / 2) / (omegaRad q₀ + omegaShape) ^ 2 * Real.cos ((omegaRad q₀ + omegaShape) * t) +
        (d_s / 2) / (omegaRad q₀ - omegaShape) ^ 2 * Real.cos ((omegaRad q₀ - omegaShape) * t) +
        (d₂ / 2) / (3 * omegaRad q₀) ^ 2 * Real.cos (3 * omegaRad q₀ * t)) := by rfl
@[simp] theorem monochromaticZeroOscillation_apply (A q₀ t : ℝ) :
    monochromaticZeroOscillation A q₀ t =
      let K := A ^ 2 * omegaExcitation q₀
      let w2 := omegaRad q₀ ^ 2
      let ws2 := omegaShape ^ 2
      let d₀ := 2 * A ^ 2 * couplingFSQ q₀ (-q₀) + (w2 - ws2) * (K / ws2)
      let d₂ := 2 * A ^ 2 * couplingFSQ q₀ q₀ +
        (w2 - ws2) * (K * sech (Real.pi * q₀) / (ws2 - 4 * w2))
      let d_s := (w2 - ws2) * (K * (4 * w2 - (sech (Real.pi * q₀) + 1) * ws2) /
        (ws2 * (ws2 - 4 * w2)))
      (3 / 2 * A * couplingFAS q₀) * ((d₀ + d₂ / 2) / w2 * Real.cos (omegaRad q₀ * t) +
        (d_s / 2) / (omegaRad q₀ + omegaShape) ^ 2 * Real.cos ((omegaRad q₀ + omegaShape) * t) +
        (d_s / 2) / (omegaRad q₀ - omegaShape) ^ 2 * Real.cos ((omegaRad q₀ - omegaShape) * t) +
        (d₂ / 2) / (3 * omegaRad q₀) ^ 2 * Real.cos (3 * omegaRad q₀ * t)) := by rfl

private lemma abs_four_cos_sum_le (a₁ a₂ a₃ a₄ θ₁ θ₂ θ₃ θ₄ : ℝ) :
    |a₁ * Real.cos θ₁ + a₂ * Real.cos θ₂ + a₃ * Real.cos θ₃ + a₄ * Real.cos θ₄| ≤
      |a₁| + |a₂| + |a₃| + |a₄| := by
  have ht (u θ : ℝ) : |u * Real.cos θ| ≤ |u| :=
    (abs_mul _ _).trans_le (mul_le_of_le_one_right (abs_nonneg u) (Real.abs_cos_le_one θ))
  linarith [abs_add_le (a₁ * Real.cos θ₁ + a₂ * Real.cos θ₂ + a₃ * Real.cos θ₃) (a₄ * Real.cos θ₄),
    abs_add_le (a₁ * Real.cos θ₁ + a₂ * Real.cos θ₂) (a₃ * Real.cos θ₃),
    abs_add_le (a₁ * Real.cos θ₁) (a₂ * Real.cos θ₂), ht a₁ θ₁, ht a₂ θ₂, ht a₃ θ₃, ht a₄ θ₄]

private lemma deriv2_four_cos (p a₁ a₂ a₃ a₄ w₁ w₂ w₃ w₄ t : ℝ) :
    deriv (deriv (fun s ↦ p * (a₁ * Real.cos (w₁ * s) + a₂ * Real.cos (w₂ * s) +
      a₃ * Real.cos (w₃ * s) + a₄ * Real.cos (w₄ * s)))) t =
    -p * (a₁ * w₁ ^ 2 * Real.cos (w₁ * t) + a₂ * w₂ ^ 2 * Real.cos (w₂ * t) +
      a₃ * w₃ ^ 2 * Real.cos (w₃ * t) + a₄ * w₄ ^ 2 * Real.cos (w₄ * t)) := by
  have hc (α w s : ℝ) : HasDerivAt (fun r ↦ α * Real.cos (w * r)) (-α * w * Real.sin (w * s)) s :=
    (((Real.hasDerivAt_cos (w * s)).scomp s ((hasDerivAt_id s).const_mul w)).const_mul
      α).congr_deriv (by ring)
  have hs (β w s : ℝ) : HasDerivAt (fun r ↦ β * Real.sin (w * r)) (β * w * Real.cos (w * s)) s :=
    (((Real.hasDerivAt_sin (w * s)).scomp s ((hasDerivAt_id s).const_mul w)).const_mul
      β).congr_deriv (by ring)
  have hd (s : ℝ) : deriv (fun r ↦ p * (a₁ * Real.cos (w₁ * r) + a₂ * Real.cos (w₂ * r) +
      a₃ * Real.cos (w₃ * r) + a₄ * Real.cos (w₄ * r))) s = -(p * a₁ * w₁) * Real.sin (w₁ * s) -
      (p * a₂ * w₂) * Real.sin (w₂ * s) - (p * a₃ * w₃) * Real.sin (w₃ * s) -
      (p * a₄ * w₄) * Real.sin (w₄ * s) := (((((hc _ _ s).fun_add (hc _ _ s)).fun_add
      (hc _ _ s)).fun_add (hc _ _ s)).const_mul p).congr_deriv (by ring) |>.deriv
  rw [funext hd]; exact (((((hs _ _ t).fun_sub (hs _ _ t)).fun_sub (hs _ _ t)).fun_sub
    (hs _ _ t)).congr_deriv (by ring)).deriv

/-- Exact trigonometric decomposition of the `O(A_q^3)` `f_{as}` forcing term in `(5.11)` when
`c_s = shapeExcitationApprox A q₀`: every frequency (`ω_{q₀}`, `ω_{q₀} ± ω_s`, `3 ω_{q₀}`) is
strictly positive. -/
theorem monochromatic_fas_forcing_expansion (A q₀ t : ℝ) :
    let K := A ^ 2 * omegaExcitation q₀; let Δ := omegaRad q₀ ^ 2 - omegaShape ^ 2
    let d₀ := 2 * A ^ 2 * couplingFSQ q₀ (-q₀) + Δ * (K / omegaShape ^ 2)
    let d₂ := 2 * A ^ 2 * couplingFSQ q₀ q₀ +
      Δ * (K * sech (Real.pi * q₀) / (omegaShape ^ 2 - 4 * omegaRad q₀ ^ 2))
    let d_s := Δ * (K * (4 * omegaRad q₀ ^ 2 - (sech (Real.pi * q₀) + 1) * omegaShape ^ 2) /
      (omegaShape ^ 2 * (omegaShape ^ 2 - 4 * omegaRad q₀ ^ 2)))
    2 * A * couplingFAS q₀ * (deriv (deriv (shapeExcitationApprox A q₀)) t +
        omegaRad q₀ ^ 2 * shapeExcitationApprox A q₀ t) * Real.cos (omegaRad q₀ * t) =
      2 * A * couplingFAS q₀ * ((d₀ + d₂ / 2) * Real.cos (omegaRad q₀ * t) +
        (d_s / 2) * Real.cos ((omegaRad q₀ + omegaShape) * t) +
        (d_s / 2) * Real.cos ((omegaRad q₀ - omegaShape) * t) +
        (d₂ / 2) * Real.cos (3 * omegaRad q₀ * t)) := by
  intro K Δ d₀ d₂ d_s
  have hsum : deriv (deriv (shapeExcitationApprox A q₀)) t + omegaRad q₀ ^ 2 *
      shapeExcitationApprox A q₀ t = d₀ + d_s * Real.cos (omegaShape * t) +
      d₂ * Real.cos (2 * omegaRad q₀ * t) := by
    linear_combination secondDeriv_shapeExcitationApprox_ode A q₀ t +
      Δ * shapeExcitationApprox_apply A q₀ t
  have hc1 : Real.cos (omegaShape * t) * Real.cos (omegaRad q₀ * t) = (Real.cos ((omegaRad q₀ +
      omegaShape) * t) + Real.cos ((omegaRad q₀ - omegaShape) * t)) / 2 := by
    rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]; ring
  have hc2 : Real.cos (2 * omegaRad q₀ * t) * Real.cos (omegaRad q₀ * t) =
      (Real.cos (3 * omegaRad q₀ * t) + Real.cos (omegaRad q₀ * t)) / 2 := by
    have ha := Real.cos_add (2 * omegaRad q₀ * t) (omegaRad q₀ * t)
    have hs := Real.cos_sub (2 * omegaRad q₀ * t) (omegaRad q₀ * t)
    rw [show 2 * omegaRad q₀ * t + omegaRad q₀ * t = 3 * omegaRad q₀ * t by ring] at ha
    rw [show 2 * omegaRad q₀ * t - omegaRad q₀ * t = omegaRad q₀ * t by ring] at hs
    linarith
  rw [hsum]; linear_combination 2 * A * couplingFAS q₀ * (d_s * hc1 + d₂ * hc2)

/-- `monochromaticZeroOscillation A q₀` solves the `O(A_q^3)` `f_{as}`-forced zero-mode ODE in
`(5.11)` and stays uniformly bounded (`≤ C * |A|^3`) for all `A, t ∈ ℝ` with `C` depending only on
`q₀` (zero secular drift). -/
theorem monochromatic_zeroMode_oscillatory_solution (q₀ : ℝ) :
    (∀ A t : ℝ, (4 / 3 : ℝ) * deriv (deriv (monochromaticZeroOscillation A q₀)) t +
      2 * A * couplingFAS q₀ * (deriv (deriv (shapeExcitationApprox A q₀)) t +
        omegaRad q₀ ^ 2 * shapeExcitationApprox A q₀ t) * Real.cos (omegaRad q₀ * t) = 0) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A t : ℝ, |monochromaticZeroOscillation A q₀ t| ≤ C * |A| ^ 3 := by
  have hω_pos : 0 < omegaRad q₀ := omegaRad_pos q₀
  have hωp_pos : 0 < omegaRad q₀ + omegaShape := by positivity [omegaShape_pos]
  have hωm_pos : 0 < omegaRad q₀ - omegaShape := sub_pos.mpr (omegaShape_lt_omegaRad q₀)
  refine ⟨fun A t ↦ ?_, ?_⟩
  · rw [funext (monochromaticZeroOscillation_apply A q₀), deriv2_four_cos,
      monochromatic_fas_forcing_expansion]
    field_simp [hω_pos.ne', hωp_pos.ne', hωm_pos.ne', (by positivity : 0 < 3 * omegaRad q₀).ne']
    ring
  · set δ := omegaRad q₀ ^ 2 - omegaShape ^ 2
    set c₀ := 2 * couplingFSQ q₀ (-q₀) + δ * (omegaExcitation q₀ / omegaShape ^ 2)
    set c₂ := 2 * couplingFSQ q₀ q₀ +
      δ * (omegaExcitation q₀ * sech (Real.pi * q₀) / (omegaShape ^ 2 - 4 * omegaRad q₀ ^ 2))
    set c_s := δ * (omegaExcitation q₀ * (4 * omegaRad q₀ ^ 2 - (sech (Real.pi * q₀) + 1) *
      omegaShape ^ 2) / (omegaShape ^ 2 * (omegaShape ^ 2 - 4 * omegaRad q₀ ^ 2)))
    refine ⟨|3 / 2 * couplingFAS q₀| * (|(c₀ + c₂ / 2) / omegaRad q₀ ^ 2| +
      |(c_s / 2) / (omegaRad q₀ + omegaShape) ^ 2| + |(c_s / 2) / (omegaRad q₀ - omegaShape) ^ 2| +
      |(c₂ / 2) / (3 * omegaRad q₀) ^ 2|), by positivity, fun A t ↦ ?_⟩
    rw [show monochromaticZeroOscillation A q₀ t = A ^ 3 * ((3 / 2 * couplingFAS q₀) * ((c₀ + c₂ /
        2) / omegaRad q₀ ^ 2 * Real.cos (omegaRad q₀ * t) + (c_s / 2) / (omegaRad q₀ + omegaShape)
        ^ 2 * Real.cos ((omegaRad q₀ + omegaShape) * t) + (c_s / 2) / (omegaRad q₀ - omegaShape) ^
        2 * Real.cos ((omegaRad q₀ - omegaShape) * t) + (c₂ / 2) / (3 * omegaRad q₀) ^ 2 *
        Real.cos (3 * omegaRad q₀ * t))) by
      simp only [monochromaticZeroOscillation_apply, c₀, c₂, c_s, δ]; ring,
      abs_mul, abs_pow, mul_comm (|A| ^ 3), abs_mul]
    gcongr; exact abs_four_cos_sum_le _ _ _ _ _ _ _ _

end Papers.arxiv_2305_00497
