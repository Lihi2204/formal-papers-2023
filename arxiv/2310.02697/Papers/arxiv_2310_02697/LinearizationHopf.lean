module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Ruschel, Benoit Huard, "Sounding the
   metabolic orchestra: A delay dynamical systems perspective on the glucose-insulin regulatory
   response to on-off glucose infusion", arXiv:2310.02697, https://arxiv.org/abs/2310.02697.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2310_02697.Model
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Linearization, Characteristic Quasi-Polynomial, and Hopf Bifurcation Curve

This module formalizes the linearization of the two-delay glucose-insulin regulatory feedback
system about a constant-infusion steady state, the characteristic quasi-polynomial `χ(λ)`, the
parametric Hopf bifurcation curve `H(ω)` in the `(τ_I, τ_G)` delay plane, periodic branch shifts,
and the boundary frequencies `ω_G, ω_I` with boundary delays `τ_I(ω_G), τ_G(ω_I)` under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2310.02697».linAlpha1`, `Papers.«arxiv-2310.02697».linAlpha0`,
  `Papers.«arxiv-2310.02697».linBeta1`, `Papers.«arxiv-2310.02697».linBeta2`: linearized
  coefficients at `(G*, I*)`, fasting specializations `fastingAlpha1`–`fastingBeta2`, and rigorous
  fasting inequalities (`fastingAlpha0 < fastingAlpha1`, `fastingAlpha0 + fastingBeta1 <
  fastingBeta2`, and `fasting_hopf_param_inequalities`).
- `Papers.«arxiv-2310.02697».hasDerivAt_glucoseRhs_perturbation`,
  `Papers.«arxiv-2310.02697».hasDerivAt_insulinRhs_perturbation`: directional linearization of the
  nonlinear two-delay DDE right-hand sides about `(G*, I*)`.
- `Papers.«arxiv-2310.02697».IsComplexLinearizedSol`,
  `Papers.«arxiv-2310.02697».charQuasiPoly`,
  `Papers.«arxiv-2310.02697».exists_nonzero_exp_mode_iff_charQuasiPoly_eq_zero`: complexified
  linearized DDE, characteristic quasi-polynomial `χ(λ)`, and exponential mode characterization.
- `Papers.«arxiv-2310.02697».charQuasiPoly_periodic_shift`,
  `Papers.«arxiv-2310.02697».hopfModulus`, `Papers.«arxiv-2310.02697».hopfPhase`,
  `Papers.«arxiv-2310.02697».hopfTau1`, `Papers.«arxiv-2310.02697».hopfTau2`,
  `Papers.«arxiv-2310.02697».hopfCurve`: periodic shift invariance and parametric Hopf curve
  `H(ω)` with existence, soundness, and complete branch classification.
- `Papers.«arxiv-2310.02697».printedHopfTau1`, `Papers.«arxiv-2310.02697».printedHopfTau2`,
  `Papers.«arxiv-2310.02697».charQuasiPoly_printedHopf_ne_zero`,
  `Papers.«arxiv-2310.02697».fasting_printedHopf_counterexample`: printed `τ_{1,2}(ω)` formulas
  and fasting counterexample.
- `Papers.«arxiv-2310.02697».omegaG`, `Papers.«arxiv-2310.02697».omegaI`,
  `Papers.«arxiv-2310.02697».printedOmegaI`, `Papers.«arxiv-2310.02697».tauIAtOmegaG`,
  `Papers.«arxiv-2310.02697».tauGAtOmegaI`,
  `Papers.«arxiv-2310.02697».fasting_hopfCurve_witness`: boundary frequencies and delays, fasting
  counterexample to printed `ω_I`, and complete fasting Hopf curve theorem.

## Source correspondence

- `main.tex` (`arXiv:2310.02697v1`):
  - Results, lines 150–156: Hopf bifurcation curve `H(ω) = (τ_I(ω), τ_G(ω))`.
  - Methods, Subsection 2, lines 380–415: `\label{eq:char}` (lines 382–391), `\label{eq:tau_om}`
    and `H(ω)` (lines 392–400), fasting inequalities `α₁ > α₀, β₂ > α₀` (line 401), periodic
    shifts `τ_{I,k}, τ_{G,l}` (line 402), boundary frequencies `ω_G, ω_I` (lines 403–408), and
    boundary delays `τ_I(ω_G), τ_G(ω_I)` (lines 410–415).
-/

public section

namespace Papers.arxiv_2310_02697

open Real Complex

/-! ### 1. Linearized Coefficients and Fasting Parameter Inequalities -/

/-- Linearized characteristic coefficient `α₁ = f₂'(G*) + f₃'(G*) f₄(I*) + d`. -/
noncomputable def linAlpha1 (f2 f3 f4 : ℝ → ℝ) (d Gstar Istar : ℝ) : ℝ :=
  deriv f2 Gstar + deriv f3 Gstar * f4 Istar + d

theorem linAlpha1_def (f2 f3 f4 : ℝ → ℝ) (d Gstar Istar : ℝ) :
    linAlpha1 f2 f3 f4 d Gstar Istar = deriv f2 Gstar + deriv f3 Gstar * f4 Istar + d := by rfl

/-- Linearized characteristic coefficient `α₀ = d (f₂'(G*) + f₃'(G*) f₄(I*))`. -/
noncomputable def linAlpha0 (f2 f3 f4 : ℝ → ℝ) (d Gstar Istar : ℝ) : ℝ :=
  d * (deriv f2 Gstar + deriv f3 Gstar * f4 Istar)

theorem linAlpha0_def (f2 f3 f4 : ℝ → ℝ) (d Gstar Istar : ℝ) :
    linAlpha0 f2 f3 f4 d Gstar Istar = d * (deriv f2 Gstar + deriv f3 Gstar * f4 Istar) := by rfl

/-- Linearized delayed coupling coefficient `β₁ = f₁'(G*) f₃(G*) f₄'(I*)`. -/
noncomputable def linBeta1 (f1 f3 f4 : ℝ → ℝ) (Gstar Istar : ℝ) : ℝ :=
  deriv f1 Gstar * f3 Gstar * deriv f4 Istar

theorem linBeta1_def (f1 f3 f4 : ℝ → ℝ) (Gstar Istar : ℝ) :
    linBeta1 f1 f3 f4 Gstar Istar = deriv f1 Gstar * f3 Gstar * deriv f4 Istar := by rfl

/-- Linearized hepatic feedback coefficient `β₂ = -f₁'(G*) f₅'(I*)`. -/
noncomputable def linBeta2 (f1 f5 : ℝ → ℝ) (Gstar Istar : ℝ) : ℝ :=
  -deriv f1 Gstar * deriv f5 Istar

theorem linBeta2_def (f1 f5 : ℝ → ℝ) (Gstar Istar : ℝ) :
    linBeta2 f1 f5 Gstar Istar = -deriv f1 Gstar * deriv f5 Istar := by rfl

/-- Whenever `a = f₂'(G*) + f₃'(G*) f₄(I*) > 0` and `0 < d < 1`, we have `0 < α₀ < α₁`. -/
theorem linAlpha0_pos_and_lt_linAlpha1 {f2 f3 f4 : ℝ → ℝ} {d Gstar Istar : ℝ}
    (ha : 0 < deriv f2 Gstar + deriv f3 Gstar * f4 Istar) (hd0 : 0 < d) (hd1 : d < 1) :
    0 < linAlpha0 f2 f3 f4 d Gstar Istar ∧
      linAlpha0 f2 f3 f4 d Gstar Istar < linAlpha1 f2 f3 f4 d Gstar Istar := by
  rw [linAlpha0_def, linAlpha1_def]; exact ⟨mul_pos hd0 ha, by nlinarith⟩

/-- Standard fasting linearized coefficient `α₁` at `(fastingGStar, fastingIStar)`. -/
noncomputable def fastingAlpha1 : ℝ := linAlpha1 stdF2 stdF3 stdF4 stdD fastingGStar fastingIStar
/-- Standard fasting linearized coefficient `α₀` at `(fastingGStar, fastingIStar)`. -/
noncomputable def fastingAlpha0 : ℝ := linAlpha0 stdF2 stdF3 stdF4 stdD fastingGStar fastingIStar
/-- Standard fasting linearized coefficient `β₁` at `(fastingGStar, fastingIStar)`. -/
noncomputable def fastingBeta1 : ℝ := linBeta1 stdF1 stdF3 stdF4 fastingGStar fastingIStar
/-- Standard fasting linearized coefficient `β₂` at `(fastingGStar, fastingIStar)`. -/
noncomputable def fastingBeta2 : ℝ := linBeta2 stdF1 stdF5 fastingGStar fastingIStar

theorem fastingAlpha1_def :
    fastingAlpha1 = linAlpha1 stdF2 stdF3 stdF4 stdD fastingGStar fastingIStar := by rfl
theorem fastingAlpha0_def :
    fastingAlpha0 = linAlpha0 stdF2 stdF3 stdF4 stdD fastingGStar fastingIStar := by rfl
theorem fastingBeta1_def :
    fastingBeta1 = linBeta1 stdF1 stdF3 stdF4 fastingGStar fastingIStar := by rfl
theorem fastingBeta2_def :
    fastingBeta2 = linBeta2 stdF1 stdF5 fastingGStar fastingIStar := by rfl

private lemma deriv_stdF1_fasting_bounds :
    939 / 1000000 < deriv stdF1 fastingGStar ∧ deriv stdF1 fastingGStar < 99 / 100000 := by
  have hGlo := fastingGStar_gt; have hGhi := fastingGStar_lt; rw [deriv_stdF1 fastingGStar_pos]
  have hsq_lo : (8400 : ℝ) ^ 2 < fastingGStar ^ 2 := by nlinarith
  have hsq_hi : fastingGStar ^ 2 < (8800 : ℝ) ^ 2 := by nlinarith
  have hden_lo : (8400 ^ 2 + 60000 ^ 2 : ℝ) ^ 2 < (fastingGStar ^ 2 + 60000 ^ 2) ^ 2 := by nlinarith
  have hden_hi : (fastingGStar ^ 2 + 60000 ^ 2) ^ 2 < (8800 ^ 2 + 60000 ^ 2 : ℝ) ^ 2 := by nlinarith
  have hden_pos : 0 < (fastingGStar ^ 2 + 60000 ^ 2) ^ 2 := by positivity
  exact ⟨(lt_div_iff₀ hden_pos).mpr (by nlinarith), (div_lt_iff₀ hden_pos).mpr (by nlinarith)⟩

private lemma deriv_stdF2_fasting_lt : deriv stdF2 fastingGStar < 1 / 2000 := by
  have hGpos := fastingGStar_pos; have hGlo := fastingGStar_gt
  rw [deriv_stdF2_eq_hillFn, deriv_hillFn_eq_rpow_div (by norm_num) hGpos]
  set u : ℝ := (fastingGStar / 1035) ^ (-(9 / 5 : ℝ))
  have hp0 : (8 : ℝ) ^ (5 / 3 : ℝ) = 32 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have hp1 : (8 : ℝ) ^ (5 / 3 : ℝ) < (8 : ℝ) ^ (9 / 5 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hp2 : (8 : ℝ) ^ (9 / 5 : ℝ) < (fastingGStar / 1035) ^ (9 / 5 : ℝ) :=
    Real.rpow_lt_rpow (by norm_num) (by linarith) (by norm_num)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (by positivity) _
  have hu_lt : u < 1 / 32 := by
    change (fastingGStar / 1035) ^ (-(9 / 5 : ℝ)) < 1 / 32
    rw [Real.rpow_neg (by positivity), inv_lt_iff_one_lt_mul₀ (by linarith)]; linarith
  have hden_gt : 8400 < fastingGStar * (1 + u) ^ 2 := by
    have : 1 < (1 + u) ^ 2 := by nlinarith
    nlinarith
  rw [div_lt_iff₀ (by positivity)]; nlinarith

private lemma stdF4_fasting_lt : stdF4 fastingIStar < 83 := by
  have hIpos := fastingIStar_pos; have hIhi := fastingIStar_lt
  rw [stdF4_eq_add_hillFn, hillFn_apply, stdK4Eff_def]
  have hK : (0 : ℝ) < 17600 / 31 := by norm_num
  have hIh : 0 < fastingIStar ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hIpos _
  have hKh : 0 < (17600 / 31 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hK _
  have hlt1 : 900 * fastingIStar ^ (3 / 2 : ℝ) /
      (fastingIStar ^ (3 / 2 : ℝ) + (17600 / 31 : ℝ) ^ (3 / 2 : ℝ)) <
      900 * (fastingIStar / (17600 / 31)) ^ (3 / 2 : ℝ) := by
    rw [Real.div_rpow hIpos.le hK.le, mul_div_assoc', div_lt_div_iff₀ (by linarith) hKh]; nlinarith
  have hrat : fastingIStar / (17600 / 31 : ℝ) < (13 / 36 : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_two]; linarith
  have hpow := Real.rpow_lt_rpow (by positivity) hrat (by norm_num : (0 : ℝ) < 3 / 2)
  rw [← Real.rpow_mul (by norm_num)] at hpow; norm_num at hpow; linarith

private lemma deriv_stdF4_fasting_lt : deriv stdF4 fastingIStar < 81 / 100 := by
  have hIpos := fastingIStar_pos; have hIlo := fastingIStar_gt; have hIhi := fastingIStar_lt
  rw [deriv_stdF4 hIpos, stdK4Eff_def]
  set a : ℝ := fastingIStar ^ (3 / 2 : ℝ); set b : ℝ := (17600 / 31 : ℝ) ^ (3 / 2 : ℝ)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hIpos _
  have hb_pos : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  have hIhalf : fastingIStar ^ (1 / 2 : ℝ) < 87 / 10 := by
    have h2 := Real.rpow_lt_rpow hIpos.le
      (by rw [Real.rpow_two]; linarith : fastingIStar < (87 / 10 : ℝ) ^ (2 : ℝ))
      (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.rpow_mul (by norm_num)] at h2; norm_num at h2; exact h2
  have ha_gt : (512 : ℝ) < a := by
    have h2 := Real.rpow_lt_rpow (by positivity)
      (by rw [Real.rpow_two]; linarith : (8 : ℝ) ^ (2 : ℝ) < fastingIStar)
      (by norm_num : (0 : ℝ) < 3 / 2)
    rw [← Real.rpow_mul (by norm_num)] at h2; norm_num at h2; exact h2
  have hb_gt : (1685159 / 125 : ℝ) < b := by
    have h2 := Real.rpow_lt_rpow (by positivity)
      (by rw [Real.rpow_two]; norm_num : (119 / 5 : ℝ) ^ (2 : ℝ) < 17600 / 31)
      (by norm_num : (0 : ℝ) < 3 / 2)
    rw [← Real.rpow_mul (by norm_num)] at h2; norm_num at h2; exact h2
  rw [div_lt_iff₀ (by positivity : 0 < (a + b) ^ 2)]
  have : b * (b + 2 * a) < (a + b) ^ 2 := by nlinarith
  have : 900 * (3 / 2) * b * fastingIStar ^ (1 / 2 : ℝ) < 900 * (3 / 2) * b * (87 / 10) := by
    nlinarith
  have : 900 * (3 / 2) * (87 / 10) < (81 / 100 : ℝ) * (b + 2 * a) := by nlinarith
  nlinarith

private lemma neg_deriv_stdF5_fasting_gt : 292 / 100 < -deriv stdF5 fastingIStar := by
  have hIpos := fastingIStar_pos; have hIlo := fastingIStar_gt_rat; have hIhi := fastingIStar_lt
  rw [deriv_stdF5_eq_hillFn, deriv_hillFn_eq_rpow_div (by norm_num) hIpos,
    show -(-427 / 50 : ℝ) = 427 / 50 by norm_num]
  set u : ℝ := (fastingIStar / (801 / 10)) ^ (427 / 50 : ℝ)
  have hu_lt1 : u < 1 := Real.rpow_lt_one (by positivity) (by linarith) (by norm_num)
  have hu_gt : 51 / 250 < u := by
    have hp1 : (224 / 267 : ℝ) ^ (9 : ℝ) < (224 / 267 : ℝ) ^ (427 / 50 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by norm_num)
    have hp2 : (224 / 267 : ℝ) ^ (427 / 50 : ℝ) < u :=
      Real.rpow_lt_rpow (by norm_num) (by linarith) (by norm_num)
    have hp0 : (51 / 250 : ℝ) < (224 / 267 : ℝ) ^ (9 : ℝ) := by norm_num
    linarith
  have hratio : (51 / 250 : ℝ) / (1 + 51 / 250) ^ 2 < u / (1 + u) ^ 2 := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    have : (51 / 250 : ℝ) * u < 1 := by nlinarith
    nlinarith
  have hrewrite : -(180 * (-427 / 50) * u / (fastingIStar * (1 + u) ^ 2)) =
      (7686 / 5) / fastingIStar * (u / (1 + u) ^ 2) := by
    field_simp [hIpos.ne', (by positivity : (1 + u) ^ 2 ≠ 0)]; ring
  rw [hrewrite]
  have hinv : (7686 / 5 : ℝ) / 74 < (7686 / 5) / fastingIStar :=
    div_lt_div_of_pos_left (by norm_num) hIpos hIhi
  have hlow_num : (292 / 100 : ℝ) < (7686 / 5) / 74 * ((51 / 250) / (1 + 51 / 250) ^ 2) := by
    norm_num
  have : (0 : ℝ) < (51 / 250) / (1 + 51 / 250) ^ 2 := by norm_num
  nlinarith

private lemma fasting_coeff_rational_bounds :
    fastingAlpha0 < 33 / 62500 ∧ fastingAlpha1 < 43 / 625 ∧
      fastingBeta1 < 71 / 100000 ∧ 274 / 100000 < fastingBeta2 := by
  have hGpos := fastingGStar_pos; have hGhi := fastingGStar_lt; have hIpos := fastingIStar_pos
  have hf1 := deriv_stdF1_fasting_bounds; have hf2 := deriv_stdF2_fasting_lt
  have hf4 := stdF4_fasting_lt; have hdf4 := deriv_stdF4_fasting_lt
  have hdf5 := neg_deriv_stdF5_fasting_gt
  have ha_lt :
      deriv stdF2 fastingGStar + deriv stdF3 fastingGStar * stdF4 fastingIStar < 11 / 1250 := by
    rw [deriv_stdF3]; linarith
  refine ⟨by rw [fastingAlpha0_def, linAlpha0_def, stdD_def]; linarith,
    by rw [fastingAlpha1_def, linAlpha1_def, stdD_def]; linarith, ?_, ?_⟩
  · rw [fastingBeta1_def, linBeta1_def, stdF3_def]
    have := deriv_stdF1_pos hGpos; have := deriv_stdF4_pos hIpos
    have : deriv stdF1 fastingGStar * (fastingGStar / 10000) < (99 / 100000) * (22 / 25) := by
      nlinarith
    nlinarith
  · rw [fastingBeta2_def, linBeta2_def, show -deriv stdF1 fastingGStar * deriv stdF5 fastingIStar =
      deriv stdF1 fastingGStar * (-deriv stdF5 fastingIStar) by ring]
    nlinarith

/-- Positivity and strict ordering `0 < α₀ < α₁` for the fasting linearized coefficients. -/
theorem fastingAlpha0_pos_and_lt_fastingAlpha1 :
    0 < fastingAlpha0 ∧ fastingAlpha0 < fastingAlpha1 := by
  rw [fastingAlpha0_def, fastingAlpha1_def]
  have ha : 0 < deriv stdF2 fastingGStar + deriv stdF3 fastingGStar * stdF4 fastingIStar := by
    have := deriv_stdF2_pos fastingGStar_pos; have := deriv_stdF3_pos fastingGStar
    have := stdF4_pos fastingIStar_pos; positivity
  exact linAlpha0_pos_and_lt_linAlpha1 ha (by rw [stdD_def]; norm_num) (by rw [stdD_def]; norm_num)

/-- Positivity of `fastingAlpha0`. -/
theorem fastingAlpha0_pos : 0 < fastingAlpha0 := fastingAlpha0_pos_and_lt_fastingAlpha1.1

/-- Strict inequality `fastingAlpha0 < fastingAlpha1`. -/
theorem fastingAlpha0_lt_fastingAlpha1 : fastingAlpha0 < fastingAlpha1 :=
  fastingAlpha0_pos_and_lt_fastingAlpha1.2

/-- Positivity of `fastingAlpha1`. -/
theorem fastingAlpha1_pos : 0 < fastingAlpha1 :=
  lt_trans fastingAlpha0_pos fastingAlpha0_lt_fastingAlpha1

/-- Positivity of the fasting linearized coupling coefficients `β₁ > 0` and `β₂ > 0`. -/
theorem fastingBeta_pos : 0 < fastingBeta1 ∧ 0 < fastingBeta2 := by
  refine ⟨by rw [fastingBeta1_def, linBeta1_def]
             have := deriv_stdF1_pos fastingGStar_pos; have := stdF3_pos fastingGStar_pos
             have := deriv_stdF4_pos fastingIStar_pos; positivity,
    by rw [fastingBeta2_def, linBeta2_def]
       have := deriv_stdF1_pos fastingGStar_pos; have := deriv_stdF5_neg fastingIStar_pos
       nlinarith⟩

/-- Positivity of `fastingBeta1`. -/
theorem fastingBeta1_pos : 0 < fastingBeta1 := fastingBeta_pos.1

/-- Positivity of `fastingBeta2`. -/
theorem fastingBeta2_pos : 0 < fastingBeta2 := fastingBeta_pos.2

/-- Strict parameter inequalities on the physiological fasting equilibrium: `α₀ < β₂`,
`β₁ < β₂`, `α₀ + β₁ < β₂`, and `α₁² (α₀ + β₁) + (α₀ + β₁)² < β₂²` guaranteeing
`α₀ + β₁ < ω_I²` and `α₀ < ω_G²`. -/
theorem fasting_hopf_param_inequalities :
    fastingAlpha0 < fastingBeta2 ∧ fastingBeta1 < fastingBeta2 ∧
      fastingAlpha0 + fastingBeta1 < fastingBeta2 ∧
      fastingAlpha1 ^ 2 * (fastingAlpha0 + fastingBeta1) +
        (fastingAlpha0 + fastingBeta1) ^ 2 < fastingBeta2 ^ 2 := by
  obtain ⟨ha0_hi, ha1_hi, hb1_hi, hb2_lo⟩ := fasting_coeff_rational_bounds
  have ha0_pos := fastingAlpha0_pos; have ha1_pos := fastingAlpha1_pos
  have hb1_pos := fastingBeta1_pos; have hb2_pos := fastingBeta2_pos
  have hs_pos : 0 < fastingAlpha0 + fastingBeta1 := add_pos ha0_pos hb1_pos
  have hs_hi : fastingAlpha0 + fastingBeta1 < 33 / 62500 + 71 / 100000 := by linarith
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have h1 : fastingAlpha1 ^ 2 < (43 / 625 : ℝ) ^ 2 := by nlinarith
  have h2 : fastingAlpha1 ^ 2 * (fastingAlpha0 + fastingBeta1) <
      (43 / 625 : ℝ) ^ 2 * (33 / 62500 + 71 / 100000) := by nlinarith
  have h3 : (fastingAlpha0 + fastingBeta1) ^ 2 < (33 / 62500 + 71 / 100000 : ℝ) ^ 2 := by nlinarith
  have h4 : (274 / 100000 : ℝ) ^ 2 < fastingBeta2 ^ 2 := by nlinarith
  have hnum : (43 / 625 : ℝ) ^ 2 * (33 / 62500 + 71 / 100000) +
      (33 / 62500 + 71 / 100000 : ℝ) ^ 2 < (274 / 100000 : ℝ) ^ 2 := by norm_num
  linarith

/-! ### 2. Directional Linearization and Characteristic Quasi-Polynomial -/

private lemma hasDerivAt_comp_linear {f : ℝ → ℝ} {x0 v : ℝ} (hf : DifferentiableAt ℝ f x0) :
    HasDerivAt (fun eps : ℝ ↦ f (x0 + eps * v)) (deriv f x0 * v) 0 := by
  have hlin : HasDerivAt (fun eps : ℝ ↦ x0 + eps * v) v 0 := by
    simpa [zero_add] using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add x0
  have hf0 : HasDerivAt f (deriv f x0) (x0 + 0 * v) := by
    simpa only [zero_mul, add_zero] using hf.hasDerivAt
  exact hf0.comp (0 : ℝ) hlin

/-- Directional linearization (Gateaux derivative at `ε = 0`) of the nonlinear glucose equation
right-hand side around `(G*, I*)` along a perturbation `(u, v)`. -/
theorem hasDerivAt_glucoseRhs_perturbation {f2 f3 f4 f5 : ℝ → ℝ}
    {Gin Gstar Istar tauG : ℝ} {u v : ℝ → ℝ} (t : ℝ)
    (hf2 : DifferentiableAt ℝ f2 Gstar) (hf3 : DifferentiableAt ℝ f3 Gstar)
    (hf4 : DifferentiableAt ℝ f4 Istar) (hf5 : DifferentiableAt ℝ f5 Istar) :
    HasDerivAt
      (fun eps : ℝ ↦
        Gin - f2 (Gstar + eps * u t) - f3 (Gstar + eps * u t) * f4 (Istar + eps * v t) +
          f5 (Istar + eps * v (t - tauG)))
      (-(deriv f2 Gstar + deriv f3 Gstar * f4 Istar) * u t -
        f3 Gstar * deriv f4 Istar * v t + deriv f5 Istar * v (t - tauG)) 0 := by
  have hd2 := hasDerivAt_comp_linear (v := u t) hf2
  have hd3 := hasDerivAt_comp_linear (v := u t) hf3
  have hd4 := hasDerivAt_comp_linear (v := v t) hf4
  have hd5 := hasDerivAt_comp_linear (v := v (t - tauG)) hf5
  convert (((hasDerivAt_const (0 : ℝ) Gin).sub hd2).sub (hd3.mul hd4)).add hd5 using 1
  simp only [zero_mul, add_zero]; ring

/-- Directional linearization (Gateaux derivative at `ε = 0`) of the nonlinear insulin equation
right-hand side around `(G*, I*)` along a perturbation `(u, v)`. -/
theorem hasDerivAt_insulinRhs_perturbation {f1 : ℝ → ℝ}
    {Iin d Gstar Istar tauI : ℝ} {u v : ℝ → ℝ} (t : ℝ)
    (hf1 : DifferentiableAt ℝ f1 Gstar) :
    HasDerivAt
      (fun eps : ℝ ↦ Iin + f1 (Gstar + eps * u (t - tauI)) - d * (Istar + eps * v t))
      (deriv f1 Gstar * u (t - tauI) - d * v t) 0 := by
  have hd1 := hasDerivAt_comp_linear (v := u (t - tauI)) hf1
  have hI : HasDerivAt (fun eps : ℝ ↦ Istar + eps * v t) (v t) 0 := by
    simpa [zero_add] using ((hasDerivAt_id (0 : ℝ)).mul_const (v t)).const_add Istar
  convert ((hasDerivAt_const (0 : ℝ) Iin).add hd1).sub (hI.const_mul d) using 1
  ring

/-- Solution predicate for the complexified linearized two-delay glucose-insulin DDE around an
equilibrium `(G*, I*)`. -/
def IsComplexLinearizedSol (f1 f2 f3 f4 f5 : ℝ → ℝ) (d tauI tauG Gstar Istar : ℝ)
    (u v : ℝ → ℂ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt u
      (-((deriv f2 Gstar + deriv f3 Gstar * f4 Istar : ℝ) : ℂ) * u t -
        ((f3 Gstar * deriv f4 Istar : ℝ) : ℂ) * v t +
        ((deriv f5 Istar : ℝ) : ℂ) * v (t - tauG)) t ∧
    HasDerivAt v
      (((deriv f1 Gstar : ℝ) : ℂ) * u (t - tauI) - (d : ℂ) * v t) t

@[simp]
theorem isComplexLinearizedSol_iff (f1 f2 f3 f4 f5 : ℝ → ℝ) (d tauI tauG Gstar Istar : ℝ)
    (u v : ℝ → ℂ) :
    IsComplexLinearizedSol f1 f2 f3 f4 f5 d tauI tauG Gstar Istar u v ↔
      ∀ t : ℝ,
        HasDerivAt u
          (-((deriv f2 Gstar + deriv f3 Gstar * f4 Istar : ℝ) : ℂ) * u t -
            ((f3 Gstar * deriv f4 Istar : ℝ) : ℂ) * v t +
            ((deriv f5 Istar : ℝ) : ℂ) * v (t - tauG)) t ∧
        HasDerivAt v
          (((deriv f1 Gstar : ℝ) : ℂ) * u (t - tauI) - (d : ℂ) * v t) t := by rfl

/-- Characteristic quasi-polynomial of the linearized two-delay glucose-insulin system:
`χ(λ) = λ² + α₁ λ + α₀ + β₁ e^{-λ τ₁} + β₂ e^{-λ τ₂}`. -/
noncomputable def charQuasiPoly (a1 a0 b1 b2 tau1 tau2 : ℝ) (lam : ℂ) : ℂ :=
  lam ^ 2 + (a1 : ℂ) * lam + (a0 : ℂ) +
    (b1 : ℂ) * Complex.exp (-lam * (tau1 : ℂ)) + (b2 : ℂ) * Complex.exp (-lam * (tau2 : ℂ))

theorem charQuasiPoly_def (a1 a0 b1 b2 tau1 tau2 : ℝ) (lam : ℂ) :
    charQuasiPoly a1 a0 b1 b2 tau1 tau2 lam =
      lam ^ 2 + (a1 : ℂ) * lam + (a0 : ℂ) +
        (b1 : ℂ) * Complex.exp (-lam * (tau1 : ℂ)) +
        (b2 : ℂ) * Complex.exp (-lam * (tau2 : ℂ)) := by rfl

private lemma hasDerivAt_const_mul_cexp (c lam : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * Complex.exp (lam * (s : ℂ)))
      (c * lam * Complex.exp (lam * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by simpa using (hasDerivAt_id t).ofReal_comp
  have h2 : HasDerivAt (fun s : ℝ ↦ lam * (s : ℂ)) lam t := by simpa using h1.const_mul lam
  convert (h2.cexp).const_mul c using 1; ring

/-- Exponential mode characterization: nontrivial exponential perturbations
`(c₁ e^{λ t}, c₂ e^{λ t})` solve the complexified linearized two-delay DDE around `(G*, I*)` if
and only if `χ(λ) = 0` with `τ₁ = τ_I` and `τ₂ = τ_I + τ_G`. -/
theorem exists_nonzero_exp_mode_iff_charQuasiPoly_eq_zero
    (f1 f2 f3 f4 f5 : ℝ → ℝ) (d tauI tauG Gstar Istar : ℝ) (lam : ℂ) :
    (∃ c1 c2 : ℂ, (c1 ≠ 0 ∨ c2 ≠ 0) ∧
      IsComplexLinearizedSol f1 f2 f3 f4 f5 d tauI tauG Gstar Istar
        (fun t : ℝ ↦ c1 * Complex.exp (lam * (t : ℂ)))
        (fun t : ℝ ↦ c2 * Complex.exp (lam * (t : ℂ)))) ↔
      charQuasiPoly
        (linAlpha1 f2 f3 f4 d Gstar Istar) (linAlpha0 f2 f3 f4 d Gstar Istar)
        (linBeta1 f1 f3 f4 Gstar Istar) (linBeta2 f1 f5 Gstar Istar)
        tauI (tauI + tauG) lam = 0 := by
  set a : ℂ := ((deriv f2 Gstar + deriv f3 Gstar * f4 Istar : ℝ) : ℂ)
  set m12 : ℂ := ((f3 Gstar * deriv f4 Istar : ℝ) : ℂ) -
    ((deriv f5 Istar : ℝ) : ℂ) * Complex.exp (-lam * (tauG : ℂ))
  set m21 : ℂ := ((deriv f1 Gstar : ℝ) : ℂ) * Complex.exp (-lam * (tauI : ℂ))
  have hdet : (lam + a) * (lam + (d : ℂ)) + m12 * m21 =
      charQuasiPoly (linAlpha1 f2 f3 f4 d Gstar Istar) (linAlpha0 f2 f3 f4 d Gstar Istar)
        (linBeta1 f1 f3 f4 Gstar Istar) (linBeta2 f1 f5 Gstar Istar) tauI (tauI + tauG) lam := by
    rw [charQuasiPoly_def, linAlpha1_def, linAlpha0_def, linBeta1_def, linBeta2_def]
    have hexp : Complex.exp (-lam * (tauG : ℂ)) * Complex.exp (-lam * (tauI : ℂ)) =
        Complex.exp (-lam * ((tauI : ℂ) + (tauG : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; ring
    simp only [a, m12, m21]; push_cast
    linear_combination -(((deriv f1 Gstar : ℝ) : ℂ) * ((deriv f5 Istar : ℝ) : ℂ)) * hexp
  have hsol_iff : ∀ c1 c2 : ℂ,
      IsComplexLinearizedSol f1 f2 f3 f4 f5 d tauI tauG Gstar Istar
        (fun t : ℝ ↦ c1 * Complex.exp (lam * (t : ℂ)))
        (fun t : ℝ ↦ c2 * Complex.exp (lam * (t : ℂ))) ↔
      (lam + a) * c1 + m12 * c2 = 0 ∧ -m21 * c1 + (lam + (d : ℂ)) * c2 = 0 := by
    intro c1 c2; constructor
    · intro h; obtain ⟨hu, hv⟩ := h 0
      have h1 := (hasDerivAt_const_mul_cexp c1 lam 0).unique hu
      have h2 := (hasDerivAt_const_mul_cexp c2 lam 0).unique hv
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, zero_sub,
        Complex.ofReal_neg, mul_neg, ← neg_mul] at h1 h2
      exact ⟨by simp only [a, m12]; linear_combination h1,
        by simp only [m21]; linear_combination h2⟩
    · rintro ⟨h1, h2⟩ t
      have hshift : ∀ τ : ℝ, Complex.exp (lam * ((t - τ : ℝ) : ℂ)) =
          Complex.exp (-lam * (τ : ℂ)) * Complex.exp (lam * (t : ℂ)) := fun τ ↦ by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      exact ⟨by convert hasDerivAt_const_mul_cexp c1 lam t using 1
                dsimp only; rw [hshift tauG]; simp only [a, m12] at h1
                linear_combination -Complex.exp (lam * (t : ℂ)) * h1,
        by convert hasDerivAt_const_mul_cexp c2 lam t using 1
           dsimp only; rw [hshift tauI]; simp only [m21] at h2
           linear_combination -Complex.exp (lam * (t : ℂ)) * h2⟩
  rw [← hdet]; constructor
  · rintro ⟨c1, c2, hne, hsol⟩; obtain ⟨h1, h2⟩ := (hsol_iff c1 c2).mp hsol
    rcases hne with hc1 | hc2
    · exact (mul_eq_zero.mp (by linear_combination (lam + (d : ℂ)) * h1 - m12 * h2 :
        ((lam + a) * (lam + (d : ℂ)) + m12 * m21) * c1 = 0)).resolve_right hc1
    · exact (mul_eq_zero.mp (by linear_combination m21 * h1 + (lam + a) * h2 :
        ((lam + a) * (lam + (d : ℂ)) + m12 * m21) * c2 = 0)).resolve_right hc2
  · intro hzero
    by_cases hrow1 : lam + a ≠ 0 ∨ m12 ≠ 0
    · exact ⟨m12, -(lam + a), hrow1.elim (fun h ↦ Or.inr (neg_ne_zero.mpr h)) Or.inl,
        (hsol_iff _ _).mpr ⟨by ring, by linear_combination -hzero⟩⟩
    · push Not at hrow1; obtain ⟨hA0, h120⟩ := hrow1
      by_cases h22 : lam + (d : ℂ) ≠ 0
      · exact ⟨lam + (d : ℂ), m21, Or.inl h22,
          (hsol_iff _ _).mpr ⟨by rw [hA0, h120]; ring, by ring⟩⟩
      · push Not at h22
        exact ⟨0, 1, Or.inr one_ne_zero,
          (hsol_iff _ _).mpr ⟨by rw [h120]; ring, by rw [h22]; ring⟩⟩

/-! ### 3. Periodic Delay Shifts, Parametric Hopf Curve `H(ω)`, and Erratum 1 -/

private lemma cexp_neg_I_mul_shift {ω τ : ℝ} (hω : ω ≠ 0) (n : ℤ) :
    Complex.exp (-(Complex.I * (ω : ℂ)) * ((τ + 2 * Real.pi * n / ω : ℝ) : ℂ)) =
      Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ)) := by
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hsplit : -(Complex.I * (ω : ℂ)) * ((τ + 2 * Real.pi * n / ω : ℝ) : ℂ) =
      -(Complex.I * (ω : ℂ)) * (τ : ℂ) + ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp [hωc]; ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Periodic branch invariance of `χ(iω)` under integer shifts `τ_I ↦ τ_I + 2πk/ω` and
`τ_G ↦ τ_G + 2πl/ω`. -/
theorem charQuasiPoly_periodic_shift {a1 a0 b1 b2 tauI tauG ω : ℝ} (hω : ω ≠ 0) (k l : ℤ) :
    charQuasiPoly a1 a0 b1 b2 (tauI + 2 * Real.pi * k / ω)
        ((tauI + 2 * Real.pi * k / ω) + (tauG + 2 * Real.pi * l / ω)) (Complex.I * (ω : ℂ)) =
      charQuasiPoly a1 a0 b1 b2 tauI (tauI + tauG) (Complex.I * (ω : ℂ)) := by
  have hsum : (tauI + 2 * Real.pi * k / ω) + (tauG + 2 * Real.pi * l / ω) =
      (tauI + tauG) + 2 * Real.pi * ((k + l : ℤ) : ℝ) / ω := by push_cast; ring
  rw [hsum, charQuasiPoly_def, charQuasiPoly_def, cexp_neg_I_mul_shift hω k,
    cexp_neg_I_mul_shift hω (k + l)]

private lemma charQuasiPoly_shift_pair {a1 a0 b1 b2 tau1 tau2 ω : ℝ} (hω : ω ≠ 0) (k1 k2 : ℤ) :
    charQuasiPoly a1 a0 b1 b2 (tau1 + 2 * Real.pi * k1 / ω) (tau2 + 2 * Real.pi * k2 / ω)
        (Complex.I * (ω : ℂ)) =
      charQuasiPoly a1 a0 b1 b2 tau1 tau2 (Complex.I * (ω : ℂ)) := by
  rw [charQuasiPoly_def, charQuasiPoly_def, cexp_neg_I_mul_shift hω k1,
    cexp_neg_I_mul_shift hω k2]

/-- Modulus `R(ω) = √((ω² - α₀)² + α₁² ω²)` of `-((iω)² + α₁(iω) + α₀)`. -/
noncomputable def hopfModulus (a1 a0 ω : ℝ) : ℝ := Real.sqrt ((ω ^ 2 - a0) ^ 2 + a1 ^ 2 * ω ^ 2)

theorem hopfModulus_def (a1 a0 ω : ℝ) :
    hopfModulus a1 a0 ω = Real.sqrt ((ω ^ 2 - a0) ^ 2 + a1 ^ 2 * ω ^ 2) := by rfl

/-- Nonnegativity of `hopfModulus`. -/
theorem hopfModulus_nonneg (a1 a0 ω : ℝ) : 0 ≤ hopfModulus a1 a0 ω := Real.sqrt_nonneg _

/-- Squared identity `R(ω)² = (ω² - α₀)² + α₁² ω²`. -/
theorem hopfModulus_sq (a1 a0 ω : ℝ) :
    hopfModulus a1 a0 ω ^ 2 = (ω ^ 2 - a0) ^ 2 + a1 ^ 2 * ω ^ 2 := by
  rw [hopfModulus_def, Real.sq_sqrt (by positivity)]

/-- Strict positivity of `hopfModulus` when `α₁ > 0` and `ω > 0`. -/
theorem hopfModulus_pos {a1 a0 ω : ℝ} (ha1 : 0 < a1) (hω : 0 < ω) : 0 < hopfModulus a1 a0 ω := by
  rw [hopfModulus_def]; exact Real.sqrt_pos.mpr (by positivity)

/-- Principal phase `θ₀(ω) = arccos((ω² - α₀) / R(ω)) ∈ (0, π)` for `α₁ > 0, ω > 0`. -/
noncomputable def hopfPhase (a1 a0 ω : ℝ) : ℝ := Real.arccos ((ω ^ 2 - a0) / hopfModulus a1 a0 ω)

theorem hopfPhase_def (a1 a0 ω : ℝ) :
    hopfPhase a1 a0 ω = Real.arccos ((ω ^ 2 - a0) / hopfModulus a1 a0 ω) := by rfl

private lemma hopfPhase_cos_sin {a1 a0 ω : ℝ} (ha1 : 0 < a1) (hω : 0 < ω) :
    Real.cos (hopfPhase a1 a0 ω) = (ω ^ 2 - a0) / hopfModulus a1 a0 ω ∧
      Real.sin (hopfPhase a1 a0 ω) = a1 * ω / hopfModulus a1 a0 ω := by
  have hRpos : 0 < hopfModulus a1 a0 ω := hopfModulus_pos ha1 hω
  have hRsq := hopfModulus_sq a1 a0 ω
  have hle : |ω ^ 2 - a0| ≤ hopfModulus a1 a0 ω := by
    rw [← Real.sqrt_sq_eq_abs, hopfModulus_def]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hmem : (ω ^ 2 - a0) / hopfModulus a1 a0 ω ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.mem_Icc, le_div_iff₀ hRpos, div_le_iff₀ hRpos]
    have hab := abs_le.mp hle; exact ⟨by linarith [hab.1], by linarith [hab.2]⟩
  constructor
  · rw [hopfPhase_def, Real.cos_arccos hmem.1 hmem.2]
  · rw [hopfPhase_def, Real.sin_arccos]
    have hsub : 1 - ((ω ^ 2 - a0) / hopfModulus a1 a0 ω) ^ 2 =
        (a1 * ω / hopfModulus a1 a0 ω) ^ 2 := by
      field_simp [hRpos.ne']; linear_combination hRsq
    rw [hsub, Real.sqrt_sq (by positivity)]

/-- When `α₁ > 0`, `ω > 0`, and `α₀ < ω²`, `hopfPhase` agrees with `arctan(α₁ ω / (ω² - α₀))`. -/
theorem hopfPhase_eq_arctan {a1 a0 ω : ℝ} (ha1 : 0 < a1) (hω : 0 < ω) (hdom : a0 < ω ^ 2) :
    hopfPhase a1 a0 ω = Real.arctan (a1 * ω / (ω ^ 2 - a0)) := by
  have hRpos : 0 < hopfModulus a1 a0 ω := hopfModulus_pos ha1 hω
  have hRsq := hopfModulus_sq a1 a0 ω
  rw [Real.arctan_eq_arccos (div_pos (mul_pos ha1 hω) (sub_pos.mpr hdom)).le, hopfPhase_def]
  congr 1
  have h1 : 1 + (a1 * ω / (ω ^ 2 - a0)) ^ 2 = (hopfModulus a1 a0 ω / (ω ^ 2 - a0)) ^ 2 := by
    field_simp [(sub_pos.mpr hdom).ne']; linear_combination -hRsq
  rw [h1, Real.sqrt_sq (div_nonneg hRpos.le (sub_pos.mpr hdom).le), inv_div]

private lemma cos_arccos_arg_mem {b1 b2 R : ℝ} (hb1 : 0 < b1) (hb2 : 0 < b2) (hR : 0 < R)
    (hlo : |b1 - b2| ≤ R) (hhi : R ≤ b1 + b2) :
    (b1 ^ 2 + R ^ 2 - b2 ^ 2) / (2 * b1 * R) ∈ Set.Icc (-1 : ℝ) 1 ∧
      (b2 ^ 2 + R ^ 2 - b1 ^ 2) / (2 * b2 * R) ∈ Set.Icc (-1 : ℝ) 1 := by
  have hab := abs_le.mp hlo
  exact ⟨by rw [Set.mem_Icc, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
            exact ⟨by nlinarith, by nlinarith⟩,
         by rw [Set.mem_Icc, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
            exact ⟨by nlinarith, by nlinarith⟩⟩

private lemma triangle_law_of_cosines_identities {b1 b2 R : ℝ}
    (hb1 : 0 < b1) (hb2 : 0 < b2) (hR : 0 < R)
    (hlo : |b1 - b2| ≤ R) (hhi : R ≤ b1 + b2) :
    let g1 := Real.arccos ((b1 ^ 2 + R ^ 2 - b2 ^ 2) / (2 * b1 * R))
    let g2 := Real.arccos ((b2 ^ 2 + R ^ 2 - b1 ^ 2) / (2 * b2 * R))
    b1 * Real.cos g1 + b2 * Real.cos g2 = R ∧ b1 * Real.sin g1 = b2 * Real.sin g2 := by
  obtain ⟨hm1, hm2⟩ := cos_arccos_arg_mem hb1 hb2 hR hlo hhi
  set x1 := (b1 ^ 2 + R ^ 2 - b2 ^ 2) / (2 * b1 * R)
  set x2 := (b2 ^ 2 + R ^ 2 - b1 ^ 2) / (2 * b2 * R)
  dsimp only
  constructor
  · rw [Real.cos_arccos hm1.1 hm1.2, Real.cos_arccos hm2.1 hm2.2]
    simp only [x1, x2]; field_simp [hb1.ne', hb2.ne', hR.ne']; ring
  · rw [Real.sin_arccos, Real.sin_arccos]
    have hsq : (b1 * Real.sqrt (1 - x1 ^ 2)) ^ 2 = (b2 * Real.sqrt (1 - x2 ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith [hm1.1, hm1.2]),
        Real.sq_sqrt (by nlinarith [hm2.1, hm2.2])]
      simp only [x1, x2]; field_simp [hb1.ne', hb2.ne', hR.ne']; ring
    have : 0 ≤ b1 * Real.sqrt (1 - x1 ^ 2) := by positivity
    have : 0 ≤ b2 * Real.sqrt (1 - x2 ^ 2) := by positivity
    nlinarith

private lemma charQuasiPoly_I_mul_eq_zero_iff (a1 a0 b1 b2 tau1 tau2 ω : ℝ) :
    charQuasiPoly a1 a0 b1 b2 tau1 tau2 (Complex.I * (ω : ℂ)) = 0 ↔
      b1 * Real.cos (ω * tau1) + b2 * Real.cos (ω * tau2) = ω ^ 2 - a0 ∧
      b1 * Real.sin (ω * tau1) + b2 * Real.sin (ω * tau2) = a1 * ω := by
  rw [charQuasiPoly_def]
  have hexp : ∀ τ : ℝ, Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ)) =
      (Real.cos (ω * τ) : ℂ) - (Real.sin (ω * τ) : ℂ) * Complex.I := fun τ ↦ by
    have harg : -(Complex.I * (ω : ℂ)) * (τ : ℂ) = ((-(ω * τ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]; push_cast; ring
  rw [hexp tau1, hexp tau2, Complex.ext_iff]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im, sq]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Printed parametric delay `τ₁(ω)` with `+ arccos` and negated numerator. -/
noncomputable def printedHopfTau1 (a1 a0 b1 b2 ω : ℝ) : ℝ :=
  (1 / ω) * (Real.arctan (a1 * ω / (ω ^ 2 - a0)) +
    Real.arccos ((b2 ^ 2 - b1 ^ 2 - (ω ^ 2 - a0) ^ 2 - a1 ^ 2 * ω ^ 2) /
      (2 * b1 * hopfModulus a1 a0 ω)))

theorem printedHopfTau1_def (a1 a0 b1 b2 ω : ℝ) : printedHopfTau1 a1 a0 b1 b2 ω =
    (1 / ω) * (Real.arctan (a1 * ω / (ω ^ 2 - a0)) +
      Real.arccos ((b2 ^ 2 - b1 ^ 2 - (ω ^ 2 - a0) ^ 2 - a1 ^ 2 * ω ^ 2) /
        (2 * b1 * hopfModulus a1 a0 ω))) := by rfl

/-- Printed parametric delay `τ₂(ω)` with `+ arccos` and negated numerator. -/
noncomputable def printedHopfTau2 (a1 a0 b1 b2 ω : ℝ) : ℝ :=
  (1 / ω) * (Real.arctan (a1 * ω / (ω ^ 2 - a0)) +
    Real.arccos ((b1 ^ 2 - b2 ^ 2 - (ω ^ 2 - a0) ^ 2 - a1 ^ 2 * ω ^ 2) /
      (2 * b2 * hopfModulus a1 a0 ω)))

theorem printedHopfTau2_def (a1 a0 b1 b2 ω : ℝ) : printedHopfTau2 a1 a0 b1 b2 ω =
    (1 / ω) * (Real.arctan (a1 * ω / (ω ^ 2 - a0)) +
      Real.arccos ((b1 ^ 2 - b2 ^ 2 - (ω ^ 2 - a0) ^ 2 - a1 ^ 2 * ω ^ 2) /
        (2 * b2 * hopfModulus a1 a0 ω))) := by rfl

/-- Repaired principal parametric delay `τ₁(ω)` on the primary Hopf branch (`τ_G ≥ 0`). -/
noncomputable def hopfTau1 (a1 a0 b1 b2 ω : ℝ) : ℝ :=
  (1 / ω) * (hopfPhase a1 a0 ω -
    Real.arccos ((b1 ^ 2 + hopfModulus a1 a0 ω ^ 2 - b2 ^ 2) / (2 * b1 * hopfModulus a1 a0 ω)))

theorem hopfTau1_def (a1 a0 b1 b2 ω : ℝ) : hopfTau1 a1 a0 b1 b2 ω =
    (1 / ω) * (hopfPhase a1 a0 ω - Real.arccos
      ((b1 ^ 2 + hopfModulus a1 a0 ω ^ 2 - b2 ^ 2) / (2 * b1 * hopfModulus a1 a0 ω))) := by rfl

/-- Repaired principal parametric delay `τ₂(ω)` on the primary Hopf branch (`τ_G ≥ 0`). -/
noncomputable def hopfTau2 (a1 a0 b1 b2 ω : ℝ) : ℝ :=
  (1 / ω) * (hopfPhase a1 a0 ω +
    Real.arccos ((b2 ^ 2 + hopfModulus a1 a0 ω ^ 2 - b1 ^ 2) / (2 * b2 * hopfModulus a1 a0 ω)))

theorem hopfTau2_def (a1 a0 b1 b2 ω : ℝ) : hopfTau2 a1 a0 b1 b2 ω =
    (1 / ω) * (hopfPhase a1 a0 ω + Real.arccos
      ((b2 ^ 2 + hopfModulus a1 a0 ω ^ 2 - b1 ^ 2) / (2 * b2 * hopfModulus a1 a0 ω))) := by rfl

/-- Conjugate branch delay `τ₁⁺(ω)` obtained by swapping the signs before `arccos`. -/
noncomputable def hopfTau1Conj (a1 a0 b1 b2 ω : ℝ) : ℝ :=
  (1 / ω) * (hopfPhase a1 a0 ω +
    Real.arccos ((b1 ^ 2 + hopfModulus a1 a0 ω ^ 2 - b2 ^ 2) / (2 * b1 * hopfModulus a1 a0 ω)))

theorem hopfTau1Conj_def (a1 a0 b1 b2 ω : ℝ) : hopfTau1Conj a1 a0 b1 b2 ω =
    (1 / ω) * (hopfPhase a1 a0 ω + Real.arccos
      ((b1 ^ 2 + hopfModulus a1 a0 ω ^ 2 - b2 ^ 2) / (2 * b1 * hopfModulus a1 a0 ω))) := by rfl

/-- Conjugate branch delay `τ₂⁻(ω)` obtained by swapping the signs before `arccos`. -/
noncomputable def hopfTau2Conj (a1 a0 b1 b2 ω : ℝ) : ℝ :=
  (1 / ω) * (hopfPhase a1 a0 ω -
    Real.arccos ((b2 ^ 2 + hopfModulus a1 a0 ω ^ 2 - b1 ^ 2) / (2 * b2 * hopfModulus a1 a0 ω)))

theorem hopfTau2Conj_def (a1 a0 b1 b2 ω : ℝ) : hopfTau2Conj a1 a0 b1 b2 ω =
    (1 / ω) * (hopfPhase a1 a0 ω - Real.arccos
      ((b2 ^ 2 + hopfModulus a1 a0 ω ^ 2 - b1 ^ 2) / (2 * b2 * hopfModulus a1 a0 ω))) := by rfl

/-- Primary parametric Hopf bifurcation curve `H(ω) = (τ_I(ω), τ_G(ω)) = (τ₁(ω), τ₂(ω) - τ₁(ω))`. -/
noncomputable def hopfCurve (a1 a0 b1 b2 ω : ℝ) : ℝ × ℝ :=
  (hopfTau1 a1 a0 b1 b2 ω, hopfTau2 a1 a0 b1 b2 ω - hopfTau1 a1 a0 b1 b2 ω)

theorem hopfCurve_def (a1 a0 b1 b2 ω : ℝ) : hopfCurve a1 a0 b1 b2 ω =
    (hopfTau1 a1 a0 b1 b2 ω, hopfTau2 a1 a0 b1 b2 ω - hopfTau1 a1 a0 b1 b2 ω) := by rfl

@[simp] theorem hopfCurve_fst (a1 a0 b1 b2 ω : ℝ) :
    (hopfCurve a1 a0 b1 b2 ω).1 = hopfTau1 a1 a0 b1 b2 ω := by rfl

@[simp] theorem hopfCurve_snd (a1 a0 b1 b2 ω : ℝ) :
    (hopfCurve a1 a0 b1 b2 ω).2 = hopfTau2 a1 a0 b1 b2 ω - hopfTau1 a1 a0 b1 b2 ω := by rfl

private lemma charQuasiPoly_hopf_signed {a1 a0 b1 b2 ω : ℝ}
    (hω : 0 < ω) (ha1 : 0 < a1) (hb1 : 0 < b1) (hb2 : 0 < b2)
    (hlo : |b1 - b2| ≤ hopfModulus a1 a0 ω) (hhi : hopfModulus a1 a0 ω ≤ b1 + b2)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let R := hopfModulus a1 a0 ω
    let θ := hopfPhase a1 a0 ω
    let g1 := Real.arccos ((b1 ^ 2 + R ^ 2 - b2 ^ 2) / (2 * b1 * R))
    let g2 := Real.arccos ((b2 ^ 2 + R ^ 2 - b1 ^ 2) / (2 * b2 * R))
    charQuasiPoly a1 a0 b1 b2 ((1 / ω) * (θ - s * g1)) ((1 / ω) * (θ + s * g2))
      (Complex.I * (ω : ℂ)) = 0 := by
  have hRpos : 0 < hopfModulus a1 a0 ω := hopfModulus_pos ha1 hω
  obtain ⟨hcosθ, hsinθ⟩ := hopfPhase_cos_sin (a0 := a0) ha1 hω
  obtain ⟨hsum, hsin_eq⟩ := triangle_law_of_cosines_identities hb1 hb2 hRpos hlo hhi
  set R := hopfModulus a1 a0 ω; set θ := hopfPhase a1 a0 ω
  set g1 := Real.arccos ((b1 ^ 2 + R ^ 2 - b2 ^ 2) / (2 * b1 * R))
  set g2 := Real.arccos ((b2 ^ 2 + R ^ 2 - b1 ^ 2) / (2 * b2 * R))
  rw [charQuasiPoly_I_mul_eq_zero_iff,
    show ω * ((1 / ω) * (θ - s * g1)) = θ - s * g1 by field_simp [hω.ne'],
    show ω * ((1 / ω) * (θ + s * g2)) = θ + s * g2 by field_simp [hω.ne']]
  have hcs : ∀ x : ℝ, Real.cos (s * x) = Real.cos x ∧ Real.sin (s * x) = s * Real.sin x :=
    fun x ↦ by rcases hs with rfl | rfl <;> simp [Real.cos_neg, Real.sin_neg]
  obtain ⟨hc1, hs1⟩ := hcs g1; obtain ⟨hc2, hs2⟩ := hcs g2
  have hRcos : R * Real.cos θ = ω ^ 2 - a0 := by rw [hcosθ]; field_simp [hRpos.ne']
  have hRsin : R * Real.sin θ = a1 * ω := by rw [hsinθ]; field_simp [hRpos.ne']
  constructor
  · rw [Real.cos_sub, Real.cos_add, hc1, hs1, hc2, hs2]
    linear_combination Real.cos θ * hsum + Real.sin θ * s * hsin_eq + hRcos
  · rw [Real.sin_sub, Real.sin_add, hc1, hs1, hc2, hs2]
    linear_combination Real.sin θ * hsum - Real.cos θ * s * hsin_eq + hRsin

/-- Exact soundness of the repaired primary parametric delays `(hopfTau1, hopfTau2)`. -/
theorem charQuasiPoly_hopfTau_eq_zero {a1 a0 b1 b2 ω : ℝ}
    (hω : 0 < ω) (ha1 : 0 < a1) (hb1 : 0 < b1) (hb2 : 0 < b2)
    (hlo : |b1 - b2| ≤ hopfModulus a1 a0 ω) (hhi : hopfModulus a1 a0 ω ≤ b1 + b2) :
    charQuasiPoly a1 a0 b1 b2 (hopfTau1 a1 a0 b1 b2 ω) (hopfTau2 a1 a0 b1 b2 ω)
      (Complex.I * (ω : ℂ)) = 0 := by
  simpa [hopfTau1_def, hopfTau2_def] using
    charQuasiPoly_hopf_signed hω ha1 hb1 hb2 hlo hhi 1 (Or.inl rfl)

/-- Exact soundness of the conjugate parametric branch `(hopfTau1Conj, hopfTau2Conj)`. -/
theorem charQuasiPoly_hopfTauConj_eq_zero {a1 a0 b1 b2 ω : ℝ}
    (hω : 0 < ω) (ha1 : 0 < a1) (hb1 : 0 < b1) (hb2 : 0 < b2)
    (hlo : |b1 - b2| ≤ hopfModulus a1 a0 ω) (hhi : hopfModulus a1 a0 ω ≤ b1 + b2) :
    charQuasiPoly a1 a0 b1 b2 (hopfTau1Conj a1 a0 b1 b2 ω) (hopfTau2Conj a1 a0 b1 b2 ω)
      (Complex.I * (ω : ℂ)) = 0 := by
  have h := charQuasiPoly_hopf_signed hω ha1 hb1 hb2 hlo hhi (-1) (Or.inr rfl)
  rw [hopfTau1Conj_def, hopfTau2Conj_def]; convert h using 2 <;> ring

/-- Soundness of the Hopf bifurcation curve `H(ω) = (τ_I(ω), τ_G(ω))`: substituting
`τ₁ = H(ω).1` and `τ₂ = H(ω).1 + H(ω).2` yields `χ(iω) = 0`. -/
theorem charQuasiPoly_hopfCurve_eq_zero {a1 a0 b1 b2 ω : ℝ}
    (hω : 0 < ω) (ha1 : 0 < a1) (hb1 : 0 < b1) (hb2 : 0 < b2)
    (hlo : |b1 - b2| ≤ hopfModulus a1 a0 ω) (hhi : hopfModulus a1 a0 ω ≤ b1 + b2) :
    charQuasiPoly a1 a0 b1 b2 (hopfCurve a1 a0 b1 b2 ω).1
      ((hopfCurve a1 a0 b1 b2 ω).1 + (hopfCurve a1 a0 b1 b2 ω).2)
      (Complex.I * (ω : ℂ)) = 0 := by
  simpa [hopfCurve_fst, hopfCurve_snd] using
    charQuasiPoly_hopfTau_eq_zero hω ha1 hb1 hb2 hlo hhi

/-- Existence criterion for purely imaginary characteristic roots `χ(iω) = 0`: real delays
`(τ₁, τ₂)` exist if and only if `|β₁ - β₂| ≤ R(ω) ≤ β₁ + β₂`. -/
theorem exists_delays_charQuasiPoly_I_mul_iff {a1 a0 b1 b2 ω : ℝ}
    (hω : 0 < ω) (ha1 : 0 < a1) (hb1 : 0 < b1) (hb2 : 0 < b2) :
    (∃ tau1 tau2 : ℝ, charQuasiPoly a1 a0 b1 b2 tau1 tau2 (Complex.I * (ω : ℂ)) = 0) ↔
      |b1 - b2| ≤ hopfModulus a1 a0 ω ∧ hopfModulus a1 a0 ω ≤ b1 + b2 := by
  constructor
  · rintro ⟨tau1, tau2, hzero⟩
    obtain ⟨hre, him⟩ := (charQuasiPoly_I_mul_eq_zero_iff a1 a0 b1 b2 tau1 tau2 ω).mp hzero
    have hRsq : hopfModulus a1 a0 ω ^ 2 =
        b1 ^ 2 + b2 ^ 2 + 2 * b1 * b2 * Real.cos (ω * tau1 - ω * tau2) := by
      rw [hopfModulus_sq, Real.cos_sub]
      linear_combination -(ω ^ 2 - a0 + b1 * Real.cos (ω * tau1) + b2 * Real.cos (ω * tau2)) *
        hre - (a1 * ω + b1 * Real.sin (ω * tau1) + b2 * Real.sin (ω * tau2)) * him +
        b1 ^ 2 * Real.sin_sq_add_cos_sq (ω * tau1) + b2 ^ 2 * Real.sin_sq_add_cos_sq (ω * tau2)
    have hcos_ge := Real.neg_one_le_cos (ω * tau1 - ω * tau2)
    have hcos_le := Real.cos_le_one (ω * tau1 - ω * tau2)
    have hRnn := hopfModulus_nonneg a1 a0 ω
    have h2b : 0 < 2 * b1 * b2 := by positivity
    refine ⟨?_, by nlinarith⟩
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hRnn]
    exact Real.sqrt_le_sqrt (by nlinarith)
  · rintro ⟨hlo, hhi⟩
    exact ⟨hopfTau1 a1 a0 b1 b2 ω, hopfTau2 a1 a0 b1 b2 ω,
      charQuasiPoly_hopfTau_eq_zero hω ha1 hb1 hb2 hlo hhi⟩

private lemma cos_sin_eq_iff_exists_int {x y : ℝ} :
    (Real.cos x = Real.cos y ∧ Real.sin x = Real.sin y) ↔ ∃ k : ℤ, x = y + 2 * Real.pi * k := by
  constructor
  · rintro ⟨hc, hs⟩
    have hexp : Complex.exp ((x : ℂ) * Complex.I) = Complex.exp ((y : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, ← Complex.ofReal_sin, hc, hs]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    refine ⟨k, ?_⟩
    have him := congrArg Complex.im hk; simp at him; linarith
  · rintro ⟨k, rfl⟩
    rw [show y + 2 * Real.pi * k = y + k * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    exact ⟨rfl, rfl⟩

private lemma exists_shift_of_rel_cos_sin {ω τ θ g : ℝ} (hω : 0 < ω)
    (hc : Real.cos (ω * τ - θ) = Real.cos g) (hs : Real.sin (ω * τ - θ) = Real.sin g) :
    ∃ k : ℤ, τ = (1 / ω) * (θ + g) + 2 * Real.pi * k / ω := by
  have hpair : Real.cos (ω * τ) = Real.cos (θ + g) ∧ Real.sin (ω * τ) = Real.sin (θ + g) := by
    rw [show ω * τ = θ + (ω * τ - θ) by ring, Real.cos_add, Real.sin_add, hc, hs,
      ← Real.cos_add, ← Real.sin_add]
    exact ⟨rfl, rfl⟩
  obtain ⟨k, hk⟩ := cos_sin_eq_iff_exists_int.mp hpair
  exact ⟨k, by field_simp [hω.ne']; linarith⟩

/-- Complete classification of all real delay pairs `(τ₁, τ₂)` solving `χ(iω) = 0`: every
solution belongs up to `2πℤ/ω` shifts to either `(hopfTau1, hopfTau2)` or
`(hopfTau1Conj, hopfTau2Conj)`. -/
theorem charQuasiPoly_I_mul_eq_zero_iff_branches {a1 a0 b1 b2 tau1 tau2 ω : ℝ}
    (hω : 0 < ω) (ha1 : 0 < a1) (hb1 : 0 < b1) (hb2 : 0 < b2) :
    charQuasiPoly a1 a0 b1 b2 tau1 tau2 (Complex.I * (ω : ℂ)) = 0 ↔
      (|b1 - b2| ≤ hopfModulus a1 a0 ω ∧ hopfModulus a1 a0 ω ≤ b1 + b2) ∧
        ((∃ k1 k2 : ℤ,
            tau1 = hopfTau1 a1 a0 b1 b2 ω + 2 * Real.pi * k1 / ω ∧
            tau2 = hopfTau2 a1 a0 b1 b2 ω + 2 * Real.pi * k2 / ω) ∨
         (∃ k1 k2 : ℤ,
            tau1 = hopfTau1Conj a1 a0 b1 b2 ω + 2 * Real.pi * k1 / ω ∧
            tau2 = hopfTau2Conj a1 a0 b1 b2 ω + 2 * Real.pi * k2 / ω)) := by
  constructor
  · intro hzero
    have hadm := (exists_delays_charQuasiPoly_I_mul_iff hω ha1 hb1 hb2).mp ⟨tau1, tau2, hzero⟩
    refine ⟨hadm, ?_⟩
    set R := hopfModulus a1 a0 ω; set θ := hopfPhase a1 a0 ω
    have hRpos : 0 < R := hopfModulus_pos ha1 hω
    obtain ⟨hcosθ, hsinθ⟩ := hopfPhase_cos_sin (a0 := a0) ha1 hω
    change Real.cos θ = (ω ^ 2 - a0) / R at hcosθ
    change Real.sin θ = a1 * ω / R at hsinθ
    set g1 := Real.arccos ((b1 ^ 2 + R ^ 2 - b2 ^ 2) / (2 * b1 * R))
    set g2 := Real.arccos ((b2 ^ 2 + R ^ 2 - b1 ^ 2) / (2 * b2 * R))
    obtain ⟨hre, him⟩ := (charQuasiPoly_I_mul_eq_zero_iff a1 a0 b1 b2 tau1 tau2 ω).mp hzero
    obtain ⟨hm1, hm2⟩ := cos_arccos_arg_mem hb1 hb2 hRpos hadm.1 hadm.2
    obtain ⟨_, hsin_eq⟩ := triangle_law_of_cosines_identities hb1 hb2 hRpos hadm.1 hadm.2
    have hRcos : R * Real.cos θ = ω ^ 2 - a0 := by rw [hcosθ]; field_simp [hRpos.ne']
    have hRsin : R * Real.sin θ = a1 * ω := by rw [hsinθ]; field_simp [hRpos.ne']
    have hprojC : b1 * Real.cos (ω * tau1 - θ) + b2 * Real.cos (ω * tau2 - θ) = R := by
      rw [Real.cos_sub, Real.cos_sub]
      linear_combination Real.cos θ * hre + Real.sin θ * him - Real.cos θ * hRcos -
        Real.sin θ * hRsin + R * Real.sin_sq_add_cos_sq θ
    have hprojS : b1 * Real.sin (ω * tau1 - θ) + b2 * Real.sin (ω * tau2 - θ) = 0 := by
      rw [Real.sin_sub, Real.sin_sub]
      linear_combination Real.cos θ * him - Real.sin θ * hre + Real.sin θ * hRcos -
        Real.cos θ * hRsin
    have hcos1 : Real.cos (ω * tau1 - θ) = Real.cos g1 := by
      rw [Real.cos_arccos hm1.1 hm1.2, eq_div_iff (by positivity)]
      linear_combination (R - b1 * Real.cos (ω * tau1 - θ) + b2 * Real.cos (ω * tau2 - θ)) *
        hprojC + (b2 * Real.sin (ω * tau2 - θ) - b1 * Real.sin (ω * tau1 - θ)) * hprojS +
        b1 ^ 2 * Real.sin_sq_add_cos_sq (ω * tau1 - θ) -
        b2 ^ 2 * Real.sin_sq_add_cos_sq (ω * tau2 - θ)
    have hcos2 : Real.cos (ω * tau2 - θ) = Real.cos g2 := by
      rw [Real.cos_arccos hm2.1 hm2.2, eq_div_iff (by positivity)]
      linear_combination (R - b2 * Real.cos (ω * tau2 - θ) + b1 * Real.cos (ω * tau1 - θ)) *
        hprojC + (b1 * Real.sin (ω * tau1 - θ) - b2 * Real.sin (ω * tau2 - θ)) * hprojS +
        b2 ^ 2 * Real.sin_sq_add_cos_sq (ω * tau2 - θ) -
        b1 ^ 2 * Real.sin_sq_add_cos_sq (ω * tau1 - θ)
    have hsin1_sq : Real.sin (ω * tau1 - θ) ^ 2 = Real.sin g1 ^ 2 := by
      linear_combination Real.sin_sq_add_cos_sq (ω * tau1 - θ) - Real.sin_sq_add_cos_sq g1 -
        (Real.cos (ω * tau1 - θ) + Real.cos g1) * hcos1
    rcases mul_eq_zero.mp (by linarith : (Real.sin (ω * tau1 - θ) + Real.sin g1) *
        (Real.sin (ω * tau1 - θ) - Real.sin g1) = 0) with h | h
    · left
      have hs1 : Real.sin (ω * tau1 - θ) = Real.sin (-g1) := by rw [Real.sin_neg]; linarith
      have hs2 : Real.sin (ω * tau2 - θ) = Real.sin g2 := sub_eq_zero.mp
        ((mul_eq_zero.mp (by linear_combination hprojS - b1 * (by linarith :
          Real.sin (ω * tau1 - θ) = -Real.sin g1) + hsin_eq :
          b2 * (Real.sin (ω * tau2 - θ) - Real.sin g2) = 0)).resolve_left hb2.ne')
      obtain ⟨k1, hk1⟩ := exists_shift_of_rel_cos_sin hω (by rwa [Real.cos_neg]) hs1
      obtain ⟨k2, hk2⟩ := exists_shift_of_rel_cos_sin hω hcos2 hs2
      exact ⟨k1, k2, by rw [hopfTau1_def]; linarith, by rw [hopfTau2_def]; linarith⟩
    · right
      have hs1 : Real.sin (ω * tau1 - θ) = Real.sin g1 := by linarith
      have hs2 : Real.sin (ω * tau2 - θ) = Real.sin (-g2) := by
        rw [Real.sin_neg]
        linarith [(mul_eq_zero.mp (by linear_combination hprojS - b1 * hs1 - hsin_eq :
          b2 * (Real.sin (ω * tau2 - θ) + Real.sin g2) = 0)).resolve_left hb2.ne']
      obtain ⟨k1, hk1⟩ := exists_shift_of_rel_cos_sin hω hcos1 hs1
      obtain ⟨k2, hk2⟩ := exists_shift_of_rel_cos_sin hω (by rwa [Real.cos_neg]) hs2
      exact ⟨k1, k2, by rw [hopfTau1Conj_def]; linarith, by rw [hopfTau2Conj_def]; linarith⟩
  · rintro ⟨⟨hlo, hhi⟩, ⟨k1, k2, rfl, rfl⟩ | ⟨k1, k2, rfl, rfl⟩⟩
    · rw [charQuasiPoly_shift_pair hω.ne' k1 k2]
      exact charQuasiPoly_hopfTau_eq_zero hω ha1 hb1 hb2 hlo hhi
    · rw [charQuasiPoly_shift_pair hω.ne' k1 k2]
      exact charQuasiPoly_hopfTauConj_eq_zero hω ha1 hb1 hb2 hlo hhi

/-- At any strictly interior admissible frequency `ω > 0` with `α₀ < ω²` and
`|β₁ - β₂| < R(ω) < β₁ + β₂`, the printed parametric formulas `(printedHopfTau1, printedHopfTau2)`
fail to solve `χ(iω) = 0`. -/
theorem charQuasiPoly_printedHopf_ne_zero {a1 a0 b1 b2 ω : ℝ}
    (hω : 0 < ω) (ha1 : 0 < a1) (hb1 : 0 < b1) (hb2 : 0 < b2) (hdom : a0 < ω ^ 2)
    (hlo : |b1 - b2| < hopfModulus a1 a0 ω) (hhi : hopfModulus a1 a0 ω < b1 + b2) :
    charQuasiPoly a1 a0 b1 b2 (printedHopfTau1 a1 a0 b1 b2 ω)
      (printedHopfTau2 a1 a0 b1 b2 ω) (Complex.I * (ω : ℂ)) ≠ 0 := by
  intro hzero
  set R := hopfModulus a1 a0 ω; set θ := hopfPhase a1 a0 ω
  have hRpos : 0 < R := hopfModulus_pos ha1 hω
  have hRsq : R ^ 2 = (ω ^ 2 - a0) ^ 2 + a1 ^ 2 * ω ^ 2 := hopfModulus_sq a1 a0 ω
  obtain ⟨hcosθ, hsinθ⟩ := hopfPhase_cos_sin (a0 := a0) ha1 hω
  change Real.cos θ = (ω ^ 2 - a0) / R at hcosθ
  change Real.sin θ = a1 * ω / R at hsinθ
  have hθ_eq : θ = Real.arctan (a1 * ω / (ω ^ 2 - a0)) := hopfPhase_eq_arctan ha1 hω hdom
  obtain ⟨hm1, hm2⟩ := cos_arccos_arg_mem hb1 hb2 hRpos hlo.le hhi.le
  obtain ⟨hsum, _⟩ := triangle_law_of_cosines_identities hb1 hb2 hRpos hlo.le hhi.le
  set x1 := (b1 ^ 2 + R ^ 2 - b2 ^ 2) / (2 * b1 * R)
  set x2 := (b2 ^ 2 + R ^ 2 - b1 ^ 2) / (2 * b2 * R)
  have harg1 : (b2 ^ 2 - b1 ^ 2 - (ω ^ 2 - a0) ^ 2 - a1 ^ 2 * ω ^ 2) / (2 * b1 * R) = -x1 := by
    simp only [x1]; rw [hRsq]; field_simp [hb1.ne', hRpos.ne']; ring
  have harg2 : (b1 ^ 2 - b2 ^ 2 - (ω ^ 2 - a0) ^ 2 - a1 ^ 2 * ω ^ 2) / (2 * b2 * R) = -x2 := by
    simp only [x2]; rw [hRsq]; field_simp [hb2.ne', hRpos.ne']; ring
  obtain ⟨hre, him⟩ := (charQuasiPoly_I_mul_eq_zero_iff a1 a0 b1 b2
    (printedHopfTau1 a1 a0 b1 b2 ω) (printedHopfTau2 a1 a0 b1 b2 ω) ω).mp hzero
  have h1 : ω * printedHopfTau1 a1 a0 b1 b2 ω = θ + Real.arccos (-x1) := by
    rw [printedHopfTau1_def, ← hθ_eq, harg1]; field_simp [hω.ne']
  have h2 : ω * printedHopfTau2 a1 a0 b1 b2 ω = θ + Real.arccos (-x2) := by
    rw [printedHopfTau2_def, ← hθ_eq, harg2]; field_simp [hω.ne']
  rw [h1, h2] at hre him
  have hRcos : R * Real.cos θ = ω ^ 2 - a0 := by rw [hcosθ]; field_simp [hRpos.ne']
  have hRsin : R * Real.sin θ = a1 * ω := by rw [hsinθ]; field_simp [hRpos.ne']
  have hprojC : b1 * Real.cos (Real.arccos (-x1)) + b2 * Real.cos (Real.arccos (-x2)) = R := by
    have hrot : ∀ y : ℝ, Real.cos (θ + y) * Real.cos θ + Real.sin (θ + y) * Real.sin θ =
        Real.cos y := fun y ↦ by
      rw [Real.cos_add, Real.sin_add]; linear_combination Real.cos y * Real.sin_sq_add_cos_sq θ
    linear_combination -b1 * hrot (Real.arccos (-x1)) - b2 * hrot (Real.arccos (-x2)) +
      Real.cos θ * hre + Real.sin θ * him - Real.cos θ * hRcos - Real.sin θ * hRsin +
      R * Real.sin_sq_add_cos_sq θ
  rw [Real.cos_arccos (by linarith [hm1.2]) (by linarith [hm1.1]),
    Real.cos_arccos (by linarith [hm2.2]) (by linarith [hm2.1])] at hprojC
  have hsum_x : b1 * x1 + b2 * x2 = R := by
    simpa [Real.cos_arccos hm1.1 hm1.2, Real.cos_arccos hm2.1 hm2.2] using hsum
  linarith

/-! ### 4. Boundary Frequencies `ω_G, ω_I`, Boundary Delays, and Erratum 2 -/

/-- Boundary frequency `ω_G` where `τ_G = 0` (`τ₁ = τ₂`). -/
noncomputable def omegaG (a1 a0 b1 b2 : ℝ) : ℝ :=
  Real.sqrt (a0 - a1 ^ 2 / 2 + Real.sqrt ((a0 - a1 ^ 2 / 2) ^ 2 + (b1 + b2) ^ 2 - a0 ^ 2))

theorem omegaG_def (a1 a0 b1 b2 : ℝ) : omegaG a1 a0 b1 b2 =
    Real.sqrt (a0 - a1 ^ 2 / 2 + Real.sqrt ((a0 - a1 ^ 2 / 2) ^ 2 + (b1 + b2) ^ 2 - a0 ^ 2)) := by
  rfl

/-- Printed boundary frequency `ω_I` with `- α₀²` instead of `- (α₀ + β₁)²` inside the radical. -/
noncomputable def printedOmegaI (a1 a0 b1 b2 : ℝ) : ℝ :=
  Real.sqrt (a0 + b1 - a1 ^ 2 / 2 + Real.sqrt ((a0 + b1 - a1 ^ 2 / 2) ^ 2 + b2 ^ 2 - a0 ^ 2))

theorem printedOmegaI_def (a1 a0 b1 b2 : ℝ) : printedOmegaI a1 a0 b1 b2 =
    Real.sqrt (a0 + b1 - a1 ^ 2 / 2 +
      Real.sqrt ((a0 + b1 - a1 ^ 2 / 2) ^ 2 + b2 ^ 2 - a0 ^ 2)) := by rfl

/-- Repaired boundary frequency `ω_I` where `τ_I = 0` (`τ₁ = 0`). -/
noncomputable def omegaI (a1 a0 b1 b2 : ℝ) : ℝ :=
  Real.sqrt (a0 + b1 - a1 ^ 2 / 2 +
    Real.sqrt ((a0 + b1 - a1 ^ 2 / 2) ^ 2 + b2 ^ 2 - (a0 + b1) ^ 2))

theorem omegaI_def (a1 a0 b1 b2 : ℝ) : omegaI a1 a0 b1 b2 =
    Real.sqrt (a0 + b1 - a1 ^ 2 / 2 +
      Real.sqrt ((a0 + b1 - a1 ^ 2 / 2) ^ 2 + b2 ^ 2 - (a0 + b1) ^ 2)) := by rfl

/-- Boundary delay `τ_I(ω_G)` at `τ_G = 0` indexed by integer branch `k`. -/
noncomputable def tauIAtOmegaG (a1 a0 b1 b2 : ℝ) (k : ℤ) : ℝ :=
  (1 / omegaG a1 a0 b1 b2) *
    Real.arctan (a1 * omegaG a1 a0 b1 b2 / (omegaG a1 a0 b1 b2 ^ 2 - a0)) +
    2 * Real.pi * k / omegaG a1 a0 b1 b2

theorem tauIAtOmegaG_def (a1 a0 b1 b2 : ℝ) (k : ℤ) : tauIAtOmegaG a1 a0 b1 b2 k =
    (1 / omegaG a1 a0 b1 b2) *
      Real.arctan (a1 * omegaG a1 a0 b1 b2 / (omegaG a1 a0 b1 b2 ^ 2 - a0)) +
    2 * Real.pi * k / omegaG a1 a0 b1 b2 := by rfl

/-- Boundary delay `τ_G(ω_I)` at `τ_I = 0` indexed by integer branch `l`. -/
noncomputable def tauGAtOmegaI (a1 a0 b1 b2 : ℝ) (l : ℤ) : ℝ :=
  (1 / omegaI a1 a0 b1 b2) *
    Real.arctan (a1 * omegaI a1 a0 b1 b2 / (omegaI a1 a0 b1 b2 ^ 2 - a0 - b1)) +
    2 * Real.pi * l / omegaI a1 a0 b1 b2

theorem tauGAtOmegaI_def (a1 a0 b1 b2 : ℝ) (l : ℤ) : tauGAtOmegaI a1 a0 b1 b2 l =
    (1 / omegaI a1 a0 b1 b2) *
      Real.arctan (a1 * omegaI a1 a0 b1 b2 / (omegaI a1 a0 b1 b2 ^ 2 - a0 - b1)) +
    2 * Real.pi * l / omegaI a1 a0 b1 b2 := by rfl

private lemma biquadratic_pos_root_iff {a1 c B ω : ℝ} (hcB : |c| < B) (hω : 0 < ω) :
    (ω ^ 2 - c) ^ 2 + a1 ^ 2 * ω ^ 2 = B ^ 2 ↔
      ω = Real.sqrt (c - a1 ^ 2 / 2 + Real.sqrt ((c - a1 ^ 2 / 2) ^ 2 + B ^ 2 - c ^ 2)) := by
  have hB2_gt : c ^ 2 < B ^ 2 := by
    simpa [sq_abs] using sq_lt_sq.mpr (lt_of_lt_of_le hcB (le_abs_self B))
  set p := c - a1 ^ 2 / 2; set disc := p ^ 2 + B ^ 2 - c ^ 2
  have hdisc_pos : 0 < disc := by have := sq_nonneg p; linarith
  have hsqrt_gt : |p| < Real.sqrt disc := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg p) (by linarith)
  have hrad_pos : 0 < p + Real.sqrt disc := by linarith [(abs_lt.mp hsqrt_gt).1]
  have hquad_iff : (ω ^ 2 - c) ^ 2 + a1 ^ 2 * ω ^ 2 = B ^ 2 ↔ ω ^ 2 = p + Real.sqrt disc := by
    have hcomp : (ω ^ 2 - c) ^ 2 + a1 ^ 2 * ω ^ 2 - B ^ 2 = (ω ^ 2 - p) ^ 2 - disc := by
      simp only [p, disc]; ring
    refine ⟨fun heq ↦ ?_, fun hsq ↦ ?_⟩
    · have hsq : (ω ^ 2 - p) ^ 2 = Real.sqrt disc ^ 2 := by rw [Real.sq_sqrt hdisc_pos.le]; linarith
      rcases mul_eq_zero.mp (by linarith :
          (ω ^ 2 - p - Real.sqrt disc) * (ω ^ 2 - p + Real.sqrt disc) = 0) with h | h
      · linarith
      · have hneg : p - Real.sqrt disc < 0 := by linarith [(abs_lt.mp hsqrt_gt).2]
        nlinarith
    · have : (ω ^ 2 - p) ^ 2 = disc := by rw [hsq, add_sub_cancel_left, Real.sq_sqrt hdisc_pos.le]
      linarith
  rw [hquad_iff]
  exact ⟨fun h ↦ by rw [← h, Real.sqrt_sq hω.le], fun h ↦ by rw [h, Real.sq_sqrt hrad_pos.le]⟩

private lemma biquadratic_root_pos {a1 c B : ℝ} (hcB : |c| < B) :
    0 < Real.sqrt (c - a1 ^ 2 / 2 + Real.sqrt ((c - a1 ^ 2 / 2) ^ 2 + B ^ 2 - c ^ 2)) := by
  have hB2_gt : c ^ 2 < B ^ 2 := by
    simpa [sq_abs] using sq_lt_sq.mpr (lt_of_lt_of_le hcB (le_abs_self B))
  set p := c - a1 ^ 2 / 2
  have hsqrt_gt : |p| < Real.sqrt (p ^ 2 + B ^ 2 - c ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg p) (by linarith)
  exact Real.sqrt_pos.mpr (by linarith [(abs_lt.mp hsqrt_gt).1])

private lemma biquadratic_root_sq_gt {a1 c B : ℝ} (hcB : |c| < B)
    (hquad : a1 ^ 2 * c + c ^ 2 < B ^ 2) :
    c < Real.sqrt (c - a1 ^ 2 / 2 + Real.sqrt ((c - a1 ^ 2 / 2) ^ 2 + B ^ 2 - c ^ 2)) ^ 2 := by
  have hrad_pos : 0 < c - a1 ^ 2 / 2 + Real.sqrt ((c - a1 ^ 2 / 2) ^ 2 + B ^ 2 - c ^ 2) :=
    Real.sqrt_pos.mp (biquadratic_root_pos (a1 := a1) hcB)
  rw [Real.sq_sqrt hrad_pos.le]
  have h2 := Real.sqrt_lt_sqrt (sq_nonneg (a1 ^ 2 / 2))
    (by nlinarith : (a1 ^ 2 / 2) ^ 2 < (c - a1 ^ 2 / 2) ^ 2 + B ^ 2 - c ^ 2)
  rw [Real.sqrt_sq (by positivity)] at h2; linarith

private lemma single_delay_existence_iff {a1 c B ω : ℝ} (hB : 0 < B) (hω : 0 < ω) :
    (∃ τ : ℝ, B * Real.cos (ω * τ) = ω ^ 2 - c ∧ B * Real.sin (ω * τ) = a1 * ω) ↔
      (ω ^ 2 - c) ^ 2 + a1 ^ 2 * ω ^ 2 = B ^ 2 := by
  refine ⟨fun ⟨τ, hre, him⟩ ↦ ?_, fun hsq ↦ ?_⟩
  · linear_combination -(ω ^ 2 - c + B * Real.cos (ω * τ)) * hre -
      (a1 * ω + B * Real.sin (ω * τ)) * him + B ^ 2 * Real.sin_sq_add_cos_sq (ω * τ)
  · have hmem : (ω ^ 2 - c) / B ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.mem_Icc, le_div_iff₀ hB, div_le_iff₀ hB]
      have : (ω ^ 2 - c) ^ 2 ≤ B ^ 2 := by nlinarith
      exact ⟨by nlinarith, by nlinarith⟩
    let φ := if 0 ≤ a1 then Real.arccos ((ω ^ 2 - c) / B) else -Real.arccos ((ω ^ 2 - c) / B)
    refine ⟨φ / ω, ?_, ?_⟩
    · rw [mul_div_cancel₀ φ hω.ne']
      have hcos : Real.cos φ = (ω ^ 2 - c) / B := by
        by_cases ha1 : 0 ≤ a1 <;> simp [φ, ha1, Real.cos_neg, Real.cos_arccos hmem.1 hmem.2]
      rw [hcos]; field_simp [hB.ne']
    · rw [mul_div_cancel₀ φ hω.ne']
      have hsub : 1 - ((ω ^ 2 - c) / B) ^ 2 = (a1 * ω / B) ^ 2 := by field_simp [hB.ne']; linarith
      have hsin : Real.sin φ = a1 * ω / B := by
        by_cases ha1 : 0 ≤ a1
        · simp only [φ, ha1, ↓reduceIte, Real.sin_arccos, hsub]; exact Real.sqrt_sq (by positivity)
        · push Not at ha1
          simp only [φ, ha1.not_ge, ↓reduceIte, Real.sin_neg, Real.sin_arccos, hsub]
          rw [Real.sqrt_sq_eq_abs, abs_of_neg (div_neg_of_neg_of_pos
            (mul_neg_of_neg_of_pos ha1 hω) hB), neg_neg]
      rw [hsin]; field_simp [hB.ne']

/-- Positivity of the upper boundary frequency `ω_G` whenever `|α₀| < β₁ + β₂`. -/
theorem omegaG_pos {a1 a0 b1 b2 : ℝ} (h : |a0| < b1 + b2) : 0 < omegaG a1 a0 b1 b2 :=
  biquadratic_root_pos h

/-- Positivity of the repaired lower boundary frequency `ω_I` whenever `|α₀ + β₁| < β₂`. -/
theorem omegaI_pos {a1 a0 b1 b2 : ℝ} (h : |a0 + b1| < b2) : 0 < omegaI a1 a0 b1 b2 :=
  biquadratic_root_pos h

/-- At `ω = ω_G`, the Hopf modulus equals `β₁ + β₂`. -/
theorem hopfModulus_omegaG {a1 a0 b1 b2 : ℝ} (h : |a0| < b1 + b2) :
    hopfModulus a1 a0 (omegaG a1 a0 b1 b2) = b1 + b2 := by
  have hBpos : 0 < b1 + b2 := lt_of_le_of_lt (abs_nonneg _) h
  have hsq : (omegaG a1 a0 b1 b2 ^ 2 - a0) ^ 2 + a1 ^ 2 * omegaG a1 a0 b1 b2 ^ 2 =
      (b1 + b2) ^ 2 :=
    (biquadratic_pos_root_iff (a1 := a1) h (omegaG_pos (a1 := a1) h)).mpr (omegaG_def a1 a0 b1 b2)
  rw [hopfModulus_def, hsq, Real.sqrt_sq hBpos.le]

/-- Sufficient condition `α₁² α₀ + α₀² < (β₁ + β₂)²` ensuring `α₀ < ω_G²`. -/
theorem omegaG_sq_gt {a1 a0 b1 b2 : ℝ} (h : |a0| < b1 + b2)
    (hquad : a1 ^ 2 * a0 + a0 ^ 2 < (b1 + b2) ^ 2) : a0 < omegaG a1 a0 b1 b2 ^ 2 :=
  biquadratic_root_sq_gt h hquad

/-- Sufficient condition `α₁² (α₀ + β₁) + (α₀ + β₁)² < β₂²` ensuring `α₀ + β₁ < ω_I²`. -/
theorem omegaI_sq_gt {a1 a0 b1 b2 : ℝ} (h : |a0 + b1| < b2)
    (hquad : a1 ^ 2 * (a0 + b1) + (a0 + b1) ^ 2 < b2 ^ 2) : a0 + b1 < omegaI a1 a0 b1 b2 ^ 2 :=
  biquadratic_root_sq_gt h hquad

/-- Characterization of the `τ_G = 0` boundary (`τ₁ = τ₂ = τ_I`): for `|α₀| < β₁ + β₂` and
`ω > 0`, there exists `τ_I ∈ ℝ` with `χ(iω) = 0` at `(τ_I, τ_I)` iff `ω = ω_G`. -/
theorem exists_tauI_charQuasiPoly_tauG_zero_iff {a1 a0 b1 b2 ω : ℝ}
    (h : |a0| < b1 + b2) (hω : 0 < ω) :
    (∃ tauI : ℝ, charQuasiPoly a1 a0 b1 b2 tauI tauI (Complex.I * (ω : ℂ)) = 0) ↔
      ω = omegaG a1 a0 b1 b2 := by
  have hBpos : 0 < b1 + b2 := lt_of_le_of_lt (abs_nonneg _) h
  rw [omegaG_def, ← biquadratic_pos_root_iff (a1 := a1) h hω,
    ← single_delay_existence_iff (a1 := a1) hBpos hω]
  exact exists_congr fun tauI ↦ by rw [charQuasiPoly_I_mul_eq_zero_iff, ← add_mul, ← add_mul]

/-- Exact root theorem for `tauIAtOmegaG` at `ω = ω_G`. -/
theorem charQuasiPoly_tauIAtOmegaG_eq_zero {a1 a0 b1 b2 : ℝ}
    (ha1 : 0 < a1) (h : |a0| < b1 + b2) (hdom : a0 < omegaG a1 a0 b1 b2 ^ 2) (k : ℤ) :
    charQuasiPoly a1 a0 b1 b2 (tauIAtOmegaG a1 a0 b1 b2 k) (tauIAtOmegaG a1 a0 b1 b2 k)
      (Complex.I * (omegaG a1 a0 b1 b2 : ℂ)) = 0 := by
  have hω := omegaG_pos (a1 := a1) h; have hBpos : 0 < b1 + b2 := lt_of_le_of_lt (abs_nonneg _) h
  obtain ⟨hcosθ, hsinθ⟩ := hopfPhase_cos_sin (a0 := a0) ha1 hω
  rw [hopfModulus_omegaG (a1 := a1) h] at hcosθ hsinθ
  rw [tauIAtOmegaG_def, charQuasiPoly_shift_pair hω.ne' k k, charQuasiPoly_I_mul_eq_zero_iff,
    ← hopfPhase_eq_arctan ha1 hω hdom, show omegaG a1 a0 b1 b2 *
      ((1 / omegaG a1 a0 b1 b2) * hopfPhase a1 a0 (omegaG a1 a0 b1 b2)) =
      hopfPhase a1 a0 (omegaG a1 a0 b1 b2) by field_simp [hω.ne'],
    ← add_mul, ← add_mul, hcosθ, hsinθ]
  exact ⟨by field_simp [hBpos.ne'], by field_simp [hBpos.ne']⟩

/-- At `ω = ω_G`, the primary Hopf curve `H(ω_G)` hits the axis `τ_G = 0` at
`τ_I = tauIAtOmegaG a1 a0 b1 b2 0 > 0`. -/
theorem hopfCurve_at_omegaG {a1 a0 b1 b2 : ℝ}
    (ha1 : 0 < a1) (hb1 : 0 < b1) (hb2 : 0 < b2)
    (h : |a0| < b1 + b2) (hdom : a0 < omegaG a1 a0 b1 b2 ^ 2) :
    (hopfCurve a1 a0 b1 b2 (omegaG a1 a0 b1 b2)).2 = 0 ∧
      (hopfCurve a1 a0 b1 b2 (omegaG a1 a0 b1 b2)).1 = tauIAtOmegaG a1 a0 b1 b2 0 ∧
      0 < tauIAtOmegaG a1 a0 b1 b2 0 := by
  have hω := omegaG_pos (a1 := a1) h; have hR := hopfModulus_omegaG (a1 := a1) h
  have hθ := hopfPhase_eq_arctan ha1 hω hdom
  have ha1_eq : (b1 ^ 2 + (b1 + b2) ^ 2 - b2 ^ 2) / (2 * b1 * (b1 + b2)) = 1 := by
    field_simp [hb1.ne', (by positivity : b1 + b2 ≠ 0)]; ring
  have ha2_eq : (b2 ^ 2 + (b1 + b2) ^ 2 - b1 ^ 2) / (2 * b2 * (b1 + b2)) = 1 := by
    field_simp [hb2.ne', (by positivity : b1 + b2 ≠ 0)]; ring
  have ht1 : hopfTau1 a1 a0 b1 b2 (omegaG a1 a0 b1 b2) = tauIAtOmegaG a1 a0 b1 b2 0 := by
    rw [hopfTau1_def, hR, ha1_eq, Real.arccos_one, sub_zero, hθ, tauIAtOmegaG_def]; simp
  have ht2 : hopfTau2 a1 a0 b1 b2 (omegaG a1 a0 b1 b2) = tauIAtOmegaG a1 a0 b1 b2 0 := by
    rw [hopfTau2_def, hR, ha2_eq, Real.arccos_one, add_zero, hθ, tauIAtOmegaG_def]; simp
  have hpos : 0 < tauIAtOmegaG a1 a0 b1 b2 0 := by
    rw [tauIAtOmegaG_def]; simp only [Int.cast_zero, mul_zero, zero_div, add_zero]
    have := Real.arctan_zero ▸
      Real.arctan_strictMono (div_pos (mul_pos ha1 hω) (sub_pos.mpr hdom))
    positivity
  exact ⟨by rw [hopfCurve_snd, ht1, ht2, sub_self], by rw [hopfCurve_fst, ht1], hpos⟩

/-- Characterization of the `τ_I = 0` boundary (`τ₁ = 0`, `τ₂ = τ_G`): for `|α₀ + β₁| < β₂` and
`ω > 0`, there exists `τ_G ∈ ℝ` with `χ(iω) = 0` at `(0, τ_G)` iff `ω = ω_I`. -/
theorem exists_tauG_charQuasiPoly_tauI_zero_iff {a1 a0 b1 b2 ω : ℝ}
    (h : |a0 + b1| < b2) (hω : 0 < ω) :
    (∃ tauG : ℝ, charQuasiPoly a1 a0 b1 b2 0 tauG (Complex.I * (ω : ℂ)) = 0) ↔
      ω = omegaI a1 a0 b1 b2 := by
  have hb2 : 0 < b2 := lt_of_le_of_lt (abs_nonneg _) h
  rw [omegaI_def, ← biquadratic_pos_root_iff (a1 := a1) h hω,
    ← single_delay_existence_iff (a1 := a1) hb2 hω]
  refine exists_congr fun tauG ↦ ?_
  rw [charQuasiPoly_I_mul_eq_zero_iff]
  simp only [mul_zero, Real.cos_zero, mul_one, Real.sin_zero, zero_add]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩⟩

/-- Exact root theorem for `tauGAtOmegaI` at the repaired frequency `ω_I`. -/
theorem charQuasiPoly_tauGAtOmegaI_eq_zero {a1 a0 b1 b2 : ℝ}
    (ha1 : 0 < a1) (h : |a0 + b1| < b2) (hdom : a0 + b1 < omegaI a1 a0 b1 b2 ^ 2) (l : ℤ) :
    charQuasiPoly a1 a0 b1 b2 0 (tauGAtOmegaI a1 a0 b1 b2 l)
      (Complex.I * (omegaI a1 a0 b1 b2 : ℂ)) = 0 := by
  have hω := omegaI_pos (a1 := a1) h; have hb2 : 0 < b2 := lt_of_le_of_lt (abs_nonneg _) h
  have hsq := (biquadratic_pos_root_iff (a1 := a1) h hω).mpr (omegaI_def a1 a0 b1 b2)
  have hR' : hopfModulus a1 (a0 + b1) (omegaI a1 a0 b1 b2) = b2 := by
    rw [hopfModulus_def, hsq, Real.sqrt_sq hb2.le]
  obtain ⟨hcosθ, hsinθ⟩ := hopfPhase_cos_sin (a0 := a0 + b1) ha1 hω
  rw [hR'] at hcosθ hsinθ
  rw [tauGAtOmegaI_def, show (0 : ℝ) = 0 + 2 * Real.pi * ↑(0 : ℤ) / omegaI a1 a0 b1 b2 by simp,
    charQuasiPoly_shift_pair hω.ne' 0 l, charQuasiPoly_I_mul_eq_zero_iff]
  simp only [mul_zero, Real.cos_zero, mul_one, Real.sin_zero, zero_add]
  rw [show omegaI a1 a0 b1 b2 ^ 2 - a0 - b1 = omegaI a1 a0 b1 b2 ^ 2 - (a0 + b1) by ring,
    ← hopfPhase_eq_arctan ha1 hω hdom, show omegaI a1 a0 b1 b2 *
      ((1 / omegaI a1 a0 b1 b2) * hopfPhase a1 (a0 + b1) (omegaI a1 a0 b1 b2)) =
      hopfPhase a1 (a0 + b1) (omegaI a1 a0 b1 b2) by field_simp [hω.ne'],
    hcosθ, hsinθ]
  exact ⟨by field_simp [hb2.ne']; ring, by field_simp [hb2.ne']⟩

/-- At `ω = ω_I`, the primary Hopf curve `H(ω_I)` hits the axis `τ_I = 0` at
`τ_G = tauGAtOmegaI a1 a0 b1 b2 0 > 0`. -/
theorem hopfCurve_at_omegaI {a1 a0 b1 b2 : ℝ}
    (ha1 : 0 < a1) (hb1 : 0 < b1) (h : |a0 + b1| < b2)
    (hdom : a0 + b1 < omegaI a1 a0 b1 b2 ^ 2) :
    (hopfCurve a1 a0 b1 b2 (omegaI a1 a0 b1 b2)).1 = 0 ∧
      (hopfCurve a1 a0 b1 b2 (omegaI a1 a0 b1 b2)).2 = tauGAtOmegaI a1 a0 b1 b2 0 ∧
      0 < tauGAtOmegaI a1 a0 b1 b2 0 := by
  have hω := omegaI_pos (a1 := a1) h; have hb2 : 0 < b2 := lt_of_le_of_lt (abs_nonneg _) h
  set ω := omegaI a1 a0 b1 b2
  have hRpos : 0 < hopfModulus a1 a0 ω := hopfModulus_pos ha1 hω
  have hRsq := hopfModulus_sq a1 a0 ω
  have hsqI : (ω ^ 2 - (a0 + b1)) ^ 2 + a1 ^ 2 * ω ^ 2 = b2 ^ 2 :=
    (biquadratic_pos_root_iff (a1 := a1) h hω).mpr (omegaI_def a1 a0 b1 b2)
  have hcos_eq : (b1 ^ 2 + hopfModulus a1 a0 ω ^ 2 - b2 ^ 2) / (2 * b1 * hopfModulus a1 a0 ω) =
      (ω ^ 2 - a0) / hopfModulus a1 a0 ω := by
    field_simp [hb1.ne', hRpos.ne']; linear_combination hRsq + hsqI
  have ht1 : hopfTau1 a1 a0 b1 b2 ω = 0 := by
    rw [hopfTau1_def, hcos_eq, ← hopfPhase_def, sub_self, mul_zero]
  have hdom0 : a0 < ω ^ 2 := by linarith
  have hθ_pos : 0 < hopfPhase a1 a0 ω := by
    rw [hopfPhase_eq_arctan ha1 hω hdom0, ← Real.arctan_zero]
    exact Real.arctan_strictMono (div_pos (mul_pos ha1 hω) (sub_pos.mpr hdom0))
  have hθI_lt : hopfPhase a1 (a0 + b1) ω < Real.pi / 2 := by
    rw [hopfPhase_eq_arctan ha1 hω hdom]; exact Real.arctan_lt_pi_div_two _
  have hθ_lt_θI : hopfPhase a1 a0 ω < hopfPhase a1 (a0 + b1) ω := by
    rw [hopfPhase_eq_arctan ha1 hω hdom0, hopfPhase_eq_arctan ha1 hω hdom]
    exact Real.arctan_strictMono
      (div_lt_div_of_pos_left (mul_pos ha1 hω) (sub_pos.mpr hdom) (by linarith))
  obtain ⟨hc1, hs1⟩ := hopfPhase_cos_sin (a0 := a0) ha1 hω
  obtain ⟨hc2, hs2⟩ := hopfPhase_cos_sin (a0 := a0 + b1) ha1 hω
  rw [show hopfModulus a1 (a0 + b1) ω = b2 by rw [hopfModulus_def, hsqI, Real.sqrt_sq hb2.le]]
    at hc2 hs2
  have hdiff_cos : Real.cos (hopfPhase a1 (a0 + b1) ω - hopfPhase a1 a0 ω) =
      (b2 ^ 2 + hopfModulus a1 a0 ω ^ 2 - b1 ^ 2) / (2 * b2 * hopfModulus a1 a0 ω) := by
    rw [Real.cos_sub, hc2, hc1, hs2, hs1]
    field_simp [hb2.ne', hRpos.ne']; linear_combination -hRsq + hsqI
  have harccos : Real.arccos
      ((b2 ^ 2 + hopfModulus a1 a0 ω ^ 2 - b1 ^ 2) / (2 * b2 * hopfModulus a1 a0 ω)) =
      hopfPhase a1 (a0 + b1) ω - hopfPhase a1 a0 ω :=
    hdiff_cos ▸ Real.arccos_cos (by linarith) (by linarith)
  have ht2 : hopfTau2 a1 a0 b1 b2 ω = tauGAtOmegaI a1 a0 b1 b2 0 := by
    rw [hopfTau2_def, harccos, add_sub_cancel, hopfPhase_eq_arctan ha1 hω hdom, tauGAtOmegaI_def]
    simp only [Int.cast_zero, mul_zero, zero_div, add_zero]; congr 2; ring
  have hpos : 0 < tauGAtOmegaI a1 a0 b1 b2 0 := by
    rw [tauGAtOmegaI_def]; simp only [Int.cast_zero, mul_zero, zero_div, add_zero]
    have : 0 < ω ^ 2 - a0 - b1 := by linarith
    have := Real.arctan_zero ▸ Real.arctan_strictMono (div_pos (mul_pos ha1 hω) this)
    positivity
  exact ⟨by rw [hopfCurve_fst, ht1], by rw [hopfCurve_snd, ht1, ht2, sub_zero], hpos⟩

/-- Whenever `0 < α₀`, `0 < β₁`, and `α₀ + β₁ < β₂`, the printed formula `printedOmegaI` strictly
exceeds `omegaI`, so no real delay `τ_G` satisfies `χ(i · printedOmegaI) = 0` at `τ_I = 0`. -/
theorem charQuasiPoly_printedOmegaI_ne_zero {a1 a0 b1 b2 : ℝ}
    (ha0 : 0 < a0) (hb1 : 0 < b1) (hlt : a0 + b1 < b2) (tauG : ℝ) :
    charQuasiPoly a1 a0 b1 b2 0 tauG (Complex.I * (printedOmegaI a1 a0 b1 b2 : ℂ)) ≠ 0 := by
  have habs : |a0 + b1| < b2 := by rw [abs_of_pos (by linarith)]; exact hlt
  set p := a0 + b1 - a1 ^ 2 / 2
  have hdisc1_nn : 0 ≤ p ^ 2 + b2 ^ 2 - (a0 + b1) ^ 2 := by
    have h1 := sq_nonneg p; have h2 : (a0 + b1) ^ 2 < b2 ^ 2 := by nlinarith
    linarith
  have hsqrt_lt := Real.sqrt_lt_sqrt hdisc1_nn
    (by nlinarith : p ^ 2 + b2 ^ 2 - (a0 + b1) ^ 2 < p ^ 2 + b2 ^ 2 - a0 ^ 2)
  have hrad1_pos : 0 < p + Real.sqrt (p ^ 2 + b2 ^ 2 - (a0 + b1) ^ 2) :=
    Real.sqrt_pos.mp (omegaI_def a1 a0 b1 b2 ▸ omegaI_pos (a1 := a1) habs)
  have hgt : omegaI a1 a0 b1 b2 < printedOmegaI a1 a0 b1 b2 := by
    rw [omegaI_def, printedOmegaI_def]; exact Real.sqrt_lt_sqrt hrad1_pos.le (by linarith)
  intro hzero
  linarith [(exists_tauG_charQuasiPoly_tauI_zero_iff habs
    (lt_trans (omegaI_pos habs) hgt)).mp ⟨tauG, hzero⟩]

/-! ### 5. Concrete Fasting Hopf Curve and Printed-Formula Counterexamples -/

/-- Fasting upper boundary frequency `ω_G` at `(fastingGStar, fastingIStar)`. -/
noncomputable def fastingOmegaG : ℝ := omegaG fastingAlpha1 fastingAlpha0 fastingBeta1 fastingBeta2
/-- Fasting repaired lower boundary frequency `ω_I` at `(fastingGStar, fastingIStar)`. -/
noncomputable def fastingOmegaI : ℝ := omegaI fastingAlpha1 fastingAlpha0 fastingBeta1 fastingBeta2
/-- Fasting printed lower boundary frequency with `- α₀²` inside the inner radical. -/
noncomputable def fastingPrintedOmegaI : ℝ :=
  printedOmegaI fastingAlpha1 fastingAlpha0 fastingBeta1 fastingBeta2

theorem fastingOmegaG_def :
    fastingOmegaG = omegaG fastingAlpha1 fastingAlpha0 fastingBeta1 fastingBeta2 := by rfl
theorem fastingOmegaI_def :
    fastingOmegaI = omegaI fastingAlpha1 fastingAlpha0 fastingBeta1 fastingBeta2 := by rfl
theorem fastingPrintedOmegaI_def :
    fastingPrintedOmegaI = printedOmegaI fastingAlpha1 fastingAlpha0 fastingBeta1 fastingBeta2 := by
  rfl

private lemma hopfModulus_lt_of_lt {a1 a0 x y : ℝ}
    (ha1 : 0 < a1) (hx : 0 < x) (hsqx : a0 < x ^ 2) (hxy : x < y) :
    hopfModulus a1 a0 x < hopfModulus a1 a0 y := by
  have hsq : hopfModulus a1 a0 x ^ 2 < hopfModulus a1 a0 y ^ 2 := by
    rw [hopfModulus_sq, hopfModulus_sq]
    have h1 : x ^ 2 < y ^ 2 := by nlinarith
    have h2 : (x ^ 2 - a0) ^ 2 < (y ^ 2 - a0) ^ 2 := by nlinarith
    have h3 : a1 ^ 2 * x ^ 2 < a1 ^ 2 * y ^ 2 := by nlinarith [sq_pos_of_pos ha1]
    linarith
  nlinarith [hopfModulus_nonneg a1 a0 x, hopfModulus_nonneg a1 a0 y]

/-- Strict monotonicity of the Hopf modulus on `[ω_I, ω_G]`, exact ordering `0 < ω_I < ω_G`,
admissibility across `[ω_I, ω_G]`, and strict positivity of `(τ_I(ω), τ_G(ω))` on `(ω_I, ω_G)`. -/
theorem omegaI_lt_omegaG_and_admissible {a1 a0 b1 b2 : ℝ}
    (ha1 : 0 < a1) (ha0 : 0 < a0) (hb1 : 0 < b1) (hb2 : 0 < b2)
    (hlt : a0 + b1 < b2) (hquad : a1 ^ 2 * (a0 + b1) + (a0 + b1) ^ 2 < b2 ^ 2) :
    0 < omegaI a1 a0 b1 b2 ∧
      omegaI a1 a0 b1 b2 < omegaG a1 a0 b1 b2 ∧
      (∀ ω ∈ Set.Icc (omegaI a1 a0 b1 b2) (omegaG a1 a0 b1 b2),
        a0 < ω ^ 2 ∧ |b1 - b2| ≤ hopfModulus a1 a0 ω ∧ hopfModulus a1 a0 ω ≤ b1 + b2) ∧
      (∀ ω ∈ Set.Ioo (omegaI a1 a0 b1 b2) (omegaG a1 a0 b1 b2),
        |b1 - b2| < hopfModulus a1 a0 ω ∧ hopfModulus a1 a0 ω < b1 + b2 ∧
        0 < (hopfCurve a1 a0 b1 b2 ω).1 ∧ 0 < (hopfCurve a1 a0 b1 b2 ω).2) := by
  have habsI : |a0 + b1| < b2 := by rw [abs_of_pos (by linarith)]; exact hlt
  have habsG : |a0| < b1 + b2 := by rw [abs_of_pos ha0]; linarith
  have hωI_pos := omegaI_pos (a1 := a1) habsI
  have hωG_pos := omegaG_pos (a1 := a1) habsG
  have hωI_sq := omegaI_sq_gt habsI hquad
  have hsqI : (omegaI a1 a0 b1 b2 ^ 2 - (a0 + b1)) ^ 2 +
      a1 ^ 2 * omegaI a1 a0 b1 b2 ^ 2 = b2 ^ 2 :=
    (biquadratic_pos_root_iff (a1 := a1) habsI hωI_pos).mpr (omegaI_def a1 a0 b1 b2)
  have hRI_expand : hopfModulus a1 a0 (omegaI a1 a0 b1 b2) ^ 2 =
      b2 ^ 2 + 2 * b1 * (omegaI a1 a0 b1 b2 ^ 2 - (a0 + b1)) + b1 ^ 2 := by
    rw [hopfModulus_sq]; linear_combination hsqI
  have hRI_gt : (b2 - b1) ^ 2 < hopfModulus a1 a0 (omegaI a1 a0 b1 b2) ^ 2 := by
    nlinarith only [hRI_expand, hb1, hb2, hωI_sq]
  have hRI_lt : hopfModulus a1 a0 (omegaI a1 a0 b1 b2) ^ 2 < (b1 + b2) ^ 2 := by
    have ha1w : 0 < a1 ^ 2 * omegaI a1 a0 b1 b2 ^ 2 := by positivity
    have hbound : omegaI a1 a0 b1 b2 ^ 2 - (a0 + b1) < b2 := by
      have : (omegaI a1 a0 b1 b2 ^ 2 - (a0 + b1)) ^ 2 < b2 ^ 2 := by linarith
      nlinarith only [this, hb2]
    nlinarith only [hRI_expand, hb1, hbound]
  have hRG_eq : hopfModulus a1 a0 (omegaG a1 a0 b1 b2) = b1 + b2 := hopfModulus_omegaG habsG
  have hωI_lt_G : omegaI a1 a0 b1 b2 < omegaG a1 a0 b1 b2 := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with hEq | hlt'
    · rw [← hEq, hRG_eq] at hRI_lt; exact lt_irrefl _ hRI_lt
    · have hG_quad : a1 ^ 2 * a0 + a0 ^ 2 < (b1 + b2) ^ 2 := by
        nlinarith only [hquad, ha0, hb1, hb2, sq_nonneg a1]
      have hltR := hopfModulus_lt_of_lt ha1 hωG_pos (omegaG_sq_gt habsG hG_quad) hlt'
      rw [hRG_eq] at hltR
      nlinarith only [hltR, hRI_lt, hb1, hb2, hopfModulus_nonneg a1 a0 (omegaI a1 a0 b1 b2)]
  have hRI_abs : |b1 - b2| < hopfModulus a1 a0 (omegaI a1 a0 b1 b2) := by
    rw [abs_of_neg (by linarith)]
    nlinarith only [hRI_gt, hb1, hb2, hopfModulus_nonneg a1 a0 (omegaI a1 a0 b1 b2)]
  have hR_strict : ∀ {x y : ℝ}, omegaI a1 a0 b1 b2 ≤ x → x < y →
      hopfModulus a1 a0 x < hopfModulus a1 a0 y := fun {x y} hx hxy ↦
    hopfModulus_lt_of_lt ha1 (lt_of_lt_of_le hωI_pos hx)
      (by nlinarith only [hωI_sq, hωI_pos, hx, hb1]) hxy
  refine ⟨hωI_pos, hωI_lt_G, ?_, ?_⟩
  · intro ω hω
    exact ⟨by nlinarith only [hωI_sq, hωI_pos, hω.1, hb1],
      (eq_or_lt_of_le hω.1).elim (fun h ↦ h ▸ hRI_abs.le)
        (fun h ↦ (lt_trans hRI_abs (hR_strict le_rfl h)).le),
      (eq_or_lt_of_le hω.2).elim (fun h ↦ h ▸ hRG_eq.le)
        (fun h ↦ hRG_eq ▸ (hR_strict hω.1 h).le)⟩
  · intro ω hω
    have hωpos : 0 < ω := lt_trans hωI_pos hω.1
    have hlo : |b1 - b2| < hopfModulus a1 a0 ω := lt_trans hRI_abs (hR_strict le_rfl hω.1)
    have hhi : hopfModulus a1 a0 ω < b1 + b2 := hRG_eq ▸ hR_strict hω.1.le hω.2
    have hRpos : 0 < hopfModulus a1 a0 ω := hopfModulus_pos ha1 hωpos
    have hRsq := hopfModulus_sq a1 a0 ω
    have hquad_pos : b2 ^ 2 < (ω ^ 2 - (a0 + b1)) ^ 2 + a1 ^ 2 * ω ^ 2 := by
      have h1 : omegaI a1 a0 b1 b2 ^ 2 < ω ^ 2 := by nlinarith only [hωI_pos, hω.1]
      have h2 : (omegaI a1 a0 b1 b2 ^ 2 - (a0 + b1)) ^ 2 < (ω ^ 2 - (a0 + b1)) ^ 2 := by
        nlinarith only [hωI_sq, h1]
      have h3 : a1 ^ 2 * omegaI a1 a0 b1 b2 ^ 2 < a1 ^ 2 * ω ^ 2 := by
        nlinarith only [h1, sq_pos_of_pos ha1]
      linarith
    have harg_lt : (ω ^ 2 - a0) / hopfModulus a1 a0 ω <
        (b1 ^ 2 + hopfModulus a1 a0 ω ^ 2 - b2 ^ 2) / (2 * b1 * hopfModulus a1 a0 ω) := by
      rw [div_lt_div_iff₀ hRpos (by positivity)]
      have hdiff : hopfModulus a1 a0 ω * (b1 ^ 2 + hopfModulus a1 a0 ω ^ 2 - b2 ^ 2) -
          (ω ^ 2 - a0) * (2 * b1 * hopfModulus a1 a0 ω) =
          hopfModulus a1 a0 ω * ((ω ^ 2 - (a0 + b1)) ^ 2 + a1 ^ 2 * ω ^ 2 - b2 ^ 2) := by
        linear_combination hopfModulus a1 a0 ω * hRsq
      nlinarith only [hdiff, hRpos, hquad_pos]
    obtain ⟨hm1, hm2⟩ := cos_arccos_arg_mem hb1 hb2 hRpos hlo.le hhi.le
    have hdom : a0 < ω ^ 2 := by nlinarith only [hωI_sq, hωI_pos, hω.1, hb1]
    have hm_arg0 : -1 ≤ (ω ^ 2 - a0) / hopfModulus a1 a0 ω :=
      by linarith [div_pos (sub_pos.mpr hdom) hRpos]
    have hτ1_pos : 0 < (hopfCurve a1 a0 b1 b2 ω).1 := by
      rw [hopfCurve_fst, hopfTau1_def, hopfPhase_def]
      exact mul_pos (one_div_pos.mpr hωpos)
        (sub_pos.mpr (Real.arccos_lt_arccos hm_arg0 harg_lt hm1.2))
    have hτG_pos : 0 < (hopfCurve a1 a0 b1 b2 ω).2 := by
      rw [hopfCurve_snd, hopfTau2_def, hopfTau1_def]
      obtain ⟨hab1, hab2⟩ := abs_lt.mp hlo
      have hg1_pos : 0 < Real.arccos ((b1 ^ 2 + hopfModulus a1 a0 ω ^ 2 - b2 ^ 2) /
          (2 * b1 * hopfModulus a1 a0 ω)) := by
        rw [← Real.arccos_one]
        exact Real.arccos_lt_arccos hm1.1
          ((div_lt_one (by positivity)).mpr (by nlinarith only [hhi, hab1, hab2, hb1, hb2, hRpos]))
          le_rfl
      have hg2_pos : 0 < Real.arccos ((b2 ^ 2 + hopfModulus a1 a0 ω ^ 2 - b1 ^ 2) /
          (2 * b2 * hopfModulus a1 a0 ω)) := by
        rw [← Real.arccos_one]
        exact Real.arccos_lt_arccos hm2.1
          ((div_lt_one (by positivity)).mpr (by nlinarith only [hhi, hab1, hab2, hb1, hb2, hRpos]))
          le_rfl
      have hring : ∀ p x y : ℝ, (1 / ω) * (p + x) - (1 / ω) * (p - y) = (1 / ω) * (x + y) :=
        fun _ _ _ ↦ by ring
      rw [hring]; positivity
    exact ⟨hlo, hhi, hτ1_pos, hτG_pos⟩

/-- On the physiological fasting equilibrium, at `ω = (fastingOmegaI + fastingOmegaG) / 2`, the
printed pair `(printedHopfTau1, printedHopfTau2)` does not solve `χ(iω) = 0`. -/
theorem fasting_printedHopf_counterexample :
    let ω := (fastingOmegaI + fastingOmegaG) / 2
    0 < ω ∧
      charQuasiPoly fastingAlpha1 fastingAlpha0 fastingBeta1 fastingBeta2
        (printedHopfTau1 fastingAlpha1 fastingAlpha0 fastingBeta1 fastingBeta2 ω)
        (printedHopfTau2 fastingAlpha1 fastingAlpha0 fastingBeta1 fastingBeta2 ω)
        (Complex.I * (ω : ℂ)) ≠ 0 := by
  obtain ⟨_, _, hsum, hquad⟩ := fasting_hopf_param_inequalities
  obtain ⟨hIpos, hIltG, hIcc, hIoo⟩ := omegaI_lt_omegaG_and_admissible
    fastingAlpha1_pos fastingAlpha0_pos fastingBeta1_pos fastingBeta2_pos hsum hquad
  dsimp only
  have hmemIoo : (fastingOmegaI + fastingOmegaG) / 2 ∈
      Set.Ioo (omegaI fastingAlpha1 fastingAlpha0 fastingBeta1 fastingBeta2)
        (omegaG fastingAlpha1 fastingAlpha0 fastingBeta1 fastingBeta2) := by
    rw [fastingOmegaI_def, fastingOmegaG_def]; exact ⟨by linarith, by linarith⟩
  obtain ⟨hdom, _, _⟩ := hIcc _ (Set.Ioo_subset_Icc_self hmemIoo)
  obtain ⟨hlo, hhi, _, _⟩ := hIoo _ hmemIoo
  have hωpos : 0 < (fastingOmegaI + fastingOmegaG) / 2 := by
    rw [fastingOmegaI_def, fastingOmegaG_def]; linarith
  exact ⟨hωpos, charQuasiPoly_printedHopf_ne_zero hωpos fastingAlpha1_pos fastingBeta1_pos
    fastingBeta2_pos hdom hlo hhi⟩

/-- On the physiological fasting equilibrium, no real delay `τ_G` satisfies
`χ(i · fastingPrintedOmegaI) = 0` at `τ_I = 0`. -/
theorem fasting_printedOmegaI_counterexample (tauG : ℝ) :
    charQuasiPoly fastingAlpha1 fastingAlpha0 fastingBeta1 fastingBeta2 0 tauG
      (Complex.I * (fastingPrintedOmegaI : ℂ)) ≠ 0 := by
  obtain ⟨_, _, hsum, _⟩ := fasting_hopf_param_inequalities
  rw [fastingPrintedOmegaI_def]
  exact charQuasiPoly_printedOmegaI_ne_zero fastingAlpha0_pos fastingBeta1_pos hsum tauG

/-- Complete fasting Hopf bifurcation curve witness theorem on `(fastingGStar, fastingIStar)`. -/
theorem fasting_hopfCurve_witness :
    0 < fastingOmegaI ∧
      fastingOmegaI < fastingOmegaG ∧
      (∀ ω ∈ Set.Icc fastingOmegaI fastingOmegaG,
        charQuasiPoly fastingAlpha1 fastingAlpha0 fastingBeta1 fastingBeta2
          (hopfCurve fastingAlpha1 fastingAlpha0 fastingBeta1 fastingBeta2 ω).1
          ((hopfCurve fastingAlpha1 fastingAlpha0 fastingBeta1 fastingBeta2 ω).1 +
            (hopfCurve fastingAlpha1 fastingAlpha0 fastingBeta1 fastingBeta2 ω).2)
          (Complex.I * (ω : ℂ)) = 0) ∧
      (∀ ω ∈ Set.Ioo fastingOmegaI fastingOmegaG,
        0 < (hopfCurve fastingAlpha1 fastingAlpha0 fastingBeta1 fastingBeta2 ω).1 ∧
        0 < (hopfCurve fastingAlpha1 fastingAlpha0 fastingBeta1 fastingBeta2 ω).2) ∧
      ((hopfCurve fastingAlpha1 fastingAlpha0 fastingBeta1 fastingBeta2 fastingOmegaI).1 = 0 ∧
        (hopfCurve fastingAlpha1 fastingAlpha0 fastingBeta1 fastingBeta2 fastingOmegaI).2 =
          tauGAtOmegaI fastingAlpha1 fastingAlpha0 fastingBeta1 fastingBeta2 0 ∧
        0 < tauGAtOmegaI fastingAlpha1 fastingAlpha0 fastingBeta1 fastingBeta2 0) ∧
      ((hopfCurve fastingAlpha1 fastingAlpha0 fastingBeta1 fastingBeta2 fastingOmegaG).2 = 0 ∧
        (hopfCurve fastingAlpha1 fastingAlpha0 fastingBeta1 fastingBeta2 fastingOmegaG).1 =
          tauIAtOmegaG fastingAlpha1 fastingAlpha0 fastingBeta1 fastingBeta2 0 ∧
        0 < tauIAtOmegaG fastingAlpha1 fastingAlpha0 fastingBeta1 fastingBeta2 0) := by
  obtain ⟨_, _, hsum, hquad⟩ := fasting_hopf_param_inequalities
  obtain ⟨hIpos, hIltG, hIcc, hIoo⟩ := omegaI_lt_omegaG_and_admissible
    fastingAlpha1_pos fastingAlpha0_pos fastingBeta1_pos fastingBeta2_pos hsum hquad
  have habsI : |fastingAlpha0 + fastingBeta1| < fastingBeta2 := by
    rw [abs_of_pos (add_pos fastingAlpha0_pos fastingBeta1_pos)]; exact hsum
  have habsG : |fastingAlpha0| < fastingBeta1 + fastingBeta2 := by
    rw [abs_of_pos fastingAlpha0_pos]; linarith [fastingBeta1_pos]
  have hdomI : fastingAlpha0 + fastingBeta1 < fastingOmegaI ^ 2 := by
    rw [fastingOmegaI_def]; exact omegaI_sq_gt habsI hquad
  have hdomG : fastingAlpha0 < fastingOmegaG ^ 2 := by
    rw [fastingOmegaG_def]
    exact omegaG_sq_gt habsG (by
      nlinarith only [hquad, fastingAlpha0_pos, fastingBeta1_pos, fastingBeta2_pos,
        sq_nonneg fastingAlpha1])
  refine ⟨hIpos, hIltG, ?_, ?_, ?_, ?_⟩
  · intro ω hω
    obtain ⟨_, hlo, hhi⟩ := hIcc ω hω
    exact charQuasiPoly_hopfCurve_eq_zero (lt_of_lt_of_le hIpos hω.1) fastingAlpha1_pos
      fastingBeta1_pos fastingBeta2_pos hlo hhi
  · intro ω hω
    obtain ⟨_, _, ht1, ht2⟩ := hIoo ω hω
    exact ⟨ht1, ht2⟩
  · exact hopfCurve_at_omegaI fastingAlpha1_pos fastingBeta1_pos habsI hdomI
  · exact hopfCurve_at_omegaG fastingAlpha1_pos fastingBeta1_pos fastingBeta2_pos habsG hdomG

end Papers.arxiv_2310_02697
