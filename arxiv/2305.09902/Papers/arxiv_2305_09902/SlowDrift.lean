module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Budd, Rachel Kuske, "Dynamic tipping
   and cyclic folds, in a one-dimensional non-smooth dynamical system linked to climate models",
   arXiv:2305.09902, https://arxiv.org/abs/2305.09902v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09902.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Slow-Drift Tipping in the Unforced and Zero-Frequency Non-Smooth Systems

Exact piecewise linear integration and small-drift asymptotics for the unforced slow-drift
non-smooth system `dx/dt = 2 |x| - (μ₀ - ε t)` and its zero-frequency forced counterpart
(`ω = 0`), establishing Lemma A, Section 2 Lemma 1, Appendix A, and Section 4.1 (`ω = 0`).

## Main declarations

* `Papers.arxiv_2305_09902.deriv_nonSmoothSol_unforced_of_nonpos`,
  `Papers.arxiv_2305_09902.deriv_nonSmoothSol_unforced_of_nonneg`: piecewise linear ODEs
  on `x ≤ 0` and `0 ≤ x` (`final1D.tex`).
* `Papers.arxiv_2305_09902.negSlowDriftSol`,
  `Papers.arxiv_2305_09902.nonSmoothSol_eq_negSlowDriftSol_on`: exact negative-branch
  trajectory for initial condition `x(0) = x₀`.
* `Papers.arxiv_2305_09902.ca6_initial_value_counterexample`: counterexample showing the literal
  formula `(A.2)` evaluates to `0 ≠ x₀` at `t = 0` when `x₀ < 0`.
* `Papers.arxiv_2305_09902.slowDriftCrossTime`,
  `Papers.arxiv_2305_09902.posSlowDriftSol`,
  `Papers.arxiv_2305_09902.nonSmoothSol_eq_posSlowDriftSol_on`: unique crossing time
  `t_cross > μ₀ / ε`, exact crossing relation, exact positive-branch formula `(A.3)`, and
  exponential remainder estimate `O(exp(-2 μ₀ / ε))`.
* `Papers.arxiv_2305_09902.lemma1_slowDrift_asymptotic`,
  `Papers.arxiv_2305_09902.lemmaA_slowDrift_leading`: three-term asymptotic expansion
  `\label{ca7}` (`O(ε²)` and `o(ε² log(2K/ε))`) and leading-order tipping equivalence
  `μ_TP ~ -ε log(K/ε) / 2`.
* `Papers.arxiv_2305_09902.nonSmoothSol_zero_freq`,
  `Papers.arxiv_2305_09902.nonSmoothTippingTime_zero_freq`,
  `Papers.arxiv_2305_09902.nonSmoothTippingMu_zero_freq`,
  `Papers.arxiv_2305_09902.nonSmoothTippingMu_zero_freq_asymptotic`: exact shift
  `\label{omega0TP}` at `ω = 0` and its small-`ε` asymptotic corollary for `A < μ₀`.

## Source correspondence

* `final1D.tex`, Introduction, Lemma A: leading-order slow-drift tipping formula.
* `final1D.tex`, Section 2, Lemma 1 and Appendix A (`\label{ca2}`,
  `(A.3)`): exact piecewise solution and 3-term asymptotic expansion of `μ_TP`.
* `final1D.tex`, Section 4.1, equation `\label{omega0TP}`: zero-frequency shift `μ_TP = A + μ_ε`.

## Formalization notes

* `final1D.tex`, Appendix A, equation `\label{ca6}`: drops `x₀` in the transient coefficient
  `(μ₀ / 2 + ε / 4)` instead of `(x₀ + μ₀ / 2 + ε / 4)`, so `(A.2)` gives `x(0) = 0 ≠ x₀` for
  `x₀ < 0` (`ca6_initial_value_counterexample`).
-/

public section

namespace Papers.arxiv_2305_09902

open Filter Function Set Topology Asymptotics

/-! ### 1. Piecewise Linear Unforced ODE and Exact Negative-Branch Trajectory -/

/-- On the negative branch `x(t) ≤ 0`, the unforced non-smooth solution satisfies the linear
ODE `x'(t) = -μ(t) - 2 * x(t)` (`final1D.tex`). -/
theorem hasDerivAt_nonSmoothSol_unforced_of_nonpos {μ₀ ε ω x₀ t : ℝ}
    (ht : nonSmoothSol μ₀ ε 0 ω x₀ t ≤ 0) :
    HasDerivAt (nonSmoothSol μ₀ ε 0 ω x₀)
      (-(driftParam μ₀ ε t) - 2 * nonSmoothSol μ₀ ε 0 ω x₀ t) t := by
  have hd := hasDerivAt_nonSmoothSol μ₀ ε 0 ω x₀ t
  refine hd.congr_deriv ?_
  rw [nonSmoothVF_apply, oscForcing_apply, zero_mul, add_zero, abs_of_nonpos ht]
  ring

/-- Pointwise derivative on `x(t) ≤ 0` for the unforced non-smooth system. -/
theorem deriv_nonSmoothSol_unforced_of_nonpos {μ₀ ε ω x₀ t : ℝ}
    (ht : nonSmoothSol μ₀ ε 0 ω x₀ t ≤ 0) :
    deriv (nonSmoothSol μ₀ ε 0 ω x₀) t =
      -(driftParam μ₀ ε t) - 2 * nonSmoothSol μ₀ ε 0 ω x₀ t :=
  (hasDerivAt_nonSmoothSol_unforced_of_nonpos ht).deriv

/-- On the positive branch `0 ≤ x(t)`, the unforced non-smooth solution satisfies the linear
ODE `x'(t) = -μ(t) + 2 * x(t)` (`final1D.tex`). -/
theorem hasDerivAt_nonSmoothSol_unforced_of_nonneg {μ₀ ε ω x₀ t : ℝ}
    (ht : 0 ≤ nonSmoothSol μ₀ ε 0 ω x₀ t) :
    HasDerivAt (nonSmoothSol μ₀ ε 0 ω x₀)
      (-(driftParam μ₀ ε t) + 2 * nonSmoothSol μ₀ ε 0 ω x₀ t) t := by
  have hd := hasDerivAt_nonSmoothSol μ₀ ε 0 ω x₀ t
  refine hd.congr_deriv ?_
  rw [nonSmoothVF_apply, oscForcing_apply, zero_mul, add_zero, abs_of_nonneg ht]
  ring

/-- Pointwise derivative on `0 ≤ x(t)` for the unforced non-smooth system. -/
theorem deriv_nonSmoothSol_unforced_of_nonneg {μ₀ ε ω x₀ t : ℝ}
    (ht : 0 ≤ nonSmoothSol μ₀ ε 0 ω x₀ t) :
    deriv (nonSmoothSol μ₀ ε 0 ω x₀) t =
      -(driftParam μ₀ ε t) + 2 * nonSmoothSol μ₀ ε 0 ω x₀ t :=
  (hasDerivAt_nonSmoothSol_unforced_of_nonneg ht).deriv

/-- Exact closed-form solution of `dx/dt = -(μ₀ - ε t) - 2 x` with `x(0) = x₀`. -/
noncomputable def negSlowDriftSol (μ₀ ε x₀ t : ℝ) : ℝ :=
  (x₀ + μ₀ / 2 + ε / 4) * Real.exp (-2 * t) - (μ₀ - ε * t) / 2 - ε / 4

theorem negSlowDriftSol_def (μ₀ ε x₀ : ℝ) :
    negSlowDriftSol μ₀ ε x₀ = fun t ↦
      (x₀ + μ₀ / 2 + ε / 4) * Real.exp (-2 * t) - (μ₀ - ε * t) / 2 - ε / 4 := by
  rfl

@[simp, grind =]
theorem negSlowDriftSol_apply (μ₀ ε x₀ t : ℝ) :
    negSlowDriftSol μ₀ ε x₀ t =
      (x₀ + μ₀ / 2 + ε / 4) * Real.exp (-2 * t) - (μ₀ - ε * t) / 2 - ε / 4 := by
  rfl

@[grind =]
theorem negSlowDriftSol_zero (μ₀ ε x₀ : ℝ) : negSlowDriftSol μ₀ ε x₀ 0 = x₀ := by
  simp [negSlowDriftSol_apply]
  ring

theorem continuous_negSlowDriftSol (μ₀ ε x₀ : ℝ) :
    Continuous (negSlowDriftSol μ₀ ε x₀) := by
  rw [negSlowDriftSol_def]
  fun_prop

/-- Exact derivative of `negSlowDriftSol μ₀ ε x₀` at any `t : ℝ`. -/
theorem hasDerivAt_negSlowDriftSol (μ₀ ε x₀ t : ℝ) :
    HasDerivAt (negSlowDriftSol μ₀ ε x₀)
      (-(driftParam μ₀ ε t) - 2 * negSlowDriftSol μ₀ ε x₀ t) t := by
  have hexp : HasDerivAt (fun s ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
    have h := (Real.hasDerivAt_exp _).comp t ((hasDerivAt_id t).const_mul (-2))
    refine h.congr_deriv ?_
    simp
    ring
  have hlin : HasDerivAt (fun s ↦ (μ₀ - ε * s) / 2 + ε / 4) (-ε / 2) t := by
    have hd := (((hasDerivAt_id t).const_mul ε).const_sub μ₀).div_const 2 |>.add_const (ε / 4)
    refine hd.congr_deriv ?_
    simp
  have hcomb := (hexp.const_mul (x₀ + μ₀ / 2 + ε / 4)).sub hlin
  have hfn : ((fun y ↦ (x₀ + μ₀ / 2 + ε / 4) * Real.exp (-2 * y)) -
      fun s ↦ (μ₀ - ε * s) / 2 + ε / 4) = negSlowDriftSol μ₀ ε x₀ := by
    ext s
    rw [Pi.sub_apply, negSlowDriftSol_apply]
    ring
  rw [hfn] at hcomb
  refine hcomb.congr_deriv ?_
  rw [negSlowDriftSol_apply, driftParam_apply]
  ring

/-- As long as `negSlowDriftSol μ₀ ε x₀ ≤ 0` on `[0, T]`, it coincides with `nonSmoothSol` on
`[0, T]`. -/
theorem nonSmoothSol_eq_negSlowDriftSol_on {μ₀ ε ω x₀ T : ℝ}
    (hneg : ∀ s ∈ Icc 0 T, negSlowDriftSol μ₀ ε x₀ s ≤ 0) :
    EqOn (nonSmoothSol μ₀ ε 0 ω x₀) (negSlowDriftSol μ₀ ε x₀) (Icc 0 T) := by
  rcases lt_or_ge T 0 with hT | hT
  · intro t ht
    linarith [ht.1, ht.2]
  · have heq := eqOn_nonSmoothSol_of_hasDerivWithinAt (μ₀ := μ₀) (ε := ε) (A := 0) (ω := ω)
      (x₀ := x₀) (T := T) hT (continuous_negSlowDriftSol μ₀ ε x₀).continuousOn
      (negSlowDriftSol_zero μ₀ ε x₀) fun s hs ↦ by
        have hd := (hasDerivAt_negSlowDriftSol μ₀ ε x₀ s).hasDerivWithinAt (s := Icc 0 T)
        refine hd.congr_deriv ?_
        rw [nonSmoothVF_apply, oscForcing_apply, zero_mul, add_zero, abs_of_nonpos (hneg s hs)]
        ring
    exact heq.symm

/-- Counterexample for `final1D.tex`, Appendix A, equation `\label{ca6}`: the stated
formula `(μ₀ / 2 + ε / 4) e^{-2t} - μ₀ / 2 + ε t / 2 - ε / 4` drops the initial value `x₀`, so
for `x₀ < 0` (e.g. `μ₀ = 1`, `ε = 1 / 10`, `x₀ = -1 / 2 = staticNegEq μ₀`) it evaluates to
`0 ≠ x₀` at `t = 0` and represents the `x(0) = 0` trajectory instead. -/
theorem ca6_initial_value_counterexample :
    ∃ μ₀ ε x₀ : ℝ, 0 < μ₀ ∧ 0 < ε ∧ x₀ < 0 ∧ x₀ = staticNegEq μ₀ ∧
      let xCa6 : ℝ → ℝ := fun t ↦
        (μ₀ / 2 + ε / 4) * Real.exp (-2 * t) - μ₀ / 2 + ε * t / 2 - ε / 4
      xCa6 0 = 0 ∧ xCa6 0 ≠ nonSmoothSol μ₀ ε 0 0 x₀ 0 ∧
      ∀ t : ℝ, xCa6 t = negSlowDriftSol μ₀ ε 0 t := by
  refine ⟨1, 1 / 10, -1 / 2, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · simp [staticNegEq_apply]
  · dsimp only
    refine ⟨by norm_num, ?_, fun t ↦ ?_⟩
    · rw [nonSmoothSol_zero_time]
      norm_num
    · rw [negSlowDriftSol_apply]
      ring

/-! ### 2. Unique Crossing Time, Positive-Branch Solution `(A.3)`, and Remainder Bound -/

/-- For `0 < μ₀`, `0 < ε`, and `x₀ ≤ 0`, `negSlowDriftSol μ₀ ε x₀` stays strictly negative on
`(0, μ₀ / ε]`. -/
theorem negSlowDriftSol_neg_on_Ioc {μ₀ ε x₀ t : ℝ}
    (hε : 0 < ε) (hx₀ : x₀ ≤ 0) (ht : t ∈ Ioc 0 (μ₀ / ε)) :
    negSlowDriftSol μ₀ ε x₀ t < 0 := by
  have ht_pos : 0 < t := ht.1
  have hμε : ε * t ≤ μ₀ := by linarith [(le_div_iff₀ hε).mp ht.2]
  have hlin_pos : 0 < (μ₀ - ε * t) / 2 + ε / 4 := by linarith
  have hexp_lt : 2 * t + 1 < Real.exp (2 * t) := Real.add_one_lt_exp (by linarith)
  have hmul_lt : ((μ₀ - ε * t) / 2 + ε / 4) * (2 * t + 1) <
      ((μ₀ - ε * t) / 2 + ε / 4) * Real.exp (2 * t) :=
    mul_lt_mul_of_pos_left hexp_lt hlin_pos
  have hid : ((μ₀ - ε * t) / 2 + ε / 4) * (2 * t + 1) =
      (μ₀ / 2 + ε / 4) + t * (μ₀ - ε * t) := by ring
  have hprod_nn : 0 ≤ t * (μ₀ - ε * t) := mul_nonneg ht_pos.le (sub_nonneg.mpr hμε)
  have hbound : x₀ + μ₀ / 2 + ε / 4 < ((μ₀ - ε * t) / 2 + ε / 4) * Real.exp (2 * t) := by
    linarith
  have hneg : (x₀ + μ₀ / 2 + ε / 4) * Real.exp (-2 * t) < (μ₀ - ε * t) / 2 + ε / 4 := by
    have he := mul_lt_mul_of_pos_right hbound (Real.exp_pos (-2 * t))
    have hcancel : Real.exp (2 * t) * Real.exp (-2 * t) = 1 := by
      rw [← Real.exp_add]
      simp
    rwa [mul_assoc, hcancel, mul_one] at he
  rw [negSlowDriftSol_apply]
  linarith

/-- For `ε > 0`, `negSlowDriftSol μ₀ ε x₀ t → +∞` as `t → +∞`. -/
theorem tendsto_negSlowDriftSol_atTop (μ₀ : ℝ) {ε : ℝ} (hε : 0 < ε) (x₀ : ℝ) :
    Tendsto (negSlowDriftSol μ₀ ε x₀) atTop atTop := by
  have h1 : Tendsto (fun t : ℝ ↦ (x₀ + μ₀ / 2 + ε / 4) * Real.exp (-2 * t)) atTop (𝓝 0) := by
    have hexp_arg : Tendsto (fun t : ℝ ↦ -2 * t) atTop atBot := by
      have h := tendsto_neg_atBot_iff.mpr (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
      refine h.congr fun t ↦ by simp only [id_eq]; ring
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hexp_arg
    simpa using hexp.const_mul (x₀ + μ₀ / 2 + ε / 4)
  have h2 : Tendsto (fun t : ℝ ↦ -((μ₀ - ε * t) / 2 + ε / 4)) atTop atTop := by
    have hlin : Tendsto (fun t : ℝ ↦ (ε / 2) * t + (-μ₀ / 2 - ε / 4)) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-μ₀ / 2 - ε / 4)
        (tendsto_id.const_mul_atTop (half_pos hε))
    refine hlin.congr fun t ↦ ?_
    ring
  have hsum : Tendsto (fun t : ℝ ↦ (x₀ + μ₀ / 2 + ε / 4) * Real.exp (-2 * t) +
      (-((μ₀ - ε * t) / 2 + ε / 4))) atTop atTop :=
    h1.add_atTop h2
  refine hsum.congr fun t ↦ ?_
  rw [negSlowDriftSol_apply]
  ring

/-- Canonical crossing time `t_cross` where the unforced slow-drift trajectory crosses `x = 0`
from `x < 0` to `x > 0`. -/
noncomputable def slowDriftCrossTime (μ₀ ε x₀ : ℝ) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ 0 ≤ negSlowDriftSol μ₀ ε x₀ t}

theorem slowDriftCrossTime_def (μ₀ ε x₀ : ℝ) :
    slowDriftCrossTime μ₀ ε x₀ = sInf {t : ℝ | 0 < t ∧ 0 ≤ negSlowDriftSol μ₀ ε x₀ t} := by
  rfl

private lemma slowDriftCrossSet_eq {μ₀ ε x₀ : ℝ} (hμ₀ : 0 < μ₀) (hε : 0 < ε) (hx₀ : x₀ ≤ 0) :
    {t : ℝ | 0 < t ∧ 0 ≤ negSlowDriftSol μ₀ ε x₀ t} =
      {t : ℝ | μ₀ / ε ≤ t ∧ 0 ≤ negSlowDriftSol μ₀ ε x₀ t} := by
  ext t
  constructor
  · rintro ⟨ht0, hge⟩
    refine ⟨?_, hge⟩
    by_contra! hlt
    exact (negSlowDriftSol_neg_on_Ioc hε hx₀ ⟨ht0, hlt.le⟩).not_ge hge
  · rintro ⟨ht, hge⟩
    exact ⟨(div_pos hμ₀ hε).trans_le ht, hge⟩

/-- `slowDriftCrossTime` satisfies `μ₀ / ε < slowDriftCrossTime μ₀ ε x₀` (hence `≥ μ₀ / ε`). -/
theorem div_lt_slowDriftCrossTime {μ₀ ε x₀ : ℝ}
    (hμ₀ : 0 < μ₀) (hε : 0 < ε) (hx₀ : x₀ ≤ 0) :
    μ₀ / ε < slowDriftCrossTime μ₀ ε x₀ := by
  set S := {t : ℝ | 0 < t ∧ 0 ≤ negSlowDriftSol μ₀ ε x₀ t}
  have hS_eq : S = {t : ℝ | μ₀ / ε ≤ t ∧ 0 ≤ negSlowDriftSol μ₀ ε x₀ t} :=
    slowDriftCrossSet_eq hμ₀ hε hx₀
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact isClosed_Ici.inter (isClosed_le continuous_const (continuous_negSlowDriftSol μ₀ ε x₀))
  obtain ⟨T, hT⟩ := (tendsto_atTop_atTop.mp (tendsto_negSlowDriftSol_atTop μ₀ hε x₀)) 0
  have hT_mem : max 1 T ∈ S := ⟨by positivity, hT _ (le_max_right 1 T)⟩
  have hS_bdd : BddBelow S := ⟨μ₀ / ε, fun _ ht ↦ (hS_eq ▸ ht).1⟩
  have hmem : slowDriftCrossTime μ₀ ε x₀ ∈ S := by
    rw [slowDriftCrossTime_def]
    exact hS_closed.csInf_mem ⟨_, hT_mem⟩ hS_bdd
  have hge : μ₀ / ε ≤ slowDriftCrossTime μ₀ ε x₀ := (hS_eq ▸ hmem).1
  refine lt_of_le_of_ne hge fun heq ↦ ?_
  have hneg := negSlowDriftSol_neg_on_Ioc hε hx₀ ⟨div_pos hμ₀ hε, le_rfl⟩
  rw [heq] at hneg
  exact hneg.not_ge hmem.2

/-- Nonnegativity / positivity `0 < slowDriftCrossTime μ₀ ε x₀`. -/
theorem slowDriftCrossTime_pos {μ₀ ε x₀ : ℝ}
    (hμ₀ : 0 < μ₀) (hε : 0 < ε) (hx₀ : x₀ ≤ 0) :
    0 < slowDriftCrossTime μ₀ ε x₀ :=
  (div_pos hμ₀ hε).trans (div_lt_slowDriftCrossTime hμ₀ hε hx₀)

/-- `negSlowDriftSol` vanishes at `slowDriftCrossTime`. -/
theorem negSlowDriftSol_slowDriftCrossTime {μ₀ ε x₀ : ℝ}
    (hμ₀ : 0 < μ₀) (hε : 0 < ε) (hx₀ : x₀ ≤ 0) :
    negSlowDriftSol μ₀ ε x₀ (slowDriftCrossTime μ₀ ε x₀) = 0 := by
  set t_c := slowDriftCrossTime μ₀ ε x₀
  set S := {t : ℝ | 0 < t ∧ 0 ≤ negSlowDriftSol μ₀ ε x₀ t}
  have hS_eq : S = {t : ℝ | μ₀ / ε ≤ t ∧ 0 ≤ negSlowDriftSol μ₀ ε x₀ t} :=
    slowDriftCrossSet_eq hμ₀ hε hx₀
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact isClosed_Ici.inter (isClosed_le continuous_const (continuous_negSlowDriftSol μ₀ ε x₀))
  obtain ⟨T, hT⟩ := (tendsto_atTop_atTop.mp (tendsto_negSlowDriftSol_atTop μ₀ hε x₀)) 0
  have hmem : t_c ∈ S := by
    rw [show t_c = sInf S from slowDriftCrossTime_def μ₀ ε x₀]
    exact hS_closed.csInf_mem ⟨max 1 T, by positivity, hT _ (le_max_right 1 T)⟩
      ⟨μ₀ / ε, fun _ ht ↦ (hS_eq ▸ ht).1⟩
  refine le_antisymm ?_ hmem.2
  have ht_c : 0 < t_c := slowDriftCrossTime_pos hμ₀ hε hx₀
  have htend : Tendsto (negSlowDriftSol μ₀ ε x₀) (𝓝[<] t_c) (𝓝 (negSlowDriftSol μ₀ ε x₀ t_c)) :=
    (continuous_negSlowDriftSol μ₀ ε x₀).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT ht_c] with s hs
  by_contra! hpos
  have hs_mem : s ∈ S := ⟨hs.1, hpos.le⟩
  have hle : t_c ≤ s := csInf_le ⟨0, fun _ ht ↦ ht.1.le⟩ hs_mem
  exact hle.not_gt hs.2

/-- For every `t ∈ (0, slowDriftCrossTime)`, `negSlowDriftSol μ₀ ε x₀ t < 0`. -/
theorem negSlowDriftSol_lt_zero_of_lt {μ₀ ε x₀ t : ℝ}
    (ht0 : 0 < t) (htc : t < slowDriftCrossTime μ₀ ε x₀) :
    negSlowDriftSol μ₀ ε x₀ t < 0 := by
  by_contra! hge
  have hle : slowDriftCrossTime μ₀ ε x₀ ≤ t := by
    rw [slowDriftCrossTime_def]
    exact csInf_le ⟨0, fun _ ht ↦ ht.1.le⟩ ⟨ht0, hge⟩
  exact hle.not_gt htc

/-- Exact crossing relation `μ(t_cross) = -ε / 2 + 2 * (x₀ + μ₀ / 2 + ε / 4) * exp(-2 * t_cross)`
(`final1D.tex`, Appendix A). -/
theorem driftParam_slowDriftCrossTime {μ₀ ε x₀ : ℝ}
    (hμ₀ : 0 < μ₀) (hε : 0 < ε) (hx₀ : x₀ ≤ 0) :
    driftParam μ₀ ε (slowDriftCrossTime μ₀ ε x₀) =
      -ε / 2 + 2 * (x₀ + μ₀ / 2 + ε / 4) * Real.exp (-2 * slowDriftCrossTime μ₀ ε x₀) := by
  have h0 := negSlowDriftSol_slowDriftCrossTime hμ₀ hε hx₀
  rw [negSlowDriftSol_apply] at h0
  rw [driftParam_apply]
  linarith

/-- Exact closed-form positive-branch trajectory (`(A.3)` in `final1D.tex`, Appendix A, with the
exponentially small transient at `t_cross` retained). -/
noncomputable def posSlowDriftSol (μ₀ ε x₀ t : ℝ) : ℝ :=
  (ε / 2 - (x₀ + μ₀ / 2 + ε / 4) * Real.exp (-2 * slowDriftCrossTime μ₀ ε x₀)) *
      Real.exp (2 * (t - slowDriftCrossTime μ₀ ε x₀)) +
    (μ₀ - ε * t) / 2 - ε / 4

theorem posSlowDriftSol_def (μ₀ ε x₀ : ℝ) :
    posSlowDriftSol μ₀ ε x₀ = fun t ↦
      (ε / 2 - (x₀ + μ₀ / 2 + ε / 4) * Real.exp (-2 * slowDriftCrossTime μ₀ ε x₀)) *
          Real.exp (2 * (t - slowDriftCrossTime μ₀ ε x₀)) +
        (μ₀ - ε * t) / 2 - ε / 4 := by
  rfl

@[simp, grind =]
theorem posSlowDriftSol_apply (μ₀ ε x₀ t : ℝ) :
    posSlowDriftSol μ₀ ε x₀ t =
      (ε / 2 - (x₀ + μ₀ / 2 + ε / 4) * Real.exp (-2 * slowDriftCrossTime μ₀ ε x₀)) *
          Real.exp (2 * (t - slowDriftCrossTime μ₀ ε x₀)) +
        (μ₀ - ε * t) / 2 - ε / 4 := by
  rfl

theorem continuous_posSlowDriftSol (μ₀ ε x₀ : ℝ) :
    Continuous (posSlowDriftSol μ₀ ε x₀) := by
  rw [posSlowDriftSol_def]
  fun_prop

theorem posSlowDriftSol_at_crossTime {μ₀ ε x₀ : ℝ}
    (hμ₀ : 0 < μ₀) (hε : 0 < ε) (hx₀ : x₀ ≤ 0) :
    posSlowDriftSol μ₀ ε x₀ (slowDriftCrossTime μ₀ ε x₀) = 0 := by
  have hcross := driftParam_slowDriftCrossTime hμ₀ hε hx₀
  rw [driftParam_apply] at hcross
  rw [posSlowDriftSol_apply, sub_self, mul_zero, Real.exp_zero, mul_one]
  linarith

theorem hasDerivAt_posSlowDriftSol (μ₀ ε x₀ t : ℝ) :
    HasDerivAt (posSlowDriftSol μ₀ ε x₀)
      (-(driftParam μ₀ ε t) + 2 * posSlowDriftSol μ₀ ε x₀ t) t := by
  set t_c := slowDriftCrossTime μ₀ ε x₀
  set C := ε / 2 - (x₀ + μ₀ / 2 + ε / 4) * Real.exp (-2 * t_c)
  have hexp : HasDerivAt (fun s ↦ Real.exp (2 * (s - t_c)))
      (2 * Real.exp (2 * (t - t_c))) t := by
    have h := (Real.hasDerivAt_exp _).comp t (((hasDerivAt_id t).sub_const t_c).const_mul 2)
    refine h.congr_deriv ?_
    simp
    ring
  have hlin : HasDerivAt (fun s ↦ (μ₀ - ε * s) / 2 - ε / 4) (-ε / 2) t := by
    have hd := (((hasDerivAt_id t).const_mul ε).const_sub μ₀).div_const 2 |>.sub_const (ε / 4)
    refine hd.congr_deriv ?_
    simp
  have hcomb := (hexp.const_mul C).add hlin
  have hfn : ((fun y ↦ C * Real.exp (2 * (y - t_c))) +
      fun s ↦ (μ₀ - ε * s) / 2 - ε / 4) = posSlowDriftSol μ₀ ε x₀ := by
    ext s
    rw [Pi.add_apply, posSlowDriftSol_apply]
    ring
  rw [hfn] at hcomb
  refine hcomb.congr_deriv ?_
  rw [posSlowDriftSol_apply, driftParam_apply]
  ring

private lemma posSlowDriftSol_deriv_pos_on_Ici {μ₀ ε x₀ t : ℝ}
    (hμ₀ : 0 < μ₀) (hε : 0 < ε) (hx₀ : x₀ ≤ 0) (ht : slowDriftCrossTime μ₀ ε x₀ ≤ t) :
    0 < -(driftParam μ₀ ε t) + 2 * posSlowDriftSol μ₀ ε x₀ t := by
  set t_c := slowDriftCrossTime μ₀ ε x₀
  have hcross := driftParam_slowDriftCrossTime hμ₀ hε hx₀
  rw [driftParam_apply] at hcross
  have hgt : μ₀ / ε < t_c := div_lt_slowDriftCrossTime hμ₀ hε hx₀
  have hεt : μ₀ < ε * t_c := by linarith [(div_lt_iff₀ hε).mp hgt]
  have hC : ε / 4 < ε / 2 - (x₀ + μ₀ / 2 + ε / 4) * Real.exp (-2 * t_c) := by linarith
  have hexp_ge : 1 ≤ Real.exp (2 * (t - t_c)) := Real.one_le_exp (by linarith)
  have hval : -(driftParam μ₀ ε t) + 2 * posSlowDriftSol μ₀ ε x₀ t =
      2 * (ε / 2 - (x₀ + μ₀ / 2 + ε / 4) * Real.exp (-2 * t_c)) * Real.exp (2 * (t - t_c)) -
        ε / 2 := by
    rw [posSlowDriftSol_apply, driftParam_apply]
    ring
  rw [hval]
  nlinarith

private lemma strictMonoOn_posSlowDriftSol {μ₀ ε x₀ : ℝ}
    (hμ₀ : 0 < μ₀) (hε : 0 < ε) (hx₀ : x₀ ≤ 0) :
    StrictMonoOn (posSlowDriftSol μ₀ ε x₀) (Ici (slowDriftCrossTime μ₀ ε x₀)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    (continuous_posSlowDriftSol μ₀ ε x₀).continuousOn fun t ht ↦ ?_
  rw [(hasDerivAt_posSlowDriftSol μ₀ ε x₀ t).deriv]
  exact posSlowDriftSol_deriv_pos_on_Ici hμ₀ hε hx₀ (interior_subset ht)

/-- Exact piecewise agreement of `nonSmoothSol μ₀ ε 0 ω x₀` with `negSlowDriftSol` on
`[0, t_cross]`. -/
theorem nonSmoothSol_eq_negSlowDriftSol_on_cross {μ₀ ε ω x₀ t : ℝ}
    (hμ₀ : 0 < μ₀) (hε : 0 < ε) (hx₀ : x₀ ≤ 0)
    (ht0 : 0 ≤ t) (htc : t ≤ slowDriftCrossTime μ₀ ε x₀) :
    nonSmoothSol μ₀ ε 0 ω x₀ t = negSlowDriftSol μ₀ ε x₀ t := by
  refine nonSmoothSol_eq_negSlowDriftSol_on (ω := ω) (T := slowDriftCrossTime μ₀ ε x₀) ?_
    ⟨ht0, htc⟩
  intro s hs
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · rw [negSlowDriftSol_zero]; exact hx₀
  · rcases eq_or_lt_of_le hs.2 with rfl | hsc
    · exact (negSlowDriftSol_slowDriftCrossTime hμ₀ hε hx₀).le
    · exact (negSlowDriftSol_lt_zero_of_lt hs0 hsc).le

/-- Exact positive-branch formula `(A.3)` (`final1D.tex`, Appendix A) for
`t ≥ slowDriftCrossTime`. -/
theorem nonSmoothSol_eq_posSlowDriftSol_on {μ₀ ε ω x₀ t : ℝ}
    (hμ₀ : 0 < μ₀) (hε : 0 < ε) (hx₀ : x₀ ≤ 0)
    (htc : slowDriftCrossTime μ₀ ε x₀ ≤ t) :
    nonSmoothSol μ₀ ε 0 ω x₀ t = posSlowDriftSol μ₀ ε x₀ t := by
  set t_c := slowDriftCrossTime μ₀ ε x₀
  have ht_c_pos : 0 < t_c := slowDriftCrossTime_pos hμ₀ hε hx₀
  have ht_nonneg : 0 ≤ t := ht_c_pos.le.trans htc
  let γ : ℝ → ℝ := fun s ↦
    if s ≤ t_c then negSlowDriftSol μ₀ ε x₀ s else posSlowDriftSol μ₀ ε x₀ s
  have hγ_cont : ContinuousOn γ (Icc 0 t) := by
    refine Continuous.continuousOn ?_
    refine continuous_if_le continuous_id continuous_const
      (continuous_negSlowDriftSol μ₀ ε x₀).continuousOn
      (continuous_posSlowDriftSol μ₀ ε x₀).continuousOn ?_
    intro s hs
    have hss : s = t_c := hs
    rw [hss, negSlowDriftSol_slowDriftCrossTime hμ₀ hε hx₀,
      posSlowDriftSol_at_crossTime hμ₀ hε hx₀]
  have hγ_zero : γ 0 = x₀ := by
    dsimp only [γ]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ht_c_pos.le h, negSlowDriftSol_zero]
  have hγ_deriv : ∀ s ∈ Icc 0 t,
      HasDerivWithinAt γ (nonSmoothVF (driftParam μ₀ ε) (oscForcing 0 ω) s (γ s))
        (Icc 0 t) s := by
    intro s hs
    rcases lt_trichotomy s t_c with hlt | rfl | hgt
    · have hγ_ev : γ =ᶠ[𝓝 s] negSlowDriftSol μ₀ ε x₀ := by
        filter_upwards [Iio_mem_nhds hlt] with u hu
        dsimp only [γ]
        exact ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Iio.mp hu).le h
      have hγ_s : γ s = negSlowDriftSol μ₀ ε x₀ s := by
        dsimp only [γ]
        exact ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h
      have hs_nonpos : γ s ≤ 0 := by
        rw [hγ_s]
        rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · rw [negSlowDriftSol_zero]; exact hx₀
        · exact (negSlowDriftSol_lt_zero_of_lt hs0 hlt).le
      have hd : HasDerivAt γ (-(driftParam μ₀ ε s) - 2 * γ s) s := by
        rw [hγ_s]
        exact (hasDerivAt_negSlowDriftSol μ₀ ε x₀ s).congr_of_eventuallyEq hγ_ev
      refine hd.hasDerivWithinAt.congr_deriv ?_
      rw [nonSmoothVF_apply, oscForcing_apply, zero_mul, add_zero, abs_of_nonpos hs_nonpos]
      ring
    · have hγ_tc : γ t_c = 0 := by
        dsimp only [γ]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
          negSlowDriftSol_slowDriftCrossTime hμ₀ hε hx₀]
      have hleft_ev : γ =ᶠ[𝓝[Iic t_c] t_c] negSlowDriftSol μ₀ ε x₀ := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        dsimp only [γ]
        exact ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Iic.mp hu) h
      have hright_ev : γ =ᶠ[𝓝[Ici t_c] t_c] posSlowDriftSol μ₀ ε x₀ := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        dsimp only [γ]
        rcases eq_or_lt_of_le (Set.mem_Ici.mp hu) with rfl | hlt
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
            negSlowDriftSol_slowDriftCrossTime hμ₀ hε hx₀,
            posSlowDriftSol_at_crossTime hμ₀ hε hx₀]
        · exact ite_eq_right_iff.mpr fun h ↦ absurd h hlt.not_ge
      have hdl : HasDerivWithinAt γ (-(driftParam μ₀ ε t_c)) (Iic t_c) t_c := by
        have hd := (hasDerivAt_negSlowDriftSol μ₀ ε x₀ t_c).hasDerivWithinAt (s := Iic t_c)
        rw [negSlowDriftSol_slowDriftCrossTime hμ₀ hε hx₀, mul_zero, sub_zero] at hd
        exact hd.congr_of_eventuallyEq hleft_ev
          (by rw [hγ_tc, negSlowDriftSol_slowDriftCrossTime hμ₀ hε hx₀])
      have hdr : HasDerivWithinAt γ (-(driftParam μ₀ ε t_c)) (Ici t_c) t_c := by
        have hd := (hasDerivAt_posSlowDriftSol μ₀ ε x₀ t_c).hasDerivWithinAt (s := Ici t_c)
        rw [posSlowDriftSol_at_crossTime hμ₀ hε hx₀, mul_zero, add_zero] at hd
        exact hd.congr_of_eventuallyEq hright_ev
          (by rw [hγ_tc, posSlowDriftSol_at_crossTime hμ₀ hε hx₀])
      have hd_univ : HasDerivWithinAt γ (-(driftParam μ₀ ε t_c)) (Iic t_c ∪ Ici t_c) t_c :=
        hdl.union hdr
      rw [Iic_union_Ici] at hd_univ
      refine (hd_univ.mono (subset_univ _)).congr_deriv ?_
      rw [nonSmoothVF_apply, oscForcing_apply, zero_mul, add_zero, hγ_tc, abs_zero, mul_zero]
      ring
    · have hγ_ev : γ =ᶠ[𝓝 s] posSlowDriftSol μ₀ ε x₀ := by
        filter_upwards [Ioi_mem_nhds hgt] with u hu
        dsimp only [γ]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (Set.mem_Ioi.mp hu).not_ge
      have hγ_s : γ s = posSlowDriftSol μ₀ ε x₀ s := by
        dsimp only [γ]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_ge
      have hs_nonneg : 0 ≤ γ s := by
        rw [hγ_s, ← posSlowDriftSol_at_crossTime hμ₀ hε hx₀]
        exact ((strictMonoOn_posSlowDriftSol hμ₀ hε hx₀) le_rfl hgt.le hgt).le
      have hd : HasDerivAt γ (-(driftParam μ₀ ε s) + 2 * γ s) s := by
        rw [hγ_s]
        exact (hasDerivAt_posSlowDriftSol μ₀ ε x₀ s).congr_of_eventuallyEq hγ_ev
      refine hd.hasDerivWithinAt.congr_deriv ?_
      rw [nonSmoothVF_apply, oscForcing_apply, zero_mul, add_zero, abs_of_nonneg hs_nonneg]
      ring
  have heq := eqOn_nonSmoothSol_of_hasDerivWithinAt (μ₀ := μ₀) (ε := ε) (A := 0) (ω := ω)
    (x₀ := x₀) (T := t) ht_nonneg hγ_cont hγ_zero hγ_deriv ⟨ht_nonneg, le_rfl⟩
  rw [← heq]
  dsimp only [γ]
  rcases eq_or_lt_of_le htc with rfl | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
      negSlowDriftSol_slowDriftCrossTime hμ₀ hε hx₀,
      posSlowDriftSol_at_crossTime hμ₀ hε hx₀]
  · exact ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_ge

/-- Sign, monotonicity, and uniqueness summary for `slowDriftCrossTime`: `sol t_cross = 0`,
`sol < 0` on `(0, t_cross)`, `0 < sol` and strictly increasing on `[t_cross, ∞)`, and uniqueness
of the positive zero. -/
theorem nonSmoothSol_slowDriftCrossTime_spec {μ₀ ε ω x₀ : ℝ}
    (hμ₀ : 0 < μ₀) (hε : 0 < ε) (hx₀ : x₀ ≤ 0) :
    let t_c := slowDriftCrossTime μ₀ ε x₀
    let sol := nonSmoothSol μ₀ ε 0 ω x₀
    μ₀ / ε < t_c ∧ sol t_c = 0 ∧
      (∀ t ∈ Ioo 0 t_c, sol t < 0) ∧
      (∀ t > t_c, 0 < sol t) ∧
      StrictMonoOn sol (Ici t_c) ∧
      (∀ t > 0, sol t = 0 → t = t_c) := by
  intro t_c sol
  have ht_c_gt : μ₀ / ε < t_c := div_lt_slowDriftCrossTime hμ₀ hε hx₀
  have hsol_tc : sol t_c = 0 := by
    dsimp only [sol]
    rw [nonSmoothSol_eq_posSlowDriftSol_on hμ₀ hε hx₀ le_rfl]
    exact posSlowDriftSol_at_crossTime hμ₀ hε hx₀
  have hneg : ∀ t ∈ Ioo 0 t_c, sol t < 0 := by
    intro t ht
    dsimp only [sol]
    rw [nonSmoothSol_eq_negSlowDriftSol_on_cross hμ₀ hε hx₀ ht.1.le ht.2.le]
    exact negSlowDriftSol_lt_zero_of_lt ht.1 ht.2
  have hmono : StrictMonoOn sol (Ici t_c) := by
    intro a ha b hb hab
    dsimp only [sol]
    rw [nonSmoothSol_eq_posSlowDriftSol_on hμ₀ hε hx₀ ha,
      nonSmoothSol_eq_posSlowDriftSol_on hμ₀ hε hx₀ hb]
    exact strictMonoOn_posSlowDriftSol hμ₀ hε hx₀ ha hb hab
  have hpos : ∀ t > t_c, 0 < sol t := by
    intro t ht
    rw [← hsol_tc]
    exact hmono le_rfl ht.le ht
  have huniq : ∀ t > 0, sol t = 0 → t = t_c := by
    intro t ht0 hzt
    rcases lt_trichotomy t t_c with hlt | rfl | hgt
    · exact absurd hzt (hneg t ⟨ht0, hlt⟩).ne
    · rfl
    · exact absurd hzt (hpos t hgt).ne'
  exact ⟨ht_c_gt, hsol_tc, hneg, hpos, hmono, huniq⟩

/-- Exponential remainder bound: `(x₀ + μ₀ / 2 + ε / 4) * exp(-2 * t_cross) = O(exp(-2 * μ₀ / ε))`
as `ε → 0⁺`. -/
theorem slowDriftCrossTime_remainder_isBigO {μ₀ x₀ : ℝ} (hμ₀ : 0 < μ₀) (hx₀ : x₀ ≤ 0) :
    (fun ε ↦ (x₀ + μ₀ / 2 + ε / 4) * Real.exp (-2 * slowDriftCrossTime μ₀ ε x₀))
      =O[𝓝[>] 0] (fun ε ↦ Real.exp (-2 * μ₀ / ε)) := by
  refine IsBigO.of_bound (|x₀| + μ₀ / 2 + 1) ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one)] with ε hε
  rcases hε with ⟨hε0, hε1⟩
  have htc : μ₀ / ε < slowDriftCrossTime μ₀ ε x₀ := div_lt_slowDriftCrossTime hμ₀ hε0 hx₀
  have hexp_le : Real.exp (-2 * slowDriftCrossTime μ₀ ε x₀) ≤ Real.exp (-2 * μ₀ / ε) := by
    refine Real.exp_le_exp.mpr ?_
    have hmul : -2 * slowDriftCrossTime μ₀ ε x₀ ≤ -2 * (μ₀ / ε) := by linarith
    simpa [show -2 * (μ₀ / ε) = -2 * μ₀ / ε by ring] using hmul
  have hc_le : |x₀ + μ₀ / 2 + ε / 4| ≤ |x₀| + μ₀ / 2 + 1 := by
    calc |x₀ + μ₀ / 2 + ε / 4|
      _ ≤ |x₀ + μ₀ / 2| + |ε / 4| := abs_add_le _ _
      _ ≤ |x₀| + |μ₀ / 2| + |ε / 4| := by gcongr; exact abs_add_le _ _
      _ = |x₀| + μ₀ / 2 + ε / 4 := by
          rw [abs_of_pos (half_pos hμ₀), abs_of_pos (div_pos hε0 (by norm_num))]
      _ ≤ |x₀| + μ₀ / 2 + 1 := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  calc |x₀ + μ₀ / 2 + ε / 4| * Real.exp (-2 * slowDriftCrossTime μ₀ ε x₀)
    _ ≤ (|x₀| + μ₀ / 2 + 1) * Real.exp (-2 * μ₀ / ε) :=
        mul_le_mul hc_le hexp_le (Real.exp_pos _).le (by positivity)

/-- Super-polynomial decay of the crossing-time exponential remainder: for every `k : ℕ`,
`(x₀ + μ₀ / 2 + ε / 4) * exp(-2 * t_cross) = o(ε ^ k)` as `ε → 0⁺`. -/
theorem slowDriftCrossTime_remainder_isLittleO_pow {μ₀ x₀ : ℝ}
    (hμ₀ : 0 < μ₀) (hx₀ : x₀ ≤ 0) (k : ℕ) :
    (fun ε ↦ (x₀ + μ₀ / 2 + ε / 4) * Real.exp (-2 * slowDriftCrossTime μ₀ ε x₀))
      =o[𝓝[>] 0] (fun ε ↦ ε ^ k) := by
  refine (slowDriftCrossTime_remainder_isBigO hμ₀ hx₀).trans_isLittleO ?_
  rw [isLittleO_iff_tendsto' ?_]
  · have hinv : Tendsto (fun ε : ℝ ↦ 2 * μ₀ / ε) (𝓝[>] 0) atTop :=
      tendsto_const_nhds.pos_mul_atTop (by positivity) tendsto_inv_nhdsGT_zero
    have hexp : Tendsto (fun u : ℝ ↦ (u ^ k) / Real.exp u) atTop (𝓝 0) := by
      have h := (Real.tendsto_exp_div_pow_atTop k).inv_tendsto_atTop
      refine h.congr fun u ↦ by simp
    have hcomp : Tendsto (fun ε : ℝ ↦ ((2 * μ₀ / ε) ^ k) / Real.exp (2 * μ₀ / ε))
        (𝓝[>] 0) (𝓝 0) := hexp.comp hinv
    have hconst := hcomp.div_const ((2 * μ₀) ^ k)
    rw [zero_div] at hconst
    refine hconst.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : ε ≠ 0 := (Set.mem_Ioi.mp hε).ne'
    have hμ0 : (2 * μ₀) ^ k ≠ 0 := pow_ne_zero k (by positivity)
    rw [div_pow, show (-2 * μ₀ / ε : ℝ) = -(2 * μ₀ / ε) by ring, Real.exp_neg]
    field_simp [hε0, hμ0]
  · filter_upwards [self_mem_nhdsWithin] with ε hε h0
    exact absurd h0 (pow_ne_zero k hε.ne')

/-! ### 3. Asymptotic Expansions: Lemma 1 and Lemma A -/

private lemma abs_log_one_add_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  have hu_ge : -1 / 2 ≤ u := by linarith [neg_abs_le u]
  have hu1_pos : 0 < 1 + u := by linarith
  have hupper : Real.log (1 + u) - u ≤ 0 := by
    linarith [Real.log_le_sub_one_of_pos hu1_pos]
  have hinv_pos : 0 < (1 + u)⁻¹ := inv_pos.mpr hu1_pos
  have hlower_inv : -Real.log (1 + u) ≤ (1 + u)⁻¹ - 1 := by
    simpa [Real.log_inv] using Real.log_le_sub_one_of_pos hinv_pos
  have hinv_id : (1 + u)⁻¹ - 1 = -u / (1 + u) := by
    field_simp [hu1_pos.ne']
    ring
  rw [hinv_id] at hlower_inv
  have hdiv_ge : -u / (1 + u) = -(u / (1 + u)) := neg_div (1 + u) u
  have hlog_ge : u / (1 + u) ≤ Real.log (1 + u) := by linarith
  have hsub_id : u / (1 + u) - u = -(u ^ 2 / (1 + u)) := by
    field_simp [hu1_pos.ne']
    ring
  have hbound : u ^ 2 / (1 + u) ≤ 2 * u ^ 2 := by
    rw [div_le_iff₀ hu1_pos]
    nlinarith [sq_nonneg u]
  have hlower : -(2 * u ^ 2) ≤ Real.log (1 + u) - u := by linarith
  exact abs_le.mpr ⟨hlower, hupper.trans (by positivity)⟩

private lemma abs_log_one_add_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u)| ≤ 2 * |u| := by
  have h1 := abs_log_one_add_sub_le hu
  have hsq : u ^ 2 ≤ (1 / 2) * |u| := by
    calc u ^ 2 = |u| * |u| := by rw [← sq_abs, sq]
      _ ≤ (1 / 2) * |u| := mul_le_mul_of_nonneg_right hu (abs_nonneg u)
  calc |Real.log (1 + u)|
    _ = |(Real.log (1 + u) - u) + u| := by ring_nf
    _ ≤ |Real.log (1 + u) - u| + |u| := abs_add_le _ _
    _ ≤ 2 * u ^ 2 + |u| := by linarith
    _ ≤ 2 * ((1 / 2) * |u|) + |u| := by linarith
    _ = 2 * |u| := by ring

private lemma tendsto_log_const_div_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ Real.log (c / ε)) (𝓝[>] 0) atTop := by
  refine Real.tendsto_log_atTop.comp ?_
  exact tendsto_const_nhds.pos_mul_atTop hc tendsto_inv_nhdsGT_zero

private lemma tendsto_mul_log_const_div_sq_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ ε * (Real.log (c / ε)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hlog : Real.log =o[𝓝[>] 0] (fun ε : ℝ ↦ ε ^ (-1 / 4 : ℝ)) :=
    isLittleO_log_rpow_nhdsGT_zero (by norm_num)
  have hinv_log : (fun ε : ℝ ↦ Real.log (c / ε)) =o[𝓝[>] 0] (fun ε : ℝ ↦ ε ^ (-1 / 4 : ℝ)) := by
    have hconst : (fun _ : ℝ ↦ Real.log c) =o[𝓝[>] 0] (fun ε : ℝ ↦ ε ^ (-1 / 4 : ℝ)) := by
      refine isLittleO_of_tendsto' ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with ε hε h0
        exact absurd h0 (Real.rpow_pos_of_pos hε (-1 / 4)).ne'
      · have hr : Tendsto (fun ε : ℝ ↦ ε ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
          ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).tendsto' 0 0
            (Real.zero_rpow (by norm_num))).mono_left nhdsWithin_le_nhds
        have heq : (fun ε : ℝ ↦ Real.log c / ε ^ (-1 / 4 : ℝ)) =ᶠ[𝓝[>] 0]
            (fun ε : ℝ ↦ Real.log c * ε ^ (1 / 4 : ℝ)) := by
          filter_upwards [self_mem_nhdsWithin] with ε hε
          rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by norm_num, Real.rpow_neg (Set.mem_Ioi.mp hε).le,
            div_inv_eq_mul]
        refine (tendsto_congr' heq).mpr ?_
        simpa using hr.const_mul (Real.log c)
    have hdiff := hconst.sub hlog
    refine hdiff.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [Real.log_div hc.ne' (Set.mem_Ioi.mp hε).ne']
  have hsq : (fun ε : ℝ ↦ (Real.log (c / ε)) ^ 2) =o[𝓝[>] 0] (fun ε : ℝ ↦ ε ^ (-1 / 2 : ℝ)) := by
    have hmul := hinv_log.mul hinv_log
    refine hmul.congr' ?_ ?_
    · filter_upwards with ε; ring
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [← Real.rpow_add hε]
      norm_num
  have heps : (fun ε : ℝ ↦ ε * (Real.log (c / ε)) ^ 2) =o[𝓝[>] 0]
      (fun ε : ℝ ↦ ε * ε ^ (-1 / 2 : ℝ)) :=
    (isBigO_refl id (𝓝[>] 0)).mul_isLittleO hsq
  have hbase : Tendsto (fun ε : ℝ ↦ ε * ε ^ (-1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hr : Tendsto (fun ε : ℝ ↦ ε ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
      ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto' 0 0
        (Real.zero_rpow (by norm_num))).mono_left nhdsWithin_le_nhds
    refine hr.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    calc ε ^ (1 / 2 : ℝ) = ε ^ (1 + (-1 / 2 : ℝ)) := by norm_num
      _ = ε ^ (1 : ℝ) * ε ^ (-1 / 2 : ℝ) := Real.rpow_add hε 1 (-1 / 2)
      _ = ε * ε ^ (-1 / 2 : ℝ) := by rw [Real.rpow_one]
  exact heps.tendsto_zero_of_tendsto hbase

private lemma tendsto_mul_log_const_div_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ ε * Real.log (c / ε)) (𝓝[>] 0) (𝓝 0) := by
  have hsq := tendsto_mul_log_const_div_sq_zero hc
  have hlog := tendsto_log_const_div_atTop hc
  have hle : ∀ᶠ ε in 𝓝[>] 0, ‖ε * Real.log (c / ε)‖ ≤ ε * (Real.log (c / ε)) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin, hlog.eventually_ge_atTop 1] with ε hε hL
    have hε0 : 0 < ε := hε
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hε0, abs_of_nonneg (by linarith)]
    calc ε * Real.log (c / ε) = ε * (1 * Real.log (c / ε)) := by ring
      _ ≤ ε * (Real.log (c / ε) * Real.log (c / ε)) := by gcongr
      _ = ε * (Real.log (c / ε)) ^ 2 := by ring
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hle)

/-- **Lemma 1** (`final1D.tex`, Section 2): for fixed `0 < μ₀`, `x₀ ≤ 0`, `0 < K`,
and zero oscillatory forcing `A = 0`, the tipping parameter admits the 3-term asymptotic expansion
`μ_TP = -ε / 2 - (ε / 2) log(2K/ε) - (ε² / (8K)) log(2K/ε) + O(ε²)` (hence `o(ε² log(2K/ε))`)
as `ε → 0⁺`. -/
theorem lemma1_slowDrift_asymptotic {μ₀ x₀ K : ℝ} (hμ₀ : 0 < μ₀) (hx₀ : x₀ ≤ 0) (hK : 0 < K)
    (ω : ℝ) :
    (fun ε ↦ nonSmoothTippingMu μ₀ ε 0 ω x₀ K -
        (-ε / 2 - (ε / 2) * Real.log (2 * K / ε) - (ε ^ 2 / (8 * K)) * Real.log (2 * K / ε)))
      =O[𝓝[>] 0] (fun ε ↦ ε ^ 2) ∧
    (fun ε ↦ nonSmoothTippingMu μ₀ ε 0 ω x₀ K -
        (-ε / 2 - (ε / 2) * Real.log (2 * K / ε) - (ε ^ 2 / (8 * K)) * Real.log (2 * K / ε)))
      =o[𝓝[>] 0] (fun ε ↦ ε ^ 2 * Real.log (2 * K / ε)) := by
  let t_c : ℝ → ℝ := fun ε ↦ slowDriftCrossTime μ₀ ε x₀
  let R : ℝ → ℝ := fun ε ↦ (x₀ + μ₀ / 2 + ε / 4) * Real.exp (-2 * t_c ε)
  let t_TP : ℝ → ℝ := fun ε ↦ nonSmoothTippingTime μ₀ ε 0 ω x₀ K
  let s : ℝ → ℝ := fun ε ↦ t_TP ε - t_c ε
  let L : ℝ → ℝ := fun ε ↦ Real.log (2 * K / ε)
  let u : ℝ → ℝ := fun ε ↦ ε * (s ε + 1) / (2 * K) - R ε / K
  have hR_o2 : R =o[𝓝[>] 0] (fun ε ↦ ε ^ 2) :=
    slowDriftCrossTime_remainder_isLittleO_pow hμ₀ hx₀ 2
  have hR_o1 : R =o[𝓝[>] 0] id := by
    refine hR_o2.trans_isBigO ?_
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_pow, abs_of_pos hε.1, one_mul]
    nlinarith [hε.1, hε.2]
  have hid_zero : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hR_zero : Tendsto R (𝓝[>] 0) (𝓝 0) := hR_o1.isBigO.trans_tendsto hid_zero
  have hR_div_o1 : (fun ε ↦ R ε / ε) =o[𝓝[>] 0] id := by
    rw [isLittleO_iff]
    intro c hc
    filter_upwards [self_mem_nhdsWithin, hR_o2.bound hc] with ε hε hbd
    have hε0 : 0 < ε := hε
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_div, abs_of_pos hε0, div_le_iff₀ hε0]
    simpa [Real.norm_eq_abs, sq, abs_mul, abs_of_pos hε0, mul_assoc] using hbd
  have hR_div_zero : Tendsto (fun ε ↦ R ε / ε) (𝓝[>] 0) (𝓝 0) :=
    hR_div_o1.isBigO.trans_tendsto hid_zero
  have hs_pos : ∀ ε > 0, 0 < s ε := fun ε hε ↦ by
    have hlt : ∀ t ∈ Icc 0 (t_c ε), smoothedSol 0 μ₀ ε 0 ω x₀ t < K := by
      intro t ht
      rw [smoothedSol_zero_alpha]
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · rw [nonSmoothSol_zero_time]; linarith
      · rcases eq_or_lt_of_le ht.2 with rfl | htc
        · rw [(nonSmoothSol_slowDriftCrossTime_spec hμ₀ hε hx₀).2.1]; exact hK
        · exact ((nonSmoothSol_slowDriftCrossTime_spec hμ₀ hε hx₀).2.2.1 t ⟨ht0, htc⟩).trans hK
    have ht_lt : t_c ε < t_TP ε := by
      dsimp only [t_TP]
      rw [nonSmoothTippingTime_def]
      exact lt_tippingTime_of_forall_lt le_rfl hε (slowDriftCrossTime_pos hμ₀ hε hx₀).le hlt
    exact sub_pos.mpr ht_lt
  have hs_eq : ∀ ε > 0,
      (ε / 2 - R ε) * Real.exp (2 * s ε) = K + ε / 2 + ε * s ε / 2 - R ε := fun ε hε ↦ by
    have hhit : nonSmoothSol μ₀ ε 0 ω x₀ (t_TP ε) = K := by
      rw [← smoothedSol_zero_alpha]
      dsimp only [t_TP]
      rw [nonSmoothTippingTime_def]
      exact smoothedSol_tippingTime le_rfl hε (hx₀.trans hK.le)
    have htc_le : t_c ε ≤ t_TP ε := by linarith [hs_pos ε hε]
    rw [nonSmoothSol_eq_posSlowDriftSol_on hμ₀ hε hx₀ htc_le, posSlowDriftSol_apply] at hhit
    have hcross := driftParam_slowDriftCrossTime hμ₀ hε hx₀
    rw [driftParam_apply] at hcross
    have hcross' : μ₀ - ε * t_c ε = -ε / 2 + 2 * R ε := by
      dsimp only [t_c, R]
      linarith
    have htp : t_TP ε = t_c ε + s ε := by simp [s]
    rw [htp] at hhit
    have hdiff : t_c ε + s ε - t_c ε = s ε := by ring
    rw [hdiff] at hhit
    have hlin : (μ₀ - ε * (t_c ε + s ε)) / 2 - ε / 4 = R ε - ε * s ε / 2 - ε / 2 := by
      linarith [hcross']
    have hhit' : (ε / 2 - R ε) * Real.exp (2 * s ε) +
        (μ₀ - ε * (t_c ε + s ε)) / 2 - ε / 4 = K := hhit
    linarith
  have hlog_atTop : Tendsto L (𝓝[>] 0) atTop := tendsto_log_const_div_atTop (by positivity)
  have hεL_zero : Tendsto (fun ε ↦ ε * L ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_mul_log_const_div_zero (by positivity)
  have hs_log_bound : ∀ᶠ ε in 𝓝[>] 0, s ε ≤ 2 * L ε := by
    have hR_small : ∀ᶠ ε in 𝓝[>] 0, |R ε| ≤ ε / 4 ∧ |R ε| ≤ K / 2 := by
      have h1 : ∀ᶠ ε in 𝓝[>] 0, ‖R ε‖ ≤ (1 / 4 : ℝ) * ‖ε‖ :=
        hR_o1.bound (by norm_num : (0 : ℝ) < 1 / 4)
      have h2 : ∀ᶠ ε in 𝓝[>] 0, |R ε| < K / 2 := by
        simpa [Real.norm_eq_abs] using
          (tendsto_zero_iff_norm_tendsto_zero.mp hR_zero).eventually (gt_mem_nhds (half_pos hK))
      filter_upwards [self_mem_nhdsWithin, h1, h2] with ε hε h1' h2'
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε] at h1'
      exact ⟨by linarith, h2'.le⟩
    filter_upwards [self_mem_nhdsWithin, Ioc_mem_nhdsGT (lt_min hK zero_lt_one),
      Ioc_mem_nhdsGT (by positivity : 0 < K / 2), hR_small,
      hlog_atTop.eventually_ge_atTop 2] with ε hε hε_min hε_K2 hR hL2
    have hε0 : 0 < ε := hε
    have hεK : ε ≤ K := hε_min.2.trans (min_le_left _ _)
    have hs0 : 0 < s ε := hs_pos ε hε0
    have hmain := hs_eq ε hε0
    have hlhs : (ε / 4) * Real.exp (2 * s ε) ≤ (ε / 2 - R ε) * Real.exp (2 * s ε) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      linarith [abs_le.mp hR.1]
    have hexp_s : s ε < Real.exp (s ε) := by linarith [Real.add_one_lt_exp hs0.ne']
    have hrhs : K + ε / 2 + ε * s ε / 2 - R ε ≤ 2 * K + (ε / 2) * Real.exp (s ε) := by
      have h1 : ε * s ε / 2 ≤ (ε / 2) * Real.exp (s ε) := by nlinarith
      linarith [abs_le.mp hR.2]
    have hquad : Real.exp (2 * s ε) ≤ 8 * K / ε + 2 * Real.exp (s ε) := by
      have hle : (ε / 4) * Real.exp (2 * s ε) ≤ 2 * K + (ε / 2) * Real.exp (s ε) :=
        hlhs.trans (hmain.symm ▸ hrhs)
      have hle4 := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 4 / ε)
      have h1 : (4 / ε) * ((ε / 4) * Real.exp (2 * s ε)) = Real.exp (2 * s ε) := by
        field_simp [hε0.ne']
      have h2 : (4 / ε) * (2 * K + (ε / 2) * Real.exp (s ε)) =
          8 * K / ε + 2 * Real.exp (s ε) := by
        field_simp [hε0.ne']
        ring
      linarith
    have hsq_bound : (Real.exp (s ε) - 1) ^ 2 ≤ 9 * K / ε := by
      have he2 : Real.exp (2 * s ε) = (Real.exp (s ε)) ^ 2 := by
        rw [show 2 * s ε = s ε + s ε by ring, Real.exp_add, sq]
      have hK_ge1 : 1 ≤ K / ε := (one_le_div hε0).mpr hεK
      have h9 : 8 * K / ε + 1 ≤ 9 * K / ε := by
        have hdiff : 9 * K / ε - 8 * K / ε = K / ε := by ring
        linarith
      nlinarith
    have hexp_ge1 : 0 ≤ Real.exp (s ε) - 1 := sub_nonneg.mpr (Real.one_le_exp hs0.le)
    have hrt : Real.exp (s ε) - 1 ≤ 3 * Real.sqrt (K / ε) := by
      have h := Real.sqrt_le_sqrt hsq_bound
      rw [Real.sqrt_sq hexp_ge1, show 9 * K / ε = 3 ^ 2 * (K / ε) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at h
      exact h
    have hrt_ge1 : 1 ≤ Real.sqrt (K / ε) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt ((one_le_div hε0).mpr hεK)
    have hexp_le : Real.exp (s ε) ≤ 4 * Real.sqrt (K / ε) := by linarith
    have hexp2_le : Real.exp (2 * s ε) ≤ 16 * K / ε := by
      have he2 : Real.exp (2 * s ε) = (Real.exp (s ε)) ^ 2 := by
        rw [show 2 * s ε = s ε + s ε by ring, Real.exp_add, sq]
      have hsq : (Real.sqrt (K / ε)) ^ 2 = K / ε := Real.sq_sqrt (div_nonneg hK.le hε0.le)
      calc Real.exp (2 * s ε) = (Real.exp (s ε)) ^ 2 := he2
        _ ≤ (4 * Real.sqrt (K / ε)) ^ 2 := by gcongr
        _ = 16 * (Real.sqrt (K / ε)) ^ 2 := by ring
        _ = 16 * (K / ε) := by rw [hsq]
        _ = 16 * K / ε := by ring
    have hlog_le : 2 * s ε ≤ Real.log (16 * K / ε) := by
      rw [← Real.log_exp (2 * s ε)]
      exact Real.log_le_log (Real.exp_pos _) hexp2_le
    have hlog_split : Real.log (16 * K / ε) = Real.log 8 + L ε := by
      rw [show 16 * K / ε = 8 * (2 * K / ε) by ring, Real.log_mul (by norm_num) (by positivity)]
    have hlog8 : Real.log 8 ≤ 3 * L ε := by
      have hexp8 : (8 : ℝ) < Real.exp 3 := by
        have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
        have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
          rw [← Real.exp_nat_mul]
          norm_num
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ < (Real.exp 1) ^ 3 := by gcongr
          _ = Real.exp 3 := h3.symm
      have hl : Real.log 8 < 3 := by
        rw [← Real.log_exp 3]
        exact Real.log_lt_log (by norm_num) hexp8
      linarith
    linarith
  have hs_O_L : s =O[𝓝[>] 0] L := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [self_mem_nhdsWithin, hs_log_bound, hlog_atTop.eventually_ge_atTop 0] with
      ε hε hsL hL0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hs_pos ε hε), abs_of_nonneg hL0]
    exact hsL
  have hu_O : u =O[𝓝[>] 0] (fun ε ↦ ε * L ε) := by
    have h1 : (fun ε ↦ ε * s ε / (2 * K)) =O[𝓝[>] 0] (fun ε ↦ ε * L ε) := by
      have hmul := ((isBigO_refl id (𝓝[>] 0)).mul hs_O_L).const_mul_left (1 / (2 * K))
      refine hmul.congr_left fun ε ↦ by simp [div_eq_mul_inv]; ring
    have h2 : (fun ε ↦ ε / (2 * K)) =O[𝓝[>] 0] (fun ε ↦ ε * L ε) := by
      refine IsBigO.of_bound (1 / (2 * K)) ?_
      filter_upwards [self_mem_nhdsWithin, hlog_atTop.eventually_ge_atTop 1] with ε hε hL1
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hε,
        abs_of_pos (by positivity : 0 < 2 * K), abs_mul, abs_of_pos hε,
        abs_of_nonneg (by linarith)]
      have hmul_le : ε ≤ ε * L ε := le_mul_of_one_le_right hε.le hL1
      calc ε / (2 * K) = (1 / (2 * K)) * ε := by ring
        _ ≤ (1 / (2 * K)) * (ε * L ε) := mul_le_mul_of_nonneg_left hmul_le (by positivity)
    have h3 : (fun ε ↦ R ε / K) =O[𝓝[>] 0] (fun ε ↦ ε * L ε) := by
      have hR_K : (fun ε ↦ R ε / K) =O[𝓝[>] 0] id :=
        (hR_o1.isBigO.const_mul_left (1 / K)).congr_left fun ε ↦ by ring
      refine hR_K.trans ?_
      refine IsBigO.of_bound 1 ?_
      filter_upwards [self_mem_nhdsWithin, hlog_atTop.eventually_ge_atTop 1] with ε hε hL1
      rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_pos hε, abs_mul, abs_of_pos hε,
        abs_of_nonneg (by linarith), one_mul]
      exact le_mul_of_one_le_right hε.le hL1
    have hsum := (h1.add h2).sub h3
    refine hsum.congr_left fun ε ↦ ?_
    simp only [u]
    ring
  have hu_zero : Tendsto u (𝓝[>] 0) (𝓝 0) := hu_O.trans_tendsto hεL_zero
  have hu_half : ∀ᶠ ε in 𝓝[>] 0, |u ε| ≤ 1 / 2 := by
    have h := (tendsto_zero_iff_norm_tendsto_zero.mp hu_zero).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [h] with ε hε
    simpa [Real.norm_eq_abs] using hε.le
  have h2R_half : ∀ᶠ ε in 𝓝[>] 0, |2 * R ε / ε| ≤ 1 / 2 := by
    have ht : Tendsto (fun ε ↦ 2 * R ε / ε) (𝓝[>] 0) (𝓝 0) := by
      have h := hR_div_zero.const_mul 2
      rw [mul_zero] at h
      exact h.congr fun ε ↦ (mul_div_assoc 2 (R ε) ε).symm
    have h := (tendsto_zero_iff_norm_tendsto_zero.mp ht).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [h] with ε hε
    rw [Real.norm_eq_abs] at hε
    exact hε.le
  have hs_exact_log : ∀ᶠ ε in 𝓝[>] 0,
      s ε = (1 / 2) * L ε + (1 / 2) * Real.log (1 + u ε) -
        (1 / 2) * Real.log (1 - 2 * R ε / ε) := by
    have hR_qtr : ∀ᶠ ε in 𝓝[>] 0, |R ε| ≤ ε / 4 := by
      have h1 : ∀ᶠ ε in 𝓝[>] 0, ‖R ε‖ ≤ (1 / 4 : ℝ) * ‖ε‖ :=
        hR_o1.bound (by norm_num : (0 : ℝ) < 1 / 4)
      filter_upwards [self_mem_nhdsWithin, h1] with ε hε h1'
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε] at h1'
      linarith
    filter_upwards [self_mem_nhdsWithin, hR_qtr, hu_half, h2R_half] with ε hε hR1 hu1 h2R1
    have hε0 : 0 < ε := hε
    have hden_pos : 0 < 1 - 2 * R ε / ε := by linarith [abs_le.mp h2R1]
    have hnum_pos : 0 < 1 + u ε := by linarith [abs_le.mp hu1]
    have hdiv_pos : 0 < ε / 2 - R ε := by linarith [abs_le.mp hR1]
    have hexp_eq : Real.exp (2 * s ε) = (2 * K / ε) * ((1 + u ε) / (1 - 2 * R ε / ε)) := by
      have hmain := hs_eq ε hε0
      have h1 : Real.exp (2 * s ε) = (K + ε / 2 + ε * s ε / 2 - R ε) / (ε / 2 - R ε) :=
        eq_div_of_mul_eq hdiv_pos.ne' (by linarith)
      rw [h1]
      simp only [u]
      field_simp [hε0.ne', hK.ne', hden_pos.ne', hdiv_pos.ne']
      ring
    have hlog := congrArg Real.log hexp_eq
    rw [Real.log_exp, Real.log_mul (by positivity) (div_pos hnum_pos hden_pos).ne',
      Real.log_div hnum_pos.ne' hden_pos.ne'] at hlog
    linarith
  let δ : ℝ → ℝ := fun ε ↦ s ε - (1 / 2) * L ε
  have hlog_R_O : (fun ε ↦ Real.log (1 - 2 * R ε / ε)) =O[𝓝[>] 0] id := by
    have hle : (fun ε ↦ Real.log (1 + -(2 * R ε / ε))) =O[𝓝[>] 0]
        (fun ε ↦ -(2 * R ε / ε)) := by
      refine IsBigO.of_bound 2 ?_
      filter_upwards [h2R_half] with ε hε
      have hneg : |-(2 * R ε / ε)| ≤ 1 / 2 := by rw [abs_neg]; exact hε
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact abs_log_one_add_le hneg
    have hR2 : (fun ε ↦ -(2 * R ε / ε)) =O[𝓝[>] 0] id :=
      (hR_div_o1.isBigO.const_mul_left (-2)).congr_left fun ε ↦ by ring
    exact (hle.congr_left fun ε ↦ by ring_nf).trans hR2
  have hδ_zero : Tendsto δ (𝓝[>] 0) (𝓝 0) := by
    have hlog_u_O : (fun ε ↦ Real.log (1 + u ε)) =O[𝓝[>] 0] (fun ε ↦ ε * L ε) := by
      have hle : (fun ε ↦ Real.log (1 + u ε)) =O[𝓝[>] 0] u := by
        refine IsBigO.of_bound 2 ?_
        filter_upwards [hu_half] with ε hε
        simpa [Real.norm_eq_abs] using abs_log_one_add_le hε
      exact hle.trans hu_O
    have hδ_O : δ =O[𝓝[>] 0] (fun ε ↦ ε * L ε + ε) := by
      have hR_sum : (fun ε ↦ Real.log (1 - 2 * R ε / ε)) =O[𝓝[>] 0] (fun ε ↦ ε * L ε + ε) := by
        refine hlog_R_O.trans ?_
        refine IsBigO.of_bound 1 ?_
        filter_upwards [self_mem_nhdsWithin, hlog_atTop.eventually_ge_atTop 0] with ε hε hL0
        rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_pos hε,
          abs_of_nonneg (add_nonneg (mul_nonneg hε.le hL0) hε.le), one_mul]
        nlinarith [show 0 < ε from hε]
      have hu_sum : (fun ε ↦ Real.log (1 + u ε)) =O[𝓝[>] 0] (fun ε ↦ ε * L ε + ε) := by
        refine hlog_u_O.trans ?_
        refine IsBigO.of_bound 1 ?_
        filter_upwards [self_mem_nhdsWithin, hlog_atTop.eventually_ge_atTop 0] with ε hε hL0
        rw [Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hε.le hL0),
          abs_of_nonneg (add_nonneg (mul_nonneg hε.le hL0) hε.le), one_mul]
        linarith [show 0 < ε from hε]
      have hcomb := (hu_sum.const_mul_left (1 / 2)).sub (hR_sum.const_mul_left (1 / 2))
      refine hcomb.congr' ?_ EventuallyEq.rfl
      filter_upwards [hs_exact_log] with ε hε
      simp only [δ]
      linarith
    have hsum_zero : Tendsto (fun ε ↦ ε * L ε + ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using hεL_zero.add hid_zero
    exact hδ_O.trans_tendsto hsum_zero
  have hs_rem_O : (fun ε ↦ s ε - (1 / 2) * L ε - (ε / (8 * K)) * L ε) =O[𝓝[>] 0] id := by
    have hlog_u_rem : (fun ε ↦ Real.log (1 + u ε) - u ε) =O[𝓝[>] 0] id := by
      have hsq : (fun ε ↦ Real.log (1 + u ε) - u ε) =O[𝓝[>] 0] (fun ε ↦ u ε ^ 2) := by
        refine IsBigO.of_bound 2 ?_
        filter_upwards [hu_half] with ε hε
        simpa [Real.norm_eq_abs, abs_sq] using abs_log_one_add_sub_le hε
      have hu2 : (fun ε ↦ u ε ^ 2) =o[𝓝[>] 0] id := by
        have hmul : (fun ε ↦ u ε ^ 2) =O[𝓝[>] 0] (fun ε ↦ (ε * L ε) ^ 2) := by
          simpa [sq] using hu_O.mul hu_O
        refine hmul.trans_isLittleO ?_
        rw [isLittleO_iff_tendsto'
          (by filter_upwards [self_mem_nhdsWithin] with ε hε h0; exact absurd h0 hε.ne')]
        have hzero := tendsto_mul_log_const_div_sq_zero (by positivity : 0 < 2 * K)
        refine hzero.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε hε
        have hε0 : ε ≠ 0 := (Set.mem_Ioi.mp hε).ne'
        simp only [L, id_eq]
        field_simp [hε0]
      exact (hsq.trans_isLittleO hu2).isBigO
    have hδε_rem : (fun ε ↦ (ε / (4 * K)) * δ ε) =O[𝓝[>] 0] id := by
      have h1 : (fun ε ↦ (1 / (4 * K)) * ε) =O[𝓝[>] 0] id :=
        (isBigO_refl id (𝓝[>] 0)).const_mul_left (1 / (4 * K))
      have hδ_o1 : δ =o[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) :=
        isLittleO_iff_tendsto' (Eventually.of_forall fun _ h ↦ absurd h one_ne_zero) |>.mpr
          (by simpa using hδ_zero)
      have hmul := (h1.mul_isLittleO hδ_o1).isBigO
      refine hmul.congr ?_ ?_
      · intro ε; ring
      · intro ε; simp
    have hlin_rem : (fun ε ↦ ε / (4 * K)) =O[𝓝[>] 0] id :=
      ((isBigO_refl id (𝓝[>] 0)).const_mul_left (1 / (4 * K))).congr_left
        fun ε ↦ by dsimp only [id]; ring
    have hR_rem : (fun ε ↦ R ε / (2 * K)) =O[𝓝[>] 0] id :=
      (hR_o1.isBigO.const_mul_left (1 / (2 * K))).congr_left fun ε ↦ by ring
    have hcomb :=
      ((((hlog_u_rem.const_mul_left (1 / 2)).add hδε_rem).add hlin_rem).sub hR_rem).sub
        (hlog_R_O.const_mul_left (1 / 2))
    refine hcomb.congr' ?_ EventuallyEq.rfl
    filter_upwards [hs_exact_log] with ε hε
    have hδ_eq : δ ε = s ε - (1 / 2) * L ε := rfl
    have hu_eq : u ε = ε * (s ε + 1) / (2 * K) - R ε / K := rfl
    have hlin_u : 1 / 2 * (Real.log (1 + u ε) - u ε) =
        1 / 2 * Real.log (1 + u ε) - 1 / 2 * (ε * (s ε + 1) / (2 * K) - R ε / K) := by
      rw [hu_eq]
      ring
    have hlin_δ : ε / (4 * K) * δ ε = ε / (4 * K) * (s ε - 1 / 2 * L ε) := by rw [hδ_eq]
    rw [hlin_u, hlin_δ, hε]
    ring
  have htip_bigO :
      (fun ε ↦ nonSmoothTippingMu μ₀ ε 0 ω x₀ K -
        (-ε / 2 - (ε / 2) * L ε - (ε ^ 2 / (8 * K)) * L ε)) =O[𝓝[>] 0] (fun ε ↦ ε ^ 2) := by
    have hmul : (fun ε ↦ -ε * (s ε - (1 / 2) * L ε - (ε / (8 * K)) * L ε)) =O[𝓝[>] 0]
        (fun ε ↦ ε ^ 2) := by
      have h := ((isBigO_refl id (𝓝[>] 0)).neg_left.mul hs_rem_O)
      refine h.congr ?_ ?_
      · intro ε; simp
      · intro ε; simp [sq]
    have hsum := (hR_o2.isBigO.const_mul_left 2).add hmul
    refine hsum.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : 0 < ε := hε
    have hcross := driftParam_slowDriftCrossTime hμ₀ hε0 hx₀
    rw [driftParam_apply] at hcross
    have hcross' : μ₀ - ε * t_c ε = -ε / 2 + 2 * R ε := by
      dsimp only [t_c, R]
      linarith
    have hmu_eq : nonSmoothTippingMu μ₀ ε 0 ω x₀ K = μ₀ - ε * t_TP ε :=
      nonSmoothTippingMu_def _ _ _ _ _ _
    have htp : t_TP ε = t_c ε + s ε := by simp [s]
    rw [hmu_eq, htp]
    calc 2 * R ε + -ε * (s ε - 1 / 2 * L ε - ε / (8 * K) * L ε)
      _ = (-ε / 2 + 2 * R ε) - ε * s ε -
            (-ε / 2 - ε / 2 * L ε - ε ^ 2 / (8 * K) * L ε) := by ring
      _ = (μ₀ - ε * t_c ε) - ε * s ε -
            (-ε / 2 - ε / 2 * L ε - ε ^ 2 / (8 * K) * L ε) := by rw [← hcross']
      _ = μ₀ - ε * (t_c ε + s ε) -
            (-ε / 2 - ε / 2 * L ε - ε ^ 2 / (8 * K) * L ε) := by ring
  have hsq_little : (fun ε ↦ ε ^ 2) =o[𝓝[>] 0] (fun ε ↦ ε ^ 2 * L ε) := by
    rw [isLittleO_iff_tendsto' ?_]
    · have hzero : Tendsto (fun ε ↦ (L ε)⁻¹) (𝓝[>] 0) (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hlog_atTop
      refine hzero.congr' ?_
      filter_upwards [self_mem_nhdsWithin, hlog_atTop.eventually_ge_atTop 1] with ε hε hL1
      have hε0 : ε ≠ 0 := (Set.mem_Ioi.mp hε).ne'
      field_simp [hε0]
    · filter_upwards [self_mem_nhdsWithin, hlog_atTop.eventually_ge_atTop 1] with ε hε hL1 h0
      have hne : ε ^ 2 * L ε ≠ 0 := mul_ne_zero (pow_ne_zero 2 hε.ne') (by linarith)
      exact absurd h0 hne
  exact ⟨htip_bigO, htip_bigO.trans_isLittleO hsq_little⟩

/-- **Lemma A** (`final1D.tex`, Introduction): for fixed `0 < μ₀`, `x₀ ≤ 0`, `0 < K`, and `A = 0`,
to leading order as `ε → 0⁺`, `μ_TP ~ -(ε * log(K / ε)) / 2`. -/
theorem lemmaA_slowDrift_leading {μ₀ x₀ K : ℝ} (hμ₀ : 0 < μ₀) (hx₀ : x₀ ≤ 0) (hK : 0 < K)
    (ω : ℝ) :
    (fun ε ↦ nonSmoothTippingMu μ₀ ε 0 ω x₀ K) ~[𝓝[>] 0]
      (fun ε ↦ -(ε * Real.log (K / ε)) / 2) := by
  let g : ℝ → ℝ := fun ε ↦ -(ε * Real.log (K / ε)) / 2
  have hlogK_atTop : Tendsto (fun ε : ℝ ↦ Real.log (K / ε)) (𝓝[>] 0) atTop :=
    tendsto_log_const_div_atTop hK
  have hid_o_g : id =o[𝓝[>] 0] g := by
    rw [isLittleO_iff_tendsto' ?_]
    · have hinv : Tendsto (fun ε : ℝ ↦ -2 / Real.log (K / ε)) (𝓝[>] 0) (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hlogK_atTop).const_mul (-2)
      refine hinv.congr' ?_
      filter_upwards [self_mem_nhdsWithin, hlogK_atTop.eventually_ge_atTop 1] with ε hε hL1
      have hε0 : ε ≠ 0 := (Set.mem_Ioi.mp hε).ne'
      have hL0 : Real.log (K / ε) ≠ 0 := by linarith
      simp only [g, id_eq]
      field_simp [hε0, hL0]
    · filter_upwards [self_mem_nhdsWithin, hlogK_atTop.eventually_ge_atTop 1] with ε hε hL1 h0
      have hne : g ε ≠ 0 := by
        simp only [g]
        exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hε.ne' (by linarith))) (by norm_num)
      exact absurd h0 hne
  have h1 := (lemma1_slowDrift_asymptotic hμ₀ hx₀ hK ω).1
  have hrem1 :
      (fun ε ↦ nonSmoothTippingMu μ₀ ε 0 ω x₀ K -
        (-ε / 2 - (ε / 2) * Real.log (2 * K / ε) - (ε ^ 2 / (8 * K)) * Real.log (2 * K / ε)))
      =o[𝓝[>] 0] g := by
    refine h1.trans_isLittleO ?_
    have hsq_o_id : (fun ε : ℝ ↦ ε ^ 2) =o[𝓝[>] 0] id := by
      rw [isLittleO_iff_tendsto'
        (by filter_upwards [self_mem_nhdsWithin] with ε hε h0; exact absurd h0 hε.ne')]
      have hid_zero : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      refine hid_zero.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      simp [sq, mul_div_cancel_right₀ _ (Set.mem_Ioi.mp hε).ne']
    exact hsq_o_id.trans hid_o_g
  have hrem2 : (fun ε : ℝ ↦ -ε / 2 - (ε / 2) * Real.log 2) =o[𝓝[>] 0] g := by
    have hO : (fun ε : ℝ ↦ -ε / 2 - (ε / 2) * Real.log 2) =O[𝓝[>] 0] id := by
      have hlin : (fun ε : ℝ ↦ (-1 / 2 - Real.log 2 / 2) * ε) =O[𝓝[>] 0] id :=
        (isBigO_refl id (𝓝[>] 0)).const_mul_left (-1 / 2 - Real.log 2 / 2)
      exact hlin.congr_left fun ε ↦ by ring
    exact hO.trans_isLittleO hid_o_g
  have hrem3 : (fun ε : ℝ ↦ -(ε ^ 2 / (8 * K)) * Real.log (2 * K / ε)) =o[𝓝[>] 0] g := by
    have ho_id : (fun ε : ℝ ↦ -(ε ^ 2 / (8 * K)) * Real.log (2 * K / ε)) =o[𝓝[>] 0] id := by
      rw [isLittleO_iff_tendsto'
        (by filter_upwards [self_mem_nhdsWithin] with ε hε h0; exact absurd h0 hε.ne')]
      have hzero := (tendsto_mul_log_const_div_zero (by positivity : 0 < 2 * K)).const_mul
        (-(1 / (8 * K)))
      rw [mul_zero] at hzero
      refine hzero.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : ε ≠ 0 := (Set.mem_Ioi.mp hε).ne'
      simp only [id_eq]
      field_simp [hε0, hK.ne']
    exact ho_id.trans hid_o_g
  have hdiff : (fun ε ↦ nonSmoothTippingMu μ₀ ε 0 ω x₀ K - g ε) =o[𝓝[>] 0] g := by
    have hsum := (hrem1.add hrem2).add hrem3
    refine hsum.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : 0 < ε := hε
    have hlog_split : Real.log (2 * K / ε) = Real.log 2 + Real.log (K / ε) := by
      rw [show 2 * K / ε = 2 * (K / ε) by ring, Real.log_mul (by norm_num) (by positivity)]
    simp only [g]
    rw [hlog_split]
    ring
  exact hdiff

/-! ### 4. Zero-Frequency Shift -/

private lemma nonSmoothVF_zero_freq_eq (μ₀ ε A : ℝ) :
    nonSmoothVF (driftParam μ₀ ε) (oscForcing A 0) =
      nonSmoothVF (driftParam (μ₀ - A) ε) (oscForcing 0 0) := by
  ext t x
  simp only [nonSmoothVF_apply, driftParam_apply, oscForcing_apply, zero_mul, Real.cos_zero,
    mul_one]
  ring

/-- Exact trajectory equivalence at zero frequency `ω = 0`: constant forcing `A cos(0) = A`
reduces `nonSmoothSol μ₀ ε A 0 x₀` to the unforced slow-drift solution with shifted initial
parameter `μ₀ - A` (`final1D.tex`, Section 4.1). -/
theorem nonSmoothSol_zero_freq (μ₀ ε A x₀ : ℝ) :
    nonSmoothSol μ₀ ε A 0 x₀ = nonSmoothSol (μ₀ - A) ε 0 0 x₀ := by
  rw [nonSmoothSol_def, nonSmoothSol_def, nonSmoothVF_zero_freq_eq μ₀ ε A]

/-- Exact tipping-time identity at zero frequency `ω = 0`:
`nonSmoothTippingTime μ₀ ε A 0 x₀ K = nonSmoothTippingTime (μ₀ - A) ε 0 0 x₀ K`. -/
theorem nonSmoothTippingTime_zero_freq (μ₀ ε A x₀ K : ℝ) :
    nonSmoothTippingTime μ₀ ε A 0 x₀ K = nonSmoothTippingTime (μ₀ - A) ε 0 0 x₀ K := by
  rw [nonSmoothTippingTime_def, nonSmoothTippingTime_def, tippingTime_def, tippingTime_def]
  have hsol : smoothedSol 0 μ₀ ε A 0 x₀ = smoothedSol 0 (μ₀ - A) ε 0 0 x₀ := by
    rw [smoothedSol_zero_alpha, smoothedSol_zero_alpha]
    exact nonSmoothSol_zero_freq μ₀ ε A x₀
  rw [hsol]

/-- Exact tipping-parameter shift at zero frequency `ω = 0` (`final1D.tex`):
`μ_TP(μ₀, ε, A, 0, x₀, K) = A + μ_TP(μ₀ - A, ε, 0, 0, x₀, K)`. -/
theorem nonSmoothTippingMu_zero_freq (μ₀ ε A x₀ K : ℝ) :
    nonSmoothTippingMu μ₀ ε A 0 x₀ K = A + nonSmoothTippingMu (μ₀ - A) ε 0 0 x₀ K := by
  rw [nonSmoothTippingMu_def, nonSmoothTippingMu_def, nonSmoothTippingTime_zero_freq]
  ring

/-- Asymptotic expansion at zero frequency `ω = 0` for `A < μ₀`, `x₀ ≤ 0`, and `0 < K`
(`final1D.tex`, `\label{omega0TP}` combined with `\label{ca7}` and Lemma A). -/
theorem nonSmoothTippingMu_zero_freq_asymptotic {μ₀ A x₀ K : ℝ}
    (hμ₀ : A < μ₀) (hx₀ : x₀ ≤ 0) (hK : 0 < K) :
    ((fun ε ↦ nonSmoothTippingMu μ₀ ε A 0 x₀ K -
        (A - ε / 2 - (ε / 2) * Real.log (2 * K / ε) - (ε ^ 2 / (8 * K)) * Real.log (2 * K / ε)))
      =O[𝓝[>] 0] (fun ε ↦ ε ^ 2)) ∧
    ((fun ε ↦ nonSmoothTippingMu μ₀ ε A 0 x₀ K -
        (A - ε / 2 - (ε / 2) * Real.log (2 * K / ε) - (ε ^ 2 / (8 * K)) * Real.log (2 * K / ε)))
      =o[𝓝[>] 0] (fun ε ↦ ε ^ 2 * Real.log (2 * K / ε))) ∧
    ((fun ε ↦ nonSmoothTippingMu μ₀ ε A 0 x₀ K - A) ~[𝓝[>] 0]
      (fun ε ↦ -(ε * Real.log (K / ε)) / 2)) := by
  have hshift_pos : 0 < μ₀ - A := sub_pos.mpr hμ₀
  have h1 := lemma1_slowDrift_asymptotic hshift_pos hx₀ hK 0
  have hA := lemmaA_slowDrift_leading hshift_pos hx₀ hK 0
  have heq1 : (fun ε ↦ nonSmoothTippingMu μ₀ ε A 0 x₀ K -
      (A - ε / 2 - (ε / 2) * Real.log (2 * K / ε) - (ε ^ 2 / (8 * K)) * Real.log (2 * K / ε))) =
      fun ε ↦ nonSmoothTippingMu (μ₀ - A) ε 0 0 x₀ K -
        (-ε / 2 - (ε / 2) * Real.log (2 * K / ε) - (ε ^ 2 / (8 * K)) * Real.log (2 * K / ε)) := by
    ext ε
    rw [nonSmoothTippingMu_zero_freq]
    ring
  have heqA : (fun ε ↦ nonSmoothTippingMu μ₀ ε A 0 x₀ K - A) =
      fun ε ↦ nonSmoothTippingMu (μ₀ - A) ε 0 0 x₀ K := by
    ext ε
    rw [nonSmoothTippingMu_zero_freq]
    ring
  rw [heq1, heqA]
  exact ⟨h1.1, h1.2, hA⟩

end Papers.arxiv_2305_09902
