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

public import Papers.arxiv_2305_09902.CyclicFoldCrossings
public import Papers.arxiv_2305_09902.CyclicFoldAsymptotics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Large-Frequency Crossing Asymptotics, Orbit Mean, Lemma 4, and Appendix B

Formalization of the periodic-orbit mean identities, Section 3.3 Lemma 4, and
Appendix B (`\label{31}`–`\label{36}` and repaired `\label{35}`) of Budd and Kuske
(`arXiv:2305.09902v1`) for `dx/dt = 2|x| - μ + A cos(ω t)` in the large-`ω` regime with `A > 0`
fixed. Lemma 3(i)–(iii) and Appendix B counterexamples live in `CyclicFoldLemma3.lean`.

## Main results

* **Orbit mean** (`orbitMean`, `orbitMean_negPeriodicOrbit`,
  `orbitMean_eq_of_isPhysicalSignChangingOrbit`, `orbitMean_eq_zero_at_cf`): exact period average
  `(ω / (2π)) ∫₀^{2π/ω} x(t) dt`, giving `-μ / 2` for `negPeriodicOrbit`, the exact crossing
  formula `(μ (b - a - π) - A (sin b - sin a)) / (2π)` for every `IsPhysicalSignChangingOrbit`,
  and `0` at the symmetric cyclic-fold orbit.
* **Uniform large-`ω` crossing estimates & Lemma 4** (`large_omega_crossing_sum_bound`,
  `large_omega_rescaled_sum_bound`, `large_omega_rescaled_diff_bound`, `appendixB_eq35_repaired`,
  `lemma4_large_omega_crossing_relation`): uniform bounds `|b - (π - a)| ≤ C (a / ω)`, the
  repaired rescaled identity `\label{35}` with `A`, and Lemma 4:
  `π μ = (4 A / ω) (a sin a + cos a) + O(a / ω² + 1 / ω³)`.

## Source correspondence

* `final1D.tex`, Section 3.2–3.3 (lines 428, 439–492) and Appendix B (lines 1205–1325).

## Formalization notes

* In `final1D.tex` Appendix B, `\label{35}` (line 1293) omits the factor `A` in `-π A sin(a)`;
  `appendixB_eq35_repaired` proves the sharp identity with `A`, and
  `appendixB_eq35_missing_A_counterexample` (`CyclicFoldLemma3.lean`) refutes the literal form.
-/

public section

namespace Papers.arxiv_2305_09902

open Filter Function Set Topology Asymptotics

/-! ### Private Trigonometric, Hyperbolic, and Exponential Helpers -/

private lemma hasDerivAt_mul_sin (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (ω * Real.cos (ω * t)) t :=
  ((Real.hasDerivAt_sin (ω * t)).comp t
    (by simpa using (hasDerivAt_id t).const_mul ω)).congr_deriv (by ring)

private lemma hasDerivAt_mul_cos (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-ω * Real.sin (ω * t)) t :=
  ((Real.hasDerivAt_cos (ω * t)).comp t
    (by simpa using (hasDerivAt_id t).const_mul ω)).congr_deriv (by ring)

private lemma nonneg_of_hasDerivAt_nonneg_on {f f' : ℝ → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hf0 : f 0 = 0) (hd : ∀ u ∈ Icc 0 b, HasDerivAt f (f' u) u)
    (hf' : ∀ u ∈ Icc 0 b, 0 ≤ f' u) : ∀ u ∈ Icc 0 b, 0 ≤ f u := by
  intro u hu
  have hmono : MonotoneOn f (Icc 0 b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
      (fun r hr ↦ (hd r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hd r (interior_subset hr)).differentiableAt.differentiableWithinAt)
      fun r hr ↦ by rw [(hd r (interior_subset hr)).deriv]; exact hf' r (interior_subset hr)
  simpa only [hf0] using hmono ⟨le_rfl, hb⟩ hu hu.1

private lemma exp_le_one_add_three_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t ≤ 1 + 3 * t := by
  have he1 : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
  linarith [nonneg_of_hasDerivAt_nonneg_on (f := fun r ↦ 1 + 3 * r - Real.exp r)
    (f' := fun r ↦ 3 - Real.exp r) ht0 (by simp)
    (fun r _ ↦ ((((hasDerivAt_id r).const_mul 3).const_add 1).sub
      (Real.hasDerivAt_exp r)).congr_deriv (by ring))
    (fun r hr ↦ by linarith [Real.exp_le_exp.mpr (hr.2.trans ht1)]) t ⟨ht0, le_rfl⟩]

private lemma exp_sub_one_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ≤ Real.exp t - 1 ∧ Real.exp t - 1 ≤ t + 3 / 2 * t ^ 2 := by
  refine ⟨by linarith [Real.add_one_le_exp t], ?_⟩
  linarith [nonneg_of_hasDerivAt_nonneg_on (f := fun r ↦ 1 + r + 3 / 2 * r ^ 2 - Real.exp r)
    (f' := fun r ↦ 1 + 3 * r - Real.exp r) ht0 (by simp)
    (fun r _ ↦ ((((hasDerivAt_id r).const_add 1).add
      ((hasDerivAt_pow 2 r).const_mul (3 / 2))).sub (Real.hasDerivAt_exp r)).congr_deriv (by ring))
    (fun r hr ↦ by linarith [exp_le_one_add_three_mul hr.1 (hr.2.trans ht1)]) t ⟨ht0, le_rfl⟩]

private lemma one_sub_exp_neg_bounds {t : ℝ} (ht0 : 0 ≤ t) :
    t - t ^ 2 / 2 ≤ 1 - Real.exp (-t) ∧ 1 - Real.exp (-t) ≤ t := by
  refine ⟨?_, by linarith [Real.add_one_le_exp (-t)]⟩
  linarith [nonneg_of_hasDerivAt_nonneg_on (f := fun r ↦ 1 - r + r ^ 2 / 2 - Real.exp (-r))
    (f' := fun r ↦ Real.exp (-r) - (1 - r)) ht0 (by simp)
    (fun r _ ↦ ((((hasDerivAt_const r 1).sub (hasDerivAt_id r)).add
      ((hasDerivAt_pow 2 r).div_const 2)).sub
      ((Real.hasDerivAt_exp (-r)).comp r (hasDerivAt_neg r))).congr_deriv (by ring))
    (fun r _ ↦ by linarith [Real.add_one_le_exp (-r)]) t ⟨ht0, le_rfl⟩]

private lemma sinh_bounds_on_unit {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ≤ Real.sinh t ∧ Real.sinh t ≤ 2 * t := by
  refine ⟨?_, ?_⟩
  · have h := nonneg_of_hasDerivAt_nonneg_on (f := fun r ↦ Real.sinh r - r)
      (f' := fun r ↦ Real.cosh r - 1) ht0 (by simp)
      (fun r _ ↦ (Real.hasDerivAt_sinh r).sub (hasDerivAt_id r))
      (fun r _ ↦ by
        nlinarith [Real.cosh_sq_sub_sinh_sq r, Real.cosh_pos r, sq_nonneg (Real.sinh r)])
      t ⟨ht0, le_rfl⟩
    linarith
  · rw [Real.sinh_eq]
    linarith [exp_le_one_add_three_mul ht0 ht1, Real.add_one_le_exp (-t)]

private lemma hasDerivAt_tanh (t : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh t ^ 2) t := by
  have hfn : Real.tanh = fun s ↦ Real.sinh s / Real.cosh s := funext Real.tanh_eq_sinh_div_cosh
  rw [hfn]
  refine ((Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne').congr_deriv
    ?_
  have hnum : Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t = 1 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq t, sq (Real.cosh t), sq (Real.sinh t)]
  rw [hnum]

private lemma tanh_bounds_nonneg {t : ℝ} (ht0 : 0 ≤ t) :
    0 ≤ t - Real.tanh t ∧ t - Real.tanh t ≤ t ^ 3 / 3 := by
  have h1 : ∀ r ∈ Icc 0 t, 0 ≤ r - Real.tanh r :=
    nonneg_of_hasDerivAt_nonneg_on (f := fun r ↦ r - Real.tanh r)
      (f' := fun r ↦ 1 - 1 / Real.cosh r ^ 2) ht0 (by simp)
      (fun r _ ↦ (hasDerivAt_id r).sub (hasDerivAt_tanh r))
      (fun r _ ↦ by
        have hch : 1 ≤ Real.cosh r := by
          nlinarith [Real.cosh_sq_sub_sinh_sq r, Real.cosh_pos r, sq_nonneg (Real.sinh r)]
        have : 1 / Real.cosh r ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
        linarith)
  have h2 : ∀ r ∈ Icc 0 t, 0 ≤ r ^ 3 / 3 - (r - Real.tanh r) :=
    nonneg_of_hasDerivAt_nonneg_on (f := fun r ↦ r ^ 3 / 3 - (r - Real.tanh r))
      (f' := fun r ↦ r ^ 2 - (1 - 1 / Real.cosh r ^ 2)) ht0 (by simp)
      (fun r _ ↦ (((hasDerivAt_pow 3 r).div_const 3).sub
        ((hasDerivAt_id r).sub (hasDerivAt_tanh r))).congr_deriv (by ring))
      (fun r hr ↦ by
        have ht_nn : 0 ≤ Real.tanh r := by
          rw [Real.tanh_eq_sinh_div_cosh]
          exact div_nonneg (Real.sinh_nonneg_iff.mpr hr.1) (Real.cosh_pos r).le
        have ht_le : Real.tanh r ≤ r := by linarith [h1 r hr]
        have hsq_eq : 1 - 1 / Real.cosh r ^ 2 = Real.tanh r ^ 2 := by
          rw [Real.tanh_eq_sinh_div_cosh, div_pow]
          have := Real.cosh_sq_sub_sinh_sq r
          field_simp [(Real.cosh_pos r).ne']; linarith
        rw [hsq_eq]; nlinarith)
  exact ⟨h1 t ⟨ht0, le_rfl⟩, by linarith [h2 t ⟨ht0, le_rfl⟩]⟩

private lemma abs_sin_ge_two_div_pi_mul_abs {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    2 / Real.pi * |x| ≤ |Real.sin x| := by
  rcases le_total 0 x with hnn | hnp
  · rw [abs_of_nonneg hnn] at hx ⊢
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnn (by linarith [Real.pi_pos]))]
    exact Real.mul_le_sin hnn hx
  · have hpos : 0 ≤ -x := neg_nonneg.mpr hnp
    rw [abs_of_nonpos hnp] at hx ⊢
    rw [← abs_neg (Real.sin x), ← Real.sin_neg,
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hpos (by linarith [Real.pi_pos]))]
    exact Real.mul_le_sin hpos hx

private lemma one_sub_cos_bounds (x : ℝ) :
    0 ≤ 1 - Real.cos x ∧ 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have hid : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have hc := Real.cos_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at hc
    linarith [Real.sin_sq_add_cos_sq (x / 2)]
  rw [hid]
  refine ⟨by positivity, ?_⟩
  have hle : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  nlinarith [sq_abs (Real.sin (x / 2)), sq_abs (x / 2), abs_nonneg (Real.sin (x / 2))]

private lemma abs_sin_sub_sin_le_delta (a b : ℝ) :
    |Real.sin b - Real.sin a| ≤ |b - (Real.pi - a)| := by
  rw [← Real.sin_pi_sub a]; exact Real.abs_sin_sub_sin_le _ _

private lemma abs_cos_add_cos_le_delta (a b : ℝ) :
    |Real.cos a + Real.cos b| ≤ |b - (Real.pi - a)| := by
  rw [show Real.cos a + Real.cos b = Real.cos b - Real.cos (Real.pi - a) by
    rw [Real.cos_pi_sub]; ring]
  exact Real.abs_cos_sub_cos_le _ _

/-! ### 1. Periodic-Orbit Mean (`orbitMean`) -/

/-- Period-average mean value `⟨x⟩ = (ω / (2π)) ∫₀^{2π/ω} x(t) dt` of a `(2π / ω)`-periodic
function (`final1D.tex`, lines 428, 460, 676, 1323). -/
noncomputable def orbitMean (ω : ℝ) (x : ℝ → ℝ) : ℝ :=
  (ω / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi / ω), x t

theorem orbitMean_def (ω : ℝ) :
    orbitMean ω = fun x ↦ (ω / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi / ω), x t := by
  rfl

@[simp, grind =]
theorem orbitMean_apply (ω : ℝ) (x : ℝ → ℝ) :
    orbitMean ω x = (ω / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi / ω), x t := by
  rfl

/-- Exact orbit mean of the all-negative periodic orbit: `⟨x_neg⟩ = -μ / 2` for all `ω ≠ 0`
(`final1D.tex:428`). -/
theorem orbitMean_negPeriodicOrbit {μ A ω : ℝ} (hω : ω ≠ 0) :
    orbitMean ω (negPeriodicOrbit μ A ω) = -μ / 2 := by
  rw [orbitMean_apply]
  let F : ℝ → ℝ := fun t ↦
    (-μ / 2) * t + (A / (4 + ω ^ 2)) * (-Real.cos (ω * t) + (2 / ω) * Real.sin (ω * t))
  have hF_d : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi / ω),
      HasDerivAt F (negPeriodicOrbit μ A ω t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (-μ / 2) * s) (-μ / 2) t := by
      simpa using (hasDerivAt_id t).const_mul (-μ / 2)
    have h2 : HasDerivAt (fun s : ℝ ↦ -Real.cos (ω * s) + (2 / ω) * Real.sin (ω * s))
        (ω * Real.sin (ω * t) + 2 * Real.cos (ω * t)) t := by
      refine ((hasDerivAt_mul_cos ω t).neg.add
        ((hasDerivAt_mul_sin ω t).const_mul (2 / ω))).congr_deriv ?_
      field_simp [hω]
    exact (h1.add (h2.const_mul (A / (4 + ω ^ 2)))).congr_deriv (by
      simp only [negPeriodicOrbit_apply, Qminus_apply])
  have hcont : Continuous (negPeriodicOrbit μ A ω) := by
    rw [negPeriodicOrbit_def, Qminus_def]
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_d
    (hcont.intervalIntegrable 0 (2 * Real.pi / ω))]
  dsimp only [F]
  simp only [mul_div_cancel₀ _ hω, mul_zero, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero,
    Real.sin_zero]
  field_simp [hω, Real.pi_ne_zero]
  ring

/-- At the grazing threshold `μ = grazingMu A ω`, the grazing periodic orbit has exact mean
`-grazingMu A ω / 2` (`final1D.tex:428`). -/
theorem orbitMean_negPeriodicOrbit_at_grazing {A ω : ℝ} (hω : ω ≠ 0) :
    orbitMean ω (negPeriodicOrbit (grazingMu A ω) A ω) = -grazingMu A ω / 2 :=
  orbitMean_negPeriodicOrbit hω

/-- Exact crossing-angle formula for the period mean of any `IsPhysicalSignChangingOrbit`:
`⟨x⟩ = (μ (b - a - π) - A (sin b - sin a)) / (2π)` (`final1D.tex:460, 1323`). -/
theorem orbitMean_eq_of_isPhysicalSignChangingOrbit {μ A ω a b Cp Cm : ℝ} {x : ℝ → ℝ}
    (hOrb : IsPhysicalSignChangingOrbit μ A ω a b Cp Cm x) :
    orbitMean ω x = (μ * (b - a - Real.pi) - A * (Real.sin b - Real.sin a)) / (2 * Real.pi) := by
  rcases isPhysicalSignChangingOrbit_iff.mp hOrb with
    ⟨hω, hab, hba, hx_per, hxa, hxb, hx_pos, hx_neg, _, _⟩
  have hper_ode := ODE.isNonautPeriodicODESol_iff.mp hx_per
  have hx_cont : Continuous x := hx_per.continuous
  let T : ℝ := 2 * Real.pi / ω
  have hta_lt_tb : a / ω < b / ω := div_lt_div_of_pos_right hab hω
  have htb_lt_ta2 : b / ω < a / ω + T := by
    dsimp only [T]; rw [← add_div]; exact div_lt_div_of_pos_right hba hω
  have hper_int : (∫ t in (0 : ℝ)..T, x t) = ∫ t in (a / ω)..(a / ω + T), x t := by
    simpa only [zero_add] using (hper_ode.1.intervalIntegral_add_eq (a / ω) 0).symm
  have hcont_cos : Continuous (fun t ↦ A * Real.cos (ω * t)) := by fun_prop
  have hcos_int : ∀ t₁ t₂ : ℝ,
      (∫ t in t₁..t₂, A * Real.cos (ω * t)) = (A / ω) * (Real.sin (ω * t₂) - Real.sin (ω * t₁)) :=
    fun t₁ t₂ ↦ by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ (A / ω) * Real.sin (ω * s))
        (fun s _ ↦ ((hasDerivAt_mul_sin ω s).const_mul (A / ω)).congr_deriv
          (by field_simp [hω.ne'])) (hcont_cos.intervalIntegrable t₁ t₂)]
      ring
  have hpos_int : 2 * (∫ t in (a / ω)..(b / ω), x t) =
      μ * ((b - a) / ω) - (A / ω) * (Real.sin b - Real.sin a) := by
    have hc1 : Continuous (fun t ↦ 2 * x t) := continuous_const.mul hx_cont
    have hc2 : Continuous (fun t ↦ 2 * x t - μ) := hc1.sub continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a / ω) (b := b / ω)
      (f := x) (f' := fun t ↦ 2 * x t - μ + A * Real.cos (ω * t))
      (fun t ht ↦ by
        rw [uIcc_of_le hta_lt_tb.le] at ht
        refine (hper_ode.2 t).congr_deriv ?_
        have hx_nn : 0 ≤ x t := by
          rcases ht.1.eq_or_lt with rfl | ht1
          · exact hxa.ge
          · rcases ht.2.eq_or_lt with rfl | ht2
            · exact hxb.ge
            · exact (hx_pos t ⟨ht1, ht2⟩).le
        rw [nonSmoothVF_apply, oscForcing_apply, abs_of_nonneg hx_nn])
      ((hc2.add hcont_cos).intervalIntegrable _ _)
    rw [hxb, hxa, sub_self,
      intervalIntegral.integral_add (hc2.intervalIntegrable _ _) (hcont_cos.intervalIntegrable _ _),
      intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      hcos_int, mul_div_cancel₀ _ hω.ne', mul_div_cancel₀ _ hω.ne'] at hftc
    rw [show b / ω - a / ω = (b - a) / ω by ring] at hftc
    linarith
  have hneg_int : 2 * (∫ t in (b / ω)..(a / ω + T), x t) =
      -μ * ((2 * Real.pi + a - b) / ω) - (A / ω) * (Real.sin b - Real.sin a) := by
    have hx_end : x (a / ω + T) = 0 := by dsimp only [T]; rw [hper_ode.1 (a / ω), hxa]
    have hc1 : Continuous (fun t ↦ (-2 : ℝ) * x t) := continuous_const.mul hx_cont
    have hc2 : Continuous (fun t ↦ (-2 : ℝ) * x t - μ) := hc1.sub continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := b / ω) (b := a / ω + T)
      (f := x) (f' := fun t ↦ (-2 : ℝ) * x t - μ + A * Real.cos (ω * t))
      (fun t ht ↦ by
        rw [uIcc_of_le htb_lt_ta2.le] at ht
        refine (hper_ode.2 t).congr_deriv ?_
        have hx_np : x t ≤ 0 := by
          rcases ht.1.eq_or_lt with rfl | ht1
          · exact hxb.le
          · rcases ht.2.eq_or_lt with rfl | ht2
            · exact hx_end.le
            · exact (hx_neg t ⟨ht1, ht2⟩).le
        rw [nonSmoothVF_apply, oscForcing_apply, abs_of_nonpos hx_np]; ring)
      ((hc2.add hcont_cos).intervalIntegrable _ _)
    rw [hx_end, hxb, sub_self,
      intervalIntegral.integral_add (hc2.intervalIntegrable _ _) (hcont_cos.intervalIntegrable _ _),
      intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      hcos_int, mul_div_cancel₀ _ hω.ne',
      show ω * (a / ω + T) = a + 2 * Real.pi by dsimp only [T]; field_simp [hω.ne'],
      Real.sin_add_two_pi] at hftc
    rw [show a / ω + T - b / ω = (2 * Real.pi + a - b) / ω by dsimp only [T]; ring] at hftc
    linarith
  have hsum_int : (∫ t in (a / ω)..(a / ω + T), x t) =
      (∫ t in (a / ω)..(b / ω), x t) + ∫ t in (b / ω)..(a / ω + T), x t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hx_cont.intervalIntegrable (a / ω) (b / ω))
      (hx_cont.intervalIntegrable (b / ω) (a / ω + T))).symm
  rw [orbitMean_apply]
  change (ω / (2 * Real.pi)) * (∫ t in (0 : ℝ)..T, x t) = _
  rw [hper_int, hsum_int]
  have htot : (∫ t in (a / ω)..(b / ω), x t) + (∫ t in (b / ω)..(a / ω + T), x t) =
      (μ * (b - a - Real.pi) - A * (Real.sin b - Real.sin a)) / ω := by
    have := congrArg₂ HAdd.hAdd hpos_int hneg_int
    linarith [show μ * ((b - a) / ω) - A / ω * (Real.sin b - Real.sin a) +
        (-μ * ((2 * Real.pi + a - b) / ω) - A / ω * (Real.sin b - Real.sin a)) =
        2 * ((μ * (b - a - Real.pi) - A * (Real.sin b - Real.sin a)) / ω) by ring]
  rw [htot]
  field_simp [hω.ne', Real.pi_ne_zero]

/-- At the cyclic fold `μ = cyclicFoldMu A ω` (`0 < A, 0 < ω`), the symmetric periodic orbit has
exact mean `0` (`final1D.tex:428, 464`). -/
theorem orbitMean_eq_zero_at_cf {A ω : ℝ} (hA : 0 < A) (hω : 0 < ω) :
    orbitMean ω (nonSmoothSol (cyclicFoldMu A ω) 0 A ω 0) = 0 := by
  rw [orbitMean_eq_of_isPhysicalSignChangingOrbit
    (isPhysicalSignChangingOrbit_symmetric_at_cf hA hω)]
  simp

/-! ### 2. Exact Rescaled Identities, Crossing Bounds, Appendix B, and Lemma 4 -/

private lemma abs_rescaled_Q_lt {A ω : ℝ} (hA : 0 < A) (hω : 0 < ω) (θ s : ℝ) (hs : s ^ 2 = 1) :
    |ω * (A / (4 + ω ^ 2)) * (ω * Real.sin θ + s * 2 * Real.cos θ)| < A := by
  have hden_pos : 0 < 4 + ω ^ 2 := by positivity
  have hrt_pos : 0 < Real.sqrt (4 + ω ^ 2) := Real.sqrt_pos.mpr hden_pos
  have hcs : (ω * Real.sin θ + s * 2 * Real.cos θ) ^ 2 ≤ 4 + ω ^ 2 := by
    have h1 : (ω * Real.sin θ + s * 2 * Real.cos θ) ^ 2 +
        (2 * Real.sin θ - s * ω * Real.cos θ) ^ 2 =
        (4 + ω ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by
      have : s ^ 2 = 1 := hs
      nlinarith [sq (ω * Real.sin θ), sq (Real.cos θ), sq (Real.sin θ)]
    rw [Real.sin_sq_add_cos_sq, mul_one] at h1
    nlinarith [sq_nonneg (2 * Real.sin θ - s * ω * Real.cos θ)]
  have habs : |ω * Real.sin θ + s * 2 * Real.cos θ| ≤ Real.sqrt (4 + ω ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs
  have hω_lt : ω < Real.sqrt (4 + ω ^ 2) := by
    nth_rw 1 [← Real.sqrt_sq hω.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg ω) (by linarith)
  rw [abs_mul, abs_of_pos (mul_pos hω (div_pos hA hden_pos))]
  calc ω * (A / (4 + ω ^ 2)) * |ω * Real.sin θ + s * 2 * Real.cos θ|
      ≤ ω * (A / (4 + ω ^ 2)) * Real.sqrt (4 + ω ^ 2) :=
        mul_le_mul_of_nonneg_left habs (by positivity)
    _ = A * (ω / Real.sqrt (4 + ω ^ 2)) := by
        have h4ω : 4 + ω ^ 2 = Real.sqrt (4 + ω ^ 2) * Real.sqrt (4 + ω ^ 2) :=
          (Real.mul_self_sqrt hden_pos.le).symm
        nth_rw 1 [h4ω]; field_simp [hrt_pos.ne']
    _ < A * 1 := mul_lt_mul_of_pos_left ((div_lt_one hrt_pos).mpr hω_lt) hA
    _ = A := mul_one A

/-- Uniform `O(1 / ω)` rescaled bounds for `ω μ`, `ω C⁺`, and `ω C⁻` on any physical
sign-changing periodic orbit (`final1D.tex`, Appendix B). -/
theorem abs_rescaled_bounds_of_isPhysical {μ A ω a b Cp Cm : ℝ} {x : ℝ → ℝ}
    (hA : 0 < A) (hOrb : IsPhysicalSignChangingOrbit μ A ω a b Cp Cm x) :
    0 < ω * μ ∧ ω * μ < 2 * A ∧ |ω * Cp| < 2 * A ∧ |ω * Cm| < 2 * A := by
  have hω : 0 < ω := (isPhysicalSignChangingOrbit_iff.mp hOrb).1
  have halg := isPhysicalSignChangingOrbit_algebraic_system hOrb
  have hμ_pos : 0 < μ := halg.2.2.2.2.2
  have hμ_lt_g : μ < grazingMu A ω :=
    (cyclicFoldMu_le_and_lt_grazingMu_of_isPhysicalSignChangingOrbit hA hOrb).2
  have hν_lt : ω * μ < 2 * A := by
    rw [grazingMu_eq_two_mul_div_sqrt] at hμ_lt_g
    have hsqrt_gt : ω < Real.sqrt (4 + ω ^ 2) := by
      nth_rw 1 [← Real.sqrt_sq hω.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg ω) (by linarith)
    have hg_lt : 2 * A / Real.sqrt (4 + ω ^ 2) < 2 * A / ω :=
      div_lt_div_of_pos_left (by positivity) hω hsqrt_gt
    exact ((lt_div_iff₀' hω).mp (hμ_lt_g.trans hg_lt)).trans_eq (by ring)
  have hQp : |ω * Qplus A ω (a / ω)| < A := by
    have h := abs_rescaled_Q_lt hA hω a (-1) (by norm_num)
    simpa only [Qplus_apply, mul_div_cancel₀ _ hω.ne', mul_assoc, neg_one_mul, neg_mul, one_mul,
      ← sub_eq_add_neg] using h
  have hQm : |ω * Qminus A ω (b / ω)| < A := by
    have h := abs_rescaled_Q_lt hA hω b 1 (by norm_num)
    simpa only [Qminus_apply, mul_div_cancel₀ _ hω.ne', mul_assoc, one_mul] using h
  have hDp_eq : ω * Cp = -(ω * μ / 2) - ω * Qplus A ω (a / ω) := by
    have := congrArg (ω * ·) halg.2.1.1; linarith
  have hDm_eq : ω * Cm = ω * μ / 2 - ω * Qminus A ω (b / ω) := by
    have := congrArg (ω * ·) halg.2.1.2.2.1; linarith
  refine ⟨mul_pos hω hμ_pos, hν_lt, ?_, ?_⟩
  · rw [hDp_eq]
    have h1 := abs_sub (-(ω * μ / 2)) (ω * Qplus A ω (a / ω))
    rw [abs_neg, abs_of_pos (div_pos (mul_pos hω hμ_pos) two_pos)] at h1
    linarith
  · rw [hDm_eq]
    have h1 := abs_sub (ω * μ / 2) (ω * Qminus A ω (b / ω))
    rw [abs_of_pos (div_pos (mul_pos hω hμ_pos) two_pos)] at h1
    linarith

private lemma trig_sum_diff_identities (a b : ℝ) :
    let δ := a + b - Real.pi
    let h := (b - a) / 2
    Real.sin a - Real.sin b = 2 * Real.sin (δ / 2) * Real.sin h ∧
      Real.sin a + Real.sin b = 2 * Real.cos (δ / 2) * Real.cos h ∧
      Real.cos a - Real.cos b = 2 * Real.cos (δ / 2) * Real.sin h ∧
      Real.cos a + Real.cos b = -2 * Real.sin (δ / 2) * Real.cos h := by
  intro δ h
  have ha : a = (Real.pi / 2 + δ / 2) - h := by dsimp only [δ, h]; ring
  have hb : b = (Real.pi / 2 + δ / 2) + h := by dsimp only [δ, h]; ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [ha, hb]
      simp only [Real.sin_sub, Real.sin_add, Real.cos_sub, Real.cos_add,
        Real.sin_pi_div_two, Real.cos_pi_div_two]
      ring

private lemma rescaled_sinh_identities {μ A ω a b Cp Cm : ℝ} {x : ℝ → ℝ}
    (hOrb : IsPhysicalSignChangingOrbit μ A ω a b Cp Cm x) :
    let ν := ω * μ
    let U := (b - a) / ω
    let V := (2 * Real.pi + a - b) / ω
    let Qp_a := ω * Qplus A ω (a / ω)
    let Qp_b := ω * Qplus A ω (b / ω)
    let Qm_a := ω * Qminus A ω (a / ω)
    let Qm_b := ω * Qminus A ω (b / ω)
    ν * Real.sinh U = (Qp_b - Qp_a) * Real.cosh U - (Qp_a + Qp_b) * Real.sinh U ∧
      ν * Real.sinh V = (Qm_a - Qm_b) * Real.cosh V + (Qm_a + Qm_b) * Real.sinh V := by
  intro ν U V Qp_a Qp_b Qm_a Qm_b
  have halg := (isPhysicalSignChangingOrbit_algebraic_system hOrb).2.1
  have hE1 : ν / 2 + ω * Cp + Qp_a = 0 := by
    have := congrArg (ω * ·) halg.1; dsimp only [ν, Qp_a]; linarith
  have hE2 : ν / 2 + (ω * Cp) * Real.exp (2 * U) + Qp_b = 0 := by
    have := congrArg (ω * ·) halg.2.1
    rw [show 2 * (b - a) / ω = 2 * U by dsimp only [U]; ring] at this
    dsimp only [ν, Qp_b]; linarith
  have hE3 : -ν / 2 + ω * Cm + Qm_b = 0 := by
    have := congrArg (ω * ·) halg.2.2.1; dsimp only [ν, Qm_b]; linarith
  have hE4 : -ν / 2 + (ω * Cm) * Real.exp (-2 * V) + Qm_a = 0 := by
    have := congrArg (ω * ·) halg.2.2.2
    rw [show -2 * (2 * Real.pi + a - b) / ω = -2 * V by dsimp only [V]; ring] at this
    dsimp only [ν, Qm_a]; linarith
  constructor
  · have hDp : ω * Cp = -ν / 2 - Qp_a := by linarith
    rw [hDp] at hE2
    have hmul := congrArg (· * Real.exp (-U)) hE2
    have he1 : Real.exp (2 * U) * Real.exp (-U) = Real.exp U := by
      rw [← Real.exp_add]; congr 1; ring
    rw [zero_mul, add_mul, add_mul, mul_assoc, he1] at hmul
    rw [Real.sinh_eq, Real.cosh_eq]; linarith
  · have hDm : ω * Cm = ν / 2 - Qm_b := by linarith
    rw [hDm] at hE4
    have hmul := congrArg (· * Real.exp V) hE4
    have he1 : Real.exp (-2 * V) * Real.exp V = Real.exp (-V) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [zero_mul, add_mul, add_mul, mul_assoc, he1] at hmul
    rw [Real.sinh_eq, Real.cosh_eq]; linarith

private lemma rescaled_crossing_exact_identity {μ A ω a b Cp Cm : ℝ} {x : ℝ → ℝ}
    (hA : 0 < A) (hOrb : IsPhysicalSignChangingOrbit μ A ω a b Cp Cm x) :
    let δ := a + b - Real.pi
    let h := (b - a) / 2
    let U := (b - a) / ω
    let V := (2 * Real.pi + a - b) / ω
    Real.sin h * Real.sin (δ / 2) * Real.sinh (U + V) =
      (2 / ω) * Real.sin h * Real.cos (δ / 2) * Real.sinh (V - U) -
        2 * Real.cos h * Real.cos (δ / 2) * Real.sinh U * Real.sinh V := by
  intro δ h U V
  have hω : 0 < ω := (isPhysicalSignChangingOrbit_iff.mp hOrb).1
  obtain ⟨hG1, hG2⟩ := rescaled_sinh_identities hOrb
  change ω * μ * Real.sinh U = _ at hG1
  change ω * μ * Real.sinh V = _ at hG2
  have hcomb : ((ω * Qminus A ω (a / ω) - ω * Qminus A ω (b / ω)) * Real.cosh V * Real.sinh U -
      (ω * Qplus A ω (b / ω) - ω * Qplus A ω (a / ω)) * Real.cosh U * Real.sinh V) +
      (ω * Qminus A ω (a / ω) + ω * Qminus A ω (b / ω) +
        ω * Qplus A ω (a / ω) + ω * Qplus A ω (b / ω)) * Real.sinh U * Real.sinh V = 0 := by
    have h1 := congrArg (· * Real.sinh V) hG1
    have h2 := congrArg (· * Real.sinh U) hG2
    linarith
  let lam : ℝ := A * ω / (4 + ω ^ 2)
  have hlam_pos : 0 < lam := div_pos (mul_pos hA hω) (by positivity)
  have hQma_b : ω * Qminus A ω (a / ω) - ω * Qminus A ω (b / ω) =
      lam * (ω * (Real.sin a - Real.sin b) + 2 * (Real.cos a - Real.cos b)) := by
    simp only [Qminus_apply, mul_div_cancel₀ _ hω.ne', lam]; ring
  have hQpb_a : ω * Qplus A ω (b / ω) - ω * Qplus A ω (a / ω) =
      lam * (-ω * (Real.sin a - Real.sin b) + 2 * (Real.cos a - Real.cos b)) := by
    simp only [Qplus_apply, mul_div_cancel₀ _ hω.ne', lam]; ring
  have hQsum : ω * Qminus A ω (a / ω) + ω * Qminus A ω (b / ω) +
      ω * Qplus A ω (a / ω) + ω * Qplus A ω (b / ω) =
      2 * lam * ω * (Real.sin a + Real.sin b) := by
    simp only [Qminus_apply, Qplus_apply, mul_div_cancel₀ _ hω.ne', lam]; ring
  rw [hQma_b, hQpb_a, hQsum] at hcomb
  have hdiv_lam : ω * (Real.sin a - Real.sin b) * Real.sinh (U + V) -
      2 * (Real.cos a - Real.cos b) * Real.sinh (V - U) +
      2 * ω * (Real.sin a + Real.sin b) * Real.sinh U * Real.sinh V = 0 := by
    have hfac : lam * (ω * (Real.sin a - Real.sin b) * Real.sinh (U + V) -
        2 * (Real.cos a - Real.cos b) * Real.sinh (V - U) +
        2 * ω * (Real.sin a + Real.sin b) * Real.sinh U * Real.sinh V) = 0 := by
      rw [Real.sinh_add, Real.sinh_sub]; linarith [hcomb]
    exact (mul_eq_zero.mp hfac).resolve_left hlam_pos.ne'
  obtain ⟨hss, hsa, hcs, _⟩ := trig_sum_diff_identities a b
  rw [hss, hsa, hcs] at hdiv_lam
  have hfinal : 2 * ω * (Real.sin h * Real.sin (δ / 2) * Real.sinh (U + V) -
      ((2 / ω) * Real.sin h * Real.cos (δ / 2) * Real.sinh (V - U) -
        2 * Real.cos h * Real.cos (δ / 2) * Real.sinh U * Real.sinh V)) = 0 := by
    have hrew : 2 * ω * (2 / ω) = 4 := by field_simp [hω.ne']; ring
    calc 2 * ω * (Real.sin h * Real.sin (δ / 2) * Real.sinh (U + V) -
          ((2 / ω) * Real.sin h * Real.cos (δ / 2) * Real.sinh (V - U) -
            2 * Real.cos h * Real.cos (δ / 2) * Real.sinh U * Real.sinh V))
        = ω * (2 * Real.sin (δ / 2) * Real.sin h) * Real.sinh (U + V) -
            (2 * ω * (2 / ω)) * (Real.cos (δ / 2) * Real.sin h) * Real.sinh (V - U) +
            2 * ω * (2 * Real.cos (δ / 2) * Real.cos h) * Real.sinh U * Real.sinh V := by ring
      _ = 0 := by rw [hrew]; linarith [hdiv_lam]
  linarith [(mul_eq_zero.mp hfinal).resolve_left (mul_ne_zero two_ne_zero hω.ne')]

private lemma rescaled_tanh_master_identity {μ A ω a b Cp Cm : ℝ} {x : ℝ → ℝ}
    (hOrb : IsPhysicalSignChangingOrbit μ A ω a b Cp Cm x) :
    let ν := ω * μ
    let U := (b - a) / ω
    let V := (2 * Real.pi + a - b) / ω
    ν * (Real.tanh U + Real.tanh V) =
      (A * ω / (4 + ω ^ 2)) *
        (4 * (Real.cos a - Real.cos b) +
          ω * (Real.sin a + Real.sin b) * (Real.tanh V - Real.tanh U) +
          2 * (Real.cos a + Real.cos b) * (Real.tanh U + Real.tanh V)) := by
  intro ν U V
  have hω : 0 < ω := (isPhysicalSignChangingOrbit_iff.mp hOrb).1
  obtain ⟨hG1, hG2⟩ := rescaled_sinh_identities hOrb
  have hT1 : ν * Real.tanh U = (ω * Qplus A ω (b / ω) - ω * Qplus A ω (a / ω)) -
      (ω * Qplus A ω (a / ω) + ω * Qplus A ω (b / ω)) * Real.tanh U := by
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos U).ne']; linarith [hG1]
  have hT2 : ν * Real.tanh V = (ω * Qminus A ω (a / ω) - ω * Qminus A ω (b / ω)) +
      (ω * Qminus A ω (a / ω) + ω * Qminus A ω (b / ω)) * Real.tanh V := by
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos V).ne']; linarith [hG2]
  have hsum : ν * (Real.tanh U + Real.tanh V) =
      ((ω * Qplus A ω (b / ω) - ω * Qplus A ω (a / ω)) +
        (ω * Qminus A ω (a / ω) - ω * Qminus A ω (b / ω))) +
      (ω * Qminus A ω (a / ω) + ω * Qminus A ω (b / ω)) * Real.tanh V -
      (ω * Qplus A ω (a / ω) + ω * Qplus A ω (b / ω)) * Real.tanh U := by
    linarith
  rw [hsum]
  simp only [Qplus_apply, Qminus_apply, mul_div_cancel₀ _ hω.ne']
  ring

/-- Uniform large-`ω` crossing-angle symmetry estimate (`final1D.tex`, Appendix B):
for fixed `0 < A`, there exist `C > 0` and `ω₀ > 0` such that every normalized
`IsPhysicalSignChangingOrbit` (`0 ≤ a < b ≤ π`) with `ω ≥ ω₀` satisfies
`|b - (π - a)| ≤ C * (a / ω)`. -/
theorem large_omega_crossing_sum_bound {A : ℝ} (hA : 0 < A) :
    ∃ C ω₀ : ℝ, 0 < C ∧ 0 < ω₀ ∧
      ∀ ω ≥ ω₀, ∀ μ a b Cp Cm x,
        IsPhysicalSignChangingOrbit μ A ω a b Cp Cm x →
        0 ≤ a → b ≤ Real.pi →
        |b - (Real.pi - a)| ≤ C * (a / ω) := by
  refine ⟨16 + 8 * Real.pi ^ 2, 50, by positivity, by norm_num, ?_⟩
  intro ω hω μ a b Cp Cm x hOrb ha hb
  have hω_pos : 0 < ω := by linarith
  have hab : a < b := (isPhysicalSignChangingOrbit_iff.mp hOrb).2.1
  let δ : ℝ := a + b - Real.pi
  let h : ℝ := (b - a) / 2
  let U : ℝ := (b - a) / ω
  let V : ℝ := (2 * Real.pi + a - b) / ω
  rw [show b - (Real.pi - a) = δ by dsimp only [δ]; ring]
  have hh_pos : 0 < h := by dsimp only [h]; linarith
  have hh_le : h ≤ Real.pi / 2 := by dsimp only [h]; linarith
  have hsinh_pos : 0 < Real.sin h :=
    Real.sin_pos_of_pos_of_lt_pi hh_pos (by linarith [Real.pi_pos])
  have hUV : U + V = 2 * Real.pi / ω := by dsimp only [U, V]; ring
  have hVU : V - U = (4 * a - 2 * δ) / ω := by dsimp only [U, V, δ]; ring
  have hVU_nn : 0 ≤ V - U := by
    dsimp only [U, V]; rw [← sub_div]; exact div_nonneg (by linarith) hω_pos.le
  have hUV_pos : 0 < U + V := by rw [hUV]; exact div_pos (by positivity) hω_pos
  have hUV_le1 : U + V ≤ 1 := by rw [hUV, div_le_one hω_pos]; linarith [Real.pi_lt_d4]
  have hU_pos : 0 < U := div_pos (by linarith) hω_pos
  have hV_pos : 0 < V := div_pos (by linarith [Real.pi_pos]) hω_pos
  have hshUV_pos : 0 < Real.sinh (U + V) := Real.sinh_pos_iff.mpr hUV_pos
  have hid : Real.sin h * Real.sin (δ / 2) * Real.sinh (U + V) =
      (2 / ω) * Real.sin h * Real.cos (δ / 2) * Real.sinh (V - U) -
        2 * Real.cos h * Real.cos (δ / 2) * Real.sinh U * Real.sinh V :=
    rescaled_crossing_exact_identity hA hOrb
  have hsin_d_eq : Real.sin (δ / 2) =
      Real.cos (δ / 2) *
        ((2 / ω) * (Real.sinh (V - U) / Real.sinh (U + V)) -
          2 * Real.cos h * (Real.sinh U / Real.sin h) * (Real.sinh V / Real.sinh (U + V))) := by
    have hmul : (Real.sin h * Real.sinh (U + V)) * Real.sin (δ / 2) =
        (Real.sin h * Real.sinh (U + V)) * (Real.cos (δ / 2) *
          ((2 / ω) * (Real.sinh (V - U) / Real.sinh (U + V)) -
            2 * Real.cos h * (Real.sinh U / Real.sin h) * (Real.sinh V / Real.sinh (U + V)))) := by
      field_simp [hsinh_pos.ne', hshUV_pos.ne']
      have h1 := congrArg (· * ω) hid
      have h2 : (2 / ω) * Real.sin h * Real.cos (δ / 2) * Real.sinh (V - U) * ω =
          2 * Real.sin h * Real.cos (δ / 2) * Real.sinh (V - U) := by field_simp [hω_pos.ne']
      linarith
    exact mul_left_cancel₀ (mul_ne_zero hsinh_pos.ne' hshUV_pos.ne') hmul
  have hsin_d_le : |Real.sin (δ / 2)| ≤
      (2 / ω) * (Real.sinh (V - U) / Real.sinh (U + V)) +
        2 * |Real.cos h| * (Real.sinh U / Real.sin h) * (Real.sinh V / Real.sinh (U + V)) := by
    rw [hsin_d_eq, abs_mul]
    have h2 := abs_sub ((2 / ω) * (Real.sinh (V - U) / Real.sinh (U + V)))
      (2 * Real.cos h * (Real.sinh U / Real.sin h) * (Real.sinh V / Real.sinh (U + V)))
    have hshVU_nn : 0 ≤ Real.sinh (V - U) := Real.sinh_nonneg_iff.mpr hVU_nn
    have hshU_pos : 0 < Real.sinh U := Real.sinh_pos_iff.mpr hU_pos
    have hshV_pos : 0 < Real.sinh V := Real.sinh_pos_iff.mpr hV_pos
    rw [abs_of_nonneg (mul_nonneg (by positivity) (div_nonneg hshVU_nn hshUV_pos.le)),
      abs_mul, abs_mul, abs_mul, abs_two,
      abs_of_pos (div_pos hshU_pos hsinh_pos),
      abs_of_pos (div_pos hshV_pos hshUV_pos)] at h2
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one (δ / 2))).trans h2
  have hterm1 : Real.sinh (V - U) / Real.sinh (U + V) ≤ (4 * a + 2 * |δ|) / Real.pi := by
    have hq : Real.sinh (V - U) / Real.sinh (U + V) ≤ (2 * (V - U)) / (U + V) :=
      (div_le_div_of_nonneg_right (sinh_bounds_on_unit hVU_nn (by linarith)).2 hshUV_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) hUV_pos
          (sinh_bounds_on_unit hUV_pos.le hUV_le1).1)
    have hrew : (2 * (V - U)) / (U + V) = (4 * a - 2 * δ) / Real.pi := by
      rw [hVU, hUV]; field_simp [hω_pos.ne', Real.pi_ne_zero]
    rw [hrew] at hq
    exact hq.trans (div_le_div_of_nonneg_right (by linarith [neg_le_abs δ]) Real.pi_pos.le)
  have hcosh_le : |Real.cos h| ≤ a + |δ| / 2 := by
    have heq : Real.cos h = Real.sin (a - δ / 2) := by
      rw [show h = Real.pi / 2 - (a - δ / 2) by dsimp only [h, δ]; ring, Real.cos_pi_div_two_sub]
    rw [heq]
    calc |Real.sin (a - δ / 2)| ≤ |a - δ / 2| := Real.abs_sin_le_abs
      _ ≤ |a| + |δ / 2| := abs_sub _ _
      _ = a + |δ| / 2 := by rw [abs_of_nonneg ha, abs_div, abs_two]
  have hshU_sin : Real.sinh U / Real.sin h ≤ 2 * Real.pi / ω := by
    have hnum : Real.sinh U ≤ 4 * h / ω :=
      (sinh_bounds_on_unit hU_pos.le (by linarith)).2.trans_eq (by dsimp only [U, h]; ring)
    calc Real.sinh U / Real.sin h ≤ (4 * h / ω) / Real.sin h :=
          div_le_div_of_nonneg_right hnum hsinh_pos.le
      _ ≤ (4 * h / ω) / (2 / Real.pi * h) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (Real.mul_le_sin hh_pos.le hh_le)
      _ = 2 * Real.pi / ω := by field_simp [hh_pos.ne', hω_pos.ne', Real.pi_ne_zero]; ring
  have hshV_le : Real.sinh V / Real.sinh (U + V) ≤ 1 :=
    (div_le_one hshUV_pos).mpr (Real.sinh_le_sinh.mpr (by linarith))
  have hδ_half : |δ / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_two]
    have : |δ| ≤ Real.pi := abs_le.mpr (by dsimp only [δ]; constructor <;> linarith)
    linarith
  have hsin_lo : |δ| / Real.pi ≤ |Real.sin (δ / 2)| := by
    have h1 := abs_sin_ge_two_div_pi_mul_abs hδ_half
    rw [abs_div, abs_two] at h1
    linarith [show 2 / Real.pi * (|δ| / 2) = |δ| / Real.pi by ring]
  have hmain : |δ| / Real.pi ≤
      (2 / ω) * ((4 * a + 2 * |δ|) / Real.pi) + 2 * (a + |δ| / 2) * (2 * Real.pi / ω) * 1 := by
    refine hsin_lo.trans (hsin_d_le.trans (add_le_add
      (mul_le_mul_of_nonneg_left hterm1 (by positivity)) ?_))
    exact mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left hcosh_le two_pos.le) hshU_sin
        (div_nonneg (Real.sinh_pos_iff.mpr hU_pos).le hsinh_pos.le) (by positivity))
      hshV_le (div_nonneg (Real.sinh_pos_iff.mpr hV_pos).le hshUV_pos.le) (by positivity)
  have hmul_pi := mul_le_mul_of_nonneg_left hmain Real.pi_pos.le
  rw [show Real.pi * (|δ| / Real.pi) = |δ| by field_simp [Real.pi_ne_zero],
    show Real.pi * ((2 / ω) * ((4 * a + 2 * |δ|) / Real.pi) +
      2 * (a + |δ| / 2) * (2 * Real.pi / ω) * 1) =
      (8 + 4 * Real.pi ^ 2) * (a / ω) + ((4 + 2 * Real.pi ^ 2) / ω) * |δ| by
      field_simp [Real.pi_ne_zero, hω_pos.ne']; ring] at hmul_pi
  have hcoeff : (4 + 2 * Real.pi ^ 2) / ω ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hω_pos two_pos]
    nlinarith [Real.pi_lt_d4]
  linarith [mul_le_mul_of_nonneg_right hcoeff (abs_nonneg δ)]

/-- Uniform large-`ω` estimate for the rescaled amplitude sum
`ω C⁻ + ω C⁺ + 2 A sin(a) = O(1 / ω)` (`final1D.tex`, Appendix B). -/
theorem large_omega_rescaled_sum_bound {A : ℝ} (hA : 0 < A) :
    ∃ C ω₀ : ℝ, 0 < C ∧ 0 < ω₀ ∧
      ∀ ω ≥ ω₀, ∀ μ a b Cp Cm x,
        IsPhysicalSignChangingOrbit μ A ω a b Cp Cm x →
        0 ≤ a → b ≤ Real.pi →
        |ω * Cm + ω * Cp + 2 * A * Real.sin a| ≤ C / ω := by
  obtain ⟨Cδ, ω₀, hCδ, hω₀, hδ_bnd⟩ := large_omega_crossing_sum_bound hA
  refine ⟨A * (Cδ * Real.pi + 12), max ω₀ 1, by positivity, by positivity, ?_⟩
  intro ω hω μ a b Cp Cm x hOrb ha hb
  have hω0 : ω₀ ≤ ω := (le_max_left _ _).trans hω
  have hω1 : 1 ≤ ω := (le_max_right _ _).trans hω
  have hω_pos : 0 < ω := zero_lt_one.trans_le hω1
  have halg := (isPhysicalSignChangingOrbit_algebraic_system hOrb).2.1
  have hDp_eq : ω * Cp = -(ω * μ) / 2 - ω * Qplus A ω (a / ω) := by
    have := congrArg (ω * ·) halg.1; linarith
  have hDm_eq : ω * Cm = (ω * μ) / 2 - ω * Qminus A ω (b / ω) := by
    have := congrArg (ω * ·) halg.2.2.1; linarith
  have hid : ω * Cm + ω * Cp + 2 * A * Real.sin a =
      -(A * ω ^ 2 / (4 + ω ^ 2)) * (Real.sin b - Real.sin a) -
        (2 * A * ω / (4 + ω ^ 2)) * (Real.cos b - Real.cos a) +
        (8 * A / (4 + ω ^ 2)) * Real.sin a := by
    rw [hDm_eq, hDp_eq, Qplus_apply, Qminus_apply, mul_div_cancel₀ _ hω_pos.ne',
      mul_div_cancel₀ _ hω_pos.ne']
    have h4ω : 4 + ω ^ 2 ≠ 0 := by positivity
    field_simp [h4ω]; ring
  rw [hid]
  have ha_le_pi : a ≤ Real.pi := (isPhysicalSignChangingOrbit_iff.mp hOrb).2.1.le.trans hb
  have hsin_diff : |Real.sin b - Real.sin a| ≤ Cδ * Real.pi / ω :=
    (abs_sin_sub_sin_le_delta a b).trans ((hδ_bnd ω hω0 μ a b Cp Cm x hOrb ha hb).trans (by
      calc Cδ * (a / ω) ≤ Cδ * (Real.pi / ω) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ha_le_pi hω_pos.le) hCδ.le
        _ = Cδ * Real.pi / ω := by ring))
  have h1 : |-(A * ω ^ 2 / (4 + ω ^ 2)) * (Real.sin b - Real.sin a)| ≤ A * Cδ * Real.pi / ω := by
    rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
    have hfrac : A * ω ^ 2 / (4 + ω ^ 2) ≤ A := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    exact (mul_le_mul hfrac hsin_diff (abs_nonneg _) hA.le).trans_eq (by ring)
  have h2 : |(2 * A * ω / (4 + ω ^ 2)) * (Real.cos b - Real.cos a)| ≤ 4 * A / ω := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have hfrac : 2 * A * ω / (4 + ω ^ 2) ≤ 2 * A / ω :=
      (div_le_div_iff₀ (by positivity) hω_pos).mpr (by nlinarith)
    have hcos : |Real.cos b - Real.cos a| ≤ 2 := by
      linarith [abs_sub (Real.cos b) (Real.cos a), Real.abs_cos_le_one b, Real.abs_cos_le_one a]
    exact (mul_le_mul hfrac hcos (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h3 : |(8 * A / (4 + ω ^ 2)) * Real.sin a| ≤ 8 * A / ω := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have hfrac : 8 * A / (4 + ω ^ 2) ≤ 8 * A / ω :=
      (div_le_div_iff₀ (by positivity) hω_pos).mpr (by nlinarith [sq_nonneg (ω - 1)])
    exact (mul_le_mul hfrac (Real.abs_sin_le_one a) (abs_nonneg _) (by positivity)).trans_eq
      (mul_one _)
  have htri1 := abs_add_le
    (-(A * ω ^ 2 / (4 + ω ^ 2)) * (Real.sin b - Real.sin a) -
      (2 * A * ω / (4 + ω ^ 2)) * (Real.cos b - Real.cos a))
    ((8 * A / (4 + ω ^ 2)) * Real.sin a)
  have htri2 := abs_sub (-(A * ω ^ 2 / (4 + ω ^ 2)) * (Real.sin b - Real.sin a))
    ((2 * A * ω / (4 + ω ^ 2)) * (Real.cos b - Real.cos a))
  linarith [show A * Cδ * Real.pi / ω + 4 * A / ω + 8 * A / ω =
    A * (Cδ * Real.pi + 12) / ω by ring]

/-- Uniform large-`ω` estimate for the rescaled amplitude difference
`ω C⁻ - ω C⁺ - ω μ = O(a / ω)` (`final1D.tex`, Appendix B). -/
theorem large_omega_rescaled_diff_bound {A : ℝ} (hA : 0 < A) :
    ∃ C ω₀ : ℝ, 0 < C ∧ 0 < ω₀ ∧
      ∀ ω ≥ ω₀, ∀ μ a b Cp Cm x,
        IsPhysicalSignChangingOrbit μ A ω a b Cp Cm x →
        0 ≤ a → b ≤ Real.pi →
        |ω * Cm - ω * Cp - ω * μ| ≤ C * (a / ω) := by
  obtain ⟨Cδ, ω₀, hCδ, _, hδ_bnd⟩ := large_omega_crossing_sum_bound hA
  refine ⟨3 * A * Cδ, max ω₀ 1, by positivity, by positivity, ?_⟩
  intro ω hω μ a b Cp Cm x hOrb ha hb
  have hω0 : ω₀ ≤ ω := (le_max_left _ _).trans hω
  have hω1 : 1 ≤ ω := (le_max_right _ _).trans hω
  have hω_pos : 0 < ω := zero_lt_one.trans_le hω1
  have halg := (isPhysicalSignChangingOrbit_algebraic_system hOrb).2.1
  have hDp_eq : ω * Cp = -(ω * μ) / 2 - ω * Qplus A ω (a / ω) := by
    have := congrArg (ω * ·) halg.1; linarith
  have hDm_eq : ω * Cm = (ω * μ) / 2 - ω * Qminus A ω (b / ω) := by
    have := congrArg (ω * ·) halg.2.2.1; linarith
  have hid : ω * Cm - ω * Cp - ω * μ =
      (A * ω / (4 + ω ^ 2)) * (ω * (Real.sin a - Real.sin b) - 2 * (Real.cos a + Real.cos b)) := by
    rw [hDm_eq, hDp_eq, Qplus_apply, Qminus_apply, mul_div_cancel₀ _ hω_pos.ne',
      mul_div_cancel₀ _ hω_pos.ne']; ring
  rw [hid, abs_mul, abs_of_pos (by positivity)]
  have hδ := hδ_bnd ω hω0 μ a b Cp Cm x hOrb ha hb
  have hsin_d : |Real.sin a - Real.sin b| ≤ Cδ * (a / ω) := by
    rw [abs_sub_comm]; exact (abs_sin_sub_sin_le_delta a b).trans hδ
  have hcos_s : |Real.cos a + Real.cos b| ≤ Cδ * (a / ω) :=
    (abs_cos_add_cos_le_delta a b).trans hδ
  have hinner : |ω * (Real.sin a - Real.sin b) - 2 * (Real.cos a + Real.cos b)| ≤
      3 * Cδ * a := by
    have htri := abs_sub (ω * (Real.sin a - Real.sin b)) (2 * (Real.cos a + Real.cos b))
    rw [abs_mul, abs_of_pos hω_pos, abs_mul, abs_two] at htri
    have h1 : ω * |Real.sin a - Real.sin b| ≤ Cδ * a :=
      (mul_le_mul_of_nonneg_left hsin_d hω_pos.le).trans_eq (by field_simp [hω_pos.ne'])
    have h2 : 2 * |Real.cos a + Real.cos b| ≤ 2 * Cδ * a :=
      (mul_le_mul_of_nonneg_left hcos_s two_pos.le).trans
        (by nlinarith [div_le_self ha hω1, hCδ])
    linarith
  have hfrac : A * ω / (4 + ω ^ 2) ≤ A / ω :=
    (div_le_div_iff₀ (by positivity) hω_pos).mpr (by nlinarith)
  exact (mul_le_mul hfrac hinner (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma rescaled_diff_exact_exp {μ A ω a b Cp Cm : ℝ} {x : ℝ → ℝ}
    (hOrb : IsPhysicalSignChangingOrbit μ A ω a b Cp Cm x) :
    let ν := ω * μ
    let Dp := ω * Cp
    let Dm := ω * Cm
    let u := 2 * (b - a) / ω
    let v := 2 * (2 * Real.pi + a - b) / ω
    Dm - Dp - ν =
      (1 / 2) * (Dm * (1 - Real.exp (-v)) + Dp * (Real.exp u - 1)) -
        (2 * A * ω / (4 + ω ^ 2)) * (Real.cos a + Real.cos b) := by
  intro ν Dp Dm u v
  have hω : 0 < ω := (isPhysicalSignChangingOrbit_iff.mp hOrb).1
  have halg := (isPhysicalSignChangingOrbit_algebraic_system hOrb).2.1
  have hE1 : ν / 2 + Dp + ω * Qplus A ω (a / ω) = 0 := by
    have := congrArg (ω * ·) halg.1; dsimp only [ν, Dp]; linarith
  have hE2 : ν / 2 + Dp * Real.exp u + ω * Qplus A ω (b / ω) = 0 := by
    have := congrArg (ω * ·) halg.2.1; dsimp only [ν, Dp, u]; linarith
  have hE3 : -ν / 2 + Dm + ω * Qminus A ω (b / ω) = 0 := by
    have := congrArg (ω * ·) halg.2.2.1; dsimp only [ν, Dm]; linarith
  have hE4 : -ν / 2 + Dm * Real.exp (-v) + ω * Qminus A ω (a / ω) = 0 := by
    have := congrArg (ω * ·) halg.2.2.2
    rw [show -2 * (2 * Real.pi + a - b) / ω = -v by dsimp only [v]; ring] at this
    dsimp only [ν, Dm]; linarith
  have hsum : Dm * (1 - Real.exp (-v)) + Dp * (Real.exp u - 1) =
      2 * (A * ω ^ 2 / (4 + ω ^ 2)) * (Real.sin a - Real.sin b) := by
    have hS : Dm * (1 - Real.exp (-v)) + Dp * (Real.exp u - 1) =
        (ω * Qminus A ω (a / ω) - ω * Qminus A ω (b / ω)) +
          (ω * Qplus A ω (a / ω) - ω * Qplus A ω (b / ω)) := by linarith
    rw [hS]; simp only [Qplus_apply, Qminus_apply, mul_div_cancel₀ _ hω.ne']; ring
  have h2 : Dm - Dp - ν = (A * ω ^ 2 / (4 + ω ^ 2)) * (Real.sin a - Real.sin b) -
      (2 * A * ω / (4 + ω ^ 2)) * (Real.cos a + Real.cos b) := by
    have h1 : Dm - Dp - ν = ω * Qplus A ω (a / ω) - ω * Qminus A ω (b / ω) := by linarith
    rw [h1]; simp only [Qplus_apply, Qminus_apply, mul_div_cancel₀ _ hω.ne']; ring
  linarith

/-- **Repaired Appendix B equation `\label{35}`** (`final1D.tex:1293`): with the rescaling
`ν = ω μ`, `D⁺ = ω C⁺`, `D⁻ = ω C⁻` and the corrected factor `A` in `-π A sin(a)`,
`D⁻ - D⁺ = ν + (2 / ω) (-π A sin a + a ν) + O(1 / ω²)` uniformly for `ω ≥ ω₀`. -/
theorem appendixB_eq35_repaired {A : ℝ} (hA : 0 < A) :
    ∃ C ω₀ : ℝ, 0 < C ∧ 0 < ω₀ ∧
      ∀ ω ≥ ω₀, ∀ μ a b Cp Cm x,
        IsPhysicalSignChangingOrbit μ A ω a b Cp Cm x →
        0 ≤ a → b ≤ Real.pi →
        let ν := ω * μ
        let Dp := ω * Cp
        let Dm := ω * Cm
        |Dm - Dp - (ν + (2 / ω) * (-Real.pi * A * Real.sin a + a * ν))| ≤ C / ω ^ 2 := by
  obtain ⟨Cδ, ω₁, hCδ, _, hδ_bnd⟩ := large_omega_crossing_sum_bound hA
  obtain ⟨Cs, ω₂, hCs, _, hs_bnd⟩ := large_omega_rescaled_sum_bound hA
  obtain ⟨Cd, ω₃, hCd, _, hd_bnd⟩ := large_omega_rescaled_diff_bound hA
  let ω₀ : ℝ := max (max ω₁ (max ω₂ ω₃)) 10
  let C : ℝ := 6 * A * Cδ * Real.pi + 14 * A * Real.pi ^ 2 + Real.pi * Cs + 2 * Real.pi ^ 2 * Cd
  refine ⟨C, ω₀, by positivity, by positivity, ?_⟩
  intro ω hω μ a b Cp Cm x hOrb ha hb ν Dp Dm
  have hω1 : ω₁ ≤ ω := ((le_max_left _ _).trans (le_max_left _ _)).trans hω
  have hω2 : ω₂ ≤ ω :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hω
  have hω3 : ω₃ ≤ ω :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hω
  have hω10 : 10 ≤ ω := (le_max_right _ _).trans hω
  have hω_pos : 0 < ω := by linarith
  have hab : a < b := (isPhysicalSignChangingOrbit_iff.mp hOrb).2.1
  have ha_le_pi : a ≤ Real.pi := hab.le.trans hb
  obtain ⟨_, _, hDp_lt, hDm_lt⟩ := abs_rescaled_bounds_of_isPhysical hA hOrb
  let δ : ℝ := b - (Real.pi - a)
  have hδ_pi : |δ| ≤ Cδ * Real.pi / ω :=
    (hδ_bnd ω hω1 μ a b Cp Cm x hOrb ha hb).trans (by
      calc Cδ * (a / ω) ≤ Cδ * (Real.pi / ω) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ha_le_pi hω_pos.le) hCδ.le
        _ = Cδ * Real.pi / ω := by ring)
  let u : ℝ := 2 * (b - a) / ω
  let v : ℝ := 2 * (2 * Real.pi + a - b) / ω
  have hu_nn : 0 ≤ u := div_nonneg (by linarith) hω_pos.le
  have hv_nn : 0 ≤ v := div_nonneg (by linarith [Real.pi_pos]) hω_pos.le
  have hu_le : u ≤ 2 * Real.pi / ω := div_le_div_of_nonneg_right (by linarith) hω_pos.le
  have hv_le : v ≤ 4 * Real.pi / ω :=
    div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hω_pos.le
  have hu_le1 : u ≤ 1 := hu_le.trans ((div_le_one hω_pos).mpr (by linarith [Real.pi_lt_d4]))
  have hdiff_exact : Dm - Dp - ν =
      (1 / 2) * (Dm * (1 - Real.exp (-v)) + Dp * (Real.exp u - 1)) -
        (2 * A * ω / (4 + ω ^ 2)) * (Real.cos a + Real.cos b) :=
    rescaled_diff_exact_exp hOrb
  have hlin : (1 / 2) * (Dm * v + Dp * u) - (2 / ω) * (-Real.pi * A * Real.sin a + a * ν) =
      (δ / ω) * (Dp - Dm) + (Real.pi / ω) * (Dm + Dp + 2 * A * Real.sin a) +
        (2 * a / ω) * (Dm - Dp - ν) := by
    dsimp only [u, v, δ]; field_simp [hω_pos.ne']; ring
  have hdecomp : Dm - Dp - (ν + (2 / ω) * (-Real.pi * A * Real.sin a + a * ν)) =
      -(2 * A * ω / (4 + ω ^ 2)) * (Real.cos a + Real.cos b) +
      (1 / 2) * (Dm * ((1 - Real.exp (-v)) - v) + Dp * ((Real.exp u - 1) - u)) +
      (δ / ω) * (Dp - Dm) +
      (Real.pi / ω) * (Dm + Dp + 2 * A * Real.sin a) +
      (2 * a / ω) * (Dm - Dp - ν) := by
    linarith [hdiff_exact, hlin]
  rw [hdecomp]
  have hT1 : |-(2 * A * ω / (4 + ω ^ 2)) * (Real.cos a + Real.cos b)| ≤
      2 * A * Cδ * Real.pi / ω ^ 2 := by
    rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
    have hfrac : 2 * A * ω / (4 + ω ^ 2) ≤ 2 * A / ω :=
      (div_le_div_iff₀ (by positivity) hω_pos).mpr (by nlinarith)
    exact (mul_le_mul hfrac ((abs_cos_add_cos_le_delta a b).trans hδ_pi) (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hT2 : |(1 / 2) * (Dm * ((1 - Real.exp (-v)) - v) + Dp * ((Real.exp u - 1) - u))| ≤
      14 * A * Real.pi ^ 2 / ω ^ 2 := by
    have hv_err : |(1 - Real.exp (-v)) - v| ≤ 8 * Real.pi ^ 2 / ω ^ 2 := by
      obtain ⟨hlo, hhi⟩ := one_sub_exp_neg_bounds hv_nn
      have hv2 : v ^ 2 ≤ 16 * Real.pi ^ 2 / ω ^ 2 :=
        (sq_le_sq' (by linarith) hv_le).trans_eq (by ring)
      have hv2' : v ^ 2 / 2 ≤ 8 * Real.pi ^ 2 / ω ^ 2 := by
        linarith [show 16 * Real.pi ^ 2 / ω ^ 2 / 2 = 8 * Real.pi ^ 2 / ω ^ 2 by ring]
      have hnn : 0 ≤ 8 * Real.pi ^ 2 / ω ^ 2 := by positivity
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hu_err : |(Real.exp u - 1) - u| ≤ 6 * Real.pi ^ 2 / ω ^ 2 := by
      obtain ⟨hlo, hhi⟩ := exp_sub_one_bounds hu_nn hu_le1
      have hu2 : u ^ 2 ≤ 4 * Real.pi ^ 2 / ω ^ 2 :=
        (sq_le_sq' (by linarith) hu_le).trans_eq (by ring)
      have hu2' : 3 / 2 * u ^ 2 ≤ 6 * Real.pi ^ 2 / ω ^ 2 := by
        linarith [show 3 / 2 * (4 * Real.pi ^ 2 / ω ^ 2) = 6 * Real.pi ^ 2 / ω ^ 2 by ring]
      have hnn : 0 ≤ 6 * Real.pi ^ 2 / ω ^ 2 := by positivity
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hm : |Dm * ((1 - Real.exp (-v)) - v)| ≤ 16 * A * Real.pi ^ 2 / ω ^ 2 := by
      rw [abs_mul]; exact (mul_le_mul hDm_lt.le hv_err (abs_nonneg _) (by positivity)).trans_eq
        (by ring)
    have hp : |Dp * ((Real.exp u - 1) - u)| ≤ 12 * A * Real.pi ^ 2 / ω ^ 2 := by
      rw [abs_mul]; exact (mul_le_mul hDp_lt.le hu_err (abs_nonneg _) (by positivity)).trans_eq
        (by ring)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hadd := (abs_add_le (Dm * (1 - Real.exp (-v) - v))
      (Dp * (Real.exp u - 1 - u))).trans (add_le_add hm hp)
    exact (mul_le_mul_of_nonneg_left hadd (by norm_num)).trans_eq (by ring)
  have hT3 : |(δ / ω) * (Dp - Dm)| ≤ 4 * A * Cδ * Real.pi / ω ^ 2 := by
    rw [abs_mul, abs_div, abs_of_pos hω_pos]
    have hdm : |Dp - Dm| ≤ 4 * A := by linarith [abs_sub Dp Dm, hDp_lt, hDm_lt]
    exact (mul_le_mul (div_le_div_of_nonneg_right hδ_pi hω_pos.le) hdm (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hT4 : |(Real.pi / ω) * (Dm + Dp + 2 * A * Real.sin a)| ≤ Real.pi * Cs / ω ^ 2 := by
    rw [abs_mul, abs_of_pos (div_pos Real.pi_pos hω_pos)]
    exact (mul_le_mul_of_nonneg_left (hs_bnd ω hω2 μ a b Cp Cm x hOrb ha hb)
      (by positivity)).trans_eq (by ring)
  have hT5 : |(2 * a / ω) * (Dm - Dp - ν)| ≤ 2 * Real.pi ^ 2 * Cd / ω ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hhd : |Dm - Dp - ν| ≤ Cd * Real.pi / ω :=
      (hd_bnd ω hω3 μ a b Cp Cm x hOrb ha hb).trans (by
        calc Cd * (a / ω) ≤ Cd * (Real.pi / ω) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ha_le_pi hω_pos.le) hCd.le
          _ = Cd * Real.pi / ω := by ring)
    have h2a : 2 * a / ω ≤ 2 * Real.pi / ω := div_le_div_of_nonneg_right (by linarith) hω_pos.le
    exact (mul_le_mul h2a hhd (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have htri := (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add hT1 hT2)) hT3)) hT4)) hT5)
  exact htri.trans_eq (by dsimp only [C]; ring)

private lemma lemma4_M_main_bound {A ω a b Cδ : ℝ} (hA : 0 < A) (hCδ : 0 < Cδ) (hω10 : 10 ≤ ω)
    (ha : 0 ≤ a) (hb : b ≤ Real.pi) (hab : a < b)
    (hδ : |b - (Real.pi - a)| ≤ Cδ * (a / ω)) :
    let U := (b - a) / ω
    let V := (2 * Real.pi + a - b) / ω
    let M := 4 * (Real.cos a - Real.cos b) +
      ω * (Real.sin a + Real.sin b) * (Real.tanh V - Real.tanh U) +
      2 * (Real.cos a + Real.cos b) * (Real.tanh U + Real.tanh V)
    |(A / 2) * M - 4 * A * (a * Real.sin a + Real.cos a)| ≤
      A * (2 * Cδ ^ 2 * Real.pi + 8 * Cδ * Real.pi) * (a / ω) +
        (16 * A * Real.pi ^ 3 / 3) / ω ^ 2 := by
  intro U V M
  have hω_pos : 0 < ω := by linarith
  have ha_le_pi : a ≤ Real.pi := hab.le.trans hb
  let δ : ℝ := b - (Real.pi - a)
  have hδ_le1 : |δ| ≤ Cδ * Real.pi / ω :=
    hδ.trans (by
      calc Cδ * (a / ω) ≤ Cδ * (Real.pi / ω) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ha_le_pi hω_pos.le) hCδ.le
        _ = Cδ * Real.pi / ω := by ring)
  have hU_nn : 0 ≤ U := div_nonneg (by linarith) hω_pos.le
  have hV_nn : 0 ≤ V := div_nonneg (by linarith [Real.pi_pos]) hω_pos.le
  have hUV : U + V = 2 * Real.pi / ω := by dsimp only [U, V]; ring
  have hVU : V - U = (4 * a - 2 * δ) / ω := by dsimp only [U, V, δ]; ring
  have hU_le : U ≤ 2 * Real.pi / ω := by linarith [hV_nn, hUV]
  have hV_le : V ≤ 2 * Real.pi / ω := by linarith [hU_nn, hUV]
  have hcos_id : Real.cos a - Real.cos b - 2 * Real.cos a =
      -(Real.cos a * (1 - Real.cos δ)) + Real.sin a * Real.sin δ := by
    rw [show b = Real.pi - (a - δ) by dsimp only [δ]; ring, Real.cos_pi_sub, Real.cos_sub]; ring
  have hsplit : (A / 2) * M - 4 * A * (a * Real.sin a + Real.cos a) =
      2 * A * (Real.cos a - Real.cos b - 2 * Real.cos a) +
      (A / 2) * (Real.sin a + Real.sin b) * (ω * (Real.tanh V - Real.tanh U) - (4 * a - 2 * δ)) +
      A * (Real.sin b - Real.sin a) * (2 * a - δ) -
      2 * A * Real.sin a * δ +
      A * (Real.cos a + Real.cos b) * (Real.tanh U + Real.tanh V) := by
    dsimp only [M]; ring
  rw [hsplit]
  have hsa_pi : |Real.sin a| ≤ Real.pi :=
    Real.abs_sin_le_abs.trans (by rwa [abs_of_nonneg ha])
  have hP1 : |2 * A * (Real.cos a - Real.cos b - 2 * Real.cos a)| ≤
      A * (Cδ ^ 2 * Real.pi + 2 * Cδ * Real.pi) * (a / ω) := by
    rw [hcos_id, abs_mul, abs_of_pos (by positivity)]
    obtain ⟨hc0, hc2⟩ := one_sub_cos_bounds δ
    have hδ2 : δ ^ 2 ≤ Cδ ^ 2 * Real.pi * (a / ω) := by
      rw [← sq_abs, sq]
      calc |δ| * |δ| ≤ (Cδ * Real.pi / ω) * (Cδ * (a / ω)) :=
            mul_le_mul hδ_le1 hδ (abs_nonneg _) (by positivity)
        _ = Cδ ^ 2 * Real.pi * (a / ω) * (1 / ω) := by ring
        _ ≤ Cδ ^ 2 * Real.pi * (a / ω) * 1 :=
            mul_le_mul_of_nonneg_left (div_le_one_of_le₀ (by linarith) hω_pos.le) (by positivity)
        _ = Cδ ^ 2 * Real.pi * (a / ω) := mul_one _
    have h1 : |Real.cos a * (1 - Real.cos δ)| ≤ Cδ ^ 2 * Real.pi / 2 * (a / ω) := by
      rw [abs_mul, abs_of_nonneg hc0]
      exact (mul_le_mul (Real.abs_cos_le_one a) hc2 hc0 zero_le_one).trans (by linarith)
    have h2 : |Real.sin a * Real.sin δ| ≤ Cδ * Real.pi * (a / ω) := by
      rw [abs_mul]
      exact (mul_le_mul hsa_pi (Real.abs_sin_le_abs.trans hδ) (abs_nonneg _)
        Real.pi_pos.le).trans_eq (by ring)
    have hsum := abs_add_le (-(Real.cos a * (1 - Real.cos δ))) (Real.sin a * Real.sin δ)
    rw [abs_neg] at hsum
    have hle : |-(Real.cos a * (1 - Real.cos δ)) + Real.sin a * Real.sin δ| ≤
        (Cδ ^ 2 * Real.pi / 2 + Cδ * Real.pi) * (a / ω) := by linarith
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring)
  have hP2 : |(A / 2) * (Real.sin a + Real.sin b) *
      (ω * (Real.tanh V - Real.tanh U) - (4 * a - 2 * δ))| ≤
      (16 * A * Real.pi ^ 3 / 3) / ω ^ 2 := by
    have hrew : ω * (Real.tanh V - Real.tanh U) - (4 * a - 2 * δ) =
        ω * ((U - Real.tanh U) - (V - Real.tanh V)) := by
      rw [show 4 * a - 2 * δ = ω * (V - U) by rw [hVU]; field_simp [hω_pos.ne']]; ring
    rw [hrew, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < A / 2),
      abs_of_pos hω_pos]
    obtain ⟨hU0, hU3⟩ := tanh_bounds_nonneg hU_nn
    obtain ⟨hV0, hV3⟩ := tanh_bounds_nonneg hV_nn
    have hU3' : U ^ 3 ≤ (2 * Real.pi / ω) ^ 3 := pow_le_pow_left₀ hU_nn hU_le 3
    have hV3' : V ^ 3 ≤ (2 * Real.pi / ω) ^ 3 := pow_le_pow_left₀ hV_nn hV_le 3
    have hdiff3 : |(U - Real.tanh U) - (V - Real.tanh V)| ≤ 16 * Real.pi ^ 3 / (3 * ω ^ 3) := by
      have h1 := abs_sub (U - Real.tanh U) (V - Real.tanh V)
      rw [abs_of_nonneg hU0, abs_of_nonneg hV0] at h1
      linarith [show 2 * ((2 * Real.pi / ω) ^ 3 / 3) = 16 * Real.pi ^ 3 / (3 * ω ^ 3) by ring]
    have hs : |Real.sin a + Real.sin b| ≤ 2 := by
      linarith [abs_add_le (Real.sin a) (Real.sin b), Real.abs_sin_le_one a, Real.abs_sin_le_one b]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity))
      (mul_le_mul_of_nonneg_left hdiff3 hω_pos.le) (by positivity) (by positivity)).trans_eq
      (by field_simp [hω_pos.ne'])
  have hP3 : |A * (Real.sin b - Real.sin a) * (2 * a - δ)| ≤
      A * (2 * Cδ * Real.pi + Cδ ^ 2 * Real.pi) * (a / ω) := by
    rw [abs_mul, abs_mul, abs_of_pos hA]
    have hsd : |Real.sin b - Real.sin a| ≤ Cδ * (a / ω) := (abs_sin_sub_sin_le_delta a b).trans hδ
    have h2ad : |2 * a - δ| ≤ 2 * Real.pi + Cδ * Real.pi := by
      have h1 := abs_sub (2 * a) δ
      rw [abs_of_nonneg (mul_nonneg two_pos.le ha)] at h1
      linarith [hδ_le1.trans (div_le_self (by positivity) (by linarith))]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hsd hA.le) h2ad (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hP4 : |2 * A * Real.sin a * δ| ≤ 2 * A * Cδ * Real.pi * (a / ω) := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hsa_pi (by positivity)) hδ (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hP5 : |A * (Real.cos a + Real.cos b) * (Real.tanh U + Real.tanh V)| ≤
      2 * A * Cδ * Real.pi * (a / ω) := by
    rw [abs_mul, abs_mul, abs_of_pos hA]
    have hU0 : 0 ≤ Real.tanh U := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.mpr hU_nn) (Real.cosh_pos U).le
    have hV0 : 0 ≤ Real.tanh V := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.mpr hV_nn) (Real.cosh_pos V).le
    have htu : |Real.tanh U + Real.tanh V| ≤ 2 * Real.pi := by
      rw [abs_of_nonneg (add_nonneg hU0 hV0)]
      exact (show Real.tanh U + Real.tanh V ≤ 2 * Real.pi / ω by
        linarith [(tanh_bounds_nonneg hU_nn).1, (tanh_bounds_nonneg hV_nn).1, hUV]).trans
        (div_le_self (by positivity) (by linarith))
    exact (mul_le_mul (mul_le_mul_of_nonneg_left ((abs_cos_add_cos_le_delta a b).trans hδ) hA.le)
      htu (abs_nonneg _) (by positivity)).trans_eq (by ring)
  exact ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hP1 hP2)) hP3))
    hP4)) hP5)).trans_eq (by ring)

/-- **Lemma 4** (`final1D.tex`, line 473): for fixed `0 < A`, there exist
`C > 0` and `ω₀ > 0` such that for all `ω ≥ ω₀` and every normalized
`IsPhysicalSignChangingOrbit` (`0 ≤ a < b ≤ π`),
`|π μ - (4 A / ω) (a sin a + cos a)| ≤ C (a / ω² + 1 / ω³)`. -/
theorem lemma4_large_omega_crossing_relation {A : ℝ} (hA : 0 < A) :
    ∃ C ω₀ : ℝ, 0 < C ∧ 0 < ω₀ ∧
      ∀ ω ≥ ω₀, ∀ μ a b Cp Cm x,
        IsPhysicalSignChangingOrbit μ A ω a b Cp Cm x →
        0 ≤ a → b ≤ Real.pi →
        |Real.pi * μ - (4 * A / ω) * (a * Real.sin a + Real.cos a)| ≤
          C * (a / ω ^ 2 + 1 / ω ^ 3) := by
  obtain ⟨Cδ, ω₁, hCδ, _, hδ_bnd⟩ := large_omega_crossing_sum_bound hA
  let Ca : ℝ := A * (2 * Cδ ^ 2 * Real.pi + 8 * Cδ * Real.pi)
  let C1 : ℝ := A * (32 * Real.pi ^ 3 / 3 + 32 + 16 * Real.pi)
  let C : ℝ := max Ca C1
  refine ⟨C, max ω₁ 10, lt_of_lt_of_le (by positivity : 0 < Ca) (le_max_left _ _),
    by positivity, ?_⟩
  intro ω hω μ a b Cp Cm x hOrb ha hb
  have hω1 : ω₁ ≤ ω := (le_max_left _ _).trans hω
  have hω10 : 10 ≤ ω := (le_max_right _ _).trans hω
  have hω_pos : 0 < ω := by linarith
  have hab : a < b := (isPhysicalSignChangingOrbit_iff.mp hOrb).2.1
  obtain ⟨hν_pos, hν_lt, _, _⟩ := abs_rescaled_bounds_of_isPhysical hA hOrb
  let ν : ℝ := ω * μ
  let U : ℝ := (b - a) / ω
  let V : ℝ := (2 * Real.pi + a - b) / ω
  let M : ℝ := 4 * (Real.cos a - Real.cos b) +
      ω * (Real.sin a + Real.sin b) * (Real.tanh V - Real.tanh U) +
      2 * (Real.cos a + Real.cos b) * (Real.tanh U + Real.tanh V)
  have hU_nn : 0 ≤ U := div_nonneg (by linarith) hω_pos.le
  have hV_nn : 0 ≤ V := div_nonneg (by linarith [Real.pi_pos]) hω_pos.le
  have hUV : U + V = 2 * Real.pi / ω := by dsimp only [U, V]; ring
  have hU_le : U ≤ 2 * Real.pi / ω := by linarith [hV_nn, hUV]
  have hV_le : V ≤ 2 * Real.pi / ω := by linarith [hU_nn, hUV]
  have hmul : (ω / 2) * (ν * (Real.tanh U + Real.tanh V)) =
      (A * ω ^ 2 / (2 * (4 + ω ^ 2))) * M := by
    have hm := congrArg ((ω / 2) * ·) (rescaled_tanh_master_identity hOrb)
    dsimp only [ν, U, V, M] at hm ⊢
    have h4ω : 4 + ω ^ 2 ≠ 0 := by positivity
    rw [hm]; field_simp [h4ω]
  have hLHS_err : |(ω / 2) * (ν * (Real.tanh U + Real.tanh V)) - Real.pi * ν| ≤
      16 * A * Real.pi ^ 3 / (3 * ω ^ 2) := by
    have heq : (ω / 2) * (ν * (Real.tanh U + Real.tanh V)) - Real.pi * ν =
        -(ω * ν / 2) * ((U - Real.tanh U) + (V - Real.tanh V)) := by
      rw [show Real.pi = (ω / 2) * (U + V) by rw [hUV]; field_simp [hω_pos.ne']]; ring
    rw [heq, abs_mul, abs_neg, abs_of_pos (by positivity)]
    obtain ⟨hU0, hU3⟩ := tanh_bounds_nonneg hU_nn
    obtain ⟨hV0, hV3⟩ := tanh_bounds_nonneg hV_nn
    rw [abs_of_nonneg (add_nonneg hU0 hV0)]
    have hsum3 : (U - Real.tanh U) + (V - Real.tanh V) ≤ 16 * Real.pi ^ 3 / (3 * ω ^ 3) := by
      have hU3' := pow_le_pow_left₀ hU_nn hU_le 3
      have hV3' := pow_le_pow_left₀ hV_nn hV_le 3
      linarith [show 2 * ((2 * Real.pi / ω) ^ 3 / 3) = 16 * Real.pi ^ 3 / (3 * ω ^ 3) by ring]
    have hwn : ω * ν / 2 ≤ ω * (2 * A) / 2 := by nlinarith [hω_pos, hν_lt]
    exact (mul_le_mul hwn hsum3 (add_nonneg hU0 hV0) (by positivity)).trans_eq
      (by field_simp [hω_pos.ne'])
  have hfactor_err : |(A * ω ^ 2 / (2 * (4 + ω ^ 2)) - A / 2) * M| ≤
      (32 * A + 16 * A * Real.pi) / ω ^ 2 := by
    have hfd : A * ω ^ 2 / (2 * (4 + ω ^ 2)) - A / 2 = -(2 * A / (4 + ω ^ 2)) := by
      have h4ω : 4 + ω ^ 2 ≠ 0 := by positivity
      field_simp [h4ω]; ring
    rw [hfd, abs_mul, abs_neg, abs_of_pos (by positivity)]
    have hM_le : |M| ≤ 16 + 8 * Real.pi := by
      have hc1 : |4 * (Real.cos a - Real.cos b)| ≤ 8 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith [abs_sub (Real.cos a) (Real.cos b), Real.abs_cos_le_one a, Real.abs_cos_le_one b]
      have htu_nn : 0 ≤ Real.tanh U := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_nonneg (Real.sinh_nonneg_iff.mpr hU_nn) (Real.cosh_pos U).le
      have htv_nn : 0 ≤ Real.tanh V := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_nonneg (Real.sinh_nonneg_iff.mpr hV_nn) (Real.cosh_pos V).le
      have ht_diff : |Real.tanh V - Real.tanh U| ≤ 2 * Real.pi / ω :=
        abs_le.mpr ⟨by linarith [(tanh_bounds_nonneg hU_nn).1, hU_le],
          by linarith [(tanh_bounds_nonneg hV_nn).1, hV_le]⟩
      have hc2 : |ω * (Real.sin a + Real.sin b) * (Real.tanh V - Real.tanh U)| ≤ 4 * Real.pi := by
        rw [abs_mul, abs_mul, abs_of_pos hω_pos]
        have hs : |Real.sin a + Real.sin b| ≤ 2 := by
          linarith [abs_add_le (Real.sin a) (Real.sin b), Real.abs_sin_le_one a,
            Real.abs_sin_le_one b]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hs hω_pos.le) ht_diff (abs_nonneg _)
          (by positivity)).trans_eq (by field_simp [hω_pos.ne']; ring)
      have hc3 : |2 * (Real.cos a + Real.cos b) * (Real.tanh U + Real.tanh V)| ≤ 8 := by
        rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (add_nonneg htu_nn htv_nn)]
        have hc : |Real.cos a + Real.cos b| ≤ 2 := by
          linarith [abs_add_le (Real.cos a) (Real.cos b), Real.abs_cos_le_one a,
            Real.abs_cos_le_one b]
        have hsum_t : Real.tanh U + Real.tanh V ≤ 2 :=
          (show Real.tanh U + Real.tanh V ≤ 2 * Real.pi / ω by
            linarith [(tanh_bounds_nonneg hU_nn).1, (tanh_bounds_nonneg hV_nn).1, hUV]).trans
            ((div_le_iff₀ hω_pos).mpr (by linarith [Real.pi_lt_d4]))
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hc two_pos.le) hsum_t
          (add_nonneg htu_nn htv_nn) (by norm_num)).trans_eq (by norm_num)
      dsimp only [M]
      have htri := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hc1 hc2))
        hc3)
      linarith
    have hden : 2 * A / (4 + ω ^ 2) ≤ 2 * A / ω ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hω_pos 2) (by linarith)
    exact (mul_le_mul hden hM_le (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hM_main := lemma4_M_main_bound hA hCδ hω10 ha hb hab
    (hδ_bnd ω hω1 μ a b Cp Cm x hOrb ha hb)
  have hnu_err : |Real.pi * ν - 4 * A * (a * Real.sin a + Real.cos a)| ≤
      Ca * (a / ω) + C1 / ω ^ 2 := by
    rw [show Real.pi * ν - 4 * A * (a * Real.sin a + Real.cos a) =
        -((ω / 2) * (ν * (Real.tanh U + Real.tanh V)) - Real.pi * ν) +
        (A * ω ^ 2 / (2 * (4 + ω ^ 2)) - A / 2) * M +
        ((A / 2) * M - 4 * A * (a * Real.sin a + Real.cos a)) by linarith [hmul]]
    have hLHS_neg : |-((ω / 2) * (ν * (Real.tanh U + Real.tanh V)) - Real.pi * ν)| ≤
        16 * A * Real.pi ^ 3 / (3 * ω ^ 2) := by rwa [abs_neg]
    exact ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add hLHS_neg hfactor_err)) hM_main)).trans_eq
      (by dsimp only [Ca, C1]; ring)
  have hdiv : Real.pi * μ - (4 * A / ω) * (a * Real.sin a + Real.cos a) =
      (Real.pi * ν - 4 * A * (a * Real.sin a + Real.cos a)) / ω := by
    dsimp only [ν]; field_simp [hω_pos.ne']
  rw [hdiv, abs_div, abs_of_pos hω_pos]
  calc |Real.pi * ν - 4 * A * (a * Real.sin a + Real.cos a)| / ω
      ≤ (Ca * (a / ω) + C1 / ω ^ 2) / ω := div_le_div_of_nonneg_right hnu_err hω_pos.le
    _ = Ca * (a / ω ^ 2) + C1 * (1 / ω ^ 3) := by field_simp [hω_pos.ne']
    _ ≤ C * (a / ω ^ 2) + C * (1 / ω ^ 3) :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left Ca C1) (by positivity))
          (mul_le_mul_of_nonneg_right (le_max_right Ca C1) (by positivity))
    _ = C * (a / ω ^ 2 + 1 / ω ^ 3) := by ring

end Papers.arxiv_2305_09902
