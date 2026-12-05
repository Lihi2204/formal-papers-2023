module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjiv Kumar Bariwal, Gourav Arora, Rajesh
   Kumar, "Semi-analytical Solutions for Breakage and Aggregation-breakage Equations via
   Daftardar-Jafari Method", arXiv:2303.17265, https://arxiv.org/abs/2303.17265. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_17265/README.md.
-/

public import Papers.arxiv_2303_17265.Defs

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Breakage Examples 3 and 4 via the Daftardar–Jafari Method

Formalizes Section 3 Examples 3 and 4 of Bariwal, Arora, and Kumar (`arXiv:2303.17265v1`,
`semi.tex` lines 275–326), treating monodisperse Dirac initial data `c(0, u) = δ(u - r)` (`0 < r`)
for the uniform binary breakage kernel `B(u, v) = 2 / v` with linear (`S(v) = v`) and quadratic
(`S(v) = v^2`) selection rates via weak test pairings, distributional DJM recurrences, weak
convergence of partial sums, measure-valued weak PDE solutions, and moments.

## Main declarations

* Weak-form pairings: `Papers.arxiv_2303_17265.weakBreakageTest1`,
  `Papers.arxiv_2303_17265.weakBreakageTest2`,
  `Papers.arxiv_2303_17265.mul_weakBreakage_binaryBreakageKernel_eq_weakBreakageTest1`,
  `Papers.arxiv_2303_17265.sq_mul_weakBreakage_binaryBreakageKernel_eq_weakBreakageTest2`.
* Example 3 (`S(v) = v`, lines 275–300):
  `Papers.arxiv_2303_17265.ex3RegDensity`, `Papers.arxiv_2303_17265.ex3Measure`,
  `Papers.arxiv_2303_17265.ex3Distribution`, `Papers.arxiv_2303_17265.ex3DeltaCoeff`,
  `Papers.arxiv_2303_17265.ex3RegTerm`, `Papers.arxiv_2303_17265.ex3TermDist`,
  `Papers.arxiv_2303_17265.ex3PartialSumDist`,
  `Papers.arxiv_2303_17265.ex3TermDist_recurrence`,
  `Papers.arxiv_2303_17265.tendsto_ex3PartialSumDist_apply`,
  `Papers.arxiv_2303_17265.isWeakMeasureBreakageSol_ex3Measure`,
  `Papers.arxiv_2303_17265.measureMoment_zero_ex3Measure`,
  `Papers.arxiv_2303_17265.measureMoment_one_ex3Measure`.
* Example 4 (`S(v) = v^2`, lines 302–326):
  `Papers.arxiv_2303_17265.ex4RegDensity`, `Papers.arxiv_2303_17265.ex4Measure`,
  `Papers.arxiv_2303_17265.ex4Distribution`, `Papers.arxiv_2303_17265.ex4DeltaCoeff`,
  `Papers.arxiv_2303_17265.ex4RegTerm`, `Papers.arxiv_2303_17265.ex4TermDist`,
  `Papers.arxiv_2303_17265.ex4PartialSumDist`,
  `Papers.arxiv_2303_17265.ex4TermDist_recurrence`,
  `Papers.arxiv_2303_17265.tendsto_ex4PartialSumDist_apply`,
  `Papers.arxiv_2303_17265.isWeakMeasureBreakageSol_ex4Measure`,
  `Papers.arxiv_2303_17265.measureMoment_one_ex4Measure`.

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2303_17265
noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Interval Topology

/-! ### 1. Weak-form test pairings and shared analytical bridges -/

section WeakPairings

/-- Weak-form breakage test function `2 * ∫ u in 0..v, φ u - v * φ v` corresponding to
`B(u, v) = 2 / v` and linear selection rate `S(v) = v`. -/
def weakBreakageTest1 (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (v : ℝ) : ℝ :=
  2 * (∫ u in (0 : ℝ)..v, φ u) - v * φ v

/-- Definitional unfolding of `Papers.arxiv_2303_17265.weakBreakageTest1`. -/
theorem weakBreakageTest1_def (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    weakBreakageTest1 φ = fun v ↦ 2 * (∫ u in (0 : ℝ)..v, φ u) - v * φ v := rfl

@[simp, grind =]
theorem weakBreakageTest1_apply (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (v : ℝ) :
    weakBreakageTest1 φ v = 2 * (∫ u in (0 : ℝ)..v, φ u) - v * φ v := rfl

/-- Weak-form breakage test function `2 * v * ∫ u in 0..v, φ u - v ^ 2 * φ v` corresponding to
`B(u, v) = 2 / v` and quadratic selection rate `S(v) = v ^ 2`. -/
def weakBreakageTest2 (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (v : ℝ) : ℝ :=
  2 * v * (∫ u in (0 : ℝ)..v, φ u) - v ^ 2 * φ v

/-- Definitional unfolding of `Papers.arxiv_2303_17265.weakBreakageTest2`. -/
theorem weakBreakageTest2_def (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    weakBreakageTest2 φ = fun v ↦ 2 * v * (∫ u in (0 : ℝ)..v, φ u) - v ^ 2 * φ v := rfl

@[simp, grind =]
theorem weakBreakageTest2_apply (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (v : ℝ) :
    weakBreakageTest2 φ v = 2 * v * (∫ u in (0 : ℝ)..v, φ u) - v ^ 2 * φ v := rfl

private lemma integral_Ioo_binaryBreakageKernel_mul (φ : 𝓓((⊤ : Opens ℝ), ℝ)) {v : ℝ}
    (hv : 0 < v) :
    (∫ u in Set.Ioo 0 v, φ u * binaryBreakageKernel u v) =
      (2 / v) * ∫ u in (0 : ℝ)..v, φ u := by
  have heq : Set.EqOn (fun u ↦ φ u * binaryBreakageKernel u v)
      (fun u ↦ (2 / v) * φ u) (Set.Ioo 0 v) := fun u hu ↦ by
    dsimp only; rw [binaryBreakageKernel_of_le hu.2.le]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo heq, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hv.le, intervalIntegral.integral_const_mul]

/-- Equivalence of the weak pure breakage integrand for `S(v) = v` and `B(u, v) = 2 / v` with
`weakBreakageTest1 φ v` for `0 < v`. -/
theorem mul_weakBreakage_binaryBreakageKernel_eq_weakBreakageTest1
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) {v : ℝ} (hv : 0 < v) :
    v * ((∫ u in Set.Ioo 0 v, φ u * binaryBreakageKernel u v) - φ v) = weakBreakageTest1 φ v := by
  rw [integral_Ioo_binaryBreakageKernel_mul φ hv, weakBreakageTest1_apply]
  have hv0 : v ≠ 0 := hv.ne'; field_simp

/-- Equivalence of the weak pure breakage integrand for `S(v) = v ^ 2` and `B(u, v) = 2 / v` with
`weakBreakageTest2 φ v` for `0 < v`. -/
theorem sq_mul_weakBreakage_binaryBreakageKernel_eq_weakBreakageTest2
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) {v : ℝ} (hv : 0 < v) :
    v ^ 2 * ((∫ u in Set.Ioo 0 v, φ u * binaryBreakageKernel u v) - φ v) =
      weakBreakageTest2 φ v := by
  rw [integral_Ioo_binaryBreakageKernel_mul φ hv, weakBreakageTest2_apply]
  have hv0 : v ≠ 0 := hv.ne'; field_simp

private lemma hasDerivAt_intervalIntegral_testFunction (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (v : ℝ) :
    HasDerivAt (fun x ↦ ∫ u in (0 : ℝ)..x, φ u) (φ v) v :=
  intervalIntegral.integral_hasDerivAt_right (φ.continuous.intervalIntegrable 0 v)
    (φ.continuous.stronglyMeasurableAtFilter volume (𝓝 v)) φ.continuous.continuousAt

private lemma continuous_intervalIntegral_testFunction (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    Continuous (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, φ u) :=
  Differentiable.continuous fun x ↦ (hasDerivAt_intervalIntegral_testFunction φ x).differentiableAt

/-- Continuity of `weakBreakageTest1 φ` on `ℝ`. -/
theorem continuous_weakBreakageTest1 (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    Continuous (weakBreakageTest1 φ) := by
  unfold weakBreakageTest1
  exact (continuous_const.mul (continuous_intervalIntegral_testFunction φ)).sub
    (continuous_id.mul φ.continuous)

/-- Continuity of `weakBreakageTest2 φ` on `ℝ`. -/
theorem continuous_weakBreakageTest2 (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    Continuous (weakBreakageTest2 φ) := by
  unfold weakBreakageTest2
  exact ((continuous_const.mul continuous_id).mul (continuous_intervalIntegral_testFunction φ)).sub
    ((continuous_id.pow 2).mul φ.continuous)

private lemma eq_zero_of_nonpos_of_tsupport_subset_Ioi {φ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hφ : tsupport (φ : ℝ → ℝ) ⊆ Set.Ioi 0) {u : ℝ} (hu : u ≤ 0) : φ u = 0 :=
  image_eq_zero_of_notMem_tsupport fun hmem ↦ not_lt.mpr hu (hφ hmem)

private lemma intervalIntegral_eq_zero_of_nonpos {φ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hφ : tsupport (φ : ℝ → ℝ) ⊆ Set.Ioi 0) {u : ℝ} (hu : u ≤ 0) :
    (∫ w in (0 : ℝ)..u, φ w) = 0 := by
  rw [intervalIntegral.integral_of_ge hu,
    setIntegral_eq_zero_of_forall_eq_zero fun w (hw : w ∈ Set.Ioc u 0) ↦
      eq_zero_of_nonpos_of_tsupport_subset_Ioi hφ hw.2, neg_zero]

private lemma weakBreakageTest1_eq_zero_of_nonpos {φ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hφ : tsupport (φ : ℝ → ℝ) ⊆ Set.Ioi 0) {u : ℝ} (hu : u ≤ 0) :
    weakBreakageTest1 φ u = 0 := by
  rw [weakBreakageTest1_apply, intervalIntegral_eq_zero_of_nonpos hφ hu,
    eq_zero_of_nonpos_of_tsupport_subset_Ioi hφ hu]; ring

private lemma weakBreakageTest2_eq_zero_of_nonpos {φ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hφ : tsupport (φ : ℝ → ℝ) ⊆ Set.Ioi 0) {u : ℝ} (hu : u ≤ 0) :
    weakBreakageTest2 φ u = 0 := by
  rw [weakBreakageTest2_apply, intervalIntegral_eq_zero_of_nonpos hφ hu,
    eq_zero_of_nonpos_of_tsupport_subset_Ioi hφ hu]; ring

private lemma integral_mul_heavisideStep_eq_intervalIntegral {ψ : ℝ → ℝ}
    (hψ0 : ∀ u : ℝ, u ≤ 0 → ψ u = 0) (g : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ u : ℝ, ψ u * (g u * heavisideStep (r - u))) = ∫ u in (0 : ℝ)..r, ψ u * g u := by
  have heq : (fun u : ℝ ↦ ψ u * (g u * heavisideStep (r - u))) =
      (Set.Ioc 0 r).indicator (fun u ↦ ψ u * g u) := by
    ext u; by_cases hu0 : u ≤ 0
    · rw [hψ0 u hu0, zero_mul,
        Set.indicator_of_notMem fun hm : u ∈ Set.Ioc 0 r ↦ not_lt.mpr hu0 hm.1]
    · push Not at hu0; by_cases hur : u ≤ r
      · simp [heavisideStep_apply, sub_nonneg.mpr hur, hu0, hur]
      · push Not at hur
        simp [heavisideStep_apply, not_le.mpr (sub_neg.mpr hur), not_le.mpr hur]
  rw [heq, integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hr.le]

private lemma intervalIntegral_const_mul_pull (c : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    (∫ u in a..b, c * f u) = c * ∫ u in a..b, f u :=
  intervalIntegral.integral_const_mul c f

private lemma intervalIntegral_add_pull (f g : ℝ → ℝ) (a b : ℝ)
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x in a..b, f x) + (∫ x in a..b, g x) = ∫ x in a..b, (f x + g x) :=
  (intervalIntegral.integral_add (hf.intervalIntegrable a b) (hg.intervalIntegrable a b)).symm

private lemma intervalIntegral_sub_pull (f g : ℝ → ℝ) (a b : ℝ)
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x in a..b, f x) - (∫ x in a..b, g x) = ∫ x in a..b, (f x - g x) :=
  (intervalIntegral.integral_sub (hf.intervalIntegrable a b) (hg.intervalIntegrable a b)).symm

private lemma integral_weakBreakageTest1_mul (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (r : ℝ)
    {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ v in (0 : ℝ)..r, weakBreakageTest1 φ v * g v) =
      2 * (∫ v in (0 : ℝ)..r, (∫ u in (0 : ℝ)..v, φ u) * g v) -
        ∫ v in (0 : ℝ)..r, v * φ v * g v := by
  have hi1 : IntervalIntegrable (fun v ↦ (∫ u in (0 : ℝ)..v, φ u) * g v) volume 0 r :=
    ((continuous_intervalIntegral_testFunction φ).mul hg).intervalIntegrable 0 r
  have hi2 : IntervalIntegrable (fun v ↦ v * φ v * g v) volume 0 r :=
    ((continuous_id.mul φ.continuous).mul hg).intervalIntegrable 0 r
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hi1.const_mul 2) hi2]
  refine intervalIntegral.integral_congr fun v _ ↦ ?_; rw [weakBreakageTest1_apply]; ring

private lemma integral_weakBreakageTest2_mul (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (r : ℝ)
    {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ v in (0 : ℝ)..r, weakBreakageTest2 φ v * g v) =
      (∫ v in (0 : ℝ)..r, (∫ u in (0 : ℝ)..v, φ u) * (2 * v * g v)) -
        ∫ v in (0 : ℝ)..r, v ^ 2 * φ v * g v := by
  have hi1 : IntervalIntegrable (fun v ↦ (∫ u in (0 : ℝ)..v, φ u) * (2 * v * g v)) volume 0 r :=
    ((continuous_intervalIntegral_testFunction φ).mul
      ((continuous_const.mul continuous_id).mul hg)).intervalIntegrable 0 r
  have hi2 : IntervalIntegrable (fun v ↦ v ^ 2 * φ v * g v) volume 0 r :=
    (((continuous_id.pow 2).mul φ.continuous).mul hg).intervalIntegrable 0 r
  rw [← intervalIntegral.integral_sub hi1 hi2]
  refine intervalIntegral.integral_congr fun v _ ↦ ?_; rw [weakBreakageTest2_apply]; ring

private lemma integral_intervalIntegral_mul_deriv (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (r : ℝ)
    {P P' : ℝ → ℝ} (hP : ∀ v ∈ Set.uIcc 0 r, HasDerivAt P (P' v) v)
    (hP'_cont : Continuous P') :
    (∫ v in (0 : ℝ)..r, (∫ u in (0 : ℝ)..v, φ u) * P' v) =
      (∫ u in (0 : ℝ)..r, φ u) * P r - ∫ v in (0 : ℝ)..r, φ v * P v := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun v _ ↦ hasDerivAt_intervalIntegral_testFunction φ v) hP
    (φ.continuous.intervalIntegrable 0 r) (hP'_cont.intervalIntegrable 0 r)
  simp only [intervalIntegral.integral_same, zero_mul, sub_zero] at hibp; exact hibp

private lemma integral_pow_interval (m : ℕ) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, s ^ m) = t ^ (m + 1) / ((m : ℝ) + 1) := by
  rw [integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]

private lemma hasSum_pow_div_factorial (x : ℝ) :
    HasSum (fun m : ℕ ↦ x ^ m / (m.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x

private lemma norm_exp_partialSum_le {x R : ℝ} (hx : |x| ≤ R) (M : ℕ) :
    ‖∑ j ∈ Finset.range M, x ^ j / (j.factorial : ℝ)‖ ≤ Real.exp R := by
  have hR : 0 ≤ R := (abs_nonneg x).trans hx
  rw [Real.norm_eq_abs]
  calc |∑ j ∈ Finset.range M, x ^ j / (j.factorial : ℝ)|
      ≤ ∑ j ∈ Finset.range M, |x ^ j / (j.factorial : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range M, R ^ j / (j.factorial : ℝ) := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_div, abs_pow, Nat.abs_cast]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx j) (Nat.cast_nonneg _)
    _ ≤ Real.exp R := Real.sum_le_exp_of_nonneg hR M

private lemma hasDerivAt_exp_neg_mul_const (a s : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.exp (-a * τ)) (-a * Real.exp (-a * s)) s :=
  (((hasDerivAt_id' s).const_mul (-a)).exp).congr_deriv (by ring)

private lemma hasDerivAt_exp_const_mul_neg (t u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-x * t)) (-t * Real.exp (-u * t)) u := by
  convert (((hasDerivAt_id' u).neg.mul_const t).exp) using 1
  simp only [Pi.neg_apply]; ring

private lemma hasDerivAt_quad_neg_mul (s v : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -x ^ 2 * s) (-2 * v * s) v := by
  convert (hasDerivAt_pow 2 v).neg.mul_const s using 1; simp

private lemma hasDerivAt_pow_neg_mul_div_factorial (k : ℕ) (s v : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (-x * s) ^ (k + 1) / ((k + 1).factorial : ℝ))
      (-s * ((-v * s) ^ k / (k.factorial : ℝ))) v := by
  have hlin : HasDerivAt (fun x : ℝ ↦ -x * s) (-s) v :=
    (((hasDerivAt_id' v).neg.mul_const s)).congr_deriv (by ring)
  refine (((hasDerivAt_pow (k + 1) (-v * s)).comp v hlin).div_const
    ((k + 1).factorial : ℝ)).congr_deriv ?_
  rw [Nat.factorial_succ]; push_cast
  have hne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private lemma abs_le_of_mem_Ioo_sub_add {t s : ℝ} (hs : s ∈ Set.Ioo (t - 1) (t + 1)) :
    |s| ≤ |t| + 1 :=
  abs_le.mpr ⟨by linarith [hs.1, neg_abs_le t], by linarith [hs.2, le_abs_self t]⟩

private lemma abs_sub_le_of_mem_Ioc {u r : ℝ} (hu : u ∈ Set.Ioc 0 r) : |r - u| ≤ r := by
  rw [abs_of_nonneg (sub_nonneg.mpr hu.2)]; linarith [hu.1]

private lemma neg_mul_le_of_mem_Ioc {u r s C : ℝ} (hu : u ∈ Set.Ioc 0 r) (hr : 0 < r)
    (hs : |s| ≤ C) : -u * s ≤ r * C := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_neg, abs_of_pos hu.1]
  exact (mul_le_mul_of_nonneg_right hu.2 (abs_nonneg s)).trans
    (mul_le_mul_of_nonneg_left hs hr.le)

private lemma integrableOn_Ioi_indicator_Ioo {f : ℝ → ℝ} (hf : Continuous f) (r : ℝ) :
    IntegrableOn ((Set.Ioo 0 r).indicator f) (Set.Ioi 0) := by
  rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo]
  dsimp only [IntegrableOn]
  rw [Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self]
  exact hf.integrableOn_Ioc.mono_set Set.Ioo_subset_Ioc_self

private lemma setIntegral_Ioi_indicator_Ioo (f : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ u in Set.Ioi 0, (Set.Ioo 0 r).indicator f u) = ∫ u in (0 : ℝ)..r, f u := by
  rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le]

private lemma integral_indicator_Ioo (f : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ u : ℝ, (Set.Ioo 0 r).indicator f u) = ∫ u in (0 : ℝ)..r, f u := by
  rw [integral_indicator measurableSet_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hr.le]

private lemma integrableOn_dirac_add_withDensity_Ioi {a r : ℝ} (hr : 0 < r)
    {f g h : ℝ → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ u : ℝ, 0 ≤ f u)
    (hfg : Set.EqOn (fun u ↦ g u * f u) ((Set.Ioo 0 r).indicator h) (Set.Ioi 0))
    (hh_cont : Continuous h) :
    IntegrableOn g (Set.Ioi 0)
      (ENNReal.ofReal a • Measure.dirac r +
        volume.withDensity (fun u ↦ ENNReal.ofReal (f u))) := by
  rw [integrableOn_add_measure]
  refine ⟨?_, ?_⟩
  · change Integrable g ((ENNReal.ofReal a • Measure.dirac r).restrict (Set.Ioi 0))
    rw [Measure.restrict_smul, restrict_dirac]; simp only [hr, Set.mem_Ioi, ↓reduceIte]
    exact (integrable_dirac (a := r) eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  · change Integrable g ((volume.withDensity (fun u ↦ ENNReal.ofReal (f u))).restrict (Set.Ioi 0))
    rw [restrict_withDensity measurableSet_Ioi, integrable_withDensity_iff hf_meas.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (integrableOn_Ioi_indicator_Ioo hh_cont r).congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    rw [ENNReal.toReal_ofReal (hf_nonneg u), ← hfg hu]

private lemma setIntegral_dirac_add_withDensity_Ioi {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r)
    {f g h : ℝ → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ u : ℝ, 0 ≤ f u)
    (hfg : Set.EqOn (fun u ↦ g u * f u) ((Set.Ioo 0 r).indicator h) (Set.Ioi 0))
    (hh_cont : Continuous h) :
    (∫ v in Set.Ioi 0, g v ∂(ENNReal.ofReal a • Measure.dirac r +
      volume.withDensity (fun u ↦ ENNReal.ofReal (f u)))) =
      a * g r + ∫ v in (0 : ℝ)..r, h v := by
  have hint := integrableOn_dirac_add_withDensity_Ioi (a := a) hr hf_meas hf_nonneg hfg hh_cont
  rw [integrableOn_add_measure] at hint
  rw [Measure.restrict_add, integral_add_measure hint.1 hint.2,
    Measure.restrict_smul, restrict_dirac]; simp only [hr, Set.mem_Ioi, ↓reduceIte]
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal ha, smul_eq_mul,
    restrict_withDensity measurableSet_Ioi,
    integral_withDensity_eq_integral_toReal_smul hf_meas.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1
  have heq : Set.EqOn (fun v ↦ (ENNReal.ofReal (f v)).toReal • g v)
      ((Set.Ioo 0 r).indicator h) (Set.Ioi 0) := fun v hv ↦ by
    have hfv := hfg hv; dsimp only at hfv ⊢
    rw [ENNReal.toReal_ofReal (hf_nonneg v), smul_eq_mul, mul_comm, hfv]
  rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_Ioi_indicator_Ioo h hr]

private lemma hasDerivAt_exp_dirac_plus_Ioo_integral {a r t : ℝ} (hr : 0 < r)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) {F F' : ℝ → ℝ → ℝ} {bound : ℝ → ℝ}
    (hF_cont : ∀ s, Continuous (F s)) (hF'_cont : Continuous (F' t))
    (hbound_int : IntegrableOn bound (Set.Ioc 0 r))
    (hF'_bound : ∀ u ∈ Set.Ioc 0 r, ∀ s ∈ Set.Ioo (t - 1) (t + 1), ‖F' s u‖ ≤ bound u)
    (hF_deriv : ∀ u : ℝ, ∀ s : ℝ, HasDerivAt (fun τ ↦ F τ u) (F' s u) s) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-a * s) * φ r + ∫ u in (0 : ℝ)..r, F s u)
      ((-a * Real.exp (-a * t)) * φ r + ∫ u in (0 : ℝ)..r, F' t u) t := by
  let μ0r : Measure ℝ := volume.restrict (Set.Ioc 0 r)
  have hleib := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ0r)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun s ↦ (hF_cont s).aestronglyMeasurable)
    (hF_cont t).integrableOn_Ioc hF'_cont.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hF'_bound))
    hbound_int (Eventually.of_forall fun u s _ ↦ hF_deriv u s)).2
  simp_rw [intervalIntegral.integral_of_le hr.le]
  exact ((hasDerivAt_exp_neg_mul_const a t).mul_const (φ r)).add hleib

end WeakPairings

/-! ### 2. Example 3: Linear selection rate `S(v) = v` with monodisperse initial data -/

section Example3

/-- Regular daughter density `e^{-ut}(2t + t^2(r - u)) 1_{(0, r)}(u)` for Example 3
(`S(v) = v`, `B(u, v) = 2 / v`, `c(0, u) = δ(u - r)`). -/
def ex3RegDensity (r t u : ℝ) : ℝ :=
  if 0 < u ∧ u < r then Real.exp (-u * t) * (2 * t + t ^ 2 * (r - u)) else 0

/-- Definitional unfolding of `Papers.arxiv_2303_17265.ex3RegDensity`. -/
theorem ex3RegDensity_def (r t : ℝ) :
    ex3RegDensity r t =
      fun u ↦ if 0 < u ∧ u < r then Real.exp (-u * t) * (2 * t + t ^ 2 * (r - u)) else 0 := rfl

@[simp, grind =]
theorem ex3RegDensity_apply (r t u : ℝ) :
    ex3RegDensity r t u =
      if 0 < u ∧ u < r then Real.exp (-u * t) * (2 * t + t ^ 2 * (r - u)) else 0 := rfl

private lemma eqOn_mul_ex3RegDensity (g : ℝ → ℝ) (r t : ℝ) :
    Set.EqOn (fun u : ℝ ↦ g u * ex3RegDensity r t u)
      ((Set.Ioo 0 r).indicator (fun u ↦ g u * (Real.exp (-u * t) * (2 * t + t ^ 2 * (r - u)))))
      (Set.Ioi 0) := fun u hu ↦ by
  have hu0 : 0 < u := hu
  dsimp only; by_cases hur : u < r <;> simp [ex3RegDensity_apply, hu0, hur]

private lemma integral_mul_ex3RegDensity {r : ℝ} (hr : 0 < r) (t : ℝ) (g : ℝ → ℝ) :
    (∫ u : ℝ, g u * ex3RegDensity r t u) =
      ∫ u in (0 : ℝ)..r, g u * (Real.exp (-u * t) * (2 * t + t ^ 2 * (r - u))) := by
  have heq : (fun u : ℝ ↦ g u * ex3RegDensity r t u) =
      (Set.Ioo 0 r).indicator (fun u ↦ g u * (Real.exp (-u * t) * (2 * t + t ^ 2 * (r - u)))) := by
    ext u; by_cases hu : 0 < u ∧ u < r <;> simp [ex3RegDensity_apply, hu]
  rw [heq, integral_indicator_Ioo _ hr]

/-- Exact measure-valued solution `e^{-rt} δ_r + ex3RegDensity r t du` (`line 299` of `semi.tex`)
for Example 3. -/
def ex3Measure (r t : ℝ) : Measure ℝ :=
  diracDensityMeasure (Real.exp (-r * t)) r (ex3RegDensity r t)

/-- Definitional unfolding of `Papers.arxiv_2303_17265.ex3Measure`. -/
theorem ex3Measure_def (r t : ℝ) :
    ex3Measure r t = diracDensityMeasure (Real.exp (-r * t)) r (ex3RegDensity r t) := rfl

@[simp, grind =]
theorem ex3Measure_apply (r t : ℝ) :
    ex3Measure r t = diracDensityMeasure (Real.exp (-r * t)) r (ex3RegDensity r t) := rfl

/-- Exact distributional solution `e^{-rt} δ(u - r) + ex3RegDensity r t` (`line 299` of
`semi.tex`) in `𝓓'((⊤ : Opens ℝ), ℝ)` for Example 3. -/
def ex3Distribution (r t : ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ) :=
  diracDeltaMeasureDistribution (Real.exp (-r * t)) r (ex3RegDensity r t)

/-- Definitional unfolding of `Papers.arxiv_2303_17265.ex3Distribution`. -/
theorem ex3Distribution_def (r t : ℝ) :
    ex3Distribution r t =
      diracDeltaMeasureDistribution (Real.exp (-r * t)) r (ex3RegDensity r t) := rfl

@[simp, grind =]
theorem ex3Distribution_apply (r t : ℝ) :
    ex3Distribution r t =
      diracDeltaMeasureDistribution (Real.exp (-r * t)) r (ex3RegDensity r t) := rfl

/-- Dirac weight `(-r * t) ^ m / m!` of the `m`-th DJM term in Example 3. -/
def ex3DeltaCoeff (m : ℕ) (r t : ℝ) : ℝ := (-r * t) ^ m / (m.factorial : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2303_17265.ex3DeltaCoeff`. -/
theorem ex3DeltaCoeff_def (m : ℕ) (r t : ℝ) :
    ex3DeltaCoeff m r t = (-r * t) ^ m / (m.factorial : ℝ) := rfl

@[simp, grind =]
theorem ex3DeltaCoeff_apply (m : ℕ) (r t : ℝ) :
    ex3DeltaCoeff m r t = (-r * t) ^ m / (m.factorial : ℝ) := rfl

/-- Regular step-supported density part of the `m`-th DJM term in Example 3. -/
def ex3RegTerm (m : ℕ) (r t u : ℝ) : ℝ :=
  match m with
  | 0 => 0
  | 1 => 2 * t * heavisideStep (r - u)
  | k + 2 =>
      (2 * t * ((-u * t) ^ (k + 1) / ((k + 1).factorial : ℝ)) +
        t ^ 2 * (r - u) * ((-u * t) ^ k / (k.factorial : ℝ))) * heavisideStep (r - u)

@[simp]
theorem ex3RegTerm_zero (r t u : ℝ) : ex3RegTerm 0 r t u = 0 := rfl

@[simp]
theorem ex3RegTerm_one (r t u : ℝ) : ex3RegTerm 1 r t u = 2 * t * heavisideStep (r - u) := rfl

@[simp]
theorem ex3RegTerm_add_two (k : ℕ) (r t u : ℝ) :
    ex3RegTerm (k + 2) r t u =
      (2 * t * ((-u * t) ^ (k + 1) / ((k + 1).factorial : ℝ)) +
        t ^ 2 * (r - u) * ((-u * t) ^ k / (k.factorial : ℝ))) * heavisideStep (r - u) := rfl

/-- The `m`-th distributional DJM component `c_m(t, u)` (`\label{recursion3}`, lines 286–291 of
`semi.tex`) in `𝓓'((⊤ : Opens ℝ), ℝ)` for Example 3. -/
def ex3TermDist (m : ℕ) (r t : ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ) :=
  match m with
  | 0 => Distribution.delta r
  | 1 => (-r * t) • Distribution.delta r +
      Distribution.ofFun (⊤ : Opens ℝ) (fun u ↦ 2 * t * heavisideStep (r - u)) volume ⊤
  | k + 2 => ((-r * t) ^ (k + 2) / ((k + 2).factorial : ℝ)) • Distribution.delta r +
      Distribution.ofFun (⊤ : Opens ℝ)
        (fun u ↦ (2 * t * ((-u * t) ^ (k + 1) / ((k + 1).factorial : ℝ)) +
          t ^ 2 * (r - u) * ((-u * t) ^ k / (k.factorial : ℝ))) * heavisideStep (r - u))
        volume ⊤

@[simp]
theorem ex3TermDist_zero (r t : ℝ) : ex3TermDist 0 r t = Distribution.delta r := rfl

@[simp]
theorem ex3TermDist_one (r t : ℝ) :
    ex3TermDist 1 r t = (-r * t) • Distribution.delta r +
      Distribution.ofFun (⊤ : Opens ℝ) (fun u ↦ 2 * t * heavisideStep (r - u)) volume ⊤ := rfl

@[simp]
theorem ex3TermDist_add_two (k : ℕ) (r t : ℝ) :
    ex3TermDist (k + 2) r t =
      ((-r * t) ^ (k + 2) / ((k + 2).factorial : ℝ)) • Distribution.delta r +
      Distribution.ofFun (⊤ : Opens ℝ)
        (fun u ↦ (2 * t * ((-u * t) ^ (k + 1) / ((k + 1).factorial : ℝ)) +
          t ^ 2 * (r - u) * ((-u * t) ^ k / (k.factorial : ℝ))) * heavisideStep (r - u))
        volume ⊤ := rfl

/-- Representation of `ex3TermDist m r t` via `diracDeltaMeasureDistribution`. -/
theorem ex3TermDist_eq_diracDeltaMeasureDistribution (m : ℕ) (r t : ℝ) :
    ex3TermDist m r t =
      diracDeltaMeasureDistribution (ex3DeltaCoeff m r t) r (ex3RegTerm m r t) := by
  match m with
  | 0 =>
    have h0 : ex3RegTerm 0 r t = 0 := rfl
    simp [ex3TermDist_zero, diracDeltaMeasureDistribution_def, ex3DeltaCoeff_apply, h0]
  | 1 =>
    simp only [ex3TermDist_one, diracDeltaMeasureDistribution_def, ex3DeltaCoeff_apply,
      pow_one, Nat.factorial_one, Nat.cast_one, div_one]; rfl
  | k + 2 =>
    simp only [ex3TermDist_add_two, diracDeltaMeasureDistribution_def, ex3DeltaCoeff_apply]; rfl

/-- The `n`-th truncated distributional DJM series `Φ_n(t, u)` (`\label{problem3sol}`,
lines 293–296 of `semi.tex`) for Example 3. -/
def ex3PartialSumDist (n : ℕ) (r t : ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ) :=
  ∑ m ∈ Finset.range (n + 1), ex3TermDist m r t

/-- Definitional unfolding of `Papers.arxiv_2303_17265.ex3PartialSumDist`. -/
theorem ex3PartialSumDist_def (n : ℕ) (r t : ℝ) :
    ex3PartialSumDist n r t = ∑ m ∈ Finset.range (n + 1), ex3TermDist m r t := rfl

@[simp, grind =]
theorem ex3PartialSumDist_apply (n : ℕ) (r t : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ex3PartialSumDist n r t φ = ∑ m ∈ Finset.range (n + 1), ex3TermDist m r t φ := by
  rw [ex3PartialSumDist_def]
  exact sum_apply (Finset.range (n + 1)) (fun m ↦ ex3TermDist m r t) φ

private lemma measurable_heavisideStep_sub (r : ℝ) :
    Measurable fun u : ℝ ↦ heavisideStep (r - u) := by
  change Measurable fun u : ℝ ↦ if 0 ≤ r - u then (1 : ℝ) else 0
  exact Measurable.ite
    (isClosed_le continuous_const (continuous_const.sub continuous_id)).measurableSet
    measurable_const measurable_const

private lemma locallyIntegrable_heavisideStep_sub (r : ℝ) :
    LocallyIntegrable (fun u : ℝ ↦ heavisideStep (r - u)) volume := by
  intro x
  refine ⟨Set.Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
  refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne)).mono'
    (measurable_heavisideStep_sub r).aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, heavisideStep_apply]; split_ifs <;> norm_num

private lemma locallyIntegrable_ex3RegTerm (m : ℕ) (r t : ℝ) :
    LocallyIntegrable (ex3RegTerm m r t) volume := by
  match m with
  | 0 => exact (continuous_zero : Continuous (fun _ : ℝ ↦ (0 : ℝ))).locallyIntegrable
  | 1 =>
    exact (locallyIntegrable_heavisideStep_sub r).continuous_smul
      (continuous_const : Continuous (fun _ : ℝ ↦ 2 * t))
  | k + 2 =>
    have hcont : Continuous (fun u : ℝ ↦
        2 * t * ((-u * t) ^ (k + 1) / ((k + 1).factorial : ℝ)) +
          t ^ 2 * (r - u) * ((-u * t) ^ k / (k.factorial : ℝ))) := by fun_prop
    exact (locallyIntegrable_heavisideStep_sub r).continuous_smul hcont

private lemma ex3TermDist_eval (m : ℕ) {r : ℝ} (hr : 0 < r) (t : ℝ)
    {φ : 𝓓((⊤ : Opens ℝ), ℝ)} (hφ : tsupport (φ : ℝ → ℝ) ⊆ Set.Ioi 0) :
    ex3TermDist m r t φ =
      ex3DeltaCoeff m r t * φ r +
        match m with
        | 0 => 0
        | 1 => ∫ u in (0 : ℝ)..r, φ u * (2 * t)
        | k + 2 => ∫ u in (0 : ℝ)..r, φ u *
            (2 * t * ((-u * t) ^ (k + 1) / ((k + 1).factorial : ℝ)) +
              t ^ 2 * (r - u) * ((-u * t) ^ k / (k.factorial : ℝ))) := by
  rw [ex3TermDist_eq_diracDeltaMeasureDistribution,
    diracDeltaMeasureDistribution_apply _ r (locallyIntegrable_ex3RegTerm m r t) φ]
  congr 1
  match m with
  | 0 => simp [ex3RegTerm_zero]
  | 1 =>
    simp only [ex3RegTerm_one]
    exact integral_mul_heavisideStep_eq_intervalIntegral
      (fun u hu ↦ eq_zero_of_nonpos_of_tsupport_subset_Ioi hφ hu) (fun _ ↦ 2 * t) hr
  | k + 2 =>
    simp only [ex3RegTerm_add_two]
    exact integral_mul_heavisideStep_eq_intervalIntegral
      (fun u hu ↦ eq_zero_of_nonpos_of_tsupport_subset_Ioi hφ hu)
      (fun u ↦ 2 * t * ((-u * t) ^ (k + 1) / ((k + 1).factorial : ℝ)) +
        t ^ 2 * (r - u) * ((-u * t) ^ k / (k.factorial : ℝ))) hr

private lemma ex3_ibp_add_two (k : ℕ) (r s : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (∫ v in (0 : ℝ)..r, (∫ u in (0 : ℝ)..v, φ u) *
      (2 * s * ((-v * s) ^ (k + 1) / ((k + 1).factorial : ℝ)) +
        s ^ 2 * (r - v) * ((-v * s) ^ k / (k.factorial : ℝ)))) =
      -(∫ u in (0 : ℝ)..r, φ u) * ((-r * s) ^ (k + 2) / ((k + 2).factorial : ℝ)) +
        ∫ v in (0 : ℝ)..r, φ v *
          ((-v * s) ^ (k + 2) / ((k + 2).factorial : ℝ) +
            s * (r - v) * ((-v * s) ^ (k + 1) / ((k + 1).factorial : ℝ))) := by
  let P : ℝ → ℝ := fun v ↦
    -((-v * s) ^ (k + 2) / ((k + 2).factorial : ℝ) +
      s * (r - v) * ((-v * s) ^ (k + 1) / ((k + 1).factorial : ℝ)))
  let P' : ℝ → ℝ := fun v ↦
    2 * s * ((-v * s) ^ (k + 1) / ((k + 1).factorial : ℝ)) +
      s ^ 2 * (r - v) * ((-v * s) ^ k / (k.factorial : ℝ))
  have hP : ∀ v ∈ Set.uIcc 0 r, HasDerivAt P (P' v) v := fun v _ ↦ by
    have hsub : HasDerivAt (fun x : ℝ ↦ s * (r - x)) (-s) v :=
      (((hasDerivAt_const v r).sub (hasDerivAt_id' v)).const_mul s).congr_deriv (by ring)
    convert ((hasDerivAt_pow_neg_mul_div_factorial (k + 1) s v).add
      (hsub.mul (hasDerivAt_pow_neg_mul_div_factorial k s v))).neg using 1
    dsimp only [P']; ring
  rw [integral_intervalIntegral_mul_deriv φ r hP (by dsimp only [P']; fun_prop)]
  have h2 : (∫ v in (0 : ℝ)..r, φ v * P v) =
      -(∫ v in (0 : ℝ)..r, φ v *
        ((-v * s) ^ (k + 2) / ((k + 2).factorial : ℝ) +
          s * (r - v) * ((-v * s) ^ (k + 1) / ((k + 1).factorial : ℝ)))) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun v _ ↦ by dsimp only [P]; ring
  rw [h2]; dsimp only [P]; simp only [sub_self, mul_zero, zero_mul, add_zero]; ring

private lemma ex3_weak_step_eval (m : ℕ) {r : ℝ} (hr : 0 < r) (s : ℝ)
    {φ : 𝓓((⊤ : Opens ℝ), ℝ)} (hφ : tsupport (φ : ℝ → ℝ) ⊆ Set.Ioi 0) :
    ex3DeltaCoeff m r s * weakBreakageTest1 φ r +
      ∫ u : ℝ, weakBreakageTest1 φ u * ex3RegTerm m r s u =
      match m with
      | 0 => 2 * (∫ u in (0 : ℝ)..r, φ u) - r * φ r
      | 1 => s * (r ^ 2 * φ r + ∫ u in (0 : ℝ)..r, φ u * (2 * r - 6 * u))
      | k + 2 =>
          s ^ (k + 2) * ((-r) ^ (k + 3) / ((k + 2).factorial : ℝ) * φ r +
            ∫ u in (0 : ℝ)..r, φ u *
              (2 * ((k : ℝ) + 3) * ((-u) ^ (k + 2) / ((k + 2).factorial : ℝ)) +
                ((k : ℝ) + 3) * (r - u) * ((-u) ^ (k + 1) / ((k + 1).factorial : ℝ)))) := by
  have h0 : ∀ u : ℝ, u ≤ 0 → weakBreakageTest1 φ u = 0 :=
    fun u hu ↦ weakBreakageTest1_eq_zero_of_nonpos hφ hu
  match m with
  | 0 => simp [ex3DeltaCoeff_apply, ex3RegTerm_zero, weakBreakageTest1_apply]
  | 1 =>
    simp only [ex3RegTerm_one]
    rw [integral_mul_heavisideStep_eq_intervalIntegral h0 (fun _ ↦ 2 * s) hr,
      integral_weakBreakageTest1_mul φ r continuous_const,
      integral_intervalIntegral_mul_deriv φ r
        (P := fun v ↦ s * (2 * v - r)) (P' := fun _ ↦ 2 * s)
        (fun v _ ↦ (((hasDerivAt_id' v).const_mul (2 : ℝ)).sub
          (hasDerivAt_const v r)).const_mul s |>.congr_deriv (by ring)) continuous_const,
      ex3DeltaCoeff_apply, weakBreakageTest1_apply]
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    have hsub : 2 * (∫ v in (0 : ℝ)..r, φ v * (s * (2 * v - r))) +
        (∫ v in (0 : ℝ)..r, v * φ v * (2 * s)) =
        -(s * ∫ u in (0 : ℝ)..r, φ u * (2 * r - 6 * u)) := by
      rw [← intervalIntegral.integral_const_mul (2 : ℝ),
        intervalIntegral_add_pull _ _ 0 r (by fun_prop) (by fun_prop),
        ← intervalIntegral.integral_const_mul s, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun u _ ↦ by ring
    linarith
  | k + 2 =>
    simp only [ex3RegTerm_add_two]
    rw [integral_mul_heavisideStep_eq_intervalIntegral h0 _ hr,
      integral_weakBreakageTest1_mul φ r (by fun_prop),
      ex3_ibp_add_two k r s φ, ex3DeltaCoeff_apply, weakBreakageTest1_apply]
    have hcomb : 2 * (∫ v in (0 : ℝ)..r, φ v *
        ((-v * s) ^ (k + 2) / ((k + 2).factorial : ℝ) +
          s * (r - v) * ((-v * s) ^ (k + 1) / ((k + 1).factorial : ℝ)))) -
        (∫ v in (0 : ℝ)..r, v * φ v *
          (2 * s * ((-v * s) ^ (k + 1) / ((k + 1).factorial : ℝ)) +
            s ^ 2 * (r - v) * ((-v * s) ^ k / (k.factorial : ℝ)))) =
        s ^ (k + 2) * ∫ v in (0 : ℝ)..r, φ v *
          (2 * ((k : ℝ) + 3) * ((-v) ^ (k + 2) / ((k + 2).factorial : ℝ)) +
            ((k : ℝ) + 3) * (r - v) * ((-v) ^ (k + 1) / ((k + 1).factorial : ℝ))) := by
      rw [← intervalIntegral.integral_const_mul (2 : ℝ),
        intervalIntegral_sub_pull _ _ 0 r (by fun_prop) (by fun_prop),
        ← intervalIntegral.integral_const_mul (s ^ (k + 2))]
      refine intervalIntegral.integral_congr fun v _ ↦ ?_
      have hfac1 : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfac0 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hp (n : ℕ) : (-v * s) ^ n = (-v) ^ n * s ^ n := mul_pow (-v) s n
      rw [hp k, hp (k + 1), hp (k + 2), pow_succ (-v) (k + 1), pow_succ (-v) k,
        pow_succ s (k + 1), pow_succ s k, hfac1, hfac0]
      have hne0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp; ring
    have hdelta : ((-r * s) ^ (k + 2) / ((k + 2).factorial : ℝ)) *
        (2 * (∫ u in (0 : ℝ)..r, φ u) - r * φ r) -
        (∫ u in (0 : ℝ)..r, φ u) * ((-r * s) ^ (k + 2) / ((k + 2).factorial : ℝ)) * 2 =
        s ^ (k + 2) * ((-r) ^ (k + 3) / ((k + 2).factorial : ℝ) * φ r) := by
      rw [mul_pow (-r) s (k + 2), pow_succ (-r) (k + 2)]; ring
    linarith

/-- **Distributional DJM recurrence for Example 3**: for `0 < r`, `m : ℕ`,
`t : ℝ`, and `φ : 𝓓((⊤ : Opens ℝ), ℝ)` with `tsupport (φ : ℝ → ℝ) ⊆ Set.Ioi 0`,
`ex3TermDist (m + 1) r t φ` equals the time integral over `0..t` of the weak breakage pairing
of `ex3TermDist m r s` against `weakBreakageTest1 φ`. -/
theorem ex3TermDist_recurrence {r : ℝ} (hr : 0 < r) (m : ℕ) (t : ℝ)
    {φ : 𝓓((⊤ : Opens ℝ), ℝ)} (hφ : tsupport (φ : ℝ → ℝ) ⊆ Set.Ioi 0) :
    ex3TermDist (m + 1) r t φ =
      ∫ s in (0 : ℝ)..t,
        (ex3DeltaCoeff m r s * weakBreakageTest1 φ r +
          ∫ u : ℝ, weakBreakageTest1 φ u * ex3RegTerm m r s u) := by
  rw [intervalIntegral.integral_congr fun s _ ↦ ex3_weak_step_eval m hr s hφ,
    ex3TermDist_eval (m + 1) hr t hφ]
  match m with
  | 0 =>
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, ex3DeltaCoeff_apply]
    rw [intervalIntegral.integral_mul_const]; norm_num; ring
  | 1 =>
    dsimp only
    rw [intervalIntegral.integral_mul_const, integral_id, zero_pow two_ne_zero, sub_zero,
      ex3DeltaCoeff_apply]
    have hreg : (∫ u in (0 : ℝ)..r, φ u *
        (2 * t * ((-u * t) ^ (0 + 1) / ((0 + 1).factorial : ℝ)) +
          t ^ 2 * (r - u) * ((-u * t) ^ 0 / (Nat.factorial 0 : ℝ)))) =
        (t ^ 2 / 2) * ∫ u in (0 : ℝ)..r, φ u * (2 * r - 6 * u) := by
      rw [← intervalIntegral_const_mul_pull (t ^ 2 / 2)]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_; norm_num; ring
    rw [hreg]; norm_num; ring
  | k + 2 =>
    dsimp only
    rw [intervalIntegral.integral_mul_const, integral_pow_interval (k + 2) t, ex3DeltaCoeff_apply]
    have hfac3 : ((k + 3).factorial : ℝ) = ((k : ℝ) + 3) * ((k + 2).factorial : ℝ) := by
      rw [show k + 3 = (k + 2) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hcast3 : (((k + 2 : ℕ) : ℝ) + 1) = (k : ℝ) + 3 := by push_cast; ring
    rw [hcast3]
    have hdelta : (-r * t) ^ (k + 3) / ((k + 3).factorial : ℝ) * φ r =
        (t ^ (k + 3) / ((k : ℝ) + 3)) * ((-r) ^ (k + 3) / ((k + 2).factorial : ℝ) * φ r) := by
      rw [mul_pow (-r) t (k + 3), hfac3]
      have hne : ((k + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
      field_simp
    have hreg : (t ^ (k + 3) / ((k : ℝ) + 3)) * (∫ u in (0 : ℝ)..r, φ u *
        (2 * ((k : ℝ) + 3) * ((-u) ^ (k + 2) / ((k + 2).factorial : ℝ)) +
          ((k : ℝ) + 3) * (r - u) * ((-u) ^ (k + 1) / ((k + 1).factorial : ℝ)))) =
        ∫ u in (0 : ℝ)..r, φ u *
          (2 * t * ((-u * t) ^ (k + 2) / ((k + 2).factorial : ℝ)) +
            t ^ 2 * (r - u) * ((-u * t) ^ (k + 1) / ((k + 1).factorial : ℝ))) := by
      rw [← intervalIntegral_const_mul_pull (t ^ (k + 3) / ((k : ℝ) + 3))]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [mul_pow (-u) t (k + 2), mul_pow (-u) t (k + 1),
        pow_succ' t (k + 2), pow_succ' t (k + 1)]
      have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
      field_simp
    have hpow : k + 2 + 1 = k + 3 := by omega
    rw [hpow, hdelta, ← hreg]; ring

private lemma ex3PartialSumDist_eval_succ_succ (N : ℕ) {r : ℝ} (hr : 0 < r) (t : ℝ)
    {φ : 𝓓((⊤ : Opens ℝ), ℝ)} (hφ : tsupport (φ : ℝ → ℝ) ⊆ Set.Ioi 0) :
    ex3PartialSumDist (N + 2) r t φ =
      (∑ m ∈ Finset.range (N + 3), ex3DeltaCoeff m r t) * φ r +
        ∫ u in (0 : ℝ)..r, φ u *
          (2 * t * (∑ j ∈ Finset.range (N + 2), (-u * t) ^ j / (j.factorial : ℝ)) +
            t ^ 2 * (r - u) * (∑ k ∈ Finset.range (N + 1), (-u * t) ^ k / (k.factorial : ℝ))) := by
  rw [ex3PartialSumDist_apply]
  simp_rw [ex3TermDist_eval _ hr t hφ]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  congr 1
  have hsplit : ∀ M : ℕ,
      (∑ m ∈ Finset.range (M + 2),
        match m with
        | 0 => (0 : ℝ)
        | 1 => ∫ u in (0 : ℝ)..r, φ u * (2 * t)
        | k + 2 => ∫ u in (0 : ℝ)..r, φ u *
            (2 * t * ((-u * t) ^ (k + 1) / ((k + 1).factorial : ℝ)) +
              t ^ 2 * (r - u) * ((-u * t) ^ k / (k.factorial : ℝ)))) =
      ∫ u in (0 : ℝ)..r, φ u *
        (2 * t * (∑ j ∈ Finset.range (M + 1), (-u * t) ^ j / (j.factorial : ℝ)) +
          t ^ 2 * (r - u) * (∑ k ∈ Finset.range M, (-u * t) ^ k / (k.factorial : ℝ))) := by
    intro M; induction M with
    | zero => simp [Finset.sum_range_succ]
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]; dsimp only
      rw [intervalIntegral_add_pull _ _ 0 r (by fun_prop) (by fun_prop)]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [Finset.sum_range_succ _ (M + 1), Finset.sum_range_succ _ M]; ring
  exact hsplit (N + 1)

private lemma locallyIntegrable_ex3RegDensity (r t : ℝ) :
    LocallyIntegrable (ex3RegDensity r t) volume := by
  have heq : ex3RegDensity r t =
      (Set.Ioo 0 r).indicator (fun u ↦ Real.exp (-u * t) * (2 * t + t ^ 2 * (r - u))) := by
    ext u; by_cases hu : 0 < u ∧ u < r <;> simp [ex3RegDensity_apply, hu]
  rw [heq]
  exact (by fun_prop : Continuous (fun u : ℝ ↦
    Real.exp (-u * t) * (2 * t + t ^ 2 * (r - u)))).locallyIntegrable.indicator measurableSet_Ioo

private lemma ex3Distribution_eval {r : ℝ} (hr : 0 < r) (t : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ex3Distribution r t φ =
      Real.exp (-r * t) * φ r +
        ∫ u in (0 : ℝ)..r, φ u * (Real.exp (-u * t) * (2 * t + t ^ 2 * (r - u))) := by
  rw [ex3Distribution_apply,
    diracDeltaMeasureDistribution_apply _ r (locallyIntegrable_ex3RegDensity r t) φ,
    integral_mul_ex3RegDensity hr t φ]

/-- **Distributional convergence for Example 3**: for `0 < r`, `t : ℝ`, and
`φ : 𝓓((⊤ : Opens ℝ), ℝ)` with `tsupport (φ : ℝ → ℝ) ⊆ Set.Ioi 0`, the truncated DJM partial
sums `ex3PartialSumDist n r t φ` converge to `ex3Distribution r t φ` as `n → ∞`. -/
theorem tendsto_ex3PartialSumDist_apply {r : ℝ} (hr : 0 < r) (t : ℝ)
    {φ : 𝓓((⊤ : Opens ℝ), ℝ)} (hφ : tsupport (φ : ℝ → ℝ) ⊆ Set.Ioi 0) :
    Tendsto (fun n ↦ ex3PartialSumDist n r t φ) atTop (𝓝 (ex3Distribution r t φ)) := by
  rw [← tendsto_add_atTop_iff_nat 2, ex3Distribution_eval hr t φ]
  simp_rw [ex3PartialSumDist_eval_succ_succ _ hr t hφ]
  have hdelta : Tendsto (fun N : ℕ ↦ (∑ m ∈ Finset.range (N + 3), ex3DeltaCoeff m r t) * φ r)
      atTop (𝓝 (Real.exp (-r * t) * φ r)) :=
    (((tendsto_add_atTop_iff_nat 3).mpr
      (hasSum_pow_div_factorial (-r * t)).tendsto_sum_nat).mul_const (φ r))
  let μ0r : Measure ℝ := volume.restrict (Set.Ioc 0 r)
  let F : ℕ → ℝ → ℝ := fun N u ↦ φ u *
    (2 * t * (∑ j ∈ Finset.range (N + 2), (-u * t) ^ j / (j.factorial : ℝ)) +
      t ^ 2 * (r - u) * (∑ k ∈ Finset.range (N + 1), (-u * t) ^ k / (k.factorial : ℝ)))
  let Flim : ℝ → ℝ := fun u ↦ φ u * (Real.exp (-u * t) * (2 * t + t ^ 2 * (r - u)))
  let B : ℝ → ℝ := fun u ↦
    |φ u| * (2 * |t| * Real.exp (r * |t|) + t ^ 2 * r * Real.exp (r * |t|))
  have hF_bound : ∀ N : ℕ, ∀ᵐ u ∂μ0r, ‖F N u‖ ≤ B u := fun N ↦ by
    rw [ae_restrict_iff' measurableSet_Ioc]; refine Eventually.of_forall fun u hu ↦ ?_
    have hut : |-u * t| ≤ r * |t| := by
      rw [abs_mul, abs_neg, abs_of_pos hu.1]; exact mul_le_mul_of_nonneg_right hu.2 (abs_nonneg t)
    dsimp only [F, B]; rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |2 * t * (∑ j ∈ Finset.range (N + 2), (-u * t) ^ j / (j.factorial : ℝ)) +
            t ^ 2 * (r - u) * (∑ k ∈ Finset.range (N + 1), (-u * t) ^ k / (k.factorial : ℝ))|
        ≤ |2 * t * (∑ j ∈ Finset.range (N + 2), (-u * t) ^ j / (j.factorial : ℝ))| +
            |t ^ 2 * (r - u) * (∑ k ∈ Finset.range (N + 1), (-u * t) ^ k / (k.factorial : ℝ))| :=
          abs_add_le _ _
      _ = 2 * |t| * ‖∑ j ∈ Finset.range (N + 2), (-u * t) ^ j / (j.factorial : ℝ)‖ +
            t ^ 2 * (r - u) * ‖∑ k ∈ Finset.range (N + 1), (-u * t) ^ k / (k.factorial : ℝ)‖ := by
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2), abs_mul, abs_mul,
            abs_of_nonneg (sq_nonneg t), abs_of_nonneg (sub_nonneg.mpr hu.2), Real.norm_eq_abs,
            Real.norm_eq_abs]
      _ ≤ 2 * |t| * Real.exp (r * |t|) + t ^ 2 * r * Real.exp (r * |t|) := by
          refine add_le_add
            (mul_le_mul_of_nonneg_left (norm_exp_partialSum_le hut (N + 2)) (by positivity)) ?_
          have hsub : t ^ 2 * (r - u) ≤ t ^ 2 * r :=
            mul_le_mul_of_nonneg_left (by linarith [hu.1]) (sq_nonneg t)
          exact (mul_le_mul_of_nonneg_left (norm_exp_partialSum_le hut (N + 1))
            (mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hu.2))).trans
            (mul_le_mul_of_nonneg_right hsub (Real.exp_pos _).le)
  have hF_lim : ∀ᵐ u ∂μ0r, Tendsto (fun N ↦ F N u) atTop (𝓝 (Flim u)) := by
    refine Eventually.of_forall fun u ↦ ?_
    have ht1 := (tendsto_add_atTop_iff_nat 2).mpr
      (hasSum_pow_div_factorial (-u * t)).tendsto_sum_nat
    have ht2 := (tendsto_add_atTop_iff_nat 1).mpr
      (hasSum_pow_div_factorial (-u * t)).tendsto_sum_nat
    have hlin := ((ht1.const_mul (2 * t)).add (ht2.const_mul (t ^ 2 * (r - u)))).const_mul (φ u)
    refine hlin.congr' (Eventually.of_forall fun _ ↦ rfl) |>.trans ?_
    have heq : φ u * (2 * t * Real.exp (-u * t) + t ^ 2 * (r - u) * Real.exp (-u * t)) =
        Flim u := by dsimp only [Flim]; ring
    rw [heq]
  have hint_lim : Tendsto (fun N ↦ ∫ u in (0 : ℝ)..r, F N u) atTop
      (𝓝 (∫ u in (0 : ℝ)..r, Flim u)) := by
    simp_rw [intervalIntegral.integral_of_le hr.le]
    exact tendsto_integral_of_dominated_convergence B
      (fun _ ↦ (φ.continuous.mul (by fun_prop)).aestronglyMeasurable)
      ((φ.continuous.norm.integrableOn_Ioc).mul_const _) hF_bound hF_lim
  exact hdelta.add hint_lim

private lemma measurable_ex3RegDensity (r t : ℝ) : Measurable (ex3RegDensity r t) := by
  change Measurable fun u : ℝ ↦
    if 0 < u ∧ u < r then Real.exp (-u * t) * (2 * t + t ^ 2 * (r - u)) else 0
  exact Measurable.ite ((isOpen_lt continuous_const continuous_id).inter
    (isOpen_lt continuous_id continuous_const)).measurableSet (by fun_prop) measurable_const

private lemma ex3RegDensity_nonneg {r t : ℝ} (ht : 0 ≤ t) (u : ℝ) : 0 ≤ ex3RegDensity r t u := by
  rw [ex3RegDensity_apply]; split_ifs with hu
  · have hru : 0 ≤ r - u := sub_nonneg.mpr hu.2.le; positivity
  · exact le_rfl

private lemma hasDerivAt_ex3_antideriv0 (r t u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -Real.exp (-x * t) * (1 + t * (r - x)))
      (Real.exp (-u * t) * (2 * t + t ^ 2 * (r - u))) u := by
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 + t * (r - x)) (-t) u :=
    ((hasDerivAt_const u (1 : ℝ)).add
      (((hasDerivAt_const u r).sub (hasDerivAt_id' u)).const_mul t)).congr_deriv (by ring)
  convert ((hasDerivAt_exp_const_mul_neg t u).neg.mul hlin) using 1
  simp only [Pi.neg_apply]; ring

private lemma ex3_time_deriv_ibp (r t : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (-r * Real.exp (-r * t)) * φ r +
      (∫ u in (0 : ℝ)..r, φ u * (Real.exp (-u * t) *
        (-u * (2 * t + t ^ 2 * (r - u)) + (2 + 2 * t * (r - u))))) =
      Real.exp (-r * t) * weakBreakageTest1 φ r +
        ∫ v in (0 : ℝ)..r, weakBreakageTest1 φ v *
          (Real.exp (-v * t) * (2 * t + t ^ 2 * (r - v))) := by
  let P : ℝ → ℝ := fun v ↦ -Real.exp (-v * t) * (1 + t * (r - v))
  let P' : ℝ → ℝ := fun v ↦ Real.exp (-v * t) * (2 * t + t ^ 2 * (r - v))
  have hP'_cont : Continuous P' := by dsimp only [P']; fun_prop
  rw [integral_weakBreakageTest1_mul φ r hP'_cont,
    integral_intervalIntegral_mul_deriv φ r (fun v _ ↦ hasDerivAt_ex3_antideriv0 r t v) hP'_cont,
    weakBreakageTest1_apply]
  simp only [sub_self, mul_zero, add_zero, mul_one]
  have hcomb : 2 * (-(∫ v in (0 : ℝ)..r, φ v * (-Real.exp (-v * t) * (1 + t * (r - v))))) -
      (∫ v in (0 : ℝ)..r, v * φ v * P' v) =
      ∫ u in (0 : ℝ)..r, φ u * (Real.exp (-u * t) *
        (-u * (2 * t + t ^ 2 * (r - u)) + (2 + 2 * t * (r - u)))) := by
    rw [← intervalIntegral.integral_neg, ← intervalIntegral_const_mul_pull 2,
      intervalIntegral_sub_pull _ _ 0 r (by fun_prop) (by dsimp only [P']; fun_prop)]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_; dsimp only [P']; ring
  linarith

/-- **Measure-valued weak PDE solution for Example 3**: for `0 < r`, `ex3Measure r` solves the
pure breakage equation with `B = binaryBreakageKernel`, `S(v) = v`, and `μ_0 = δ_r` on
`[0, ∞)`. -/
theorem isWeakMeasureBreakageSol_ex3Measure {r : ℝ} (hr : 0 < r) :
    IsWeakMeasureBreakageSol binaryBreakageKernel id (Measure.dirac r) (ex3Measure r) := by
  rw [isWeakMeasureBreakageSol_iff]
  refine ⟨fun t _ ↦ ?_, ?_, fun φ _ t ht ↦ ?_⟩
  · exact diracDensityMeasure_Iic_zero (Real.exp (-r * t)) hr fun u hu ↦ by
      simp [ex3RegDensity_apply, not_lt.mpr hu]
  · rw [ex3Measure_apply, mul_zero, Real.exp_zero]
    have h0 : ex3RegDensity r 0 = 0 := by ext u; simp [ex3RegDensity_apply]
    rw [h0, diracDensityMeasure_one_zero]
  · have heq_pair : Set.EqOn
        (fun u ↦ id u * ((∫ w in Set.Ioo 0 u, φ w * binaryBreakageKernel w u) - φ u) *
          ex3RegDensity r t u)
        ((Set.Ioo 0 r).indicator (fun u ↦ weakBreakageTest1 φ u *
          (Real.exp (-u * t) * (2 * t + t ^ 2 * (r - u))))) (Set.Ioi 0) :=
      (eqOn_mul_ex3RegDensity
        (fun u ↦ id u * ((∫ w in Set.Ioo 0 u, φ w * binaryBreakageKernel w u) - φ u)) r t).trans
        (fun u hu ↦ by
          dsimp only [Set.indicator]; split_ifs
          · rw [id_eq, mul_weakBreakage_binaryBreakageKernel_eq_weakBreakageTest1 φ hu]
          · rfl)
    have hh_cont : Continuous (fun u ↦ weakBreakageTest1 φ u *
        (Real.exp (-u * t) * (2 * t + t ^ 2 * (r - u)))) :=
      (continuous_weakBreakageTest1 φ).mul (by fun_prop)
    refine ⟨integrable_diracDensityMeasure _ r (measurable_ex3RegDensity r t)
      (locallyIntegrable_ex3RegDensity r t) φ,
      integrableOn_dirac_add_withDensity_Ioi hr (measurable_ex3RegDensity r t)
        (ex3RegDensity_nonneg ht) heq_pair hh_cont, ?_⟩
    let G : ℝ → ℝ := fun s ↦ Real.exp (-r * s) * φ r +
      ∫ u in (0 : ℝ)..r, φ u * (Real.exp (-u * s) * (2 * s + s ^ 2 * (r - u)))
    have hG_eq : Set.EqOn (fun s ↦ ∫ u, φ u ∂(ex3Measure r s)) G (Set.Ici 0) := fun s hs ↦ by
      dsimp only [G]
      rw [ex3Measure_apply, integral_diracDensityMeasure (Real.exp_pos _).le r
        (measurable_ex3RegDensity r s) (ex3RegDensity_nonneg hs)
        (locallyIntegrable_ex3RegDensity r s) φ, integral_mul_ex3RegDensity hr s φ]
    let C : ℝ := |t| + 1
    let bound : ℝ → ℝ := fun u ↦ |φ u| * (Real.exp (r * C) *
      (r * (2 * C + C ^ 2 * r) + (2 + 2 * C * r)))
    have hG_deriv := hasDerivAt_exp_dirac_plus_Ioo_integral (a := r) (t := t) hr φ
      (F := fun s u ↦ φ u * (Real.exp (-u * s) * (2 * s + s ^ 2 * (r - u))))
      (F' := fun s u ↦ φ u * (Real.exp (-u * s) *
        (-u * (2 * s + s ^ 2 * (r - u)) + (2 + 2 * s * (r - u)))))
      (bound := bound)
      (fun _ ↦ φ.continuous.mul (by fun_prop)) (φ.continuous.mul (by fun_prop))
      ((φ.continuous.norm.integrableOn_Ioc).mul_const _)
      (fun u hu s hs ↦ by
        have hs_abs : |s| ≤ C := abs_le_of_mem_Ioo_sub_add hs
        have hru : |r - u| ≤ r := abs_sub_le_of_mem_Ioc hu
        dsimp only [bound]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul_of_nonneg_left (mul_le_mul
          (Real.exp_le_exp.mpr (neg_mul_le_of_mem_Ioc hu hr hs_abs)) ?_
          (abs_nonneg _) (Real.exp_pos _).le) (abs_nonneg _)
        have h1 : |-u * (2 * s + s ^ 2 * (r - u))| ≤ r * (2 * C + C ^ 2 * r) := by
          rw [abs_mul, abs_neg, abs_of_pos hu.1]
          refine mul_le_mul hu.2 ((abs_add_le _ _).trans ?_) (abs_nonneg _) hr.le
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2), abs_mul,
            abs_of_nonneg (sq_nonneg s)]
          exact add_le_add (by linarith) (mul_le_mul
            (by nlinarith [abs_nonneg s, sq_abs s]) hru (abs_nonneg _) (sq_nonneg C))
        have h2 : |2 + 2 * s * (r - u)| ≤ 2 + 2 * C * r := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_of_pos (by positivity : (0 : ℝ) < 2), abs_mul, abs_mul,
            abs_of_pos (by positivity : (0 : ℝ) < 2)]
          have hscr : 2 * |s| * |r - u| ≤ 2 * C * r :=
            mul_le_mul (by linarith) hru (abs_nonneg _) (by positivity [abs_nonneg C])
          linarith
        exact (abs_add_le _ _).trans (add_le_add h1 h2))
      (fun u s ↦ by
        have hd1 : HasDerivAt (fun τ : ℝ ↦ 2 * τ) 2 s := by
          simpa using (hasDerivAt_id' s).const_mul 2
        have hd2 : HasDerivAt (fun τ : ℝ ↦ τ ^ 2 * (r - u)) (2 * s * (r - u)) s := by
          convert (hasDerivAt_pow 2 s).mul_const (r - u) using 1; norm_num
        convert ((hasDerivAt_exp_neg_mul_const u s).mul (hd1.add hd2)).const_mul (φ u) using 1
        dsimp only [Pi.add_apply]; ring)
    refine ((hG_deriv.hasDerivWithinAt).congr hG_eq (hG_eq ht)).congr_deriv ?_
    rw [ex3_time_deriv_ibp r t φ, ex3Measure_apply, diracDensityMeasure_def,
      setIntegral_dirac_add_withDensity_Ioi (Real.exp_pos _).le hr
        (measurable_ex3RegDensity r t) (ex3RegDensity_nonneg ht) heq_pair hh_cont,
      id_eq, mul_weakBreakage_binaryBreakageKernel_eq_weakBreakageTest1 φ hr]

/-- **Zeroth moment (total particle number) for Example 3**: for `0 < r` and `0 ≤ t`,
`measureMoment 0 (ex3Measure r t) = 1 + r * t`. -/
theorem measureMoment_zero_ex3Measure {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    measureMoment 0 (ex3Measure r t) = 1 + r * t := by
  have hint : IntegrableOn (fun u : ℝ ↦ u ^ 0 * ex3RegDensity r t u) (Set.Ioi 0) :=
    (integrableOn_Ioi_indicator_Ioo (by fun_prop) r).congr_fun
      (fun u hu ↦ (eqOn_mul_ex3RegDensity (fun u ↦ u ^ 0) r t hu).symm) measurableSet_Ioi
  rw [ex3Measure_apply, measureMoment_diracDensityMeasure 0 (Real.exp_pos _).le hr
    (measurable_ex3RegDensity r t) (fun u _ ↦ ex3RegDensity_nonneg ht u) hint,
    densityMoment_def, pow_zero, mul_one,
    setIntegral_congr_fun measurableSet_Ioi (eqOn_mul_ex3RegDensity (fun u ↦ u ^ 0) r t),
    setIntegral_Ioi_indicator_Ioo _ hr]
  have h0 : (∫ u in (0 : ℝ)..r, u ^ 0 * (Real.exp (-u * t) * (2 * t + t ^ 2 * (r - u)))) =
      ∫ u in (0 : ℝ)..r, Real.exp (-u * t) * (2 * t + t ^ 2 * (r - u)) :=
    intervalIntegral.integral_congr fun u _ ↦ by ring
  rw [h0, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hasDerivAt_ex3_antideriv0 r t u)
    ((by fun_prop : Continuous (fun u : ℝ ↦
      Real.exp (-u * t) * (2 * t + t ^ 2 * (r - u)))).intervalIntegrable 0 r)]
  simp only [sub_self, mul_zero, add_zero, mul_one, neg_zero, zero_mul, Real.exp_zero, sub_zero]
  ring

/-- **First moment (volume conservation) for Example 3**: for `0 < r` and `0 ≤ t`,
`measureMoment 1 (ex3Measure r t) = r`. -/
theorem measureMoment_one_ex3Measure {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    measureMoment 1 (ex3Measure r t) = r := by
  have hint : IntegrableOn (fun u : ℝ ↦ u ^ 1 * ex3RegDensity r t u) (Set.Ioi 0) :=
    (integrableOn_Ioi_indicator_Ioo (by fun_prop) r).congr_fun
      (fun u hu ↦ (eqOn_mul_ex3RegDensity (fun u ↦ u ^ 1) r t hu).symm) measurableSet_Ioi
  rw [ex3Measure_apply, measureMoment_diracDensityMeasure 1 (Real.exp_pos _).le hr
    (measurable_ex3RegDensity r t) (fun u _ ↦ ex3RegDensity_nonneg ht u) hint,
    densityMoment_def, pow_one,
    setIntegral_congr_fun measurableSet_Ioi (eqOn_mul_ex3RegDensity (fun u ↦ u ^ 1) r t),
    setIntegral_Ioi_indicator_Ioo _ hr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ ↦ -Real.exp (-u * t) * (r + t * u * (r - u)))
      (f' := fun u : ℝ ↦ u ^ 1 * (Real.exp (-u * t) * (2 * t + t ^ 2 * (r - u))))
      (fun u _ ↦ by
        have hquad : HasDerivAt (fun x : ℝ ↦ r + t * x * (r - x)) (t * r - 2 * t * u) u := by
          have hd1 : HasDerivAt (fun x : ℝ ↦ t * x) t u := by
            simpa using (hasDerivAt_id' u).const_mul t
          have hd2 : HasDerivAt (fun x : ℝ ↦ r - x) (-1) u :=
            ((hasDerivAt_const u r).sub (hasDerivAt_id' u)).congr_deriv (by ring)
          convert (hasDerivAt_const u r).add (hd1.mul hd2) using 1; ring
        convert (hasDerivAt_exp_const_mul_neg t u).neg.mul hquad using 1
        simp only [Pi.neg_apply]; ring)
      ((by fun_prop : Continuous (fun u : ℝ ↦
        u ^ 1 * (Real.exp (-u * t) * (2 * t + t ^ 2 * (r - u))))).intervalIntegrable 0 r)]
  simp only [sub_self, mul_zero, add_zero, zero_mul, neg_zero, Real.exp_zero, sub_zero]
  ring

end Example3

/-! ### 3. Example 4: Quadratic selection rate `S(v) = v^2` with monodisperse initial data -/

section Example4

/-- Regular daughter density `2 r t e^{-u^2 t} 1_{(0, r)}(u)` for Example 4 (`S(v) = v^2`,
`B(u, v) = 2 / v`, `c(0, u) = δ(u - r)`). -/
def ex4RegDensity (r t u : ℝ) : ℝ :=
  if 0 < u ∧ u < r then 2 * r * t * Real.exp (-u ^ 2 * t) else 0

/-- Definitional unfolding of `Papers.arxiv_2303_17265.ex4RegDensity`. -/
theorem ex4RegDensity_def (r t : ℝ) :
    ex4RegDensity r t =
      fun u ↦ if 0 < u ∧ u < r then 2 * r * t * Real.exp (-u ^ 2 * t) else 0 := rfl

@[simp, grind =]
theorem ex4RegDensity_apply (r t u : ℝ) :
    ex4RegDensity r t u =
      if 0 < u ∧ u < r then 2 * r * t * Real.exp (-u ^ 2 * t) else 0 := rfl

private lemma eqOn_mul_ex4RegDensity (g : ℝ → ℝ) (r t : ℝ) :
    Set.EqOn (fun u : ℝ ↦ g u * ex4RegDensity r t u)
      ((Set.Ioo 0 r).indicator (fun u ↦ g u * (2 * r * t * Real.exp (-u ^ 2 * t))))
      (Set.Ioi 0) := fun u hu ↦ by
  have hu0 : 0 < u := hu
  dsimp only; by_cases hur : u < r <;> simp [ex4RegDensity_apply, hu0, hur]

private lemma integral_mul_ex4RegDensity {r : ℝ} (hr : 0 < r) (t : ℝ) (g : ℝ → ℝ) :
    (∫ u : ℝ, g u * ex4RegDensity r t u) =
      ∫ u in (0 : ℝ)..r, g u * (2 * r * t * Real.exp (-u ^ 2 * t)) := by
  have heq : (fun u : ℝ ↦ g u * ex4RegDensity r t u) =
      (Set.Ioo 0 r).indicator (fun u ↦ g u * (2 * r * t * Real.exp (-u ^ 2 * t))) := by
    ext u; by_cases hu : 0 < u ∧ u < r <;> simp [ex4RegDensity_apply, hu]
  rw [heq, integral_indicator_Ioo _ hr]

/-- Exact measure-valued solution `e^{-r^2 t} δ_r + ex4RegDensity r t du` (`line 325` of
`semi.tex`) for Example 4. -/
def ex4Measure (r t : ℝ) : Measure ℝ :=
  diracDensityMeasure (Real.exp (-r ^ 2 * t)) r (ex4RegDensity r t)

/-- Definitional unfolding of `Papers.arxiv_2303_17265.ex4Measure`. -/
theorem ex4Measure_def (r t : ℝ) :
    ex4Measure r t = diracDensityMeasure (Real.exp (-r ^ 2 * t)) r (ex4RegDensity r t) := rfl

@[simp, grind =]
theorem ex4Measure_apply (r t : ℝ) :
    ex4Measure r t = diracDensityMeasure (Real.exp (-r ^ 2 * t)) r (ex4RegDensity r t) := rfl

/-- Exact distributional solution `e^{-r^2 t} δ(u - r) + ex4RegDensity r t` (`line 325` of
`semi.tex`) in `𝓓'((⊤ : Opens ℝ), ℝ)` for Example 4. -/
def ex4Distribution (r t : ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ) :=
  diracDeltaMeasureDistribution (Real.exp (-r ^ 2 * t)) r (ex4RegDensity r t)

/-- Definitional unfolding of `Papers.arxiv_2303_17265.ex4Distribution`. -/
theorem ex4Distribution_def (r t : ℝ) :
    ex4Distribution r t =
      diracDeltaMeasureDistribution (Real.exp (-r ^ 2 * t)) r (ex4RegDensity r t) := rfl

@[simp, grind =]
theorem ex4Distribution_apply (r t : ℝ) :
    ex4Distribution r t =
      diracDeltaMeasureDistribution (Real.exp (-r ^ 2 * t)) r (ex4RegDensity r t) := rfl

/-- Dirac weight `(-r ^ 2 * t) ^ m / m!` of the `m`-th DJM term in Example 4. -/
def ex4DeltaCoeff (m : ℕ) (r t : ℝ) : ℝ := (-r ^ 2 * t) ^ m / (m.factorial : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2303_17265.ex4DeltaCoeff`. -/
theorem ex4DeltaCoeff_def (m : ℕ) (r t : ℝ) :
    ex4DeltaCoeff m r t = (-r ^ 2 * t) ^ m / (m.factorial : ℝ) := rfl

@[simp, grind =]
theorem ex4DeltaCoeff_apply (m : ℕ) (r t : ℝ) :
    ex4DeltaCoeff m r t = (-r ^ 2 * t) ^ m / (m.factorial : ℝ) := rfl

/-- Regular step-supported density part of the `m`-th DJM term in Example 4. -/
def ex4RegTerm (m : ℕ) (r t u : ℝ) : ℝ :=
  match m with
  | 0 => 0
  | k + 1 => 2 * r * t * ((-u ^ 2 * t) ^ k / (k.factorial : ℝ)) * heavisideStep (r - u)

@[simp]
theorem ex4RegTerm_zero (r t u : ℝ) : ex4RegTerm 0 r t u = 0 := rfl

@[simp]
theorem ex4RegTerm_succ (k : ℕ) (r t u : ℝ) :
    ex4RegTerm (k + 1) r t u =
      2 * r * t * ((-u ^ 2 * t) ^ k / (k.factorial : ℝ)) * heavisideStep (r - u) := rfl

/-- The `m`-th distributional DJM component `c_m(t, u)` (`\label{recursion4}`, lines 313–317 of
`semi.tex`) in `𝓓'((⊤ : Opens ℝ), ℝ)` for Example 4. -/
def ex4TermDist (m : ℕ) (r t : ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ) :=
  match m with
  | 0 => Distribution.delta r
  | k + 1 => ((-r ^ 2 * t) ^ (k + 1) / ((k + 1).factorial : ℝ)) • Distribution.delta r +
      Distribution.ofFun (⊤ : Opens ℝ)
        (fun u ↦ 2 * r * t * ((-u ^ 2 * t) ^ k / (k.factorial : ℝ)) * heavisideStep (r - u))
        volume ⊤

@[simp]
theorem ex4TermDist_zero (r t : ℝ) : ex4TermDist 0 r t = Distribution.delta r := rfl

@[simp]
theorem ex4TermDist_succ (k : ℕ) (r t : ℝ) :
    ex4TermDist (k + 1) r t =
      ((-r ^ 2 * t) ^ (k + 1) / ((k + 1).factorial : ℝ)) • Distribution.delta r +
      Distribution.ofFun (⊤ : Opens ℝ)
        (fun u ↦ 2 * r * t * ((-u ^ 2 * t) ^ k / (k.factorial : ℝ)) * heavisideStep (r - u))
        volume ⊤ := rfl

/-- Representation of `ex4TermDist m r t` via `diracDeltaMeasureDistribution`. -/
theorem ex4TermDist_eq_diracDeltaMeasureDistribution (m : ℕ) (r t : ℝ) :
    ex4TermDist m r t =
      diracDeltaMeasureDistribution (ex4DeltaCoeff m r t) r (ex4RegTerm m r t) := by
  match m with
  | 0 =>
    have h0 : ex4RegTerm 0 r t = 0 := rfl
    simp [ex4TermDist_zero, diracDeltaMeasureDistribution_def, ex4DeltaCoeff_apply, h0]
  | k + 1 =>
    simp only [ex4TermDist_succ, diracDeltaMeasureDistribution_def, ex4DeltaCoeff_apply]; rfl

/-- The `n`-th truncated distributional DJM series `Φ_n(t, u)` (`\label{problem4sol}`,
lines 320–322 of `semi.tex`) for Example 4. -/
def ex4PartialSumDist (n : ℕ) (r t : ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ) :=
  ∑ m ∈ Finset.range (n + 1), ex4TermDist m r t

/-- Definitional unfolding of `Papers.arxiv_2303_17265.ex4PartialSumDist`. -/
theorem ex4PartialSumDist_def (n : ℕ) (r t : ℝ) :
    ex4PartialSumDist n r t = ∑ m ∈ Finset.range (n + 1), ex4TermDist m r t := rfl

@[simp, grind =]
theorem ex4PartialSumDist_apply (n : ℕ) (r t : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ex4PartialSumDist n r t φ = ∑ m ∈ Finset.range (n + 1), ex4TermDist m r t φ := by
  rw [ex4PartialSumDist_def]
  exact sum_apply (Finset.range (n + 1)) (fun m ↦ ex4TermDist m r t) φ

private lemma locallyIntegrable_ex4RegTerm (m : ℕ) (r t : ℝ) :
    LocallyIntegrable (ex4RegTerm m r t) volume := by
  match m with
  | 0 => exact (continuous_zero : Continuous (fun _ : ℝ ↦ (0 : ℝ))).locallyIntegrable
  | k + 1 =>
    exact (locallyIntegrable_heavisideStep_sub r).continuous_smul
      (by fun_prop : Continuous (fun u : ℝ ↦ 2 * r * t * ((-u ^ 2 * t) ^ k / (k.factorial : ℝ))))

private lemma ex4TermDist_eval (m : ℕ) {r : ℝ} (hr : 0 < r) (t : ℝ)
    {φ : 𝓓((⊤ : Opens ℝ), ℝ)} (hφ : tsupport (φ : ℝ → ℝ) ⊆ Set.Ioi 0) :
    ex4TermDist m r t φ =
      ex4DeltaCoeff m r t * φ r +
        match m with
        | 0 => 0
        | k + 1 => ∫ u in (0 : ℝ)..r,
            φ u * (2 * r * t * ((-u ^ 2 * t) ^ k / (k.factorial : ℝ))) := by
  rw [ex4TermDist_eq_diracDeltaMeasureDistribution,
    diracDeltaMeasureDistribution_apply _ r (locallyIntegrable_ex4RegTerm m r t) φ]
  congr 1
  match m with
  | 0 => simp [ex4RegTerm_zero]
  | k + 1 =>
    simp only [ex4RegTerm_succ]
    exact integral_mul_heavisideStep_eq_intervalIntegral
      (fun u hu ↦ eq_zero_of_nonpos_of_tsupport_subset_Ioi hφ hu)
      (fun u ↦ 2 * r * t * ((-u ^ 2 * t) ^ k / (k.factorial : ℝ))) hr

private lemma ex4_ibp_succ (k : ℕ) (r s : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (∫ v in (0 : ℝ)..r, (∫ u in (0 : ℝ)..v, φ u) *
      (2 * v * (2 * r * s * ((-v ^ 2 * s) ^ k / (k.factorial : ℝ))))) =
      -(2 * r * (∫ u in (0 : ℝ)..r, φ u) * ((-r ^ 2 * s) ^ (k + 1) / ((k + 1).factorial : ℝ))) +
        ∫ v in (0 : ℝ)..r, φ v *
          (2 * r * ((-v ^ 2 * s) ^ (k + 1) / ((k + 1).factorial : ℝ))) := by
  let P : ℝ → ℝ := fun v ↦ -2 * r * ((-v ^ 2 * s) ^ (k + 1) / ((k + 1).factorial : ℝ))
  let P' : ℝ → ℝ := fun v ↦ 2 * v * (2 * r * s * ((-v ^ 2 * s) ^ k / (k.factorial : ℝ)))
  have hP : ∀ v ∈ Set.uIcc 0 r, HasDerivAt P (P' v) v := fun v _ ↦ by
    refine ((((hasDerivAt_pow (k + 1) (-v ^ 2 * s)).comp v
      (hasDerivAt_quad_neg_mul s v)).div_const ((k + 1).factorial : ℝ)).const_mul
      (-2 * r)).congr_deriv ?_
    rw [Nat.factorial_succ]; push_cast
    have hne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [P']; field_simp
  rw [integral_intervalIntegral_mul_deriv φ r hP (by dsimp only [P']; fun_prop)]
  have h2 : (∫ v in (0 : ℝ)..r, φ v * P v) =
      -(∫ v in (0 : ℝ)..r, φ v * (2 * r * ((-v ^ 2 * s) ^ (k + 1) / ((k + 1).factorial : ℝ)))) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun v _ ↦ by dsimp only [P]; ring
  rw [h2]; dsimp only [P]; ring

private lemma ex4_weak_step_eval (m : ℕ) {r : ℝ} (hr : 0 < r) (s : ℝ)
    {φ : 𝓓((⊤ : Opens ℝ), ℝ)} (hφ : tsupport (φ : ℝ → ℝ) ⊆ Set.Ioi 0) :
    ex4DeltaCoeff m r s * weakBreakageTest2 φ r +
      ∫ u : ℝ, weakBreakageTest2 φ u * ex4RegTerm m r s u =
      match m with
      | 0 => 2 * r * (∫ u in (0 : ℝ)..r, φ u) - r ^ 2 * φ r
      | k + 1 =>
          s ^ (k + 1) * ((-r ^ 2) ^ (k + 2) / ((k + 1).factorial : ℝ) * φ r +
            ∫ u in (0 : ℝ)..r, φ u *
              (2 * r * ((k : ℝ) + 2) * ((-u ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ)))) := by
  have h0 : ∀ u : ℝ, u ≤ 0 → weakBreakageTest2 φ u = 0 :=
    fun u hu ↦ weakBreakageTest2_eq_zero_of_nonpos hφ hu
  match m with
  | 0 => simp [ex4DeltaCoeff_apply, ex4RegTerm_zero, weakBreakageTest2_apply]
  | k + 1 =>
    simp only [ex4RegTerm_succ]
    rw [integral_mul_heavisideStep_eq_intervalIntegral h0 _ hr,
      integral_weakBreakageTest2_mul φ r (by fun_prop),
      ex4_ibp_succ k r s φ, ex4DeltaCoeff_apply, weakBreakageTest2_apply]
    have hcomb : (∫ v in (0 : ℝ)..r, φ v *
        (2 * r * ((-v ^ 2 * s) ^ (k + 1) / ((k + 1).factorial : ℝ)))) -
        (∫ v in (0 : ℝ)..r, v ^ 2 * φ v *
          (2 * r * s * ((-v ^ 2 * s) ^ k / (k.factorial : ℝ)))) =
        s ^ (k + 1) * ∫ v in (0 : ℝ)..r, φ v *
          (2 * r * ((k : ℝ) + 2) * ((-v ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ))) := by
      rw [intervalIntegral_sub_pull _ _ 0 r (by fun_prop) (by fun_prop),
        ← intervalIntegral_const_mul_pull (s ^ (k + 1))]
      refine intervalIntegral.integral_congr fun v _ ↦ ?_
      have hfac1 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hp (n : ℕ) : (-v ^ 2 * s) ^ n = (-v ^ 2) ^ n * s ^ n := mul_pow (-v ^ 2) s n
      rw [hp k, hp (k + 1), pow_succ (-v ^ 2) k, pow_succ s k, hfac1]
      have hne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    have hdelta : ((-r ^ 2 * s) ^ (k + 1) / ((k + 1).factorial : ℝ)) *
        (2 * r * (∫ u in (0 : ℝ)..r, φ u) - r ^ 2 * φ r) -
        2 * r * (∫ u in (0 : ℝ)..r, φ u) * ((-r ^ 2 * s) ^ (k + 1) / ((k + 1).factorial : ℝ)) =
        s ^ (k + 1) * ((-r ^ 2) ^ (k + 2) / ((k + 1).factorial : ℝ) * φ r) := by
      rw [mul_pow (-r ^ 2) s (k + 1), pow_succ (-r ^ 2) (k + 1)]; ring
    linarith

/-- **Distributional DJM recurrence for Example 4**: for `0 < r`, `m : ℕ`,
`t : ℝ`, and `φ : 𝓓((⊤ : Opens ℝ), ℝ)` with `tsupport (φ : ℝ → ℝ) ⊆ Set.Ioi 0`,
`ex4TermDist (m + 1) r t φ` equals the time integral over `0..t` of the weak breakage pairing
of `ex4TermDist m r s` against `weakBreakageTest2 φ`. -/
theorem ex4TermDist_recurrence {r : ℝ} (hr : 0 < r) (m : ℕ) (t : ℝ)
    {φ : 𝓓((⊤ : Opens ℝ), ℝ)} (hφ : tsupport (φ : ℝ → ℝ) ⊆ Set.Ioi 0) :
    ex4TermDist (m + 1) r t φ =
      ∫ s in (0 : ℝ)..t,
        (ex4DeltaCoeff m r s * weakBreakageTest2 φ r +
          ∫ u : ℝ, weakBreakageTest2 φ u * ex4RegTerm m r s u) := by
  rw [intervalIntegral.integral_congr fun s _ ↦ ex4_weak_step_eval m hr s hφ,
    ex4TermDist_eval (m + 1) hr t hφ]
  match m with
  | 0 =>
    dsimp only
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, ex4DeltaCoeff_apply,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    rw [intervalIntegral.integral_mul_const]; ring
  | k + 1 =>
    dsimp only
    rw [intervalIntegral.integral_mul_const, integral_pow_interval (k + 1) t, ex4DeltaCoeff_apply]
    have hfac2 : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k + 1).factorial : ℝ) := by
      rw [show k + 2 = (k + 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hcast2 : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
    rw [hcast2]
    have hdelta : (-r ^ 2 * t) ^ (k + 2) / ((k + 2).factorial : ℝ) * φ r =
        (t ^ (k + 2) / ((k : ℝ) + 2)) *
          ((-r ^ 2) ^ (k + 2) / ((k + 1).factorial : ℝ) * φ r) := by
      rw [mul_pow (-r ^ 2) t (k + 2), hfac2]
      have hne : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp
    have hreg : (t ^ (k + 2) / ((k : ℝ) + 2)) * (∫ u in (0 : ℝ)..r, φ u *
        (2 * r * ((k : ℝ) + 2) * ((-u ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ)))) =
        ∫ u in (0 : ℝ)..r, φ u *
          (2 * r * t * ((-u ^ 2 * t) ^ (k + 1) / ((k + 1).factorial : ℝ))) := by
      rw [← intervalIntegral_const_mul_pull (t ^ (k + 2) / ((k : ℝ) + 2))]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [mul_pow (-u ^ 2) t (k + 1), pow_succ' t (k + 1)]
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp
    have hpow : k + 1 + 1 = k + 2 := by omega
    rw [hpow, hdelta, ← hreg]; ring

private lemma ex4PartialSumDist_eval_succ (N : ℕ) {r : ℝ} (hr : 0 < r) (t : ℝ)
    {φ : 𝓓((⊤ : Opens ℝ), ℝ)} (hφ : tsupport (φ : ℝ → ℝ) ⊆ Set.Ioi 0) :
    ex4PartialSumDist (N + 1) r t φ =
      (∑ m ∈ Finset.range (N + 2), ex4DeltaCoeff m r t) * φ r +
        ∫ u in (0 : ℝ)..r, φ u *
          (2 * r * t * (∑ k ∈ Finset.range (N + 1), (-u ^ 2 * t) ^ k / (k.factorial : ℝ))) := by
  rw [ex4PartialSumDist_apply]
  simp_rw [ex4TermDist_eval _ hr t hφ]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  congr 1
  induction N with
  | zero => simp [Finset.sum_range_succ]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]; dsimp only
    rw [intervalIntegral_add_pull _ _ 0 r (by fun_prop) (by fun_prop)]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [Finset.sum_range_succ _ (N + 1)]; ring

private lemma locallyIntegrable_ex4RegDensity (r t : ℝ) :
    LocallyIntegrable (ex4RegDensity r t) volume := by
  have heq : ex4RegDensity r t =
      (Set.Ioo 0 r).indicator (fun u ↦ 2 * r * t * Real.exp (-u ^ 2 * t)) := by
    ext u; by_cases hu : 0 < u ∧ u < r <;> simp [ex4RegDensity_apply, hu]
  rw [heq]
  exact (by fun_prop : Continuous (fun u : ℝ ↦
    2 * r * t * Real.exp (-u ^ 2 * t))).locallyIntegrable.indicator measurableSet_Ioo

private lemma ex4Distribution_eval {r : ℝ} (hr : 0 < r) (t : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ex4Distribution r t φ =
      Real.exp (-r ^ 2 * t) * φ r +
        ∫ u in (0 : ℝ)..r, φ u * (2 * r * t * Real.exp (-u ^ 2 * t)) := by
  rw [ex4Distribution_apply,
    diracDeltaMeasureDistribution_apply _ r (locallyIntegrable_ex4RegDensity r t) φ,
    integral_mul_ex4RegDensity hr t φ]

/-- **Distributional convergence for Example 4**: for `0 < r`, `t : ℝ`, and
`φ : 𝓓((⊤ : Opens ℝ), ℝ)` with `tsupport (φ : ℝ → ℝ) ⊆ Set.Ioi 0`, the truncated DJM partial
sums `ex4PartialSumDist n r t φ` converge to `ex4Distribution r t φ` as `n → ∞`. -/
theorem tendsto_ex4PartialSumDist_apply {r : ℝ} (hr : 0 < r) (t : ℝ)
    {φ : 𝓓((⊤ : Opens ℝ), ℝ)} (hφ : tsupport (φ : ℝ → ℝ) ⊆ Set.Ioi 0) :
    Tendsto (fun n ↦ ex4PartialSumDist n r t φ) atTop (𝓝 (ex4Distribution r t φ)) := by
  rw [← tendsto_add_atTop_iff_nat 1, ex4Distribution_eval hr t φ]
  simp_rw [ex4PartialSumDist_eval_succ _ hr t hφ]
  have hdelta : Tendsto (fun N : ℕ ↦ (∑ m ∈ Finset.range (N + 2), ex4DeltaCoeff m r t) * φ r)
      atTop (𝓝 (Real.exp (-r ^ 2 * t) * φ r)) :=
    (((tendsto_add_atTop_iff_nat 2).mpr
      (hasSum_pow_div_factorial (-r ^ 2 * t)).tendsto_sum_nat).mul_const (φ r))
  let μ0r : Measure ℝ := volume.restrict (Set.Ioc 0 r)
  let F : ℕ → ℝ → ℝ := fun N u ↦ φ u *
    (2 * r * t * (∑ k ∈ Finset.range (N + 1), (-u ^ 2 * t) ^ k / (k.factorial : ℝ)))
  let Flim : ℝ → ℝ := fun u ↦ φ u * (2 * r * t * Real.exp (-u ^ 2 * t))
  let B : ℝ → ℝ := fun u ↦ |φ u| * (2 * r * |t| * Real.exp (r ^ 2 * |t|))
  have hF_bound : ∀ N : ℕ, ∀ᵐ u ∂μ0r, ‖F N u‖ ≤ B u := fun N ↦ by
    rw [ae_restrict_iff' measurableSet_Ioc]; refine Eventually.of_forall fun u hu ↦ ?_
    have hut : |-u ^ 2 * t| ≤ r ^ 2 * |t| := by
      rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg u)]
      exact mul_le_mul_of_nonneg_right (by nlinarith [hu.1, hu.2]) (abs_nonneg t)
    dsimp only [F, B]; rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * r), ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_exp_partialSum_le hut (N + 1)) (by positivity)
  have hF_lim : ∀ᵐ u ∂μ0r, Tendsto (fun N ↦ F N u) atTop (𝓝 (Flim u)) :=
    Eventually.of_forall fun u ↦
      (((tendsto_add_atTop_iff_nat 1).mpr
        (hasSum_pow_div_factorial (-u ^ 2 * t)).tendsto_sum_nat).const_mul (2 * r * t)).const_mul
        (φ u)
  have hint_lim : Tendsto (fun N ↦ ∫ u in (0 : ℝ)..r, F N u) atTop
      (𝓝 (∫ u in (0 : ℝ)..r, Flim u)) := by
    simp_rw [intervalIntegral.integral_of_le hr.le]
    exact tendsto_integral_of_dominated_convergence B
      (fun _ ↦ (φ.continuous.mul (by fun_prop)).aestronglyMeasurable)
      ((φ.continuous.norm.integrableOn_Ioc).mul_const _) hF_bound hF_lim
  exact hdelta.add hint_lim

private lemma measurable_ex4RegDensity (r t : ℝ) : Measurable (ex4RegDensity r t) := by
  change Measurable fun u : ℝ ↦
    if 0 < u ∧ u < r then 2 * r * t * Real.exp (-u ^ 2 * t) else 0
  exact Measurable.ite ((isOpen_lt continuous_const continuous_id).inter
    (isOpen_lt continuous_id continuous_const)).measurableSet (by fun_prop) measurable_const

private lemma ex4RegDensity_nonneg {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (u : ℝ) :
    0 ≤ ex4RegDensity r t u := by
  rw [ex4RegDensity_apply]; split_ifs with hu
  · positivity
  · exact le_rfl

private lemma ex4_time_deriv_ibp (r t : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (-r ^ 2 * Real.exp (-r ^ 2 * t)) * φ r +
      (∫ u in (0 : ℝ)..r, φ u * (2 * r * Real.exp (-u ^ 2 * t) * (1 - u ^ 2 * t))) =
      Real.exp (-r ^ 2 * t) * weakBreakageTest2 φ r +
        ∫ v in (0 : ℝ)..r, weakBreakageTest2 φ v * (2 * r * t * Real.exp (-v ^ 2 * t)) := by
  let P : ℝ → ℝ := fun v ↦ -2 * r * Real.exp (-v ^ 2 * t)
  let P' : ℝ → ℝ := fun v ↦ 2 * v * (2 * r * t * Real.exp (-v ^ 2 * t))
  have hP : ∀ v ∈ Set.uIcc 0 r, HasDerivAt P (P' v) v := fun v _ ↦ by
    convert (hasDerivAt_quad_neg_mul t v).exp.const_mul (-2 * r) using 1; dsimp only [P']; ring
  rw [integral_weakBreakageTest2_mul φ r (by fun_prop),
    integral_intervalIntegral_mul_deriv φ r hP (by dsimp only [P']; fun_prop),
    weakBreakageTest2_apply]
  have hcomb : -(∫ v in (0 : ℝ)..r, φ v * P v) -
      (∫ v in (0 : ℝ)..r, v ^ 2 * φ v * (2 * r * t * Real.exp (-v ^ 2 * t))) =
      ∫ u in (0 : ℝ)..r, φ u * (2 * r * Real.exp (-u ^ 2 * t) * (1 - u ^ 2 * t)) := by
    rw [← intervalIntegral.integral_neg,
      intervalIntegral_sub_pull _ _ 0 r (by dsimp only [P]; fun_prop) (by fun_prop)]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_; dsimp only [P]; ring
  dsimp only [P] at hcomb ⊢; linarith

/-- **Measure-valued weak PDE solution for Example 4**: for `0 < r`, `ex4Measure r` solves the
pure breakage equation with `B = binaryBreakageKernel`, `S(v) = v ^ 2`, and `μ_0 = δ_r` on
`[0, ∞)`. -/
theorem isWeakMeasureBreakageSol_ex4Measure {r : ℝ} (hr : 0 < r) :
    IsWeakMeasureBreakageSol binaryBreakageKernel (fun v ↦ v ^ 2) (Measure.dirac r)
      (ex4Measure r) := by
  rw [isWeakMeasureBreakageSol_iff]
  refine ⟨fun t _ ↦ ?_, ?_, fun φ _ t ht ↦ ?_⟩
  · exact diracDensityMeasure_Iic_zero (Real.exp (-r ^ 2 * t)) hr fun u hu ↦ by
      simp [ex4RegDensity_apply, not_lt.mpr hu]
  · rw [ex4Measure_apply, mul_zero, Real.exp_zero]
    have h0 : ex4RegDensity r 0 = 0 := by ext u; simp [ex4RegDensity_apply]
    rw [h0, diracDensityMeasure_one_zero]
  · have heq_pair : Set.EqOn
        (fun u ↦ u ^ 2 * ((∫ w in Set.Ioo 0 u, φ w * binaryBreakageKernel w u) - φ u) *
          ex4RegDensity r t u)
        ((Set.Ioo 0 r).indicator (fun u ↦ weakBreakageTest2 φ u *
          (2 * r * t * Real.exp (-u ^ 2 * t)))) (Set.Ioi 0) :=
      (eqOn_mul_ex4RegDensity
        (fun u ↦ u ^ 2 * ((∫ w in Set.Ioo 0 u, φ w * binaryBreakageKernel w u) - φ u)) r t).trans
        (fun u hu ↦ by
          dsimp only [Set.indicator]; split_ifs
          · rw [sq_mul_weakBreakage_binaryBreakageKernel_eq_weakBreakageTest2 φ hu]
          · rfl)
    have hh_cont : Continuous (fun u ↦ weakBreakageTest2 φ u *
        (2 * r * t * Real.exp (-u ^ 2 * t))) :=
      (continuous_weakBreakageTest2 φ).mul (by fun_prop)
    refine ⟨integrable_diracDensityMeasure _ r (measurable_ex4RegDensity r t)
      (locallyIntegrable_ex4RegDensity r t) φ,
      integrableOn_dirac_add_withDensity_Ioi hr (measurable_ex4RegDensity r t)
        (ex4RegDensity_nonneg hr ht) heq_pair hh_cont, ?_⟩
    let G : ℝ → ℝ := fun s ↦ Real.exp (-r ^ 2 * s) * φ r +
      ∫ u in (0 : ℝ)..r, φ u * (2 * r * s * Real.exp (-u ^ 2 * s))
    have hG_eq : Set.EqOn (fun s ↦ ∫ u, φ u ∂(ex4Measure r s)) G (Set.Ici 0) := fun s hs ↦ by
      dsimp only [G]
      rw [ex4Measure_apply, integral_diracDensityMeasure (Real.exp_pos _).le r
        (measurable_ex4RegDensity r s) (ex4RegDensity_nonneg hr hs)
        (locallyIntegrable_ex4RegDensity r s) φ, integral_mul_ex4RegDensity hr s φ]
    let C : ℝ := |t| + 1
    let bound : ℝ → ℝ := fun u ↦ |φ u| * (2 * r * Real.exp (r ^ 2 * C) * (1 + r ^ 2 * C))
    have hG_deriv := hasDerivAt_exp_dirac_plus_Ioo_integral (a := r ^ 2) (t := t) hr φ
      (F := fun s u ↦ φ u * (2 * r * s * Real.exp (-u ^ 2 * s)))
      (F' := fun s u ↦ φ u * (2 * r * Real.exp (-u ^ 2 * s) * (1 - u ^ 2 * s)))
      (bound := bound)
      (fun _ ↦ φ.continuous.mul (by fun_prop)) (φ.continuous.mul (by fun_prop))
      ((φ.continuous.norm.integrableOn_Ioc).mul_const _)
      (fun u hu s hs ↦ by
        have hs_abs : |s| ≤ C := abs_le_of_mem_Ioo_sub_add hs
        have hsq : u ^ 2 ≤ r ^ 2 := by nlinarith [hu.1, hu.2]
        have hus : -u ^ 2 * s ≤ r ^ 2 * C := by
          have h1 : -u ^ 2 * s ≤ |-u ^ 2 * s| := le_abs_self _
          rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg u)] at h1
          exact h1.trans ((mul_le_mul_of_nonneg_right hsq (abs_nonneg s)).trans
            (mul_le_mul_of_nonneg_left hs_abs (sq_nonneg r)))
        dsimp only [bound]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * r), abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hfac : |1 - u ^ 2 * s| ≤ 1 + r ^ 2 * C :=
          (abs_sub _ _).trans (by
            rw [abs_one, abs_mul, abs_of_nonneg (sq_nonneg u)]
            exact add_le_add le_rfl (mul_le_mul hsq hs_abs (abs_nonneg _) (sq_nonneg r)))
        exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hus) (by positivity))
          hfac (abs_nonneg _) (by positivity))
      (fun u s ↦ by
        have hlin : HasDerivAt (fun τ : ℝ ↦ 2 * r * τ) (2 * r) s := by
          simpa using (hasDerivAt_id' s).const_mul (2 * r)
        convert (hlin.mul (hasDerivAt_exp_neg_mul_const (u ^ 2) s)).const_mul (φ u) using 1
        ring)
    refine ((hG_deriv.hasDerivWithinAt).congr hG_eq (hG_eq ht)).congr_deriv ?_
    rw [ex4_time_deriv_ibp r t φ, ex4Measure_apply, diracDensityMeasure_def,
      setIntegral_dirac_add_withDensity_Ioi (Real.exp_pos _).le hr
        (measurable_ex4RegDensity r t) (ex4RegDensity_nonneg hr ht) heq_pair hh_cont,
      sq_mul_weakBreakage_binaryBreakageKernel_eq_weakBreakageTest2 φ hr]

/-- **First moment (volume conservation) for Example 4**: for `0 < r` and `0 ≤ t`,
`measureMoment 1 (ex4Measure r t) = r`. -/
theorem measureMoment_one_ex4Measure {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    measureMoment 1 (ex4Measure r t) = r := by
  have hint : IntegrableOn (fun u : ℝ ↦ u ^ 1 * ex4RegDensity r t u) (Set.Ioi 0) :=
    (integrableOn_Ioi_indicator_Ioo (by fun_prop) r).congr_fun
      (fun u hu ↦ (eqOn_mul_ex4RegDensity (fun u ↦ u ^ 1) r t hu).symm) measurableSet_Ioi
  rw [ex4Measure_apply, measureMoment_diracDensityMeasure 1 (Real.exp_pos _).le hr
    (measurable_ex4RegDensity r t) (fun u _ ↦ ex4RegDensity_nonneg hr ht u) hint,
    densityMoment_def, pow_one,
    setIntegral_congr_fun measurableSet_Ioi (eqOn_mul_ex4RegDensity (fun u ↦ u ^ 1) r t),
    setIntegral_Ioi_indicator_Ioo _ hr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ ↦ -r * Real.exp (-u ^ 2 * t))
      (f' := fun u : ℝ ↦ u ^ 1 * (2 * r * t * Real.exp (-u ^ 2 * t)))
      (fun u _ ↦ by convert (hasDerivAt_quad_neg_mul t u).exp.const_mul (-r) using 1; ring)
      ((by fun_prop : Continuous (fun u : ℝ ↦
        u ^ 1 * (2 * r * t * Real.exp (-u ^ 2 * t)))).intervalIntegrable 0 r)]
  simp only [zero_pow (Nat.succ_ne_zero 1), neg_zero, zero_mul, Real.exp_zero, mul_one,
    sub_neg_eq_add]
  ring

end Example4
end
end Papers.arxiv_2303_17265
