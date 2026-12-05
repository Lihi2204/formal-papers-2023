module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Laneve, "Quantum Signal Processing,
   Phase Extraction, and Proportional Sampling", arXiv:2303.11077,
   https://arxiv.org/abs/2303.11077. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11077.Jackson

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inductive Smoothing and Phase-Extraction Approximation Rates

This module formalizes Section 2 (`main.tex:242-286`) and Section 4 (`main.tex:472-565`) of
Lorenzo Laneve, *Quantum Signal Processing, Phase Extraction, and Proportional Sampling*
(`arXiv:2303.11077`):

1. **Dyadic B-spline construction (`dyadicSpline`) and inductive smoothing (`smoothedPhase`)**:
   Constructs `g_p` for every `p ≥ 1` and `0 < δ < π` matching Laneve's recursive rectangle-to-
   triangle smoothing (`main.tex:473-548`), with base case `φ_δ = g_1`.
2. **Claim (`smoothedPhase_claim`,
   `main.tex:473-480`)**: Proves `g_p ∈ C^p`, `2π`-periodicity, `g_p(x) = x / π` on
   `[-π + δ, π - δ]`, oddness, uniform bounds `|g_p(x)| ≤ 1`, even/odd splitting bounds
   `|evenPhasePart g_p x| ≤ 1 / 2` and `|oddPhasePart g_p x| ≤ 1 / 2` (`main.tex:285`), and
   the exact Lipschitz constant `K_p = (√2)^(p(p+1)) / δ^(p+1)` for `g_p^(p)`
   (`\label{eq:lipschitz-constant-recurrence-solution}`, `main.tex:547`).
3. **Theorem 3 (`theorem_phase_extraction_jackson_rate`, `main.tex:261-269`)**:
   Explicit `Õ(δ⁻¹ ε⁻¹/²)` Laurent polynomial approximation of `φ̄_δ` on `Circle`.
4. **Theorem 8 (`theorem_phase_extraction_jackson_rate_enhanced`, `main.tex:550-560`)**:
   Explicit `Õ(A_p (√2)^p δ⁻¹ ε⁻¹/(p+1))` Laurent polynomial approximation of `ḡ_p` on `Circle`.
-/

public section

namespace Papers.arxiv_2303_11077

open scoped Real
open MeasureTheory LaurentPolynomial

/-! ## Section 1: Triangle Density, Shifted Moving Average, and Dyadic B-Splines -/

/-- The normalized triangular density supported on `[0, 2δ]` with peak `1/δ` at `δ`,
integral `1`, and Lipschitz constant `1 / δ²`. -/
noncomputable def hatSpline (δ x : ℝ) : ℝ :=
  max 0 (1 - |x - δ| / δ) / δ

/-- The shifted box moving average `(M_h f)(x) = h⁻¹ ∫_0^h f(x - t) dt`. -/
noncomputable def avgShift (h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  h⁻¹ * ∫ t in (0 : ℝ)..h, f (x - t)

/-- Recursive dyadic B-spline `w_{k+1, δ}` supported on `[0, 2δ]` (where `k = p - 1`).
For `k = 0` (`p = 1`), `dyadicSpline 0 δ = hatSpline δ`; for `k + 1`,
`dyadicSpline (k + 1) δ = avgShift δ (dyadicSpline k (δ / 2))`. -/
noncomputable def dyadicSpline : ℕ → ℝ → ℝ → ℝ
  | 0, δ => hatSpline δ
  | k + 1, δ => avgShift δ (dyadicSpline k (δ / 2))

private lemma hatSpline_nonneg {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : 0 ≤ hatSpline δ x := by
  unfold hatSpline; positivity

private lemma hatSpline_eq_zero_of_nonpos {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : x ≤ 0) :
    hatSpline δ x = 0 := by
  unfold hatSpline
  have habs : |x - δ| = δ - x := by rw [abs_of_nonpos (by linarith)]; ring
  have hle : 1 - |x - δ| / δ ≤ 0 := by
    rw [habs, sub_nonpos, one_le_div hδ]; linarith
  rw [max_eq_left hle, zero_div]

private lemma hatSpline_eq_zero_of_ge {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : 2 * δ ≤ x) :
    hatSpline δ x = 0 := by
  unfold hatSpline
  have habs : |x - δ| = x - δ := abs_of_nonneg (by linarith)
  have hle : 1 - |x - δ| / δ ≤ 0 := by
    rw [habs, sub_nonpos, one_le_div hδ]; linarith
  rw [max_eq_left hle, zero_div]

private lemma hatSpline_symm (δ x : ℝ) : hatSpline δ (2 * δ - x) = hatSpline δ x := by
  unfold hatSpline
  have hsub : 2 * δ - x - δ = -(x - δ) := by ring
  rw [hsub, abs_neg]

private lemma hatSpline_continuous (δ : ℝ) : Continuous (hatSpline δ) := by
  unfold hatSpline; fun_prop

private lemma hatSpline_lipschitz {δ : ℝ} (hδ : 0 < δ) :
    LipschitzWith (1 / δ ^ 2).toNNReal (hatSpline δ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [Real.dist_eq, hatSpline, ← sub_div, abs_div, abs_of_pos hδ,
    Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ 1 / δ ^ 2)]
  have hmax : |max (0 : ℝ) (1 - |x - δ| / δ) - max 0 (1 - |y - δ| / δ)| ≤
      |(1 - |x - δ| / δ) - (1 - |y - δ| / δ)| := by
    rw [max_comm (0 : ℝ) (1 - |x - δ| / δ), max_comm (0 : ℝ) (1 - |y - δ| / δ)]
    exact abs_max_sub_max_le_abs _ _ (0 : ℝ)
  have hdiff : |(1 - |x - δ| / δ) - (1 - |y - δ| / δ)| ≤ |x - y| / δ := by
    have h1 : (1 - |x - δ| / δ) - (1 - |y - δ| / δ) = (|y - δ| - |x - δ|) / δ := by ring
    rw [h1, abs_div, abs_of_pos hδ]
    have htri : |(|y - δ| - |x - δ|)| ≤ |(y - δ) - (x - δ)| := abs_abs_sub_abs_le_abs_sub _ _
    have hxy : |(y - δ) - (x - δ)| = |x - y| := by
      have : (y - δ) - (x - δ) = -(x - y) := by ring
      rw [this, abs_neg]
    exact div_le_div_of_nonneg_right (hxy ▸ htri) hδ.le
  calc
    |max 0 (1 - |x - δ| / δ) - max 0 (1 - |y - δ| / δ)| / δ
      ≤ (|x - y| / δ) / δ := div_le_div_of_nonneg_right (le_trans hmax hdiff) hδ.le
    _ = 1 / δ ^ 2 * |x - y| := by ring

private lemma hatSpline_integral {δ : ℝ} (hδ : 0 < δ) :
    ∫ t in (0 : ℝ)..(2 * δ), hatSpline δ t = 1 := by
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hatSpline_continuous δ).intervalIntegrable 0 δ)
    ((hatSpline_continuous δ).intervalIntegrable δ (2 * δ))).symm
  rw [hsplit]
  have h1 : ∫ t in (0 : ℝ)..δ, hatSpline δ t = 1 / 2 := by
    have hcongr : Set.EqOn (hatSpline δ) (fun t ↦ t / δ ^ 2) (Set.uIcc 0 δ) := by
      intro t ht
      rw [Set.uIcc_of_le hδ.le] at ht
      unfold hatSpline
      have habs : |t - δ| = δ - t := by rw [abs_of_nonpos (by linarith [ht.2])]; ring
      have hnn : 0 ≤ 1 - |t - δ| / δ := by
        rw [habs, sub_nonneg, div_le_one hδ]; linarith [ht.1]
      rw [max_eq_right hnn, habs]
      field_simp [hδ.ne']
      ring
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) δ,
        HasDerivAt (fun x : ℝ ↦ x ^ 2 / (2 * δ ^ 2)) (t / δ ^ 2) t := by
      intro t _
      have h := ((hasDerivAt_pow 2 t).div_const (2 * δ ^ 2))
      convert h using 1
      field_simp [hδ.ne']
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_id.div_const (δ ^ 2)).intervalIntegrable _ _)]
    field_simp [hδ.ne']
    ring
  have h2 : ∫ t in δ..(2 * δ), hatSpline δ t = 1 / 2 := by
    have hcomp := intervalIntegral.integral_comp_sub_left (hatSpline δ) (2 * δ) (a := 0) (b := δ)
    have hsym : ∫ t in (0 : ℝ)..δ, hatSpline δ (2 * δ - t) = ∫ t in (0 : ℝ)..δ, hatSpline δ t :=
      intervalIntegral.integral_congr fun t _ ↦ hatSpline_symm δ t
    have ha : 2 * δ - δ = δ := by ring
    have hb : 2 * δ - 0 = 2 * δ := by ring
    rw [ha, hb] at hcomp
    linarith
  linarith

private lemma hatSpline_monoOn {δ : ℝ} (hδ : 0 < δ) :
    MonotoneOn (hatSpline δ) (Set.Icc 0 δ) := by
  intro x hx y hy hxy
  have hval : ∀ t ∈ Set.Icc (0 : ℝ) δ, hatSpline δ t = t / δ ^ 2 := by
    intro t ht
    unfold hatSpline
    have habs : |t - δ| = δ - t := by rw [abs_of_nonpos (by linarith [ht.2])]; ring
    have hnn : 0 ≤ 1 - |t - δ| / δ := by
      rw [habs, sub_nonneg, div_le_one hδ]; linarith [ht.1]
    rw [max_eq_right hnn, habs]; field_simp [hδ.ne']; ring
  rw [hval x hx, hval y hy]
  exact div_le_div_of_nonneg_right hxy (by positivity)

private lemma avgShift_eq_sub_integral {h : ℝ} {f : ℝ → ℝ} (x : ℝ) :
    avgShift h f x = h⁻¹ * ∫ u in (x - h)..x, f u := by
  unfold avgShift
  congr 1
  have hcomp := intervalIntegral.integral_comp_sub_left f x (a := 0) (b := h)
  simp only [sub_zero] at hcomp
  exact hcomp

private lemma hasDerivAt_avgShift {h : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (avgShift h f) (h⁻¹ * (f x - f (x - h))) x := by
  have heq : avgShift h f = fun y ↦ h⁻¹ * ((∫ u in (0 : ℝ)..y, f u) -
      (∫ u in (0 : ℝ)..(y - h), f u)) := by
    ext y
    rw [avgShift_eq_sub_integral]
    congr 1
    exact (intervalIntegral.integral_interval_sub_left (μ := volume)
      (hf.intervalIntegrable 0 y) (hf.intervalIntegrable 0 (y - h))).symm
  rw [heq]
  have hd1 : HasDerivAt (fun y : ℝ ↦ ∫ u in (0 : ℝ)..y, f u) (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 x)
      (hf.stronglyMeasurableAtFilter volume (nhds x)) hf.continuousAt
  have hd2_base : HasDerivAt (fun y : ℝ ↦ ∫ u in (0 : ℝ)..y, f u) (f (x - h)) (x - h) :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 (x - h))
      (hf.stronglyMeasurableAtFilter volume (nhds (x - h))) hf.continuousAt
  have hd2 : HasDerivAt (fun y : ℝ ↦ ∫ u in (0 : ℝ)..(y - h), f u) (f (x - h)) x := by
    have hcomp := hd2_base.comp x ((hasDerivAt_id x).sub_const h)
    simpa [Function.comp_def] using hcomp
  exact (hd1.sub hd2).const_mul h⁻¹

private lemma deriv_avgShift {h : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    deriv (avgShift h f) = fun x ↦ h⁻¹ * (f x - f (x - h)) := by
  ext x
  exact (hasDerivAt_avgShift hf x).deriv

private lemma contDiff_avgShift {n : ℕ} {h : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ (n + 1 : ℕ) (avgShift h f) := by
  rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_avgShift hf.continuous x).differentiableAt, ?_, ?_⟩
  · simp
  · rw [deriv_avgShift hf.continuous]
    have hshift : ContDiff ℝ n (fun x : ℝ ↦ f (x - h)) :=
      hf.comp (contDiff_id.sub contDiff_const)
    exact contDiff_const.mul (hf.sub hshift)

private lemma avgShift_integral_eq_one {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ}
    (hf : Continuous f)
    (h0 : ∀ t, t ≤ 0 → f t = 0) (h1 : ∀ t, h ≤ t → f t = 0)
    (hint : ∫ t in (0 : ℝ)..h, f t = 1) :
    ∫ x in (0 : ℝ)..(2 * h), avgShift h f x = 1 := by
  let F : ℝ → ℝ := fun y ↦ ∫ u in (0 : ℝ)..y, f u
  have hF_cont : Continuous F :=
    intervalIntegral.continuous_primitive (fun a b ↦ hf.intervalIntegrable a b) 0
  have hF_nonpos : ∀ y, y ≤ 0 → F y = 0 := by
    intro y hy
    change ∫ u in (0 : ℝ)..y, f u = 0
    rw [intervalIntegral.integral_symm]
    have hz : ∫ u in y..(0 : ℝ), f u = ∫ _u in y..(0 : ℝ), (0 : ℝ) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [Set.uIcc_of_le hy] at hu; exact h0 u hu.2
    rw [hz, intervalIntegral.integral_zero, neg_zero]
  have hF_ge : ∀ y, h ≤ y → F y = 1 := by
    intro y hy
    change ∫ u in (0 : ℝ)..y, f u = 1
    rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.intervalIntegrable 0 h) (hf.intervalIntegrable h y), hint]
    have hz : ∫ u in h..y, f u = ∫ _u in h..y, (0 : ℝ) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [Set.uIcc_of_le hy] at hu; exact h1 u hu.1
    rw [hz, intervalIntegral.integral_zero, add_zero]
  have hrew : ∀ x : ℝ, avgShift h f x = h⁻¹ * (F x - F (x - h)) := by
    intro x
    rw [avgShift_eq_sub_integral]
    congr 1
    exact (intervalIntegral.integral_interval_sub_left (μ := volume)
      (hf.intervalIntegrable 0 x) (hf.intervalIntegrable 0 (x - h))).symm
  have hF_shift_int : IntervalIntegrable (fun x : ℝ ↦ F (x - h)) volume 0 (2 * h) :=
    (hF_cont.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr fun x _ ↦ hrew x, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (μ := volume) (hF_cont.intervalIntegrable _ _) hF_shift_int]
  have hshift : ∫ x in (0 : ℝ)..(2 * h), F (x - h) = ∫ u in (-h)..h, F u := by
    have hc := intervalIntegral.integral_comp_sub_right F h (a := 0) (b := 2 * h)
    have ha : (0 : ℝ) - h = -h := by ring
    have hb : 2 * h - h = h := by ring
    rwa [ha, hb] at hc
  rw [hshift]
  have hsplit1 : ∫ x in (0 : ℝ)..(2 * h), F x =
      (∫ x in (0 : ℝ)..h, F x) + (∫ x in h..(2 * h), F x) :=
    (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hF_cont.intervalIntegrable 0 h) (hF_cont.intervalIntegrable h (2 * h))).symm
  have hsplit2 : ∫ u in (-h)..h, F u =
      (∫ u in (-h)..(0 : ℝ), F u) + (∫ u in (0 : ℝ)..h, F u) :=
    (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hF_cont.intervalIntegrable (-h) 0) (hF_cont.intervalIntegrable 0 h)).symm
  have hleft0 : ∫ u in (-h)..(0 : ℝ), F u = 0 := by
    have hz : ∫ u in (-h)..(0 : ℝ), F u = ∫ _u in (-h)..(0 : ℝ), (0 : ℝ) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hu; exact hF_nonpos u hu.2
    rw [hz, intervalIntegral.integral_zero]
  have hright1 : ∫ x in h..(2 * h), F x = h := by
    have h1eq : ∫ x in h..(2 * h), F x = ∫ _x in h..(2 * h), (1 : ℝ) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hx; exact hF_ge x hx.1
    rw [h1eq, intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
  rw [hsplit1, hsplit2, hleft0, hright1]
  have hcancel : ((∫ x in (0 : ℝ)..h, F x) + h) - (0 + ∫ u in (0 : ℝ)..h, F u) = h := by ring
  rw [hcancel, inv_mul_cancel₀ hh.ne']

private lemma lipschitzWith_const_mul_real {L : NNReal} {f : ℝ → ℝ} (c : ℝ)
    (hf : LipschitzWith L f) :
    LipschitzWith (|c|.toNNReal * L) (fun x ↦ c * f x) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [Real.dist_eq, NNReal.coe_mul, Real.coe_toNNReal _ (abs_nonneg c), ← mul_sub, abs_mul]
  have hd := hf.dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq] at hd
  calc
    |c| * |f x - f y| ≤ |c| * ((L : ℝ) * |x - y|) := mul_le_mul_of_nonneg_left hd (abs_nonneg c)
    _ = |c| * (L : ℝ) * |x - y| := by ring

private lemma iteratedDeriv_comp_add_const (n : ℕ) (f : ℝ → ℝ) (c : ℝ) :
    ∀ x : ℝ, iteratedDeriv n (fun y ↦ f (y + c)) x = iteratedDeriv n f (x + c) := by
  induction n with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun y ↦ f (y + c)) = fun y ↦ iteratedDeriv n f (y + c) :=
      funext ih
    rw [hfun]
    exact deriv_comp_add_const (iteratedDeriv n f) c x

private lemma iteratedDeriv_comp_sub_const (n : ℕ) (f : ℝ → ℝ) (c x : ℝ) :
    iteratedDeriv n (fun y ↦ f (y - c)) x = iteratedDeriv n f (x - c) := by
  simpa [sub_eq_add_neg] using iteratedDeriv_comp_add_const n f (-c) x

/-- Three-line disjoint-support Lipschitz lemma: if `F` is `L`-Lipschitz and vanishes outside
`(0, h)`, then `x ↦ F x - F (x - h)` is also `L`-Lipschitz. -/
private lemma lipschitzWith_sub_shift_disjoint {h : ℝ} {L : NNReal} {F : ℝ → ℝ}
    (hF : LipschitzWith L F) (h0 : ∀ t, t ≤ 0 → F t = 0) (h1 : ∀ t, h ≤ t → F t = 0) :
    LipschitzWith L (fun x ↦ F x - F (x - h)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  have hle : ∀ x y : ℝ, x ≤ y → |(F x - F (x - h)) - (F y - F (y - h))| ≤ (L : ℝ) * (y - x) := by
    intro x y hxy
    by_cases hyh : y ≤ h
    · have hx0 : F (x - h) = 0 := h0 (x - h) (by linarith)
      have hy0 : F (y - h) = 0 := h0 (y - h) (by linarith)
      rw [hx0, hy0, sub_zero, sub_zero]
      have hd := hF.dist_le_mul x y
      rw [Real.dist_eq, Real.dist_eq, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)] at hd
      exact hd
    · by_cases hxh : h ≤ x
      · have hx1 : F x = 0 := h1 x hxh
        have hy1 : F y = 0 := h1 y (by linarith)
        rw [hx1, hy1, zero_sub, zero_sub, neg_sub_neg]
        have hd := hF.dist_le_mul (y - h) (x - h)
        rw [Real.dist_eq, Real.dist_eq] at hd
        have hsub : (y - h) - (x - h) = y - x := by ring
        rw [hsub, abs_of_nonneg (sub_nonneg.mpr hxy)] at hd
        exact hd
      · have hx0 : F (x - h) = 0 := h0 (x - h) (by linarith)
        have hy1 : F y = 0 := h1 y (by linarith)
        have hFh : F h = 0 := h1 h le_rfl
        have hF0 : F 0 = 0 := h0 0 le_rfl
        rw [hx0, hy1, sub_zero, zero_sub, sub_neg_eq_add]
        have h1' : |F x| ≤ (L : ℝ) * (h - x) := by
          have hd := hF.dist_le_mul x h
          rw [Real.dist_eq, Real.dist_eq, hFh, sub_zero, abs_sub_comm x h,
            abs_of_nonneg (by linarith : 0 ≤ h - x)] at hd
          exact hd
        have h2' : |F (y - h)| ≤ (L : ℝ) * (y - h) := by
          have hd := hF.dist_le_mul (y - h) 0
          rw [Real.dist_eq, Real.dist_eq, hF0, sub_zero, sub_zero,
            abs_of_nonneg (by linarith : 0 ≤ y - h)] at hd
          exact hd
        calc
          |F x + F (y - h)| ≤ |F x| + |F (y - h)| := abs_add_le _ _
          _ ≤ (L : ℝ) * (h - x) + (L : ℝ) * (y - h) := add_le_add h1' h2'
          _ = (L : ℝ) * (y - x) := by ring
  intro x y
  simp only [Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hle x y hxy
  · rw [abs_sub_comm (F x - F (x - h)) (F y - F (y - h)), abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hle y x hyx

private lemma iteratedDeriv_zero_fun (n : ℕ) :
    ∀ x : ℝ, iteratedDeriv n (fun _ : ℝ ↦ (0 : ℝ)) x = 0 := by
  induction n with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    rw [iteratedDeriv_succ]
    have h0 : iteratedDeriv n (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := funext ih
    rw [h0]
    exact deriv_const x 0

private lemma iteratedDeriv_eq_zero_of_eq_zero_nhds {n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ∀ᶠ y in nhds x, f y = 0) : iteratedDeriv n f x = 0 := by
  rw [Filter.EventuallyEq.iteratedDeriv_eq n hf]
  exact iteratedDeriv_zero_fun n x

/-- Combined induction proving all analytic properties of `dyadicSpline k δ` for every `k : ℕ`
and `δ > 0`. -/
private lemma dyadicSpline_props (k : ℕ) :
    ∀ {δ : ℝ}, 0 < δ →
      (∀ x, 0 ≤ dyadicSpline k δ x) ∧
      (∀ x, x ≤ 0 → dyadicSpline k δ x = 0) ∧
      (∀ x, 2 * δ ≤ x → dyadicSpline k δ x = 0) ∧
      (∀ x, dyadicSpline k δ (2 * δ - x) = dyadicSpline k δ x) ∧
      (∫ t in (0 : ℝ)..(2 * δ), dyadicSpline k δ t = 1) ∧
      ContDiff ℝ k (dyadicSpline k δ) ∧
      MonotoneOn (dyadicSpline k δ) (Set.Icc 0 δ) ∧
      LipschitzWith ((2 : ℝ) ^ (k * (k + 3) / 2) / δ ^ (k + 2)).toNNReal
        (iteratedDeriv k (dyadicSpline k δ)) := by
  induction k with
  | zero =>
    intro δ hδ
    refine ⟨hatSpline_nonneg hδ, fun _ ↦ hatSpline_eq_zero_of_nonpos hδ,
      fun _ ↦ hatSpline_eq_zero_of_ge hδ,
      hatSpline_symm δ, hatSpline_integral hδ,
      contDiff_zero.mpr (hatSpline_continuous δ), hatSpline_monoOn hδ, ?_⟩
    simp only [iteratedDeriv_zero, zero_mul, Nat.zero_div, pow_zero, zero_add]
    exact hatSpline_lipschitz hδ
  | succ k ih =>
    intro δ hδ
    have hδ2 : 0 < δ / 2 := half_pos hδ
    rcases ih hδ2 with ⟨hnn, h0, h2, hsym, hint, hcd, _hmono, hlip⟩
    have h2_eq : 2 * (δ / 2) = δ := by ring
    rw [h2_eq] at h2 hsym hint
    have hcont : Continuous (dyadicSpline k (δ / 2)) := hcd.continuous
    have hnn' : ∀ x, 0 ≤ dyadicSpline (k + 1) δ x := by
      intro x
      change 0 ≤ δ⁻¹ * ∫ t in (0 : ℝ)..δ, dyadicSpline k (δ / 2) (x - t)
      exact mul_nonneg (inv_nonneg.mpr hδ.le)
        (intervalIntegral.integral_nonneg hδ.le fun t _ ↦ hnn (x - t))
    have h0' : ∀ x, x ≤ 0 → dyadicSpline (k + 1) δ x = 0 := by
      intro x hx
      change δ⁻¹ * ∫ t in (0 : ℝ)..δ, dyadicSpline k (δ / 2) (x - t) = 0
      have hz : ∫ t in (0 : ℝ)..δ, dyadicSpline k (δ / 2) (x - t) =
          ∫ _t in (0 : ℝ)..δ, (0 : ℝ) :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_le hδ.le] at ht; exact h0 (x - t) (by linarith [ht.1])
      rw [hz, intervalIntegral.integral_zero, mul_zero]
    have h2' : ∀ x, 2 * δ ≤ x → dyadicSpline (k + 1) δ x = 0 := by
      intro x hx
      change δ⁻¹ * ∫ t in (0 : ℝ)..δ, dyadicSpline k (δ / 2) (x - t) = 0
      have hz : ∫ t in (0 : ℝ)..δ, dyadicSpline k (δ / 2) (x - t) =
          ∫ _t in (0 : ℝ)..δ, (0 : ℝ) :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_le hδ.le] at ht; exact h2 (x - t) (by linarith [ht.2])
      rw [hz, intervalIntegral.integral_zero, mul_zero]
    have hsym' : ∀ x, dyadicSpline (k + 1) δ (2 * δ - x) = dyadicSpline (k + 1) δ x := by
      intro x
      change δ⁻¹ * ∫ t in (0 : ℝ)..δ, dyadicSpline k (δ / 2) (2 * δ - x - t) =
        δ⁻¹ * ∫ t in (0 : ℝ)..δ, dyadicSpline k (δ / 2) (x - t)
      congr 1
      have hcongr : ∀ t : ℝ, dyadicSpline k (δ / 2) (2 * δ - x - t) =
          dyadicSpline k (δ / 2) (x - (δ - t)) := by
        intro t
        rw [← hsym (2 * δ - x - t)]
        congr 1; ring
      rw [intervalIntegral.integral_congr fun t _ ↦ hcongr t]
      have hc := intervalIntegral.integral_comp_sub_left
        (fun s ↦ dyadicSpline k (δ / 2) (x - s)) δ (a := 0) (b := δ)
      simpa using hc
    have hint' : ∫ t in (0 : ℝ)..(2 * δ), dyadicSpline (k + 1) δ t = 1 :=
      avgShift_integral_eq_one hδ hcont h0 h2 hint
    have hcd' : ContDiff ℝ (k + 1 : ℕ) (dyadicSpline (k + 1) δ) := contDiff_avgShift hcd
    have hmono' : MonotoneOn (dyadicSpline (k + 1) δ) (Set.Icc 0 δ) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 δ) hcd'.continuous.continuousOn
        (hcd'.differentiable (by simp)).differentiableOn fun x hx ↦ ?_
      rw [interior_Icc] at hx
      change 0 ≤ deriv (avgShift δ (dyadicSpline k (δ / 2))) x
      rw [deriv_avgShift hcont]
      dsimp only
      have hx0 : dyadicSpline k (δ / 2) (x - δ) = 0 := h0 (x - δ) (by linarith [hx.2])
      rw [hx0, sub_zero]
      exact mul_nonneg (inv_nonneg.mpr hδ.le) (hnn x)
    -- Compute iteratedDeriv (k + 1) (dyadicSpline (k + 1) δ)
    have hiter : iteratedDeriv (k + 1) (dyadicSpline (k + 1) δ) =
        fun x ↦ δ⁻¹ * (iteratedDeriv k (dyadicSpline k (δ / 2)) x -
          iteratedDeriv k (dyadicSpline k (δ / 2)) (x - δ)) := by
      ext x
      rw [iteratedDeriv_succ']
      change iteratedDeriv k (deriv (avgShift δ (dyadicSpline k (δ / 2)))) x = _
      rw [deriv_avgShift hcont]
      have hcd_shift : ContDiff ℝ k (fun y ↦ dyadicSpline k (δ / 2) (y - δ)) :=
        hcd.comp (contDiff_id.sub contDiff_const)
      have hmul : iteratedDeriv k (fun y ↦ δ⁻¹ * (dyadicSpline k (δ / 2) y -
          dyadicSpline k (δ / 2) (y - δ))) x =
          δ⁻¹ * iteratedDeriv k (fun y ↦ dyadicSpline k (δ / 2) y -
            dyadicSpline k (δ / 2) (y - δ)) x := by
        have hsm := iteratedDeriv_const_smul_field (n := k) (c := δ⁻¹)
          (f := fun y ↦ dyadicSpline k (δ / 2) y - dyadicSpline k (δ / 2) (y - δ)) (x := x)
        exact hsm
      rw [hmul]
      congr 1
      have hsub : iteratedDeriv k (fun y ↦ dyadicSpline k (δ / 2) y -
          dyadicSpline k (δ / 2) (y - δ)) x =
          iteratedDeriv k (dyadicSpline k (δ / 2)) x -
          iteratedDeriv k (fun y ↦ dyadicSpline k (δ / 2) (y - δ)) x :=
        iteratedDeriv_sub (hcd.contDiffAt.of_le le_rfl) (hcd_shift.contDiffAt.of_le le_rfl)
      rw [hsub]
      congr 1
      exact iteratedDeriv_comp_sub_const k (dyadicSpline k (δ / 2)) δ x
    -- Vanishing of iteratedDeriv k (dyadicSpline k (δ/2)) outside (0, δ)
    have hF0 : ∀ t, t ≤ 0 → iteratedDeriv k (dyadicSpline k (δ / 2)) t = 0 := by
      intro t ht
      by_cases hlt : t < 0
      · exact iteratedDeriv_eq_zero_of_eq_zero_nhds
          (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun y hy ↦ h0 y (le_of_lt hy))
      · have hteq : t = 0 := le_antisymm ht (not_lt.mp hlt)
        rw [hteq]
        have hcontF : Continuous (iteratedDeriv k (dyadicSpline k (δ / 2))) := hlip.continuous
        have htend : Filter.Tendsto (iteratedDeriv k (dyadicSpline k (δ / 2)))
            (nhdsWithin 0 (Set.Iio 0)) (nhds (iteratedDeriv k (dyadicSpline k (δ / 2)) 0)) :=
          hcontF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have htend0 : Filter.Tendsto (iteratedDeriv k (dyadicSpline k (δ / 2)))
            (nhdsWithin 0 (Set.Iio 0)) (nhds 0) :=
          tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦
            (iteratedDeriv_eq_zero_of_eq_zero_nhds
              (Filter.eventually_of_mem (Iio_mem_nhds hy) fun z hz ↦ h0 z hz.le)).symm)
        have : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Iio 0)) := nhdsLT_neBot 0
        exact tendsto_nhds_unique htend htend0
    have hF1 : ∀ t, δ ≤ t → iteratedDeriv k (dyadicSpline k (δ / 2)) t = 0 := by
      intro t ht
      by_cases hgt : δ < t
      · exact iteratedDeriv_eq_zero_of_eq_zero_nhds
          (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun y hy ↦ h2 y hy.le)
      · have hteq : t = δ := le_antisymm (not_lt.mp hgt) ht
        rw [hteq]
        have hcontF : Continuous (iteratedDeriv k (dyadicSpline k (δ / 2))) := hlip.continuous
        have htend : Filter.Tendsto (iteratedDeriv k (dyadicSpline k (δ / 2)))
            (nhdsWithin δ (Set.Ioi δ)) (nhds (iteratedDeriv k (dyadicSpline k (δ / 2)) δ)) :=
          hcontF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have htend0 : Filter.Tendsto (iteratedDeriv k (dyadicSpline k (δ / 2)))
            (nhdsWithin δ (Set.Ioi δ)) (nhds 0) :=
          tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦
            (iteratedDeriv_eq_zero_of_eq_zero_nhds
              (Filter.eventually_of_mem (Ioi_mem_nhds hy) fun z hz ↦ h2 z hz.le)).symm)
        have : Filter.NeBot (nhdsWithin δ (Set.Ioi δ)) := nhdsGT_neBot δ
        exact tendsto_nhds_unique htend htend0
    have hlip_sub := lipschitzWith_sub_shift_disjoint hlip hF0 hF1
    have hlip_scaled := lipschitzWith_const_mul_real δ⁻¹ hlip_sub
    have hconst_eq : |δ⁻¹|.toNNReal *
        ((2 : ℝ) ^ (k * (k + 3) / 2) / (δ / 2) ^ (k + 2)).toNNReal =
        ((2 : ℝ) ^ ((k + 1) * (k + 1 + 3) / 2) / δ ^ (k + 1 + 2)).toNNReal := by
      rw [← Real.toNNReal_mul (abs_nonneg _)]
      congr 1
      rw [abs_of_pos (inv_pos.mpr hδ)]
      have hexp : (k + 1) * (k + 1 + 3) / 2 = k * (k + 3) / 2 + (k + 2) := by
        have h2div : 2 ∣ k * (k + 3) := by
          rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · exact ⟨m * (m + m + 3), by ring⟩
          · exact ⟨(2 * m + 1) * (m + 2), by ring⟩
        have hprod : (k + 1) * (k + 1 + 3) = k * (k + 3) + 2 * (k + 2) := by ring
        omega
      rw [hexp, pow_add, div_pow]
      field_simp [hδ.ne']
      ring
    have hlip' : LipschitzWith
        ((2 : ℝ) ^ ((k + 1) * (k + 1 + 3) / 2) / δ ^ (k + 1 + 2)).toNNReal
        (iteratedDeriv (k + 1) (dyadicSpline (k + 1) δ)) := by
      rw [hiter, ← hconst_eq]
      exact hlip_scaled
    exact ⟨hnn', h0', h2', hsym', hint', hcd', hmono', hlip'⟩

/-! ## Section 2: Periodic Smoothed Phase Function `g_p` and Claim (`main.tex:473-480`) -/

/-- Periodic derivative `g_p'(x) = 1/π - 2 * w_{p, δ}(x mod 2π - (π - δ))` (`main.tex:494-508`). -/
noncomputable def smoothedPhaseDeriv (p : ℕ) (δ x : ℝ) : ℝ :=
  1 / Real.pi - 2 * dyadicSpline (p - 1) δ
    ((x - 2 * Real.pi * (⌊x / (2 * Real.pi)⌋ : ℝ)) - (Real.pi - δ))

/-- The `p`-th inductively smoothed phase-extraction function
`g_p(x) = ∫_0^x g_p'(t) dt` (`main.tex:473-498`). For `p = 1`, `g_1 = φ_δ`. -/
noncomputable def smoothedPhase (p : ℕ) (δ x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, smoothedPhaseDeriv p δ t

/-- The `C^1` phase approximation function `φ_δ = g_1` of Section 2 (`main.tex:242-280`). -/
noncomputable def phaseApprox (δ : ℝ) : ℝ → ℝ :=
  smoothedPhase 1 δ

/-- The lifted function `ḡ_p : U(1) → ℝ` on `Circle` satisfying `ḡ_p(e^{ix}) = g_p(x)`
(`main.tex:265, 554`). -/
noncomputable def smoothedPhaseCircle (p : ℕ) (δ : ℝ) (z : Circle) : ℝ :=
  smoothedPhase p δ (Complex.arg (z : ℂ))

/-- The lifted function `φ̄_δ : U(1) → ℝ` on `Circle` (`main.tex:265`). -/
noncomputable def phaseApproxCircle (δ : ℝ) : Circle → ℝ :=
  smoothedPhaseCircle 1 δ

/-- Exact Lipschitz constant `K_p = (√2)^(p(p+1)) / δ^(p+1)` for `g_p^(p)`
(`\label{eq:lipschitz-constant-recurrence-solution}`, `main.tex:547`). -/
noncomputable def smoothedPhaseLipConst (p : ℕ) (δ : ℝ) : ℝ :=
  (Real.sqrt 2) ^ (p * (p + 1)) / δ ^ (p + 1)

theorem smoothedPhaseLipConst_eq_two_pow (p : ℕ) (δ : ℝ) :
    smoothedPhaseLipConst p δ = (2 : ℝ) ^ (p * (p + 1) / 2) / δ ^ (p + 1) := by
  unfold smoothedPhaseLipConst
  congr 1
  have h2div : 2 ∣ p * (p + 1) := (Nat.even_mul_succ_self p).two_dvd
  rcases h2div with ⟨m, hm⟩
  have hdiv : p * (p + 1) / 2 = m := by omega
  rw [hdiv, hm, pow_mul, Real.sq_sqrt (by norm_num)]

private lemma smoothedPhaseDeriv_periodic (p : ℕ) (δ : ℝ) :
    Function.Periodic (smoothedPhaseDeriv p δ) (2 * Real.pi) := by
  intro x
  unfold smoothedPhaseDeriv
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hdiv : (x + 2 * Real.pi) / (2 * Real.pi) = x / (2 * Real.pi) + 1 := by
    field_simp [h2pi]
  rw [hdiv, Int.floor_add_one]
  push_cast
  congr 3
  ring

private lemma smoothedPhaseDeriv_eq_on_Ico {p : ℕ} {δ : ℝ} {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 2 * Real.pi) :
    smoothedPhaseDeriv p δ x = 1 / Real.pi - 2 * dyadicSpline (p - 1) δ (x - (Real.pi - δ)) := by
  unfold smoothedPhaseDeriv
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hfl : ⌊x / (2 * Real.pi)⌋ = 0 := by
    rw [Int.floor_eq_iff]
    refine ⟨?_, ?_⟩
    · simp only [Int.cast_zero]; positivity
    · simp only [Int.cast_zero, zero_add]; exact (div_lt_one h2pi).mpr hx1
  rw [hfl]
  simp

private lemma smoothedPhaseDeriv_eq_const_on_central {p : ℕ} {δ : ℝ} (hδ0 : 0 < δ)
    (hδpi : δ < Real.pi) {x : ℝ} (hx1 : -Real.pi + δ ≤ x) (hx2 : x ≤ Real.pi - δ) :
    smoothedPhaseDeriv p δ x = 1 / Real.pi := by
  rcases dyadicSpline_props (p - 1) hδ0 with ⟨_, h0, h2, _, _, _, _, _⟩
  by_cases hnn : 0 ≤ x
  · rw [smoothedPhaseDeriv_eq_on_Ico hnn (by linarith)]
    rw [h0 (x - (Real.pi - δ)) (by linarith)]
    ring
  · have hpos : 0 ≤ x + 2 * Real.pi := by linarith
    have hlt : x + 2 * Real.pi < 2 * Real.pi := by linarith
    rw [← smoothedPhaseDeriv_periodic p δ x, smoothedPhaseDeriv_eq_on_Ico hpos hlt]
    rw [h2 ((x + 2 * Real.pi) - (Real.pi - δ)) (by linarith)]
    ring

private lemma exists_shift_mem_Ico_two_pi (x : ℝ) :
    ∃ (m : ℤ) (y : ℝ), y = x - 2 * Real.pi * (m : ℝ) ∧ 0 ≤ y ∧ y < 2 * Real.pi := by
  let m : ℤ := ⌊x / (2 * Real.pi)⌋
  let y : ℝ := x - 2 * Real.pi * (m : ℝ)
  have h2pi : 0 < 2 * Real.pi := by positivity
  refine ⟨m, y, rfl, ?_, ?_⟩
  · have := Int.floor_le (x / (2 * Real.pi))
    have hmul := mul_le_mul_of_nonneg_left this h2pi.le
    rw [mul_div_cancel₀ _ h2pi.ne'] at hmul; linarith
  · have := Int.lt_floor_add_one (x / (2 * Real.pi))
    have hmul := mul_lt_mul_of_pos_left this h2pi
    rw [mul_div_cancel₀ _ h2pi.ne'] at hmul; linarith

private lemma smoothedPhaseDeriv_contDiff {p : ℕ} {δ : ℝ} (hδ0 : 0 < δ)
    (hδpi : δ < Real.pi) : ContDiff ℝ (p - 1 : ℕ) (smoothedPhaseDeriv p δ) := by
  rcases dyadicSpline_props (p - 1) hδ0 with ⟨_, _, _, _, _, hcd, _, _⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases exists_shift_mem_Ico_two_pi x with ⟨m, y, hy_def, hy0, hy1⟩
  -- Shift invariance: smoothedPhaseDeriv p δ (t) = smoothedPhaseDeriv p δ (t - 2π m)
  have hper_m : ∀ t : ℝ, smoothedPhaseDeriv p δ t =
      smoothedPhaseDeriv p δ (t - 2 * Real.pi * (m : ℝ)) := by
    intro t
    have h := (smoothedPhaseDeriv_periodic p δ).int_mul m (t - 2 * Real.pi * (m : ℝ))
    have heq : t - 2 * Real.pi * (m : ℝ) + (m : ℝ) * (2 * Real.pi) = t := by ring
    rw [heq] at h
    exact h
  by_cases hy_pos : 0 < y
  · -- Near x, t - 2πm stays in (0, 2π), where g_p' = 1/π - 2 * dyadicSpline
    have hopen : Set.Ioo (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (m : ℝ) + 2 * Real.pi) ∈ nhds x :=
      Ioo_mem_nhds (by linarith) (by linarith)
    have hev : smoothedPhaseDeriv p δ =ᶠ[nhds x]
        fun t ↦ 1 / Real.pi - 2 * dyadicSpline (p - 1) δ
          ((t - 2 * Real.pi * (m : ℝ)) - (Real.pi - δ)) := by
      filter_upwards [hopen] with t ht
      rw [hper_m t, smoothedPhaseDeriv_eq_on_Ico (by linarith [ht.1]) (by linarith [ht.2])]
    have hcd_loc : ContDiffAt ℝ (p - 1 : ℕ)
        (fun t : ℝ ↦ 1 / Real.pi - 2 * dyadicSpline (p - 1) δ
          ((t - 2 * Real.pi * (m : ℝ)) - (Real.pi - δ))) x :=
      (contDiff_const.sub (contDiff_const.mul
        (hcd.comp ((contDiff_id.sub contDiff_const).sub contDiff_const)))).contDiffAt
    exact hcd_loc.congr_of_eventuallyEq hev
  · -- y = 0, so near x, t - 2πm stays in (-π + δ, π - δ), where g_p' = 1/π
    have hy_eq : y = 0 := le_antisymm (not_lt.mp hy_pos) hy0
    have hopen : Set.Ioo (2 * Real.pi * (m : ℝ) + (-Real.pi + δ))
        (2 * Real.pi * (m : ℝ) + (Real.pi - δ)) ∈ nhds x :=
      Ioo_mem_nhds (by linarith) (by linarith)
    have hev : smoothedPhaseDeriv p δ =ᶠ[nhds x] fun _ ↦ 1 / Real.pi := by
      filter_upwards [hopen] with t ht
      rw [hper_m t]
      exact smoothedPhaseDeriv_eq_const_on_central hδ0 hδpi
        (by linarith [ht.1]) (by linarith [ht.2])
    exact contDiffAt_const.congr_of_eventuallyEq hev

private lemma smoothedPhaseDeriv_integral_period {p : ℕ} {δ : ℝ} (hδ0 : 0 < δ)
    (hδpi : δ < Real.pi) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), smoothedPhaseDeriv p δ t = 0 := by
  rcases dyadicSpline_props (p - 1) hδ0 with ⟨_, h0, h2, _, hint, hcd, _, _⟩
  have hcont_w : Continuous (fun t ↦ dyadicSpline (p - 1) δ (t - (Real.pi - δ))) :=
    hcd.continuous.comp (continuous_id.sub continuous_const)
  -- On (0, 2π), smoothedPhaseDeriv agrees with 1/π - 2 * w(t - (π - δ))
  have hcongr : ∫ t in (0 : ℝ)..(2 * Real.pi), smoothedPhaseDeriv p δ t =
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        (1 / Real.pi - 2 * dyadicSpline (p - 1) δ (t - (Real.pi - δ))) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
    rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at ht
    by_cases hlt : t < 2 * Real.pi
    · exact smoothedPhaseDeriv_eq_on_Ico ht.1.le hlt
    · have hteq : t = 2 * Real.pi := le_antisymm ht.2 (not_lt.mp hlt)
      rw [hteq]
      have hper0 : smoothedPhaseDeriv p δ (2 * Real.pi) = smoothedPhaseDeriv p δ 0 := by
        simpa using smoothedPhaseDeriv_periodic p δ 0
      rw [hper0, smoothedPhaseDeriv_eq_const_on_central hδ0 hδpi (by linarith) (by linarith),
        h2 (2 * Real.pi - (Real.pi - δ)) (by linarith)]
      ring
  have hmul_int : IntervalIntegrable
      (fun t : ℝ ↦ 2 * dyadicSpline (p - 1) δ (t - (Real.pi - δ))) volume 0 (2 * Real.pi) :=
    (continuous_const.mul hcont_w).intervalIntegrable _ _
  rw [hcongr, intervalIntegral.integral_sub (μ := volume) intervalIntegrable_const hmul_int,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, intervalIntegral.integral_const_mul]
  have h1 : 2 * Real.pi * (1 / Real.pi) = 2 := by field_simp [Real.pi_ne_zero]
  have hw_int : ∫ t in (0 : ℝ)..(2 * Real.pi), dyadicSpline (p - 1) δ (t - (Real.pi - δ)) = 1 := by
    have hcomp := intervalIntegral.integral_comp_sub_right (dyadicSpline (p - 1) δ) (Real.pi - δ)
      (a := 0) (b := 2 * Real.pi)
    rw [hcomp]
    have ha : (0 : ℝ) - (Real.pi - δ) = -(Real.pi - δ) := by ring
    have hb : 2 * Real.pi - (Real.pi - δ) = Real.pi + δ := by ring
    rw [ha, hb]
    have hsplit : ∫ u in (-(Real.pi - δ))..(Real.pi + δ), dyadicSpline (p - 1) δ u =
        (∫ u in (-(Real.pi - δ))..(0 : ℝ), dyadicSpline (p - 1) δ u) +
        (∫ u in (0 : ℝ)..(2 * δ), dyadicSpline (p - 1) δ u) +
        (∫ u in (2 * δ)..(Real.pi + δ), dyadicSpline (p - 1) δ u) := by
      rw [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hcd.continuous.intervalIntegrable _ _) (hcd.continuous.intervalIntegrable _ _),
        intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hcd.continuous.intervalIntegrable _ _) (hcd.continuous.intervalIntegrable _ _)]
    have hleft : ∫ u in (-(Real.pi - δ))..(0 : ℝ), dyadicSpline (p - 1) δ u = 0 := by
      have hz := intervalIntegral.integral_congr (μ := volume) (a := -(Real.pi - δ)) (b := 0)
        (f := dyadicSpline (p - 1) δ) (g := fun _ ↦ 0) fun u hu ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hu; exact h0 u hu.2
      rw [hz, intervalIntegral.integral_zero]
    have hright : ∫ u in (2 * δ)..(Real.pi + δ), dyadicSpline (p - 1) δ u = 0 := by
      have hz := intervalIntegral.integral_congr (μ := volume) (a := 2 * δ) (b := Real.pi + δ)
        (f := dyadicSpline (p - 1) δ) (g := fun _ ↦ 0) fun u hu ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hu; exact h2 u hu.1
      rw [hz, intervalIntegral.integral_zero]
    rw [hsplit, hleft, hint, hright]; ring
  rw [h1, hw_int]; ring

private lemma smoothedPhaseDeriv_even {p : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (x : ℝ) :
    smoothedPhaseDeriv p δ (-x) = smoothedPhaseDeriv p δ x := by
  rcases dyadicSpline_props (p - 1) hδ0 with ⟨_, _, _, hsym, _, _, _, _⟩
  rcases exists_shift_mem_Ico_two_pi x with ⟨m, y, hy_def, hy0, hy1⟩
  have hpx : smoothedPhaseDeriv p δ x = smoothedPhaseDeriv p δ y := by
    have h := (smoothedPhaseDeriv_periodic p δ).int_mul m y
    have heq : y + (m : ℝ) * (2 * Real.pi) = x := by rw [hy_def]; ring
    rwa [heq] at h
  have hpnx : smoothedPhaseDeriv p δ (-x) = smoothedPhaseDeriv p δ (2 * Real.pi - y) := by
    have h := (smoothedPhaseDeriv_periodic p δ).int_mul (-(m + 1)) (2 * Real.pi - y)
    have heq : 2 * Real.pi - y + ((-(m + 1) : ℤ) : ℝ) * (2 * Real.pi) = -x := by
      rw [hy_def]; push_cast; ring
    rwa [heq] at h
  rw [hpx, hpnx]
  by_cases hyz : y = 0
  · rw [hyz, sub_zero]
    simpa using smoothedPhaseDeriv_periodic p δ 0
  · have hypos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hyz)
    rw [smoothedPhaseDeriv_eq_on_Ico hy0 hy1,
      smoothedPhaseDeriv_eq_on_Ico (by linarith) (by linarith)]
    have harg : (2 * Real.pi - y) - (Real.pi - δ) = 2 * δ - (y - (Real.pi - δ)) := by ring
    rw [harg, hsym]

/-- Derivative of `smoothedPhase p δ` is `smoothedPhaseDeriv p δ`. -/
theorem hasDerivAt_smoothedPhase {p : ℕ} {δ : ℝ} (hδ0 : 0 < δ)
    (hδpi : δ < Real.pi) (x : ℝ) :
    HasDerivAt (smoothedPhase p δ) (smoothedPhaseDeriv p δ x) x := by
  have hcont := (smoothedPhaseDeriv_contDiff (p := p) hδ0 hδpi).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
    (hcont.stronglyMeasurableAtFilter volume (nhds x)) hcont.continuousAt

/-- `smoothedPhase p δ` is `C^p` (`main.tex:474`). -/
theorem contDiff_smoothedPhase {p : ℕ} (hp : 1 ≤ p) {δ : ℝ} (hδ0 : 0 < δ)
    (hδpi : δ < Real.pi) : ContDiff ℝ p (smoothedPhase p δ) := by
  have hp_eq : (p : WithTop ℕ∞) = ((p - 1 : ℕ) : WithTop ℕ∞) + 1 := by
    have : p = p - 1 + 1 := by omega
    exact_mod_cast this
  rw [hp_eq, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_smoothedPhase hδ0 hδpi x).differentiableAt, by simp, ?_⟩
  have hderiv : deriv (smoothedPhase p δ) = smoothedPhaseDeriv p δ :=
    funext fun x ↦ (hasDerivAt_smoothedPhase hδ0 hδpi x).deriv
  rw [hderiv]
  exact smoothedPhaseDeriv_contDiff hδ0 hδpi

/-- `smoothedPhase p δ` is `2π`-periodic (`main.tex:474`). -/
theorem periodic_smoothedPhase {p : ℕ} {δ : ℝ} (hδ0 : 0 < δ)
    (hδpi : δ < Real.pi) : Function.Periodic (smoothedPhase p δ) (2 * Real.pi) := by
  have hcont := (smoothedPhaseDeriv_contDiff (p := p) hδ0 hδpi).continuous
  intro x
  unfold smoothedPhase
  rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable 0 x) (hcont.intervalIntegrable x (x + 2 * Real.pi))]
  have hper_int := (smoothedPhaseDeriv_periodic p δ).intervalIntegral_add_eq x 0
  rw [zero_add, smoothedPhaseDeriv_integral_period hδ0 hδpi] at hper_int
  rw [hper_int, add_zero]

/-- `smoothedPhase p δ x = x / π` on `[-π + δ, π - δ]`
(`\label{eq:general-construction-identity-condition}`, `main.tex:477-479`). -/
theorem smoothedPhase_eq_div_pi {p : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi)
    {x : ℝ} (hx1 : -Real.pi + δ ≤ x) (hx2 : x ≤ Real.pi - δ) :
    smoothedPhase p δ x = x / Real.pi := by
  unfold smoothedPhase
  have hcongr : Set.EqOn (smoothedPhaseDeriv p δ) (fun _ ↦ 1 / Real.pi) (Set.uIcc 0 x) := by
    intro t ht
    rw [Set.mem_uIcc] at ht
    rcases ht with ⟨h0t, htx⟩ | ⟨hxt, ht0⟩
    · exact smoothedPhaseDeriv_eq_const_on_central hδ0 hδpi (by linarith) (by linarith)
    · exact smoothedPhaseDeriv_eq_const_on_central hδ0 hδpi (by linarith) (by linarith)
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul]
  ring

/-- `smoothedPhase p δ` is odd: `g_p(-x) = -g_p(x)`. -/
theorem smoothedPhase_neg {p : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (x : ℝ) :
    smoothedPhase p δ (-x) = -smoothedPhase p δ x := by
  unfold smoothedPhase
  have hc := intervalIntegral.integral_comp_neg (f := smoothedPhaseDeriv p δ) (a := 0) (b := x)
  have hcongr : ∫ t in (0 : ℝ)..x, smoothedPhaseDeriv p δ (-t) =
      ∫ t in (0 : ℝ)..x, smoothedPhaseDeriv p δ t :=
    intervalIntegral.integral_congr fun t _ ↦ smoothedPhaseDeriv_even hδ0 t
  rw [neg_zero, intervalIntegral.integral_symm 0 (-x)] at hc
  linarith

/-- On `[0, π]`, `smoothedPhase p δ x ∈ [0, 1]`. -/
theorem smoothedPhase_mem_Icc_on_zero_pi {p : ℕ} {δ : ℝ} (hδ0 : 0 < δ)
    (hδpi : δ < Real.pi) {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi) :
    0 ≤ smoothedPhase p δ x ∧ smoothedPhase p δ x ≤ 1 := by
  rcases dyadicSpline_props (p - 1) hδ0 with ⟨hnn, h0, _, hsym, hint, hcd, hmono, _⟩
  have hcont_w : Continuous (fun t ↦ dyadicSpline (p - 1) δ (t - (Real.pi - δ))) :=
    hcd.continuous.comp (continuous_id.sub continuous_const)
  have hform : ∀ y ∈ Set.Icc (0 : ℝ) Real.pi,
      smoothedPhase p δ y = y / Real.pi -
        2 * ∫ t in (0 : ℝ)..y, dyadicSpline (p - 1) δ (t - (Real.pi - δ)) := by
    intro y hy
    unfold smoothedPhase
    have hcongr : Set.EqOn (smoothedPhaseDeriv p δ)
        (fun t ↦ 1 / Real.pi - 2 * dyadicSpline (p - 1) δ (t - (Real.pi - δ))) (Set.uIcc 0 y) := by
      intro t ht
      rw [Set.uIcc_of_le hy.1] at ht
      exact smoothedPhaseDeriv_eq_on_Ico ht.1 (by linarith [ht.2, hy.2, Real.pi_pos])
    have hmul_int : IntervalIntegrable
        (fun t : ℝ ↦ 2 * dyadicSpline (p - 1) δ (t - (Real.pi - δ))) volume 0 y :=
      (continuous_const.mul hcont_w).intervalIntegrable _ _
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_sub (μ := volume) intervalIntegrable_const hmul_int,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, intervalIntegral.integral_const_mul]
    ring
  have hupper : smoothedPhase p δ x ≤ 1 := by
    rw [hform x ⟨hx0, hxpi⟩]
    have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..x, dyadicSpline (p - 1) δ (t - (Real.pi - δ)) :=
      intervalIntegral.integral_nonneg hx0 fun t _ ↦ hnn _
    have hxdiv : x / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr hxpi
    linarith
  have hlower : 0 ≤ smoothedPhase p δ x := by
    by_cases hle : x ≤ Real.pi - δ
    · rw [smoothedPhase_eq_div_pi hδ0 hδpi (by linarith) hle]; positivity
    · have hge : Real.pi - δ ≤ x := le_of_not_ge hle
      have hcont_d := (smoothedPhaseDeriv_contDiff (p := p) hδ0 hδpi).continuous
      have hg_pi : smoothedPhase p δ Real.pi = 0 := by
        rw [hform Real.pi ⟨Real.pi_pos.le, le_rfl⟩, div_self Real.pi_ne_zero]
        have hcomp := intervalIntegral.integral_comp_sub_right (dyadicSpline (p - 1) δ)
          (Real.pi - δ) (a := 0) (b := Real.pi)
        have ha : (0 : ℝ) - (Real.pi - δ) = -(Real.pi - δ) := by ring
        have hb : Real.pi - (Real.pi - δ) = δ := by ring
        rw [hcomp, ha, hb]
        have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hcd.continuous.intervalIntegrable (-(Real.pi - δ)) 0)
          (hcd.continuous.intervalIntegrable 0 δ)).symm
        have hleft : ∫ u in (-(Real.pi - δ))..(0 : ℝ), dyadicSpline (p - 1) δ u = 0 := by
          have hz := intervalIntegral.integral_congr (μ := volume) (a := -(Real.pi - δ)) (b := 0)
            (f := dyadicSpline (p - 1) δ) (g := fun _ ↦ 0) fun u hu ↦ by
            rw [Set.uIcc_of_le (by linarith)] at hu; exact h0 u hu.2
          rw [hz, intervalIntegral.integral_zero]
        have hhalf : ∫ u in (0 : ℝ)..δ, dyadicSpline (p - 1) δ u = 1 / 2 := by
          have hsp := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (hcd.continuous.intervalIntegrable 0 δ)
            (hcd.continuous.intervalIntegrable δ (2 * δ))).symm
          have hsym_int : ∫ u in δ..(2 * δ), dyadicSpline (p - 1) δ u =
              ∫ u in (0 : ℝ)..δ, dyadicSpline (p - 1) δ u := by
            have hc := intervalIntegral.integral_comp_sub_left (dyadicSpline (p - 1) δ) (2 * δ)
              (a := 0) (b := δ)
            have he1 : 2 * δ - δ = δ := by ring
            have he2 : 2 * δ - 0 = 2 * δ := by ring
            rw [he1, he2] at hc
            have hcongr' := intervalIntegral.integral_congr (μ := volume) (a := 0) (b := δ)
              fun u _ ↦ hsym u
            linarith
          linarith
        rw [hsplit, hleft, hhalf]; ring
      have hg_left : 0 ≤ smoothedPhase p δ (Real.pi - δ) := by
        rw [smoothedPhase_eq_div_pi hδ0 hδpi (by linarith) le_rfl]; positivity
      have hanti : AntitoneOn (smoothedPhaseDeriv p δ) (Set.Icc (Real.pi - δ) Real.pi) := by
        intro a ha b hb hab
        rw [smoothedPhaseDeriv_eq_on_Ico (x := b) (by linarith [hb.1])
            (by linarith [hb.2, Real.pi_pos]),
          smoothedPhaseDeriv_eq_on_Ico (x := a) (by linarith [ha.1])
            (by linarith [ha.2, Real.pi_pos])]
        have hle_w := hmono (a := a - (Real.pi - δ)) (b := b - (Real.pi - δ))
          ⟨by linarith [ha.1], by linarith [ha.2]⟩
          ⟨by linarith [hb.1], by linarith [hb.2]⟩ (by linarith)
        linarith
      by_cases hdx : 0 ≤ smoothedPhaseDeriv p δ x
      · -- Derivative is ≥ 0 on [π - δ, x], so g_p(x) ≥ g_p(π - δ) ≥ 0
        have hdiff : smoothedPhase p δ x - smoothedPhase p δ (Real.pi - δ) =
            ∫ t in (Real.pi - δ)..x, smoothedPhaseDeriv p δ t := by
          unfold smoothedPhase
          exact intervalIntegral.integral_interval_sub_left (μ := volume)
            (hcont_d.intervalIntegrable 0 x)
            (hcont_d.intervalIntegrable 0 (Real.pi - δ))
        have hnn_int : 0 ≤ ∫ t in (Real.pi - δ)..x, smoothedPhaseDeriv p δ t :=
          intervalIntegral.integral_nonneg hge fun t ht ↦
            le_trans hdx (hanti ⟨ht.1, by linarith [ht.2]⟩ ⟨hge, hxpi⟩ ht.2)
        linarith
      · -- Derivative is ≤ 0 on [x, π], so g_p(π) - g_p(x) ≤ 0, hence g_p(x) ≥ g_p(π) = 0
        have hdx' : smoothedPhaseDeriv p δ x ≤ 0 := le_of_not_ge hdx
        have hdiff : smoothedPhase p δ Real.pi - smoothedPhase p δ x =
            ∫ t in x..Real.pi, smoothedPhaseDeriv p δ t := by
          unfold smoothedPhase
          exact intervalIntegral.integral_interval_sub_left (μ := volume)
            (hcont_d.intervalIntegrable 0 Real.pi) (hcont_d.intervalIntegrable 0 x)
        have hnp_int : ∫ t in x..Real.pi, smoothedPhaseDeriv p δ t ≤ 0 := by
          have h := intervalIntegral.integral_nonneg (μ := volume) hxpi
            (f := fun t ↦ -smoothedPhaseDeriv p δ t) fun t ht ↦ by
              have := hanti ⟨hge, hxpi⟩ ⟨by linarith [ht.1], ht.2⟩ ht.1
              linarith
          rw [intervalIntegral.integral_neg] at h
          linarith
        linarith
  exact ⟨hlower, hupper⟩

/-- Uniform bound `|smoothedPhase p δ x| ≤ 1` for all `x : ℝ`. -/
theorem abs_smoothedPhase_le_one {p : ℕ} {δ : ℝ} (hδ0 : 0 < δ)
    (hδpi : δ < Real.pi) (x : ℝ) : |smoothedPhase p δ x| ≤ 1 := by
  rcases exists_shift_mem_Ico_two_pi x with ⟨m, y, hy_def, hy0, hy1⟩
  have hpx : smoothedPhase p δ x = smoothedPhase p δ y := by
    have h := (periodic_smoothedPhase (p := p) hδ0 hδpi).int_mul m y
    have heq : y + (m : ℝ) * (2 * Real.pi) = x := by rw [hy_def]; ring
    conv_lhs => rw [← heq]
    exact h
  rw [hpx]
  by_cases hypi : y ≤ Real.pi
  · rcases smoothedPhase_mem_Icc_on_zero_pi (p := p) hδ0 hδpi hy0 hypi with ⟨hl, hu⟩
    rw [abs_of_nonneg hl]; exact hu
  · have hsym : smoothedPhase p δ y = -smoothedPhase p δ (2 * Real.pi - y) := by
      have hper := periodic_smoothedPhase (p := p) hδ0 hδpi (y - 2 * Real.pi)
      have heq : y - 2 * Real.pi + 2 * Real.pi = y := by ring
      have h1 : smoothedPhase p δ y = smoothedPhase p δ (y - 2 * Real.pi) := by
        conv_lhs => rw [← heq]
        exact hper
      rw [h1, show y - 2 * Real.pi = -(2 * Real.pi - y) by ring, smoothedPhase_neg hδ0]
    rw [hsym, abs_neg]
    rcases smoothedPhase_mem_Icc_on_zero_pi (p := p) hδ0 hδpi (x := 2 * Real.pi - y)
        (by linarith) (by linarith) with ⟨hl, hu⟩
    rw [abs_of_nonneg hl]; exact hu

/-- Both even and odd phase-splitting components of `g_p` are bounded by `1 / 2` everywhere
(`main.tex:285`). -/
theorem abs_evenPhasePart_and_oddPhasePart_smoothedPhase_le_half {p : ℕ}
    {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi) (x : ℝ) :
    |evenPhasePart (smoothedPhase p δ) x| ≤ 1 / 2 ∧
    |oddPhasePart (smoothedPhase p δ) x| ≤ 1 / 2 := by
  have hper := periodic_smoothedPhase (p := p) hδ0 hδpi
  let m : ℤ := ⌊x / Real.pi⌋
  let y : ℝ := x - Real.pi * (m : ℝ)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hy0 : 0 ≤ y := by
    have := Int.floor_le (x / Real.pi)
    have hmul := mul_le_mul_of_nonneg_left this hpi.le
    rw [mul_div_cancel₀ _ hpi.ne'] at hmul; linarith
  have hypi : y ≤ Real.pi := by
    have := Int.lt_floor_add_one (x / Real.pi)
    have hmul := mul_lt_mul_of_pos_left this hpi
    rw [mul_div_cancel₀ _ hpi.ne'] at hmul; linarith
  have heven_abs : |evenPhasePart (smoothedPhase p δ) x| =
      |evenPhasePart (smoothedPhase p δ) y| := by
    have hper_e : Function.Periodic (evenPhasePart (smoothedPhase p δ)) Real.pi :=
      evenPhasePart_add_pi hper
    have h := hper_e.int_mul m y
    have heq : y + (m : ℝ) * Real.pi = x := by simp only [y]; ring
    conv_lhs => rw [← heq]
    rw [h]
  have hodd_abs : |oddPhasePart (smoothedPhase p δ) x| =
      |oddPhasePart (smoothedPhase p δ) y| := by
    have hper_o : Function.Periodic (fun t ↦ |oddPhasePart (smoothedPhase p δ) t|) Real.pi := by
      intro t; dsimp only; rw [oddPhasePart_add_pi hper t, abs_neg]
    have h := hper_o.int_mul m y
    have heq : y + (m : ℝ) * Real.pi = x := by simp only [y]; ring
    conv_lhs => rw [← heq]
    exact h
  rw [heven_abs, hodd_abs]
  have hshift : smoothedPhase p δ (y + Real.pi) = -smoothedPhase p δ (Real.pi - y) := by
    have h1 := hper (y - Real.pi)
    have heq : y - Real.pi + 2 * Real.pi = y + Real.pi := by ring
    have h2 : smoothedPhase p δ (y + Real.pi) = smoothedPhase p δ (y - Real.pi) := by
      conv_lhs => rw [← heq]
      exact h1
    rw [h2, show y - Real.pi = -(Real.pi - y) by ring, smoothedPhase_neg hδ0]
  rcases smoothedPhase_mem_Icc_on_zero_pi (p := p) hδ0 hδpi (x := y) hy0 hypi with ⟨hgy0, hgy1⟩
  rcases smoothedPhase_mem_Icc_on_zero_pi (p := p) hδ0 hδpi (x := Real.pi - y)
      (by linarith) (by linarith) with ⟨hgp0, hgp1⟩
  have hsum_le : smoothedPhase p δ y + smoothedPhase p δ (Real.pi - y) ≤ 1 := by
    rcases dyadicSpline_props (p - 1) hδ0 with ⟨hnn, _, _, _, _, hcd, _, _⟩
    have hcont_w : Continuous (fun t ↦ dyadicSpline (p - 1) δ (t - (Real.pi - δ))) :=
      hcd.continuous.comp (continuous_id.sub continuous_const)
    have hle_lin : ∀ z ∈ Set.Icc (0 : ℝ) Real.pi, smoothedPhase p δ z ≤ z / Real.pi := by
      intro z hz
      unfold smoothedPhase
      have hcongr : Set.EqOn (smoothedPhaseDeriv p δ)
          (fun t ↦ 1 / Real.pi - 2 * dyadicSpline (p - 1) δ (t - (Real.pi - δ)))
          (Set.uIcc 0 z) := by
        intro t ht
        rw [Set.uIcc_of_le hz.1] at ht
        exact smoothedPhaseDeriv_eq_on_Ico ht.1 (by linarith [ht.2, hz.2, Real.pi_pos])
      have hmul_int : IntervalIntegrable
          (fun t : ℝ ↦ 2 * dyadicSpline (p - 1) δ (t - (Real.pi - δ))) volume 0 z :=
        (continuous_const.mul hcont_w).intervalIntegrable _ _
      rw [intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_sub (μ := volume) intervalIntegrable_const hmul_int,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, intervalIntegral.integral_const_mul]
      have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..z, dyadicSpline (p - 1) δ (t - (Real.pi - δ)) :=
        intervalIntegral.integral_nonneg hz.1 fun t _ ↦ hnn _
      linarith [show z * (1 / Real.pi) = z / Real.pi by ring]
    have h1 := hle_lin y ⟨hy0, hypi⟩
    have h2 := hle_lin (Real.pi - y) ⟨by linarith, by linarith⟩
    have hsum : y / Real.pi + (Real.pi - y) / Real.pi = 1 := by
      field_simp [Real.pi_ne_zero]; ring
    linarith
  rw [evenPhasePart_eq, oddPhasePart_eq, hshift]
  constructor
  · rw [abs_le]; constructor <;> linarith
  · rw [sub_neg_eq_add, abs_le]; constructor <;> linarith

/-- Exact Lipschitz constant `K_p = (√2)^(p(p+1)) / δ^(p+1)` for
`iteratedDeriv p (smoothedPhase p δ)`
(`\label{eq:lipschitz-constant-recurrence-solution}`, `main.tex:547`). -/
theorem lipschitzWith_iteratedDeriv_smoothedPhase {p : ℕ} (hp : 1 ≤ p) {δ : ℝ}
    (hδ0 : 0 < δ) (hδpi : δ < Real.pi) :
    LipschitzWith (smoothedPhaseLipConst p δ).toNNReal
      (iteratedDeriv p (smoothedPhase p δ)) := by
  rcases dyadicSpline_props (p - 1) hδ0 with ⟨_, h0, h2, _, _, hcd, _, hlip_w⟩
  let c₀ : ℝ := if p = 1 then 1 / Real.pi else 0
  let F : ℝ → ℝ := iteratedDeriv p (smoothedPhase p δ)
  let G : ℝ → ℝ := fun u ↦ -2 * iteratedDeriv (p - 1) (dyadicSpline (p - 1) δ) (u - (Real.pi - δ))
  have hF_per : Function.Periodic F (2 * Real.pi) := by
    intro x
    have hper := periodic_smoothedPhase (p := p) hδ0 hδpi
    have hshift : iteratedDeriv p (fun y ↦ smoothedPhase p δ (y + 2 * Real.pi)) x =
        iteratedDeriv p (smoothedPhase p δ) (x + 2 * Real.pi) :=
      iteratedDeriv_comp_add_const p (smoothedPhase p δ) (2 * Real.pi) x
    have heq : (fun y ↦ smoothedPhase p δ (y + 2 * Real.pi)) = smoothedPhase p δ := funext hper
    rw [heq] at hshift
    exact hshift.symm
  have hK_nn : 0 ≤ smoothedPhaseLipConst p δ := by unfold smoothedPhaseLipConst; positivity
  have hG_lip : LipschitzWith (smoothedPhaseLipConst p δ).toNNReal G := by
    have hshift_lip : LipschitzWith
        ((2 : ℝ) ^ ((p - 1) * ((p - 1) + 3) / 2) / δ ^ ((p - 1) + 2)).toNNReal
        (fun u ↦ iteratedDeriv (p - 1) (dyadicSpline (p - 1) δ) (u - (Real.pi - δ))) := by
      have hsub : LipschitzWith 1 (fun u : ℝ ↦ u - (Real.pi - δ)) := by
        rw [lipschitzWith_iff_dist_le_mul]
        intro a b; simp [Real.dist_eq]
      have hcomp := hlip_w.comp hsub
      rw [mul_one] at hcomp
      exact hcomp
    have hmul_lip := lipschitzWith_const_mul_real (-2 : ℝ) hshift_lip
    have hconst : |(-2 : ℝ)|.toNNReal *
        ((2 : ℝ) ^ ((p - 1) * ((p - 1) + 3) / 2) / δ ^ ((p - 1) + 2)).toNNReal =
        (smoothedPhaseLipConst p δ).toNNReal := by
      rw [← Real.toNNReal_mul (abs_nonneg _)]
      congr 1
      rw [smoothedPhaseLipConst_eq_two_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hpow_d : p - 1 + 2 = p + 1 := by omega
      have hexp : 1 + (p - 1) * (p - 1 + 3) / 2 = p * (p + 1) / 2 := by
        have h2a : 2 ∣ (p - 1) * (p - 1 + 3) := by
          rcases Nat.even_or_odd (p - 1) with ⟨m, hm⟩ | ⟨m, hm⟩
          · rw [hm]; exact ⟨m * (m + m + 3), by ring⟩
          · rw [hm]; exact ⟨(2 * m + 1) * (m + 2), by ring⟩
        have h2b : 2 ∣ p * (p + 1) := (Nat.even_mul_succ_self p).two_dvd
        have hprod : 2 + (p - 1) * (p - 1 + 3) = p * (p + 1) := by
          cases p with
          | zero => omega
          | succ q => simp only [Nat.add_sub_cancel]; ring
        omega
      rw [hpow_d, mul_div_assoc', ← pow_succ', show (p - 1) * (p - 1 + 3) / 2 + 1 =
        1 + (p - 1) * (p - 1 + 3) / 2 by omega, hexp]
    rwa [hconst] at hmul_lip
  have hG_zero_left : ∀ u, u ≤ Real.pi - δ → G u = 0 := by
    intro u hu
    have hcontW : Continuous (iteratedDeriv (p - 1) (dyadicSpline (p - 1) δ)) := hlip_w.continuous
    have hw0 : iteratedDeriv (p - 1) (dyadicSpline (p - 1) δ) (u - (Real.pi - δ)) = 0 := by
      by_cases hlt : u - (Real.pi - δ) < 0
      · exact iteratedDeriv_eq_zero_of_eq_zero_nhds
          (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun y hy ↦ h0 y hy.le)
      · have hzeq : u - (Real.pi - δ) = 0 := le_antisymm (by linarith) (not_lt.mp hlt)
        rw [hzeq]
        have ht1 : Filter.Tendsto (iteratedDeriv (p - 1) (dyadicSpline (p - 1) δ))
            (nhdsWithin 0 (Set.Iio 0))
            (nhds (iteratedDeriv (p - 1) (dyadicSpline (p - 1) δ) 0)) :=
          hcontW.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have ht2 : Filter.Tendsto (iteratedDeriv (p - 1) (dyadicSpline (p - 1) δ))
            (nhdsWithin 0 (Set.Iio 0)) (nhds 0) :=
          tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦
            (iteratedDeriv_eq_zero_of_eq_zero_nhds
              (Filter.eventually_of_mem (Iio_mem_nhds hy) fun z hz ↦ h0 z hz.le)).symm)
        have : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Iio 0)) := nhdsLT_neBot 0
        exact tendsto_nhds_unique ht1 ht2
    simp only [G, hw0, mul_zero]
  have hG_zero_right : ∀ u, Real.pi + δ ≤ u → G u = 0 := by
    intro u hu
    have hcontW : Continuous (iteratedDeriv (p - 1) (dyadicSpline (p - 1) δ)) := hlip_w.continuous
    have hw0 : iteratedDeriv (p - 1) (dyadicSpline (p - 1) δ) (u - (Real.pi - δ)) = 0 := by
      by_cases hgt : 2 * δ < u - (Real.pi - δ)
      · exact iteratedDeriv_eq_zero_of_eq_zero_nhds
          (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun y hy ↦ h2 y hy.le)
      · have hzeq : u - (Real.pi - δ) = 2 * δ := le_antisymm (not_lt.mp hgt) (by linarith)
        rw [hzeq]
        have ht1 : Filter.Tendsto (iteratedDeriv (p - 1) (dyadicSpline (p - 1) δ))
            (nhdsWithin (2 * δ) (Set.Ioi (2 * δ)))
            (nhds (iteratedDeriv (p - 1) (dyadicSpline (p - 1) δ) (2 * δ))) :=
          hcontW.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have ht2 : Filter.Tendsto (iteratedDeriv (p - 1) (dyadicSpline (p - 1) δ))
            (nhdsWithin (2 * δ) (Set.Ioi (2 * δ))) (nhds 0) :=
          tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦
            (iteratedDeriv_eq_zero_of_eq_zero_nhds
              (Filter.eventually_of_mem (Ioi_mem_nhds hy) fun z hz ↦ h2 z hz.le)).symm)
        have : Filter.NeBot (nhdsWithin (2 * δ) (Set.Ioi (2 * δ))) := nhdsGT_neBot (2 * δ)
        exact tendsto_nhds_unique ht1 ht2
    simp only [G, hw0, mul_zero]
  have hF_sub_eq : ∀ u ∈ Set.Ico (0 : ℝ) (2 * Real.pi), F u - c₀ = G u := by
    intro u hu
    have hp_eq : p = (p - 1) + 1 := by omega
    have h1 : F u = iteratedDeriv (p - 1) (deriv (smoothedPhase p δ)) u := by
      have hsucc := iteratedDeriv_succ' (n := p - 1) (f := smoothedPhase p δ)
      have hsucc_u := congrFun hsucc u
      rw [← hp_eq] at hsucc_u
      exact hsucc_u
    have hconst_iter : iteratedDeriv (p - 1) (fun _ : ℝ ↦ 1 / Real.pi) u = c₀ := by
      by_cases hp1 : p = 1
      · subst hp1; simp [c₀]
      · have hpos : 0 < p - 1 := by omega
        rcases Nat.exists_eq_succ_of_ne_zero hpos.ne' with ⟨r, hr⟩
        simp only [c₀, hp1, ↓reduceIte, hr, iteratedDeriv_succ']
        have hz : deriv (fun _ : ℝ ↦ 1 / Real.pi) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
        rw [hz]
        exact iteratedDeriv_eq_zero_of_eq_zero_nhds (Filter.Eventually.of_forall fun _ ↦ rfl)
    by_cases hu0 : 0 < u
    · have hev : deriv (smoothedPhase p δ) =ᶠ[nhds u]
          fun t ↦ 1 / Real.pi - 2 * dyadicSpline (p - 1) δ (t - (Real.pi - δ)) := by
        filter_upwards [Ioo_mem_nhds hu0 hu.2] with t ht
        rw [(hasDerivAt_smoothedPhase hδ0 hδpi t).deriv,
          smoothedPhaseDeriv_eq_on_Ico ht.1.le ht.2]
      rw [h1, Filter.EventuallyEq.iteratedDeriv_eq (p - 1) hev]
      have hcd_s : ContDiff ℝ (p - 1 : ℕ) (fun t ↦ dyadicSpline (p - 1) δ (t - (Real.pi - δ))) :=
        hcd.comp (contDiff_id.sub contDiff_const)
      have hsub := iteratedDeriv_sub (n := p - 1) (x := u)
        (f := fun _ : ℝ ↦ 1 / Real.pi)
        (g := fun t : ℝ ↦ 2 * dyadicSpline (p - 1) δ (t - (Real.pi - δ)))
        contDiffAt_const ((contDiff_const.mul hcd_s).contDiffAt.of_le le_rfl)
      rw [Pi.sub_def] at hsub
      rw [hsub, hconst_iter]
      have hmul : iteratedDeriv (p - 1) (fun t ↦ 2 * dyadicSpline (p - 1) δ (t - (Real.pi - δ))) u =
          2 * iteratedDeriv (p - 1) (fun t ↦ dyadicSpline (p - 1) δ (t - (Real.pi - δ))) u :=
        iteratedDeriv_const_smul_field (n := p - 1) (c := (2 : ℝ))
          (f := fun t ↦ dyadicSpline (p - 1) δ (t - (Real.pi - δ))) (x := u)
      rw [hmul, iteratedDeriv_comp_sub_const (p - 1) (dyadicSpline (p - 1) δ) (Real.pi - δ) u]
      simp only [G]; ring
    · have hueq : u = 0 := le_antisymm (not_lt.mp hu0) hu.1
      subst hueq
      have hev : deriv (smoothedPhase p δ) =ᶠ[nhds (0 : ℝ)] fun _ ↦ 1 / Real.pi := by
        filter_upwards [Ioo_mem_nhds (by linarith : -Real.pi + δ < 0)
          (by linarith : (0 : ℝ) < Real.pi - δ)] with t ht
        rw [(hasDerivAt_smoothedPhase hδ0 hδpi t).deriv,
          smoothedPhaseDeriv_eq_const_on_central hδ0 hδpi ht.1.le ht.2.le]
      rw [h1, Filter.EventuallyEq.iteratedDeriv_eq (p - 1) hev, hconst_iter, sub_self,
        hG_zero_left 0 (by linarith)]
  change LipschitzWith (smoothedPhaseLipConst p δ).toNNReal F
  rw [lipschitzWith_iff_dist_le_mul]
  have hle : ∀ x y : ℝ, x ≤ y → |F x - F y| ≤ smoothedPhaseLipConst p δ * (y - x) := by
    intro x y hxy
    have h2pi : 0 < 2 * Real.pi := by positivity
    let m₁ : ℤ := ⌊x / (2 * Real.pi)⌋
    let m₂ : ℤ := ⌊y / (2 * Real.pi)⌋
    let u : ℝ := x - 2 * Real.pi * (m₁ : ℝ)
    let v : ℝ := y - 2 * Real.pi * (m₂ : ℝ)
    have hu_mem : u ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
      refine ⟨?_, ?_⟩
      · have := Int.floor_le (x / (2 * Real.pi))
        have := mul_le_mul_of_nonneg_left this h2pi.le
        rw [mul_div_cancel₀ _ h2pi.ne'] at this; linarith
      · have := Int.lt_floor_add_one (x / (2 * Real.pi))
        have := mul_lt_mul_of_pos_left this h2pi
        rw [mul_div_cancel₀ _ h2pi.ne'] at this; linarith
    have hv_mem : v ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
      refine ⟨?_, ?_⟩
      · have := Int.floor_le (y / (2 * Real.pi))
        have := mul_le_mul_of_nonneg_left this h2pi.le
        rw [mul_div_cancel₀ _ h2pi.ne'] at this; linarith
      · have := Int.lt_floor_add_one (y / (2 * Real.pi))
        have := mul_lt_mul_of_pos_left this h2pi
        rw [mul_div_cancel₀ _ h2pi.ne'] at this; linarith
    have hFx : F x - c₀ = G u := by
      have hp' := hF_per.int_mul m₁ u
      have heq : u + (m₁ : ℝ) * (2 * Real.pi) = x := by simp only [u]; ring
      rw [heq] at hp'
      rw [hp', hF_sub_eq u hu_mem]
    have hFy : F y - c₀ = G v := by
      have hp' := hF_per.int_mul m₂ v
      have heq : v + (m₂ : ℝ) * (2 * Real.pi) = y := by simp only [v]; ring
      rw [heq] at hp'
      rw [hp', hF_sub_eq v hv_mem]
    have hdiff : F x - F y = G u - G v := by linarith
    rw [hdiff]
    have hm_le : m₁ ≤ m₂ := Int.floor_mono (div_le_div_of_nonneg_right hxy h2pi.le)
    by_cases hmeq : m₁ = m₂
    · have huv : v - u = y - x := by simp only [u, v, hmeq]; ring
      have hd := hG_lip.dist_le_mul u v
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hK_nn, abs_sub_comm u v, huv,
        abs_of_nonneg (sub_nonneg.mpr hxy)] at hd
      exact hd
    · have hm_lt : m₁ + 1 ≤ m₂ := by omega
      have hG2pi : G (2 * Real.pi) = 0 := hG_zero_right (2 * Real.pi) (by linarith)
      have hG0 : G 0 = 0 := hG_zero_left 0 (by linarith)
      have hd1 : |G u| ≤ smoothedPhaseLipConst p δ * (2 * Real.pi - u) := by
        have hd := hG_lip.dist_le_mul u (2 * Real.pi)
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hK_nn, hG2pi, sub_zero,
          abs_sub_comm u (2 * Real.pi),
          abs_of_nonneg (by linarith [hu_mem.2] : 0 ≤ 2 * Real.pi - u)] at hd
        exact hd
      have hd2 : |G v| ≤ smoothedPhaseLipConst p δ * v := by
        have hd := hG_lip.dist_le_mul v 0
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hK_nn, hG0, sub_zero, sub_zero,
          abs_of_nonneg hv_mem.1] at hd
        exact hd
      have hlen : (2 * Real.pi - u) + v ≤ y - x := by
        have hm_real : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast hm_lt
        simp only [u, v]
        nlinarith [h2pi]
      calc
        |G u - G v| ≤ |G u| + |G v| := abs_sub _ _
        _ ≤ smoothedPhaseLipConst p δ * (2 * Real.pi - u) + smoothedPhaseLipConst p δ * v :=
            add_le_add hd1 hd2
        _ = smoothedPhaseLipConst p δ * ((2 * Real.pi - u) + v) := by ring
        _ ≤ smoothedPhaseLipConst p δ * (y - x) := mul_le_mul_of_nonneg_left hlen hK_nn
  intro x y
  simp only [Real.dist_eq, Real.coe_toNNReal _ hK_nn]
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]; exact hle x y hxy
  · rw [abs_sub_comm (F x) (F y), abs_of_nonneg (sub_nonneg.mpr hyx)]; exact hle y x hyx

/-- **Claim** (`\label{eq:general-construction-identity-condition}`, `main.tex:473-480`):
for every `p ≥ 1` and `0 < δ < π`, `g_p = smoothedPhase p δ` is `C^p`, `2π`-periodic, equals
`x / π` on `[-π + δ, π - δ]`, and has `K_p`-Lipschitz `p`-th derivative with
`K_p = (√2)^(p(p+1)) / δ^(p+1)`. -/
theorem smoothedPhase_claim {p : ℕ} (hp : 1 ≤ p) {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi) :
    ContDiff ℝ p (smoothedPhase p δ) ∧
    Function.Periodic (smoothedPhase p δ) (2 * Real.pi) ∧
    (∀ x ∈ Set.Icc (-Real.pi + δ) (Real.pi - δ), smoothedPhase p δ x = x / Real.pi) ∧
    LipschitzWith (smoothedPhaseLipConst p δ).toNNReal
      (iteratedDeriv p (smoothedPhase p δ)) :=
  ⟨contDiff_smoothedPhase hp hδ0 hδpi,
   periodic_smoothedPhase hδ0 hδpi,
   fun _ hx ↦ smoothedPhase_eq_div_pi hδ0 hδpi hx.1 hx.2,
   lipschitzWith_iteratedDeriv_smoothedPhase hp hδ0 hδpi⟩

/-- Compatibility of `smoothedPhaseCircle p δ` with `smoothedPhase p δ` via `Circle.exp`
(`main.tex:265, 554`). -/
theorem smoothedPhaseCircle_exp {p : ℕ} {δ : ℝ} (hδ0 : 0 < δ)
    (hδpi : δ < Real.pi) (x : ℝ) :
    smoothedPhaseCircle p δ (Circle.exp x) = smoothedPhase p δ x := by
  unfold smoothedPhaseCircle
  rw [Circle.coe_exp]
  have harg : ∃ k : ℤ,
      Complex.arg (Complex.exp ((x : ℂ) * Complex.I)) = x + (k : ℝ) * (2 * Real.pi) := by
    refine ⟨-toIocDiv Real.two_pi_pos (-Real.pi) x, ?_⟩
    rw [Complex.arg_exp_mul_I]
    have hmod := toIocMod_sub_self Real.two_pi_pos (-Real.pi) x
    simp only [zsmul_eq_mul, Int.cast_neg] at hmod ⊢
    linarith
  rcases harg with ⟨k, hk⟩
  rw [hk]
  exact (periodic_smoothedPhase hδ0 hδpi).int_mul k x

/-! ## Section 3: Theorem 3 and Theorem 8 (Explicit `Õ` Degree Bounds) -/

/-- Explicit degree `d = ⌈4 Y log Y⌉` achieving `ε`-approximation of `ḡ_p` on `Circle`,
where `X = (A_p K_p / ε)^(1/(p+1))` and `Y = max X e`. -/
noncomputable def approxDegree (p : ℕ) (δ ε : ℝ) : ℕ :=
  let M : ℝ := jacksonConst p * smoothedPhaseLipConst p δ
  let X : ℝ := (M / ε) ^ (1 / ((p : ℝ) + 1))
  let Y : ℝ := max X (Real.exp 1)
  Nat.ceil (4 * Y * Real.log Y)

private lemma four_mul_log_bound {Y : ℝ} (hY : Real.exp 1 ≤ Y) :
    Real.log (4 * Y * Real.log Y + 1) ≤ 4 * Real.log Y := by
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hY_pos : 0 < Y := lt_of_lt_of_le he_pos hY
  have hlogY_ge1 : 1 ≤ Real.log Y := by
    have := Real.log_le_log he_pos hY
    rwa [Real.log_exp] at this
  have hlogY_le : Real.log Y ≤ Y := le_trans (Real.log_le_sub_one_of_pos hY_pos) (by linarith)
  have hY_ge2 : (2 : ℝ) ≤ Y := le_trans (by linarith [Real.exp_one_gt_d9]) hY
  -- 4 * Y * log Y + 1 ≤ 4 * Y^2 + 1 ≤ 5 * Y^2 ≤ Y^4 (since Y^2 ≥ e^2 > 7 > 5)
  have hY_sq_ge : (5 : ℝ) ≤ Y ^ 2 := by
    have h1 : (2.7 : ℝ) ≤ Y := le_trans (by linarith [Real.exp_one_gt_d9]) hY
    nlinarith
  have hpoly : 4 * Y * Real.log Y + 1 ≤ Y ^ 4 := by
    have h1 : 4 * Y * Real.log Y ≤ 4 * Y ^ 2 := by nlinarith
    have h2 : (1 : ℝ) ≤ Y ^ 2 := by nlinarith
    have h3 : 5 * Y ^ 2 ≤ Y ^ 4 := by nlinarith [sq_nonneg Y]
    linarith
  have hlog_le : Real.log (4 * Y * Real.log Y + 1) ≤ Real.log (Y ^ 4) :=
    Real.log_le_log (by nlinarith) hpoly
  rw [Real.log_pow] at hlog_le
  simpa using hlog_le

/-- **Theorem 8** (`\label{thm:phase-extraction-jackson-rate-enhanced}`, `main.tex:550-560`):
for every fixed `p ≥ 1`, `0 < δ < π`, and `ε > 0`, the Laurent polynomial
`P = fourierLaurentPoly (smoothedPhase p δ) d` of degree `≤ d = approxDegree p δ ε` satisfies:
1. Uniform `ε`-approximation of `ḡ_p` on `Circle`: `∀ z : Circle, ‖P(z) - ḡ_p(z)‖ ≤ ε`;
2. Explicit `Õ(A_p (√2)^p δ⁻¹ (1/ε)^(1/(p+1)))` degree bound:
   setting `X_0 = (jacksonConst p * (Real.sqrt 2) ^ p / δ) * (1 / ε) ^ (1 / (p + 1 : ℝ))`,
   `d ≤ 5 * max X_0 e * log(max X_0 e)`. -/
theorem theorem_phase_extraction_jackson_rate_enhanced {p : ℕ} (hp : 1 ≤ p)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi) (hε : 0 < ε) :
    let d := approxDegree p δ ε
    let P := fourierLaurentPoly (smoothedPhase p δ) d
    let X₀ := (jacksonConst p * (Real.sqrt 2) ^ p / δ) * (1 / ε) ^ (1 / ((p : ℝ) + 1))
    2 ≤ d ∧
    laurentDegree P ≤ d ∧
    (∀ z : Circle, ‖laurentEvalCircle P z - (smoothedPhaseCircle p δ z : ℂ)‖ ≤ ε) ∧
    (d : ℝ) ≤ 5 * max X₀ (Real.exp 1) * Real.log (max X₀ (Real.exp 1)) := by
  intro d P X₀
  set M : ℝ := jacksonConst p * smoothedPhaseLipConst p δ
  set X : ℝ := (M / ε) ^ (1 / ((p : ℝ) + 1))
  set Y : ℝ := max X (Real.exp 1)
  have hM_pos : 0 < M := mul_pos (jacksonConst_pos p) (by unfold smoothedPhaseLipConst; positivity)
  have hX_pos : 0 < X := Real.rpow_pos_of_pos (div_pos hM_pos hε) _
  have hY_ge_e : Real.exp 1 ≤ Y := le_max_right _ _
  have hY_pos : 0 < Y := lt_of_lt_of_le (Real.exp_pos 1) hY_ge_e
  have hlogY_ge1 : 1 ≤ Real.log Y := by
    have := Real.log_le_log (Real.exp_pos 1) hY_ge_e
    rwa [Real.log_exp] at this
  have h4Y_ge : 4 * Y * Real.log Y ≥ 8 := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    nlinarith
  have hd_ge_real : 4 * Y * Real.log Y ≤ (d : ℝ) := Nat.le_ceil _
  have hd_le_real : (d : ℝ) ≤ 4 * Y * Real.log Y + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hd2 : 2 ≤ d := by
    have : (2 : ℝ) ≤ (d : ℝ) := by linarith
    exact_mod_cast this
  have hX_le_X0 : X ≤ X₀ := by
    have hA1 : 1 ≤ jacksonConst p := one_le_jacksonConst p
    have hApow : (jacksonConst p) ^ (1 / ((p : ℝ) + 1)) ≤ jacksonConst p := by
      have h1 : (jacksonConst p) ^ (1 / ((p : ℝ) + 1)) ≤ (jacksonConst p) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hA1 (div_le_one_of_le₀ (by linarith) (by positivity))
      simpa using h1
    have hM_eq : M / ε = jacksonConst p *
        ((Real.sqrt 2) ^ p / δ) ^ (p + 1) * (1 / ε) := by
      simp only [M, smoothedPhaseLipConst, div_pow, ← pow_mul]
      ring
    have hX_eval : X = (jacksonConst p) ^ (1 / ((p : ℝ) + 1)) *
        ((Real.sqrt 2) ^ p / δ) * (1 / ε) ^ (1 / ((p : ℝ) + 1)) := by
      simp only [X, hM_eq]
      have ha : 0 ≤ jacksonConst p := (jacksonConst_pos p).le
      have hb : 0 ≤ ((Real.sqrt 2) ^ p / δ) ^ (p + 1) := by positivity
      have hc : 0 ≤ 1 / ε := by positivity
      rw [Real.mul_rpow (mul_nonneg ha hb) hc, Real.mul_rpow ha hb]
      congr 2
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have hne : ((p : ℝ) + 1) ≠ 0 := by positivity
      have hexp : ((p + 1 : ℕ) : ℝ) * (1 / ((p : ℝ) + 1)) = 1 := by
        push_cast; field_simp [hne]
      rw [hexp, Real.rpow_one]
    rw [hX_eval]
    have hfac_nn : 0 ≤ ((Real.sqrt 2) ^ p / δ) * (1 / ε) ^ (1 / ((p : ℝ) + 1)) := by positivity
    calc
      (jacksonConst p) ^ (1 / ((p : ℝ) + 1)) * ((Real.sqrt 2) ^ p / δ) *
          (1 / ε) ^ (1 / ((p : ℝ) + 1))
        = (jacksonConst p) ^ (1 / ((p : ℝ) + 1)) *
            (((Real.sqrt 2) ^ p / δ) * (1 / ε) ^ (1 / ((p : ℝ) + 1))) := by ring
      _ ≤ jacksonConst p * (((Real.sqrt 2) ^ p / δ) * (1 / ε) ^ (1 / ((p : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right hApow hfac_nn
      _ = X₀ := by simp only [X₀]; ring
  refine ⟨hd2, laurentDegree_fourierLaurentPoly_le _ _, ?_, ?_⟩
  · -- Uniform ε-approximation via Jackson's Theorem 6
    intro z
    have hjack := jackson_laurent_rate p
      (periodic_smoothedPhase hδ0 hδpi)
      (contDiff_smoothedPhase hp hδ0 hδpi)
      (lipschitzWith_iteratedDeriv_smoothedPhase hp hδ0 hδpi)
      (smoothedPhaseCircle_exp hδ0 hδpi) hd2 z
    rw [Real.coe_toNNReal _ (by unfold smoothedPhaseLipConst; positivity)] at hjack
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hlog_d : Real.log (d : ℝ) ≤ 4 * Real.log Y :=
      le_trans (Real.log_le_log hd_pos hd_le_real) (four_mul_log_bound hY_ge_e)
    have hXp : M / ε = X ^ (p + 1) := by
      simp only [X, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos hM_pos hε).le]
      have hne : ((p : ℝ) + 1) ≠ 0 := by positivity
      have hexp : 1 / ((p : ℝ) + 1) * ((p + 1 : ℕ) : ℝ) = 1 := by push_cast; field_simp [hne]
      rw [hexp, Real.rpow_one]
    have hXY : X ^ (p + 1) ≤ Y ^ (p + 1) :=
      pow_le_pow_left₀ hX_pos.le (le_max_left _ _) (p + 1)
    have hd_pow : (4 * Y * Real.log Y) ^ (p + 1) ≤ (d : ℝ) ^ (p + 1) :=
      pow_le_pow_left₀ (by positivity) hd_ge_real (p + 1)
    have h4pow : 4 * Real.log Y * Y ^ (p + 1) ≤ (4 * Y * Real.log Y) ^ (p + 1) := by
      have h4_ge : (4 : ℝ) ≤ 4 ^ (p + 1) := by
        have : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ (p + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        simpa using this
      have hlog_pow : Real.log Y ≤ (Real.log Y) ^ (p + 1) := by
        have : (Real.log Y) ^ 1 ≤ (Real.log Y) ^ (p + 1) :=
          pow_le_pow_right₀ hlogY_ge1 (by omega)
        simpa using this
      rw [mul_pow, mul_pow]
      have h1 : 4 * Real.log Y ≤ 4 ^ (p + 1) * (Real.log Y) ^ (p + 1) :=
        mul_le_mul h4_ge hlog_pow (by positivity) (by positivity)
      calc
        4 * Real.log Y * Y ^ (p + 1)
          ≤ (4 ^ (p + 1) * (Real.log Y) ^ (p + 1)) * Y ^ (p + 1) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 4 ^ (p + 1) * Y ^ (p + 1) * (Real.log Y) ^ (p + 1) := by ring
    have hfinal : M * Real.log (d : ℝ) / (d : ℝ) ^ (p + 1) ≤ ε := by
      rw [div_le_iff₀ (pow_pos hd_pos (p + 1))]
      have hM_eq : M = ε * (M / ε) := by field_simp [hε.ne']
      rw [hM_eq, hXp]
      have hstep : X ^ (p + 1) * Real.log (d : ℝ) ≤ (d : ℝ) ^ (p + 1) := by
        calc
          X ^ (p + 1) * Real.log (d : ℝ)
            ≤ Y ^ (p + 1) * (4 * Real.log Y) :=
              mul_le_mul hXY hlog_d (Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega)))
                (by positivity)
          _ = 4 * Real.log Y * Y ^ (p + 1) := by ring
          _ ≤ (4 * Y * Real.log Y) ^ (p + 1) := h4pow
          _ ≤ (d : ℝ) ^ (p + 1) := hd_pow
      calc
        ε * X ^ (p + 1) * Real.log (d : ℝ) = ε * (X ^ (p + 1) * Real.log (d : ℝ)) := by ring
        _ ≤ ε * (d : ℝ) ^ (p + 1) := mul_le_mul_of_nonneg_left hstep hε.le
    calc
      ‖laurentEvalCircle P z - (smoothedPhaseCircle p δ z : ℂ)‖
        ≤ smoothedPhaseLipConst p δ * (jacksonConst p * Real.log (d : ℝ) / (d : ℝ) ^ (p + 1)) :=
          hjack
      _ = M * Real.log (d : ℝ) / (d : ℝ) ^ (p + 1) := by simp only [M]; ring
      _ ≤ ε := hfinal
  · -- Degree upper bound d ≤ 5 * max X₀ e * log(max X₀ e)
    have hY_le : Y ≤ max X₀ (Real.exp 1) := max_le_max_right (Real.exp 1) hX_le_X0
    have hlog_le : Real.log Y ≤ Real.log (max X₀ (Real.exp 1)) := Real.log_le_log hY_pos hY_le
    have h1_le : (1 : ℝ) ≤ Y * Real.log Y := by
      have : (1 : ℝ) ≤ Y := le_trans (by linarith [Real.exp_one_gt_d9]) hY_ge_e
      nlinarith
    calc
      (d : ℝ) ≤ 4 * Y * Real.log Y + 1 := hd_le_real
      _ ≤ 5 * Y * Real.log Y := by linarith
      _ ≤ 5 * max X₀ (Real.exp 1) * Real.log (max X₀ (Real.exp 1)) := by
          have hmul := mul_le_mul hY_le hlog_le (by positivity)
            (le_trans hY_pos.le hY_le)
          linarith

/-- **Theorem 3** (`\label{thm:phase-extraction-jackson-rate}`, `main.tex:261-269`):
for `0 < δ < π` and `ε > 0`, the function `φ̄_δ = phaseApproxCircle δ : Circle → ℝ` can be
`ε`-approximated on `Circle` by a complex Laurent polynomial `P` of degree
`d = Õ(δ⁻¹ √(1 / ε))` (explicitly `d ≤ 5 * max X₁ e * log(max X₁ e)` where
`X₁ = (jacksonConst 1 * √2 / δ) * √(1 / ε)`). -/
theorem theorem_phase_extraction_jackson_rate {δ ε : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi)
    (hε : 0 < ε) :
    let d := approxDegree 1 δ ε
    let P := fourierLaurentPoly (phaseApprox δ) d
    let X₁ := (jacksonConst 1 * Real.sqrt 2 / δ) * Real.sqrt (1 / ε)
    2 ≤ d ∧
    laurentDegree P ≤ d ∧
    (∀ z : Circle, ‖laurentEvalCircle P z - (phaseApproxCircle δ z : ℂ)‖ ≤ ε) ∧
    (d : ℝ) ≤ 5 * max X₁ (Real.exp 1) * Real.log (max X₁ (Real.exp 1)) := by
  have h := theorem_phase_extraction_jackson_rate_enhanced (p := 1) le_rfl hδ0 hδpi hε
  have hsqrt : (1 / ε) ^ (1 / ((1 : ℝ) + 1)) = Real.sqrt (1 / ε) := by
    rw [Real.sqrt_eq_rpow]; norm_num
  simpa only [phaseApprox, phaseApproxCircle, pow_one, Nat.cast_one, hsqrt] using h

end Papers.arxiv_2303_11077

