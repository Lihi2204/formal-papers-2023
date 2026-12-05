module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell and Paul Levrie, "On two-term
   hypergeometric recursions with free lower parameters", arXiv:2305.00626,
   https://arxiv.org/abs/2305.00626. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00626.SeedEvaluations

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Catalan-Constant and Kummer `₂F₁(-1)` Seed Evaluations

This module establishes the Catalan-constant seed
`∑' k, (1/2)_k (1)_k / (3/2)_k^2 = 2 * catalanConst` (used in Example 4.4 of Campbell and Levrie,
`arXiv:2305.00626`) and Kummer's `₂F₁(a, b; a - b + 1; -1)` summation theorem in ascending
Pochhammer form (used in Examples 4.41–4.43).

## Main declarations

* `Papers.arxiv_2305_00626.tsum_poch_half_one_div_three_halves_sq`.
* `Papers.arxiv_2305_00626.tsum_alt_poch_kummer_of_pos`,
  `Papers.arxiv_2305_00626.tsum_alt_poch_kummer_shift_b`.

## Source correspondence

* `FreeV48.tex` (`arXiv:2305.00626`):
  - Section 4.1 (Example 4.4 seed evaluation): `tsum_poch_half_one_div_three_halves_sq`.
  - Section 4.8 (Examples 4.41–4.43 seed evaluations): `tsum_alt_poch_kummer_of_pos`,
    `tsum_alt_poch_kummer_shift_b`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped Interval Nat Topology

namespace Papers.arxiv_2305_00626

/-! ### Catalan-constant seed evaluation for Family 1 -/

section CatalanSeed

private lemma poch_half_div_three_halves (k : ℕ) :
    poch (1 / 2) k / poch (3 / 2) k = 1 / (2 * (k : ℝ) + 1) := by
  have h1 := poch_succ (1 / 2) k
  have h2 := poch_succ_left (1 / 2) k
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at h2
  have hp : poch (3 / 2) k ≠ 0 := (poch_pos (by norm_num) k).ne'
  have hk : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hp, hk]
  linarith

private lemma integral_arctan_div_id_eq_catalan :
    ∫ u in (0 : ℝ)..1, Real.arctan u / u = catalanConst := by
  have hrem_bound : ∀ N : ℕ, ∀ u ∈ Ioo (0 : ℝ) 1,
      |Real.arctan u / u - ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * u ^ (2 * m) / (2 * (m : ℝ) + 1)| ≤
        1 / (2 * (N : ℝ) + 1) := by
    intro N u hu
    have hgeom : ∀ M : ℕ, ∀ x : ℝ,
        (1 + x ^ 2) * (∑ m ∈ Finset.range M, (-1 : ℝ) ^ m * x ^ (2 * m)) =
          1 - (-1 : ℝ) ^ M * x ^ (2 * M) := by
      intro M x
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ (-1 : ℝ) M,
          show 2 * (M + 1) = (2 * M + 1) + 1 by ring, pow_succ x (2 * M + 1), pow_succ x (2 * M)]
        ring
    let rem : ℝ → ℝ := fun x ↦
      Real.arctan x - ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * x ^ (2 * m + 1) / (2 * (m : ℝ) + 1)
    have hrem0 : rem 0 = 0 := by simp [rem]
    have hrem_deriv : ∀ x : ℝ,
        HasDerivAt rem ((-1 : ℝ) ^ N * x ^ (2 * N) / (1 + x ^ 2)) x := by
      intro x
      have hsum_deriv : HasDerivAt
          (fun t : ℝ ↦ ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * t ^ (2 * m + 1) / (2 * (m : ℝ) + 1))
          (∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * x ^ (2 * m)) x := by
        have h := HasDerivAt.sum (u := Finset.range N)
          (A := fun m (t : ℝ) ↦ (-1 : ℝ) ^ m * t ^ (2 * m + 1) / (2 * (m : ℝ) + 1))
          (A' := fun m ↦ (-1 : ℝ) ^ m * x ^ (2 * m))
          (x := x) fun m _ ↦ by
            have hd := ((hasDerivAt_pow (2 * m + 1) x).const_mul ((-1 : ℝ) ^ m)).div_const
              (2 * (m : ℝ) + 1)
            refine hd.congr_deriv ?_
            have hm : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
            push_cast
            field_simp [hm]
        convert h using 1
        ext t; simp
      refine ((Real.hasDerivAt_arctan x).sub hsum_deriv).congr_deriv ?_
      have h1x : 1 + x ^ 2 ≠ 0 := by positivity
      have hg := hgeom N x
      field_simp [h1x]
      linarith
    have hint_rem : IntervalIntegrable
        (fun t : ℝ ↦ (-1 : ℝ) ^ N * t ^ (2 * N) / (1 + t ^ 2)) volume 0 u :=
      Continuous.intervalIntegrable (μ := volume)
        ((by fun_prop : Continuous fun t : ℝ ↦ (-1 : ℝ) ^ N * t ^ (2 * N)).div
          (by fun_prop) fun t ↦ by positivity) 0 u
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hrem_deriv x) hint_rem
    rw [hrem0, sub_zero] at hftc
    have hrem_abs : |rem u| ≤ u ^ (2 * N + 1) / (2 * (N : ℝ) + 1) := by
      rw [← hftc]
      calc |∫ t in (0 : ℝ)..u, (-1 : ℝ) ^ N * t ^ (2 * N) / (1 + t ^ 2)|
          ≤ ∫ t in (0 : ℝ)..u, ‖(-1 : ℝ) ^ N * t ^ (2 * N) / (1 + t ^ 2)‖ :=
            intervalIntegral.abs_integral_le_integral_abs hu.1.le
        _ ≤ ∫ t in (0 : ℝ)..u, t ^ (2 * N) := by
            refine intervalIntegral.integral_mono_on hu.1.le hint_rem.norm
              (Continuous.intervalIntegrable (μ := volume) (by continuity) 0 u) fun t ht ↦ ?_
            rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_nonneg (pow_nonneg ht.1 _), abs_of_pos (by positivity : 0 < 1 + t ^ 2)]
            exact div_le_self (pow_nonneg ht.1 _) (by nlinarith)
        _ = u ^ (2 * N + 1) / (2 * (N : ℝ) + 1) := by
            rw [integral_pow, zero_pow (Nat.succ_ne_zero (2 * N)), sub_zero]
            push_cast; ring
    have hu0 : u ≠ 0 := hu.1.ne'
    have hdiv_eq : Real.arctan u / u -
        ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * u ^ (2 * m) / (2 * (m : ℝ) + 1) = rem u / u := by
      dsimp only [rem]
      rw [sub_div, Finset.sum_div]
      refine congrArg (Real.arctan u / u - ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
      rw [pow_succ]; field_simp [hu0]
    rw [hdiv_eq, abs_div, abs_of_pos hu.1]
    calc |rem u| / u ≤ (u ^ (2 * N + 1) / (2 * (N : ℝ) + 1)) / u :=
          div_le_div_of_nonneg_right hrem_abs hu.1.le
      _ = u ^ (2 * N) / (2 * (N : ℝ) + 1) := by
          rw [pow_succ]; field_simp [hu0]
      _ ≤ 1 / (2 * (N : ℝ) + 1) :=
          div_le_div_of_nonneg_right (pow_le_one₀ hu.1.le hu.2.le) (by positivity)
  have hint_arctan : IntervalIntegrable (fun u : ℝ ↦ Real.arctan u / u) volume 0 1 := by
    refine intervalIntegrable_const (c := (1 : ℝ)).mono_fun'
      (Measurable.aestronglyMeasurable (by measurability)) ?_
    change ∀ᵐ u ∂volume.restrict (Ι 0 1), ‖Real.arctan u / u‖ ≤ 1
    rw [ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le zero_le_one]
    refine Filter.Eventually.of_forall fun u hu ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.arctan_nonneg.mpr hu.1.le) hu.1.le),
      div_le_one hu.1]
    exact Real.arctan_le_self hu.1.le
  have hint_term : ∀ m : ℕ, IntervalIntegrable
      (fun u : ℝ ↦ (-1 : ℝ) ^ m * u ^ (2 * m) / (2 * (m : ℝ) + 1)) volume 0 1 := fun _ ↦
    Continuous.intervalIntegrable (μ := volume) (by continuity) 0 1
  have hpart_int : ∀ N : ℕ,
      ∫ u in (0 : ℝ)..1, (∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * u ^ (2 * m) / (2 * (m : ℝ) + 1)) =
        ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ 2 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      simp_rw [Finset.sum_range_succ]
      rw [intervalIntegral.integral_add (by
        have hsum_int : ∀ M : ℕ, IntervalIntegrable
            (fun u : ℝ ↦ ∑ m ∈ Finset.range M, (-1 : ℝ) ^ m * u ^ (2 * m) / (2 * (m : ℝ) + 1))
            volume 0 1 := by
          intro M
          induction M with
          | zero => simp
          | succ M ihM =>
            simp_rw [Finset.sum_range_succ]
            exact ihM.add (hint_term M)
        exact hsum_int N) (hint_term N), ih]
      refine congrArg (_ + ·) ?_
      have h1 : (fun u : ℝ ↦ (-1 : ℝ) ^ N * u ^ (2 * N) / (2 * (N : ℝ) + 1)) =
          fun u : ℝ ↦ ((-1 : ℝ) ^ N / (2 * (N : ℝ) + 1)) * u ^ (2 * N) := by ext u; ring
      rw [h1, intervalIntegral.integral_const_mul, integral_pow,
        zero_pow (Nat.succ_ne_zero (2 * N)), one_pow, sub_zero]
      push_cast
      have hm : 2 * (N : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm]
  have hdiff_lim : Tendsto (fun N : ℕ ↦
      (∫ u in (0 : ℝ)..1, Real.arctan u / u) -
        ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hint_sum_fn : ∀ N : ℕ, IntervalIntegrable
        (fun u : ℝ ↦ ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * u ^ (2 * m) / (2 * (m : ℝ) + 1))
        volume 0 1 := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add (hint_term N)
    refine squeeze_zero (g := fun N : ℕ ↦ 1 / (2 * (N : ℝ) + 1))
      (fun _ ↦ abs_nonneg _) (fun N ↦ ?_) ?_
    · rw [Function.comp_apply, ← hpart_int N,
        ← intervalIntegral.integral_sub hint_arctan (hint_sum_fn N)]
      calc |∫ u in (0 : ℝ)..1, (Real.arctan u / u -
              ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * u ^ (2 * m) / (2 * (m : ℝ) + 1))|
          ≤ ∫ u in (0 : ℝ)..1, ‖Real.arctan u / u -
              ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * u ^ (2 * m) / (2 * (m : ℝ) + 1)‖ :=
            intervalIntegral.abs_integral_le_integral_abs zero_le_one
        _ ≤ ∫ _ in (0 : ℝ)..1, (1 / (2 * (N : ℝ) + 1)) := by
            refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
              (hint_arctan.sub (hint_sum_fn N)).norm
              intervalIntegrable_const fun u hu ↦ ?_
            rw [Real.norm_eq_abs]; exact hrem_bound N u hu
        _ = 1 / (2 * (N : ℝ) + 1) := by simp
    · exact tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)).atTop_add tendsto_const_nhds)
  have hsub := (tendsto_const_nhds (x := ∫ u in (0 : ℝ)..1, Real.arctan u / u)).sub hdiff_lim
  rw [sub_zero] at hsub
  have hlim1 : Tendsto (fun N : ℕ ↦
      ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ 2)
      atTop (𝓝 (∫ u in (0 : ℝ)..1, Real.arctan u / u)) :=
    hsub.congr fun N ↦ by ring
  rw [catalanConst_def]
  exact tendsto_nhds_unique hlim1 summable_catalan_term.hasSum.tendsto_sum_nat

private lemma integral_neg_log_div_one_add_sq_eq_catalan :
    ∫ v in (0 : ℝ)..1, (-Real.log v) / (1 + v ^ 2) = catalanConst := by
  let G : ℝ → ℝ := fun v ↦
    -Real.log v * Real.arctan v + ∫ t in (0 : ℝ)..v, Real.arctan t / t
  have hint_atan : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ ↦ Real.arctan t / t) volume a b := by
    intro a b
    refine intervalIntegrable_const (c := (1 : ℝ)).mono_fun'
      (Measurable.aestronglyMeasurable (by measurability)) ?_
    change ∀ᵐ t ∂volume.restrict (Ι a b), ‖Real.arctan t / t‖ ≤ 1
    rw [ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall fun t _ ↦ ?_
    rw [Real.norm_eq_abs]
    by_cases ht0 : t = 0
    · simp [ht0]
    · rcases lt_trichotomy t 0 with hneg | rfl | hpos
      · rw [abs_div, abs_of_neg hneg, abs_of_nonpos (Real.arctan_le_zero.mpr hneg.le),
          div_le_one (by linarith)]
        have := Real.arctan_le_self (by linarith : 0 ≤ -t)
        rw [Real.arctan_neg] at this; linarith
      · exact False.elim (ht0 rfl)
      · rw [abs_div, abs_of_pos hpos, abs_of_nonneg (Real.arctan_nonneg.mpr hpos.le),
          div_le_one hpos]
        exact Real.arctan_le_self hpos.le
  have hG_deriv : ∀ v ∈ Ioo (0 : ℝ) 1,
      HasDerivAt G ((-Real.log v) / (1 + v ^ 2)) v := by
    intro v hv
    have hv0 : v ≠ 0 := hv.1.ne'
    have h1 : HasDerivAt (fun s : ℝ ↦ -Real.log s * Real.arctan s)
        (-(1 / v) * Real.arctan v + (-Real.log v) * (1 + v ^ 2)⁻¹) v := by
      refine (((Real.hasDerivAt_log hv0).neg).mul (Real.hasDerivAt_arctan v)).congr_deriv ?_
      simp only [Pi.neg_apply]; field_simp [hv0]
    have h2 : HasDerivAt (fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, Real.arctan t / t)
        (Real.arctan v / v) v :=
      intervalIntegral.integral_hasDerivAt_right (hint_atan 0 v)
        ((by measurability : StronglyMeasurable fun t : ℝ ↦ Real.arctan t / t)
          |>.stronglyMeasurableAtFilter)
        (Real.continuous_arctan.continuousAt.div continuousAt_id hv0)
    refine (h1.add h2).congr_deriv ?_
    have h1v : 1 + v ^ 2 ≠ 0 := by positivity
    field_simp [hv0, h1v]; ring
  have hG_lim0 : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun v : ℝ ↦ -Real.log v * Real.arctan v) (𝓝[>] 0) (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      refine squeeze_zero' (g := fun v : ℝ ↦ |v * Real.log v|)
        (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with v hv
        rw [Function.comp_apply, abs_mul, abs_neg, abs_of_nonneg (Real.arctan_nonneg.mpr hv.le),
          abs_mul, abs_of_pos hv]
        calc |Real.log v| * Real.arctan v
            ≤ |Real.log v| * v :=
              mul_le_mul_of_nonneg_left (Real.arctan_le_self hv.le) (abs_nonneg _)
          _ = v * |Real.log v| := by ring
      · have h0 : Tendsto (fun v : ℝ ↦ |v * Real.log v|) (𝓝[>] 0) (𝓝 |0 * Real.log 0|) :=
          ((Real.continuous_mul_log.tendsto 0).abs).mono_left nhdsWithin_le_nhds
        simpa using h0
    have h2 : Tendsto (fun v : ℝ ↦ ∫ t in (0 : ℝ)..v, Real.arctan t / t) (𝓝 0) (𝓝 0) := by
      simpa using (intervalIntegral.continuous_primitive hint_atan 0).tendsto 0
    simpa [G] using h1.add (h2.mono_left nhdsWithin_le_nhds)
  have hG_lim1 : Tendsto G (𝓝[<] 1) (𝓝 catalanConst) := by
    have h1 : Tendsto (fun v : ℝ ↦ -Real.log v * Real.arctan v) (𝓝 1) (𝓝 0) := by
      have hc : ContinuousAt (fun v : ℝ ↦ -Real.log v * Real.arctan v) 1 :=
        (Real.continuousAt_log one_ne_zero).neg.mul Real.continuous_arctan.continuousAt
      simpa using hc.tendsto
    have h2 : Tendsto (fun v : ℝ ↦ ∫ t in (0 : ℝ)..v, Real.arctan t / t) (𝓝 1)
        (𝓝 (∫ t in (0 : ℝ)..1, Real.arctan t / t)) :=
      (intervalIntegral.continuous_primitive hint_atan 0).tendsto 1
    rw [integral_arctan_div_id_eq_catalan] at h2
    simpa [G] using (h1.add h2).mono_left nhdsWithin_le_nhds
  have hint_log : IntervalIntegrable (fun v : ℝ ↦ (-Real.log v) / (1 + v ^ 2)) volume 0 1 := by
    have hlog_int : IntervalIntegrable (fun v : ℝ ↦ -Real.log v) volume 0 1 :=
      intervalIntegral.intervalIntegrable_log'.neg
    refine hlog_int.mono_fun' (Measurable.aestronglyMeasurable (by measurability)) ?_
    change ∀ᵐ v ∂volume.restrict (Ι 0 1), ‖(-Real.log v) / (1 + v ^ 2)‖ ≤ -Real.log v
    rw [ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le zero_le_one]
    refine Filter.Eventually.of_forall fun v hv ↦ ?_
    have hlog_nonpos : Real.log v ≤ 0 := Real.log_nonpos hv.1.le hv.2
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
    exact div_le_self (by linarith) (by nlinarith)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hG_deriv
    hint_log hG_lim0 hG_lim1]
  ring

private lemma integral_log_ratio_div_one_add_sq_eq_catalan :
    ∫ u in (0 : ℝ)..1, Real.log ((1 + u) / (1 - u)) / (1 + u ^ 2) = catalanConst := by
  let G : ℝ → ℝ := fun v ↦
    -Real.log v * Real.arctan v + ∫ t in (0 : ℝ)..v, Real.arctan t / t
  have hint_atan : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ ↦ Real.arctan t / t) volume a b := by
    intro a b
    refine intervalIntegrable_const (c := (1 : ℝ)).mono_fun'
      (Measurable.aestronglyMeasurable (by measurability)) ?_
    change ∀ᵐ t ∂volume.restrict (Ι a b), ‖Real.arctan t / t‖ ≤ 1
    rw [ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall fun t _ ↦ ?_
    rw [Real.norm_eq_abs]
    by_cases ht0 : t = 0
    · simp [ht0]
    · rcases lt_trichotomy t 0 with hneg | rfl | hpos
      · rw [abs_div, abs_of_neg hneg, abs_of_nonpos (Real.arctan_le_zero.mpr hneg.le),
          div_le_one (by linarith)]
        have := Real.arctan_le_self (by linarith : 0 ≤ -t)
        rw [Real.arctan_neg] at this; linarith
      · exact False.elim (ht0 rfl)
      · rw [abs_div, abs_of_pos hpos, abs_of_nonneg (Real.arctan_nonneg.mpr hpos.le),
          div_le_one hpos]
        exact Real.arctan_le_self hpos.le
  have hG_deriv : ∀ v ∈ Ioo (0 : ℝ) 1,
      HasDerivAt G ((-Real.log v) / (1 + v ^ 2)) v := by
    intro v hv
    have hv0 : v ≠ 0 := hv.1.ne'
    have h1 : HasDerivAt (fun s : ℝ ↦ -Real.log s * Real.arctan s)
        (-(1 / v) * Real.arctan v + (-Real.log v) * (1 + v ^ 2)⁻¹) v := by
      refine (((Real.hasDerivAt_log hv0).neg).mul (Real.hasDerivAt_arctan v)).congr_deriv ?_
      simp only [Pi.neg_apply]; field_simp [hv0]
    have h2 : HasDerivAt (fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, Real.arctan t / t)
        (Real.arctan v / v) v :=
      intervalIntegral.integral_hasDerivAt_right (hint_atan 0 v)
        ((by measurability : StronglyMeasurable fun t : ℝ ↦ Real.arctan t / t)
          |>.stronglyMeasurableAtFilter)
        (Real.continuous_arctan.continuousAt.div continuousAt_id hv0)
    refine (h1.add h2).congr_deriv ?_
    have h1v : 1 + v ^ 2 ≠ 0 := by positivity
    field_simp [hv0, h1v]; ring
  let g : ℝ → ℝ := fun u ↦ (1 - u) / (1 + u)
  let H : ℝ → ℝ := fun u ↦ -G (g u)
  have hg_maps : ∀ u ∈ Ioo (0 : ℝ) 1, g u ∈ Ioo (0 : ℝ) 1 := by
    intro u hu
    have h1u : 0 < 1 + u := by linarith [hu.1]
    dsimp only [g]
    refine ⟨div_pos (by linarith [hu.2]) h1u, ?_⟩
    rw [div_lt_one h1u]; linarith [hu.1]
  have hH_deriv : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivAt H (Real.log ((1 + u) / (1 - u)) / (1 + u ^ 2)) u := by
    intro u hu
    have h1u : 1 + u ≠ 0 := by linarith [hu.1]
    have h1mu : 1 - u ≠ 0 := by linarith [hu.2]
    have h1u2 : 1 + u ^ 2 ≠ 0 := by positivity
    have hg_d : HasDerivAt g (-2 / (1 + u) ^ 2) u := by
      refine (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).div
        ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)) h1u).congr_deriv ?_
      simp only [Pi.add_apply, Pi.sub_apply, id_eq]; field_simp [h1u]; ring
    have hGg : HasDerivAt (fun s : ℝ ↦ G (g s))
        (((-Real.log (g u)) / (1 + g u ^ 2)) * (-2 / (1 + u) ^ 2)) u :=
      (hG_deriv (g u) (hg_maps u hu)).comp u hg_d
    refine hGg.neg.congr_deriv ?_
    have hratio : (1 + u) / (1 - u) = (g u)⁻¹ := by
      dsimp only [g]; field_simp [h1u, h1mu]
    rw [hratio, Real.log_inv]
    dsimp only [g]
    field_simp [h1u, h1u2]; ring
  have hH_lim0 : Tendsto H (𝓝[>] 0) (𝓝 (-catalanConst)) := by
    have hg_cont0 : ContinuousAt g 0 := by
      dsimp only [g]
      fun_prop (disch := norm_num)
    have hg_tend : Tendsto g (𝓝[>] 0) (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within g
        ((hg_cont0.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by simp [g])) ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
      exact (hg_maps u hu).2
    have hG_lim1 : Tendsto G (𝓝[<] 1) (𝓝 catalanConst) := by
      have h1 : Tendsto (fun v : ℝ ↦ -Real.log v * Real.arctan v) (𝓝 1) (𝓝 0) := by
        have hc : ContinuousAt (fun v : ℝ ↦ -Real.log v * Real.arctan v) 1 :=
          (Real.continuousAt_log one_ne_zero).neg.mul Real.continuous_arctan.continuousAt
        simpa using hc.tendsto
      have h2 : Tendsto (fun v : ℝ ↦ ∫ t in (0 : ℝ)..v, Real.arctan t / t) (𝓝 1)
          (𝓝 (∫ t in (0 : ℝ)..1, Real.arctan t / t)) :=
        (intervalIntegral.continuous_primitive hint_atan 0).tendsto 1
      rw [integral_arctan_div_id_eq_catalan] at h2
      simpa [G] using (h1.add h2).mono_left nhdsWithin_le_nhds
    simpa [H] using (hG_lim1.comp hg_tend).neg
  have hH_lim1 : Tendsto H (𝓝[<] 1) (𝓝 0) := by
    have hg_cont1 : ContinuousAt g 1 := by
      dsimp only [g]
      fun_prop (disch := norm_num)
    have hg_tend : Tendsto g (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within g
        ((hg_cont1.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by simp [g])) ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
      exact (hg_maps u hu).1
    have hG_lim0 : Tendsto G (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun v : ℝ ↦ -Real.log v * Real.arctan v) (𝓝[>] 0) (𝓝 0) := by
        rw [tendsto_zero_iff_abs_tendsto_zero]
        refine squeeze_zero' (g := fun v : ℝ ↦ |v * Real.log v|)
          (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with v hv
          rw [Function.comp_apply, abs_mul, abs_neg, abs_of_nonneg (Real.arctan_nonneg.mpr hv.le),
            abs_mul, abs_of_pos hv]
          calc |Real.log v| * Real.arctan v
              ≤ |Real.log v| * v :=
                mul_le_mul_of_nonneg_left (Real.arctan_le_self hv.le) (abs_nonneg _)
            _ = v * |Real.log v| := by ring
        · have h0 : Tendsto (fun v : ℝ ↦ |v * Real.log v|) (𝓝[>] 0) (𝓝 |0 * Real.log 0|) :=
            ((Real.continuous_mul_log.tendsto 0).abs).mono_left nhdsWithin_le_nhds
          simpa using h0
      have h2 : Tendsto (fun v : ℝ ↦ ∫ t in (0 : ℝ)..v, Real.arctan t / t) (𝓝 0) (𝓝 0) := by
        simpa using (intervalIntegral.continuous_primitive hint_atan 0).tendsto 0
      simpa [G] using h1.add (h2.mono_left nhdsWithin_le_nhds)
    simpa [H] using (hG_lim0.comp hg_tend).neg
  have hint_log_ratio : IntervalIntegrable
      (fun u : ℝ ↦ Real.log ((1 + u) / (1 - u)) / (1 + u ^ 2)) volume 0 1 := by
    have hsub : IntervalIntegrable (fun u : ℝ ↦ Real.log (1 - u)) volume 0 1 := by
      simpa using
        ((intervalIntegral.intervalIntegrable_log' (a := 1 - 1) (b := 1 - 0)).comp_sub_left
          (1 : ℝ)).symm
    have hdom : IntervalIntegrable (fun u : ℝ ↦ Real.log 2 - Real.log (1 - u)) volume 0 1 :=
      intervalIntegrable_const.sub hsub
    refine hdom.mono_fun' (Measurable.aestronglyMeasurable (by measurability)) ?_
    change ∀ᵐ u ∂volume.restrict (Ι 0 1),
      ‖Real.log ((1 + u) / (1 - u)) / (1 + u ^ 2)‖ ≤ Real.log 2 - Real.log (1 - u)
    rw [ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le zero_le_one]
    refine Filter.Eventually.of_forall fun u hu ↦ ?_
    by_cases hu1 : u = 1
    · subst hu1; simp [Real.log_nonneg one_le_two]
    · have hu_lt1 : u < 1 := lt_of_le_of_ne hu.2 hu1
      have h1u : 0 < 1 - u := by linarith
      have h1pu : 0 < 1 + u := by linarith [hu.1]
      have hratio_ge1 : 1 ≤ (1 + u) / (1 - u) := by
        rw [one_le_div h1u]; linarith [hu.1]
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.log_nonneg hratio_ge1) (by positivity)),
        Real.log_div h1pu.ne' h1u.ne']
      calc (Real.log (1 + u) - Real.log (1 - u)) / (1 + u ^ 2)
          ≤ Real.log (1 + u) - Real.log (1 - u) :=
            div_le_self (by linarith [Real.log_nonneg (by linarith [hu.1] : 1 ≤ 1 + u),
              Real.log_nonpos h1u.le (by linarith [hu.1])]) (by nlinarith)
        _ ≤ Real.log 2 - Real.log (1 - u) := by
            gcongr; linarith [hu.2]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hH_deriv
    hint_log_ratio hH_lim0 hH_lim1]
  ring

/-- Seed evaluation `∑' k, (1/2)_k (1)_k / (3/2)_k^2 = 2 * catalanConst`. -/
theorem tsum_poch_half_one_div_three_halves_sq :
    ∑' k : ℕ, poch (1 / 2) k * poch 1 k / (poch (3 / 2) k) ^ 2 = 2 * catalanConst := by
  have hterm_int : ∀ k : ℕ,
      poch (1 / 2) k * poch 1 k / (poch (3 / 2) k) ^ 2 =
        ∫ u in (0 : ℝ)..1, (2 / (2 * (k : ℝ) + 1)) *
          ((2 * u / (1 + u ^ 2)) ^ (2 * k) * (2 * u / (1 + u ^ 2) ^ 2)) := by
    intro k
    have hb := TauCeti.integral_rpow_mul_one_sub_rpow (a := (k : ℝ) + 1) (b := (k : ℝ) + 1)
      (by positivity) (by positivity)
    rw [add_sub_cancel_right, ProbabilityTheory.beta] at hb
    have hbeta_eq : poch 1 k / poch (3 / 2) k = ∫ t in (0 : ℝ)..1, (4 * t * (1 - t)) ^ k := by
      have hpow : (fun t : ℝ ↦ (4 * t * (1 - t)) ^ k) =
          fun t : ℝ ↦ (4 : ℝ) ^ k * (t ^ (k : ℝ) * (1 - t) ^ (k : ℝ)) := by
        ext t; simp only [Real.rpow_natCast]
        rw [show (4 : ℝ) * t * (1 - t) = 4 * (t * (1 - t)) by ring, mul_pow, mul_pow]
      have hG2 : Real.Gamma ((k : ℝ) + 1 + ((k : ℝ) + 1)) = ((2 * k + 1)! : ℝ) := by
        have hcast : (k : ℝ) + 1 + ((k : ℝ) + 1) = ((2 * k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hcast, Real.Gamma_nat_eq_factorial]
      have hG1 : Real.Gamma ((k : ℝ) + 1) = (k ! : ℝ) := Real.Gamma_nat_eq_factorial k
      rw [hpow, intervalIntegral.integral_const_mul, hb, poch_one_eq_factorial,
        poch_three_halves_eq, hG2, hG1]
      have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
      have hfac2 : ((2 * k + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * k + 1).factorial_ne_zero
      field_simp [h4, hfac2]
    have hsymm : ∫ t in (0 : ℝ)..1, (4 * t * (1 - t)) ^ k =
        2 * ∫ t in (0 : ℝ)..(1 / 2), (4 * t * (1 - t)) ^ k := by
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (f := fun t : ℝ ↦ (4 * t * (1 - t)) ^ k)
        (a := (0 : ℝ)) (b := 1 / 2) (c := 1)
        (Continuous.intervalIntegrable (μ := volume) (by continuity) 0 (1 / 2))
        (Continuous.intervalIntegrable (μ := volume) (by continuity) (1 / 2) 1)).symm
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun s : ℝ ↦ (4 * s * (1 - s)) ^ k) (1 : ℝ) (a := (1 / 2 : ℝ)) (b := 1)
      rw [show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hcomp
      have hcongr : (∫ x in (1 / 2 : ℝ)..1, (4 * (1 - x) * (1 - (1 - x))) ^ k) =
          ∫ t in (1 / 2 : ℝ)..1, (4 * t * (1 - t)) ^ k :=
        intervalIntegral.integral_congr fun x _ ↦ by ring_nf
      rw [hsplit, ← hcongr, hcomp]
      ring
    have hcont_den : Continuous fun u : ℝ ↦ (1 + u ^ 2) ^ 2 := by fun_prop
    have hcont_f' : Continuous fun u : ℝ ↦ 2 * u / (1 + u ^ 2) ^ 2 :=
      (by fun_prop : Continuous fun u : ℝ ↦ 2 * u).div hcont_den fun u ↦ by positivity
    have hcomp := intervalIntegral.integral_comp_mul_deriv
      (f := fun u : ℝ ↦ u ^ 2 / (1 + u ^ 2))
      (f' := fun u : ℝ ↦ 2 * u / (1 + u ^ 2) ^ 2)
      (g := fun t : ℝ ↦ (4 * t * (1 - t)) ^ k)
      (a := (0 : ℝ)) (b := 1)
      (fun u _ ↦ by
        have h1u : 1 + u ^ 2 ≠ 0 := by positivity
        refine (((hasDerivAt_pow 2 u).div ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_pow 2 u))
          h1u)).congr_deriv ?_
        simp only [Pi.add_apply]; field_simp [h1u]; ring)
      hcont_f'.continuousOn
      (by continuity)
    simp only [Function.comp_apply] at hcomp
    rw [show (0 : ℝ) ^ 2 / (1 + (0 : ℝ) ^ 2) = 0 by norm_num,
      show (1 : ℝ) ^ 2 / (1 + (1 : ℝ) ^ 2) = 1 / 2 by norm_num] at hcomp
    have hcomp' : (∫ u in (0 : ℝ)..1,
        (4 * (u ^ 2 / (1 + u ^ 2)) * (1 - u ^ 2 / (1 + u ^ 2))) ^ k * (2 * u / (1 + u ^ 2) ^ 2)) =
        ∫ t in (0 : ℝ)..(1 / 2), (4 * t * (1 - t)) ^ k := hcomp
    have hcongr_u : (∫ u in (0 : ℝ)..1,
        (2 * u / (1 + u ^ 2)) ^ (2 * k) * (2 * u / (1 + u ^ 2) ^ 2)) =
        ∫ u in (0 : ℝ)..1,
          (4 * (u ^ 2 / (1 + u ^ 2)) * (1 - u ^ 2 / (1 + u ^ 2))) ^ k *
            (2 * u / (1 + u ^ 2) ^ 2) := by
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      have h1u : 1 + u ^ 2 ≠ 0 := by positivity
      have h4u : 4 * (u ^ 2 / (1 + u ^ 2)) * (1 - u ^ 2 / (1 + u ^ 2)) =
          (2 * u / (1 + u ^ 2)) ^ 2 := by field_simp [h1u]; ring
      rw [h4u, ← pow_mul]
    rw [intervalIntegral.integral_const_mul, hcongr_u, hcomp',
      show poch (1 / 2) k * poch 1 k / (poch (3 / 2) k) ^ 2 =
        (poch (1 / 2) k / poch (3 / 2) k) * (poch 1 k / poch (3 / 2) k) by ring,
      poch_half_div_three_halves, hbeta_eq, hsymm]
    ring
  have hs_dom : Summable (fun k : ℕ ↦ poch (1 / 2) k * poch 1 k / (poch (3 / 2) k) ^ 2) :=
    (summable_poch_two_div_two (a := 1 / 2) (b := 1) (c := 3 / 2) (d := 3 / 2)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity) (by norm_num)).congr fun k ↦ by ring
  have hcont_term : ∀ k : ℕ, Continuous fun u : ℝ ↦ (2 / (2 * (k : ℝ) + 1)) *
      ((2 * u / (1 + u ^ 2)) ^ (2 * k) * (2 * u / (1 + u ^ 2) ^ 2)) := fun k ↦ by
    have h1 : Continuous fun u : ℝ ↦ 1 + u ^ 2 := by fun_prop
    have h2 : Continuous fun u : ℝ ↦ (1 + u ^ 2) ^ 2 := by fun_prop
    have h3 : Continuous fun u : ℝ ↦ 2 * u / (1 + u ^ 2) :=
      (by fun_prop : Continuous fun u : ℝ ↦ 2 * u).div h1 fun u ↦ by positivity
    have h4 : Continuous fun u : ℝ ↦ 2 * u / (1 + u ^ 2) ^ 2 :=
      (by fun_prop : Continuous fun u : ℝ ↦ 2 * u).div h2 fun u ↦ by positivity
    exact continuous_const.mul ((h3.pow (2 * k)).mul h4)
  have hsum_int :
      (∫ u in Ioc (0 : ℝ) 1, ∑' k : ℕ, (2 / (2 * (k : ℝ) + 1)) *
        ((2 * u / (1 + u ^ 2)) ^ (2 * k) * (2 * u / (1 + u ^ 2) ^ 2))) =
        ∑' k : ℕ, ∫ u in Ioc (0 : ℝ) 1, (2 / (2 * (k : ℝ) + 1)) *
          ((2 * u / (1 + u ^ 2)) ^ (2 * k) * (2 * u / (1 + u ^ 2) ^ 2)) := by
    refine integral_tsum (fun k ↦ (hcont_term k).aestronglyMeasurable) ?_
    have hnorm_eq : ∀ k : ℕ,
        (∫⁻ u in Ioc (0 : ℝ) 1, ‖(2 / (2 * (k : ℝ) + 1)) *
          ((2 * u / (1 + u ^ 2)) ^ (2 * k) * (2 * u / (1 + u ^ 2) ^ 2))‖ₑ) =
          ENNReal.ofReal (poch (1 / 2) k * poch 1 k / (poch (3 / 2) k) ^ 2) := fun k ↦ by
      have hint_k : IntegrableOn (fun u : ℝ ↦ (2 / (2 * (k : ℝ) + 1)) *
          ((2 * u / (1 + u ^ 2)) ^ (2 * k) * (2 * u / (1 + u ^ 2) ^ 2))) (Ioc 0 1) :=
        (hcont_term k).integrableOn_Ioc
      have hnn : ∀ u ∈ Ioc (0 : ℝ) 1, 0 ≤ (2 / (2 * (k : ℝ) + 1)) *
          ((2 * u / (1 + u ^ 2)) ^ (2 * k) * (2 * u / (1 + u ^ 2) ^ 2)) := fun u hu ↦ by
        have hu0 := hu.1.le; positivity
      have hcongr : (∫⁻ u in Ioc (0 : ℝ) 1, ‖(2 / (2 * (k : ℝ) + 1)) *
            ((2 * u / (1 + u ^ 2)) ^ (2 * k) * (2 * u / (1 + u ^ 2) ^ 2))‖ₑ) =
          ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal ((2 / (2 * (k : ℝ) + 1)) *
            ((2 * u / (1 + u ^ 2)) ^ (2 * k) * (2 * u / (1 + u ^ 2) ^ 2))) :=
        setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ Real.eNorm_of_nonneg (hnn u hu)
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_k
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hnn)),
        ← intervalIntegral.integral_of_le zero_le_one, ← hterm_int k]
    simp_rw [hnorm_eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by
      have hp1 : 0 < poch (1 / 2) k := poch_pos (by norm_num) k
      have hp2 : 0 < poch 1 k := poch_pos zero_lt_one k
      positivity) hs_dom]
    exact ENNReal.ofReal_lt_top.ne
  have htsum_eq_ae :
      (fun u : ℝ ↦ ∑' k : ℕ, (2 / (2 * (k : ℝ) + 1)) *
        ((2 * u / (1 + u ^ 2)) ^ (2 * k) * (2 * u / (1 + u ^ 2) ^ 2)))
        =ᵐ[volume.restrict (Ioc 0 1)]
        fun u : ℝ ↦ 2 * (Real.log ((1 + u) / (1 - u)) / (1 + u ^ 2)) := by
    change ∀ᵐ u ∂volume.restrict (Ioc 0 1),
      (∑' k : ℕ, (2 / (2 * (k : ℝ) + 1)) *
        ((2 * u / (1 + u ^ 2)) ^ (2 * k) * (2 * u / (1 + u ^ 2) ^ 2))) =
        2 * (Real.log ((1 + u) / (1 - u)) / (1 + u ^ 2))
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun u hu ↦ ?_
    by_cases hu1 : u = 1
    · subst hu1
      simp only [one_pow, mul_one, one_add_one_eq_two,
        sub_self, div_zero, Real.log_zero, zero_div, mul_zero]
      have hdiv : ¬Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1 / 2)) := by
        have h1 : ¬Summable (fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / ((k : ℝ) + 1))) :=
          fun h ↦ Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp
            (by simpa using h.mul_left 2))
        refine fun h ↦ h1 (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) h)
        have hk1 : (0 : ℝ) < (k : ℝ) + 1 / 2 := by
          have := Nat.cast_nonneg (α := ℝ) k; linarith
        rw [one_div_mul_one_div, one_div_le_one_div (by positivity) hk1]
        linarith
      refine tsum_eq_zero_of_not_summable fun hs ↦ hdiv ?_
      refine (hs.mul_left 2).congr fun k ↦ ?_
      have hk : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
      simp only [div_self (two_ne_zero (α := ℝ)), one_pow, one_mul]
      field_simp [hk]
    · have hu_lt1 : u < 1 := lt_of_le_of_ne hu.2 hu1
      set s : ℝ := 2 * u / (1 + u ^ 2)
      have hs0 : 0 < s := by
        have hu0 : 0 < u := hu.1
        dsimp only [s]; positivity
      have hs1 : s < 1 := by
        have hu0 : 0 < u := hu.1
        dsimp only [s]; rw [div_lt_one (by positivity)]; nlinarith
      have h1s : 0 < 1 - s := by linarith
      have h1ps : 0 < 1 + s := by linarith
      have hlog_series : HasSum (fun k : ℕ ↦ s ^ (2 * k + 1) / (2 * (k : ℝ) + 1))
          (Real.log ((1 + s) / (1 - s)) / 2) := by
        let f : ℕ → ℝ := fun n ↦ s ^ (n + 1) / ((n : ℝ) + 1)
        have hpos : HasSum f (-Real.log (1 - s)) :=
          Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_pos hs0]; exact hs1)
        have hneg : HasSum (fun n ↦ (-1 : ℝ) ^ (n + 1) * f n) (-Real.log (1 - -s)) := by
          refine (Real.hasSum_pow_div_log_of_abs_lt_one (x := -s)
            (by rw [abs_neg, abs_of_pos hs0]; exact hs1)).congr_fun fun n ↦ ?_
          dsimp only [f]; rw [← mul_div_assoc, ← mul_pow, neg_one_mul]
        have he : Summable (fun k : ℕ ↦ f (2 * k)) :=
          hpos.summable.comp_injective (mul_right_injective₀ two_ne_zero)
        have ho : Summable (fun k : ℕ ↦ f (2 * k + 1)) :=
          hpos.summable.comp_injective (fun a b h ↦ by omega)
        have hpos_eo : (∑' k : ℕ, f (2 * k)) + (∑' k : ℕ, f (2 * k + 1)) = -Real.log (1 - s) :=
          (he.hasSum.even_add_odd ho.hasSum).unique hpos
        have hneg_eo : -(∑' k : ℕ, f (2 * k)) + (∑' k : ℕ, f (2 * k + 1)) =
            -Real.log (1 - -s) := by
          have h1 : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ (2 * k + 1) * f (2 * k))
              (-(∑' k : ℕ, f (2 * k))) :=
            (he.hasSum.neg).congr_fun fun k ↦ by
              rw [Odd.neg_pow ⟨k, rfl⟩]; ring
          have h2 : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ (2 * k + 1 + 1) * f (2 * k + 1))
              (∑' k : ℕ, f (2 * k + 1)) :=
            ho.hasSum.congr_fun fun k ↦ by
              rw [Even.neg_pow ⟨k + 1, by ring⟩]; ring
          exact (h1.even_add_odd h2).unique hneg
        have hsum_even : ∑' k : ℕ, f (2 * k) = Real.log ((1 + s) / (1 - s)) / 2 := by
          have hlog_eq : -Real.log (1 - s) - (-Real.log (1 - -s)) =
              Real.log ((1 + s) / (1 - s)) := by
            rw [show (1 : ℝ) - -s = 1 + s by ring, Real.log_div h1ps.ne' h1s.ne']; ring
          linarith
        rw [← hsum_even]
        refine he.hasSum.congr_fun fun k ↦ ?_
        dsimp only [f]; push_cast; ring
      have hmul := hlog_series.mul_left (2 / (1 + u ^ 2))
      have hratio : (1 + s) / (1 - s) = ((1 + u) / (1 - u)) ^ 2 := by
        have h1u : 1 + u ^ 2 ≠ 0 := by positivity
        have hs_num : 1 + s = (1 + u) ^ 2 / (1 + u ^ 2) := by
          dsimp only [s]; field_simp [h1u]; ring
        have hs_den : 1 - s = (1 - u) ^ 2 / (1 + u ^ 2) := by
          dsimp only [s]; field_simp [h1u]; ring
        rw [hs_num, hs_den, div_div_div_cancel_right₀ h1u, div_pow]
      rw [hratio, Real.log_pow, Nat.cast_ofNat] at hmul
      have hrhs_eq : (2 / (1 + u ^ 2)) * (2 * Real.log ((1 + u) / (1 - u)) / 2) =
          2 * (Real.log ((1 + u) / (1 - u)) / (1 + u ^ 2)) := by ring
      rw [hrhs_eq] at hmul
      refine (tsum_congr fun k ↦ ?_).trans hmul.tsum_eq
      simp only [s, pow_succ]
      have h1u : 1 + u ^ 2 ≠ 0 := by positivity
      have hk : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [h1u, hk]
  rw [integral_congr_ae htsum_eq_ae, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, integral_log_ratio_div_one_add_sq_eq_catalan] at hsum_int
  refine (tsum_congr fun k ↦ ?_).trans hsum_int.symm
  rw [hterm_int k, intervalIntegral.integral_of_le zero_le_one]

end CatalanSeed

/-! ### Kummer's `₂F₁(a, b; a - b + 1; -1)` evaluation -/

section KummerBridge

private lemma hasSum_alt_poch_div_factorial {b t : ℝ} (hb0 : -1 < b) (hb1 : b < 1) (ht : |t| < 1) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * (poch b k / (k ! : ℝ)) * t ^ k) ((1 + t) ^ (-b)) := by
  have h1t : 0 < 1 + t := by linarith [(abs_lt.mp ht).1]
  rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
  · set R : ℝ := (|t| + 1) / 2
    have hR0 : 0 < R := by simp only [R]; positivity
    have hR1 : R < 1 := by simp only [R]; linarith
    let g : ℕ → ℝ → ℝ := fun k s ↦ (-1 : ℝ) ^ k * (poch b k / (k ! : ℝ)) * s ^ k
    let g' : ℕ → ℝ → ℝ := fun k s ↦
      match k with
      | 0 => 0
      | m + 1 => -b * ((-1 : ℝ) ^ m * (poch (b + 1) m / (m ! : ℝ)) * s ^ m)
    let u : ℕ → ℝ := fun k ↦
      match k with
      | 0 => 0
      | m + 1 => |b| * ((Real.Gamma (b + 1 + m) / (Real.Gamma (b + 1) * (m ! : ℝ))) * R ^ m)
    have hu : Summable u := by
      rw [← summable_nat_add_iff 1]
      exact ((Real.hasSum_negBinom (a := b + 1) (by linarith) hR0.le hR1).summable).mul_left |b|
    have hg_deriv : ∀ k s, s ∈ Metric.ball (0 : ℝ) R → HasDerivAt (g k) (g' k s) s := by
      intro k s _
      cases k with
      | zero => simpa [g, g'] using hasDerivAt_const s (1 : ℝ)
      | succ m =>
        have hd := ((hasDerivAt_pow (m + 1) s).const_mul
          ((-1 : ℝ) ^ (m + 1) * (poch b (m + 1) / ((m + 1)! : ℝ))))
        refine hd.congr_deriv ?_
        dsimp only [g']
        rw [poch_succ_left, Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel, pow_succ]
        have hfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        push_cast; field_simp [hfac, hm1]
    have hg_bound : ∀ k s, s ∈ Metric.ball (0 : ℝ) R → ‖g' k s‖ ≤ u k := by
      intro k s hs
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
      cases k with
      | zero => simp [g', u]
      | succ m =>
        dsimp only [g', u]
        have hGm : 0 < Real.Gamma (b + 1 + m) :=
          Real.Gamma_pos_of_pos (by have := Nat.cast_nonneg (α := ℝ) m; linarith)
        have hGb1 : 0 < Real.Gamma (b + 1) := Real.Gamma_pos_of_pos (by linarith)
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
          one_pow, one_mul, abs_pow,
          poch_eq_Gamma_div_Gamma (fun j ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]),
          div_div, abs_of_pos (div_pos hGm (mul_pos hGb1 (Nat.cast_pos.mpr m.factorial_pos)))]
        gcongr
    have htsum_deriv : ∀ s ∈ Metric.ball (0 : ℝ) R,
        HasDerivAt (fun x : ℝ ↦ ∑' k : ℕ, g k x) (∑' k : ℕ, g' k s) s :=
      fun s hs ↦ hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
        (convex_ball (0 : ℝ) R).isPreconnected hg_deriv hg_bound (Metric.mem_ball_self hR0)
        (by
          have : (fun k : ℕ ↦ g k 0) = fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 0 := by
            ext k; cases k <;> simp [g]
          rw [this]
          exact (hasSum_single 0 fun k hk ↦ ite_eq_right_iff.mpr fun h ↦
            False.elim (hk h)).summable) hs
    have hF_deriv : ∀ s ∈ Metric.ball (0 : ℝ) R,
        HasDerivAt (fun x : ℝ ↦ (1 + x) ^ (-b)) (∑' k : ℕ, g' k s) s := by
      intro s hs
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
      have hs1 : |s| < 1 := by linarith
      have h1s : 0 < 1 + s := by linarith [(abs_lt.mp hs1).1]
      have hd := ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).rpow_const (p := -b)
        (Or.inl h1s.ne')
      dsimp only [Pi.add_apply, id_eq] at hd
      have hnb := (Real.hasSum_negBinom_of_abs_lt_one (a := b + 1) (t := -s) (by linarith)
        (by simpa using hs1)).mul_left (-b)
      have hsum_g' : HasSum (fun k : ℕ ↦ g' k s) (-b * (1 - -s) ^ (-(b + 1))) := by
        rw [← hasSum_nat_add_iff' 1]
        have h0 : ∑ i ∈ Finset.range 1, g' i s = 0 := by simp [g']
        rw [h0, sub_zero]
        refine hnb.congr_fun fun m ↦ ?_
        dsimp only [g']
        rw [poch_eq_Gamma_div_Gamma (fun j ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]), neg_pow]
        ring
      refine hd.congr_deriv ?_
      rw [hsum_g'.tsum_eq, sub_neg_eq_add, show -(b + 1) = -b - 1 by ring]
      ring
    have heq_ball : Set.EqOn (fun x : ℝ ↦ ∑' k : ℕ, g k x) (fun x : ℝ ↦ (1 + x) ^ (-b))
        (Metric.ball (0 : ℝ) R) :=
      (convex_ball (0 : ℝ) R).eqOn_of_fderivWithin_eq
        (fun s hs ↦ (htsum_deriv s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ (hF_deriv s hs).differentiableAt.differentiableWithinAt)
        Metric.isOpen_ball.uniqueDiffOn
        (fun s hs ↦ by
          rw [fderivWithin_of_isOpen Metric.isOpen_ball hs,
            fderivWithin_of_isOpen Metric.isOpen_ball hs,
            (htsum_deriv s hs).hasFDerivAt.fderiv, (hF_deriv s hs).hasFDerivAt.fderiv])
        (Metric.mem_ball_self hR0) (by
          have : (fun k : ℕ ↦ g k 0) = fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 0 := by
            ext k; cases k <;> simp [g]
          rw [this, tsum_ite_eq]; simp)
    have ht_mem : t ∈ Metric.ball (0 : ℝ) R := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]; simp only [R]; linarith
    have hsum_t : Summable (fun k : ℕ ↦ g k t) := by
      rw [← summable_nat_add_iff 1]
      have hs1 := ((Real.hasSum_negBinom (a := b + 1) (by linarith) (abs_nonneg t)
        ht).summable).mul_left (|b| * |t|)
      refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun m ↦ ?_) hs1)
      dsimp only [g]
      have hGm : 0 < Real.Gamma (b + 1 + m) :=
        Real.Gamma_pos_of_pos (by have := Nat.cast_nonneg (α := ℝ) m; linarith)
      have hGb1 : 0 < Real.Gamma (b + 1) := Real.Gamma_pos_of_pos (by linarith)
      have hnum_pos : 0 < Real.Gamma (b + 1 + m) /
          (Real.Gamma (b + 1) * (((m + 1 : ℕ) : ℝ) * (m ! : ℝ))) :=
        div_pos hGm (mul_pos hGb1 (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos m))
          (Nat.cast_pos.mpr m.factorial_pos)))
      rw [poch_succ_left,
        poch_eq_Gamma_div_Gamma (fun j ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]),
        Nat.factorial_succ, Nat.cast_mul, mul_div_assoc, div_div,
        abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_mul, abs_of_pos hnum_pos, abs_pow]
      have hfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have hm1_le : (1 : ℝ) ≤ (m : ℝ) + 1 := by
        have := Nat.cast_nonneg (α := ℝ) m; linarith
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
      push_cast
      calc |b| * (Real.Gamma (b + 1 + m) / (Real.Gamma (b + 1) * (((m : ℝ) + 1) * (m ! : ℝ)))) *
            (|t| ^ (m + 1))
          = (|b| * |t| * (Real.Gamma (b + 1 + m) / (Real.Gamma (b + 1) * (m ! : ℝ)) * |t| ^ m)) *
              (1 / ((m : ℝ) + 1)) := by
            rw [pow_succ]; field_simp [hfac, hm1_pos.ne']
        _ ≤ (|b| * |t| * (Real.Gamma (b + 1 + m) / (Real.Gamma (b + 1) * (m ! : ℝ)) * |t| ^ m)) *
              1 := by
            gcongr
            exact div_le_one_of_le₀ hm1_le hm1_pos.le
        _ = |b| * |t| * (Real.Gamma (b + 1 + m) / (Real.Gamma (b + 1) * (m ! : ℝ)) * |t| ^ m) :=
            mul_one _
    have hval := heq_ball ht_mem
    dsimp only at hval
    exact hval ▸ hsum_t.hasSum
  · simp only [neg_zero, Real.rpow_zero]
    have h0 : (fun k : ℕ ↦ (-1 : ℝ) ^ k * (poch 0 k / (k ! : ℝ)) * t ^ k) =
        fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 0 := by
      ext k; cases k with
      | zero => simp
      | succ m =>
        have h := poch_neg_natCast_of_lt (k := 0) (n := m + 1) (Nat.succ_pos m)
        simp at h; simp [h]
    rw [h0]; exact hasSum_single 0 fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hk h)
  · have hnb := Real.hasSum_negBinom_of_abs_lt_one hb_pos (t := -t) (by simpa using ht)
    rw [sub_neg_eq_add] at hnb
    refine hnb.congr_fun fun k ↦ ?_
    rw [poch_eq_Gamma_div_Gamma (fun j ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]), neg_pow]
    ring

private lemma antitone_abs_sum_range_alt_le {c : ℕ → ℝ} (hc_anti : Antitone c)
    (hc_nn : ∀ k : ℕ, 0 ≤ c k) (N : ℕ) :
    |∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * c k| ≤ c 0 := by
  let S : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * c k
  have heven_nn : ∀ m : ℕ, 0 ≤ S (2 * m) := by
    intro m
    induction m with
    | zero => simp [S]
    | succ m ih =>
      have hstep : S (2 * (m + 1)) = S (2 * m) + (c (2 * m) - c (2 * m + 1)) := by
        dsimp only [S]
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Finset.sum_range_succ,
          Finset.sum_range_succ, Even.neg_pow ⟨m, by ring⟩, Odd.neg_pow ⟨m, rfl⟩]
        ring
      have hdiff : 0 ≤ c (2 * m) - c (2 * m + 1) :=
        sub_nonneg.mpr (hc_anti (Nat.le_succ (2 * m)))
      linarith
  have hodd_le : ∀ m : ℕ, S (2 * m + 1) ≤ c 0 := by
    intro m
    induction m with
    | zero => simp [S]
    | succ m ih =>
      have hstep : S (2 * (m + 1) + 1) = S (2 * m + 1) - (c (2 * m + 1) - c (2 * m + 2)) := by
        dsimp only [S]
        rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by ring, Finset.sum_range_succ,
          Finset.sum_range_succ, Odd.neg_pow ⟨m, rfl⟩, Even.neg_pow ⟨m + 1, by ring⟩]
        ring
      have hdiff : 0 ≤ c (2 * m + 1) - c (2 * m + 2) :=
        sub_nonneg.mpr (hc_anti (Nat.le_succ (2 * m + 1)))
      linarith
  rcases Nat.even_or_odd N with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul]
    have h1 : 0 ≤ S (2 * m) := heven_nn m
    have h2 : S (2 * m) ≤ c 0 := by
      have hrel : S (2 * m + 1) = S (2 * m) + c (2 * m) := by
        dsimp only [S]
        rw [Finset.sum_range_succ, Even.neg_pow ⟨m, by ring⟩, one_pow, one_mul]
      have hle := hodd_le m
      have hcnn := hc_nn (2 * m)
      linarith
    exact abs_le.mpr ⟨by linarith, h2⟩
  · have h1 : 0 ≤ S (2 * m + 1) := by
      have hrel : S (2 * m + 1) = S (2 * m) + c (2 * m) := by
        dsimp only [S]
        rw [Finset.sum_range_succ, Even.neg_pow ⟨m, by ring⟩, one_pow, one_mul]
      have hnn := heven_nn m
      have hcnn := hc_nn (2 * m)
      linarith
    have h2 : S (2 * m + 1) ≤ c 0 := hodd_le m
    exact abs_le.mpr ⟨by linarith, h2⟩

private lemma abs_sum_range_alt_poch_le_two {b t : ℝ} (hb0 : -1 < b) (hb1 : b < 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (N : ℕ) :
    |∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * (poch b k / (k ! : ℝ)) * t ^ k| ≤ 2 := by
  let c : ℕ → ℝ := fun k ↦ (|poch b k| / (k ! : ℝ)) * t ^ k
  have hc_nn : ∀ k : ℕ, 0 ≤ c k := fun _ ↦ by dsimp [c]; positivity
  have hc_anti : Antitone c := antitone_nat_of_succ_le fun k ↦ by
    dsimp only [c]
    rw [poch_succ, abs_mul, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hbk : |b + (k : ℝ)| ≤ (k : ℝ) + 1 := by
      rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
    push_cast
    calc |poch b k| * |b + k| / ((k + 1) * k !) * (t ^ k * t)
        = (|poch b k| / k ! * t ^ k) * ((|b + k| / (k + 1)) * t) := by
          field_simp [hfac, hk1]
      _ ≤ (|poch b k| / k ! * t ^ k) * 1 := by
          gcongr
          calc |b + k| / (k + 1) * t ≤ 1 * 1 :=
                mul_le_mul ((div_le_one (by positivity)).mpr hbk) ht1 ht0 zero_le_one
            _ = 1 := one_mul 1
      _ = |poch b k| / k ! * t ^ k := mul_one _
  have hc0 : c 0 = 1 := by simp [c]
  by_cases hb : 0 ≤ b
  · have hcongr : ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * (poch b k / (k ! : ℝ)) * t ^ k =
        ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * c k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [c]
      rw [abs_of_nonneg (by
        rcases eq_or_lt_of_le hb with rfl | hpos
        · cases k with
          | zero => simp
          | succ m =>
            have h := poch_neg_natCast_of_lt (k := 0) (n := m + 1) (Nat.succ_pos m)
            simp at h; simp [h]
        · exact (poch_pos hpos k).le)]
      ring
    rw [hcongr]
    exact ((antitone_abs_sum_range_alt_le hc_anti hc_nn N).trans_eq hc0).trans (by norm_num)
  · push Not at hb
    cases N with
    | zero => simp
    | succ M =>
      rw [Finset.sum_range_succ']
      simp only [pow_zero, poch_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      have htail : ∑ i ∈ Finset.range M, (-1 : ℝ) ^ (i + 1) *
          (poch b (i + 1) / ((i + 1)! : ℝ)) * t ^ (i + 1) =
          ∑ i ∈ Finset.range M, (-1 : ℝ) ^ i * c (i + 1) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [c]
        rw [poch_succ_left]
        have hpos : 0 < poch (b + 1) i := poch_pos (by linarith) i
        rw [abs_mul, abs_of_neg hb, abs_of_pos hpos, pow_succ (-1 : ℝ) i, pow_succ t i]
        ring
      rw [htail]
      have hc1_anti : Antitone (fun i : ℕ ↦ c (i + 1)) := fun i j hij ↦ hc_anti (by omega)
      have hbound := antitone_abs_sum_range_alt_le hc1_anti (fun i ↦ hc_nn (i + 1)) M
      have hc1_le1 : c 1 ≤ 1 := (hc_anti (Nat.zero_le 1)).trans_eq hc0
      have habs := abs_le.mp (hbound.trans hc1_le1)
      have h1 := habs.1
      have h2 := habs.2
      exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Partial-sum limit form of Kummer's evaluation of `₂F₁(a, b; a - b + 1; -1)` for all `0 < a`
and `-1 < b < 1` (including conditional convergence when `1/2 ≤ b < 1`). -/
theorem tendsto_alt_poch_kummer_of_pos {a b : ℝ} (ha : 0 < a) (hb0 : -1 < b) (hb1 : b < 1) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      (-1 : ℝ) ^ k * poch a k * poch b k / (poch (a - b + 1) k * poch 1 k)) atTop
      (𝓝 (Real.Gamma (a - b + 1) * Real.Gamma (a / 2 + 1) /
        (Real.Gamma (a + 1) * Real.Gamma (a / 2 - b + 1)))) := by
  have h1b : 0 < 1 - b := by linarith
  have hbeta_k : ∀ k : ℕ,
      poch a k / poch (a - b + 1) k =
        (Real.Gamma (a - b + 1) / (Real.Gamma a * Real.Gamma (1 - b))) *
          ∫ t in (0 : ℝ)..1, t ^ (a + k - 1) * (1 - t) ^ (-b) := fun k ↦ by
    have hb := TauCeti.integral_rpow_mul_one_sub_rpow (a := a + k) (b := 1 - b)
      (by linarith [Nat.cast_nonneg (α := ℝ) k]) h1b
    rw [ProbabilityTheory.beta, sub_sub_cancel_left,
      show a + k + (1 - b) = a - b + 1 + k by ring] at hb
    rw [hb, poch_eq_Gamma_div_Gamma (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]),
      poch_eq_Gamma_div_Gamma (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])]
    have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have hG1b : Real.Gamma (1 - b) ≠ 0 := (Real.Gamma_pos_of_pos h1b).ne'
    have hGcab : Real.Gamma (a - b + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hGcabk : Real.Gamma (a - b + 1 + k) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).ne'
    field_simp [hGa, hG1b, hGcab, hGcabk]
  let S : ℕ → ℝ → ℝ := fun N t ↦
    (∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * (poch b k / (k ! : ℝ)) * t ^ k) *
      (t ^ (a - 1) * (1 - t) ^ (-b))
  have hint_dom : IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (-b)) volume 0 1 := by
    have h := TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha, h1b⟩
    rw [sub_sub_cancel_left] at h
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr h
  have hint_S : ∀ N : ℕ, IntervalIntegrable (S N) volume 0 1 := fun N ↦ by
    refine (hint_dom.const_mul 2).mono_fun' (Measurable.aestronglyMeasurable (by measurability)) ?_
    change ∀ᵐ t ∂volume.restrict (Ι 0 1), ‖S N t‖ ≤ 2 * (t ^ (a - 1) * (1 - t) ^ (-b))
    rw [ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le zero_le_one]
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    dsimp only [S]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg
      (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _))]
    exact mul_le_mul_of_nonneg_right
      (abs_sum_range_alt_poch_le_two hb0 hb1 ht.1.le ht.2 N)
      (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _))
  have hlim_int : Tendsto (fun N : ℕ ↦ ∫ t in (0 : ℝ)..1, S N t) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, (1 + t) ^ (-b) * (t ^ (a - 1) * (1 - t) ^ (-b)))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ ↦ 2 * (t ^ (a - 1) * (1 - t) ^ (-b)))
      (Filter.Eventually.of_forall fun N ↦ by
        rw [Set.uIoc_of_le zero_le_one]
        exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          (hint_S N)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun N ↦ ?_) (hint_dom.const_mul 2) ?_
    · rw [Set.uIoc_of_le zero_le_one]
      refine Filter.Eventually.of_forall fun t ht ↦ ?_
      dsimp only [S]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg
        (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _))]
      exact mul_le_mul_of_nonneg_right
        (abs_sum_range_alt_poch_le_two hb0 hb1 ht.1.le ht.2 N)
        (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _))
    · rw [Set.uIoc_of_le zero_le_one]
      filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr
        (MeasureTheory.measure_singleton (1 : ℝ))] with t ht1 ht
      have ht_lt1 : t < 1 := lt_of_le_of_ne ht.2 (Set.mem_compl_singleton_iff.mp ht1)
      exact ((hasSum_alt_poch_div_factorial hb0 hb1
        (by rw [abs_of_pos ht.1]; exact ht_lt1)).tendsto_sum_nat).mul_const _
  have hS_eq : ∀ N : ℕ,
      (Real.Gamma (a - b + 1) / (Real.Gamma a * Real.Gamma (1 - b))) *
        (∫ t in (0 : ℝ)..1, S N t) =
        ∑ k ∈ Finset.range N,
          (-1 : ℝ) ^ k * poch a k * poch b k / (poch (a - b + 1) k * poch 1 k) := by
    intro N
    have hint_k : ∀ k : ℕ, IntervalIntegrable
        (fun t : ℝ ↦ ((-1 : ℝ) ^ k * (poch b k / (k ! : ℝ))) *
          (t ^ (a + k - 1) * (1 - t) ^ (-b))) volume 0 1 := fun k ↦ by
      have hak : 0 < a + (k : ℝ) := by
        have := Nat.cast_nonneg (α := ℝ) k; linarith
      have h := TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hak, h1b⟩
      rw [sub_sub_cancel_left] at h
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr h).const_mul _
    have hint_M : ∀ M : ℕ, IntervalIntegrable
        (fun t : ℝ ↦ ∑ k ∈ Finset.range M,
          ((-1 : ℝ) ^ k * (poch b k / (k ! : ℝ))) * (t ^ (a + k - 1) * (1 - t) ^ (-b)))
        volume 0 1 := by
      intro M
      induction M with
      | zero => simp
      | succ M ihM =>
        simp_rw [Finset.sum_range_succ]
        exact ihM.add (hint_k M)
    have hsum_int : ∀ M : ℕ,
        (∫ t in (0 : ℝ)..1, ∑ k ∈ Finset.range M,
          ((-1 : ℝ) ^ k * (poch b k / (k ! : ℝ))) * (t ^ (a + k - 1) * (1 - t) ^ (-b))) =
          ∑ k ∈ Finset.range M, ∫ t in (0 : ℝ)..1,
            ((-1 : ℝ) ^ k * (poch b k / (k ! : ℝ))) * (t ^ (a + k - 1) * (1 - t) ^ (-b)) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        simp_rw [Finset.sum_range_succ]
        rw [intervalIntegral.integral_add (hint_M M) (hint_k M), ih]
    have hcongr_S : (∫ t in (0 : ℝ)..1, S N t) =
        ∫ t in (0 : ℝ)..1, ∑ k ∈ Finset.range N,
          ((-1 : ℝ) ^ k * (poch b k / (k ! : ℝ))) * (t ^ (a + k - 1) * (1 - t) ^ (-b)) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [Set.uIoc_of_le zero_le_one]
      refine Filter.Eventually.of_forall fun t ht ↦ ?_
      dsimp only [S]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hpow : t ^ k * t ^ (a - 1) = t ^ (a + k - 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add ht.1]
        congr 1; ring
      calc (-1 : ℝ) ^ k * (poch b k / (k ! : ℝ)) * t ^ k * (t ^ (a - 1) * (1 - t) ^ (-b))
          = ((-1 : ℝ) ^ k * (poch b k / (k ! : ℝ))) * ((t ^ k * t ^ (a - 1)) * (1 - t) ^ (-b)) := by
            ring
        _ = ((-1 : ℝ) ^ k * (poch b k / (k ! : ℝ))) * (t ^ (a + k - 1) * (1 - t) ^ (-b)) := by
            rw [hpow]
    rw [hcongr_S, hsum_int N, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    have hpab : poch (a - b + 1) k ≠ 0 := (poch_pos (by linarith) k).ne'
    have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    calc Real.Gamma (a - b + 1) / (Real.Gamma a * Real.Gamma (1 - b)) *
          ((-1 : ℝ) ^ k * (poch b k / (k ! : ℝ)) *
            ∫ t in (0 : ℝ)..1, t ^ (a + k - 1) * (1 - t) ^ (-b))
        = (-1 : ℝ) ^ k * (poch b k / (k ! : ℝ)) *
            ((Real.Gamma (a - b + 1) / (Real.Gamma a * Real.Gamma (1 - b))) *
              ∫ t in (0 : ℝ)..1, t ^ (a + k - 1) * (1 - t) ^ (-b)) := by ring
      _ = (-1 : ℝ) ^ k * poch a k * poch b k / (poch (a - b + 1) k * poch 1 k) := by
          rw [← hbeta_k k, poch_one_eq_factorial]
          field_simp [hpab, hfac]
  have heval_int : ∫ t in (0 : ℝ)..1, (1 + t) ^ (-b) * (t ^ (a - 1) * (1 - t) ^ (-b)) =
      (Real.Gamma (a / 2) * Real.Gamma (1 - b) / Real.Gamma (a / 2 - b + 1)) / 2 := by
    have ha2 : 0 < a / 2 := by linarith
    have hb := TauCeti.integral_rpow_mul_one_sub_rpow (a := a / 2) (b := 1 - b) ha2 h1b
    rw [ProbabilityTheory.beta, sub_sub_cancel_left,
      show a / 2 + (1 - b) = a / 2 - b + 1 by ring] at hb
    have himg : (fun t : ℝ ↦ t ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
      ext u; constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨sq_pos_of_pos ht.1, by nlinarith [ht.1, ht.2]⟩
      · intro hu
        have hsqrt_lt1 : Real.sqrt u < 1 := by
          by_contra h
          push Not at h
          have hsq := Real.sq_sqrt hu.1.le
          nlinarith [hu.2]
        exact ⟨Real.sqrt u, ⟨Real.sqrt_pos.mpr hu.1, hsqrt_lt1⟩, Real.sq_sqrt hu.1.le⟩
    have hinj : Set.InjOn (fun t : ℝ ↦ t ^ 2) (Ioo (0 : ℝ) 1) := by
      intro x hx y hy hxy
      nlinarith [hx.1, hy.1]
    have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1,
        HasDerivWithinAt (fun t : ℝ ↦ t ^ 2) (2 * x) (Ioo (0 : ℝ) 1) x := by
      intro x _
      have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
        simpa [pow_two] using (hasDerivAt_pow 2 x)
      exact hd.hasDerivWithinAt
    have hsub_int := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioo hderiv hinj (fun u : ℝ ↦ u ^ (a / 2 - 1) * (1 - u) ^ (-b))
    rw [himg] at hsub_int
    have hb_ioo : ∫ u in Ioo (0 : ℝ) 1, u ^ (a / 2 - 1) * (1 - u) ^ (-b) =
        Real.Gamma (a / 2) * Real.Gamma (1 - b) / Real.Gamma (a / 2 - b + 1) := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume),
        ← intervalIntegral.integral_of_le zero_le_one, hb]
    rw [hb_ioo] at hsub_int
    have hcongr : ∫ t in Ioo (0 : ℝ) 1, |2 * t| • ((t ^ 2) ^ (a / 2 - 1) * (1 - t ^ 2) ^ (-b)) =
        2 * ∫ t in Ioo (0 : ℝ) 1, (1 + t) ^ (-b) * (t ^ (a - 1) * (1 - t) ^ (-b)) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have ht_pos : 0 < t := ht.1
      have h1pt_pos : 0 < 1 + t := by linarith
      have h1t' : 0 < 1 - t := by linarith [ht.2]
      have hp1 : (t ^ 2) ^ (a / 2 - 1) * t = t ^ (a - 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le, Nat.cast_ofNat,
          show (2 : ℝ) * (a / 2 - 1) = a - 2 by ring,
          ← Real.rpow_add_one ht_pos.ne', show a - 2 + 1 = a - 1 by ring]
      have hp2 : (1 - t ^ 2) ^ (-b) = (1 + t) ^ (-b) * (1 - t) ^ (-b) := by
        rw [show 1 - t ^ 2 = (1 + t) * (1 - t) by ring,
          Real.mul_rpow h1pt_pos.le h1t'.le]
      rw [smul_eq_mul, abs_of_pos (by positivity)]
      calc 2 * t * ((t ^ 2) ^ (a / 2 - 1) * (1 - t ^ 2) ^ (-b))
          = 2 * (((t ^ 2) ^ (a / 2 - 1) * t) * (1 - t ^ 2) ^ (-b)) := by ring
        _ = 2 * (t ^ (a - 1) * ((1 + t) ^ (-b) * (1 - t) ^ (-b))) := by rw [hp1, hp2]
        _ = 2 * ((1 + t) ^ (-b) * (t ^ (a - 1) * (1 - t) ^ (-b))) := by ring
    rw [hcongr] at hsub_int
    rw [intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume)]
    linarith
  have hlim_lhs := (hlim_int.const_mul
    (Real.Gamma (a - b + 1) / (Real.Gamma a * Real.Gamma (1 - b)))).congr hS_eq
  rw [heval_int] at hlim_lhs
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hG1b : Real.Gamma (1 - b) ≠ 0 := (Real.Gamma_pos_of_pos h1b).ne'
  have hGa1 : Real.Gamma (a + 1) = a * Real.Gamma a := Real.Gamma_add_one ha.ne'
  have hGa2 : Real.Gamma (a / 2 + 1) = (a / 2) * Real.Gamma (a / 2) :=
    Real.Gamma_add_one (by linarith)
  have hrhs_id : Real.Gamma (a - b + 1) / (Real.Gamma a * Real.Gamma (1 - b)) *
      (Real.Gamma (a / 2) * Real.Gamma (1 - b) / Real.Gamma (a / 2 - b + 1) / 2) =
      Real.Gamma (a - b + 1) * Real.Gamma (a / 2 + 1) /
        (Real.Gamma (a + 1) * Real.Gamma (a / 2 - b + 1)) := by
    rw [hGa1, hGa2]
    field_simp [ha.ne', hGa, hG1b]
  rwa [hrhs_id] at hlim_lhs

/-- Alternating Kummer evaluation in `alternatingPochSum` form for all `0 < a` and `-1 < b < 1`. -/
theorem alternatingPochSum_kummer_of_pos {a b : ℝ} (ha : 0 < a) (hb0 : -1 < b) (hb1 : b < 1) :
    alternatingPochSum a b (-b) =
      Real.Gamma (a - b + 1) * Real.Gamma (a / 2 + 1) /
        (Real.Gamma (a + 1) * Real.Gamma (a / 2 - b + 1)) := by
  rw [alternatingPochSum_def]
  have hcongr : (fun m : ℕ ↦ ∑ k ∈ Finset.range m,
      (-1 : ℝ) ^ k * poch a k * poch b k / (poch (a + -b + 1) k * poch (b + -b + 1) k)) =
      fun m : ℕ ↦ ∑ k ∈ Finset.range m,
        (-1 : ℝ) ^ k * poch a k * poch b k / (poch (a - b + 1) k * poch 1 k) := by
    ext m; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show a + -b + 1 = a - b + 1 by ring, show b + -b + 1 = (1 : ℝ) by ring]
  rw [hcongr]
  exact (tendsto_alt_poch_kummer_of_pos ha hb0 hb1).limUnder_eq

/-- Symmetric alternating Kummer evaluation in `alternatingPochSum` form for `-1 < a < 1` and
`0 < b`. -/
theorem alternatingPochSum_kummer_shift_b {a b : ℝ} (ha0 : -1 < a) (ha1 : a < 1) (hb : 0 < b) :
    alternatingPochSum a b (-a) =
      Real.Gamma (b - a + 1) * Real.Gamma (b / 2 + 1) /
        (Real.Gamma (b + 1) * Real.Gamma (b / 2 - a + 1)) := by
  have h := alternatingPochSum_kummer_of_pos hb ha0 ha1
  rw [alternatingPochSum_def] at h ⊢
  have hcongr : (fun m : ℕ ↦ ∑ k ∈ Finset.range m,
      (-1 : ℝ) ^ k * poch a k * poch b k / (poch (a + -a + 1) k * poch (b + -a + 1) k)) =
      fun m : ℕ ↦ ∑ k ∈ Finset.range m,
        (-1 : ℝ) ^ k * poch b k * poch a k / (poch (b + -a + 1) k * poch (a + -a + 1) k) := by
    ext m; refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hcongr]
  exact h

/-- Kummer's evaluation of `₂F₁(a, b; a - b + 1; -1)` in `tsum` form when `0 < a`, `-1 < b`,
and `b < 1 / 2` (so the series converges absolutely). -/
theorem tsum_alt_poch_kummer_of_pos {a b : ℝ} (ha : 0 < a) (hb0 : -1 < b) (hb1 : b < 1 / 2) :
    ∑' k : ℕ, (-1 : ℝ) ^ k * poch a k * poch b k / (poch (a - b + 1) k * poch 1 k) =
      Real.Gamma (a - b + 1) * Real.Gamma (a / 2 + 1) /
        (Real.Gamma (a + 1) * Real.Gamma (a / 2 - b + 1)) := by
  have hcab : 1 < (a - b + 1) + 1 - a - b := by linarith
  have hsum_alt : Summable (fun k : ℕ ↦
      (-1 : ℝ) ^ k * poch a k * poch b k / (poch (a - b + 1) k * poch 1 k)) := by
    refine Summable.of_abs ((summable_abs_poch_two_div_two (a := a) (b := b) (c := a - b + 1)
      (d := 1) (fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) (fun _ ↦ by positivity)
      hcab).congr fun k ↦ ?_)
    symm; rw [mul_assoc, mul_div_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact tendsto_nhds_unique hsum_alt.hasSum.tendsto_sum_nat
    (tendsto_alt_poch_kummer_of_pos ha hb0 (by linarith))

/-- Symmetric Kummer evaluation in `tsum` form for `-1 < a < 1 / 2` and `0 < b`. -/
theorem tsum_alt_poch_kummer_shift_b {a b : ℝ} (ha0 : -1 < a) (ha1 : a < 1 / 2) (hb : 0 < b) :
    ∑' k : ℕ, (-1 : ℝ) ^ k * poch a k * poch b k / (poch 1 k * poch (b - a + 1) k) =
      Real.Gamma (b - a + 1) * Real.Gamma (b / 2 + 1) /
        (Real.Gamma (b + 1) * Real.Gamma (b / 2 - a + 1)) := by
  have h := tsum_alt_poch_kummer_of_pos hb ha0 ha1
  refine (tsum_congr fun k ↦ ?_).trans h
  ring

end KummerBridge

end Papers.arxiv_2305_00626

end
