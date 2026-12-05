module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Michał Bies, Michał Gaczkowski,
   Przemysław Górka, "Maximal operator in H\"older spaces", arXiv:2303.16713 (v1),
   https://arxiv.org/abs/2303.16713. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Holder.VariableExponent
public import PaperLib.Analysis.MetricMeasure.AnnularDecay
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Periodic Attainment and Sawtooth Discontinuity for the Maximal Operator

This module formalizes the compact attainment theorem for the centered Hardy–Littlewood maximal
operator on continuous $T$-periodic real functions (`\label{per}`) together with the $2$-periodic
sawtooth sequence in `TauCeti.HolderSpace 1 ℝ ℝ` and its explicit maximal-operator discontinuity
estimates (`\label{ine}` and `\label{prz}`).

## Main declarations

* `Papers.arxiv_2303_16713.symmIntervalAverage`,
  `Papers.arxiv_2303_16713.symmIntervalAverage_def`,
  `Papers.arxiv_2303_16713.symmIntervalAverage_zero`,
  `Papers.arxiv_2303_16713.symmIntervalAverage_of_pos`,
  `Papers.arxiv_2303_16713.symmIntervalAverage_eq_intervalIntegral`,
  `Papers.arxiv_2303_16713.continuousOn_symmIntervalAverage`: symmetric interval average on
  `[0, ∞)` and its continuity.
* `Papers.arxiv_2303_16713.exists_mem_Icc_realMaximalFunction_eq_symmIntervalAverage`: for any
  continuous `T`-periodic `f : ℝ → ℝ` (`0 < T`) and `x : ℝ`, `realMaximalFunction volume f x` is
  attained by `symmIntervalAverage (fun t ↦ |f t|) x r` at some `r ∈ Set.Icc 0 T`.
* `Papers.arxiv_2303_16713.sawtooth`, `Papers.arxiv_2303_16713.sawtoothBCF`,
  `Papers.arxiv_2303_16713.sawtoothHolder`, `Papers.arxiv_2303_16713.sawtoothShiftSeq`,
  `Papers.arxiv_2303_16713.tendsto_sawtoothShiftSeq`: the $2$-periodic $1$-Lipschitz sawtooth
  map and shifted approximants converging in `TauCeti.HolderSpace 1 ℝ ℝ`.
* `Papers.arxiv_2303_16713.sawtoothPrim`, `Papers.arxiv_2303_16713.hasDerivAt_sawtoothPrim`,
  `Papers.arxiv_2303_16713.realMaximalFunction_sawtooth_of_mem_Icc`,
  `Papers.arxiv_2303_16713.realMaximalFunction_sawtooth_of_mem_Ioc`,
  `Papers.arxiv_2303_16713.realMaximalFunction_sawtoothShiftSeq_half`: explicit maximal formulas
  for `sawtooth` and `sawtoothShiftSeq`.
* `Papers.arxiv_2303_16713.sawtoothTestPt`,
  `Papers.arxiv_2303_16713.realMaximalFunction_sawtoothShiftSeq_sawtoothTestPt_le`,
  `Papers.arxiv_2303_16713.eventually_realMaximalFunction_sawtoothShiftSeq_sawtoothTestPt_le`,
  `Papers.arxiv_2303_16713.tendsto_sawtooth_maximal_quotient`,
  `Papers.arxiv_2303_16713.eventually_dist_realMaximalFunction_sawtoothShiftSeq_ge`,
  `Papers.arxiv_2303_16713.eventually_le_eHolderNorm_realMaximalFunction_sawtoothShiftSeq`:
  comparison at the test points `1 / 2 - 1 / (4 * (n + 1) ^ 2)` and uniform Lipschitz seminorm
  separation from `0`.

## Source correspondence

Corresponds to `HLMaximalFunctionJFA.tex` (`arXiv:2303.16713v1`):
* `\label{per}`:
  `Papers.arxiv_2303_16713.exists_mem_Icc_realMaximalFunction_eq_symmIntervalAverage`.
* `\label{ine}`:
  `Papers.arxiv_2303_16713.realMaximalFunction_sawtoothShiftSeq_sawtoothTestPt_le`,
  `Papers.arxiv_2303_16713.eventually_realMaximalFunction_sawtoothShiftSeq_sawtoothTestPt_le`.
* Sawtooth estimates for `\label{prz}`: `Papers.arxiv_2303_16713.sawtooth`,
  `Papers.arxiv_2303_16713.sawtoothHolder`, `Papers.arxiv_2303_16713.sawtoothShiftSeq`,
  `Papers.arxiv_2303_16713.tendsto_sawtoothShiftSeq`,
  `Papers.arxiv_2303_16713.realMaximalFunction_sawtooth_of_mem_Icc`,
  `Papers.arxiv_2303_16713.realMaximalFunction_sawtooth_of_mem_Ioc`,
  `Papers.arxiv_2303_16713.realMaximalFunction_sawtoothShiftSeq_half`,
  `Papers.arxiv_2303_16713.tendsto_sawtooth_maximal_quotient`,
  `Papers.arxiv_2303_16713.eventually_dist_realMaximalFunction_sawtoothShiftSeq_ge`,
  `Papers.arxiv_2303_16713.eventually_le_eHolderNorm_realMaximalFunction_sawtoothShiftSeq`.
-/

public section
noncomputable section

namespace Papers.arxiv_2303_16713

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

/-! ### 1. Symmetric Interval Average on `[0, ∞)` -/

/-- Symmetric interval average of `g : ℝ → ℝ` centered at `x : ℝ` with radius `r : ℝ`, equal to
`g x` at `r = 0` and to the Lebesgue ball average `⨍ t in Metric.ball x r, g t` otherwise. -/
def symmIntervalAverage (g : ℝ → ℝ) (x r : ℝ) : ℝ :=
  if r = 0 then g x else ⨍ t in Metric.ball x r, g t

/-- Explicit conditional formula for `symmIntervalAverage`. -/
theorem symmIntervalAverage_def (g : ℝ → ℝ) (x r : ℝ) :
    symmIntervalAverage g x r = if r = 0 then g x else ⨍ t in Metric.ball x r, g t := by rfl

@[simp, grind =] theorem symmIntervalAverage_zero (g : ℝ → ℝ) (x : ℝ) :
    symmIntervalAverage g x 0 = g x := by simp [symmIntervalAverage_def]

/-- For `0 < r`, `symmIntervalAverage g x r` coincides with `⨍ t in Metric.ball x r, g t`. -/
theorem symmIntervalAverage_of_pos {g : ℝ → ℝ} {x r : ℝ} (hr : 0 < r) :
    symmIntervalAverage g x r = ⨍ t in Metric.ball x r, g t := by
  simp [symmIntervalAverage_def, hr.ne']

/-- For `0 < r`, `symmIntervalAverage g x r` equals `(2 * r)⁻¹ * ∫ t in (x - r)..(x + r), g t`. -/
theorem symmIntervalAverage_eq_intervalIntegral {g : ℝ → ℝ} {x r : ℝ} (hr : 0 < r) :
    symmIntervalAverage g x r = (2 * r)⁻¹ * ∫ t in (x - r)..(x + r), g t := by
  have hle : x - r ≤ x + r := by linarith
  rw [symmIntervalAverage_of_pos hr, setAverage_eq, Real.volume_real_ball hr.le, smul_eq_mul,
    Real.ball_eq_Ioo, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle]

/-- If `g : ℝ → ℝ` is continuous, then `r ↦ symmIntervalAverage g x r` is continuous on `[0, ∞)`. -/
theorem continuousOn_symmIntervalAverage {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    ContinuousOn (symmIntervalAverage g x) (Set.Ici 0) := by
  intro r hr
  rcases hr.eq_or_lt with rfl | hr_pos
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hosc⟩ :=
      Metric.continuousAt_iff.mp (hg.continuousAt (x := x)) (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun s hs_mem hs_dist ↦ ?_⟩
    rcases (mem_Ici.mp hs_mem).eq_or_lt with rfl | hs_pos
    · simp [hε]
    · have hs_lt : s < δ := by rwa [Real.dist_eq, sub_zero, abs_of_pos hs_pos] at hs_dist
      have h2s_pos : 0 < 2 * s := by linarith
      have hsub : symmIntervalAverage g x s - g x =
          (2 * s)⁻¹ * ∫ t in (x - s)..(x + s), (g t - g x) := by
        rw [symmIntervalAverage_eq_intervalIntegral hs_pos,
          intervalIntegral.integral_sub (hg.intervalIntegrable _ _) intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul]
        field_simp [h2s_pos.ne']
        ring
      have hle : x - s ≤ x + s := by linarith
      have hbound : |∫ t in (x - s)..(x + s), (g t - g x)| ≤ (2 * s) * (ε / 2) := by
        refine (intervalIntegral.abs_integral_le_integral_abs hle).trans <|
          (intervalIntegral.integral_mono_on (f := fun t ↦ |g t - g x|) (g := fun _ ↦ ε / 2) hle
            ((hg.sub continuous_const).abs.intervalIntegrable _ _) intervalIntegrable_const
            fun t ht ↦ ?_).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
        have htd : dist t x < δ := by
          rw [Real.dist_eq]
          exact abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        exact (Real.dist_eq (g t) (g x) ▸ hosc htd).le
      rw [symmIntervalAverage_zero, Real.dist_eq, hsub, abs_mul, abs_of_pos (inv_pos.mpr h2s_pos)]
      have hle_half : (2 * s)⁻¹ * |∫ t in (x - s)..(x + s), (g t - g x)| ≤ ε / 2 :=
        (mul_le_mul_of_nonneg_left hbound (inv_pos.mpr h2s_pos).le).trans_eq
          (by field_simp [h2s_pos.ne'])
      linarith
  · have hprim : Continuous (fun u : ℝ ↦ ∫ t in x..u, g t) :=
      intervalIntegral.continuous_primitive (fun a b ↦ hg.intervalIntegrable a b) x
    have hfun : ContinuousAt (fun s : ℝ ↦
        (2 * s)⁻¹ * ((∫ t in x..(x + s), g t) - ∫ t in x..(x - s), g t)) r :=
      ((continuousAt_const.mul continuousAt_id).inv₀ (by dsimp; linarith)).mul <|
        (hprim.comp (continuous_const.add continuous_id)).continuousAt.sub
          (hprim.comp (continuous_const.sub continuous_id)).continuousAt
    have heq : symmIntervalAverage g x =ᶠ[𝓝 r] fun s : ℝ ↦
        (2 * s)⁻¹ * ((∫ t in x..(x + s), g t) - ∫ t in x..(x - s), g t) := by
      filter_upwards [lt_mem_nhds hr_pos] with s hs
      rw [symmIntervalAverage_eq_intervalIntegral hs,
        ← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (x - s) x)
          (hg.intervalIntegrable x (x + s)),
        intervalIntegral.integral_symm x (x - s)]
      ring
    exact (hfun.congr_of_eventuallyEq heq).continuousWithinAt

/-! ### 2. Periodic Compact Attainment (`\label{per}`) -/

private lemma periodic_apply_add_zsmul {T : ℝ} {f : ℝ → ℝ} (hf : Function.Periodic f T)
    (k : ℤ) (u : ℝ) : f (u + k • T) = f u :=
  (hf.zsmul k) u

private lemma bcfOfPeriodic {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f T) :
    ∃ F : ℝ →ᵇ ℝ, (F : ℝ → ℝ) = f := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le)
    hf_cont.norm.continuousOn
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup f hf_cont ‖f x₀‖ fun y ↦ ?_, rfl⟩
  let u : ℝ := Int.fract (y / T) * T
  have hu_mem : u ∈ Set.Icc 0 T := mem_Icc_of_Ico (Int.fract_div_mul_self_mem_Ico T y hT)
  have hy_eq : f y = f u := by
    conv_lhs => rw [← Int.fract_div_mul_self_add_zsmul_eq T y hT.ne']
    exact periodic_apply_add_zsmul hf_per ⌊y / T⌋ u
  rw [hy_eq]
  exact isMaxOn_iff.mp hx₀ u hu_mem

/-- For any `T > 0` and any continuous `T`-periodic function `f : ℝ → ℝ`, at every point `x : ℝ`
there exists `r ∈ Set.Icc 0 T` such that `realMaximalFunction volume f x` equals the symmetric
interval average `symmIntervalAverage (fun t ↦ |f t|) x r`. -/
theorem exists_mem_Icc_realMaximalFunction_eq_symmIntervalAverage
    {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f T) (x : ℝ) :
    ∃ r ∈ Set.Icc 0 T,
      realMaximalFunction (volume : Measure ℝ) f x =
        symmIntervalAverage (fun t ↦ |f t|) x r := by
  obtain ⟨F, hF⟩ := bcfOfPeriodic hT hf_cont hf_per
  set g : ℝ → ℝ := fun t ↦ |f t|
  have hg_cont : Continuous g := hf_cont.abs
  have hg_per : Function.Periodic g T := fun t ↦ congrArg abs (hf_per t)
  obtain ⟨r₀, hr₀_mem, hr₀_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le)
    ((continuousOn_symmIntervalAverage hg_cont x).mono Icc_subset_Ici_self)
  set a : ℝ := symmIntervalAverage g x r₀
  refine ⟨r₀, hr₀_mem, le_antisymm ?_ ?_⟩
  · rw [← hF, realMaximalFunction_eq_sSup_setAverage_norm]
    refine csSup_le ⟨⨍ y in ball x 1, ‖F y‖, 1, one_pos, rfl⟩ ?_
    rintro _ ⟨r, hr, rfl⟩
    change (⨍ y in ball x r, ‖F y‖) ≤ a
    have hnorm_eq : (⨍ y in ball x r, ‖F y‖) = symmIntervalAverage g x r := by
      rw [symmIntervalAverage_of_pos hr]
      simp [hF, g]
    rw [hnorm_eq]
    by_cases hrT : r ≤ T
    · exact isMaxOn_iff.mp hr₀_max r ⟨hr.le, hrT⟩
    · push Not at hrT
      let b : ℝ := Int.fract (r / T) * T
      let n : ℤ := ⌊r / T⌋
      have hb_mem : b ∈ Set.Icc 0 T := mem_Icc_of_Ico (Int.fract_div_mul_self_mem_Ico T r hT)
      have hr_eq : b + n • T = r := Int.fract_div_mul_self_add_zsmul_eq T r hT.ne'
      have hn_nonneg : 0 ≤ n := Int.floor_nonneg.mpr (div_nonneg hr.le hT.le)
      have hint : ∀ t₁ t₂, IntervalIntegrable g volume t₁ t₂ :=
        fun t₁ t₂ ↦ hg_cont.intervalIntegrable t₁ t₂
      have hper_int : ∫ t in (x - T / 2)..(x - T / 2 + T), g t ≤ T * a := by
        have hT2_pos : 0 < T / 2 := half_pos hT
        have hT2_le : symmIntervalAverage g x (T / 2) ≤ a :=
          isMaxOn_iff.mp hr₀_max (T / 2) ⟨hT2_pos.le, by linarith⟩
        rw [symmIntervalAverage_eq_intervalIntegral hT2_pos] at hT2_le
        rw [show x - T / 2 + T = x + T / 2 by ring]
        have hmul := mul_le_mul_of_nonneg_left hT2_le hT.le
        have h2 : T * (2 * (T / 2))⁻¹ = 1 := by field_simp [hT.ne']
        rwa [← mul_assoc, h2, one_mul] at hmul
      have hb_int : ∫ t in (x - b)..(x + b), g t ≤ 2 * b * a := by
        rcases hb_mem.1.eq_or_lt with hb0 | hb_pos
        · simp [← hb0]
        · have hb_le : symmIntervalAverage g x b ≤ a := isMaxOn_iff.mp hr₀_max b hb_mem
          rw [symmIntervalAverage_eq_intervalIntegral hb_pos] at hb_le
          have h2b : 0 < 2 * b := by linarith
          have hmul := mul_le_mul_of_nonneg_left hb_le h2b.le
          rwa [← mul_assoc, mul_inv_cancel₀ h2b.ne', one_mul] at hmul
      have hn_cast_nonneg : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_nonneg
      have hwing₁ : ∫ t in (x - r)..(x - b), g t ≤ (n : ℝ) * (T * a) := by
        rw [show x - b = (x - r) + n • T by rw [← hr_eq, zsmul_eq_mul]; ring,
          hg_per.intervalIntegral_add_zsmul_eq n (x - r) hint,
          hg_per.intervalIntegral_add_eq (x - r) (x - T / 2), zsmul_eq_mul]
        exact mul_le_mul_of_nonneg_left hper_int hn_cast_nonneg
      have hwing₂ : ∫ t in (x + b)..(x + r), g t ≤ (n : ℝ) * (T * a) := by
        rw [show x + r = (x + b) + n • T by rw [← hr_eq, zsmul_eq_mul]; ring,
          hg_per.intervalIntegral_add_zsmul_eq n (x + b) hint,
          hg_per.intervalIntegral_add_eq (x + b) (x - T / 2), zsmul_eq_mul]
        exact mul_le_mul_of_nonneg_left hper_int hn_cast_nonneg
      have hsplit : ∫ t in (x - r)..(x + r), g t =
          (∫ t in (x - r)..(x - b), g t) + (∫ t in (x - b)..(x + b), g t) +
            ∫ t in (x + b)..(x + r), g t := by
        rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
          intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
      have hr_cast : b + (n : ℝ) * T = r := by simpa [zsmul_eq_mul] using hr_eq
      have hsum_eq : 2 * b * a + 2 * ((n : ℝ) * (T * a)) = 2 * r * a := by
        rw [← hr_cast]; ring
      have htot : ∫ t in (x - r)..(x + r), g t ≤ 2 * r * a := by linarith
      have h2r : 0 < 2 * r := by linarith
      rw [symmIntervalAverage_eq_intervalIntegral hr]
      exact (mul_le_mul_of_nonneg_left htot (inv_pos.mpr h2r).le).trans_eq
        (by field_simp [hr.ne'])
  · rcases hr₀_mem.1.eq_or_lt with hr₀0 | hr₀_pos
    · rw [← hr₀0, symmIntervalAverage_zero, ← hF]
      simpa [hF, g] using norm_apply_le_realMaximalFunction (μ := volume) F x
    · rw [← hF]
      simpa [a, symmIntervalAverage_of_pos hr₀_pos, hF, g] using
        setAverage_norm_ball_le_realMaximalFunction (μ := volume) F x hr₀_pos

/-! ### 3. The $2$-Periodic Sawtooth Map and `HolderSpace 1 ℝ ℝ` Sequence -/

/-- The $2$-periodic even $1$-Lipschitz sawtooth map on `ℝ`, defined as the Euclidean distance from
`x` to the lattice `2ℤ`, satisfying `sawtooth x = |x|` for `x ∈ Set.Icc (-1) 1`. -/
def sawtooth (x : ℝ) : ℝ :=
  Metric.infDist x (Set.range fun k : ℤ ↦ 2 * (k : ℝ))

/-- Explicit `Metric.infDist` formula for `sawtooth`. -/
theorem sawtooth_def (x : ℝ) :
    sawtooth x = Metric.infDist x (Set.range fun k : ℤ ↦ 2 * (k : ℝ)) := by rfl

/-- `sawtooth` is globally `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_sawtooth : LipschitzWith 1 sawtooth :=
  Metric.lipschitz_infDist_pt _

/-- `sawtooth` is continuous on `ℝ`. -/
theorem continuous_sawtooth : Continuous sawtooth :=
  lipschitzWith_sawtooth.continuous

attribute [local fun_prop] continuous_sawtooth

/-- `sawtooth` is nonnegative everywhere on `ℝ`. -/
theorem sawtooth_nonneg (x : ℝ) : 0 ≤ sawtooth x :=
  Metric.infDist_nonneg

@[simp, grind =] theorem abs_sawtooth (x : ℝ) : |sawtooth x| = sawtooth x :=
  abs_of_nonneg (sawtooth_nonneg x)

@[simp, grind =] theorem sawtooth_neg (x : ℝ) : sawtooth (-x) = sawtooth x := by
  have himg : (Neg.neg '' Set.range fun k : ℤ ↦ 2 * (k : ℝ)) =
      Set.range fun k : ℤ ↦ 2 * (k : ℝ) := by
    ext y
    simp only [mem_image, mem_range]
    exact ⟨fun ⟨_, ⟨k, hk⟩, hy⟩ ↦ ⟨-k, by push_cast; linarith⟩,
      fun ⟨k, hk⟩ ↦ ⟨-y, ⟨-k, by push_cast; linarith⟩, neg_neg y⟩⟩
  rw [sawtooth_def, ← himg, Metric.infDist_image isometry_neg, ← sawtooth_def]

/-- `sawtooth` is `2`-periodic on `ℝ`. -/
theorem periodic_sawtooth : Function.Periodic sawtooth 2 := by
  have hiso : Isometry (fun y : ℝ ↦ y + 2) :=
    Isometry.of_dist_eq fun a b ↦ dist_add_right a b 2
  have himg : ((fun y : ℝ ↦ y + 2) '' Set.range fun k : ℤ ↦ 2 * (k : ℝ)) =
      Set.range fun k : ℤ ↦ 2 * (k : ℝ) := by
    ext y
    simp only [mem_image, mem_range]
    exact ⟨fun ⟨_, ⟨k, hk⟩, hy⟩ ↦ ⟨k + 1, by push_cast; linarith⟩,
      fun ⟨k, hk⟩ ↦ ⟨y - 2, ⟨k - 1, by push_cast; linarith⟩, by ring⟩⟩
  intro x
  rw [sawtooth_def, ← himg, Metric.infDist_image hiso, ← sawtooth_def]

/-- On `Set.Icc (-1) 1`, `sawtooth x` agrees with `|x|`. -/
theorem sawtooth_eq_abs {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) : sawtooth x = |x| := by
  rw [sawtooth_def]
  have h0_mem : (0 : ℝ) ∈ Set.range fun k : ℤ ↦ 2 * (k : ℝ) := ⟨0, by simp⟩
  refine le_antisymm ((Metric.infDist_le_dist_of_mem h0_mem).trans_eq (by simp)) ?_
  refine (Metric.le_infDist ⟨0, h0_mem⟩).mpr ?_
  rintro _ ⟨k, rfl⟩
  rw [Real.dist_eq]
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
    have h1 : |x| ≤ x - 2 * (k : ℝ) := abs_le.mpr ⟨by linarith [hx.1, hx.2], by linarith [hx.1]⟩
    exact h1.trans (le_abs_self (x - 2 * (k : ℝ)))
  · simp
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hk
    have h1 : |x| ≤ 2 * (k : ℝ) - x := abs_le.mpr ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩
    have h2 : 2 * (k : ℝ) - x ≤ |x - 2 * (k : ℝ)| := by linarith [neg_le_abs (x - 2 * (k : ℝ))]
    exact h1.trans h2

/-- `sawtooth` is bounded above by `1` everywhere on `ℝ`. -/
theorem sawtooth_le_one (x : ℝ) : sawtooth x ≤ 1 := by
  let u : ℝ := Int.fract ((x + 1) / 2) * 2 - 1
  have hu_Ico := Int.fract_div_mul_self_mem_Ico 2 (x + 1) two_pos
  have hu_mem : u ∈ Set.Icc (-1) 1 := ⟨by linarith [hu_Ico.1], by linarith [hu_Ico.2]⟩
  have hx_eq : x = u + ⌊(x + 1) / 2⌋ • (2 : ℝ) := by
    have h := Int.fract_div_mul_self_add_zsmul_eq 2 (x + 1) two_ne_zero
    linarith
  rw [hx_eq, periodic_apply_add_zsmul periodic_sawtooth, sawtooth_eq_abs hu_mem]
  exact abs_le.mpr hu_mem

/-- Reflection symmetry of `sawtooth` across `1 / 2`: `sawtooth (1 / 2 + s) + sawtooth (1 / 2 - s)`
equals `1` for all `s : ℝ`. -/
theorem sawtooth_half_add_add_sawtooth_half_sub (s : ℝ) :
    sawtooth (1 / 2 + s) + sawtooth (1 / 2 - s) = 1 := by
  let h : ℝ → ℝ := fun u ↦ sawtooth (1 / 2 + u) + sawtooth (1 / 2 - u)
  have h_per : Function.Periodic h 1 := fun u ↦ by
    have h1 : sawtooth (1 / 2 + (u + 1)) = sawtooth (1 / 2 - u) := by
      rw [show 1 / 2 + (u + 1) = (u - 1 / 2) + 2 by ring, periodic_sawtooth (u - 1 / 2),
        show u - 1 / 2 = -(1 / 2 - u) by ring, sawtooth_neg]
    have h2 : sawtooth (1 / 2 - (u + 1)) = sawtooth (1 / 2 + u) := by
      rw [show 1 / 2 - (u + 1) = -(1 / 2 + u) by ring, sawtooth_neg]
    dsimp [h]
    linarith
  have h_Icc : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2), h u = 1 := fun u hu ↦ by
    dsimp [h]
    rw [sawtooth_eq_abs ⟨by linarith [hu.1], by linarith [hu.2]⟩,
      sawtooth_eq_abs ⟨by linarith [hu.2], by linarith [hu.1]⟩,
      abs_of_nonneg (by linarith [hu.1]), abs_of_nonneg (by linarith [hu.2])]
    ring
  let u : ℝ := Int.fract s
  have hu_mem : u ∈ Set.Ico 0 1 := ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩
  have hs_eq : h s = h u := by
    have hs : s = u + ⌊s⌋ • (1 : ℝ) := by
      rw [zsmul_eq_mul, mul_one]
      exact (Int.fract_add_floor s).symm
    conv_lhs => rw [hs]
    exact periodic_apply_add_zsmul h_per ⌊s⌋ u
  change h s = 1
  rw [hs_eq]
  rcases le_or_gt u (1 / 2) with hu_le | hu_gt
  · exact h_Icc u ⟨hu_mem.1, hu_le⟩
  · have h_even : h (u - 1) = h (1 - u) := by
      dsimp [h]
      rw [show 1 / 2 + (u - 1) = 1 / 2 - (1 - u) by ring,
        show 1 / 2 - (u - 1) = 1 / 2 + (1 - u) by ring, add_comm]
    have hu_per : h u = h (u - 1) := by
      simpa [sub_add_cancel] using h_per (u - 1)
    rw [hu_per, h_even]
    exact h_Icc (1 - u) ⟨by linarith [hu_mem.2], by linarith [hu_gt]⟩

/-- Every symmetric interval average of `sawtooth` centered at `1 / 2` equals `1 / 2`. -/
theorem symmIntervalAverage_sawtooth_half {r : ℝ} (hr : 0 ≤ r) :
    symmIntervalAverage sawtooth (1 / 2) r = 1 / 2 := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · rw [symmIntervalAverage_zero, sawtooth_eq_abs ⟨by norm_num, by norm_num⟩]
    norm_num
  · have h1 : ∫ s in (-r)..r, sawtooth (1 / 2 + s) =
        ∫ t in (1 / 2 - r)..(1 / 2 + r), sawtooth t := by
      have hc := intervalIntegral.integral_comp_add_left (a := -r) (b := r) sawtooth (1 / 2)
      rwa [show (1 / 2 : ℝ) + -r = 1 / 2 - r by ring] at hc
    have h2 : ∫ s in (-r)..r, sawtooth (1 / 2 - s) =
        ∫ t in (1 / 2 - r)..(1 / 2 + r), sawtooth t := by
      have hc := intervalIntegral.integral_comp_sub_left (a := -r) (b := r) sawtooth (1 / 2)
      rwa [show (1 / 2 : ℝ) - -r = 1 / 2 + r by ring] at hc
    have hsum : (∫ s in (-r)..r, sawtooth (1 / 2 + s)) +
        (∫ s in (-r)..r, sawtooth (1 / 2 - s)) = 2 * r := by
      rw [← intervalIntegral.integral_add (f := fun s ↦ sawtooth (1 / 2 + s))
        (g := fun s ↦ sawtooth (1 / 2 - s))
        ((by fun_prop : Continuous fun s ↦ sawtooth (1 / 2 + s)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun s ↦ sawtooth (1 / 2 - s)).intervalIntegrable _ _)]
      simp_rw [sawtooth_half_add_add_sawtooth_half_sub]
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [symmIntervalAverage_eq_intervalIntegral hr_pos,
      show ∫ t in (1 / 2 - r)..(1 / 2 + r), sawtooth t = r by linarith]
    field_simp [hr_pos.ne']

/-- `sawtooth` bundled as a bounded continuous function `ℝ →ᵇ ℝ`. -/
def sawtoothBCF : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup sawtooth continuous_sawtooth 1 fun x ↦ by
    rw [Real.norm_eq_abs, abs_sawtooth]
    exact sawtooth_le_one x

/-- Explicit definition of `sawtoothBCF`. -/
theorem sawtoothBCF_def :
    sawtoothBCF = BoundedContinuousFunction.ofNormedAddCommGroup sawtooth continuous_sawtooth 1
      (fun x ↦ by rw [Real.norm_eq_abs, abs_sawtooth]; exact sawtooth_le_one x) := by rfl

@[simp, grind =] theorem sawtoothBCF_apply (x : ℝ) : sawtoothBCF x = sawtooth x := by
  rw [sawtoothBCF_def, BoundedContinuousFunction.coe_ofNormedAddCommGroup]

/-- The $2$-periodic sawtooth map bundled as an element of `TauCeti.HolderSpace 1 ℝ ℝ`. -/
def sawtoothHolder : TauCeti.HolderSpace 1 ℝ ℝ :=
  TauCeti.HolderSpace.ofBoundedContinuousFunction sawtoothBCF
    (by
      have hcoe : (sawtoothBCF : ℝ → ℝ) = sawtooth := funext sawtoothBCF_apply
      rw [hcoe]
      exact (holderWith_one.mpr lipschitzWith_sawtooth).memHolder)

/-- Explicit definition of `sawtoothHolder`. -/
theorem sawtoothHolder_def :
    sawtoothHolder = TauCeti.HolderSpace.ofBoundedContinuousFunction sawtoothBCF
      (by
        have hcoe : (sawtoothBCF : ℝ → ℝ) = sawtooth := funext sawtoothBCF_apply
        rw [hcoe]
        exact (holderWith_one.mpr lipschitzWith_sawtooth).memHolder) := by rfl

@[simp, grind =] theorem sawtoothHolder_apply (x : ℝ) : sawtoothHolder x = sawtooth x := by
  rw [sawtoothHolder_def, TauCeti.HolderSpace.ofBoundedContinuousFunction_apply, sawtoothBCF_apply]

/-- Coercion of `sawtoothHolder` to `ℝ → ℝ` is `sawtooth`. -/
theorem coe_sawtoothHolder : (sawtoothHolder : ℝ → ℝ) = sawtooth :=
  funext sawtoothHolder_apply

/-- Shifted sawtooth sequence `sawtoothShiftSeq n` in `TauCeti.HolderSpace 1 ℝ ℝ`, given pointwise
by `sawtooth x - 1 / ((n : ℝ) + 1)`. -/
def sawtoothShiftSeq (n : ℕ) : TauCeti.HolderSpace 1 ℝ ℝ :=
  sawtoothHolder - TauCeti.HolderSpace.const (1 / ((n : ℝ) + 1))

/-- Explicit definition of `sawtoothShiftSeq`. -/
theorem sawtoothShiftSeq_def (n : ℕ) :
    sawtoothShiftSeq n = sawtoothHolder - TauCeti.HolderSpace.const (1 / ((n : ℝ) + 1)) := by rfl

@[simp, grind =] theorem sawtoothShiftSeq_apply (n : ℕ) (x : ℝ) :
    sawtoothShiftSeq n x = sawtooth x - 1 / ((n : ℝ) + 1) := by
  rw [sawtoothShiftSeq_def, TauCeti.HolderSpace.sub_apply, sawtoothHolder_apply,
    TauCeti.HolderSpace.const_apply]

/-- `sawtoothShiftSeq` converges to `sawtoothHolder` in the Banach space
`TauCeti.HolderSpace 1 ℝ ℝ`. -/
theorem tendsto_sawtoothShiftSeq :
    Filter.Tendsto sawtoothShiftSeq Filter.atTop (𝓝 sawtoothHolder) := by
  have h0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let L := TauCeti.HolderSpace.constL (α := 1) (X := ℝ) (Y := ℝ)
  have hL : Tendsto (fun n : ℕ ↦ L (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 (L 0)) :=
    (L.continuous.tendsto 0).comp h0
  rw [map_zero] at hL
  have hsub : Tendsto (fun n : ℕ ↦ sawtoothHolder - L (1 / ((n : ℝ) + 1) : ℝ)) atTop
      (𝓝 (sawtoothHolder - 0)) :=
    tendsto_const_nhds.sub hL
  rw [sub_zero] at hsub
  exact hsub.congr fun n ↦ by rw [sawtoothShiftSeq_def, TauCeti.HolderSpace.constL_apply]

/-! ### 4. Piecewise-Quadratic Antiderivative and Maximal Function of `sawtooth` -/

/-- Explicit $C^1$ piecewise-quadratic antiderivative of `sawtooth` on `Set.Icc (-2) 3`. -/
def sawtoothPrim (t : ℝ) : ℝ :=
  if t ≤ -1 then -1 + (t + 2) ^ 2 / 2
  else if t ≤ 0 then -(t ^ 2) / 2
  else if t ≤ 1 then t ^ 2 / 2
  else if t ≤ 2 then 1 - (2 - t) ^ 2 / 2
  else 1 + (t - 2) ^ 2 / 2

/-- Explicit piecewise formula for `sawtoothPrim`. -/
theorem sawtoothPrim_def (t : ℝ) :
    sawtoothPrim t =
      if t ≤ -1 then -1 + (t + 2) ^ 2 / 2
      else if t ≤ 0 then -(t ^ 2) / 2
      else if t ≤ 1 then t ^ 2 / 2
      else if t ≤ 2 then 1 - (2 - t) ^ 2 / 2
      else 1 + (t - 2) ^ 2 / 2 := by rfl

private lemma sawtoothPrim_of_le_neg_one {t : ℝ} (ht : t ≤ -1) :
    sawtoothPrim t = -1 + (t + 2) ^ 2 / 2 := by simp [sawtoothPrim_def, ht]

private lemma sawtoothPrim_of_mem_Icc_neg_one_zero {t : ℝ} (ht : t ∈ Set.Icc (-1) 0) :
    sawtoothPrim t = -(t ^ 2) / 2 := by
  rcases ht.1.eq_or_lt with rfl | hgt
  · norm_num [sawtoothPrim_def]
  · simp [sawtoothPrim_def, not_le.mpr hgt, ht.2]

private lemma sawtoothPrim_of_mem_Icc_zero_one {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    sawtoothPrim t = t ^ 2 / 2 := by
  rcases ht.1.eq_or_lt with rfl | hgt
  · norm_num [sawtoothPrim_def]
  · simp [sawtoothPrim_def, show ¬ t ≤ -1 by linarith, not_le.mpr hgt, ht.2]

private lemma sawtoothPrim_of_mem_Icc_one_two {t : ℝ} (ht : t ∈ Set.Icc 1 2) :
    sawtoothPrim t = 1 - (2 - t) ^ 2 / 2 := by
  rcases ht.1.eq_or_lt with rfl | hgt
  · norm_num [sawtoothPrim_def]
  · simp [sawtoothPrim_def, show ¬ t ≤ -1 by linarith, show ¬ t ≤ 0 by linarith,
      not_le.mpr hgt, ht.2]

private lemma sawtoothPrim_of_ge_two {t : ℝ} (ht : 2 ≤ t) :
    sawtoothPrim t = 1 + (t - 2) ^ 2 / 2 := by
  rcases ht.eq_or_lt with rfl | hgt
  · norm_num [sawtoothPrim_def]
  · simp [sawtoothPrim_def, show ¬ t ≤ -1 by linarith, show ¬ t ≤ 0 by linarith,
      show ¬ t ≤ 1 by linarith, not_le.mpr hgt]

private lemma hasDerivAt_of_Icc_glue {f p q : ℝ → ℝ} {a x b f' : ℝ} (hax : a < x) (hxb : x < b)
    (hp : HasDerivAt p f' x) (hq : HasDerivAt q f' x)
    (hfp : ∀ y ∈ Set.Icc a x, f y = p y) (hfq : ∀ y ∈ Set.Icc x b, f y = q y) :
    HasDerivAt f f' x := by
  have hopen : Set.Ioo a b ∈ 𝓝 x := Ioo_mem_nhds hax hxb
  have h₁ : HasDerivWithinAt f f' (Set.Iic x) x := by
    refine (hp.hasDerivWithinAt (s := Set.Iic x)).congr_of_eventuallyEq ?_ (hfp x ⟨hax.le, le_rfl⟩)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hopen] with y hy₁ hy₂
      using hfp y ⟨hy₂.1.le, hy₁⟩
  have h₂ : HasDerivWithinAt f f' (Set.Ici x) x := by
    refine (hq.hasDerivWithinAt (s := Set.Ici x)).congr_of_eventuallyEq ?_ (hfq x ⟨le_rfl, hxb.le⟩)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hopen] with y hy₁ hy₂
      using hfq y ⟨hy₁, hy₂.2.le⟩
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := x)]
  exact h₁.union h₂

private lemma hasDerivAt_quad (a b c u : ℝ) :
    HasDerivAt (fun y : ℝ ↦ a * y ^ 2 + b * y + c) (2 * a * u + b) u := by
  rw [hasDerivAt_iff_tendsto]
  have hcont : Continuous (fun y : ℝ ↦ |a| * |y - u|) :=
    continuous_const.mul (continuous_id.sub continuous_const).abs
  have htend : Tendsto (fun y : ℝ ↦ |a| * |y - u|) (𝓝 u) (𝓝 0) := by
    simpa using hcont.tendsto u
  refine htend.congr fun y ↦ ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul,
    show a * y ^ 2 + b * y + c - (a * u ^ 2 + b * u + c) - (y - u) * (2 * a * u + b) =
      a * (y - u) ^ 2 by ring,
    abs_mul, abs_pow]
  rcases eq_or_ne (|y - u|) 0 with h0 | hne
  · simp [h0]
  · field_simp [hne]

private lemma sawtooth_of_mem_Icc_neg_two_neg_one {t : ℝ} (ht : t ∈ Set.Icc (-2) (-1)) :
    sawtooth t = t + 2 := by
  rw [← periodic_sawtooth t, sawtooth_eq_abs ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    abs_of_nonneg (by linarith [ht.1])]

private lemma sawtooth_of_mem_Icc_one_two {t : ℝ} (ht : t ∈ Set.Icc 1 2) :
    sawtooth t = 2 - t := by
  rw [show t = (t - 2) + 2 by ring, periodic_sawtooth (t - 2),
    sawtooth_eq_abs ⟨by linarith [ht.1], by linarith [ht.2]⟩, abs_of_nonpos (by linarith [ht.2])]
  ring

private lemma sawtooth_of_mem_Icc_two_three {t : ℝ} (ht : t ∈ Set.Icc 2 3) :
    sawtooth t = t - 2 := by
  rw [show t = (t - 2) + 2 by ring, periodic_sawtooth (t - 2),
    sawtooth_eq_abs ⟨by linarith [ht.1], by linarith [ht.2]⟩, abs_of_nonneg (by linarith [ht.1])]
  ring

/-- `sawtoothPrim` has derivative `sawtooth t` at every `t ∈ Set.Icc (-2) 3`. -/
theorem hasDerivAt_sawtoothPrim {t : ℝ} (ht : t ∈ Set.Icc (-2) 3) :
    HasDerivAt sawtoothPrim (sawtooth t) t := by
  have hd₁ : ∀ u : ℝ, HasDerivAt (fun y : ℝ ↦ -1 + (y + 2) ^ 2 / 2) (u + 2) u := fun u ↦ by
    rw [show (fun y : ℝ ↦ -1 + (y + 2) ^ 2 / 2) = fun y ↦ 1 / 2 * y ^ 2 + 2 * y + 1 from
      funext fun _ ↦ by ring, show u + 2 = 2 * (1 / 2) * u + 2 by ring]
    exact hasDerivAt_quad (1 / 2) 2 1 u
  have hd₂ : ∀ u : ℝ, HasDerivAt (fun y : ℝ ↦ -(y ^ 2) / 2) (-u) u := fun u ↦ by
    rw [show (fun y : ℝ ↦ -(y ^ 2) / 2) = fun y ↦ -1 / 2 * y ^ 2 + 0 * y + 0 from
      funext fun _ ↦ by ring, show -u = 2 * (-1 / 2) * u + 0 by ring]
    exact hasDerivAt_quad (-1 / 2) 0 0 u
  have hd₃ : ∀ u : ℝ, HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) u u := fun u ↦ by
    have h := hasDerivAt_quad (1 / 2) 0 0 u
    rwa [show (fun y : ℝ ↦ 1 / 2 * y ^ 2 + 0 * y + 0) = fun y ↦ y ^ 2 / 2 from
      funext fun _ ↦ by ring, show 2 * (1 / 2) * u + 0 = u by ring] at h
  have hd₄ : ∀ u : ℝ, HasDerivAt (fun y : ℝ ↦ 1 - (2 - y) ^ 2 / 2) (2 - u) u := fun u ↦ by
    rw [show (fun y : ℝ ↦ 1 - (2 - y) ^ 2 / 2) = fun y ↦ -1 / 2 * y ^ 2 + 2 * y + -1 from
      funext fun _ ↦ by ring, show 2 - u = 2 * (-1 / 2) * u + 2 by ring]
    exact hasDerivAt_quad (-1 / 2) 2 (-1) u
  have hd₅ : ∀ u : ℝ, HasDerivAt (fun y : ℝ ↦ 1 + (y - 2) ^ 2 / 2) (u - 2) u := fun u ↦ by
    rw [show (fun y : ℝ ↦ 1 + (y - 2) ^ 2 / 2) = fun y ↦ 1 / 2 * y ^ 2 + -2 * y + 3 from
      funext fun _ ↦ by ring, show u - 2 = 2 * (1 / 2) * u + -2 by ring]
    exact hasDerivAt_quad (1 / 2) (-2) 3 u
  rcases lt_trichotomy t (-1) with ht1 | rfl | ht1
  · rw [sawtooth_of_mem_Icc_neg_two_neg_one ⟨ht.1, ht1.le⟩]
    refine (hd₁ t).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ht1] with y hy using sawtoothPrim_of_le_neg_one hy.le
  · rw [sawtooth_eq_abs ⟨by norm_num, by norm_num⟩, abs_neg, abs_one]
    have hd₁_neg1 : HasDerivAt (fun y : ℝ ↦ -1 + (y + 2) ^ 2 / 2) 1 (-1) := by
      have h := hd₁ (-1)
      rwa [show (-1 : ℝ) + 2 = 1 by norm_num] at h
    exact hasDerivAt_of_Icc_glue (a := -2) (b := 0) (by norm_num) (by norm_num)
      hd₁_neg1 (by simpa using hd₂ (-1))
      (fun _ hy ↦ sawtoothPrim_of_le_neg_one hy.2)
      (fun _ hy ↦ sawtoothPrim_of_mem_Icc_neg_one_zero hy)
  · rcases lt_trichotomy t 0 with ht0 | rfl | ht0
    · rw [sawtooth_eq_abs ⟨by linarith, by linarith⟩, abs_of_neg ht0]
      refine (hd₂ t).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds ht1, gt_mem_nhds ht0] with y hy1 hy0
        using sawtoothPrim_of_mem_Icc_neg_one_zero ⟨hy1.le, hy0.le⟩
    · rw [sawtooth_eq_abs ⟨by norm_num, by norm_num⟩, abs_zero]
      exact hasDerivAt_of_Icc_glue (a := -1) (b := 1) (by norm_num) (by norm_num)
        (by simpa using hd₂ 0) (hd₃ 0)
        (fun _ hy ↦ sawtoothPrim_of_mem_Icc_neg_one_zero hy)
        (fun _ hy ↦ sawtoothPrim_of_mem_Icc_zero_one hy)
    · rcases lt_trichotomy t 1 with ht_one | rfl | ht_one
      · rw [sawtooth_eq_abs ⟨by linarith, by linarith⟩, abs_of_pos ht0]
        refine (hd₃ t).congr_of_eventuallyEq ?_
        filter_upwards [lt_mem_nhds ht0, gt_mem_nhds ht_one] with y hy0 hy1
          using sawtoothPrim_of_mem_Icc_zero_one ⟨hy0.le, hy1.le⟩
      · rw [sawtooth_eq_abs ⟨by norm_num, by norm_num⟩, abs_one]
        have hd₄1 : HasDerivAt (fun y : ℝ ↦ 1 - (2 - y) ^ 2 / 2) 1 1 := by
          have h := hd₄ 1
          rwa [show (2 : ℝ) - 1 = 1 by norm_num] at h
        exact hasDerivAt_of_Icc_glue (a := 0) (b := 2) (by norm_num) (by norm_num)
          (hd₃ 1) hd₄1
          (fun _ hy ↦ sawtoothPrim_of_mem_Icc_zero_one hy)
          (fun _ hy ↦ sawtoothPrim_of_mem_Icc_one_two hy)
      · rcases lt_trichotomy t 2 with ht_two | rfl | ht_two
        · rw [sawtooth_of_mem_Icc_one_two ⟨ht_one.le, ht_two.le⟩]
          refine (hd₄ t).congr_of_eventuallyEq ?_
          filter_upwards [lt_mem_nhds ht_one, gt_mem_nhds ht_two] with y hy1 hy2
            using sawtoothPrim_of_mem_Icc_one_two ⟨hy1.le, hy2.le⟩
        · rw [sawtooth_of_mem_Icc_one_two ⟨by norm_num, by norm_num⟩]
          norm_num
          exact hasDerivAt_of_Icc_glue (a := 1) (b := 3) (by norm_num) (by norm_num)
            (by simpa using hd₄ 2) (by simpa using hd₅ 2)
            (fun _ hy ↦ sawtoothPrim_of_mem_Icc_one_two hy)
            (fun _ hy ↦ sawtoothPrim_of_ge_two hy.1)
        · rw [sawtooth_of_mem_Icc_two_three ⟨ht_two.le, ht.2⟩]
          refine (hd₅ t).congr_of_eventuallyEq ?_
          filter_upwards [lt_mem_nhds ht_two] with y hy2 using sawtoothPrim_of_ge_two hy2.le

private lemma intervalIntegral_sawtooth_eq_sub {a b : ℝ} (ha : a ∈ Set.Icc (-2) 3)
    (hb : b ∈ Set.Icc (-2) 3) :
    ∫ t in a..b, sawtooth t = sawtoothPrim b - sawtoothPrim a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ ht ↦ hasDerivAt_sawtoothPrim
      ⟨(le_min ha.1 hb.1).trans ht.1, ht.2.trans (max_le ha.2 hb.2)⟩)
    (continuous_sawtooth.intervalIntegrable a b)

private lemma add_div_two_ge_sqrt {A s : ℝ} (hA : 0 ≤ A) (hs : 0 < s) :
    Real.sqrt A ≤ s / 2 + A / (2 * s) := by
  have h2s : 0 < 2 * s := by linarith
  have hmul : 2 * s * Real.sqrt A ≤ s ^ 2 + A := by
    nlinarith [sq_nonneg (s - Real.sqrt A), Real.sq_sqrt hA]
  have hdiv : Real.sqrt A ≤ (s ^ 2 + A) / (2 * s) := (le_div_iff₀ h2s).mpr (by linarith)
  exact hdiv.trans_eq (by field_simp [hs.ne'])

private lemma symmIntervalAverage_sawtooth_le_add_abs_sub (x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    symmIntervalAverage sawtooth x r ≤ 1 / 2 + |x - 1 / 2| := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · rw [symmIntervalAverage_zero]
    have hlip := lipschitzWith_sawtooth.dist_le_mul x (1 / 2)
    have hhalf : sawtooth (1 / 2) = 1 / 2 := by
      rw [sawtooth_eq_abs ⟨by norm_num, by norm_num⟩]; norm_num
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, hhalf] at hlip
    linarith [le_abs_self (sawtooth x - 1 / 2)]
  · have hpoint : ∀ s : ℝ, sawtooth (x + s) + sawtooth (x - s) ≤ 1 + 2 * |x - 1 / 2| := fun s ↦ by
      have h1 := lipschitzWith_sawtooth.dist_le_mul (x + s) (1 / 2 + s)
      have h2 := lipschitzWith_sawtooth.dist_le_mul (x - s) (1 / 2 - s)
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
        show |(x + s) - (1 / 2 + s)| = |x - 1 / 2| from congrArg abs (by ring)] at h1
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
        show |(x - s) - (1 / 2 - s)| = |x - 1 / 2| from congrArg abs (by ring)] at h2
      linarith [le_abs_self (sawtooth (x + s) - sawtooth (1 / 2 + s)),
        le_abs_self (sawtooth (x - s) - sawtooth (1 / 2 - s)),
        sawtooth_half_add_add_sawtooth_half_sub s]
    have h1 : ∫ s in (-r)..r, sawtooth (x + s) = ∫ t in (x - r)..(x + r), sawtooth t := by
      have hc := intervalIntegral.integral_comp_add_left (a := -r) (b := r) sawtooth x
      rwa [show x + -r = x - r by ring] at hc
    have h2 : ∫ s in (-r)..r, sawtooth (x - s) = ∫ t in (x - r)..(x + r), sawtooth t := by
      have hc := intervalIntegral.integral_comp_sub_left (a := -r) (b := r) sawtooth x
      rwa [show x - -r = x + r by ring] at hc
    have hle : (-r : ℝ) ≤ r := by linarith
    have hint_sum : (∫ s in (-r)..r, sawtooth (x + s)) + (∫ s in (-r)..r, sawtooth (x - s)) ≤
        (2 * r) * (1 + 2 * |x - 1 / 2|) := by
      rw [← intervalIntegral.integral_add (f := fun s ↦ sawtooth (x + s))
        (g := fun s ↦ sawtooth (x - s))
        ((by fun_prop : Continuous fun s ↦ sawtooth (x + s)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun s ↦ sawtooth (x - s)).intervalIntegrable _ _)]
      refine (intervalIntegral.integral_mono_on hle
        ((by fun_prop : Continuous fun s ↦ sawtooth (x + s) + sawtooth (x - s)).intervalIntegrable
          _ _)
        intervalIntegrable_const fun s _ ↦ hpoint s).trans_eq ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hint_le : ∫ t in (x - r)..(x + r), sawtooth t ≤ (2 * r) * (1 / 2 + |x - 1 / 2|) := by
      linarith
    have h2r : 0 < 2 * r := by linarith
    rw [symmIntervalAverage_eq_intervalIntegral hr_pos]
    exact (mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr h2r).le).trans_eq
      (by field_simp [h2r.ne'])

private lemma symmIntervalAverage_sawtooth_le_two_sub_sqrt {x r : ℝ}
    (hx : x ∈ Set.Icc 0 (1 / 2)) (hr : r ∈ Set.Icc 0 2) :
    symmIntervalAverage sawtooth x r ≤ 2 - Real.sqrt (x ^ 2 + 2) := by
  have hsqrt_le : Real.sqrt (x ^ 2 + 2) ≤ 3 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_le_sqrt (by nlinarith [hx.1, hx.2])
  have hamgm : ∀ s > 0, 2 - s / 2 - (x ^ 2 + 2) / (2 * s) ≤ 2 - Real.sqrt (x ^ 2 + 2) :=
    fun s hs ↦ by linarith [add_div_two_ge_sqrt (by positivity : 0 ≤ x ^ 2 + 2) hs]
  rcases hr.1.eq_or_lt with rfl | hr_pos
  · rw [symmIntervalAverage_zero, sawtooth_eq_abs ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      abs_of_nonneg hx.1]
    linarith [hx.2]
  · have h2r : 0 < 2 * r := by linarith
    have h_int : symmIntervalAverage sawtooth x r =
        (2 * r)⁻¹ * (sawtoothPrim (x + r) - sawtoothPrim (x - r)) := by
      rw [symmIntervalAverage_eq_intervalIntegral hr_pos,
        intervalIntegral_sawtooth_eq_sub ⟨by linarith [hx.1, hr.2], by linarith [hx.2, hr_pos]⟩
          ⟨by linarith [hx.1, hr_pos], by linarith [hx.2, hr.2]⟩]
    rcases le_or_gt r (1 - x) with hr1 | hr1
    · rcases le_or_gt r x with hrx | hrx
      · rw [h_int, sawtoothPrim_of_mem_Icc_zero_one ⟨by linarith [hx.1], by linarith [hr1]⟩,
          sawtoothPrim_of_mem_Icc_zero_one ⟨by linarith, by linarith [hx.2]⟩]
        have hval : (2 * r)⁻¹ * ((x + r) ^ 2 / 2 - (x - r) ^ 2 / 2) = x := by
          field_simp [hr_pos.ne']; ring
        linarith [hx.2]
      · rw [h_int, sawtoothPrim_of_mem_Icc_zero_one ⟨by linarith [hx.1], by linarith [hr1]⟩,
          sawtoothPrim_of_mem_Icc_neg_one_zero ⟨by linarith [hx.1, hr1], by linarith⟩]
        have hnum : (x + r) ^ 2 / 2 - -((x - r) ^ 2) / 2 ≤ r := by nlinarith [hx.1, hx.2]
        have hle_half : (2 * r)⁻¹ * ((x + r) ^ 2 / 2 - -((x - r) ^ 2) / 2) ≤ 1 / 2 :=
          (mul_le_mul_of_nonneg_left hnum (inv_pos.mpr h2r).le).trans_eq
            (by field_simp [hr_pos.ne'])
        linarith
    · rcases le_or_gt r (1 + x) with hr2 | hr2
      · rw [h_int, sawtoothPrim_of_mem_Icc_one_two ⟨by linarith, by linarith [hx.2]⟩,
          sawtoothPrim_of_mem_Icc_neg_one_zero ⟨by linarith, by linarith [hx.2, hr1]⟩]
        have hform : (2 * r)⁻¹ * (1 - (2 - (x + r)) ^ 2 / 2 - -((x - r) ^ 2) / 2) =
            1 - x + (2 * x - 1) * (2 * r)⁻¹ := by field_simp [hr_pos.ne']; ring
        have h1x_pos : 0 < 1 + x := by linarith [hx.1]
        have hmono : (2 * x - 1) * (2 * r)⁻¹ ≤ (2 * x - 1) * (2 * (1 + x))⁻¹ :=
          mul_le_mul_of_nonpos_left (inv_anti₀ h2r (by linarith)) (by linarith [hx.2])
        have heq_end : 1 - x + (2 * x - 1) * (2 * (1 + x))⁻¹ =
            2 - (1 + x) / 2 - (x ^ 2 + 2) / (2 * (1 + x)) := by field_simp [h1x_pos.ne']; ring
        linarith [hamgm (1 + x) h1x_pos]
      · rcases le_or_gt r (2 - x) with hr3 | hr3
        · rw [h_int, sawtoothPrim_of_mem_Icc_one_two ⟨by linarith [hx.1], by linarith⟩,
            sawtoothPrim_of_le_neg_one (by linarith)]
          have hform : (2 * r)⁻¹ * (1 - (2 - (x + r)) ^ 2 / 2 - (-1 + (x - r + 2) ^ 2 / 2)) =
              2 - r / 2 - (x ^ 2 + 2) / (2 * r) := by field_simp [hr_pos.ne']; ring
          rw [hform]
          exact hamgm r hr_pos
        · rw [h_int, sawtoothPrim_of_ge_two (by linarith),
            sawtoothPrim_of_le_neg_one (by linarith [hx.2, hr3])]
          have hform : (2 * r)⁻¹ * (1 + (x + r - 2) ^ 2 / 2 - (-1 + (x - r + 2) ^ 2 / 2)) =
              x + (1 - 2 * x) * r⁻¹ := by field_simp [hr_pos.ne']; ring
          have h2x_pos : 0 < 2 - x := by linarith [hx.2]
          have hmono : (1 - 2 * x) * r⁻¹ ≤ (1 - 2 * x) * (2 - x)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ h2x_pos hr3.le) (by linarith [hx.2])
          have heq_end : x + (1 - 2 * x) * (2 - x)⁻¹ =
              2 - (2 - x) / 2 - (x ^ 2 + 2) / (2 * (2 - x)) := by field_simp [h2x_pos.ne']; ring
          linarith [hamgm (2 - x) h2x_pos]

/-- On `Set.Icc 0 (1 / 2)`, `realMaximalFunction volume sawtooth x` equals
`2 - Real.sqrt (x ^ 2 + 2)`. -/
theorem realMaximalFunction_sawtooth_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc 0 (1 / 2)) :
    realMaximalFunction (volume : Measure ℝ) sawtooth x = 2 - Real.sqrt (x ^ 2 + 2) := by
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ :=
    exists_mem_Icc_realMaximalFunction_eq_symmIntervalAverage two_pos continuous_sawtooth
      periodic_sawtooth x
  rw [show (fun t ↦ |sawtooth t|) = sawtooth from funext abs_sawtooth] at hr₀_eq
  refine le_antisymm (hr₀_eq ▸ symmIntervalAverage_sawtooth_le_two_sub_sqrt hx hr₀_mem) ?_
  set rStar : ℝ := Real.sqrt (x ^ 2 + 2)
  have hrStar_pos : 0 < rStar := Real.sqrt_pos.mpr (by positivity)
  have hrStar_ge : 1 + x ≤ rStar := by
    rw [← Real.sqrt_sq (by linarith [hx.1] : 0 ≤ 1 + x)]
    exact Real.sqrt_le_sqrt (by nlinarith [hx.2])
  have hrStar_le : rStar ≤ 2 - x := by
    rw [← Real.sqrt_sq (by linarith [hx.2] : 0 ≤ 2 - x)]
    exact Real.sqrt_le_sqrt (by nlinarith [hx.2])
  have hav_le := setAverage_norm_ball_le_realMaximalFunction (μ := volume) sawtoothBCF x hrStar_pos
  have hcoe : (sawtoothBCF : ℝ → ℝ) = sawtooth := funext sawtoothBCF_apply
  rw [hcoe] at hav_le
  have hav_eq : (⨍ y in ball x rStar, ‖sawtooth y‖) = symmIntervalAverage sawtooth x rStar := by
    rw [symmIntervalAverage_of_pos hrStar_pos]
    exact congrArg (fun g : ℝ → ℝ ↦ ⨍ y in ball x rStar, g y) (funext fun y ↦ by simp)
  have hcalc : symmIntervalAverage sawtooth x rStar = 2 - Real.sqrt (x ^ 2 + 2) := by
    rw [symmIntervalAverage_eq_intervalIntegral hrStar_pos,
      intervalIntegral_sawtooth_eq_sub
        ⟨by linarith [hx.1, hrStar_le], by linarith [hx.2, hrStar_pos]⟩
        ⟨by linarith [hx.1, hrStar_pos], by linarith [hx.2, hrStar_le]⟩,
      sawtoothPrim_of_mem_Icc_one_two ⟨by linarith [hx.1, hrStar_ge], by linarith [hrStar_le]⟩,
      sawtoothPrim_of_le_neg_one (by linarith [hrStar_ge])]
    have hsq : rStar ^ 2 = x ^ 2 + 2 := Real.sq_sqrt (by positivity)
    field_simp [hrStar_pos.ne']
    nlinarith
  linarith

/-- On `Set.Ioc (1 / 2) 1`, `realMaximalFunction volume sawtooth x` equals `x`. -/
theorem realMaximalFunction_sawtooth_of_mem_Ioc {x : ℝ} (hx : x ∈ Set.Ioc (1 / 2) 1) :
    realMaximalFunction (volume : Measure ℝ) sawtooth x = x := by
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ :=
    exists_mem_Icc_realMaximalFunction_eq_symmIntervalAverage two_pos continuous_sawtooth
      periodic_sawtooth x
  rw [show (fun t ↦ |sawtooth t|) = sawtooth from funext abs_sawtooth] at hr₀_eq
  refine le_antisymm ?_ ?_
  · rw [hr₀_eq]
    have hbound := symmIntervalAverage_sawtooth_le_add_abs_sub x hr₀_mem.1
    rw [abs_of_nonneg (by linarith [hx.1])] at hbound
    linarith
  · have hlow := norm_apply_le_realMaximalFunction (μ := volume) sawtoothBCF x
    have hcoe : (sawtoothBCF : ℝ → ℝ) = sawtooth := funext sawtoothBCF_apply
    rw [hcoe, Real.norm_eq_abs, abs_sawtooth,
      sawtooth_eq_abs ⟨by linarith [hx.1], hx.2⟩, abs_of_nonneg (by linarith [hx.1])] at hlow
    exact hlow

/-- At `1 / 2`, `realMaximalFunction volume sawtooth (1 / 2)` equals `1 / 2`. -/
theorem realMaximalFunction_sawtooth_half :
    realMaximalFunction (volume : Measure ℝ) sawtooth (1 / 2) = 1 / 2 := by
  rw [realMaximalFunction_sawtooth_of_mem_Icc ⟨by norm_num, by norm_num⟩,
    show (1 / 2 : ℝ) ^ 2 + 2 = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-! ### 5. Spike Decomposition and Maximal Estimates for `sawtoothShiftSeq` -/

private def sawtoothSpike (ε t : ℝ) : ℝ :=
  max 0 (ε - sawtooth t)

private def sawtoothSpikePrim (ε t : ℝ) : ℝ :=
  if t ≤ -ε then 0
  else if t ≤ 0 then (t + ε) ^ 2 / 2
  else if t ≤ ε then ε ^ 2 - (ε - t) ^ 2 / 2
  else ε ^ 2

private lemma sawtoothSpikePrim_of_le_neg {ε t : ℝ} (ht : t ≤ -ε) :
    sawtoothSpikePrim ε t = 0 := by simp [sawtoothSpikePrim, ht]

private lemma sawtoothSpikePrim_of_mem_Icc_neg_zero {ε t : ℝ} (_hε : 0 ≤ ε)
    (ht : t ∈ Set.Icc (-ε) 0) : sawtoothSpikePrim ε t = (t + ε) ^ 2 / 2 := by
  rcases ht.1.eq_or_lt with rfl | hgt
  · simp [sawtoothSpikePrim]
  · simp [sawtoothSpikePrim, not_le.mpr hgt, ht.2]

private lemma sawtoothSpikePrim_of_mem_Icc_zero_pos {ε t : ℝ} (hε : 0 ≤ ε)
    (ht : t ∈ Set.Icc 0 ε) : sawtoothSpikePrim ε t = ε ^ 2 - (ε - t) ^ 2 / 2 := by
  rcases ht.1.eq_or_lt with rfl | hgt
  · rcases hε.eq_or_lt with rfl | hε_pos
    · simp [sawtoothSpikePrim]
    · simp [sawtoothSpikePrim, show ¬ (0 : ℝ) ≤ -ε by linarith]; ring
  · simp [sawtoothSpikePrim, show ¬ t ≤ -ε by linarith, not_le.mpr hgt, ht.2]

private lemma sawtoothSpikePrim_of_ge {ε t : ℝ} (hε : 0 ≤ ε) (ht : ε ≤ t) :
    sawtoothSpikePrim ε t = ε ^ 2 := by
  rcases ht.eq_or_lt with rfl | hgt
  · rcases hε.eq_or_lt with rfl | hε_pos
    · simp [sawtoothSpikePrim]
    · simp [sawtoothSpikePrim, show ¬ ε ≤ -ε by linarith, not_le.mpr hε_pos]
  · simp [sawtoothSpikePrim, show ¬ t ≤ -ε by linarith, show ¬ t ≤ 0 by linarith,
      not_le.mpr hgt]

private lemma abs_sawtooth_sub_eq (ε t : ℝ) :
    |sawtooth t - ε| = sawtooth t - ε + 2 * sawtoothSpike ε t := by
  dsimp [sawtoothSpike]
  rcases le_total 0 (ε - sawtooth t) with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring

private lemma continuous_sawtoothSpike (ε : ℝ) : Continuous (sawtoothSpike ε) :=
  continuous_const.max (continuous_const.sub continuous_sawtooth)

private lemma periodic_sawtoothSpike (ε : ℝ) : Function.Periodic (sawtoothSpike ε) 2 :=
  fun t ↦ by simp [sawtoothSpike, periodic_sawtooth t]

private lemma sawtoothSpikePrim_nonneg {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) :
    0 ≤ sawtoothSpikePrim ε t := by
  dsimp [sawtoothSpikePrim]
  split_ifs with h1 h2 h3
  · exact le_rfl
  · positivity
  · nlinarith
  · positivity

private lemma sawtoothSpikePrim_le_sq {ε : ℝ} (_hε : 0 ≤ ε) (t : ℝ) :
    sawtoothSpikePrim ε t ≤ ε ^ 2 := by
  dsimp [sawtoothSpikePrim]
  split_ifs with h1 h2 h3
  · positivity
  · nlinarith
  · linarith [sq_nonneg (ε - t)]
  · exact le_rfl

private lemma sawtoothSpikePrim_ge_of_ge {ε c u : ℝ} (_hε : 0 ≤ ε)
    (hc : c ∈ Set.Icc (-ε) 0) (hu : c ≤ u) :
    (c + ε) ^ 2 / 2 ≤ sawtoothSpikePrim ε u := by
  dsimp [sawtoothSpikePrim]
  split_ifs with h1 h2 h3
  · have heq : u = -ε := le_antisymm h1 (hc.1.trans hu)
    subst heq
    have hc_eq : c = -ε := le_antisymm hu hc.1
    subst hc_eq
    norm_num
  · nlinarith [hc.1]
  · nlinarith [hc.1, hc.2, sq_nonneg (ε - u)]
  · nlinarith [hc.1, hc.2]

private lemma sawtoothSpike_eq_zero_of_mem_left {ε t : ℝ} (_hε : 0 < ε) (_hε1 : ε ≤ 1)
    (ht : t ∈ Set.Icc (-2 + ε) (-ε)) : sawtoothSpike ε t = 0 := by
  dsimp [sawtoothSpike]
  refine max_eq_left ?_
  rcases le_or_gt t (-1) with ht1 | ht1
  · have hs := sawtooth_of_mem_Icc_neg_two_neg_one ⟨by linarith [ht.1], ht1⟩
    linarith [ht.1]
  · have hs := sawtooth_eq_abs ⟨ht1.le, by linarith [ht.2]⟩
    rw [abs_of_neg (by linarith [ht.2])] at hs
    linarith [ht.2]

private lemma sawtoothSpike_eq_zero_of_mem_right {ε t : ℝ} (_hε : 0 < ε) (_hε1 : ε ≤ 1)
    (ht : t ∈ Set.Icc ε (2 - ε)) : sawtoothSpike ε t = 0 := by
  dsimp [sawtoothSpike]
  refine max_eq_left ?_
  rcases le_or_gt t 1 with ht1 | ht1
  · have hs := sawtooth_eq_abs ⟨by linarith [ht.1], ht1⟩
    rw [abs_of_pos (by linarith [ht.1])] at hs
    linarith [ht.1]
  · have hs := sawtooth_of_mem_Icc_one_two ⟨ht1.le, by linarith [ht.2]⟩
    linarith [ht.2]

private lemma hasDerivAt_sawtoothSpikePrim {ε t : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (ht : t ∈ Set.Icc (-2 + ε) (2 - ε)) :
    HasDerivAt (sawtoothSpikePrim ε) (sawtoothSpike ε t) t := by
  have hd₁ : ∀ u : ℝ, HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 u := fun u ↦ hasDerivAt_const u 0
  have hd₂ : ∀ u : ℝ, HasDerivAt (fun y : ℝ ↦ (y + ε) ^ 2 / 2) (u + ε) u := fun u ↦ by
    rw [show (fun y : ℝ ↦ (y + ε) ^ 2 / 2) = fun y ↦ 1 / 2 * y ^ 2 + ε * y + ε ^ 2 / 2 from
      funext fun _ ↦ by ring, show u + ε = 2 * (1 / 2) * u + ε by ring]
    exact hasDerivAt_quad (1 / 2) ε (ε ^ 2 / 2) u
  have hd₃ : ∀ u : ℝ, HasDerivAt (fun y : ℝ ↦ ε ^ 2 - (ε - y) ^ 2 / 2) (ε - u) u := fun u ↦ by
    rw [show (fun y : ℝ ↦ ε ^ 2 - (ε - y) ^ 2 / 2) =
      fun y ↦ -1 / 2 * y ^ 2 + ε * y + ε ^ 2 / 2 from funext fun _ ↦ by ring,
      show ε - u = 2 * (-1 / 2) * u + ε by ring]
    exact hasDerivAt_quad (-1 / 2) ε (ε ^ 2 / 2) u
  have hd₄ : ∀ u : ℝ, HasDerivAt (fun _ : ℝ ↦ ε ^ 2) 0 u := fun u ↦ hasDerivAt_const u (ε ^ 2)
  rcases lt_trichotomy t (-ε) with ht_neg | ht_eq | ht_neg
  · rw [sawtoothSpike_eq_zero_of_mem_left hε hε1.le ⟨ht.1, ht_neg.le⟩]
    refine (hd₁ t).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ht_neg] with y hy using sawtoothSpikePrim_of_le_neg hy.le
  · rw [ht_eq, sawtoothSpike_eq_zero_of_mem_left hε hε1.le ⟨by linarith, le_rfl⟩]
    exact hasDerivAt_of_Icc_glue (a := -2 + ε) (b := 0) (by linarith) (by linarith)
      (hd₁ (-ε)) (by simpa using hd₂ (-ε))
      (fun _ hy ↦ sawtoothSpikePrim_of_le_neg hy.2)
      (fun _ hy ↦ sawtoothSpikePrim_of_mem_Icc_neg_zero hε.le hy)
  · rcases lt_trichotomy t 0 with ht0 | rfl | ht0
    · have hs : sawtoothSpike ε t = t + ε := by
        dsimp [sawtoothSpike]
        rw [sawtooth_eq_abs ⟨by linarith, by linarith⟩, abs_of_neg ht0, max_eq_right (by linarith)]
        ring
      rw [hs]
      refine (hd₂ t).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds ht_neg, gt_mem_nhds ht0] with y hy1 hy0
        using sawtoothSpikePrim_of_mem_Icc_neg_zero hε.le ⟨hy1.le, hy0.le⟩
    · have hs : sawtoothSpike ε 0 = ε := by
        dsimp [sawtoothSpike]
        rw [sawtooth_eq_abs ⟨by norm_num, by norm_num⟩, abs_zero, sub_zero, max_eq_right hε.le]
      rw [hs]
      exact hasDerivAt_of_Icc_glue (a := -ε) (b := ε) (by linarith) (by linarith)
        (by simpa using hd₂ 0) (by simpa using hd₃ 0)
        (fun _ hy ↦ sawtoothSpikePrim_of_mem_Icc_neg_zero hε.le hy)
        (fun _ hy ↦ sawtoothSpikePrim_of_mem_Icc_zero_pos hε.le hy)
    · rcases lt_trichotomy t ε with ht_pos | ht_eq | ht_pos
      · have hs : sawtoothSpike ε t = ε - t := by
          dsimp [sawtoothSpike]
          rw [sawtooth_eq_abs ⟨by linarith, by linarith⟩, abs_of_pos ht0,
            max_eq_right (by linarith)]
        rw [hs]
        refine (hd₃ t).congr_of_eventuallyEq ?_
        filter_upwards [lt_mem_nhds ht0, gt_mem_nhds ht_pos] with y hy0 hy1
          using sawtoothSpikePrim_of_mem_Icc_zero_pos hε.le ⟨hy0.le, hy1.le⟩
      · rw [ht_eq, sawtoothSpike_eq_zero_of_mem_right hε hε1.le ⟨le_rfl, by linarith⟩]
        exact hasDerivAt_of_Icc_glue (a := 0) (b := 2 - ε) hε (by linarith)
          (by simpa using hd₃ ε) (hd₄ ε)
          (fun _ hy ↦ sawtoothSpikePrim_of_mem_Icc_zero_pos hε.le hy)
          (fun _ hy ↦ sawtoothSpikePrim_of_ge hε.le hy.1)
      · rw [sawtoothSpike_eq_zero_of_mem_right hε hε1.le ⟨ht_pos.le, ht.2⟩]
        refine (hd₄ t).congr_of_eventuallyEq ?_
        filter_upwards [lt_mem_nhds ht_pos] with y hy using sawtoothSpikePrim_of_ge hε.le hy.le

private lemma intervalIntegral_sawtoothSpike_eq {ε x r : ℝ} (hε : 0 < ε) (hε5 : ε ≤ 1 / 5)
    (hx : x ∈ Set.Icc (1 / 4) (1 / 2)) (hr : r ∈ Set.Icc 0 2) :
    ∫ t in (x - r)..(x + r), sawtoothSpike ε t =
      ε ^ 2 - sawtoothSpikePrim ε (x - r) + sawtoothSpikePrim ε (x + r - 2) := by
  have hε1 : ε < 1 := by linarith
  have hftc : ∀ a ∈ Set.Icc (-2 + ε) (2 - ε), ∀ b ∈ Set.Icc (-2 + ε) (2 - ε),
      ∫ t in a..b, sawtoothSpike ε t = sawtoothSpikePrim ε b - sawtoothSpikePrim ε a :=
    fun a ha b hb ↦ intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun _ ht ↦ hasDerivAt_sawtoothSpikePrim hε hε1
        ⟨(le_min ha.1 hb.1).trans ht.1, ht.2.trans (max_le ha.2 hb.2)⟩)
      ((continuous_sawtoothSpike ε).intervalIntegrable a b)
  have hsplit : ∫ t in (x - r)..(x + r), sawtoothSpike ε t =
      (∫ t in (x - r)..1, sawtoothSpike ε t) + ∫ t in (1 : ℝ)..(x + r), sawtoothSpike ε t :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((continuous_sawtoothSpike ε).intervalIntegrable (x - r) 1)
      ((continuous_sawtoothSpike ε).intervalIntegrable 1 (x + r))).symm
  have hp1 : ∫ t in (x - r)..1, sawtoothSpike ε t = ε ^ 2 - sawtoothSpikePrim ε (x - r) := by
    rw [hftc (x - r) ⟨by linarith [hx.1, hr.2], by linarith [hx.2, hr.1]⟩
      1 ⟨by linarith, by linarith⟩, sawtoothSpikePrim_of_ge hε.le (by linarith)]
  have hp2 : ∫ t in (1 : ℝ)..(x + r), sawtoothSpike ε t = sawtoothSpikePrim ε (x + r - 2) := by
    have hc : ∫ u in (-1 : ℝ)..(x + r - 2), sawtoothSpike ε (u + 2) =
        ∫ t in ((-1 : ℝ) + 2)..(x + r - 2 + 2), sawtoothSpike ε t :=
      intervalIntegral.integral_comp_add_right (sawtoothSpike ε) 2
    have hfun : (fun u : ℝ ↦ sawtoothSpike ε (u + 2)) = sawtoothSpike ε :=
      funext (periodic_sawtoothSpike ε)
    rw [hfun, show (-1 : ℝ) + 2 = 1 by ring, show x + r - 2 + 2 = x + r by ring] at hc
    rw [← hc, hftc (-1) ⟨by linarith, by linarith⟩
      (x + r - 2) ⟨by linarith [hx.1, hr.1], by linarith [hx.2, hr.2]⟩,
      sawtoothSpikePrim_of_le_neg (t := -1) (by linarith), sub_zero]
  linarith

private lemma symmIntervalAverage_abs_sawtooth_sub_eq {ε x r : ℝ} (hε : 0 < ε) (hε5 : ε ≤ 1 / 5)
    (hx : x ∈ Set.Icc (1 / 4) (1 / 2)) (hr_pos : 0 < r) (hr2 : r ≤ 2) :
    symmIntervalAverage (fun t ↦ |sawtooth t - ε|) x r =
      symmIntervalAverage sawtooth x r - ε +
        r⁻¹ * (ε ^ 2 - sawtoothSpikePrim ε (x - r) + sawtoothSpikePrim ε (x + r - 2)) := by
  rw [symmIntervalAverage_eq_intervalIntegral hr_pos,
    symmIntervalAverage_eq_intervalIntegral hr_pos]
  simp_rw [abs_sawtooth_sub_eq ε]
  rw [intervalIntegral.integral_add (f := fun t ↦ sawtooth t - ε)
      (g := fun t ↦ 2 * sawtoothSpike ε t)
      ((continuous_sawtooth.sub continuous_const).intervalIntegrable _ _)
      ((continuous_const.mul (continuous_sawtoothSpike ε)).intervalIntegrable _ _),
    intervalIntegral.integral_sub (f := sawtooth) (g := fun _ ↦ ε)
      (continuous_sawtooth.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    intervalIntegral_sawtoothSpike_eq hε hε5 hx ⟨hr_pos.le, hr2⟩]
  field_simp [hr_pos.ne']
  ring

private lemma sqrt_shift_discriminant_le_quad {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Real.sqrt (-ε ^ 2 + ε + 1 / 4) ≤ 1 / 2 + ε - ε ^ 2 := by
  have hrhs : 0 ≤ 1 / 2 + ε - ε ^ 2 := by nlinarith
  rw [← Real.sqrt_sq hrhs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (ε * (1 - ε))])

private lemma sqrt_shift_discriminant_le_cubic {ε : ℝ} (_hε : 0 ≤ ε) :
    Real.sqrt (-ε ^ 2 + ε + 1 / 4) ≤ 1 / 2 + ε - 2 * ε ^ 2 + 4 * ε ^ 3 := by
  have hrhs : 0 ≤ 1 / 2 + ε - 2 * ε ^ 2 + 4 * ε ^ 3 := by nlinarith [sq_nonneg (1 - 2 * ε)]
  rw [← Real.sqrt_sq hrhs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (ε ^ 2 * (1 - 2 * ε)), sq_nonneg (ε ^ 2)])

private lemma sqrt_shift_discriminant_le_seven_fifths {ε : ℝ} (hε : 0 ≤ ε) (hε5 : ε ≤ 1 / 5) :
    Real.sqrt (-ε ^ 2 + ε + 1 / 4) ≤ 1 / 2 + ε - 7 / 5 * ε ^ 2 := by
  have hrhs : 0 ≤ 1 / 2 + ε - 7 / 5 * ε ^ 2 := by nlinarith
  rw [← Real.sqrt_sq hrhs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (ε ^ 2)])

private lemma symmIntervalAverage_sawtoothShift_half_le {ε r : ℝ} (hε_pos : 0 < ε)
    (hε5 : ε ≤ 1 / 5) (hr : r ∈ Set.Icc 0 2) :
    symmIntervalAverage (fun t ↦ |sawtooth t - ε|) (1 / 2) r ≤
      1 - Real.sqrt (-ε ^ 2 + ε + 1 / 4) := by
  set A : ℝ := -ε ^ 2 + ε + 1 / 4
  have hA_pos : 0 < A := by dsimp [A]; nlinarith
  have hquad := sqrt_shift_discriminant_le_quad hε_pos.le (by linarith)
  have h75 := sqrt_shift_discriminant_le_seven_fifths hε_pos.le hε5
  have hamgm : ∀ s > 0, 1 - s / 2 - A / (2 * s) ≤ 1 - Real.sqrt A :=
    fun s hs ↦ by linarith [add_div_two_ge_sqrt hA_pos.le hs]
  rcases hr.1.eq_or_lt with rfl | hr_pos
  · rw [symmIntervalAverage_zero, sawtooth_eq_abs ⟨by norm_num, by norm_num⟩,
      show |(1 / 2 : ℝ)| = 1 / 2 by norm_num, abs_of_nonneg (by linarith)]
    dsimp [A] at hquad ⊢
    linarith [sq_nonneg ε]
  · rw [symmIntervalAverage_abs_sawtooth_sub_eq hε_pos hε5 ⟨by norm_num, by norm_num⟩ hr_pos hr.2,
      symmIntervalAverage_sawtooth_half hr_pos.le]
    rcases le_or_gt r (1 / 2 - ε) with hr1 | hr1
    · rw [sawtoothSpikePrim_of_ge (t := 1 / 2 - r) hε_pos.le (by linarith),
        sawtoothSpikePrim_of_le_neg (t := 1 / 2 + r - 2) (by linarith)]
      dsimp [A] at hquad ⊢
      linarith [sq_nonneg ε]
    · rcases le_or_gt r (1 / 2) with hr2 | hr2
      · rw [sawtoothSpikePrim_of_mem_Icc_zero_pos (t := 1 / 2 - r) hε_pos.le
          ⟨by linarith, by linarith⟩,
          sawtoothSpikePrim_of_le_neg (t := 1 / 2 + r - 2) (by linarith)]
        have hfac : 2 * (r * ε ^ 2 - (ε ^ 2 - (ε ^ 2 - (ε - (1 / 2 - r)) ^ 2 / 2) + 0)) =
            (1 / 2 - r) * ((r - (1 / 2 - ε)) + ε * (1 - 2 * ε)) := by ring
        have hprod : 0 ≤ (1 / 2 - r) * ((r - (1 / 2 - ε)) + ε * (1 - 2 * ε)) :=
          mul_nonneg (by linarith) (by nlinarith)
        have hnum : ε ^ 2 - (ε ^ 2 - (ε - (1 / 2 - r)) ^ 2 / 2) + 0 ≤ r * ε ^ 2 := by linarith
        have hdiv : r⁻¹ * (ε ^ 2 - (ε ^ 2 - (ε - (1 / 2 - r)) ^ 2 / 2) + 0) ≤ ε ^ 2 :=
          (mul_le_mul_of_nonneg_left hnum (inv_pos.mpr hr_pos).le).trans_eq
            (by field_simp [hr_pos.ne'])
        dsimp [A] at hquad ⊢
        linarith
      · rcases le_or_gt r (1 / 2 + ε) with hr3 | hr3
        · rw [sawtoothSpikePrim_of_mem_Icc_neg_zero (t := 1 / 2 - r) hε_pos.le
            ⟨by linarith, by linarith⟩,
            sawtoothSpikePrim_of_le_neg (t := 1 / 2 + r - 2) (by linarith)]
          have hform : 1 / 2 - ε + r⁻¹ * (ε ^ 2 - (1 / 2 - r + ε) ^ 2 / 2 + 0) =
              1 - r / 2 - A / (2 * r) := by dsimp [A]; field_simp [hr_pos.ne']; ring
          rw [hform]
          exact hamgm r hr_pos
        · rcases le_or_gt r (3 / 2 - ε) with hr4 | hr4
          · rw [sawtoothSpikePrim_of_le_neg (t := 1 / 2 - r) (by linarith),
              sawtoothSpikePrim_of_le_neg (t := 1 / 2 + r - 2) (by linarith)]
            have hs_pos : 0 < 1 / 2 + ε := by linarith
            have hmono : r⁻¹ * (ε ^ 2 - 0 + 0) ≤ (1 / 2 + ε)⁻¹ * ε ^ 2 := by
              have hinv : r⁻¹ ≤ (1 / 2 + ε)⁻¹ := inv_anti₀ hs_pos hr3.le
              nlinarith [mul_le_mul_of_nonneg_right hinv (sq_nonneg ε)]
            have heq_end : 1 / 2 - ε + (1 / 2 + ε)⁻¹ * ε ^ 2 =
                1 - (1 / 2 + ε) / 2 - A / (2 * (1 / 2 + ε)) := by
              dsimp [A]; field_simp [hs_pos.ne']; ring
            linarith [hamgm (1 / 2 + ε) hs_pos]
          · rcases le_or_gt r (3 / 2) with hr5 | hr5
            · rw [sawtoothSpikePrim_of_le_neg (t := 1 / 2 - r) (by linarith),
                sawtoothSpikePrim_of_mem_Icc_neg_zero (t := 1 / 2 + r - 2) hε_pos.le
                  ⟨by linarith, by linarith⟩]
              have hsp : (1 / 2 + r - 2 + ε) ^ 2 / 2 ≤ ε ^ 2 / 2 := by nlinarith
              have h1 : r⁻¹ * (ε ^ 2 - 0 + (1 / 2 + r - 2 + ε) ^ 2 / 2) ≤
                  r⁻¹ * (3 / 2 * ε ^ 2) :=
                mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr hr_pos).le
              have hr_ge : 13 / 10 ≤ r := by linarith
              have h2 : r⁻¹ * (3 / 2 * ε ^ 2) ≤ (13 / 10 : ℝ)⁻¹ * (3 / 2 * ε ^ 2) :=
                mul_le_mul_of_nonneg_right (inv_anti₀ (by norm_num) hr_ge) (by positivity)
              dsimp [A] at h75 ⊢
              nlinarith
            · rw [sawtoothSpikePrim_of_le_neg (t := 1 / 2 - r) (by linarith)]
              have hsp := sawtoothSpikePrim_le_sq hε_pos.le (1 / 2 + r - 2)
              have h1 : r⁻¹ * (ε ^ 2 - 0 + sawtoothSpikePrim ε (1 / 2 + r - 2)) ≤
                  r⁻¹ * (2 * ε ^ 2) :=
                mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr hr_pos).le
              have h2 : r⁻¹ * (2 * ε ^ 2) ≤ (3 / 2 : ℝ)⁻¹ * (2 * ε ^ 2) :=
                mul_le_mul_of_nonneg_right (inv_anti₀ (by norm_num) hr5.le) (by positivity)
              dsimp [A] at h75 ⊢
              nlinarith

/-- For every `n ≥ 4`, `realMaximalFunction volume (sawtoothShiftSeq n) (1 / 2)` equals
`1 - Real.sqrt (-(1 / ((n : ℝ) + 1)) ^ 2 + 1 / ((n : ℝ) + 1) + 1 / 4)`. -/
theorem realMaximalFunction_sawtoothShiftSeq_half {n : ℕ} (hn : 4 ≤ n) :
    realMaximalFunction (volume : Measure ℝ) (sawtoothShiftSeq n : ℝ → ℝ) (1 / 2) =
      1 - Real.sqrt (-(1 / ((n : ℝ) + 1)) ^ 2 + 1 / ((n : ℝ) + 1) + 1 / 4) := by
  set ε : ℝ := 1 / ((n : ℝ) + 1)
  have hn_cast : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hε_pos : 0 < ε := by positivity
  have hε5 : ε ≤ 1 / 5 := (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
  set A : ℝ := -ε ^ 2 + ε + 1 / 4
  have hA_pos : 0 < A := by dsimp [A]; nlinarith
  have hfn_per : Function.Periodic (sawtoothShiftSeq n : ℝ → ℝ) 2 := fun t ↦ by
    simp [periodic_sawtooth t]
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ :=
    exists_mem_Icc_realMaximalFunction_eq_symmIntervalAverage two_pos
      (sawtoothShiftSeq n).continuous hfn_per (1 / 2)
  have habs : (fun t ↦ |(sawtoothShiftSeq n : ℝ → ℝ) t|) = fun t ↦ |sawtooth t - ε| :=
    funext fun t ↦ by simp [ε]
  refine le_antisymm ?_ ?_
  · rw [hr₀_eq, habs]
    exact symmIntervalAverage_sawtoothShift_half_le hε_pos hε5 hr₀_mem
  · set rStar : ℝ := Real.sqrt A
    have hrStar_pos : 0 < rStar := Real.sqrt_pos.mpr hA_pos
    have hrStar_ge : 1 / 2 ≤ rStar := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_le_sqrt (by dsimp [A]; nlinarith)
    have hrStar_le : rStar ≤ 1 / 2 + ε := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 / 2 + ε)]
      exact Real.sqrt_le_sqrt (by dsimp [A]; nlinarith)
    have hav_le := setAverage_norm_ball_le_realMaximalFunction (μ := volume)
      (sawtoothShiftSeq n).toBoundedContinuousFunction (1 / 2) hrStar_pos
    rw [TauCeti.HolderSpace.coe_toBoundedContinuousFunction] at hav_le
    have hav_eq : (⨍ y in ball (1 / 2) rStar, ‖(sawtoothShiftSeq n : ℝ → ℝ) y‖) =
        symmIntervalAverage (fun t ↦ |sawtooth t - ε|) (1 / 2) rStar := by
      rw [symmIntervalAverage_of_pos hrStar_pos]
      exact congrArg (fun g : ℝ → ℝ ↦ ⨍ y in ball (1 / 2) rStar, g y)
        (funext fun y ↦ by simp [Real.norm_eq_abs, ε])
    have hcalc : symmIntervalAverage (fun t ↦ |sawtooth t - ε|) (1 / 2) rStar = 1 - rStar := by
      rw [symmIntervalAverage_abs_sawtooth_sub_eq hε_pos hε5 ⟨by norm_num, by norm_num⟩
          hrStar_pos (by linarith),
        symmIntervalAverage_sawtooth_half hrStar_pos.le,
        sawtoothSpikePrim_of_mem_Icc_neg_zero (t := 1 / 2 - rStar) hε_pos.le
          ⟨by linarith, by linarith⟩,
        sawtoothSpikePrim_of_le_neg (t := 1 / 2 + rStar - 2) (by linarith)]
      have hsq : rStar ^ 2 = -ε ^ 2 + ε + 1 / 4 := Real.sq_sqrt hA_pos.le
      field_simp [hrStar_pos.ne']
      nlinarith
    change 1 - rStar ≤ _
    linarith

/-! ### 6. Test Points `d_n`, Comparison `\label{ine}`, and Lipschitz Seminorm Separation -/

/-- Test point sequence `sawtoothTestPt n = 1 / 2 - 1 / (4 * ((n : ℝ) + 1) ^ 2)` approaching
`1 / 2` from the left. -/
def sawtoothTestPt (n : ℕ) : ℝ :=
  1 / 2 - 1 / (4 * ((n : ℝ) + 1) ^ 2)

/-- Explicit formula for `sawtoothTestPt`. -/
theorem sawtoothTestPt_def (n : ℕ) :
    sawtoothTestPt n = 1 / 2 - 1 / (4 * ((n : ℝ) + 1) ^ 2) := by rfl

private lemma sawtoothTestPt_mem_Icc (n : ℕ) : sawtoothTestPt n ∈ Set.Icc (1 / 4) (1 / 2) := by
  rw [sawtoothTestPt_def]
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpos : 0 < 1 / (4 * ((n : ℝ) + 1) ^ 2) := by positivity
  have hle : 1 / (4 * ((n : ℝ) + 1) ^ 2) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  exact ⟨by linarith, by linarith⟩

private lemma sawtoothTestPt_lt_half (n : ℕ) : sawtoothTestPt n < 1 / 2 := by
  rw [sawtoothTestPt_def]
  have hpos : 0 < 1 / (4 * ((n : ℝ) + 1) ^ 2) := by positivity
  linarith

/-- For every `n ≥ 30`, `realMaximalFunction volume (sawtoothShiftSeq n) (sawtoothTestPt n)` is
at most `realMaximalFunction volume (sawtoothShiftSeq n) (1 / 2)`. -/
theorem realMaximalFunction_sawtoothShiftSeq_sawtoothTestPt_le {n : ℕ} (hn : 30 ≤ n) :
    realMaximalFunction (volume : Measure ℝ) (sawtoothShiftSeq n : ℝ → ℝ) (sawtoothTestPt n) ≤
      realMaximalFunction (volume : Measure ℝ) (sawtoothShiftSeq n : ℝ → ℝ) (1 / 2) := by
  rw [realMaximalFunction_sawtoothShiftSeq_half (by omega : 4 ≤ n)]
  set ε : ℝ := 1 / ((n : ℝ) + 1)
  have hn_cast : (30 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hε_pos : 0 < ε := by positivity
  have hε31 : ε ≤ 1 / 31 := (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
  have hε5 : ε ≤ 1 / 5 := by linarith
  set δ : ℝ := ε ^ 2 / 4
  set d : ℝ := sawtoothTestPt n
  have hd_eq : d = 1 / 2 - δ := by
    dsimp [d, δ, ε]
    rw [sawtoothTestPt_def]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn1]
  have hd_mem : d ∈ Set.Icc (1 / 4) (1 / 2) := sawtoothTestPt_mem_Icc n
  set A : ℝ := -ε ^ 2 + ε + 1 / 4
  have hA_pos : 0 < A := by dsimp [A]; nlinarith
  have hlow_poly : 1 / 2 - ε + 7 / 4 * ε ^ 2 ≤ 1 - Real.sqrt A := by
    have hcub := sqrt_shift_discriminant_le_cubic hε_pos.le
    have h3 : 4 * ε ^ 3 ≤ 1 / 4 * ε ^ 2 := by nlinarith
    dsimp [A]; linarith
  have hamgm : ∀ s > 0, 1 - s / 2 - A / (2 * s) ≤ 1 - Real.sqrt A :=
    fun s hs ↦ by linarith [add_div_two_ge_sqrt hA_pos.le hs]
  have hfn_per : Function.Periodic (sawtoothShiftSeq n : ℝ → ℝ) 2 := fun t ↦ by
    simp [periodic_sawtooth t]
  obtain ⟨r, hr_mem, hr_eq⟩ :=
    exists_mem_Icc_realMaximalFunction_eq_symmIntervalAverage two_pos
      (sawtoothShiftSeq n).continuous hfn_per d
  have habs : (fun t ↦ |(sawtoothShiftSeq n : ℝ → ℝ) t|) = fun t ↦ |sawtooth t - ε| :=
    funext fun t ↦ by simp [ε]
  rw [hr_eq, habs]
  have hsaw_le : symmIntervalAverage sawtooth d r ≤ 1 / 2 + δ := by
    have hb := symmIntervalAverage_sawtooth_le_add_abs_sub d hr_mem.1
    have hsub : |d - 1 / 2| = δ := by
      rw [show d - 1 / 2 = -δ by linarith [hd_eq], abs_neg, abs_of_nonneg (by positivity)]
    linarith
  rcases hr_mem.1.eq_or_lt with rfl | hr_pos
  · rw [symmIntervalAverage_zero,
      sawtooth_eq_abs ⟨by linarith [hd_mem.1], by linarith [hd_mem.2]⟩,
      abs_of_nonneg (a := d) (by linarith [hd_mem.1]),
      abs_of_nonneg (by dsimp [δ] at hd_eq; nlinarith)]
    dsimp [δ] at hd_eq
    nlinarith
  · rw [symmIntervalAverage_abs_sawtooth_sub_eq hε_pos hε5 hd_mem hr_pos hr_mem.2]
    rcases le_or_gt r (d - ε) with hr1 | hr1
    · rw [sawtoothSpikePrim_of_ge (t := d - r) hε_pos.le (by linarith),
        sawtoothSpikePrim_of_le_neg (t := d + r - 2) (by dsimp [δ] at hd_eq; nlinarith)]
      dsimp [δ] at hsaw_le
      nlinarith
    · rcases le_or_gt r (1 - d) with hr2 | hr2
      · rw [sawtoothSpikePrim_of_le_neg (t := d + r - 2) (by linarith [hd_eq])]
        have hge := sawtoothSpikePrim_ge_of_ge hε_pos.le (c := -2 * δ) (u := d - r)
          ⟨by dsimp [δ]; nlinarith, by dsimp [δ]; nlinarith⟩ (by linarith [hd_eq])
        have hsp_le : ε ^ 2 - sawtoothSpikePrim ε (d - r) + 0 ≤ 9 / 16 * ε ^ 2 := by
          dsimp [δ] at hge
          nlinarith [sq_nonneg (ε ^ 2)]
        have hr_ge : 3 / 8 ≤ r := by dsimp [δ] at hd_eq; nlinarith
        have h1 : r⁻¹ * (ε ^ 2 - sawtoothSpikePrim ε (d - r) + 0) ≤ r⁻¹ * (9 / 16 * ε ^ 2) :=
          mul_le_mul_of_nonneg_left hsp_le (inv_pos.mpr hr_pos).le
        have h2 : r⁻¹ * (9 / 16 * ε ^ 2) ≤ (3 / 8 : ℝ)⁻¹ * (9 / 16 * ε ^ 2) :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by norm_num) hr_ge) (by positivity)
        dsimp [δ] at hsaw_le
        linarith
      · rcases le_or_gt r (4 / 3) with hr3 | hr3
        · have hsaw_exact : symmIntervalAverage sawtooth d r = 1 / 2 + δ - δ / r := by
            rw [symmIntervalAverage_eq_intervalIntegral hr_pos,
              intervalIntegral_sawtooth_eq_sub ⟨by linarith [hd_mem.1], by linarith [hd_mem.2]⟩
                ⟨by linarith [hd_mem.1], by linarith [hd_mem.2]⟩,
              sawtoothPrim_of_mem_Icc_one_two (t := d + r) ⟨by linarith, by linarith [hd_mem.2]⟩,
              sawtoothPrim_of_mem_Icc_neg_one_zero (t := d - r)
                ⟨by dsimp [δ] at hd_eq; nlinarith, by linarith [hd_mem.2]⟩,
              hd_eq]
            field_simp [hr_pos.ne']; ring
          rw [hsaw_exact, sawtoothSpikePrim_of_le_neg (t := d + r - 2) (by linarith [hd_mem.2])]
          rcases le_or_gt r (d + ε) with hr2c | hr2c
          · rw [sawtoothSpikePrim_of_mem_Icc_neg_zero (t := d - r) hε_pos.le
              ⟨by linarith, by linarith [hd_mem.2]⟩]
            set B : ℝ := 1 / 4 + ε - 3 / 4 * ε ^ 2 - 1 / 2 * ε ^ 3 + 1 / 16 * ε ^ 4
            have hform : 1 / 2 + δ - δ / r - ε + r⁻¹ * (ε ^ 2 - (d - r + ε) ^ 2 / 2 + 0) =
                1 - r / 2 - B / (2 * r) := by
              rw [hd_eq]; dsimp [δ, B]; field_simp [hr_pos.ne']; ring
            have hAB : A ≤ B := by dsimp [A, B]; nlinarith [sq_nonneg (ε ^ 2)]
            have hdiv : A / (2 * r) ≤ B / (2 * r) :=
              div_le_div_of_nonneg_right hAB (by positivity)
            linarith [hamgm r hr_pos]
          · rw [sawtoothSpikePrim_of_le_neg (t := d - r) (by linarith)]
            have hr_half : 1 / 2 ≤ r := by dsimp [δ] at hd_eq; nlinarith
            have hmul := mul_le_mul_of_nonneg_right (inv_anti₀ (by norm_num) hr_half)
              (by positivity : 0 ≤ 3 / 4 * ε ^ 2)
            have hform : 1 / 2 + δ - δ / r - ε + r⁻¹ * (ε ^ 2 - 0 + 0) =
                1 / 2 - ε + 1 / 4 * ε ^ 2 + r⁻¹ * (3 / 4 * ε ^ 2) := by
              dsimp [δ]; field_simp [hr_pos.ne']; ring
            linarith
        · have hsp1 : 0 ≤ sawtoothSpikePrim ε (d - r) := sawtoothSpikePrim_nonneg hε_pos.le _
          have hsp2 : sawtoothSpikePrim ε (d + r - 2) ≤ ε ^ 2 := sawtoothSpikePrim_le_sq hε_pos.le _
          have h1 : r⁻¹ * (ε ^ 2 - sawtoothSpikePrim ε (d - r) +
              sawtoothSpikePrim ε (d + r - 2)) ≤ r⁻¹ * (2 * ε ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr hr_pos).le
          have h2 : r⁻¹ * (2 * ε ^ 2) ≤ (4 / 3 : ℝ)⁻¹ * (2 * ε ^ 2) :=
            mul_le_mul_of_nonneg_right (inv_anti₀ (by norm_num) hr3.le) (by positivity)
          dsimp [δ] at hsaw_le
          linarith

/-- Eventual comparison `\label{ine}`: for eventually all `n : ℕ`,
`realMaximalFunction volume (sawtoothShiftSeq n) (sawtoothTestPt n)` is bounded above by
`realMaximalFunction volume (sawtoothShiftSeq n) (1 / 2)`. -/
theorem eventually_realMaximalFunction_sawtoothShiftSeq_sawtoothTestPt_le :
    ∀ᶠ n in Filter.atTop,
      realMaximalFunction (volume : Measure ℝ) (sawtoothShiftSeq n : ℝ → ℝ) (sawtoothTestPt n) ≤
        realMaximalFunction (volume : Measure ℝ) (sawtoothShiftSeq n : ℝ → ℝ) (1 / 2) := by
  filter_upwards [eventually_ge_atTop 30] with n hn
  exact realMaximalFunction_sawtoothShiftSeq_sawtoothTestPt_le hn

/-- Left-hand difference quotients of `realMaximalFunction volume sawtooth` along `sawtoothTestPt`
at `1 / 2` converge to `1 / 3`. -/
theorem tendsto_sawtooth_maximal_quotient :
    Filter.Tendsto
      (fun n : ℕ ↦
        (realMaximalFunction (volume : Measure ℝ) sawtooth (sawtoothTestPt n) -
            realMaximalFunction (volume : Measure ℝ) sawtooth (1 / 2)) /
          (1 / 2 - sawtoothTestPt n))
      Filter.atTop (𝓝 (1 / 3)) := by
  have hd_tendsto : Tendsto sawtoothTestPt atTop (𝓝 (1 / 2)) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) * (1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (h1.pow 2)
    have h0 : Tendsto (fun n : ℕ ↦ 1 / (4 * ((n : ℝ) + 1) ^ 2)) atTop (𝓝 0) := by
      refine h2.congr fun n ↦ ?_
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn1]
    have hsub : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - 1 / (4 * ((n : ℝ) + 1) ^ 2)) atTop
        (𝓝 (1 / 2 - 0)) := tendsto_const_nhds.sub h0
    rw [sub_zero] at hsub
    exact hsub.congr fun n ↦ (sawtoothTestPt_def n).symm
  have hcont : ContinuousAt
      (fun u : ℝ ↦ (1 / 2 + u) / (3 / 2 + Real.sqrt (u ^ 2 + 2))) (1 / 2) := by
    refine ContinuousAt.div (continuousAt_const.add continuousAt_id) ?_ (by positivity)
    exact continuousAt_const.add
      (Real.continuous_sqrt.continuousAt.comp
        ((continuous_id.pow 2).add continuous_const).continuousAt)
  have hcomp := hcont.tendsto.comp hd_tendsto
  have hval : (1 / 2 + (1 / 2 : ℝ)) / (3 / 2 + Real.sqrt ((1 / 2 : ℝ) ^ 2 + 2)) = 1 / 3 := by
    rw [show (1 / 2 : ℝ) ^ 2 + 2 = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [hval] at hcomp
  refine hcomp.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  set d : ℝ := sawtoothTestPt n
  have hd_mem := sawtoothTestPt_mem_Icc n
  have hd_lt := sawtoothTestPt_lt_half n
  rw [realMaximalFunction_sawtooth_of_mem_Icc ⟨by linarith [hd_mem.1], hd_mem.2⟩,
    realMaximalFunction_sawtooth_half]
  have hsub_ne : 1 / 2 - d ≠ 0 := sub_ne_zero.mpr hd_lt.ne'
  have hden_pos : 0 < 3 / 2 + Real.sqrt (d ^ 2 + 2) := by positivity
  rw [div_eq_div_iff hden_pos.ne' hsub_ne]
  have hsq : Real.sqrt (d ^ 2 + 2) ^ 2 = d ^ 2 + 2 := Real.sq_sqrt (by positivity)
  nlinarith

/-- Uniform Lipschitz difference-quotient lower bound: for eventually all `n : ℕ`, there exists
`y ≠ 1 / 2` at which the difference `M(sawtoothShiftSeq n) - M(sawtoothHolder)` has slope at least
`1 / 6`. -/
theorem eventually_dist_realMaximalFunction_sawtoothShiftSeq_ge :
    ∀ᶠ n in Filter.atTop, ∃ y : ℝ, y ≠ 1 / 2 ∧
      (1 / 6 : ℝ) * dist (1 / 2 : ℝ) y ≤
        |(realMaximalFunction (volume : Measure ℝ) (sawtoothShiftSeq n : ℝ → ℝ) (1 / 2) -
            realMaximalFunction (volume : Measure ℝ) (sawtoothHolder : ℝ → ℝ) (1 / 2)) -
          (realMaximalFunction (volume : Measure ℝ) (sawtoothShiftSeq n : ℝ → ℝ) y -
            realMaximalFunction (volume : Measure ℝ) (sawtoothHolder : ℝ → ℝ) y)| := by
  have hquot : ∀ᶠ n in Filter.atTop,
      (1 / 6 : ℝ) <
        (realMaximalFunction (volume : Measure ℝ) sawtooth (sawtoothTestPt n) -
            realMaximalFunction (volume : Measure ℝ) sawtooth (1 / 2)) /
          (1 / 2 - sawtoothTestPt n) :=
    tendsto_sawtooth_maximal_quotient.eventually (lt_mem_nhds (by norm_num))
  filter_upwards [eventually_realMaximalFunction_sawtoothShiftSeq_sawtoothTestPt_le, hquot]
    with n hine hq
  refine ⟨sawtoothTestPt n, (sawtoothTestPt_lt_half n).ne, ?_⟩
  have hpos : 0 < 1 / 2 - sawtoothTestPt n := sub_pos.mpr (sawtoothTestPt_lt_half n)
  have hdist : dist (1 / 2 : ℝ) (sawtoothTestPt n) = 1 / 2 - sawtoothTestPt n := by
    rw [Real.dist_eq, abs_of_pos hpos]
  have hmul : (1 / 6 : ℝ) * (1 / 2 - sawtoothTestPt n) ≤
      realMaximalFunction (volume : Measure ℝ) sawtooth (sawtoothTestPt n) -
        realMaximalFunction (volume : Measure ℝ) sawtooth (1 / 2) :=
    ((lt_div_iff₀ hpos).mp hq).le
  rw [hdist, coe_sawtoothHolder]
  exact (by linarith : (1 / 6 : ℝ) * (1 / 2 - sawtoothTestPt n) ≤
      (realMaximalFunction (volume : Measure ℝ) (sawtoothShiftSeq n : ℝ → ℝ) (1 / 2) -
          realMaximalFunction (volume : Measure ℝ) sawtooth (1 / 2)) -
        (realMaximalFunction (volume : Measure ℝ) (sawtoothShiftSeq n : ℝ → ℝ)
            (sawtoothTestPt n) -
          realMaximalFunction (volume : Measure ℝ) sawtooth (sawtoothTestPt n))).trans
    (le_abs_self _)

/-- Eventual lower bound `1 / 6 ≤ eHolderNorm 1 (M(sawtoothShiftSeq n) - M(sawtoothHolder))` on the
extended Lipschitz seminorm of the maximal-function differences. -/
theorem eventually_le_eHolderNorm_realMaximalFunction_sawtoothShiftSeq :
    ∀ᶠ n in Filter.atTop,
      ENNReal.ofReal (1 / 6) ≤
        eHolderNorm 1 (fun x ↦
          realMaximalFunction (volume : Measure ℝ) (sawtoothShiftSeq n : ℝ → ℝ) x -
            realMaximalFunction (volume : Measure ℝ) (sawtoothHolder : ℝ → ℝ) x) := by
  filter_upwards [eventually_dist_realMaximalFunction_sawtoothShiftSeq_ge] with n ⟨y, hy, hle⟩
  rw [← TauCeti.eVarHolderSeminorm_const_exp, TauCeti.eVarHolderSeminorm_def]
  refine le_iSup₂_of_le (1 / 2 : ℝ) y (le_iSup_of_le hy.symm ?_)
  rw [NNReal.coe_one, Real.rpow_one, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (dist_pos.mpr hy.symm)).mpr hle)

end Papers.arxiv_2303_16713
