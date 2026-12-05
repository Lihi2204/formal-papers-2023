module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenz Frühwirth, Manuel Hauke, "On the
   metric upper density of Birkhoff sums for irrational rotations", arXiv:2303.15992,
   https://arxiv.org/abs/2303.15992, DOI: https://doi.org/10.1088/1361-6544/ad086f. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
 -/

public import PaperLib.Algebra.GeneralisedGaussKuzmin.KhintchineLevy
public import Papers.arxiv_2303_15992.DensityWindows
public import Papers.arxiv_2303_15992.GrowthReduction
public import Papers.arxiv_2303_15992.LogRemainderL2
public import Papers.arxiv_2303_15992.LogSymmetric
public import Papers.arxiv_2303_15992.RefinedBorelBernstein
public import Papers.arxiv_2303_15992.Representation

import PaperLib.Algebra.ContinuedFractions.BorelBernstein
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Papers.arxiv_2303_15992.LogAsymmetricPrep

/-!
# Divergent Asymmetric Logarithmic Singularities and Oscillation Separation

This module formalizes the divergent half of Subsection 4.4 (`\label{logthm}`(i)), the
asymmetric-versus-symmetric oscillation separation (`main.tex` line 217), and the circle-arc
supremum/integral bounds on `modOneBall` of Frühwirth and Hauke (`arXiv:2303.15992`):

- **Rational-shift & sign invariance, kernel decomposition, and uniform BV eventual bound**:
  closure of `IsSmoothLogSingularity`, `IsSymmetricLogSingularity`, and
  `IsAsymmetricLogSingularity` under rational phase shifts and negation, canonical decomposition
  into asymmetric kernel + symmetric kernel + BV remainder, and uniform-constant eventual
  `(log N)^2 log(log N)` bounds for `1`-periodic BV observables.
- **Scale-`K` leading-digit tail window lower bound, unconditional divergent case, and separation**:
  `asymLog_window_main_sub_err_ge`, unconditional Theorem 3(i) divergent case
  `ae_restrict_Ico_asymLog_upperNaturalDensity_eq_one` (for every monotone positive `ψ` with
  `∑ 1 / ψ(k + 1) = ∞`, plus `ae_restrict_Ico_asymLog_upperNaturalDensity_eq_one_of_eventually_le`),
  and `ae_restrict_Ico_asymLog_vs_symLog_separation`.
- **Circle-arc supremum and cutoff-integral bounds**:
  `IsSmoothLogSingularity.exists_sSup_and_abs_integral_modOneBall_le`, reused in both
  `LogConvergent.lean` and `LogKoksmaSharp.lean`.

## Main declarations

- `IsSmoothLogSingularity.translate_rat`, `IsSymmetricLogSingularity.translate_rat`,
  `IsAsymmetricLogSingularity.translate_rat`, `IsSmoothLogSingularity.neg`,
  `IsSymmetricLogSingularity.neg`, `IsAsymmetricLogSingularity.neg`
- `exists_const_ae_restrict_Ico_bv_periodic_eventually_le`, `ae_restrict_Ico_bv_periodic_bigO`
- `asymLog_window_main_sub_err_ge`,
  `ae_restrict_Ico_asymLog_upperNaturalDensity_eq_one`,
  `ae_restrict_Ico_asymLog_upperNaturalDensity_eq_one_of_eventually_le`,
  `ae_restrict_Ico_asymLog_vs_symLog_separation`
- `IsSmoothLogSingularity.exists_sSup_and_abs_integral_modOneBall_le`

## Source correspondence

- `main.tex` (`arXiv:2303.15992`):
  - `\label{logthm}`(i), divergent case (lines 198–207 & Subsection 4.4, lines 1296–1337):
    `ae_restrict_Ico_asymLog_upperNaturalDensity_eq_one`,
    `ae_restrict_Ico_asymLog_upperNaturalDensity_eq_one_of_eventually_le`.
  - Line 217 (`ψ(x) = x log(x + 1) log(log(x + 10))` separation):
    `ae_restrict_Ico_asymLog_vs_symLog_separation`.
-/

@[expose] public section

open Asymptotics Dynamics Finset Filter Function MeasureTheory Set
open PaperLib
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2303_15992

/-! ### 1. Rational-Shift Invariance, Negation, and Kernel-Plus-BV Decomposition -/

section InvarianceAndDecomposition

/-- Translation invariance of `IntegrableOn` and the unit-period integral `∫_{[0, 1)} g` for any
`1`-periodic function `g : ℝ → ℝ`. -/
lemma integrableOn_Ico_translate_of_periodic {g : ℝ → ℝ} (hg_per : Function.Periodic g 1)
    (hg_int : IntegrableOn g (Set.Ico (0 : ℝ) 1)) (c : ℝ) :
    IntegrableOn (fun x ↦ g (x + c)) (Set.Ico (0 : ℝ) 1) ∧
      ∫ x in Set.Ico (0 : ℝ) 1, g (x + c) = ∫ x in Set.Ico (0 : ℝ) 1, g x := by
  have hii01 : IntervalIntegrable g volume 0 (0 + 1) := by
    simpa using (intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one).mpr hg_int
  have hii_shift : IntervalIntegrable (fun x ↦ g (x + c)) volume 0 1 := by
    simpa [sub_self, add_sub_cancel_right] using
      (hg_per.intervalIntegrable one_ne_zero hii01 c (1 + c)).comp_add_right c
  refine ⟨(intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one).mp hii_shift, ?_⟩
  have h01 (h : ℝ → ℝ) : ∫ x in Set.Ico (0 : ℝ) 1, h x = ∫ x in (0 : ℝ)..1, h x := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.setIntegral_congr_set Ico_ae_eq_Ioc]
  rw [h01, h01, intervalIntegral.integral_comp_add_right, zero_add, add_comm 1 c,
    hg_per.intervalIntegral_add_eq c 0, zero_add]

/-- Translation of a `1`-periodic function of bounded variation on `[0, 1)` retains bounded
variation on `[0, 1)`. -/
lemma boundedVariationOn_Ico_translate_of_periodic {t : ℝ → ℝ}
    (ht_per : Function.Periodic t 1) (ht_bv : BoundedVariationOn t (Set.Ico (0 : ℝ) 1)) (c : ℝ) :
    BoundedVariationOn (fun x ↦ t (x + c)) (Set.Ico (0 : ℝ) 1) := by
  let φ : ℝ → ℝ := fun x ↦ x + c
  have himg : φ '' Set.Icc (0 : ℝ) 1 = Set.Icc c (c + 1) := by
    ext y; simp only [φ, Set.mem_image, Set.mem_Icc]
    exact ⟨fun ⟨_, hx, hxy⟩ ↦ ⟨by linarith, by linarith⟩,
      fun hy ↦ ⟨y - c, ⟨by linarith, by linarith⟩, by ring⟩⟩
  have hcc : BoundedVariationOn (t ∘ φ) (Set.Icc (0 : ℝ) 1) := by
    rw [BoundedVariationOn, eVariationOn.comp_eq_of_monotoneOn t φ
        (fun _ _ _ _ h ↦ by dsimp only [φ]; linarith), himg,
      eVariationOn_Icc_add_one_eq_of_periodic ht_per c]
    exact (boundedVariationOn_Icc_iff_Ico_of_periodic ht_per).mpr ht_bv
  exact hcc.mono Set.Ico_subset_Icc_self

/-- Rational-shift invariance of `IsSmoothLogSingularity`. -/
theorem IsSmoothLogSingularity.translate_rat {f : ℝ → ℝ} {c₁ c₂ : ℝ} {x₁ : ℚ}
    (hf : IsSmoothLogSingularity f c₁ c₂ x₁) (q : ℚ) :
    IsSmoothLogSingularity (fun x ↦ f (x + (q : ℝ))) c₁ c₂ (x₁ - q) := by
  rcases hf with ⟨hf_per, hf_int, hf_mean, t, ht_per, ht_bv, hnot_mem, hmem⟩
  obtain ⟨hf_q_int, hf_q_mean⟩ := integrableOn_Ico_translate_of_periodic hf_per hf_int (q : ℝ)
  have harg : ∀ x : ℝ, x + (q : ℝ) - (x₁ : ℝ) = x - ((x₁ - q : ℚ) : ℝ) :=
    fun x ↦ by push_cast; ring
  refine ⟨fun x ↦ by dsimp only; rw [show x + 1 + (q : ℝ) = (x + (q : ℝ)) + 1 by ring, hf_per],
    hf_q_int, hf_q_mean.trans hf_mean,
    ⟨fun x ↦ t (x + (q : ℝ)),
      fun x ↦ by dsimp only; rw [show x + 1 + (q : ℝ) = (x + (q : ℝ)) + 1 by ring, ht_per],
      boundedVariationOn_Ico_translate_of_periodic ht_per ht_bv (q : ℝ),
      fun x hx ↦ harg x ▸ hnot_mem (x + (q : ℝ)) ((harg x).symm ▸ hx),
      fun x hx ↦ hmem (x + (q : ℝ)) ((harg x).symm ▸ hx)⟩⟩

/-- Rational-shift invariance of `IsSymmetricLogSingularity`. -/
theorem IsSymmetricLogSingularity.translate_rat {f : ℝ → ℝ} {c₁ c₂ : ℝ} {x₁ : ℚ}
    (hf : IsSymmetricLogSingularity f c₁ c₂ x₁) (q : ℚ) :
    IsSymmetricLogSingularity (fun x ↦ f (x + (q : ℝ))) c₁ c₂ (x₁ - q) :=
  ⟨hf.1.translate_rat q, hf.2⟩

/-- Rational-shift invariance of `IsAsymmetricLogSingularity`. -/
theorem IsAsymmetricLogSingularity.translate_rat {f : ℝ → ℝ} {c₁ c₂ : ℝ} {x₁ : ℚ}
    (hf : IsAsymmetricLogSingularity f c₁ c₂ x₁) (q : ℚ) :
    IsAsymmetricLogSingularity (fun x ↦ f (x + (q : ℝ))) c₁ c₂ (x₁ - q) :=
  ⟨hf.1.translate_rat q, hf.2⟩

/-- Sign-flip closure of `IsSmoothLogSingularity`. -/
theorem IsSmoothLogSingularity.neg {f : ℝ → ℝ} {c₁ c₂ : ℝ} {x₁ : ℚ}
    (hf : IsSmoothLogSingularity f c₁ c₂ x₁) :
    IsSmoothLogSingularity (fun x ↦ -f x) (-c₁) (-c₂) x₁ := by
  rcases hf with ⟨hf_per, hf_int, hf_mean, t, ht_per, ht_bv, hnot_mem, hmem⟩
  refine ⟨fun x ↦ by dsimp only; rw [hf_per x], hf_int.neg, by simp [integral_neg, hf_mean],
    ⟨fun x ↦ -t x, fun x ↦ by dsimp only; rw [ht_per x],
      LipschitzWith.id.neg.comp_boundedVariationOn ht_bv,
      fun x hx ↦ by dsimp only; rw [hnot_mem x hx]; ring,
      fun x hx ↦ by dsimp only; rw [hmem x hx]⟩⟩

/-- Sign-flip closure of `IsSymmetricLogSingularity`. -/
theorem IsSymmetricLogSingularity.neg {f : ℝ → ℝ} {c₁ c₂ : ℝ} {x₁ : ℚ}
    (hf : IsSymmetricLogSingularity f c₁ c₂ x₁) :
    IsSymmetricLogSingularity (fun x ↦ -f x) (-c₁) (-c₂) x₁ :=
  ⟨hf.1.neg, neg_eq_zero.mpr hf.2.1, neg_ne_zero.mpr hf.2.2⟩

/-- Sign-flip closure of `IsAsymmetricLogSingularity`. -/
theorem IsAsymmetricLogSingularity.neg {f : ℝ → ℝ} {c₁ c₂ : ℝ} {x₁ : ℚ}
    (hf : IsAsymmetricLogSingularity f c₁ c₂ x₁) :
    IsAsymmetricLogSingularity (fun x ↦ -f x) (-c₁) (-c₂) x₁ :=
  ⟨hf.1.neg, neg_ne_zero.mpr hf.2⟩

/-- Phase-to-observable shift identity `S_N(f, α, q) = S_N(x ↦ f (x + q), α, 0)`. -/
lemma periodicBirkhoffSum_eq_translate_zero {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (α q : ℝ) (N : ℕ) :
    periodicBirkhoffSum f α q N = periodicBirkhoffSum (fun x ↦ f (x + q)) α 0 N := by
  rw [periodicBirkhoffSum_translate hf_per, zero_add]

/-- Every shifted fractional-part logarithm `x ↦ Real.log (Int.fract (x - c))` is integrable on
`[0, 1)`. -/
lemma integrableOn_log_fract_sub (c : ℝ) :
    IntegrableOn (fun x ↦ Real.log (Int.fract (x - c))) (Set.Ico (0 : ℝ) 1) := by
  have h0 : IntegrableOn (fun x ↦ Real.log (Int.fract x)) (Set.Ico (0 : ℝ) 1) :=
    ((intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one).mp
      intervalIntegral.intervalIntegrable_log').congr_fun
      (fun _ hx ↦ by rw [Int.fract_eq_self.mpr hx]) measurableSet_Ico
  simpa [sub_eq_add_neg] using
    (integrableOn_Ico_translate_of_periodic (g := fun x ↦ Real.log (Int.fract x))
      (fun x ↦ by dsimp only; rw [Int.fract_add_one]) h0 (-c)).1

/-- Pointwise decomposition of `IsSmoothLogSingularity f c₁ c₂ x₁` into asymmetric kernel,
symmetric kernel, and `1`-periodic BV remainder. -/
lemma IsSmoothLogSingularity.exists_eq_asymLog_add_symLog_add_bv {f : ℝ → ℝ} {c₁ c₂ : ℝ} {x₁ : ℚ}
    (hf : IsSmoothLogSingularity f c₁ c₂ x₁) :
    ∃ t : ℝ → ℝ, Function.Periodic t 1 ∧ BoundedVariationOn t (Set.Ico (0 : ℝ) 1) ∧
      IntegrableOn t (Set.Ico (0 : ℝ) 1) ∧
      ∀ x : ℝ, f x = c₂ * Real.log (Int.fract (x - (x₁ : ℝ))) +
        (c₁ * symLogKernel (x - (x₁ : ℝ)) + t x) := by
  rcases hf with ⟨_, _, _, t, ht_per, ht_bv, hnot_mem, hmem⟩
  have ht_bv_cc := (boundedVariationOn_Icc_iff_Ico_of_periodic ht_per).mpr ht_bv
  have ht_int : IntegrableOn t (Set.Ico (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one).mp
      (ht_bv_cc.intervalIntegrable (by rw [Set.uIcc_of_le zero_le_one]))
  refine ⟨t, ht_per, ht_bv, ht_int, fun x ↦ ?_⟩
  by_cases hfr : Int.fract (x - (x₁ : ℝ)) = 0
  · have hint : x - (x₁ : ℝ) = (⌊x - (x₁ : ℝ)⌋ : ℝ) := by linarith [Int.fract_add_floor (x - x₁)]
    have hdist : Real.distInt (x - (x₁ : ℝ)) = 0 := by
      rw [hint, show (⌊x - (x₁ : ℝ)⌋ : ℝ) = 0 + (⌊x - (x₁ : ℝ)⌋ : ℝ) by ring,
        Real.distInt_add_intCast, Real.distInt_zero]
    rw [hmem x hfr, hfr, symLogKernel_eq, hdist, Real.log_zero, mul_zero, mul_zero,
      zero_add, zero_add]
  · rw [hnot_mem x hfr, symLogKernel_eq]; ring

/-- Positivity of `Real.log (Real.log N)` for all `N ≥ 3`. -/
lemma log_log_pos_of_three_le {N : ℕ} (hN : 3 ≤ N) :
    0 < Real.log (Real.log (N : ℝ)) := by
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h3 : Real.exp 1 < (N : ℝ) := by linarith [Real.exp_one_lt_d9]
  exact Real.log_pos (by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) h3)

/-- Full-measure continued-fraction regularity event combining irrationality, Khintchine–Lévy
denominator growth, Diamond–Vaaler trimmed partial-quotient asymptotics, and eventual `a_n < n^2`.
-/
lemma ae_restrict_Ico_typical_cf_logMain :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      α ∈ Set.Ico (0 : ℝ) 1 ∧ Irrational α ∧
      Tendsto (fun k : ℕ ↦ Real.log (convDen α k : ℝ) / (k : ℝ)) atTop
        (𝓝 GenContFract.khintchineLevyConst) ∧
      Tendsto (fun K : ℕ ↦
          (GenContFract.trimmedPartQuotSum α K : ℝ) / ((K : ℝ) * Real.log K / Real.log 2))
        atTop (𝓝 1) ∧
      (∀ᶠ n : ℕ in atTop, cfPartQuotNat α n < n ^ 2) := by
  have hrat : volume.restrict (Set.Ico (0 : ℝ) 1) (Set.range (Rat.cast : ℚ → ℝ)) = 0 := by
    rw [Measure.restrict_apply' measurableSet_Ico]
    exact measure_mono_null Set.inter_subset_left ((Set.countable_range _).measure_zero volume)
  have hirr : ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)), Irrational α := by
    rw [ae_iff]; refine measure_mono_null (fun x hx ↦ ?_) hrat
    obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hx; exact ⟨q, hq.symm⟩
  filter_upwards [ae_restrict_mem measurableSet_Ico, hirr,
    GenContFract.ae_restrict_Ico_tendsto_log_convDen_div,
    GenContFract.ae_restrict_Ico_tendsto_trimmedPartQuotSum_div,
    GenContFract.borelBernstein_sq_witness.2.2] with α hα_Ico hα_irr hkl hdv hsq
  refine ⟨hα_Ico, hα_irr, hkl, hdv, ?_⟩
  filter_upwards [hsq, eventually_ge_atTop 1] with n hn hn1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  rwa [cfPartQuotNat_succ, Int.fract_eq_self.mpr hα_Ico, ← GenContFract.cfDigit_succ]

/-- Comparison between scale `K` and `Real.log N` under lower Khintchine–Lévy growth at `K - 1`. -/
lemma scale_log_bounds {α : ℝ} (hα : Irrational α) {K N : ℕ} (hK16 : 16 ≤ K)
    (hqKm1_le : convDen α (K - 1) ≤ N)
    (hkl_lo : GenContFract.khintchineLevyConst / 2 <
      Real.log (convDen α (K - 1) : ℝ) / ((K - 1 : ℕ) : ℝ)) :
    (K : ℝ) / 4 ≤ Real.log (N : ℝ) ∧ (K : ℝ) ≤ 4 * Real.log (N : ℝ) ∧
      (1 / 2 : ℝ) ≤ Real.log (Real.log (N : ℝ)) ∧
      (32 ≤ K → 1 ≤ Real.log (Real.log (N : ℝ))) := by
  have hγ : 1 < GenContFract.khintchineLevyConst := GenContFract.one_lt_khintchineLevyConst
  have hKR : (16 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK16
  have hlo := (lt_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < K - 1))).mp hkl_lo
  have hmono := Real.log_le_log (Nat.cast_pos.mpr (one_le_convDen hα _))
    (by exact_mod_cast hqKm1_le : (convDen α (K - 1) : ℝ) ≤ (N : ℝ))
  have hKm1 : (K : ℝ) / 2 ≤ ((K - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
  have hquarter : (K : ℝ) / 4 ≤ Real.log (N : ℝ) := by nlinarith
  have hhalf : (1 / 2 : ℝ) ≤ Real.log (Real.log (N : ℝ)) := by
    have hsq' : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
    have hexp_half : Real.exp (1 / 2) ≤ 5 / 2 := by
      nlinarith [Real.exp_pos (1 / 2), Real.exp_one_lt_d9]
    exact (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) (by linarith))
  refine ⟨hquarter, by linarith, hhalf, fun hK32 ↦ ?_⟩
  have h32 : (8 : ℝ) ≤ Real.log (N : ℝ) := by
    have : (32 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK32
    linarith
  exact (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith)))

/-- Pointwise supremum bound for any `1`-periodic function of bounded variation on `[0, 1)`. -/
lemma periodic_bv_pointwise_bound {t : ℝ → ℝ} (ht_per : Function.Periodic t 1)
    (ht_bv : BoundedVariationOn t (Set.Ico (0 : ℝ) 1)) (x : ℝ) :
    |t x| ≤ |t 0| + (eVariationOn t (Set.Icc (0 : ℝ) 1)).toReal := by
  have ht_bv_cc := (boundedVariationOn_Icc_iff_Ico_of_periodic ht_per).mpr ht_bv
  have hx : Int.fract x ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hdist : |t (Int.fract x) - t 0| ≤ (eVariationOn t (Set.Icc (0 : ℝ) 1)).toReal := by
    rw [← Real.dist_eq, ← ENNReal.toReal_ofReal dist_nonneg, ← edist_dist]
    exact ENNReal.toReal_mono ht_bv_cc (eVariationOn.edist_le t hx ⟨le_rfl, zero_le_one⟩)
  have hper : t (Int.fract x) = t x := by
    have hsm : x = Int.fract x + (⌊x⌋ : ℤ) • (1 : ℝ) := by
      rw [zsmul_eq_mul, mul_one, Int.fract]; ring
    conv_rhs => rw [hsm, ht_per.zsmul ⌊x⌋]
  rw [← hper]; linarith [abs_sub_abs_le_abs_sub (t (Int.fract x)) (t 0)]

/-- Uniform-constant eventual Birkhoff-sum bound for any `1`-periodic observable `t` of bounded
variation on `[0, 1)`: there exists `C₀ > 0` (independent of `α` and `p`) such that for
Lebesgue-almost every `α ∈ [0, 1)` and all sufficiently large `N`,
`|S_N(t, α, p)| ≤ C₀ * (log N)^2 * log(log N)`. -/
theorem exists_const_ae_restrict_Ico_bv_periodic_eventually_le {t : ℝ → ℝ}
    (ht_per : Function.Periodic t 1) (ht_bv : BoundedVariationOn t (Set.Ico (0 : ℝ) 1)) :
    ∃ C₀ > (0 : ℝ), ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      ∃ N₀ : ℕ, ∀ (p : ℝ) (N : ℕ), max N₀ 3 ≤ N →
        |periodicBirkhoffSum t α p N| ≤
          C₀ * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) := by
  let V : ℝ := (eVariationOn t (Set.Ico (0 : ℝ) 1)).toReal
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C₀ : ℝ := (2 * V + 1) * (2 / Real.log 2 + 1) * 32
  refine ⟨C₀, by positivity, ?_⟩
  filter_upwards [ae_restrict_Ico_typical_cf_logMain] with α ⟨_, hα_irr, hkl, hdv, hsq⟩
  let γ : ℝ := GenContFract.khintchineLevyConst
  have hγ_gt1 : 1 < γ := GenContFract.one_lt_khintchineLevyConst
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
    (hkl.eventually (Ioo_mem_nhds (by linarith : γ / 2 < γ) (by linarith : γ < 2 * γ)))
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hdv.eventually (gt_mem_nhds one_lt_two))
  obtain ⟨K₃, hK₃⟩ := eventually_atTop.mp hsq
  let M_small : ℕ := (Finset.Icc 1 (max K₃ 2)).sup (cfPartQuotNat α) + 1
  let K_cut : ℕ := max (max K₁ K₂) (max (max K₃ M_small) 16) + 2
  refine ⟨convDen α K_cut, fun p N hN_ge ↦ ?_⟩
  have hq_cut_le : convDen α K_cut ≤ N := (le_max_left _ 3).trans hN_ge
  let K : ℕ := cfScaleIndex α N
  obtain ⟨hK1_le, hqKm1_le, hN_lt_qK⟩ := cfScaleIndex_spec hα_irr (by omega : 1 ≤ N)
  have hK_ge : K_cut < K := by
    by_contra hnot; push Not at hnot
    have hL : (K_cut : ℕ∞) ≤ cfLength α := by rw [cfLength_eq_top_iff.mpr hα_irr]; exact le_top
    exact absurd (convDen_mono_of_le_cfLength hnot hL) (not_le.mpr (hq_cut_le.trans_lt hN_lt_qK))
  have hK16 : 16 ≤ K := by dsimp only [K_cut] at hK_ge; omega
  have hKR : (16 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK16
  obtain ⟨K₀, hK₀_mem, _, htrim_eq⟩ :=
    GenContFract.exists_mem_Icc_trimmedPartQuotSum_eq_sum_erase α hK1_le
  obtain ⟨hK₀1, hK₀K⟩ := Finset.mem_Icc.mp hK₀_mem
  have hsum_split : (∑ i ∈ Finset.Icc 1 K, (cfPartQuotNat α i : ℝ)) =
      (GenContFract.trimmedPartQuotSum α K : ℝ) + (cfPartQuotNat α K₀ : ℝ) := by
    exact_mod_cast (by rw [htrim_eq, Finset.sum_erase_add _ _ hK₀_mem] :
      ∑ i ∈ Finset.Icc 1 K, cfPartQuotNat α i =
        GenContFract.trimmedPartQuotSum α K + cfPartQuotNat α K₀)
  have htrim_le : (GenContFract.trimmedPartQuotSum α K : ℝ) ≤ (2 / Real.log 2) * (K : ℝ) ^ 2 := by
    have hdvK := hK₂ K (by dsimp only [K_cut] at hK_ge; omega)
    have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by linarith)
    have hlt := (div_lt_iff₀ (by positivity : 0 < (K : ℝ) * Real.log K / Real.log 2)).mp hdvK
    have hlogK_le : Real.log (K : ℝ) ≤ (K : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    nlinarith [show 2 * ((K : ℝ) * Real.log K / Real.log 2) =
      (2 / Real.log 2) * (K : ℝ) * Real.log K by ring,
      mul_le_mul_of_nonneg_left hlogK_le (by positivity : 0 ≤ (2 / Real.log 2) * (K : ℝ))]
  have ha₀_le : (cfPartQuotNat α K₀ : ℝ) ≤ (K : ℝ) ^ 2 := by
    by_cases hbig : K₃ ≤ K₀
    · exact_mod_cast (hK₃ K₀ hbig).le.trans (Nat.pow_le_pow_left hK₀K 2)
    · have h1 : cfPartQuotNat α K₀ ≤ M_small :=
        (Finset.le_sup (Finset.mem_Icc.mpr ⟨hK₀1, by omega⟩)).trans (Nat.le_succ _)
      have h2 : M_small ≤ K := by dsimp only [K_cut] at hK_ge; omega
      exact_mod_cast (h1.trans h2).trans (Nat.le_self_pow (by omega : 2 ≠ 0) K)
  obtain ⟨_, hK_le, hhalf, _⟩ := scale_log_bounds hα_irr hK16 hqKm1_le
    (hK₁ (K - 1) (by dsimp only [K_cut] at hK_ge; omega)).1
  have hKsq : (K : ℝ) ^ 2 ≤ 32 * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) := by
    nlinarith [show (K : ℝ) ^ 2 ≤ 16 * (Real.log (N : ℝ)) ^ 2 by nlinarith]
  have hdk := abs_periodicBirkhoffSum_le_two_mul_Ico_mul_sum_cfPartQuotNat ht_per ht_bv
    hα_irr hN_lt_qK p
  have hsum_le : ∑ i ∈ Finset.Icc 1 K, (cfPartQuotNat α i : ℝ) ≤
      (2 / Real.log 2 + 1) * (K : ℝ) ^ 2 := by linarith
  calc |periodicBirkhoffSum t α p N|
      ≤ 2 * V * ∑ i ∈ Finset.Icc 1 K, (cfPartQuotNat α i : ℝ) := hdk
    _ ≤ (2 * V + 1) * ((2 / Real.log 2 + 1) * (K : ℝ) ^ 2) := by
        nlinarith [show 0 ≤ (2 / Real.log 2 + 1) * (K : ℝ) ^ 2 by positivity]
    _ ≤ (2 * V + 1) * ((2 / Real.log 2 + 1) *
          (32 * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)))) := by gcongr
    _ = C₀ * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) := by dsimp only [C₀]; ring

/-- Any `1`-periodic observable `t` of bounded variation on `[0, 1)` satisfies
`|S_N(t, α, p)| ≤ C * (log N)^2 * log(log N)` for all `N ≥ 3` (uniformly in `p : ℝ`) for
Lebesgue-almost every `α ∈ [0, 1)`. -/
theorem ae_restrict_Ico_bv_periodic_bigO {t : ℝ → ℝ} (ht_per : Function.Periodic t 1)
    (ht_bv : BoundedVariationOn t (Set.Ico (0 : ℝ) 1)) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      ∃ C > (0 : ℝ), ∀ (p : ℝ) (N : ℕ), 3 ≤ N →
        |periodicBirkhoffSum t α p N| ≤
          C * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) := by
  let M_t : ℝ := |t 0| + (eVariationOn t (Set.Icc (0 : ℝ) 1)).toReal
  have hM_nn : 0 ≤ M_t := add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hll3 : 0 < Real.log (Real.log 3) := log_log_pos_of_three_le (le_refl 3)
  obtain ⟨C₀, hC₀_pos, hae⟩ := exists_const_ae_restrict_Ico_bv_periodic_eventually_le ht_per ht_bv
  filter_upwards [hae] with α ⟨N₀_raw, hN₀_ev⟩
  let N₀ : ℕ := max N₀_raw 3
  let C : ℝ := max C₀ (2 * (N₀ : ℝ) * M_t / ((Real.log 3) ^ 2 * Real.log (Real.log 3)) + 1)
  refine ⟨C, lt_of_lt_of_le hC₀_pos (le_max_left _ _), fun p N hN3 ↦ ?_⟩
  have hlN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hllN : 0 < Real.log (Real.log (N : ℝ)) := log_log_pos_of_three_le hN3
  by_cases hN_ge : N₀ ≤ N
  · exact (hN₀_ev p N hN_ge).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) hllN.le)
  · have htriv : |periodicBirkhoffSum t α p N| ≤ 2 * (N : ℝ) * M_t := by
      rw [periodicBirkhoffSum_def]
      have h1 : |∑ n ∈ Finset.Icc 1 N, t ((n : ℝ) * α + p)| ≤ (N : ℝ) * M_t :=
        (Finset.abs_sum_le_sum_abs _ _).trans <|
          (Finset.sum_le_sum fun _ _ ↦
            (periodic_bv_pointwise_bound ht_per ht_bv _ : |t _| ≤ M_t)).trans_eq
            (by simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; rfl)
      have h2 : |∫ x in Set.Ico (0 : ℝ) 1, t x| ≤ M_t := by
        have hnorm := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := volume)
          (s := Set.Ico (0 : ℝ) 1) (C := M_t) measure_Ico_lt_top
          (fun x _ ↦ (Real.norm_eq_abs _).trans_le (periodic_bv_pointwise_bound ht_per ht_bv x))
        rwa [Real.norm_eq_abs, Real.volume_real_Ico_of_le zero_le_one, sub_zero, mul_one] at hnorm
      have habs :
          |∑ n ∈ Finset.Icc 1 N, t ((n : ℝ) * α + p) - (N : ℝ) * ∫ x in Set.Ico 0 1, t x| ≤
            |∑ n ∈ Finset.Icc 1 N, t ((n : ℝ) * α + p)| +
              |(N : ℝ) * ∫ x in Set.Ico 0 1, t x| := abs_sub _ _
      have h3 : |(N : ℝ) * ∫ x in Set.Ico 0 1, t x| ≤ (N : ℝ) * M_t := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
        exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N)
      linarith
    have hden_le : (Real.log 3) ^ 2 * Real.log (Real.log 3) ≤
        (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) :=
      mul_le_mul (pow_le_pow_left₀ hl3.le (Real.log_le_log (by norm_num) (by exact_mod_cast hN3)) 2)
        (Real.log_le_log hl3 (Real.log_le_log (by norm_num) (by exact_mod_cast hN3)))
        hll3.le (by positivity)
    have hdiv_le : 2 * (N₀ : ℝ) * M_t ≤
        C * ((Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))) :=
      ((div_le_iff₀ (by positivity : 0 < (Real.log 3) ^ 2 * Real.log (Real.log 3))).mp
        ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _))).trans
        (mul_le_mul_of_nonneg_left hden_le (lt_of_lt_of_le hC₀_pos (le_max_left _ _)).le)
    have h2N_le : 2 * (N : ℝ) * M_t ≤ 2 * (N₀ : ℝ) * M_t := by
      gcongr; exact_mod_cast (not_le.mp hN_ge).le
    linarith [show C * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) =
      C * ((Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))) by ring]

end InvarianceAndDecomposition

/-! ### 2. Divergent Case of Theorem 3(i) and Asymmetric-vs-Symmetric Separation -/

section Theorem3iDivergent

/-- Monotone enumeration of an infinite subset `S ⊆ ℕ`. -/
noncomputable def natEnumInfinite (S : Set ℕ) (hS : S.Infinite) : ℕ → ℕ
  | 0 => by classical exact Nat.find hS.nonempty
  | j + 1 => by
      classical
      exact Nat.find (hS.sdiff (Set.finite_le_nat (natEnumInfinite S hS j))).nonempty

/-- `natEnumInfinite` enumerates elements of `S` in strictly increasing order. -/
lemma natEnumInfinite_mem_and_strictMono {S : Set ℕ} (hS : S.Infinite) :
    (∀ j : ℕ, natEnumInfinite S hS j ∈ S) ∧ StrictMono (natEnumInfinite S hS) := by
  have hstep : ∀ j : ℕ, natEnumInfinite S hS (j + 1) ∈
      S \ {n : ℕ | n ≤ natEnumInfinite S hS j} := fun j ↦ by
    classical exact Nat.find_spec (hS.sdiff (Set.finite_le_nat (natEnumInfinite S hS j))).nonempty
  refine ⟨fun j ↦ ?_, strictMono_nat_of_lt_succ fun j ↦ not_le.mp (hstep j).2⟩
  rcases j with _ | j
  · classical exact Nat.find_spec hS.nonempty
  · exact (hstep j).1

/-- Scale-`K` pointwise lower bound on `c₂ * S_N(x ↦ log {x - x₁}, α, 0)` for `N` in the
leading-digit tail window `[δ a_K, a_K / (4 s)]`, reused in `LogKoksmaSharp.lean`. -/
lemma asymLog_window_main_sub_err_ge {α : ℝ} (hα_irr : Irrational α) (x₁ : ℚ)
    {c₂ δ : ℝ} (hc₂_ne : c₂ ≠ 0) (_hδ_pos : 0 < δ)
    {K N : ℕ} (hK16 : 16 ≤ K)
    (hK_par : K % 2 = if 0 < c₂ then 0 else 1)
    (hq_mod : convDen α (K - 1) % x₁.den = 0)
    (haK_lt_sq : cfPartQuotNat α K < K ^ 2)
    (hsum_pref : (↑(∑ i ∈ Finset.Icc 1 (K - 1), cfPartQuotNat α i) : ℝ) ≤
      2 * (K : ℝ) * Real.log (K : ℝ))
    (hqKm1_le_N : convDen α (K - 1) ≤ N)
    (hN_le_prod : (N : ℝ) ≤
      (1 / (4 * (x₁.den : ℝ))) * (cfPartQuotNat α K : ℝ) * (convDen α (K - 1) : ℝ))
    (hb_lo_div : δ * (cfPartQuotNat α K : ℝ) ≤ ((N / convDen α (K - 1) : ℕ) : ℝ))
    (hb_hi_div : ((N / convDen α (K - 1) : ℕ) : ℝ) ≤
      (1 / (4 * (x₁.den : ℝ))) * (cfPartQuotNat α K : ℝ))
    (hkl_prev_lo : GenContFract.khintchineLevyConst / 2 <
      Real.log (convDen α (K - 1) : ℝ) / ((K - 1 : ℕ) : ℝ))
    (hkl_prev_hi : Real.log (convDen α (K - 1) : ℝ) / ((K - 1 : ℕ) : ℝ) <
      2 * GenContFract.khintchineLevyConst)
    (hkl_succ_hi : Real.log (convDen α (K + 1) : ℝ) / ((K + 1 : ℕ) : ℝ) <
      2 * GenContFract.khintchineLevyConst) :
    let q_prev : ℕ := convDen α (K - 1)
    let f_log : ℝ → ℝ := fun x ↦ Real.log (Int.fract (x - (x₁ : ℝ)))
    N < convDen α K ∧ 3 ≤ N ∧ 0 < Real.log (q_prev : ℝ) ∧
      Real.log (N : ℝ) ≤ 4 * GenContFract.khintchineLevyConst * (K : ℝ) ∧
      Real.log (N : ℝ) ≤ 16 * Real.log (q_prev : ℝ) ∧
      (|c₂| * δ / 16) * (cfPartQuotNat α K : ℝ) * Real.log (q_prev : ℝ) -
        (224 * |c₂|) * ((K : ℝ) * Real.log (K : ℝ)) * Real.log (q_prev : ℝ) ≤
          c₂ * periodicBirkhoffSum f_log α 0 N := by
  intro q_prev f_log
  have hK1 : 1 ≤ K := by omega
  have hc₂_abs_pos : 0 < |c₂| := abs_pos.mpr hc₂_ne
  let s : ℕ := x₁.den
  have hs1 : 1 ≤ s := x₁.pos
  have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  let c : ℝ := 1 / (4 * (s : ℝ))
  have hc_le_quarter : c ≤ 1 / 4 := by
    dsimp only [c]; have hs1R : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  let γ : ℝ := GenContFract.khintchineLevyConst
  have hγ_gt1 : 1 < γ := GenContFract.one_lt_khintchineLevyConst
  have hKR : (16 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK16
  have hq_prev_ge3 : 3 ≤ q_prev := by
    have hL : ((K - 1 : ℕ) : ℕ∞) ≤ cfLength α := by
      rw [cfLength_eq_top_iff.mpr hα_irr]; exact le_top
    exact (by omega : 3 ≤ K - 1).trans (le_convDen_of_le_cfLength hL)
  have hN_ge3 : 3 ≤ N := hq_prev_ge3.trans hqKm1_le_N
  have hN_lt_qK_div_s : (N : ℝ) < (convDen α K : ℝ) / (s : ℝ) := by
    have hK_eq : K - 1 + 1 = K := Nat.sub_add_cancel hK1
    have haK_pos : (0 : ℝ) < (cfPartQuotNat α K : ℝ) := by
      rw [← hK_eq]; exact_mod_cast one_le_cfPartQuotNat_succ hα_irr (K - 1)
    have hq_prev_pos : (0 : ℝ) < (q_prev : ℝ) := Nat.cast_pos.mpr (one_le_convDen hα_irr _)
    have hprod_le_qK : (cfPartQuotNat α K : ℝ) * (q_prev : ℝ) ≤ (convDen α K : ℝ) := by
      have hnat : cfPartQuotNat α (K - 1 + 1) * convDen α (K - 1) ≤ convDen α (K - 1 + 1) := by
        rw [convDen_succ_eq]; exact Nat.le_add_right _ _
      rw [hK_eq] at hnat; exact_mod_cast hnat
    calc (N : ℝ)
        ≤ ((cfPartQuotNat α K : ℝ) * (q_prev : ℝ)) / (4 * (s : ℝ)) := by
          linarith [show (1 / (4 * (s : ℝ))) * (cfPartQuotNat α K : ℝ) * (q_prev : ℝ) =
            ((cfPartQuotNat α K : ℝ) * (q_prev : ℝ)) / (4 * (s : ℝ)) by ring]
      _ < ((cfPartQuotNat α K : ℝ) * (q_prev : ℝ)) / (s : ℝ) :=
          div_lt_div_of_pos_left (by positivity) hsR (by linarith)
      _ ≤ (convDen α K : ℝ) / (s : ℝ) := div_le_div_of_nonneg_right hprod_le_qK hsR.le
  have hN_lt_qK : N < convDen α K := by
    exact_mod_cast hN_lt_qK_div_s.trans_le
      (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hs1 : (1 : ℝ) ≤ (s : ℝ)))
  obtain ⟨hN_div_eq, hN'_lt⟩ := eq_ostrowskiDigit_pred_mul_convDen_add_mod hα_irr hK1 hN_lt_qK
  let b : ℕ := ostrowskiDigit α N (K - 1)
  let N' : ℕ := N % q_prev
  have hb_eq_div : b = N / q_prev := by
    rw [congrArg (· / q_prev) hN_div_eq, mul_comm b q_prev,
      Nat.mul_add_div (by omega : 0 < q_prev), Nat.div_eq_of_lt hN'_lt, add_zero]
  have hb_lo : δ * (cfPartQuotNat α K : ℝ) ≤ (b : ℝ) := by rwa [hb_eq_div]
  have hb_hi : (b : ℝ) ≤ (cfPartQuotNat α K : ℝ) / 4 := by
    rw [hb_eq_div]
    have := mul_le_mul_of_nonneg_right hc_le_quarter (Nat.cast_nonneg (cfPartQuotNat α K))
    dsimp only [c, s] at this; linarith
  have hmain_raw := le_neg_one_pow_mul_periodicBirkhoffSum_log_fract_sub hα_irr x₁ hK1
    (Nat.dvd_of_mod_eq_zero hq_mod) hb_lo hb_hi
  have hsign_c₂ : c₂ * (-1 : ℝ) ^ K = |c₂| := by
    split_ifs at hK_par with hc₂_pos
    · rw [(Nat.even_iff.mpr hK_par).neg_one_pow, mul_one, abs_of_pos hc₂_pos]
    · rw [(Nat.odd_iff.mpr hK_par).neg_one_pow, mul_neg_one,
        abs_of_neg (lt_of_le_of_ne (not_lt.mp hc₂_pos) hc₂_ne)]
  have hmain_c₂ : (|c₂| * δ / 16) * (cfPartQuotNat α K : ℝ) * Real.log (q_prev : ℝ) ≤
      c₂ * periodicBirkhoffSum f_log α 0 (b * q_prev) := by
    have hsq1 : (-1 : ℝ) ^ K * (-1 : ℝ) ^ K = 1 := by rw [← mul_pow]; norm_num
    rw [show c₂ * periodicBirkhoffSum f_log α 0 (b * q_prev) =
      |c₂| * ((-1 : ℝ) ^ K * periodicBirkhoffSum f_log α 0 (b * q_prev)) by
        rw [← hsign_c₂, mul_assoc, ← mul_assoc ((-1 : ℝ) ^ K), hsq1, one_mul]]
    have hm := mul_le_mul_of_nonneg_left hmain_raw hc₂_abs_pos.le
    linarith [show |c₂| * (1 / 16 * δ * (cfPartQuotNat α K : ℝ) * Real.log (q_prev : ℝ)) =
      (|c₂| * δ / 16) * (cfPartQuotNat α K : ℝ) * Real.log (q_prev : ℝ) by ring]
  have herr_raw := abs_periodicBirkhoffSum_log_fract_sub_le hα_irr x₁ hN'_lt
    (show ((b * q_prev + N' : ℕ) : ℝ) < (convDen α K : ℝ) / (x₁.den : ℝ) from
      hN_div_eq ▸ hN_lt_qK_div_s)
  have hKm1_pos : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlo := ((lt_div_iff₀ hKm1_pos).mp hkl_prev_lo).le
  have hprev_hi := ((div_lt_iff₀ hKm1_pos).mp hkl_prev_hi).le
  have hlog_prev_pos : 0 < Real.log (q_prev : ℝ) :=
    lt_of_lt_of_le (by positivity : 0 < γ / 2 * ((K - 1 : ℕ) : ℝ)) hlo
  have hKp1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hhi := ((div_lt_iff₀ hKp1_pos).mp hkl_succ_hi).le
  have hKm1_ge : (K : ℝ) / 2 ≤ ((K - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hK1, Nat.cast_one]; linarith
  have hKm1_le : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by
    rw [Nat.cast_sub hK1, Nat.cast_one]; linarith
  have hKp1_le : ((K + 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by push_cast; linarith
  have hlog_prev_ge : γ / 4 * (K : ℝ) ≤ Real.log (q_prev : ℝ) := by
    have := mul_le_mul_of_nonneg_left hKm1_ge (by positivity : 0 ≤ γ / 2)
    linarith
  have hlog_succ_le : Real.log (convDen α (K + 1) : ℝ) ≤ 16 * Real.log (q_prev : ℝ) := by
    have := mul_le_mul_of_nonneg_left hKp1_le (by positivity : 0 ≤ 2 * γ)
    linarith
  have herr_c₂ : |c₂ * periodicBirkhoffSum f_log α (((b * q_prev : ℕ) : ℝ) * α) N'| ≤
      (224 * |c₂|) * ((K : ℝ) * Real.log (K : ℝ)) * Real.log (q_prev : ℝ) := by
    rw [abs_mul]
    have hsum_cast : (∑ l ∈ Finset.Icc 1 (K - 1), (cfPartQuotNat α l : ℝ)) ≤
        2 * (K : ℝ) * Real.log (K : ℝ) := by exact_mod_cast hsum_pref
    have h1 : 7 * Real.log (convDen α (K + 1) : ℝ) *
          (∑ l ∈ Finset.Icc 1 (K - 1), (cfPartQuotNat α l : ℝ)) ≤
        (7 * (16 * Real.log (q_prev : ℝ))) * (2 * (K : ℝ) * Real.log (K : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hlog_succ_le (by norm_num)) hsum_cast
        (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left (herr_raw.trans h1) hc₂_abs_pos.le
    linarith [show |c₂| * ((7 * (16 * Real.log (q_prev : ℝ))) * (2 * (K : ℝ) * Real.log (K : ℝ))) =
      (224 * |c₂|) * ((K : ℝ) * Real.log (K : ℝ)) * Real.log (q_prev : ℝ) by ring]
  have hlogN_le_4γK : Real.log (N : ℝ) ≤ 4 * γ * (K : ℝ) := by
    have h3 : c * (cfPartQuotNat α K : ℝ) ≤ (K : ℝ) ^ 2 :=
      (mul_le_of_le_one_left (Nat.cast_nonneg _) (hc_le_quarter.trans (by norm_num))).trans
        (by exact_mod_cast haK_lt_sq.le)
    have hlog_prod := Real.log_le_log (by positivity : (0 : ℝ) < (N : ℝ))
      (hN_le_prod.trans (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)))
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_two] at hlog_prod
    have hlogK_le_K : Real.log (K : ℝ) ≤ (K : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hprev_K : Real.log (q_prev : ℝ) ≤ 2 * γ * (K : ℝ) :=
      hprev_hi.trans (mul_le_mul_of_nonneg_left hKm1_le (by positivity : 0 ≤ 2 * γ))
    have h2K_le : 2 * (K : ℝ) ≤ 2 * γ * (K : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ 2 * γ) (by positivity)
    linarith
  have hlogN_le_16prev : Real.log (N : ℝ) ≤ 16 * Real.log (q_prev : ℝ) := by linarith
  have hS_log_add : periodicBirkhoffSum f_log α 0 N =
      periodicBirkhoffSum f_log α 0 (b * q_prev) +
        periodicBirkhoffSum f_log α (((b * q_prev : ℕ) : ℝ) * α) N' := by
    conv_lhs => rw [hN_div_eq]
    rw [periodicBirkhoffSum_add, zero_add]
  refine ⟨hN_lt_qK, hN_ge3, hlog_prev_pos, hlogN_le_4γK, hlogN_le_16prev, ?_⟩
  rw [hS_log_add, mul_add]
  have hneg := neg_abs_le (c₂ * periodicBirkhoffSum f_log α (((b * q_prev : ℕ) : ℝ) * α) N')
  linarith only [hmain_c₂, herr_c₂, hneg]

/-- **Theorem 3(i), divergent case** (`\label{logthm}`(i), `main.tex` lines 198–207): for every
asymmetric rational logarithmic singularity `f`, every rational phase `q : ℚ`, and every monotone
positive `ψ : ℝ → ℝ` with `¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1))`, both exceedance sets
`birkhoffPosGeSet` and `birkhoffNegLeSet` at threshold `log N · ψ(log N)` have upper natural
density `1` for Lebesgue-almost every `α ∈ [0, 1)`. -/
theorem ae_restrict_Ico_asymLog_upperNaturalDensity_eq_one
    {f : ℝ → ℝ} {c₁ c₂ : ℝ} {x₁ : ℚ}
    (hf : IsAsymmetricLogSingularity f c₁ c₂ x₁) (q : ℚ)
    {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ) (hψ_pos : ∀ x : ℝ, 0 < x → 0 < ψ x)
    (hψ_div : ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1))) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      upperNaturalDensity (birkhoffPosGeSet f α (q : ℝ)
        (fun N ↦ Real.log (N : ℝ) * ψ (Real.log (N : ℝ)))) = 1 ∧
      upperNaturalDensity (birkhoffNegLeSet f α (q : ℝ)
        (fun N ↦ Real.log (N : ℝ) * ψ (Real.log (N : ℝ)))) = 1 := by
  let fq : ℝ → ℝ := fun x ↦ f (x + (q : ℝ))
  have hfq : IsAsymmetricLogSingularity fq c₁ c₂ (x₁ - q) := hf.translate_rat q
  obtain ⟨t, ht_per, ht_bv, _, hfq_decomp⟩ := hfq.1.exists_eq_asymLog_add_symLog_add_bv
  have hfq_eq : ∀ x : ℝ, fq x = c₂ * Real.log (Int.fract (x - ((x₁ - q : ℚ) : ℝ))) +
      (∑ i : Fin 1, (fun _ : Fin 1 ↦ c₁) i *
        symLogKernel (x - ((fun _ : Fin 1 ↦ x₁ - q) i : ℝ))) + t x := fun x ↦ by
    rw [Fin.sum_univ_one, hfq_decomp x]; ring
  filter_upwards [ae_restrict_Ico_asymLog_add_symLogs_add_bv_eq_one_zero
      (x₁ - q) hfq.2 (fun _ : Fin 1 ↦ c₁) (fun _ : Fin 1 ↦ x₁ - q)
      ht_per ht_bv hfq_eq hψ_mono hψ_pos hψ_div]
    with α ⟨hpos, hneg⟩
  have hset_pos : birkhoffPosGeSet f α (q : ℝ)
        (fun N ↦ Real.log (N : ℝ) * ψ (Real.log (N : ℝ))) =
      birkhoffPosGeSet fq α 0
        (fun N ↦ Real.log (N : ℝ) * ψ (Real.log (N : ℝ))) := by
    ext N
    change (1 ≤ N ∧ _ ≤ periodicBirkhoffSum f α (q : ℝ) N) ↔
      (1 ≤ N ∧ _ ≤ periodicBirkhoffSum fq α 0 N)
    rw [periodicBirkhoffSum_eq_translate_zero hf.1.1 α (q : ℝ) N]
  have hset_neg : birkhoffNegLeSet f α (q : ℝ)
        (fun N ↦ Real.log (N : ℝ) * ψ (Real.log (N : ℝ))) =
      birkhoffNegLeSet fq α 0
        (fun N ↦ Real.log (N : ℝ) * ψ (Real.log (N : ℝ))) := by
    ext N
    change (1 ≤ N ∧ periodicBirkhoffSum f α (q : ℝ) N ≤ -_) ↔
      (1 ≤ N ∧ periodicBirkhoffSum fq α 0 N ≤ -_)
    rw [periodicBirkhoffSum_eq_translate_zero hf.1.1 α (q : ℝ) N]
  rw [hset_pos, hset_neg]
  exact ⟨hpos, hneg⟩

/-- Specialization of `ae_restrict_Ico_asymLog_upperNaturalDensity_eq_one` when `ψ` is monotone,
positive on `(0, ∞)`, and eventually bounded above by a constant multiple of
`iteratedLogBenchmark` (which automatically forces `∑ 1 / ψ(k + 1) = ∞`). -/
theorem ae_restrict_Ico_asymLog_upperNaturalDensity_eq_one_of_eventually_le
    {f : ℝ → ℝ} {c₁ c₂ : ℝ} {x₁ : ℚ}
    (hf : IsAsymmetricLogSingularity f c₁ c₂ x₁) (q : ℚ)
    {ψ : ℝ → ℝ} (hψ_mono : Monotone ψ) (hψ_pos : ∀ x : ℝ, 0 < x → 0 < ψ x)
    (hψ_le : ∃ C > 0, ∀ᶠ x : ℝ in atTop, ψ x ≤ C * iteratedLogBenchmark x) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      upperNaturalDensity (birkhoffPosGeSet f α (q : ℝ)
        (fun N ↦ Real.log (N : ℝ) * ψ (Real.log (N : ℝ)))) = 1 ∧
      upperNaturalDensity (birkhoffNegLeSet f α (q : ℝ)
        (fun N ↦ Real.log (N : ℝ) * ψ (Real.log (N : ℝ)))) = 1 := by
  obtain ⟨φ, _, hψφ, hφ_pos, hφ_div, _⟩ :=
    exists_super_klogk_majorant_of_eventually_le hψ_mono hψ_le
  have hψ_div : ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1)) := fun hs ↦ hφ_div <|
    Summable.of_nonneg_of_le (fun k ↦ (one_div_pos.mpr (hφ_pos _ (by positivity))).le)
      (fun k ↦ one_div_le_one_div_of_le (hψ_pos _ (by positivity)) (hψφ _ (by positivity))) hs
  exact ae_restrict_Ico_asymLog_upperNaturalDensity_eq_one hf q hψ_mono hψ_pos hψ_div

/-- Asymmetric-versus-symmetric oscillation separation: at the divergent scale
`ψ(x) = x log(x + 1) log(log(x + 10))`, every asymmetric rational logarithmic singularity attains
upper natural density `1` on both `± log N · ψ(log N)` exceedance sets for a.e. `α ∈ [0, 1)`,
whereas for every symmetric rational logarithmic singularity the exceedance set is almost surely
finite. -/
theorem ae_restrict_Ico_asymLog_vs_symLog_separation :
    let ψ : ℝ → ℝ := fun x ↦ x * Real.log (x + 1) * Real.log (Real.log (x + 10))
    ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1)) ∧
    (∀ {f : ℝ → ℝ} {c₁ c₂ : ℝ} {x₁ : ℚ},
      IsAsymmetricLogSingularity f c₁ c₂ x₁ → ∀ q : ℚ,
      ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
        upperNaturalDensity (birkhoffPosGeSet f α (q : ℝ)
          (fun N ↦ Real.log (N : ℝ) * ψ (Real.log (N : ℝ)))) = 1 ∧
        upperNaturalDensity (birkhoffNegLeSet f α (q : ℝ)
          (fun N ↦ Real.log (N : ℝ) * ψ (Real.log (N : ℝ)))) = 1) ∧
    (∀ {g : ℝ → ℝ} {d₁ d₂ : ℝ} {y₁ : ℚ},
      IsSymmetricLogSingularity g d₁ d₂ y₁ → ∀ q : ℚ,
      ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
        {N : ℕ | 1 ≤ N ∧
          Real.log (N : ℝ) * ψ (Real.log (N : ℝ)) ≤
            |periodicBirkhoffSum g α (q : ℝ) N|}.Finite) := by
  intro ψ
  refine ⟨not_summable_inv_mul_log_add_one_mul_loglog, fun hf q ↦ ?_, fun hg q ↦ ?_⟩
  · obtain ⟨φ, hφ_mono, hψ_le_φ, hφ_pos, hφ_div, _⟩ :=
      exists_super_klogk_loglogk_majorant_mul_log_add_one_mul_loglog
    have hev_le : (fun N : ℕ ↦ Real.log (N : ℝ) * ψ (Real.log (N : ℝ))) ≤ᶠ[atTop]
        (fun N : ℕ ↦ Real.log (N : ℝ) * φ (Real.log (N : ℝ))) := by
      filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN2
      have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN2)
      exact mul_le_mul_of_nonneg_left (hψ_le_φ _ hl) hl.le
    filter_upwards [ae_restrict_Ico_asymLog_upperNaturalDensity_eq_one hf q hφ_mono hφ_pos hφ_div]
      with α ⟨hpos_φ, hneg_φ⟩
    exact ⟨le_antisymm (upperNaturalDensity_le_one _)
        (hpos_φ ▸ upperNaturalDensity_birkhoffPosGeSet_mono hev_le),
      le_antisymm (upperNaturalDensity_le_one _)
        (hneg_φ ▸ upperNaturalDensity_birkhoffNegLeSet_mono hev_le)⟩
  · filter_upwards [ae_restrict_Ico_symLogSingularity_bigO hg q] with α ⟨C, _, hbigO⟩
    have hloglog_top : Tendsto (fun N : ℕ ↦
        Real.log (Real.log (Real.log (N : ℝ) + 10))) atTop atTop :=
      Real.tendsto_log_atTop.comp <| Real.tendsto_log_atTop.comp <|
        tendsto_atTop_add_const_right atTop (10 : ℝ)
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hloglog_top.eventually_ge_atTop (C + 1))
    refine (Set.finite_lt_nat (max N₀ 3)).subset fun N ⟨_, hge⟩ ↦ ?_
    rw [Set.mem_ofPred_eq]; by_contra hnot_lt
    have hN_ge : max N₀ 3 ≤ N := not_lt.mp hnot_lt
    have hN3 : 3 ≤ N := (le_max_right N₀ 3).trans hN_ge
    have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hll := log_log_pos_of_three_le hN3
    have hbig := hbigO N hN3
    have hlog_le := Real.log_le_log hl (by linarith : Real.log (N : ℝ) ≤ Real.log (N : ℝ) + 1)
    have hfactor_ge : C + 1 ≤ Real.log (Real.log (Real.log (N : ℝ) + 10)) :=
      hN₀ N ((le_max_left N₀ 3).trans hN_ge)
    have h1 : 0 < (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) := by positivity
    have h2 : (C + 1) * ((Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))) ≤
        Real.log (N : ℝ) * ψ (Real.log (N : ℝ)) := by
      dsimp only [ψ]
      calc (C + 1) * ((Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)))
          ≤ Real.log (Real.log (Real.log (N : ℝ) + 10)) *
              ((Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ) + 1)) :=
            mul_le_mul hfactor_ge (mul_le_mul_of_nonneg_left hlog_le (by positivity))
              (by positivity) (by linarith)
        _ = Real.log (N : ℝ) * (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ) + 1) *
              Real.log (Real.log (Real.log (N : ℝ) + 10))) := by ring
    nlinarith

end Theorem3iDivergent

/-! ### 3. Circle-Arc Supremum and Cutoff-Integral Bounds on `modOneBall` -/

section ModOneBallBounds

private lemma real_volume_modOneBall_le (z r : ℝ) (hr0 : 0 ≤ r) :
    volume.real (modOneBall z r) ≤ 6 * r := by
  let m0 : ℤ := ⌊-z⌋
  have hm0_le : (-z - 1 : ℝ) ≤ (m0 : ℝ) ∧ (m0 : ℝ) ≤ -z :=
    ⟨by linarith [Int.sub_one_lt_floor (-z)], Int.floor_le (-z)⟩
  let I : ℤ → Set ℝ := fun k ↦ Set.Ico (z + (k : ℝ) - r) (z + (k : ℝ) + r)
  have hsub : modOneBall z r ⊆ I m0 ∪ I (m0 + 1) ∪ I (m0 + 2) := by
    rintro x ⟨hx_Ico, hx_dist⟩
    obtain ⟨m, hm_eq⟩ := Real.exists_int_distInt_eq (x - z)
    have hlt : |x - z - (m : ℝ)| < r := hm_eq ▸ hx_dist
    obtain ⟨hdm1, hdm2⟩ := abs_le.mp (hm_eq ▸ Real.distInt_le_half (x - z))
    have hm_int_gt : m0 - 1 < m := by
      exact_mod_cast (by linarith [hx_Ico.1, hm0_le.2] : (m0 : ℝ) - 1 < (m : ℝ))
    have hm_int_lt : m < m0 + 3 := by
      exact_mod_cast (by linarith [hx_Ico.2, hm0_le.1] : (m : ℝ) < (m0 : ℝ) + 3)
    have hbounds : x ∈ I m := by obtain ⟨h1, h2⟩ := abs_lt.mp hlt; exact ⟨by linarith, by linarith⟩
    rcases (by omega : m = m0 ∨ m = m0 + 1 ∨ m = m0 + 2) with rfl | rfl | rfl
    · exact Or.inl (Or.inl hbounds)
    · exact Or.inl (Or.inr hbounds)
    · exact Or.inr hbounds
  have hI_vol : ∀ k : ℤ, volume (I k) = ENNReal.ofReal (2 * r) := fun k ↦ by
    dsimp only [I]; rw [Real.volume_Ico]; congr 1; ring
  have hmeas_S : volume (I m0 ∪ I (m0 + 1) ∪ I (m0 + 2)) ≤ ENNReal.ofReal (6 * r) := by
    calc volume (I m0 ∪ I (m0 + 1) ∪ I (m0 + 2))
        ≤ volume (I m0 ∪ I (m0 + 1)) + volume (I (m0 + 2)) :=
          measure_union_le (I m0 ∪ I (m0 + 1)) (I (m0 + 2))
      _ ≤ (volume (I m0) + volume (I (m0 + 1))) + volume (I (m0 + 2)) :=
          add_le_add (measure_union_le (I m0) (I (m0 + 1))) le_rfl
      _ = ENNReal.ofReal (6 * r) := by
          rw [hI_vol, hI_vol, hI_vol, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans hmeas_S)
  rwa [ENNReal.toReal_ofReal (by positivity)] at hreal

private lemma abs_setIntegral_modOneBall_log_fract_sub_le (x₁ : ℚ) {r : ℝ} (hr0 : 0 < r)
    (hr14 : r ≤ 1 / 4) :
    |∫ x in modOneBall (x₁ : ℝ) r, Real.log (Int.fract (x - (x₁ : ℝ)))| ≤
      8 * r * (-Real.log r + 2) := by
  have hdom : ∀ x ∈ modOneBall (x₁ : ℝ) r,
      ‖Real.log (Int.fract (x - (x₁ : ℝ)))‖ ≤ -(symLogKernel (x - (x₁ : ℝ))) := fun x _ ↦ by
    rw [Real.norm_eq_abs, symLogKernel_eq]
    by_cases hfr : Int.fract (x - (x₁ : ℝ)) = 0
    · have hint : x - (x₁ : ℝ) = (⌊x - (x₁ : ℝ)⌋ : ℝ) := by
        linarith [Int.fract_add_floor (x - x₁)]
      have hd0 : Real.distInt (x - (x₁ : ℝ)) = 0 := by
        rw [hint, show (⌊x - (x₁ : ℝ)⌋ : ℝ) = 0 + (⌊x - (x₁ : ℝ)⌋ : ℝ) by ring,
          Real.distInt_add_intCast, Real.distInt_zero]
      rw [hfr, hd0, Real.log_zero, abs_zero, neg_zero]
    · have hfr_pos : 0 < Int.fract (x - (x₁ : ℝ)) :=
        lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hfr)
      have hdist_pos : 0 < Real.distInt (x - (x₁ : ℝ)) := by
        refine (Real.distInt_nonneg _).lt_of_ne' fun hd0 ↦ ?_
        obtain ⟨m, hm⟩ := Real.distInt_eq_zero_iff.mp hd0
        exact hfr (by
          rw [Int.fract, Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩, hm, sub_self])
      have hdist_le : Real.distInt (x - (x₁ : ℝ)) ≤ Int.fract (x - (x₁ : ℝ)) := by
        have h := Real.distInt_le_abs_sub_int (x - (x₁ : ℝ)) ⌊x - (x₁ : ℝ)⌋
        rwa [show x - (x₁ : ℝ) - (⌊x - (x₁ : ℝ)⌋ : ℝ) = Int.fract (x - (x₁ : ℝ)) from rfl,
          abs_of_nonneg (Int.fract_nonneg _)] at h
      rw [abs_of_nonpos (Real.log_nonpos hfr_pos.le (Int.fract_lt_one _).le), neg_le_neg_iff]
      exact Real.log_le_log hdist_pos hdist_le
  have hnorm_le : |∫ x in modOneBall (x₁ : ℝ) r, Real.log (Int.fract (x - (x₁ : ℝ)))| ≤
      ∫ x in modOneBall (x₁ : ℝ) r, -(symLogKernel (x - (x₁ : ℝ))) :=
    (Real.norm_eq_abs _).symm.trans_le <| (MeasureTheory.norm_integral_le_integral_norm _).trans <|
      MeasureTheory.setIntegral_mono_on
        ((integrableOn_log_fract_sub (x₁ : ℝ)).mono_set (modOneBall_subset_Ico _ _)).norm
        ((integrableOn_symLogKernel_sub (x₁ : ℝ)).neg.mono_set (modOneBall_subset_Ico _ _))
        (measurableSet_modOneBall _ _) hdom
  have hsym_eq : ∫ x in modOneBall (x₁ : ℝ) r, -(symLogKernel (x - (x₁ : ℝ))) =
      -(∫ x in modOneBall (x₁ : ℝ) r, centeredSymLog x₁ x) -
        symLogMean * volume.real (modOneBall (x₁ : ℝ) r) := by
    have hi1 : IntegrableOn (centeredSymLog x₁) (modOneBall (x₁ : ℝ) r) :=
      ((integrableOn_symLogKernel_sub (x₁ : ℝ)).sub
        (integrableOn_const (hs := measure_Ico_lt_top.ne))).mono_set (modOneBall_subset_Ico _ _)
    have hi2 : IntegrableOn (fun _ : ℝ ↦ symLogMean) (modOneBall (x₁ : ℝ) r) :=
      (integrableOn_const (hs := measure_Ico_lt_top.ne)).mono_set (modOneBall_subset_Ico _ _)
    rw [show (fun x ↦ -(symLogKernel (x - (x₁ : ℝ)))) =
        fun x ↦ -(centeredSymLog x₁ x + symLogMean) by ext x; simp [centeredSymLog_apply],
      MeasureTheory.integral_neg, MeasureTheory.integral_add hi1 hi2,
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm (volume.real _)]; ring
  have hprod : |symLogMean * volume.real (modOneBall (x₁ : ℝ) r)| ≤ 12 * r := by
    rw [abs_mul, abs_of_nonneg MeasureTheory.measureReal_nonneg]
    nlinarith [abs_symLogMean_le_two, real_volume_modOneBall_le (x₁ : ℝ) r hr0.le,
      (MeasureTheory.measureReal_nonneg : 0 ≤ volume.real (modOneBall (x₁ : ℝ) r))]
  have hlogr_nn : 0 ≤ -Real.log r := neg_nonneg.mpr (Real.log_nonpos hr0.le (by linarith))
  nlinarith [(neg_le_abs _).trans (abs_setIntegral_modOneBall_centeredSymLog_le x₁ hr0 hr14),
    (neg_le_abs _).trans hprod]

/-- Uniform supremum and cutoff-integral bounds on `modOneBall x₁ r` (`0 < r ≤ 1 / 4`) for any
observable `f` satisfying `IsSmoothLogSingularity f c₁ c₂ x₁`. -/
lemma IsSmoothLogSingularity.exists_sSup_and_abs_integral_modOneBall_le {f : ℝ → ℝ}
    {c₁ c₂ : ℝ} {x₁ : ℚ} (hf : IsSmoothLogSingularity f c₁ c₂ x₁) :
    ∃ C > (0 : ℝ), ∀ {r : ℝ}, 0 < r → r ≤ 1 / 4 →
      sSup ((fun x ↦ |f x|) '' (Set.Ico (0 : ℝ) 1 \ modOneBall (x₁ : ℝ) r)) ≤
          C * (-Real.log r + 1) ∧
        |∫ x in modOneBall (x₁ : ℝ) r, f x| ≤ C * r * (-Real.log r + 1) := by
  obtain ⟨t, ht_per, ht_bv, ht_int, hdecomp⟩ := hf.exists_eq_asymLog_add_symLog_add_bv
  let M_t : ℝ := |t 0| + (eVariationOn t (Set.Icc (0 : ℝ) 1)).toReal
  have hM_t_nn : 0 ≤ M_t := add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
  have ht_bound : ∀ x : ℝ, |t x| ≤ M_t := periodic_bv_pointwise_bound ht_per ht_bv
  let C : ℝ := 16 * (|c₁| + |c₂| + M_t + 1)
  refine ⟨C, by positivity, fun {r} hr0 hr14 ↦ ⟨?_, ?_⟩⟩
  · have hlogr_nn : 0 ≤ -Real.log r := neg_nonneg.mpr (Real.log_nonpos hr0.le (by linarith))
    have hne : ((fun x ↦ |f x|) '' (Set.Ico (0 : ℝ) 1 \ modOneBall (x₁ : ℝ) r)).Nonempty := by
      refine ⟨|f (Int.fract ((x₁ : ℝ) + r))|, Int.fract ((x₁ : ℝ) + r),
        ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, notMem_modOneBall_of_distInt_ge ?_⟩, rfl⟩
      rw [show (x₁ : ℝ) + r - (x₁ : ℝ) = r by ring]
      simpa [abs_of_nonneg hr0.le] using (Real.distInt_eq_abs_sub_int_of_le_half (y := r) (m := 0)
        (by rw [Int.cast_zero, sub_zero, abs_of_nonneg hr0.le]; linarith)).symm.le
    refine csSup_le hne ?_; rintro _ ⟨x, ⟨hx_Ico, hx_nA⟩, rfl⟩
    have hdist_ge : r ≤ Real.distInt (x - (x₁ : ℝ)) := by
      by_contra hlt; push Not at hlt; exact hx_nA ⟨hx_Ico, hlt⟩
    have hfr_ge : r ≤ Int.fract (x - (x₁ : ℝ)) := by
      have h := Real.distInt_le_abs_sub_int (x - (x₁ : ℝ)) ⌊x - (x₁ : ℝ)⌋
      rw [show x - (x₁ : ℝ) - (⌊x - (x₁ : ℝ)⌋ : ℝ) = Int.fract (x - (x₁ : ℝ)) from rfl,
        abs_of_nonneg (Int.fract_nonneg _)] at h
      exact hdist_ge.trans h
    have hsym_abs : |symLogKernel (x - (x₁ : ℝ))| ≤ -Real.log r := by
      rw [symLogKernel_eq, abs_of_nonpos (Real.log_nonpos (hr0.trans_le hdist_ge).le
        ((Real.distInt_le_half _).trans (by norm_num))), neg_le_neg_iff]
      exact Real.log_le_log hr0 hdist_ge
    have hasym_abs : |Real.log (Int.fract (x - (x₁ : ℝ)))| ≤ -Real.log r := by
      rw [abs_of_nonpos (Real.log_nonpos (hr0.trans_le hfr_ge).le (Int.fract_lt_one _).le),
        neg_le_neg_iff]
      exact Real.log_le_log hr0 hfr_ge
    have hfx : |f x| ≤ (|c₁| + |c₂|) * (-Real.log r) + M_t := by
      rw [hdecomp x]
      have htri1 := abs_add_le (c₂ * Real.log (Int.fract (x - (x₁ : ℝ))))
        (c₁ * symLogKernel (x - (x₁ : ℝ)) + t x)
      have htri2 := abs_add_le (c₁ * symLogKernel (x - (x₁ : ℝ))) (t x)
      rw [abs_mul] at htri1 htri2
      have hm1 := mul_le_mul_of_nonneg_left hasym_abs (abs_nonneg c₂)
      have hm2 := mul_le_mul_of_nonneg_left hsym_abs (abs_nonneg c₁)
      have hm3 := ht_bound x
      have hring : |c₂| * (-Real.log r) + (|c₁| * (-Real.log r) + M_t) =
          (|c₁| + |c₂|) * (-Real.log r) + M_t := by ring
      linarith only [htri1, htri2, hm1, hm2, hm3, hring]
    dsimp only [C]; nlinarith [abs_nonneg c₁, abs_nonneg c₂]
  · have hA_sub := modOneBall_subset_Ico (x₁ : ℝ) r
    have hi_asym : IntegrableOn (fun x ↦ c₂ * Real.log (Int.fract (x - (x₁ : ℝ))))
        (modOneBall (x₁ : ℝ) r) :=
      ((integrableOn_log_fract_sub (x₁ : ℝ)).mono_set hA_sub).const_mul c₂
    have hi_sym : IntegrableOn (fun x ↦ c₁ * centeredSymLog x₁ x) (modOneBall (x₁ : ℝ) r) :=
      ((((integrableOn_symLogKernel_sub (x₁ : ℝ)).sub
        (integrableOn_const (hs := measure_Ico_lt_top.ne))).mono_set hA_sub).const_mul c₁)
    have hi_const_bv : IntegrableOn (fun x ↦ c₁ * symLogMean + t x) (modOneBall (x₁ : ℝ) r) :=
      ((integrableOn_const (hs := measure_Ico_lt_top.ne)).add ht_int).mono_set hA_sub
    have hcongr_f : ∫ x in modOneBall (x₁ : ℝ) r, f x =
        ∫ x in modOneBall (x₁ : ℝ) r,
          (c₂ * Real.log (Int.fract (x - (x₁ : ℝ))) +
            (c₁ * centeredSymLog x₁ x + (c₁ * symLogMean + t x))) :=
      MeasureTheory.setIntegral_congr_fun (measurableSet_modOneBall _ _) fun x _ ↦ by
        rw [hdecomp x, centeredSymLog_apply]; ring
    have hadd1 := MeasureTheory.integral_add hi_asym (hi_sym.add hi_const_bv)
    have hadd2 := MeasureTheory.integral_add hi_sym hi_const_bv
    change ∫ x in modOneBall (x₁ : ℝ) r,
        (c₂ * Real.log (Int.fract (x - (x₁ : ℝ))) +
          (c₁ * centeredSymLog x₁ x + (c₁ * symLogMean + t x))) =
      (∫ x in modOneBall (x₁ : ℝ) r, c₂ * Real.log (Int.fract (x - (x₁ : ℝ)))) +
        ∫ x in modOneBall (x₁ : ℝ) r,
          (c₁ * centeredSymLog x₁ x + (c₁ * symLogMean + t x)) at hadd1
    change ∫ x in modOneBall (x₁ : ℝ) r,
        (c₁ * centeredSymLog x₁ x + (c₁ * symLogMean + t x)) =
      (∫ x in modOneBall (x₁ : ℝ) r, c₁ * centeredSymLog x₁ x) +
        ∫ x in modOneBall (x₁ : ℝ) r, (c₁ * symLogMean + t x) at hadd2
    rw [hcongr_f, hadd1, hadd2]
    have hI1 : |∫ x in modOneBall (x₁ : ℝ) r, c₂ * Real.log (Int.fract (x - (x₁ : ℝ)))| ≤
        |c₂| * (8 * r * (-Real.log r + 2)) := by
      rw [MeasureTheory.integral_const_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (abs_setIntegral_modOneBall_log_fract_sub_le x₁ hr0 hr14) (abs_nonneg _)
    have hI2 : |∫ x in modOneBall (x₁ : ℝ) r, c₁ * centeredSymLog x₁ x| ≤
        |c₁| * (2 * r * (-Real.log r)) := by
      rw [MeasureTheory.integral_const_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (abs_setIntegral_modOneBall_centeredSymLog_le x₁ hr0 hr14) (abs_nonneg _)
    have hI3 : |∫ x in modOneBall (x₁ : ℝ) r, c₁ * symLogMean + t x| ≤
        (2 * |c₁| + M_t) * (6 * r) := by
      have hnorm := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := volume)
        (f := fun x ↦ c₁ * symLogMean + t x) (s := modOneBall (x₁ : ℝ) r) (C := 2 * |c₁| + M_t)
        ((measure_mono hA_sub).trans_lt measure_Ico_lt_top)
        fun x _ ↦ by
          rw [Real.norm_eq_abs]; have h1 := abs_add_le (c₁ * symLogMean) (t x); rw [abs_mul] at h1
          nlinarith [abs_symLogMean_le_two, abs_nonneg c₁, ht_bound x]
      rw [Real.norm_eq_abs] at hnorm
      exact hnorm.trans (mul_le_mul_of_nonneg_left
        (real_volume_modOneBall_le (x₁ : ℝ) r hr0.le) (by positivity))
    have hlogr_1 : 1 ≤ -Real.log r := by
      have h4 : (1 : ℝ) ≤ Real.log 4 := (Real.log_exp 1).symm.trans_le
        (Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num)))
      have hle4 : Real.log r ≤ Real.log (1 / 4) := Real.log_le_log hr0 hr14
      rw [one_div, Real.log_inv] at hle4; linarith
    have htri := (abs_add_le _ _).trans
      (add_le_add hI1 ((abs_add_le _ _).trans (add_le_add hI2 hI3)))
    have hb1 : |c₂| * (8 * r * (-Real.log r + 2)) ≤ 16 * |c₂| * r * (-Real.log r + 1) :=
      (mul_le_mul_of_nonneg_left (by nlinarith : 8 * r * (-Real.log r + 2) ≤
        16 * r * (-Real.log r + 1)) (abs_nonneg c₂)).trans_eq (by ring)
    have hb2 : |c₁| * (2 * r * (-Real.log r)) ≤ 2 * |c₁| * r * (-Real.log r + 1) :=
      (mul_le_mul_of_nonneg_left (by nlinarith : 2 * r * (-Real.log r) ≤
        2 * r * (-Real.log r + 1)) (abs_nonneg c₁)).trans_eq (by ring)
    have hb3 : (2 * |c₁| + M_t) * (6 * r) ≤ 6 * (2 * |c₁| + M_t) * r * (-Real.log r + 1) :=
      (mul_le_mul_of_nonneg_left (by nlinarith : 6 * r ≤
        6 * r * (-Real.log r + 1)) (by positivity : 0 ≤ 2 * |c₁| + M_t)).trans_eq (by ring)
    have hr_lin_nn : 0 ≤ r * (-Real.log r + 1) := mul_nonneg hr0.le (by linarith)
    dsimp only [C]; nlinarith [abs_nonneg c₁, abs_nonneg c₂]

end ModOneBallBounds

end Papers.arxiv_2303_15992
