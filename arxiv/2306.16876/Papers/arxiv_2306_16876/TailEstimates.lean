module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shivani Aeri, Rakesh Kumar,
Dumitru Baleanu, and Kottakkaran Sooppy Nisar, "Vieta-Lucas Wavelet based schemes
for the numerical solution of the singular models", arXiv:2306.16876 (v1),
https://arxiv.org/abs/2306.16876v1. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Tail Remainder Bounds and Dyadic Cosine Integration-by-Parts Decay Estimates

This module formalizes the analytic tail-remainder machinery and trigonometric decay bounds from
Section 7 of Shivani Aeri, Rakesh Kumar, Dumitru Baleanu, and Kottakkaran Sooppy Nisar,
*"Vieta-Lucas Wavelet based schemes for the numerical solution of the singular models"*,
`arXiv:2306.16876v1`:

1. **Integral test remainder bounds**: automatic `IntegrableOn (Set.Ioi (s : ℝ))` from
   continuity, nonnegativity, antitonicity, and series summability, together with both the weak
   (`≤`) and strict (`<`) integral remainder bounds on `∑' k, f (s + 1 + k)`.
2. **Closed-form `(z^2 - 1)^(-2)` tail integral and numerator sign analysis**: exact evaluation of
   `∫ z in Set.Ioi (M - 1), 1 / (z ^ 2 - 1) ^ 2 = errorTailIntegralVal M` for `2 < M`,
   strict positivity of `errorTailIntegralVal M`, comparison with the literal numerator
   `paperLiteralErrorNumerator M`, and strict series upper bound
   `∑' j, 1 / ((M + j)^2 - 1)^2 < errorTailIntegralVal M` for integers `2 < M`.
3. **Dyadic cosine integration-by-parts bounds**: mapping of `ℝ` into `[0, 2]` under
   `dyadicCosPoint k s δ`, first integration-by-parts cosine difference identity for `1 ≤ m`,
   first-derivative bound at `m = 1` (avoiding the `(m^2 - 1)` denominator from the `2 ≤ m`
   formula), and second-derivative `O(2^(-2k) / (m^2 - 1))` decay bound for `2 ≤ m`.

## Main declarations

* Integral test remainder bounds:
  `integrableOn_Ioi_of_antitoneOn_summable`,
  `tsum_le_integral_Ioi_of_antitoneOn`,
  `tsum_lt_integral_Ioi_of_strictAntiOn`.
* Tail integral `(z ^ 2 - 1) ^ (-2)` and numerator sign:
  `errorTailIntegralVal`, `errorTailIntegralVal_def`,
  `paperLiteralErrorNumerator`, `paperLiteralErrorNumerator_def`,
  `integrableOn_inv_sq_sub_one_sq`, `integral_Ioi_inv_sq_sub_one_sq`,
  `errorTailIntegralVal_pos`, `paperLiteralErrorNumerator_eq_neg`,
  `paperLiteralErrorNumerator_neg`, `summable_inv_sq_sub_one_sq`,
  `tsum_inv_sq_sub_one_sq_lt`.
* Dyadic cosine integration-by-parts decay:
  `dyadicCosPoint`, `dyadicCosPoint_def`, `dyadicCosPoint_mem_Icc`,
  `integral_dyadicCosPoint_mul_cos_eq`, `abs_integral_dyadicCosPoint_mul_cos_one_le`,
  `abs_integral_dyadicCosPoint_mul_cos_le`.

## Source correspondence

* `arXiv:2306.16876v1` (`main.tex`, Section 7 `\label{sec7}`):
  - Proof of `\label{8b}`, cosine change of variables and integration-by-parts decay estimates
    `\eqref{8c1}`–`\eqref{8c4}` (lines 673–723): `dyadicCosPoint`, `dyadicCosPoint_mem_Icc`,
    `integral_dyadicCosPoint_mul_cos_eq`, `abs_integral_dyadicCosPoint_mul_cos_one_le`,
    `abs_integral_dyadicCosPoint_mul_cos_le`.
  - Lemma `\label{8c}` (lines 733–735): `integrableOn_Ioi_of_antitoneOn_summable`,
    `tsum_le_integral_Ioi_of_antitoneOn`, `tsum_lt_integral_Ioi_of_strictAntiOn`.
  - Error-bound theorem (third theorem in Section 7, lines 736–764; lines 739 and 757–760):
    `errorTailIntegralVal`, `paperLiteralErrorNumerator`, `integrableOn_inv_sq_sub_one_sq`,
    `integral_Ioi_inv_sq_sub_one_sq`, `errorTailIntegralVal_pos`,
    `paperLiteralErrorNumerator_eq_neg`, `paperLiteralErrorNumerator_neg`,
    `summable_inv_sq_sub_one_sq`, `tsum_inv_sq_sub_one_sq_lt`.

## Formalization Notes

* `arXiv:2306.16876v1` (`main.tex` lines 739 and 759, Theorem 7.4): the closed-form
  evaluation of `\int_{M-1}^{\infty} (z^2 - 1)^{-2}\,dz` reverses the sign of its numerator, writing
  `((M^2 - 2M)\ln M - M^2\ln(M - 2) + (2\ln(M - 2) - 2)M + 2) / (4M(M - 2))`. For all `M > 2`,
  that literal numerator equals `-4 M (M - 2)` times the positive integral value
  `errorTailIntegralVal M` and is therefore strictly negative (`paperLiteralErrorNumerator_neg`),
  making the squared-error bound on line 759 and the radicand on line 739 negative.
-/

@[expose] public section

namespace Papers.arxiv_2306_16876

section IntegralTest

private lemma intervalIntegrable_Icc_of_le {f : ℝ → ℝ} {m : ℕ}
    (hcont : ContinuousOn f (Set.Ici (m : ℝ))) {a b : ℝ} (hma : (m : ℝ) ≤ a) (hab : a ≤ b) :
    IntervalIntegrable f MeasureTheory.volume a b :=
  (hcont.mono fun _ hx ↦ hma.trans (Set.mem_Icc.mp hx).1).intervalIntegrable_of_Icc hab

private lemma unit_interval_integral_le {f : ℝ → ℝ} {m s : ℕ} (hms : m ≤ s)
    (hcont : ContinuousOn f (Set.Ici (m : ℝ))) (hanti : AntitoneOn f (Set.Ici (m : ℝ))) (k : ℕ) :
    ∫ ζ in ((s + k : ℕ) : ℝ)..((s + k + 1 : ℕ) : ℝ), f ζ ≤ f ((s + k : ℕ) : ℝ) := by
  have hmk : (m : ℝ) ≤ ((s + k : ℕ) : ℝ) := by exact_mod_cast le_trans hms (Nat.le_add_right s k)
  have hle : ((s + k : ℕ) : ℝ) ≤ ((s + k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (s + k)
  have hmono := intervalIntegral.integral_mono_on hle
    (intervalIntegrable_Icc_of_le hcont hmk hle) intervalIntegrable_const
    (fun ζ hζ ↦ hanti hmk (hmk.trans hζ.1) hζ.1)
  have hdiff : ((s + k + 1 : ℕ) : ℝ) - ((s + k : ℕ) : ℝ) = 1 := by push_cast; ring
  simpa [intervalIntegral.integral_const, smul_eq_mul, hdiff] using hmono

private lemma le_unit_interval_integral {f : ℝ → ℝ} {m s : ℕ} (hms : m ≤ s)
    (hcont : ContinuousOn f (Set.Ici (m : ℝ))) (hanti : AntitoneOn f (Set.Ici (m : ℝ))) (k : ℕ) :
    f ((s + 1 + k : ℕ) : ℝ) ≤ ∫ ζ in ((s + k : ℕ) : ℝ)..((s + k + 1 : ℕ) : ℝ), f ζ := by
  have hmk : (m : ℝ) ≤ ((s + k : ℕ) : ℝ) := by exact_mod_cast le_trans hms (Nat.le_add_right s k)
  have hle : ((s + k : ℕ) : ℝ) ≤ ((s + k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (s + k)
  have hmk1 : (m : ℝ) ≤ ((s + k + 1 : ℕ) : ℝ) := hmk.trans hle
  have hmono := intervalIntegral.integral_mono_on hle intervalIntegrable_const
    (intervalIntegrable_Icc_of_le hcont hmk hle)
    (fun ζ hζ ↦ hanti (hmk.trans hζ.1) hmk1 hζ.2)
  have hdiff : ((s + k + 1 : ℕ) : ℝ) - ((s + k : ℕ) : ℝ) = 1 := by push_cast; ring
  have hidx : s + 1 + k = s + k + 1 := by omega
  rw [hidx]
  simpa [intervalIntegral.integral_const, smul_eq_mul, hdiff] using hmono

private lemma sum_unit_integrals_eq {f : ℝ → ℝ} {m s : ℕ} (hms : m ≤ s)
    (hcont : ContinuousOn f (Set.Ici (m : ℝ))) (N : ℕ) :
    ∑ k ∈ Finset.range N, ∫ ζ in ((s + k : ℕ) : ℝ)..((s + k + 1 : ℕ) : ℝ), f ζ =
      ∫ ζ in (s : ℝ)..((s + N : ℕ) : ℝ), f ζ := by
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (n := N)
    (a := fun k : ℕ ↦ ((s + k : ℕ) : ℝ)) fun k _ ↦ by
      have hmk : (m : ℝ) ≤ ((s + k : ℕ) : ℝ) := by
        exact_mod_cast le_trans hms (Nat.le_add_right s k)
      have hle : ((s + k : ℕ) : ℝ) ≤ ((s + k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (s + k)
      exact intervalIntegrable_Icc_of_le hcont hmk hle
  simpa [Nat.cast_add, add_assoc] using hadj

private lemma summable_shift_succ {f : ℝ → ℝ} (s : ℕ)
    (hsum : Summable (fun k : ℕ ↦ f ((k + 1 : ℕ) : ℝ))) :
    Summable (fun k : ℕ ↦ f ((s + 1 + k : ℕ) : ℝ)) := by
  have h := (summable_nat_add_iff (f := fun k : ℕ ↦ f ((k + 1 : ℕ) : ℝ)) s).mpr hsum
  refine h.congr fun k ↦ ?_
  have hidx : k + s + 1 = s + 1 + k := by omega
  rw [hidx]

/-- Any continuous, nonnegative, antitone function on `[m, ∞)` whose shifted integer samples
`f (k + 1)` are summable is integrable on `(s, ∞)` for every `s ≥ m`. -/
theorem integrableOn_Ioi_of_antitoneOn_summable {f : ℝ → ℝ} {m s : ℕ} (hms : m ≤ s)
    (hcont : ContinuousOn f (Set.Ici (m : ℝ))) (hnn : ∀ ζ ≥ (m : ℝ), 0 ≤ f ζ)
    (hanti : AntitoneOn f (Set.Ici (m : ℝ)))
    (hsum : Summable (fun k : ℕ ↦ f ((k + 1 : ℕ) : ℝ))) :
    MeasureTheory.IntegrableOn f (Set.Ioi (s : ℝ)) MeasureTheory.volume := by
  have hsum_s := summable_shift_succ s hsum
  let bound : ℝ := f (s : ℝ) + ∑' k : ℕ, f ((s + 1 + k : ℕ) : ℝ)
  have hms_real : (m : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hms
  have hb : Filter.Tendsto (fun N : ℕ ↦ ((s + N : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat s)
    refine h.congr fun N ↦ ?_
    simp [add_comm]
  refine MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded bound (s : ℝ)
    (fun N ↦ ?_) hb (Filter.Eventually.of_forall fun N ↦ ?_)
  · have hle : (s : ℝ) ≤ ((s + N : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right s N
    exact (intervalIntegrable_Icc_of_le hcont hms_real hle).1
  · have hle : (s : ℝ) ≤ ((s + N : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right s N
    have hnorm : ∫ ζ in (s : ℝ)..((s + N : ℕ) : ℝ), ‖f ζ‖ =
        ∫ ζ in (s : ℝ)..((s + N : ℕ) : ℝ), f ζ := by
      refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
      rw [Set.uIcc_of_le hle] at hζ
      exact Real.norm_of_nonneg (hnn ζ (hms_real.trans hζ.1))
    rw [hnorm, ← sum_unit_integrals_eq hms hcont N]
    have hsum_unit :
        (∑ k ∈ Finset.range N, ∫ ζ in ((s + k : ℕ) : ℝ)..((s + k + 1 : ℕ) : ℝ), f ζ) ≤
          ∑ k ∈ Finset.range N, f ((s + k : ℕ) : ℝ) :=
      Finset.sum_le_sum fun k _ ↦ unit_interval_integral_le hms hcont hanti k
    refine hsum_unit.trans ?_
    cases N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      have hfs : 0 ≤ f (s : ℝ) := hnn (s : ℝ) hms_real
      have hts : 0 ≤ ∑' k : ℕ, f ((s + 1 + k : ℕ) : ℝ) :=
        tsum_nonneg fun k ↦ hnn _ (by exact_mod_cast (by omega : m ≤ s + 1 + k))
      exact add_nonneg hfs hts
    | succ N' =>
      rw [Finset.sum_range_succ']
      have htail : (∑ k ∈ Finset.range N', f ((s + (k + 1) : ℕ) : ℝ)) ≤
          ∑' k : ℕ, f ((s + 1 + k : ℕ) : ℝ) := by
        have hcongr : ∑ k ∈ Finset.range N', f ((s + (k + 1) : ℕ) : ℝ) =
            ∑ k ∈ Finset.range N', f ((s + 1 + k : ℕ) : ℝ) :=
          Finset.sum_congr rfl fun k _ ↦ by
            have hidx : s + (k + 1) = s + 1 + k := by omega
            rw [hidx]
        rw [hcongr]
        exact hsum_s.sum_le_tsum (Finset.range N') fun k _ ↦
          hnn _ (by exact_mod_cast (by omega : m ≤ s + 1 + k))
      simp only [add_zero]
      dsimp [bound]
      linarith

/-- Integral test remainder bound: for a continuous, positive, antitone function `f` on `[m, ∞)`
with summable integer samples, the tail sum `∑' k, f (s + 1 + k)` is bounded above by
`∫ ζ in Set.Ioi (s : ℝ), f ζ` for every `s ≥ m`. -/
theorem tsum_le_integral_Ioi_of_antitoneOn {f : ℝ → ℝ} {m s : ℕ} (hms : m ≤ s)
    (hcont : ContinuousOn f (Set.Ici (m : ℝ))) (hpos : ∀ ζ ≥ (m : ℝ), 0 < f ζ)
    (hanti : AntitoneOn f (Set.Ici (m : ℝ)))
    (hsum : Summable (fun k : ℕ ↦ f ((k + 1 : ℕ) : ℝ))) :
    (∑' k : ℕ, f ((s + 1 + k : ℕ) : ℝ)) ≤ ∫ ζ in Set.Ioi (s : ℝ), f ζ := by
  have hnn : ∀ ζ ≥ (m : ℝ), 0 ≤ f ζ := fun ζ hζ ↦ (hpos ζ hζ).le
  have hf_int := integrableOn_Ioi_of_antitoneOn_summable hms hcont hnn hanti hsum
  have hsum_s := summable_shift_succ s hsum
  have hb : Filter.Tendsto (fun N : ℕ ↦ ((s + N : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat s)
    refine h.congr fun N ↦ ?_
    simp [add_comm]
  have hint_tend :
      Filter.Tendsto (fun N : ℕ ↦ ∫ ζ in (s : ℝ)..((s + N : ℕ) : ℝ), f ζ) Filter.atTop
        (nhds (∫ ζ in Set.Ioi (s : ℝ), f ζ)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi (s : ℝ) hf_int hb
  have hsum_tend :
      Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, f ((s + 1 + k : ℕ) : ℝ)) Filter.atTop
        (nhds (∑' k : ℕ, f ((s + 1 + k : ℕ) : ℝ))) :=
    hsum_s.hasSum.tendsto_sum_nat
  refine le_of_tendsto_of_tendsto hsum_tend hint_tend (Filter.Eventually.of_forall fun N ↦ ?_)
  dsimp only
  rw [← sum_unit_integrals_eq hms hcont N]
  exact Finset.sum_le_sum fun k _ ↦ le_unit_interval_integral hms hcont hanti k

/-- Strict integral test remainder bound: when `f` is strictly antitone on `[m, ∞)` in addition
to being continuous, positive, and summable at integers, `∑' k, f (s + 1 + k)` is strictly less
than `∫ ζ in Set.Ioi (s : ℝ), f ζ` for every `s ≥ m`. -/
theorem tsum_lt_integral_Ioi_of_strictAntiOn {f : ℝ → ℝ} {m s : ℕ} (hms : m ≤ s)
    (hcont : ContinuousOn f (Set.Ici (m : ℝ))) (hpos : ∀ ζ ≥ (m : ℝ), 0 < f ζ)
    (hanti : StrictAntiOn f (Set.Ici (m : ℝ)))
    (hsum : Summable (fun k : ℕ ↦ f ((k + 1 : ℕ) : ℝ))) :
    (∑' k : ℕ, f ((s + 1 + k : ℕ) : ℝ)) < ∫ ζ in Set.Ioi (s : ℝ), f ζ := by
  have hanti' : AntitoneOn f (Set.Ici (m : ℝ)) := hanti.antitoneOn
  have hnn : ∀ ζ ≥ (m : ℝ), 0 ≤ f ζ := fun ζ hζ ↦ (hpos ζ hζ).le
  have hms1 : m ≤ s + 1 := Nat.le_succ_of_le hms
  have htail := tsum_le_integral_Ioi_of_antitoneOn hms1 hcont hpos hanti' hsum
  have hfirst : f ((s + 1 : ℕ) : ℝ) < ∫ ζ in (s : ℝ)..((s + 1 : ℕ) : ℝ), f ζ := by
    have hlt : (s : ℝ) < ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self s
    have hms_real : (m : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hms
    have hms1_real : (m : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hms1
    have hIcc : Set.Icc (s : ℝ) ((s + 1 : ℕ) : ℝ) ⊆ Set.Ici (m : ℝ) :=
      fun ζ hζ ↦ hms_real.trans hζ.1
    have hlt_int := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hlt
      continuousOn_const (hcont.mono hIcc)
      (fun ζ hζ ↦ hanti' (hms_real.trans hζ.1.le) hms1_real hζ.2)
      ⟨(s : ℝ), ⟨le_rfl, hlt.le⟩, hanti hms_real hms1_real hlt⟩
    have hdiff : ((s + 1 : ℕ) : ℝ) - (s : ℝ) = 1 := by push_cast; ring
    simpa [intervalIntegral.integral_const, smul_eq_mul, hdiff] using hlt_int
  have hsum_split : (∑' k : ℕ, f ((s + 1 + k : ℕ) : ℝ)) =
      f ((s + 1 : ℕ) : ℝ) + ∑' k : ℕ, f ((s + 1 + 1 + k : ℕ) : ℝ) := by
    rw [(summable_shift_succ s hsum).tsum_eq_zero_add]
    refine congrArg (f ((s + 1 : ℕ) : ℝ) + ·) (tsum_congr fun k ↦ ?_)
    have hidx : s + 1 + (k + 1) = s + 1 + 1 + k := by omega
    rw [hidx]
  have hint_split :
      (∫ ζ in (s : ℝ)..((s + 1 : ℕ) : ℝ), f ζ) + ∫ ζ in Set.Ioi ((s + 1 : ℕ) : ℝ), f ζ =
        ∫ ζ in Set.Ioi (s : ℝ), f ζ :=
    intervalIntegral.integral_interval_add_Ioi
      (integrableOn_Ioi_of_antitoneOn_summable hms hcont hnn hanti' hsum)
      (integrableOn_Ioi_of_antitoneOn_summable hms1 hcont hnn hanti' hsum)
  linarith

end IntegralTest

section RationalTailIntegral

/-- Closed-form value `(2(M - 1) - M(M - 2) log(M / (M - 2))) / (4M(M - 2))` of the improper
integral `∫_{M - 1}^{∞} (z^2 - 1)^(-2) dz` for `M > 2`. -/
noncomputable def errorTailIntegralVal (M : ℝ) : ℝ :=
  (2 * (M - 1) - M * (M - 2) * Real.log (M / (M - 2))) / (4 * M * (M - 2))

/-- Definitional unfolding of `errorTailIntegralVal`. -/
theorem errorTailIntegralVal_def (M : ℝ) :
    errorTailIntegralVal M =
      (2 * (M - 1) - M * (M - 2) * Real.log (M / (M - 2))) / (4 * M * (M - 2)) :=
  rfl

/-- Literal numerator `(M^2 - 2M) log M - M^2 log(M - 2) + (2 log(M - 2) - 2) M + 2` appearing in
the stated error bound formula of the source paper for `M > 2`. -/
noncomputable def paperLiteralErrorNumerator (M : ℝ) : ℝ :=
  (M ^ 2 - 2 * M) * Real.log M - M ^ 2 * Real.log (M - 2) + (2 * Real.log (M - 2) - 2) * M + 2

/-- Definitional unfolding of `paperLiteralErrorNumerator`. -/
theorem paperLiteralErrorNumerator_def (M : ℝ) :
    paperLiteralErrorNumerator M =
      (M ^ 2 - 2 * M) * Real.log M - M ^ 2 * Real.log (M - 2) +
        (2 * Real.log (M - 2) - 2) * M + 2 :=
  rfl

private noncomputable def invSqSubOneSqAntideriv (z : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (-2 * z / (z ^ 2 - 1) + Real.log ((z + 1) / (z - 1)))

private lemma hasDerivAt_invSqSubOneSqAntideriv {z : ℝ} (hz : 1 < z) :
    HasDerivAt invSqSubOneSqAntideriv (1 / (z ^ 2 - 1) ^ 2) z := by
  have hz_sub_pos : 0 < z - 1 := sub_pos.mpr hz
  have hz_add_pos : 0 < z + 1 := by linarith
  have hsq_pos : 0 < z ^ 2 - 1 := by nlinarith
  have hsq_ne : z ^ 2 - 1 ≠ 0 := hsq_pos.ne'
  have hdiv_pos : 0 < (z + 1) / (z - 1) := div_pos hz_add_pos hz_sub_pos
  have hdiv_ne : (z + 1) / (z - 1) ≠ 0 := hdiv_pos.ne'
  have hd_num : HasDerivAt (fun x : ℝ ↦ -2 * x) (-2) z := by
    simpa using (hasDerivAt_id z).const_mul (-2 : ℝ)
  have hd_den : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 1) (2 * z) z := by
    simpa using ((hasDerivAt_pow 2 z).sub_const 1)
  have hd_rat : HasDerivAt (fun x : ℝ ↦ -2 * x / (x ^ 2 - 1))
      ((-2 * (z ^ 2 - 1) - (-2 * z) * (2 * z)) / (z ^ 2 - 1) ^ 2) z :=
    hd_num.div hd_den hsq_ne
  have hd_quot : HasDerivAt (fun x : ℝ ↦ (x + 1) / (x - 1))
      ((1 * (z - 1) - (z + 1) * 1) / (z - 1) ^ 2) z :=
    ((hasDerivAt_id z).add_const 1).div ((hasDerivAt_id z).sub_const 1) hz_sub_pos.ne'
  have hd_log : HasDerivAt (fun x : ℝ ↦ Real.log ((x + 1) / (x - 1)))
      (((1 * (z - 1) - (z + 1) * 1) / (z - 1) ^ 2) / ((z + 1) / (z - 1))) z :=
    hd_quot.log hdiv_ne
  have hd_sum := (hd_rat.add hd_log).const_mul (1 / 4 : ℝ)
  refine hd_sum.congr_deriv ?_
  field_simp
  ring

private lemma tendsto_invSqSubOneSqAntideriv_atTop :
    Filter.Tendsto invSqSubOneSqAntideriv Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun z : ℝ ↦ z⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_zero
  have hrat_lim :
      Filter.Tendsto (fun z : ℝ ↦ (-2 * z⁻¹) / (1 - (z⁻¹) ^ 2)) Filter.atTop (nhds 0) := by
    have hnum : Filter.Tendsto (fun z : ℝ ↦ -2 * z⁻¹) Filter.atTop (nhds (-2 * 0)) :=
      hinv.const_mul (-2)
    have hden : Filter.Tendsto (fun z : ℝ ↦ 1 - (z⁻¹) ^ 2) Filter.atTop (nhds (1 - 0 ^ 2)) :=
      tendsto_const_nhds.sub (hinv.pow 2)
    have hdiv := hnum.div hden (by norm_num)
    simpa [Pi.div_def] using hdiv
  have hrat : Filter.Tendsto (fun z : ℝ ↦ -2 * z / (z ^ 2 - 1)) Filter.atTop (nhds 0) := by
    refine hrat_lim.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with z hz
    have hz_ne : z ≠ 0 := by linarith
    have hsq_ne : z ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp
  have hquot_lim :
      Filter.Tendsto (fun z : ℝ ↦ (1 + z⁻¹) / (1 - z⁻¹)) Filter.atTop (nhds 1) := by
    have hnum : Filter.Tendsto (fun z : ℝ ↦ 1 + z⁻¹) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add hinv
    have hden : Filter.Tendsto (fun z : ℝ ↦ 1 - z⁻¹) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    have hdiv := hnum.div hden (by norm_num)
    simpa [Pi.div_def] using hdiv
  have hquot : Filter.Tendsto (fun z : ℝ ↦ (z + 1) / (z - 1)) Filter.atTop (nhds 1) := by
    refine hquot_lim.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with z hz
    have hz_ne : z ≠ 0 := by linarith
    have hsub_ne : z - 1 ≠ 0 := by linarith
    field_simp
  have hlog : Filter.Tendsto (fun z : ℝ ↦ Real.log ((z + 1) / (z - 1))) Filter.atTop (nhds 0) := by
    simpa using hquot.log (by norm_num)
  have hcomb : Filter.Tendsto invSqSubOneSqAntideriv Filter.atTop
      (nhds ((1 / 4 : ℝ) * (0 + 0))) :=
    (hrat.add hlog).const_mul (1 / 4 : ℝ)
  simpa using hcomb

private lemma neg_invSqSubOneSqAntideriv_sub_one {M : ℝ} (hM : 2 < M) :
    -invSqSubOneSqAntideriv (M - 1) = errorTailIntegralVal M := by
  have hM_ne : M ≠ 0 := by linarith
  have hM2_ne : M - 2 ≠ 0 := by linarith
  rw [invSqSubOneSqAntideriv, errorTailIntegralVal_def,
    show (M - 1) + 1 = M by ring, show (M - 1) - 1 = M - 2 by ring,
    show (M - 1) ^ 2 - 1 = M * (M - 2) by ring]
  field_simp
  ring

/-- For every `a > 1`, the rational tail `z ↦ 1 / (z ^ 2 - 1) ^ 2` is integrable on `(a, ∞)`. -/
theorem integrableOn_inv_sq_sub_one_sq {a : ℝ} (ha : 1 < a) :
    MeasureTheory.IntegrableOn (fun z : ℝ ↦ 1 / (z ^ 2 - 1) ^ 2) (Set.Ioi a)
      MeasureTheory.volume :=
  MeasureTheory.integrableOn_Ioi_deriv_of_nonneg'
    (fun z hz ↦ hasDerivAt_invSqSubOneSqAntideriv (ha.trans_le hz))
    (fun z _ ↦ by positivity)
    tendsto_invSqSubOneSqAntideriv_atTop

/-- Exact closed-form evaluation of the improper integral
`∫ z in Set.Ioi (M - 1), 1 / (z ^ 2 - 1) ^ 2` for every real `M > 2`. -/
theorem integral_Ioi_inv_sq_sub_one_sq {M : ℝ} (hM : 2 < M) :
    (∫ z in Set.Ioi (M - 1), 1 / (z ^ 2 - 1) ^ 2) = errorTailIntegralVal M := by
  have ha : 1 < M - 1 := by linarith
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
    (a := M - 1) (l := 0)
    (fun z hz ↦ hasDerivAt_invSqSubOneSqAntideriv (ha.trans_le hz))
    (fun z _ ↦ by positivity)
    tendsto_invSqSubOneSqAntideriv_atTop
  rw [hftc, zero_sub, neg_invSqSubOneSqAntideriv_sub_one hM]

/-- For every real `M > 2`, the exact tail integral value `errorTailIntegralVal M` is strictly
positive. -/
theorem errorTailIntegralVal_pos {M : ℝ} (hM : 2 < M) : 0 < errorTailIntegralVal M := by
  have ha : 1 < M - 1 := by linarith
  have hderiv : ∀ z ∈ Set.Ici (M - 1),
      HasDerivAt invSqSubOneSqAntideriv (1 / (z ^ 2 - 1) ^ 2) z :=
    fun z hz ↦ hasDerivAt_invSqSubOneSqAntideriv (ha.trans_le hz)
  have hcont : ContinuousOn invSqSubOneSqAntideriv (Set.Ici (M - 1)) :=
    fun z hz ↦ (hderiv z hz).continuousAt.continuousWithinAt
  have hstrict : StrictMonoOn invSqSubOneSqAntideriv (Set.Ici (M - 1)) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (M - 1))
      (f' := fun z : ℝ ↦ 1 / (z ^ 2 - 1) ^ 2) hcont
      (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    · rw [interior_Ici] at hz
      exact (hderiv z hz.le).hasDerivWithinAt
    · rw [interior_Ici] at hz
      have hz1 : 1 < z := ha.trans hz
      have hsq : 0 < z ^ 2 - 1 := by nlinarith
      positivity
  have hlt : invSqSubOneSqAntideriv (M - 1) < invSqSubOneSqAntideriv M :=
    hstrict Set.self_mem_Ici (by simp only [Set.mem_Ici]; linarith) (by linarith)
  have hle0 : invSqSubOneSqAntideriv M ≤ 0 := by
    refine ge_of_tendsto tendsto_invSqSubOneSqAntideriv_atTop ?_
    filter_upwards [Filter.eventually_ge_atTop M] with z hz
    exact hstrict.monotoneOn (by simp only [Set.mem_Ici]; linarith)
      (by simp only [Set.mem_Ici]; linarith) hz
  have hneg : invSqSubOneSqAntideriv (M - 1) < 0 := hlt.trans_le hle0
  rw [← neg_invSqSubOneSqAntideriv_sub_one hM]
  linarith

/-- For every `M > 2`, the literal numerator `paperLiteralErrorNumerator M` is `-4 * M * (M - 2)`
times `errorTailIntegralVal M`. -/
theorem paperLiteralErrorNumerator_eq_neg {M : ℝ} (hM : 2 < M) :
    paperLiteralErrorNumerator M = -4 * M * (M - 2) * errorTailIntegralVal M := by
  have hM_pos : 0 < M := by linarith
  have hM2_pos : 0 < M - 2 := by linarith
  rw [paperLiteralErrorNumerator_def, errorTailIntegralVal_def,
    Real.log_div hM_pos.ne' hM2_pos.ne']
  field_simp
  ring

/-- For every `M > 2`, the literal numerator `paperLiteralErrorNumerator M` is strictly negative. -/
theorem paperLiteralErrorNumerator_neg {M : ℝ} (hM : 2 < M) :
    paperLiteralErrorNumerator M < 0 := by
  rw [paperLiteralErrorNumerator_eq_neg hM]
  have hpos : 0 < 4 * M * (M - 2) * errorTailIntegralVal M := by
    have h1 : 0 < M := by linarith
    have h2 : 0 < M - 2 := by linarith
    have h3 : 0 < errorTailIntegralVal M := errorTailIntegralVal_pos hM
    positivity
  linarith

/-- For every integer `M ≥ 2`, the shifted tail series `∑ j, 1 / ((M + j)^2 - 1)^2` is
summable. -/
theorem summable_inv_sq_sub_one_sq {M : ℕ} (hM : 2 ≤ M) :
    Summable (fun j : ℕ ↦ 1 / (((M + j : ℕ) : ℝ) ^ 2 - 1) ^ 2) := by
  have hp : Summable (fun j : ℕ ↦ 1 / ((j + 1 : ℕ) : ℝ) ^ 2) := by
    have h2 := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ))
    exact ((summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 1).mpr h2).congr
      fun j ↦ by simp
  refine hp.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_)
  have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
  have hx_ge : ((2 + j : ℕ) : ℝ) ≤ ((M + j : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hM j
  have hden_le : ((j + 1 : ℕ) : ℝ) ≤ ((M + j : ℕ) : ℝ) ^ 2 - 1 := by
    push_cast at hx_ge ⊢
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    nlinarith
  have hsq_le : ((j + 1 : ℕ) : ℝ) ^ 2 ≤ (((M + j : ℕ) : ℝ) ^ 2 - 1) ^ 2 := by
    have hsq := pow_le_pow_left₀ hj1_pos.le hden_le 2
    simpa using hsq
  exact one_div_le_one_div_of_le (by positivity) hsq_le

/-- Strict integral-test upper bound for the `(m^2 - 1)^(-2)` tail series: for every integer
`M > 2`, `∑' j, 1 / ((M + j)^2 - 1)^2 < errorTailIntegralVal M`. -/
theorem tsum_inv_sq_sub_one_sq_lt {M : ℕ} (hM : 2 < M) :
    (∑' j : ℕ, 1 / (((M + j : ℕ) : ℝ) ^ 2 - 1) ^ 2) < errorTailIntegralVal (M : ℝ) := by
  let f : ℝ → ℝ := fun z ↦ 1 / (z ^ 2 - 1) ^ 2
  have hms : 2 ≤ M - 1 := by omega
  have hcont : ContinuousOn f (Set.Ici (2 : ℝ)) := by
    refine ContinuousOn.div continuousOn_const
      (((continuousOn_id.pow 2).sub continuousOn_const).pow 2) fun z hz ↦ ?_
    have hz2 : (2 : ℝ) ≤ z := hz
    have hsq : z ^ 2 - 1 ≠ 0 := by nlinarith
    exact pow_ne_zero 2 hsq
  have hpos : ∀ ζ ≥ (2 : ℝ), 0 < f ζ := fun ζ hζ ↦ by
    dsimp [f]
    have hsq : 0 < ζ ^ 2 - 1 := by nlinarith
    positivity
  have hanti : StrictAntiOn f (Set.Ici (2 : ℝ)) := by
    intro x hx y hy hxy
    dsimp [f]
    have hx2 : (2 : ℝ) ≤ x := hx
    have hx_pos : 0 < x ^ 2 - 1 := by nlinarith
    have hsq_lt : x ^ 2 - 1 < y ^ 2 - 1 := by nlinarith
    have hpow_lt : (x ^ 2 - 1) ^ 2 < (y ^ 2 - 1) ^ 2 := by nlinarith
    exact one_div_lt_one_div_of_lt (pow_pos hx_pos 2) hpow_lt
  have hsum : Summable (fun k : ℕ ↦ f ((k + 1 : ℕ) : ℝ)) := by
    have h2 := summable_inv_sq_sub_one_sq (M := 2) (le_refl 2)
    refine (summable_nat_add_iff (f := fun k : ℕ ↦ f ((k + 1 : ℕ) : ℝ)) 1).mp ?_
    refine h2.congr fun k ↦ ?_
    dsimp [f]
    have hidx : 2 + k = k + 1 + 1 := by omega
    rw [hidx]
  have hlt := tsum_lt_integral_Ioi_of_strictAntiOn hms hcont hpos hanti hsum
  have hsum_eq : (∑' j : ℕ, 1 / (((M + j : ℕ) : ℝ) ^ 2 - 1) ^ 2) =
      ∑' j : ℕ, f (((M - 1 + 1 + j : ℕ) : ℝ)) := by
    refine tsum_congr fun j ↦ ?_
    dsimp [f]
    have hidx : M - 1 + 1 + j = M + j := by omega
    rw [hidx]
  have hint_eq : (∫ ζ in Set.Ioi (((M - 1 : ℕ) : ℝ)), f ζ) = errorTailIntegralVal (M : ℝ) := by
    have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
    rw [hcast]
    exact integral_Ioi_inv_sq_sub_one_sq (by exact_mod_cast hM)
  rw [hsum_eq, ← hint_eq]
  exact hlt

end RationalTailIntegral

section DyadicCosineDecay

/-- Dyadic cosine change-of-variables point `(2 cos δ + 2(2s - 1)) / 2^k` mapping `[0, π]` into
the `s`-th dyadic subinterval of `[0, 2]` at resolution `k`. -/
noncomputable def dyadicCosPoint (k s : ℕ) (δ : ℝ) : ℝ :=
  (2 * Real.cos δ + 2 * (2 * (s : ℝ) - 1)) / (2 : ℝ) ^ k

/-- Definitional unfolding of `dyadicCosPoint`. -/
theorem dyadicCosPoint_def (k s : ℕ) (δ : ℝ) :
    dyadicCosPoint k s δ = (2 * Real.cos δ + 2 * (2 * (s : ℝ) - 1)) / (2 : ℝ) ^ k :=
  rfl

/-- For `1 ≤ k` and `1 ≤ s ≤ 2 ^ (k - 1)`, `dyadicCosPoint k s δ` lies in `[0, 2]` for every
`δ : ℝ`. -/
theorem dyadicCosPoint_mem_Icc {k s : ℕ} (hk : 1 ≤ k) (hs1 : 1 ≤ s)
    (hs2 : s ≤ 2 ^ (k - 1)) (δ : ℝ) : dyadicCosPoint k s δ ∈ Set.Icc 0 2 := by
  rw [dyadicCosPoint_def]
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2k_eq : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq, pow_succ']
  have hs1_r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
  have hs2_r : (s : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by exact_mod_cast hs2
  have hcos_lo : -1 ≤ Real.cos δ := Real.neg_one_le_cos δ
  have hcos_hi : Real.cos δ ≤ 1 := Real.cos_le_one δ
  refine ⟨div_nonneg (by linarith) h2k_pos.le, (div_le_iff₀ h2k_pos).mpr ?_⟩
  linarith

private lemma hasDerivAt_dyadicCosPoint (k s : ℕ) (δ : ℝ) :
    HasDerivAt (dyadicCosPoint k s) (-2 * Real.sin δ / (2 : ℝ) ^ k) δ := by
  have hfun : dyadicCosPoint k s =
      fun t ↦ (2 * Real.cos t + 2 * (2 * (s : ℝ) - 1)) / (2 : ℝ) ^ k :=
    funext (dyadicCosPoint_def k s)
  rw [hfun]
  have hd : HasDerivAt (fun t ↦ (2 * Real.cos t + 2 * (2 * (s : ℝ) - 1)) / (2 : ℝ) ^ k)
      (2 * (-Real.sin δ) / (2 : ℝ) ^ k) δ :=
    (((Real.hasDerivAt_cos δ).const_mul 2).add_const (2 * (2 * (s : ℝ) - 1))).div_const
      ((2 : ℝ) ^ k)
  refine hd.congr_deriv ?_
  ring

private lemma hasDerivAt_comp_dyadicCosPoint {k s : ℕ} (hk : 1 ≤ k) (hs1 : 1 ≤ s)
    (hs2 : s ≤ 2 ^ (k - 1)) {g g' : ℝ → ℝ}
    (hg : ∀ x ∈ Set.Icc (0 : ℝ) 2, HasDerivWithinAt g (g' x) (Set.Icc 0 2) x) (δ : ℝ) :
    HasDerivAt (fun t ↦ g (dyadicCosPoint k s t))
      (g' (dyadicCosPoint k s δ) * (-2 * Real.sin δ / (2 : ℝ) ^ k)) δ :=
  (hg _ (dyadicCosPoint_mem_Icc hk hs1 hs2 δ)).comp_hasDerivAt δ
    (hasDerivAt_dyadicCosPoint k s δ)
    (Filter.Eventually.of_forall fun t ↦ dyadicCosPoint_mem_Icc hk hs1 hs2 t)

private lemma continuousOn_comp_dyadicCosPoint {k s : ℕ} (hk : 1 ≤ k) (hs1 : 1 ≤ s)
    (hs2 : s ≤ 2 ^ (k - 1)) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 2)) :
    ContinuousOn (fun δ ↦ g (dyadicCosPoint k s δ)) (Set.Icc 0 Real.pi) :=
  hg.comp (continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_dyadicCosPoint k s x).continuousAt).continuousOn
    fun δ _ ↦ dyadicCosPoint_mem_Icc hk hs1 hs2 δ

private lemma intervalIntegrable_comp_dyadicCosPoint_mul {k s : ℕ} (hk : 1 ≤ k) (hs1 : 1 ≤ s)
    (hs2 : s ≤ 2 ^ (k - 1)) {g φ : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 2))
    (hφ : Continuous φ) :
    IntervalIntegrable (fun δ ↦ g (dyadicCosPoint k s δ) * φ δ) MeasureTheory.volume 0 Real.pi :=
  ((continuousOn_comp_dyadicCosPoint hk hs1 hs2 hg).mul hφ.continuousOn).intervalIntegrable_of_Icc
    Real.pi_pos.le

private lemma hasDerivWithinAt_derivWithin_Icc {Y : ℝ → ℝ}
    (hY : ContDiffOn ℝ 2 Y (Set.Icc 0 2)) :
    ∀ x ∈ Set.Icc (0 : ℝ) 2, HasDerivWithinAt Y (derivWithin Y (Set.Icc 0 2) x) (Set.Icc 0 2) x :=
  fun x hx ↦ (hY.differentiableOn (by norm_num) x hx).hasDerivWithinAt

private lemma hasDerivWithinAt_iteratedDerivWithin_two_Icc {Y : ℝ → ℝ}
    (hY : ContDiffOn ℝ 2 Y (Set.Icc 0 2)) :
    ∀ x ∈ Set.Icc (0 : ℝ) 2,
      HasDerivWithinAt (derivWithin Y (Set.Icc 0 2))
        (iteratedDerivWithin 2 Y (Set.Icc 0 2) x) (Set.Icc 0 2) x := by
  have huniq : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 2) := uniqueDiffOn_Icc (by norm_num)
  have hdiff1 : DifferentiableOn ℝ (iteratedDerivWithin 1 Y (Set.Icc 0 2)) (Set.Icc 0 2) :=
    hY.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) huniq
  intro x hx
  have hd := (hdiff1 x hx).hasDerivWithinAt
  rw [iteratedDerivWithin_one] at hd
  have heq : derivWithin (derivWithin Y (Set.Icc 0 2)) (Set.Icc 0 2) x =
      iteratedDerivWithin 2 Y (Set.Icc 0 2) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
  rwa [heq] at hd

private lemma integral_comp_dyadicCosPoint_mul_cos_eq_sin {k s n : ℕ} (hk : 1 ≤ k)
    (hs1 : 1 ≤ s) (hs2 : s ≤ 2 ^ (k - 1)) (hn : 1 ≤ n) {g g' : ℝ → ℝ}
    (hg : ∀ x ∈ Set.Icc (0 : ℝ) 2, HasDerivWithinAt g (g' x) (Set.Icc 0 2) x)
    (hg'_cont : ContinuousOn g' (Set.Icc 0 2)) :
    ∫ δ in (0 : ℝ)..Real.pi, g (dyadicCosPoint k s δ) * Real.cos ((n : ℝ) * δ) =
      (1 / ((2 : ℝ) ^ k * (n : ℝ))) *
        ∫ δ in (0 : ℝ)..Real.pi,
          g' (dyadicCosPoint k s δ) * (2 * Real.sin ((n : ℝ) * δ) * Real.sin δ) := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  let u : ℝ → ℝ := fun δ ↦ g (dyadicCosPoint k s δ)
  let u' : ℝ → ℝ := fun δ ↦ g' (dyadicCosPoint k s δ) * (-2 * Real.sin δ / (2 : ℝ) ^ k)
  let v : ℝ → ℝ := fun δ ↦ Real.sin ((n : ℝ) * δ) / (n : ℝ)
  let v' : ℝ → ℝ := fun δ ↦ Real.cos ((n : ℝ) * δ)
  have hu : ∀ δ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt u (u' δ) δ :=
    fun δ _ ↦ hasDerivAt_comp_dyadicCosPoint hk hs1 hs2 hg δ
  have hv : ∀ δ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt v (v' δ) δ := by
    intro δ _
    have hmul : HasDerivAt (fun t ↦ (n : ℝ) * t) (n : ℝ) δ := by
      simpa using (hasDerivAt_id δ).const_mul (n : ℝ)
    have hsin := (Real.hasDerivAt_sin ((n : ℝ) * δ)).comp δ hmul
    refine (hsin.div_const (n : ℝ)).congr_deriv ?_
    dsimp [v']
    field_simp
  have hu'_int : IntervalIntegrable u' MeasureTheory.volume 0 Real.pi := by
    have hfun : u' = fun δ ↦ g' (dyadicCosPoint k s δ) * (-2 * Real.sin δ / (2 : ℝ) ^ k) := rfl
    rw [hfun]
    exact intervalIntegrable_comp_dyadicCosPoint_mul hk hs1 hs2 hg'_cont
      (((Real.continuous_sin.const_mul (-2)).div_const _))
  have hv'_int : IntervalIntegrable v' MeasureTheory.volume 0 Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
  have hv0 : v 0 = 0 := by simp [v]
  have hvpi : v Real.pi = 0 := by
    dsimp [v]
    rw [Real.sin_nat_mul_pi n, zero_div]
  change ∫ δ in (0 : ℝ)..Real.pi, u δ * v' δ = _
  rw [hibp, hvpi, hv0, mul_zero, mul_zero, sub_self, zero_sub]
  have hneg :
      (fun δ ↦ -(u' δ * v δ)) =
        fun δ ↦ (1 / ((2 : ℝ) ^ k * (n : ℝ))) *
          (g' (dyadicCosPoint k s δ) * (2 * Real.sin ((n : ℝ) * δ) * Real.sin δ)) := by
    ext δ
    dsimp [u', v]
    ring
  rw [← intervalIntegral.integral_neg, hneg, intervalIntegral.integral_const_mul]

/-- First integration-by-parts identity for the `m`-th cosine integral (`1 ≤ m`) of `Y` composed
with `dyadicCosPoint k s` on `[0, π]`. -/
theorem integral_dyadicCosPoint_mul_cos_eq {k s m : ℕ} (hk : 1 ≤ k) (hs1 : 1 ≤ s)
    (hs2 : s ≤ 2 ^ (k - 1)) (hm : 1 ≤ m) {Y : ℝ → ℝ} (hY : ContDiffOn ℝ 2 Y (Set.Icc 0 2)) :
    ∫ δ in (0 : ℝ)..Real.pi, Y (dyadicCosPoint k s δ) * Real.cos ((m : ℝ) * δ) =
      (1 / ((2 : ℝ) ^ k * (m : ℝ))) *
        ((∫ δ in (0 : ℝ)..Real.pi,
            derivWithin Y (Set.Icc 0 2) (dyadicCosPoint k s δ) * Real.cos (((m : ℝ) - 1) * δ)) -
          ∫ δ in (0 : ℝ)..Real.pi,
            derivWithin Y (Set.Icc 0 2) (dyadicCosPoint k s δ) * Real.cos (((m : ℝ) + 1) * δ)) := by
  have huniq : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 2) := uniqueDiffOn_Icc (by norm_num)
  have hY'_cont : ContinuousOn (derivWithin Y (Set.Icc 0 2)) (Set.Icc 0 2) := by
    rw [← iteratedDerivWithin_one]
    exact hY.continuousOn_iteratedDerivWithin (m := 1) (by norm_num) huniq
  rw [integral_comp_dyadicCosPoint_mul_cos_eq_sin hk hs1 hs2 hm
    (hasDerivWithinAt_derivWithin_Icc hY) hY'_cont]
  have htrig :
      (fun δ ↦ derivWithin Y (Set.Icc 0 2) (dyadicCosPoint k s δ) *
          (2 * Real.sin ((m : ℝ) * δ) * Real.sin δ)) =
        fun δ ↦ derivWithin Y (Set.Icc 0 2) (dyadicCosPoint k s δ) * Real.cos (((m : ℝ) - 1) * δ) -
          derivWithin Y (Set.Icc 0 2) (dyadicCosPoint k s δ) * Real.cos (((m : ℝ) + 1) * δ) := by
    ext δ
    have hcos : Real.cos (((m : ℝ) - 1) * δ) - Real.cos (((m : ℝ) + 1) * δ) =
        2 * Real.sin ((m : ℝ) * δ) * Real.sin δ := by
      rw [sub_mul, add_mul, one_mul, Real.cos_sub, Real.cos_add]
      ring
    rw [← hcos]
    ring
  rw [htrig, intervalIntegral.integral_sub]
  · exact intervalIntegrable_comp_dyadicCosPoint_mul hk hs1 hs2 hY'_cont
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  · exact intervalIntegrable_comp_dyadicCosPoint_mul hk hs1 hs2 hY'_cont
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))

/-- First-derivative bound at `m = 1` for the cosine integral of `Y` composed with
`dyadicCosPoint k s` on `[0, π]`. -/
theorem abs_integral_dyadicCosPoint_mul_cos_one_le {k s : ℕ} (hk : 1 ≤ k) (hs1 : 1 ≤ s)
    (hs2 : s ≤ 2 ^ (k - 1)) {Y : ℝ → ℝ} {M₁ : ℝ} (hY : ContDiffOn ℝ 2 Y (Set.Icc 0 2))
    (hM₁ : ∀ ζ ∈ Set.Icc 0 2, |derivWithin Y (Set.Icc 0 2) ζ| ≤ M₁) :
    |∫ δ in (0 : ℝ)..Real.pi, Y (dyadicCosPoint k s δ) * Real.cos δ| ≤
      2 * M₁ * Real.pi / (2 : ℝ) ^ k := by
  have heq := integral_dyadicCosPoint_mul_cos_eq hk hs1 hs2 (le_refl 1) hY
  have h1 : (fun δ ↦ Y (dyadicCosPoint k s δ) * Real.cos δ) =
      fun δ ↦ Y (dyadicCosPoint k s δ) * Real.cos (((1 : ℕ) : ℝ) * δ) := by
    ext δ
    simp
  rw [h1, heq, Nat.cast_one, mul_one]
  have hbound : ∀ r : ℝ,
      |∫ δ in (0 : ℝ)..Real.pi,
        derivWithin Y (Set.Icc 0 2) (dyadicCosPoint k s δ) * Real.cos (r * δ)| ≤ M₁ * Real.pi := by
    intro r
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := Real.pi)
      (C := M₁) (f := fun δ ↦
        derivWithin Y (Set.Icc 0 2) (dyadicCosPoint k s δ) * Real.cos (r * δ))
      (fun δ _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have hY' : |derivWithin Y (Set.Icc 0 2) (dyadicCosPoint k s δ)| ≤ M₁ :=
          hM₁ _ (dyadicCosPoint_mem_Icc hk hs1 hs2 δ)
        have hcos : |Real.cos (r * δ)| ≤ 1 := Real.abs_cos_le_one (r * δ)
        have hM1_nn : 0 ≤ M₁ := (abs_nonneg _).trans hY'
        simpa [mul_one] using mul_le_mul hY' hcos (abs_nonneg _) hM1_nn)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg Real.pi_pos.le] at hnorm
    exact hnorm
  have hI1 := hbound ((1 : ℝ) - 1)
  have hI2 := hbound ((1 : ℝ) + 1)
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [abs_mul, abs_of_pos (one_div_pos.mpr h2k_pos)]
  have hdiff :
      |(∫ δ in (0 : ℝ)..Real.pi,
          derivWithin Y (Set.Icc 0 2) (dyadicCosPoint k s δ) * Real.cos (((1 : ℝ) - 1) * δ)) -
        ∫ δ in (0 : ℝ)..Real.pi,
          derivWithin Y (Set.Icc 0 2) (dyadicCosPoint k s δ) * Real.cos (((1 : ℝ) + 1) * δ)| ≤
        2 * M₁ * Real.pi :=
    (abs_sub _ _).trans (by linarith)
  calc
    1 / (2 : ℝ) ^ k *
        |(∫ δ in (0 : ℝ)..Real.pi,
            derivWithin Y (Set.Icc 0 2) (dyadicCosPoint k s δ) * Real.cos (((1 : ℝ) - 1) * δ)) -
          ∫ δ in (0 : ℝ)..Real.pi,
            derivWithin Y (Set.Icc 0 2) (dyadicCosPoint k s δ) * Real.cos (((1 : ℝ) + 1) * δ)|
      ≤ 1 / (2 : ℝ) ^ k * (2 * M₁ * Real.pi) :=
        mul_le_mul_of_nonneg_left hdiff (one_div_nonneg.mpr h2k_pos.le)
    _ = 2 * M₁ * Real.pi / (2 : ℝ) ^ k := by ring

private lemma abs_integral_derivWithin_dyadicCosPoint_mul_cos_le {k s n : ℕ}
    (hk : 1 ≤ k) (hs1 : 1 ≤ s) (hs2 : s ≤ 2 ^ (k - 1)) (hn : 1 ≤ n)
    {Y : ℝ → ℝ} {H : ℝ} (hY : ContDiffOn ℝ 2 Y (Set.Icc 0 2))
    (hH : ∀ ζ ∈ Set.Icc 0 2, |iteratedDerivWithin 2 Y (Set.Icc 0 2) ζ| ≤ H) :
    |∫ δ in (0 : ℝ)..Real.pi,
      derivWithin Y (Set.Icc 0 2) (dyadicCosPoint k s δ) * Real.cos ((n : ℝ) * δ)| ≤
      2 * H * Real.pi / ((2 : ℝ) ^ k * (n : ℝ)) := by
  have huniq : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 2) := uniqueDiffOn_Icc (by norm_num)
  have hY''_cont : ContinuousOn (iteratedDerivWithin 2 Y (Set.Icc 0 2)) (Set.Icc 0 2) :=
    hY.continuousOn_iteratedDerivWithin (m := 2) le_rfl huniq
  rw [integral_comp_dyadicCosPoint_mul_cos_eq_sin hk hs1 hs2 hn
    (hasDerivWithinAt_iteratedDerivWithin_two_Icc hY) hY''_cont]
  have hbound :
      |∫ δ in (0 : ℝ)..Real.pi,
        iteratedDerivWithin 2 Y (Set.Icc 0 2) (dyadicCosPoint k s δ) *
          (2 * Real.sin ((n : ℝ) * δ) * Real.sin δ)| ≤ 2 * H * Real.pi := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := Real.pi)
      (C := 2 * H) (f := fun δ ↦
        iteratedDerivWithin 2 Y (Set.Icc 0 2) (dyadicCosPoint k s δ) *
          (2 * Real.sin ((n : ℝ) * δ) * Real.sin δ))
      (fun δ _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have hY'' : |iteratedDerivWithin 2 Y (Set.Icc 0 2) (dyadicCosPoint k s δ)| ≤ H :=
          hH _ (dyadicCosPoint_mem_Icc hk hs1 hs2 δ)
        have hH_nn : 0 ≤ H := (abs_nonneg _).trans hY''
        have hsin1 : |Real.sin ((n : ℝ) * δ)| ≤ 1 := Real.abs_sin_le_one _
        have hsin2 : |Real.sin δ| ≤ 1 := Real.abs_sin_le_one _
        have htrig : |2 * Real.sin ((n : ℝ) * δ) * Real.sin δ| ≤ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          nlinarith [abs_nonneg (Real.sin ((n : ℝ) * δ)), abs_nonneg (Real.sin δ)]
        calc
          |iteratedDerivWithin 2 Y (Set.Icc 0 2) (dyadicCosPoint k s δ)| *
              |2 * Real.sin ((n : ℝ) * δ) * Real.sin δ|
            ≤ H * 2 := mul_le_mul hY'' htrig (abs_nonneg _) hH_nn
          _ = 2 * H := mul_comm H 2)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg Real.pi_pos.le] at hnorm
    linarith
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ k * (n : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hden_pos)]
  calc
    1 / ((2 : ℝ) ^ k * (n : ℝ)) *
        |∫ δ in (0 : ℝ)..Real.pi,
          iteratedDerivWithin 2 Y (Set.Icc 0 2) (dyadicCosPoint k s δ) *
            (2 * Real.sin ((n : ℝ) * δ) * Real.sin δ)|
      ≤ 1 / ((2 : ℝ) ^ k * (n : ℝ)) * (2 * H * Real.pi) :=
        mul_le_mul_of_nonneg_left hbound (one_div_nonneg.mpr hden_pos.le)
    _ = 2 * H * Real.pi / ((2 : ℝ) ^ k * (n : ℝ)) := by ring

/-- Second integration-by-parts decay bound (`2 ≤ m`) for the `m`-th cosine integral of `Y`
composed with `dyadicCosPoint k s` on `[0, π]`. -/
theorem abs_integral_dyadicCosPoint_mul_cos_le {k s m : ℕ} (hk : 1 ≤ k) (hs1 : 1 ≤ s)
    (hs2 : s ≤ 2 ^ (k - 1)) (hm : 2 ≤ m) {Y : ℝ → ℝ} {H : ℝ}
    (hY : ContDiffOn ℝ 2 Y (Set.Icc 0 2))
    (hH : ∀ ζ ∈ Set.Icc 0 2, |iteratedDerivWithin 2 Y (Set.Icc 0 2) ζ| ≤ H) :
    |∫ δ in (0 : ℝ)..Real.pi, Y (dyadicCosPoint k s δ) * Real.cos ((m : ℝ) * δ)| ≤
      4 * H * Real.pi / ((2 : ℝ) ^ (2 * k) * ((m : ℝ) ^ 2 - 1)) := by
  have hm1 : 1 ≤ m := le_trans (by decide : 1 ≤ 2) hm
  rw [integral_dyadicCosPoint_mul_cos_eq hk hs1 hs2 hm1 hY]
  have hI1_raw := abs_integral_derivWithin_dyadicCosPoint_mul_cos_le hk hs1 hs2
    (n := m - 1) (by omega) hY hH
  have hI1 :
      |∫ δ in (0 : ℝ)..Real.pi,
          derivWithin Y (Set.Icc 0 2) (dyadicCosPoint k s δ) * Real.cos (((m : ℝ) - 1) * δ)| ≤
        2 * H * Real.pi / ((2 : ℝ) ^ k * ((m : ℝ) - 1)) := by
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hm1, Nat.cast_one]
    simpa [hcast] using hI1_raw
  have hI2_raw := abs_integral_derivWithin_dyadicCosPoint_mul_cos_le hk hs1 hs2
    (n := m + 1) (by omega) hY hH
  have hI2 :
      |∫ δ in (0 : ℝ)..Real.pi,
          derivWithin Y (Set.Icc 0 2) (dyadicCosPoint k s δ) * Real.cos (((m : ℝ) + 1) * δ)| ≤
        2 * H * Real.pi / ((2 : ℝ) ^ k * ((m : ℝ) + 1)) := by
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    simpa [hcast] using hI2_raw
  have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm_sub_ne : (m : ℝ) - 1 ≠ 0 := by linarith
  have hm_add_ne : (m : ℝ) + 1 ≠ 0 := by linarith
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ k * (m : ℝ) := by positivity
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hden_pos)]
  have hdiff :
      |(∫ δ in (0 : ℝ)..Real.pi,
          derivWithin Y (Set.Icc 0 2) (dyadicCosPoint k s δ) * Real.cos (((m : ℝ) - 1) * δ)) -
        ∫ δ in (0 : ℝ)..Real.pi,
          derivWithin Y (Set.Icc 0 2) (dyadicCosPoint k s δ) * Real.cos (((m : ℝ) + 1) * δ)| ≤
        2 * H * Real.pi / ((2 : ℝ) ^ k * ((m : ℝ) - 1)) +
          2 * H * Real.pi / ((2 : ℝ) ^ k * ((m : ℝ) + 1)) :=
    (abs_sub _ _).trans (add_le_add hI1 hI2)
  have hcomb :
      1 / ((2 : ℝ) ^ k * (m : ℝ)) *
          (2 * H * Real.pi / ((2 : ℝ) ^ k * ((m : ℝ) - 1)) +
            2 * H * Real.pi / ((2 : ℝ) ^ k * ((m : ℝ) + 1))) =
        4 * H * Real.pi / ((2 : ℝ) ^ (2 * k) * ((m : ℝ) ^ 2 - 1)) := by
    have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hm2_ne : (m : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    have hpow2k : (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
      rw [two_mul, pow_add]
    rw [hpow2k]
    field_simp
    ring
  calc
    1 / ((2 : ℝ) ^ k * (m : ℝ)) *
        |(∫ δ in (0 : ℝ)..Real.pi,
            derivWithin Y (Set.Icc 0 2) (dyadicCosPoint k s δ) * Real.cos (((m : ℝ) - 1) * δ)) -
          ∫ δ in (0 : ℝ)..Real.pi,
            derivWithin Y (Set.Icc 0 2) (dyadicCosPoint k s δ) * Real.cos (((m : ℝ) + 1) * δ)|
      ≤ 1 / ((2 : ℝ) ^ k * (m : ℝ)) *
          (2 * H * Real.pi / ((2 : ℝ) ^ k * ((m : ℝ) - 1)) +
            2 * H * Real.pi / ((2 : ℝ) ^ k * ((m : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hdiff (one_div_nonneg.mpr hden_pos.le)
    _ = 4 * H * Real.pi / ((2 : ℝ) ^ (2 * k) * ((m : ℝ) ^ 2 - 1)) := hcomb

end DyadicCosineDecay

end Papers.arxiv_2306_16876
