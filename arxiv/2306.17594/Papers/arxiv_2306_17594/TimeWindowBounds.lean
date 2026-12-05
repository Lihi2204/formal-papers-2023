module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Kircheis, Daniel Potts, Manfred
   Tasche, "On numerical realizations of Shannon's sampling theorem", arXiv:2306.17594,
   https://arxiv.org/abs/2306.17594, DOI: https://doi.org/10.1007/s43670-024-00087-9. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17594.TimeWindowError
public import Papers.arxiv_2306_17594.FrequencyWindow

import PaperLib.Analysis.RadonTransform.BesselZero
import PaperLib.Analysis.SpecialFunctions.Bessel
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Exponential Error Decay for the Continuous Kaiser–Bessel Window

Formalization of the exponential error decay estimate for `φ_cKB` in Section 4 of Melanie
Kircheis, Daniel Potts, and Manfred Tasche,
*On numerical realizations of Shannon's sampling theorem* (`arXiv:2306.17594`), under standard Lean
axioms.

## Main declarations

* Exponential error decay for `φ_cKB`: `cKBRegShannon_error_bound`

The repaired exponential error bound for `φ_sinh` (`sinhRegShannon_error_bound`) is proved in
`SinhWindowError.lean`, and the Section 4 counterexamples in `TimeWindowErrata.lean`.
-/

public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology

namespace Papers.arxiv_2306_17594

/-! ### 1. Exponential Error Estimate for `φ_cKB` -/

private lemma abs_sinc_sqrt_sub_sinc_le' {β w : ℝ} (hβ : 0 < β) (hw : 1 ≤ |w|) :
    |Real.sinc (β * Real.sqrt (w ^ 2 - 1)) - Real.sinc (β * w)| ≤ 2 / w ^ 2 := by
  have hw_pos : 0 < |w| := lt_of_lt_of_le zero_lt_one hw
  have hw2 : 0 < w ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hw_pos)
  have hw1 : 0 ≤ w ^ 2 - 1 := by nlinarith [sq_abs w]
  have hsqrt_lt : Real.sqrt (w ^ 2 - 1) < |w| := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt hw1 (by linarith)
  have hdiff_le : |w| - Real.sqrt (w ^ 2 - 1) ≤ 1 / |w| := by
    have hsum_pos : 0 < |w| + Real.sqrt (w ^ 2 - 1) := by positivity
    have hid : (|w| - Real.sqrt (w ^ 2 - 1)) * (|w| + Real.sqrt (w ^ 2 - 1)) = 1 := by
      nlinarith [sq_abs w, Real.sq_sqrt hw1]
    rw [le_div_iff₀ hw_pos]
    nlinarith [Real.sqrt_nonneg (w ^ 2 - 1)]
  have hsinc_abs : Real.sinc (β * w) = Real.sinc (β * |w|) := by
    rcases le_total 0 w with hw0 | hw0
    · rw [abs_of_nonneg hw0]
    · rw [abs_of_nonpos hw0, mul_neg, Real.sinc_neg]
  rw [hsinc_abs]
  set u : ℝ := β * |w|
  set v : ℝ := β * Real.sqrt (w ^ 2 - 1)
  have hu_pos : 0 < u := mul_pos hβ hw_pos
  have hv_nonneg : 0 ≤ v := mul_nonneg hβ.le (Real.sqrt_nonneg _)
  have huv_le : u - v ≤ β / |w| := by
    dsimp only [u, v]
    rw [← mul_sub, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hdiff_le hβ.le
  rcases eq_or_lt_of_le hv_nonneg with hv0 | hv_pos
  · rw [← hv0, Real.sinc_zero]
    have h1 : |1 - Real.sinc u| ≤ 2 := by
      calc |1 - Real.sinc u| ≤ |1| + |Real.sinc u| := abs_sub 1 (Real.sinc u)
        _ ≤ 1 + 1 := add_le_add (by norm_num) (Real.abs_sinc_le_one u)
        _ = 2 := by norm_num
    have hw_eq1 : w ^ 2 = 1 := by
      have hsq : Real.sqrt (w ^ 2 - 1) = 0 := by nlinarith [hβ]
      have : w ^ 2 - 1 = 0 := by nlinarith [Real.sq_sqrt hw1]
      linarith
    rw [hw_eq1, div_one]
    exact h1
  · rw [Real.sinc_of_ne_zero hv_pos.ne', Real.sinc_of_ne_zero hu_pos.ne']
    have hdecomp : Real.sin v / v - Real.sin u / u =
        (Real.sin v - Real.sin u) / u + Real.sin v * ((u - v) / (v * u)) := by
      field_simp [hv_pos.ne', hu_pos.ne']; ring
    rw [hdecomp]
    have huv_nn : 0 ≤ u - v := by dsimp only [u, v]; nlinarith
    have hsin_diff : |Real.sin v - Real.sin u| ≤ u - v :=
      (Real.abs_sin_sub_sin_le v u).trans_eq (by rw [abs_sub_comm, abs_of_nonneg huv_nn])
    have h1 : |(Real.sin v - Real.sin u) / u| ≤ 1 / w ^ 2 := by
      rw [abs_div, abs_of_pos hu_pos]
      calc |Real.sin v - Real.sin u| / u
          ≤ (u - v) / u := div_le_div_of_nonneg_right hsin_diff hu_pos.le
        _ ≤ (β / |w|) / (β * |w|) := div_le_div_of_nonneg_right huv_le hu_pos.le
        _ = 1 / w ^ 2 := by rw [← sq_abs]; field_simp [hβ.ne', hw_pos.ne']
    have h2 : |Real.sin v * ((u - v) / (v * u))| ≤ 1 / w ^ 2 := by
      rw [abs_mul, abs_div, abs_of_pos (mul_pos hv_pos hu_pos), abs_of_nonneg huv_nn]
      have hsin_le : |Real.sin v| ≤ v := by
        simpa [abs_of_pos hv_pos] using Real.abs_sin_le_abs (x := v)
      calc |Real.sin v| * ((u - v) / (v * u))
          ≤ v * ((u - v) / (v * u)) :=
            mul_le_mul_of_nonneg_right hsin_le (div_nonneg huv_nn (mul_pos hv_pos hu_pos).le)
        _ = (u - v) / u := by field_simp [hv_pos.ne', hu_pos.ne']
        _ ≤ 1 / w ^ 2 := by
            calc (u - v) / u ≤ (β / |w|) / (β * |w|) :=
                  div_le_div_of_nonneg_right huv_le hu_pos.le
              _ = 1 / w ^ 2 := by rw [← sq_abs]; field_simp [hβ.ne', hw_pos.ne']
    calc |(Real.sin v - Real.sin u) / u + Real.sin v * ((u - v) / (v * u))|
        ≤ |(Real.sin v - Real.sin u) / u| + |Real.sin v * ((u - v) / (v * u))| := abs_add_le _ _
      _ ≤ 1 / w ^ 2 + 1 / w ^ 2 := add_le_add h1 h2
      _ = 2 / w ^ 2 := by ring

private lemma continuous_cos_integral_of_timeWindow {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 2 ≤ m)
    {φ : ℝ → ℝ} (hφ : IsTimeWindow L m φ) :
    Continuous (fun v : ℝ ↦ ∫ s : ℝ, φ s * Real.cos (2 * Real.pi * v * s)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let R : ℝ := (m : ℝ) / L
  have hR_pos : 0 < R := div_pos hm_pos hL
  have hsupp : ∀ x : ℝ, R < |x| → φ x = 0 := (isTimeWindow_iff.mp hφ).2.1
  have hφ_nonneg : ∀ x : ℝ, 0 ≤ φ x := fun x ↦ ((isTimeWindow_iff.mp hφ).1 x).1
  have hφ_le1 : ∀ x : ℝ, φ x ≤ 1 := fun x ↦ ((isTimeWindow_iff.mp hφ).1 x).2
  have hint_φ : Integrable φ volume := by
    have hind : φ = Set.indicator (Icc (-R) R) φ := by
      ext x; rw [Set.indicator_apply]; split_ifs with hx
      · rfl
      · exact hsupp x (lt_of_not_ge fun hle ↦ hx (abs_le.mp hle))
    rw [hind]
    exact IntegrableOn.integrable_indicator
      (IntegrableOn.of_bound isCompact_Icc.measure_lt_top
        ((isTimeWindow_iff.mp hφ).2.2.2.1.aestronglyMeasurable measurableSet_Icc) 1
        (ae_restrict_of_forall_mem measurableSet_Icc fun x _ ↦ by
          rw [Real.norm_of_nonneg (hφ_nonneg x)]; exact hφ_le1 x))
      measurableSet_Icc
  refine MeasureTheory.continuous_of_dominated
    (bound := φ)
    (fun v ↦ (hint_φ.aestronglyMeasurable.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable))
    (fun v ↦ .of_forall fun s ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nonneg s)]
      exact mul_le_of_le_one_right (hφ_nonneg s) (Real.abs_cos_le_one _))
    hint_φ
    (.of_forall fun s ↦ by fun_prop)

private lemma integrable_of_even_and_tail_rpow {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_even : ∀ v : ℝ, f (-v) = f v) {R₀ C p : ℝ} (hR₀ : 0 < R₀) (hp : p < -1)
    (htail : ∀ v : ℝ, R₀ ≤ v → |f v| ≤ C * v ^ p) :
    Integrable f volume := by
  have h_right : IntegrableOn f (Ioi R₀) volume := by
    refine ((integrableOn_Ioi_rpow_of_lt hp hR₀).const_mul C).mono'
      hf_cont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [Real.norm_eq_abs]
    exact htail v (le_of_lt hv)
  have h_left : IntegrableOn f (Iic (-R₀)) volume := by
    have hcomp : Integrable (fun v : ℝ ↦ (Ioi R₀).indicator f (-v)) volume :=
      (h_right.integrable_indicator measurableSet_Ioi).comp_neg
    have hind_eq : (fun v : ℝ ↦ (Ioi R₀).indicator f (-v)) = (Iio (-R₀)).indicator f := by
      ext v
      simp only [Set.indicator_apply, mem_Ioi, mem_Iio]
      by_cases hv : v < -R₀
      · have hv' : R₀ < -v := by linarith
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hv' h,
          ite_eq_left_iff.mpr fun h ↦ absurd hv h, hf_even v]
      · have hv' : ¬(R₀ < -v) := by linarith
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv',
          ite_eq_right_iff.mpr fun h ↦ absurd h hv]
    rw [hind_eq, integrable_indicator_iff measurableSet_Iio] at hcomp
    rw [IntegrableOn, ← Measure.restrict_congr_set Iio_ae_eq_Iic]
    exact hcomp
  have h_mid : IntegrableOn f (Icc (-R₀) R₀) volume := hf_cont.integrableOn_Icc
  have huniv : Iic (-R₀) ∪ (Icc (-R₀) R₀ ∪ Ioi R₀) = univ := by
    ext v; simp only [mem_union, mem_Iic, mem_Icc, mem_Ioi, mem_univ, iff_true]
    rcases le_or_gt v (-R₀) with h1 | h2
    · exact Or.inl h1
    · rcases le_or_gt v R₀ with h3 | h4
      · exact Or.inr (Or.inl ⟨h2.le, h3⟩)
      · exact Or.inr (Or.inr h4)
  rw [← integrableOn_univ, ← huniv]
  exact h_left.union (h_mid.union h_right)

private lemma integrable_cKBWindowFT {N L : ℝ} (hN : 0 < N) (hNL : N < L) {m : ℕ}
    (hm : 2 ≤ m) :
    Integrable (cKBWindowFT N L m) volume := by
  have hL : 0 < L := lt_trans hN hNL
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set β : ℝ := windowBeta N L m
  have hβ : 0 < β := by
    dsimp only [β]; rw [windowBeta_apply]; have : 0 < L - N := sub_pos.mpr hNL; positivity
  have hI0_gt : 1 < Real.besselI 0 β := by
    have hs := Real.hasSum_besselI_natCast 0 β
    simp only [Nat.cast_zero, add_zero] at hs
    have hle := hs.summable.sum_le_tsum (Finset.range 2) fun j _ ↦ by positivity
    rw [hs.tsum_eq, Finset.sum_range_succ, Finset.sum_range_one] at hle
    norm_num at hle
    nlinarith [sq_pos_of_pos hβ]
  have hden_pos : 0 < (Real.besselI 0 β - 1) * L := mul_pos (sub_pos.mpr hI0_gt) hL
  have hcont : Continuous (cKBWindowFT N L m) := by
    have heq : cKBWindowFT N L m =
        fun v : ℝ ↦ ∫ s : ℝ, cKBWindow N L m s * Real.cos (2 * Real.pi * v * s) := by
      ext v; exact (cKBWindow_fourierTransform hN hNL hm v).symm
    rw [heq]
    exact continuous_cos_integral_of_timeWindow hL hm (cKBWindow_mem_isTimeWindow hN hNL hm)
  have heven : ∀ v : ℝ, cKBWindowFT N L m (-v) = cKBWindowFT N L m v := by
    intro v
    rw [← cKBWindow_fourierTransform hN hNL hm (-v), ← cKBWindow_fourierTransform hN hNL hm v]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    dsimp only
    rw [show 2 * Real.pi * (-v) * s = -(2 * Real.pi * v * s) by ring, Real.cos_neg]
  let c : ℝ := 2 * Real.pi * (m : ℝ) / (β * L)
  have hc_pos : 0 < c := by positivity
  let R₀ : ℝ := c⁻¹
  have hR₀_pos : 0 < R₀ := inv_pos.mpr hc_pos
  let C : ℝ := (2 * (m : ℝ) / ((Real.besselI 0 β - 1) * L)) * (2 / c ^ 2)
  refine integrable_of_even_and_tail_rpow hcont heven (C := C) hR₀_pos (by norm_num : -(2 : ℝ) < -1)
    ?_
  intro v hv
  have hv_pos : 0 < v := lt_of_lt_of_le hR₀_pos hv
  have hw_ge1 : 1 ≤ |c * v| := by
    rw [abs_mul, abs_of_pos hc_pos, abs_of_pos hv_pos]
    have h1 : c * R₀ ≤ c * v := mul_le_mul_of_nonneg_left hv hc_pos.le
    rwa [show c * R₀ = 1 by dsimp only [R₀]; exact mul_inv_cancel₀ hc_pos.ne'] at h1
  have hnot : ¬(|c * v| < 1) := not_lt.mpr hw_ge1
  rw [cKBWindowFT_apply]
  dsimp only
  change |(2 * (m : ℝ) / ((Real.besselI 0 β - 1) * L)) *
    (if |c * v| < 1 then _ else _)| ≤ _
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, abs_mul,
    abs_of_pos (div_pos (by positivity) hden_pos)]
  have hsinc := abs_sinc_sqrt_sub_sinc_le' hβ hw_ge1
  have hrew : (2 * (m : ℝ) / ((Real.besselI 0 β - 1) * L)) * (2 / (c * v) ^ 2) =
      C * v ^ (-(2 : ℝ)) := by
    have hrp : v ^ (-(2 : ℝ)) = (v ^ 2)⁻¹ := by
      rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_two, inv_pow]
    rw [hrp]; dsimp only [C]; field_simp [hc_pos.ne', hv_pos.ne']
  calc (2 * (m : ℝ) / ((Real.besselI 0 β - 1) * L)) *
        |Real.sinc (β * Real.sqrt ((c * v) ^ 2 - 1)) - Real.sinc (β * (c * v))|
      ≤ (2 * (m : ℝ) / ((Real.besselI 0 β - 1) * L)) * (2 / (c * v) ^ 2) :=
        mul_le_mul_of_nonneg_left hsinc (by positivity)
    _ = C * v ^ (-(2 : ℝ)) := hrew

private lemma sinh_le_mul_cosh {x : ℝ} (hx : 0 ≤ x) :
    Real.sinh x ≤ x * Real.cosh x := by
  let g : ℝ → ℝ := fun t ↦ t * Real.cosh t - Real.sinh t
  have hg_cont : Continuous g := by fun_prop
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (t * Real.sinh t) t := by
    intro t
    have h1 := (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
    have h2 := Real.hasDerivAt_sinh t
    refine (h1.sub h2).congr_deriv ?_
    simp only [id_eq]; ring
  have hg_mono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hg_cont.continuousOn
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hg_deriv t).deriv]
        have ht' : 0 ≤ t := interior_subset ht
        exact mul_nonneg ht' (Real.sinh_nonneg_iff.mpr ht'))
  have h0 : g 0 ≤ g x := hg_mono (le_refl 0) hx hx
  dsimp only [g] at h0
  simp only [zero_mul, Real.sinh_zero, sub_self] at h0
  linarith

private lemma integral_sin_subst_even {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Ioo (-1) 1))
    {M : ℝ} (hg_bound : ∀ w ∈ Ioo (-1) 1, |g w| ≤ M)
    {h : ℝ → ℝ} (hh_cont : Continuous h)
    (hh_eq : ∀ θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), g (Real.sin θ) * Real.cos θ = h θ)
    (hh_even : ∀ θ : ℝ, h (-θ) = h θ) :
    (∫ w in (-1 : ℝ)..1, g w) = 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), h θ := by
  have himg : Real.sin '' Ioo (min (-(Real.pi / 2)) (Real.pi / 2))
      (max (-(Real.pi / 2)) (Real.pi / 2)) = Ioo (-1) 1 := by
    rw [min_eq_left (by linarith [Real.pi_pos]), max_eq_right (by linarith [Real.pi_pos])]
    ext s; constructor
    · rintro ⟨θ, hθ, rfl⟩
      have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
      have hsq : Real.sin θ ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
      exact abs_lt.mp (by rw [← sq_lt_one_iff_abs_lt_one]; exact hsq)
    · intro hs
      exact ⟨Real.arcsin s, ⟨Real.neg_pi_div_two_lt_arcsin.mpr hs.1,
        Real.arcsin_lt_pi_div_two.mpr hs.2⟩, Real.sin_arcsin hs.1.le hs.2.le⟩
  have hcont_g : ContinuousOn g
      (Real.sin '' Ioo (min (-(Real.pi / 2)) (Real.pi / 2))
        (max (-(Real.pi / 2)) (Real.pi / 2))) := by
    rwa [himg]
  have hint_g : IntegrableOn g (Real.sin '' uIcc (-(Real.pi / 2)) (Real.pi / 2)) volume := by
    have himg_icc : Real.sin '' uIcc (-(Real.pi / 2)) (Real.pi / 2) = Icc (-1) 1 := by
      rw [uIcc_of_le (by linarith [Real.pi_pos])]
      ext s; constructor
      · rintro ⟨θ, _, rfl⟩; exact ⟨Real.neg_one_le_sin θ, Real.sin_le_one θ⟩
      · intro hs
        have hiv := intermediate_value_Icc (a := -(Real.pi / 2)) (b := Real.pi / 2)
          (by linarith [Real.pi_pos]) Real.continuous_sin.continuousOn
        rw [Real.sin_neg, Real.sin_pi_div_two] at hiv
        exact hiv hs
    rw [himg_icc, IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    refine IntegrableOn.of_bound (by simp [Real.volume_Ioo])
      (hg_cont.aestronglyMeasurable measurableSet_Ioo) M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    rw [Real.norm_eq_abs]
    exact hg_bound w hw
  have hsing : volume ({-(Real.pi / 2), Real.pi / 2} : Set ℝ) = 0 := by
    rw [Set.insert_eq, measure_union_null (measure_singleton _) (measure_singleton _)]
  have hae : ∀ᵐ θ ∂volume, θ ≠ -(Real.pi / 2) ∧ θ ≠ Real.pi / 2 := by
    rw [ae_iff]; refine measure_mono_null (fun θ hθ ↦ ?_) hsing
    simp only [Set.mem_ofPred_eq, not_and_or, not_not] at hθ
    simpa using hθ
  have hcomp_int : IntegrableOn ((g ∘ Real.sin) * Real.cos)
      (uIcc (-(Real.pi / 2)) (Real.pi / 2)) volume := by
    refine hh_cont.continuousOn.integrableOn_uIcc.congr ?_
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_uIcc] with θ ⟨h1, h2⟩ hθ
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    dsimp only [Function.comp_apply, Pi.mul_apply]
    exact (hh_eq θ ⟨lt_of_le_of_ne hθ.1 h1.symm, lt_of_le_of_ne hθ.2 h2⟩).symm
  have hsubst := intervalIntegral.integral_comp_mul_deriv'''
    (a := -(Real.pi / 2)) (b := Real.pi / 2) (f := Real.sin) (f' := Real.cos) (g := g)
    Real.continuous_sin.continuousOn
    (fun θ _ ↦ (Real.hasDerivAt_sin θ).hasDerivWithinAt)
    hcont_g hint_g hcomp_int
  rw [Real.sin_neg, Real.sin_pi_div_two] at hsubst
  have heq_θ : (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), (g ∘ Real.sin) θ * Real.cos θ) =
      ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), h θ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with θ ⟨h1, h2⟩ hθ
    rw [uIoc_of_le (by linarith [Real.pi_pos])] at hθ
    dsimp only [Function.comp_apply]
    exact hh_eq θ ⟨hθ.1, lt_of_le_of_ne hθ.2 h2⟩
  have hsplit : (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), h θ) =
      2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), h θ := by
    have hadj := (intervalIntegral.integral_add_adjacent_intervals
      (hh_cont.intervalIntegrable (μ := volume) (-(Real.pi / 2)) 0)
      (hh_cont.intervalIntegrable (μ := volume) 0 (Real.pi / 2))).symm
    have hneg := intervalIntegral.integral_comp_neg h (a := (0 : ℝ)) (b := Real.pi / 2)
    simp only [neg_zero] at hneg
    have hcongr : ∫ x in (0 : ℝ)..(Real.pi / 2), h (-x) = ∫ x in (0 : ℝ)..(Real.pi / 2), h x :=
      intervalIntegral.integral_congr fun x _ ↦ hh_even x
    rw [hcongr] at hneg
    linarith
  rw [← hsubst, heq_θ, hsplit]

private lemma integral_sinh_sqrt_div_eq_modStruveL_zero {β : ℝ} (hβ : 0 < β) :
    (∫ w in (-1 : ℝ)..1,
      Real.sinh (β * Real.sqrt (1 - w ^ 2)) / (β * Real.sqrt (1 - w ^ 2))) =
      (Real.pi / β) * Real.modStruveL 0 β := by
  have heq := integral_sin_subst_even
    (g := fun w ↦ Real.sinh (β * Real.sqrt (1 - w ^ 2)) / (β * Real.sqrt (1 - w ^ 2)))
    (M := Real.cosh β)
    (by
      refine ContinuousOn.div (Real.continuous_sinh.comp (by fun_prop)).continuousOn
        (continuous_const.mul (by fun_prop)).continuousOn fun w hw ↦ ?_
      exact mul_ne_zero hβ.ne' (Real.sqrt_pos.mpr (by nlinarith [hw.1, hw.2])).ne')
    (fun w hw ↦ by
      have hx_nn : 0 ≤ β * Real.sqrt (1 - w ^ 2) := mul_nonneg hβ.le (Real.sqrt_nonneg _)
      have hsq_le : Real.sqrt (1 - w ^ 2) ≤ 1 := by
        rw [Real.sqrt_le_left zero_le_one]; nlinarith [sq_nonneg w]
      have hx_le : β * Real.sqrt (1 - w ^ 2) ≤ β := mul_le_of_le_one_right hβ.le hsq_le
      rw [abs_of_nonneg (div_nonneg (Real.sinh_nonneg_iff.mpr hx_nn) hx_nn)]
      have hx_pos : 0 < β * Real.sqrt (1 - w ^ 2) :=
        mul_pos hβ (Real.sqrt_pos.mpr (by nlinarith [hw.1, hw.2]))
      rw [div_le_iff₀ hx_pos]
      have hcosh_le : Real.cosh (β * Real.sqrt (1 - w ^ 2)) ≤ Real.cosh β :=
        Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg hx_nn, abs_of_nonneg hβ.le]; exact hx_le)
      calc Real.sinh (β * Real.sqrt (1 - w ^ 2))
          ≤ (β * Real.sqrt (1 - w ^ 2)) * Real.cosh (β * Real.sqrt (1 - w ^ 2)) :=
            sinh_le_mul_cosh hx_nn
        _ ≤ (β * Real.sqrt (1 - w ^ 2)) * Real.cosh β :=
            mul_le_mul_of_nonneg_left hcosh_le hx_nn
        _ = Real.cosh β * (β * Real.sqrt (1 - w ^ 2)) := mul_comm _ _)
    (h := fun θ ↦ Real.sinh (β * Real.cos θ) / β)
    (by fun_prop)
    (fun θ hθ ↦ by
      have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
      have hsc : Real.sqrt (1 - Real.sin θ ^ 2) = Real.cos θ := by
        rw [show 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
          Real.sqrt_sq hcos_pos.le]
      rw [hsc]; field_simp [hβ.ne', hcos_pos.ne'])
    (fun θ ↦ by rw [Real.cos_neg])
  rw [heq, Real.modStruveL_zero_eq_intervalIntegral, intervalIntegral.integral_div]
  field_simp [hβ.ne', Real.pi_ne_zero]

private lemma integral_sinc_mul_eq_sineIntegral {β : ℝ} (hβ : 0 < β) :
    (∫ w in (-1 : ℝ)..1, Real.sinc (β * w)) = (2 / β) * Real.sineIntegral β := by
  have hcomp := intervalIntegral.integral_comp_mul_left Real.sinc hβ.ne' (a := (-1 : ℝ)) (b := 1)
  simp only [mul_neg, mul_one, smul_eq_mul] at hcomp
  rw [hcomp]
  have hadj := (intervalIntegral.integral_add_adjacent_intervals
    (Real.continuous_sinc.intervalIntegrable (μ := volume) (-β) 0)
    (Real.continuous_sinc.intervalIntegrable (μ := volume) 0 β)).symm
  have hneg := intervalIntegral.integral_comp_neg Real.sinc (a := (0 : ℝ)) (b := β)
  simp only [Real.sinc_neg, neg_zero] at hneg
  rw [hadj, ← hneg, ← two_mul, ← Real.sineIntegral_def]
  field_simp [hβ.ne']

private lemma cKB_tail_sum_le {N L : ℝ} (hN : 0 < N) (hNL : N < L) {m : ℕ} (hm : 2 ≤ m)
    {v : ℝ} (hv : v ∈ Icc (-N / 2) (N / 2)) :
    let β := windowBeta N L m
    let c := 2 * Real.pi * (m : ℝ) / (β * L)
    let w_neg := c * (v - L / 2)
    let w_pos := c * (v + L / 2)
    |∫ w in w_neg..(-1 : ℝ),
        (Real.sinc (β * Real.sqrt (w ^ 2 - 1)) - Real.sinc (β * w))| +
      |∫ w in (1 : ℝ)..w_pos,
        (Real.sinc (β * Real.sqrt (w ^ 2 - 1)) - Real.sinc (β * w))| +
      (∑' j : ℤ, if j = 0 then (0 : ℝ) else
        |∫ w in (c * (v - (j : ℝ) * L - L / 2))..(c * (v - (j : ℝ) * L + L / 2)),
          (Real.sinc (β * Real.sqrt (w ^ 2 - 1)) - Real.sinc (β * w))|) ≤ 4 := by
  dsimp only
  have hL : 0 < L := lt_trans hN hNL
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set β : ℝ := windowBeta N L m
  set c : ℝ := 2 * Real.pi * (m : ℝ) / (β * L)
  have hβ : 0 < β := by
    dsimp only [β]; rw [windowBeta_apply]; have : 0 < L - N := sub_pos.mpr hNL; positivity
  have hc_pos : 0 < c := by positivity
  have hcL : c * L = 2 * Real.pi * (m : ℝ) / β := by
    dsimp only [c]; field_simp [hβ.ne', hL.ne']
  have hβ_eq : β = Real.pi * (m : ℝ) * (L - N) / L := windowBeta_apply N L m
  set w_neg : ℝ := c * (v - L / 2)
  set w_pos : ℝ := c * (v + L / 2)
  have hw_pos_ge1 : 1 ≤ w_pos := by
    dsimp only [w_pos, c]; rw [hβ_eq]
    have hv_ge : (L - N) / 2 ≤ v + L / 2 := by linarith [hv.1]
    have hL_ne : L ≠ 0 := hL.ne'
    have hden_pos : 0 < Real.pi * (m : ℝ) * (L - N) / L * L := by
      have : Real.pi * (m : ℝ) * (L - N) / L * L = Real.pi * (m : ℝ) * (L - N) := by
        field_simp [hL_ne]
      rw [this]; positivity [sub_pos.mpr hNL]
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
    calc 1 * (Real.pi * (m : ℝ) * (L - N) / L * L)
        = Real.pi * (m : ℝ) * (L - N) := by field_simp [hL_ne]
      _ = 2 * Real.pi * (m : ℝ) * ((L - N) / 2) := by ring
      _ ≤ 2 * Real.pi * (m : ℝ) * (v + L / 2) :=
          mul_le_mul_of_nonneg_left hv_ge (by positivity)
  have hw_neg_le_neg1 : w_neg ≤ -1 := by
    dsimp only [w_neg, c]; rw [hβ_eq]
    have hv_le : v - L / 2 ≤ -((L - N) / 2) := by linarith [hv.2]
    have hL_ne : L ≠ 0 := hL.ne'
    have hden_pos : 0 < Real.pi * (m : ℝ) * (L - N) / L * L := by
      have : Real.pi * (m : ℝ) * (L - N) / L * L = Real.pi * (m : ℝ) * (L - N) := by
        field_simp [hL_ne]
      rw [this]; positivity [sub_pos.mpr hNL]
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    calc 2 * Real.pi * (m : ℝ) * (v - L / 2)
        ≤ 2 * Real.pi * (m : ℝ) * (-((L - N) / 2)) :=
          mul_le_mul_of_nonneg_left hv_le (by positivity)
      _ = -(Real.pi * (m : ℝ) * (L - N)) := by ring
      _ = -1 * (Real.pi * (m : ℝ) * (L - N) / L * L) := by field_simp [hL_ne]
  let g : ℝ → ℝ := fun w ↦ Real.sinc (β * Real.sqrt (w ^ 2 - 1)) - Real.sinc (β * w)
  have hg_cont_right : ContinuousOn g (Ici 1) := by
    refine ContinuousOn.sub ?_
      (Real.continuous_sinc.comp (continuous_const.mul continuous_id)).continuousOn
    refine Real.continuous_sinc.comp_continuousOn (continuousOn_const.mul ?_)
    exact ((continuous_pow 2).sub continuous_const).continuousOn.sqrt
  have hg_bound : ∀ w : ℝ, 1 ≤ |w| → |g w| ≤ 2 / w ^ 2 :=
    fun w hw ↦ abs_sinc_sqrt_sub_sinc_le' hβ hw
  have hint_pos_interval : ∀ a b : ℝ, 1 ≤ a → a ≤ b →
      |∫ w in a..b, g w| ≤ 2 / a - 2 / b := by
    intro a b ha hab
    have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
    have hcont_ab : ContinuousOn g (uIcc a b) := by
      rw [uIcc_of_le hab]; exact hg_cont_right.mono fun w hw ↦ le_trans ha hw.1
    have hcont_inv : ContinuousOn (fun w : ℝ ↦ 2 / w ^ 2) (uIcc a b) := by
      rw [uIcc_of_le hab]
      refine continuousOn_const.div ((continuous_pow 2).continuousOn) fun w hw ↦ ?_
      exact pow_ne_zero 2 (lt_of_lt_of_le ha_pos hw.1).ne'
    have hle : |∫ w in a..b, g w| ≤ ∫ w in a..b, 2 / w ^ 2 := by
      calc |∫ w in a..b, g w|
          ≤ ∫ w in a..b, |g w| := intervalIntegral.abs_integral_le_integral_abs hab
        _ ≤ ∫ w in a..b, 2 / w ^ 2 :=
          intervalIntegral.integral_mono_on hab hcont_ab.abs.intervalIntegrable
            hcont_inv.intervalIntegrable fun w hw ↦
              hg_bound w (le_abs_self w |>.trans' (le_trans ha hw.1))
    have hftc : ∫ w in a..b, 2 / w ^ 2 = 2 / a - 2 / b := by
      have hd : ∀ w ∈ uIcc a b, HasDerivAt (fun x : ℝ ↦ -2 / x) (2 / w ^ 2) w := by
        intro w hw; rw [uIcc_of_le hab] at hw
        have hw0 : w ≠ 0 := (lt_of_lt_of_le ha_pos hw.1).ne'
        refine ((hasDerivAt_const w (-2 : ℝ)).div (hasDerivAt_id w) hw0).congr_deriv ?_
        simp only [id_eq]; field_simp [hw0]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont_inv.intervalIntegrable]
      ring
    linarith
  have hg_even : ∀ w : ℝ, g (-w) = g w := by
    intro w; dsimp only [g]; rw [neg_sq, mul_neg, Real.sinc_neg]
  have hint_neg_interval : ∀ a b : ℝ, a ≤ b → b ≤ -1 →
      |∫ w in a..b, g w| ≤ 2 / (-b) - 2 / (-a) := by
    intro a b hab hb
    have hcomp := intervalIntegral.integral_comp_neg g (a := -b) (b := -a)
    simp only [neg_neg] at hcomp
    have hcongr : ∫ x in (-b)..(-a), g (-x) = ∫ x in (-b)..(-a), g x :=
      intervalIntegral.integral_congr fun x _ ↦ hg_even x
    rw [← hcomp, hcongr]
    exact hint_pos_interval (-b) (-a) (by linarith) (by linarith)
  let term : ℤ → ℝ := fun j ↦
    if j = 0 then (0 : ℝ) else
      |∫ w in (c * (v - (j : ℝ) * L - L / 2))..(c * (v - (j : ℝ) * L + L / 2)), g w|
  have hsum_finite : ∀ u : Finset ℤ,
      |∫ w in w_neg..(-1 : ℝ), g w| + |∫ w in (1 : ℝ)..w_pos, g w| + ∑ j ∈ u, term j ≤ 4 := by
    intro u
    let K : ℕ := u.sup Int.natAbs
    have hu_sub : u ⊆ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
      intro j hj
      rw [Finset.mem_Icc]
      have hle : j.natAbs ≤ K := Finset.le_sup hj
      omega
    have hsum_le : ∑ j ∈ u, term j ≤ ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), term j :=
      Finset.sum_le_sum_of_subset_of_nonneg hu_sub fun j _ _ ↦ by
        dsimp only [term]
        split_ifs
        · exact le_rfl
        · exact abs_nonneg _
    have hsplit_K : ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), term j =
        (∑ k ∈ Finset.Icc 1 K, term (-(k : ℤ))) + (∑ k ∈ Finset.Icc 1 K, term (k : ℤ)) := by
      induction K with
      | zero => simp [term]
      | succ n ih =>
        have hIcc_succ : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
            insert (-((n + 1 : ℕ) : ℤ))
              (insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have h1 : (-((n + 1 : ℕ) : ℤ)) ∉
            insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) (n : ℤ)) := by
          simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        have h2 : ((n + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
          simp only [Finset.mem_Icc]; omega
        have hIcc1 : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have h3 : n + 1 ∉ Finset.Icc 1 n := by simp [Finset.mem_Icc]
        rw [hIcc_succ, Finset.sum_insert h1, Finset.sum_insert h2, ih,
          hIcc1, Finset.sum_insert h3, Finset.sum_insert h3]
        ring
    have hright_K : |∫ w in (1 : ℝ)..w_pos, g w| + ∑ k ∈ Finset.Icc 1 K, term (-(k : ℤ)) ≤ 2 := by
      have hind : ∀ n : ℕ, |∫ w in (1 : ℝ)..w_pos, g w| + ∑ k ∈ Finset.Icc 1 n, term (-(k : ℤ)) ≤
          2 - 2 / (w_pos + (n : ℝ) * (c * L)) := by
        intro n
        induction n with
        | zero =>
          simp only [Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty, add_zero,
            Nat.cast_zero, zero_mul]
          linarith [hint_pos_interval 1 w_pos le_rfl hw_pos_ge1]
        | succ r ih =>
          have hIcc1 : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have h3 : r + 1 ∉ Finset.Icc 1 r := by simp [Finset.mem_Icc]
          rw [hIcc1, Finset.sum_insert h3]
          have hne0 : (-((r + 1 : ℕ) : ℤ)) ≠ 0 := by omega
          have hterm_eq : term (-((r + 1 : ℕ) : ℤ)) =
              |∫ w in (w_pos + (r : ℝ) * (c * L))..(w_pos + ((r + 1 : ℕ) : ℝ) * (c * L)), g w| := by
            dsimp only [term]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne0]
            congr 2
            · dsimp only [w_pos]; push_cast; ring
            · dsimp only [w_pos]; push_cast; ring
          have ha_ge1 : 1 ≤ w_pos + (r : ℝ) * (c * L) := by
            linarith [hw_pos_ge1, show (0 : ℝ) ≤ (r : ℝ) * (c * L) by positivity]
          have hab : w_pos + (r : ℝ) * (c * L) ≤ w_pos + ((r + 1 : ℕ) : ℝ) * (c * L) := by
            push_cast; nlinarith [hc_pos, hL]
          have hstep := hint_pos_interval _ _ ha_ge1 hab
          linarith
      have hpos_den : 0 < w_pos + (K : ℝ) * (c * L) := by
        linarith [hw_pos_ge1, show (0 : ℝ) ≤ (K : ℝ) * (c * L) by positivity]
      linarith [hind K, show (0 : ℝ) < 2 / (w_pos + (K : ℝ) * (c * L)) by positivity]
    have hleft_K : |∫ w in w_neg..(-1 : ℝ), g w| + ∑ k ∈ Finset.Icc 1 K, term (k : ℤ) ≤ 2 := by
      have hind : ∀ n : ℕ, |∫ w in w_neg..(-1 : ℝ), g w| + ∑ k ∈ Finset.Icc 1 n, term (k : ℤ) ≤
          2 - 2 / (-(w_neg - (n : ℝ) * (c * L))) := by
        intro n
        induction n with
        | zero =>
          simp only [Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty, add_zero,
            Nat.cast_zero, zero_mul, sub_zero]
          have h0 := hint_neg_interval w_neg (-1) hw_neg_le_neg1 le_rfl
          norm_num at h0
          linarith
        | succ r ih =>
          have hIcc1 : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have h3 : r + 1 ∉ Finset.Icc 1 r := by simp [Finset.mem_Icc]
          rw [hIcc1, Finset.sum_insert h3]
          have hne0 : ((r + 1 : ℕ) : ℤ) ≠ 0 := by omega
          have hterm_eq : term ((r + 1 : ℕ) : ℤ) =
              |∫ w in (w_neg - ((r + 1 : ℕ) : ℝ) * (c * L))..(w_neg - (r : ℝ) * (c * L)), g w| := by
            dsimp only [term]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne0]
            congr 2
            · dsimp only [w_neg]; push_cast; ring
            · dsimp only [w_neg]; push_cast; ring
          have hb_le : w_neg - (r : ℝ) * (c * L) ≤ -1 := by
            linarith [hw_neg_le_neg1, show (0 : ℝ) ≤ (r : ℝ) * (c * L) by positivity]
          have hab : w_neg - ((r + 1 : ℕ) : ℝ) * (c * L) ≤ w_neg - (r : ℝ) * (c * L) := by
            push_cast; nlinarith [hc_pos, hL]
          have hstep := hint_neg_interval _ _ hab hb_le
          linarith
      have hpos_den : 0 < -(w_neg - (K : ℝ) * (c * L)) := by
        linarith [hw_neg_le_neg1, show (0 : ℝ) ≤ (K : ℝ) * (c * L) by positivity]
      linarith [hind K, show (0 : ℝ) < 2 / (-(w_neg - (K : ℝ) * (c * L))) by positivity]
    linarith
  have htsum := Real.tsum_le_of_sum_le
    (f := term)
    (c := 4 - (|∫ w in w_neg..(-1 : ℝ), g w| + |∫ w in (1 : ℝ)..w_pos, g w|))
    (fun j ↦ by
      dsimp only [term]
      split_ifs
      · exact le_rfl
      · exact abs_nonneg _)
    (fun u ↦ by linarith [hsum_finite u])
  linarith

/-- Exponential error decay estimate for the continuous Kaiser–Bessel regularized Shannon
sampling formula:
for `0 < N`, `2 ≤ m`, `1 / (m - 1) ≤ λ`, `L = N (1 + λ)`, and `f ∈ 𝓑_{N/2}(ℝ)`,
`‖f(t) - (R_{cKB, m} f)(t)‖ ≤ (7 √N m π λ (1 + λ + 4 m λ) / (4 (1 + λ)²))` times
`e^{-m π λ / (1 + λ)} ‖f‖_{L²(ℝ)}`. -/
theorem cKBRegShannon_error_bound {N L lam : ℝ} (hN : 0 < N) {m : ℕ} (hm : 2 ≤ m)
    (hlam : 1 / ((m : ℝ) - 1) ≤ lam) (hL : L = N * (1 + lam))
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf : IsBandlimitedHalfN N f) (t : ℝ) :
    ‖f t - regShannonSum L (cKBWindow N L m) f t‖ ≤
      (7 * Real.sqrt N * (m : ℝ) * Real.pi * lam * (1 + lam + 4 * (m : ℝ) * lam) /
        (4 * (1 + lam) ^ 2)) *
        Real.exp (-(m : ℝ) * Real.pi * lam / (1 + lam)) *
        Real.sqrt (∫ s : ℝ, ‖f s‖ ^ 2) := by
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hlam_pos : 0 < lam := lt_of_lt_of_le (div_pos zero_lt_one hm1_pos) hlam
  have h1lam_pos : 0 < 1 + lam := by linarith
  have hL_pos : 0 < L := by rw [hL]; positivity
  have hNL : N < L := by rw [hL]; nlinarith
  set β : ℝ := windowBeta N L m
  have hβ_eq : β = (m : ℝ) * Real.pi * lam / (1 + lam) := by
    dsimp only [β]; rw [windowBeta_apply, hL]
    have hsub : N * (1 + lam) - N = N * lam := by ring
    rw [hsub]
    field_simp [hN.ne', h1lam_pos.ne']
  have hβ_ge_pi : Real.pi ≤ β := by
    rw [hβ_eq]
    have h1 : 1 ≤ (m : ℝ) * lam / (1 + lam) := by
      rw [le_div_iff₀ h1lam_pos]
      have h2 : 1 ≤ lam * ((m : ℝ) - 1) := (div_le_iff₀ hm1_pos).mp hlam
      linarith
    calc Real.pi = Real.pi * 1 := (mul_one _).symm
      _ ≤ Real.pi * ((m : ℝ) * lam / (1 + lam)) :=
          mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
      _ = (m : ℝ) * Real.pi * lam / (1 + lam) := by ring
  have hβ_pos : 0 < β := lt_of_lt_of_le Real.pi_pos hβ_ge_pi
  have hI0_gt1 : 1 < Real.besselI 0 β := by
    have hs := Real.hasSum_besselI_natCast 0 β
    simp only [Nat.cast_zero, add_zero] at hs
    have hle := hs.summable.sum_le_tsum (Finset.range 2) fun j _ ↦ by positivity
    rw [hs.tsum_eq, Finset.sum_range_succ, Finset.sum_range_one] at hle
    norm_num at hle
    nlinarith [sq_pos_of_pos hβ_pos]
  have hI0_sub_pos : 0 < Real.besselI 0 β - 1 := sub_pos.mpr hI0_gt1
  have hφ : IsTimeWindow L m (cKBWindow N L m) := cKBWindow_mem_isTimeWindow hN hNL hm
  have hφHat_eq : ∀ u : ℝ, ∫ s : ℝ, cKBWindow N L m s * Real.cos (2 * Real.pi * u * s) =
      cKBWindowFT N L m u :=
    cKBWindow_fourierTransform hN hNL hm
  have hφHat_int : Integrable (fun u : ℝ ↦
      ∫ s : ℝ, cKBWindow N L m s * Real.cos (2 * Real.pi * u * s)) volume := by
    simpa only [hφHat_eq] using integrable_cKBWindowFT hN hNL hm
  set M : ℝ := (1 / (Real.besselI 0 β - 1)) * (1 + 4 * β / Real.pi)
  have hM_nn : 0 ≤ M := by positivity
  have hmain := regShannon_error_bound_of_aliasing_le hN hNL hm hφ hφHat_int hM_nn
    (fun v hv ↦ ?_) hf_cont hf t
  · have hM_lt : M < (7 * (m : ℝ) * Real.pi * lam * (1 + lam + 4 * (m : ℝ) * lam) /
        (4 * (1 + lam) ^ 2)) * Real.exp (-(m : ℝ) * Real.pi * lam / (1 + lam)) := by
      have hexp := exp_div_mul_besselI_sub_one_lt hβ_ge_pi
      have h1 : 1 / (Real.besselI 0 β - 1) < (7 * β / 4) * Real.exp (-β) := by
        rw [div_lt_iff₀ hI0_sub_pos]
        have h2 : Real.exp β < (7 / 4) * (β * (Real.besselI 0 β - 1)) :=
          (div_lt_iff₀ (mul_pos hβ_pos hI0_sub_pos)).mp hexp
        calc (1 : ℝ) = Real.exp (-β) * Real.exp β := by
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          _ < Real.exp (-β) * ((7 / 4) * (β * (Real.besselI 0 β - 1))) :=
              mul_lt_mul_of_pos_left h2 (Real.exp_pos _)
          _ = (7 * β / 4) * Real.exp (-β) * (Real.besselI 0 β - 1) := by ring
      have h2 : M < (7 * β / 4) * (1 + 4 * β / Real.pi) * Real.exp (-β) := by
        dsimp only [M]
        calc (1 / (Real.besselI 0 β - 1)) * (1 + 4 * β / Real.pi)
            < ((7 * β / 4) * Real.exp (-β)) * (1 + 4 * β / Real.pi) :=
              mul_lt_mul_of_pos_right h1 (by positivity)
          _ = (7 * β / 4) * (1 + 4 * β / Real.pi) * Real.exp (-β) := by ring
      have hrew : (7 * β / 4) * (1 + 4 * β / Real.pi) * Real.exp (-β) =
          (7 * (m : ℝ) * Real.pi * lam * (1 + lam + 4 * (m : ℝ) * lam) /
            (4 * (1 + lam) ^ 2)) * Real.exp (-(m : ℝ) * Real.pi * lam / (1 + lam)) := by
        have hneg : -β = -(m : ℝ) * Real.pi * lam / (1 + lam) := by rw [hβ_eq]; ring
        rw [hneg, hβ_eq]
        field_simp [h1lam_pos.ne', Real.pi_ne_zero]
      linarith
    have hsqrt_nn : 0 ≤ Real.sqrt N * Real.sqrt (∫ s : ℝ, ‖f s‖ ^ 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    calc ‖f t - regShannonSum L (cKBWindow N L m) f t‖
        ≤ Real.sqrt N * M * Real.sqrt (∫ s : ℝ, ‖f s‖ ^ 2) := hmain
      _ = M * (Real.sqrt N * Real.sqrt (∫ s : ℝ, ‖f s‖ ^ 2)) := by ring
      _ ≤ ((7 * (m : ℝ) * Real.pi * lam * (1 + lam + 4 * (m : ℝ) * lam) /
            (4 * (1 + lam) ^ 2)) * Real.exp (-(m : ℝ) * Real.pi * lam / (1 + lam))) *
            (Real.sqrt N * Real.sqrt (∫ s : ℝ, ‖f s‖ ^ 2)) :=
          mul_le_mul_of_nonneg_right hM_lt.le hsqrt_nn
      _ = (7 * Real.sqrt N * (m : ℝ) * Real.pi * lam * (1 + lam + 4 * (m : ℝ) * lam) /
            (4 * (1 + lam) ^ 2)) *
            Real.exp (-(m : ℝ) * Real.pi * lam / (1 + lam)) *
            Real.sqrt (∫ s : ℝ, ‖f s‖ ^ 2) := by ring
  · simp_rw [hφHat_eq]
    let c : ℝ := 2 * Real.pi * (m : ℝ) / (β * L)
    have hc_pos : 0 < c := by positivity
    let g_in : ℝ → ℝ := fun w ↦
      Real.sinh (β * Real.sqrt (1 - w ^ 2)) / (β * Real.sqrt (1 - w ^ 2)) - Real.sinc (β * w)
    let g_out : ℝ → ℝ := fun w ↦
      Real.sinc (β * Real.sqrt (w ^ 2 - 1)) - Real.sinc (β * w)
    let g_all : ℝ → ℝ := fun w ↦ if |w| < 1 then g_in w else g_out w
    have hpref_mul : (2 * (m : ℝ) / ((Real.besselI 0 β - 1) * L)) * c⁻¹ =
        β / (Real.pi * (Real.besselI 0 β - 1)) := by
      dsimp only [c]
      field_simp [hβ_pos.ne', hL_pos.ne', hm_pos.ne', Real.pi_ne_zero, hI0_sub_pos.ne']
    have hint_subst : ∀ a b : ℝ,
        (∫ u in a..b, cKBWindowFT N L m u) =
          (β / (Real.pi * (Real.besselI 0 β - 1))) * ∫ w in (c * a)..(c * b), g_all w := by
      intro a b
      have hrew_ft : cKBWindowFT N L m =
          fun u : ℝ ↦ (2 * (m : ℝ) / ((Real.besselI 0 β - 1) * L)) * g_all (c * u) := by
        ext u; rw [cKBWindowFT_apply]
      rw [hrew_ft, intervalIntegral.integral_const_mul]
      have hcomp := intervalIntegral.integral_comp_mul_left g_all hc_pos.ne' (a := a) (b := b)
      simp only [smul_eq_mul] at hcomp
      rw [hcomp, ← mul_assoc, hpref_mul]
    set w_neg : ℝ := c * (v - L / 2)
    set w_pos : ℝ := c * (v + L / 2)
    have hβ_eq' : β = Real.pi * (m : ℝ) * (L - N) / L := windowBeta_apply N L m
    have hw_pos_ge1 : 1 ≤ w_pos := by
      dsimp only [w_pos, c]; rw [hβ_eq']
      have hv_ge : (L - N) / 2 ≤ v + L / 2 := by linarith [hv.1]
      have hden_pos : 0 < Real.pi * (m : ℝ) * (L - N) / L * L := by
        have : Real.pi * (m : ℝ) * (L - N) / L * L = Real.pi * (m : ℝ) * (L - N) := by
          field_simp [hL_pos.ne']
        rw [this]; positivity [sub_pos.mpr hNL]
      rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
      calc 1 * (Real.pi * (m : ℝ) * (L - N) / L * L)
          = Real.pi * (m : ℝ) * (L - N) := by field_simp [hL_pos.ne']
        _ = 2 * Real.pi * (m : ℝ) * ((L - N) / 2) := by ring
        _ ≤ 2 * Real.pi * (m : ℝ) * (v + L / 2) :=
            mul_le_mul_of_nonneg_left hv_ge (by positivity)
    have hw_neg_le_neg1 : w_neg ≤ -1 := by
      dsimp only [w_neg, c]; rw [hβ_eq']
      have hv_le : v - L / 2 ≤ -((L - N) / 2) := by linarith [hv.2]
      have hden_pos : 0 < Real.pi * (m : ℝ) * (L - N) / L * L := by
        have : Real.pi * (m : ℝ) * (L - N) / L * L = Real.pi * (m : ℝ) * (L - N) := by
          field_simp [hL_pos.ne']
        rw [this]; positivity [sub_pos.mpr hNL]
      rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
      calc 2 * Real.pi * (m : ℝ) * (v - L / 2)
          ≤ 2 * Real.pi * (m : ℝ) * (-((L - N) / 2)) :=
            mul_le_mul_of_nonneg_left hv_le (by positivity)
        _ = -(Real.pi * (m : ℝ) * (L - N)) := by ring
        _ = -1 * (Real.pi * (m : ℝ) * (L - N) / L * L) := by field_simp [hL_pos.ne']
    have hg_all_int : ∀ a b : ℝ, IntervalIntegrable g_all volume a b := by
      intro a b
      have hrew_ft : cKBWindowFT N L m =
          fun u : ℝ ↦ (2 * (m : ℝ) / ((Real.besselI 0 β - 1) * L)) * g_all (c * u) := by
        ext u; rw [cKBWindowFT_apply]
      have hint_c : Integrable (fun u : ℝ ↦ cKBWindowFT N L m (c⁻¹ * u)) volume :=
        (integrable_cKBWindowFT hN hNL hm).comp_mul_left' (inv_ne_zero hc_pos.ne')
      have hrew_g : g_all = fun w : ℝ ↦
          ((Real.besselI 0 β - 1) * L / (2 * (m : ℝ))) * cKBWindowFT N L m (c⁻¹ * w) := by
        ext w; rw [hrew_ft]; dsimp only
        rw [mul_inv_cancel_left₀ hc_pos.ne']
        field_simp [hI0_sub_pos.ne', hL_pos.ne', hm_pos.ne']
      rw [hrew_g]
      exact (hint_c.const_mul _).intervalIntegrable
    have hsplit_main : (∫ w in w_neg..w_pos, g_all w) =
        (∫ w in w_neg..(-1 : ℝ), g_all w) + (∫ w in (-1 : ℝ)..1, g_all w) +
          (∫ w in (1 : ℝ)..w_pos, g_all w) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hg_all_int w_neg (-1)) (hg_all_int (-1) 1)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hg_all_int w_neg 1) (hg_all_int 1 w_pos)
      linarith
    have hmid_eq : (∫ w in (-1 : ℝ)..1, g_all w) =
        (Real.pi / β) * Real.modStruveL 0 β - (2 / β) * Real.sineIntegral β := by
      have hae : ∀ᵐ w ∂(volume : Measure ℝ), w ∈ uIoc (-1 : ℝ) 1 → g_all w = g_in w := by
        have hsing : (volume : Measure ℝ) ({-1, 1} : Set ℝ) = 0 := by
          rw [Set.insert_eq, measure_union_null (measure_singleton _) (measure_singleton _)]
        have hae' : ∀ᵐ w ∂(volume : Measure ℝ), w ≠ -1 ∧ w ≠ 1 := by
          rw [ae_iff]; refine measure_mono_null (fun w hw ↦ ?_) hsing
          simp only [Set.mem_ofPred_eq, not_and_or, not_not] at hw; simpa using hw
        filter_upwards [hae'] with w ⟨h1, h2⟩ hw
        rw [uIoc_of_le (by norm_num)] at hw
        have habs : |w| < 1 := abs_lt.mpr ⟨lt_of_le_of_ne hw.1.le h1.symm, lt_of_le_of_ne hw.2 h2⟩
        dsimp only [g_all]; exact ite_eq_left_iff.mpr fun h ↦ absurd habs h
      rw [intervalIntegral.integral_congr_ae hae]
      have h1 : IntervalIntegrable
          (fun w : ℝ ↦ Real.sinh (β * Real.sqrt (1 - w ^ 2)) / (β * Real.sqrt (1 - w ^ 2)))
          volume (-1) 1 := by
        have hcont : ContinuousOn
            (fun w : ℝ ↦ Real.sinh (β * Real.sqrt (1 - w ^ 2)) / (β * Real.sqrt (1 - w ^ 2)))
            (Ioo (-1) 1) := by
          refine ContinuousOn.div (Real.continuous_sinh.comp (by fun_prop)).continuousOn
            (continuous_const.mul (by fun_prop)).continuousOn fun w hw ↦ ?_
          exact mul_ne_zero hβ_pos.ne' (Real.sqrt_pos.mpr (by nlinarith [hw.1, hw.2])).ne'
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
        refine IntegrableOn.of_bound (by simp [Real.volume_Ioo])
          (hcont.aestronglyMeasurable measurableSet_Ioo) (Real.cosh β) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
        have hx_nn : 0 ≤ β * Real.sqrt (1 - w ^ 2) := mul_nonneg hβ_pos.le (Real.sqrt_nonneg _)
        have hsq_le : Real.sqrt (1 - w ^ 2) ≤ 1 := by
          rw [Real.sqrt_le_left zero_le_one]; nlinarith [sq_nonneg w]
        have hx_le : β * Real.sqrt (1 - w ^ 2) ≤ β := mul_le_of_le_one_right hβ_pos.le hsq_le
        rw [Real.norm_of_nonneg (div_nonneg (Real.sinh_nonneg_iff.mpr hx_nn) hx_nn)]
        have hx_pos : 0 < β * Real.sqrt (1 - w ^ 2) :=
          mul_pos hβ_pos (Real.sqrt_pos.mpr (by nlinarith [hw.1, hw.2]))
        rw [div_le_iff₀ hx_pos]
        have hcosh_le : Real.cosh (β * Real.sqrt (1 - w ^ 2)) ≤ Real.cosh β :=
          Real.cosh_le_cosh.mpr
            (by rw [abs_of_nonneg hx_nn, abs_of_nonneg hβ_pos.le]; exact hx_le)
        calc Real.sinh (β * Real.sqrt (1 - w ^ 2))
            ≤ (β * Real.sqrt (1 - w ^ 2)) * Real.cosh (β * Real.sqrt (1 - w ^ 2)) :=
              sinh_le_mul_cosh hx_nn
          _ ≤ (β * Real.sqrt (1 - w ^ 2)) * Real.cosh β :=
              mul_le_mul_of_nonneg_left hcosh_le hx_nn
          _ = Real.cosh β * (β * Real.sqrt (1 - w ^ 2)) := mul_comm _ _
      have h2 : IntervalIntegrable (fun w : ℝ ↦ Real.sinc (β * w)) volume (-1) 1 :=
        (Real.continuous_sinc.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub h1 h2, integral_sinh_sqrt_div_eq_modStruveL_zero hβ_pos,
        integral_sinc_mul_eq_sineIntegral hβ_pos]
    have hη1_eq : 1 - (β / (Real.pi * (Real.besselI 0 β - 1))) * (∫ w in (-1 : ℝ)..1, g_all w) =
        (Real.besselI 0 β - Real.modStruveL 0 β - 1 + (2 / Real.pi) * Real.sineIntegral β) /
          (Real.besselI 0 β - 1) := by
      rw [hmid_eq]
      field_simp [hβ_pos.ne', Real.pi_ne_zero, hI0_sub_pos.ne']
      ring
    have hη1_pos :
        0 < (Real.besselI 0 β - Real.modStruveL 0 β - 1 +
            (2 / Real.pi) * Real.sineIntegral β) / (Real.besselI 0 β - 1) :=
      div_pos (cKB_eta_bracket hβ_ge_pi).1 hI0_sub_pos
    have hη1_lt :
        (Real.besselI 0 β - Real.modStruveL 0 β - 1 +
            (2 / Real.pi) * Real.sineIntegral β) / (Real.besselI 0 β - 1) <
          1 / (Real.besselI 0 β - 1) :=
      div_lt_div_of_pos_right (cKB_eta_bracket hβ_ge_pi).2 hI0_sub_pos
    have h_out_eq : ∀ a b : ℝ, (a ≤ b ∧ (b ≤ -1 ∨ 1 ≤ a)) →
        (∫ w in a..b, g_all w) = ∫ w in a..b, g_out w := by
      intro a b ⟨hab, hloc⟩
      refine intervalIntegral.integral_congr fun w hw ↦ ?_
      rw [uIcc_of_le hab] at hw
      have hw1 : 1 ≤ |w| := by
        rcases hloc with hb | ha
        · exact le_abs.mpr (Or.inr (by linarith [hw.2]))
        · exact le_abs.mpr (Or.inl (le_trans ha hw.1))
      dsimp only [g_all]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hw1)
    have htail_g := cKB_tail_sum_le hN hNL hm hv
    dsimp only at htail_g
    have htail_rewrite :
        |∫ w in w_neg..(-1 : ℝ), g_all w| + |∫ w in (1 : ℝ)..w_pos, g_all w| +
          (∑' j : ℤ, if j = 0 then (0 : ℝ) else
            |∫ w in (c * (v - (j : ℝ) * L - L / 2))..(c * (v - (j : ℝ) * L + L / 2)),
              g_all w|) ≤ 4 := by
      rw [h_out_eq w_neg (-1) ⟨hw_neg_le_neg1, Or.inl le_rfl⟩,
        h_out_eq 1 w_pos ⟨hw_pos_ge1, Or.inr le_rfl⟩]
      have hcongr_sum : (∑' j : ℤ, if j = 0 then (0 : ℝ) else
          |∫ w in (c * (v - (j : ℝ) * L - L / 2))..(c * (v - (j : ℝ) * L + L / 2)), g_all w|) =
          (∑' j : ℤ, if j = 0 then (0 : ℝ) else
            |∫ w in (c * (v - (j : ℝ) * L - L / 2))..(c * (v - (j : ℝ) * L + L / 2)),
              g_out w|) := by
        congr 1 with j
        split_ifs with hj0
        · rfl
        · congr 1
          have hab : c * (v - (j : ℝ) * L - L / 2) ≤ c * (v - (j : ℝ) * L + L / 2) := by
            nlinarith [hc_pos, hL_pos]
          refine h_out_eq _ _ ⟨hab, ?_⟩
          rcases lt_or_gt_of_ne hj0 with hj_neg | hj_pos
          · have hj_le : (j : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hj_neg
            right
            calc (1 : ℝ) ≤ w_pos := hw_pos_ge1
              _ = c * (v + L / 2) := rfl
              _ ≤ c * (v - (j : ℝ) * L - L / 2) := by nlinarith [hc_pos, hL_pos]
          · have hj_ge : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hj_pos
            left
            calc c * (v - (j : ℝ) * L + L / 2)
                ≤ c * (v - L / 2) := by nlinarith [hc_pos, hL_pos]
              _ = w_neg := rfl
              _ ≤ -1 := hw_neg_le_neg1
      rw [hcongr_sum]
      exact htail_g
    have hpref_pos : 0 < β / (Real.pi * (Real.besselI 0 β - 1)) := by positivity
    have hmain_split : |1 - ∫ u in (v - L / 2)..(v + L / 2), cKBWindowFT N L m u| ≤
        1 / (Real.besselI 0 β - 1) +
          (β / (Real.pi * (Real.besselI 0 β - 1))) *
            (|∫ w in w_neg..(-1 : ℝ), g_all w| + |∫ w in (1 : ℝ)..w_pos, g_all w|) := by
      rw [hint_subst (v - L / 2) (v + L / 2)]
      change |1 - (β / (Real.pi * (Real.besselI 0 β - 1))) * ∫ w in w_neg..w_pos, g_all w| ≤ _
      rw [hsplit_main]
      set η1 := (Real.besselI 0 β - Real.modStruveL 0 β - 1 +
          (2 / Real.pi) * Real.sineIntegral β) / (Real.besselI 0 β - 1)
      set P := β / (Real.pi * (Real.besselI 0 β - 1))
      have heq_sub : 1 - P * ((∫ w in w_neg..(-1 : ℝ), g_all w) + (∫ w in (-1 : ℝ)..1, g_all w) +
          (∫ w in (1 : ℝ)..w_pos, g_all w)) =
          η1 - P * ((∫ w in w_neg..(-1 : ℝ), g_all w) + (∫ w in (1 : ℝ)..w_pos, g_all w)) := by
        have h1 : 1 - P * (∫ w in (-1 : ℝ)..1, g_all w) = η1 := hη1_eq
        linarith
      rw [heq_sub]
      calc |η1 - P * ((∫ w in w_neg..(-1 : ℝ), g_all w) + (∫ w in (1 : ℝ)..w_pos, g_all w))|
          ≤ |η1| + |P * ((∫ w in w_neg..(-1 : ℝ), g_all w) + (∫ w in (1 : ℝ)..w_pos, g_all w))| :=
            abs_sub _ _
        _ ≤ 1 / (Real.besselI 0 β - 1) +
              P * (|∫ w in w_neg..(-1 : ℝ), g_all w| + |∫ w in (1 : ℝ)..w_pos, g_all w|) := by
            rw [abs_of_pos hη1_pos, abs_mul, abs_of_pos hpref_pos]
            exact add_le_add hη1_lt.le (mul_le_mul_of_nonneg_left (abs_add_le _ _) hpref_pos.le)
    have htail_u : (∑' j : ℤ, if j = 0 then (0 : ℝ) else
        |∫ u in (v - (j : ℝ) * L - L / 2)..(v - (j : ℝ) * L + L / 2), cKBWindowFT N L m u|) =
        (β / (Real.pi * (Real.besselI 0 β - 1))) *
          (∑' j : ℤ, if j = 0 then (0 : ℝ) else
            |∫ w in (c * (v - (j : ℝ) * L - L / 2))..(c * (v - (j : ℝ) * L + L / 2)),
              g_all w|) := by
      rw [← tsum_mul_left]
      congr 1 with j
      split_ifs with hj0
      · simp
      · rw [hint_subst, abs_mul, abs_of_pos hpref_pos]
    rw [htail_u]
    calc |1 - ∫ u in (v - L / 2)..(v + L / 2), cKBWindowFT N L m u| +
          (β / (Real.pi * (Real.besselI 0 β - 1))) *
            (∑' j : ℤ, if j = 0 then (0 : ℝ) else
              |∫ w in (c * (v - (j : ℝ) * L - L / 2))..(c * (v - (j : ℝ) * L + L / 2)), g_all w|)
        ≤ (1 / (Real.besselI 0 β - 1) +
            (β / (Real.pi * (Real.besselI 0 β - 1))) *
              (|∫ w in w_neg..(-1 : ℝ), g_all w| + |∫ w in (1 : ℝ)..w_pos, g_all w|)) +
            (β / (Real.pi * (Real.besselI 0 β - 1))) *
              (∑' j : ℤ, if j = 0 then (0 : ℝ) else
                |∫ w in (c * (v - (j : ℝ) * L - L / 2))..(c * (v - (j : ℝ) * L + L / 2)),
                  g_all w|) :=
          add_le_add hmain_split le_rfl
      _ = 1 / (Real.besselI 0 β - 1) +
            (β / (Real.pi * (Real.besselI 0 β - 1))) *
              (|∫ w in w_neg..(-1 : ℝ), g_all w| + |∫ w in (1 : ℝ)..w_pos, g_all w| +
                (∑' j : ℤ, if j = 0 then (0 : ℝ) else
                  |∫ w in (c * (v - (j : ℝ) * L - L / 2))..(c * (v - (j : ℝ) * L + L / 2)),
                    g_all w|)) := by
          ring
      _ ≤ 1 / (Real.besselI 0 β - 1) + (β / (Real.pi * (Real.besselI 0 β - 1))) * 4 := by
          linarith [mul_le_mul_of_nonneg_left htail_rewrite hpref_pos.le]
      _ = M := by dsimp only [M]; field_simp [hI0_sub_pos.ne', Real.pi_ne_zero]

end Papers.arxiv_2306_17594

end


