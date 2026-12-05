module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Reynolds, "Extended
   Blumberg-Dieckmann Series", arXiv:2306.12565, https://arxiv.org/abs/2306.12565. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12565.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Complex Beta Integral and Gamma Ratio Sign Estimates (`arXiv:2306.12565`)

Complex improper Beta integral on `(0, ∞)` and real/imaginary sign bounds for
`Complex.Gamma w / Complex.Gamma (w + 1 / 2)` on `{w : ℂ | 0 < w.re}`, supporting the
complex evaluations of Examples 6 and 30 in `Papers/arxiv_2306_12565/LogGammaEvaluations.lean`.

## Main declarations

- `Papers.arxiv_2306_12565.complex_betaIntegral_Ioi`: Beta integral representation on `(0, ∞)`
  for `0 < α.re` and `0 < β.re`.
- `Papers.arxiv_2306_12565.re_gamma_div_gamma_add_half_pos`: strict positivity of
  `Re(Complex.Gamma w / Complex.Gamma (w + 1 / 2))` on `0 < w.re`.
- `Papers.arxiv_2306_12565.im_gamma_div_gamma_add_half_nonpos`: nonpositivity of
  `Im(Complex.Gamma w / Complex.Gamma (w + 1 / 2))` on `0 < w.re` and `0 ≤ w.im`.
-/

public section

open Complex Real Set Filter Topology MeasureTheory

namespace Papers.arxiv_2306_12565

private lemma ofReal_pos_cpow_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (w : ℂ) :
    ((x / y : ℝ) : ℂ) ^ w = (x : ℂ) ^ w / (y : ℂ) ^ w := by
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hx hy).ne'),
    Complex.cpow_def_of_ne_zero hxC, Complex.cpow_def_of_ne_zero hyC,
    ← Complex.exp_sub, ← sub_mul, ← Complex.ofReal_log (div_pos hx hy).le,
    ← Complex.ofReal_log hx.le, ← Complex.ofReal_log hy.le,
    Real.log_div hx.ne' hy.ne', Complex.ofReal_sub]

/-- Complex Beta integral representation on `(0, ∞)` for `0 < α.re` and `0 < β.re`. -/
theorem complex_betaIntegral_Ioi {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re) :
    ∫ z in Set.Ioi (0 : ℝ), (z : ℂ) ^ (α - 1) / ((z + 1 : ℝ) : ℂ) ^ (α + β) =
      Complex.Gamma α * Complex.Gamma β / Complex.Gamma (α + β) := by
  have hG_ne : Complex.Gamma (α + β) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  rw [Complex.Gamma_mul_Gamma_eq_betaIntegral hα hβ, mul_div_cancel_left₀ _ hG_ne,
    Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  let f : ℝ → ℝ := fun u ↦ u / (1 - u)
  have hf_img : f '' Set.Ioo (0 : ℝ) 1 = Set.Ioi (0 : ℝ) := by
    ext z; constructor
    · rintro ⟨u, hu, rfl⟩; exact div_pos hu.1 (sub_pos.mpr hu.2)
    · intro hz
      have hz0 : 0 < z := hz
      refine ⟨z / (z + 1),
        ⟨div_pos hz0 (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      dsimp [f]; field_simp [(by linarith : z + 1 ≠ 0)]; ring
  have hf_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt f ((1 - u) ^ (-2 : ℝ)) (Ioo 0 1) u :=
    fun u hu ↦ by
      have h1u : 1 - u ≠ 0 := (sub_pos.mpr hu.2).ne'
      have hd := (hasDerivAt_id' u).fun_div ((hasDerivAt_const u 1).fun_sub (hasDerivAt_id' u)) h1u
      refine hd.hasDerivWithinAt.congr_deriv ?_
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (sub_pos.mpr hu.2).le,
        Real.rpow_natCast]
      field_simp [h1u]; ring
  have hf_inj : InjOn f (Set.Ioo (0 : ℝ) 1) := fun u hu v hv heq ↦ by
    dsimp [f] at heq
    have hu1 : 1 - u ≠ 0 := (sub_pos.mpr hu.2).ne'
    have hv1 : 1 - v ≠ 0 := (sub_pos.mpr hv.2).ne'
    have hmul := (div_eq_div_iff hu1 hv1).mp heq
    linarith
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hf_deriv
    hf_inj (fun z : ℝ ↦ (z : ℂ) ^ (α - 1) / ((z + 1 : ℝ) : ℂ) ^ (α + β))
  rw [hf_img] at hcov
  rw [hcov]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  have h1u_ne : ((1 - u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu1.ne'
  rw [abs_of_nonneg (Real.rpow_nonneg hu1.le _), Complex.real_smul]
  dsimp [f]
  have hzu : u / (1 - u) + 1 = 1 / (1 - u) := by field_simp [hu1.ne']; ring
  rw [hzu, Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_one]
  have hc1 : ((u : ℂ) / ((1 - u : ℝ) : ℂ)) ^ (α - 1) =
      (u : ℂ) ^ (α - 1) / ((1 - u : ℝ) : ℂ) ^ (α - 1) := by
    simpa [Complex.ofReal_div] using ofReal_pos_cpow_div hu0 hu1 (α - 1)
  have hc2 : ((1 : ℂ) / ((1 - u : ℝ) : ℂ)) ^ (α + β) =
      (1 : ℂ) / ((1 - u : ℝ) : ℂ) ^ (α + β) := by
    simpa [Complex.ofReal_div, Complex.ofReal_one] using ofReal_pos_cpow_div zero_lt_one hu1 (α + β)
  rw [hc1, hc2, show (((1 - u : ℝ) ^ (-2 : ℝ) : ℝ) : ℂ) = ((1 - u : ℝ) : ℂ) ^ (-2 : ℂ) by
    rw [Complex.ofReal_cpow hu1.le]; push_cast; rfl]
  have hsimp : ((1 - u : ℝ) : ℂ) ^ (-2 : ℂ) *
      ((u : ℂ) ^ (α - 1) / ((1 - u : ℝ) : ℂ) ^ (α - 1) /
        (1 / ((1 - u : ℝ) : ℂ) ^ (α + β))) =
      (u : ℂ) ^ (α - 1) * (((1 - u : ℝ) : ℂ) ^ (α + β) *
        (((1 - u : ℝ) : ℂ) ^ (α - 1))⁻¹ * ((1 - u : ℝ) : ℂ) ^ (-2 : ℂ)) := by
    simp only [one_div, div_inv_eq_mul]; ring
  rw [hsimp, ← Complex.cpow_neg, ← Complex.cpow_add _ _ h1u_ne, ← Complex.cpow_add _ _ h1u_ne,
    show ((1 - u : ℝ) : ℂ) = 1 - (u : ℂ) by push_cast; rfl,
    show α + β + -(α - 1) + (-2 : ℂ) = β - 1 by ring]

private noncomputable def betaExpKer (x s : ℝ) : ℝ :=
  Real.exp (-x * s) * (1 - Real.exp (-s)) ^ (-1 / 2 : ℝ)

private noncomputable def betaExpKerNegDeriv (x s : ℝ) : ℝ :=
  x * Real.exp (-x * s) * (1 - Real.exp (-s)) ^ (-1 / 2 : ℝ) +
    (1 / 2) * Real.exp (-(x + 1) * s) * (1 - Real.exp (-s)) ^ (-3 / 2 : ℝ)

private lemma betaIntegral_one_half_eq_exp_Ioi {w : ℂ} (hw : 0 < w.re) :
    Complex.Gamma w * Complex.Gamma (1 / 2) / Complex.Gamma (w + 1 / 2) =
      ∫ s in Set.Ioi (0 : ℝ),
        Complex.exp (-w * (s : ℂ)) * (((1 - Real.exp (-s)) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) := by
  have h12 : 0 < (1 / 2 : ℂ).re := by norm_num
  rw [← complex_betaIntegral_Ioi hw h12]
  let g : ℝ → ℝ := fun s ↦ 1 / (Real.exp s - 1)
  have hg_pos : ∀ s ∈ Set.Ioi (0 : ℝ), 0 < Real.exp s - 1 := fun s hs ↦
    sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)
  have hg_img : g '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext z; constructor
    · rintro ⟨s, hs, rfl⟩; exact one_div_pos.mpr (hg_pos s hs)
    · intro hz
      have hz0 : 0 < z := hz
      refine ⟨Real.log (1 + 1 / z), Real.log_pos (by linarith [one_div_pos.mpr hz0]), ?_⟩
      dsimp [g]
      rw [Real.exp_log (by linarith [one_div_pos.mpr hz0]), add_sub_cancel_left, one_div_one_div]
  have hg_inj : InjOn g (Set.Ioi 0) := fun s hs t ht heq ↦ by
    dsimp [g] at heq
    have hst : Real.exp s - 1 = Real.exp t - 1 := by
      have := one_div_one_div (Real.exp s - 1) ▸ congrArg (1 / ·) heq
      simpa using this
    exact Real.exp_injective (by linarith)
  have hg_deriv : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt g (-Real.exp s / (Real.exp s - 1) ^ 2) (Ioi 0) s := fun s hs ↦ by
    have hne : Real.exp s - 1 ≠ 0 := (hg_pos s hs).ne'
    have hd := (hasDerivAt_const s (1 : ℝ)).fun_div
      ((Real.hasDerivAt_exp s).fun_sub (hasDerivAt_const s 1)) hne
    refine hd.hasDerivWithinAt.congr_deriv ?_
    ring
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hg_deriv
    hg_inj (fun z : ℝ ↦ (z : ℂ) ^ (w - 1) / ((z + 1 : ℝ) : ℂ) ^ (w + 1 / 2))
  rw [hg_img] at hcov
  rw [hcov]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hs0 : 0 < s := hs
  have hes : 0 < Real.exp s - 1 := hg_pos s hs0
  have hu : 0 < 1 - Real.exp (-s) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs0))
  have hu_ne : ((1 - Real.exp (-s) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have hexp_neg_pos : 0 < Real.exp (-s) := Real.exp_pos (-s)
  have hexp_neg_ne : (Real.exp (-s) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hexp_neg_pos.ne'
  have hderiv_abs : |-Real.exp s / (Real.exp s - 1) ^ 2| =
      Real.exp (-s) / (1 - Real.exp (-s)) ^ 2 := by
    rw [abs_div, abs_neg, abs_of_pos (Real.exp_pos s), abs_of_pos (sq_pos_of_pos hes)]
    have hrel : Real.exp s - 1 = Real.exp s * (1 - Real.exp (-s)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hrel, mul_pow, Real.exp_neg]
    field_simp [(Real.exp_pos s).ne', hu.ne']
  rw [hderiv_abs, Complex.real_smul]
  dsimp [g]
  have hgs : 1 / (Real.exp s - 1) = Real.exp (-s) / (1 - Real.exp (-s)) := by
    have hrel : Real.exp s - 1 = Real.exp s * (1 - Real.exp (-s)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hrel, Real.exp_neg]; field_simp [(Real.exp_pos s).ne', hu.ne']
  rw [hgs]
  have hgs1 : Real.exp (-s) / (1 - Real.exp (-s)) + 1 = 1 / (1 - Real.exp (-s)) := by
    field_simp [hu.ne']; ring
  rw [hgs1, Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_one,
    show ((Real.exp (-s) : ℂ) / ((1 - Real.exp (-s) : ℝ) : ℂ)) ^ (w - 1) =
      (Real.exp (-s) : ℂ) ^ (w - 1) / ((1 - Real.exp (-s) : ℝ) : ℂ) ^ (w - 1) by
      simpa [Complex.ofReal_div] using ofReal_pos_cpow_div hexp_neg_pos hu (w - 1),
    show ((1 : ℂ) / ((1 - Real.exp (-s) : ℝ) : ℂ)) ^ (w + 1 / 2) =
      1 / ((1 - Real.exp (-s) : ℝ) : ℂ) ^ (w + 1 / 2) by
      simpa [Complex.ofReal_div, Complex.ofReal_one] using
        ofReal_pos_cpow_div zero_lt_one hu (w + 1 / 2),
    show ((Real.exp (-s) : ℂ) / (((1 - Real.exp (-s)) ^ 2 : ℝ) : ℂ)) =
      (Real.exp (-s) : ℂ) * ((1 - Real.exp (-s) : ℝ) : ℂ) ^ (-2 : ℂ) by
      rw [Complex.ofReal_pow, show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num,
        Complex.cpow_neg, Complex.cpow_natCast, div_eq_mul_inv]]
  have hpow_e : (Real.exp (-s) : ℂ) ^ (w - 1) * (Real.exp (-s) : ℂ) =
      Complex.exp (-w * (s : ℂ)) := by
    conv_lhs => rhs; rw [← Complex.cpow_one (Real.exp (-s) : ℂ)]
    conv_rhs => rw [show (-w * (s : ℂ)) = (w * (-s : ℂ)) by ring]
    rw [← Complex.cpow_add _ _ hexp_neg_ne,
      sub_add_cancel, Complex.cpow_def_of_ne_zero hexp_neg_ne, ← Complex.ofReal_log hexp_neg_pos.le,
      Real.log_exp, Complex.ofReal_neg, mul_comm]
  have hpow_u : ((1 - Real.exp (-s) : ℝ) : ℂ) ^ (w + 1 / 2) *
      (((1 - Real.exp (-s) : ℝ) : ℂ) ^ (w - 1))⁻¹ *
      ((1 - Real.exp (-s) : ℝ) : ℂ) ^ (-2 : ℂ) =
      (((1 - Real.exp (-s)) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.cpow_neg, ← Complex.cpow_add _ _ hu_ne, ← Complex.cpow_add _ _ hu_ne,
      Complex.ofReal_cpow hu.le]
    congr 1; push_cast; ring
  calc (Real.exp (-s) : ℂ) * ((1 - Real.exp (-s) : ℝ) : ℂ) ^ (-2 : ℂ) *
        ((Real.exp (-s) : ℂ) ^ (w - 1) / ((1 - Real.exp (-s) : ℝ) : ℂ) ^ (w - 1) /
          (1 / ((1 - Real.exp (-s) : ℝ) : ℂ) ^ (w + 1 / 2)))
      = ((Real.exp (-s) : ℂ) ^ (w - 1) * (Real.exp (-s) : ℂ)) *
          (((1 - Real.exp (-s) : ℝ) : ℂ) ^ (w + 1 / 2) *
            (((1 - Real.exp (-s) : ℝ) : ℂ) ^ (w - 1))⁻¹ *
            ((1 - Real.exp (-s) : ℝ) : ℂ) ^ (-2 : ℂ)) := by
        simp only [one_div, div_inv_eq_mul]; ring
    _ = Complex.exp (-w * (s : ℂ)) * (((1 - Real.exp (-s)) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) := by
        rw [hpow_e, hpow_u]

private lemma integrableOn_betaExpKer {x : ℝ} (hx : 0 < x) :
    IntegrableOn (betaExpKer x) (Set.Ioi 0) := by
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    ext s; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hs; rcases le_or_gt s 1 with h | h
      · exact Or.inl ⟨hs, h⟩
      · exact Or.inr h
    · rintro (⟨hs, _⟩ | hs)
      · exact hs
      · linarith
  rw [hsplit]
  have hcont : ContinuousOn (betaExpKer x) (Set.Ioi 0) := fun s (hs : 0 < s) ↦ by
    have hpow : ContinuousOn (fun t : ℝ ↦ (1 - Real.exp (-t)) ^ (-1 / 2 : ℝ)) (Set.Ioi 0) :=
      (continuousOn_const.fun_sub
        (Real.continuous_exp.comp continuous_neg).continuousOn).rpow_const
        fun t (ht : 0 < t) ↦ Or.inl (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).ne'
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      hpow) s hs
  have h1 : IntegrableOn (betaExpKer x) (Set.Ioc 0 1) := by
    have hdom : IntegrableOn (fun s : ℝ ↦ Real.sqrt 2 * s ^ (-1 / 2 : ℝ)) (Set.Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (by norm_num : (-1 : ℝ) < -1 / 2)).1.const_mul (Real.sqrt 2)
    refine hdom.mono' ((hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs ↦ ?_))
    have hu_low : s / 2 ≤ 1 - Real.exp (-s) := by
      have hex : 1 + s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
      have hinv : Real.exp (-s) ≤ 1 / (1 + s) := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (by linarith [hs.1]) hex
      have h2 : s / 2 ≤ s / (1 + s) := div_le_div_of_nonneg_left hs.1.le (by linarith [hs.1])
        (by linarith [hs.2])
      have h3 : s / (1 + s) ≤ 1 - Real.exp (-s) := by
        have h1s : 1 + s ≠ 0 := by linarith [hs.1]
        linarith [show 1 - 1 / (1 + s) = s / (1 + s) by field_simp [h1s]; ring]
      exact h2.trans h3
    have hker_pos : 0 ≤ betaExpKer x s :=
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by linarith [hs.1]) _)
    rw [Real.norm_of_nonneg hker_pos]
    calc Real.exp (-x * s) * (1 - Real.exp (-s)) ^ (-1 / 2 : ℝ)
        ≤ 1 * (s / 2) ^ (-1 / 2 : ℝ) := by
          refine mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith [hs.1])) ?_
            (Real.rpow_nonneg (by linarith [hs.1]) _) zero_le_one
          exact Real.rpow_le_rpow_of_nonpos (div_pos hs.1 two_pos) hu_low (by norm_num)
      _ = Real.sqrt 2 * s ^ (-1 / 2 : ℝ) := by
          rw [one_mul, div_eq_mul_inv, Real.mul_rpow hs.1.le (by positivity),
            show (2 : ℝ)⁻¹ ^ (-1 / 2 : ℝ) = Real.sqrt 2 by
              rw [← Real.rpow_neg_one, ← Real.rpow_mul (by norm_num), Real.sqrt_eq_rpow]; norm_num,
            mul_comm]
  have h2 : IntegrableOn (betaExpKer x) (Set.Ioi 1) := by
    have hc : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have hdom : IntegrableOn (fun s : ℝ ↦ Real.exp (-x * s) * (1 - Real.exp (-1)) ^ (-1 / 2 : ℝ))
        (Set.Ioi 1) := (integrableOn_exp_mul_Ioi (by linarith : -x < 0) 1).mul_const _
    refine hdom.mono' ((hcont.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
      measurableSet_Ioi) ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall fun s (hs : 1 < s) ↦ ?_))
    have hu : 1 - Real.exp (-1) ≤ 1 - Real.exp (-s) := by gcongr
    have hker_pos : 0 ≤ betaExpKer x s :=
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by linarith) _)
    rw [Real.norm_of_nonneg hker_pos]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hc hu (by norm_num)) (Real.exp_pos _).le
  exact h1.union h2

private lemma hasDerivAt_betaExpKer {x s : ℝ} (hs : 0 < s) :
    HasDerivAt (betaExpKer x) (-betaExpKerNegDeriv x s) s := by
  have h1e : 0 < 1 - Real.exp (-s) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
  have hd1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-x * t)) (-x * Real.exp (-x * s)) s := by
    have hl : HasDerivAt (fun t : ℝ ↦ -x * t) (-x) s := by
      simpa using (hasDerivAt_id' s).const_mul (-x)
    simpa [mul_comm] using hl.exp
  have hd_u : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-s)) s := by
    have hd_e : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-s)) s :=
      ((hasDerivAt_id' s).fun_neg.exp).congr_deriv (by ring)
    exact ((hasDerivAt_const s (1 : ℝ)).fun_sub hd_e).congr_deriv (by ring)
  have hd2 := hd_u.rpow_const (p := (-1 / 2 : ℝ)) (Or.inl h1e.ne')
  refine (hd1.fun_mul hd2).congr_deriv ?_
  have hpow : (1 - Real.exp (-s)) ^ ((-1 / 2 : ℝ) - 1) = (1 - Real.exp (-s)) ^ (-3 / 2 : ℝ) := by
    congr 1; norm_num
  dsimp [betaExpKerNegDeriv]
  rw [hpow, show -(x + 1) * s = -x * s + -s by ring, Real.exp_add]
  ring

private lemma strictAntiOn_betaExpKerNegDeriv {x : ℝ} (hx : 0 < x) :
    StrictAntiOn (betaExpKerNegDeriv x) (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha0 : 0 < a := ha
  have hb0 : 0 < b := hb
  have hau : 0 < 1 - Real.exp (-a) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha0))
  have hbu : 0 < 1 - Real.exp (-b) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb0))
  have hu_lt : 1 - Real.exp (-a) < 1 - Real.exp (-b) := by gcongr
  have he1 : Real.exp (-x * b) < Real.exp (-x * a) := Real.exp_lt_exp.mpr (by nlinarith)
  have he2 : Real.exp (-(x + 1) * b) < Real.exp (-(x + 1) * a) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have hr1 : (1 - Real.exp (-b)) ^ (-1 / 2 : ℝ) < (1 - Real.exp (-a)) ^ (-1 / 2 : ℝ) :=
    Real.rpow_lt_rpow_of_neg hau hu_lt (by norm_num)
  have hr2 : (1 - Real.exp (-b)) ^ (-3 / 2 : ℝ) < (1 - Real.exp (-a)) ^ (-3 / 2 : ℝ) :=
    Real.rpow_lt_rpow_of_neg hau hu_lt (by norm_num)
  dsimp [betaExpKerNegDeriv]
  have hp1 : x * Real.exp (-x * b) * (1 - Real.exp (-b)) ^ (-1 / 2 : ℝ) <
      x * Real.exp (-x * a) * (1 - Real.exp (-a)) ^ (-1 / 2 : ℝ) :=
    mul_lt_mul' (mul_le_mul_of_nonneg_left he1.le hx.le) hr1 (Real.rpow_nonneg hbu.le _)
      (mul_pos hx (Real.exp_pos _))
  have hp2 : (1 / 2) * Real.exp (-(x + 1) * b) * (1 - Real.exp (-b)) ^ (-3 / 2 : ℝ) <
      (1 / 2) * Real.exp (-(x + 1) * a) * (1 - Real.exp (-a)) ^ (-3 / 2 : ℝ) :=
    mul_lt_mul' (mul_le_mul_of_nonneg_left he2.le (by norm_num)) hr2
      (Real.rpow_nonneg hbu.le _) (mul_pos (by norm_num) (Real.exp_pos _))
  linarith

private lemma strictAntiOn_betaExpKer {x : ℝ} (hx : 0 < x) :
    StrictAntiOn (betaExpKer x) (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha0 : 0 < a := ha
  have hb0 : 0 < b := hb
  have hau : 0 < 1 - Real.exp (-a) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha0))
  have hbu : 0 < 1 - Real.exp (-b) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb0))
  have hu_lt : 1 - Real.exp (-a) < 1 - Real.exp (-b) := by gcongr
  have he : Real.exp (-x * b) < Real.exp (-x * a) := Real.exp_lt_exp.mpr (by nlinarith)
  have hr : (1 - Real.exp (-b)) ^ (-1 / 2 : ℝ) < (1 - Real.exp (-a)) ^ (-1 / 2 : ℝ) :=
    Real.rpow_lt_rpow_of_neg hau hu_lt (by norm_num)
  dsimp [betaExpKer]
  exact mul_lt_mul' he.le hr (Real.rpow_nonneg hbu.le _) (Real.exp_pos _)

private lemma integrableOn_betaExp_complex {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun s : ℝ ↦
      Complex.exp (-z * (s : ℂ)) * (((1 - Real.exp (-s)) ^ (-1 / 2 : ℝ) : ℝ) : ℂ))
      (Set.Ioi 0) := by
  have hcont : ContinuousOn (fun s : ℝ ↦
      Complex.exp (-z * (s : ℂ)) * (((1 - Real.exp (-s)) ^ (-1 / 2 : ℝ) : ℝ) : ℂ))
      (Set.Ioi 0) := fun s (hs : 0 < s) ↦ by
    have hpow : ContinuousOn (fun t : ℝ ↦ (1 - Real.exp (-t)) ^ (-1 / 2 : ℝ)) (Set.Ioi 0) :=
      (continuousOn_const.fun_sub
        (Real.continuous_exp.comp continuous_neg).continuousOn).rpow_const
        fun t (ht : 0 < t) ↦
          Or.inl (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).ne'
    exact ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul
      (Complex.continuous_ofReal.continuousOn.comp hpow (mapsTo_univ _ _))) s hs
  refine (integrableOn_betaExpKer hz).mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s (hs : 0 < s) ↦ ?_))
  have hu0 : 0 ≤ 1 - Real.exp (-s) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.le))
  rw [norm_mul, Complex.norm_exp, show (-z * (s : ℂ)).re = -z.re * s by
      simp [Complex.mul_re],
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu0 _)]
  rfl

private lemma iUnion_Ioc_nat_mul {P : ℝ} (hP : 0 < P) :
    (⋃ k : ℕ, Set.Ioc ((k : ℝ) * P) (((k + 1 : ℕ) : ℝ) * P)) = Set.Ioi (0 : ℝ) := by
  ext s; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
  constructor
  · rintro ⟨k, hk1, _⟩; exact lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg k) hP.le) hk1
  · intro hs
    have hceil_pos : 0 < Nat.ceil (s / P) := Nat.ceil_pos.mpr (div_pos hs hP)
    refine ⟨Nat.ceil (s / P) - 1, ?_, ?_⟩
    · have hlt : (Nat.ceil (s / P) - 1 : ℕ) < Nat.ceil (s / P) := Nat.sub_lt hceil_pos zero_lt_one
      have h1 : ((Nat.ceil (s / P) - 1 : ℕ) : ℝ) < s / P := Nat.lt_ceil.mp hlt
      exact (lt_div_iff₀ hP).mp h1
    · have hsucc : Nat.ceil (s / P) - 1 + 1 = Nat.ceil (s / P) := Nat.sub_add_cancel hceil_pos
      rw [hsucc]
      exact (div_le_iff₀ hP).mp (Nat.le_ceil (s / P))

private lemma pairwise_disjoint_Ioc_nat_mul {P : ℝ} (hP : 0 < P) :
    Pairwise (Function.onFun Disjoint
      (fun k : ℕ ↦ Set.Ioc ((k : ℝ) * P) (((k + 1 : ℕ) : ℝ) * P))) := by
  have hlt_cases : ∀ a b : ℕ, a < b →
      Disjoint (Set.Ioc ((a : ℝ) * P) (((a + 1 : ℕ) : ℝ) * P))
        (Set.Ioc ((b : ℝ) * P) (((b + 1 : ℕ) : ℝ) * P)) := fun a b hab ↦ by
    rw [Set.disjoint_iff]
    rintro s ⟨hsa, hsb⟩
    have hle : ((a + 1 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    have h1 : s ≤ ((a + 1 : ℕ) : ℝ) * P := hsa.2
    have h2 : ((b : ℝ) * P) < s := hsb.1
    nlinarith [mul_le_mul_of_nonneg_right hle hP.le]
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact hlt_cases i j hlt
  · exact (hlt_cases j i hlt).symm

/-- Strict positivity of `Re(Complex.Gamma w / Complex.Gamma (w + 1 / 2))` on `0 < w.re`. -/
theorem re_gamma_div_gamma_add_half_pos {w : ℂ} (hw : 0 < w.re) :
    0 < (Complex.Gamma w / Complex.Gamma (w + 1 / 2)).re := by
  have hpi_half : Complex.Gamma (1 / 2) = (Real.sqrt Real.pi : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.Gamma_ofReal,
      Real.Gamma_one_half_eq]
  have hsq_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  suffices hpos : 0 < (Complex.Gamma w * Complex.Gamma (1 / 2) / Complex.Gamma (w + 1 / 2)).re by
    rw [hpi_half, mul_div_right_comm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero] at hpos
    exact pos_of_mul_pos_left hpos hsq_pos.le
  suffices hpos_im : ∀ {z : ℂ}, 0 < z.re → 0 ≤ z.im →
      0 < (Complex.Gamma z * Complex.Gamma (1 / 2) / Complex.Gamma (z + 1 / 2)).re by
    rcases le_or_gt 0 w.im with him | him
    · exact hpos_im hw him
    · have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
      have hconj : Complex.Gamma (starRingEnd ℂ w) * Complex.Gamma (1 / 2) /
          Complex.Gamma (starRingEnd ℂ w + 1 / 2) =
          starRingEnd ℂ (Complex.Gamma w * Complex.Gamma (1 / 2) / Complex.Gamma (w + 1 / 2)) := by
        have hG12 : starRingEnd ℂ (Complex.Gamma (1 / 2)) = Complex.Gamma (1 / 2) := by
          rw [hpi_half, Complex.conj_ofReal]
        conv_rhs =>
          rw [map_div₀, map_mul, hG12, ← Complex.Gamma_conj, ← Complex.Gamma_conj,
            map_add, hhalf]
      have hre := hpos_im (z := starRingEnd ℂ w) (by simpa only [Complex.conj_re] using hw)
        (by rw [Complex.conj_im]; linarith)
      rw [hconj, Complex.conj_re] at hre
      exact hre
  intro z hz hzim
  rcases eq_or_lt_of_le hzim with hy0 | hy
  · have hz_eq : z = (z.re : ℂ) := Complex.ext rfl hy0.symm
    rw [hz_eq, show ((z.re : ℂ) + 1 / 2) = ((z.re + 1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.Gamma_ofReal, hpi_half, Complex.Gamma_ofReal, ← Complex.ofReal_mul,
      ← Complex.ofReal_div, Complex.ofReal_re]
    exact div_pos (mul_pos (Real.Gamma_pos_of_pos hz) hsq_pos)
      (Real.Gamma_pos_of_pos (by linarith))
  · set x : ℝ := z.re
    set y : ℝ := z.im
    rw [betaIntegral_one_half_eq_exp_Ioi hz]
    have hg_int := integrableOn_betaExp_complex hz
    have hpt_re : ∀ s : ℝ,
        Complex.reCLM (Complex.exp (-z * (s : ℂ)) *
            (((1 - Real.exp (-s)) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) =
          betaExpKer x s * Real.cos (y * s) := fun s ↦ by
      rw [Complex.reCLM_apply, show -z * (s : ℂ) = ((-x * s : ℝ) : ℂ) +
          ((-(y * s) : ℝ) : ℂ) * Complex.I by
        apply Complex.ext <;> simp [x, y, Complex.mul_re, Complex.mul_im]]
      rw [Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
      simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
        sub_zero, add_zero, mul_one, Real.cos_neg, betaExpKer]
      ring
    have hre_int : (∫ s in Set.Ioi (0 : ℝ),
        Complex.exp (-z * (s : ℂ)) * (((1 - Real.exp (-s)) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)).re =
        ∫ s in Set.Ioi (0 : ℝ), betaExpKer x s * Real.cos (y * s) := by
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hg_int]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ hpt_re s
    rw [hre_int]
    have hcos_int : IntegrableOn (fun s : ℝ ↦ betaExpKer x s * Real.cos (y * s)) (Set.Ioi 0) :=
      (Complex.reCLM.integrable_comp hg_int).congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s _ ↦ hpt_re s)
    set T : ℝ := Real.pi / (2 * y)
    set P : ℝ := 4 * T
    have hT : 0 < T := div_pos Real.pi_pos (by positivity)
    have hP : 0 < P := by positivity
    have hP_eq : y * P = 2 * Real.pi := by dsimp [P, T]; field_simp [hy.ne']; ring
    have hT_eq : y * T = Real.pi / 2 := by dsimp [T]; field_simp [hy.ne']
    let S : ℕ → Set ℝ := fun k ↦ Set.Ioc ((k : ℝ) * P) (((k + 1 : ℕ) : ℝ) * P)
    have hU : (⋃ k : ℕ, S k) = Set.Ioi (0 : ℝ) := iUnion_Ioc_nat_mul hP
    have hdisj : Pairwise (Function.onFun Disjoint S) := pairwise_disjoint_Ioc_nat_mul hP
    have hhas : HasSum (fun k : ℕ ↦ ∫ s in S k, betaExpKer x s * Real.cos (y * s))
        (∫ s in Set.Ioi (0 : ℝ), betaExpKer x s * Real.cos (y * s)) := by
      rw [← hU]
      exact MeasureTheory.hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj
        (hU ▸ hcos_int)
    have hk_pos : ∀ k : ℕ, 0 < ∫ s in S k, betaExpKer x s * Real.cos (y * s) := fun k ↦ by
      set a : ℝ := (k : ℝ) * P
      have ha_nn : 0 ≤ a := mul_nonneg (Nat.cast_nonneg k) hP.le
      have hSk : S k = Set.Ioc a (a + 4 * T) := by
        dsimp [S, a]; push_cast; rw [show (k : ℝ) * P + 4 * T = ((k : ℝ) + 1) * P by
          dsimp [P]; ring]
      rw [hSk, ← intervalIntegral.integral_of_le (by linarith)]
      let g : ℝ → ℝ := fun s ↦ betaExpKer x s * Real.cos (y * s)
      have h_int_sub : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → IntervalIntegrable g volume u v :=
        fun {u v} hu huv ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr
          (hcos_int.mono_set fun s hs ↦ lt_of_le_of_lt hu hs.1)
      have h01 := h_int_sub ha_nn (by linarith : a ≤ a + T)
      have h12 := h_int_sub (by linarith : 0 ≤ a + T) (by linarith : a + T ≤ a + 2 * T)
      have h23 := h_int_sub (by linarith : 0 ≤ a + 2 * T) (by linarith : a + 2 * T ≤ a + 3 * T)
      have h34 := h_int_sub (by linarith : 0 ≤ a + 3 * T) (by linarith : a + 3 * T ≤ a + 4 * T)
      have hsplit : ∫ s in a..(a + 4 * T), g s =
          (∫ s in a..(a + T), g s) + (∫ s in (a + T)..(a + 2 * T), g s) +
            ((∫ s in (a + 2 * T)..(a + 3 * T), g s) + (∫ s in (a + 3 * T)..(a + 4 * T), g s)) := by
        rw [intervalIntegral.integral_add_adjacent_intervals h01 h12,
          intervalIntegral.integral_add_adjacent_intervals h23 h34,
          intervalIntegral.integral_add_adjacent_intervals (h01.trans h12) (h23.trans h34)]
      have hi0 : ∫ s in a..(a + T), g s = ∫ u in (0 : ℝ)..T, g (u + a) := by
        have h := (intervalIntegral.integral_comp_add_right (a := 0) (b := T) g a).symm
        rwa [zero_add, add_comm T a] at h
      have hi1 : ∫ s in (a + T)..(a + 2 * T), g s = ∫ u in (0 : ℝ)..T, g (a + 2 * T - u) := by
        have h := (intervalIntegral.integral_comp_sub_left (a := 0) (b := T) g (a + 2 * T)).symm
        rwa [sub_zero, show a + 2 * T - T = a + T by ring] at h
      have hi2 : ∫ s in (a + 2 * T)..(a + 3 * T), g s =
          ∫ u in (0 : ℝ)..T, g (u + (a + 2 * T)) := by
        have h := (intervalIntegral.integral_comp_add_right (a := 0) (b := T) g (a + 2 * T)).symm
        rwa [zero_add, show T + (a + 2 * T) = a + 3 * T by ring] at h
      have hi3 : ∫ s in (a + 3 * T)..(a + 4 * T), g s = ∫ u in (0 : ℝ)..T, g (a + 4 * T - u) := by
        have h := (intervalIntegral.integral_comp_sub_left (a := 0) (b := T) g (a + 4 * T)).symm
        rwa [sub_zero, show a + 4 * T - T = a + 3 * T by ring] at h
      have h_ii0 : IntervalIntegrable (fun u ↦ g (u + a)) volume 0 T := by
        have h := h01.comp_add_right a
        rwa [sub_self, add_sub_cancel_left] at h
      have h_ii1 : IntervalIntegrable (fun u ↦ g (a + 2 * T - u)) volume 0 T := by
        have h := (h12.comp_sub_left (a + 2 * T)).symm
        rwa [show a + 2 * T - (a + T) = T by ring,
          show a + 2 * T - (a + 2 * T) = 0 by ring] at h
      have h_ii2 : IntervalIntegrable (fun u ↦ g (u + (a + 2 * T))) volume 0 T := by
        have h := h23.comp_add_right (a + 2 * T)
        rwa [sub_self, show a + 3 * T - (a + 2 * T) = T by ring] at h
      have h_ii3 : IntervalIntegrable (fun u ↦ g (a + 4 * T - u)) volume 0 T := by
        have h := (h34.comp_sub_left (a + 4 * T)).symm
        rwa [show a + 4 * T - (a + 3 * T) = T by ring,
          show a + 4 * T - (a + 4 * T) = 0 by ring] at h
      rw [hsplit, hi0, hi1, hi2, hi3, ← intervalIntegral.integral_add h_ii0 h_ii1,
        ← intervalIntegral.integral_add h_ii2 h_ii3,
        ← intervalIntegral.integral_add (h_ii0.add h_ii1) (h_ii2.add h_ii3)]
      let H : ℝ → ℝ := fun u ↦ (betaExpKer x (u + a) - betaExpKer x (a + 2 * T - u) -
        betaExpKer x (u + (a + 2 * T)) + betaExpKer x (a + 4 * T - u)) * Real.cos (y * u)
      have h_H_eq : (fun u : ℝ ↦ g (u + a) + g (a + 2 * T - u) +
          (g (u + (a + 2 * T)) + g (a + 4 * T - u))) = H := by
        ext u
        have hya : y * a = (k : ℝ) * (2 * Real.pi) := by dsimp [a]; rw [mul_left_comm, hP_eq]
        have hc0 : Real.cos (y * (u + a)) = Real.cos (y * u) := by
          rw [show y * (u + a) = y * u + (k : ℝ) * (2 * Real.pi) by linarith [hya],
            Real.cos_add_nat_mul_two_pi]
        have hc1 : Real.cos (y * (a + 2 * T - u)) = -Real.cos (y * u) := by
          rw [show y * (a + 2 * T - u) = (Real.pi - y * u) + (k : ℝ) * (2 * Real.pi) by
            linarith [hya, hT_eq], Real.cos_add_nat_mul_two_pi, Real.cos_pi_sub]
        have hc2 : Real.cos (y * (u + (a + 2 * T))) = -Real.cos (y * u) := by
          rw [show y * (u + (a + 2 * T)) = (y * u + Real.pi) + (k : ℝ) * (2 * Real.pi) by
            linarith [hya, hT_eq], Real.cos_add_nat_mul_two_pi, Real.cos_add_pi]
        have hc3 : Real.cos (y * (a + 4 * T - u)) = Real.cos (y * u) := by
          rw [show y * (a + 4 * T - u) = (2 * Real.pi - y * u) + (k : ℝ) * (2 * Real.pi) by
            linarith [hya, hT_eq], Real.cos_add_nat_mul_two_pi, Real.cos_two_pi_sub]
        dsimp [g, H]; rw [hc0, hc1, hc2, hc3]; ring
      have h_iiH : IntervalIntegrable H volume 0 T := by
        rw [← h_H_eq]; exact (h_ii0.add h_ii1).add (h_ii2.add h_ii3)
      rw [h_H_eq, intervalIntegral.integral_of_le hT.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hH_pos : ∀ u ∈ Set.Ioo (0 : ℝ) T, 0 < H u := fun u hu ↦ by
        have hu0 : 0 < u := hu.1
        have huT : u < T := hu.2
        have hlen : 0 < 2 * T - 2 * u := by linarith
        have hcont_F : ∀ {p q : ℝ}, 0 < p → p ≤ q → ContinuousOn (betaExpKer x) (Set.Icc p q) :=
          fun {p q} hp _ s hs ↦ by
            have hs0 : 0 < s := lt_of_lt_of_le hp hs.1
            exact (hasDerivAt_betaExpKer hs0).continuousAt.continuousWithinAt
        have hd_F : ∀ {p q : ℝ}, 0 < p → ∀ s ∈ Set.Ioo p q,
            HasDerivAt (betaExpKer x) (-betaExpKerNegDeriv x s) s := fun {p q} hp s hs ↦
          hasDerivAt_betaExpKer (lt_trans hp hs.1)
        obtain ⟨c₁, hc₁, hslope1⟩ := exists_hasDerivAt_eq_slope (betaExpKer x)
          (-betaExpKerNegDeriv x) (by linarith : u + a < a + 2 * T - u)
          (hcont_F (by linarith) (by linarith)) (hd_F (by linarith))
        obtain ⟨c₂, hc₂, hslope2⟩ := exists_hasDerivAt_eq_slope (betaExpKer x)
          (-betaExpKerNegDeriv x) (by linarith : u + (a + 2 * T) < a + 4 * T - u)
          (hcont_F (by linarith) (by linarith)) (hd_F (by linarith))
        have hdiff1 : betaExpKer x (u + a) - betaExpKer x (a + 2 * T - u) =
            betaExpKerNegDeriv x c₁ * (2 * T - 2 * u) := by
          have hsub : (a + 2 * T - u) - (u + a) = 2 * T - 2 * u := by ring
          rw [hsub] at hslope1
          have hmul := (eq_div_iff hlen.ne').mp hslope1
          dsimp only [Pi.neg_apply] at hmul
          linarith
        have hdiff2 : betaExpKer x (u + (a + 2 * T)) - betaExpKer x (a + 4 * T - u) =
            betaExpKerNegDeriv x c₂ * (2 * T - 2 * u) := by
          have hsub : (a + 4 * T - u) - (u + (a + 2 * T)) = 2 * T - 2 * u := by ring
          rw [hsub] at hslope2
          have hmul := (eq_div_iff hlen.ne').mp hslope2
          dsimp only [Pi.neg_apply] at hmul
          linarith
        have hc_lt : c₁ < c₂ := by linarith [hc₁.2, hc₂.1]
        have hc1_pos : (c₁ : ℝ) ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith [hc₁.1])
        have hc2_pos : (c₂ : ℝ) ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith [hc₂.1])
        have hanti : betaExpKerNegDeriv x c₂ < betaExpKerNegDeriv x c₁ :=
          strictAntiOn_betaExpKerNegDeriv hz hc1_pos hc2_pos hc_lt
        have hcos : 0 < Real.cos (y * u) := Real.cos_pos_of_mem_Ioo
          ⟨by nlinarith [Real.pi_pos], by nlinarith [hT_eq]⟩
        dsimp [H]
        rw [show betaExpKer x (u + a) - betaExpKer x (a + 2 * T - u) -
            betaExpKer x (u + (a + 2 * T)) + betaExpKer x (a + 4 * T - u) =
            (betaExpKer x (u + a) - betaExpKer x (a + 2 * T - u)) -
            (betaExpKer x (u + (a + 2 * T)) - betaExpKer x (a + 4 * T - u)) by ring,
          hdiff1, hdiff2, ← sub_mul]
        exact mul_pos (mul_pos (sub_pos.mpr hanti) hlen) hcos
      have hH_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 T)] H :=
        (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u hu ↦ (hH_pos u hu).le)
      rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hH_nonneg
        (h_iiH.1.mono_set Set.Ioo_subset_Ioc_self)]
      have hsub : Set.Ioo (0 : ℝ) T ⊆ Function.support H ∩ Set.Ioo 0 T :=
        fun u hu ↦ ⟨(hH_pos u hu).ne', hu⟩
      exact lt_of_lt_of_le (by simpa [Real.volume_Ioo] using hT) (MeasureTheory.measure_mono hsub)
    have hsum_pos := sum_le_hasSum ({0} : Finset ℕ) (fun k _ ↦ (hk_pos k).le) hhas
    simp only [Finset.sum_singleton] at hsum_pos
    exact lt_of_lt_of_le (hk_pos 0) hsum_pos

/-- Nonpositivity of `Im(Complex.Gamma w / Complex.Gamma (w + 1 / 2))` on `0 < w.re` and
`0 ≤ w.im`. -/
theorem im_gamma_div_gamma_add_half_nonpos {w : ℂ} (hw : 0 < w.re) (hw_im : 0 ≤ w.im) :
    (Complex.Gamma w / Complex.Gamma (w + 1 / 2)).im ≤ 0 := by
  have hpi_half : Complex.Gamma (1 / 2) = (Real.sqrt Real.pi : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.Gamma_ofReal,
      Real.Gamma_one_half_eq]
  have hsq_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rcases eq_or_lt_of_le hw_im with hy0 | hy
  · have hw_eq : w = (w.re : ℂ) := Complex.ext rfl hy0.symm
    rw [hw_eq, show ((w.re : ℂ) + 1 / 2) = ((w.re + 1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_div, Complex.ofReal_im]
  · suffices hneg : (Complex.Gamma w * Complex.Gamma (1 / 2) /
        Complex.Gamma (w + 1 / 2)).im < 0 by
      rw [hpi_half, mul_div_right_comm, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_add] at hneg
      have hdiv := div_neg_of_neg_of_pos hneg hsq_pos
      rw [mul_div_cancel_right₀ _ hsq_pos.ne'] at hdiv
      exact hdiv.le
    set x : ℝ := w.re
    set y : ℝ := w.im
    rw [betaIntegral_one_half_eq_exp_Ioi hw]
    have hg_int := integrableOn_betaExp_complex hw
    have hpt_im : ∀ s : ℝ,
        (-Complex.imCLM) (Complex.exp (-w * (s : ℂ)) *
            (((1 - Real.exp (-s)) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) =
          betaExpKer x s * Real.sin (y * s) := fun s ↦ by
      rw [neg_apply, Complex.imCLM_apply,
        show -w * (s : ℂ) = ((-x * s : ℝ) : ℂ) + ((-(y * s) : ℝ) : ℂ) * Complex.I by
          apply Complex.ext <;> simp [x, y, Complex.mul_re, Complex.mul_im],
        Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
      simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
        sub_zero, add_zero, mul_one, Real.sin_neg, betaExpKer]
      ring
    have him_int : -(∫ s in Set.Ioi (0 : ℝ),
        Complex.exp (-w * (s : ℂ)) * (((1 - Real.exp (-s)) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)).im =
        ∫ s in Set.Ioi (0 : ℝ), betaExpKer x s * Real.sin (y * s) := by
      rw [← Complex.imCLM_apply, ← neg_apply,
        ← (-Complex.imCLM).integral_comp_comm hg_int]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ hpt_im s
    suffices hpos : 0 < ∫ s in Set.Ioi (0 : ℝ), betaExpKer x s * Real.sin (y * s) by
      linarith
    have hsin_int : IntegrableOn (fun s : ℝ ↦ betaExpKer x s * Real.sin (y * s)) (Set.Ioi 0) :=
      ((-Complex.imCLM).integrable_comp hg_int).congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s _ ↦ hpt_im s)
    set T : ℝ := Real.pi / y
    set P : ℝ := 2 * T
    have hT : 0 < T := div_pos Real.pi_pos hy
    have hP : 0 < P := by positivity
    have hP_eq : y * P = 2 * Real.pi := by dsimp [P, T]; field_simp [hy.ne']
    have hT_eq : y * T = Real.pi := by dsimp [T]; field_simp [hy.ne']
    let S : ℕ → Set ℝ := fun k ↦ Set.Ioc ((k : ℝ) * P) (((k + 1 : ℕ) : ℝ) * P)
    have hU : (⋃ k : ℕ, S k) = Set.Ioi (0 : ℝ) := iUnion_Ioc_nat_mul hP
    have hdisj : Pairwise (Function.onFun Disjoint S) := pairwise_disjoint_Ioc_nat_mul hP
    have hhas : HasSum (fun k : ℕ ↦ ∫ s in S k, betaExpKer x s * Real.sin (y * s))
        (∫ s in Set.Ioi (0 : ℝ), betaExpKer x s * Real.sin (y * s)) := by
      rw [← hU]
      exact MeasureTheory.hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj
        (hU ▸ hsin_int)
    have hk_pos : ∀ k : ℕ, 0 < ∫ s in S k, betaExpKer x s * Real.sin (y * s) := fun k ↦ by
      set a : ℝ := (k : ℝ) * P
      have ha_nn : 0 ≤ a := mul_nonneg (Nat.cast_nonneg k) hP.le
      have hSk : S k = Set.Ioc a (a + 2 * T) := by
        dsimp [S, a]; push_cast; rw [show (k : ℝ) * P + 2 * T = ((k : ℝ) + 1) * P by
          dsimp [P]; ring]
      rw [hSk, ← intervalIntegral.integral_of_le (by linarith)]
      let g : ℝ → ℝ := fun s ↦ betaExpKer x s * Real.sin (y * s)
      have h_int_sub : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → IntervalIntegrable g volume u v :=
        fun {u v} hu huv ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr
          (hsin_int.mono_set fun s hs ↦ lt_of_le_of_lt hu hs.1)
      have h01 := h_int_sub ha_nn (by linarith : a ≤ a + T)
      have h12 := h_int_sub (by linarith : 0 ≤ a + T) (by linarith : a + T ≤ a + 2 * T)
      have hi0 : ∫ s in a..(a + T), g s = ∫ u in (0 : ℝ)..T, g (u + a) := by
        have h := (intervalIntegral.integral_comp_add_right (a := 0) (b := T) g a).symm
        rwa [zero_add, add_comm T a] at h
      have hi1 : ∫ s in (a + T)..(a + 2 * T), g s = ∫ u in (0 : ℝ)..T, g (u + (a + T)) := by
        have h := (intervalIntegral.integral_comp_add_right (a := 0) (b := T) g (a + T)).symm
        rwa [zero_add, show T + (a + T) = a + 2 * T by ring] at h
      have h_ii0 : IntervalIntegrable (fun u ↦ g (u + a)) volume 0 T := by
        have h := h01.comp_add_right a
        rwa [sub_self, add_sub_cancel_left] at h
      have h_ii1 : IntervalIntegrable (fun u ↦ g (u + (a + T))) volume 0 T := by
        have h := h12.comp_add_right (a + T)
        rwa [sub_self, show a + 2 * T - (a + T) = T by ring] at h
      rw [← intervalIntegral.integral_add_adjacent_intervals h01 h12, hi0, hi1,
        ← intervalIntegral.integral_add h_ii0 h_ii1]
      let H : ℝ → ℝ := fun u ↦
        (betaExpKer x (u + a) - betaExpKer x (u + (a + T))) * Real.sin (y * u)
      have h_H_eq : (fun u : ℝ ↦ g (u + a) + g (u + (a + T))) = H := by
        ext u
        have hya : y * a = (k : ℝ) * (2 * Real.pi) := by dsimp [a]; rw [mul_left_comm, hP_eq]
        have hs0 : Real.sin (y * (u + a)) = Real.sin (y * u) := by
          rw [show y * (u + a) = y * u + (k : ℝ) * (2 * Real.pi) by linarith [hya],
            Real.sin_add_nat_mul_two_pi]
        have hs1 : Real.sin (y * (u + (a + T))) = -Real.sin (y * u) := by
          rw [show y * (u + (a + T)) = (y * u + Real.pi) + (k : ℝ) * (2 * Real.pi) by
              linarith [hya, hT_eq],
            Real.sin_add_nat_mul_two_pi, Real.sin_add_pi]
        dsimp [g, H]; rw [hs0, hs1]; ring
      have h_iiH : IntervalIntegrable H volume 0 T := by rw [← h_H_eq]; exact h_ii0.add h_ii1
      rw [h_H_eq, intervalIntegral.integral_of_le hT.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hH_pos : ∀ u ∈ Set.Ioo (0 : ℝ) T, 0 < H u := fun u hu ↦ by
        have h1_pos : (u + a : ℝ) ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith [hu.1])
        have h2_pos : (u + (a + T) : ℝ) ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith [hu.1])
        have hdiff : 0 < betaExpKer x (u + a) - betaExpKer x (u + (a + T)) :=
          sub_pos.mpr (strictAntiOn_betaExpKer hw h1_pos h2_pos (by linarith))
        have hsin : 0 < Real.sin (y * u) :=
          Real.sin_pos_of_pos_of_lt_pi (mul_pos hy hu.1) (by nlinarith [hu.2, hT_eq])
        exact mul_pos hdiff hsin
      have hH_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 T)] H :=
        (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u hu ↦ (hH_pos u hu).le)
      rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hH_nonneg
        (h_iiH.1.mono_set Set.Ioo_subset_Ioc_self)]
      exact lt_of_lt_of_le (by simpa [Real.volume_Ioo] using hT)
        (MeasureTheory.measure_mono fun u hu ↦ ⟨(hH_pos u hu).ne', hu⟩)
    have hsum_pos := sum_le_hasSum ({0} : Finset ℕ) (fun k _ ↦ (hk_pos k).le) hhas
    simp only [Finset.sum_singleton] at hsum_pos
    exact lt_of_lt_of_le (hk_pos 0) hsum_pos

end Papers.arxiv_2306_12565
