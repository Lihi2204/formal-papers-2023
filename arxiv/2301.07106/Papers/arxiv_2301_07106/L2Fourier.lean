module

/- Source paper attribution (adapted work): Tristram de Piro, "Non Oscillatory Functions and A
Fourier Inversion Theorem for Some Functions of Very Moderate Decrease", arXiv:2301.07106
(https://arxiv.org/abs/2301.07106), Copyright © 2023 Tristram de Piro, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5);
this Lean 4 formalization is an AI-generated adaptation without endorsement by the author. -/

public import Papers.arxiv_2301_07106.Defs

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# $L^2$ Plancherel Fourier Transform and Subsequence Convergence

This module defines the canonical $L^2(\mathbb{R}; \mathbb{C})$ Plancherel Fourier transform
`l2Fourier` for functions of very moderate decrease, establishes norm preservation, `L²` truncated
convergence, and dyadic-rate a.e. subsequence convergence, together with
symmetric truncated integration by parts and a.e. identification with `improperFourier`.

## Main declarations

* `l2Fourier`, `truncOnIoo`, `truncOnIoo_integrable`, `truncOnIoo_memLp_two`, `limit`:
  canonical $L^2(\mathbb{R}; \mathbb{C})$ Plancherel transform for functions of very moderate
  decrease, norm preservation, and dyadic-rate a.e. truncated convergence.
* `symmTruncFourier_deriv_ibp`, `improperFourier_eq_l2Fourier_ae_of_tendsto`,
  `improperFourier_meas_of_ae_eq`: integration-by-parts and a.e. identification helpers for
  improper and `L²` Fourier transforms.

## Source correspondence

* `main.tex` (`arXiv:2301.07106`):
  * `\label{limit}`: `l2Fourier`, `limit`.
  * `\label{ae}`: `l2Fourier` a.e. representative used in `\label{riemannlebesgue5new}` and
    `\label{improvement}`.

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory Filter
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2301_07106

/-- The canonical $L^2(\mathbb{R}; \mathbb{C})$ Plancherel representative of the Fourier transform
of a real function `f` of very moderate decrease. -/
@[expose] def l2Fourier (f : ℝ → ℝ) (hf : IsVeryModerateDecrease f) :
    Lp (α := ℝ) ℂ 2 volume :=
  MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ
    (hf.memLp_two_ofReal_complex.toLp (fun x : ℝ ↦ (f x : ℂ)))

/-- Definitional characterization of `l2Fourier`. -/
theorem l2Fourier_def (f : ℝ → ℝ) (hf : IsVeryModerateDecrease f) :
    l2Fourier f hf =
      MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ
        (hf.memLp_two_ofReal_complex.toLp (fun x : ℝ ↦ (f x : ℂ))) :=
  rfl

/-- Applying the inverse Bochner--Plancherel equivalence to `l2Fourier f hf` recovers `f` in
`L²(ℝ; ℂ)`. -/
theorem bochnerPlancherelEquiv_symm_l2Fourier {f : ℝ → ℝ} (hf : IsVeryModerateDecrease f) :
    (MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ).symm (l2Fourier f hf) =
      hf.memLp_two_ofReal_complex.toLp (fun x : ℝ ↦ (f x : ℂ)) := by
  rw [l2Fourier_def]
  exact (MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ).symm_apply_apply _

/-- Symmetric truncation `f · 1_{(-r, r)}` viewed in `ℝ → ℂ`. -/
def truncOnIoo (f : ℝ → ℝ) (r : ℝ) : ℝ → ℂ :=
  Set.indicator (Set.Ioo (-r) r) (fun x : ℝ ↦ (f x : ℂ))

/-- For any `f` of very moderate decrease and radius `r`, `truncOnIoo f r` is integrable on `ℝ`. -/
theorem truncOnIoo_integrable {f : ℝ → ℝ} (hf : IsVeryModerateDecrease f) (r : ℝ) :
    Integrable (truncOnIoo f r) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ (f x : ℂ)) (Set.Icc (-r) r) :=
    (Complex.continuous_ofReal.comp hf.continuous).continuousOn
  have hint_Icc : IntegrableOn (fun x : ℝ ↦ (f x : ℂ)) (Set.Icc (-r) r) volume :=
    hcont.integrableOn_Icc
  have hint_Ioo : IntegrableOn (fun x : ℝ ↦ (f x : ℂ)) (Set.Ioo (-r) r) volume :=
    hint_Icc.mono_set Set.Ioo_subset_Icc_self
  exact (integrable_indicator_iff measurableSet_Ioo).mpr hint_Ioo

/-- For any `f` of very moderate decrease and radius `r`, `truncOnIoo f r` belongs to `L²(ℝ; ℂ)`. -/
theorem truncOnIoo_memLp_two {f : ℝ → ℝ} (hf : IsVeryModerateDecrease f) (r : ℝ) :
    MemLp (truncOnIoo f r) 2 := by
  have hdom := hf.memLp_two_ofReal_complex
  refine hdom.mono ?_ (.of_forall fun x ↦ ?_)
  · exact ((Complex.continuous_ofReal.comp hf.continuous).aestronglyMeasurable.indicator
      measurableSet_Ioo)
  · by_cases hx : x ∈ Set.Ioo (-r) r
    · simp [truncOnIoo, Set.indicator_of_mem hx]
    · simp [truncOnIoo, Set.indicator_of_notMem hx]

/-- The Bochner--Fourier transform of the cutoff `truncOnIoo f r` (`0 ≤ r`) coincides with
`symmTruncFourier f r` everywhere. -/
theorem bochnerFourier_truncOnIoo_eq_symmTruncFourier {f : ℝ → ℝ} (r : ℝ) (hr : 0 ≤ r)
    (k : ℝ) :
    MeasureTheory.bochnerFourier (truncOnIoo f r) k =
      symmTruncFourier (fun y : ℝ ↦ (f y : ℂ)) r k := by
  rw [MeasureTheory.bochnerFourier_def, symmTruncFourier_def, Module.finrank_self]
  congr 1
  · norm_num
  · rw [intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
    have heq : (∫ x : ℝ, Complex.exp (-(⟪x, k⟫_ℝ : ℂ) * Complex.I) • truncOnIoo f r x) =
        ∫ x : ℝ, (Set.Ioo (-r) r).indicator
          (fun y : ℝ ↦ Complex.exp (-(y * k : ℂ) * Complex.I) * (f y : ℂ)) x := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only [truncOnIoo]
      by_cases hx : x ∈ Set.Ioo (-r) r
      · simp [Set.indicator_of_mem hx, RCLike.inner_apply, smul_eq_mul, mul_comm]
      · simp [Set.indicator_of_notMem hx]
    rw [heq, integral_indicator measurableSet_Ioo, setIntegral_congr_set Ioo_ae_eq_Ioc]

private lemma integral_Iic_inv_sq_tail {R : ℝ} (hR : 0 < R) :
    ∫ x in Set.Iic (-R), x⁻¹ ^ 2 = R⁻¹ := by
  have hval : ∫ x in Set.Ioi R, x ^ (-2 : ℝ) = -R ^ ((-2 : ℝ) + 1) / ((-2 : ℝ) + 1) :=
    integral_Ioi_rpow_of_lt (a := -2) (by norm_num) hR
  have hneg : ∫ x in Set.Iic (-R), x⁻¹ ^ 2 = ∫ x in Set.Ici R, x⁻¹ ^ 2 := by
    have hmeas : ∫ x in Set.Iic (-R), x⁻¹ ^ 2 =
        ∫ x : ℝ, (Set.Iic (-R)).indicator (fun y : ℝ ↦ y⁻¹ ^ 2) x :=
      (integral_indicator measurableSet_Iic).symm
    have href : ∫ x : ℝ, (Set.Iic (-R)).indicator (fun y : ℝ ↦ y⁻¹ ^ 2) x =
        ∫ x : ℝ, (Set.Iic (-R)).indicator (fun y : ℝ ↦ y⁻¹ ^ 2) (-x) :=
      (integral_neg_eq_self _ _).symm
    rw [hmeas, href, (integral_indicator measurableSet_Ici).symm]
    congr 1
    ext x
    by_cases hx : R ≤ x
    · have hmem : -x ∈ Set.Iic (-R) := neg_le_neg hx
      simp [Set.indicator_of_mem (Set.mem_Ici.mpr hx), Set.indicator_of_mem hmem]
    · have hnmem : -x ∉ Set.Iic (-R) := fun h ↦ hx (neg_le_neg_iff.mp h)
      simp [Set.indicator_of_notMem (show x ∉ Set.Ici R from hx), Set.indicator_of_notMem hnmem]
  have hIci_eq : ∫ x in Set.Ici R, x⁻¹ ^ 2 = ∫ x in Set.Ioi R, x ^ (-2 : ℝ) := by
    rw [integral_Ici_eq_integral_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx_pos : 0 < x := hR.trans (Set.mem_Ioi.mp hx)
    rw [← Real.rpow_neg_one, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hx_pos.le]
    norm_num
  rw [hneg, hIci_eq, hval]
  have hrw : (-2 : ℝ) + 1 = -1 := by norm_num
  rw [hrw, Real.rpow_neg_one]
  ring

private lemma integral_Ioi_inv_sq_tail {R : ℝ} (hR : 0 < R) :
    ∫ x in Set.Ioi R, x⁻¹ ^ 2 = R⁻¹ := by
  have hval : ∫ x in Set.Ioi R, x ^ (-2 : ℝ) = -R ^ ((-2 : ℝ) + 1) / ((-2 : ℝ) + 1) :=
    integral_Ioi_rpow_of_lt (a := -2) (by norm_num) hR
  have heq : ∫ x in Set.Ioi R, x⁻¹ ^ 2 = ∫ x in Set.Ioi R, x ^ (-2 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx_pos : 0 < x := hR.trans (Set.mem_Ioi.mp hx)
    rw [← Real.rpow_neg_one, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hx_pos.le]
    norm_num
  rw [heq, hval]
  have hrw : (-2 : ℝ) + 1 = -1 := by norm_num
  rw [hrw, Real.rpow_neg_one]
  ring

private lemma norm_sq_truncOnIoo_sub_le {f : ℝ → ℝ} (hf : IsVeryModerateDecrease f)
    {C r : ℝ} (hbound : ∀ x : ℝ, 1 < |x| → |f x| ≤ C / |x|) (hr : 1 < r) :
    ‖(truncOnIoo_memLp_two hf r).toLp (truncOnIoo f r) -
      hf.memLp_two_ofReal_complex.toLp (fun x : ℝ ↦ (f x : ℂ))‖ ^ 2 ≤
      (2 * C ^ 2) / r := by
  have htr₂ := truncOnIoo_memLp_two hf r
  have hfC₂ := hf.memLp_two_ofReal_complex
  have hdiff₂ : MemLp (truncOnIoo f r - fun x : ℝ ↦ (f x : ℂ)) 2 := htr₂.sub hfC₂
  have hdiff_int : Integrable (fun x : ℝ ↦ ‖truncOnIoo f r x - (f x : ℂ)‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hdiff₂.aestronglyMeasurable).mp hdiff₂
  have hnorm_sq : ‖htr₂.toLp (truncOnIoo f r) - hfC₂.toLp (fun x : ℝ ↦ (f x : ℂ))‖ ^ 2 =
      ∫ x : ℝ, ‖truncOnIoo f r x - (f x : ℂ)‖ ^ 2 := by
    rw [← MemLp.toLp_sub htr₂ hfC₂]
    have hre : ‖hdiff₂.toLp (truncOnIoo f r - fun x : ℝ ↦ (f x : ℂ))‖ ^ 2 =
        RCLike.re ⟪hdiff₂.toLp (truncOnIoo f r - fun x : ℝ ↦ (f x : ℂ)),
          hdiff₂.toLp (truncOnIoo f r - fun x : ℝ ↦ (f x : ℂ))⟫_ℂ :=
      (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
    rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [hdiff₂.coeFn_toLp] with x hx
    rw [hx]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [hnorm_sq]
  have hzero_Ioo : ∫ x in Set.Ioo (-r) r, ‖truncOnIoo f r x - (f x : ℂ)‖ ^ 2 = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    simp [truncOnIoo, Set.indicator_of_mem hx]
  have hcompl : ∫ x : ℝ, ‖truncOnIoo f r x - (f x : ℂ)‖ ^ 2 =
      ∫ x in (Set.Ioo (-r) r)ᶜ, ‖truncOnIoo f r x - (f x : ℂ)‖ ^ 2 := by
    rw [← integral_add_compl measurableSet_Ioo hdiff_int, hzero_Ioo, zero_add]
  have hcompl_eq : (Set.Ioo (-r) r)ᶜ = Set.Iic (-r) ∪ Set.Ici r := by
    ext x; simp only [Set.mem_compl_iff, Set.mem_Ioo, Set.mem_union, Set.mem_Iic, Set.mem_Ici,
      not_and_or, not_lt]
  have hdisj : Disjoint (Set.Iic (-r)) (Set.Ici r) :=
    Set.disjoint_iff_forall_ne.mpr fun a ha b hb hab ↦ by
      rw [hab] at ha; linarith [Set.mem_Iic.mp ha, Set.mem_Ici.mp hb]
  have hsplit : ∫ x in (Set.Ioo (-r) r)ᶜ, ‖truncOnIoo f r x - (f x : ℂ)‖ ^ 2 =
      (∫ x in Set.Iic (-r), ‖truncOnIoo f r x - (f x : ℂ)‖ ^ 2) +
        ∫ x in Set.Ici r, ‖truncOnIoo f r x - (f x : ℂ)‖ ^ 2 := by
    rw [hcompl_eq]
    exact setIntegral_union hdisj measurableSet_Ici hdiff_int.integrableOn hdiff_int.integrableOn
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hint_inv_Iic : IntegrableOn (fun x : ℝ ↦ C ^ 2 * (x⁻¹ ^ 2)) (Set.Iic (-r)) volume := by
    have h1 : IntegrableOn (fun x : ℝ ↦ x ^ (-2 : ℝ)) (Set.Ioi r) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hr_pos
    have hm1 : IntegrableOn (fun x : ℝ ↦ x⁻¹ ^ 2) (Set.Ici r) volume := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      refine h1.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
      have hx_pos : 0 < x := hr_pos.trans (Set.mem_Ioi.mp hx)
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hx_pos.le]
      norm_num
    have heq : (fun x : ℝ ↦ (Set.Iic (-r)).indicator (fun y : ℝ ↦ y⁻¹ ^ 2) (-x)) =
        (Set.Ici r).indicator (fun y : ℝ ↦ y⁻¹ ^ 2) := by
      ext x
      by_cases hx : r ≤ x
      · have hnx : -x ∈ Set.Iic (-r) := Set.mem_Iic.mpr (neg_le_neg hx)
        simp [Set.indicator_of_mem (Set.mem_Ici.mpr hx), Set.indicator_of_mem hnx]
      · have hnx : -x ∉ Set.Iic (-r) := fun h ↦ hx (neg_le_neg_iff.mp (Set.mem_Iic.mp h))
        simp [Set.indicator_of_notMem (show x ∉ Set.Ici r from hx), Set.indicator_of_notMem hnx]
    have hint_pos : Integrable ((Set.Ici r).indicator (fun y : ℝ ↦ y⁻¹ ^ 2)) :=
      (integrable_indicator_iff measurableSet_Ici).mpr hm1
    rw [← heq] at hint_pos
    have hI : Integrable (fun x : ℝ ↦ (Set.Iic (-r)).indicator (fun y : ℝ ↦ y⁻¹ ^ 2) x) := by
      simpa using hint_pos.comp_neg
    exact ((integrable_indicator_iff measurableSet_Iic).mp hI).const_mul (C ^ 2)
  have hint_inv_Ioi : IntegrableOn (fun x : ℝ ↦ C ^ 2 * (x⁻¹ ^ 2)) (Set.Ioi r) volume := by
    have h1 : IntegrableOn (fun x : ℝ ↦ x ^ (-2 : ℝ)) (Set.Ioi r) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hr_pos
    have h2 : IntegrableOn (fun x : ℝ ↦ x⁻¹ ^ 2) (Set.Ioi r) volume := by
      refine h1.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
      have hx_pos : 0 < x := hr_pos.trans (Set.mem_Ioi.mp hx)
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hx_pos.le]
      norm_num
    exact h2.const_mul (C ^ 2)
  have hpt : ∀ x : ℝ, x ∉ Set.Ioo (-r) r → r ≤ |x| →
      ‖truncOnIoo f r x - (f x : ℂ)‖ ^ 2 ≤ C ^ 2 * (x⁻¹ ^ 2) := by
    intro x hx hxr
    have h1x : 1 < |x| := hr.trans_le hxr
    rw [truncOnIoo, Set.indicator_of_notMem hx, zero_sub, norm_neg,
      Complex.norm_real, Real.norm_eq_abs]
    calc |f x| ^ 2 ≤ (C / |x|) ^ 2 := by
          have := hbound x h1x
          gcongr
      _ = C ^ 2 * (x⁻¹ ^ 2) := by rw [div_pow, sq_abs, inv_pow]; ring
  have hbd_Iic : ∫ x in Set.Iic (-r), ‖truncOnIoo f r x - (f x : ℂ)‖ ^ 2 ≤ C ^ 2 / r := by
    refine (setIntegral_mono_on hdiff_int.integrableOn hint_inv_Iic measurableSet_Iic
      fun x hx ↦ ?_).trans ?_
    · refine hpt x (fun h ↦ by linarith [Set.mem_Iic.mp hx, h.1]) ?_
      have hx_neg : x < 0 := lt_of_le_of_lt (Set.mem_Iic.mp hx) (by linarith)
      rw [abs_of_neg hx_neg]
      linarith [Set.mem_Iic.mp hx]
    · rw [integral_const_mul, integral_Iic_inv_sq_tail hr_pos, ← div_eq_mul_inv]
  have hbd_Ici : ∫ x in Set.Ici r, ‖truncOnIoo f r x - (f x : ℂ)‖ ^ 2 ≤ C ^ 2 / r := by
    rw [integral_Ici_eq_integral_Ioi]
    refine (setIntegral_mono_on hdiff_int.integrableOn hint_inv_Ioi measurableSet_Ioi
      fun x hx ↦ ?_).trans ?_
    · refine hpt x (fun h ↦ by linarith [Set.mem_Ioi.mp hx, h.2])
        (le_trans (Set.mem_Ioi.mp hx).le (le_abs_self x))
    · rw [integral_const_mul, integral_Ioi_inv_sq_tail hr_pos, ← div_eq_mul_inv]
  rw [hcompl, hsplit]
  exact add_le_add hbd_Iic hbd_Ici |>.trans_eq (by ring)

/-- **Lemma `limit`** (`main.tex`):
for any `f : ℝ → ℝ` of very moderate decrease, `l2Fourier f hf ∈ L²(ℝ; ℂ)` preserves the `L²`
norm (`‖l2Fourier f hf‖ = ‖fLp‖`), `symmTruncFourier f r` converges to `l2Fourier f hf` in
`L²(ℝ; ℂ)` as `r → ∞`, and there exists a sequence `r : ℕ → ℝ` (`0 < r n` and `r n → ∞`)
such that `symmTruncFourier f (r n) k → (l2Fourier f hf) k` for almost every `k : ℝ` (alongside
the `2⁻ⁿ` dyadic convergence rate in `L²`). -/
theorem limit {f : ℝ → ℝ} (hf : IsVeryModerateDecrease f) :
    (‖l2Fourier f hf‖ = ‖hf.memLp_two_ofReal_complex.toLp (fun x : ℝ ↦ (f x : ℂ))‖) ∧
    Tendsto
      (fun r : ℝ ↦
        (MeasureTheory.Integrable.memLp_bochnerFourier_two (truncOnIoo_integrable hf r)
          (truncOnIoo_memLp_two hf r)).toLp (MeasureTheory.bochnerFourier (truncOnIoo f r)))
      atTop (𝓝 (l2Fourier f hf)) ∧
    ∃ r : ℕ → ℝ, (∀ n : ℕ, 0 < r n) ∧ Tendsto r atTop atTop ∧
      (∀ n : ℕ, ‖(MeasureTheory.Integrable.memLp_bochnerFourier_two (truncOnIoo_integrable hf (r n))
          (truncOnIoo_memLp_two hf (r n))).toLp
            (MeasureTheory.bochnerFourier (truncOnIoo f (r n))) -
          l2Fourier f hf‖ ≤ (2 : ℝ)⁻¹ ^ n) ∧
      ∀ᵐ k ∂volume,
        Tendsto (fun n : ℕ ↦ symmTruncFourier (fun y : ℝ ↦ (f y : ℂ)) (r n) k) atTop
          (𝓝 ((⇑(l2Fourier f hf) : ℝ → ℂ) k)) := by
  let U := MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ
  let fLp : Lp (α := ℝ) ℂ 2 volume :=
    hf.memLp_two_ofReal_complex.toLp (fun x : ℝ ↦ (f x : ℂ))
  have hnorm : ‖l2Fourier f hf‖ = ‖fLp‖ := U.norm_map fLp
  have hLp_eq : ∀ r : ℝ,
      (MeasureTheory.Integrable.memLp_bochnerFourier_two (truncOnIoo_integrable hf r)
        (truncOnIoo_memLp_two hf r)).toLp (MeasureTheory.bochnerFourier (truncOnIoo f r)) =
      U ((truncOnIoo_memLp_two hf r).toLp (truncOnIoo f r)) := fun r ↦ by
    apply Lp.ext_iff.mpr
    exact (MemLp.coeFn_toLp _).trans
      ((truncOnIoo_integrable hf r).coeFn_bochnerPlancherelEquiv_toLp
        (truncOnIoo_memLp_two hf r)).symm
  obtain ⟨C, _, hbound⟩ := hf.exists_bound
  have htend_trunc : Tendsto (fun r : ℝ ↦ (truncOnIoo_memLp_two hf r).toLp (truncOnIoo f r))
      atTop (𝓝 fLp) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨max 2 ((2 * C ^ 2) / ε ^ 2 + 1), fun r hr ↦ ?_⟩
    have hr1 : 1 < r := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hr)
    have hgt : (2 * C ^ 2) / ε ^ 2 < r := by
      have := (le_max_right 2 ((2 * C ^ 2) / ε ^ 2 + 1)).trans hr
      linarith
    have hsq := norm_sq_truncOnIoo_sub_le hf hbound hr1
    rw [dist_eq_norm]
    refine lt_of_pow_lt_pow_left₀ 2 hε.le (hsq.trans_lt ?_)
    have hr_pos : 0 < r := zero_lt_one.trans hr1
    rw [div_lt_iff₀ hr_pos]
    have hmul := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hgt
    nlinarith
  have htend_fourier : Tendsto
      (fun r : ℝ ↦
        (MeasureTheory.Integrable.memLp_bochnerFourier_two (truncOnIoo_integrable hf r)
          (truncOnIoo_memLp_two hf r)).toLp (MeasureTheory.bochnerFourier (truncOnIoo f r)))
      atTop (𝓝 (l2Fourier f hf)) := by
    simp_rw [hLp_eq]
    exact (U.continuous.tendsto fLp).comp htend_trunc
  let r : ℕ → ℝ := fun n ↦ max 2 ((2 * C ^ 2) * (4 : ℝ) ^ n + (n : ℝ))
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr_tend : Tendsto r atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ le_max_right _ _) ?_
    have h4 : Tendsto (fun n : ℕ ↦ (2 * C ^ 2) * (4 : ℝ) ^ n) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    exact tendsto_atTop_atTop.mpr fun B ↦ by
      obtain ⟨N₁, hN₁⟩ := tendsto_atTop_atTop.mp h4 B
      refine ⟨N₁, fun n hn ↦ ?_⟩
      linarith [hN₁ n hn, show (0 : ℝ) ≤ (n : ℝ) by positivity]
  have hrate : ∀ n : ℕ,
      ‖(MeasureTheory.Integrable.memLp_bochnerFourier_two (truncOnIoo_integrable hf (r n))
          (truncOnIoo_memLp_two hf (r n))).toLp
            (MeasureTheory.bochnerFourier (truncOnIoo f (r n))) -
          l2Fourier f hf‖ ≤ (2 : ℝ)⁻¹ ^ n := fun n ↦ by
    rw [hLp_eq (r n), l2Fourier, ← map_sub, U.norm_map]
    have hr1 : 1 < r n := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hr_pos_n : 0 < r n := hr_pos n
    have hr_ge : (2 * C ^ 2) * (4 : ℝ) ^ n ≤ r n := by
      have := le_max_right (2 : ℝ) ((2 * C ^ 2) * (4 : ℝ) ^ n + (n : ℝ))
      linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
    have hsq := norm_sq_truncOnIoo_sub_le hf hbound hr1
    have hsq' : (2 * C ^ 2) / r n ≤ ((2 : ℝ)⁻¹ ^ n) ^ 2 := by
      rw [div_le_iff₀ hr_pos_n]
      have hpow : ((2 : ℝ)⁻¹ ^ n) ^ 2 * (4 : ℝ) ^ n = 1 := by
        rw [← pow_mul, mul_comm n 2, pow_mul]
        norm_num [← mul_pow]
      have hnn : 0 ≤ ((2 : ℝ)⁻¹ ^ n) ^ 2 := by positivity
      calc 2 * C ^ 2 = ((2 : ℝ)⁻¹ ^ n) ^ 2 * ((2 * C ^ 2) * (4 : ℝ) ^ n) := by
            rw [← mul_assoc, mul_comm (((2 : ℝ)⁻¹ ^ n) ^ 2) (2 * C ^ 2), mul_assoc, hpow, mul_one]
        _ ≤ ((2 : ℝ)⁻¹ ^ n) ^ 2 * r n := mul_le_mul_of_nonneg_left hr_ge hnn
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) (hsq.trans hsq')
  have hae_conv : ∀ᵐ k ∂volume,
      Tendsto (fun n : ℕ ↦ symmTruncFourier (fun y : ℝ ↦ (f y : ℂ)) (r n) k) atTop
        (𝓝 ((⇑(l2Fourier f hf) : ℝ → ℂ) k)) := by
    let gSeq : ℕ → Lp (α := ℝ) ℂ 2 volume := fun n ↦
      (MeasureTheory.Integrable.memLp_bochnerFourier_two (truncOnIoo_integrable hf (r n))
        (truncOnIoo_memLp_two hf (r n))).toLp (MeasureTheory.bochnerFourier (truncOnIoo f (r n)))
    have htsum_sq : (∑' n : ℕ, ∫⁻ k : ℝ, ‖(gSeq n - l2Fourier f hf) k‖ₑ ^ (2 : ℝ) ∂volume) < ⊤ := by
      have hterm : ∀ n : ℕ,
          ∫⁻ k : ℝ, ‖(gSeq n - l2Fourier f hf) k‖ₑ ^ (2 : ℝ) ∂volume ≤
            ENNReal.ofReal ((4 : ℝ)⁻¹ ^ n) := fun n ↦ by
        have hlp := Lp.memLp (gSeq n - l2Fourier f hf)
        have h_enorm :
            (∫⁻ k : ℝ, ‖(gSeq n - l2Fourier f hf) k‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) =
              ENNReal.ofReal ‖gSeq n - l2Fourier f hf‖ := by
          rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
            eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hlp.aestronglyMeasurable,
            eLpNorm']
          simp
        have hlhs : ∫⁻ k : ℝ, ‖(gSeq n - l2Fourier f hf) k‖ₑ ^ (2 : ℝ) ∂volume =
            (ENNReal.ofReal ‖gSeq n - l2Fourier f hf‖) ^ (2 : ℝ) := by
          rw [← h_enorm, ← ENNReal.rpow_mul]
          simp
        rw [hlhs]
        have h2 : (4 : ℝ)⁻¹ ^ n = ((2 : ℝ)⁻¹ ^ n) ^ 2 := by
          rw [← pow_mul, mul_comm n 2, pow_mul]
          norm_num
        rw [h2, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
          ← ENNReal.ofReal_pow (norm_nonneg _) 2]
        refine ENNReal.ofReal_le_ofReal ?_
        have hrate_n := hrate n
        have hnn : 0 ≤ ‖gSeq n - l2Fourier f hf‖ := norm_nonneg _
        nlinarith
      refine lt_of_le_of_lt (tsum_le_tsum hterm) ?_
      have hgeo : (∑' n : ℕ, ENNReal.ofReal ((4 : ℝ)⁻¹ ^ n)) =
          ENNReal.ofReal (∑' n : ℕ, (4 : ℝ)⁻¹ ^ n) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
          (summable_geometric_of_lt_one (by positivity) (by norm_num))]
      rw [hgeo]
      exact ENNReal.ofReal_lt_top
    have hae_meas : ∀ n : ℕ,
        AEMeasurable (fun k : ℝ ↦ ‖(gSeq n - l2Fourier f hf) k‖ₑ ^ (2 : ℝ)) volume := fun n ↦
      (Lp.aestronglyMeasurable _).eNorm.pow_const (2 : ℝ)
    have hlint_tsum :
        (∫⁻ k : ℝ, ∑' n : ℕ, ‖(gSeq n - l2Fourier f hf) k‖ₑ ^ (2 : ℝ) ∂volume) < ⊤ := by
      rwa [lintegral_tsum hae_meas]
    have hae_fin : ∀ᵐ k ∂volume,
        (∑' n : ℕ, ‖(gSeq n - l2Fourier f hf) k‖ₑ ^ (2 : ℝ)) < ⊤ :=
      ae_lt_top' (AEMeasurable.tsum hae_meas) hlint_tsum.ne
    have hae_sub_coeFn : ∀ n : ℕ,
        (⇑(gSeq n - l2Fourier f hf) : ℝ → ℂ) =ᵐ[volume]
          fun k ↦ (gSeq n k - (⇑(l2Fourier f hf) : ℝ → ℂ) k) := fun n ↦
      Lp.coeFn_sub (gSeq n) (l2Fourier f hf)
    have hae_all_sub : ∀ᵐ k ∂volume, ∀ n : ℕ,
        (⇑(gSeq n - l2Fourier f hf) : ℝ → ℂ) k = gSeq n k - (⇑(l2Fourier f hf) : ℝ → ℂ) k :=
      ae_all_iff.mpr hae_sub_coeFn
    have hae_gSeq : ∀ n : ℕ,
        (⇑(gSeq n) : ℝ → ℂ) =ᵐ[volume] MeasureTheory.bochnerFourier (truncOnIoo f (r n)) := fun n ↦
      MemLp.coeFn_toLp _
    have hae_all_g : ∀ᵐ k ∂volume, ∀ n : ℕ,
        (⇑(gSeq n) : ℝ → ℂ) k = MeasureTheory.bochnerFourier (truncOnIoo f (r n)) k :=
      ae_all_iff.mpr hae_gSeq
    filter_upwards [hae_fin, hae_all_sub, hae_all_g] with k hk_fin hk_sub hk_g
    have htend_enorm : Tendsto (fun n : ℕ ↦ ‖(gSeq n - l2Fourier f hf) k‖ₑ ^ (2 : ℝ))
        atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hk_fin.ne
    have htend_norm : Tendsto
        (fun n : ℕ ↦ ‖symmTruncFourier (fun y : ℝ ↦ (f y : ℂ)) (r n) k -
          (⇑(l2Fourier f hf) : ℝ → ℂ) k‖) atTop (𝓝 0) := by
      have heq : (fun n : ℕ ↦ ‖(gSeq n - l2Fourier f hf) k‖ₑ ^ (2 : ℝ)) =
          fun n : ℕ ↦
            ENNReal.ofReal (‖symmTruncFourier (fun y : ℝ ↦ (f y : ℂ)) (r n) k -
              (⇑(l2Fourier f hf) : ℝ → ℂ) k‖ ^ 2) := by
        ext n
        rw [hk_sub n, hk_g n, bochnerFourier_truncOnIoo_eq_symmTruncFourier (r n) (hr_pos n).le k,
          ← ofReal_norm, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
          ← ENNReal.ofReal_pow (norm_nonneg _) 2]
      have htend_sq : Tendsto
          (fun n : ℕ ↦ ‖symmTruncFourier (fun y : ℝ ↦ (f y : ℂ)) (r n) k -
            (⇑(l2Fourier f hf) : ℝ → ℂ) k‖ ^ 2) atTop (𝓝 0) := by
        rw [heq] at htend_enorm
        have hcont_toReal := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
          htend_enorm
        refine hcont_toReal.congr fun n ↦ ?_
        simp
      rw [Metric.tendsto_atTop] at htend_sq ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := htend_sq (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨N, fun n hn ↦ ?_⟩
      have h1 := hN n hn
      rw [dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)] at h1
      rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
      exact lt_of_pow_lt_pow_left₀ 2 hε.le h1
    rw [← tendsto_sub_nhds_zero_iff]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr htend_norm
  exact ⟨hnorm, htend_fourier, r, hr_pos, hr_tend, hrate, hae_conv⟩

/-- Integration by parts for symmetric truncated Fourier integrals of differentiable functions. -/
theorem symmTruncFourier_deriv_ibp {f f' : ℝ → ℝ}
    (hf_deriv : ∀ x : ℝ, HasDerivAt f (f' x) x) (hf' : Continuous f') (r k : ℝ) :
    symmTruncFourier (fun y : ℝ ↦ (f' y : ℂ)) r k =
      ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) •
        ((f r : ℂ) * Complex.exp (-(r * k : ℂ) * Complex.I) -
          (f (-r) : ℂ) * Complex.exp (-((-r : ℝ) * k : ℂ) * Complex.I)) +
        ((k : ℂ) * Complex.I) * symmTruncFourier (fun y : ℝ ↦ (f y : ℂ)) r k := by
  let u : ℝ → ℂ := fun y ↦ (f y : ℂ)
  let u' : ℝ → ℂ := fun y ↦ (f' y : ℂ)
  let v : ℝ → ℂ := fun y ↦ Complex.exp (-(y * k : ℂ) * Complex.I)
  let v' : ℝ → ℂ := fun y ↦ (-(k : ℂ) * Complex.I) * Complex.exp (-(y * k : ℂ) * Complex.I)
  have hu : ∀ y ∈ Set.uIcc (-r) r, HasDerivAt u (u' y) y := fun y _ ↦
    (hf_deriv y).ofReal_comp
  have hv : ∀ y ∈ Set.uIcc (-r) r, HasDerivAt v (v' y) y := fun y _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -((x : ℂ) * (k : ℂ)) * Complex.I)
        (-(1 : ℂ) * (k : ℂ) * Complex.I) y := by
      have hid := Complex.ofRealCLM.hasDerivAt (x := y)
      simpa [Complex.ofRealCLM_apply] using ((hid.mul_const (k : ℂ)).neg).mul_const Complex.I
    convert h1.cexp using 1
    dsimp [v']
    ring
  have hu'_int : IntervalIntegrable u' volume (-r) r :=
    (Complex.continuous_ofReal.comp hf').intervalIntegrable (-r) r
  have hv'_int : IntervalIntegrable v' volume (-r) r :=
    (by fun_prop : Continuous v').intervalIntegrable (-r) r
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
  have hcomm1 : ∫ y in (-r)..r, v y * u' y = ∫ y in (-r)..r, u' y * v y :=
    intervalIntegral.integral_congr fun y _ ↦ mul_comm _ _
  have huv_eq : ∫ y in (-r)..r, u y * v' y =
      (-(k : ℂ) * Complex.I) * ∫ y in (-r)..r, v y * u y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    dsimp [u, v, v']
    ring
  have hmain : ∫ y in (-r)..r, v y * u' y =
      u r * v r - u (-r) * v (-r) + (k : ℂ) * Complex.I * ∫ y in (-r)..r, v y * u y := by
    rw [hcomm1]
    have h1 : ∫ y in (-r)..r, u y * v' y =
        u r * v r - u (-r) * v (-r) - ∫ y in (-r)..r, u' y * v y := hibp
    rw [huv_eq] at h1
    linear_combination h1
  rw [symmTruncFourier_def, symmTruncFourier_def]
  change ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) • ∫ y in (-r)..r, v y * u' y =
    ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) • (u r * v r - u (-r) * v (-r)) +
      (k : ℂ) * Complex.I * (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) • ∫ y in (-r)..r, v y * u y)
  rw [hmain, Complex.real_smul, Complex.real_smul, Complex.real_smul]
  ring

/-- Any `f` of very moderate decrease whose improper Fourier transform converges everywhere on
`ℝ \ {0}` satisfies `improperFourier f =ᵐ[volume] l2Fourier f hf`. -/
theorem improperFourier_eq_l2Fourier_ae_of_tendsto {f : ℝ → ℝ}
    (hf : IsVeryModerateDecrease f)
    (hf_imp : ∀ k : ℝ, k ≠ 0 →
      HasImproperFourierAt (fun y : ℝ ↦ (f y : ℂ)) k (improperFourier (fun y : ℝ ↦ (f y : ℂ)) k)) :
    (fun k : ℝ ↦ improperFourier (fun y : ℝ ↦ (f y : ℂ)) k) =ᵐ[volume]
      (⇑(l2Fourier f hf) : ℝ → ℂ) := by
  obtain ⟨_, _, r, _, hr_tend, _, hae_sub⟩ := limit hf
  have hae_ne : ∀ᵐ k ∂(volume : Measure ℝ), k ≠ 0 := by
    rw [ae_iff]
    have h0 : {k : ℝ | ¬ k ≠ 0} = ({0} : Set ℝ) := by ext k; simp
    rw [h0, Real.volume_singleton]
  filter_upwards [hae_sub, hae_ne] with k hk_sub hk_ne
  have hk_imp := hf_imp k hk_ne
  rw [hasImproperFourierAt_def] at hk_imp
  exact tendsto_nhds_unique (hk_imp.comp hr_tend) hk_sub

/-- Measurability of `improperFourier f` transferred from a.e. equality with `l2Fourier f hf`. -/
theorem improperFourier_meas_of_ae_eq {f : ℝ → ℝ} (hf : IsVeryModerateDecrease f)
    (hae : (fun k : ℝ ↦ improperFourier (fun y : ℝ ↦ (f y : ℂ)) k) =ᵐ[volume]
      (⇑(l2Fourier f hf) : ℝ → ℂ)) :
    AEStronglyMeasurable (fun k : ℝ ↦ improperFourier (fun y : ℝ ↦ (f y : ℂ)) k) volume :=
  (Lp.aestronglyMeasurable (l2Fourier f hf)).congr hae.symm

end Papers.arxiv_2301_07106
