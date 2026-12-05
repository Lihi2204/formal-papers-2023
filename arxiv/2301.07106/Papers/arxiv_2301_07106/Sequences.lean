module

/- Source paper attribution (adapted work): Tristram de Piro, "Non Oscillatory Functions and A
Fourier Inversion Theorem for Some Functions of Very Moderate Decrease", arXiv:2301.07106
(https://arxiv.org/abs/2301.07106), Copyright © 2023 Tristram de Piro, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5);
this Lean 4 formalization is an AI-generated adaptation without endorsement by the author. -/

public import Papers.arxiv_2301_07106.Defs

import Papers.arxiv_2301_07106.RiemannLebesgue

/-!
# Uniform Convergence of Approximating Sequences and Continuity of Improper Fourier Transforms

This module proves uniform convergence of the Bochner--Fourier transforms of approximating
sequences to the improper Fourier transform away from `0`, together with continuity of
`improperFourier f` on `ℝ \ {0}`.

## Main declarations

* `bochnerFourier_sub_symmTruncFourier_norm_le`: uniform `O(1 / m)` approximation of
  `symmTruncFourier f m` by `bochnerFourier (seq m)` for any approximating sequence `seq`.
* `tendstoUniformlyOn_bochnerFourier_of_isApproxSeq`, `sequences`: pointwise convergence on
  `ℝ \ {0}` and uniform convergence on `{k | k₀ ≤ |k|}` for `k₀ > 0`, yielding continuity on
  `ℝ \ {0}`.
* `continuousOn_improperFourier_ne_zero`: continuity of `improperFourier f` on `ℝ \ {0}` for
  eventually monotone functions of very moderate decrease.

## Source correspondence

* `main.tex` (`arXiv:2301.07106`):
  * `\label{sequences}`: `tendstoUniformlyOn_bochnerFourier_of_isApproxSeq`, `sequences`,
    `continuousOn_improperFourier_ne_zero`.

## Formalization Notes

* `\label{approx}` (iv) (`main.tex`, lines 221--222): uses the
  repaired approximating-sequence predicate `IsApproxSeq` (with lower limit `-m` and separate bound
  `E > 0`) from `Papers.arxiv_2301_07106.Defs`.
-/

public section
noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace Papers.arxiv_2301_07106

private lemma integral_Iic_inv_sq_le {R : ℝ} (hR : 0 < R) :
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

private lemma integral_Ioi_inv_sq_eq {R : ℝ} (hR : 0 < R) :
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

/-- For any approximating sequence `seq` of `f` (`IsApproxSeq f seq`), the Bochner--Fourier
transform `bochnerFourier (seq m) k` differs from `symmTruncFourier f m k` by at most `K / m`
uniformly in `k : ℝ`. -/
theorem bochnerFourier_sub_symmTruncFourier_norm_le {f : ℝ → ℝ} {seq : ℕ → ℝ → ℝ}
    (hseq : IsApproxSeq f seq) :
    ∃ K > 0, ∀ m : ℕ, 1 ≤ m → ∀ k : ℝ,
      ‖MeasureTheory.bochnerFourier (fun x ↦ (seq m x : ℂ)) k -
          symmTruncFourier (fun x ↦ (f x : ℂ)) (m : ℝ) k‖ ≤
        K / (m : ℝ) := by
  have hint_fn : ∀ m : ℕ, 1 ≤ m → Integrable (seq m) := fun _ hm ↦ IsApproxSeq.integrable hseq hm
  have hint_fnC : ∀ m : ℕ, 1 ≤ m → Integrable (fun x : ℝ ↦ (seq m x : ℂ)) :=
    fun _ hm ↦ IsApproxSeq.integrable_ofReal_complex hseq hm
  obtain ⟨_, hagree, ⟨C, hC, htail⟩, ⟨D, _, E, _, hstrip⟩⟩ := hseq
  let c₀ : ℝ := (2 * Real.pi) ^ (-(1 / 2 : ℝ))
  have hc₀_pos : 0 < c₀ := by positivity
  refine ⟨c₀ * (2 * C + D + E), by positivity, fun m hm k ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hint_m := hint_fn m hm
  have hint_mC := hint_fnC m hm
  have hsymm_eq : symmTruncFourier (fun x ↦ (f x : ℂ)) (m : ℝ) k =
      c₀ • ∫ x in Set.Ioc (-(m : ℝ)) (m : ℝ),
        Complex.exp (-(x * k : ℂ) * Complex.I) * (seq m x : ℂ) := by
    rw [symmTruncFourier_def, intervalIntegral.integral_of_le (by linarith)]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    rw [hagree m hm x (Set.Ioc_subset_Icc_self hx)]
  have hboch_eq : MeasureTheory.bochnerFourier (fun x ↦ (seq m x : ℂ)) k =
      c₀ • ∫ x : ℝ, Complex.exp (-(x * k : ℂ) * Complex.I) * (seq m x : ℂ) := by
    rw [MeasureTheory.bochnerFourier_def, Module.finrank_self]
    congr 1
    · dsimp [c₀]; norm_num
    · refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp [RCLike.inner_apply, smul_eq_mul, mul_comm]
  have hint_full : Integrable (fun x : ℝ ↦
      Complex.exp (-(x * k : ℂ) * Complex.I) * (seq m x : ℂ)) := by
    refine hint_mC.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall fun x ↦ ?_)
    rw [show -(x * k : ℂ) * Complex.I = (((-(x * k) : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    exact (Complex.norm_exp_ofReal_mul_I _).le
  have hsplit_full : (∫ x : ℝ, Complex.exp (-(x * k : ℂ) * Complex.I) * (seq m x : ℂ)) =
      (∫ x in Set.Ioc (-(m : ℝ)) (m : ℝ),
        Complex.exp (-(x * k : ℂ) * Complex.I) * (seq m x : ℂ)) +
      ∫ x in (Set.Ioc (-(m : ℝ)) (m : ℝ))ᶜ,
        Complex.exp (-(x * k : ℂ) * Complex.I) * (seq m x : ℂ) :=
    (integral_add_compl measurableSet_Ioc hint_full).symm
  have hsub : MeasureTheory.bochnerFourier (fun x ↦ (seq m x : ℂ)) k -
      symmTruncFourier (fun x ↦ (f x : ℂ)) (m : ℝ) k =
      c₀ • ∫ x in (Set.Ioc (-(m : ℝ)) (m : ℝ))ᶜ,
        Complex.exp (-(x * k : ℂ) * Complex.I) * (seq m x : ℂ) := by
    rw [hboch_eq, hsymm_eq, hsplit_full, smul_add, add_sub_cancel_left]
  rw [hsub, norm_smul, Real.norm_of_nonneg hc₀_pos.le, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc₀_pos.le
  have hnorm_compl : ‖∫ x in (Set.Ioc (-(m : ℝ)) (m : ℝ))ᶜ,
      Complex.exp (-(x * k : ℂ) * Complex.I) * (seq m x : ℂ)‖ ≤
      ∫ x in (Set.Ioc (-(m : ℝ)) (m : ℝ))ᶜ, |seq m x| := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine setIntegral_congr_fun measurableSet_Ioc.compl fun x _ ↦ ?_
    have hne : ‖Complex.exp (-(x * k : ℂ) * Complex.I)‖ = 1 := by
      rw [show -(x * k : ℂ) * Complex.I = (((-(x * k) : ℝ) : ℂ) * Complex.I) by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, hne, one_mul, Complex.norm_real, Real.norm_eq_abs]
  let R : ℝ := (m : ℝ) + 1 / (m : ℝ)
  have hR_pos : 0 < R := by positivity
  have hm_le_R : (m : ℝ) ≤ R := by dsimp [R]; linarith [show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity]
  have hcompl_eq : (Set.Ioc (-(m : ℝ)) (m : ℝ))ᶜ = Set.Iic (-(m : ℝ)) ∪ Set.Ioi (m : ℝ) := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic, Set.mem_Ioi,
      not_and_or, not_lt, not_le]
  have hIic_eq : Set.Iic (-(m : ℝ)) = Set.Iic (-R) ∪ Set.Ioc (-R) (-(m : ℝ)) := by
    ext x; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioc]; constructor
    · intro hx; by_cases h : x ≤ -R
      · exact Or.inl h
      · exact Or.inr ⟨lt_of_not_ge h, hx⟩
    · rintro (hx | hx)
      · exact hx.trans (by linarith)
      · exact hx.2
  have hIoi_eq : Set.Ioi (m : ℝ) = Set.Ioc (m : ℝ) R ∪ Set.Ioi R := by
    ext x; simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Ioc]; constructor
    · intro hx; by_cases h : x ≤ R
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr (lt_of_not_ge h)
    · rintro (hx | hx)
      · exact hx.1
      · exact lt_of_le_of_lt hm_le_R hx
  have hint_piece : ∀ s : Set ℝ, IntegrableOn (fun x : ℝ ↦ |seq m x|) s volume := fun s ↦
    hint_m.abs.integrableOn
  have hsplit1 : ∫ x in (Set.Ioc (-(m : ℝ)) (m : ℝ))ᶜ, |seq m x| =
      (∫ x in Set.Iic (-(m : ℝ)), |seq m x|) + ∫ x in Set.Ioi (m : ℝ), |seq m x| := by
    rw [hcompl_eq]
    exact setIntegral_union (Set.disjoint_iff_forall_ne.mpr fun a ha b hb hab ↦ by
      rw [hab] at ha; linarith [Set.mem_Iic.mp ha, Set.mem_Ioi.mp hb])
      measurableSet_Ioi (hint_piece _) (hint_piece _)
  have hsplit_left : ∫ x in Set.Iic (-(m : ℝ)), |seq m x| =
      (∫ x in Set.Iic (-R), |seq m x|) + ∫ x in Set.Ioc (-R) (-(m : ℝ)), |seq m x| := by
    rw [hIic_eq]
    exact setIntegral_union (Set.disjoint_iff_forall_ne.mpr fun a ha b hb hab ↦ by
      rw [hab] at ha; exact absurd (Set.mem_Iic.mp ha) (not_le.mpr (Set.mem_Ioc.mp hb).1))
      measurableSet_Ioc (hint_piece _) (hint_piece _)
  have hsplit_right : ∫ x in Set.Ioi (m : ℝ), |seq m x| =
      (∫ x in Set.Ioc (m : ℝ) R, |seq m x|) + ∫ x in Set.Ioi R, |seq m x| := by
    rw [hIoi_eq]
    exact setIntegral_union (Set.disjoint_iff_forall_ne.mpr fun a ha b hb hab ↦ by
      rw [hab] at ha; exact absurd (Set.mem_Ioc.mp ha).2 (not_le.mpr (Set.mem_Ioi.mp hb)))
      measurableSet_Ioi (hint_piece _) (hint_piece _)
  have hint_inv_Iic : IntegrableOn (fun x : ℝ ↦ C * (x⁻¹ ^ 2)) (Set.Iic (-R)) volume := by
    have h1 : IntegrableOn (fun x : ℝ ↦ x ^ (-2 : ℝ)) (Set.Ioi R) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hR_pos
    have hm1 : IntegrableOn (fun x : ℝ ↦ x⁻¹ ^ 2) (Set.Ici R) volume := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      refine h1.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
      have hx_pos : 0 < x := hR_pos.trans (Set.mem_Ioi.mp hx)
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hx_pos.le]
      norm_num
    have heq : (fun x : ℝ ↦ (Set.Iic (-R)).indicator (fun y : ℝ ↦ y⁻¹ ^ 2) (-x)) =
        (Set.Ici R).indicator (fun y : ℝ ↦ y⁻¹ ^ 2) := by
      ext x
      by_cases hx : R ≤ x
      · have hnx : -x ∈ Set.Iic (-R) := Set.mem_Iic.mpr (neg_le_neg hx)
        simp [Set.indicator_of_mem (Set.mem_Ici.mpr hx), Set.indicator_of_mem hnx]
      · have hnx : -x ∉ Set.Iic (-R) := fun h ↦ hx (neg_le_neg_iff.mp (Set.mem_Iic.mp h))
        simp [Set.indicator_of_notMem (show x ∉ Set.Ici R from hx), Set.indicator_of_notMem hnx]
    have hint_pos : Integrable ((Set.Ici R).indicator (fun y : ℝ ↦ y⁻¹ ^ 2)) :=
      (integrable_indicator_iff measurableSet_Ici).mpr hm1
    rw [← heq] at hint_pos
    have hI : Integrable (fun x : ℝ ↦ (Set.Iic (-R)).indicator (fun y : ℝ ↦ y⁻¹ ^ 2) x) := by
      simpa using hint_pos.comp_neg
    exact ((integrable_indicator_iff measurableSet_Iic).mp hI).const_mul C
  have hint_inv_Ioi : IntegrableOn (fun x : ℝ ↦ C * (x⁻¹ ^ 2)) (Set.Ioi R) volume := by
    have h1 : IntegrableOn (fun x : ℝ ↦ x ^ (-2 : ℝ)) (Set.Ioi R) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hR_pos
    have h2 : IntegrableOn (fun x : ℝ ↦ x⁻¹ ^ 2) (Set.Ioi R) volume := by
      refine h1.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
      have hx_pos : 0 < x := hR_pos.trans (Set.mem_Ioi.mp hx)
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hx_pos.le]
      norm_num
    exact h2.const_mul C
  have hbd_Iic : ∫ x in Set.Iic (-R), |seq m x| ≤ C / (m : ℝ) := by
    rw [← setIntegral_congr_set Iio_ae_eq_Iic]
    have hmono := setIntegral_mono_on (hint_piece (Set.Iio (-R)))
      (hint_inv_Iic.mono_set Set.Iio_subset_Iic_self) measurableSet_Iio fun x hx ↦ ?_
    · refine hmono.trans ?_
      rw [setIntegral_congr_set Iio_ae_eq_Iic, integral_const_mul, integral_Iic_inv_sq_le hR_pos,
        ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hC.le hm_pos hm_le_R
    · have hx_lt : R < |x| := by
        have hx_neg : x < 0 := lt_of_lt_of_le (Set.mem_Iio.mp hx) (by linarith)
        rw [abs_of_neg hx_neg]
        linarith [Set.mem_Iio.mp hx]
      have h1 : |seq m x| ≤ C / |x| ^ 2 := htail m hm x hx_lt
      simpa [div_eq_mul_inv, sq_abs] using h1
  have hbd_Ioi : ∫ x in Set.Ioi R, |seq m x| ≤ C / (m : ℝ) := by
    have hmono := setIntegral_mono_on (hint_piece (Set.Ioi R)) hint_inv_Ioi measurableSet_Ioi
      fun x hx ↦ ?_
    · refine hmono.trans ?_
      rw [integral_const_mul, integral_Ioi_inv_sq_eq hR_pos, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hC.le hm_pos hm_le_R
    · have hx_lt : R < |x| := lt_of_lt_of_le (Set.mem_Ioi.mp hx) (le_abs_self x)
      have h1 : |seq m x| ≤ C / |x| ^ 2 := htail m hm x hx_lt
      simpa [div_eq_mul_inv, sq_abs] using h1
  have hbd_stripL : ∫ x in Set.Ioc (-R) (-(m : ℝ)), |seq m x| ≤ D / (m : ℝ) := by
    have heq : ∫ x in Set.Ioc (-R) (-(m : ℝ)), |seq m x| =
        ∫ x in (-(m : ℝ) - 1 / (m : ℝ))..(-(m : ℝ)), |seq m x| := by
      rw [intervalIntegral.integral_of_le (by linarith [show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity])]
      congr 1
      dsimp [R]
      ring_nf
    rw [heq]
    exact (hstrip m hm).1
  have hbd_stripR : ∫ x in Set.Ioc (m : ℝ) R, |seq m x| ≤ E / (m : ℝ) := by
    have heq : ∫ x in Set.Ioc (m : ℝ) R, |seq m x| =
        ∫ x in (m : ℝ)..((m : ℝ) + 1 / (m : ℝ)), |seq m x| :=
      (intervalIntegral.integral_of_le hm_le_R).symm
    rw [heq]
    exact (hstrip m hm).2
  calc
    ‖∫ x in (Set.Ioc (-(m : ℝ)) (m : ℝ))ᶜ,
        Complex.exp (-(x * k : ℂ) * Complex.I) * (seq m x : ℂ)‖
        ≤ ∫ x in (Set.Ioc (-(m : ℝ)) (m : ℝ))ᶜ, |seq m x| := hnorm_compl
    _ = ((∫ x in Set.Iic (-R), |seq m x|) + ∫ x in Set.Ioc (-R) (-(m : ℝ)), |seq m x|) +
        ((∫ x in Set.Ioc (m : ℝ) R, |seq m x|) + ∫ x in Set.Ioi R, |seq m x|) := by
      rw [hsplit1, hsplit_left, hsplit_right]
    _ ≤ (C / (m : ℝ) + D / (m : ℝ)) + (E / (m : ℝ) + C / (m : ℝ)) := by gcongr
    _ = (2 * C + D + E) / (m : ℝ) := by ring

/-- **Lemma `sequences` (generalized)**: for any non-oscillatory function `f` of very moderate
decrease and any approximating sequence `seq` (`IsApproxSeq f seq`), the Fourier transforms
`bochnerFourier (seq m)` converge uniformly to `improperFourier f` on `{k | k₀ ≤ |k|}` for every
`k₀ > 0`, and consequently `improperFourier f` is continuous on `ℝ \ {0}`. -/
theorem tendstoUniformlyOn_bochnerFourier_of_isApproxSeq {f : ℝ → ℝ} {seq : ℕ → ℝ → ℝ}
    (hf : IsVeryModerateDecrease f) (hf_no : IsNonOscillatory f) (hseq : IsApproxSeq f seq)
    {k₀ : ℝ} (hk₀ : 0 < k₀) :
    TendstoUniformlyOn
      (fun m k ↦ MeasureTheory.bochnerFourier (fun x ↦ (seq m x : ℂ)) k)
      (fun k ↦ improperFourier (fun x ↦ (f x : ℂ)) k)
      atTop {k : ℝ | k₀ ≤ |k|} := by
  obtain ⟨E, _, C_tail, hC_tail, htail⟩ :=
    hf.exists_tail_bound_symmTruncFourier hf_no.isEventuallyMonotone
  obtain ⟨K, _, happrox_bd⟩ := bochnerFourier_sub_symmTruncFourier_norm_le hseq
  let C_tot : ℝ := K + C_tail / k₀
  have hC_tot : 0 < C_tot := by positivity
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max E (C_tot / ε))
  refine eventually_atTop.mpr ⟨max 1 M₀, fun m hm k hk ↦ ?_⟩
  have hm1 : 1 ≤ m := (le_max_left 1 M₀).trans hm
  have hm_gt : max E (C_tot / ε) < (m : ℝ) := by
    have hM₀_le : (M₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_max_right 1 M₀).trans hm
    exact hM₀.trans_le hM₀_le
  have hEm : E ≤ (m : ℝ) := (le_max_left E (C_tot / ε)).trans hm_gt.le
  have hk_ne : k ≠ 0 := abs_pos.mp (lt_of_lt_of_le hk₀ hk)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have h1 := happrox_bd m hm1 k
  have h2 := htail (m : ℝ) hEm k hk_ne
  have h2' : ‖improperFourier (fun x ↦ (f x : ℂ)) k -
      symmTruncFourier (fun x ↦ (f x : ℂ)) (m : ℝ) k‖ ≤ (C_tail / k₀) / (m : ℝ) := by
    refine h2.trans ?_
    rw [div_div]
    refine div_le_div_of_nonneg_left hC_tail.le (mul_pos hk₀ hm_pos) ?_
    exact mul_le_mul_of_nonneg_right hk hm_pos.le
  rw [dist_eq_norm]
  calc
    ‖improperFourier (fun x ↦ (f x : ℂ)) k -
        MeasureTheory.bochnerFourier (fun x ↦ (seq m x : ℂ)) k‖
        = ‖(improperFourier (fun x ↦ (f x : ℂ)) k -
            symmTruncFourier (fun x ↦ (f x : ℂ)) (m : ℝ) k) -
          (MeasureTheory.bochnerFourier (fun x ↦ (seq m x : ℂ)) k -
            symmTruncFourier (fun x ↦ (f x : ℂ)) (m : ℝ) k)‖ := by ring_nf
    _ ≤ ‖improperFourier (fun x ↦ (f x : ℂ)) k -
            symmTruncFourier (fun x ↦ (f x : ℂ)) (m : ℝ) k‖ +
        ‖MeasureTheory.bochnerFourier (fun x ↦ (seq m x : ℂ)) k -
            symmTruncFourier (fun x ↦ (f x : ℂ)) (m : ℝ) k‖ := norm_sub_le _ _
    _ ≤ (C_tail / k₀) / (m : ℝ) + K / (m : ℝ) := add_le_add h2' h1
    _ = C_tot / (m : ℝ) := by dsimp [C_tot]; ring
    _ < ε := by
      rw [div_lt_iff₀ hm_pos, mul_comm ε (m : ℝ)]
      have hC_lt : C_tot / ε < (m : ℝ) := lt_of_le_of_lt (le_max_right E (C_tot / ε)) hm_gt
      exact (div_lt_iff₀ hε).mp hC_lt

/-- Continuity of `improperFourier f` on `ℝ \ {0}` for any eventually monotone function of very
moderate decrease. -/
theorem continuousOn_improperFourier_ne_zero {f : ℝ → ℝ}
    (hf : IsVeryModerateDecrease f) (hf_ev : IsEventuallyMonotone f) :
    ContinuousOn (fun k : ℝ ↦ improperFourier (fun x ↦ (f x : ℂ)) k) {k : ℝ | k ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun k ↦ ?_
  have hk_ne : (k : ℝ) ≠ 0 := k.2
  have hk0 : 0 < |((k : ℝ))| / 2 := by positivity
  obtain ⟨E, _, C, hC, htail⟩ := hf.exists_tail_bound_symmTruncFourier hf_ev
  have hunif : TendstoUniformlyOn
      (fun r : ℝ ↦ fun x : ℝ ↦ symmTruncFourier (fun y ↦ (f y : ℂ)) r x)
      (fun x : ℝ ↦ improperFourier (fun y ↦ (f y : ℂ)) x)
      atTop {x : ℝ | |(k : ℝ)| / 2 ≤ |x|} := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    refine eventually_atTop.mpr ⟨max E (C / (|(k : ℝ)| / 2 * ε) + 1), fun r hr x hx ↦ ?_⟩
    have hEr : E ≤ r := (le_max_left _ _).trans hr
    have hx_ne : x ≠ 0 := abs_pos.mp (lt_of_lt_of_le hk0 hx)
    have hr_gt : C / (|(k : ℝ)| / 2 * ε) < r := by
      have := (le_max_right E (C / (|(k : ℝ)| / 2 * ε) + 1)).trans hr
      linarith
    have hr_pos : 0 < r := by linarith
    rw [dist_eq_norm]
    refine (htail r hEr x hx_ne).trans_lt ?_
    have hle : C / (|x| * r) ≤ C / (|(k : ℝ)| / 2 * r) :=
      div_le_div_of_nonneg_left hC.le (mul_pos hk0 hr_pos)
        (mul_le_mul_of_nonneg_right hx hr_pos.le)
    refine hle.trans_lt ?_
    rw [div_lt_iff₀ (mul_pos hk0 hr_pos)]
    have hmul := (div_lt_iff₀ (mul_pos hk0 hε)).mp hr_gt
    nlinarith
  have hcont_on : ContinuousOn (fun x : ℝ ↦ improperFourier (fun y ↦ (f y : ℂ)) x)
      {x : ℝ | |(k : ℝ)| / 2 ≤ |x|} :=
    hunif.continuousOn (eventually_atTop.mpr ⟨E, fun r _ ↦
      (continuous_symmTruncFourier
        (Complex.continuous_ofReal.comp hf.continuous) r).continuousOn⟩).frequently
  have hnhds : {x : {y : ℝ // y ≠ 0} | |(k : ℝ)| / 2 ≤ |(x : ℝ)|} ∈ 𝓝 k := by
    have hopen : IsOpen {x : {y : ℝ // y ≠ 0} | |(k : ℝ)| / 2 < |(x : ℝ)|} :=
      isOpen_lt continuous_const (continuous_abs.comp continuous_subtype_val)
    refine mem_nhds_iff.mpr ⟨{x : {y : ℝ // y ≠ 0} | |(k : ℝ)| / 2 < |(x : ℝ)|},
      fun x hx ↦ Set.mem_ofPred.mpr (Set.mem_ofPred.mp hx).le, hopen, ?_⟩
    change |(k : ℝ)| / 2 < |(k : ℝ)|
    linarith [abs_pos.mpr hk_ne]
  have hcont_sub : ContinuousOn (fun x : {y : ℝ // y ≠ 0} ↦
      improperFourier (fun y ↦ (f y : ℂ)) x) {x | |(k : ℝ)| / 2 ≤ |(x : ℝ)|} :=
    hcont_on.comp continuous_subtype_val.continuousOn (fun _ hx ↦ hx)
  exact hcont_sub.continuousAt hnhds

/-- **Lemma `sequences`** (generalized): for any non-oscillatory function `f` of very moderate
decrease and any approximating sequence `seq` (`IsApproxSeq f seq`), `bochnerFourier (seq m)`
converges pointwise on `{k | k ≠ 0}` and uniformly on `{k | k₀ ≤ |k|}` (hence on `{k | k₀ < |k|}`)
for every `k₀ > 0` to `improperFourier f`, and `improperFourier f` is continuous on `ℝ \ {0}`. -/
theorem sequences {f : ℝ → ℝ} {seq : ℕ → ℝ → ℝ}
    (hf : IsVeryModerateDecrease f) (hf_no : IsNonOscillatory f) (hseq : IsApproxSeq f seq) :
    (∀ k₀ : ℝ, 0 < k₀ →
      TendstoUniformlyOn
        (fun m k ↦ MeasureTheory.bochnerFourier (fun x ↦ (seq m x : ℂ)) k)
        (fun k ↦ improperFourier (fun x ↦ (f x : ℂ)) k)
        atTop {k : ℝ | k₀ ≤ |k|}) ∧
    (∀ k : ℝ, k ≠ 0 →
      Tendsto (fun m ↦ MeasureTheory.bochnerFourier (fun x ↦ (seq m x : ℂ)) k)
        atTop (𝓝 (improperFourier (fun x ↦ (f x : ℂ)) k))) ∧
    ContinuousOn (fun k : ℝ ↦ improperFourier (fun x ↦ (f x : ℂ)) k) {k : ℝ | k ≠ 0} := by
  refine ⟨fun k₀ hk₀ ↦ tendstoUniformlyOn_bochnerFourier_of_isApproxSeq hf hf_no hseq hk₀,
    fun k hk ↦ ?_, continuousOn_improperFourier_ne_zero hf hf_no.isEventuallyMonotone⟩
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  exact (tendstoUniformlyOn_bochnerFourier_of_isApproxSeq hf hf_no hseq hk_pos).tendsto_at
    (le_refl |k|)

end Papers.arxiv_2301_07106
