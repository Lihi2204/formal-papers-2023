module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Vasin, "A T(L) theorem for the
   Calder\'{o}n--Zygmund operators in BMO($\mathbb{R}^d$)", arXiv:2308.10887,
   https://arxiv.org/abs/2308.10887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10887.CalderonCommutator1DBridge

import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Hilbert Transform of $1$ and $A'$ on Intervals ($\mathcal{H}_Q 1 = 0$ and $\mathcal{H}_Q A'$)

This module establishes the two Hilbert-transform ingredients needed for §4.1 of Vasin's paper:

1. Direct improper-integral evaluation showing $\mathcal{H}_Q 1 = 0$ almost everywhere on $Q$
   (`ae_localCZBounded_hilbert1D_const_one`, `ae_localCZBounded_hilbertRaw1D_const_one`) and the
   consequent reduction $\mathcal{H}_Q g = \mathcal{H}_Q(g - g_{2Q})$ a.e. on $Q$
   (`ae_localCZBounded_hilbert1D_eq_subAvg`).
2. Identification of $\mathcal{H}_Q A'$ with $\mathrm{Re}\, H(A')$ modulo a cube-dependent
   constant almost everywhere on $Q$
   (`ae_localCZBounded_hilbert1D_deriv_sub_hilbertOfDeriv_eq_const`).

All results are proved in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2308_10887.l2ToReal1D_indicatorTwoCubeLp_one`: identification of the
  $L^2(\mathbb{R})$ pullback of $\mathbf{1}_{2Q}$ with
  `intervalIndicatorL2 (Q.c 0 - Q.ℓ) (Q.c 0 + Q.ℓ)`.
* `Papers.arxiv_2308_10887.ae_localCZBounded_hilbert1D_const_one`,
  `Papers.arxiv_2308_10887.ae_localCZBounded_hilbertRaw1D_const_one`: $\mathcal{H}_Q 1 = 0$ a.e.
  on $Q$.
* `Papers.arxiv_2308_10887.ae_localCZBounded_hilbert1D_eq_subAvg`: $\mathcal{H}_Q g =
  \mathcal{H}_Q(g - g_{2Q})$ a.e. on $Q$ for $g \in \mathrm{BMO}(\mathbb{R})$.
* `Papers.arxiv_2308_10887.ae_localCZBounded_hilbert1D_deriv_sub_hilbertOfDeriv_eq_const`:
  $\mathcal{H}_Q A' = \mathrm{Re}(H(A')) + C_2(Q)$ a.e. on $Q$.

## Source correspondence

* `main.tex`: §4.1 (lines 600–625, $\mathcal{H}_Q 1 = 0$ and
  relation between $\mathcal{H}_Q A'$ and $H(A')$).
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2308_10887

local notation "RSpace" d:arg => EuclideanSpace ℝ (Fin d)

/-! ### 1. 1D Cube Helpers and Vanishing $\mathcal{H}_Q 1 = 0$ (`main.tex` lines 613–621) -/

/-- Almost every point of a 1D cube `Q` lies in the open interval
`(Q.c 0 - Q.ℓ / 2, Q.c 0 + Q.ℓ / 2)`. -/
theorem ae_cube1D_mem_Ioo (Q : Cube 1) :
    ∀ᵐ x : RSpace 1, x ∈ Q.toSet → x 0 ∈ Set.Ioo (Q.c 0 - Q.ℓ / 2) (Q.c 0 + Q.ℓ / 2) := by
  set c := Q.c 0; set ℓ := Q.ℓ
  have h1 := compl_mem_ae_iff.mpr <|
    (measurePreserving_e1D.measure_preimage
      (measurableSet_singleton (c - ℓ / 2)).nullMeasurableSet).trans (measure_singleton _)
  have h2 := compl_mem_ae_iff.mpr <|
    (measurePreserving_e1D.measure_preimage
      (measurableSet_singleton (c + ℓ / 2)).nullMeasurableSet).trans (measure_singleton _)
  filter_upwards [h1, h2] with x hx1 hx2 hxQ
  rw [cube1D_toSet_eq_preimage Q] at hxQ
  simp only [mem_compl_iff, mem_preimage, mem_singleton_iff, e1D_apply] at hx1 hx2
  exact ⟨lt_of_le_of_ne hxQ.1 (Ne.symm hx1), lt_of_le_of_ne hxQ.2 hx2⟩

/-- The complexified $L^2(\mathbb{R})$ pullback of `indicatorTwoCubeLp Q 1` equals
`intervalIndicatorL2 (Q.c 0 - Q.ℓ) (Q.c 0 + Q.ℓ)`. -/
theorem l2ToReal1D_indicatorTwoCubeLp_one (Q : Cube 1) :
    realToComplexLp (l2ToReal1D (indicatorTwoCubeLp Q (fun _ ↦ (1 : ℝ)))) =
      intervalIndicatorL2 (Q.c 0 - Q.ℓ) (Q.c 0 + Q.ℓ) := by
  have h1_mem : MemLp (fun _ : RSpace 1 ↦ (1 : ℝ)) 2
      (volume.restrict (Q.dilate 2 two_pos).toSet) :=
    (memCubeBMO_const 1).memLp_two_restrict (Q.dilate 2 two_pos)
  apply Lp.ext
  have hpre :=
    measurePreserving_e1D_symm.quasiMeasurePreserving.ae (coeFn_indicatorTwoCubeLp h1_mem)
  filter_upwards [coeFn_realToComplexLp (l2ToReal1D (indicatorTwoCubeLp Q (fun _ ↦ 1))),
    coeFn_l2ToReal1D (indicatorTwoCubeLp Q (fun _ ↦ 1)), hpre,
    coeFn_intervalIndicatorL2 (Q.c 0 - Q.ℓ) (Q.c 0 + Q.ℓ)] with t hrc hl2 hind hiv
  rw [hrc, hl2, hind, hiv, cube1D_dilate_two_toSet_eq_preimage Q]
  by_cases ht : t ∈ Set.Icc (Q.c 0 - Q.ℓ) (Q.c 0 + Q.ℓ)
  · simp [ht]
  · simp [ht]

private lemma integrableOn_hilbert_tail_real (Q : Cube 1) {t : ℝ}
    (ht : t ∈ Set.Ioo (Q.c 0 - Q.ℓ / 2) (Q.c 0 + Q.ℓ / 2)) :
    IntegrableOn (fun y : ℝ ↦ (Real.pi * (t - y))⁻¹ - (Real.pi * (Q.c 0 - y))⁻¹)
      (Set.Icc (Q.c 0 - Q.ℓ) (Q.c 0 + Q.ℓ))ᶜ volume := by
  set c := Q.c 0; set ℓ := Q.ℓ; set a := c - ℓ; set b := c + ℓ
  set D := Q.dilate 2 two_pos
  have hmemQ : e1D.symm t ∈ Q.toSet := by
    rw [cube1D_toSet_eq_preimage Q, mem_preimage, e1D.apply_symm_apply]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨C₀, C, δ, hK⟩ := isVasinCZOperator_hilbert1D.1
  have hint1 := integrableOn_sub_center_mul_of_memCubeBMO hK (memCubeBMO_const 1) Q hmemQ
  have hint_ind : Integrable
      (D.toSetᶜ.indicator fun y : RSpace 1 ↦
        (hilbertKernel1D (e1D.symm t) y - hilbertKernel1D Q.c y) * 1) volume :=
    (integrable_indicator_iff D.measurableSet_toSet.compl).2 hint1
  have hcov := (measurePreserving_e1D_symm.integrable_comp_emb
    e1DMeas.symm.measurableEmbedding).2 hint_ind
  rw [← integrable_indicator_iff measurableSet_Icc.compl]
  refine hcov.congr (.of_forall fun y ↦ ?_)
  have hmem : e1D.symm y ∈ D.toSetᶜ ↔ y ∈ (Set.Icc a b)ᶜ := by
    rw [mem_compl_iff, mem_compl_iff, cube1D_dilate_two_toSet_eq_preimage Q,
      mem_preimage, e1D.apply_symm_apply]
  dsimp only [Function.comp_apply]
  by_cases hy : y ∈ (Set.Icc a b)ᶜ
  · rw [indicator_of_mem hy, indicator_of_mem (hmem.2 hy)]
    simp [hilbertKernel1D_def, transportKernel1D_apply, hilbertKernelReal_def, c]
  · rw [indicator_of_notMem hy, indicator_of_notMem (mt hmem.1 hy)]

private lemma localCZTail_hilbert1D_eq_improper (Q : Cube 1) {t : ℝ}
    (ht : t ∈ Set.Ioo (Q.c 0 - Q.ℓ / 2) (Q.c 0 + Q.ℓ / 2)) :
    localCZTail hilbertKernel1D Q (fun _ ↦ 1) (e1D.symm t) =
      (∫ y in Set.Ioi (Q.c 0 + Q.ℓ), ((Real.pi * (t - y))⁻¹ - (Real.pi * (Q.c 0 - y))⁻¹)) +
      ∫ y in Set.Iic (Q.c 0 - Q.ℓ), ((Real.pi * (t - y))⁻¹ - (Real.pi * (Q.c 0 - y))⁻¹) := by
  set c := Q.c 0; set ℓ := Q.ℓ; set a := c - ℓ; set b := c + ℓ
  set D := Q.dilate 2 two_pos
  have hint_full := integrableOn_hilbert_tail_real Q ht
  have hcompl_eq : (Set.Icc a b)ᶜ = Set.Iio a ∪ Set.Ioi b := by
    ext y; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    constructor
    · intro h; by_contra h'; simp only [not_or, not_lt] at h'; exact h h'
    · rintro (h | h) ⟨h1, h2⟩ <;> linarith
  have hdisj : Disjoint (Set.Iio a) (Set.Ioi b) := Set.disjoint_left.2 fun y h1 h2 ↦ by
    have : a < b := by dsimp [a, b]; linarith [Q.ℓ_pos]
    linarith [show y < a from h1, show b < y from h2]
  have hcov : localCZTail hilbertKernel1D Q (fun _ ↦ 1) (e1D.symm t) =
      ∫ y in (Set.Icc a b)ᶜ, ((Real.pi * (t - y))⁻¹ - (Real.pi * (c - y))⁻¹) := by
    rw [localCZTail_def, ← integral_indicator D.measurableSet_toSet.compl,
      ← integral_indicator measurableSet_Icc.compl]
    have hmp_meas : MeasurePreserving (e1DMeas.symm : ℝ → RSpace 1) volume volume :=
      measurePreserving_e1D_symm
    have hmp := hmp_meas.integral_comp'
      (g := D.toSetᶜ.indicator fun y : RSpace 1 ↦
        (hilbertKernel1D (e1D.symm t) y - hilbertKernel1D Q.c y) * 1)
    rw [← hmp]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have hmem : e1D.symm y ∈ D.toSetᶜ ↔ y ∈ (Set.Icc a b)ᶜ := by
      rw [mem_compl_iff, mem_compl_iff, cube1D_dilate_two_toSet_eq_preimage Q,
        mem_preimage, e1D.apply_symm_apply]
    change D.toSetᶜ.indicator _ (e1D.symm y) = (Set.Icc a b)ᶜ.indicator _ y
    by_cases hy : y ∈ (Set.Icc a b)ᶜ
    · rw [indicator_of_mem hy, indicator_of_mem (hmem.2 hy)]
      simp [hilbertKernel1D_def, transportKernel1D_apply, hilbertKernelReal_def, c]
    · rw [indicator_of_notMem hy, indicator_of_notMem (mt hmem.1 hy)]
  rw [hcov, hcompl_eq, setIntegral_union hdisj measurableSet_Ioi
    (hint_full.mono_set (hcompl_eq ▸ subset_union_left))
    (hint_full.mono_set (hcompl_eq ▸ subset_union_right)),
    setIntegral_congr_set Iio_ae_eq_Iic, add_comm]

private lemma tendsto_log_sub_div_sub_atTop (c t : ℝ) :
    Tendsto (fun y : ℝ ↦ Real.pi⁻¹ * Real.log ((y - c) / (y - t))) atTop (𝓝 0) := by
  have hratio : Tendsto (fun y : ℝ ↦ (1 - c / y) / (1 - t / y)) atTop (𝓝 ((1 - 0) / (1 - 0))) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)).div
      (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)) (by norm_num)
  simp only [sub_zero, div_one] at hratio
  have hquot : Tendsto (fun y : ℝ ↦ (y - c) / (y - t)) atTop (𝓝 1) := by
    refine hratio.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    field_simp [hy.ne']
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hquot
  rw [Real.log_one] at hlog
  simpa using tendsto_const_nhds.mul hlog

private lemma tendsto_log_sub_div_sub_atBot (c t : ℝ) :
    Tendsto (fun y : ℝ ↦ Real.pi⁻¹ * Real.log ((c - y) / (t - y))) atBot (𝓝 0) := by
  have hratio : Tendsto (fun y : ℝ ↦ (1 - c / y) / (1 - t / y)) atBot (𝓝 ((1 - 0) / (1 - 0))) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.div_atBot tendsto_id)).div
      (tendsto_const_nhds.sub (tendsto_const_nhds.div_atBot tendsto_id)) (by norm_num)
  simp only [sub_zero, div_one] at hratio
  have hquot : Tendsto (fun y : ℝ ↦ (c - y) / (t - y)) atBot (𝓝 1) := by
    refine hratio.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with y hy
    have hy_ne : y ≠ 0 := hy.ne
    rw [show 1 - c / y = (c - y) / (-y) by field_simp; ring,
      show 1 - t / y = (t - y) / (-y) by field_simp; ring,
      div_div_div_cancel_right₀ (neg_ne_zero.mpr hy_ne)]
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hquot
  rw [Real.log_one] at hlog
  simpa using tendsto_const_nhds.mul hlog

/-- **Vanishing of $\mathcal{H}_Q 1$ on $Q$ (`main.tex` §4.1, lines 613–621)**:
`localCZBounded hilbert1D hilbertKernel1D Q (fun _ ↦ 1) = 0` almost everywhere on `Q.toSet`. -/
theorem ae_localCZBounded_hilbert1D_const_one (Q : Cube 1) :
    localCZBounded hilbert1D hilbertKernel1D Q (fun _ ↦ 1) =ᵐ[volume.restrict Q.toSet] 0 := by
  set c := Q.c 0; set ℓ := Q.ℓ; set a := c - ℓ; set b := c + ℓ
  have hℓ : 0 < ℓ := Q.ℓ_pos
  have hHilb_ae : ∀ᵐ x : RSpace 1,
      x 0 ∉ ({a, b} : Set ℝ) →
        (hilbert1D (indicatorTwoCubeLp Q (fun _ ↦ 1)) : RSpace 1 → ℝ) x =
          Real.pi⁻¹ * Real.log (|x 0 - a| / |x 0 - b|) := by
    have hae1 := measurePreserving_e1D.quasiMeasurePreserving.ae
      (ae_hilbertTransform_indicator_Icc a b (by dsimp [a, b]; linarith))
    have hae2 := coeFn_transportOp1D hilbertL2Real (indicatorTwoCubeLp Q (fun _ ↦ 1))
    have hae3 := measurePreserving_e1D.quasiMeasurePreserving.ae
      (coeFn_hilbertL2Real (l2ToReal1D (indicatorTwoCubeLp Q (fun _ ↦ 1))))
    filter_upwards [hae1, hae2, hae3] with x hx1 hx2 hx3 hnot
    simp only [e1D_apply] at hx1 hx3
    have h2' := hx2
    change (hilbert1D (indicatorTwoCubeLp Q (fun _ ↦ 1)) : RSpace 1 → ℝ) x =
      (hilbertL2Real (l2ToReal1D (indicatorTwoCubeLp Q (fun _ ↦ 1)))) (x 0) at h2'
    rw [h2', hx3, l2ToReal1D_indicatorTwoCubeLp_one Q, hx1 hnot, Complex.ofReal_re]
  rw [Filter.EventuallyEq, ae_restrict_iff' Q.measurableSet_toSet]
  filter_upwards [ae_cube1D_mem_Ioo Q, hHilb_ae] with x hx_Ioo hx_H hxQ
  have hx_oo := hx_Ioo hxQ
  have hnot_ab : x 0 ∉ ({a, b} : Set ℝ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h) <;> [linarith [hx_oo.1]; linarith [hx_oo.2]]
  have hxt_eq : e1D.symm (x 0) = x := by ext i; fin_cases i; rfl
  have hH := hx_H hnot_ab
  have htail := localCZTail_hilbert1D_eq_improper Q hx_oo
  rw [hxt_eq] at htail
  have hint_full := integrableOn_hilbert_tail_real Q hx_oo
  have hint_Ioi : IntegrableOn (fun y : ℝ ↦ (Real.pi * (x 0 - y))⁻¹ - (Real.pi * (c - y))⁻¹)
      (Set.Ioi b) volume :=
    hint_full.mono_set fun y hy ↦ fun hm ↦ by linarith [hm.2, show b < y from hy]
  have hint_Iic : IntegrableOn (fun y : ℝ ↦ (Real.pi * (x 0 - y))⁻¹ - (Real.pi * (c - y))⁻¹)
      (Set.Iic a) volume := by
    rw [integrableOn_congr_set_ae Iio_ae_eq_Iic.symm]
    exact hint_full.mono_set fun y hy ↦ fun hm ↦ by linarith [hm.1, show y < a from hy]
  have hIoi_val : ∫ y in Set.Ioi b, ((Real.pi * (x 0 - y))⁻¹ - (Real.pi * (c - y))⁻¹) =
      Real.pi⁻¹ * Real.log ((b - x 0) / ℓ) := by
    have hder : ∀ y ∈ Set.Ici b,
        HasDerivAt (fun z : ℝ ↦ Real.pi⁻¹ * Real.log ((z - c) / (z - x 0)))
          ((Real.pi * (x 0 - y))⁻¹ - (Real.pi * (c - y))⁻¹) y := fun y hy ↦ by
      have hy' : b ≤ y := hy; dsimp [b] at hy'
      have hyc : 0 < y - c := by linarith
      have hyx : 0 < y - x 0 := by linarith [hx_oo.2]
      let h1 := ((hasDerivAt_id' y).sub_const c).fun_div
        ((hasDerivAt_id' y).sub_const (x 0)) hyx.ne'
      exact ((h1.log (div_pos hyc hyx).ne').const_mul Real.pi⁻¹).congr_deriv (by
        field_simp [Real.pi_ne_zero, hyc.ne', hyx.ne',
          (by linarith : x 0 - y ≠ 0), (by linarith : c - y ≠ 0)]; ring)
    have hev := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hder hint_Ioi
      (tendsto_log_sub_div_sub_atTop c (x 0))
    rw [hev, zero_sub, ← mul_neg, ← Real.log_inv, inv_div,
      show b - c = ℓ by dsimp [b]; ring]
  have hIic_val : ∫ y in Set.Iic a, ((Real.pi * (x 0 - y))⁻¹ - (Real.pi * (c - y))⁻¹) =
      Real.pi⁻¹ * Real.log (ℓ / (x 0 - a)) := by
    have hder : ∀ y ∈ Set.Iic a,
        HasDerivAt (fun z : ℝ ↦ Real.pi⁻¹ * Real.log ((c - z) / (x 0 - z)))
          ((Real.pi * (x 0 - y))⁻¹ - (Real.pi * (c - y))⁻¹) y := fun y hy ↦ by
      have hy' : y ≤ a := hy; dsimp [a] at hy'
      have hcy : 0 < c - y := by linarith
      have hxy : 0 < x 0 - y := by linarith [hx_oo.1]
      let h1 := ((hasDerivAt_const y c).fun_sub (hasDerivAt_id' y)).fun_div
        ((hasDerivAt_const y (x 0)).fun_sub (hasDerivAt_id' y)) hxy.ne'
      exact ((h1.log (div_pos hcy hxy).ne').const_mul Real.pi⁻¹).congr_deriv (by
        field_simp [Real.pi_ne_zero, hcy.ne', hxy.ne']; ring)
    have hev := MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto' hder hint_Iic
      (tendsto_log_sub_div_sub_atBot c (x 0))
    rw [hev, sub_zero, show c - a = ℓ by dsimp [a]; ring]
  rw [localCZBounded_def, hH, htail, hIoi_val, hIic_val]
  have hxa : 0 < x 0 - a := by dsimp [a]; linarith [hx_oo.1]
  have hbx : 0 < b - x 0 := by dsimp [b]; linarith [hx_oo.2]
  rw [abs_of_pos hxa, abs_sub_comm (x 0) b, abs_of_pos hbx,
    ← mul_add, ← mul_add, ← add_assoc,
    ← Real.log_mul (div_pos hxa hbx).ne' (div_pos hbx hℓ).ne',
    ← Real.log_mul (mul_pos (div_pos hxa hbx) (div_pos hbx hℓ)).ne' (div_pos hℓ hxa).ne']
  have hprod : (x 0 - a) / (b - x 0) * ((b - x 0) / ℓ) * (ℓ / (x 0 - a)) = 1 := by
    field_simp [hxa.ne', hbx.ne', hℓ.ne']
  rw [hprod, Real.log_one, mul_zero, Pi.zero_apply]

/-- Raw-normalization counterpart of `ae_localCZBounded_hilbert1D_const_one`:
`localCZBounded hilbertRaw1D hilbertRawKernel1D Q (fun _ ↦ 1) = 0` almost everywhere on
`Q.toSet`. -/
theorem ae_localCZBounded_hilbertRaw1D_const_one (Q : Cube 1) :
    localCZBounded hilbertRaw1D hilbertRawKernel1D Q (fun _ ↦ 1) =ᵐ[volume.restrict Q.toSet] 0 := by
  have hscale := ae_restrict_of_ae (s := Q.toSet)
    (ae_localCZBounded_smul_op hilbert1D hilbertKernel1D Real.pi Q (fun _ ↦ 1))
  have hk_eq : hilbertRawKernel1D = fun x y ↦ Real.pi * hilbertKernel1D x y := by
    ext x y; exact hilbertRawKernel1D_eq_pi_mul x y
  filter_upwards [hscale, ae_localCZBounded_hilbert1D_const_one Q] with x hx1 hx2
  rw [hilbertRaw1D_eq_pi_smul, hk_eq, hx1, hx2, Pi.zero_apply, mul_zero]

/-- On any cube $Q \subset \mathbb{R}$, $\mathcal{H}_Q g = \mathcal{H}_Q(g - g_{2Q})$ almost
everywhere on $Q$. -/
theorem ae_localCZBounded_hilbert1D_eq_subAvg (Q : Cube 1) {g : RSpace 1 → ℝ}
    (hg_bmo : MemCubeBMO g) :
    localCZBounded hilbert1D hilbertKernel1D Q g =ᵐ[volume.restrict Q.toSet]
      localCZBoundedSubAvg hilbert1D hilbertKernel1D Q g := by
  set D := Q.dilate 2 two_pos; set gD := cubeAvg g D
  have hg2 : MemLp g 2 (volume.restrict D.toSet) := hg_bmo.memLp_two_restrict D
  have h1_mem : MemLp (fun _ : RSpace 1 ↦ (1 : ℝ)) 2 (volume.restrict D.toSet) :=
    (memCubeBMO_const 1).memLp_two_restrict D
  have hsub_mem : MemLp (fun y ↦ g y - gD) 2 (volume.restrict D.toSet) :=
    hg2.sub ((memCubeBMO_const gD).memLp_two_restrict D)
  have hLp : indicatorTwoCubeLp Q g =
      gD • indicatorTwoCubeLp Q (fun _ ↦ 1) +
        indicatorTwoCubeLp Q (fun y ↦ g y - gD) := by
    rw [← indicatorTwoCubeLp_const_smul gD h1_mem,
      ← indicatorTwoCubeLp_add (h1_mem.const_smul gD) hsub_mem]
    congr 1; ext y; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, add_sub_cancel]
  have hT_ae : ∀ᵐ x ∂volume.restrict Q.toSet,
      (hilbert1D (indicatorTwoCubeLp Q g) : RSpace 1 → ℝ) x =
        gD * (hilbert1D (indicatorTwoCubeLp Q (fun _ ↦ 1)) : RSpace 1 → ℝ) x +
          (hilbert1D (indicatorTwoCubeLp Q (fun y ↦ g y - gD)) : RSpace 1 → ℝ) x := by
    have hmap : hilbert1D (indicatorTwoCubeLp Q g) =
        gD • hilbert1D (indicatorTwoCubeLp Q (fun _ ↦ 1)) +
          hilbert1D (indicatorTwoCubeLp Q (fun y ↦ g y - gD)) := by
      rw [hLp, map_add, map_smul]
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_add
        (gD • hilbert1D (indicatorTwoCubeLp Q (fun _ ↦ 1)))
        (hilbert1D (indicatorTwoCubeLp Q (fun y ↦ g y - gD)))),
      ae_restrict_of_ae (Lp.coeFn_smul gD
        (hilbert1D (indicatorTwoCubeLp Q (fun _ ↦ 1))))] with x hadd hsm
    rw [hmap, hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul]
  obtain ⟨C₀, C, δ, hK⟩ := isVasinCZOperator_hilbert1D.1
  filter_upwards [ae_restrict_mem Q.measurableSet_toSet, hT_ae,
    ae_localCZBounded_hilbert1D_const_one Q] with x hxQ hT hH1
  have hi1 := integrableOn_sub_center_mul_of_memCubeBMO hK (memCubeBMO_const 1) Q hxQ
  have hi2 : IntegrableOn (fun y ↦ (hilbertKernel1D x y - hilbertKernel1D Q.c y) * (g y - gD))
      D.toSetᶜ volume :=
    integrableOn_sub_center_mul_of_memCubeBMO hK (hg_bmo.sub (memCubeBMO_const gD)) Q hxQ
  have htail : localCZTail hilbertKernel1D Q g x =
      gD * localCZTail hilbertKernel1D Q (fun _ ↦ 1) x +
        localCZTail hilbertKernel1D Q (fun y ↦ g y - gD) x := by
    rw [localCZTail_def, localCZTail_def, localCZTail_def, ← integral_const_mul,
      ← integral_add (hi1.const_mul gD) hi2]
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; ring)
  rw [localCZBounded_def, localCZBoundedSubAvg_def, localCZBounded_def, hT, htail]
  have hH1' := hH1; rw [localCZBounded_def, Pi.zero_apply] at hH1'
  linear_combination gD * hH1'

/-! ### 2. Identification $\mathcal{H}_Q A' = \mathrm{Re}\, H(A') + C_2(Q)$ on $Q$ -/

/-- On any cube $Q \subset \mathbb{R}$ and for any $L$-Lipschitz $A : \mathbb{R} \to \mathbb{R}$,
$\mathcal{H}_Q A' = \mathrm{Re}(H(A')) + C_2$ almost everywhere on $Q$ for a constant $C_2$
depending only on $A$ and $Q$. -/
theorem ae_localCZBounded_hilbert1D_deriv_sub_hilbertOfDeriv_eq_const
    (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A) (Q : Cube 1) :
    ∃ C₂ : ℝ, ∀ᵐ x ∂volume.restrict Q.toSet,
      localCZBounded hilbert1D hilbertKernel1D Q (fun y ↦ deriv A (y 0)) x =
        (hilbertOfDeriv A hA (x 0)).re + C₂ := by
  set c := Q.c 0; set ℓ := Q.ℓ; set a := c - ℓ; set b := c + ℓ
  have hℓ : 0 < ℓ := Q.ℓ_pos
  set N : ℕ := Nat.ceil (|c| + 2 * ℓ + 2)
  set M : ℝ := (2 : ℝ) ^ (N + 1)
  have hN_gt : |c| + 2 * ℓ + 2 ≤ (2 : ℝ) ^ N :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.lt_two_pow_self.le)
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hIcc_sub_BN : Set.Icc a b ⊆ Metric.ball (0 : ℝ) ((2 : ℝ) ^ N) := fun y hy ↦ by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
    have hca := le_abs_self c; have hnc := neg_le_abs c
    dsimp [a, b] at hy; constructor <;> linarith [hy.1, hy.2]
  have hBN_sub_BM : Metric.ball (0 : ℝ) ((2 : ℝ) ^ N) ⊆ Metric.ball (0 : ℝ) M :=
    Metric.ball_subset_ball (pow_le_pow_right₀ one_le_two (Nat.le_succ N))
  have hIcc_sub_BM : Set.Icc a b ⊆ Metric.ball (0 : ℝ) M := hIcc_sub_BN.trans hBN_sub_BM
  have hQ_ball_sub_BN : Metric.ball c (ℓ / 2) ⊆ Metric.ball (0 : ℝ) ((2 : ℝ) ^ N) := fun y hy ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
    have hca := le_abs_self c; have hnc := neg_le_abs c
    constructor <;> linarith
  have hc_abs : |c| < M := by
    have : (2 : ℝ) ^ N < M := by
      dsimp [M]; rw [pow_succ]
      linarith [show (0 : ℝ) < (2 : ℝ) ^ N by positivity]
    linarith
  let dA_fun : RSpace 1 → ℝ := fun y ↦ deriv A (y 0)
  have hdA_memLp_top : MemLp dA_fun ∞ volume :=
    MeasureTheory.memLp_top_of_bound
      ((measurable_deriv A).comp (e1D.continuous.measurable)).aestronglyMeasurable (L : ℝ)
      (.of_forall fun y ↦ by simpa [dA_fun] using norm_deriv_le_of_lipschitz hA (x₀ := y 0))
  have hdA_bmo : MemCubeBMO dA_fun := memCubeBMO_of_memLp_top hdA_memLp_top
  have hdA_mem : MemLp dA_fun 2 (volume.restrict (Q.dilate 2 two_pos).toSet) :=
    hdA_bmo.memLp_two_restrict (Q.dilate 2 two_pos)
  let dA_M : Lp ℂ 2 (volume : Measure ℝ) :=
    derivIndicatorLp hA (measurableSet_ball : MeasurableSet (Metric.ball (0 : ℝ) M))
      measure_ball_lt_top.ne
  let dA_Q : Lp ℂ 2 (volume : Measure ℝ) :=
    realToComplexLp (l2ToReal1D (indicatorTwoCubeLp Q dA_fun))
  have hdA_Q_ae : (dA_Q : ℝ → ℂ) =ᵐ[volume]
      (Set.Icc a b).indicator fun y : ℝ ↦ ((deriv A y : ℝ) : ℂ) := by
    have hpre := measurePreserving_e1D_symm.quasiMeasurePreserving.ae
      (coeFn_indicatorTwoCubeLp hdA_mem)
    filter_upwards [coeFn_realToComplexLp (l2ToReal1D (indicatorTwoCubeLp Q dA_fun)),
      coeFn_l2ToReal1D (indicatorTwoCubeLp Q dA_fun), hpre] with y h1 h2 h3
    rw [h1, h2, h3, cube1D_dilate_two_toSet_eq_preimage Q]
    by_cases hy : y ∈ Set.Icc a b <;> simp [hy, dA_fun, a, b, c, ℓ]
  let s_M : Set ℝ := Metric.closedBall (0 : ℝ) M \ Metric.ball c ℓ
  have hs_M_comp : IsCompact s_M := (isCompact_closedBall 0 M).diff Metric.isOpen_ball
  have hu_van : ∀ᵐ y : ℝ, y ∉ s_M → (dA_M - dA_Q) y = 0 := by
    filter_upwards [Lp.coeFn_sub dA_M dA_Q,
      coeFn_derivIndicatorLp hA measurableSet_ball measure_ball_lt_top.ne, hdA_Q_ae]
      with y hsub hm hq hnot
    rw [hsub, Pi.sub_apply, hm, hq]
    by_cases hy_ball : y ∈ Metric.ball c ℓ
    · have hy_icc : y ∈ Set.Icc a b := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy_ball; constructor <;> linarith
      simp [hy_icc, hIcc_sub_BM hy_icc]
    · have hy_not_cb : y ∉ Metric.closedBall (0 : ℝ) M := fun hcb ↦ hnot ⟨hcb, hy_ball⟩
      have hy_not_BM : y ∉ Metric.ball (0 : ℝ) M := fun hb ↦
        hy_not_cb (Metric.ball_subset_closedBall hb)
      have hy_not_icc : y ∉ Set.Icc a b := fun hi ↦ hy_not_BM (hIcc_sub_BM hi)
      simp [hy_not_BM, hy_not_icc]
  have hH_diff_ae : ∀ᵐ x : ℝ, x ∈ Metric.ball c (ℓ / 2) →
      MeasureTheory.hilbertTransform dA_M x - MeasureTheory.hilbertTransform dA_Q x =
        ∫ y in Metric.ball (0 : ℝ) M \ Set.Icc a b,
          (((Real.pi * (x - y))⁻¹ : ℝ) : ℂ) * ((deriv A y : ℝ) : ℂ) := by
    have hrep := MeasureTheory.ae_hilbertTransform_eq_integral (dA_M - dA_Q) hs_M_comp hu_van
    filter_upwards [hrep, Lp.coeFn_sub (MeasureTheory.hilbertTransform dA_M)
      (MeasureTheory.hilbertTransform dA_Q)] with x hx hsub hx_ball
    have hx_not_s : x ∉ s_M := fun hm ↦ by
      have h1 : |x - c| < ℓ / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hx_ball
      have h2 : ℓ ≤ |x - c| := by simpa [s_M, Metric.mem_ball, Real.dist_eq, not_lt] using hm.2
      linarith
    rw [← Pi.sub_apply, ← hsub, ← map_sub, hx hx_not_s,
      ← integral_indicator (measurableSet_ball.diff measurableSet_Icc)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub dA_M dA_Q,
      coeFn_derivIndicatorLp hA measurableSet_ball measure_ball_lt_top.ne, hdA_Q_ae]
      with y hsub hm hq
    rw [hsub, Pi.sub_apply, hm, hq, Complex.real_smul]
    by_cases hy_BM : y ∈ Metric.ball (0 : ℝ) M <;> by_cases hy_icc : y ∈ Set.Icc a b
    · simp [hy_BM, hy_icc]
    · simp [hy_BM, hy_icc]
    · exact False.elim (hy_BM (hIcc_sub_BM hy_icc))
    · simp [hy_BM, hy_icc]
  have hint_ann_re : ∀ z ∈ Metric.ball c (ℓ / 2), IntegrableOn
      (fun y : ℝ ↦ (Real.pi * (z - y))⁻¹ * deriv A y)
      (Metric.ball (0 : ℝ) M \ Set.Icc a b) volume := fun z hz ↦ by
    have hbd : ∀ y ∈ Metric.ball (0 : ℝ) M \ Set.Icc a b,
        |(Real.pi * (z - y))⁻¹ * deriv A y| ≤ Real.pi⁻¹ * (ℓ / 2)⁻¹ * L := fun y hy ↦ by
      have hzc : |z - c| < ℓ / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hz
      have hyc : ℓ < |y - c| := by
        rw [Set.mem_sdiff, Set.mem_Icc, not_and_or, not_le] at hy
        rcases hy.2 with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hzy : ℓ / 2 ≤ |z - y| := by
        have htri := dist_triangle y z c
        simp only [Real.dist_eq] at htri
        rw [abs_sub_comm y z] at htri
        linarith
      rw [abs_mul, abs_inv, abs_mul, abs_of_pos Real.pi_pos, mul_inv]
      refine mul_le_mul (mul_le_mul_of_nonneg_left (inv_anti₀ (half_pos hℓ) hzy)
        (inv_nonneg.mpr Real.pi_pos.le))
        (by simpa [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz hA (x₀ := y))
        (abs_nonneg _) (by positivity)
    have hsm : StronglyMeasurable fun y : ℝ ↦ (Real.pi * (z - y))⁻¹ * deriv A y :=
      (((continuous_const.mul (continuous_const.sub continuous_id)).measurable.inv).mul
        (measurable_deriv A)).stronglyMeasurable
    refine (integrableOn_const (C := Real.pi⁻¹ * (ℓ / 2)⁻¹ * L)
        ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top).ne).mono'
        hsm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_Icc)] with y hy
    simpa [Real.norm_eq_abs] using hbd y hy
  have hint_BMc : ∀ z : ℝ, |z| < M → IntegrableOn
      (fun y : ℝ ↦ ((Real.pi * (z - y))⁻¹ - (Real.pi * (0 - y))⁻¹) * deriv A y)
      (Metric.ball (0 : ℝ) M)ᶜ volume := fun z hz ↦ by
    refine ((integrableOn_hilbertKernel_sub_compl_ball hM_pos hz).norm.const_mul (L : ℝ)).mono'
      (((continuous_const.mul (continuous_const.sub continuous_id)).measurable.inv.sub
        (continuous_const.mul (continuous_const.sub continuous_id)).measurable.inv).mul
        (measurable_deriv A)).aestronglyMeasurable (.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (by simpa [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz hA (x₀ := y)) (abs_nonneg _)
  let C_ann : ℝ := ∫ y in Metric.ball (0 : ℝ) M \ Set.Icc a b, (Real.pi * (c - y))⁻¹ * deriv A y
  let C_far : ℝ := ∫ y in (Metric.ball (0 : ℝ) M)ᶜ,
    ((Real.pi * (c - y))⁻¹ - (Real.pi * (0 - y))⁻¹) * deriv A y
  let C_N : ℝ := (∫ y in Metric.ball (0 : ℝ) M \ Metric.ball (0 : ℝ) 2,
    (((Real.pi * (0 - y))⁻¹ : ℝ) : ℂ) * ((deriv A y : ℝ) : ℂ)).re
  refine ⟨C_N - C_ann - C_far, ?_⟩
  have hQ_ae_ball : ∀ᵐ x : RSpace 1, x ∈ Q.toSet → x 0 ∈ Metric.ball c (ℓ / 2) := by
    filter_upwards [ae_cube1D_mem_Ioo Q] with x hxQ_oo hxQ
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hx' := hxQ_oo hxQ
    exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  have hH_ae_x : ∀ᵐ x : RSpace 1,
      (hilbert1D (indicatorTwoCubeLp Q dA_fun) : RSpace 1 → ℝ) x =
        (MeasureTheory.hilbertTransform dA_Q (x 0)).re := by
    have hae1 := coeFn_transportOp1D hilbertL2Real (indicatorTwoCubeLp Q dA_fun)
    have hae2 := measurePreserving_e1D.quasiMeasurePreserving.ae
      (coeFn_hilbertL2Real (l2ToReal1D (indicatorTwoCubeLp Q dA_fun)))
    filter_upwards [hae1, hae2] with x hx1 hx2
    simp only [e1D_apply] at hx2
    have hx1' := hx1
    change (hilbert1D (indicatorTwoCubeLp Q dA_fun) : RSpace 1 → ℝ) x =
      (hilbertL2Real (l2ToReal1D (indicatorTwoCubeLp Q dA_fun))) (x 0) at hx1'
    rw [hx1', hx2]
  rw [ae_restrict_iff' Q.measurableSet_toSet]
  filter_upwards [hQ_ae_ball, hH_ae_x,
    measurePreserving_e1D.quasiMeasurePreserving.ae (ae_hilbertOfDeriv_eq_piece A hA N),
    measurePreserving_e1D.quasiMeasurePreserving.ae hH_diff_ae]
    with x hxball hxH hxpiece hxHd hxQ
  simp only [e1D_apply] at hxpiece hxHd
  have hx_oo : x 0 ∈ Metric.ball c (ℓ / 2) := hxball hxQ
  have hx_BN : x 0 ∈ Metric.ball (0 : ℝ) ((2 : ℝ) ^ N) := hQ_ball_sub_BN hx_oo
  have hx_abs : |x 0| < M := by
    have hlt := hBN_sub_BM hx_BN; simpa [mem_ball_zero_iff] using hlt
  have hpiece := hxpiece hx_BN
  have hHd := hxHd hx_oo
  have hcompl_eq : (Set.Icc a b)ᶜ =
      (Metric.ball (0 : ℝ) M \ Set.Icc a b) ∪ (Metric.ball (0 : ℝ) M)ᶜ := by
    ext y; simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff]
    exact ⟨fun hy ↦ by by_cases hyM : y ∈ Metric.ball (0 : ℝ) M <;> simp [hy, hyM],
      fun h ↦ by rcases h with ⟨_, hy⟩ | hyM <;> [exact hy; exact fun hi ↦ hyM (hIcc_sub_BM hi)]⟩
  have hdisj_BM : Disjoint (Metric.ball (0 : ℝ) M \ Set.Icc a b) (Metric.ball (0 : ℝ) M)ᶜ :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ h2 h1.1
  obtain ⟨C₀', C', δ', hK_H⟩ := isVasinCZOperator_hilbert1D.1
  have hint_full : IntegrableOn
      (fun y : ℝ ↦ ((Real.pi * (x 0 - y))⁻¹ - (Real.pi * (c - y))⁻¹) * deriv A y)
      (Set.Icc a b)ᶜ volume := by
    have hint1 := integrableOn_sub_center_mul_of_memCubeBMO hK_H hdA_bmo Q hxQ
    have hint_ind :=
      (integrable_indicator_iff (Q.dilate 2 two_pos).measurableSet_toSet.compl).2 hint1
    have hcov := (measurePreserving_e1D_symm.integrable_comp_emb
      e1DMeas.symm.measurableEmbedding).2 hint_ind
    rw [← integrable_indicator_iff measurableSet_Icc.compl]
    refine hcov.congr (.of_forall fun y ↦ ?_)
    have hmem : e1D.symm y ∈ (Q.dilate 2 two_pos).toSetᶜ ↔ y ∈ (Set.Icc a b)ᶜ := by
      rw [mem_compl_iff, mem_compl_iff, cube1D_dilate_two_toSet_eq_preimage Q,
        mem_preimage, e1D.apply_symm_apply]
    dsimp only [Function.comp_apply]
    by_cases hy : y ∈ (Set.Icc a b)ᶜ
    · rw [indicator_of_mem hy, indicator_of_mem (hmem.2 hy)]
      simp [hilbertKernel1D_def, transportKernel1D_apply, hilbertKernelReal_def, c, dA_fun]
    · rw [indicator_of_notMem hy, indicator_of_notMem (mt hmem.1 hy)]
  have htail_cov : localCZTail hilbertKernel1D Q dA_fun x =
      ∫ y in (Set.Icc a b)ᶜ, ((Real.pi * (x 0 - y))⁻¹ - (Real.pi * (c - y))⁻¹) * deriv A y := by
    have hmp_meas : MeasurePreserving (e1DMeas.symm : ℝ → RSpace 1) volume volume :=
      measurePreserving_e1D_symm
    rw [localCZTail_def, ← integral_indicator (Q.dilate 2 two_pos).measurableSet_toSet.compl,
      ← integral_indicator measurableSet_Icc.compl, ← hmp_meas.integral_comp']
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have hmem : e1D.symm y ∈ (Q.dilate 2 two_pos).toSetᶜ ↔ y ∈ (Set.Icc a b)ᶜ := by
      rw [mem_compl_iff, mem_compl_iff, cube1D_dilate_two_toSet_eq_preimage Q,
        mem_preimage, e1D.apply_symm_apply]
    change (Q.dilate 2 two_pos).toSetᶜ.indicator _ (e1D.symm y) = (Set.Icc a b)ᶜ.indicator _ y
    by_cases hy : y ∈ (Set.Icc a b)ᶜ
    · rw [indicator_of_mem hy, indicator_of_mem (hmem.2 hy)]
      simp [hilbertKernel1D_def, transportKernel1D_apply, hilbertKernelReal_def, c, dA_fun]
    · rw [indicator_of_notMem hy, indicator_of_notMem (mt hmem.1 hy)]
  have htail_split : localCZTail hilbertKernel1D Q dA_fun x =
      ((∫ y in Metric.ball (0 : ℝ) M \ Set.Icc a b, (Real.pi * (x 0 - y))⁻¹ * deriv A y) - C_ann) +
      ((∫ y in (Metric.ball (0 : ℝ) M)ᶜ,
          ((Real.pi * (x 0 - y))⁻¹ - (Real.pi * (0 - y))⁻¹) * deriv A y) - C_far) := by
    rw [htail_cov, hcompl_eq, setIntegral_union hdisj_BM measurableSet_ball.compl
      (hint_full.mono_set (hcompl_eq ▸ subset_union_left))
      (hint_full.mono_set (hcompl_eq ▸ subset_union_right))]
    congr 1
    · rw [show (fun y : ℝ ↦ ((Real.pi * (x 0 - y))⁻¹ - (Real.pi * (c - y))⁻¹) * deriv A y) =
        (fun y ↦ (Real.pi * (x 0 - y))⁻¹ * deriv A y - (Real.pi * (c - y))⁻¹ * deriv A y) from
        funext fun _ ↦ by ring,
        integral_sub (hint_ann_re (x 0) hx_oo) (hint_ann_re c (Metric.mem_ball_self (half_pos hℓ)))]
    · rw [show (fun y : ℝ ↦ ((Real.pi * (x 0 - y))⁻¹ - (Real.pi * (c - y))⁻¹) * deriv A y) =
        (fun y ↦ ((Real.pi * (x 0 - y))⁻¹ - (Real.pi * (0 - y))⁻¹) * deriv A y -
          ((Real.pi * (c - y))⁻¹ - (Real.pi * (0 - y))⁻¹) * deriv A y) from
        funext fun _ ↦ by ring,
        integral_sub (hint_BMc (x 0) hx_abs) (hint_BMc c hc_abs)]
  have hre_Hd : (MeasureTheory.hilbertTransform dA_M (x 0)).re -
      (MeasureTheory.hilbertTransform dA_Q (x 0)).re =
      ∫ y in Metric.ball (0 : ℝ) M \ Set.Icc a b, (Real.pi * (x 0 - y))⁻¹ * deriv A y := by
    have h1 : (MeasureTheory.hilbertTransform dA_M (x 0) -
        MeasureTheory.hilbertTransform dA_Q (x 0)).re =
        (MeasureTheory.hilbertTransform dA_M (x 0)).re -
          (MeasureTheory.hilbertTransform dA_Q (x 0)).re := Complex.sub_re _ _
    rw [← h1, hHd]
    have hclm := Complex.reCLM.integral_comp_comm
      (Complex.ofRealCLM.integrable_comp (hint_ann_re (x 0) hx_oo))
    have hcongr : (∫ y in Metric.ball (0 : ℝ) M \ Set.Icc a b,
        (((Real.pi * (x 0 - y))⁻¹ : ℝ) : ℂ) * ((deriv A y : ℝ) : ℂ)) =
        ∫ y in Metric.ball (0 : ℝ) M \ Set.Icc a b,
          Complex.ofRealCLM ((Real.pi * (x 0 - y))⁻¹ * deriv A y) :=
      setIntegral_congr_fun (measurableSet_ball.diff measurableSet_Icc) fun y _ ↦ by
        simp [Complex.ofRealCLM_apply]
    rw [hcongr]
    change Complex.reCLM (∫ y in Metric.ball (0 : ℝ) M \ Set.Icc a b,
      Complex.ofRealCLM ((Real.pi * (x 0 - y))⁻¹ * deriv A y)) = _
    rw [← hclm]
    refine setIntegral_congr_fun (measurableSet_ball.diff measurableSet_Icc) fun y _ ↦
      Complex.ofReal_re _
  have hre_far : (∫ y in (Metric.ball (0 : ℝ) M)ᶜ,
      (((Real.pi * (x 0 - y))⁻¹ - (Real.pi * (0 - y))⁻¹ : ℝ) : ℂ) * ((deriv A y : ℝ) : ℂ)).re =
      ∫ y in (Metric.ball (0 : ℝ) M)ᶜ,
        ((Real.pi * (x 0 - y))⁻¹ - (Real.pi * (0 - y))⁻¹) * deriv A y := by
    have hclm := Complex.reCLM.integral_comp_comm
      (Complex.ofRealCLM.integrable_comp (hint_BMc (x 0) hx_abs))
    have hcongr : (∫ y in (Metric.ball (0 : ℝ) M)ᶜ,
        (((Real.pi * (x 0 - y))⁻¹ - (Real.pi * (0 - y))⁻¹ : ℝ) : ℂ) * ((deriv A y : ℝ) : ℂ)) =
        ∫ y in (Metric.ball (0 : ℝ) M)ᶜ,
          Complex.ofRealCLM (((Real.pi * (x 0 - y))⁻¹ - (Real.pi * (0 - y))⁻¹) * deriv A y) :=
      setIntegral_congr_fun measurableSet_ball.compl fun y _ ↦ by simp [Complex.ofRealCLM_apply]
    rw [hcongr]
    change Complex.reCLM (∫ y in (Metric.ball (0 : ℝ) M)ᶜ,
      Complex.ofRealCLM (((Real.pi * (x 0 - y))⁻¹ - (Real.pi * (0 - y))⁻¹) * deriv A y)) = _
    rw [← hclm]
    refine setIntegral_congr_fun measurableSet_ball.compl fun y _ ↦ Complex.ofReal_re _
  have hpiece_re : (hilbertOfDeriv A hA (x 0)).re =
      (MeasureTheory.hilbertTransform dA_M (x 0)).re +
        (∫ y in (Metric.ball (0 : ℝ) M)ᶜ,
          ((Real.pi * (x 0 - y))⁻¹ - (Real.pi * (0 - y))⁻¹) * deriv A y) - C_N := by
    rw [hpiece, hilbertOfDerivPiece_def]; simp only [Complex.sub_re, Complex.add_re]; rw [hre_far]
  rw [localCZBounded_def, hxH, htail_split]
  linarith [hre_Hd, hpiece_re]

end Papers.arxiv_2308_10887

end
