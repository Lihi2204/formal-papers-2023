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

public import Papers.arxiv_2308_10887.CalderonCommutatorTCom

import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Sharpness of Condition $A' \in \mathrm{LMO}(\mathbb{R})$ (`A(x) = |x|`)

This module formalizes §4.2 (`main.tex` lines 724–750) and the unboundedness remark in §1.4
(`main.tex` lines 226–229), establishing sharpness of the hypothesis
$A' \in \mathrm{LMO}(\mathbb{R})$ in Theorem 1.2 via $A(x) = |x|$:

1. Exact evaluation on the shifted interval $Q = (c/2, 3c/2)$ (`sharpCube c hc`) showing
   $\mathcal{C}_{|\cdot|, Q} 1(x) = 2 \pi^{-1} (\log x - \log c) + C(Q)$ almost everywhere on
   $Q$ (and $2(\log x - \log c) + C(Q)$ for `calderonCommutatorRaw1D`).
2. Uniform positive lower bound $\|\mathcal{C}_{|\cdot|, Q} 1\|_Q \ge \frac{\pi^{-1}}{2}
   \log(5/4) > 0$ independent of $c > 0$.
3. Failure of $\mathcal{C}_{|\cdot|} 1 \in \mathrm{LMO}(\mathbb{R})$ and consequently failure of
   boundedness of $\mathcal{C}_{|\cdot|}$ on $\mathrm{BMO}(\mathbb{R})$ via the $T(L)$ theorem
   (`tlTheorem_i_iff_ii` and `corollary_2_2_tfae`), together with $A' \notin
   \mathrm{LMO}(\mathbb{R})$ (`not_memLMO_deriv_abs`).

All results are proved in Lean with standard axioms.

## Main declarations

* `absLipschitz`: `LipschitzWith 1 (abs : ℝ → ℝ)`.
* `sharpCube`: the interval cube $Q = (c/2, 3c/2)$ centered at $c > 0$ with side length $c$.
* `ae_localCZBounded_calderonCommutator1D_abs_sharpCube`:
  $\mathcal{C}_{|\cdot|, Q} 1(x) = 2 \pi^{-1} (\log x - \log c) + C$ a.e. on `sharpCube c hc`.
* `lower_bound_cubeOsc_calderonCommutator1D_abs_sharpCube`: uniform positive lower bound on
  $\|\mathcal{C}_{|\cdot|, Q} 1\|_Q$.
* `not_memLMO_calderonCommutator1D_abs_const_one`,
  `not_bounded_normedBMO_to_bmo_calderonCommutator1D_abs`,
  `not_bounded_normedBMO_calderonCommutator1D_abs`: unboundedness of $\mathcal{C}_{|\cdot|}$
  in both $\pi^{-1}$-normalized and raw-kernel normalizations.
* `not_memLMO_deriv_abs`: proof that $\mathrm{sgn} = |\cdot|' \notin \mathrm{LMO}(\mathbb{R})$.

## Source correspondence

* `main.tex`: §1.4 (lines 226–229) and §4.2 (lines 724–750).
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2308_10887

local notation "RSpace" d:arg => EuclideanSpace ℝ (Fin d)

/-! ### 1. $A(x) = |x|$ on $(c/2, 3c/2)$ and Exact Logarithmic Profile -/

/-- The absolute value function `abs : ℝ → ℝ` is `1`-Lipschitz. -/
theorem absLipschitz : LipschitzWith 1 (abs : ℝ → ℝ) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [Real.dist_eq, one_mul] using abs_abs_sub_abs_le x y

/-- The sharpness test interval $Q = (c/2, 3c/2)$ with center $c > 0$ and side length $c$
(`main.tex` §4.2, line 725). -/
@[expose] noncomputable def sharpCube (c : ℝ) (hc : 0 < c) : Cube 1 :=
  ⟨e1D.symm c, c, hc⟩

@[simp]
theorem sharpCube_c_zero (c : ℝ) (hc : 0 < c) : (sharpCube c hc).c 0 = c := rfl

@[simp]
theorem sharpCube_ℓ (c : ℝ) (hc : 0 < c) : (sharpCube c hc).ℓ = c := rfl

private noncomputable def negJumpFun : RSpace 1 → ℝ :=
  fun y ↦ (Set.Iio (0 : ℝ)).indicator (fun _ ↦ (-2 : ℝ)) (y 0)

private lemma ae_deriv_abs_eq :
    ∀ᵐ y : ℝ, deriv (abs : ℝ → ℝ) y =
      1 + (Set.Iio (0 : ℝ)).indicator (fun _ ↦ (-2 : ℝ)) y := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with y (hy0 : y ≠ 0)
  rcases lt_or_gt_of_ne hy0 with hlt | hgt
  · have hev : (abs : ℝ → ℝ) =ᶠ[𝓝 y] Neg.neg := by
      filter_upwards [Iio_mem_nhds hlt] with z hz; exact abs_of_neg hz
    rw [hev.deriv_eq, (hasDerivAt_neg y).deriv, indicator_of_mem (mem_Iio.2 hlt)]
    norm_num
  · have hev : (abs : ℝ → ℝ) =ᶠ[𝓝 y] id := by
      filter_upwards [Ioi_mem_nhds hgt] with z hz; exact abs_of_pos hz
    rw [hev.deriv_eq, (hasDerivAt_id y).deriv, indicator_of_notMem (notMem_Iio.2 hgt.le),
      add_zero]

private lemma ae_deriv_abs_1D :
    (fun y : RSpace 1 ↦ deriv (abs : ℝ → ℝ) (y 0)) =ᵐ[volume]
      (fun _ ↦ (1 : ℝ)) + negJumpFun :=
  (measurePreserving_e1D.quasiMeasurePreserving.ae ae_deriv_abs_eq).mono fun _ hy ↦ hy

private lemma memLp_top_negJumpFun : MemLp negJumpFun ∞ volume := by
  refine MeasureTheory.memLp_top_of_bound ?_ (2 : ℝ) (.of_forall fun y ↦ ?_)
  · exact ((measurable_const.indicator measurableSet_Iio).comp
      e1D.continuous.measurable).aestronglyMeasurable
  · dsimp only [negJumpFun]
    by_cases hy : y 0 < 0
    · rw [indicator_of_mem (mem_Iio.2 hy), Real.norm_eq_abs]; norm_num
    · rw [indicator_of_notMem (notMem_Iio.2 (not_lt.1 hy)), norm_zero]; norm_num

private lemma memCubeBMO_negJumpFun : MemCubeBMO negJumpFun :=
  memCubeBMO_of_memLp_top memLp_top_negJumpFun

private lemma ae_localCZBounded_hilbert1D_congr_ae (Q : Cube 1) {f g : RSpace 1 → ℝ}
    (hf : MemCubeBMO f) (hg : MemCubeBMO g) (hfg : f =ᵐ[volume] g) :
    localCZBounded hilbert1D hilbertKernel1D Q f =ᵐ[volume]
      localCZBounded hilbert1D hilbertKernel1D Q g := by
  have hind : indicatorTwoCubeLp Q f = indicatorTwoCubeLp Q g := by
    apply Lp.ext
    filter_upwards [coeFn_indicatorTwoCubeLp (hf.memLp_two_restrict (Q.dilate 2 two_pos)),
      coeFn_indicatorTwoCubeLp (hg.memLp_two_restrict (Q.dilate 2 two_pos)), hfg] with x hx1 hx2 hxy
    rw [hx1, hx2]
    by_cases hx : x ∈ (Q.dilate 2 two_pos).toSet <;> simp [hx, hxy]
  refine .of_forall fun x ↦ ?_
  rw [localCZBounded_def, localCZBounded_def, hind]
  congr 1
  refine setIntegral_congr_ae (Q.dilate 2 two_pos).measurableSet_toSet.compl ?_
  filter_upwards [hfg] with y hy _; rw [hy]

private lemma ae_localCZBounded_hilbert1D_add (Q : Cube 1) {f g : RSpace 1 → ℝ}
    (hf : MemCubeBMO f) (hg : MemCubeBMO g) :
    ∀ᵐ x ∂volume.restrict Q.toSet,
      localCZBounded hilbert1D hilbertKernel1D Q (f + g) x =
        localCZBounded hilbert1D hilbertKernel1D Q f x +
          localCZBounded hilbert1D hilbertKernel1D Q g x := by
  obtain ⟨C₀, C, δ, hK⟩ := isVasinCZOperator_hilbert1D.1
  have hLp : indicatorTwoCubeLp Q (f + g) =
      indicatorTwoCubeLp Q f + indicatorTwoCubeLp Q g :=
    indicatorTwoCubeLp_add (hf.memLp_two_restrict _) (hg.memLp_two_restrict _)
  have hT_ae : ∀ᵐ x ∂volume,
      (hilbert1D (indicatorTwoCubeLp Q (f + g)) : RSpace 1 → ℝ) x =
        (hilbert1D (indicatorTwoCubeLp Q f) : RSpace 1 → ℝ) x +
          (hilbert1D (indicatorTwoCubeLp Q g) : RSpace 1 → ℝ) x := by
    rw [hLp, map_add]
    filter_upwards [Lp.coeFn_add (hilbert1D (indicatorTwoCubeLp Q f))
      (hilbert1D (indicatorTwoCubeLp Q g))] with x hx
    exact hx
  filter_upwards [ae_restrict_mem Q.measurableSet_toSet, ae_restrict_of_ae hT_ae] with x hx hxT
  have htail : localCZTail hilbertKernel1D Q (f + g) x =
      localCZTail hilbertKernel1D Q f x + localCZTail hilbertKernel1D Q g x := by
    rw [localCZTail_def, localCZTail_def, localCZTail_def,
      ← integral_add (integrableOn_sub_center_mul_of_memCubeBMO hK hf Q hx)
        (integrableOn_sub_center_mul_of_memCubeBMO hK hg Q hx)]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [Pi.add_apply]; ring
  rw [localCZBounded_def, localCZBounded_def, localCZBounded_def, hxT, htail]; ring

private lemma indicatorTwoCubeLp_sharpCube_negJumpFun (c : ℝ) (hc : 0 < c) :
    indicatorTwoCubeLp (sharpCube c hc) negJumpFun = 0 := by
  set Q := sharpCube c hc
  apply Lp.ext
  filter_upwards [coeFn_indicatorTwoCubeLp
    (memCubeBMO_negJumpFun.memLp_two_restrict (Q.dilate 2 two_pos)),
    Lp.coeFn_zero ℝ 2 (volume : Measure (RSpace 1))] with y hy1 hy2
  rw [hy1, hy2, Pi.zero_apply]
  by_cases hyQ : y ∈ (Q.dilate 2 two_pos).toSet
  · rw [indicator_of_mem hyQ]
    rw [cube1D_dilate_two_toSet_eq_preimage Q, mem_preimage, e1D_apply] at hyQ
    simp only [Q, sharpCube_c_zero, sharpCube_ℓ, sub_self] at hyQ
    rw [negJumpFun, indicator_of_notMem (notMem_Iio.2 hyQ.1)]
  · rw [indicator_of_notMem hyQ]

private lemma tendsto_log_div_atBot_zero (c x : ℝ) :
    Tendsto (fun y : ℝ ↦ Real.pi⁻¹ * Real.log ((c - y) / (x - y))) atBot (𝓝 0) := by
  have hratio : Tendsto (fun y : ℝ ↦ (1 - c / y) / (1 - x / y)) atBot (𝓝 ((1 - 0) / (1 - 0))) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.div_atBot tendsto_id)).div
      (tendsto_const_nhds.sub (tendsto_const_nhds.div_atBot tendsto_id)) (by norm_num)
  simp only [sub_zero, div_one] at hratio
  have hquot : Tendsto (fun y : ℝ ↦ (c - y) / (x - y)) atBot (𝓝 1) := by
    refine hratio.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with y hy
    have hy_ne : y ≠ 0 := hy.ne
    rw [show 1 - c / y = (c - y) / (-y) by field_simp; ring,
      show 1 - x / y = (x - y) / (-y) by field_simp; ring,
      div_div_div_cancel_right₀ (neg_ne_zero.mpr hy_ne)]
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hquot
  rw [Real.log_one] at hlog
  simpa using tendsto_const_nhds.mul hlog

private lemma localCZTail_sharpCube_negJumpFun {c x : ℝ} (hc : 0 < c)
    (hx : x ∈ Set.Ioo (c / 2) (3 * c / 2)) :
    localCZTail hilbertKernel1D (sharpCube c hc) negJumpFun (e1D.symm x) =
      2 * Real.pi⁻¹ * (Real.log x - Real.log c) := by
  set Q := sharpCube c hc
  set D := Q.dilate 2 two_pos
  have hmemQ : e1D.symm x ∈ Q.toSet := by
    rw [cube1D_toSet_eq_preimage Q, mem_preimage, e1D.apply_symm_apply]
    simp only [Q, sharpCube_c_zero, sharpCube_ℓ]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨C₀, C, δ, hK⟩ := isVasinCZOperator_hilbert1D.1
  have hint_full : IntegrableOn (fun y : ℝ ↦ (Real.pi * (x - y))⁻¹ - (Real.pi * (c - y))⁻¹)
      (Set.Icc (0 : ℝ) (2 * c))ᶜ volume := by
    have hint1 := integrableOn_sub_center_mul_of_memCubeBMO hK (memCubeBMO_const 1) Q hmemQ
    have hint_ind : Integrable
        (D.toSetᶜ.indicator fun y : RSpace 1 ↦
          (hilbertKernel1D (e1D.symm x) y - hilbertKernel1D Q.c y) * 1) volume :=
      (integrable_indicator_iff D.measurableSet_toSet.compl).2 hint1
    have hcov := (measurePreserving_e1D_symm.integrable_comp_emb
      e1DMeas.symm.measurableEmbedding).2 hint_ind
    rw [← integrable_indicator_iff measurableSet_Icc.compl]
    refine hcov.congr (.of_forall fun y ↦ ?_)
    have hmem : e1D.symm y ∈ D.toSetᶜ ↔ y ∈ (Set.Icc (0 : ℝ) (2 * c))ᶜ := by
      rw [mem_compl_iff, mem_compl_iff, cube1D_dilate_two_toSet_eq_preimage Q,
        mem_preimage, e1D.apply_symm_apply]
      simp only [Q, sharpCube_c_zero, sharpCube_ℓ, sub_self, two_mul]
    dsimp only [Function.comp_apply]
    by_cases hy : y ∈ (Set.Icc (0 : ℝ) (2 * c))ᶜ
    · rw [indicator_of_mem hy, indicator_of_mem (hmem.2 hy)]
      simp [hilbertKernel1D_def, transportKernel1D_apply, hilbertKernelReal_def, Q,
        sharpCube_c_zero]
    · rw [indicator_of_notMem hy, indicator_of_notMem (mt hmem.1 hy)]
  have hint_Iic : IntegrableOn (fun y : ℝ ↦ (Real.pi * (x - y))⁻¹ - (Real.pi * (c - y))⁻¹)
      (Set.Iic (0 : ℝ)) volume := by
    rw [integrableOn_congr_set_ae Iio_ae_eq_Iic.symm]
    exact hint_full.mono_set fun y hy hm ↦ absurd hm.1 (not_le.2 hy)
  have hcov : localCZTail hilbertKernel1D Q negJumpFun (e1D.symm x) =
      ∫ y in (Set.Icc (0 : ℝ) (2 * c))ᶜ,
        ((Real.pi * (x - y))⁻¹ - (Real.pi * (c - y))⁻¹) *
          (Set.Iio (0 : ℝ)).indicator (fun _ ↦ (-2 : ℝ)) y := by
    rw [localCZTail_def, ← integral_indicator D.measurableSet_toSet.compl,
      ← integral_indicator measurableSet_Icc.compl]
    have hmp : MeasurePreserving (e1DMeas.symm : ℝ → RSpace 1) volume volume :=
      measurePreserving_e1D_symm
    rw [← hmp.integral_comp']
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have hmem : e1D.symm y ∈ D.toSetᶜ ↔ y ∈ (Set.Icc (0 : ℝ) (2 * c))ᶜ := by
      rw [mem_compl_iff, mem_compl_iff, cube1D_dilate_two_toSet_eq_preimage Q,
        mem_preimage, e1D.apply_symm_apply]
      simp only [Q, sharpCube_c_zero, sharpCube_ℓ, sub_self, two_mul]
    change D.toSetᶜ.indicator _ (e1D.symm y) = (Set.Icc (0 : ℝ) (2 * c))ᶜ.indicator _ y
    by_cases hy : y ∈ (Set.Icc (0 : ℝ) (2 * c))ᶜ
    · rw [indicator_of_mem hy, indicator_of_mem (hmem.2 hy)]
      simp [hilbertKernel1D_def, transportKernel1D_apply, hilbertKernelReal_def, negJumpFun, Q,
        sharpCube_c_zero]
    · rw [indicator_of_notMem hy, indicator_of_notMem (mt hmem.1 hy)]
  have hsplit : localCZTail hilbertKernel1D Q negJumpFun (e1D.symm x) =
      (-2 : ℝ) * ∫ y in Set.Iic (0 : ℝ), ((Real.pi * (x - y))⁻¹ - (Real.pi * (c - y))⁻¹) := by
    rw [hcov, ← integral_indicator measurableSet_Icc.compl,
      ← setIntegral_congr_set Iio_ae_eq_Iic, ← integral_const_mul,
      ← integral_indicator measurableSet_Iio]
    congr 1; ext y
    by_cases hy : y < 0
    · have hnot : y ∉ Set.Icc (0 : ℝ) (2 * c) := fun h ↦ absurd h.1 (not_le.2 hy)
      rw [indicator_of_mem hnot, indicator_of_mem (mem_Iio.2 hy),
        indicator_of_mem (mem_Iio.2 hy)]; ring
    · have hnot : y ∉ Set.Iio (0 : ℝ) := notMem_Iio.2 (not_lt.1 hy)
      by_cases hycc : y ∈ (Set.Icc (0 : ℝ) (2 * c))ᶜ
      · simp [indicator_of_mem hycc, indicator_of_notMem hnot]
      · simp [indicator_of_notMem hycc, indicator_of_notMem hnot]
  have hx_pos : 0 < x := by linarith [hx.1]
  have hder : ∀ y ∈ Set.Iic (0 : ℝ),
      HasDerivAt (fun z : ℝ ↦ Real.pi⁻¹ * Real.log ((c - z) / (x - z)))
        ((Real.pi * (x - y))⁻¹ - (Real.pi * (c - y))⁻¹) y := fun y (hy : y ≤ 0) ↦ by
    have hcy : 0 < c - y := by linarith
    have hxy : 0 < x - y := by linarith
    let h1 := ((hasDerivAt_const y c).fun_sub (hasDerivAt_id' y)).fun_div
      ((hasDerivAt_const y x).fun_sub (hasDerivAt_id' y)) hxy.ne'
    exact ((h1.log (div_pos hcy hxy).ne').const_mul Real.pi⁻¹).congr_deriv (by
      field_simp [Real.pi_ne_zero, hcy.ne', hxy.ne']; ring)
  have hev := MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto' hder hint_Iic
    (tendsto_log_div_atBot_zero c x)
  rw [hsplit, hev, sub_zero, sub_zero, sub_zero, Real.log_div hc.ne' hx_pos.ne']
  ring

/-- **Section 4.2 exact profile (`main.tex` line 738)**: for $c > 0$ and $Q = (c/2, 3c/2)$,
there exists a constant $C \in \mathbb{R}$ such that
$$\mathcal{C}_{|\cdot|, Q} 1(x) = 2 \pi^{-1} (\log x - \log c) + C$$
for almost every $x \in Q$. -/
theorem ae_localCZBounded_calderonCommutator1D_abs_sharpCube (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (sharpCube c hc).toSet,
      localCZBounded (calderonCommutator1D abs absLipschitz) (calderonCommutatorKernel1D abs)
          (sharpCube c hc) (fun _ ↦ 1) x =
        2 * Real.pi⁻¹ * (Real.log (x 0) - Real.log c) + C := by
  set Q := sharpCube c hc
  obtain ⟨C, hlem⟩ :=
    ae_localCZBounded_calderonCommutator1D_const_one_eq_hilbert1D_add_const abs absLipschitz Q
  have hd_memLp : MemLp (fun y : RSpace 1 ↦ deriv (abs : ℝ → ℝ) (y 0)) ∞ volume :=
    MeasureTheory.memLp_top_of_bound
      ((measurable_deriv (abs : ℝ → ℝ)).comp e1D.continuous.measurable).aestronglyMeasurable
      (1 : ℝ) (.of_forall fun y ↦ by
        simpa using norm_deriv_le_of_lipschitz absLipschitz (x₀ := y 0))
  have hcongr := ae_restrict_of_ae (s := Q.toSet) <|
    ae_localCZBounded_hilbert1D_congr_ae Q (memCubeBMO_of_memLp_top hd_memLp)
      ((memCubeBMO_const 1).add memCubeBMO_negJumpFun) ae_deriv_abs_1D
  have hadd := ae_localCZBounded_hilbert1D_add Q (memCubeBMO_const 1) memCubeBMO_negJumpFun
  have hQ_oo : ∀ᵐ x ∂volume.restrict Q.toSet, x 0 ∈ Set.Ioo (c / 2) (3 * c / 2) := by
    rw [ae_restrict_iff' Q.measurableSet_toSet]
    filter_upwards [ae_cube1D_mem_Ioo Q] with x hx_oo hxQ
    have h1 := hx_oo hxQ
    simp only [Q, sharpCube_c_zero, sharpCube_ℓ] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  refine ⟨C, ?_⟩
  filter_upwards [hlem, hcongr, hadd, ae_localCZBounded_hilbert1D_const_one Q,
    hQ_oo, ae_restrict_of_ae (Lp.coeFn_zero ℝ 2 (volume : Measure (RSpace 1)))] with
    x hx_lem hx_congr hx_add hx_one hx_oo hx0
  have hzero : localCZBounded hilbert1D hilbertKernel1D Q negJumpFun x =
      localCZTail hilbertKernel1D Q negJumpFun (e1D.symm (x 0)) := by
    have hxt : e1D.symm (x 0) = x := by ext i; fin_cases i; rfl
    rw [localCZBounded_def, indicatorTwoCubeLp_sharpCube_negJumpFun c hc, map_zero,
      hx0, Pi.zero_apply, zero_add, hxt]
  rw [hx_lem, hx_congr, hx_add, hx_one, Pi.zero_apply, zero_add, hzero,
    localCZTail_sharpCube_negJumpFun hc hx_oo]

/-- Raw-kernel counterpart of `ae_localCZBounded_calderonCommutator1D_abs_sharpCube` matching
Vasin's normalization $\mathcal{C}_{|\cdot|, Q} 1(x) = 2 (\log x - \log c) + C$
(`main.tex` line 738). -/
theorem ae_localCZBounded_calderonCommutatorRaw1D_abs_sharpCube (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (sharpCube c hc).toSet,
      localCZBounded (calderonCommutatorRaw1D abs absLipschitz)
          (calderonCommutatorRawKernel1D abs) (sharpCube c hc) (fun _ ↦ 1) x =
        2 * (Real.log (x 0) - Real.log c) + C := by
  set Q := sharpCube c hc
  obtain ⟨C, hC⟩ := ae_localCZBounded_calderonCommutator1D_abs_sharpCube c hc
  have hscale := ae_restrict_of_ae (s := Q.toSet)
    (ae_localCZBounded_smul_op (calderonCommutator1D abs absLipschitz)
      (calderonCommutatorKernel1D abs) Real.pi Q (fun _ ↦ 1))
  have hk_eq : calderonCommutatorRawKernel1D abs =
      fun x y ↦ Real.pi * calderonCommutatorKernel1D abs x y := by
    ext x y; exact calderonCommutatorRawKernel1D_eq_pi_mul abs x y
  refine ⟨Real.pi * C, ?_⟩
  filter_upwards [hscale, hC] with x hx1 hx2
  rw [calderonCommutatorRaw1D_eq_pi_smul abs absLipschitz, hk_eq, hx1, hx2]
  field_simp [Real.pi_ne_zero]

/-! ### 2. Uniform Positive Lower Bound on $\|\mathcal{C}_{|\cdot|, Q} 1\|_Q$ and Unboundedness -/

private lemma lower_bound_cubeOsc_log_sharpCube (c : ℝ) (hc : 0 < c) :
    ENNReal.ofReal (1 / 4 * Real.log (5 / 4)) ≤
      cubeOsc (fun x : RSpace 1 ↦ Real.log (x 0) - Real.log c) (sharpCube c hc) := by
  set Q := sharpCube c hc
  have hvolQ : volume Q.toSet = ENNReal.ofReal c := by simp [Cube.volume_toSet, Q]
  have hvolQ_pos : 0 < c := hc
  refine le_cubeOsc_iff.2 fun b ↦ ?_
  rw [setLAverage_eq, hvolQ, ENNReal.div_eq_inv_mul]
  rcases le_or_gt 0 b with hb | hb
  · set S : Set (RSpace 1) := (e1D : RSpace 1 → ℝ) ⁻¹' Set.Icc (c / 2) (3 * c / 4)
    have hSQ : S ⊆ Q.toSet := fun x hx ↦ by
      rw [cube1D_toSet_eq_preimage Q, mem_preimage, e1D_apply]
      rw [mem_preimage, e1D_apply, mem_Icc] at hx
      simp only [Q, sharpCube_c_zero, sharpCube_ℓ]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hvolS : volume S = ENNReal.ofReal (c / 4) := by
      have hmp := measurePreserving_e1D.measure_preimage (s := Set.Icc (c / 2) (3 * c / 4))
        measurableSet_Icc.nullMeasurableSet
      rw [Real.volume_Icc, show 3 * c / 4 - c / 2 = c / 4 by ring] at hmp
      exact hmp
    have hpt : ∀ x ∈ S, ENNReal.ofReal (Real.log (5 / 4)) ≤
        ‖Real.log (x 0) - Real.log c - b‖ₑ := fun x hx ↦ by
      rw [mem_preimage, e1D_apply, mem_Icc] at hx
      have hx_pos : 0 < x 0 := by linarith [hx.1]
      have hlog_le : Real.log (x 0) - Real.log c ≤ Real.log (3 / 4) := by
        rw [← Real.log_div hx_pos.ne' hc.ne']
        exact Real.log_le_log (div_pos hx_pos hc) ((div_le_iff₀ hc).2 (by linarith [hx.2]))
      have hlog_neg : Real.log (3 / 4) = -Real.log (4 / 3) := by
        rw [← Real.log_inv, inv_div]
      have h54_43 : Real.log (5 / 4) ≤ Real.log (4 / 3) :=
        Real.log_le_log (by norm_num) (by norm_num)
      have habs : Real.log (5 / 4) ≤ |Real.log (x 0) - Real.log c - b| := by
        rw [abs_of_nonpos (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 4 / 3)])]
        linarith
      rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal habs
    calc ENNReal.ofReal (1 / 4 * Real.log (5 / 4))
        = (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal (c / 4) * ENNReal.ofReal (Real.log (5 / 4))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_inv_of_pos hvolQ_pos,
            ← ENNReal.ofReal_mul (inv_nonneg.2 hvolQ_pos.le)]
          congr 1; field_simp [hc.ne']
      _ = (ENNReal.ofReal c)⁻¹ * ∫⁻ _ in S, ENNReal.ofReal (Real.log (5 / 4)) ∂volume := by
          rw [setLIntegral_const, hvolS, mul_comm (ENNReal.ofReal (Real.log (5 / 4)))]
      _ ≤ (ENNReal.ofReal c)⁻¹ * ∫⁻ x in S, ‖Real.log (x 0) - Real.log c - b‖ₑ ∂volume :=
          mul_le_mul_right
            (setLIntegral_mono' (measurableSet_Icc.preimage e1D.continuous.measurable) hpt) _
      _ ≤ (ENNReal.ofReal c)⁻¹ * ∫⁻ x in Q.toSet, ‖Real.log (x 0) - Real.log c - b‖ₑ ∂volume :=
          mul_le_mul_right (lintegral_mono_set hSQ) _
  · set S : Set (RSpace 1) := (e1D : RSpace 1 → ℝ) ⁻¹' Set.Icc (5 * c / 4) (3 * c / 2)
    have hSQ : S ⊆ Q.toSet := fun x hx ↦ by
      rw [cube1D_toSet_eq_preimage Q, mem_preimage, e1D_apply]
      rw [mem_preimage, e1D_apply, mem_Icc] at hx
      simp only [Q, sharpCube_c_zero, sharpCube_ℓ]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hvolS : volume S = ENNReal.ofReal (c / 4) := by
      have hmp := measurePreserving_e1D.measure_preimage (s := Set.Icc (5 * c / 4) (3 * c / 2))
        measurableSet_Icc.nullMeasurableSet
      rw [Real.volume_Icc, show 3 * c / 2 - 5 * c / 4 = c / 4 by ring] at hmp
      exact hmp
    have hpt : ∀ x ∈ S, ENNReal.ofReal (Real.log (5 / 4)) ≤
        ‖Real.log (x 0) - Real.log c - b‖ₑ := fun x hx ↦ by
      rw [mem_preimage, e1D_apply, mem_Icc] at hx
      have hx_pos : 0 < x 0 := by linarith [hx.1]
      have hlog_ge : Real.log (5 / 4) ≤ Real.log (x 0) - Real.log c := by
        rw [← Real.log_div hx_pos.ne' hc.ne']
        exact Real.log_le_log (by norm_num) ((le_div_iff₀ hc).2 (by linarith [hx.1]))
      have habs : Real.log (5 / 4) ≤ |Real.log (x 0) - Real.log c - b| := by
        rw [abs_of_nonneg (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 5 / 4)])]
        linarith
      rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal habs
    calc ENNReal.ofReal (1 / 4 * Real.log (5 / 4))
        = (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal (c / 4) * ENNReal.ofReal (Real.log (5 / 4))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_inv_of_pos hvolQ_pos,
            ← ENNReal.ofReal_mul (inv_nonneg.2 hvolQ_pos.le)]
          congr 1; field_simp [hc.ne']
      _ = (ENNReal.ofReal c)⁻¹ * ∫⁻ _ in S, ENNReal.ofReal (Real.log (5 / 4)) ∂volume := by
          rw [setLIntegral_const, hvolS, mul_comm (ENNReal.ofReal (Real.log (5 / 4)))]
      _ ≤ (ENNReal.ofReal c)⁻¹ * ∫⁻ x in S, ‖Real.log (x 0) - Real.log c - b‖ₑ ∂volume :=
          mul_le_mul_right
            (setLIntegral_mono' (measurableSet_Icc.preimage e1D.continuous.measurable) hpt) _
      _ ≤ (ENNReal.ofReal c)⁻¹ * ∫⁻ x in Q.toSet, ‖Real.log (x 0) - Real.log c - b‖ₑ ∂volume :=
          mul_le_mul_right (lintegral_mono_set hSQ) _

/-- **Uniform positive lower bound on $\|\mathcal{C}_{|\cdot|, Q} 1\|_Q$**
(`main.tex` lines 742–750): there exists a constant $c_0 > 0$ independent of $c > 0$ such that
$c_0 \le \|\mathcal{C}_{|\cdot|, (c/2, 3c/2)} 1\|_{(c/2, 3c/2)}$ for every $c > 0$. -/
theorem lower_bound_cubeOsc_calderonCommutator1D_abs_sharpCube :
    ∃ c₀ : ℝ≥0, 0 < c₀ ∧ ∀ (c : ℝ) (hc : 0 < c),
      (c₀ : ℝ≥0∞) ≤
        cubeOsc (localCZBounded (calderonCommutator1D abs absLipschitz)
          (calderonCommutatorKernel1D abs) (sharpCube c hc) (fun _ ↦ 1)) (sharpCube c hc) := by
  let c₀r : ℝ := 2 * Real.pi⁻¹ * (1 / 4 * Real.log (5 / 4))
  have hc₀_pos : 0 < c₀r := mul_pos (mul_pos two_pos (inv_pos.2 Real.pi_pos))
    (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
  refine ⟨c₀r.toNNReal, Real.toNNReal_pos.2 hc₀_pos, fun c hc ↦ ?_⟩
  obtain ⟨C, hC⟩ := ae_localCZBounded_calderonCommutator1D_abs_sharpCube c hc
  rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal c₀r hc₀_pos.le,
    cubeOsc_congr_add_const_ae hC]
  change ENNReal.ofReal (2 * Real.pi⁻¹ * (1 / 4 * Real.log (5 / 4))) ≤
    cubeOsc ((2 * Real.pi⁻¹) • fun x : RSpace 1 ↦ Real.log (x 0) - Real.log c) (sharpCube c hc)
  rw [cubeOsc_const_smul, Real.eNorm_eq_ofReal_abs,
    abs_of_pos (mul_pos two_pos (inv_pos.2 Real.pi_pos)),
    ENNReal.ofReal_mul (mul_pos two_pos (inv_pos.2 Real.pi_pos)).le]
  exact mul_le_mul_right (lower_bound_cubeOsc_log_sharpCube c hc) _

/-- Raw-kernel counterpart of `lower_bound_cubeOsc_calderonCommutator1D_abs_sharpCube`
(`main.tex` lines 742–750). -/
theorem lower_bound_cubeOsc_calderonCommutatorRaw1D_abs_sharpCube :
    ∃ c₀ : ℝ≥0, 0 < c₀ ∧ ∀ (c : ℝ) (hc : 0 < c),
      (c₀ : ℝ≥0∞) ≤
        cubeOsc (localCZBounded (calderonCommutatorRaw1D abs absLipschitz)
          (calderonCommutatorRawKernel1D abs) (sharpCube c hc) (fun _ ↦ 1)) (sharpCube c hc) := by
  let c₀r : ℝ := 2 * (1 / 4 * Real.log (5 / 4))
  have hc₀_pos : 0 < c₀r := mul_pos two_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
  refine ⟨c₀r.toNNReal, Real.toNNReal_pos.2 hc₀_pos, fun c hc ↦ ?_⟩
  obtain ⟨C, hC⟩ := ae_localCZBounded_calderonCommutatorRaw1D_abs_sharpCube c hc
  rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal c₀r hc₀_pos.le,
    cubeOsc_congr_add_const_ae hC]
  change ENNReal.ofReal (2 * (1 / 4 * Real.log (5 / 4))) ≤
    cubeOsc ((2 : ℝ) • fun x : RSpace 1 ↦ Real.log (x 0) - Real.log c) (sharpCube c hc)
  rw [cubeOsc_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos two_pos,
    ENNReal.ofReal_mul zero_le_two]
  exact mul_le_mul_right (lower_bound_cubeOsc_log_sharpCube c hc) _

private lemma log_le_cubeLogDist_sharpCube (c : ℝ) (hc : 0 < c) :
    Real.log c + 1 ≤ cubeLogDist (sharpCube c hc) := by
  set Q := sharpCube c hc
  have h1 : c ≤ enclosingUnitSideLength Q := by
    simpa [Q] using ℓ_le_enclosingUnitSideLength Q
  have h2 : c ≤ max (enclosingUnitSideLength Q / Q.ℓ) (enclosingUnitSideLength Q) :=
    h1.trans (le_max_right _ _)
  rw [cubeLogDist_def]
  linarith [Real.log_le_log hc h2]

/-- **Failure of $\mathcal{C}_{|\cdot|} 1 \in \mathrm{LMO}(\mathbb{R})$ (`main.tex` line 727)**:
the Calderón commutator for $A(x) = |x|$ satisfies $\mathcal{C}_{|\cdot|} 1 \notin
\mathrm{LMO}(\mathbb{R})$. -/
theorem not_memLMO_calderonCommutator1D_abs_const_one :
    ¬ MemLMO (tildeCZOp (calderonCommutator1D abs absLipschitz)
        (calderonCommutatorKernel1D abs) (fun _ ↦ 1)) := by
  rw [memLMO_tildeCZOp_one_iff (isVasinCZOperator_calderonCommutator1D abs absLipschitz)]
  obtain ⟨c₀, hc₀, hosc⟩ := lower_bound_cubeOsc_calderonCommutator1D_abs_sharpCube
  intro hlt
  obtain ⟨M, hM⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
  let c : ℝ := Real.exp (((M : ℝ) + 1) / (c₀ : ℝ))
  have hc : 0 < c := Real.exp_pos _
  have hL : ((M : ℝ) + 1) / (c₀ : ℝ) ≤ cubeLogDist (sharpCube c hc) := by
    have hle := log_le_cubeLogDist_sharpCube c hc
    rw [Real.log_exp] at hle; linarith
  have hbound : (M : ℝ≥0∞) + 1 ≤
      ENNReal.ofReal (cubeLogDist (sharpCube c hc)) *
        cubeOsc (localCZBounded (calderonCommutator1D abs absLipschitz)
          (calderonCommutatorKernel1D abs) (sharpCube c hc) (fun _ ↦ 1)) (sharpCube c hc) := by
    calc (M : ℝ≥0∞) + 1 = ENNReal.ofReal ((M : ℝ) + 1) := by
          rw [ENNReal.ofReal_add M.coe_nonneg zero_le_one, ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_one]
      _ = ENNReal.ofReal (((M : ℝ) + 1) / (c₀ : ℝ)) * (c₀ : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_mul (div_nonneg (by positivity) c₀.coe_nonneg)]
          congr 1; field_simp [hc₀.ne']
      _ ≤ ENNReal.ofReal (cubeLogDist (sharpCube c hc)) *
            cubeOsc (localCZBounded (calderonCommutator1D abs absLipschitz)
              (calderonCommutatorKernel1D abs) (sharpCube c hc) (fun _ ↦ 1)) (sharpCube c hc) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hL) (hosc c hc)
  have hsup : (M : ℝ≥0∞) + 1 ≤ ⨆ Q : Cube 1, ENNReal.ofReal (cubeLogDist Q) *
      cubeOsc (localCZBounded (calderonCommutator1D abs absLipschitz)
        (calderonCommutatorKernel1D abs) Q (fun _ ↦ 1)) Q :=
    hbound.trans (le_iSup (fun Q : Cube 1 ↦ ENNReal.ofReal (cubeLogDist Q) *
      cubeOsc (localCZBounded (calderonCommutator1D abs absLipschitz)
        (calderonCommutatorKernel1D abs) Q (fun _ ↦ 1)) Q) (sharpCube c hc))
  have hlt' : (M : ℝ≥0∞) + 1 < (M : ℝ≥0∞) := hsup.trans_lt hM.1
  have hle' : (M : ℝ≥0∞) ≤ (M : ℝ≥0∞) + 1 := le_self_add
  exact absurd (hle'.trans_lt hlt') (lt_irrefl _)

/-- **Failure of boundedness from normed $\mathrm{BMO}(\mathbb{R})$ to homogeneous
$\mathrm{BMO}(\mathbb{R})$ for $\mathcal{C}_{|\cdot|}$ (`main.tex` lines 229 and 727)**. -/
theorem not_bounded_normedBMO_to_bmo_calderonCommutator1D_abs :
    ¬ ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : RSpace 1 → ℝ}, MemCubeBMO f →
      opBMOSeminorm (calderonCommutator1D abs absLipschitz)
        (calderonCommutatorKernel1D abs) f ≤ C * cubeBMONorm f := by
  rw [tlTheorem_i_iff_ii (isVasinCZOperator_calderonCommutator1D abs absLipschitz)]
  exact not_memLMO_calderonCommutator1D_abs_const_one

/-- **Failure of boundedness on normed $\mathrm{BMO}(\mathbb{R})$ for
$\widetilde{\mathcal{C}}_{|\cdot|}$ (`main.tex` lines 229 and 727)**. -/
theorem not_bounded_normedBMO_calderonCommutator1D_abs :
    ¬ ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : RSpace 1 → ℝ}, MemCubeBMO f →
      MemCubeBMO (tildeCZOp (calderonCommutator1D abs absLipschitz)
          (calderonCommutatorKernel1D abs) f) ∧
        cubeBMONorm (tildeCZOp (calderonCommutator1D abs absLipschitz)
            (calderonCommutatorKernel1D abs) f) ≤ C * cubeBMONorm f := by
  have hiff :=
    (corollary_2_2_tfae (isVasinCZOperator_calderonCommutator1D abs absLipschitz)).out 4 2
  rw [hiff]
  exact not_memLMO_calderonCommutator1D_abs_const_one

/-- Raw-kernel counterpart of `not_memLMO_calderonCommutator1D_abs_const_one`. -/
theorem not_memLMO_calderonCommutatorRaw1D_abs_const_one :
    ¬ MemLMO (tildeCZOp (calderonCommutatorRaw1D abs absLipschitz)
        (calderonCommutatorRawKernel1D abs) (fun _ ↦ 1)) := by
  have hk : calderonCommutatorRawKernel1D abs =
      fun x y ↦ Real.pi * calderonCommutatorKernel1D abs x y := by
    ext x y; exact calderonCommutatorRawKernel1D_eq_pi_mul abs x y
  rw [calderonCommutatorRaw1D_eq_pi_smul abs absLipschitz, hk,
    memLMO_tildeCZOp_one_smul_iff
      (isVasinCZOperator_calderonCommutator1D abs absLipschitz) Real.pi_ne_zero]
  exact not_memLMO_calderonCommutator1D_abs_const_one

/-- Raw-kernel unboundedness from normed $\mathrm{BMO}(\mathbb{R})$ to homogeneous
$\mathrm{BMO}(\mathbb{R})$ for $\mathcal{C}_{|\cdot|}^{\mathrm{raw}}$. -/
theorem not_bounded_normedBMO_to_bmo_calderonCommutatorRaw1D_abs :
    ¬ ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : RSpace 1 → ℝ}, MemCubeBMO f →
      opBMOSeminorm (calderonCommutatorRaw1D abs absLipschitz)
        (calderonCommutatorRawKernel1D abs) f ≤ C * cubeBMONorm f := by
  rw [tlTheorem_i_iff_ii (isVasinCZOperator_calderonCommutatorRaw1D abs absLipschitz)]
  exact not_memLMO_calderonCommutatorRaw1D_abs_const_one

/-- Raw-kernel unboundedness on normed $\mathrm{BMO}(\mathbb{R})$ for
$\widetilde{\mathcal{C}}_{|\cdot|}^{\mathrm{raw}}$. -/
theorem not_bounded_normedBMO_calderonCommutatorRaw1D_abs :
    ¬ ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : RSpace 1 → ℝ}, MemCubeBMO f →
      MemCubeBMO (tildeCZOp (calderonCommutatorRaw1D abs absLipschitz)
          (calderonCommutatorRawKernel1D abs) f) ∧
        cubeBMONorm (tildeCZOp (calderonCommutatorRaw1D abs absLipschitz)
            (calderonCommutatorRawKernel1D abs) f) ≤ C * cubeBMONorm f := by
  have hiff :=
    (corollary_2_2_tfae (isVasinCZOperator_calderonCommutatorRaw1D abs absLipschitz)).out 4 2
  rw [hiff]
  exact not_memLMO_calderonCommutatorRaw1D_abs_const_one

/-- Verification that $(|x|)' = \mathrm{sgn}(x)$ fails to belong to $\mathrm{LMO}(\mathbb{R})$
(`main.tex` §1.4 line 226 and §4.2). -/
theorem not_memLMO_deriv_abs :
    ¬ MemLMO (fun x : RSpace 1 ↦ deriv (abs : ℝ → ℝ) (x 0)) := by
  let sgn : RSpace 1 → ℝ := fun x ↦ 1 + negJumpFun x
  intro hmem
  have hsgn_lmo : MemLMO sgn := hmem.congr_ae ae_deriv_abs_1D
  have h14 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hosc_ge : ∀ (r : ℝ) (hr : 0 < r),
      (1 / 4 : ℝ≥0∞) ≤ cubeOsc sgn ⟨0, 2 * r, mul_pos two_pos hr⟩ := fun r hr ↦ by
    set Q : Cube 1 := ⟨0, 2 * r, mul_pos two_pos hr⟩
    have hvolQ : volume Q.toSet = ENNReal.ofReal (2 * r) := by simp [Cube.volume_toSet, Q]
    refine le_cubeOsc_iff.2 fun b ↦ ?_
    rw [h14, setLAverage_eq, hvolQ, ENNReal.div_eq_inv_mul]
    rcases le_or_gt b 0 with hb | hb
    · set S : Set (RSpace 1) := (e1D : RSpace 1 → ℝ) ⁻¹' Set.Icc (r / 2) r
      have hSQ : S ⊆ Q.toSet := fun x hx ↦ by
        rw [cube1D_toSet_eq_preimage Q, mem_preimage, e1D_apply]
        rw [mem_preimage, e1D_apply, mem_Icc] at hx
        change (0 : ℝ) - 2 * r / 2 ≤ x 0 ∧ x 0 ≤ (0 : ℝ) + 2 * r / 2
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hvolS : volume S = ENNReal.ofReal (r / 2) := by
        have hmp := measurePreserving_e1D.measure_preimage (s := Set.Icc (r / 2) r)
          measurableSet_Icc.nullMeasurableSet
        rw [Real.volume_Icc, show r - r / 2 = r / 2 by ring] at hmp
        exact hmp
      have hpt : ∀ x ∈ S, (1 : ℝ≥0∞) ≤ ‖sgn x - b‖ₑ := fun x hx ↦ by
        rw [mem_preimage, e1D_apply, mem_Icc] at hx
        have hxpos : 0 < x 0 := by linarith [hx.1]
        have hsgn1 : sgn x = 1 := by
          dsimp [sgn, negJumpFun]
          rw [indicator_of_notMem (notMem_Iio.2 hxpos.le), add_zero]
        rw [hsgn1, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by rw [abs_of_nonneg (by linarith)]; linarith)
      calc ENNReal.ofReal (1 / 4)
          = (ENNReal.ofReal (2 * r))⁻¹ * ENNReal.ofReal (r / 2) := by
            rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; field_simp [hr.ne']; ring
        _ = (ENNReal.ofReal (2 * r))⁻¹ * ∫⁻ _ in S, (1 : ℝ≥0∞) ∂volume := by
            rw [setLIntegral_const, hvolS, one_mul]
        _ ≤ (ENNReal.ofReal (2 * r))⁻¹ * ∫⁻ x in S, ‖sgn x - b‖ₑ ∂volume :=
            mul_le_mul_right
              (setLIntegral_mono' (measurableSet_Icc.preimage e1D.continuous.measurable) hpt) _
        _ ≤ (ENNReal.ofReal (2 * r))⁻¹ * ∫⁻ x in Q.toSet, ‖sgn x - b‖ₑ ∂volume :=
            mul_le_mul_right (lintegral_mono_set hSQ) _
    · set S : Set (RSpace 1) := (e1D : RSpace 1 → ℝ) ⁻¹' Set.Icc (-r) (-(r / 2))
      have hSQ : S ⊆ Q.toSet := fun x hx ↦ by
        rw [cube1D_toSet_eq_preimage Q, mem_preimage, e1D_apply]
        rw [mem_preimage, e1D_apply, mem_Icc] at hx
        change (0 : ℝ) - 2 * r / 2 ≤ x 0 ∧ x 0 ≤ (0 : ℝ) + 2 * r / 2
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hvolS : volume S = ENNReal.ofReal (r / 2) := by
        have hmp := measurePreserving_e1D.measure_preimage (s := Set.Icc (-r) (-(r / 2)))
          measurableSet_Icc.nullMeasurableSet
        rw [Real.volume_Icc, show -(r / 2) - -r = r / 2 by ring] at hmp
        exact hmp
      have hpt : ∀ x ∈ S, (1 : ℝ≥0∞) ≤ ‖sgn x - b‖ₑ := fun x hx ↦ by
        rw [mem_preimage, e1D_apply, mem_Icc] at hx
        have hxneg : x 0 < 0 := by linarith [hx.2]
        have hsgnm1 : sgn x = -1 := by
          dsimp [sgn, negJumpFun]
          rw [indicator_of_mem (mem_Iio.2 hxneg)]
          norm_num
        rw [hsgnm1, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by rw [abs_of_nonpos (by linarith)]; linarith)
      calc ENNReal.ofReal (1 / 4)
          = (ENNReal.ofReal (2 * r))⁻¹ * ENNReal.ofReal (r / 2) := by
            rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; field_simp [hr.ne']; ring
        _ = (ENNReal.ofReal (2 * r))⁻¹ * ∫⁻ _ in S, (1 : ℝ≥0∞) ∂volume := by
            rw [setLIntegral_const, hvolS, one_mul]
        _ ≤ (ENNReal.ofReal (2 * r))⁻¹ * ∫⁻ x in S, ‖sgn x - b‖ₑ ∂volume :=
            mul_le_mul_right
              (setLIntegral_mono' (measurableSet_Icc.preimage e1D.continuous.measurable) hpt) _
        _ ≤ (ENNReal.ofReal (2 * r))⁻¹ * ∫⁻ x in Q.toSet, ‖sgn x - b‖ₑ ∂volume :=
            mul_le_mul_right (lintegral_mono_set hSQ) _
  obtain ⟨M, hM⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hsgn_lmo.2
  let r : ℝ := Real.exp (4 * ((M : ℝ) + 1))
  have hr : 0 < r := Real.exp_pos _
  let Q : Cube 1 := ⟨0, 2 * r, mul_pos two_pos hr⟩
  have h2r_le : 2 * r ≤ enclosingUnitSideLength Q := by
    simpa [Q] using ℓ_le_enclosingUnitSideLength Q
  have hL : 4 * ((M : ℝ) + 1) ≤ cubeLogDist Q := by
    have hlog_ge : 4 * ((M : ℝ) + 1) ≤ Real.log (2 * r) := by
      rw [← Real.log_exp (4 * ((M : ℝ) + 1))]
      exact Real.log_le_log hr (by linarith)
    have hle := Real.log_le_log (by positivity : 0 < 2 * r)
      (h2r_le.trans (le_max_right (enclosingUnitSideLength Q / Q.ℓ) (enclosingUnitSideLength Q)))
    rw [cubeLogDist_def]
    linarith
  have hbound : (M : ℝ≥0∞) + 1 ≤ ENNReal.ofReal (cubeLogDist Q) * cubeOsc sgn Q := by
    calc (M : ℝ≥0∞) + 1 = ENNReal.ofReal ((M : ℝ) + 1) := by
          rw [ENNReal.ofReal_add M.coe_nonneg zero_le_one, ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_one]
      _ = ENNReal.ofReal (4 * ((M : ℝ) + 1)) * (1 / 4 : ℝ≥0∞) := by
          rw [h14, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (cubeLogDist Q) * cubeOsc sgn Q :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hL) (hosc_ge r hr)
  have hlt : (M : ℝ≥0∞) + 1 < (M : ℝ≥0∞) :=
    (hbound.trans (ofReal_cubeLogDist_mul_cubeOsc_le_lmoSeminorm sgn Q)).trans_lt hM.1
  exact absurd ((le_self_add : (M : ℝ≥0∞) ≤ (M : ℝ≥0∞) + 1).trans_lt hlt) (lt_irrefl _)

end Papers.arxiv_2308_10887

end
