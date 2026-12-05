

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yevgeniia Yevgenieva, Alexander Zuyev,
   Peter Benner, Andreas Seidel-Morgenstern, "Periodic optimal control of a plug flow reactor
   model with an isoperimetric constraint", arXiv:2308.04804v1, https://arxiv.org/abs/2308.04804v1,
   DOI: https://doi.org/10.1007/s10957-024-02439-w. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04804.Kernels
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Hausdorff
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Unified 2D Characteristic-Shear Weak Solution Identity for Plug Flow Reactors

Constructs the general characteristic-shear solution `charShearSol V Vinv k n c₀` along a
strictly increasing bi-Lipschitz flow coordinate `V : ℝ ≃o ℝ` and proves the unified weak PDE
identity `integral_charShear_weak_eq_zero` on `Ω = [0, L] × ℝ` for bounded measurable boundary
concentrations `c₀` and flow rates `v`.

## Main declarations

* `PlugFlowReactor.charShearSol`, `PlugFlowReactor.charShearSol_def`,
  `PlugFlowReactor.charShearSol_apply`, `PlugFlowReactor.charShearSol_const_flow`.
* `PlugFlowReactor.integral_charShear_weak_eq_zero`: Fubini + characteristic integration by parts
  for `C¹` compactly supported test functions vanishing at `x = 0` and `x = L`.

## Source correspondence

Supports the weak solution formulations in Section `\ref{PFR}` (`\eqref{ii1}`, sign-corrected)
and Section `\ref{PFR2}` of `main.tex` (`arXiv:2308.04804`).

-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology Interval ContDiff ENNReal NNReal

namespace Papers.arxiv_2308_04804.PlugFlowReactor

/-! ### Characteristic-Shear Solution and Weak Identity -/

section WeakCharacteristicIdentity

/-- General characteristic-shear solution of `∂_t C + v(t) ∂_x C + k C^n = 0` with boundary data
`C(0, t) = c₀(t)` along a monotone time-integral coordinate `V` with inverse `Vinv`. -/
noncomputable def charShearSol (V Vinv : ℝ → ℝ) (k n : ℝ) (c₀ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if n = 1 then
    c₀ (Vinv (V t - x)) * Real.exp (-k * (t - Vinv (V t - x)))
  else
    (c₀ (Vinv (V t - x)) ^ (-(n - 1)) + k * (n - 1) * (t - Vinv (V t - x))) ^ (-((n - 1)⁻¹))

lemma charShearSol_def (V Vinv : ℝ → ℝ) (k n : ℝ) (c₀ : ℝ → ℝ) (x t : ℝ) :
    charShearSol V Vinv k n c₀ x t =
      if n = 1 then c₀ (Vinv (V t - x)) * Real.exp (-k * (t - Vinv (V t - x)))
      else
        (c₀ (Vinv (V t - x)) ^ (-(n - 1)) + k * (n - 1) * (t - Vinv (V t - x))) ^
          (-((n - 1)⁻¹)) := rfl

@[simp, grind =]
lemma charShearSol_apply (V Vinv : ℝ → ℝ) (k n : ℝ) (c₀ : ℝ → ℝ) (x t : ℝ) :
    charShearSol V Vinv k n c₀ x t =
      if n = 1 then c₀ (Vinv (V t - x)) * Real.exp (-k * (t - Vinv (V t - x)))
      else
        (c₀ (Vinv (V t - x)) ^ (-(n - 1)) + k * (n - 1) * (t - Vinv (V t - x))) ^
          (-((n - 1)⁻¹)) := rfl

/-- When `V t = v * t` and `Vinv u = u / v`, `charShearSol` specializes to `pfrSol1`. -/
lemma charShearSol_const_flow {v k n : ℝ} (hv : v ≠ 0) (c₀ : ℝ → ℝ) (x t : ℝ) :
    charShearSol (fun s ↦ v * s) (fun u ↦ u / v) k n c₀ x t = pfrSol1 v k n c₀ x t := by
  have h1 : (v * t - x) / v = t - x / v := by field_simp [hv]
  by_cases hn : n = 1 <;> simp only [charShearSol_apply, pfrSol1_apply, hn, ↓reduceIte, h1]
  · ring_nf
  · congr 2
    ring

private lemma lipschitzWith_of_sub_bounds {V : ℝ → ℝ} {vMin vMax : ℝ}
    (hvMin : 0 < vMin)
    (hV_sub : ∀ s t : ℝ, s ≤ t → vMin * (t - s) ≤ V t - V s ∧ V t - V s ≤ vMax * (t - s)) :
    LipschitzWith ⟨max vMax 0, le_max_right _ _⟩ V := by
  have hvMax0 : 0 ≤ vMax := by
    have h01 := hV_sub 0 1 zero_le_one
    linarith [h01.1, h01.2]
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, dist_comm s t]
    exact this t s (le_of_not_ge hst)
  have hb := hV_sub s t hst
  have hmono : V s ≤ V t := by linarith [mul_nonneg hvMin.le (sub_nonneg.2 hst), hb.1]
  rw [Real.dist_eq, ← abs_neg (V s - V t), neg_sub, abs_of_nonneg (sub_nonneg.2 hmono),
    Real.dist_eq, ← abs_neg (s - t), neg_sub, abs_of_nonneg (sub_nonneg.2 hst)]
  calc V t - V s ≤ vMax * (t - s) := hb.2
    _ = ((⟨max vMax 0, le_max_right _ _⟩ : ℝ≥0) : ℝ) * (t - s) := by
      simp [max_eq_left hvMax0]

private lemma volume_image_null_of_lipschitzWith {V : ℝ → ℝ} {K : ℝ≥0}
    (hV : LipschitzWith K V) {N : Set ℝ} (hN : volume N = 0) :
    volume (V '' N) = 0 := by
  have hcov : N = ⋃ k : ℕ, N ∩ Icc (-(k : ℝ)) k := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_Icc]
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := exists_nat_ge |x|
      exact ⟨k, hx, (abs_le.1 hk).1, (abs_le.1 hk).2⟩
    · rintro ⟨k, hx, _⟩
      exact hx
  rw [hcov, image_iUnion]
  refine measure_iUnion_null fun k ↦ ?_
  have hsub : volume (N ∩ Icc (-(k : ℝ)) k) = 0 := measure_mono_null inter_subset_left hN
  have hle := hV.hausdorffMeasure_image_le (zero_le_one : (0 : ℝ) ≤ 1) (N ∩ Icc (-(k : ℝ)) k)
  rw [hausdorffMeasure_real, hsub, mul_zero, nonpos_iff_eq_zero] at hle
  exact hle

private lemma ae_prod_preimage_eq_zero_of_lipschitz {V : ℝ → ℝ} (Vinv : ℝ → ℝ)
    (hV_bij : ∀ t, V (Vinv t) = t) (hV_lip : ∃ K : ℝ≥0, LipschitzWith K V)
    {N : Set ℝ} (hN_meas : MeasurableSet N) (hN : volume N = 0)
    (hV_cont : Continuous V) (hVinv_cont : Continuous Vinv) :
    (volume.prod volume) {p : ℝ × ℝ | Vinv (V p.2 - p.1) ∈ N} = 0 := by
  obtain ⟨K, hlip⟩ := hV_lip
  have hmap : Measurable (fun p : ℝ × ℝ ↦ Vinv (V p.2 - p.1)) :=
    (hVinv_cont.comp ((hV_cont.comp continuous_snd).sub continuous_fst)).measurable
  have hset_meas : MeasurableSet {p : ℝ × ℝ | Vinv (V p.2 - p.1) ∈ N} := hN_meas.preimage hmap
  rw [Measure.prod_apply_symm hset_meas, lintegral_eq_zero_iff (measurable_measure_prodMk_right
    hset_meas)]
  have hVN : volume (V '' N) = 0 := volume_image_null_of_lipschitzWith hlip hN
  refine Filter.Eventually.of_forall fun t ↦ ?_
  have hpre : (fun x : ℝ ↦ (x, t)) ⁻¹' {p : ℝ × ℝ | Vinv (V p.2 - p.1) ∈ N} ⊆
      (fun y ↦ V t - y) '' (V '' N) := by
    intro x hx
    refine ⟨V t - x, ⟨Vinv (V t - x), hx, hV_bij _⟩, by ring⟩
  refine measure_mono_null hpre ?_
  have hsub_lip : LipschitzWith 1 (fun y : ℝ ↦ V t - y) := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm]
    simp
  exact volume_image_null_of_lipschitzWith hsub_lip hVN

/-- Unified weak PDE identity for the characteristic-shear solution `charShearSol V V.symm` on
`Ω = [0, L] × ℝ`: for every compactly supported `C¹` test function `φ` vanishing at `x = 0` and
`x = L`,
`∫_{(x,t) ∈ [0, L] × ℝ} (C ∂_t φ + v(t) C ∂_x φ - k C^n φ) dx dt = 0`. -/
theorem integral_charShear_weak_eq_zero {L k n cMin cMax vMin vMax T : ℝ}
    {c₀ v : ℝ → ℝ} (V : ℝ ≃o ℝ)
    (hL : 0 < L) (hk : 0 ≤ k) (hcMin : 0 < cMin) (hcMinMax : cMin ≤ cMax)
    (hvMin : 0 < vMin) (hvMinMax : vMin ≤ vMax)
    (hT : ∀ x ∈ Icc 0 L, ∀ t : ℝ, t - V.symm (V t - x) ≤ T)
    (hn : n = 1 ∨ NonExtinct T 1 k n cMin)
    (hV_sub : ∀ s t : ℝ, s ≤ t → vMin * (t - s) ≤ V t - V s ∧ V t - V s ≤ vMax * (t - s))
    (hV_deriv : ∀ᵐ t, HasDerivAt V (v t) t)
    (hv_meas : AEStronglyMeasurable v volume)
    (hv_bounds : ∀ᵐ t, v t ∈ Icc vMin vMax)
    (hc₀_meas : AEStronglyMeasurable c₀ volume)
    (hc₀_bounds : ∀ᵐ t, c₀ t ∈ Icc cMin cMax)
    {φ : ℝ × ℝ → ℝ} (hφ_cd : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ)
    (hφ0 : ∀ t, φ (0, t) = 0) (hφL : ∀ t, φ (L, t) = 0) :
    ∫ p in Icc 0 L ×ˢ (univ : Set ℝ),
      (charShearSol V V.symm k n c₀ p.1 p.2 * deriv (fun s ↦ φ (p.1, s)) p.2 +
       v p.2 * charShearSol V V.symm k n c₀ p.1 p.2 * deriv (fun y ↦ φ (y, p.2)) p.1 -
       k * charShearSol V V.symm k n c₀ p.1 p.2 ^ n * φ p) = 0 := by
  have hlipV := lipschitzWith_of_sub_bounds hvMin hV_sub
  -- Compact time enclosure `[A, B]` for `supp φ` and its derivatives
  have hbd : Bornology.IsBounded (Prod.snd '' tsupport φ) :=
    (hφ_supp.isCompact.image continuous_snd).isBounded
  obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : ℝ)
  let A : ℝ := -(max R 0 + 1)
  let B : ℝ := max R 0 + 1
  have hAB : A < B := by dsimp [A, B]; linarith [le_max_right R 0]
  have hφ_out : ∀ x t, t ∉ Ioo (-max R 0 - 1 / 2) (max R 0 + 1 / 2) → φ (x, t) = 0 := by
    intro x t ht
    by_contra hne
    have hmem : t ∈ Prod.snd '' tsupport φ :=
      ⟨(x, t), subset_tsupport φ (Function.mem_support.2 hne), rfl⟩
    have hball := hR hmem
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le] at hball
    exact ht ⟨by linarith [hball.1, le_max_left R 0], by linarith [hball.2, le_max_left R 0]⟩
  have hφ_zero_outside : ∀ p : ℝ × ℝ, p.2 ∉ Icc A B →
      φ p = 0 ∧ deriv (fun s ↦ φ (p.1, s)) p.2 = 0 ∧ deriv (fun y ↦ φ (y, p.2)) p.1 = 0 := by
    intro ⟨x, t⟩ ht
    have hnot : t ∉ Ioo (-max R 0 - 1 / 2) (max R 0 + 1 / 2) := fun h ↦
      ht ⟨by dsimp [A]; linarith [h.1], by dsimp [B]; linarith [h.2]⟩
    have hnhds : {t' : ℝ | t' ∉ Ioo (-max R 0 - 1 / 2) (max R 0 + 1 / 2)} ∈ 𝓝 t := by
      rcases not_and_or.1 ht with hlt | hgt
      · have hlt' : t < -(max R 0 + 1 / 2) := by
          dsimp only [A] at hlt
          linarith [not_le.1 hlt]
        exact Filter.mem_of_superset (Iio_mem_nhds hlt')
          fun s hs hmem ↦ by linarith [mem_Iio.1 hs, hmem.1]
      · have hgt' : max R 0 + 1 / 2 < t := by
          dsimp only [B] at hgt
          linarith [not_le.1 hgt]
        exact Filter.mem_of_superset (Ioi_mem_nhds hgt') fun s hs hmem ↦ by
          linarith [mem_Ioi.1 hs, hmem.2]
    have h0 : φ (x, t) = 0 := hφ_out x t hnot
    have hdt : deriv (fun s ↦ φ (x, s)) t = 0 := by
      have hcongr : (fun s ↦ φ (x, s)) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hnhds] with s hs
        exact hφ_out x s hs
      rw [hcongr.deriv_eq, deriv_const']
    have hdx : deriv (fun y ↦ φ (y, t)) x = 0 := by
      have hcongr : (fun y ↦ φ (y, t)) = fun _ ↦ (0 : ℝ) := funext fun y ↦ hφ_out y t hnot
      rw [hcongr, deriv_const']
    exact ⟨h0, hdt, hdx⟩
  -- Measurable clamped versions of `c₀` and `v`
  let c₀' : ℝ → ℝ := fun r ↦ max cMin (min cMax (hc₀_meas.mk c₀ r))
  let v' : ℝ → ℝ := fun t ↦ max vMin (min vMax (hv_meas.mk v t))
  have hc₀'_meas : Measurable c₀' :=
    (measurable_const.max (measurable_const.min hc₀_meas.stronglyMeasurable_mk.measurable))
  have hv'_meas : Measurable v' :=
    (measurable_const.max (measurable_const.min hv_meas.stronglyMeasurable_mk.measurable))
  have hc₀'_bounds : ∀ r, c₀' r ∈ Icc cMin cMax := fun r ↦
    ⟨le_max_left _ _, max_le hcMinMax (min_le_left _ _)⟩
  have hv'_bounds : ∀ t, v' t ∈ Icc vMin vMax := fun t ↦
    ⟨le_max_left _ _, max_le hvMinMax (min_le_left _ _)⟩
  have hc₀_ae : c₀ =ᵐ[volume] c₀' := by
    filter_upwards [hc₀_meas.ae_eq_mk, hc₀_bounds] with r hr hbr
    rw [hr] at hbr ⊢
    simp only [c₀', min_eq_right hbr.2, max_eq_right hbr.1]
  have hv_ae : v =ᵐ[volume] v' := by
    filter_upwards [hv_meas.ae_eq_mk, hv_bounds] with t ht hbt
    rw [ht] at hbt ⊢
    simp only [v', min_eq_right hbt.2, max_eq_right hbt.1]
  have hV_deriv' : ∀ᵐ t, HasDerivAt V (v' t) t := by
    filter_upwards [hV_deriv, hv_ae] with t hdt hvt
    rwa [hvt] at hdt
  obtain ⟨N₀, hN₀_sub, hN₀_meas, hN₀_vol⟩ := exists_measurable_superset_of_null (ae_iff.1 hc₀_ae)
  have hV_cont : Continuous V := hlipV.continuous
  have hVinv_lip : LipschitzWith ⟨vMin⁻¹, by positivity⟩ V.symm := by
    refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
    wlog hu : u₁ ≤ u₂ generalizing u₁ u₂
    · rw [dist_comm, dist_comm u₁ u₂]
      exact this u₂ u₁ (le_of_not_ge hu)
    have hs : V.symm u₁ ≤ V.symm u₂ := V.symm.monotone hu
    have hb := (hV_sub (V.symm u₁) (V.symm u₂) hs).1
    rw [V.apply_symm_apply, V.apply_symm_apply] at hb
    rw [Real.dist_eq, ← abs_neg (V.symm u₁ - V.symm u₂), neg_sub,
      abs_of_nonneg (sub_nonneg.2 hs), Real.dist_eq, ← abs_neg (u₁ - u₂), neg_sub,
      abs_of_nonneg (sub_nonneg.2 hu)]
    change V.symm u₂ - V.symm u₁ ≤ vMin⁻¹ * (u₂ - u₁)
    exact (le_inv_mul_iff₀ hvMin).2 hb
  have hVinv_cont : Continuous V.symm := hVinv_lip.continuous
  have hnull_2d : (volume.prod volume) {p : ℝ × ℝ | V.symm (V p.2 - p.1) ∈ N₀} = 0 :=
    ae_prod_preimage_eq_zero_of_lipschitz V.symm V.apply_symm_apply ⟨_, hlipV⟩ hN₀_meas hN₀_vol
      hV_cont hVinv_cont
  have hv_null_2d : (volume.prod volume) {p : ℝ × ℝ | v p.2 ≠ v' p.2} = 0 := by
    obtain ⟨Nv, hNv_sub, hNv_meas, hNv_vol⟩ := exists_measurable_superset_of_null (ae_iff.1 hv_ae)
    refine measure_mono_null (fun p (hp : v p.2 ≠ v' p.2) ↦ show p ∈ Prod.snd ⁻¹' Nv from
      hNv_sub hp) ?_
    rw [Measure.prod_apply_symm (hNv_meas.preimage measurable_snd)]
    classical
    have hsec : ∀ y, volume ((fun x : ℝ ↦ (x, y)) ⁻¹' (Prod.snd ⁻¹' Nv)) =
        Nv.indicator (fun _ ↦ volume (univ : Set ℝ)) y := by
      intro y
      by_cases hy : y ∈ Nv
      · have heq : ((fun x : ℝ ↦ (x, y)) ⁻¹' (Prod.snd ⁻¹' Nv)) = univ := by ext x; simp [hy]
        rw [heq, indicator_of_mem hy]
      · have heq : ((fun x : ℝ ↦ (x, y)) ⁻¹' (Prod.snd ⁻¹' Nv)) = ∅ := by ext x; simp [hy]
        rw [heq, indicator_of_notMem hy, measure_empty]
    have hle : (∫⁻ y : ℝ, volume ((fun x : ℝ ↦ (x, y)) ⁻¹' (Prod.snd ⁻¹' Nv))) ≤ 0 := by
      simp_rw [hsec]
      rw [lintegral_indicator hNv_meas]
      exact (setLIntegral_measure_zero Nv (fun _ ↦ volume (univ : Set ℝ)) hNv_vol).le
    exact le_antisymm hle zero_le
  -- Characteristic-line integrand with clean measurable functions `c₀'` and `v'`
  let C' : ℝ → ℝ → ℝ := charShearSol V V.symm k n c₀'
  let dtφ : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ φ (p.1, s)) p.2
  let dxφ : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ φ (y, p.2)) p.1
  let H : ℝ × ℝ → ℝ := fun p ↦
    charShearSol V V.symm k n c₀ p.1 p.2 * dtφ p +
      v p.2 * charShearSol V V.symm k n c₀ p.1 p.2 * dxφ p -
      k * charShearSol V V.symm k n c₀ p.1 p.2 ^ n * φ p
  let H' : ℝ × ℝ → ℝ := fun p ↦
    C' p.1 p.2 * dtφ p + v' p.2 * C' p.1 p.2 * dxφ p - k * C' p.1 p.2 ^ n * φ p
  have hH_ae : ∀ᵐ p ∂volume, H p = H' p := by
    have h1 : ∀ᵐ p ∂(volume.prod volume), p ∉ {q : ℝ × ℝ | V.symm (V q.2 - q.1) ∈ N₀} :=
      ae_iff.2 (by simpa using hnull_2d)
    have h2 : ∀ᵐ p ∂(volume.prod volume), p ∉ {q : ℝ × ℝ | v q.2 ≠ v' q.2} :=
      ae_iff.2 (by simpa using hv_null_2d)
    rw [Measure.volume_eq_prod]
    filter_upwards [h1, h2] with p hp1 hp2
    have hce : c₀ (V.symm (V p.2 - p.1)) = c₀' (V.symm (V p.2 - p.1)) :=
      not_not.1 fun hne ↦ hp1 (hN₀_sub hne)
    have hve : v p.2 = v' p.2 := not_not.1 hp2
    have hCe : charShearSol V V.symm k n c₀ p.1 p.2 = C' p.1 p.2 := by
      by_cases hn1 : n = 1 <;> simp only [C', charShearSol_apply, hn1, ↓reduceIte, hce]
    simp only [H, H', hCe, hve]
  -- Continuity of partial derivatives of `φ`
  have hφ_diff : Differentiable ℝ φ := hφ_cd.differentiable one_ne_zero
  have hφ_fderiv_cont : Continuous (fderiv ℝ φ) := hφ_cd.continuous_fderiv one_ne_zero
  have hdt_eq : ∀ p : ℝ × ℝ, dtφ p = fderiv ℝ φ p (0, 1) := fun p ↦ by
    have ht : HasDerivAt (fun s : ℝ ↦ (p.1, s)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact ((hφ_diff p).hasFDerivAt.comp_hasDerivAt p.2 ht).deriv
  have hdx_eq : ∀ p : ℝ × ℝ, dxφ p = fderiv ℝ φ p (1, 0) := fun p ↦ by
    have hx : HasDerivAt (fun y : ℝ ↦ (y, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact ((hφ_diff p).hasFDerivAt.comp_hasDerivAt p.1 hx).deriv
  have hdt_cont : Continuous dtφ := by
    simpa only [funext hdt_eq] using hφ_fderiv_cont.clm_apply continuous_const
  have hdx_cont : Continuous dxφ := by
    simpa only [funext hdx_eq] using hφ_fderiv_cont.clm_apply continuous_const
  -- Positivity & smoothness along any characteristic parameter `ξ`
  have hbase_pos : ∀ (ξ t : ℝ), V.symm ξ ≤ t → t ≤ V.symm (ξ + L) → n ≠ 1 →
      0 < c₀' (V.symm ξ) ^ (-(n - 1)) + k * (n - 1) * (t - V.symm ξ) := by
    intro ξ t ht1 ht2 hnne
    have hx_mem : V t - ξ ∈ Icc 0 L := by
      have h1 : ξ ≤ V t := by simpa using V.monotone ht1
      have h2 : V t ≤ ξ + L := by simpa using V.monotone ht2
      exact ⟨sub_nonneg.2 h1, sub_le_iff_le_add'.2 h2⟩
    have hVinv_eq : V.symm (V t - (V t - ξ)) = V.symm ξ := by simp [sub_sub_cancel]
    have htT : t - V.symm ξ ≤ T := by
      rw [← hVinv_eq]
      exact hT (V t - ξ) hx_mem t
    have ht0 : 0 ≤ t - V.symm ξ := sub_nonneg.2 ht1
    have hc_pos : 0 < c₀' (V.symm ξ) := hcMin.trans_le (hc₀'_bounds _).1
    have hne' : NonExtinct T 1 k n cMin := hn.resolve_left hnne
    rcases hnne.lt_or_gt with hn_lt | hn_gt
    · have h1n : 0 < 1 - n := sub_pos.2 hn_lt
      have hnot : ¬ (1 < n) := not_lt.2 hn_lt.le
      rw [nonExtinct_iff, or_iff_right hnot] at hne'
      have hrpow : cMin ^ (1 - n) ≤ c₀' (V.symm ξ) ^ (1 - n) :=
        Real.rpow_le_rpow hcMin.le (hc₀'_bounds _).1 h1n.le
      have hkx : k * (1 - n) * (t - V.symm ξ) ≤ k * T * (1 - n) / 1 := by
        have hmul : k * (1 - n) * (t - V.symm ξ) ≤ k * (1 - n) * T :=
          mul_le_mul_of_nonneg_left htT (mul_nonneg hk h1n.le)
        linarith
      have hexp : -(n - 1) = 1 - n := by ring
      rw [hexp]
      have hrew : k * (n - 1) * (t - V.symm ξ) = -(k * (1 - n) * (t - V.symm ξ)) := by ring
      linarith
    · have hn1 : 0 < n - 1 := sub_pos.2 hn_gt
      have h1 : 0 < c₀' (V.symm ξ) ^ (-(n - 1)) := Real.rpow_pos_of_pos hc_pos _
      have h2 : 0 ≤ k * (n - 1) * (t - V.symm ξ) := by positivity
      linarith
  have hC'_meas : Measurable (fun p : ℝ × ℝ ↦ C' p.1 p.2) := by
    have hinv : Measurable (fun p : ℝ × ℝ ↦ V.symm (V p.2 - p.1)) :=
      (hVinv_cont.comp ((hV_cont.comp continuous_snd).sub continuous_fst)).measurable
    by_cases hn1 : n = 1
    · have heq : (fun p : ℝ × ℝ ↦ C' p.1 p.2) =
          fun p ↦ c₀' (V.symm (V p.2 - p.1)) *
            Real.exp (-k * (p.2 - V.symm (V p.2 - p.1))) := by
        ext p; simp [C', charShearSol_apply, hn1]
      rw [heq]
      exact (hc₀'_meas.comp hinv).mul
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_snd.sub hinv)))
    · have heq : (fun p : ℝ × ℝ ↦ C' p.1 p.2) =
          fun p ↦ (c₀' (V.symm (V p.2 - p.1)) ^ (-(n - 1)) +
            k * (n - 1) * (p.2 - V.symm (V p.2 - p.1))) ^ (-((n - 1)⁻¹)) := by
        ext p; simp [C', charShearSol_apply, hn1]
      rw [heq]
      exact (((hc₀'_meas.comp hinv).pow_const _).add
        (measurable_const.mul (measurable_snd.sub hinv))).pow_const _
  have hC'_pos_le : ∀ x ∈ Icc 0 L, ∀ t : ℝ, 0 < C' x t ∧ C' x t ≤ cMax := by
    intro x hx t
    let ξ : ℝ := V t - x
    have ht1 : V.symm ξ ≤ t := V.symm_apply_le.2 (by dsimp [ξ]; linarith [hx.1])
    have ht2 : t ≤ V.symm (ξ + L) := V.le_symm_apply.2 (by dsimp [ξ]; linarith [hx.2])
    have ht0 : 0 ≤ t - V.symm ξ := sub_nonneg.2 ht1
    have hcb := hc₀'_bounds (V.symm ξ)
    have hc_pos : 0 < c₀' (V.symm ξ) := hcMin.trans_le hcb.1
    by_cases hn1 : n = 1
    · have hexp_le : Real.exp (-k * (t - V.symm ξ)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith
      simp only [C', charShearSol_apply, hn1, ↓reduceIte]
      refine ⟨mul_pos hc_pos (Real.exp_pos _), ?_⟩
      exact (mul_le_mul_of_nonneg_right hcb.2 (Real.exp_pos _).le).trans
        (mul_le_of_le_one_right (hcMin.trans_le hcMinMax).le hexp_le)
    · simp only [C', charShearSol_apply, hn1, ↓reduceIte]
      have hV_id : V.symm (V t - x) = V.symm ξ := rfl
      rw [hV_id]
      have hbpos : 0 < c₀' (V.symm ξ) ^ (-(n - 1)) + k * (n - 1) * (t - V.symm ξ) :=
        hbase_pos ξ t ht1 ht2 hn1
      refine ⟨Real.rpow_pos_of_pos hbpos _, ?_⟩
      rcases lt_or_gt_of_ne hn1 with hn_lt | hn_gt
      · have h1n : 0 < 1 - n := sub_pos.2 hn_lt
        have hexp : -(n - 1) = 1 - n := by ring
        have hexp2 : -((n - 1)⁻¹) = (1 - n)⁻¹ := by field_simp [sub_ne_zero.2 hn1]; ring
        rw [hexp, hexp2]
        have hle : c₀' (V.symm ξ) ^ (1 - n) + k * (n - 1) * (t - V.symm ξ) ≤ cMax ^ (1 - n) := by
          have hkx : k * (n - 1) * (t - V.symm ξ) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hk
              (sub_neg.2 hn_lt).le) ht0
          have hpow : c₀' (V.symm ξ) ^ (1 - n) ≤ cMax ^ (1 - n) :=
            Real.rpow_le_rpow hc_pos.le hcb.2 h1n.le
          linarith
        have hbpos' : 0 < c₀' (V.symm ξ) ^ (1 - n) + k * (n - 1) * (t - V.symm ξ) := by
          simpa [hexp] using hbpos
        calc (c₀' (V.symm ξ) ^ (1 - n) + k * (n - 1) * (t - V.symm ξ)) ^ ((1 - n)⁻¹)
            ≤ (cMax ^ (1 - n)) ^ ((1 - n)⁻¹) :=
              Real.rpow_le_rpow hbpos'.le hle (inv_pos.2 h1n).le
          _ = cMax := by
              rw [← Real.rpow_mul (hcMin.trans_le hcMinMax).le, mul_inv_cancel₀ h1n.ne',
                Real.rpow_one]
      · have hn1' : 0 < n - 1 := sub_pos.2 hn_gt
        have hge :
            cMax ^ (-(n - 1)) ≤ c₀' (V.symm ξ) ^ (-(n - 1)) + k * (n - 1) * (t - V.symm ξ) := by
          have hkx : 0 ≤ k * (n - 1) * (t - V.symm ξ) := by positivity
          have hpow : cMax ^ (-(n - 1)) ≤ c₀' (V.symm ξ) ^ (-(n - 1)) :=
            Real.rpow_le_rpow_of_nonpos hc_pos hcb.2 (neg_nonpos.2 hn1'.le)
          linarith
        have hmax_pos : 0 < cMax ^ (-(n - 1)) :=
          Real.rpow_pos_of_pos (hcMin.trans_le hcMinMax) _
        calc (c₀' (V.symm ξ) ^ (-(n - 1)) + k * (n - 1) * (t - V.symm ξ)) ^ (-((n - 1)⁻¹))
            ≤ (cMax ^ (-(n - 1))) ^ (-((n - 1)⁻¹)) :=
              Real.rpow_le_rpow_of_nonpos hmax_pos hge (neg_nonpos.2 (inv_pos.2 hn1').le)
          _ = cMax := by
              rw [← Real.rpow_mul (hcMin.trans_le hcMinMax).le, neg_mul_neg,
                mul_inv_cancel₀ hn1'.ne', Real.rpow_one]
  have hC'_lower : ∃ cLow > 0, ∀ x ∈ Icc 0 L, ∀ t : ℝ, cLow ≤ C' x t := by
    by_cases hn1 : n = 1
    · refine ⟨cMin * Real.exp (-k * T), mul_pos hcMin (Real.exp_pos _), fun x hx t ↦ ?_⟩
      let ξ : ℝ := V t - x
      have hV_id : V.symm (V t - x) = V.symm ξ := rfl
      have htT : t - V.symm ξ ≤ T := by rw [← hV_id]; exact hT x hx t
      simp only [C', charShearSol_apply, hn1, ↓reduceIte, hV_id]
      exact mul_le_mul (hc₀'_bounds _).1 (Real.exp_le_exp.2 (by nlinarith))
        (Real.exp_pos _).le (hcMin.trans_le (hc₀'_bounds _).1).le
    · rcases lt_or_gt_of_ne hn1 with hn_lt | hn_gt
      · have h1n : 0 < 1 - n := sub_pos.2 hn_lt
        have hnot : ¬ (1 < n) := not_lt.2 hn_lt.le
        have hne' := hn.resolve_left hn1
        rw [nonExtinct_iff, or_iff_right hnot] at hne'
        have hden_pos : 0 < cMin ^ (1 - n) - k * T * (1 - n) := by
          have hdiv1 : k * T * (1 - n) / 1 = k * T * (1 - n) := div_one _
          linarith
        refine ⟨(cMin ^ (1 - n) - k * T * (1 - n)) ^ ((1 - n)⁻¹),
          Real.rpow_pos_of_pos hden_pos _, fun x hx t ↦ ?_⟩
        let ξ : ℝ := V t - x
        have hV_id : V.symm (V t - x) = V.symm ξ := rfl
        have htT : t - V.symm ξ ≤ T := by rw [← hV_id]; exact hT x hx t
        simp only [C', charShearSol_apply, hn1, ↓reduceIte, hV_id]
        have hexp : -(n - 1) = 1 - n := by ring
        have hexp2 : -((n - 1)⁻¹) = (1 - n)⁻¹ := by field_simp [sub_ne_zero.2 hn1]; ring
        rw [hexp, hexp2]
        have hrpow : cMin ^ (1 - n) ≤ c₀' (V.symm ξ) ^ (1 - n) :=
          Real.rpow_le_rpow hcMin.le (hc₀'_bounds _).1 h1n.le
        have hkx : -k * T * (1 - n) ≤ k * (n - 1) * (t - V.symm ξ) := by
          have hmul : k * (1 - n) * (t - V.symm ξ) ≤ k * T * (1 - n) := by
            have hle_m := mul_le_mul_of_nonneg_left htT (mul_nonneg hk h1n.le)
            linarith
          linarith
        exact Real.rpow_le_rpow hden_pos.le (by linarith) (inv_pos.2 h1n).le
      · have hn1' : 0 < n - 1 := sub_pos.2 hn_gt
        have hT0 : 0 ≤ T := by simpa using hT 0 ⟨le_rfl, hL.le⟩ 0
        have hden_pos : 0 < cMin ^ (-(n - 1)) + k * (n - 1) * T := by
          have h1 : 0 < cMin ^ (-(n - 1)) := Real.rpow_pos_of_pos hcMin _
          have h2 : 0 ≤ k * (n - 1) * T := by positivity
          linarith
        refine ⟨(cMin ^ (-(n - 1)) + k * (n - 1) * T) ^ (-((n - 1)⁻¹)),
          Real.rpow_pos_of_pos hden_pos _, fun x hx t ↦ ?_⟩
        let ξ : ℝ := V t - x
        have hV_id : V.symm (V t - x) = V.symm ξ := rfl
        have htT : t - V.symm ξ ≤ T := by rw [← hV_id]; exact hT x hx t
        have ht1 : V.symm ξ ≤ t := V.symm_apply_le.2 (by dsimp [ξ]; linarith [hx.1])
        have ht2 : t ≤ V.symm (ξ + L) := V.le_symm_apply.2 (by dsimp [ξ]; linarith [hx.2])
        have hbpos := hbase_pos ξ t ht1 ht2 hn1
        simp only [C', charShearSol_apply, hn1, ↓reduceIte, hV_id]
        have hrpow : c₀' (V.symm ξ) ^ (-(n - 1)) ≤ cMin ^ (-(n - 1)) :=
          Real.rpow_le_rpow_of_nonpos hcMin (hc₀'_bounds _).1 (neg_nonpos.2 hn1'.le)
        have hkx : k * (n - 1) * (t - V.symm ξ) ≤ k * (n - 1) * T :=
          mul_le_mul_of_nonneg_left htT (mul_nonneg hk hn1'.le)
        exact Real.rpow_le_rpow_of_nonpos hbpos (by linarith) (neg_nonpos.2 (inv_pos.2 hn1').le)
  obtain ⟨cLow, hcLow_pos, hcLow_le⟩ := hC'_lower
  have hCn_bound : ∃ MC : ℝ, 0 ≤ MC ∧ ∀ x ∈ Icc 0 L, ∀ t : ℝ, |C' x t ^ n| ≤ MC := by
    refine ⟨max (cMax ^ n) (cLow ^ n),
      le_max_of_le_left (Real.rpow_nonneg (hcMin.trans_le hcMinMax).le _), fun x hx t ↦ ?_⟩
    have hlo := hcLow_le x hx t
    have hhi := (hC'_pos_le x hx t).2
    have hpos_pow : 0 ≤ C' x t ^ n := Real.rpow_nonneg (hcLow_pos.trans_le hlo).le _
    rw [abs_of_nonneg hpos_pow]
    rcases le_total 0 n with hn0 | hn0
    · exact (Real.rpow_le_rpow (hcLow_pos.trans_le hlo).le hhi hn0).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hcLow_pos hlo hn0).trans (le_max_right _ _)
  obtain ⟨MC, _, hMC⟩ := hCn_bound
  have hbox_comp : IsCompact (Icc 0 L ×ˢ Icc A B) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨Mφ, hMφ⟩ := (hbox_comp.image hφ_cd.continuous).isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨Mdt, hMdt⟩ := (hbox_comp.image hdt_cont).isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨Mdx, hMdx⟩ := (hbox_comp.image hdx_cont).isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max cMax 0 * max Mdt 0 + max |vMin| |vMax| * max cMax 0 * max Mdx 0 +
    k * MC * max Mφ 0
  have hH'_bound : ∀ p ∈ Icc 0 L ×ˢ Icc A B, ‖H' p‖ ≤ M := by
    intro ⟨x, t⟩ ⟨hx, ht⟩
    have h1 : |C' x t| ≤ max cMax 0 := by
      rw [abs_of_pos (hC'_pos_le x hx t).1]
      exact (hC'_pos_le x hx t).2.trans (le_max_left _ _)
    have h2 : |v' t| ≤ max |vMin| |vMax| := by
      rw [abs_le]
      have hb := hv'_bounds t
      exact ⟨(neg_le_neg (le_max_left |vMin| |vMax|)).trans ((neg_abs_le vMin).trans hb.1),
        hb.2.trans ((le_abs_self vMax).trans (le_max_right |vMin| |vMax|))⟩
    have hφ_le : |φ (x, t)| ≤ max Mφ 0 := by
      have hm := hMφ ⟨(x, t), ⟨hx, ht⟩, rfl⟩
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hm
      exact hm.trans (le_max_left _ _)
    have hdt_le : |dtφ (x, t)| ≤ max Mdt 0 := by
      have hm := hMdt ⟨(x, t), ⟨hx, ht⟩, rfl⟩
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hm
      exact hm.trans (le_max_left _ _)
    have hdx_le : |dxφ (x, t)| ≤ max Mdx 0 := by
      have hm := hMdx ⟨(x, t), ⟨hx, ht⟩, rfl⟩
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hm
      exact hm.trans (le_max_left _ _)
    have hCn_le : |C' x t ^ n| ≤ MC := hMC x hx t
    rw [Real.norm_eq_abs]
    dsimp only [H']
    calc |C' x t * dtφ (x, t) + v' t * C' x t * dxφ (x, t) - k * C' x t ^ n * φ (x, t)|
        ≤ |C' x t * dtφ (x, t) + v' t * C' x t * dxφ (x, t)| + |k * C' x t ^ n * φ (x, t)| :=
          abs_sub _ _
      _ ≤ |C' x t * dtφ (x, t)| + |v' t * C' x t * dxφ (x, t)| +
            |k * C' x t ^ n * φ (x, t)| := by
          gcongr; exact abs_add_le _ _
      _ = |C' x t| * |dtφ (x, t)| + |v' t| * |C' x t| * |dxφ (x, t)| +
            |k| * |C' x t ^ n| * |φ (x, t)| := by
          simp only [abs_mul]
      _ ≤ max cMax 0 * max Mdt 0 + max |vMin| |vMax| * max cMax 0 * max Mdx 0 +
            k * MC * max Mφ 0 := by
          rw [abs_of_nonneg hk]
          gcongr
  have hH'_meas : Measurable H' := by
    refine ((hC'_meas.mul hdt_cont.measurable).add
      (((hv'_meas.comp measurable_snd).mul hC'_meas).mul hdx_cont.measurable)).sub
      ((measurable_const.mul (hC'_meas.pow_const n)).mul hφ_cd.continuous.measurable)
  have hbox_meas : MeasurableSet (Icc 0 L ×ˢ Icc A B) := measurableSet_Icc.prod measurableSet_Icc
  have hbox_fin : volume (Icc 0 L ×ˢ Icc A B) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne
  have hH'_int : IntegrableOn H' (Icc 0 L ×ˢ Icc A B) volume :=
    IntegrableOn.of_bound hbox_fin.lt_top hH'_meas.aestronglyMeasurable M
      (ae_restrict_of_forall_mem hbox_meas hH'_bound)
  have hred : ∫ p in Icc 0 L ×ˢ (univ : Set ℝ), H p = ∫ p in Icc 0 L ×ˢ Icc A B, H' p := by
    have h1 : ∫ p in Icc 0 L ×ˢ (univ : Set ℝ), H p =
        ∫ p in Icc 0 L ×ˢ (univ : Set ℝ), H' p :=
      setIntegral_congr_ae (measurableSet_Icc.prod MeasurableSet.univ)
        (hH_ae.mono fun p hp _ ↦ hp)
    rw [h1, ← integral_indicator (measurableSet_Icc.prod MeasurableSet.univ),
      ← integral_indicator hbox_meas]
    congr 1
    ext ⟨x, t⟩
    by_cases hx : x ∈ Icc 0 L
    · have hmem1 : (x, t) ∈ Icc 0 L ×ˢ (univ : Set ℝ) := ⟨hx, mem_univ _⟩
      by_cases ht : t ∈ Icc A B
      · have hmem2 : (x, t) ∈ Icc 0 L ×ˢ Icc A B := ⟨hx, ht⟩
        rw [indicator_of_mem hmem1, indicator_of_mem hmem2]
      · have hnot2 : (x, t) ∉ Icc 0 L ×ˢ Icc A B := fun h ↦ ht h.2
        have hz := hφ_zero_outside (x, t) ht
        rw [indicator_of_mem hmem1, indicator_of_notMem hnot2]
        simp [H', dtφ, dxφ, hz.1, hz.2.1, hz.2.2]
    · have hnot1 : (x, t) ∉ Icc 0 L ×ˢ (univ : Set ℝ) := fun h ↦ hx h.1
      have hnot2 : (x, t) ∉ Icc 0 L ×ˢ Icc A B := fun h ↦ hx h.1
      rw [indicator_of_notMem hnot1, indicator_of_notMem hnot2]
  let ξ₀ : ℝ := V A - L
  let ξ₁ : ℝ := V B
  have hξ₀₁ : ξ₀ < ξ₁ := by
    have hVAB : V A < V B := V.strictMono hAB
    dsimp [ξ₀, ξ₁]
    linarith
  let G : ℝ → ℝ → ℝ := fun ξ t ↦ if V t - ξ ∈ Icc 0 L then H' (V t - ξ, t) else 0
  have hG_meas : Measurable (Function.uncurry G) := by
    have hmap : Measurable (fun q : ℝ × ℝ ↦ (V q.2 - q.1, q.2)) :=
      (((hV_cont.comp continuous_snd).sub continuous_fst).prodMk continuous_snd).measurable
    have hmem : MeasurableSet {q : ℝ × ℝ | V q.2 - q.1 ∈ Icc 0 L} :=
      measurableSet_Icc.preimage ((hV_cont.comp continuous_snd).sub continuous_fst).measurable
    exact Measurable.ite hmem (hH'_meas.comp hmap) measurable_const
  have hG_int : IntegrableOn (Function.uncurry G) (uIoc ξ₀ ξ₁ ×ˢ uIoc A B) volume := by
    rw [uIoc_of_le hξ₀₁.le, uIoc_of_le hAB.le]
    have hfin : volume (Ioc ξ₀ ξ₁ ×ˢ Ioc A B) ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne
    refine IntegrableOn.of_bound hfin.lt_top hG_meas.aestronglyMeasurable (max M 0) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with ⟨ξ, t⟩ hmem
    dsimp only [Function.uncurry, G]
    split_ifs with hxt
    · exact (hH'_bound (V t - ξ, t) ⟨hxt, Ioc_subset_Icc_self hmem.2⟩).trans (le_max_left _ _)
    · simp
  have hway1 : ∫ p in Icc 0 L ×ˢ Icc A B, H' p = ∫ t in A..B, ∫ ξ in ξ₀..ξ₁, G ξ t := by
    have hprod_eq : ∫ p in Icc 0 L ×ˢ Icc A B, H' p =
        ∫ t in A..B, ∫ x in (0 : ℝ)..L, H' (x, t) := by
      have hH'_prod : IntegrableOn H' (Icc 0 L ×ˢ Icc A B) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        exact hH'_int
      have hswap_int : IntegrableOn (fun z : ℝ × ℝ ↦ H' z.swap) (Icc A B ×ˢ Icc 0 L)
          (volume.prod volume) := hH'_prod.swap
      have hset : ∫ p in Icc 0 L ×ˢ Icc A B, H' p =
          ∫ t in Icc A B, ∫ x in Icc 0 L, H' (x, t) := by
        rw [Measure.volume_eq_prod, ← setIntegral_prod_swap (Icc 0 L) (Icc A B) H']
        exact setIntegral_prod (fun z : ℝ × ℝ ↦ H' z.swap) hswap_int
      rw [hset, intervalIntegral.integral_of_le hAB.le, ← integral_Icc_eq_integral_Ioc]
      refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
      rw [intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc]
    rw [hprod_eq]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht' : t ∈ Icc A B := by rwa [uIcc_of_le hAB.le] at ht
    have hV_sub_range : Icc (V t - L) (V t) ⊆ Icc ξ₀ ξ₁ :=
      Icc_subset_Icc (by dsimp [ξ₀]; linarith [V.monotone ht'.1])
        (by dsimp [ξ₁]; exact V.monotone ht'.2)
    have hξ_eq : ∫ ξ in ξ₀..ξ₁, G ξ t = ∫ ξ in (V t - L)..(V t), H' (V t - ξ, t) := by
      have hVtL : V t - L ≤ V t := by linarith [hL]
      rw [intervalIntegral.integral_of_le hξ₀₁.le, intervalIntegral.integral_of_le hVtL,
        ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
        ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
      congr 1
      ext ξ
      by_cases hξ_sub : ξ ∈ Icc (V t - L) (V t)
      · have hξ_big : ξ ∈ Icc ξ₀ ξ₁ := hV_sub_range hξ_sub
        have hVtξ : V t - ξ ∈ Icc 0 L := ⟨by linarith [hξ_sub.2], by linarith [hξ_sub.1]⟩
        rw [indicator_of_mem hξ_big, indicator_of_mem hξ_sub]
        dsimp only [G]
        simp only [hVtξ, ↓reduceIte]
      · have hnot : V t - ξ ∉ Icc 0 L := fun ⟨h1, h2⟩ ↦
          hξ_sub ⟨by linarith, by linarith⟩
        rw [indicator_of_notMem hξ_sub]
        by_cases hξ_big : ξ ∈ Icc ξ₀ ξ₁
        · rw [indicator_of_mem hξ_big]
          dsimp only [G]
          simp only [hnot, ↓reduceIte]
        · rw [indicator_of_notMem hξ_big]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun x ↦ H' (x, t)) (V t) (a := V t - L) (b := V t)
    simp only [sub_self, sub_sub_cancel] at hcomp
    rw [hξ_eq, hcomp]
  have hway2_zero : ∀ ξ ∈ Ioo ξ₀ ξ₁, ∫ t in A..B, G ξ t = 0 := by
    intro ξ _
    let t₀ : ℝ := max A (V.symm ξ)
    let t₁ : ℝ := min B (V.symm (ξ + L))
    rcases le_or_gt t₁ t₀ with ht10 | ht01
    · rw [intervalIntegral.integral_of_le hAB.le]
      refine integral_eq_zero_of_ae ?_
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [volume.ae_ne t₀] with t htne ht_mem
      dsimp only [G]
      split_ifs with hxt
      · have hlo : V.symm ξ ≤ t := V.symm_apply_le.2 (by linarith [hxt.1])
        have hhi : t ≤ V.symm (ξ + L) := V.le_symm_apply.2 (by linarith [hxt.2])
        have hle0 : t₀ ≤ t := max_le ht_mem.1.le hlo
        have hle1 : t ≤ t₁ := le_min ht_mem.2 hhi
        exact False.elim (htne (le_antisymm (hle1.trans ht10) hle0))
      · rfl
    · have ht_red : ∫ t in A..B, G ξ t = ∫ t in t₀..t₁, H' (V t - ξ, t) := by
        rw [intervalIntegral.integral_of_le hAB.le, intervalIntegral.integral_of_le ht01.le,
          ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae ?_
        filter_upwards [volume.ae_ne t₀] with t htne
        by_cases ht01_mem : t ∈ Ioc t₀ t₁
        · have htA : A < t := (le_max_left A (V.symm ξ)).trans_lt ht01_mem.1
          have htB : t ≤ B := ht01_mem.2.trans (min_le_left B _)
          have hlo : V.symm ξ ≤ t := (le_max_right A (V.symm ξ)).trans ht01_mem.1.le
          have hhi : t ≤ V.symm (ξ + L) := ht01_mem.2.trans (min_le_right B _)
          have hVtξ : V t - ξ ∈ Icc 0 L :=
            ⟨sub_nonneg.2 (V.symm_apply_le.1 hlo), sub_le_iff_le_add'.2 (V.le_symm_apply.1 hhi)⟩
          have htAB_mem : t ∈ Ioc A B := ⟨htA, htB⟩
          rw [indicator_of_mem htAB_mem, indicator_of_mem ht01_mem]
          dsimp only [G]
          simp only [hVtξ, ↓reduceIte]
        · have ht_zero : (Ioc A B).indicator (G ξ) t = 0 := by
            by_cases htAB : t ∈ Ioc A B
            · rw [indicator_of_mem htAB]
              dsimp only [G]
              split_ifs with hxt
              · exfalso
                have hlo : V.symm ξ ≤ t := V.symm_apply_le.2 (by linarith [hxt.1])
                have hhi : t ≤ V.symm (ξ + L) := V.le_symm_apply.2 (by linarith [hxt.2])
                have h0 : t₀ ≤ t := max_le htAB.1.le hlo
                have h1 : t ≤ t₁ := le_min htAB.2 hhi
                exact ht01_mem ⟨lt_of_le_of_ne h0 htne.symm, h1⟩
              · rfl
            · rw [indicator_of_notMem htAB]
          rw [indicator_of_notMem ht01_mem, ht_zero]
      rw [ht_red]
      let z : ℝ → ℝ := fun t ↦ C' (V t - ξ) t
      let z' : ℝ → ℝ := fun t ↦ -k * z t ^ n
      let g : ℝ → ℝ := fun t ↦ φ (V t - ξ, t)
      let g' : ℝ → ℝ := fun t ↦ v' t * dxφ (V t - ξ, t) + dtφ (V t - ξ, t)
      have hz_formula : ∀ t : ℝ, z t = if n = 1 then
          c₀' (V.symm ξ) * Real.exp (-k * (t - V.symm ξ)) else
          (c₀' (V.symm ξ) ^ (-(n - 1)) +
            k * (n - 1) * (t - V.symm ξ)) ^ (-((n - 1)⁻¹)) := by
        intro t
        simp [z, C', charShearSol_apply, sub_sub_cancel]
      have hz_deriv : ∀ t ∈ Icc t₀ t₁, HasDerivAt z (z' t) t := by
        intro t ht
        have hlo : V.symm ξ ≤ t := (le_max_right A (V.symm ξ)).trans ht.1
        have hhi : t ≤ V.symm (ξ + L) := ht.2.trans (min_le_right B _)
        by_cases hn1 : n = 1
        · have heq : z = fun s ↦ c₀' (V.symm ξ) * Real.exp (-k * (s - V.symm ξ)) := by
            ext s
            simp [hz_formula s, hn1]
          have hlin : HasDerivAt (fun s ↦ -k * (s - V.symm ξ)) (-k) t := by
            simpa using ((hasDerivAt_id t).sub_const (V.symm ξ)).const_mul (-k)
          have hfull : HasDerivAt z
              (c₀' (V.symm ξ) * (Real.exp (-k * (t - V.symm ξ)) * (-k))) t := by
            rw [heq]
            exact ((Real.hasDerivAt_exp _).comp t hlin).const_mul _
          refine hfull.congr_deriv ?_
          have hzt : z t = c₀' (V.symm ξ) * Real.exp (-k * (t - V.symm ξ)) := by
            simp [hz_formula t, hn1]
          simp [z', hn1, hzt]
          ring
        · have heq : z = fun s ↦
              (c₀' (V.symm ξ) ^ (-(n - 1)) +
                k * (n - 1) * (s - V.symm ξ)) ^ (-((n - 1)⁻¹)) := by
            ext s
            simp [hz_formula s, hn1]
          have hbpos : 0 < c₀' (V.symm ξ) ^ (-(n - 1)) + k * (n - 1) * (t - V.symm ξ) :=
            hbase_pos ξ t hlo hhi hn1
          have hlin : HasDerivAt
              (fun s ↦ c₀' (V.symm ξ) ^ (-(n - 1)) + k * (n - 1) * (s - V.symm ξ))
              (k * (n - 1)) t := by
            simpa using (((hasDerivAt_id t).sub_const (V.symm ξ)).const_mul
              (k * (n - 1))).const_add (c₀' (V.symm ξ) ^ (-(n - 1)))
          have hfull : HasDerivAt z
              (-((n - 1)⁻¹) * (c₀' (V.symm ξ) ^ (-(n - 1)) + k * (n - 1) * (t - V.symm ξ)) ^
                (-((n - 1)⁻¹) - 1) * (k * (n - 1))) t := by
            rw [heq]
            exact (Real.hasDerivAt_rpow_const (p := -((n - 1)⁻¹))
              (Or.inl hbpos.ne')).comp t hlin
          refine hfull.congr_deriv ?_
          have hne1 : n - 1 ≠ 0 := sub_ne_zero.2 hn1
          have hexp1 : -((n - 1)⁻¹) - 1 = (-((n - 1)⁻¹)) * n := by
            field_simp [hne1]
            ring
          have hzt : z t =
              (c₀' (V.symm ξ) ^ (-(n - 1)) +
                k * (n - 1) * (t - V.symm ξ)) ^ (-((n - 1)⁻¹)) := by
            simp [hz_formula t, hn1]
          have hrpow : (c₀' (V.symm ξ) ^ (-(n - 1)) + k * (n - 1) * (t - V.symm ξ)) ^
              (-((n - 1)⁻¹) - 1) = z t ^ n := by
            rw [hexp1, Real.rpow_mul hbpos.le, hzt]
          have hcancel : -((n - 1)⁻¹) * (k * (n - 1)) = -k := by
            field_simp [hne1]
          rw [hrpow]
          dsimp only [z']
          calc -((n - 1)⁻¹) * z t ^ n * (k * (n - 1))
              = (-((n - 1)⁻¹) * (k * (n - 1))) * z t ^ n := by ring
            _ = -k * z t ^ n := by rw [hcancel]
      have hz_cont : ContinuousOn z (uIcc t₀ t₁) := by
        rw [uIcc_of_le ht01.le]
        exact fun t ht ↦ (hz_deriv t ht).continuousAt.continuousWithinAt
      have hz'_cont : ContinuousOn z' (uIcc t₀ t₁) := by
        rw [uIcc_of_le ht01.le]
        intro t ht
        have hlo : V.symm ξ ≤ t := (le_max_right A (V.symm ξ)).trans ht.1
        have hhi : t ≤ V.symm (ξ + L) := ht.2.trans (min_le_right B _)
        have hzt_pos : 0 < z t := by
          have hx_mem : V t - ξ ∈ Icc 0 L :=
            ⟨sub_nonneg.2 (V.symm_apply_le.1 hlo), sub_le_iff_le_add'.2 (V.le_symm_apply.1 hhi)⟩
          exact (hC'_pos_le (V t - ξ) hx_mem t).1
        have hz_cat := (hz_deriv t ht).continuousAt
        have hpow_cat : ContinuousAt (fun s ↦ z s ^ n) t :=
          hz_cat.rpow_const (Or.inl hzt_pos.ne')
        exact (continuousAt_const.mul hpow_cat).continuousWithinAt
      have hz_ac : AbsolutelyContinuousOnInterval z t₀ t₁ :=
        hz_cont.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable countable_empty
          (fun t ht ↦ hz_deriv t (by
            simpa [min_eq_left ht01.le, max_eq_right ht01.le] using Ioo_subset_Icc_self ht.1))
          (hz'_cont.intervalIntegrable)
      let γ : ℝ → ℝ × ℝ := fun t ↦ (V t - ξ, t)
      have hγ_lip : ∃ Kγ : ℝ≥0, LipschitzWith Kγ γ := by
        let KV : ℝ≥0 := ⟨max vMax 0, le_max_right _ _⟩
        have hKV : LipschitzWith KV V := hlipV
        refine ⟨KV + 1, LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_⟩
        dsimp only [γ]
        rw [Prod.dist_eq, NNReal.coe_add, NNReal.coe_one, max_le_iff]
        constructor
        · have h1 := hKV.dist_le_mul t₁ t₂
          have hsub : dist (V t₁ - ξ) (V t₂ - ξ) = dist (V t₁) (V t₂) := by
            simp [Real.dist_eq]
          rw [hsub]
          linarith [dist_nonneg (x := t₁) (y := t₂)]
        · exact le_mul_of_one_le_left dist_nonneg (by linarith [KV.coe_nonneg])
      have hg_ac : AbsolutelyContinuousOnInterval g t₀ t₁ := by
        obtain ⟨Kγ, hKγ⟩ := hγ_lip
        have hγ_ac : AbsolutelyContinuousOnInterval γ t₀ t₁ :=
          (hKγ.lipschitzOnWith.mono (subset_univ _)).absolutelyContinuousOnInterval
        exact hγ_ac.comp_of_contDiffAt fun _ _ ↦ hφ_cd.contDiffAt
      have hg_deriv : ∀ᵐ t, t ∈ uIoc t₀ t₁ → HasDerivAt g (g' t) t := by
        filter_upwards [hV_deriv'] with t hVt _
        have hγd : HasDerivAt γ (v' t, 1) t := (hVt.sub_const ξ).prodMk (hasDerivAt_id t)
        have hcomp : HasDerivAt g (fderiv ℝ φ (γ t) (v' t, 1)) t :=
          (hφ_diff (γ t)).hasFDerivAt.comp_hasDerivAt t hγd
        refine hcomp.congr_deriv ?_
        have hvec : (v' t, (1 : ℝ)) = v' t • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp
        rw [hvec, map_add, map_smul, smul_eq_mul, ← hdx_eq (γ t), ← hdt_eq (γ t)]
      have hz_ae_deriv : ∀ᵐ t, t ∈ uIoc t₀ t₁ → HasDerivAt z (z' t) t :=
        Filter.Eventually.of_forall fun t ht ↦ hz_deriv t (by
          simpa [uIcc_of_le ht01.le] using uIoc_subset_uIcc ht)
      have hibp := hz_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hg_ac hz_ae_deriv hg_deriv
      have hg_t0 : g t₀ = 0 := by
        dsimp only [g, t₀]
        rcases le_total A (V.symm ξ) with hmax | hmax
        · rw [max_eq_right hmax, V.apply_symm_apply, sub_self]
          exact hφ0 (V.symm ξ)
        · rw [max_eq_left hmax]
          exact hφ_out _ A (fun h ↦ by dsimp [A] at h; linarith [h.1, le_max_right R 0])
      have hg_t1 : g t₁ = 0 := by
        dsimp only [g, t₁]
        rcases le_total B (V.symm (ξ + L)) with hmin | hmin
        · rw [min_eq_left hmin]
          exact hφ_out _ B (fun h ↦ by dsimp [B] at h; linarith [h.2, le_max_right R 0])
        · rw [min_eq_right hmin, V.apply_symm_apply, add_sub_cancel_left]
          exact hφL (V.symm (ξ + L))
      rw [hg_t0, hg_t1, mul_zero, mul_zero, sub_self, zero_sub] at hibp
      have hint1 : IntervalIntegrable (fun t ↦ z t * dtφ (V t - ξ, t)) volume t₀ t₁ := by
        have hc : ContinuousOn (fun t ↦ z t * dtφ (V t - ξ, t)) (uIcc t₀ t₁) :=
          hz_cont.mul
            ((hdt_cont.comp ((hV_cont.sub continuous_const).prodMk continuous_id)).continuousOn)
        exact hc.intervalIntegrable
      have hint2 : IntervalIntegrable (fun t ↦ v' t * z t * dxφ (V t - ξ, t)) volume t₀ t₁ := by
        have hv'_int : IntervalIntegrable v' volume t₀ t₁ := by
          rw [intervalIntegrable_iff]
          have hfin : volume (uIoc t₀ t₁) < ⊤ := measure_Ioc_lt_top
          refine IntegrableOn.of_bound hfin hv'_meas.aestronglyMeasurable
            (max |vMin| |vMax|) ?_
          filter_upwards with t
          rw [Real.norm_eq_abs, abs_le]
          have hb := hv'_bounds t
          exact ⟨(neg_le_neg (le_max_left |vMin| |vMax|)).trans ((neg_abs_le vMin).trans hb.1),
            hb.2.trans ((le_abs_self vMax).trans (le_max_right |vMin| |vMax|))⟩
        have hcont_zdx : ContinuousOn (fun t ↦ z t * dxφ (V t - ξ, t)) (uIcc t₀ t₁) :=
          hz_cont.mul ((hdx_cont.comp ((hV_cont.sub continuous_const).prodMk
            continuous_id)).continuousOn)
        have heq : (fun t ↦ v' t * z t * dxφ (V t - ξ, t)) =
            fun t ↦ (z t * dxφ (V t - ξ, t)) * v' t := by
          ext t; ring
        rw [heq]
        exact hv'_int.continuousOn_mul hcont_zdx
      have hint3 : IntervalIntegrable (fun t ↦ k * z t ^ n * φ (V t - ξ, t)) volume t₀ t₁ := by
        have hc : ContinuousOn (fun t ↦ k * z t ^ n * φ (V t - ξ, t)) (uIcc t₀ t₁) :=
          (hz'_cont.neg.congr fun t _ ↦ by dsimp only [z']; simp).mul
            ((hφ_cd.continuous.comp ((hV_cont.sub continuous_const).prodMk
              continuous_id)).continuousOn)
        exact hc.intervalIntegrable
      have hsub_ibp : (∫ t in t₀..t₁, z t * g' t) - (∫ t in t₀..t₁, k * z t ^ n * g t) = 0 := by
        have hneg_rhs : -∫ t in t₀..t₁, z' t * g t = ∫ t in t₀..t₁, k * z t ^ n * g t := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          dsimp only [z']
          ring
        linarith [hibp, hneg_rhs]
      have hsplit_lhs : ∫ t in t₀..t₁, z t * g' t =
          (∫ t in t₀..t₁, z t * dtφ (V t - ξ, t)) +
            ∫ t in t₀..t₁, v' t * z t * dxφ (V t - ξ, t) := by
        rw [← intervalIntegral.integral_add hint1 hint2]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        dsimp only [g']
        ring
      have hfinal_int : ∫ t in t₀..t₁, H' (V t - ξ, t) =
          ((∫ t in t₀..t₁, z t * dtφ (V t - ξ, t)) +
            ∫ t in t₀..t₁, v' t * z t * dxφ (V t - ξ, t)) -
            ∫ t in t₀..t₁, k * z t ^ n * g t := by
        rw [← intervalIntegral.integral_add hint1 hint2,
          ← intervalIntegral.integral_sub (hint1.add hint2) hint3]
      linarith [hfinal_int, hsplit_lhs, hsub_ibp]
  rw [hred, hway1, ← intervalIntegral_intervalIntegral_swap hG_int]
  have hzero_outer : ∫ ξ in ξ₀..ξ₁, ∫ t in A..B, G ξ t = ∫ _ in ξ₀..ξ₁, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [volume.ae_ne ξ₀, volume.ae_ne ξ₁] with ξ hξ0 hξ1 hξ_mem
    have hξ_Icc : ξ ∈ Icc ξ₀ ξ₁ := Ioc_subset_Icc_self (by rwa [← uIoc_of_le hξ₀₁.le])
    exact hway2_zero ξ ⟨lt_of_le_of_ne hξ_Icc.1 hξ0.symm, lt_of_le_of_ne hξ_Icc.2 hξ1⟩
  simpa using hzero_outer

end WeakCharacteristicIdentity

end Papers.arxiv_2308_04804.PlugFlowReactor
