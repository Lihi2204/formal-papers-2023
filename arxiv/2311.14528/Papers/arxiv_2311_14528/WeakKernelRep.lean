module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Colombo, Gianluca Crippa, Elio
   Marconi, Laura V. Spinolo, "An overview on the local limit of non-local conservation laws,
   and a new proof of a compactness estimate", arXiv:2311.14528,
   https://arxiv.org/abs/2311.14528. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_14528.KernelBounds

import Papers.arxiv_2311_14528.SmoothTruncKernel
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Lipschitz Kernel-Convolution Representative for Weak Solutions (`arXiv:2311.14528`)

This module proves that for any distributional weak solution `u` of `\eqref{e:nlc}` on
`[0, ∞) × ℝ` and any finite time horizon `T > 0`, the nonlocal convolution
`(t, x) ↦ nonlocalConv ε η (u t) x` admits a globally Lipschitz continuous representative `wTilde`
on `[0, T] × ℝ` (`wTilde ∈ W^{1,∞}`, Section 3.1 of `JEDP20.tex`):

* `exists_lipschitz_rep_of_weakSolution`: constructs `wTilde` via truncated mollified kernels
  `smoothTruncKernel`, uniform `L¹` derivative bounds, weak time derivatives via
  `TauCeti.HasWeakLineDerivOn`, and McShane/Lipschitz extension from a full-measure slice set
  `S_good ⊆ (0, T)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_14528

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

section WeakKernelRep

/-- **Lipschitz kernel-convolution representative**: for any weak solution `u` of `\eqref{e:nlc}`
and any finite time horizon `T > 0`, `(t, x) ↦ nonlocalConv ε η (u t) x` admits a globally
jointly Lipschitz representative `wTilde` on `ℝ × ℝ` agreeing with `nonlocalConv ε η (u t)` for
a.e. `t ∈ (0, T)`. -/
theorem exists_lipschitz_rep_of_weakSolution {ε : ℝ} (hε : 0 < ε)
    {V : ℝ → ℝ} {K_V : NNReal} (hV_lip : LipschitzWith K_V V)
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {u₀ : ℝ → ℝ} (_hu₀_meas : AEStronglyMeasurable u₀ volume)
    {u : ℝ → ℝ → ℝ} (hu : IsWeakNonlocalLwrSolution ε V η u₀ u)
    {T : ℝ} (hT : 0 < T) :
    ∃ M : ℝ, ∃ wTilde : ℝ → ℝ → ℝ,
      0 ≤ M ∧
      (∀ᵐ p ∂(volume.restrict (Icc (0 : ℝ) T ×ˢ univ)), |u p.1 p.2| ≤ M) ∧
      (∀ t₁ t₂ x₁ x₂ : ℝ,
        |wTilde t₁ x₁ - wTilde t₂ x₂| ≤
          (2 * M * kernelBound η / ε) * |x₁ - x₂| +
          ((|V 0| + (K_V : ℝ) * M) * M * (2 * kernelBound η / ε)) * |t₁ - t₂|) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
        ∀ x : ℝ, wTilde t x = nonlocalConv ε η (u t) x) := by
  let T₁ : ℝ := T + 1
  have hT₁_pos : 0 < T₁ := by positivity
  obtain ⟨M_T, hM_T⟩ := hu.bounded_on hT₁_pos
  let M : ℝ := max M_T 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  let uMk : ℝ × ℝ → ℝ := hu.aestronglyMeasurable.mk (uncurry u)
  let uClamped : ℝ × ℝ → ℝ := fun p ↦ max (-M) (min M (uMk p))
  have huCl_meas : Measurable uClamped :=
    measurable_const.max
      (measurable_const.min hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable)
  have huCl_bd : ∀ p : ℝ × ℝ, |uClamped p| ≤ M := fun p ↦ by
    dsimp [uClamped]; rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hsub_T : Icc (0 : ℝ) T ×ˢ (univ : Set ℝ) ⊆ Icc (0 : ℝ) T₁ ×ˢ univ :=
    prod_mono (Icc_subset_Icc_right (by dsimp [T₁]; linarith)) Subset.rfl
  have hsub_T1 : Icc (0 : ℝ) T₁ ×ˢ (univ : Set ℝ) ⊆ Ici (0 : ℝ) ×ˢ univ :=
    prod_mono Icc_subset_Ici_self Subset.rfl
  have hu_bd_T : ∀ᵐ p ∂(volume.restrict (Icc (0 : ℝ) T ×ˢ univ)), |u p.1 p.2| ≤ M := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_T hM_T] with p hp
    exact hp.trans (le_max_left _ _)
  have hvol_T₁ : (volume : Measure (ℝ × ℝ)).restrict (Icc (0 : ℝ) T₁ ×ˢ univ) =
      ((volume : Measure ℝ).restrict (Icc (0 : ℝ) T₁)).prod (volume : Measure ℝ) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hu_eq_clamped : uncurry u =ᵐ[volume.restrict (Icc (0 : ℝ) T₁ ×ˢ univ)] uClamped := by
    have hu_eq_mk := ae_restrict_of_ae_restrict_of_subset hsub_T1 hu.aestronglyMeasurable.ae_eq_mk
    filter_upwards [hu_eq_mk, hM_T] with p heq hbd
    dsimp [uClamped]
    have heq' : uMk p = uncurry u p := heq.symm
    have hbd_le : uncurry u p ≤ M :=
      (le_abs_self (u p.1 p.2)).trans (hbd.trans (le_max_left M_T 0))
    have hbd_ge : -M ≤ uncurry u p := by
      dsimp [uncurry]; linarith [(abs_le.mp hbd).1, le_max_left M_T 0]
    rw [heq', min_eq_right hbd_le, max_eq_right hbd_ge]
  have hu_slice_ae : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc (0 : ℝ) T₁)),
      u t =ᵐ[volume] fun x ↦ uClamped (t, x) :=
    Measure.ae_ae_of_ae_prod (hvol_T₁ ▸ hu_eq_clamped)
  obtain ⟨hkm_int, hkm_one, hkm_nn⟩ := hη.integrable_kernelMeasRep hε
  let wRep : ℝ → ℝ → ℝ := fun t x ↦ ∫ y : ℝ, kernelMeasRep ε η (x - y) * uClamped (t, y)
  have hwRep_sm : StronglyMeasurable (uncurry wRep) := by
    have hm_prod : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
        kernelMeasRep ε η (q.1.2 - q.2) * uClamped (q.1.1, q.2)) :=
      ((hη.measurable_kernelMeasRep ε).comp (measurable_fst.snd.sub measurable_snd)).mul
        (huCl_meas.comp (measurable_fst.fst.prodMk measurable_snd))
    exact hm_prod.stronglyMeasurable.integral_prod_right'
  have hwRep_bd : ∀ t x : ℝ, |wRep t x| ≤ M := fun t x ↦ by
    have hk_int : Integrable (fun y : ℝ ↦ kernelMeasRep ε η (x - y)) volume := by
      simpa [sub_eq_add_neg] using Integrable.comp_sub_left hkm_int x
    have hk_one : ∫ y : ℝ, kernelMeasRep ε η (x - y) = 1 := by
      simpa [sub_eq_add_neg] using
        (integral_sub_left_eq_self (kernelMeasRep ε η) volume x).trans hkm_one
    dsimp [wRep]
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle : ∫ y : ℝ, ‖kernelMeasRep ε η (x - y) * uClamped (t, y)‖ ≤
        ∫ y : ℝ, M * kernelMeasRep ε η (x - y) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hk_int.const_mul M) (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hkm_nn _)]
      exact (mul_le_mul_of_nonneg_left (huCl_bd _) (hkm_nn _)).trans_eq (mul_comm _ _)
    exact hle.trans_eq (by rw [integral_const_mul, hk_one, mul_one])
  have hV_w_bd : ∀ t x : ℝ, |V (wRep t x)| ≤ |V 0| + (K_V : ℝ) * M := fun t x ↦ by
    have hV := hV_lip.dist_le_mul (wRep t x) 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at hV
    calc |V (wRep t x)| = |(V (wRep t x) - V 0) + V 0| := by ring_nf
      _ ≤ |V (wRep t x) - V 0| + |V 0| := abs_add_le _ _
      _ ≤ (K_V : ℝ) * |wRep t x| + |V 0| := by gcongr
      _ ≤ (K_V : ℝ) * M + |V 0| := by gcongr; exact hwRep_bd t x
      _ = |V 0| + (K_V : ℝ) * M := by ring
  have hwRep_ae_Ioo : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo (0 : ℝ) T)),
      u t =ᵐ[volume] (fun x ↦ uClamped (t, x)) ∧
      ∀ x : ℝ, nonlocalConv ε η (u t) x = wRep t x := by
    have hsub : Ioo (0 : ℝ) T ⊆ Icc (0 : ℝ) T₁ :=
      Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (by dsimp [T₁]; linarith))
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hu_slice_ae] with t hslice
    refine ⟨hslice, fun x ↦ ?_⟩
    rw [nonlocalConv_apply]
    refine integral_congr_ae ?_
    have hne : ∀ᵐ y : ℝ ∂volume, y ≠ x := ae_iff.mpr (by simp)
    filter_upwards [hne, hslice] with y hy hyeq
    rw [hη.nonlocalKernel_eq_kernelMeasRep_of_ne_zero hε (sub_ne_zero.mpr (Ne.symm hy)), hyeq]
  let L_x : ℝ := 2 * M * kernelBound η / ε
  let M_V : ℝ := |V 0| + (K_V : ℝ) * M
  let L_t : ℝ := M_V * M * (2 * kernelBound η / ε)
  have hLx_nn : 0 ≤ L_x := by dsimp [L_x]; have := kernelBound_nonneg η; positivity
  have hMV_nn : 0 ≤ M_V := by dsimp [M_V]; positivity
  have hLt_nn : 0 ≤ L_t := by dsimp [L_t]; have := kernelBound_nonneg η; positivity
  let Rseq (k : ℕ) : ℝ := (k : ℝ) + 1
  let δseq (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let κ (k : ℕ) : ℝ → ℝ := smoothTruncKernel ε η (Rseq k) (δseq k)
  let W (k : ℕ) (t z : ℝ) : ℝ := ∫ y : ℝ, κ k (z - y) * uClamped (t, y)
  let W_g (k : ℕ) (t z : ℝ) : ℝ :=
    - ∫ x : ℝ, deriv (κ k) (z - x) * V (wRep t x) * uClamped (t, x)
  have hκ_int_shift : ∀ k : ℕ, ∀ z : ℝ,
      Integrable (fun y : ℝ ↦ κ k (z - y)) volume := fun k z ↦ by
    have hδ : 0 < δseq k := by dsimp [δseq]; positivity
    have hκ_diff := smoothTruncKernel_contDiff hε hη (Rseq k) hδ
    have hκ_supp := hasCompactSupport_smoothTruncKernel ε η (Rseq k) hδ
    exact (hκ_diff.continuous.comp
      (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      (hκ_supp.comp_homeomorph (Homeomorph.subLeft z))
  have hW_int : ∀ k : ℕ, ∀ t z : ℝ,
      Integrable (fun y : ℝ ↦ κ k (z - y) * uClamped (t, y)) volume := fun k t z ↦ by
    have hδ : 0 < δseq k := by dsimp [δseq]; positivity
    have hκ_diff := smoothTruncKernel_contDiff hε hη (Rseq k) hδ
    refine ((hκ_int_shift k z).const_mul M).mono'
      ((hκ_diff.continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        ((huCl_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable))
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (smoothTruncKernel_nonneg hε hη _ hδ _),
      mul_comm M]
    exact mul_le_mul_of_nonneg_left (huCl_bd (t, y)) (smoothTruncKernel_nonneg hε hη _ hδ _)
  have hW_sp : ∀ k : ℕ, ∀ t z₁ z₂ : ℝ, |W k t z₁ - W k t z₂| ≤ L_x * |z₁ - z₂| := by
    intro k t z₁ z₂
    have hR : 0 < Rseq k := by dsimp [Rseq]; positivity
    have hδ : 0 < δseq k := by dsimp [δseq]; positivity
    have hdiff_sub : W k t z₁ - W k t z₂ =
        ∫ y : ℝ, (κ k (z₁ - y) - κ k (z₂ - y)) * uClamped (t, y) := by
      dsimp [W]
      rw [← integral_sub (hW_int k t z₁) (hW_int k t z₂)]
      congr 1; ext y; ring
    have hdiff_int : Integrable (fun y : ℝ ↦ (κ k (z₁ - y) - κ k (z₂ - y)) * uClamped (t, y))
        volume :=
      ((hW_int k t z₁).sub (hW_int k t z₂)).congr
        (Eventually.of_forall fun y ↦ by simp only [Pi.sub_apply]; ring)
    have hκ_diff_int : Integrable (fun y : ℝ ↦ M * |κ k (z₁ - y) - κ k (z₂ - y)|) volume :=
      (((hκ_int_shift k z₁).sub (hκ_int_shift k z₂)).norm.const_mul M).congr
        (Eventually.of_forall fun y ↦ by simp [Real.norm_eq_abs])
    rw [hdiff_sub, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hmono : ∫ y : ℝ, ‖(κ k (z₁ - y) - κ k (z₂ - y)) * uClamped (t, y)‖ ≤
        ∫ y : ℝ, M * |κ k (z₁ - y) - κ k (z₂ - y)| := by
      refine integral_mono hdiff_int.norm hκ_diff_int fun y ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (huCl_bd (t, y)) (abs_nonneg _)
    refine hmono.trans ?_
    rw [integral_const_mul]
    have hch : ∫ y : ℝ, |κ k (z₁ - y) - κ k (z₂ - y)| =
        ∫ y : ℝ, |κ k (y + (z₁ - z₂)) - κ k y| := by
      rw [← integral_sub_left_eq_self
        (fun y : ℝ ↦ |κ k (y + (z₁ - z₂)) - κ k y|) volume z₂]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      have heq : z₂ - y + (z₁ - z₂) = z₁ - y := by ring
      rw [heq]
    rw [hch]
    have hbd := integral_abs_smoothTruncKernel_add_sub_le hε hη hR hδ (z₁ - z₂)
    calc M * ∫ y : ℝ, |κ k (y + (z₁ - z₂)) - κ k y|
        ≤ M * ((2 * kernelBound η / ε) * |z₁ - z₂|) := mul_le_mul_of_nonneg_left hbd hM_nn
      _ = L_x * |z₁ - z₂| := by dsimp [L_x]; ring
  have hW_tendsto : ∀ t z : ℝ, Tendsto (fun k : ℕ ↦ W k t z) atTop (𝓝 (wRep t z)) := by
    intro t z
    have hk_int : Integrable (fun y : ℝ ↦ kernelMeasRep ε η (z - y)) volume := by
      simpa [sub_eq_add_neg] using Integrable.comp_sub_left hkm_int z
    have hw_int : Integrable (fun y : ℝ ↦ kernelMeasRep ε η (z - y) * uClamped (t, y)) volume := by
      refine (hk_int.const_mul M).mono'
        (((hη.measurable_kernelMeasRep ε).comp (measurable_const.sub measurable_id)).mul
          (huCl_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hkm_nn _), mul_comm M]
      exact mul_le_mul_of_nonneg_left (huCl_bd (t, y)) (hkm_nn _)
    have herr_bd : ∀ k : ℕ, |W k t z - wRep t z| ≤
        M * ((2 * kernelBound η / ε) * δseq k +
          ∫ y : ℝ, |kernelTrunc ε η (Rseq k) y - kernelMeasRep ε η y|) := fun k ↦ by
      have hR : 0 < Rseq k := by dsimp [Rseq]; positivity
      have hδ : 0 < δseq k := by dsimp [δseq]; positivity
      have hdiff_sub : W k t z - wRep t z =
          ∫ y : ℝ, (κ k (z - y) - kernelMeasRep ε η (z - y)) * uClamped (t, y) := by
        dsimp [W, wRep]
        rw [← integral_sub (hW_int k t z) hw_int]
        congr 1; ext y; ring
      have hdiff_int : Integrable
          (fun y : ℝ ↦ (κ k (z - y) - kernelMeasRep ε η (z - y)) * uClamped (t, y)) volume :=
        ((hW_int k t z).sub hw_int).congr
          (Eventually.of_forall fun y ↦ by simp only [Pi.sub_apply]; ring)
      have hκ_km_int : Integrable (fun y : ℝ ↦ M * |κ k (z - y) - kernelMeasRep ε η (z - y)|)
          volume :=
        (((hκ_int_shift k z).sub hk_int).norm.const_mul M).congr
          (Eventually.of_forall fun y ↦ by simp [Real.norm_eq_abs])
      rw [hdiff_sub, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hmono : ∫ y : ℝ, ‖(κ k (z - y) - kernelMeasRep ε η (z - y)) * uClamped (t, y)‖ ≤
          ∫ y : ℝ, M * |κ k (z - y) - kernelMeasRep ε η (z - y)| := by
        refine integral_mono hdiff_int.norm hκ_km_int fun y ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left (huCl_bd (t, y)) (abs_nonneg _)
      refine hmono.trans ?_
      rw [integral_const_mul,
        integral_sub_left_eq_self (fun y : ℝ ↦ |κ k y - kernelMeasRep ε η y|) volume z]
      refine mul_le_mul_of_nonneg_left ?_ hM_nn
      have hκ_tr_int : Integrable (fun y : ℝ ↦ |κ k y - kernelTrunc ε η (Rseq k) y|) volume :=
        (((smoothTruncKernel_contDiff hε hη (Rseq k) hδ).continuous.integrable_of_hasCompactSupport
          (hasCompactSupport_smoothTruncKernel ε η (Rseq k) hδ)).sub
          (integrable_kernelTrunc hε hη (Rseq k))).norm.congr
          (Eventually.of_forall fun y ↦ by dsimp [κ])
      have htr_km_int : Integrable (fun y : ℝ ↦ |kernelTrunc ε η (Rseq k) y - kernelMeasRep ε η y|)
          volume :=
        ((integrable_kernelTrunc hε hη (Rseq k)).sub hkm_int).norm.congr
          (Eventually.of_forall fun y ↦ by simp [Real.norm_eq_abs])
      have hkm_int' : Integrable (fun y : ℝ ↦ |κ k y - kernelMeasRep ε η y|) volume :=
        (((smoothTruncKernel_contDiff hε hη (Rseq k) hδ).continuous.integrable_of_hasCompactSupport
          (hasCompactSupport_smoothTruncKernel ε η (Rseq k) hδ)).sub hkm_int).norm.congr
          (Eventually.of_forall fun y ↦ by dsimp [κ])
      calc ∫ y : ℝ, |κ k y - kernelMeasRep ε η y|
          ≤ ∫ y : ℝ, (|κ k y - kernelTrunc ε η (Rseq k) y| +
              |kernelTrunc ε η (Rseq k) y - kernelMeasRep ε η y|) :=
            integral_mono hkm_int' (hκ_tr_int.add htr_km_int) fun y ↦ abs_sub_le _ _ _
        _ = (∫ y : ℝ, |κ k y - kernelTrunc ε η (Rseq k) y|) +
              ∫ y : ℝ, |kernelTrunc ε η (Rseq k) y - kernelMeasRep ε η y| :=
            integral_add hκ_tr_int htr_km_int
        _ ≤ (2 * kernelBound η / ε) * δseq k +
              ∫ y : ℝ, |kernelTrunc ε η (Rseq k) y - kernelMeasRep ε η y| := by
            gcongr; exact integral_abs_smoothTruncKernel_sub_kernelTrunc_le hε hη hR hδ
    have hδ_lim : Tendsto (fun k : ℕ ↦ (2 * kernelBound η / ε) * δseq k) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
        simpa [one_div] using
          (tendsto_one_div_add_atTop_nhds_zero_nat :
            Tendsto (fun n : ℕ ↦ (1 : ℝ) / (↑n + 1)) atTop (𝓝 0))
      dsimp [δseq]
      simpa [mul_zero] using h1.const_mul (2 * kernelBound η / ε)
    have htr_lim : Tendsto (fun k : ℕ ↦
        ∫ y : ℝ, |kernelTrunc ε η (Rseq k) y - kernelMeasRep ε η y|) atTop (𝓝 0) :=
      tendsto_integral_abs_kernelTrunc_sub_kernelMeasRep hε hη
    have hrhs_lim : Tendsto (fun k : ℕ ↦ M * ((2 * kernelBound η / ε) * δseq k +
        ∫ y : ℝ, |kernelTrunc ε η (Rseq k) y - kernelMeasRep ε η y|)) atTop (𝓝 0) := by
      simpa [add_zero, mul_zero] using (hδ_lim.add htr_lim).const_mul M
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_lim
      (fun k ↦ norm_nonneg _) (fun k ↦ by rw [Real.norm_eq_abs]; exact herr_bd k)
  have hwRep_sp : ∀ t x₁ x₂ : ℝ, |wRep t x₁ - wRep t x₂| ≤ L_x * |x₁ - x₂| := fun t x₁ x₂ ↦ by
    have hlim : Tendsto (fun k : ℕ ↦ |W k t x₁ - W k t x₂|) atTop (𝓝 |wRep t x₁ - wRep t x₂|) :=
      ((hW_tendsto t x₁).sub (hW_tendsto t x₂)).abs
    exact le_of_tendsto hlim (Eventually.of_forall fun k ↦ hW_sp k t x₁ x₂)
  have hWg_bd : ∀ k : ℕ, ∀ t z : ℝ, |W_g k t z| ≤ L_t := by
    intro k t z
    have hR : 0 < Rseq k := by dsimp [Rseq]; positivity
    have hδ : 0 < δseq k := by dsimp [δseq]; positivity
    have hκ_diff := smoothTruncKernel_contDiff hε hη (Rseq k) hδ
    have hκ_supp := hasCompactSupport_smoothTruncKernel ε η (Rseq k) hδ
    have hκ'_cont : Continuous (deriv (κ k)) := hκ_diff.continuous_deriv (by simp)
    have hκ'_supp : HasCompactSupport (deriv (κ k)) := hκ_supp.deriv
    have hdk_int : Integrable (fun x : ℝ ↦ deriv (κ k) (z - x)) volume :=
      (hκ'_cont.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
        (hκ'_supp.comp_homeomorph (Homeomorph.subLeft z))
    have hwRep_t_meas : Measurable (wRep t) :=
      hwRep_sm.measurable.comp (measurable_const.prodMk measurable_id)
    have hint : Integrable (fun x : ℝ ↦ deriv (κ k) (z - x) * V (wRep t x) * uClamped (t, x))
        volume := by
      refine (hdk_int.norm.const_mul (M_V * M)).mono'
        ((((hκ'_cont.comp (continuous_const.sub continuous_id)).measurable.mul
          (hV_lip.continuous.measurable.comp hwRep_t_meas)).mul
          (huCl_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
      calc |deriv (κ k) (z - x)| * |V (wRep t x)| * |uClamped (t, x)|
          ≤ |deriv (κ k) (z - x)| * M_V * M := by
            gcongr <;> [exact hV_w_bd t x; exact huCl_bd (t, x)]
        _ = M_V * M * |deriv (κ k) (z - x)| := by ring
    dsimp [W_g]
    rw [abs_neg, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hmono : ∫ x : ℝ, ‖deriv (κ k) (z - x) * V (wRep t x) * uClamped (t, x)‖ ≤
        ∫ x : ℝ, (M_V * M) * |deriv (κ k) (z - x)| := by
      refine integral_mono hint.norm (hdk_int.norm.const_mul (M_V * M) |>.congr
        (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs])) fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |deriv (κ k) (z - x)| * |V (wRep t x)| * |uClamped (t, x)|
          ≤ |deriv (κ k) (z - x)| * M_V * M := by
            gcongr <;> [exact hV_w_bd t x; exact huCl_bd (t, x)]
        _ = (M_V * M) * |deriv (κ k) (z - x)| := by ring
    refine hmono.trans ?_
    rw [integral_const_mul,
      integral_sub_left_eq_self (fun y : ℝ ↦ |deriv (κ k) y|) volume z]
    exact mul_le_mul_of_nonneg_left
      (integral_abs_deriv_smoothTruncKernel_le hε hη hR hδ) (mul_nonneg hMV_nn hM_nn)
  have hWg_intOn : ∀ k : ℕ, ∀ z : ℝ,
      IntegrableOn (fun t : ℝ ↦ W_g k t z) (Ioo (0 : ℝ) T) volume := fun k z ↦ by
    have hδ : 0 < δseq k := by dsimp [δseq]; positivity
    have hκ_diff := smoothTruncKernel_contDiff hε hη (Rseq k) hδ
    have hκ'_cont : Continuous (deriv (κ k)) := hκ_diff.continuous_deriv (by simp)
    have hmeas : Measurable (fun t : ℝ ↦ W_g k t z) := by
      have hm_prod : Measurable (fun p : ℝ × ℝ ↦
          deriv (κ k) (z - p.2) * V (wRep p.1 p.2) * uClamped (p.1, p.2)) :=
        (((hκ'_cont.measurable.comp (measurable_const.sub measurable_snd)).mul
          (hV_lip.continuous.measurable.comp hwRep_sm.measurable)).mul huCl_meas)
      exact hm_prod.stronglyMeasurable.integral_prod_right'.measurable.neg
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) T)) := ⟨by simp⟩
    refine (integrable_const L_t).mono' hmeas.aestronglyMeasurable.restrict
      (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs]; exact hWg_bd k t z
  have hW_intOn : ∀ k : ℕ, ∀ z : ℝ,
      IntegrableOn (fun t : ℝ ↦ W k t z) (Ioo (0 : ℝ) T) volume := fun k z ↦ by
    have hδ : 0 < δseq k := by dsimp [δseq]; positivity
    have hκ_diff := smoothTruncKernel_contDiff hε hη (Rseq k) hδ
    have hk_one_bd : ∀ t : ℝ, |W k t z| ≤
        M * ∫ y : ℝ, |κ k (z - y)| := fun t ↦ by
      dsimp [W]
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hmono : ∫ y : ℝ, ‖κ k (z - y) * uClamped (t, y)‖ ≤
          ∫ y : ℝ, M * |κ k (z - y)| := by
        refine integral_mono (hW_int k t z).norm ((hκ_int_shift k z).norm.const_mul M |>.congr
          (Eventually.of_forall fun y ↦ by simp [Real.norm_eq_abs])) fun y ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left (huCl_bd (t, y)) (abs_nonneg _)
      exact hmono.trans_eq (integral_const_mul _ _)
    have hmeas : Measurable (fun t : ℝ ↦ W k t z) := by
      have hm_prod : Measurable (fun p : ℝ × ℝ ↦ κ k (z - p.2) * uClamped (p.1, p.2)) :=
        ((hκ_diff.continuous.measurable.comp (measurable_const.sub measurable_snd)).mul huCl_meas)
      exact hm_prod.stronglyMeasurable.integral_prod_right'.measurable
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) T)) := ⟨by simp⟩
    exact (integrable_const (M * ∫ y : ℝ, |κ k (z - y)|)).mono' hmeas.aestronglyMeasurable.restrict
      (Eventually.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact hk_one_bd t)
  have hW_weak : ∀ k : ℕ, ∀ z : ℝ,
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
        (fun t ↦ W k t z) (fun t ↦ W_g k t z) 1 := by
    intro k z
    rw [TauCeti.hasWeakLineDerivOn_iff (hW_intOn k z).locallyIntegrableOn
      (hWg_intOn k z).locallyIntegrableOn]
    intro ψ hψ_diff hψ_supp hψ_sub
    have hδ : 0 < δseq k := by dsimp [δseq]; positivity
    have hκ_diff := smoothTruncKernel_contDiff hε hη (Rseq k) hδ
    let φ : ℝ × ℝ → ℝ := fun p ↦ ψ p.1 * κ k (z - p.2)
    have hφ_diff : ContDiff ℝ ∞ φ :=
      (hψ_diff.comp contDiff_fst).mul (hκ_diff.comp (contDiff_const.sub contDiff_snd))
    have hψ_out : ∀ t : ℝ, t ∉ Ioo (0 : ℝ) T → ψ t = 0 ∧ deriv ψ t = 0 := fun t ht ↦ by
      refine ⟨image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hψ_sub hm), ?_⟩
      exact Function.notMem_support.mp fun hm ↦ ht (hψ_sub (support_deriv_subset hm))
    have hφ_supp : HasCompactSupport φ := by
      refine HasCompactSupport.of_support_subset_isCompact
        ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
          (isCompact_Icc (a := z - δseq k) (b := z + Rseq k + δseq k)))
        fun ⟨t, x⟩ hne ↦ ?_
      by_contra hnot
      rw [mem_prod, not_and_or] at hnot
      rcases hnot with ht | hx
      · have ht' : t ∉ Ioo (0 : ℝ) T := fun hm ↦ ht (Ioo_subset_Icc_self hm)
        exact hne (by dsimp [φ]; rw [(hψ_out t ht').1, zero_mul])
      · have hz_not : z - x ∉ Icc (-(Rseq k + δseq k)) (δseq k) := fun hm ↦ hx
          ⟨by linarith [hm.2], by linarith [hm.1]⟩
        exact hne (by
          dsimp [φ, κ]
          rw [smoothTruncKernel_eq_zero_of_notMem hδ ε η hz_not, mul_zero])
    have hderiv_t : ∀ t x : ℝ, deriv (fun s ↦ φ (s, x)) t = deriv ψ t * κ k (z - x) :=
      fun t x ↦ ((hψ_diff.differentiable (by simp) t).hasDerivAt.mul_const (κ k (z - x))).deriv
    have hderiv_x : ∀ t x : ℝ, deriv (fun y ↦ φ (t, y)) x = -(ψ t * deriv (κ k) (z - x)) :=
      fun t x ↦ by
        have hsub : HasDerivAt (fun y : ℝ ↦ z - y) (-1) x := (hasDerivAt_id x).const_sub z
        have hcomp : HasDerivAt (fun y : ℝ ↦ κ k (z - y)) (deriv (κ k) (z - x) * -1) x :=
          (hκ_diff.differentiable (by simp) (z - x)).hasDerivAt.comp x hsub
        have hmul := hcomp.const_mul (ψ t)
        rw [hmul.deriv]; ring
    have hweak := hu.weak_eq hφ_diff hφ_supp
    have hinit0 : ∫ x : ℝ, u₀ x * φ (0, x) = 0 := by
      have h0 : ψ 0 = 0 := (hψ_out 0 (fun hm ↦ lt_irrefl (0 : ℝ) hm.1)).1
      simp [φ, h0]
    rw [hinit0, add_zero] at hweak
    have hlhs_Ioo : (∫ t in Ioi (0 : ℝ), ∫ x : ℝ, u t x *
          (deriv (fun s ↦ φ (s, x)) t +
            V (nonlocalConv ε η (u t) x) * deriv (fun y ↦ φ (t, y)) x)) =
        ∫ t in Ioo (0 : ℝ) T,
          (deriv ψ t * W k t z + ψ t * W_g k t z) := by
      have hind_eq :
          (Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ ∫ x : ℝ, u t x *
              (deriv (fun s ↦ φ (s, x)) t +
                V (nonlocalConv ε η (u t) x) * deriv (fun y ↦ φ (t, y)) x)) =
            (Ioo (0 : ℝ) T).indicator (fun t : ℝ ↦ ∫ x : ℝ, u t x *
              (deriv (fun s ↦ φ (s, x)) t +
                V (nonlocalConv ε η (u t) x) * deriv (fun y ↦ φ (t, y)) x)) := by
        ext t
        by_cases ht : t ∈ Ioo (0 : ℝ) T
        · rw [Set.indicator_of_mem (Ioo_subset_Ioi_self ht), Set.indicator_of_mem ht]
        · obtain ⟨hψ0, hψ'0⟩ := hψ_out t ht
          have h0 : (∫ x : ℝ, u t x * (deriv (fun s ↦ φ (s, x)) t +
              V (nonlocalConv ε η (u t) x) * deriv (fun y ↦ φ (t, y)) x)) = 0 := by
            refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
            simp [hderiv_t, hderiv_x, hψ0, hψ'0]
          by_cases ht0 : t ∈ Ioi (0 : ℝ)
          · rw [Set.indicator_of_mem ht0, Set.indicator_of_notMem ht, h0]
          · rw [Set.indicator_of_notMem ht0, Set.indicator_of_notMem ht]
      rw [← integral_indicator measurableSet_Ioi, hind_eq, integral_indicator measurableSet_Ioo]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [ae_imp_of_ae_restrict hwRep_ae_Ioo] with t ht_fn ht
      obtain ⟨hslice, hw_eq⟩ := ht_fn ht
      have hκ'_cont : Continuous (deriv (κ k)) := hκ_diff.continuous_deriv (by simp)
      have hκ'_supp : HasCompactSupport (deriv (κ k)) :=
        (hasCompactSupport_smoothTruncKernel ε η (Rseq k) hδ).deriv
      have hdk_int : Integrable (fun x : ℝ ↦ deriv (κ k) (z - x)) volume :=
        (hκ'_cont.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
          (hκ'_supp.comp_homeomorph (Homeomorph.subLeft z))
      have hwRep_t_meas : Measurable (wRep t) :=
        hwRep_sm.measurable.comp (measurable_const.prodMk measurable_id)
      have hA_int : Integrable (fun x : ℝ ↦ deriv ψ t * (κ k (z - x) * uClamped (t, x))) volume :=
        (hW_int k t z).const_mul (deriv ψ t)
      have hB_int : Integrable
          (fun x : ℝ ↦ ψ t * (deriv (κ k) (z - x) * V (wRep t x) * uClamped (t, x))) volume := by
        have hinner : Integrable
            (fun x : ℝ ↦ deriv (κ k) (z - x) * V (wRep t x) * uClamped (t, x)) volume := by
          refine (hdk_int.norm.const_mul (M_V * M)).mono'
            ((((hκ'_cont.comp (continuous_const.sub continuous_id)).measurable.mul
              (hV_lip.continuous.measurable.comp hwRep_t_meas)).mul
              (huCl_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
            (Eventually.of_forall fun x ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
          calc |deriv (κ k) (z - x)| * |V (wRep t x)| * |uClamped (t, x)|
              ≤ |deriv (κ k) (z - x)| * M_V * M := by
                  gcongr <;> [exact hV_w_bd t x; exact huCl_bd (t, x)]
            _ = M_V * M * |deriv (κ k) (z - x)| := by ring
        exact hinner.const_mul (ψ t)
      have hcongr : (∫ x : ℝ, u t x * (deriv (fun s ↦ φ (s, x)) t +
            V (nonlocalConv ε η (u t) x) * deriv (fun y ↦ φ (t, y)) x)) =
          ∫ x : ℝ, (deriv ψ t * (κ k (z - x) * uClamped (t, x)) -
            ψ t * (deriv (κ k) (z - x) * V (wRep t x) * uClamped (t, x))) := by
        refine integral_congr_ae ?_
        filter_upwards [hslice] with x hx
        rw [hx, hw_eq x, hderiv_t, hderiv_x]
        ring
      rw [hcongr, integral_sub hA_int hB_int, integral_const_mul, integral_const_mul]
      dsimp [W, W_g]
      ring
    have hIoo_A : IntegrableOn (fun t : ℝ ↦ deriv ψ t * W k t z) (Ioo (0 : ℝ) T) volume := by
      obtain ⟨Cd, hCd⟩ := (hψ_diff.continuous_deriv (by simp)).bounded_above_of_compact_support
        hψ_supp.deriv
      have hW_intIoo : IntegrableOn (fun t : ℝ ↦ W k t z) (Ioo (0 : ℝ) T) volume :=
        hW_intOn k z
      refine (hW_intIoo.norm.const_mul (max Cd 0)).mono'
        (((hψ_diff.continuous_deriv (by simp)).aestronglyMeasurable.restrict).mul
          hW_intIoo.aestronglyMeasurable)
        (Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (((Real.norm_eq_abs _).symm.trans_le (hCd t)).trans (le_max_left _ _)) (abs_nonneg _)
    have hIoo_B : IntegrableOn (fun t : ℝ ↦ ψ t * W_g k t z) (Ioo (0 : ℝ) T) volume := by
      obtain ⟨Cψ, hCψ⟩ := hψ_diff.continuous.bounded_above_of_compact_support hψ_supp
      refine ((hWg_intOn k z).norm.const_mul (max Cψ 0)).mono'
        ((hψ_diff.continuous.aestronglyMeasurable.restrict).mul
          (hWg_intOn k z).aestronglyMeasurable)
        (Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (((Real.norm_eq_abs _).symm.trans_le (hCψ t)).trans (le_max_left _ _)) (abs_nonneg _)
    rw [hlhs_Ioo] at hweak
    change ∫ t in Ioo (0 : ℝ) T, (deriv ψ t * W k t z + ψ t * W_g k t z) = 0 at hweak
    rw [integral_add hIoo_A hIoo_B] at hweak
    have hfull_A : ∫ t : ℝ, lineDeriv ℝ ψ t 1 • W k t z =
        ∫ t in Ioo (0 : ℝ) T, deriv ψ t * W k t z := by
      have hl : ∀ t : ℝ, lineDeriv ℝ ψ t 1 • W k t z = deriv ψ t * W k t z := fun t ↦ by
        have hd : HasDerivAt ψ (deriv ψ t) t := (hψ_diff.differentiable (by simp) t).hasDerivAt
        have hf : fderiv ℝ ψ t 1 = deriv ψ t := by simp [hd.hasFDerivAt.fderiv]
        rw [smul_eq_mul, (hψ_diff.differentiable (by simp) t).lineDeriv_eq_fderiv, hf]
      simp_rw [hl]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
      rw [(hψ_out t ht).2, zero_mul]
    have hfull_B : -∫ t : ℝ, ψ t • W_g k t z =
        -(∫ t in Ioo (0 : ℝ) T, ψ t * W_g k t z) := by
      congr 1
      simp_rw [smul_eq_mul]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
      rw [(hψ_out t ht).1, zero_mul]
    rw [hfull_A, hfull_B]
    linarith
  choose vCont hvCont_cont hvCont_ae using
    fun p : ℕ × ℚ ↦ (hW_weak p.1 (p.2 : ℝ)).exists_continuousOn_ae_eq (hWg_intOn p.1 (p.2 : ℝ))
  have hvCont_lip : ∀ p : ℕ × ℚ, ∀ s t : ℝ, s ∈ Icc (0 : ℝ) T → t ∈ Icc (0 : ℝ) T →
      |vCont p s - vCont p t| ≤ L_t * |s - t| := by
    intro ⟨k, q⟩ s t hs ht
    have hftc := (hW_weak k (q : ℝ)).integral_eq_sub (hWg_intOn k (q : ℝ))
      (hvCont_cont (k, q)) (hvCont_ae (k, q)) ht hs
    rw [← hftc, ← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const
      (a := t) (b := s) (C := L_t) fun r _ ↦ by
        rw [Real.norm_eq_abs]; exact hWg_bd k r (q : ℝ)
  have hS_ae : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo (0 : ℝ) T)),
      t ∈ Ioo (0 : ℝ) T ∧
      (u t =ᵐ[volume] (fun x ↦ uClamped (t, x)) ∧
        ∀ x : ℝ, nonlocalConv ε η (u t) x = wRep t x) ∧
      (∀ p : ℕ × ℚ, W p.1 t (p.2 : ℝ) = vCont p t) :=
    (ae_restrict_mem measurableSet_Ioo).and (hwRep_ae_Ioo.and (ae_all_iff.mpr hvCont_ae))
  let S_good : Set ℝ := { t : ℝ |
    t ∈ Ioo (0 : ℝ) T ∧
    (u t =ᵐ[volume] (fun x ↦ uClamped (t, x)) ∧
      ∀ x : ℝ, nonlocalConv ε η (u t) x = wRep t x) ∧
    (∀ p : ℕ × ℚ, W p.1 t (p.2 : ℝ) = vCont p t) }
  have hS_good_ae : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo (0 : ℝ) T)), t ∈ S_good := hS_ae
  have : (ae ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) T))).NeBot :=
    ae_restrict_neBot.mpr (by simp [hT])
  obtain ⟨s₀, hs₀⟩ := hS_good_ae.exists
  have hwRep_time : ∀ t₁ ∈ S_good, ∀ t₂ ∈ S_good, ∀ x : ℝ,
      |wRep t₁ x - wRep t₂ x| ≤ L_t * |t₁ - t₂| := by
    intro t₁ ht₁ t₂ ht₂ x
    have hW_rat : ∀ k : ℕ, ∀ q : ℚ, |W k t₁ (q : ℝ) - W k t₂ (q : ℝ)| ≤ L_t * |t₁ - t₂| := by
      intro k q
      rw [ht₁.2.2 (k, q), ht₂.2.2 (k, q)]
      exact hvCont_lip (k, q) t₁ t₂ (Ioo_subset_Icc_self ht₁.1) (Ioo_subset_Icc_self ht₂.1)
    have hW_real : ∀ k : ℕ, |W k t₁ x - W k t₂ x| ≤ L_t * |t₁ - t₂| := by
      intro k
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      let δ' : ℝ := δ / (2 * L_x + 1)
      have hδ' : 0 < δ' := by dsimp [δ']; positivity
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self x hδ')
      have hxq : |x - (q : ℝ)| ≤ δ' := by rw [abs_le]; constructor <;> linarith
      calc |W k t₁ x - W k t₂ x|
          ≤ |W k t₁ x - W k t₁ q| + |W k t₁ q - W k t₂ q| + |W k t₂ q - W k t₂ x| := by
              have h1 := abs_add_le (W k t₁ x - W k t₁ q) (W k t₁ q - W k t₂ x)
              have h2 := abs_add_le (W k t₁ q - W k t₂ q) (W k t₂ q - W k t₂ x)
              rw [show (W k t₁ x - W k t₁ q) + (W k t₁ q - W k t₂ x) =
                  W k t₁ x - W k t₂ x by ring] at h1
              rw [show (W k t₁ q - W k t₂ q) + (W k t₂ q - W k t₂ x) =
                  W k t₁ q - W k t₂ x by ring] at h2
              linarith
        _ ≤ L_x * |x - (q : ℝ)| + L_t * |t₁ - t₂| + L_x * |(q : ℝ) - x| := by
              gcongr <;> [exact hW_sp k t₁ x q; exact hW_rat k q; exact hW_sp k t₂ q x]
        _ ≤ L_x * δ' + L_t * |t₁ - t₂| + L_x * δ' := by
              rw [abs_sub_comm (q : ℝ) x]; gcongr
        _ ≤ L_t * |t₁ - t₂| + δ := by
              have hle : 2 * L_x * δ' ≤ δ := by
                dsimp [δ']
                calc 2 * L_x * (δ / (2 * L_x + 1))
                    ≤ (2 * L_x + 1) * (δ / (2 * L_x + 1)) := by gcongr; linarith
                  _ = δ := by field_simp
              linarith
    have hlim : Tendsto (fun k : ℕ ↦ |W k t₁ x - W k t₂ x|) atTop (𝓝 |wRep t₁ x - wRep t₂ x|) :=
      ((hW_tendsto t₁ x).sub (hW_tendsto t₂ x)).abs
    exact le_of_tendsto hlim (Eventually.of_forall hW_real)
  let wTilde : ℝ → ℝ → ℝ := fun t x ↦
    sSup { r : ℝ | ∃ s ∈ S_good, r = wRep s x - L_t * |t - s| }
  have hA_ne : ∀ t x : ℝ, { r : ℝ | ∃ s ∈ S_good, r = wRep s x - L_t * |t - s| }.Nonempty :=
    fun t x ↦ ⟨wRep s₀ x - L_t * |t - s₀|, s₀, hs₀, rfl⟩
  have hA_bdd : ∀ t x : ℝ, BddAbove { r : ℝ | ∃ s ∈ S_good, r = wRep s x - L_t * |t - s| } :=
    fun t x ↦ ⟨M, by
      rintro r ⟨s, _, rfl⟩
      have h1 : wRep s x ≤ M := (le_abs_self _).trans (hwRep_bd s x)
      have h2 : 0 ≤ L_t * |t - s| := mul_nonneg hLt_nn (abs_nonneg _)
      linarith⟩
  have hwTilde_lip : ∀ t₁ t₂ x₁ x₂ : ℝ,
      |wTilde t₁ x₁ - wTilde t₂ x₂| ≤ L_x * |x₁ - x₂| + L_t * |t₁ - t₂| := by
    have hhalf : ∀ t₁ t₂ x₁ x₂ : ℝ,
        wTilde t₁ x₁ - wTilde t₂ x₂ ≤ L_x * |x₁ - x₂| + L_t * |t₁ - t₂| := by
      intro t₁ t₂ x₁ x₂
      suffices h : wTilde t₁ x₁ ≤ wTilde t₂ x₂ + (L_x * |x₁ - x₂| + L_t * |t₁ - t₂|) by linarith
      refine csSup_le (hA_ne t₁ x₁) ?_
      rintro r ⟨s, hs, rfl⟩
      have hle_sSup : wRep s x₂ - L_t * |t₂ - s| ≤ wTilde t₂ x₂ :=
        le_csSup (hA_bdd t₂ x₂) ⟨s, hs, rfl⟩
      have hsp := hwRep_sp s x₁ x₂
      have htri : |t₂ - s| - |t₁ - s| ≤ |t₁ - t₂| := by
        have h := abs_sub_abs_le_abs_sub (t₂ - s) (t₁ - s)
        have heq : (t₂ - s) - (t₁ - s) = t₂ - t₁ := by ring
        rw [heq, abs_sub_comm t₂ t₁] at h
        exact h
      calc wRep s x₁ - L_t * |t₁ - s|
          = (wRep s x₂ - L_t * |t₂ - s|) + (wRep s x₁ - wRep s x₂) +
              L_t * (|t₂ - s| - |t₁ - s|) := by ring
        _ ≤ wTilde t₂ x₂ + L_x * |x₁ - x₂| + L_t * |t₁ - t₂| := by
              gcongr
              linarith [(abs_le.mp hsp).2]
        _ = wTilde t₂ x₂ + (L_x * |x₁ - x₂| + L_t * |t₁ - t₂|) := by ring
    intro t₁ t₂ x₁ x₂
    rw [abs_le]
    refine ⟨?_, hhalf t₁ t₂ x₁ x₂⟩
    have hswap := hhalf t₂ t₁ x₂ x₁
    rw [abs_sub_comm x₂ x₁, abs_sub_comm t₂ t₁] at hswap
    linarith
  have hwTilde_eq : ∀ t ∈ S_good, ∀ x : ℝ, wTilde t x = wRep t x := fun t ht x ↦ by
    refine le_antisymm (csSup_le (hA_ne t x) ?_) ?_
    · rintro r ⟨s, hs, rfl⟩
      have ht_bd := hwRep_time s hs t ht x
      rw [abs_sub_comm t s]
      linarith [(abs_le.mp ht_bd).2]
    · exact le_of_eq_of_le (by simp) (le_csSup (hA_bdd t x) ⟨t, ht, rfl⟩)
  refine ⟨M, wTilde, hM_nn, hu_bd_T, hwTilde_lip, ?_⟩
  filter_upwards [hS_good_ae] with t ht x
  rw [hwTilde_eq t ht x, (ht.2.1.2 x)]

end WeakKernelRep

end Papers.arxiv_2311_14528
