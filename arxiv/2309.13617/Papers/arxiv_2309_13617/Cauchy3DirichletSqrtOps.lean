module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Kaltenbacher an William Rundell,
   "Regularising the Cauchy problem for Laplace's equation by fractional operators",
   arXiv:2309.13617, https://arxiv.org/abs/2309.13617. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13617.Cauchy3DirichletBasis
public import Papers.arxiv_2309_13617.Cauchy3Operators

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Planar Strip Fubini Equivalence and Horizontal `√(-Δ_x)` Operator (`2309.13617`)

Formalizes the planar strip measurable equivalence and bounded horizontal square-root Dirichlet
Laplacian on `StripSobolev L l_lo l_hi s` (`s > 3`) needed for Section 3b of Kaltenbacher and
Rundell (`arXiv:2309.13617v1`):
- `measurePreserving_plane2ToProd_stripRect`, `integral_stripRect_eq_iterated`, and
  `volume_stripRect_eq` (Fubini integration and strip volume);
- `sqrtNegLapXCLM` (`√(-Δ_x)`) via the `dirCosL`-to-`dirSineL` spectral expansion, horizontal
  modal projection `integral_slice_sqrtNegLapXCLM_mul_dirSineL`, vanishing lemma
  `sqrtNegLapXCLM_eq_zero_of_partialX_const_in_x`, and continuous lateral-vanishing
  representative `sqrtNegLapXCLM_continuous_rep`.

All declarations reside in `namespace Papers.«arxiv-2309.13617»` inside a plain `public`
`noncomputable section`, proved under standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2309_13617

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Real Topology

/-! ### 1. Planar Strip Measurable Equivalence and Fubini Integration -/

/-- Measurable equivalence identifying `Plane2 = EuclideanSpace ℝ (Fin 2)` with `ℝ × ℝ`. -/
def plane2ToProd : Plane2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

theorem plane2ToProd_apply (p : Plane2) : plane2ToProd p = (p 0, p 1) := by
  rfl

theorem plane2ToProd_symm_apply (z : ℝ × ℝ) : plane2ToProd.symm z = pt2 z.1 z.2 := by
  ext i; fin_cases i <;> simp [plane2ToProd, pt2_def]

theorem measurePreserving_plane2ToProd :
    MeasurePreserving plane2ToProd (volume : Measure Plane2)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

theorem measurePreserving_plane2ToProd_stripRect (L l_lo l_hi : ℝ) :
    MeasurePreserving plane2ToProd (volume.restrict (stripRect L l_lo l_hi))
      ((volume.restrict (Ioo 0 L)).prod (volume.restrict (Ioo l_lo l_hi))) := by
  rw [Measure.prod_restrict]
  have hpre : plane2ToProd ⁻¹' (Ioo 0 L ×ˢ Ioo l_lo l_hi) = stripRect L l_lo l_hi := by
    ext p; simp [plane2ToProd_apply, mem_stripRect_iff]
  simpa only [hpre] using measurePreserving_plane2ToProd.restrict_preimage
    (s := Ioo 0 L ×ˢ Ioo l_lo l_hi) (measurableSet_Ioo.prod measurableSet_Ioo)

theorem integral_stripRect_eq_iterated (L l_lo l_hi : ℝ) {f : Plane2 → ℝ}
    (hf : Integrable f (volume.restrict (stripRect L l_lo l_hi))) :
    ∫ p in stripRect L l_lo l_hi, f p =
      ∫ y in Ioo l_lo l_hi, ∫ x in Ioo 0 L, f (pt2 x y) := by
  have hmp := measurePreserving_plane2ToProd_stripRect L l_lo l_hi
  have hf' : Integrable (fun z : ℝ × ℝ ↦ f (plane2ToProd.symm z))
      ((volume.restrict (Ioo 0 L)).prod (volume.restrict (Ioo l_lo l_hi))) :=
    (hmp.symm.integrable_comp_emb plane2ToProd.symm.measurableEmbedding).mpr hf
  have h1 : ∫ p in stripRect L l_lo l_hi, f p =
      ∫ z, f (plane2ToProd.symm z) ∂((volume.restrict (Ioo 0 L)).prod
        (volume.restrict (Ioo l_lo l_hi))) := by
    rw [← hmp.symm.integral_comp' (g := f)]
  rw [h1, MeasureTheory.integral_prod_symm _ hf']
  simp_rw [plane2ToProd_symm_apply]

/-- Volume of the rectangular strip `stripRect L l_lo l_hi` when `0 < L`. -/
theorem volume_stripRect_eq (L l_lo l_hi : ℝ) (hL : 0 < L) :
    volume (stripRect L l_lo l_hi) = ENNReal.ofReal (L * (l_hi - l_lo)) := by
  have hmp := measurePreserving_plane2ToProd_stripRect L l_lo l_hi
  have h1 : volume (stripRect L l_lo l_hi) =
      ((volume.restrict (Ioo 0 L)).prod (volume.restrict (Ioo l_lo l_hi))) univ := by
    have hpre := hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet
    rwa [preimage_univ, Measure.restrict_apply_univ] at hpre
  rw [h1, ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
    Measure.restrict_apply_univ, Real.volume_Ioo, Real.volume_Ioo, sub_zero,
    ENNReal.ofReal_mul hL.le]

/-! ### 2. Bounded Horizontal Square-Root Dirichlet Laplacian `√(-Δ_x)` -/

private def modalCosCoeff {L l_lo l_hi s : ℝ}
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (k : ℕ)
    (u : StripSobolev L l_lo l_hi s) (y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..L,
    fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u) (pt2 t y) e1Plane *
      dirCosL L k t

private lemma continuous_modalCosCoeff {L l_lo l_hi s : ℝ} (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (k : ℕ)
    (u : StripSobolev L l_lo l_hi s) : Continuous (modalCosCoeff k u) := by
  have hc : Continuous (fun p : ℝ × ℝ ↦
      fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u) (pt2 p.2 p.1) e1Plane *
        dirCosL L k p.2) :=
    ((c2Ext_fderiv_continuous hs _ u e1Plane).comp
      (((continuous_snd.smul continuous_const).add (continuous_fst.smul continuous_const)).congr
        fun p ↦ (pt2_eq_add_smul p.2 p.1).symm)).mul ((continuous_dirCosL L k).comp continuous_snd)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 L

private lemma sliceDerivX_memLp {L l_lo l_hi s : ℝ} (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (u : StripSobolev L l_lo l_hi s) (y : ℝ) :
    MemLp (fun t ↦ fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u) (pt2 t y) e1Plane)
      2 (volume.restrict (Ioo 0 L)) :=
  ((c2Ext_fderiv_continuous hs _ u e1Plane).comp (continuous_pt2_left y)).continuousOn
    |>.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2

private def sliceDerivXToLp {L l_lo l_hi s : ℝ} (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (u : StripSobolev L l_lo l_hi s) (y : ℝ) :
    IntervalL2 L :=
  (sliceDerivX_memLp hs u y).toLp _

private lemma slice_norm_le {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (u : StripSobolev L l_lo l_hi s) (y : ℝ) :
    ‖sliceDerivXToLp hs u y‖ ≤ √L * (c2ExtSobolevConst hs * ‖u‖) := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 L)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have h1 := (sliceDerivX_memLp hs u y).norm_toLp_le_measureReal_rpow_mul
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    (M := c2ExtSobolevConst hs * ‖u‖) (by
      rw [ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun t _ ↦ by
        have hb := (c2Ext_bounds hs (stripRect L l_lo l_hi) u (pt2 t y) e1Plane e1Plane).2.1
        simpa only [norm_e1Plane, mul_one, Real.norm_eq_abs] using hb)
  rw [measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hL.le,
    ENNReal.toReal_ofNat, ← one_div, ← Real.sqrt_eq_rpow] at h1
  exact h1

private lemma modalCosCoeff_eq_inner {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (k : ℕ)
    (u : StripSobolev L l_lo l_hi s) (y : ℝ) :
    modalCosCoeff k u y = inner ℝ (dirCosL_L2 hL k) (sliceDerivXToLp hs u y) := by
  rw [L2.inner_def, modalCosCoeff, intervalIntegral.integral_of_le hL.le,
    integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [dirCosL_L2_ae_eq hL k, (sliceDerivX_memLp hs u y).coeFn_toLp] with t hcos hsl
  change _ = inner ℝ ((dirCosL_L2 hL k : ℝ → ℝ) t)
    (((sliceDerivX_memLp hs u y).toLp _ : ℝ → ℝ) t)
  rw [hcos, hsl, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]

private lemma modalCosCoeff_bound {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (k : ℕ)
    (u : StripSobolev L l_lo l_hi s) (y : ℝ) :
    |modalCosCoeff k u y| ≤ √L * (c2ExtSobolevConst hs * ‖u‖) := by
  rw [modalCosCoeff_eq_inner hL hs k u y]
  have hcs : |inner ℝ (dirCosL_L2 hL k) (sliceDerivXToLp hs u y)| ≤
      ‖sliceDerivXToLp hs u y‖ := by
    simpa only [(dirCosL_intervalL2 hL).1 k, one_mul] using
      abs_real_inner_le_norm (dirCosL_L2 hL k) (sliceDerivXToLp hs u y)
  exact hcs.trans (slice_norm_le hL hs u y)

private lemma modalTerm_memLp {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (k : ℕ)
    (u : StripSobolev L l_lo l_hi s) :
    MemLp (fun p : Plane2 ↦ modalCosCoeff k u (p 1) * dirSineL L k (p 0))
      2 (volume.restrict (stripRect L l_lo l_hi)) := by
  have : IsFiniteMeasure (volume.restrict (stripRect L l_lo l_hi)) :=
    isFiniteMeasure_restrict.mpr (volume_stripRect_lt_top L l_lo l_hi).ne
  have hc : Continuous (fun p : Plane2 ↦ modalCosCoeff k u (p 1) * dirSineL L k (p 0)) :=
    ((continuous_modalCosCoeff hs k u).comp (EuclideanSpace.proj 1).continuous).mul
      ((continuous_dirSineL L k).comp (EuclideanSpace.proj 0).continuous)
  refine MemLp.of_bound hc.aestronglyMeasurable
    (√L * (c2ExtSobolevConst hs * ‖u‖) * √(2 / L)) (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, dirSineL_eq_sin hL, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have h1 := modalCosCoeff_bound hL hs k u (p 1)
  have h2 : √(2 / L) * |Real.sin (((k : ℝ) + 1) * Real.pi / L * p 0)| ≤ √(2 / L) := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.sqrt_nonneg _)
  exact mul_le_mul h1 h2 (by positivity) (by have := c2ExtSobolevConst_pos hs; positivity)

private def modalTermL2 {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (k : ℕ)
    (u : StripSobolev L l_lo l_hi s) : StripL2 L l_lo l_hi :=
  (modalTerm_memLp hL hs k u).toLp _

private lemma modalTermL2_ae_eq {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (k : ℕ)
    (u : StripSobolev L l_lo l_hi s) :
    (modalTermL2 hL hs k u : Plane2 → ℝ) =ᵐ[volume.restrict (stripRect L l_lo l_hi)]
      fun p ↦ modalCosCoeff k u (p 1) * dirSineL L k (p 0) :=
  (modalTerm_memLp hL hs k u).coeFn_toLp

private lemma inner_modalTermL2 {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (j k : ℕ)
    (u : StripSobolev L l_lo l_hi s) :
    inner ℝ (modalTermL2 hL hs j u) (modalTermL2 hL hs k u) =
      if j = k then ∫ y in Ioo l_lo l_hi, (modalCosCoeff j u y) ^ 2 else 0 := by
  rw [L2.inner_def]
  have hcongr : ∫ p in stripRect L l_lo l_hi,
      inner ℝ ((modalTermL2 hL hs j u : Plane2 → ℝ) p) ((modalTermL2 hL hs k u : Plane2 → ℝ) p) =
      ∫ p in stripRect L l_lo l_hi,
        (modalCosCoeff j u (p 1) * dirSineL L j (p 0)) *
          (modalCosCoeff k u (p 1) * dirSineL L k (p 0)) := by
    refine integral_congr_ae ?_
    filter_upwards [modalTermL2_ae_eq hL hs j u, modalTermL2_ae_eq hL hs k u] with p hj hk
    rw [hj, hk, RCLike.inner_apply, starRingEnd_apply, star_trivial]; ring
  have hint : Integrable (fun p : Plane2 ↦
      (modalCosCoeff j u (p 1) * dirSineL L j (p 0)) *
        (modalCosCoeff k u (p 1) * dirSineL L k (p 0)))
      (volume.restrict (stripRect L l_lo l_hi)) :=
    (modalTerm_memLp hL hs j u).integrable_mul (modalTerm_memLp hL hs k u)
  rw [hcongr, integral_stripRect_eq_iterated L l_lo l_hi hint]
  have hslice : ∀ y : ℝ, ∫ x in Ioo 0 L,
      (modalCosCoeff j u (pt2 x y 1) * dirSineL L j (pt2 x y 0)) *
        (modalCosCoeff k u (pt2 x y 1) * dirSineL L k (pt2 x y 0)) =
      (modalCosCoeff j u y * modalCosCoeff k u y) * (if j = k then 1 else 0) := fun y ↦ by
    have heq : (fun x ↦ (modalCosCoeff j u (pt2 x y 1) * dirSineL L j (pt2 x y 0)) *
        (modalCosCoeff k u (pt2 x y 1) * dirSineL L k (pt2 x y 0))) =
        fun x ↦ (modalCosCoeff j u y * modalCosCoeff k u y) *
          (dirSineL L j x * dirSineL L k x) := funext fun x ↦ by
      simp only [pt2_zero, pt2_one]; ring
    rw [heq, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hL.le, integral_dirSineL_mul_dirSineL hL j k]
  simp_rw [hslice]
  split_ifs with hjk
  · subst hjk; simp only [mul_one, sq]
  · simp only [mul_zero, integral_zero]

private lemma modalTermL2_summable_and_bound {L l_lo l_hi s : ℝ} (hL : 0 < L)
    (hl : l_lo < l_hi) (hs : 3 < s) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u : StripSobolev L l_lo l_hi s) :
    Summable (fun k ↦ modalTermL2 hL hs k u) ∧
      ‖∑' k, modalTermL2 hL hs k u‖ ≤
        √(L * (l_hi - l_lo)) * c2ExtSobolevConst hs * ‖u‖ := by
  have horth : Pairwise fun i j ↦
      inner ℝ (modalTermL2 hL hs i u) (modalTermL2 hL hs j u) = 0 := fun i j hij ↦ by
    dsimp only
    rw [inner_modalTermL2 hL hs i j u, ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
  have hnorm_sq : ∀ k, ‖modalTermL2 hL hs k u‖ ^ 2 =
      ∫ y in Ioo l_lo l_hi, (modalCosCoeff k u y) ^ 2 := fun k ↦ by
    rw [← real_inner_self_eq_norm_sq (modalTermL2 hL hs k u),
      inner_modalTermL2 hL hs k k u]
    simp only [↓reduceIte]
  have hfin : ∀ F : Finset ℕ, ∑ k ∈ F, ‖modalTermL2 hL hs k u‖ ^ 2 ≤
      (√(L * (l_hi - l_lo)) * c2ExtSobolevConst hs * ‖u‖) ^ 2 := fun F ↦ by
    simp_rw [hnorm_sq]
    have hint : ∀ k ∈ F, IntegrableOn (fun y ↦ (modalCosCoeff k u y) ^ 2) (Ioo l_lo l_hi) :=
      fun k _ ↦ ((continuous_modalCosCoeff hs k u).pow 2).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    rw [← MeasureTheory.integral_finsetSum F hint]
    have hpt : ∀ y ∈ Ioo l_lo l_hi, ∑ k ∈ F, (modalCosCoeff k u y) ^ 2 ≤
        L * (c2ExtSobolevConst hs * ‖u‖) ^ 2 := fun y _ ↦ by
      have hcoeff : ∀ k, (modalCosCoeff k u y) ^ 2 =
          ‖inner ℝ (dirCosL_L2 hL k) (sliceDerivXToLp hs u y)‖ ^ 2 := fun k ↦ by
        rw [modalCosCoeff_eq_inner hL hs k u y, Real.norm_eq_abs, sq_abs]
      simp_rw [hcoeff]
      have hsl := slice_norm_le hL hs u y
      have hC_nn : 0 ≤ c2ExtSobolevConst hs * ‖u‖ :=
        mul_nonneg (c2ExtSobolevConst_pos hs).le (norm_nonneg _)
      calc ∑ k ∈ F, ‖inner ℝ (dirCosL_L2 hL k) (sliceDerivXToLp hs u y)‖ ^ 2
          ≤ ‖sliceDerivXToLp hs u y‖ ^ 2 :=
            (dirCosL_intervalL2 hL).sum_inner_products_le (sliceDerivXToLp hs u y)
        _ ≤ (√L * (c2ExtSobolevConst hs * ‖u‖)) ^ 2 :=
            (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hsl
        _ = L * (c2ExtSobolevConst hs * ‖u‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hL.le]
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ L * (c2ExtSobolevConst hs * ‖u‖) ^ 2)
        (Ioo l_lo l_hi) := by
      have : IsFiniteMeasure (volume.restrict (Ioo l_lo l_hi)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    calc ∫ y in Ioo l_lo l_hi, ∑ k ∈ F, (modalCosCoeff k u y) ^ 2
        ≤ ∫ _ in Ioo l_lo l_hi, L * (c2ExtSobolevConst hs * ‖u‖) ^ 2 :=
          setIntegral_mono_on (integrable_finsetSum F hint) hconst_int measurableSet_Ioo hpt
      _ = (l_hi - l_lo) * (L * (c2ExtSobolevConst hs * ‖u‖) ^ 2) := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
            ENNReal.toReal_ofReal (sub_pos.mpr hl).le]
      _ = (√(L * (l_hi - l_lo)) * c2ExtSobolevConst hs * ‖u‖) ^ 2 := by
          rw [mul_pow (c2ExtSobolevConst hs)]
          conv_rhs => rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos hL (sub_pos.mpr hl)).le]
          ring
  have hsum_sq := summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
  have ⟨hsum, hnorm⟩ := summable_and_norm_sq_of_pairwise_orth horth hsum_sq
  have hC_nn := (c2ExtSobolevConst_pos hs).le
  exact ⟨hsum, (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    (hnorm.trans_le (hsum_sq.tsum_le_of_sum_le hfin))⟩

/-- Bounded horizontal square-root Dirichlet Laplacian `√(-Δ_x)` from `StripSobolev` to
`StripL2` via the cosine-to-sine spectral series. -/
def sqrtNegLapXCLM {L l_lo l_hi s : ℝ} (hL : 0 < L) (hl : l_lo < l_hi) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :
    StripSobolev L l_lo l_hi s →L[ℝ] StripL2 L l_lo l_hi :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ∑' k, modalTermL2 hL hs k u
      map_add' := fun u v ↦ by
        rw [← (modalTermL2_summable_and_bound hL hl hs u).1.tsum_add
          (modalTermL2_summable_and_bound hL hl hs v).1]
        refine tsum_congr fun k ↦ ?_
        rw [Lp.ext_iff]
        filter_upwards [modalTermL2_ae_eq hL hs k (u + v),
          Lp.coeFn_add (modalTermL2 hL hs k u) (modalTermL2 hL hs k v),
          modalTermL2_ae_eq hL hs k u, modalTermL2_ae_eq hL hs k v] with p h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4, ← add_mul]
        congr 1
        simp only [modalCosCoeff]
        have hi : ∀ z : StripSobolev L l_lo l_hi s, IntervalIntegrable (fun t ↦
            fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) z) (pt2 t (p 1)) e1Plane *
              dirCosL L k t) volume 0 L := fun z ↦
          (((c2Ext_fderiv_continuous hs _ z e1Plane).comp (continuous_pt2_left (p 1))).mul
            (continuous_dirCosL L k)).intervalIntegrable _ _
        rw [← intervalIntegral.integral_add (hi u) (hi v)]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [c2Ext_fderiv_add hs]; ring
      map_smul' := fun c u ↦ by
        dsimp only [RingHom.id_apply]
        rw [← (modalTermL2_summable_and_bound hL hl hs u).1.tsum_const_smul c]
        refine tsum_congr fun k ↦ ?_
        rw [Lp.ext_iff]
        filter_upwards [modalTermL2_ae_eq hL hs k (c • u),
          Lp.coeFn_smul c (modalTermL2 hL hs k u), modalTermL2_ae_eq hL hs k u] with p h1 h2 h3
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
        have hc : modalCosCoeff k (c • u) (p 1) = c * modalCosCoeff k u (p 1) := by
          simp only [modalCosCoeff, c2Ext_fderiv_smul hs, mul_assoc,
            intervalIntegral.integral_const_mul]
        rw [hc]; ring }
    (√(L * (l_hi - l_lo)) * c2ExtSobolevConst hs)
    (fun u ↦ (modalTermL2_summable_and_bound hL hl hs u).2)

/-- Horizontal modal projection of `sqrtNegLapXCLM`: for a.e. `y ∈ (l_lo, l_hi)`, projecting
`sqrtNegLapXCLM u` against `dirSineL L k` yields `√(dirEigVal L k)` times the `k`-th sine mode of
`u(·, y)` whenever `u` vanishes on the lateral walls `x = 0` and `x = L`. -/
theorem integral_slice_sqrtNegLapXCLM_mul_dirSineL {L l_lo l_hi s : ℝ} (hL : 0 < L)
    (hl : l_lo < l_hi) (hs : 3 < s) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u : StripSobolev L l_lo l_hi s) (k : ℕ)
    (hlat : ∀ y ∈ Ioo l_lo l_hi,
      FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u (pt2 0 y) = 0 ∧
        FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u (pt2 L y) = 0) :
    ∀ᵐ y ∂volume.restrict (Ioo l_lo l_hi),
      ∫ x in (0 : ℝ)..L,
          (sqrtNegLapXCLM hL hl hs u : Plane2 → ℝ) (pt2 x y) * dirSineL L k x =
        √(dirEigVal L k) *
          ∫ x in (0 : ℝ)..L,
            FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u (pt2 x y) * dirSineL L k x := by
  let S : StripL2 L l_lo l_hi := sqrtNegLapXCLM hL hl hs u
  have hS_int : Integrable (fun p : Plane2 ↦ (S : Plane2 → ℝ) p * dirSineL L k (p 0))
      (volume.restrict (stripRect L l_lo l_hi)) := by
    have hsin_mem : MemLp (fun p : Plane2 ↦ dirSineL L k (p 0)) 2
        (volume.restrict (stripRect L l_lo l_hi)) := by
      have : IsFiniteMeasure (volume.restrict (stripRect L l_lo l_hi)) :=
        isFiniteMeasure_restrict.mpr (volume_stripRect_lt_top L l_lo l_hi).ne
      refine MemLp.of_bound ((continuous_dirSineL L k).comp
        (EuclideanSpace.proj 0).continuous).aestronglyMeasurable √(2 / L)
        (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, dirSineL_eq_sin hL, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.sqrt_nonneg _)
    exact (Lp.memLp S).integrable_mul hsin_mem
  have hmp := measurePreserving_plane2ToProd_stripRect L l_lo l_hi
  have hprod_int : Integrable (fun z : ℝ × ℝ ↦ (S : Plane2 → ℝ) (pt2 z.1 z.2) * dirSineL L k z.1)
      ((volume.restrict (Ioo 0 L)).prod (volume.restrict (Ioo l_lo l_hi))) := by
    have h1 := (hmp.symm.integrable_comp_emb plane2ToProd.symm.measurableEmbedding).mpr hS_int
    simpa only [Function.comp_def, plane2ToProd_symm_apply, pt2_zero] using h1
  have hlhs_int : Integrable
      (fun y : ℝ ↦ ∫ x in Ioo 0 L, (S : Plane2 → ℝ) (pt2 x y) * dirSineL L k x)
      (volume.restrict (Ioo l_lo l_hi)) := hprod_int.integral_prod_right
  have hrhs_int : Integrable (modalCosCoeff k u) (volume.restrict (Ioo l_lo l_hi)) :=
    (continuous_modalCosCoeff hs k u).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hae_cos : (fun y : ℝ ↦ ∫ x in Ioo 0 L, (S : Plane2 → ℝ) (pt2 x y) * dirSineL L k x) =ᵐ[
      volume.restrict (Ioo l_lo l_hi)] modalCosCoeff k u := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hlhs_int hrhs_int fun A hA _ ↦ ?_
    let ψ_fn : Plane2 → ℝ := fun p ↦ A.indicator (fun _ ↦ (1 : ℝ)) (p 1) * dirSineL L k (p 0)
    have hψ_mem : MemLp ψ_fn 2 (volume.restrict (stripRect L l_lo l_hi)) := by
      have : IsFiniteMeasure (volume.restrict (stripRect L l_lo l_hi)) :=
        isFiniteMeasure_restrict.mpr (volume_stripRect_lt_top L l_lo l_hi).ne
      have hmeas : AEStronglyMeasurable ψ_fn (volume.restrict (stripRect L l_lo l_hi)) :=
        (((measurable_const.indicator hA).comp
          (EuclideanSpace.proj 1).continuous.measurable).mul
          ((continuous_dirSineL L k).measurable.comp
            (EuclideanSpace.proj 0).continuous.measurable)).aestronglyMeasurable
      refine MemLp.of_bound hmeas √(2 / L) (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, dirSineL_eq_sin hL, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      have h1 : |A.indicator (fun _ ↦ (1 : ℝ)) (p 1)| ≤ 1 := by
        by_cases h : p 1 ∈ A <;> simp [h]
      have h2 : √(2 / L) * |Real.sin (((k : ℝ) + 1) * Real.pi / L * p 0)| ≤ √(2 / L) := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.sqrt_nonneg _)
      simpa only [one_mul] using mul_le_mul h1 h2 (by positivity) zero_le_one
    let ψ : StripL2 L l_lo l_hi := hψ_mem.toLp ψ_fn
    have hψ_ae : (ψ : Plane2 → ℝ) =ᵐ[volume.restrict (stripRect L l_lo l_hi)] ψ_fn :=
      hψ_mem.coeFn_toLp
    have hinner_S : inner ℝ ψ S = ∫ y in A, (∫ x in Ioo 0 L,
        (S : Plane2 → ℝ) (pt2 x y) * dirSineL L k x) ∂volume.restrict (Ioo l_lo l_hi) := by
      rw [L2.inner_def]
      have hc1 : ∫ p in stripRect L l_lo l_hi, inner ℝ ((ψ : Plane2 → ℝ) p) ((S : Plane2 → ℝ) p) =
          ∫ p in stripRect L l_lo l_hi,
            A.indicator (fun _ ↦ (1 : ℝ)) (p 1) * ((S : Plane2 → ℝ) p * dirSineL L k (p 0)) := by
        refine integral_congr_ae ?_
        filter_upwards [hψ_ae] with p hp
        rw [hp, RCLike.inner_apply, starRingEnd_apply, star_trivial]; dsimp only [ψ_fn]; ring
      have hint_S : Integrable (fun p : Plane2 ↦
          A.indicator (fun _ ↦ (1 : ℝ)) (p 1) * ((S : Plane2 → ℝ) p * dirSineL L k (p 0)))
          (volume.restrict (stripRect L l_lo l_hi)) :=
        (hψ_mem.integrable_mul (Lp.memLp S)).congr (Eventually.of_forall fun p ↦ by
          rw [Pi.mul_apply]; dsimp only [ψ_fn]; ring)
      rw [hc1, integral_stripRect_eq_iterated L l_lo l_hi hint_S, ← integral_indicator hA]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ A <;> simp [hy]
    have hinner_term : ∀ j, inner ℝ ψ (modalTermL2 hL hs j u) =
        if j = k then ∫ y in A, modalCosCoeff k u y ∂volume.restrict (Ioo l_lo l_hi) else 0 := by
      intro j
      rw [L2.inner_def]
      have hc1 : ∫ p in stripRect L l_lo l_hi,
          inner ℝ ((ψ : Plane2 → ℝ) p) ((modalTermL2 hL hs j u : Plane2 → ℝ) p) =
          ∫ p in stripRect L l_lo l_hi,
            (A.indicator (fun _ ↦ (1 : ℝ)) (p 1) * modalCosCoeff j u (p 1)) *
              (dirSineL L k (p 0) * dirSineL L j (p 0)) := by
        refine integral_congr_ae ?_
        filter_upwards [hψ_ae, modalTermL2_ae_eq hL hs j u] with p hp hj
        rw [hp, hj, RCLike.inner_apply, starRingEnd_apply, star_trivial]
        dsimp only [ψ_fn]; ring
      have hint_j : Integrable (fun p : Plane2 ↦
          (A.indicator (fun _ ↦ (1 : ℝ)) (p 1) * modalCosCoeff j u (p 1)) *
            (dirSineL L k (p 0) * dirSineL L j (p 0)))
          (volume.restrict (stripRect L l_lo l_hi)) :=
        (hψ_mem.integrable_mul (modalTerm_memLp hL hs j u)).congr (Eventually.of_forall fun p ↦ by
          rw [Pi.mul_apply]; dsimp only [ψ_fn]; ring)
      rw [hc1, integral_stripRect_eq_iterated L l_lo l_hi hint_j]
      have hslice : ∀ y : ℝ, ∫ x in Ioo 0 L,
          (A.indicator (fun _ ↦ (1 : ℝ)) (pt2 x y 1) * modalCosCoeff j u (pt2 x y 1)) *
            (dirSineL L k (pt2 x y 0) * dirSineL L j (pt2 x y 0)) =
          (A.indicator (fun _ ↦ (1 : ℝ)) y * modalCosCoeff j u y) * (if k = j then 1 else 0) :=
        fun y ↦ by
          simp only [pt2_zero, pt2_one]
          rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hL.le, integral_dirSineL_mul_dirSineL hL k j]
      simp_rw [hslice]
      by_cases hjk : j = k
      · subst hjk
        simp only [ite_true, mul_one, ← integral_indicator hA]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        by_cases hy : y ∈ A <;> simp [hy]
      · have hkj : k ≠ j := fun h ↦ hjk h.symm
        simp only [hjk, hkj, ite_false, mul_zero, integral_zero]
    have hS_tsum : S = ∑' j, modalTermL2 hL hs j u := by
      dsimp only [S]; rw [sqrtNegLapXCLM]; rfl
    have hsum_eq : inner ℝ ψ S = ∑' j, inner ℝ ψ (modalTermL2 hL hs j u) := by
      rw [hS_tsum, ← innerSL_apply_apply ℝ ψ,
        (innerSL ℝ ψ).map_tsum (modalTermL2_summable_and_bound hL hl hs u).1]
      simp_rw [innerSL_apply_apply]
    rw [hinner_S] at hsum_eq
    simp_rw [hinner_term] at hsum_eq
    rw [tsum_ite_eq] at hsum_eq
    exact hsum_eq
  filter_upwards [hae_cos, ae_restrict_mem measurableSet_Ioo] with y hy hy_mem
  rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo, hy]
  have hcd := FractionalSobolev.contDiff_c2Ext (plane2_finrank_div_two_lt_sub_two hs)
    (stripRect L l_lo l_hi) u
  have hder : ∀ t, HasDerivAt
      (fun x ↦ FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u (pt2 x y))
      (fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u) (pt2 t y) e1Plane) t :=
    fun t ↦ by
      have hpt : HasDerivAt (fun x : ℝ ↦ pt2 x y) e1Plane t :=
        (((hasDerivAt_id t).smul_const e1Plane).add_const (y • e2Plane)).congr_of_eventuallyEq
          (Eventually.of_forall fun r ↦ pt2_eq_add_smul r y) |>.congr_deriv (one_smul ℝ e1Plane)
      exact (hcd.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt t hpt
  have heq_d : modalCosCoeff k u y = ∫ t in (0 : ℝ)..L,
      deriv (fun x ↦ FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u (pt2 x y)) t *
        dirCosL L k t :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [(hder t).deriv]
  rw [heq_d]
  refine integral_deriv_mul_dirCosL hL k (fun t _ ↦ (hder t).deriv ▸ hder t) ?_
    (hlat y hy_mem).1 (hlat y hy_mem).2
  have hcont : Continuous
      (deriv fun x ↦ FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u (pt2 x y)) := by
    have : (deriv fun x ↦ FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u (pt2 x y)) =
        fun t ↦ fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u) (pt2 t y) e1Plane :=
      funext fun t ↦ (hder t).deriv
    rw [this]; exact (c2Ext_fderiv_continuous hs _ u e1Plane).comp (continuous_pt2_left y)
  exact hcont.continuousOn

/-- Every Neumann cosine mode `dirCosL L k` has zero mean over `[0, L]`. -/
theorem integral_dirCosL_eq_zero {L : ℝ} (hL : 0 < L) (k : ℕ) :
    ∫ x in (0 : ℝ)..L, dirCosL L k x = 0 := by
  have hder : ∀ x ∈ uIcc (0 : ℝ) L,
      HasDerivAt (fun t ↦ (√(dirEigVal L k))⁻¹ * dirSineL L k t) (dirCosL L k x) x := by
    intro x _
    have hfreq : HasDerivAt (fun t : ℝ ↦ ((k : ℝ) + 1) * Real.pi / L * t)
        (((k : ℝ) + 1) * Real.pi / L) x :=
      ((hasDerivAt_id x).const_mul (((k : ℝ) + 1) * Real.pi / L)).congr_deriv (mul_one _)
    have hsin : HasDerivAt (dirSineL L k) (√(dirEigVal L k) * dirCosL L k x) x := by
      have heq : dirSineL L k =
          fun t ↦ √(2 / L) * Real.sin (((k : ℝ) + 1) * Real.pi / L * t) :=
        funext (dirSineL_eq_sin hL k)
      rw [heq]
      refine (((Real.hasDerivAt_sin _).comp x hfreq).const_mul (√(2 / L))).congr_deriv ?_
      rw [sqrt_dirEigVal hL, dirCosL_def]; ring
    have hrt : √(dirEigVal L k) ≠ 0 := (Real.sqrt_pos.mpr (dirEigVal_pos hL k)).ne'
    refine (hsin.const_mul (√(dirEigVal L k))⁻¹).congr_deriv ?_
    rw [← mul_assoc, inv_mul_cancel₀ hrt, one_mul]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((continuous_dirCosL L k).intervalIntegrable 0 L)
  have h0 : dirSineL L k 0 = 0 := by
    rw [dirSineL_eq_sin hL, mul_zero, Real.sin_zero, mul_zero]
  have hLval : dirSineL L k L = 0 := by
    rw [dirSineL_eq_sin hL, div_mul_cancel₀ _ hL.ne']
    have hsin : Real.sin (((k : ℝ) + 1) * Real.pi) = 0 := by
      simpa only [Nat.cast_add, Nat.cast_one] using Real.sin_nat_mul_pi (k + 1)
    rw [hsin, mul_zero]
  rw [hftc, hLval, h0, mul_zero, sub_self]

/-- If `∂_x u(·, y)` is constant along `[0, L]` for each `y ∈ (l_lo, l_hi)`, then
`sqrtNegLapXCLM u = 0` in `StripL2`. -/
theorem sqrtNegLapXCLM_eq_zero_of_partialX_const_in_x {L l_lo l_hi s : ℝ} (hL : 0 < L)
    (hl : l_lo < l_hi) (hs : 3 < s) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {u : StripSobolev L l_lo l_hi s}
    (hconst : ∀ y ∈ Ioo l_lo l_hi, ∃ c : ℝ, ∀ x ∈ Icc 0 L,
      fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u) (pt2 x y) e1Plane = c) :
    sqrtNegLapXCLM hL hl hs u = 0 := by
  have hterm : ∀ k : ℕ, modalTermL2 hL hs k u = 0 := fun k ↦ by
    rw [Lp.ext_iff]
    filter_upwards [modalTermL2_ae_eq hL hs k u, Lp.coeFn_zero ℝ 2 _,
      ae_restrict_mem (measurableSet_stripRect L l_lo l_hi)] with p hp hz hmem
    rw [mem_stripRect_iff] at hmem
    obtain ⟨c, hc⟩ := hconst (p 1) hmem.2
    have hcoeff : modalCosCoeff k u (p 1) = 0 := by
      dsimp only [modalCosCoeff]
      have hcongr : ∫ t in (0 : ℝ)..L,
          fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u) (pt2 t (p 1)) e1Plane *
            dirCosL L k t = ∫ t in (0 : ℝ)..L, c * dirCosL L k t :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le hL.le] at ht
          rw [hc t ht]
      rw [hcongr, intervalIntegral.integral_const_mul, integral_dirCosL_eq_zero hL k, mul_zero]
    rw [hp, hz, Pi.zero_apply, hcoeff, zero_mul]
  rw [sqrtNegLapXCLM]
  change ∑' k, modalTermL2 hL hs k u = 0
  simp_rw [hterm, tsum_zero]

private lemma sliceDerivXX_memLp {L l_lo l_hi s : ℝ} (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (u : StripSobolev L l_lo l_hi s) (y : ℝ) :
    MemLp (fun t ↦ fderiv ℝ (fun q ↦
        fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u) q e1Plane)
      (pt2 t y) e1Plane) 2 (volume.restrict (Ioo 0 L)) :=
  ((c2Ext_fderiv2_continuous hs _ u e1Plane e1Plane).comp
    (continuous_pt2_left y)).continuousOn.memLp_restrict_of_subset_isCompact
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2

private def sliceDerivXXToLp {L l_lo l_hi s : ℝ} (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (u : StripSobolev L l_lo l_hi s) (y : ℝ) :
    IntervalL2 L :=
  (sliceDerivXX_memLp hs u y).toLp _

private lemma sliceDerivXX_norm_le {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (u : StripSobolev L l_lo l_hi s) (y : ℝ) :
    ‖sliceDerivXXToLp hs u y‖ ≤ √L * (c2ExtSobolevConst hs * ‖u‖) := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 L)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have h1 := (sliceDerivXX_memLp hs u y).norm_toLp_le_measureReal_rpow_mul
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    (M := c2ExtSobolevConst hs * ‖u‖) (by
      rw [ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun t _ ↦ by
        have hb := (c2Ext_bounds hs (stripRect L l_lo l_hi) u (pt2 t y) e1Plane e1Plane).2.2
        simpa only [norm_e1Plane, mul_one, Real.norm_eq_abs] using hb)
  rw [measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hL.le,
    ENNReal.toReal_ofNat, ← one_div, ← Real.sqrt_eq_rpow] at h1
  exact h1

private lemma modalCosCoeff_eq_neg_inv_sqrt_inner {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (k : ℕ)
    (u : StripSobolev L l_lo l_hi s) (y : ℝ) :
    modalCosCoeff k u y =
      -(√(dirEigVal L k))⁻¹ * inner ℝ (dirSineL_L2 hL k) (sliceDerivXXToLp hs u y) := by
  let F : ℝ → ℝ := fun t ↦
    fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u) (pt2 t y) e1Plane
  let F' : ℝ → ℝ := fun t ↦ fderiv ℝ (fun q ↦
    fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u) q e1Plane) (pt2 t y) e1Plane
  let G : ℝ → ℝ := fun t ↦ (√(dirEigVal L k))⁻¹ * dirSineL L k t
  have hcd := FractionalSobolev.contDiff_c2Ext (plane2_finrank_div_two_lt_sub_two hs)
    (stripRect L l_lo l_hi) u
  have hF1 : ContDiff ℝ 1 (fun q ↦ fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u) q
      e1Plane) :=
    (hcd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
  have hF_der : ∀ t ∈ uIcc (0 : ℝ) L, HasDerivAt F (F' t) t := fun t _ ↦ by
    have hpt : HasDerivAt (fun r : ℝ ↦ pt2 r y) e1Plane t :=
      (((hasDerivAt_id t).smul_const e1Plane).add_const (y • e2Plane)).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ pt2_eq_add_smul r y) |>.congr_deriv (one_smul ℝ e1Plane)
    exact (hF1.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp_hasDerivAt t hpt
  have hG_der : ∀ t ∈ uIcc (0 : ℝ) L, HasDerivAt G (dirCosL L k t) t := fun t _ ↦ by
    have hfreq : HasDerivAt (fun r : ℝ ↦ ((k : ℝ) + 1) * Real.pi / L * r)
        (((k : ℝ) + 1) * Real.pi / L) t :=
      ((hasDerivAt_id t).const_mul (((k : ℝ) + 1) * Real.pi / L)).congr_deriv (mul_one _)
    have hsin : HasDerivAt (dirSineL L k) (√(dirEigVal L k) * dirCosL L k t) t := by
      have heq : dirSineL L k = fun r ↦ √(2 / L) * Real.sin (((k : ℝ) + 1) * Real.pi / L * r) :=
        funext (dirSineL_eq_sin hL k)
      rw [heq]
      refine (((Real.hasDerivAt_sin _).comp t hfreq).const_mul (√(2 / L))).congr_deriv ?_
      rw [sqrt_dirEigVal hL, dirCosL_def]; ring
    have hrt : √(dirEigVal L k) ≠ 0 := (Real.sqrt_pos.mpr (dirEigVal_pos hL k)).ne'
    refine (hsin.const_mul (√(dirEigVal L k))⁻¹).congr_deriv ?_
    rw [← mul_assoc, inv_mul_cancel₀ hrt, one_mul]
  have hF'_cont : Continuous F' :=
    (c2Ext_fderiv2_continuous hs _ u e1Plane e1Plane).comp (continuous_pt2_left y)
  have hG0 : G 0 = 0 := by
    simp only [G, dirSineL_eq_sin hL, mul_zero, Real.sin_zero]
  have hGL : G L = 0 := by
    have hsin : Real.sin (((k : ℝ) + 1) * Real.pi) = 0 := by
      simpa only [Nat.cast_add, Nat.cast_one] using Real.sin_nat_mul_pi (k + 1)
    simp only [G, dirSineL_eq_sin hL, div_mul_cancel₀ _ hL.ne', hsin, mul_zero]
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub hF_der hG_der
    (hF'_cont.intervalIntegrable 0 L) ((continuous_dirCosL L k).intervalIntegrable 0 L)
  have hint1 : IntervalIntegrable (fun t ↦ F' t * G t) volume 0 L :=
    (hF'_cont.mul (continuous_const.mul (continuous_dirSineL L k))).intervalIntegrable 0 L
  have hint2 : IntervalIntegrable (fun t ↦ F t * dirCosL L k t) volume 0 L :=
    (((c2Ext_fderiv_continuous hs _ u e1Plane).comp (continuous_pt2_left y)).mul
      (continuous_dirCosL L k)).intervalIntegrable 0 L
  rw [hG0, hGL, mul_zero, mul_zero, sub_self, intervalIntegral.integral_add hint1 hint2] at hibp
  have hmodal : modalCosCoeff k u y = -∫ t in (0 : ℝ)..L, F' t * G t :=
    eq_neg_of_add_eq_zero_right hibp
  have hinner : inner ℝ (dirSineL_L2 hL k) (sliceDerivXXToLp hs u y) =
      ∫ t in (0 : ℝ)..L, F' t * dirSineL L k t := by
    rw [L2.inner_def, intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [dirSineL_L2_ae_eq hL k, (sliceDerivXX_memLp hs u y).coeFn_toLp] with t h1 h2
    change inner ℝ ((dirSineL_L2 hL k : ℝ → ℝ) t) ((sliceDerivXXToLp hs u y : ℝ → ℝ) t) = _
    have h2' : (sliceDerivXXToLp hs u y : ℝ → ℝ) t = F' t := h2
    rw [h1, h2', RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]
  rw [hmodal, hinner, neg_mul]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  dsimp only [G]; ring

private lemma summable_inv_dirEigVal {L : ℝ} (hL : 0 < L) :
    Summable (fun k : ℕ ↦ (dirEigVal L k)⁻¹) := by
  have hbase : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hshift : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) :=
    hbase.comp_injective Nat.succ_injective
  have heq : (fun k : ℕ ↦ (dirEigVal L k)⁻¹) =
      fun k : ℕ ↦ (L / Real.pi) ^ 2 * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
    ext k
    rw [dirEigVal_def, Nat.cast_add, Nat.cast_one]
    field_simp [hL.ne', Real.pi_ne_zero]
  rw [heq]
  exact hshift.mul_left _

private lemma sum_abs_modalCosCoeff_mul_dirSineL_le {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (u : StripSobolev L l_lo l_hi s)
    (F : Finset ℕ) (p : Plane2) :
    ∑ k ∈ F, |modalCosCoeff k u (p 1) * dirSineL L k (p 0)| ≤
      √(2 * (c2ExtSobolevConst hs * ‖u‖) ^ 2 * ∑ k ∈ F, (dirEigVal L k)⁻¹) := by
  have hpt : ∀ k : ℕ, |modalCosCoeff k u (p 1) * dirSineL L k (p 0)| ≤
      √(2 / L) * ((√(dirEigVal L k))⁻¹ *
        |inner ℝ (dirSineL_L2 hL k) (sliceDerivXXToLp hs u (p 1))|) := fun k ↦ by
    rw [abs_mul, modalCosCoeff_eq_neg_inv_sqrt_inner hL hs k u (p 1), abs_mul, abs_neg,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_comm _ |dirSineL L k (p 0)|]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [dirSineL_eq_sin hL, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
      (Real.sqrt_nonneg _)
  have hsum1 : ∑ k ∈ F, |modalCosCoeff k u (p 1) * dirSineL L k (p 0)| ≤
      √(2 / L) * ∑ k ∈ F, (√(dirEigVal L k))⁻¹ *
        |inner ℝ (dirSineL_L2 hL k) (sliceDerivXXToLp hs u (p 1))| := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hpt k
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq F (fun k ↦ (√(dirEigVal L k))⁻¹)
    (fun k ↦ |inner ℝ (dirSineL_L2 hL k) (sliceDerivXXToLp hs u (p 1))|)
  have hinv_sq : ∑ k ∈ F, ((√(dirEigVal L k))⁻¹) ^ 2 = ∑ k ∈ F, (dirEigVal L k)⁻¹ :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [inv_pow, Real.sq_sqrt (dirEigVal_pos hL k).le]
  rw [hinv_sq] at hcs
  have hbes : ∑ k ∈ F, |inner ℝ (dirSineL_L2 hL k) (sliceDerivXXToLp hs u (p 1))| ^ 2 ≤
      L * (c2ExtSobolevConst hs * ‖u‖) ^ 2 := by
    have hnorm := sliceDerivXX_norm_le hL hs u (p 1)
    have hC := mul_nonneg (c2ExtSobolevConst_pos hs).le (norm_nonneg u)
    calc ∑ k ∈ F, |inner ℝ (dirSineL_L2 hL k) (sliceDerivXXToLp hs u (p 1))| ^ 2
        = ∑ k ∈ F, ‖inner ℝ (dirSineL_L2 hL k) (sliceDerivXXToLp hs u (p 1))‖ ^ 2 := by
          simp only [Real.norm_eq_abs]
      _ ≤ ‖sliceDerivXXToLp hs u (p 1)‖ ^ 2 :=
          (dirSineL_intervalL2 hL).sum_inner_products_le _
      _ ≤ (√L * (c2ExtSobolevConst hs * ‖u‖)) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm
      _ = L * (c2ExtSobolevConst hs * ‖u‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hL.le]
  have hsq : (∑ k ∈ F, |modalCosCoeff k u (p 1) * dirSineL L k (p 0)|) ^ 2 ≤
      2 * (c2ExtSobolevConst hs * ‖u‖) ^ 2 * ∑ k ∈ F, (dirEigVal L k)⁻¹ := by
    have hsum1_sq := (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (by positivity)).mpr hsum1
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsum1_sq
    have hmul : (2 / L) * ((∑ k ∈ F, (dirEigVal L k)⁻¹) *
          ∑ k ∈ F, |inner ℝ (dirSineL_L2 hL k) (sliceDerivXXToLp hs u (p 1))| ^ 2) ≤
        (2 / L) * ((∑ k ∈ F, (dirEigVal L k)⁻¹) * (L * (c2ExtSobolevConst hs * ‖u‖) ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hbes
          (Finset.sum_nonneg fun k _ ↦ inv_nonneg.mpr (dirEigVal_pos hL k).le))
        (by positivity)
    refine hsum1_sq.trans ((mul_le_mul_of_nonneg_left hcs (by positivity)).trans (hmul.trans_eq ?_))
    field_simp [hL.ne']
  exact Real.le_sqrt_of_sq_le hsq

/-- Continuous representative of `sqrtNegLapXCLM hL hl hs u` on `Plane2` vanishing on the lateral
boundaries `x = 0` and `x = L`. -/
theorem sqrtNegLapXCLM_continuous_rep {L l_lo l_hi s : ℝ} (hL : 0 < L) (hl : l_lo < l_hi)
    (hs : 3 < s) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u : StripSobolev L l_lo l_hi s) :
    ∃ S : Plane2 → ℝ, Continuous S ∧
      (∀ y : ℝ, S (pt2 0 y) = 0 ∧ S (pt2 L y) = 0) ∧
      (sqrtNegLapXCLM hL hl hs u : Plane2 → ℝ) =ᵐ[volume.restrict (stripRect L l_lo l_hi)] S := by
  let S : Plane2 → ℝ := fun p ↦ ∑' k, modalCosCoeff k u (p 1) * dirSineL L k (p 0)
  let F : ℕ → Plane2 → ℝ := fun n p ↦
    ∑ k ∈ Finset.range n, modalCosCoeff k u (p 1) * dirSineL L k (p 0)
  have hinv_sum : Summable (fun k : ℕ ↦ (dirEigVal L k)⁻¹) := summable_inv_dirEigVal hL
  have hterm_sum : ∀ p : Plane2, Summable (fun k ↦ modalCosCoeff k u (p 1) * dirSineL L k (p 0)) :=
    fun p ↦ by
      have habs : Summable (fun k ↦ |modalCosCoeff k u (p 1) * dirSineL L k (p 0)|) :=
        summable_of_sum_le
          (c := √(2 * (c2ExtSobolevConst hs * ‖u‖) ^ 2 * ∑' k, (dirEigVal L k)⁻¹))
          (fun _ ↦ abs_nonneg _) fun A ↦ by
            refine (sum_abs_modalCosCoeff_mul_dirSineL_le hL hs u A p).trans (Real.sqrt_le_sqrt ?_)
            exact mul_le_mul_of_nonneg_left
              (hinv_sum.sum_le_tsum A fun k _ ↦ inv_nonneg.mpr (dirEigVal_pos hL k).le)
              (by positivity)
      exact habs.of_abs
  have htail_bound : ∀ (n : ℕ) (p : Plane2), |S p - F n p| ≤
      √(2 * (c2ExtSobolevConst hs * ‖u‖) ^ 2 * ∑' m, (dirEigVal L (m + n))⁻¹) := fun n p ↦ by
    have hsplit := (hterm_sum p).sum_add_tsum_nat_add n
    have hdiff : S p - F n p = ∑' m, modalCosCoeff (m + n) u (p 1) * dirSineL L (m + n) (p 0) := by
      dsimp only [S, F]; exact (eq_sub_of_add_eq' hsplit).symm
    have hshift_f : Summable (fun m ↦ modalCosCoeff (m + n) u (p 1) * dirSineL L (m + n) (p 0)) :=
      (hterm_sum p).comp_injective (add_left_injective n)
    have hshift : Summable (fun m ↦ |modalCosCoeff (m + n) u (p 1) * dirSineL L (m + n) (p 0)|) :=
      (hterm_sum p).abs.comp_injective (add_left_injective n)
    have hinv_sh : Summable (fun m ↦ (dirEigVal L (m + n))⁻¹) :=
      hinv_sum.comp_injective (add_left_injective n)
    have htsum_le : ∑' m, |modalCosCoeff (m + n) u (p 1) * dirSineL L (m + n) (p 0)| ≤
        √(2 * (c2ExtSobolevConst hs * ‖u‖) ^ 2 * ∑' m, (dirEigVal L (m + n))⁻¹) := by
      refine hshift.tsum_le_of_sum_le fun M ↦ ?_
      have hfin := sum_abs_modalCosCoeff_mul_dirSineL_le hL hs u (M.image (· + n)) p
      rw [Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h),
        Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)] at hfin
      exact hfin.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (hinv_sh.sum_le_tsum M fun m _ ↦ inv_nonneg.mpr (dirEigVal_pos hL (m + n)).le)
        (by positivity)))
    rw [hdiff]
    calc |∑' m, modalCosCoeff (m + n) u (p 1) * dirSineL L (m + n) (p 0)|
        ≤ ∑' m, |modalCosCoeff (m + n) u (p 1) * dirSineL L (m + n) (p 0)| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hshift_f.norm
      _ ≤ _ := htsum_le
  have htail_lim : Tendsto
      (fun n ↦ √(2 * (c2ExtSobolevConst hs * ‖u‖) ^ 2 * ∑' m, (dirEigVal L (m + n))⁻¹))
      atTop (𝓝 0) := by
    have hsum_lim : Tendsto (fun n ↦ ∑' m, (dirEigVal L (m + n))⁻¹) atTop (𝓝 0) := by
      have heq : (fun n ↦ ∑' m, (dirEigVal L (m + n))⁻¹) =
          fun n ↦ (∑' k, (dirEigVal L k)⁻¹) - ∑ k ∈ Finset.range n, (dirEigVal L k)⁻¹ := funext
        fun n ↦ eq_sub_of_add_eq' (hinv_sum.sum_add_tsum_nat_add n)
      rw [heq, ← sub_self (∑' k, (dirEigVal L k)⁻¹)]
      exact tendsto_const_nhds.sub hinv_sum.hasSum.tendsto_sum_nat
    simpa only [mul_zero, Real.sqrt_zero] using
      (hsum_lim.const_mul (2 * (c2ExtSobolevConst hs * ‖u‖) ^ 2)).sqrt
  have hunif : TendstoUniformly F S atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [htail_lim.eventually (gt_mem_nhds hε)] with n hn p
    rw [Real.dist_eq]
    exact (htail_bound n p).trans_lt hn
  have hF_cont : ∀ n : ℕ, Continuous (F n) := fun n ↦ by
    induction n with
    | zero => simp only [F, Finset.range_zero, Finset.sum_empty]; exact continuous_const
    | succ m ih =>
      simp only [F, Finset.sum_range_succ]
      exact ih.add (((continuous_modalCosCoeff hs m u).comp (EuclideanSpace.proj 1).continuous).mul
        ((continuous_dirSineL L m).comp (EuclideanSpace.proj 0).continuous))
  have hS_cont : Continuous S := hunif.continuous (Eventually.of_forall hF_cont).frequently
  have hS_lat : ∀ y : ℝ, S (pt2 0 y) = 0 ∧ S (pt2 L y) = 0 := fun y ↦ by
    have h0 : ∀ k : ℕ, dirSineL L k 0 = 0 := fun k ↦ by
      rw [dirSineL_eq_sin hL, mul_zero, Real.sin_zero, mul_zero]
    have hLval : ∀ k : ℕ, dirSineL L k L = 0 := fun k ↦ by
      have hsin : Real.sin (((k : ℝ) + 1) * Real.pi) = 0 := by
        simpa only [Nat.cast_add, Nat.cast_one] using Real.sin_nat_mul_pi (k + 1)
      rw [dirSineL_eq_sin hL, div_mul_cancel₀ _ hL.ne', hsin, mul_zero]
    refine ⟨?_, ?_⟩ <;> simp only [S, pt2_zero, pt2_one, h0, hLval, mul_zero, tsum_zero]
  have hae : (sqrtNegLapXCLM hL hl hs u : Plane2 → ℝ) =ᵐ[
      volume.restrict (stripRect L l_lo l_hi)] S := by
    let g : ℕ → StripL2 L l_lo l_hi := fun n ↦ ∑ k ∈ Finset.range n, modalTermL2 hL hs k u
    have hg_lim : Tendsto g atTop (𝓝 (sqrtNegLapXCLM hL hl hs u)) := by
      have heq : sqrtNegLapXCLM hL hl hs u = ∑' k, modalTermL2 hL hs k u := by
        rw [sqrtNegLapXCLM]; rfl
      rw [heq]
      exact (modalTermL2_summable_and_bound hL hl hs u).1.hasSum.tendsto_sum_nat
    obtain ⟨φ, hφ_mono, hφ_ae⟩ :=
      (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hg_lim).exists_seq_tendsto_ae
    have hg_ae : ∀ n : ℕ, (g n : Plane2 → ℝ) =ᵐ[volume.restrict (stripRect L l_lo l_hi)] F n := by
      intro n
      dsimp only [g, F]
      induction n with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        exact (Lp.coeFn_zero ℝ 2 (volume.restrict (stripRect L l_lo l_hi))).trans
          (EventuallyEq.of_eq rfl)
      | succ m ih =>
        filter_upwards [ih, Lp.coeFn_add (∑ k ∈ Finset.range m, modalTermL2 hL hs k u)
            (modalTermL2 hL hs m u), modalTermL2_ae_eq hL hs m u] with p h1 h2 h3
        rw [Finset.sum_range_succ, h2, Pi.add_apply, h1, h3, Finset.sum_range_succ]
    filter_upwards [hφ_ae, ae_all_iff.mpr hg_ae] with p hp_lim hp_eq
    have hp_lim' : Tendsto (fun i ↦ F (φ i) p) atTop (𝓝 ((sqrtNegLapXCLM hL hl hs u :
        Plane2 → ℝ) p)) := hp_lim.congr fun i ↦ hp_eq (φ i)
    have hp_S : Tendsto (fun i ↦ F (φ i) p) atTop (𝓝 (S p)) :=
      (hunif.tendsto_at p).comp hφ_mono.tendsto_atTop
    exact tendsto_nhds_unique hp_lim' hp_S
  exact ⟨S, hS_cont, hS_lat, hae⟩

end Papers.arxiv_2309_13617
