module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Cai, Andrew He, Daniel Margolis,
   "DeepMartNet: A Martingale-Based Deep Neural Network Learning Method for Dirichlet BVPs and
   Eigenvalue Problems of Elliptic PDEs in \(\mathbb{R}\)\(^{d}\)", arXiv:2311.09456v2,
   https://arxiv.org/abs/2311.09456v2, DOI: https://doi.org/10.1137/24m1630773. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.StieltjesIntegral.ProcessIntegral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2311_09456.MartingaleFormulation

import Mathlib.Analysis.BoundedVariation
import Mathlib.Topology.TietzeExtension
import TauCeti.MeasureTheory.Function.BoundedVariation
import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation
import TauCeti.MeasureTheory.VectorMeasure.FiniteHorizon
import TauCeti.MeasureTheory.VectorMeasure.RiemannSums
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Finite-Variation Stieltjes Local-Time Calculus for Skorohod Reflections

This module formalizes the finite-variation Riemann--Stieltjes local-time calculus used in the
reflected-diffusion Itô formula and Robin martingale formulation of Section 3 of
`arXiv:2311.09456v2` (`DeepMartDirichlet.tex`, eqs. (3.8)--(3.12)):

1. **Stieltjes process-integral calculus**: `Ioc`-congruence, `Finset` left linearity, pathwise
   nonnegativity against monotone integrators, time continuity and bounded variation on `[0, T]`,
   and associativity (`stieltjesProcessIntegral_assoc`) for continuous bounded-variation
   integrators.
2. **Skorohod boundary local-time congruence and extension**: frontier congruence
   (`IsSkorohodReflectionSolution.stieltjesProcessIntegral_congr_frontier`) showing local-time
   integrals depend only on values along `frontier D`, and Tietze extension of continuous
   boundary fields from `frontier D`.

## Main declarations

* `Papers.arxiv_2311_09456.stieltjesProcessIntegral_congr_on_Ioc`,
  `Papers.arxiv_2311_09456.stieltjesProcessIntegral_eq_zero_of_eqOn_zero`,
  `Papers.arxiv_2311_09456.stieltjesProcessIntegral_nonneg_of_monotone`,
  `Papers.arxiv_2311_09456.stieltjesProcessIntegral_sum_left`,
  `Papers.arxiv_2311_09456.continuousOn_stieltjesProcessIntegral`,
  `Papers.arxiv_2311_09456.boundedVariationOn_stieltjesProcessIntegral`,
  `Papers.arxiv_2311_09456.stieltjesProcessIntegral_assoc`.
* `Papers.arxiv_2311_09456.IsSkorohodReflectionSolution.stieltjesProcessIntegral_congr_frontier`,
  `Papers.arxiv_2311_09456.continuous_extend_of_continuousOn_frontier`.

## Source correspondence

Corresponds to `DeepMartDirichlet.tex` (`arXiv:2311.09456v2`):
* Section 3, eqs. (3.8)--(3.12): local-time Riemann--Stieltjes calculus for Skorohod boundary
  terms $\int_0^t \varphi(\mathbf{X}^{\mathrm{ref}}_s)\,L(ds)$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2311_09456

open Filter _root_.MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology
open TauCeti TauCeti.Probability

/-! ### Section 1: Real-Time / NNReal Bridges and Clipped Local-Time Measures -/

section RealNNRealAndStieltjes

/-- Interval integral of `s ↦ f s.toNNReal` over `(0 : ℝ)..(t : ℝ)` equals the Bochner integral
of `f` over `Ioc 0 t` against `TauCeti.nnvolume`. -/
theorem intervalIntegral_toNNReal_eq_nnvolume {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    (∫ s in (0 : ℝ)..(t : ℝ), f s.toNNReal) = ∫ s in Ioc 0 t, f s ∂nnvolume := by
  have hmap : Measure.map ((↑) : ℝ≥0 → ℝ) (nnvolume.restrict (Ioc 0 t)) =
      volume.restrict (Ioc 0 (t : ℝ)) := by
    have hsub : Ioc (0 : ℝ) (t : ℝ) ⊆ range ((↑) : ℝ≥0 → ℝ) := fun x hx ↦ ⟨⟨x, hx.1.le⟩, rfl⟩
    rw [nnvolume_def, ← NNReal.comap_volume_restrict_Ioc,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap,
      Measure.restrict_restrict NNReal.isClosedEmbedding_coe.isClosed_range.measurableSet,
      inter_eq_right.mpr hsub]
  rw [intervalIntegral.integral_of_le t.coe_nonneg, ← hmap,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
  exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by simp

/-- Bochner integral over `Iic t` against `TauCeti.nnvolume` equals that over `Ioc 0 t`. -/
theorem integral_Iic_eq_Ioc_nnvolume {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Iic t, f s ∂nnvolume = ∫ s in Ioc 0 t, f s ∂nnvolume := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

/-- Bounded variation on `Icc (a : ℝ) b` of `r ↦ f r.toNNReal` is equivalent to bounded variation
of `f` on `Icc a b`. -/
theorem boundedVariationOn_comp_toNNReal_iff {E : Type*} [PseudoEMetricSpace E]
    (f : ℝ≥0 → E) (a b : ℝ≥0) :
    BoundedVariationOn (fun r : ℝ ↦ f r.toNNReal) (Icc (a : ℝ) b) ↔
      BoundedVariationOn f (Icc a b) := by
  have himg : Real.toNNReal '' Icc (a : ℝ) b = Icc a b := by
    ext s; simp only [mem_image, Set.mem_Icc]
    exact ⟨by rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩
              exact ⟨(Real.le_toNNReal_iff_coe_le (a.coe_nonneg.trans hr1)).mpr hr1,
                Real.toNNReal_le_iff_le_coe.mpr hr2⟩,
      fun ⟨hs1, hs2⟩ ↦ ⟨s, ⟨NNReal.coe_le_coe.mpr hs1, NNReal.coe_le_coe.mpr hs2⟩,
        Real.toNNReal_coe⟩⟩
  have hev := eVariationOn.comp_eq_of_monotoneOn f Real.toNNReal
    (t := Icc (a : ℝ) b) (fun _ _ _ _ hle ↦ Real.toNNReal_le_toNNReal hle)
  simp only [Function.comp_def, himg] at hev
  simp only [BoundedVariationOn, hev]

private noncomputable def clippedLocalTimeStieltjes {Ω : Type*} (L : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) (hL_cont : Continuous (fun s ↦ L s ω))
    (hL_mono : Monotone (fun s ↦ L s ω)) : StieltjesFunction ℝ where
  toFun r := L (min r.toNNReal t) ω
  mono' _ _ hab := hL_mono (min_le_min_right t (Real.toNNReal_le_toNNReal hab))
  right_continuous' _ :=
    (hL_cont.comp (continuous_real_toNNReal.min continuous_const)).continuousAt.continuousWithinAt

private lemma clippedLocalTimeStieltjes_isFiniteMeasure {Ω : Type*} {L : ℝ≥0 → Ω → ℝ}
    {t : ℝ≥0} {ω : Ω} (hL_cont : Continuous (fun s ↦ L s ω))
    (hL_mono : Monotone (fun s ↦ L s ω)) :
    IsFiniteMeasure (clippedLocalTimeStieltjes L t ω hL_cont hL_mono).measure := by
  refine StieltjesFunction.isFiniteMeasure_of_forall_abs_le _ (C := max |L 0 ω| |L t ω|) fun r ↦ ?_
  change |L (min r.toNNReal t) ω| ≤ max |L 0 ω| |L t ω|
  have h0 : L 0 ω ≤ L (min r.toNNReal t) ω := hL_mono zero_le
  have ht : L (min r.toNNReal t) ω ≤ L t ω := hL_mono (min_le_right _ _)
  exact abs_le.mpr ⟨by linarith [neg_abs_le (L 0 ω), le_max_left |L 0 ω| |L t ω|],
    by linarith [le_abs_self (L t ω), le_max_right |L 0 ω| |L t ω|]⟩

private lemma stieltjesProcessIntegral_eq_stieltjesMeasure_integral {Ω : Type*}
    (Y : ℝ≥0 → Ω → ℝ) {L : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω}
    (hL_cont : Continuous (fun s ↦ L s ω)) (hL_mono : Monotone (fun s ↦ L s ω)) :
    stieltjesProcessIntegral Y L t ω =
      ∫ r in Ioc 0 (t : ℝ), Y r.toNNReal ω
        ∂(clippedLocalTimeStieltjes L t ω hL_cont hL_mono).measure := by
  let V := clippedLocalTimeStieltjes L t ω hL_cont hL_mono
  let _ : IsFiniteMeasure V.measure := clippedLocalTimeStieltjes_isFiniteMeasure hL_cont hL_mono
  have hL_bv : BoundedVariationOn (fun r : ℝ ↦ L r.toNNReal ω) (Icc 0 (t : ℝ)) := by
    have hm : MonotoneOn (fun r : ℝ ↦ L r.toNNReal ω) (Icc 0 (t : ℝ)) :=
      fun _ _ _ _ hle ↦ hL_mono (Real.toNNReal_le_toNNReal hle)
    refine hm.boundedVariationOn (C := max |L 0 ω| |L t ω|) fun r hr ↦ abs_le.mpr ?_
    have h0 : L 0 ω ≤ L r.toNNReal ω := hL_mono zero_le
    have ht : L r.toNNReal ω ≤ L t ω := hL_mono (Real.toNNReal_le_iff_le_coe.mpr hr.2)
    exact ⟨by linarith [neg_abs_le (L 0 ω), le_max_left |L 0 ω| |L t ω|],
      by linarith [le_abs_self (L t ω), le_max_right |L 0 ω| |L t ω|]⟩
  have hfr : ∀ x ∈ Icc (0 : ℝ) (t : ℝ),
      ContinuousWithinAt (fun r : ℝ ↦ L r.toNNReal ω) (Icc x (t : ℝ)) x := fun x _ ↦
    (hL_cont.comp continuous_real_toNNReal).continuousAt.continuousWithinAt
  have hvm_eq :
      V.measure.toSignedMeasure.restrict (Ioc 0 (t : ℝ)) = hL_bv.vectorMeasureIcc t.coe_nonneg := by
    rw [hL_bv.eq_vectorMeasureIcc_iff t.coe_nonneg hfr]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [VectorMeasure.restrict_restrict _ measurableSet_Ioc measurableSet_Ioc, inter_self]
    · rw [VectorMeasure.restrict_apply _ measurableSet_Ioc measurableSet_Ioc,
        Set.inter_eq_left.mpr (Ioc_subset_Ioc_right hx.2),
        Measure.toSignedMeasure_apply_measurable measurableSet_Ioc,
        measureReal_def, V.measure_Ioc, ENNReal.toReal_ofReal]
      · change L (min x.toNNReal t) ω - L (min (0 : ℝ).toNNReal t) ω =
          L x.toNNReal ω - L (0 : ℝ).toNNReal ω
        rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hx.2), Real.toNNReal_zero,
          min_eq_left zero_le]
      · exact sub_nonneg.mpr (V.mono hx.1)
  rw [stieltjesProcessIntegral_def, dite_eq_left hL_bv]
  change ∫ᵛ r, Y r.toNNReal ω
      ∂[ContinuousLinearMap.mul ℝ ℝ;
        (hL_bv.vectorMeasureIcc t.coe_nonneg).restrict (Ioc 0 (t : ℝ))] = _
  rw [hL_bv.vectorMeasureIcc_restrict t.coe_nonneg, ← hvm_eq,
    VectorMeasure.restrict_toSignedMeasure measurableSet_Ioc,
    VectorMeasure.integral_mul_toSignedMeasure]

private lemma stieltjesProcessIntegral_eq_setIntegral_horizon {Ω : Type*} (Y A : ℝ≥0 → Ω → ℝ)
    {T s : ℝ≥0} {ω : Ω} (hs : s ≤ T)
    (hA_cont : ContinuousOn (fun u ↦ A u ω) (Icc 0 T))
    (hAr_bv : BoundedVariationOn (fun r : ℝ ↦ A r.toNNReal ω) (Icc 0 (T : ℝ))) :
    stieltjesProcessIntegral Y A s ω =
      ∫ᵛ r in Ioc 0 (s : ℝ), Y r.toNNReal ω
        ∂[ContinuousLinearMap.mul ℝ ℝ; hAr_bv.vectorMeasureIcc T.coe_nonneg] := by
  have hmaps : MapsTo Real.toNNReal (Icc 0 (T : ℝ)) (Icc 0 T) :=
    fun _ hr ↦ ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hr.2⟩
  have hAr_cont : ContinuousOn (fun r : ℝ ↦ A r.toNNReal ω) (Icc 0 (T : ℝ)) :=
    hA_cont.comp continuous_real_toNNReal.continuousOn hmaps
  have hbv_s : BoundedVariationOn (fun r : ℝ ↦ A r.toNNReal ω) (Icc 0 (s : ℝ)) :=
    hAr_bv.mono (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hs))
  rw [stieltjesProcessIntegral_def, dite_eq_left hbv_s]
  refine congrArg (fun ν : VectorMeasure ℝ ℝ ↦
    ∫ᵛ r, Y r.toNNReal ω ∂[ContinuousLinearMap.mul ℝ ℝ; ν]) ?_
  rw [hbv_s.vectorMeasureIcc_restrict s.coe_nonneg]
  exact (hAr_bv.vectorMeasureIcc_restrict_Ioc T.coe_nonneg
    (fun x hx ↦ (hAr_cont x hx).mono (Icc_subset_Icc_left hx.1))
    ⟨le_rfl, T.coe_nonneg⟩ ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩ s.coe_nonneg).symm

/-- Congruence of `stieltjesProcessIntegral` when integrands agree on `Ioc 0 t` and integrators
agree on `Icc 0 t`. -/
theorem stieltjesProcessIntegral_congr_on_Ioc {Ω : Type*} {Y₁ Y₂ A₁ A₂ : ℝ≥0 → Ω → ℝ}
    {t : ℝ≥0} {ω : Ω} (hY : EqOn (fun s ↦ Y₁ s ω) (fun s ↦ Y₂ s ω) (Ioc 0 t))
    (hA : EqOn (fun s ↦ A₁ s ω) (fun s ↦ A₂ s ω) (Icc 0 t)) :
    stieltjesProcessIntegral Y₁ A₁ t ω = stieltjesProcessIntegral Y₂ A₂ t ω := by
  have hAr : EqOn (fun r : ℝ ↦ A₁ r.toNNReal ω) (fun r : ℝ ↦ A₂ r.toNNReal ω) (Icc 0 (t : ℝ)) :=
    fun _ hr ↦ hA ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hr.2⟩
  have hYr : EqOn (fun r : ℝ ↦ Y₁ r.toNNReal ω) (fun r : ℝ ↦ Y₂ r.toNNReal ω) (Ioc 0 (t : ℝ)) :=
    fun _ hr ↦ hY ⟨Real.toNNReal_pos.mpr hr.1, Real.toNNReal_le_iff_le_coe.mpr hr.2⟩
  rw [stieltjesProcessIntegral_def, stieltjesProcessIntegral_def]
  by_cases h1 : BoundedVariationOn (fun r : ℝ ↦ A₁ r.toNNReal ω) (Icc 0 (t : ℝ))
  · have h2 := h1.congr hAr
    rw [dite_eq_left h1, dite_eq_left h2, h1.vectorMeasureIcc_congr h2 t.coe_nonneg hAr]
    exact VectorMeasure.setIntegral_congr_fun hYr
  · rw [dite_eq_right h1, dite_eq_right (fun h ↦ h1 (h.congr hAr.symm))]

/-- `stieltjesProcessIntegral` vanishes whenever its integrand vanishes identically on `Ioc 0 t`. -/
theorem stieltjesProcessIntegral_eq_zero_of_eqOn_zero {Ω : Type*} {Y A : ℝ≥0 → Ω → ℝ}
    {t : ℝ≥0} {ω : Ω} (hY : ∀ s ∈ Ioc 0 t, Y s ω = 0) :
    stieltjesProcessIntegral Y A t ω = 0 := by
  rw [stieltjesProcessIntegral_congr_on_Ioc (Y₂ := 0) (A₂ := A) hY (fun _ _ ↦ rfl),
    stieltjesProcessIntegral_zero_left]

/-- Nonnegativity of `stieltjesProcessIntegral` for a nonnegative integrand against a continuous
monotone integrator. -/
theorem stieltjesProcessIntegral_nonneg_of_monotone {Ω : Type*} {Y A : ℝ≥0 → Ω → ℝ}
    {t : ℝ≥0} {ω : Ω} (hY : ∀ s ∈ Ioc 0 t, 0 ≤ Y s ω)
    (hA_cont : Continuous (fun s ↦ A s ω)) (hA_mono : Monotone (fun s ↦ A s ω)) :
    0 ≤ stieltjesProcessIntegral Y A t ω := by
  rw [stieltjesProcessIntegral_eq_stieltjesMeasure_integral Y hA_cont hA_mono]
  refine setIntegral_nonneg measurableSet_Ioc fun r hr ↦ hY r.toNNReal ?_
  exact ⟨Real.toNNReal_pos.mpr hr.1, Real.toNNReal_le_iff_le_coe.mpr hr.2⟩

/-- Finite-sum linearity of `stieltjesProcessIntegral` in the integrand for continuous integrands
against a continuous bounded-variation integrator on `Icc 0 t`. -/
theorem stieltjesProcessIntegral_sum_left {ι Ω : Type*} (s₀ : Finset ι)
    (Y : ι → ℝ≥0 → Ω → ℝ) {A : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω}
    (hY : ∀ i ∈ s₀, ContinuousOn (fun s ↦ Y i s ω) (Icc 0 t))
    (hA_cont : ContinuousOn (fun s ↦ A s ω) (Icc 0 t))
    (hA_bv : BoundedVariationOn (fun s ↦ A s ω) (Icc 0 t)) :
    stieltjesProcessIntegral (fun s ω' ↦ ∑ i ∈ s₀, Y i s ω') A t ω =
      ∑ i ∈ s₀, stieltjesProcessIntegral (Y i) A t ω := by
  classical
  induction s₀ using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change stieltjesProcessIntegral (0 : ℝ≥0 → Ω → ℝ) A t ω = 0
    exact stieltjesProcessIntegral_zero_left A t ω
  | insert i s' hi ih =>
    have hsum_eq : (fun s ω' ↦ ∑ j ∈ insert i s', Y j s ω') =
        Y i + fun s ω' ↦ ∑ j ∈ s', Y j s ω' := by
      ext s ω'; simp [Finset.sum_insert hi]
    have hYi := hY i (Finset.mem_insert_self i s')
    have hYs' : ∀ j ∈ s', ContinuousOn (fun s ↦ Y j s ω) (Icc 0 t) :=
      fun j hj ↦ hY j (Finset.mem_insert_of_mem hj)
    have hc_sum : ContinuousOn (fun s ↦ ∑ j ∈ s', Y j s ω) (Icc 0 t) :=
      continuousOn_finsetSum s' hYs'
    rw [hsum_eq, stieltjesProcessIntegral_add_left hYi hc_sum hA_cont hA_bv,
      Finset.sum_insert hi, ih hYs']

/-- Time continuity on `Icc 0 T` of `s ↦ stieltjesProcessIntegral Y A s ω` when `Y · ω` and
`A · ω` are continuous on `Icc 0 T` and `A · ω` has bounded variation on `Icc 0 T`. -/
theorem continuousOn_stieltjesProcessIntegral {Ω : Type*} {Y A : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    {ω : Ω} (hY : ContinuousOn (fun s ↦ Y s ω) (Icc 0 T))
    (hA_cont : ContinuousOn (fun s ↦ A s ω) (Icc 0 T))
    (hA_bv : BoundedVariationOn (fun s ↦ A s ω) (Icc 0 T)) :
    ContinuousOn (fun s ↦ stieltjesProcessIntegral Y A s ω) (Icc 0 T) := by
  let Yc : ℝ≥0 → Ω → ℝ := fun s _ ↦ Y (projIcc 0 T zero_le s) ω
  let Ac : ℝ≥0 → Ω → ℝ := fun s _ ↦ A (projIcc 0 T zero_le s) ω
  have hYc_cont : Continuous (fun s ↦ Yc s ω) :=
    hY.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s ↦ (projIcc 0 T zero_le s).property
  have hAc_cont : Continuous (fun s ↦ Ac s ω) :=
    hA_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s ↦ (projIcc 0 T zero_le s).property
  have hAc_bv : LocallyBoundedVariationOn (fun s ↦ Ac s ω) univ := fun a b _ _ ↦ by
    have heq := eVariationOn.comp_eq_of_monotoneOn (fun u ↦ A u ω)
      (fun s : ℝ≥0 ↦ (projIcc 0 T zero_le s : ℝ≥0)) (t := univ ∩ Icc a b)
      (fun _ _ _ _ hle ↦ Subtype.coe_le_coe.mpr (monotone_projIcc zero_le hle))
    have hsub : (fun s : ℝ≥0 ↦ (projIcc 0 T zero_le s : ℝ≥0)) '' (univ ∩ Icc a b) ⊆ Icc 0 T := by
      rintro _ ⟨s, _, rfl⟩; exact (projIcc 0 T zero_le s).property
    rw [BoundedVariationOn, show (fun s ↦ Ac s ω) = (fun u ↦ A u ω) ∘
      (fun s : ℝ≥0 ↦ (projIcc 0 T zero_le s : ℝ≥0)) from rfl, heq]
    exact ne_top_of_le_ne_top hA_bv (eVariationOn.mono _ hsub)
  refine (continuous_stieltjesProcessIntegral hYc_cont hAc_cont hAc_bv).continuousOn.congr ?_
  intro s hs
  refine stieltjesProcessIntegral_congr_on_Ioc
    (fun u hu ↦ by simp [Yc, projIcc_of_mem zero_le ⟨hu.1.le, hu.2.trans hs.2⟩])
    (fun u hu ↦ by simp [Ac, projIcc_of_mem zero_le ⟨hu.1, hu.2.trans hs.2⟩])

/-- Bounded variation on `Icc 0 T` of `s ↦ stieltjesProcessIntegral Y A s ω` when `Y · ω` and
`A · ω` are continuous on `Icc 0 T` and `A · ω` has bounded variation on `Icc 0 T`. -/
theorem boundedVariationOn_stieltjesProcessIntegral {Ω : Type*} {Y A : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    {ω : Ω} (hY : ContinuousOn (fun s ↦ Y s ω) (Icc 0 T))
    (hA_cont : ContinuousOn (fun s ↦ A s ω) (Icc 0 T))
    (hA_bv : BoundedVariationOn (fun s ↦ A s ω) (Icc 0 T)) :
    BoundedVariationOn (fun s ↦ stieltjesProcessIntegral Y A s ω) (Icc 0 T) := by
  have hAr_bv : BoundedVariationOn (fun r : ℝ ↦ A r.toNNReal ω) (Icc 0 (T : ℝ)) := by
    simpa only [NNReal.coe_zero] using
      (boundedVariationOn_comp_toNNReal_iff (fun u ↦ A u ω) 0 T).mpr hA_bv
  have hmaps : MapsTo Real.toNNReal (Icc 0 (T : ℝ)) (Icc 0 T) :=
    fun _ hr ↦ ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hr.2⟩
  let μ := hAr_bv.vectorMeasureIcc T.coe_nonneg
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hY
  let C₀ : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  have hY_enorm : ∀ r ∈ Ioc 0 (T : ℝ), ‖Y r.toNNReal ω‖ₑ ≤ (C₀ : ℝ≥0∞) := fun r hr ↦ by
    have hYr : ‖Y r.toNNReal ω‖ ≤ (C₀ : ℝ) :=
      (hC r.toNNReal ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hr.2⟩).trans (le_max_left _ _)
    rw [eNorm_le_coe]
    exact NNReal.coe_le_coe.mp (by simpa using hYr)
  have hY_intOn : μ.IntegrableOn (fun r : ℝ ↦ Y r.toNNReal ω) (Ioc 0 (T : ℝ)) :=
    (VectorMeasure.integrable_indicator_iff measurableSet_Ioc).mp
      ((MeasureTheory.integrable_indicator_iff measurableSet_Ioc).mpr
        (((hY.comp continuous_real_toNNReal.continuousOn hmaps).integrableOn_Icc
          (μ := μ.variation)).mono_set Ioc_subset_Icc_self))
  rw [BoundedVariationOn]
  have hle : eVariationOn (fun s ↦ stieltjesProcessIntegral Y A s ω) (Icc 0 T) ≤
      (C₀ : ℝ≥0∞) * μ.variation univ := by
    refine iSup_le ?_
    rintro ⟨n, u, hu_mono, hu_mem⟩
    have hterm (i : ℕ) :
        edist (stieltjesProcessIntegral Y A (u (i + 1)) ω)
            (stieltjesProcessIntegral Y A (u i) ω) ≤
          (C₀ : ℝ≥0∞) * μ.variation (Ioc (u i : ℝ) (u (i + 1) : ℝ)) := by
      rw [stieltjesProcessIntegral_eq_setIntegral_horizon Y A (hu_mem (i + 1)).2 hA_cont hAr_bv,
        stieltjesProcessIntegral_eq_setIntegral_horizon Y A (hu_mem i).2 hA_cont hAr_bv]
      have hui : (u i : ℝ) ≤ (u (i + 1) : ℝ) := NNReal.coe_le_coe.mpr (hu_mono (Nat.le_succ i))
      have hunion : Ioc 0 (u (i + 1) : ℝ) = Ioc 0 (u i : ℝ) ∪ Ioc (u i : ℝ) (u (i + 1) : ℝ) :=
        (Set.Ioc_union_Ioc_eq_Ioc (u i).coe_nonneg hui).symm
      have hdisj_i : Disjoint (Ioc 0 (u i : ℝ)) (Ioc (u i : ℝ) (u (i + 1) : ℝ)) :=
        Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ h1.2.not_gt h2.1
      rw [hunion, VectorMeasure.setIntegral_union hdisj_i measurableSet_Ioc
        measurableSet_Ioc (hY_intOn.mono measurableSet_Ioc (Ioc_subset_Ioc_right (hu_mem i).2))
        (hY_intOn.mono measurableSet_Ioc
          (Ioc_subset_Ioc (u i).coe_nonneg (NNReal.coe_le_coe.mpr (hu_mem (i + 1)).2)))]
      dsimp only [μ]
      rw [eDist_eq_eNorm_sub, add_sub_cancel_left]
      have hsub : Ioc (u i : ℝ) (u (i + 1) : ℝ) ⊆ Ioc 0 (T : ℝ) :=
        Ioc_subset_Ioc (u i).coe_nonneg (NNReal.coe_le_coe.mpr (hu_mem (i + 1)).2)
      refine (VectorMeasure.eNorm_setIntegral_le_of_eNorm_le_const (C := (C₀ : ℝ≥0∞))
        fun r hr ↦ hY_enorm r (hsub hr)).trans ?_
      rw [eNorm_eq_nnNorm, ContinuousLinearMap.opNNNorm_mul, ENNReal.coe_one, mul_one]
    have hdisj :
        Pairwise fun i j : ℕ ↦ Disjoint (Ioc (u i : ℝ) (u (i + 1) : ℝ))
          (Ioc (u j : ℝ) (u (j + 1) : ℝ)) := by
      intro i j hij
      rw [Set.disjoint_iff]
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · rintro r ⟨hri, hrj⟩
        have hle' : (u (i + 1) : ℝ) ≤ (u j : ℝ) :=
          NNReal.coe_le_coe.mpr (hu_mono (Nat.succ_le_of_lt hlt))
        linarith [hri.2, hrj.1]
      · rintro r ⟨hri, hrj⟩
        have hle' : (u (j + 1) : ℝ) ≤ (u i : ℝ) :=
          NNReal.coe_le_coe.mpr (hu_mono (Nat.succ_le_of_lt hlt))
        linarith [hri.1, hrj.2]
    calc ∑ i ∈ Finset.range n, edist (stieltjesProcessIntegral Y A (u (i + 1)) ω)
            (stieltjesProcessIntegral Y A (u i) ω)
        ≤ ∑ i ∈ Finset.range n, (C₀ : ℝ≥0∞) * μ.variation (Ioc (u i : ℝ) (u (i + 1) : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (C₀ : ℝ≥0∞) * ∑ i ∈ Finset.range n, μ.variation (Ioc (u i : ℝ) (u (i + 1) : ℝ)) := by
          rw [Finset.mul_sum]
      _ = (C₀ : ℝ≥0∞) * μ.variation (⋃ i ∈ Finset.range n, Ioc (u i : ℝ) (u (i + 1) : ℝ)) := by
          rw [measure_biUnion_finset (hdisj.set_pairwise _) fun _ _ ↦ measurableSet_Ioc]
      _ ≤ (C₀ : ℝ≥0∞) * μ.variation univ :=
          mul_le_mul_right (measure_mono (subset_univ _)) _
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)) hle

/-- **Associativity of finite-variation Stieltjes process integration**:
$\int_{(0, t]} Y_s \, d\bigl(\int_{(0, \cdot]} Z_r \, dA_r\bigr)_s =
\int_{(0, t]} (Y_s Z_s) \, dA_s$ whenever $Z, A$ are continuous and $A$ has bounded variation
on $[0, t]$. -/
theorem stieltjesProcessIntegral_assoc {Ω : Type*} (Y Z A : ℝ≥0 → Ω → ℝ) {t : ℝ≥0} {ω : Ω}
    (hZ : ContinuousOn (fun s ↦ Z s ω) (Icc 0 t))
    (hA_cont : ContinuousOn (fun s ↦ A s ω) (Icc 0 t))
    (hA_bv : BoundedVariationOn (fun s ↦ A s ω) (Icc 0 t)) :
    stieltjesProcessIntegral Y (stieltjesProcessIntegral Z A) t ω =
      stieltjesProcessIntegral (fun s ω' ↦ Y s ω' * Z s ω') A t ω := by
  let I : ℝ≥0 → Ω → ℝ := stieltjesProcessIntegral Z A
  have hI_cont : ContinuousOn (fun s ↦ I s ω) (Icc 0 t) :=
    continuousOn_stieltjesProcessIntegral hZ hA_cont hA_bv
  have hI_bv : BoundedVariationOn (fun s ↦ I s ω) (Icc 0 t) :=
    boundedVariationOn_stieltjesProcessIntegral hZ hA_cont hA_bv
  have hmaps : MapsTo Real.toNNReal (Icc 0 (t : ℝ)) (Icc 0 t) :=
    fun _ hr ↦ ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hr.2⟩
  have hAr_bv : BoundedVariationOn (fun r : ℝ ↦ A r.toNNReal ω) (Icc 0 (t : ℝ)) := by
    simpa only [NNReal.coe_zero] using
      (boundedVariationOn_comp_toNNReal_iff (fun u ↦ A u ω) 0 t).mpr hA_bv
  have hIr_bv : BoundedVariationOn (fun r : ℝ ↦ I r.toNNReal ω) (Icc 0 (t : ℝ)) := by
    simpa only [NNReal.coe_zero] using
      (boundedVariationOn_comp_toNNReal_iff (fun u ↦ I u ω) 0 t).mpr hI_bv
  have hIr_cont : ContinuousOn (fun r : ℝ ↦ I r.toNNReal ω) (Icc 0 (t : ℝ)) :=
    hI_cont.comp continuous_real_toNNReal.continuousOn hmaps
  let μ := hAr_bv.vectorMeasureIcc t.coe_nonneg
  let Z_clip : ℝ → ℝ := (Ioc 0 (t : ℝ)).indicator (fun r ↦ Z r.toNNReal ω)
  have hZ_intOn : μ.IntegrableOn (fun r : ℝ ↦ Z r.toNNReal ω) (Ioc 0 (t : ℝ)) :=
    (VectorMeasure.integrable_indicator_iff measurableSet_Ioc).mp
      ((MeasureTheory.integrable_indicator_iff measurableSet_Ioc).mpr
        (((hZ.comp continuous_real_toNNReal.continuousOn hmaps).integrableOn_Icc
          (μ := μ.variation)).mono_set Ioc_subset_Icc_self))
  have hZ_int : μ.Integrable Z_clip := hZ_intOn.integrable_indicator measurableSet_Ioc
  let ν := μ.withDensity Z_clip (ContinuousLinearMap.mul ℝ ℝ)
  have hν_eq : ν = hIr_bv.vectorMeasureIcc t.coe_nonneg := by
    rw [hIr_bv.eq_vectorMeasureIcc_iff t.coe_nonneg
      (fun x hx ↦ (hIr_cont x hx).mono (Icc_subset_Icc_left hx.1))]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · ext s hs : 1
      rw [VectorMeasure.restrict_apply _ measurableSet_Ioc hs,
        VectorMeasure.withDensity_apply hZ_int, VectorMeasure.withDensity_apply hZ_int,
        ← VectorMeasure.integral_indicator (hs.inter measurableSet_Ioc),
        ← VectorMeasure.integral_indicator hs]
      congr 1; ext r
      by_cases hrt : r ∈ Ioc 0 (t : ℝ) <;> by_cases hrs : r ∈ s <;> simp [Z_clip, hrt, hrs]
    · rw [VectorMeasure.withDensity_apply hZ_int]
      have hx_le : x.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hx.2
      have hIoc_eq : Ioc 0 x = Ioc 0 (x.toNNReal : ℝ) := by
        rw [Real.coe_toNNReal x hx.1]
      have hsub_t : Ioc 0 (x.toNNReal : ℝ) ⊆ Ioc 0 (t : ℝ) :=
        Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hx_le)
      have hcongr_Z : EqOn Z_clip (fun r ↦ Z r.toNNReal ω) (Ioc 0 (x.toNNReal : ℝ)) :=
        fun r hr ↦ Set.indicator_of_mem (hsub_t hr) _
      rw [hIoc_eq, VectorMeasure.setIntegral_congr_fun hcongr_Z,
        ← stieltjesProcessIntegral_eq_setIntegral_horizon Z A hx_le hA_cont hAr_bv,
        Real.toNNReal_zero, show I 0 ω = 0 from stieltjesProcessIntegral_zero_time _ _ _]
      dsimp only [I]; rw [sub_zero]
  rw [stieltjesProcessIntegral_def, dite_eq_left hIr_bv]
  change ∫ᵛ r, Y r.toNNReal ω ∂[ContinuousLinearMap.mul ℝ ℝ;
      (hIr_bv.vectorMeasureIcc t.coe_nonneg).restrict (Ioc 0 (t : ℝ))] = _
  rw [hIr_bv.vectorMeasureIcc_restrict t.coe_nonneg, ← hν_eq]
  dsimp only [ν]
  rw [VectorMeasure.integral_withDensity_mul hZ_int, stieltjesProcessIntegral_def,
    dite_eq_left hAr_bv, ← VectorMeasure.integral_indicator measurableSet_Ioc]
  congr 1; ext r
  by_cases hrt : r ∈ Ioc 0 (t : ℝ) <;> simp [Z_clip, hrt]

/-- Pathwise frontier congruence for `IsSkorohodReflectionSolution`: any two functions
`Y₁, Y₂ : EuclideanSpace ℝ (Fin d) → ℝ` agreeing on `frontier D` have identical Stieltjes
process integrals against `L`. -/
theorem IsSkorohodReflectionSolution.stieltjesProcessIntegral_congr_frontier
    {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    {γ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {X Xref : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {L : ℝ≥0 → Ω → ℝ}
    (hSk : IsSkorohodReflectionSolution ℱ D γ X Xref L)
    {Y₁ Y₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hEq : EqOn Y₁ Y₂ (frontier D))
    (t : ℝ≥0) (ω : Ω) :
    stieltjesProcessIntegral (fun s ω' ↦ Y₁ (Xref s ω')) L t ω =
      stieltjesProcessIntegral (fun s ω' ↦ Y₂ (Xref s ω')) L t ω := by
  let V := clippedLocalTimeStieltjes L t ω (hSk.continuous_L ω) (hSk.monotone_L ω)
  let _ : IsFiniteMeasure V.measure :=
    clippedLocalTimeStieltjes_isFiniteMeasure (hSk.continuous_L ω) (hSk.monotone_L ω)
  have hfront_int :
      ∫ r in Ioc 0 (t : ℝ), (frontier D).indicator (fun _ ↦ (1 : ℝ)) (Xref r.toNNReal ω)
        ∂V.measure = V.measure.real (Ioc 0 (t : ℝ)) := by
    have hV_Ioc : V.measure.real (Ioc 0 (t : ℝ)) = L t ω := by
      rw [Measure.real_def, V.measure_Ioc, ENNReal.toReal_ofReal]
      · change L (min (t : ℝ).toNNReal t) ω - L (min (0 : ℝ).toNNReal t) ω = L t ω
        simp [hSk.L_zero ω]
      · change 0 ≤ L (min (t : ℝ).toNNReal t) ω - L (min (0 : ℝ).toNNReal t) ω
        simpa [hSk.L_zero ω] using hSk.L_zero ω ▸ hSk.monotone_L ω zero_le
    rw [hV_Ioc]
    dsimp only [V]
    rw [← stieltjesProcessIntegral_eq_stieltjesMeasure_integral
      (fun s ω' ↦ (frontier D).indicator (fun _ ↦ (1 : ℝ)) (Xref s ω'))
      (hSk.continuous_L ω) (hSk.monotone_L ω)]
    exact hSk.localTime_on_frontier t ω
  have hdiff_zero :
      ∫ r in Ioc 0 (t : ℝ), (1 - (frontier D).indicator (fun _ ↦ (1 : ℝ)) (Xref r.toNNReal ω))
        ∂V.measure = 0 := by
    have hm_X : Measurable (fun r : ℝ ↦ Xref r.toNNReal ω) :=
      ((hSk.continuous_Xref ω).comp continuous_real_toNNReal).measurable
    have hm_ind : Measurable (fun r : ℝ ↦ (frontier D).indicator (fun _ ↦ (1 : ℝ))
        (Xref r.toNNReal ω)) :=
      (measurable_const.indicator isClosed_frontier.measurableSet).comp hm_X
    have hi_ind : IntegrableOn (fun r : ℝ ↦ (frontier D).indicator (fun _ ↦ (1 : ℝ))
        (Xref r.toNNReal ω)) (Ioc 0 (t : ℝ)) V.measure := by
      refine Integrable.of_bound hm_ind.aestronglyMeasurable 1 (Eventually.of_forall fun r ↦ ?_)
      rw [Real.norm_eq_abs]; by_cases h : Xref r.toNNReal ω ∈ frontier D <;> simp [h]
    rw [integral_sub integrableOn_const hi_ind, setIntegral_const, smul_eq_mul, mul_one,
      hfront_int, sub_self]
  have hae_diff : ∀ᵐ r ∂(V.measure.restrict (Ioc 0 (t : ℝ))),
      1 - (frontier D).indicator (fun _ ↦ (1 : ℝ)) (Xref r.toNNReal ω) = 0 := by
    have hm_X : Measurable (fun r : ℝ ↦ Xref r.toNNReal ω) :=
      ((hSk.continuous_Xref ω).comp continuous_real_toNNReal).measurable
    have hm_diff : Measurable (fun r : ℝ ↦
        1 - (frontier D).indicator (fun _ ↦ (1 : ℝ)) (Xref r.toNNReal ω)) :=
      measurable_const.sub ((measurable_const.indicator isClosed_frontier.measurableSet).comp hm_X)
    have hnn : 0 ≤ᵐ[V.measure.restrict (Ioc 0 (t : ℝ))]
        fun r : ℝ ↦ 1 - (frontier D).indicator (fun _ ↦ (1 : ℝ)) (Xref r.toNNReal ω) :=
      Eventually.of_forall fun r ↦ by
        by_cases h : Xref r.toNNReal ω ∈ frontier D <;> simp [h]
    exact (integral_eq_zero_iff_of_nonneg_ae hnn
      (Integrable.of_bound hm_diff.aestronglyMeasurable 1 (Eventually.of_forall fun r ↦ by
        rw [Real.norm_eq_abs]; by_cases h : Xref r.toNNReal ω ∈ frontier D <;> simp [h]))).mp
      hdiff_zero
  have hae_eq : (fun r : ℝ ↦ Y₁ (Xref r.toNNReal ω)) =ᵐ[V.measure.restrict (Ioc 0 (t : ℝ))]
      fun r : ℝ ↦ Y₂ (Xref r.toNNReal ω) := hae_diff.mono fun r hr ↦ by
    have hmem : Xref r.toNNReal ω ∈ frontier D := by
      by_contra hnot
      simp only [Set.indicator_of_notMem hnot, sub_zero] at hr
      linarith
    exact hEq hmem
  rw [stieltjesProcessIntegral_eq_stieltjesMeasure_integral _ (hSk.continuous_L ω)
      (hSk.monotone_L ω),
    stieltjesProcessIntegral_eq_stieltjesMeasure_integral _ (hSk.continuous_L ω)
      (hSk.monotone_L ω)]
  exact integral_congr_ae hae_eq

/-- Coordinatewise Tietze extension of any function `γ` continuous on `frontier D` to a globally
continuous vector field `γ_ext : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` agreeing with
`γ` on `frontier D`. -/
theorem continuous_extend_of_continuousOn_frontier {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {γ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hγ : ContinuousOn γ (frontier D)) :
    ∃ γ_ext : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      Continuous γ_ext ∧ EqOn γ_ext γ (frontier D) := by
  have hcomp (i : Fin d) : ∃ g : C(EuclideanSpace ℝ (Fin d), ℝ),
      ∀ x ∈ frontier D, g x = γ x i := by
    have hci : Continuous (fun x : frontier D ↦ γ x.1 i) :=
      (continuous_apply i).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).comp
        (continuousOn_iff_continuous_domRestrict.mp hγ))
    obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq isClosed_frontier
      (⟨fun x : frontier D ↦ γ x.1 i, hci⟩ : C(frontier D, ℝ))
    refine ⟨g, fun x hx ↦ ?_⟩
    exact congrArg (fun f : C(frontier D, ℝ) ↦ f ⟨x, hx⟩) hg
  choose g hg using hcomp
  refine ⟨fun x ↦ WithLp.toLp 2 (fun i ↦ g i x), ?_, ?_⟩
  · exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
      (continuous_pi fun i ↦ (g i).continuous)
  · intro x hx; ext i; exact hg i x hx

end RealNNRealAndStieltjes

end Papers.arxiv_2311_09456

end
