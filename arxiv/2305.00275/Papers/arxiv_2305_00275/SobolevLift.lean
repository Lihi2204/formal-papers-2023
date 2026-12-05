module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Zhang, Yanli Wang, Zhennan Zhou,
   "A spectral method for a Fokker-Planck equation in neuroscience with applications in neural
   networks with learning rules", arXiv:2305.00275 (v1, 2023-04-29),
   https://arxiv.org/abs/2305.00275v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00275.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Piecewise `C¹` Lifting to `H¹₀(V_min, V_F)` and Time-`C¹` Sobolev Trajectories

Canonical lifting infrastructure connecting classical piecewise `C¹` spatial profiles and
piecewise `C^{1,2}` space-time solutions to `H¹(V_min, V_F)` and `H¹₀(V_min, V_F)` trajectories
for Section 2 of Pei Zhang, Yanli Wang, and Zhennan Zhou, *A spectral method for a Fokker-Planck
equation in neuroscience with applications in neural networks with learning rules*
(`arXiv:2305.00275v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_00275.existsUnique_h1_of_piecewise_contDiffOn`,
  `Papers.arxiv_2305_00275.existsUnique_h1Zero_of_piecewise_contDiffOn`,
  `Papers.arxiv_2305_00275.h1ZeroLiftOfProfile`,
  `Papers.arxiv_2305_00275.continuousOn_h1Eval_of_continuousOn`.
- `Papers.arxiv_2305_00275.contDiffOn_slice_timeDeriv`,
  `Papers.arxiv_2305_00275.contDiffOn_time_of_piecewiseReg_on`,
  `Papers.arxiv_2305_00275.contDiffOn_h1ZeroLift_Ioc`,
  `Papers.arxiv_2305_00275.contDiffOn_h1ZeroLift_Icc`.

## Source correspondence

- `weak_formulation.tex`:
  - Definition 1 (`\label{class_solution}`, lines 33–43), Definition 2 (`\label{weak_solution}`,
    lines 67–74), and Theorem 1 (lines 76–86): `existsUnique_h1Zero_of_piecewise_contDiffOn`,
    `h1ZeroLiftOfProfile`, `contDiffOn_h1ZeroLift_Ioc`, `contDiffOn_h1ZeroLift_Icc`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_00275

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

local instance instIsFiniteMeasureIntervalOpens {V_min V_F : ℝ} :
    IsFiniteMeasure (volume.restrict (intervalOpens V_min V_F : Set ℝ)) :=
  ⟨by simp [intervalOpens]⟩

/-- Extensionality of `H¹₀(V_min, V_F)` elements by point evaluation on `[V_min, V_F]`. -/
theorem h1Zero_ext_eval {V_min V_F : ℝ} (hV : V_min < V_F)
    {u w : H1ZeroSpace V_min V_F}
    (h : ∀ v ∈ Icc V_min V_F,
      h1Eval hV (u : H1Space V_min V_F) v = h1Eval hV (w : H1Space V_min V_F) v) :
    u = w := by
  apply Subtype.ext (TauCeti.W1p.intervalRepresentativeL_injective hV ?_)
  ext ⟨v, hv⟩
  rw [← h1Eval_of_mem_Icc hV _ hv, ← h1Eval_of_mem_Icc hV _ hv, h v hv]

/-- Joint continuity on `[V_min, V_F] × J` of `(v, t) ↦ h1Eval hV (u t) v` for any continuous
trajectory `u : ℝ → H¹₀(V_min, V_F)` on `J`. -/
theorem continuousOn_h1Eval_of_continuousOn {V_min V_F : ℝ} (hV : V_min < V_F)
    {J : Set ℝ} {u : ℝ → H1ZeroSpace V_min V_F} (hu : ContinuousOn u J) :
    ContinuousOn (fun vt : ℝ × ℝ ↦ h1Eval hV (u vt.2 : H1Space V_min V_F) vt.1)
      (Icc V_min V_F ×ˢ J) := by
  intro vt₀ hvt₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hrep_cont : ContinuousWithinAt
      (fun t : ℝ ↦ TauCeti.W1p.intervalRepresentativeL hV (u t : H1Space V_min V_F)) J vt₀.2 :=
    ((TauCeti.W1p.intervalRepresentativeL hV).continuous.comp
      continuous_subtype_val).continuousAt.comp_continuousWithinAt (hu vt₀.2 hvt₀.2)
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp hrep_cont (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousAt_iff.mp
    (continuous_h1Eval hV (u vt₀.2 : H1Space V_min V_F)).continuousAt (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun vt hvt hd ↦ ?_⟩
  rw [Prod.dist_eq] at hd
  have hd₁ : dist vt.2 vt₀.2 < δ₁ :=
    (le_max_right _ _).trans_lt (hd.trans_le (min_le_left _ _))
  have hd₂ : dist vt.1 vt₀.1 < δ₂ :=
    (le_max_left _ _).trans_lt (hd.trans_le (min_le_right _ _))
  have hdiff₁ : |h1Eval hV (u vt.2 : H1Space V_min V_F) vt.1 -
      h1Eval hV (u vt₀.2 : H1Space V_min V_F) vt.1| < ε / 2 := by
    have hle := ContinuousMap.norm_coe_le_norm
      (TauCeti.W1p.intervalRepresentativeL hV (u vt.2 : H1Space V_min V_F) -
        TauCeti.W1p.intervalRepresentativeL hV (u vt₀.2 : H1Space V_min V_F))
      (projIcc V_min V_F hV.le vt.1)
    have hlt := hb₁ hvt.2 hd₁
    rw [dist_eq_norm] at hlt
    simpa [h1Eval_def, Real.norm_eq_abs] using hle.trans_lt hlt
  have hdiff₂ := hb₂ hd₂
  rw [Real.dist_eq] at hdiff₂ ⊢
  linarith [abs_sub_le (h1Eval hV (u vt.2 : H1Space V_min V_F) vt.1)
    (h1Eval hV (u vt₀.2 : H1Space V_min V_F) vt.1)
    (h1Eval hV (u vt₀.2 : H1Space V_min V_F) vt₀.1)]

private lemma ae_Ioo_split_point {V_min V_R V_F : ℝ} :
    ∀ᵐ v ∂volume.restrict (Ioo V_min V_F), v ∈ Ioo V_min V_R ∨ v ∈ Ioo V_R V_F := by
  have hne : ∀ᵐ v ∂volume, v ≠ V_R := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hne] with v hv hvr
  exact (lt_or_gt_of_ne hvr).imp (fun h ↦ ⟨hv.1, h⟩) (fun h ↦ ⟨h, hv.2⟩)

private lemma memLp_piecewise_of_continuousOn {V_min V_R V_F : ℝ}
    (hVR : V_min < V_R) (hRF : V_R < V_F) {gL gR : ℝ → ℝ}
    (hgL : ContinuousOn gL (Icc V_min V_R)) (hgR : ContinuousOn gR (Icc V_R V_F)) :
    MemLp (fun v ↦ if v < V_R then gL v else gR v) 2 (volume.restrict (Ioo V_min V_F)) := by
  let extL : ℝ → ℝ := fun v ↦ gL (projIcc V_min V_R hVR.le v)
  let extR : ℝ → ℝ := fun v ↦ gR (projIcc V_R V_F hRF.le v)
  have hcL : Continuous extL := hgL.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun v ↦ (projIcc V_min V_R hVR.le v).2
  have hcR : Continuous extR := hgR.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun v ↦ (projIcc V_R V_F hRF.le v).2
  have hmL : MemLp ((Iio V_R).indicator extL) 2 (volume.restrict (Ioo V_min V_F)) :=
    MemLp.indicator measurableSet_Iio.nullMeasurableSet
      (hcL.continuousOn.memLp_restrict_of_subset_isCompact (K := Icc V_min V_F) isCompact_Icc
        measurableSet_Ioo Ioo_subset_Icc_self 2)
  have hmR : MemLp ((Ici V_R).indicator extR) 2 (volume.restrict (Ioo V_min V_F)) :=
    MemLp.indicator measurableSet_Ici.nullMeasurableSet
      (hcR.continuousOn.memLp_restrict_of_subset_isCompact (K := Icc V_min V_F) isCompact_Icc
        measurableSet_Ioo Ioo_subset_Icc_self 2)
  refine (hmL.add hmR).ae_eq ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  by_cases hlt : v < V_R
  · have hvL : v ∈ Icc V_min V_R := ⟨hv.1.le, hlt.le⟩
    simp only [Pi.add_apply, indicator_of_mem (mem_Iio.2 hlt),
      indicator_of_notMem (show v ∉ Ici V_R from not_le.2 hlt), add_zero, hlt, ↓reduceIte, extL,
      projIcc_of_mem hVR.le hvL]
  · have hge : V_R ≤ v := le_of_not_gt hlt
    have hvR : v ∈ Icc V_R V_F := ⟨hge, hv.2.le⟩
    simp only [Pi.add_apply, indicator_of_notMem (show v ∉ Iio V_R from hlt),
      indicator_of_mem (mem_Ici.2 hge), zero_add, hlt, ↓reduceIte, extR,
      projIcc_of_mem hRF.le hvR]

private lemma gradient_ae_eq_derivWithin_on_subinterval {V_min V_F a b : ℝ}
    (hV : V_min < V_F) (hma : V_min ≤ a) (hbF : b ≤ V_F) {f : ℝ → ℝ}
    {w : H1Space V_min V_F} (hw : ∀ v ∈ Icc V_min V_F, h1Eval hV w v = f v) :
    TauCeti.W1p.gradient w =ᵐ[volume.restrict (Ioo a b)] derivWithin f (Icc a b) := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hV w] with v hv hvab
  have hvIoc : v ∈ uIoc V_min V_F := by
    rw [uIoc_of_le hV.le]
    exact ⟨hma.trans_lt hvab.1, hvab.2.le.trans hbF⟩
  have heq : (fun x ↦ TauCeti.W1p.intervalRepresentativeL hV w (projIcc V_min V_F hV.le x)) =ᶠ[𝓝 v]
      f := by
    filter_upwards [Ioo_mem_nhds hvab.1 hvab.2] with x hx
    rw [← h1Eval_def hV w x]
    exact hw x ⟨hma.trans hx.1.le, hx.2.le.trans hbF⟩
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hvab.1 hvab.2),
    ((hv hvIoc).congr_of_eventuallyEq heq.symm).deriv]

/-- Any continuous function on `[V_min, V_F]` that is `C¹` on `[V_min, V_R]` and `[V_R, V_F]`
lifts uniquely to `H¹(V_min, V_F)` with weak gradient matching the classical one-sided derivatives
almost everywhere on `(V_min, V_R)` and `(V_R, V_F)`. -/
theorem existsUnique_h1_of_piecewise_contDiffOn {V_min V_R V_F : ℝ}
    (hVR : V_min < V_R) (hRF : V_R < V_F) {f : ℝ → ℝ}
    (hfL : ContDiffOn ℝ 1 f (Icc V_min V_R)) (hfR : ContDiffOn ℝ 1 f (Icc V_R V_F)) :
    (∃! u : H1Space V_min V_F, ∀ v ∈ Icc V_min V_F, h1Eval (hVR.trans hRF) u v = f v) ∧
      ∀ u : H1Space V_min V_F,
        (∀ v ∈ Icc V_min V_F, h1Eval (hVR.trans hRF) u v = f v) →
        (TauCeti.W1p.gradient u =ᵐ[volume.restrict (Ioo V_min V_R)]
          derivWithin f (Icc V_min V_R)) ∧
        (TauCeti.W1p.gradient u =ᵐ[volume.restrict (Ioo V_R V_F)]
          derivWithin f (Icc V_R V_F)) := by
  have hV : V_min < V_F := hVR.trans hRF
  have hac : AbsolutelyContinuousOnInterval f V_min V_F :=
    ((uIcc_of_le hVR.le ▸ hfL).absolutelyContinuousOnInterval).trans
      ((uIcc_of_le hRF.le ▸ hfR).absolutelyContinuousOnInterval)
  have hdf : MemLp (deriv f) 2 (volume.restrict (Ioo V_min V_F)) := by
    refine (memLp_piecewise_of_continuousOn hVR hRF
      (hfL.continuousOn_derivWithin (uniqueDiffOn_Icc hVR) le_rfl)
      (hfR.continuousOn_derivWithin (uniqueDiffOn_Icc hRF) le_rfl)).ae_eq ?_
    filter_upwards [ae_Ioo_split_point (V_min := V_min) (V_R := V_R) (V_F := V_F)] with v hv
    rcases hv with hvL | hvR
    · simp [hvL.2, derivWithin_of_mem_nhds (Icc_mem_nhds hvL.1 hvL.2)]
    · simp [not_lt.mpr hvR.1.le, derivWithin_of_mem_nhds (Icc_mem_nhds hvR.1 hvR.2)]
  obtain ⟨u, hu, hu_uniq⟩ :=
    TauCeti.W1p.existsUnique_intervalRepresentativeL_eq (p := 2) hV hac hdf
  refine ⟨⟨u, fun v hv ↦ (h1Eval_of_mem_Icc hV u hv).trans (hu ⟨v, hv⟩),
    fun w hw ↦ hu_uniq w fun ⟨v, hv⟩ ↦ (h1Eval_of_mem_Icc hV w hv).symm.trans (hw v hv)⟩,
    fun w hw ↦ ⟨gradient_ae_eq_derivWithin_on_subinterval hV le_rfl hRF.le hw,
      gradient_ae_eq_derivWithin_on_subinterval hV hVR.le le_rfl hw⟩⟩

/-- Any continuous function `f` on `[V_min, V_F]` that is `C¹` on `[V_min, V_R]` and `[V_R, V_F]`
with `f(V_min) = f(V_F) = 0` lifts uniquely to `H¹₀(V_min, V_F)` (`H1ZeroSpace V_min V_F`), and
its weak gradient agrees almost everywhere on `(V_min, V_R)` and `(V_R, V_F)` with the one-sided
classical derivatives. -/
theorem existsUnique_h1Zero_of_piecewise_contDiffOn {V_min V_R V_F : ℝ}
    (hVR : V_min < V_R) (hRF : V_R < V_F) {f : ℝ → ℝ}
    (hfL : ContDiffOn ℝ 1 f (Icc V_min V_R)) (hfR : ContDiffOn ℝ 1 f (Icc V_R V_F))
    (hmin : f V_min = 0) (hF : f V_F = 0) :
    (∃! u : H1ZeroSpace V_min V_F,
        ∀ v ∈ Icc V_min V_F, h1Eval (hVR.trans hRF) (u : H1Space V_min V_F) v = f v) ∧
      ∀ u : H1ZeroSpace V_min V_F,
        (∀ v ∈ Icc V_min V_F, h1Eval (hVR.trans hRF) (u : H1Space V_min V_F) v = f v) →
        (TauCeti.W1p.gradient (u : H1Space V_min V_F) =ᵐ[volume.restrict (Ioo V_min V_R)]
          derivWithin f (Icc V_min V_R)) ∧
        (TauCeti.W1p.gradient (u : H1Space V_min V_F) =ᵐ[volume.restrict (Ioo V_R V_F)]
          derivWithin f (Icc V_R V_F)) := by
  have hV : V_min < V_F := hVR.trans hRF
  obtain ⟨⟨u, hu, hu_uniq⟩, hgrad⟩ := existsUnique_h1_of_piecewise_contDiffOn hVR hRF hfL hfR
  have hu0 : u ∈ H1ZeroSubmodule V_min V_F := (mem_h1ZeroSubmodule_iff_endpoints_eq_zero hV u).2
    ⟨(hu V_min (left_mem_Icc.2 hV.le)).trans hmin, (hu V_F (right_mem_Icc.2 hV.le)).trans hF⟩
  exact ⟨⟨⟨u, hu0⟩, hu, fun w hw ↦ Subtype.ext (hu_uniq w.1 hw)⟩, fun w hw ↦ hgrad w.1 hw⟩

/-- Canonical lift of a spatial profile `f : ℝ → ℝ` into `H¹₀(V_min, V_F)`, returning the unique
class whose continuous representative on `[V_min, V_F]` agrees with `f` when one exists, and `0`
otherwise. -/
def h1ZeroLiftOfProfile {V_min V_F : ℝ} (hV : V_min < V_F) (f : ℝ → ℝ) :
    H1ZeroSpace V_min V_F := by
  classical
  exact if h : ∃ u : H1ZeroSpace V_min V_F,
      ∀ v ∈ Icc V_min V_F, h1Eval hV (u : H1Space V_min V_F) v = f v
    then h.choose else 0

lemma h1ZeroLiftOfProfile_eq_of_eval {V_min V_F : ℝ} (hV : V_min < V_F) {f : ℝ → ℝ}
    {u : H1ZeroSpace V_min V_F}
    (hu : ∀ v ∈ Icc V_min V_F, h1Eval hV (u : H1Space V_min V_F) v = f v) :
    h1ZeroLiftOfProfile hV f = u := by
  classical
  have hex : ∃ w : H1ZeroSpace V_min V_F,
      ∀ v ∈ Icc V_min V_F, h1Eval hV (w : H1Space V_min V_F) v = f v := ⟨u, hu⟩
  unfold h1ZeroLiftOfProfile
  simp only [hex, ↓reduceDIte]
  exact h1Zero_ext_eval hV fun v hv ↦ (hex.choose_spec v hv).trans (hu v hv).symm

lemma h1Eval_h1ZeroLiftOfProfile_of_piecewise {V_min V_R V_F : ℝ}
    (hVR : V_min < V_R) (hRF : V_R < V_F) {f : ℝ → ℝ}
    (hfL : ContDiffOn ℝ 1 f (Icc V_min V_R)) (hfR : ContDiffOn ℝ 1 f (Icc V_R V_F))
    (hmin : f V_min = 0) (hF : f V_F = 0) {v : ℝ} (hv : v ∈ Icc V_min V_F) :
    h1Eval (hVR.trans hRF)
      (h1ZeroLiftOfProfile (hVR.trans hRF) f : H1Space V_min V_F) v = f v := by
  obtain ⟨⟨u, hu, _⟩, _⟩ := existsUnique_h1Zero_of_piecewise_contDiffOn hVR hRF hfL hfR hmin hF
  rw [h1ZeroLiftOfProfile_eq_of_eval (hVR.trans hRF) hu]
  exact hu v hv

/-- Uniform convergence on compact spatial slices `K` for functions `ContinuousOn` on `K ×ˢ J`. -/
lemma eventually_uniform_on_compact_slice {K J : Set ℝ} (hK : IsCompact K)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) {Φ : ℝ × ℝ → ℝ} (hΦ : ContinuousOn Φ (K ×ˢ J))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[J] t₀, ∀ v ∈ K, |Φ (v, t) - Φ (v, t₀)| ≤ ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let g : K × ℝ → ℝ := fun xt ↦ |Φ (xt.1.1, xt.2) - Φ (xt.1.1, t₀)|
  have hS : ∀ x : K, {xt : K × ℝ | g xt ≤ ε} ∈ 𝓝 x ×ˢ 𝓝[J] t₀ := by
    intro x
    let emb : K × ℝ → ℝ × ℝ := fun xt ↦ (xt.1.1, xt.2)
    have hemb : Continuous emb :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    have hc1 : ContinuousWithinAt (fun xt : K × ℝ ↦ Φ (xt.1.1, xt.2)) (univ ×ˢ J) (x, t₀) :=
      ContinuousWithinAt.comp (hΦ (x.1, t₀) ⟨x.2, ht₀⟩) hemb.continuousWithinAt
        fun xt hxt ↦ ⟨xt.1.2, hxt.2⟩
    have hslice : Continuous (fun y : K ↦ Φ (y.1, t₀)) :=
      hΦ.comp_continuous (continuous_subtype_val.prodMk continuous_const) fun y ↦ ⟨y.2, ht₀⟩
    have hc2 : ContinuousWithinAt (fun xt : K × ℝ ↦ Φ (xt.1.1, t₀)) (univ ×ˢ J) (x, t₀) :=
      (hslice.comp continuous_fst).continuousWithinAt
    have hg : ContinuousWithinAt g (univ ×ˢ J) (x, t₀) := (hc1.sub hc2).abs
    have hg0 : g (x, t₀) = 0 := by simp [g]
    have hmem : {xt : K × ℝ | g xt ≤ ε} ∈ 𝓝[univ ×ˢ J] (x, t₀) := hg (hg0 ▸ Iic_mem_nhds hε)
    rwa [nhdsWithin_prod_eq, nhdsWithin_univ] at hmem
  have hprod := isCompact_univ.mem_nhdsSet_prod_of_forall fun x _ ↦ hS x
  rw [nhdsSet_univ, Filter.mem_prod_iff] at hprod
  obtain ⟨U, hU, V, hV, hUV⟩ := hprod
  rw [Filter.mem_top] at hU
  filter_upwards [hV] with t ht v hv
  have hmemU : (⟨v, hv⟩ : K) ∈ U := hU.symm ▸ mem_univ _
  exact hUV (mk_mem_prod hmemU ht)

/-- Partial time differentiability and continuity of `derivWithin (g v) J` from joint `C¹`
regularity on `K ×ˢ J`. -/
lemma contDiffOn_slice_timeDeriv {K J : Set ℝ} (hK_ud : UniqueDiffOn ℝ K)
    (hJ_ud : UniqueDiffOn ℝ J) {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) (K ×ˢ J)) :
    (∀ v ∈ K, ∀ t ∈ J, HasDerivWithinAt (g v) (derivWithin (g v) J t) J t) ∧
    ContinuousOn (fun vt : ℝ × ℝ ↦ derivWithin (g vt.1) J vt.2) (K ×ˢ J) := by
  have hpoint : ∀ v ∈ K, ∀ t ∈ J, HasDerivWithinAt (g v)
      (fderivWithin ℝ (Function.uncurry g) (K ×ˢ J) (v, t) (0, 1)) J t := fun v hv t ht ↦
    ((hg.differentiableOn one_ne_zero (v, t) ⟨hv, ht⟩).hasFDerivWithinAt).comp_hasDerivWithinAt t
      ((hasDerivWithinAt_const t J v).prodMk (hasDerivWithinAt_id t J)) fun s hs ↦ ⟨hv, hs⟩
  have heq : ∀ v ∈ K, ∀ t ∈ J,
      derivWithin (g v) J t = fderivWithin ℝ (Function.uncurry g) (K ×ˢ J) (v, t) (0, 1) :=
    fun v hv t ht ↦ (hpoint v hv t ht).derivWithin (hJ_ud t ht)
  refine ⟨fun v hv t ht ↦ heq v hv t ht ▸ hpoint v hv t ht, ?_⟩
  exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn
    (hg.continuousOn_fderivWithin (hK_ud.prod hJ_ud) le_rfl)).congr
    fun ⟨v, t⟩ hvt ↦ heq v hvt.1 t hvt.2

private lemma mvt_slice_bound {J : Set ℝ} {g : ℝ → ℝ} {t₀ s M : ℝ}
    (hd : ∀ τ ∈ uIcc t₀ s, HasDerivWithinAt g (derivWithin g J τ) J τ)
    (hsub : uIcc t₀ s ⊆ J)
    (hb : ∀ τ ∈ uIcc t₀ s, |derivWithin g J τ - derivWithin g J t₀| ≤ M) :
    |g s - g t₀ - (s - t₀) * derivWithin g J t₀| ≤ M * |s - t₀| := by
  let q : ℝ → ℝ := fun τ ↦ g τ - τ * derivWithin g J t₀
  have hqd : ∀ τ ∈ uIcc t₀ s,
      HasDerivWithinAt q (derivWithin g J τ - derivWithin g J t₀) (uIcc t₀ s) τ := fun τ hτ ↦ by
    have hd2 : HasDerivWithinAt (fun y : ℝ ↦ y * derivWithin g J t₀)
        (derivWithin g J t₀) (uIcc t₀ s) τ := by
      simpa only [one_mul] using
        (hasDerivAt_id' τ).hasDerivWithinAt.mul_const (derivWithin g J t₀)
    exact ((hd τ hτ).mono hsub).sub hd2
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hqd
    (fun τ hτ ↦ by simpa only [Real.norm_eq_abs] using hb τ hτ)
    (convex_uIcc t₀ s) left_mem_uIcc right_mem_uIcc
  have hq_eq : q s - q t₀ = g s - g t₀ - (s - t₀) * derivWithin g J t₀ := by dsimp [q]; ring
  simpa only [hq_eq, Real.norm_eq_abs] using hmvt

private lemma piecewise_lp_hasDerivWithinAt_and_continuousOn {V_min V_R V_F : ℝ}
    (hVR : V_min < V_R) (hRF : V_R < V_F) {J : Set ℝ}
    (hJ_conv : Convex ℝ J) (hJ_ud : UniqueDiffOn ℝ J) {gL gR : ℝ → ℝ → ℝ}
    (hgL : ContDiffOn ℝ 1 (Function.uncurry gL) (Icc V_min V_R ×ˢ J))
    (hgR : ContDiffOn ℝ 1 (Function.uncurry gR) (Icc V_R V_F ×ˢ J))
    {F : ℝ → Lp ℝ 2 (volume.restrict (Ioo V_min V_F))}
    (hF : ∀ s ∈ J, (F s : ℝ → ℝ) =ᵐ[volume.restrict (Ioo V_min V_F)]
        fun v ↦ if v < V_R then gL v s else gR v s) :
    ∃ F' : ℝ → Lp ℝ 2 (volume.restrict (Ioo V_min V_F)),
      ContinuousOn F' J ∧ (∀ t ∈ J, HasDerivWithinAt F (F' t) J t) ∧
      (∀ t ∈ J, (F' t : ℝ → ℝ) =ᵐ[volume.restrict (Ioo V_min V_F)]
        fun v ↦ if v < V_R then derivWithin (gL v) J t else derivWithin (gR v) J t) := by
  classical
  have hV : V_min < V_F := hVR.trans hRF
  obtain ⟨hL_d, hL_cont⟩ := contDiffOn_slice_timeDeriv (uniqueDiffOn_Icc hVR) hJ_ud hgL
  obtain ⟨hR_d, hR_cont⟩ := contDiffOn_slice_timeDeriv (uniqueDiffOn_Icc hRF) hJ_ud hgR
  let Gt : ℝ → ℝ → ℝ := fun t v ↦
    if v < V_R then derivWithin (gL v) J t else derivWithin (gR v) J t
  have hGt_mem : ∀ t ∈ J, MemLp (Gt t) 2 (volume.restrict (Ioo V_min V_F)) := fun t ht ↦
    memLp_piecewise_of_continuousOn hVR hRF
      (hL_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun v hv ↦ ⟨hv, ht⟩)
      (hR_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun v hv ↦ ⟨hv, ht⟩)
  let F' : ℝ → Lp ℝ 2 (volume.restrict (Ioo V_min V_F)) :=
    fun t ↦ if ht : t ∈ J then (hGt_mem t ht).toLp (Gt t) else 0
  let Cvol : ℝ := volume.real (Ioo V_min V_F) ^ (2 : ℝ)⁻¹
  have hCvol_pos : 0 < Cvol :=
    Real.rpow_pos_of_pos (by simp [Real.volume_real_Ioo, sub_pos.mpr hV]) _
  have hnorm_bound : ∀ (Lp_el : Lp ℝ 2 (volume.restrict (Ioo V_min V_F))) (fn : ℝ → ℝ) (M : ℝ),
      0 ≤ M → (Lp_el : ℝ → ℝ) =ᵐ[volume.restrict (Ioo V_min V_F)] fn →
      (∀ v ∈ Ioo V_min V_F, v ≠ V_R → |fn v| ≤ M) → ‖Lp_el‖ ≤ Cvol * M := by
    intro Lp_el fn M _ hae hpt
    have hmem : MemLp fn 2 (volume.restrict (Ioo V_min V_F)) := (Lp.memLp Lp_el).ae_eq hae
    rw [Lp.ext_iff.2 (hae.trans hmem.coeFn_toLp.symm)]
    refine MemLp.norm_toLp_le_measureReal_rpow_mul (by simp) (by simp [Real.volume_Ioo]) hmem ?_
    filter_upwards [ae_Ioo_split_point (V_min := V_min) (V_R := V_R) (V_F := V_F)] with v hv
    rcases hv with hvL | hvR
    · simpa [Real.norm_eq_abs] using hpt v ⟨hvL.1, hvL.2.trans hRF⟩ hvL.2.ne
    · simpa [Real.norm_eq_abs] using hpt v ⟨hVR.trans hvR.1, hvR.2⟩ hvR.1.ne'
  refine ⟨F', ?_, ?_, fun t ht ↦ by
    simp only [F', ht, ↓reduceDIte]; exact (hGt_mem t ht).coeFn_toLp⟩
  · intro t₀ ht₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hδ : 0 < ε / (2 * Cvol) := div_pos hε (mul_pos zero_lt_two hCvol_pos)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      ((eventually_uniform_on_compact_slice isCompact_Icc ht₀ hL_cont hδ).and
        (eventually_uniform_on_compact_slice isCompact_Icc ht₀ hR_cont hδ))
    refine ⟨r, hr, fun t ht hdist ↦ ?_⟩
    obtain ⟨hbL, hbR⟩ := hball ⟨hdist, ht⟩
    rw [dist_eq_norm]
    have hae_sub : ((F' t - F' t₀ : Lp ℝ 2 _) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo V_min V_F)]
        fun v ↦ Gt t v - Gt t₀ v := by
      simp only [F', ht, ht₀, ↓reduceDIte]
      exact (Lp.coeFn_sub _ _).trans ((hGt_mem t ht).coeFn_toLp.sub (hGt_mem t₀ ht₀).coeFn_toLp)
    have hle := hnorm_bound (F' t - F' t₀) _ (ε / (2 * Cvol)) hδ.le hae_sub fun v hv _ ↦ by
      by_cases hlt : v < V_R
      · simpa [Gt, hlt] using hbL v ⟨hv.1.le, hlt.le⟩
      · simpa [Gt, hlt] using hbR v ⟨le_of_not_gt hlt, hv.2.le⟩
    have hcalc : Cvol * (ε / (2 * Cvol)) = ε / 2 := by field_simp [hCvol_pos.ne']
    linarith
  · intro t₀ ht₀
    rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have hδ : 0 < c / Cvol := div_pos hc hCvol_pos
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      ((eventually_uniform_on_compact_slice isCompact_Icc ht₀ hL_cont hδ).and
        (eventually_uniform_on_compact_slice isCompact_Icc ht₀ hR_cont hδ))
    filter_upwards [Metric.mem_nhdsWithin_iff.mpr ⟨r, hr, Subset.rfl⟩] with s ⟨hdist, hs⟩
    have hconv_sub : ∀ τ ∈ uIcc t₀ s, τ ∈ Metric.ball t₀ r ∩ J :=
      ((convex_ball t₀ r).inter hJ_conv).ordConnected.uIcc_subset
        ⟨Metric.mem_ball_self hr, ht₀⟩ ⟨hdist, hs⟩
    have hae_rem :
        ((F s - F t₀ - (s - t₀) • F' t₀ : Lp ℝ 2 _) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo V_min V_F)]
          fun v ↦ (if v < V_R then gL v s else gR v s) -
            (if v < V_R then gL v t₀ else gR v t₀) - (s - t₀) * Gt t₀ v := by
      simp only [F', ht₀, ↓reduceDIte]
      filter_upwards [Lp.coeFn_sub (F s - F t₀) ((s - t₀) • (hGt_mem t₀ ht₀).toLp (Gt t₀)),
        Lp.coeFn_sub (F s) (F t₀), Lp.coeFn_smul (s - t₀) ((hGt_mem t₀ ht₀).toLp (Gt t₀)),
        hF s hs, hF t₀ ht₀, (hGt_mem t₀ ht₀).coeFn_toLp] with v h1 h2 h3 h4 h5 h6
      simp only [h1, Pi.sub_apply, h2, h3, Pi.smul_apply, smul_eq_mul, h4, h5, h6]
    have hle := hnorm_bound (F s - F t₀ - (s - t₀) • F' t₀) _ ((c / Cvol) * |s - t₀|)
      (mul_nonneg hδ.le (abs_nonneg _)) hae_rem fun v hv _ ↦ by
        by_cases hlt : v < V_R
        · simpa only [Gt, hlt, ↓reduceIte] using mvt_slice_bound
            (fun τ hτ ↦ hL_d v ⟨hv.1.le, hlt.le⟩ τ (hconv_sub τ hτ).2)
            (fun τ hτ ↦ (hconv_sub τ hτ).2)
            (fun τ hτ ↦ (hball (hconv_sub τ hτ)).1 v ⟨hv.1.le, hlt.le⟩)
        · simpa only [Gt, hlt, ↓reduceIte] using mvt_slice_bound
            (fun τ hτ ↦ hR_d v ⟨le_of_not_gt hlt, hv.2.le⟩ τ (hconv_sub τ hτ).2)
            (fun τ hτ ↦ (hconv_sub τ hτ).2)
            (fun τ hτ ↦ (hball (hconv_sub τ hτ)).2 v ⟨le_of_not_gt hlt, hv.2.le⟩)
    have hcalc : Cvol * (c / Cvol * |s - t₀|) = c * ‖s - t₀‖ := by
      rw [Real.norm_eq_abs]; field_simp [hCvol_pos.ne']
    exact hle.trans_eq hcalc

private lemma closedSubmodule_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : ClosedSubmodule ℝ E) {J : Set ℝ} (hJ_conv : Convex ℝ J)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) (hnontriv : ∃ a ∈ J, a ≠ t₀) {f : ℝ → M} {d : E}
    (hd : HasDerivWithinAt (fun s ↦ (f s : E)) d J t₀) :
    ∃ dM : M, (dM : E) = d ∧ HasDerivWithinAt f dM J t₀ := by
  obtain ⟨a, haJ, hne⟩ := hnontriv
  let seq : ℕ → ℝ := fun n ↦ (1 - ((n : ℝ) + 2)⁻¹) * t₀ + ((n : ℝ) + 2)⁻¹ * a
  have hinv_pos : ∀ n : ℕ, 0 < ((n : ℝ) + 2)⁻¹ := fun n ↦ inv_pos.mpr (by positivity)
  have hinv_lt : ∀ n : ℕ, ((n : ℝ) + 2)⁻¹ < 1 := fun n ↦ by rw [inv_lt_one_iff₀]; right; linarith
  have hseq_mem : ∀ n : ℕ, seq n ∈ J \ {t₀} := fun n ↦ ⟨
    hJ_conv ht₀ haJ (sub_nonneg.mpr (hinv_lt n).le) (hinv_pos n).le (by ring), fun heq ↦ by
      simp only [mem_singleton_iff, seq] at heq
      have hmul : ((n : ℝ) + 2)⁻¹ * (a - t₀) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).elim (hinv_pos n).ne' (hne ∘ sub_eq_zero.mp)⟩
  have htend_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend_seq : Tendsto seq atTop (𝓝[J \ {t₀}] t₀) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Filter.Eventually.of_forall hseq_mem)
    have hlim := (((tendsto_const_nhds (x := (1 : ℝ))).sub htend_inv).mul_const t₀).add
      (htend_inv.mul_const a)
    simpa [seq] using hlim
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hd).comp htend_seq
  have hd_mem : d ∈ (M : Set E) := M.isClosed'.mem_of_tendsto hslope
    (Filter.Eventually.of_forall fun n ↦ by
      dsimp [Function.comp_def, slope_def_module]
      exact M.toSubmodule.smul_mem _ (M.toSubmodule.sub_mem (f (seq n)).2 (f t₀).2))
  refine ⟨⟨d, hd_mem⟩, rfl, ?_⟩
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hd ⊢
  exact hd

/-- General time-`C¹` Sobolev trajectory lifting on a convex interval `J`: if a trajectory
`u : ℝ → H¹₀(V_min, V_F)` evaluates on `[V_min, V_F] × J` to a piecewise `C¹` profile `p` whose
one-sided spatial derivatives are also `C¹` on `[V_min, V_R] × J` and `[V_R, V_F] × J`, then `u`
is `ContDiffOn ℝ 1` on `J` and the value component of `derivWithin u J t` agrees a.e. with
`v ↦ derivWithin (p v) J t`. -/
theorem contDiffOn_time_of_piecewiseReg_on {V_min V_R V_F : ℝ}
    (hVR : V_min < V_R) (hRF : V_R < V_F) {J : Set ℝ}
    (hJ_conv : Convex ℝ J) (hJ_ud : UniqueDiffOn ℝ J)
    (hJ_nontriv : ∀ t ∈ J, ∃ s ∈ J, s ≠ t)
    {p : ℝ → ℝ → ℝ} {u : ℝ → H1ZeroSpace V_min V_F}
    (hpL : ContDiffOn ℝ 1 (Function.uncurry p) (Icc V_min V_R ×ˢ J))
    (hpR : ContDiffOn ℝ 1 (Function.uncurry p) (Icc V_R V_F ×ˢ J))
    (hdpL : ContDiffOn ℝ 1
      (fun vt : ℝ × ℝ ↦ derivWithin (fun v ↦ p v vt.2) (Icc V_min V_R) vt.1)
      (Icc V_min V_R ×ˢ J))
    (hdpR : ContDiffOn ℝ 1
      (fun vt : ℝ × ℝ ↦ derivWithin (fun v ↦ p v vt.2) (Icc V_R V_F) vt.1)
      (Icc V_R V_F ×ˢ J))
    (hu_eval : ∀ t ∈ J, ∀ v ∈ Icc V_min V_F,
      h1Eval (hVR.trans hRF) (u t : H1Space V_min V_F) v = p v t) :
    ContDiffOn ℝ 1 u J ∧
      ∀ t ∈ J,
        TauCeti.W1p.value ((derivWithin u J t : H1ZeroSpace V_min V_F) : H1Space V_min V_F) =ᵐ[
          volume.restrict (Ioo V_min V_F)]
          fun v ↦ derivWithin (fun s ↦ p v s) J t := by
  have hV : V_min < V_F := hVR.trans hRF
  let Ω := intervalOpens V_min V_F
  let μ := volume.restrict (Ioo V_min V_F)
  have hval_ae : ∀ s ∈ J,
      (TauCeti.W1p.value (u s : H1Space V_min V_F) : ℝ → ℝ) =ᵐ[μ]
        fun v ↦ if v < V_R then p v s else p v s := fun s hs ↦ by
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hV (u s : H1Space V_min V_F),
      ae_restrict_mem measurableSet_Ioo] with v hv hvIoo
    rw [hv, ← h1Eval_def hV, hu_eval s hs v (Ioo_subset_Icc_self hvIoo), ite_self]
  let pvL : ℝ → ℝ → ℝ := fun v s ↦ derivWithin (fun w ↦ p w s) (Icc V_min V_R) v
  let pvR : ℝ → ℝ → ℝ := fun v s ↦ derivWithin (fun w ↦ p w s) (Icc V_R V_F) v
  have hgrad_ae : ∀ s ∈ J,
      (TauCeti.W1p.gradient (u s : H1Space V_min V_F) : ℝ → ℝ) =ᵐ[μ]
        fun v ↦ if v < V_R then pvL v s else pvR v s := by
    intro s hs
    have hsL : ContDiffOn ℝ 1 (fun w ↦ p w s) (Icc V_min V_R) :=
      hpL.comp (contDiff_id.prodMk (contDiff_const (c := s))).contDiffOn fun v hv ↦ ⟨hv, hs⟩
    have hsR : ContDiffOn ℝ 1 (fun w ↦ p w s) (Icc V_R V_F) :=
      hpR.comp (contDiff_id.prodMk (contDiff_const (c := s))).contDiffOn fun v hv ↦ ⟨hv, hs⟩
    obtain ⟨_, hgr⟩ := existsUnique_h1_of_piecewise_contDiffOn hVR hRF hsL hsR
    obtain ⟨hgL_ae, hgR_ae⟩ := hgr (u s : H1Space V_min V_F) (hu_eval s hs)
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hgL_ae hgR_ae ⊢
    filter_upwards [hgL_ae, hgR_ae, (ae_restrict_iff' measurableSet_Ioo).mp
      (ae_Ioo_split_point (V_min := V_min) (V_R := V_R) (V_F := V_F))] with v h1 h2 hsp hv
    exact (hsp hv).elim (fun hL ↦ by simp [hL.2, pvL, h1 hL])
      (fun hR ↦ by simp [not_lt.mpr hR.1.le, pvR, h2 hR])
  obtain ⟨V', hV'_cont, hV'_deriv, hV'_ae⟩ :=
    piecewise_lp_hasDerivWithinAt_and_continuousOn hVR hRF hJ_conv hJ_ud hpL hpR hval_ae
  obtain ⟨G', hG'_cont, hG'_deriv, _⟩ :=
    piecewise_lp_hasDerivWithinAt_and_continuousOn (gL := pvL) (gR := pvR)
      hVR hRF hJ_conv hJ_ud hdpL hdpR hgrad_ae
  let inlL : Lp ℝ 2 μ →L[ℝ] TauCeti.Sobolev1JetLp volume Ω 2 :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inl ℝ ℝ ℝ).compLpL 2 μ
  let inrL : Lp ℝ 2 μ →L[ℝ] TauCeti.Sobolev1JetLp volume Ω 2 :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inr ℝ ℝ ℝ).compLpL 2 μ
  have hval_jet : ∀ a b : Lp ℝ 2 μ, TauCeti.Sobolev1JetLp.value (inlL a + inrL b) = a := by
    intro a b; apply Lp.ext
    filter_upwards [TauCeti.Sobolev1JetLp.value_apply_ae (inlL a + inrL b),
      Lp.coeFn_add (inlL a) (inrL b),
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.inl ℝ ℝ ℝ).coeFn_compLpL a,
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.inr ℝ ℝ ℝ).coeFn_compLpL b] with x hval hadd hinl hinr
    simp only [hval, hadd, Pi.add_apply, inlL, inrL, hinl, hinr, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply,
      WithLp.add_fst, WithLp.toLp_fst, add_zero]
  have hgrad_jet : ∀ a b : Lp ℝ 2 μ, TauCeti.Sobolev1JetLp.gradient (inlL a + inrL b) = b := by
    intro a b; apply Lp.ext
    filter_upwards [TauCeti.Sobolev1JetLp.gradient_apply_ae (inlL a + inrL b),
      Lp.coeFn_add (inlL a) (inrL b),
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.inl ℝ ℝ ℝ).coeFn_compLpL a,
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.inr ℝ ℝ ℝ).coeFn_compLpL b] with x hgr hadd hinl hinr
    simp only [hgr, hadd, Pi.add_apply, inlL, inrL, hinl, hinr, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply,
      WithLp.add_snd, WithLp.toLp_snd, zero_add]
  have hjet_decomp : ∀ w : H1Space V_min V_F,
      (w : TauCeti.Sobolev1JetLp volume Ω 2) =
        inlL (TauCeti.W1p.value w) + inrL (TauCeti.W1p.gradient w) := by
    intro w
    rw [TauCeti.W1p.value_coe, TauCeti.W1p.gradient_coe]
    exact TauCeti.Sobolev1JetLp.ext (hval_jet _ _).symm (hgrad_jet _ _).symm
  let jetOf : ℝ → TauCeti.Sobolev1JetLp volume Ω 2 := fun s ↦ (u s : H1Space V_min V_F)
  have hu_deriv : ∀ t ∈ J, ∃ u' : H1ZeroSpace V_min V_F,
      ((u' : H1Space V_min V_F) : TauCeti.Sobolev1JetLp volume Ω 2) = inlL (V' t) + inrL (G' t) ∧
      HasDerivWithinAt u u' J t := by
    intro t ht
    have hjd : HasDerivWithinAt jetOf (inlL (V' t) + inrL (G' t)) J t :=
      ((inlL.hasFDerivAt.comp_hasDerivWithinAt t (hV'_deriv t ht)).add
        (inrL.hasFDerivAt.comp_hasDerivWithinAt t (hG'_deriv t ht))).congr
        (fun s _ ↦ hjet_decomp (u s : H1Space V_min V_F)) (hjet_decomp (u t : H1Space V_min V_F))
    obtain ⟨w', hw'_eq, hw'_d⟩ := closedSubmodule_hasDerivWithinAt
      (TauCeti.w1pSubmodule volume Ω 2) hJ_conv ht (hJ_nontriv t ht) hjd
    obtain ⟨u', hu'_eq, hu'_d⟩ := closedSubmodule_hasDerivWithinAt
      (TauCeti.w1p0Submodule volume Ω 2) hJ_conv ht (hJ_nontriv t ht) hw'_d
    exact ⟨u', by rw [hu'_eq, hw'_eq], hu'_d⟩
  refine ⟨(contDiffOn_one_iff_derivWithin hJ_ud).mpr
    ⟨fun t ht ↦ (hu_deriv t ht).choose_spec.2.differentiableWithinAt, ?_⟩, ?_⟩
  · have hcont_jet : ContinuousOn
        (fun t ↦ (((derivWithin u J t : H1ZeroSpace V_min V_F) : H1Space V_min V_F) :
          TauCeti.Sobolev1JetLp volume Ω 2)) J :=
      ((inlL.continuous.comp_continuousOn hV'_cont).add
        (inrL.continuous.comp_continuousOn hG'_cont)).congr fun t ht ↦ by
        obtain ⟨u', hu'_eq, hd⟩ := hu_deriv t ht
        rw [hd.derivWithin (hJ_ud t ht), hu'_eq]; rfl
    intro t₀ ht₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨r, hr, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont_jet t₀ ht₀) ε hε
    exact ⟨r, hr, fun t ht hdist ↦ hball ht hdist⟩
  · intro t ht
    obtain ⟨u', hu'_eq, hd⟩ := hu_deriv t ht
    rw [hd.derivWithin (hJ_ud t ht), TauCeti.W1p.value_coe, hu'_eq, hval_jet]
    filter_upwards [hV'_ae t ht] with v hv
    simpa only [ite_self] using hv

/-- Canonical lifting of a classical solution `p` of Eq. (2.1) into a trajectory
`u : ℝ → H¹₀(V_min, V_F)` that is `ContDiffOn ℝ 1` on `(0, T]`, with `(u t)(v) = p(v, t)` on
`[V_min, V_F] × (0, T]` and weak time derivative matching `∂_t p` almost everywhere. -/
theorem contDiffOn_h1ZeroLift_Ioc {V_min V_R V_F T a₀ a₁ b : ℝ}
    (hVR : V_min < V_R) (hRF : V_R < V_F) {p₀ : ℝ → ℝ} {p : ℝ → ℝ → ℝ}
    (hp : IsClassicalSolution V_min V_R V_F T a₀ a₁ b p₀ p) :
    let hV : V_min < V_F := hVR.trans hRF
    let u : ℝ → H1ZeroSpace V_min V_F := fun t ↦ h1ZeroLiftOfProfile hV (fun v ↦ p v t)
    ContDiffOn ℝ 1 u (Ioc 0 T) ∧
      (∀ t ∈ Ioc 0 T, ∀ v ∈ Icc V_min V_F, h1Eval hV (u t : H1Space V_min V_F) v = p v t) ∧
      (∀ t ∈ Ioc 0 T,
        TauCeti.W1p.value ((derivWithin u (Ioc 0 T) t : H1ZeroSpace V_min V_F) :
            H1Space V_min V_F) =ᵐ[volume.restrict (Ioo V_min V_F)]
          fun v ↦ derivWithin (fun s ↦ p v s) (Ioc 0 T) t) := by
  intro hV u
  have hu_eval : ∀ t ∈ Ioc 0 T, ∀ v ∈ Icc V_min V_F,
      h1Eval hV (u t : H1Space V_min V_F) v = p v t := fun t ht v hv ↦
    h1Eval_h1ZeroLiftOfProfile_of_piecewise hVR hRF
      (hp.reg.contDiffOn_left.comp (contDiff_id.prodMk (contDiff_const (c := t))).contDiffOn
        fun w hw ↦ ⟨hw, ht⟩)
      (hp.reg.contDiffOn_right.comp (contDiff_id.prodMk (contDiff_const (c := t))).contDiffOn
        fun w hw ↦ ⟨hw, ht⟩)
      (hp.bc_V_min t ht) (hp.bc_V_F t ht) hv
  have hnontriv : ∀ t ∈ Ioc 0 T, ∃ s ∈ Ioc 0 T, s ≠ t := fun t ht ↦
    ⟨t / 2, ⟨half_pos ht.1, (half_le_self ht.1.le).trans ht.2⟩, by linarith [ht.1]⟩
  obtain ⟨hcont, hval⟩ := contDiffOn_time_of_piecewiseReg_on hVR hRF (convex_Ioc 0 T)
    (uniqueDiffOn_Ioc 0 T) hnontriv hp.reg.contDiffOn_left hp.reg.contDiffOn_right
    hp.reg.contDiffOn_deriv_left hp.reg.contDiffOn_deriv_right hu_eval
  exact ⟨hcont, hu_eval, hval⟩

/-- Lifting of a space-time profile `p` with piecewise `C¹` regularity on the closed cylinder
`[0, T]` into a `C¹([0, T]; H¹₀(V_min, V_F))` trajectory. -/
theorem contDiffOn_h1ZeroLift_Icc {V_min V_R V_F T : ℝ}
    (hVR : V_min < V_R) (hRF : V_R < V_F) (hT : 0 < T) {p : ℝ → ℝ → ℝ}
    (hpL : ContDiffOn ℝ 1 (Function.uncurry p) (Icc V_min V_R ×ˢ Icc 0 T))
    (hpR : ContDiffOn ℝ 1 (Function.uncurry p) (Icc V_R V_F ×ˢ Icc 0 T))
    (hdpL : ContDiffOn ℝ 1
      (fun vt : ℝ × ℝ ↦ derivWithin (fun v ↦ p v vt.2) (Icc V_min V_R) vt.1)
      (Icc V_min V_R ×ˢ Icc 0 T))
    (hdpR : ContDiffOn ℝ 1
      (fun vt : ℝ × ℝ ↦ derivWithin (fun v ↦ p v vt.2) (Icc V_R V_F) vt.1)
      (Icc V_R V_F ×ˢ Icc 0 T))
    (hbc_min : ∀ t ∈ Icc 0 T, p V_min t = 0)
    (hbc_F : ∀ t ∈ Icc 0 T, p V_F t = 0) :
    let hV : V_min < V_F := hVR.trans hRF
    let u : ℝ → H1ZeroSpace V_min V_F := fun t ↦ h1ZeroLiftOfProfile hV (fun v ↦ p v t)
    ContDiffOn ℝ 1 u (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, ∀ v ∈ Icc V_min V_F, h1Eval hV (u t : H1Space V_min V_F) v = p v t) ∧
      (∀ t ∈ Icc 0 T,
        TauCeti.W1p.value ((derivWithin u (Icc 0 T) t : H1ZeroSpace V_min V_F) :
            H1Space V_min V_F) =ᵐ[volume.restrict (Ioo V_min V_F)]
          fun v ↦ derivWithin (fun s ↦ p v s) (Icc 0 T) t) := by
  intro hV u
  have hu_eval : ∀ t ∈ Icc 0 T, ∀ v ∈ Icc V_min V_F,
      h1Eval hV (u t : H1Space V_min V_F) v = p v t := fun t ht v hv ↦
    h1Eval_h1ZeroLiftOfProfile_of_piecewise hVR hRF
      (hpL.comp (contDiff_id.prodMk (contDiff_const (c := t))).contDiffOn fun w hw ↦ ⟨hw, ht⟩)
      (hpR.comp (contDiff_id.prodMk (contDiff_const (c := t))).contDiffOn fun w hw ↦ ⟨hw, ht⟩)
      (hbc_min t ht) (hbc_F t ht) hv
  have hnontriv : ∀ t ∈ Icc 0 T, ∃ s ∈ Icc 0 T, s ≠ t := fun t _ ↦
    if ht0 : t = 0 then ⟨T, ⟨hT.le, le_rfl⟩, ht0 ▸ hT.ne'⟩
    else ⟨0, ⟨le_rfl, hT.le⟩, Ne.symm ht0⟩
  obtain ⟨hcont, hval⟩ := contDiffOn_time_of_piecewiseReg_on hVR hRF (convex_Icc 0 T)
    (uniqueDiffOn_Icc hT) hnontriv hpL hpR hdpL hdpR hu_eval
  exact ⟨hcont, hu_eval, hval⟩

end Papers.arxiv_2305_00275

end
