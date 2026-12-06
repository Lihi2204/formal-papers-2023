/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory J. Galloway, "A note on null
   distance and causality encoding", arXiv:2306.17128 (v1), https://arxiv.org/abs/2306.17128v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17128.Defs
public import PaperLib.Geometry.Lorentzian.CauchyHorizon
public import PaperLib.Geometry.Lorentzian.OpenSpacetime
public import PaperLib.Geometry.Lorentzian.ProperTimeFunction
public import Mathlib.Analysis.Normed.Module.Connected
public import TauCeti.Geometry.Manifold.Riemannian.Circle
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

import Papers.arxiv_2306_17128.FutureCausalCompleteness
import PaperLib.Geometry.Lorentzian.CauchyHorizonSlice
import PaperLib.Geometry.Lorentzian.NullCausalityEncoding
import PaperLib.Geometry.Lorentzian.NullDistanceTopology
import PaperLib.Geometry.Lorentzian.NullWickComparison
import PaperLib.Geometry.Lorentzian.ProductSpacetime
import PaperLib.Geometry.Lorentzian.WickMetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Counterexamples and Spacetime Witnesses for Null Distance and Causal Completeness

Formalizes the wedge spacetime counterexamples and spacetime witnesses from Galloway's note on
null distance and causality encoding (`Papers/arxiv_2306_17128/PuncturedMinkowski.lean` treats
the `(1 + n)`-dimensional punctured Minkowski examples), including:

* A connected `2`-dimensional wedge spacetime disproving the paper's literal claim that future
  and past Cauchy hypersurfaces are necessarily connected (and showing level sets of a time
  function need not be connected).
* A punctured Minkowski counterexample showing that a locally anti-Lipschitz time function need
  not globally encode causality (`[SorVega]`), both for `nullDist`/`LipCausalLe` and for
  `piecewiseNullDist`/`CausalLe`.
* A compact-slice Lorentzian product witness on `Circle × ℝ` satisfying properness, compact
  future causally complete Lipschitz and piecewise-smooth Cauchy slices, global causality encoding
  (both locally Lipschitz and piecewise-smooth), and global hyperbolicity (`dim = 1 + 1`), under
  standard Lean axioms.

## Source correspondence

* `main.tex` (arXiv:2306.17128v1):
  - `not_isPreconnected_levelSet_witness` (line 314)
  - `not_encodesCausality_timeFunction_witness`,
    `not_encodesCausality_piecewiseNullDist_witness` (line 340)
  - `not_isPreconnected_futureCauchy_wedge_counterexample`,
    `not_isPreconnected_pastCauchy_wedge_counterexample` (line 360)
  - `compact_slice_circle_prod_witness`, `compact_slice_circle_prod_piecewise_witness`
    (line 366, Corollary 5)
-/

public section

open Bundle Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace Papers.arxiv_2306_17128

open Manifold PaperLib.Geometry.Lorentzian TauCeti TauCeti.Manifold

/-! ### 1. Shared Minkowski and Open-Submanifold Helpers -/

section SharedHelpers

private theorem isCompact_preimage_open {U : Opens (ℝ × ℝ)} {K₀ : Set (ℝ × ℝ)}
    (hK₀ : IsCompact K₀) (hsub : K₀ ⊆ (U : Set (ℝ × ℝ))) :
    IsCompact ((Subtype.val : U → ℝ × ℝ) ⁻¹' K₀) := by
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff,
    show (Subtype.val : U → ℝ × ℝ) '' (Subtype.val ⁻¹' K₀) = K₀ from
      Set.ext fun z ↦ ⟨fun ⟨_, hx, h⟩ ↦ h ▸ hx, fun hz ↦ ⟨⟨z, hsub hz⟩, hz, rfl⟩⟩]
  exact hK₀

private theorem minkowski_time_snd_isTimeFunction :
    IsTimeFunction minkowskiTimeOrientation2 (Prod.snd : ℝ × ℝ → ℝ) := by
  obtain ⟨hτ, -, -⟩ := minkowski_snd_steepTemporal_and_wickMetric
  exact IsTemporalFunction.isTimeFunction isLorentzianMetric_minkowskiMetric2 hτ.isTemporalFunction

private theorem isFutureInextendible_open_of_smooth
    {U : Opens (ℝ × ℝ)} {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ)) (M := U)}
    (τ_or : TimeOrientation g) {q : U} {γ₀ v₀ : ℝ → ℝ × ℝ}
    (h0 : γ₀ 0 = (q : ℝ × ℝ)) (hsm : ContDiffOn ℝ ∞ γ₀ (Ici 0))
    (hmem : ∀ r ≥ 0, γ₀ r ∈ (U : Set (ℝ × ℝ)))
    (hderiv : ∀ r ≥ 0, HasDerivAt γ₀ (v₀ r) r)
    (hvel : ∀ r ≥ 0, ∀ (x : U) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x),
      (x : ℝ × ℝ) = γ₀ r → (v : ℝ × ℝ) = v₀ r → IsFutureCausalVector τ_or x v)
    (hinext : ¬ ∃ p : U, Tendsto γ₀ atTop (𝓝 (p : ℝ × ℝ))) :
    IsFutureInextendibleLipCausalFrom τ_or q
      (fun r ↦ if hr : 0 ≤ r then ⟨γ₀ r, hmem r hr⟩ else q) := by
  let γ : ℝ → U := fun r ↦ if hr : 0 ≤ r then ⟨γ₀ r, hmem r hr⟩ else q
  have hγ_eq : EqOn (Subtype.val ∘ γ) γ₀ (Ici 0) := fun r hr ↦ by
    dsimp only [Function.comp_apply, γ]
    split_ifs with h <;> [rfl; exact absurd (mem_Ici.mp hr) h]
  have hγ0 : γ 0 = q := Subtype.ext <| by
    dsimp only [γ]; split_ifs with h <;> [exact h0; exact absurd le_rfl h]
  refine (isFutureInextendibleLipCausalFrom_iff _ _ _).mpr ⟨hγ0, fun a b ha hab ↦ ?_, ?_⟩
  · have hsm_X : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ γ₀ (Icc a b) :=
      contMDiffOn_iff_contDiffOn.mpr (hsm.mono fun r hr ↦ ha.trans hr.1)
    have hsm_U : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ γ (Icc a b) := fun t ht ↦
      (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
        (H := ℝ) (M := ℝ) (H' := ℝ × ℝ) (M' := ℝ × ℝ) (U := U) γ (Icc a b) t).mp
        ((hsm_X t ht).congr (fun s hs ↦ hγ_eq (ha.trans hs.1)) (hγ_eq (ha.trans ht.1)))
    refine (IsFutureCausalCurveOn.of_contMDiffOn hab hsm_U fun t ht ↦ ?_).isLipFutureCausalCurveOn
    have htnn : 0 ≤ t := ha.trans ht.1
    have hmd_U : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ (Icc a b) t :=
      hsm_U.mdifferentiableOn (by simp) t ht
    have hmap := curveVelocityWithin_map
      ((contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × ℝ)) (U := U) _).mdifferentiableAt one_ne_zero)
      (uniqueDiffOn_Icc hab t ht) hmd_U
    rw [mfderiv_subtype_val] at hmap
    have hd_sub : derivWithin (Subtype.val ∘ γ) (Icc a b) t = v₀ t := by
      rw [derivWithin_congr (s := Icc a b) (fun s (hs : s ∈ Icc a b) ↦ hγ_eq (ha.trans hs.1))
        (hγ_eq htnn)]
      exact (hderiv t htnn).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)
    have hv_eq : (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ (Icc a b) t : ℝ × ℝ) = v₀ t := by
      rw [← tangentSpaceOpenEquiv_apply (x := γ t)
          (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ (Icc a b) t),
        show tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) (γ t)
            (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ (Icc a b) t) =
          curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) (Subtype.val ∘ γ) (Icc a b) t by rw [hmap]; rfl,
        curveVelocityWithin_eq_derivWithin, hd_sub]
    exact hvel t htnn (γ t) (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ (Icc a b) t) (hγ_eq htnn) hv_eq
  · rintro ⟨p, hp⟩
    have hp_X : Tendsto (Subtype.val ∘ γ) atTop (𝓝 (p : ℝ × ℝ)) :=
      continuous_subtype_val.continuousAt.tendsto.comp hp
    exact hinext ⟨p, hp_X.congr' (eventually_atTop.mpr ⟨0, fun r hr ↦ hγ_eq hr⟩)⟩

private theorem isPastInextendible_open_of_smooth
    {U : Opens (ℝ × ℝ)} {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ)) (M := U)}
    (τ_or : TimeOrientation g) {q : U} {η₀ v₀ : ℝ → ℝ × ℝ}
    (h0 : η₀ 0 = (q : ℝ × ℝ)) (hsm : ContDiffOn ℝ ∞ η₀ (Ici 0))
    (hmem : ∀ r ≥ 0, η₀ r ∈ (U : Set (ℝ × ℝ)))
    (hderiv : ∀ r ≥ 0, HasDerivAt η₀ (v₀ r) r)
    (hvel : ∀ r ≥ 0, ∀ (x : U) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x),
      (x : ℝ × ℝ) = η₀ r → (v : ℝ × ℝ) = v₀ r →
        IsFutureCausalVector (reverseTimeOrientation τ_or) x v)
    (hinext : ¬ ∃ p : U, Tendsto η₀ atTop (𝓝 (p : ℝ × ℝ))) :
    IsPastInextendibleLipCausalFrom τ_or q
      (fun r ↦ if hr : 0 ≤ r then ⟨η₀ r, hmem r hr⟩ else q) :=
  (isPastInextendibleLipCausalFrom_iff_reverseTimeOrientation τ_or q _).mpr
    (isFutureInextendible_open_of_smooth (reverseTimeOrientation τ_or)
      h0 hsm hmem hderiv hvel hinext)

end SharedHelpers

/-! ### 2. Wedge Spacetime Counterexamples -/

section WedgeSpacetime

private def wedgeOpen : Opens (ℝ × ℝ) :=
  ⟨{p : ℝ × ℝ | p.1 ≠ 0 ∨ p.2 < 0},
    (isOpen_ne.preimage continuous_fst).union (isOpen_lt continuous_snd continuous_const)⟩

private theorem isPreconnected_wedgeOpen : IsPreconnected (wedgeOpen : Set (ℝ × ℝ)) := by
  let A₀ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < 0}
  let A₁ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < 0}
  let A₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1}
  have hA₀ := (convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear 0).isPreconnected
  have hA₁ := (convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ).isLinear 0).isPreconnected
  have hA₂ := (convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear 0).isPreconnected
  have h01 := hA₀.union ((-1 : ℝ), (-1 : ℝ)) (by norm_num [A₀]) (by norm_num [A₁]) hA₁
  have h012 := h01.union ((1 : ℝ), (-1 : ℝ)) (Or.inl (by norm_num [A₀])) (by norm_num [A₂]) hA₂
  have heq : (wedgeOpen : Set (ℝ × ℝ)) = (A₀ ∪ A₁) ∪ A₂ := by
    ext p
    simp only [wedgeOpen, Opens.coe_mk, mem_ofPred_eq, mem_union, A₀, A₁, A₂, ne_iff_lt_or_gt]
    tauto
  rwa [heq]

private theorem connectedSpace_wedgeOpen : ConnectedSpace wedgeOpen :=
  { toPreconnectedSpace := Subtype.preconnectedSpace isPreconnected_wedgeOpen
    toNonempty := ⟨⟨(0, -1), Or.inr (by norm_num)⟩⟩ }

private def wedgeDenom (p : ℝ × ℝ) : ℝ :=
  p.1 ^ 2 + Real.smoothTransition (-p.2)

private def wedgePhi (p : ℝ × ℝ) : ℝ :=
  1 + (wedgeDenom p)⁻¹

private theorem wedgeDenom_pos {p : ℝ × ℝ} (hp : p ∈ (wedgeOpen : Set (ℝ × ℝ))) :
    0 < wedgeDenom p := by
  rcases hp with h1 | h2
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (Real.smoothTransition.nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (Real.smoothTransition.pos_of_pos (neg_pos.mpr h2))

private theorem wedgePhi_ge_one {p : ℝ × ℝ} (hp : p ∈ (wedgeOpen : Set (ℝ × ℝ))) :
    1 ≤ wedgePhi p := by
  have hpos : 0 < (wedgeDenom p)⁻¹ := inv_pos.mpr (wedgeDenom_pos hp)
  dsimp only [wedgePhi]; linarith

private theorem wedgePhi_of_nonneg {p : ℝ × ℝ} (hp2 : 0 ≤ p.2) :
    wedgePhi p = 1 + (p.1 ^ 2)⁻¹ := by
  rw [wedgePhi, wedgeDenom, Real.smoothTransition.zero_of_nonpos (neg_nonpos.mpr hp2), add_zero]

private def wedgeBilin (p : ℝ × ℝ) :
    TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ] ℝ :=
  (wedgePhi p ^ 2 •
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)) -
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ)

private theorem wedgeBilin_apply (p : ℝ × ℝ) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    wedgeBilin p v w = wedgePhi p ^ 2 * ((v : ℝ × ℝ).1 * (w : ℝ × ℝ).1) -
      (v : ℝ × ℝ).2 * (w : ℝ × ℝ).2 := by
  change wedgePhi p ^ 2 • ((v : ℝ × ℝ).1 * (w : ℝ × ℝ).1) - (v : ℝ × ℝ).2 * (w : ℝ × ℝ).2 = _
  rw [smul_eq_mul]

private def wedgeMetric : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ)) (M := wedgeOpen) where
  toContMDiffSection :=
    { toFun := restrictOpenTangentSpaceBilinear wedgeBilin wedgeOpen
      contMDiff_toFun := fun x₀ ↦ by
        refine contMDiffAt_restrictOpenTangentSpaceBilinear ?_
        refine (contMDiffAt_section_iff (x₀ : ℝ × ℝ)).2 ?_
        have hden : ContDiff ℝ ∞ wedgeDenom :=
          (contDiff_fst.pow 2).add (Real.smoothTransition.contDiff.comp contDiff_snd.neg)
        have hphi : ContDiffAt ℝ ∞ wedgePhi (x₀ : ℝ × ℝ) :=
          contDiffAt_const.add (hden.contDiffAt.inv (wedgeDenom_pos x₀.2).ne')
        let B₀ : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ := fun p ↦ wedgeBilin p
        have hbil : ContDiffAt ℝ ∞ B₀ (x₀ : ℝ × ℝ) :=
          ((hphi.pow 2).smul contDiffAt_const).sub contDiffAt_const
        refine hbil.contMDiffAt.congr_of_eventuallyEq <|
          Filter.Eventually.of_forall fun x ↦ ?_
        refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
        change ((trivializationAt (ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ)
          (fun y ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) y →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ) y →L[ℝ] ℝ)
          (x₀ : ℝ × ℝ)) ⟨x, wedgeBilin x⟩).2 v w = B₀ x v w
        simp only [hom_trivializationAt_apply]
        rw [inCoordinates_apply_eq₂ (by simp) (by simp) (by simp)]
        simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
          LinearMap.id_apply]
        have hsymm (u : ℝ × ℝ) :
            (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) (x₀ : ℝ × ℝ)).symm x u = u := by
          have h := (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ))
            (x₀ : ℝ × ℝ)).symm_apply_apply_mk
              (by simp : x ∈ (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ))
                (x₀ : ℝ × ℝ)).baseSet)
              (u : TangentSpace 𝓘(ℝ, ℝ × ℝ) x)
          rwa [trivializationAt_model_space_apply] at h
        rw [hsymm v, hsymm w]; rfl }
  symm p := ⟨fun v w ↦ by
    change restrictOpenTangentSpaceBilinear wedgeBilin wedgeOpen p v w =
      restrictOpenTangentSpaceBilinear wedgeBilin wedgeOpen p w v
    simp only [restrictOpenTangentSpaceBilinear_apply, wedgeBilin_apply]
    ring⟩
  nondegenerate p := by
    have hphi_pos : 0 < wedgePhi (p : ℝ × ℝ) ^ 2 := by
      have := wedgePhi_ge_one p.2; positivity
    have hleft : ∀ v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p,
        (∀ w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p,
          (restrictOpenTangentSpaceBilinear wedgeBilin wedgeOpen p).toBilinForm v w = 0) →
        v = 0 := fun v hv ↦ by
      let e := tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) p
      let e₁ : TangentSpace 𝓘(ℝ, ℝ × ℝ) (p : ℝ × ℝ) := ((1 : ℝ), (0 : ℝ))
      let e₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) (p : ℝ × ℝ) := ((0 : ℝ), (1 : ℝ))
      have h1 := hv (e.symm e₁)
      have h2 := hv (e.symm e₂)
      rw [ContinuousLinearMap.toBilinForm_apply, restrictOpenTangentSpaceBilinear_apply,
        wedgeBilin_apply] at h1 h2
      have he1 : (e (e.symm e₁) : ℝ × ℝ) = (1, 0) := by rw [e.apply_symm_apply]
      have he2 : (e (e.symm e₂) : ℝ × ℝ) = (0, 1) := by rw [e.apply_symm_apply]
      rw [he1] at h1; rw [he2] at h2
      have hv1 : (e v : ℝ × ℝ).1 = 0 := by nlinarith
      have hv2 : (e v : ℝ × ℝ).2 = 0 := by linarith
      have hv0 : e v = 0 := by change (e v : ℝ × ℝ) = (0, 0); exact Prod.ext hv1 hv2
      exact e.injective (hv0.trans (map_zero e).symm)
    refine ⟨hleft, fun v hv ↦ hleft v fun w ↦ ?_⟩
    have hw := hv w
    change restrictOpenTangentSpaceBilinear wedgeBilin wedgeOpen p w v = 0 at hw
    change restrictOpenTangentSpaceBilinear wedgeBilin wedgeOpen p v w = 0
    simp only [restrictOpenTangentSpaceBilinear_apply, wedgeBilin_apply] at hw ⊢
    linarith

private theorem wedgeMetric_apply (p : wedgeOpen) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    wedgeMetric p v w =
      wedgePhi (p : ℝ × ℝ) ^ 2 * ((v : ℝ × ℝ).1 * (w : ℝ × ℝ).1) -
        (v : ℝ × ℝ).2 * (w : ℝ × ℝ).2 := by
  change restrictOpenTangentSpaceBilinear wedgeBilin wedgeOpen p v w = _
  rw [restrictOpenTangentSpaceBilinear_apply, wedgeBilin_apply, tangentSpaceOpenEquiv_apply,
    tangentSpaceOpenEquiv_apply]

private theorem isLorentzianMetric_wedgeMetric : IsLorentzianMetric 1 wedgeMetric := by
  rw [isLorentzianMetric_iff]
  intro p
  let Qsq : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ)
  have hsig : ∀ c : ℝ, 0 < c → sigPos (c • Qsq) = 1 ∧ sigNeg (c • Qsq) = 0 := fun c hc ↦ by
    have hpd : (c • Qsq).PosDef := fun r hr ↦ by
      change 0 < c * (r * r); exact mul_pos hc (mul_self_pos.mpr hr)
    have h := (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot (c • Qsq)).mp hpd
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate (c • Qsq)
      (QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr h.2)
    rw [h.1, Module.finrank_self] at hsum; exact ⟨by omega, h.1⟩
  have hphi_pos : 0 < wedgePhi (p : ℝ × ℝ) ^ 2 := by
    have := wedgePhi_ge_one p.2; positivity
  obtain ⟨hpos₁, hneg₁⟩ := hsig (wedgePhi (p : ℝ × ℝ) ^ 2) hphi_pos
  obtain ⟨hpos₂, hneg₂⟩ := hsig 1 one_pos
  rw [one_smul] at hpos₂ hneg₂
  let Q₀ : QuadraticForm ℝ (ℝ × ℝ) := (wedgePhi (p : ℝ × ℝ) ^ 2 • Qsq).prod (-Qsq)
  let e : (wedgeMetric p).toBilinForm.toQuadraticMap.IsometryEquiv Q₀ :=
    { toLinearEquiv := LinearEquiv.refl ℝ (ℝ × ℝ)
      map_app' := fun v ↦ by
        rw [LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply,
          wedgeMetric_apply]
        change wedgePhi (p : ℝ × ℝ) ^ 2 * ((v : ℝ × ℝ).1 * (v : ℝ × ℝ).1) +
            -((v : ℝ × ℝ).2 * (v : ℝ × ℝ).2) = _
        ring }
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst, QuadraticMap.Equivalent.sigPos_eq ⟨e⟩,
      QuadraticForm.sigPos_prod, sigPos_neg, hpos₁, hneg₂, add_zero]
  · rw [ContMDiffNondegenerateMetric.signature_snd, QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩,
      QuadraticForm.sigNeg_prod, sigNeg_neg, hneg₁, hpos₂, zero_add]

private def wedgeTimeOrientation : TimeOrientation wedgeMetric where
  timeField := (restrictOpenTimeOrientation minkowskiTimeOrientation2 wedgeOpen).timeField
  timelike p := by
    change wedgeMetric p ((restrictOpenTimeOrientation minkowskiTimeOrientation2 wedgeOpen) p)
      ((restrictOpenTimeOrientation minkowskiTimeOrientation2 wedgeOpen) p) < 0
    rw [wedgeMetric_apply, restrictOpenTimeOrientation_apply, tangentSpaceOpenEquiv_symm_apply,
      minkowskiTimeOrientation2_apply]
    norm_num

private theorem wedgeTimeOrientation_apply (p : wedgeOpen) :
    (wedgeTimeOrientation p : ℝ × ℝ) = (0, 1) := by
  change ((restrictOpenTimeOrientation minkowskiTimeOrientation2 wedgeOpen) p : ℝ × ℝ) = (0, 1)
  rw [restrictOpenTimeOrientation_apply, tangentSpaceOpenEquiv_symm_apply,
    minkowskiTimeOrientation2_apply]

private theorem isFutureCausalVector_wedge_iff (p : wedgeOpen)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    IsFutureCausalVector wedgeTimeOrientation p v ↔
      wedgePhi (p : ℝ × ℝ) ^ 2 * (v : ℝ × ℝ).1 ^ 2 ≤ (v : ℝ × ℝ).2 ^ 2 ∧ 0 < (v : ℝ × ℝ).2 := by
  rw [isFutureCausalVector_iff, wedgeMetric_apply, wedgeMetric_apply, wedgeTimeOrientation_apply]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by linarith⟩⟩

private theorem isFutureCausalVector_reverse_wedge_iff (p : wedgeOpen)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    IsFutureCausalVector (reverseTimeOrientation wedgeTimeOrientation) p v ↔
      wedgePhi (p : ℝ × ℝ) ^ 2 * (v : ℝ × ℝ).1 ^ 2 ≤ (v : ℝ × ℝ).2 ^ 2 ∧ (v : ℝ × ℝ).2 < 0 := by
  rw [isFutureCausalVector_iff, reverseTimeOrientation_apply, map_neg, neg_apply,
    wedgeMetric_apply, wedgeMetric_apply, wedgeTimeOrientation_apply]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by linarith⟩⟩

private theorem wedge_causal_vel_to_minkowski {p : wedgeOpen} {v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p}
    (hcone : wedgePhi (p : ℝ × ℝ) ^ 2 * (v : ℝ × ℝ).1 ^ 2 ≤ (v : ℝ × ℝ).2 ^ 2) :
    (v : ℝ × ℝ).1 ^ 2 ≤ (v : ℝ × ℝ).2 ^ 2 := by
  have h1 := wedgePhi_ge_one p.2
  have hsq1 : (1 : ℝ) ≤ wedgePhi (p : ℝ × ℝ) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (v : ℝ × ℝ).1]

private theorem isLipFutureCausalCurveOn_minkowski_of_wedge {γ : ℝ → wedgeOpen} {a b : ℝ}
    (hγ : IsLipFutureCausalCurveOn wedgeTimeOrientation γ a b) :
    IsLipFutureCausalCurveOn minkowskiTimeOrientation2 (Subtype.val ∘ γ) a b := by
  rw [isLipFutureCausalCurveOn_iff] at hγ ⊢
  refine ⟨hγ.1, (isLocalLipschitzCurveOn_restrictOpen_iff γ (Icc a b)).mp hγ.2.1, ?_⟩
  filter_upwards [hγ.2.2] with t ⟨hmd, hfc⟩
  refine ⟨(mdifferentiableAt_restrictOpen_iff γ t).mp hmd, ?_⟩
  have hv := (isFutureCausalVector_wedge_iff (γ t) (curveVelocity 𝓘(ℝ, ℝ × ℝ) γ t)).mp hfc
  have hsq := wedge_causal_vel_to_minkowski hv.1
  rw [isFutureCausalVector_iff, minkowskiMetric2_apply, minkowskiMetric2_apply,
    minkowskiTimeOrientation2_apply, ← tangentSpaceOpenEquiv_curveVelocity_subtypeVal hmd,
    tangentSpaceOpenEquiv_apply]
  exact ⟨by nlinarith, by linarith [hv.2]⟩

private theorem isLipPastCausalCurveOn_minkowski_of_wedge {η : ℝ → wedgeOpen} {a b : ℝ}
    (hη : IsLipPastCausalCurveOn wedgeTimeOrientation η a b) :
    IsLipPastCausalCurveOn minkowskiTimeOrientation2 (Subtype.val ∘ η) a b := by
  rw [isLipPastCausalCurveOn_iff_reverseTimeOrientation, isLipFutureCausalCurveOn_iff] at hη ⊢
  refine ⟨hη.1, (isLocalLipschitzCurveOn_restrictOpen_iff η (Icc a b)).mp hη.2.1, ?_⟩
  filter_upwards [hη.2.2] with t ⟨hmd, hfc⟩
  refine ⟨(mdifferentiableAt_restrictOpen_iff η t).mp hmd, ?_⟩
  have hv := (isFutureCausalVector_reverse_wedge_iff (η t) (curveVelocity 𝓘(ℝ, ℝ × ℝ) η t)).mp hfc
  have hsq := wedge_causal_vel_to_minkowski hv.1
  rw [isFutureCausalVector_iff, reverseTimeOrientation_apply, map_neg, neg_apply,
    minkowskiMetric2_apply, minkowskiMetric2_apply, minkowskiTimeOrientation2_apply,
    ← tangentSpaceOpenEquiv_curveVelocity_subtypeVal hmd, tangentSpaceOpenEquiv_apply]
  exact ⟨by nlinarith, by linarith [hv.2]⟩

private theorem wedge_snd_isTimeFunction :
    IsTimeFunction wedgeTimeOrientation (Prod.snd ∘ Subtype.val : wedgeOpen → ℝ) := by
  rw [isTimeFunction_iff]
  refine ⟨continuous_snd.comp continuous_subtype_val, fun p q hpq hpq_ne ↦ ?_⟩
  rcases (lipCausalLe_iff wedgeTimeOrientation p q).mp hpq with rfl | ⟨γ, a, b, hγ, rfl, rfl⟩
  · exact (hpq_ne rfl).elim
  · have hmink : LipCausalLe minkowskiTimeOrientation2
        ((Subtype.val ∘ γ) a) ((Subtype.val ∘ γ) b) :=
      (lipCausalLe_iff minkowskiTimeOrientation2 _ _).mpr
        (Or.inr ⟨Subtype.val ∘ γ, a, b, isLipFutureCausalCurveOn_minkowski_of_wedge hγ, rfl, rfl⟩)
    exact minkowski_time_snd_isTimeFunction.lt_of_lipCausalLe_ne hmink
      (fun hval ↦ hpq_ne (Subtype.ext hval))

private theorem wedge_past_inv_bound {p : wedgeOpen} {η : ℝ → wedgeOpen}
    (hη : IsPastInextendibleLipCausalFrom wedgeTimeOrientation p η) {s : ℝ} (hs : 0 < s)
    (hpos : ∀ r ∈ Icc 0 s, 0 < (η r : ℝ × ℝ).2) :
    |(η s : ℝ × ℝ).1⁻¹ - (p : ℝ × ℝ).1⁻¹| ≤ (p : ℝ × ℝ).2 - (η s : ℝ × ℝ).2 := by
  let W : Opens (ℝ × ℝ) := ⟨{z : ℝ × ℝ | z.1 ≠ 0}, isOpen_ne.preimage continuous_fst⟩
  have hne : ∀ r ∈ Icc 0 s, (η r : ℝ × ℝ).1 ≠ 0 := fun r hr ↦
    (η r).2.resolve_right (not_lt.mpr (hpos r hr).le)
  let η_W : ℝ → W := fun r ↦
    if h : (η r : ℝ × ℝ).1 ≠ 0 then ⟨(η r : ℝ × ℝ), h⟩ else ⟨(1, 0), one_ne_zero⟩
  have hηW_eq : EqOn (Subtype.val ∘ η_W) (Subtype.val ∘ η) (Icc 0 s) := fun r hr ↦ by
    dsimp only [Function.comp_apply, η_W]; split_ifs with h <;> [rfl; exact absurd (hne r hr) h]
  have hη_past := hη.isLipPastCausalCurveOn le_rfl hs
  have hηX_lip : IsLocalLipschitzCurveOn 𝓘(ℝ, ℝ × ℝ) (Subtype.val ∘ η) (Icc 0 s) :=
    (isLocalLipschitzCurveOn_restrictOpen_iff η (Icc 0 s)).mp hη_past.isLocalLipschitzCurveOn
  have hηW_lip : IsLocalLipschitzCurveOn 𝓘(ℝ, ℝ × ℝ) η_W (Icc 0 s) :=
    (isLocalLipschitzCurveOn_restrictOpen_iff η_W (Icc 0 s)).mpr (hηX_lip.congr hηW_eq)
  let f_W : W → ℝ := fun q ↦ (q : ℝ × ℝ).1⁻¹
  have hf_W : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) 1 f_W := fun q ↦
    ((contDiffAt_fst.inv q.2).contMDiffAt.comp q (contMDiff_subtype_val q)).of_le le_top
  have hAC₁ := hηW_lip.absolutelyContinuousOnInterval_comp hs.le hf_W
  have hAC₂ := hηX_lip.absolutelyContinuousOnInterval_comp hs.le
    (contDiff_snd.contMDiff.of_le le_top)
  have hftc₁ : ∫ r in 0..s, deriv (f_W ∘ η_W) r = (η s : ℝ × ℝ).1⁻¹ - (p : ℝ × ℝ).1⁻¹ := by
    have h := hAC₁.integral_deriv_eq_sub
    have h0 : (f_W ∘ η_W) 0 = (p : ℝ × ℝ).1⁻¹ := by
      simpa only [Function.comp_apply, hη.zero_eq] using
        congrArg (fun z : ℝ × ℝ ↦ z.1⁻¹) (hηW_eq (left_mem_Icc.mpr hs.le))
    have hs' : (f_W ∘ η_W) s = (η s : ℝ × ℝ).1⁻¹ :=
      congrArg (fun z : ℝ × ℝ ↦ z.1⁻¹) (hηW_eq (right_mem_Icc.mpr hs.le))
    rwa [h0, hs'] at h
  have hftc₂ : ∫ r in 0..s, -deriv (Prod.snd ∘ (Subtype.val ∘ η)) r =
      (p : ℝ × ℝ).2 - (η s : ℝ × ℝ).2 := by
    rw [intervalIntegral.integral_neg, hAC₂.integral_deriv_eq_sub]
    simp only [Function.comp_apply, hη.zero_eq]; ring
  have hη_rev := (isLipPastCausalCurveOn_iff_reverseTimeOrientation _ _ _ _).mp hη_past
  rw [isLipFutureCausalCurveOn_iff] at hη_rev
  have hae_le : ∀ᵐ r ∂(volume.restrict (Ioc 0 s)),
      ‖deriv (f_W ∘ η_W) r‖ ≤ -deriv (Prod.snd ∘ (Subtype.val ∘ η)) r := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) hη_rev.2.2,
      ae_restrict_mem measurableSet_Ioo] with r ⟨hmd, hfc_rev⟩ hr_oo
    have hr_cc : r ∈ Icc 0 s := Ioo_subset_Icc_self hr_oo
    have hderiv_X : HasDerivAt (Subtype.val ∘ η) (deriv (Subtype.val ∘ η) r) r :=
      ((mdifferentiableAt_restrictOpen_iff η r).mp hmd).differentiableAt.hasDerivAt
    have hd_fst : HasDerivAt (fun t ↦ (η t : ℝ × ℝ).1) (deriv (Subtype.val ∘ η) r).1 r :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt r hderiv_X
    have hd_inv : HasDerivAt (fun t ↦ (η t : ℝ × ℝ).1⁻¹)
        (-((deriv (Subtype.val ∘ η) r).1) / (η r : ℝ × ℝ).1 ^ 2) r :=
      HasDerivAt.inv hd_fst (hne r hr_cc)
    have hfev : (f_W ∘ η_W) =ᶠ[𝓝 r] (fun t ↦ (η t : ℝ × ℝ).1⁻¹) :=
      eventuallyEq_of_mem (Icc_mem_nhds hr_oo.1 hr_oo.2)
        fun t ht ↦ congrArg (fun z : ℝ × ℝ ↦ z.1⁻¹) (hηW_eq ht)
    have hd₁ : deriv (f_W ∘ η_W) r =
        -((η r : ℝ × ℝ).1 ^ 2)⁻¹ * (deriv (Subtype.val ∘ η) r).1 := by
      rw [hfev.deriv_eq, hd_inv.deriv]; ring
    have hd₂ : deriv (Prod.snd ∘ (Subtype.val ∘ η)) r = (deriv (Subtype.val ∘ η) r).2 :=
      (hasFDerivAt_snd.comp_hasDerivAt r hderiv_X).deriv
    have hvel_open : (curveVelocity 𝓘(ℝ, ℝ × ℝ) η r : ℝ × ℝ) = deriv (Subtype.val ∘ η) r := by
      rw [← tangentSpaceOpenEquiv_apply (x := η r) (curveVelocity 𝓘(ℝ, ℝ × ℝ) η r),
        tangentSpaceOpenEquiv_curveVelocity_subtypeVal hmd, curveVelocity_eq_deriv]
    rw [hd₁, hd₂, ← hvel_open]
    obtain ⟨hcone, hv2_neg⟩ := (isFutureCausalVector_reverse_wedge_iff (η r) _).mp hfc_rev
    have hinv_le_phi : ((η r : ℝ × ℝ).1 ^ 2)⁻¹ ≤ wedgePhi (η r : ℝ × ℝ) := by
      rw [wedgePhi_of_nonneg (hpos r hr_cc).le]; linarith
    let v : ℝ × ℝ := (curveVelocity 𝓘(ℝ, ℝ × ℝ) η r : ℝ × ℝ)
    have hprod_le : wedgePhi (η r : ℝ × ℝ) * |v.1| ≤ -v.2 := by
      have hsq_le : (wedgePhi (η r : ℝ × ℝ) * |v.1|) ^ 2 ≤ (-v.2) ^ 2 := by
        calc (wedgePhi (η r : ℝ × ℝ) * |v.1|) ^ 2
            = wedgePhi (η r : ℝ × ℝ) ^ 2 * v.1 ^ 2 := by rw [mul_pow, sq_abs]
          _ ≤ (-v.2) ^ 2 := by simpa using hcone
      exact le_of_sq_le_sq hsq_le (by linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    exact (mul_le_mul_of_nonneg_right hinv_le_phi (abs_nonneg _)).trans hprod_le
  calc |(η s : ℝ × ℝ).1⁻¹ - (p : ℝ × ℝ).1⁻¹|
      = ‖∫ r in 0..s, deriv (f_W ∘ η_W) r‖ := by rw [hftc₁, Real.norm_eq_abs]
    _ ≤ ∫ r in 0..s, ‖deriv (f_W ∘ η_W) r‖ :=
        intervalIntegral.norm_integral_le_integral_norm hs.le
    _ ≤ ∫ r in 0..s, -deriv (Prod.snd ∘ (Subtype.val ∘ η)) r := by
        rw [intervalIntegral.integral_of_le hs.le, intervalIntegral.integral_of_le hs.le]
        exact setIntegral_mono_ae_restrict hAC₁.intervalIntegrable_deriv.norm.1
          hAC₂.intervalIntegrable_deriv.neg.1 hae_le
    _ = (p : ℝ × ℝ).2 - (η s : ℝ × ℝ).2 := hftc₂

private theorem wedge_mem_futureCauchyDev_of_nonneg (p : wedgeOpen)
    (hp : 0 ≤ (p : ℝ × ℝ).2) :
    p ∈ futureCauchyDev wedgeTimeOrientation {q : wedgeOpen | (q : ℝ × ℝ).2 = 0} := by
  let _ := connectedSpace_wedgeOpen
  let S : Set wedgeOpen := {q : wedgeOpen | (q : ℝ × ℝ).2 = 0}
  rcases hp.eq_or_lt with hp0 | hp_pos
  · exact subset_futureCauchyDev _ _ hp0.symm
  · rw [mem_futureCauchyDev_iff]
    intro η hη; by_contra hnone; push Not at hnone
    have hη_pos : ∀ s ≥ 0, 0 < (η s : ℝ × ℝ).2 := fun s hs ↦ by
      by_contra hle; push Not at hle
      have hcont : ContinuousOn (fun r ↦ (η r : ℝ × ℝ).2) (Icc 0 s) :=
        continuous_snd.comp_continuousOn
          (continuous_subtype_val.comp_continuousOn (hη.continuousOn.mono Icc_subset_Ici_self))
      obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hs hcont ⟨hle, by rw [hη.zero_eq]; linarith⟩
      exact hnone r hr.1 hr0
    let M_inv : ℝ := |(p : ℝ × ℝ).1⁻¹| + (p : ℝ × ℝ).2 + 1
    have hM_pos : 0 < M_inv := by positivity
    let K₀ : Set (ℝ × ℝ) :=
      {z : ℝ × ℝ | |z.1 - (p : ℝ × ℝ).1| ≤ (p : ℝ × ℝ).2 ∧ M_inv⁻¹ ≤ |z.1| ∧
        z.2 ∈ Icc 0 (p : ℝ × ℝ).2}
    have hK₀_cl : IsClosed K₀ :=
      (isClosed_le (continuous_fst.sub continuous_const).abs continuous_const).inter
        ((isClosed_le continuous_const continuous_fst.abs).inter
          (isClosed_Icc.preimage continuous_snd))
    have hK₀_sub : K₀ ⊆ Icc ((p : ℝ × ℝ).1 - (p : ℝ × ℝ).2) ((p : ℝ × ℝ).1 + (p : ℝ × ℝ).2) ×ˢ
        Icc 0 (p : ℝ × ℝ).2 := fun z ⟨hz1, _, hz2⟩ ↦
      ⟨abs_sub_le_iff.mp hz1 |>.elim fun ha hb ↦ ⟨by linarith, by linarith⟩, hz2⟩
    have hK_cpct : IsCompact ((Subtype.val : wedgeOpen → ℝ × ℝ) ⁻¹' K₀) :=
      isCompact_preimage_open
        ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hK₀_cl hK₀_sub)
        fun z ⟨_, hz_abs, _⟩ ↦ Or.inl fun hz0 ↦ by
          rw [hz0, abs_zero] at hz_abs; linarith [inv_pos.mpr hM_pos]
    have hmaps : MapsTo η (Ici 0) ((Subtype.val : wedgeOpen → ℝ × ℝ) ⁻¹' K₀) := fun s hs ↦ by
      have hs_pos : 0 < (η s : ℝ × ℝ).2 := hη_pos s hs
      have hle_mink : LipCausalLe minkowskiTimeOrientation2 (η s : ℝ × ℝ) (p : ℝ × ℝ) := by
        rcases (mem_Ici.mp hs).eq_or_lt with rfl | hs_gt
        · rw [hη.zero_eq]; exact .refl _ _
        · exact (lipCausalLe_iff minkowskiTimeOrientation2 _ _).mpr (Or.inr ⟨_, 0, s,
            (isLipPastCausalCurveOn_minkowski_of_wedge
              (hη.isLipPastCausalCurveOn le_rfl hs_gt)).reverse, by simp, by simp [hη.zero_eq]⟩)
      have hbd := abs_le.mp ((lipCausalLe_minkowski2_iff _ _).mp hle_mink)
      have hdx : |(η s : ℝ × ℝ).1 - (p : ℝ × ℝ).1| ≤ (p : ℝ × ℝ).2 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hinv_bd : |(η s : ℝ × ℝ).1⁻¹ - (p : ℝ × ℝ).1⁻¹| ≤ (p : ℝ × ℝ).2 - (η s : ℝ × ℝ).2 := by
        rcases (mem_Ici.mp hs).eq_or_lt with rfl | hs_gt
        · rw [hη.zero_eq, sub_self, abs_zero, sub_self]
        · exact wedge_past_inv_bound hη hs_gt fun r hr ↦ hη_pos r hr.1
      have hinv_le : |(η s : ℝ × ℝ).1|⁻¹ ≤ M_inv := by
        rw [← abs_inv]; linarith [abs_sub_abs_le_abs_sub ((η s : ℝ × ℝ).1⁻¹) ((p : ℝ × ℝ).1⁻¹)]
      have hx_ne : (η s : ℝ × ℝ).1 ≠ 0 := (η s).2.resolve_right (not_lt.mpr hs_pos.le)
      exact ⟨hdx, (inv_le_comm₀ hM_pos (abs_pos.mpr hx_ne)).mpr hinv_le, hs_pos.le,
        by linarith [abs_nonneg ((p : ℝ × ℝ).1 - (η s : ℝ × ℝ).1)]⟩
    exact not_mapsTo_isCompact_of_isPastInextendibleLipCausalFrom
      isLorentzianMetric_wedgeMetric wedge_snd_isTimeFunction hK_cpct hη hmaps

private theorem wedge_not_mem_futureCauchyDev_of_neg (p : wedgeOpen)
    (hp : (p : ℝ × ℝ).2 < 0) :
    p ∉ futureCauchyDev wedgeTimeOrientation {q : wedgeOpen | (q : ℝ × ℝ).2 = 0} := by
  let η₀ : ℝ → ℝ × ℝ := fun r ↦ ((p : ℝ × ℝ).1, (p : ℝ × ℝ).2 - r)
  have hmem : ∀ r ≥ 0, η₀ r ∈ (wedgeOpen : Set (ℝ × ℝ)) := fun r hr ↦
    Or.inr (by dsimp only [η₀]; linarith)
  have hderiv : ∀ r ≥ 0, HasDerivAt η₀ (0, -1) r := fun r _ ↦
    HasDerivAt.prodMk (hasDerivAt_const r (p : ℝ × ℝ).1)
      (by simpa only [zero_sub] using (hasDerivAt_id' r).const_sub (p : ℝ × ℝ).2)
  have hinext : ¬ ∃ q : wedgeOpen, Tendsto η₀ atTop (𝓝 (q : ℝ × ℝ)) := fun ⟨q, hq⟩ ↦
    not_tendsto_nhds_of_tendsto_atBot
      (by
        simpa only [Function.comp_def, η₀, sub_eq_add_neg] using
          tendsto_const_nhds.add_atBot tendsto_neg_atTop_atBot)
      _ (continuous_snd.continuousAt.tendsto.comp hq)
  have hη := isPastInextendible_open_of_smooth wedgeTimeOrientation (q := p) (by simp)
    (contDiff_const.prodMk (contDiff_const.sub contDiff_id)).contDiffOn hmem hderiv
    (fun _ _ x v _ hv ↦ (isFutureCausalVector_reverse_wedge_iff x v).mpr (by rw [hv]; norm_num))
    hinext
  intro hp_dev
  obtain ⟨r, hr_nn, hr_S⟩ := (mem_futureCauchyDev_iff _ _ _).mp hp_dev _ hη
  have hr2 : (p : ℝ × ℝ).2 - r = 0 := by
    change ((if hr : 0 ≤ r then ⟨η₀ r, hmem r hr⟩ else p : wedgeOpen) : ℝ × ℝ).2 = 0 at hr_S
    simpa only [hr_nn, ↓reduceDIte] using hr_S
  linarith

private theorem wedge_two_neg_one_mem_pastCauchyDev :
    (⟨((2 : ℝ), (-1 : ℝ)), Or.inl (by norm_num)⟩ : wedgeOpen) ∈
      pastCauchyDev wedgeTimeOrientation {q : wedgeOpen | (q : ℝ × ℝ).2 = 0} := by
  let _ := connectedSpace_wedgeOpen
  rw [mem_pastCauchyDev_iff]
  intro γ hγ; by_contra hnone; push Not at hnone
  have hγ_neg : ∀ s ≥ 0, (γ s : ℝ × ℝ).2 < 0 := fun s hs ↦ by
    by_contra hge; push Not at hge
    have hcont : ContinuousOn (fun r ↦ (γ r : ℝ × ℝ).2) (Icc 0 s) :=
      continuous_snd.comp_continuousOn
        (continuous_subtype_val.comp_continuousOn (hγ.continuousOn.mono Icc_subset_Ici_self))
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hs hcont ⟨by rw [hγ.zero_eq]; linarith, hge⟩
    exact hnone r hr.1 hr0
  let K₀ : Set (ℝ × ℝ) := Icc (1 : ℝ) 3 ×ˢ Icc (-1) 0
  have hK_cpct : IsCompact ((Subtype.val : wedgeOpen → ℝ × ℝ) ⁻¹' K₀) :=
    isCompact_preimage_open (isCompact_Icc.prod isCompact_Icc)
      fun z ⟨hz1, _⟩ ↦ Or.inl (by linarith [hz1.1])
  have hmaps : MapsTo γ (Ici 0) ((Subtype.val : wedgeOpen → ℝ × ℝ) ⁻¹' K₀) := fun s hs ↦ by
    have hle_mink : LipCausalLe minkowskiTimeOrientation2 ((2 : ℝ), (-1 : ℝ)) (γ s : ℝ × ℝ) := by
      rcases (mem_Ici.mp hs).eq_or_lt with rfl | hs_gt
      · rw [hγ.zero_eq]; exact .refl _ _
      · exact (lipCausalLe_iff minkowskiTimeOrientation2 _ _).mpr
          (Or.inr ⟨_, 0, s, isLipFutureCausalCurveOn_minkowski_of_wedge
            (hγ.isLipFutureCausalCurveOn le_rfl hs_gt), by simp [hγ.zero_eq], rfl⟩)
    have hbd := abs_le.mp ((lipCausalLe_minkowski2_iff _ _).mp hle_mink); dsimp only at hbd
    have h2_neg := (hγ_neg s hs).le
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, h2_neg⟩⟩
  exact not_mapsTo_isCompact_of_isFutureInextendibleLipCausalFrom
    isLorentzianMetric_wedgeMetric wedge_snd_isTimeFunction hK_cpct hγ hmaps

private theorem wedge_zero_neg_one_not_mem_pastCauchyDev :
    (⟨((0 : ℝ), (-1 : ℝ)), Or.inr (by norm_num)⟩ : wedgeOpen) ∉
      pastCauchyDev wedgeTimeOrientation {q : wedgeOpen | (q : ℝ × ℝ).2 = 0} := by
  let p : wedgeOpen := ⟨((0 : ℝ), (-1 : ℝ)), Or.inr (by norm_num)⟩
  let γ₀ : ℝ → ℝ × ℝ := fun r ↦ ((0 : ℝ), -(r + 1)⁻¹)
  have hmem : ∀ r ≥ 0, γ₀ r ∈ (wedgeOpen : Set (ℝ × ℝ)) := fun r hr ↦
    Or.inr (neg_lt_zero.mpr (inv_pos.mpr (by linarith)))
  have hsm : ContDiffOn ℝ ∞ γ₀ (Ici 0) :=
    contDiffOn_const.prodMk ((contDiffOn_id.add contDiffOn_const).inv fun t ht ↦ by
      simp only [id_eq]; linarith [mem_Ici.mp ht]).neg
  have hderiv : ∀ r ≥ 0, HasDerivAt γ₀ (0, ((r + 1) ^ 2)⁻¹) r := fun r hr ↦ by
    have hinv : HasDerivAt (fun s : ℝ ↦ -(s + 1)⁻¹) ((r + 1) ^ 2)⁻¹ r := by
      convert (((hasDerivAt_id' r).add_const (1 : ℝ)).inv (by linarith : r + 1 ≠ 0)).neg using 1
      ring
    exact HasDerivAt.prodMk (hasDerivAt_const r (0 : ℝ)) hinv
  have hinext : ¬ ∃ q : wedgeOpen, Tendsto γ₀ atTop (𝓝 (q : ℝ × ℝ)) := fun ⟨q, hq⟩ ↦ by
    have hinv : Tendsto (fun r : ℝ ↦ -(r + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa only [Function.comp_def, id_eq, neg_zero] using
        (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)).neg
    have heq := tendsto_nhds_unique hq (tendsto_const_nhds.prodMk_nhds hinv)
    rcases q.2 with h | h <;> simp [heq] at h
  have hγ := isFutureInextendible_open_of_smooth wedgeTimeOrientation (q := p) (by simp [γ₀, p])
    hsm hmem hderiv
    (fun r hr x v _ hv ↦ (isFutureCausalVector_wedge_iff x v).mpr
      (by rw [hv]; refine ⟨by norm_num; positivity, inv_pos.mpr (sq_pos_of_pos (by linarith))⟩))
    hinext
  intro hp_dev
  obtain ⟨r, hr_nn, hr_S⟩ := (mem_pastCauchyDev_iff _ _ _).mp hp_dev _ hγ
  have h2 : -(r + 1)⁻¹ = 0 := by
    change ((if hr : 0 ≤ r then ⟨γ₀ r, hmem r hr⟩ else p : wedgeOpen) : ℝ × ℝ).2 = 0 at hr_S
    simpa only [hr_nn, ↓reduceDIte] using hr_S
  have hpos : 0 < (r + 1)⁻¹ := inv_pos.mpr (by linarith)
  linarith

private theorem wedge_spacetime_properties :
    let _ := connectedSpace_wedgeOpen
    let S : Set wedgeOpen := {p : wedgeOpen | (p : ℝ × ℝ).2 = 0}
    IsLorentzianMetric 1 wedgeMetric ∧
      IsTimeFunction wedgeTimeOrientation (Prod.snd ∘ Subtype.val : wedgeOpen → ℝ) ∧
      IsFutureCauchy wedgeTimeOrientation S ∧
      ¬ IsPastCauchy wedgeTimeOrientation S ∧
      S.Nonempty ∧
      ¬ IsPreconnected S := by
  classical
  let _ := connectedSpace_wedgeOpen
  let τ_M : wedgeOpen → ℝ := Prod.snd ∘ Subtype.val
  let S : Set wedgeOpen := {p : wedgeOpen | (p : ℝ × ℝ).2 = 0}
  have htime : IsTimeFunction wedgeTimeOrientation τ_M := wedge_snd_isTimeFunction
  have hS_cl : IsClosed S := isClosed_singleton.preimage htime.continuous
  have hS_ac : IsAcausalHypersurface wedgeTimeOrientation S :=
    isAcausalHypersurface_levelSet htime 0
  have hdev_eq :
      futureCauchyDev wedgeTimeOrientation S = {p : wedgeOpen | 0 ≤ (p : ℝ × ℝ).2} := by
    ext p; rw [mem_ofPred_eq]
    refine ⟨fun hp_dev ↦ ?_, wedge_mem_futureCauchyDev_of_nonneg p⟩
    by_contra hlt; exact wedge_not_mem_futureCauchyDev_of_neg p (not_le.mp hlt) hp_dev
  have hFut : IsFutureCauchy wedgeTimeOrientation S := by
    rw [isFutureCauchy_iff]
    refine ⟨hS_ac, ?_⟩
    rw [futureCauchyHorizon_eq_closure_diff_of_isClosed
        isLorentzianMetric_wedgeMetric hS_cl hS_ac, hdev_eq]
    have hdev_cl : IsClosed {p : wedgeOpen | 0 ≤ (p : ℝ × ℝ).2} :=
      isClosed_le continuous_const (continuous_snd.comp continuous_subtype_val)
    rw [hdev_cl.closure_eq, Set.sdiff_self]
  have hNotPast : ¬ IsPastCauchy wedgeTimeOrientation S := by
    intro hPast
    have hFut_rev : IsFutureCauchy (reverseTimeOrientation wedgeTimeOrientation) S :=
      (isFutureCauchy_reverseTimeOrientation_iff _ _).mpr hPast
    have hDp_cl : IsClosed (pastCauchyDev wedgeTimeOrientation S) := by
      have h1 := isClosed_futureCauchyDev_of_futureCauchyHorizon_eq_empty
        isLorentzianMetric_wedgeMetric hFut_rev.isAcausalHypersurface
        hFut_rev.futureCauchyHorizon_eq_empty
      rwa [futureCauchyDev_reverseTimeOrientation] at h1
    have hD_op : IsOpen (cauchyDev wedgeTimeOrientation S) :=
      isOpen_cauchyDev_of_isClosed isLorentzianMetric_wedgeMetric hS_cl hS_ac
    let V : Set wedgeOpen := {p : wedgeOpen | (p : ℝ × ℝ).2 < 0}
    have hV_pre : IsPreconnected V := by
      have himg : (Subtype.val : wedgeOpen → ℝ × ℝ) '' V = {p : ℝ × ℝ | p.2 < 0} := by
        ext p; exact ⟨fun ⟨_, hq, hq_eq⟩ ↦ hq_eq ▸ hq, fun hp ↦ ⟨⟨p, Or.inr hp⟩, hp, rfl⟩⟩
      exact (Topology.IsInducing.subtypeVal :
          Topology.IsInducing (Subtype.val : wedgeOpen → ℝ × ℝ)).isPreconnected_image.mp
        (himg ▸ (convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear 0).isPreconnected)
    let U₁ : Set wedgeOpen := cauchyDev wedgeTimeOrientation S
    let U₂ : Set wedgeOpen := (pastCauchyDev wedgeTimeOrientation S)ᶜ
    have hV_sub : V ⊆ U₁ ∪ U₂ := fun x _ ↦
      if hx : x ∈ pastCauchyDev wedgeTimeOrientation S then
        Or.inl ((mem_cauchyDev_iff _ _ _).mpr (Or.inr hx))
      else Or.inr hx
    have hV_U₁ : (V ∩ U₁).Nonempty :=
      ⟨⟨(2, -1), Or.inl (by norm_num)⟩, by norm_num [V],
        (mem_cauchyDev_iff _ _ _).mpr (Or.inr wedge_two_neg_one_mem_pastCauchyDev)⟩
    have hV_U₂ : (V ∩ U₂).Nonempty :=
      ⟨⟨(0, -1), Or.inr (by norm_num)⟩, by norm_num [V], wedge_zero_neg_one_not_mem_pastCauchyDev⟩
    obtain ⟨z, hzV, hzU₁, hzU₂⟩ := hV_pre U₁ U₂ hD_op hDp_cl.isOpen_compl hV_sub hV_U₁ hV_U₂
    exact wedge_not_mem_futureCauchyDev_of_neg z hzV
      (((mem_cauchyDev_iff _ _ _).mp hzU₁).resolve_right hzU₂)
  have hS_ne : S.Nonempty := ⟨⟨(1, 0), Or.inl one_ne_zero⟩, rfl⟩
  have hNotPre : ¬ IsPreconnected S := by
    intro hPre
    let W_neg : Set wedgeOpen := {p : wedgeOpen | (p : ℝ × ℝ).1 < 0}
    let W_pos : Set wedgeOpen := {p : wedgeOpen | 0 < (p : ℝ × ℝ).1}
    have hS_sub : S ⊆ W_neg ∪ W_pos := fun p hpS ↦
      ne_iff_lt_or_gt.mp (p.2.resolve_right (not_lt.mpr (hpS : (p : ℝ × ℝ).2 = 0).ge))
    have hSW_neg : (S ∩ W_neg).Nonempty :=
      ⟨⟨(-1, 0), Or.inl (by norm_num)⟩, rfl, by norm_num [W_neg]⟩
    have hSW_pos : (S ∩ W_pos).Nonempty :=
      ⟨⟨(1, 0), Or.inl (by norm_num)⟩, rfl, by norm_num [W_pos]⟩
    obtain ⟨p, _, hp_neg, hp_pos⟩ := hPre W_neg W_pos
      (isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const)
      (isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val))
      hS_sub hSW_neg hSW_pos
    change (p : ℝ × ℝ).1 < 0 at hp_neg; change 0 < (p : ℝ × ℝ).1 at hp_pos; linarith
  exact ⟨isLorentzianMetric_wedgeMetric, htime, hFut, hNotPast, hS_ne, hNotPre⟩

/-- Counterexample showing future Cauchy hypersurfaces need not be connected: there exists a
smooth connected `2`-dimensional Lorentzian spacetime `(X, g, τ_or)` admitting a nonempty
disconnected future Cauchy hypersurface `S` (`H⁺(S) = ∅`, `H⁻(S) ≠ ∅`). -/
theorem not_isPreconnected_futureCauchy_wedge_counterexample :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : SecondCountableTopology X)
      (_ : ConnectedSpace X) (_ : ChartedSpace (ℝ × ℝ) X) (_ : IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ X)
      (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ)) (M := X))
      (τ_or : TimeOrientation g) (S : Set X),
      IsLorentzianMetric 1 g ∧ IsFutureCauchy τ_or S ∧ ¬ IsPastCauchy τ_or S ∧
        S.Nonempty ∧ ¬ IsPreconnected S := by
  let _ := connectedSpace_wedgeOpen
  obtain ⟨hg, _, hFut, hNotPast, hS_ne, hNotPre⟩ := wedge_spacetime_properties
  exact ⟨wedgeOpen, inferInstance, inferInstance, inferInstance, connectedSpace_wedgeOpen,
    inferInstance, inferInstance, wedgeMetric, wedgeTimeOrientation,
    {p : wedgeOpen | (p : ℝ × ℝ).2 = 0}, hg, hFut, hNotPast, hS_ne, hNotPre⟩

/-- Time-dual counterexample showing past Cauchy hypersurfaces need not be connected: reversing
time orientation on the wedge spacetime yields a nonempty disconnected past Cauchy hypersurface
(`H⁻(S) = ∅`, `H⁺(S) ≠ ∅`). -/
theorem not_isPreconnected_pastCauchy_wedge_counterexample :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : SecondCountableTopology X)
      (_ : ConnectedSpace X) (_ : ChartedSpace (ℝ × ℝ) X) (_ : IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ X)
      (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ)) (M := X))
      (τ_or : TimeOrientation g) (S : Set X),
      IsLorentzianMetric 1 g ∧ IsPastCauchy τ_or S ∧ ¬ IsFutureCauchy τ_or S ∧
        S.Nonempty ∧ ¬ IsPreconnected S := by
  let _ := connectedSpace_wedgeOpen
  obtain ⟨hg, _, hFut, hNotPast, hS_ne, hNotPre⟩ := wedge_spacetime_properties
  let τ_rev := reverseTimeOrientation wedgeTimeOrientation
  have hPast : IsPastCauchy τ_rev {p : wedgeOpen | (p : ℝ × ℝ).2 = 0} :=
    (isPastCauchy_reverseTimeOrientation_iff wedgeTimeOrientation _).mpr hFut
  have hNotFut : ¬ IsFutureCauchy τ_rev {p : wedgeOpen | (p : ℝ × ℝ).2 = 0} := by
    rw [isFutureCauchy_reverseTimeOrientation_iff]; exact hNotPast
  exact ⟨wedgeOpen, inferInstance, inferInstance, inferInstance, connectedSpace_wedgeOpen,
    inferInstance, inferInstance, wedgeMetric, τ_rev,
    {p : wedgeOpen | (p : ℝ × ℝ).2 = 0}, hg, hPast, hNotFut, hS_ne, hNotPre⟩

/-- Level sets of a time function on a connected smooth Lorentzian spacetime need not be
connected. -/
theorem not_isPreconnected_levelSet_witness :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : SecondCountableTopology X)
      (_ : ConnectedSpace X) (_ : ChartedSpace (ℝ × ℝ) X) (_ : IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ X)
      (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ)) (M := X))
      (τ_or : TimeOrientation g) (τ : X → ℝ),
      IsLorentzianMetric 1 g ∧ IsTimeFunction τ_or τ ∧
        (τ ⁻¹' {(0 : ℝ)}).Nonempty ∧ ¬ IsPreconnected (τ ⁻¹' {(0 : ℝ)}) := by
  let _ := connectedSpace_wedgeOpen
  obtain ⟨hg, htime, _, _, hS_ne, hNotPre⟩ := wedge_spacetime_properties
  exact ⟨wedgeOpen, inferInstance, inferInstance, inferInstance, connectedSpace_wedgeOpen,
    inferInstance, inferInstance, wedgeMetric, wedgeTimeOrientation,
    (Prod.snd ∘ Subtype.val : wedgeOpen → ℝ), hg, htime, hS_ne, hNotPre⟩

end WedgeSpacetime

/-! ### 3. Non-Encoding Time Function and Compact-Slice Witnesses -/

section EncodingAndCircleProd

private theorem affine_segment_isLipFutureCausal_of_vec {τ_or : TimeOrientation minkowskiMetric2}
    {p₀ v₀ : ℝ × ℝ} {a b : ℝ} (hab : a < b)
    (hvel : ∀ t ∈ Icc a b, ∀ v : TangentSpace 𝓘(ℝ, ℝ × ℝ) (p₀ + (t - a) • v₀),
      (v : ℝ × ℝ).1 = v₀.1 → (v : ℝ × ℝ).2 = v₀.2 →
        IsFutureCausalVector τ_or (p₀ + (t - a) • v₀) v) :
    IsLipFutureCausalCurveOn τ_or (fun t ↦ p₀ + (t - a) • v₀) a b := by
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun t ↦ p₀ + (t - a) • v₀) (Icc a b) :=
    contMDiffOn_iff_contDiffOn.mpr
      (contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)).contDiffOn
  refine (IsFutureCausalCurveOn.of_contMDiffOn hab hsm fun t ht ↦ ?_).isLipFutureCausalCurveOn
  have hd : HasDerivAt (fun t ↦ p₀ + (t - a) • v₀) v₀ t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).sub_const a).smul_const v₀).const_add p₀
  have hv_eq :
      (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) (fun t ↦ p₀ + (t - a) • v₀) (Icc a b) t : ℝ × ℝ) = v₀ := by
    rw [curveVelocityWithin_eq_derivWithin,
      hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)]
  exact hvel t ht _ (congrArg Prod.fst hv_eq) (congrArg Prod.snd hv_eq)

private theorem affine_segment_isLipFutureCausalCurveOn {U : Opens (ℝ × ℝ)}
    {γ : ℝ → U} {p₀ v₀ : ℝ × ℝ} {a b : ℝ} (hab : a < b)
    (heq : EqOn (Subtype.val ∘ γ) (fun t ↦ p₀ + (t - a) • v₀) (Icc a b))
    (hv : v₀.1 ^ 2 ≤ v₀.2 ^ 2 ∧ 0 < v₀.2) :
    IsLipFutureCausalCurveOn (restrictOpenTimeOrientation minkowskiTimeOrientation2 U) γ a b := by
  rw [isLipFutureCausalCurveOn_restrictOpen_iff]
  refine (affine_segment_isLipFutureCausal_of_vec hab fun _ _ _ hv1 hv2 ↦ ?_).congr heq
  rw [isFutureCausalVector_iff, minkowskiMetric2_apply, minkowskiMetric2_apply,
    minkowskiTimeOrientation2_apply, hv1, hv2]
  exact ⟨by nlinarith [hv.1], by linarith [hv.2]⟩

private theorem affine_segment_isLipPastCausalCurveOn {U : Opens (ℝ × ℝ)}
    {γ : ℝ → U} {p₀ v₀ : ℝ × ℝ} {a b : ℝ} (hab : a < b)
    (heq : EqOn (Subtype.val ∘ γ) (fun t ↦ p₀ + (t - a) • v₀) (Icc a b))
    (hv : v₀.1 ^ 2 ≤ v₀.2 ^ 2 ∧ v₀.2 < 0) :
    IsLipPastCausalCurveOn (restrictOpenTimeOrientation minkowskiTimeOrientation2 U) γ a b := by
  rw [isLipPastCausalCurveOn_iff_reverseTimeOrientation,
    ← restrictOpenTimeOrientation_reverseTimeOrientation,
    isLipFutureCausalCurveOn_restrictOpen_iff]
  refine (affine_segment_isLipFutureCausal_of_vec hab fun _ _ _ hv1 hv2 ↦ ?_).congr heq
  rw [isFutureCausalVector_iff, reverseTimeOrientation_apply, map_neg, neg_apply,
    minkowskiMetric2_apply, minkowskiMetric2_apply, minkowskiTimeOrientation2_apply, hv1, hv2]
  exact ⟨by nlinarith [hv.1], by linarith [hv.2]⟩

private def puncturedOriginU₀ : Opens (ℝ × ℝ) :=
  ⟨({((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ))ᶜ, isClosed_singleton.isOpen_compl⟩

private theorem preconnectedSpace_puncturedOriginU₀ : PreconnectedSpace puncturedOriginU₀ :=
  Subtype.preconnectedSpace (isConnected_compl_singleton_of_one_lt_rank
    (by rw [← Module.finrank_eq_rank]; norm_num [Module.finrank_prod])
    ((0 : ℝ), (0 : ℝ))).isPreconnected

private theorem not_encodesCausality_U₀_witness_aux :
    let _ : PreconnectedSpace puncturedOriginU₀ := preconnectedSpace_puncturedOriginU₀
    let τ_U₀ := restrictOpenTimeOrientation minkowskiTimeOrientation2 puncturedOriginU₀
    let τ₀ : puncturedOriginU₀ → ℝ := Prod.snd ∘ Subtype.val
    ∃ h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℝ) ∞ (ℝ × ℝ)
        (fun x : puncturedOriginU₀ ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) x),
      IsLocallyAntiLipschitzTimeFunction τ_U₀ h₀ τ₀ ∧
        ∃ p q : puncturedOriginU₀, ¬ LipCausalLe τ_U₀ p q ∧ nullDist τ_U₀ τ₀ p q = τ₀ q - τ₀ p := by
  classical
  intro _ τ_U₀ τ₀
  obtain ⟨h, -, -⟩ := exists_complete_contMDiffRiemannianMetric (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ)
  have hanti_amb : IsLocallyAntiLipschitzTimeFunction minkowskiTimeOrientation2 h Prod.snd :=
    ((isAdmissibleTimeFunction_iff _ _ _).mp (minkowski_snd_isAdmissibleTimeFunction h)).1
  have hanti_U₀ :
      IsLocallyAntiLipschitzTimeFunction τ_U₀ (h.restrictOpenTangentSpace puncturedOriginU₀) τ₀ :=
    isLocallyAntiLipschitzTimeFunction_restrictOpen_comp hanti_amb puncturedOriginU₀
  let p : puncturedOriginU₀ := ⟨((-1 : ℝ), (-1 : ℝ)), by simp [puncturedOriginU₀, Prod.ext_iff]⟩
  let q : puncturedOriginU₀ := ⟨((1 : ℝ), (1 : ℝ)), by simp [puncturedOriginU₀, Prod.ext_iff]⟩
  refine ⟨h.restrictOpenTangentSpace puncturedOriginU₀, hanti_U₀, p, q, ?_, ?_⟩
  · intro hpq
    rcases (lipCausalLe_iff τ_U₀ p q).mp hpq with heq | ⟨γ, a, b, hγ, ha, hb⟩
    · have h1 := congrArg (fun z : puncturedOriginU₀ ↦ (z : ℝ × ℝ).1) heq
      norm_num [p, q] at h1
    · have hγ_X := (isLipFutureCausalCurveOn_restrictOpen_iff _ _ _ _ _).mp hγ
      have hdiag : ∀ t ∈ Icc a b, (γ t : ℝ × ℝ).2 = (γ t : ℝ × ℝ).1 := fun t ht ↦ by
        have hle₁ : LipCausalLe minkowskiTimeOrientation2 (-1, -1) (γ t : ℝ × ℝ) := by
          rcases ht.1.eq_or_lt with rfl | hat
          · rw [ha]; exact .refl _ _
          · exact (lipCausalLe_iff _ _ _).mpr
              (Or.inr ⟨Subtype.val ∘ γ, a, t, hγ_X.mono le_rfl hat ht.2, by simp [ha, p], rfl⟩)
        have hle₂ : LipCausalLe minkowskiTimeOrientation2 (γ t : ℝ × ℝ) (1, 1) := by
          rcases ht.2.eq_or_lt with rfl | htb
          · rw [hb]; exact .refl _ _
          · exact (lipCausalLe_iff _ _ _).mpr
              (Or.inr ⟨Subtype.val ∘ γ, t, b, hγ_X.mono ht.1 htb le_rfl, rfl, by simp [hb, q]⟩)
        have hbd₁ := abs_le.mp ((lipCausalLe_minkowski2_iff _ _).mp hle₁)
        have hbd₂ := abs_le.mp ((lipCausalLe_minkowski2_iff _ _).mp hle₂)
        dsimp only at hbd₁ hbd₂; linarith
      have hcont : ContinuousOn (fun t ↦ (γ t : ℝ × ℝ).1) (Icc a b) :=
        continuous_fst.comp_continuousOn
          (continuous_subtype_val.comp_continuousOn hγ.continuousOn)
      have ha1 : (γ a : ℝ × ℝ).1 = -1 := by rw [ha]
      have hb1 : (γ b : ℝ × ℝ).1 = 1 := by rw [hb]
      obtain ⟨t₀, ht₀, ht₀_zero⟩ := intermediate_value_Icc hγ.lt.le hcont
        (show (0 : ℝ) ∈ Icc ((γ a : ℝ × ℝ).1) ((γ b : ℝ × ℝ).1) by
          exact ⟨by linarith, by linarith⟩)
      exact (γ t₀).2 (Prod.ext ht₀_zero ((hdiag t₀ ht₀).trans ht₀_zero))
  · have htime_U₀ : IsTimeFunction τ_U₀ τ₀ := hanti_U₀.isTimeFunction
    have hlow : (2 : ℝ) ≤ nullDist τ_U₀ τ₀ p q := by
      have h := abs_sub_le_nullDist τ_U₀ τ₀ htime_U₀ p q
      have hsub : |τ₀ q - τ₀ p| = 2 := by change |(1 : ℝ) - (-1 : ℝ)| = 2; norm_num
      linarith
    have hup : nullDist τ_U₀ τ₀ p q ≤ 2 := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      let ε : ℝ := min (δ / 4) (1 / 2)
      have hε_pos : 0 < ε := lt_min (by positivity) (by norm_num)
      have hε_lt_1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
      let β₀ : ℝ → ℝ × ℝ := fun t ↦
        if t ≤ 1 then (-1, -1) + t • (1, 1 + ε)
        else if t ≤ 2 then (0, ε) + (t - 1) • (ε, -ε)
        else (ε, 0) + (t - 2) • (1 - ε, 1)
      have hβ₀_mem :
          ∀ t ∈ Icc (0 : ℝ) 3, β₀ t ∈ (puncturedOriginU₀ : Set (ℝ × ℝ)) := fun t ht h00 ↦ by
        rw [mem_singleton_iff, Prod.ext_iff] at h00
        rcases le_or_gt t 1 with h1 | h1
        · simp only [β₀, h1, ↓reduceIte] at h00
          change -1 + t * 1 = 0 ∧ -1 + t * (1 + ε) = 0 at h00
          nlinarith [h00.1, h00.2]
        · rcases le_or_gt t 2 with h2 | h2
          · simp only [β₀, h1.not_ge, ↓reduceIte, h2] at h00
            change 0 + (t - 1) * ε = 0 ∧ ε + (t - 1) * -ε = 0 at h00
            nlinarith [h00.1, h00.2]
          · simp only [β₀, h1.not_ge, h2.not_ge, ↓reduceIte] at h00
            change ε + (t - 2) * (1 - ε) = 0 ∧ 0 + (t - 2) * 1 = 0 at h00
            nlinarith [h00.1, h00.2]
      let β : ℝ → puncturedOriginU₀ := fun t ↦
        if h : β₀ t ∈ (puncturedOriginU₀ : Set (ℝ × ℝ)) then ⟨β₀ t, h⟩ else p
      have hβ_eq : EqOn (Subtype.val ∘ β) β₀ (Icc 0 3) := fun t ht ↦ by
        dsimp only [Function.comp_apply, β]
        split_ifs with h
        · rfl
        · exact absurd (hβ₀_mem t ht) h
      have hseg1 : IsLipFutureCausalCurveOn τ_U₀ β 0 1 := by
        refine affine_segment_isLipFutureCausalCurveOn (by norm_num) (p₀ := (-1, -1))
          (v₀ := (1, 1 + ε)) (fun t ht ↦ ?_) ⟨by nlinarith, by linarith⟩
        rw [hβ_eq (x := t) ⟨ht.1, by linarith [ht.2]⟩]
        simp only [β₀, ht.2, ↓reduceIte, sub_zero]
      have hseg2 : IsLipPastCausalCurveOn τ_U₀ β 1 2 := by
        refine affine_segment_isLipPastCausalCurveOn (by norm_num) (p₀ := (0, ε))
          (v₀ := (ε, -ε)) (fun t ht ↦ ?_) ⟨by nlinarith, by linarith⟩
        rw [hβ_eq (x := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩]
        rcases ht.1.eq_or_lt with rfl | h1t
        · simp only [β₀, le_rfl, ↓reduceIte, sub_self, zero_smul, add_zero, one_smul]
          ext <;> simp
        · simp only [β₀, h1t.not_ge, ht.2, ↓reduceIte]
      have hseg3 : IsLipFutureCausalCurveOn τ_U₀ β 2 3 := by
        refine affine_segment_isLipFutureCausalCurveOn (by norm_num) (p₀ := (ε, 0))
          (v₀ := (1 - ε, 1)) (fun t ht ↦ ?_) ⟨by nlinarith, one_pos⟩
        rw [hβ_eq (x := t) ⟨by linarith [ht.1], ht.2⟩]
        rcases ht.1.eq_or_lt with rfl | h2t
        · simp only [β₀, show ¬ (2 : ℝ) ≤ 1 by norm_num, le_rfl, ↓reduceIte, sub_self,
            zero_smul, add_zero]
          ext <;> simp <;> ring
        · simp only [β₀, show ¬ t ≤ 1 by linarith, h2t.not_ge, ↓reduceIte]
      have hβ_pw : IsLipPiecewiseCausalCurveOn τ_U₀ β 0 3 :=
        ((IsLipPiecewiseCausalCurveOn.of_future hseg1).trans (.of_past hseg2)).trans
          (.of_future hseg3)
      have hβ0 : β 0 = p := Subtype.ext <| by
        simpa only [Function.comp_apply, β₀, zero_le_one, ↓reduceIte, zero_smul, add_zero] using
          hβ_eq (x := 0) (left_mem_Icc.mpr (by norm_num))
      have hβ1 : (β 1 : ℝ × ℝ) = (0, ε) := by
        have h1 := hβ_eq (x := 1) (by norm_num)
        simp only [Function.comp_apply, β₀, le_rfl, ↓reduceIte, one_smul] at h1
        rw [h1]; ext <;> simp
      have hβ2 : (β 2 : ℝ × ℝ) = (ε, 0) := by
        have h2 := hβ_eq (x := 2) (by norm_num)
        simp only [Function.comp_apply, β₀, show ¬ (2 : ℝ) ≤ 1 by norm_num, le_rfl,
          ↓reduceIte] at h2
        rw [h2]; ext <;> simp <;> ring
      have hβ3 : β 3 = q := Subtype.ext <| by
        have h3 := hβ_eq (x := 3) (right_mem_Icc.mpr (by norm_num))
        simp only [Function.comp_apply, β₀, show ¬ (3 : ℝ) ≤ 1 by norm_num,
          show ¬ (3 : ℝ) ≤ 2 by norm_num, ↓reduceIte] at h3
        rw [h3]; ext <;> simp [q] <;> ring
      have hne_top : nullELength τ₀ β 0 3 ≠ ⊤ :=
        nullELength_ne_top_of_isLipPiecewiseCausalCurveOn htime_U₀ hβ_pw
      have hdist_le := nullDist_le_nullLength hβ_pw hβ0 hβ3 hne_top
      have hlen12 : nullELength τ₀ β 0 2 ≠ ⊤ :=
        nullELength_ne_top_of_isLipPiecewiseCausalCurveOn htime_U₀
          ((IsLipPiecewiseCausalCurveOn.of_future hseg1).trans (.of_past hseg2))
      have hsplit1 : nullLength τ₀ β 0 2 + nullLength τ₀ β 2 3 = nullLength τ₀ β 0 3 :=
        nullLength_add_of_mem_Icc τ₀ β (by norm_num) (by norm_num) hne_top
      have hsplit2 : nullLength τ₀ β 0 1 + nullLength τ₀ β 1 2 = nullLength τ₀ β 0 2 :=
        nullLength_add_of_mem_Icc τ₀ β (by norm_num) (by norm_num) hlen12
      have hl1 : nullLength τ₀ β 0 1 = 1 + ε := by
        rw [nullLength_eq_sub_of_isLipFutureCausalCurveOn htime_U₀ hseg1]
        change (β 1 : ℝ × ℝ).2 - (β 0 : ℝ × ℝ).2 = 1 + ε
        rw [hβ1, hβ0]; norm_num [p]; ring
      have hl2 : nullLength τ₀ β 1 2 = ε := by
        rw [nullLength_def,
          nullELength_eq_ofReal_abs_sub_of_isLipPastCausalCurveOn htime_U₀ hseg2,
          ENNReal.toReal_ofReal (abs_nonneg _)]
        change |(β 2 : ℝ × ℝ).2 - (β 1 : ℝ × ℝ).2| = ε
        rw [hβ2, hβ1]
        norm_num [abs_neg, abs_of_pos hε_pos]
      have hl3 : nullLength τ₀ β 2 3 = 1 := by
        rw [nullLength_eq_sub_of_isLipFutureCausalCurveOn htime_U₀ hseg3]
        change (β 3 : ℝ × ℝ).2 - (β 2 : ℝ × ℝ).2 = 1
        rw [hβ2, hβ3]; norm_num [q]
      have h2ε : 2 + 2 * ε ≤ 2 + δ := by have hle : ε ≤ δ / 4 := min_le_left _ _; linarith
      linarith
    have hτ_diff : τ₀ q - τ₀ p = 2 := by change (1 : ℝ) - (-1 : ℝ) = 2; norm_num
    linarith

/-- On `U₀ = ℝ² \ {(0, 0)}`, `τ₀(x, t) = t` is locally anti-Lipschitz with respect to a smooth
Riemannian metric, yet `¬ EncodesCausality τ_U₀ τ₀`, witnessed by `p = (-1, -1)` and `q = (1, 1)`
which satisfy `nullDist τ_U₀ τ₀ p q = 2 = τ₀ q - τ₀ p` without `LipCausalLe p q`. -/
theorem not_encodesCausality_timeFunction_witness :
    (let U₀ : Opens (ℝ × ℝ) :=
      ⟨({((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ))ᶜ, isClosed_singleton.isOpen_compl⟩
    let _ : PreconnectedSpace U₀ :=
      Subtype.preconnectedSpace (isConnected_compl_singleton_of_one_lt_rank
        (by rw [← Module.finrank_eq_rank]; norm_num [Module.finrank_prod])
        ((0 : ℝ), (0 : ℝ))).isPreconnected
    let τ_U₀ := restrictOpenTimeOrientation minkowskiTimeOrientation2 U₀
    let τ₀ : U₀ → ℝ := Prod.snd ∘ Subtype.val
    ∃ h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℝ) ∞ (ℝ × ℝ)
        (fun x : U₀ ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) x),
      IsLocallyAntiLipschitzTimeFunction τ_U₀ h₀ τ₀ ∧ ¬ EncodesCausality τ_U₀ τ₀) := by
  intro U₀ _ τ_U₀ τ₀
  obtain ⟨h₀, hanti, p, q, hpq_not, hdist⟩ := not_encodesCausality_U₀_witness_aux
  exact ⟨h₀, hanti, fun hEnc ↦ hpq_not (((encodesCausality_iff _ _).mp hEnc p q).mpr hdist)⟩

/-- On `U₀ = ℝ² \ {(0, 0)}`, `τ₀(x, t) = t` is locally anti-Lipschitz with respect to a smooth
Riemannian metric, yet fails piecewise-smooth causality encoding (`CausalLe` vs.
`piecewiseNullDist`), witnessed by `p = (-1, -1)` and `q = (1, 1)` (`main.tex:340`). -/
theorem not_encodesCausality_piecewiseNullDist_witness :
    (let U₀ : Opens (ℝ × ℝ) :=
      ⟨({((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ))ᶜ, isClosed_singleton.isOpen_compl⟩
    let _ : PreconnectedSpace U₀ :=
      Subtype.preconnectedSpace (isConnected_compl_singleton_of_one_lt_rank
        (by rw [← Module.finrank_eq_rank]; norm_num [Module.finrank_prod])
        ((0 : ℝ), (0 : ℝ))).isPreconnected
    let τ_U₀ := restrictOpenTimeOrientation minkowskiTimeOrientation2 U₀
    let τ₀ : U₀ → ℝ := Prod.snd ∘ Subtype.val
    ∃ h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℝ) ∞ (ℝ × ℝ)
        (fun x : U₀ ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) x),
      IsLocallyAntiLipschitzTimeFunction τ_U₀ h₀ τ₀ ∧
        ¬ ∀ p q : U₀, CausalLe τ_U₀ p q ↔ piecewiseNullDist τ_U₀ τ₀ p q = τ₀ q - τ₀ p) := by
  intro U₀ _ τ_U₀ τ₀
  let _ : PreconnectedSpace puncturedOriginU₀ := preconnectedSpace_puncturedOriginU₀
  obtain ⟨h₀, hanti, p, q, hpq_not, hdist⟩ := not_encodesCausality_U₀_witness_aux
  refine ⟨h₀, hanti, fun hAll ↦ ?_⟩
  have hg_U₀ :
      IsLorentzianMetric 1 (minkowskiMetric2.restrictOpenTangentSpace puncturedOriginU₀) :=
    isLorentzianMetric_restrictOpenTangentSpace isLorentzianMetric_minkowskiMetric2
      puncturedOriginU₀
  have hpw : piecewiseNullDist τ_U₀ τ₀ p q = τ₀ q - τ₀ p := by
    change piecewiseNullDist
        (restrictOpenTimeOrientation minkowskiTimeOrientation2 puncturedOriginU₀)
        (Prod.snd ∘ Subtype.val) p q =
      (Prod.snd ∘ Subtype.val) q - (Prod.snd ∘ Subtype.val) p
    rw [piecewiseNullDist_eq_nullDist hg_U₀ hanti.isTimeFunction p q, hdist]
  exact hpq_not ((hAll p q).mpr hpw).lipCausalLe

/-- On `Circle × ℝ` equipped with the Lorentzian product of the unit circle's round metric and
`-dt²`, `τ(x, t) = t` is a proper time function, every level set `τ ⁻¹' {a}` is compact, future
causally complete, and a Lipschitz Cauchy surface, `τ` globally encodes causality, and the
spacetime is Lipschitz globally hyperbolic (`dim = 1 + 1`), under standard Lean axioms. -/
theorem compact_slice_circle_prod_witness :
    (let _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by norm_num [Complex.finrank_real_complex]⟩
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) (Submonoid.unitSphere ℂ) :=
      instChartedSpaceEuclideanSpaceRealFinOfNatNatCircle
    let g_c : ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
        (fun x : Circle ↦ TangentSpace (𝓡 1) x) :=
      (TauCeti.sphereRoundMetric (E := ℂ) (n := 1)).ofLE le_top
    let g := lorentzProdMetric g_c
    let τ_or := lorentzProdTimeOrientation g_c
    let τ : Circle × ℝ → ℝ := Prod.snd
    IsProperTimeFunction τ_or τ ∧
      (∀ a : ℝ, IsCompact (τ ⁻¹' {a}) ∧ IsFutureCausallyComplete τ_or (τ ⁻¹' {a}) ∧
        IsLipCauchySurface τ_or (τ ⁻¹' {a})) ∧
      EncodesCausality τ_or τ ∧
      IsLipGloballyHyperbolic 1 g τ_or) := by
  intro _ _ g_c g τ_or τ
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank]
    norm_num [Complex.finrank_real_complex]
  let _ : PreconnectedSpace Circle :=
    Subtype.preconnectedSpace (isConnected_sphere hrank (0 : ℂ) zero_le_one).isPreconnected
  have hg_lor : IsLorentzianMetric 1 g := by
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
    simpa only [hfin] using isLorentzianMetric_lorentzProdMetric g_c
  have htime : IsTimeFunction τ_or τ :=
    IsTemporalFunction.isTimeFunction hg_lor (isTemporalFunction_lorentzProd_snd g_c)
  have hprop : IsProperTimeFunction τ_or τ := by
    rw [isProperTimeFunction_iff]
    refine ⟨htime, fun a _ b _ _ ↦ ?_⟩
    have hpre : τ ⁻¹' Icc a b = (univ : Set Circle) ×ˢ Icc a b := by
      ext ⟨z, t⟩; simp [τ]
    rw [hpre]
    exact isCompact_univ.prod isCompact_Icc
  have hsteep := lorentzProd_snd_isHSteepTemporalFunction g_c
  have hanti : IsLocallyAntiLipschitzTimeFunction τ_or (lorentzProdSteepRiemannian g_c) τ :=
    isLocallyAntiLipschitzTimeFunction_of_isHSteepTemporalFunction hsteep
  have hslice : ∀ a : ℝ, IsCompact (τ ⁻¹' {a}) ∧ IsFutureCausallyComplete τ_or (τ ⁻¹' {a}) ∧
      IsLipCauchySurface τ_or (τ ⁻¹' {a}) := fun a ↦ by
    have hcpct : IsCompact (τ ⁻¹' {a}) := hprop.isCompact_levelSet a
    have hfcc :=
      isFutureCausallyComplete_of_isCompact (isAcausalHypersurface_levelSet htime a) hcpct
    have hcau := (((isProperTimeFunction_iff_forall_compact_isLipCauchySurface hg_lor τ).mp
      hprop).2 a ⟨(1, a), rfl⟩).2
    exact ⟨hcpct, hfcc, hcau⟩
  exact ⟨hprop, hslice, encodesCausality_of_isProperTimeFunction hg_lor hanti hprop,
    isLipGloballyHyperbolic_of_isProperTimeFunction hg_lor hprop⟩

/-- Piecewise-smooth formulation of `compact_slice_circle_prod_witness` on `Circle × ℝ`:
`τ(x, t) = t` is proper, all slices `τ ⁻¹' {a}` are compact, future causally complete, and
piecewise-smooth Cauchy surfaces (`IsCauchySurface`), `τ` globally encodes `CausalLe` via
`piecewiseNullDist`, and `(Circle × ℝ, g, τ_or)` is globally hyperbolic (`IsGloballyHyperbolic`,
`main.tex:366`, Corollary 5). -/
theorem compact_slice_circle_prod_piecewise_witness :
    (let _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by norm_num [Complex.finrank_real_complex]⟩
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) (Submonoid.unitSphere ℂ) :=
      instChartedSpaceEuclideanSpaceRealFinOfNatNatCircle
    let g_c : ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
        (fun x : Circle ↦ TangentSpace (𝓡 1) x) :=
      (TauCeti.sphereRoundMetric (E := ℂ) (n := 1)).ofLE le_top
    let g := lorentzProdMetric g_c
    let τ_or := lorentzProdTimeOrientation g_c
    let τ : Circle × ℝ → ℝ := Prod.snd
    IsProperTimeFunction τ_or τ ∧
      (∀ a : ℝ, IsCompact (τ ⁻¹' {a}) ∧ IsFutureCausallyComplete τ_or (τ ⁻¹' {a}) ∧
        IsCauchySurface τ_or (τ ⁻¹' {a})) ∧
      (∀ p q : Circle × ℝ, CausalLe τ_or p q ↔ piecewiseNullDist τ_or τ p q = τ q - τ p) ∧
      IsGloballyHyperbolic 1 g τ_or) := by
  intro _ _ g_c g τ_or τ
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank]
    norm_num [Complex.finrank_real_complex]
  let _ : PreconnectedSpace Circle :=
    Subtype.preconnectedSpace (isConnected_sphere hrank (0 : ℂ) zero_le_one).isPreconnected
  obtain ⟨hprop, hslice, hEnc, _⟩ := compact_slice_circle_prod_witness
  have hg_lor : IsLorentzianMetric 1 g := by
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
    simpa only [hfin] using isLorentzianMetric_lorentzProdMetric g_c
  have htime : IsTimeFunction τ_or τ := ((isProperTimeFunction_iff τ_or τ).mp hprop).1
  have hcomp_c :
      let _ : MetricSpace (WithMetric g_c) := MetricSpace.ofRiemannianMetric (𝓡 1) (WithMetric g_c)
      CompleteSpace (WithMetric g_c) := by
    let _ : MetricSpace (WithMetric g_c) := MetricSpace.ofRiemannianMetric (𝓡 1) (WithMetric g_c)
    have hsurj : Function.Surjective (WithMetric.toWithMetric g_c) :=
      fun y ↦ ⟨WithMetric.ofWithMetric y, by simp [WithMetric.toWithMetric_ofWithMetric]⟩
    have hcompact : IsCompact (univ : Set (WithMetric g_c)) := by
      rw [← hsurj.range_eq]
      exact isCompact_range WithMetric.continuous_toWithMetric
    exact completeSpace_iff_isComplete_univ.mpr hcompact.isComplete
  have hgh : IsGloballyHyperbolic 1 g τ_or := by
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
    simpa only [hfin] using isGloballyHyperbolic_lorentzProd g_c hcomp_c
  refine ⟨hprop, fun a ↦ ⟨(hslice a).1, (hslice a).2.1, (hslice a).2.2.isCauchySurface⟩,
    fun p q ↦ ?_, hgh⟩
  rw [causalLe_iff_lipCausalLe_of_isGloballyHyperbolic hgh p q,
    piecewiseNullDist_eq_nullDist hg_lor htime p q]
  exact (encodesCausality_iff τ_or τ).mp hEnc p q

end EncodingAndCircleProd

end Papers.arxiv_2306_17128

end
