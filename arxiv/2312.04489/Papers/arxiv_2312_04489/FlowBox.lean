module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Pan-Collantes, José A.
   Álvarez-García, "Surfaces associated with first-order ODEs", arXiv:2312.04489,
   https://arxiv.org/abs/2312.04489. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_04489.Preliminaries
public import TauCeti.Geometry.Manifold.MFDeriv.Curve

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Flow.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Frobenius Flow-Box Theorem for Commuting Vector Fields

This module proves the two-dimensional Frobenius flow-box theorem (Theorem 2.5 of
`arXiv:2312.04489`): two smooth pointwise linearly independent vector fields `X` and `Y` on an
open subset `U ⊆ ℝ²` commute (`[X, Y] = 0`) if and only if around every point `p ∈ U` there
exists a local diffeomorphism `ψ` straightening `X` and `Y` to the coordinate vector fields
`∂_s` and `∂_t`.

## Main declarations

* `commuting_vectorFields_iff_exists_flowBox`: characterization of `[X, Y] = 0` via local
  flow-box coordinates.

## Source correspondence

* Section 2.1 (`arXiv:2312.04489`): Theorem 2.5 (`commutingvf`).
-/

@[expose] public section

noncomputable section

open Bundle Filter Manifold Set TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2312_04489

/-- Helper: differentiating `τ ↦ mvfderiv I2 (f ∘ flowOf X (-τ)) (flowOf X τ y) (Y (flowOf X τ y))`
at a single `τ` gives `0` when `[X, Y] = 0`. -/
private theorem hasDerivAt_pullback_eval_eq_zero {U : Opens Plane}
    {X Y : Π p : U, TangentSpace I2 p}
    (hX : ContMDiff I2 I2.tangent ∞ (fun p : U ↦ (X p : TangentBundle I2 U)))
    (hY : ContMDiff I2 I2.tangent ∞ (fun p : U ↦ (Y p : TangentBundle I2 U)))
    (hcomm : ∀ p : U, mlieBracket I2 X Y p = 0)
    (f : U → ℝ) (hf : ContMDiff I2 𝓘(ℝ) ∞ f)
    {y : U} {τ : ℝ} (hτ_mem : (τ, y) ∈ TauCeti.flowDomain X) :
    HasDerivAt (fun r ↦ mvfderiv I2 (f ∘ TauCeti.flowOf X (-r))
      (TauCeti.flowOf X r y) (Y (TauCeti.flowOf X r y))) 0 τ := by
  let _ : IsManifold I2 ∞ (U : Type _) := IsManifold.of_le (n := ∞) le_rfl
  have hX1 : ContMDiff I2 I2.tangent (1 : ℕ∞) (fun q : U ↦ (X q : TangentBundle I2 U)) :=
    hX.of_le (by simp)
  let K : ℝ → U := fun r ↦ TauCeti.flowOf X r y
  let z₀ : U := K τ
  have hτ_neg : (-τ, z₀) ∈ TauCeti.flowDomain X :=
    TauCeti.neg_mem_flowDomain_flowOf hX1 hτ_mem
  let F_map : ℝ × U → ℝ := fun q ↦ f (TauCeti.flowOf X (-q.1) q.2)
  have hF_at : ContMDiffAt (𝓘(ℝ, ℝ).prod I2) 𝓘(ℝ, ℝ) ∞ F_map (τ, z₀) :=
    (hf _).comp _ (TauCeti.contMDiffAt_flowOf_comp (n := ⊤) le_top hX
      contMDiffAt_fst.neg contMDiffAt_snd hτ_neg)
  classical
  let e_inv : Plane → U := fun x ↦ if hx : x ∈ (U : Set Plane) then ⟨x, hx⟩ else z₀
  have he_inv_sm : ContMDiffAt 𝓘(ℝ, Plane) I2 ∞ e_inv z₀.1 := by
    rw [← TauCeti.ContMDiffAt.subtypeVal_comp_iff U]
    have hev : (Subtype.val ∘ e_inv) =ᶠ[𝓝 z₀.1] id := by
      filter_upwards [U.isOpen.mem_nhds z₀.2] with x (hx : x ∈ (U : Set Plane))
      exact congrArg Subtype.val (dite_eq_left hx)
    exact contMDiffAt_id.congr_of_eventuallyEq hev
  let J : ℝ × Plane → ℝ := fun q ↦ F_map (q.1, e_inv q.2)
  have hJ_sm : ContDiffAt ℝ ∞ J (τ, z₀.1) := by
    have hcm : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Plane)) 𝓘(ℝ, ℝ) ∞ J (τ, z₀.1) :=
      hF_at.comp_of_eq (contMDiffAt_fst.prodMk (he_inv_sm.comp (τ, z₀.1) contMDiffAt_snd))
        (by simp [e_inv, z₀.2])
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod,
      contMDiffAt_iff_contDiffAt] at hcm
    exact hcm
  have hK_cont : ContinuousAt K τ :=
    (TauCeti.mdifferentiableAt_flowOf hX1 hτ_mem).continuousAt
  have hK_sm : ContMDiffAt 𝓘(ℝ, ℝ) I2 ∞ K τ :=
    TauCeti.contMDiffAt_flowOf_comp (n := ⊤) le_top hX contMDiffAt_id contMDiffAt_const hτ_mem
  have hKe_sm : ContDiffAt ℝ ∞ (fun r ↦ (K r).1) τ := by
    have hcm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) ∞ (Subtype.val ∘ K) τ :=
      (TauCeti.ContMDiffAt.subtypeVal_comp_iff U K τ).2 hK_sm
    rwa [contMDiffAt_iff_contDiffAt] at hcm
  have hY_sm : ContMDiffAt I2 I2.tangent ∞ (fun z : U ↦ (Y z : TangentBundle I2 U)) z₀ := hY z₀
  let W_vec : ℝ → Plane := fun r ↦ tangentSpaceCastModel I2 (K r) (Y (K r))
  have hW_sm : ContDiffAt ℝ ∞ W_vec τ := by
    have hsub_sm : ContMDiffAt I2 𝓘(ℝ, Plane) ∞ (Subtype.val : U → Plane) z₀ :=
      contMDiff_subtype_val z₀
    have hmv : ContMDiffAt I2 𝓘(ℝ, Plane) ∞
        (fun z : U ↦ mvfderiv I2 (Subtype.val : U → Plane) z (Y z)) z₀ :=
      (ContMDiffAt.contMDiffAt_mvfderiv_apply (n := ∞) (m := ∞) hsub_sm (by simp)).comp z₀ hY_sm
    have hW_eq : (fun r ↦ mvfderiv I2 (Subtype.val : U → Plane) (K r) (Y (K r))) = W_vec := by
      funext r
      rw [mvfderiv_apply_eq_mfderiv_apply, TauCeti.Manifold.mfderiv_subtype_val,
        ContinuousLinearEquiv.coe_coe, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
      rfl
    have hW_comp : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) ∞ W_vec τ :=
      hW_eq ▸ (hmv.comp τ hK_sm)
    rwa [contMDiffAt_iff_contDiffAt] at hW_comp
  let A : ℝ × Plane → (Plane →L[ℝ] ℝ) :=
    fun q ↦ (fderiv ℝ J q).comp (ContinuousLinearMap.inr ℝ ℝ Plane)
  have hA_sm : ContDiffAt ℝ ∞ A (τ, z₀.1) := by
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ J) (τ, z₀.1) :=
      hJ_sm.fderiv_right (m := ∞) (by simp)
    exact ((ContinuousLinearMap.compL ℝ Plane (ℝ × Plane) ℝ).flip
      (ContinuousLinearMap.inr ℝ ℝ Plane)).contDiff.contDiffAt.comp _ hfd
  have hJ_nhds_diff : ∀ᶠ q : ℝ × Plane in 𝓝 (τ, z₀.1), DifferentiableAt ℝ J q := by
    obtain ⟨s, hs, hs_sm⟩ := hJ_sm.contDiffOn (m := 1) (by simp) (by simp)
    obtain ⟨V₀, hV₀_sub, hV₀_open, hV₀_mem⟩ := mem_nhds_iff.1 hs
    exact Filter.mem_of_superset (hV₀_open.mem_nhds hV₀_mem) fun q hq ↦
      (hs_sm.differentiableOn one_ne_zero q (hV₀_sub hq)).differentiableAt
        (mem_of_superset (hV₀_open.mem_nhds hq) hV₀_sub)
  have hchain_eval (u : ℝ) (z : U) (hJz : DifferentiableAt ℝ J (u, z.1)) :
      mvfderiv I2 (fun w : U ↦ f (TauCeti.flowOf X (-u) w)) z (Y z) =
        A (u, z.1) (tangentSpaceCastModel I2 z (Y z)) := by
    have hJu : (fun x : Plane ↦ J (u, x)) ∘ (Subtype.val : U → Plane) =
        fun w : U ↦ f (TauCeti.flowOf X (-u) w) := by
      funext w
      simp [J, F_map, e_inv, w.2]
    have hdiff_x : DifferentiableAt ℝ (fun x : Plane ↦ J (u, x)) z.1 :=
      hJz.comp z.1 ((differentiableAt_const u).prodMk differentiableAt_id)
    rw [← hJu, mvfderiv_comp_apply z hdiff_x.mdifferentiableAt
      (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
      TauCeti.Manifold.mfderiv_subtype_val]
    have hfx : fderiv ℝ (fun x : Plane ↦ J (u, x)) z.1 = A (u, z.1) :=
      (hJz.hasFDerivAt.comp z.1
        ((hasFDerivAt_const u z.1).prodMk (hasFDerivAt_id z.1))).fderiv
    have hmv : mvfderiv 𝓘(ℝ, Plane) (fun x : Plane ↦ J (u, x)) z.1
        ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := I2) z) (Y z)) =
        fderiv ℝ (fun x : Plane ↦ J (u, x)) z.1
          ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := I2) z) (Y z)) :=
      TauCeti.mvfderiv_eq_fderiv_apply (fun x : Plane ↦ J (u, x)) z.1 _
    change mvfderiv 𝓘(ℝ, Plane) (fun x : Plane ↦ J (u, x)) z.1
        ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := I2) z) (Y z)) = _
    rw [hmv, hfx, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
    rfl
  have hG_eq : (fun r ↦ mvfderiv I2 (f ∘ TauCeti.flowOf X (-r)) (K r) (Y (K r))) =ᶠ[𝓝 τ]
      fun r ↦ A (r, (K r).1) (W_vec r) := by
    have hpair_tend : Tendsto (fun r ↦ (r, (K r).1)) (𝓝 τ) (𝓝 (τ, z₀.1)) :=
      continuousAt_id.tendsto.prodMk_nhds ((continuousAt_subtype_val.comp hK_cont).tendsto)
    filter_upwards [hpair_tend.eventually hJ_nhds_diff] with r hr_diff
    exact hchain_eval r (K r) hr_diff
  have hA_diff : DifferentiableAt ℝ A (τ, z₀.1) := hA_sm.differentiableAt (by simp)
  have hKe_diff : DifferentiableAt ℝ (fun r ↦ (K r).1) τ := hKe_sm.differentiableAt (by simp)
  have hW_diff : DifferentiableAt ℝ W_vec τ := hW_sm.differentiableAt (by simp)
  let dA₁ : Plane →L[ℝ] ℝ := fderiv ℝ A (τ, z₀.1) ((1 : ℝ), (0 : Plane))
  let dA₂ : Plane →L[ℝ] ℝ := fderiv ℝ A (τ, z₀.1) ((0 : ℝ), deriv (fun v ↦ (K v).1) τ)
  have hA_comp_deriv : HasDerivAt (fun r ↦ A (r, (K r).1)) (dA₁ + dA₂) τ := by
    have hlin_f : HasFDerivAt (fun r ↦ (r, (K r).1))
        ((ContinuousLinearMap.id ℝ ℝ).prod (fderiv ℝ (fun v ↦ (K v).1) τ)) τ :=
      (hasFDerivAt_id τ).prodMk hKe_diff.hasFDerivAt
    have hA_at : HasFDerivAt A (fderiv ℝ A (τ, z₀.1)) (τ, (K τ).1) := hA_diff.hasFDerivAt
    have hc : HasDerivAt (A ∘ fun r ↦ (r, (K r).1))
        ((fderiv ℝ A (τ, z₀.1)).comp
          ((ContinuousLinearMap.id ℝ ℝ).prod (fderiv ℝ (fun v ↦ (K v).1) τ)) 1) τ :=
      (hA_at.comp τ hlin_f).hasDerivAt
    refine hc.congr_deriv ?_
    change fderiv ℝ A (τ, z₀.1) (1, fderiv ℝ (fun v ↦ (K v).1) τ 1) = dA₁ + dA₂
    rw [show fderiv ℝ (fun v ↦ (K v).1) τ 1 = deriv (fun v ↦ (K v).1) τ from
      hKe_diff.hasFDerivAt.hasDerivAt.deriv.symm]
    have hlin : (1, deriv (fun v ↦ (K v).1) τ) =
        ((1, 0) : ℝ × Plane) + ((0, deriv (fun v ↦ (K v).1) τ) : ℝ × Plane) := by
      ext <;> simp
    rw [hlin, map_add]
  have hprod := hA_comp_deriv.clm_apply hW_diff.hasDerivAt
  have hpart₂ : HasDerivAt (fun v ↦ mvfderiv I2 (f ∘ TauCeti.flowOf X (-τ)) (K v) (Y (K v)))
      (dA₂ (W_vec τ) + A (τ, z₀.1) (deriv W_vec τ)) τ := by
    have hv_eq : (fun v ↦ mvfderiv I2 (f ∘ TauCeti.flowOf X (-τ)) (K v) (Y (K v))) =ᶠ[𝓝 τ]
        fun v ↦ A (τ, (K v).1) (W_vec v) := by
      have hJ_df : ∀ᶠ x : Plane in 𝓝 z₀.1, DifferentiableAt ℝ J (τ, x) :=
        (continuousAt_const.prodMk continuousAt_id).eventually hJ_nhds_diff
      filter_upwards [(continuousAt_subtype_val.comp hK_cont).eventually hJ_df] with v hv_diff
      exact hchain_eval τ (K v) hv_diff
    have hA₂_deriv : HasDerivAt (fun v ↦ A (τ, (K v).1)) dA₂ τ := by
      have hlin_f : HasFDerivAt (fun v ↦ (τ, (K v).1))
          ((0 : ℝ →L[ℝ] ℝ).prod (fderiv ℝ (fun v ↦ (K v).1) τ)) τ :=
        (hasFDerivAt_const τ τ).prodMk hKe_diff.hasFDerivAt
      have hA_at : HasFDerivAt A (fderiv ℝ A (τ, z₀.1)) (τ, (K τ).1) := hA_diff.hasFDerivAt
      have hc : HasDerivAt (A ∘ fun v ↦ (τ, (K v).1))
          ((fderiv ℝ A (τ, z₀.1)).comp
            ((0 : ℝ →L[ℝ] ℝ).prod (fderiv ℝ (fun v ↦ (K v).1) τ)) 1) τ :=
        (hA_at.comp τ hlin_f).hasDerivAt
      refine hc.congr_deriv ?_
      change fderiv ℝ A (τ, z₀.1) (0, fderiv ℝ (fun v ↦ (K v).1) τ 1) = dA₂
      rw [show fderiv ℝ (fun v ↦ (K v).1) τ 1 = deriv (fun v ↦ (K v).1) τ from
        hKe_diff.hasFDerivAt.hasDerivAt.deriv.symm]
    exact (hA₂_deriv.clm_apply hW_diff.hasDerivAt).congr_of_eventuallyEq hv_eq
  let g : U → ℝ := f ∘ TauCeti.flowOf X (-τ)
  have hg_sm : ContMDiffAt I2 𝓘(ℝ) ∞ g z₀ :=
    (hf _).comp _ (TauCeti.contMDiffAt_flowOf_comp (n := ⊤) le_top hX contMDiffAt_const
      contMDiffAt_id hτ_neg)
  have hgY_sm : ContMDiffAt I2 𝓘(ℝ) ∞ (fun z : U ↦ mvfderiv I2 g z (Y z)) z₀ :=
    (ContMDiffAt.contMDiffAt_mvfderiv_apply (n := ∞) (m := ∞) hg_sm (by simp)).comp z₀ hY_sm
  have hpart₂_val : dA₂ (W_vec τ) + A (τ, z₀.1) (deriv W_vec τ) =
      mvfderiv I2 (fun z : U ↦ mvfderiv I2 g z (Y z)) z₀ (X z₀) := by
    have hcurve : HasDerivAt (fun v ↦ mvfderiv I2 g (K v) (Y (K v)))
        (mvfderiv I2 (fun z : U ↦ mvfderiv I2 g z (Y z)) z₀ (X z₀)) τ :=
      TauCeti.hasDerivAt_comp_flowOf hX1 hτ_mem (hgY_sm.mdifferentiableAt (by simp))
    exact hpart₂.unique hcurve
  have hpart₁_val : dA₁ (W_vec τ) =
      -mvfderiv I2 (fun z : U ↦ mvfderiv I2 g z (X z)) z₀ (Y z₀) := by
    have hA₁_eq : (fun u ↦ A (u, z₀.1) (W_vec τ)) =ᶠ[𝓝 τ]
        fun u ↦ mvfderiv I2 (fun z : U ↦ f (TauCeti.flowOf X (-u) z)) z₀ (Y z₀) := by
      have hJ_df : ∀ᶠ u : ℝ in 𝓝 τ, DifferentiableAt ℝ J (u, z₀.1) :=
        (continuousAt_id.prodMk continuousAt_const).eventually hJ_nhds_diff
      filter_upwards [hJ_df] with u hu_diff
      exact (hchain_eval u z₀ hu_diff).symm
    have hA₁_deriv : HasDerivAt (fun u ↦ A (u, z₀.1)) dA₁ τ := by
      have hlin_f : HasFDerivAt (fun u ↦ (u, z₀.1))
          ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] Plane)) τ :=
        (hasFDerivAt_id τ).prodMk (hasFDerivAt_const z₀.1 τ)
      have hA_at : HasFDerivAt A (fderiv ℝ A (τ, z₀.1)) (τ, z₀.1) := hA_diff.hasFDerivAt
      have hc : HasDerivAt (A ∘ fun u ↦ (u, z₀.1))
          ((fderiv ℝ A (τ, z₀.1)).comp
            ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] Plane)) 1) τ :=
        (hA_at.comp τ hlin_f).hasDerivAt
      exact hc
    have h1 : HasDerivAt (fun u ↦ A (u, z₀.1) (W_vec τ)) (dA₁ (W_vec τ)) τ := by
      simpa using hA₁_deriv.clm_apply (hasDerivAt_const τ (W_vec τ))
    have h2 : HasDerivAt (fun u ↦ mvfderiv I2 (fun z : U ↦ f (TauCeti.flowOf X (-u) z)) z₀
        (Y z₀))
        (mvfderiv I2 (fun z : U ↦ deriv (fun u ↦ f (TauCeti.flowOf X (-u) z)) τ) z₀
          (Y z₀)) τ :=
      TauCeti.Manifold.hasDerivAt_mvfderiv_apply
        ((hf _).comp _ (TauCeti.contMDiffAt_flowOf_comp (n := ⊤) le_top hX
          contMDiffAt_fst.neg contMDiffAt_snd hτ_neg) |>.of_le (by simp)) (Y z₀)
    have hderiv_eq : (fun z : U ↦ deriv (fun u ↦ f (TauCeti.flowOf X (-u) z)) τ) =ᶠ[𝓝 z₀]
        fun z : U ↦ -mvfderiv I2 g z (X z) := by
      have hz_flow : ∀ᶠ z : U in 𝓝 z₀, (-τ, z) ∈ TauCeti.flowDomain X :=
        (continuousAt_const.prodMk continuousAt_id).eventually
          ((TauCeti.isOpen_flowDomain hX1).mem_nhds hτ_neg)
      filter_upwards [hz_flow] with z hz
      have hsub_eq : (fun u ↦ f (TauCeti.flowOf X (-u) z)) =ᶠ[𝓝 τ]
          fun u ↦ g (TauCeti.flowOf X (τ - u) z) := by
        have hu0 : ∀ᶠ u in 𝓝 τ, (τ - u, z) ∈ TauCeti.flowDomain X :=
          ((continuousAt_const.sub continuousAt_id).prodMk continuousAt_const).eventually
            ((TauCeti.isOpen_flowDomain hX1).mem_nhds
              (by simpa [sub_self] using TauCeti.mem_flowDomain_zero hX1 z))
        have hu_neg : ∀ᶠ u in 𝓝 τ, (-τ, TauCeti.flowOf X (τ - u) z) ∈ TauCeti.flowDomain X := by
          have hcont_flow : ContinuousAt (fun u ↦ (-τ, TauCeti.flowOf X (τ - u) z)) τ :=
            continuousAt_const.prodMk
              ((TauCeti.contMDiffAt_flowOf_comp (n := 1) le_rfl hX1
                (contMDiffAt_const.sub contMDiffAt_id) contMDiffAt_const
                (by simpa [sub_self] using TauCeti.mem_flowDomain_zero hX1 z)).continuousAt)
          exact hcont_flow.eventually ((TauCeti.isOpen_flowDomain hX1).mem_nhds
            (by simpa [sub_self, TauCeti.flowOf_zero] using hz))
        filter_upwards [hu0, hu_neg] with u hu hneg
        have hadd := (TauCeti.flowOf_add hX1 hu hneg).2
        rw [show (τ - u) + (-τ) = -u by ring] at hadd
        exact congrArg f hadd.symm
      have hdg : MDifferentiableAt I2 𝓘(ℝ) g z :=
        ((hf _).comp z (TauCeti.contMDiffAt_flowOf_comp (n := ⊤) le_top hX
          contMDiffAt_const contMDiffAt_id hz)).mdifferentiableAt (by simp)
      have hcurve_g : HasDerivAt (fun r ↦ g (TauCeti.flowOf X r z))
          (mvfderiv I2 g z (X z)) 0 := by
        have h0 := TauCeti.hasDerivAt_comp_flowOf hX1 (TauCeti.mem_flowDomain_zero hX1 z)
          (by simpa [TauCeti.flowOf_zero] using hdg)
        change HasDerivAt (fun r ↦ g (TauCeti.flowOf X r z))
          (mvfderiv I2 g (TauCeti.flowOf X 0 z) (X (TauCeti.flowOf X 0 z))) 0 at h0
        rw [TauCeti.flowOf_zero] at h0
        exact h0
      have hcomp_deriv : HasDerivAt (fun u ↦ g (TauCeti.flowOf X (τ - u) z))
          (-mvfderiv I2 g z (X z)) τ := by
        have hsub : HasDerivAt (fun u : ℝ ↦ τ - u) (-1) τ := by
          simpa [sub_eq_add_neg] using (hasDerivAt_id τ).neg.const_add τ
        have hcurve_g0 : HasDerivAt (fun r ↦ g (TauCeti.flowOf X r z))
            (mvfderiv I2 g z (X z)) (τ - τ) := by
          simpa [sub_self] using hcurve_g
        exact (HasDerivAt.comp τ hcurve_g0 hsub).congr_deriv (by ring)
      rw [hsub_eq.deriv_eq]
      exact hcomp_deriv.deriv
    have h2' : HasDerivAt (fun u ↦ mvfderiv I2 (fun z : U ↦ f (TauCeti.flowOf X (-u) z)) z₀
        (Y z₀))
        (mvfderiv I2 (fun z : U ↦ -mvfderiv I2 g z (X z)) z₀ (Y z₀)) τ := by
      simpa only [hderiv_eq.mvfderiv_eq] using h2
    have h12 := (h1.congr_of_eventuallyEq hA₁_eq.symm).unique h2'
    rw [h12]
    change mvfderiv I2 (-fun z : U ↦ mvfderiv I2 g z (X z)) z₀ (Y z₀) =
      -mvfderiv I2 (fun z : U ↦ mvfderiv I2 g z (X z)) z₀ (Y z₀)
    rw [mvfderiv_neg, neg_apply]
  have hsum_zero : dA₁ (W_vec τ) + (dA₂ (W_vec τ) + A (τ, z₀.1) (deriv W_vec τ)) = 0 := by
    rw [hpart₁_val, hpart₂_val]
    have hlie := mvfderiv_mlieBracket (I := I2) (V := X) (W := Y)
      hg_sm (by simp) (hX.mdifferentiable (by simp) z₀) (hY.mdifferentiable (by simp) z₀)
    rw [hcomm z₀, map_zero] at hlie
    linarith [hlie]
  have hprod' := (hprod.congr_of_eventuallyEq hG_eq).congr_deriv (by
    change (dA₁ + dA₂) (W_vec τ) + A (τ, z₀.1) (deriv W_vec τ) = 0
    rw [add_apply, add_assoc, hsum_zero])
  exact hprod'

/-- Flowing a commuting vector field `Y` along `X` preserves `Y` via the differential of the
flow of `X`. -/
private theorem commuting_vectorFields_flow_comm {U : Opens Plane}
    {X Y : Π p : U, TangentSpace I2 p}
    (hX : ContMDiff I2 I2.tangent ∞ (fun p : U ↦ (X p : TangentBundle I2 U)))
    (hY : ContMDiff I2 I2.tangent ∞ (fun p : U ↦ (Y p : TangentBundle I2 U)))
    (hcomm : ∀ p : U, mlieBracket I2 X Y p = 0)
    (s : ℝ) (y : U)
    (hs : ∀ τ ∈ uIcc 0 s, (τ, y) ∈ TauCeti.flowDomain X) :
    mfderiv I2 I2 (TauCeti.flowOf X s) y (Y y) = Y (TauCeti.flowOf X s y) := by
  let _ : IsManifold I2 ∞ (U : Type _) := IsManifold.of_le (n := ∞) le_rfl
  have hX1 : ContMDiff I2 I2.tangent (1 : ℕ∞) (fun q : U ↦ (X q : TangentBundle I2 U)) :=
    hX.of_le (by simp)
  let K : ℝ → U := fun τ ↦ TauCeti.flowOf X τ y
  let a := min 0 s
  let b := max 0 s
  have hK_mem (τ : ℝ) (hτ : τ ∈ Icc a b) : (τ, y) ∈ TauCeti.flowDomain X := by
    rcases le_total 0 s with h0s | hs0
    · have ha : a = 0 := min_eq_left h0s
      have hb : b = s := max_eq_right h0s
      rw [ha, hb] at hτ
      exact hs τ (uIcc_of_le h0s ▸ hτ)
    · have ha : a = s := min_eq_right hs0
      have hb : b = 0 := max_eq_left hs0
      rw [ha, hb] at hτ
      exact hs τ (uIcc_of_ge hs0 ▸ hτ)
  have hcoord_eq (f : U → ℝ) (hf : ContMDiff I2 𝓘(ℝ) ∞ f) :
      mvfderiv I2 (f ∘ TauCeti.flowOf X (-s)) (K s) (Y (K s)) =
        mvfderiv I2 f y (Y y) := by
    let G : ℝ → ℝ := fun τ ↦ mvfderiv I2 (f ∘ TauCeti.flowOf X (-τ)) (K τ) (Y (K τ))
    have hG0 : G 0 = mvfderiv I2 f y (Y y) := by
      simp only [G, neg_zero]
      have h0 : (f ∘ TauCeti.flowOf X 0) = f := funext fun z ↦ by
        rw [Function.comp_apply, TauCeti.flowOf_zero]
      rw [h0, show K 0 = y from TauCeti.flowOf_zero X y]
    have hderiv (τ : ℝ) (hτ : τ ∈ Icc a b) : HasDerivAt G 0 τ :=
      hasDerivAt_pullback_eval_eq_zero hX hY hcomm f hf (hK_mem τ hτ)
    have hconst : ∀ τ ∈ Icc a b, G τ = G 0 := by
      intro τ hτ
      rcases le_total 0 τ with h0τ | hτ0
      · by_cases heq0 : 0 = τ
        · rw [← heq0]
        · have h0lt : 0 < τ := lt_of_le_of_ne h0τ heq0
          have hsub : Icc (0 : ℝ) τ ⊆ Icc a b :=
            Icc_subset_Icc (min_le_left 0 s) hτ.2
          have hd : ∀ t ∈ Icc (0 : ℝ) τ, HasDerivAt G 0 t := fun t ht ↦ hderiv t (hsub ht)
          have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) τ) := uniqueDiffOn_Icc h0lt
          refine (convex_Icc (0 : ℝ) τ).is_const_of_fderivWithin_eq_zero
            (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
            (fun t ht ↦ ?_) ⟨h0τ, le_rfl⟩ ⟨le_rfl, h0τ⟩
          rw [(hd t ht).hasFDerivAt.hasFDerivWithinAt.fderivWithin (hu t ht)]
          exact ContinuousLinearMap.ext fun (_ : ℝ) ↦ by simp
      · by_cases heq0 : τ = 0
        · rw [heq0]
        · have hτlt : τ < 0 := lt_of_le_of_ne hτ0 heq0
          have hsub : Icc τ (0 : ℝ) ⊆ Icc a b :=
            Icc_subset_Icc hτ.1 (le_max_left 0 s)
          have hd : ∀ t ∈ Icc τ (0 : ℝ), HasDerivAt G 0 t := fun t ht ↦ hderiv t (hsub ht)
          have hu : UniqueDiffOn ℝ (Icc τ (0 : ℝ)) := uniqueDiffOn_Icc hτlt
          refine (convex_Icc τ (0 : ℝ)).is_const_of_fderivWithin_eq_zero
            (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
            (fun t ht ↦ ?_) ⟨le_rfl, hτ0⟩ ⟨hτ0, le_rfl⟩
          rw [(hd t ht).hasFDerivAt.hasFDerivWithinAt.fderivWithin (hu t ht)]
          exact ContinuousLinearMap.ext fun (_ : ℝ) ↦ by simp
    exact (hconst s ⟨min_le_right 0 s, le_max_right 0 s⟩).trans hG0
  have hneg_mem : (-s, K s) ∈ TauCeti.flowDomain X :=
    TauCeti.neg_mem_flowDomain_flowOf hX1 (hs s (right_mem_uIcc))
  have hflow_neg_md : MDifferentiableAt I2 I2 (TauCeti.flowOf X (-s)) (K s) :=
    (TauCeti.contMDiffAt_flowOf_comp (n := ⊤) le_top hX contMDiffAt_const contMDiffAt_id
      hneg_mem).mdifferentiableAt (by simp)
  have hback_y : TauCeti.flowOf X (-s) (K s) = y :=
    TauCeti.flowOf_neg_flowOf hX1 (hs s (right_mem_uIcc))
  have hid : (TauCeti.flowOf X s ∘ TauCeti.flowOf X (-s)) =ᶠ[𝓝 (K s)] id := by
    have hcont_neg : ContinuousAt (fun z ↦ (s, TauCeti.flowOf X (-s) z)) (K s) :=
      continuousAt_const.prodMk
        ((TauCeti.contMDiffAt_flowOf_comp (n := 1) le_rfl hX1 contMDiffAt_const contMDiffAt_id
          hneg_mem).continuousAt)
    have hdom1 : ∀ᶠ z in 𝓝 (K s), (-s, z) ∈ TauCeti.flowDomain X :=
      (continuousAt_const.prodMk continuousAt_id).eventually
        ((TauCeti.isOpen_flowDomain hX1).mem_nhds hneg_mem)
    have hdom2 : ∀ᶠ z in 𝓝 (K s), (s, TauCeti.flowOf X (-s) z) ∈ TauCeti.flowDomain X := by
      have hs_mem : (s, TauCeti.flowOf X (-s) (K s)) ∈ TauCeti.flowDomain X := by
        rw [hback_y]
        exact hs s (right_mem_uIcc)
      exact hcont_neg.eventually ((TauCeti.isOpen_flowDomain hX1).mem_nhds hs_mem)
    filter_upwards [hdom1, hdom2] with z hz1 hz2
    simp only [Function.comp_apply, id_eq]
    rw [(TauCeti.flowOf_add hX1 hz1 hz2).2, neg_add_cancel, TauCeti.flowOf_zero]
  let W := mfderiv I2 I2 (TauCeti.flowOf X (-s)) (K s) (Y (K s))
  have hW_X : coordX (tangentSpaceCastModel I2 (TauCeti.flowOf X (-s) (K s)) W) =
      coordX (tangentSpaceCastModel I2 y (Y y)) := by
    have h1 := hcoord_eq (fun q : U ↦ coordX q.1) (contMDiff_coordX U)
    have hc := mvfderiv_comp_apply (K s)
      ((contMDiff_coordX U (TauCeti.flowOf X (-s) (K s))).mdifferentiableAt (by simp))
      hflow_neg_md (Y (K s))
    change mvfderiv I2 ((fun q : U ↦ coordX q.1) ∘ TauCeti.flowOf X (-s)) (K s) (Y (K s)) =
      mvfderiv I2 (fun q : U ↦ coordX q.1) (TauCeti.flowOf X (-s) (K s)) W at hc
    rw [hc] at h1
    have hdir : mvfderiv I2 (fun q : U ↦ coordX q.1) (TauCeti.flowOf X (-s) (K s)) W =
        dirDeriv (fun z ↦ tangentSpaceCast I2 (TauCeti.flowOf X (-s) (K s)) z W)
          (fun q : U ↦ coordX q.1) (TauCeti.flowOf X (-s) (K s)) := by
      rw [dirDeriv_def]
      congr 1
    have hdir_y : mvfderiv I2 (fun q : U ↦ coordX q.1) y (Y y) =
        dirDeriv Y (fun q : U ↦ coordX q.1) y := rfl
    rw [hdir, hdir_y, dirDeriv_coordX, dirDeriv_coordX] at h1
    have hcast : tangentSpaceCastModel I2 (TauCeti.flowOf X (-s) (K s))
        (tangentSpaceCast I2 (TauCeti.flowOf X (-s) (K s)) (TauCeti.flowOf X (-s) (K s)) W) =
        tangentSpaceCastModel I2 (TauCeti.flowOf X (-s) (K s)) W := by
      congr 1
    rw [hcast] at h1
    exact h1
  have hW_U : coordU (tangentSpaceCastModel I2 (TauCeti.flowOf X (-s) (K s)) W) =
      coordU (tangentSpaceCastModel I2 y (Y y)) := by
    have h1 := hcoord_eq (fun q : U ↦ coordU q.1) (contMDiff_coordU U)
    have hc := mvfderiv_comp_apply (K s)
      ((contMDiff_coordU U (TauCeti.flowOf X (-s) (K s))).mdifferentiableAt (by simp))
      hflow_neg_md (Y (K s))
    change mvfderiv I2 ((fun q : U ↦ coordU q.1) ∘ TauCeti.flowOf X (-s)) (K s) (Y (K s)) =
      mvfderiv I2 (fun q : U ↦ coordU q.1) (TauCeti.flowOf X (-s) (K s)) W at hc
    rw [hc] at h1
    have hdir : mvfderiv I2 (fun q : U ↦ coordU q.1) (TauCeti.flowOf X (-s) (K s)) W =
        dirDeriv (fun z ↦ tangentSpaceCast I2 (TauCeti.flowOf X (-s) (K s)) z W)
          (fun q : U ↦ coordU q.1) (TauCeti.flowOf X (-s) (K s)) := by
      rw [dirDeriv_def]
      congr 1
    have hdir_y : mvfderiv I2 (fun q : U ↦ coordU q.1) y (Y y) =
        dirDeriv Y (fun q : U ↦ coordU q.1) y := rfl
    rw [hdir, hdir_y, dirDeriv_coordU, dirDeriv_coordU] at h1
    have hcast : tangentSpaceCastModel I2 (TauCeti.flowOf X (-s) (K s))
        (tangentSpaceCast I2 (TauCeti.flowOf X (-s) (K s)) (TauCeti.flowOf X (-s) (K s)) W) =
        tangentSpaceCastModel I2 (TauCeti.flowOf X (-s) (K s)) W := by
      congr 1
    rw [hcast] at h1
    exact h1
  have hW_eq : tangentSpaceCastModel I2 (TauCeti.flowOf X (-s) (K s)) W =
      tangentSpaceCastModel I2 y (Y y) := by
    rw [← mkPlane_coord (tangentSpaceCastModel I2 (TauCeti.flowOf X (-s) (K s)) W),
      ← mkPlane_coord (tangentSpaceCastModel I2 y (Y y)), hW_X, hW_U]
  have hchain : mfderiv I2 I2 (TauCeti.flowOf X s ∘ TauCeti.flowOf X (-s)) (K s) (Y (K s)) =
      mfderiv I2 I2 (TauCeti.flowOf X s) (TauCeti.flowOf X (-s) (K s)) W := by
    have hfp : MDifferentiableAt I2 I2 (TauCeti.flowOf X s) (TauCeti.flowOf X (-s) (K s)) := by
      rw [hback_y]
      exact (TauCeti.contMDiffAt_flowOf_comp (n := ⊤) le_top hX contMDiffAt_const contMDiffAt_id
        (hs s (right_mem_uIcc))).mdifferentiableAt (by simp)
    rw [mfderiv_comp (K s) hfp hflow_neg_md]
    rfl
  have hid_apply : mfderiv I2 I2 (TauCeti.flowOf X s ∘ TauCeti.flowOf X (-s)) (K s) (Y (K s)) =
      Y (K s) := by
    have hm : HasMFDerivAt I2 I2 (TauCeti.flowOf X s ∘ TauCeti.flowOf X (-s)) (K s)
        (ContinuousLinearMap.id ℝ (TangentSpace I2 (K s))) :=
      (hasMFDerivAt_id (I := I2) (K s)).congr_of_eventuallyEq hid
    rw [hm.mfderiv]
    rfl
  have hW_cast : ∀ (z : U) (hz : z = y) (v : TangentSpace I2 z),
      tangentSpaceCastModel I2 z v = tangentSpaceCastModel I2 y (Y y) →
      mfderiv I2 I2 (TauCeti.flowOf X s) z v = mfderiv I2 I2 (TauCeti.flowOf X s) y (Y y) := by
    intro z hz v hv
    subst hz
    have hv' : v = Y z := (tangentSpaceCastModel I2 z).injective hv
    rw [hv']
  rw [← hW_cast (TauCeti.flowOf X (-s) (K s)) hback_y W hW_eq, ← hchain, hid_apply]

/-- Two smooth pointwise linearly independent vector fields `X` and `Y` on an open set `U ⊆ ℝ²`
commute (`[X, Y] = 0`) if and only if around every point `p ∈ U` there exists a local
diffeomorphism `ψ` from an open neighbourhood of `(0, 0)` onto an open neighbourhood of `p` in `U`
satisfying `ψ(0, 0) = p`, `dψ(∂_s) = X ∘ ψ`, and `dψ(∂_t) = Y ∘ ψ`. -/
theorem commuting_vectorFields_iff_exists_flowBox {U : Opens Plane}
    {X Y : Π p : U, TangentSpace I2 p}
    (hX : ContMDiff I2 I2.tangent ∞ (fun p : U ↦ (X p : TangentBundle I2 U)))
    (hY : ContMDiff I2 I2.tangent ∞ (fun p : U ↦ (Y p : TangentBundle I2 U)))
    (hindep : IsPointwiseIndep X Y) :
    (∀ p : U, mlieBracket I2 X Y p = 0) ↔
      ∀ p : U, ∃ W : Opens (ℝ × ℝ), ∃ hW0 : (0, 0) ∈ W, ∃ V : Opens Plane,
        ∃ hpV : p.1 ∈ V, ∃ hVU : (V : Set Plane) ⊆ U,
        ∃ ψ : W ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), I2⟯ V,
          ψ ⟨(0, 0), hW0⟩ = ⟨p.1, hpV⟩ ∧
          (∀ q : W, mfderiv 𝓘(ℝ, ℝ × ℝ) I2 (Subtype.val ∘ (ψ : W → V)) q ((1, 0) : ℝ × ℝ) =
            tangentSpaceCastModel I2 (⟨(ψ q).1, hVU (ψ q).2⟩ : U)
              (X (⟨(ψ q).1, hVU (ψ q).2⟩ : U))) ∧
          (∀ q : W, mfderiv 𝓘(ℝ, ℝ × ℝ) I2 (Subtype.val ∘ (ψ : W → V)) q ((0, 1) : ℝ × ℝ) =
            tangentSpaceCastModel I2 (⟨(ψ q).1, hVU (ψ q).2⟩ : U)
              (Y (⟨(ψ q).1, hVU (ψ q).2⟩ : U))) := by
  constructor
  · intro hcomm p
    let _ : IsManifold I2 ∞ (U : Type _) := IsManifold.of_le (n := ∞) le_rfl
    have hX1 : ContMDiff I2 I2.tangent (1 : ℕ∞) (fun q : U ↦ (X q : TangentBundle I2 U)) :=
      hX.of_le (by simp)
    have hY1 : ContMDiff I2 I2.tangent (1 : ℕ∞) (fun q : U ↦ (Y q : TangentBundle I2 U)) :=
      hY.of_le (by simp)
    let Φ : ℝ × ℝ → U := fun q ↦ TauCeti.flowOf X q.1 (TauCeti.flowOf Y q.2 p)
    have hp0Y : (0, p) ∈ TauCeti.flowDomain Y := TauCeti.mem_flowDomain_zero hY1 p
    have hp0X : (0, TauCeti.flowOf Y 0 p) ∈ TauCeti.flowDomain X := by
      rw [TauCeti.flowOf_zero]
      exact TauCeti.mem_flowDomain_zero hX1 p
    let D₁ : Set (ℝ × ℝ) := {q | (q.2, p) ∈ TauCeti.flowDomain Y}
    let D₂ : Set (ℝ × ℝ) :=
      {q | (q.1, TauCeti.flowOf Y q.2 p) ∈ TauCeti.flowDomain X}
    have hD₁_open : IsOpen D₁ :=
      (TauCeti.isOpen_flowDomain hY1).preimage (continuous_snd.prodMk continuous_const)
    have hD₂_cont : ContinuousOn (fun q : ℝ × ℝ ↦ (q.1, TauCeti.flowOf Y q.2 p)) D₁ := by
      refine continuous_fst.continuousOn.prodMk ?_
      exact (TauCeti.contMDiffOn_flowOf le_rfl hY1).continuousOn.comp
        (continuous_snd.prodMk continuous_const).continuousOn (fun _ hq ↦ hq)
    have hD₂_open : IsOpen (D₁ ∩ D₂) := by
      have := hD₂_cont.isOpen_inter_preimage hD₁_open (TauCeti.isOpen_flowDomain hX1)
      simpa [D₂, Set.preimage] using this
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.1 hD₂_open (0, 0) ⟨hp0Y, hp0X⟩
    let W₀ : Set (ℝ × ℝ) := Ioo (-r) r ×ˢ Ioo (-r) r
    have hW₀_open : IsOpen W₀ := isOpen_Ioo.prod isOpen_Ioo
    have h00_W₀ : ((0 : ℝ), (0 : ℝ)) ∈ W₀ :=
      ⟨⟨neg_lt_zero.mpr hr, hr⟩, ⟨neg_lt_zero.mpr hr, hr⟩⟩
    have hW₀_sub : W₀ ⊆ D₁ ∩ D₂ := by
      intro q hq
      apply hr_sub
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [Real.dist_eq, abs_lt] using hq.1,
        by simpa [Real.dist_eq, abs_lt] using hq.2⟩
    have hΦ_sm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I2 ∞ Φ W₀ := by
      intro q hq
      have hsnd : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × ℝ ↦ z.2) q :=
        (contDiff_snd.contDiffAt : ContDiffAt ℝ ∞ Prod.snd q).contMDiffAt
      have hYp : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I2 ∞ (fun z : ℝ × ℝ ↦ TauCeti.flowOf Y z.2 p) q :=
        TauCeti.contMDiffAt_flowOf_comp (n := ⊤) le_top hY hsnd contMDiffAt_const (hW₀_sub hq).1
      have hfst : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × ℝ ↦ z.1) q :=
        (contDiff_fst.contDiffAt : ContDiffAt ℝ ∞ Prod.fst q).contMDiffAt
      exact (TauCeti.contMDiffAt_flowOf_comp (n := ⊤) le_top hX hfst hYp
        (hW₀_sub hq).2).contMDiffWithinAt
    have hdΦ₁ (q : ℝ × ℝ) (hq : q ∈ W₀) :
        mfderiv 𝓘(ℝ, ℝ × ℝ) I2 Φ q ((1, 0) : ℝ × ℝ) = X (Φ q) := by
      have hq₂ : (q.1, TauCeti.flowOf Y q.2 p) ∈ TauCeti.flowDomain X := (hW₀_sub hq).2
      have hΦ_at : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I2 ∞ Φ q :=
        hΦ_sm.contMDiffAt (hW₀_open.mem_nhds hq)
      have hslice : Φ ∘ (fun s : ℝ ↦ (s, q.2)) = fun s : ℝ ↦
          TauCeti.flowOf X s (TauCeti.flowOf Y q.2 p) := rfl
      have hsub_sm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun s : ℝ ↦ (s, q.2)) q.1 :=
        (contDiff_id.prodMk contDiff_const).contDiffAt.contMDiffAt
      have hsub_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ ↦ (s, q.2)) q.1 :=
        hsub_sm.mdifferentiableAt (by simp)
      have hm1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ ↦ (s, q.2)) q.1 (1 : ℝ) =
          ((1, 0) : ℝ × ℝ) := by
        have hd : HasDerivAt (fun s : ℝ ↦ (s, q.2)) ((1, 0) : ℝ × ℝ) q.1 :=
          (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
        rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
        exact one_smul ℝ ((1, 0) : ℝ × ℝ)
      have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := I2) q.1
        (hΦ_at.mdifferentiableAt (by simp)) hsub_md (1 : ℝ)
      rw [hm1, hslice] at hcomp
      rw [← hcomp]
      have htraj := TauCeti.mfderiv_flowOf_trajectory_apply hX1 hq₂ (1 : ℝ)
      simpa [Φ, one_smul] using htraj
    have hdΦ₂ (q : ℝ × ℝ) (hq : q ∈ W₀) :
        mfderiv 𝓘(ℝ, ℝ × ℝ) I2 Φ q ((0, 1) : ℝ × ℝ) = Y (Φ q) := by
      have hq₁ : (q.2, p) ∈ TauCeti.flowDomain Y := (hW₀_sub hq).1
      have hq₂ : (q.1, TauCeti.flowOf Y q.2 p) ∈ TauCeti.flowDomain X := (hW₀_sub hq).2
      have hΦ_at : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I2 ∞ Φ q :=
        hΦ_sm.contMDiffAt (hW₀_open.mem_nhds hq)
      have hslice : Φ ∘ (fun t : ℝ ↦ (q.1, t)) = fun t : ℝ ↦
          TauCeti.flowOf X q.1 (TauCeti.flowOf Y t p) := rfl
      have hsub_sm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun t : ℝ ↦ (q.1, t)) q.2 :=
        (contDiff_const.prodMk contDiff_id).contDiffAt.contMDiffAt
      have hsub_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ ↦ (q.1, t)) q.2 :=
        hsub_sm.mdifferentiableAt (by simp)
      have hm2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ ↦ (q.1, t)) q.2 (1 : ℝ) =
          ((0, 1) : ℝ × ℝ) := by
        have hd : HasDerivAt (fun t : ℝ ↦ (q.1, t)) ((0, 1) : ℝ × ℝ) q.2 :=
          (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
        rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
        exact one_smul ℝ ((0, 1) : ℝ × ℝ)
      have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := I2) q.2
        (hΦ_at.mdifferentiableAt (by simp)) hsub_md (1 : ℝ)
      rw [hm2, hslice] at hcomp
      rw [← hcomp]
      have hflow_X_md : MDifferentiableAt I2 I2 (TauCeti.flowOf X q.1) (TauCeti.flowOf Y q.2 p) :=
        (TauCeti.contMDiffAt_flowOf_comp (n := ⊤) le_top hX contMDiffAt_const contMDiffAt_id
          hq₂).mdifferentiableAt (by simp)
      have hflow_Y_md : MDifferentiableAt 𝓘(ℝ) I2 (fun t : ℝ ↦ TauCeti.flowOf Y t p) q.2 :=
        TauCeti.mdifferentiableAt_flowOf hY1 hq₁
      have hchain := mfderiv_comp_apply q.2 hflow_X_md hflow_Y_md (1 : ℝ)
      have htrajY : mfderiv 𝓘(ℝ) I2 (fun t : ℝ ↦ TauCeti.flowOf Y t p) q.2 (1 : ℝ) =
          Y (TauCeti.flowOf Y q.2 p) := by
        simpa [one_smul] using TauCeti.mfderiv_flowOf_trajectory_apply hY1 hq₁ (1 : ℝ)
      change mfderiv 𝓘(ℝ) I2 (TauCeti.flowOf X q.1 ∘ fun t : ℝ ↦ TauCeti.flowOf Y t p) q.2
        (1 : ℝ) = _
      rw [hchain, htrajY]
      refine commuting_vectorFields_flow_comm hX hY hcomm q.1 (TauCeti.flowOf Y q.2 p) fun τ hτ ↦ ?_
      have hτ_mem : (τ, q.2) ∈ W₀ := by
        refine ⟨?_, hq.2⟩
        rcases le_total 0 q.1 with h0q | hq0
        · rw [uIcc_of_le h0q] at hτ
          exact ⟨lt_of_lt_of_le (neg_lt_zero.mpr hr) hτ.1, lt_of_le_of_lt hτ.2 hq.1.2⟩
        · rw [uIcc_of_ge hq0] at hτ
          exact ⟨lt_of_lt_of_le hq.1.1 hτ.1, lt_of_le_of_lt hτ.2 hr⟩
      exact (hW₀_sub hτ_mem).2
    have hΦ_inj : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I2 Φ (0, 0)) := by
      have hinj_lin : LinearMap.ker (mfderiv 𝓘(ℝ, ℝ × ℝ) I2 Φ (0, 0)).toLinearMap = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) (((0 : ℝ), (0 : ℝ)))) hv
        let e0 := tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) (((0 : ℝ), (0 : ℝ)))
        let v' : ℝ × ℝ := e0 v
        have hv_split : v = v'.1 • e0.symm ((1, 0) : ℝ × ℝ) +
            v'.2 • e0.symm ((0, 1) : ℝ × ℝ) := by
          apply e0.injective
          rw [map_add, map_smul, map_smul, ContinuousLinearEquiv.apply_symm_apply,
            ContinuousLinearEquiv.apply_symm_apply]
          ext <;> simp [v']
        have h0 : mfderiv 𝓘(ℝ, ℝ × ℝ) I2 Φ (((0 : ℝ), (0 : ℝ))) v = 0 := hv
        rw [hv_split, map_add, map_smul, map_smul] at h0
        have he1 : mfderiv 𝓘(ℝ, ℝ × ℝ) I2 Φ (((0 : ℝ), (0 : ℝ))) (e0.symm ((1, 0) : ℝ × ℝ)) =
            X (Φ (0, 0)) := by
          have h10 : e0.symm ((1, 0) : ℝ × ℝ) =
              ((1, 0) : TangentSpace 𝓘(ℝ, ℝ × ℝ) (((0 : ℝ), (0 : ℝ)))) := rfl
          rw [h10]
          exact hdΦ₁ (0, 0) h00_W₀
        have he2 : mfderiv 𝓘(ℝ, ℝ × ℝ) I2 Φ (((0 : ℝ), (0 : ℝ))) (e0.symm ((0, 1) : ℝ × ℝ)) =
            Y (Φ (0, 0)) := by
          have h01 : e0.symm ((0, 1) : ℝ × ℝ) =
              ((0, 1) : TangentSpace 𝓘(ℝ, ℝ × ℝ) (((0 : ℝ), (0 : ℝ)))) := rfl
          rw [h01]
          exact hdΦ₂ (0, 0) h00_W₀
        rw [he1, he2] at h0
        have hΦ0 : Φ (0, 0) = p := by simp [Φ]
        rw [hΦ0] at h0
        have hlin := (Fintype.linearIndependent_iff.1 (hindep p)) ![v'.1, v'.2]
        have hsum : (∑ i : Fin 2, ![v'.1, v'.2] i • ![X p, Y p] i) = 0 := by
          simpa [Fin.sum_univ_two] using h0
        have hv1 := hlin hsum 0
        have hv2 := hlin hsum 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hv1 hv2
        apply e0.injective
        rw [map_zero]
        ext <;> simp [v', hv1, hv2]
      exact LinearMap.ker_eq_bot.mp hinj_lin
    have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) I2 ∞ Φ (0, 0) :=
      TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hΦ_sm hW₀_open h00_W₀
        (BoundarylessManifold.isInteriorPoint) (by simp) hΦ_inj
        (by simp [Module.finrank_prod])
    let Ψ₀ := hloc.localInverse.symm
    have h00_Ψ₀ : ((0 : ℝ), (0 : ℝ)) ∈ Ψ₀.source := hloc.localInverse_mem_target
    have hΦΨ₀ : EqOn Φ Ψ₀ Ψ₀.source := fun z hz ↦ by
      have hsrc : Ψ₀ z ∈ hloc.localInverse.source := Ψ₀.map_source hz
      have hr := hloc.localInverse_right_inv hsrc
      have hsym : hloc.localInverse (Ψ₀ z) = z := Ψ₀.left_inv hz
      exact (congrArg Φ hsym.symm).trans hr
    let Ψ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) I2 (ℝ × ℝ) U ∞ := Ψ₀.restrOpen W₀ hW₀_open
    have h00_Ψ : ((0 : ℝ), (0 : ℝ)) ∈ Ψ.source := by simpa [Ψ] using ⟨h00_Ψ₀, h00_W₀⟩
    let W : Opens (ℝ × ℝ) := ⟨Ψ.source, Ψ.open_source⟩
    let V₀ : Opens U := ⟨Ψ.target, Ψ.open_target⟩
    let V : Opens Plane := ⟨Subtype.val '' Ψ.target,
      U.isOpen.isOpenMap_subtype_val _ Ψ.open_target⟩
    have hVU : (V : Set Plane) ⊆ U := by
      rintro x ⟨y, _, rfl⟩
      exact y.2
    have hpV : p.1 ∈ V := by
      refine ⟨Φ (0, 0), ?_, by simp [Φ]⟩
      have hΨ_eq : Ψ ((0 : ℝ), (0 : ℝ)) = Ψ₀ ((0 : ℝ), (0 : ℝ)) :=
        congrFun (Ψ₀.coe_restrOpen hW₀_open) ((0 : ℝ), (0 : ℝ))
      rw [hΦΨ₀ h00_Ψ₀, ← hΨ_eq]
      exact Ψ.map_source h00_Ψ
    let ψ_base := Ψ.toDiffeomorphSourceTarget
    let eUV : V₀ ≃ₘ^∞⟮I2, I2⟯ V :=
      { toFun := fun y ↦ ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩
        invFun := fun z ↦ ⟨⟨z.1, hVU z.2⟩, by
          rcases z.2 with ⟨y, hy, hzy⟩
          have hyeq : (⟨z.1, hVU z.2⟩ : U) = y := Subtype.ext hzy.symm
          exact hyeq ▸ hy⟩
        left_inv := fun y ↦ by ext; rfl
        right_inv := fun z ↦ by ext; rfl
        contMDiff_toFun := by
          rw [← TauCeti.ContMDiff.subtypeVal_comp_iff V]
          exact (contMDiff_subtype_val (I := I2) (U := U)).comp
            (contMDiff_subtype_val (I := I2) (U := V₀))
        contMDiff_invFun := by
          rw [← TauCeti.ContMDiff.subtypeVal_comp_iff V₀, ← TauCeti.ContMDiff.subtypeVal_comp_iff U]
          exact contMDiff_subtype_val }
    let ψ : W ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), I2⟯ V := ψ_base.trans eUV
    refine ⟨W, h00_Ψ, V, hpV, hVU, ψ, ?_, fun q ↦ ?_, fun q ↦ ?_⟩
    · ext1
      have hψ_val : (ψ ⟨((0 : ℝ), (0 : ℝ)), h00_Ψ⟩).1 = (Ψ₀ ((0 : ℝ), (0 : ℝ))).1 := by
        have h1 : (ψ ⟨((0 : ℝ), (0 : ℝ)), h00_Ψ⟩).1 =
            (ψ_base ⟨((0 : ℝ), (0 : ℝ)), h00_Ψ⟩ : U).1 := rfl
        rw [h1, congrArg Subtype.val
          (Ψ.toDiffeomorphSourceTarget_apply_coe ⟨((0 : ℝ), (0 : ℝ)), h00_Ψ⟩),
          congrFun (Ψ₀.coe_restrOpen hW₀_open) ((0 : ℝ), (0 : ℝ))]
      rw [hψ_val, ← congrArg Subtype.val (hΦΨ₀ h00_Ψ₀)]
      simp [Φ]
    · have hq_mem : q.1 ∈ Ψ₀.source ∩ W₀ := Ψ₀.restrOpen_source hW₀_open ▸ q.2
      have hqW₀ : q.1 ∈ W₀ := hq_mem.2
      have hψ_val (z : W) : (ψ z).1 = (Ψ₀ z.1).1 := by
        have h1 : (ψ z).1 = (ψ_base z : U).1 := rfl
        rw [h1, congrArg Subtype.val (Ψ.toDiffeomorphSourceTarget_apply_coe z),
          congrFun (Ψ₀.coe_restrOpen hW₀_open) z.1]
      have heq_sub : (Subtype.val ∘ (ψ : W → V)) =
          (Subtype.val ∘ Φ) ∘ (Subtype.val : W → ℝ × ℝ) := by
        funext z
        have hz : z.1 ∈ Ψ₀.source ∩ W₀ := Ψ₀.restrOpen_source hW₀_open ▸ z.2
        rw [Function.comp_apply, Function.comp_apply, hψ_val z]
        exact congrArg Subtype.val (hΦΨ₀ hz.1).symm
      have hψ_val_eq : (⟨(ψ q).1, hVU (ψ q).2⟩ : U) = Φ q.1 := by
        ext1
        rw [hψ_val q]
        exact congrArg Subtype.val (hΦΨ₀ hq_mem.1).symm
      rw [hψ_val_eq, heq_sub]
      have h1 := TauCeti.Manifold.mfderiv_comp_subtype_val_apply (J := 𝓘(ℝ, ℝ × ℝ)) (I := I2)
        (f := Subtype.val ∘ Φ) (x := q) ((1, 0) : ℝ × ℝ)
      have h2 := TauCeti.Manifold.mfderiv_subtype_val_comp_apply (I := I2) (J := 𝓘(ℝ, ℝ × ℝ))
        (f := Φ) (x := q.1) ((1, 0) : ℝ × ℝ)
      rw [h1, h2, hdΦ₁ q.1 hqW₀]
      rfl
    · have hq_mem : q.1 ∈ Ψ₀.source ∩ W₀ := Ψ₀.restrOpen_source hW₀_open ▸ q.2
      have hqW₀ : q.1 ∈ W₀ := hq_mem.2
      have hψ_val (z : W) : (ψ z).1 = (Ψ₀ z.1).1 := by
        have h1 : (ψ z).1 = (ψ_base z : U).1 := rfl
        rw [h1, congrArg Subtype.val (Ψ.toDiffeomorphSourceTarget_apply_coe z),
          congrFun (Ψ₀.coe_restrOpen hW₀_open) z.1]
      have heq_sub : (Subtype.val ∘ (ψ : W → V)) =
          (Subtype.val ∘ Φ) ∘ (Subtype.val : W → ℝ × ℝ) := by
        funext z
        have hz : z.1 ∈ Ψ₀.source ∩ W₀ := Ψ₀.restrOpen_source hW₀_open ▸ z.2
        rw [Function.comp_apply, Function.comp_apply, hψ_val z]
        exact congrArg Subtype.val (hΦΨ₀ hz.1).symm
      have hψ_val_eq : (⟨(ψ q).1, hVU (ψ q).2⟩ : U) = Φ q.1 := by
        ext1
        rw [hψ_val q]
        exact congrArg Subtype.val (hΦΨ₀ hq_mem.1).symm
      rw [hψ_val_eq, heq_sub]
      have h1 := TauCeti.Manifold.mfderiv_comp_subtype_val_apply (J := 𝓘(ℝ, ℝ × ℝ)) (I := I2)
        (f := Subtype.val ∘ Φ) (x := q) ((0, 1) : ℝ × ℝ)
      have h2 := TauCeti.Manifold.mfderiv_subtype_val_comp_apply (I := I2) (J := 𝓘(ℝ, ℝ × ℝ))
        (f := Φ) (x := q.1) ((0, 1) : ℝ × ℝ)
      rw [h1, h2, hdΦ₂ q.1 hqW₀]
      rfl
  · intro hflow p
    obtain ⟨W, hW0, V, hpV, hVU, ψ, hψ0, hψX, hψY⟩ := hflow p
    let _ : IsManifold I2 ∞ (U : Type _) := IsManifold.of_le (n := ∞) le_rfl
    let ι : V → U := fun z ↦ ⟨z.1, hVU z.2⟩
    have hι_sm : ContMDiff I2 I2 ∞ ι := by
      rw [← TauCeti.ContMDiff.subtypeVal_comp_iff U]
      exact contMDiff_subtype_val
    let ψ' : W → U := ι ∘ ψ
    have hψ'_sm : ContMDiff 𝓘(ℝ, ℝ × ℝ) I2 ∞ ψ' := hι_sm.comp ψ.contMDiff
    let q₀ : W := ⟨(0, 0), hW0⟩
    have hψ'0 : ψ' q₀ = p := by
      ext1
      exact congrArg (fun z : V ↦ z.1) hψ0
    have hψ'_eq_X (q : W) : mfderiv 𝓘(ℝ, ℝ × ℝ) I2 ψ' q ((1, 0) : ℝ × ℝ) = X (ψ' q) := by
      have h1 := hψX q
      have hchain : mfderiv 𝓘(ℝ, ℝ × ℝ) I2 (Subtype.val ∘ (ψ : W → V)) q ((1, 0) : ℝ × ℝ) =
          tangentSpaceCastModel I2 (ψ' q) (mfderiv 𝓘(ℝ, ℝ × ℝ) I2 ψ' q ((1, 0) : ℝ × ℝ)) := by
        have hcomp : Subtype.val ∘ (ψ : W → V) = Subtype.val ∘ ψ' := rfl
        have h := TauCeti.Manifold.mfderiv_subtype_val_comp_apply (I := I2) (J := 𝓘(ℝ, ℝ × ℝ))
          (f := ψ') (x := q) ((1, 0) : ℝ × ℝ)
        rw [hcomp]
        exact h.trans rfl
      rw [hchain] at h1
      exact (tangentSpaceCastModel I2 (ψ' q)).injective h1
    have hψ'_eq_Y (q : W) : mfderiv 𝓘(ℝ, ℝ × ℝ) I2 ψ' q ((0, 1) : ℝ × ℝ) = Y (ψ' q) := by
      have h1 := hψY q
      have hchain : mfderiv 𝓘(ℝ, ℝ × ℝ) I2 (Subtype.val ∘ (ψ : W → V)) q ((0, 1) : ℝ × ℝ) =
          tangentSpaceCastModel I2 (ψ' q) (mfderiv 𝓘(ℝ, ℝ × ℝ) I2 ψ' q ((0, 1) : ℝ × ℝ)) := by
        have hcomp : Subtype.val ∘ (ψ : W → V) = Subtype.val ∘ ψ' := rfl
        have h := TauCeti.Manifold.mfderiv_subtype_val_comp_apply (I := I2) (J := 𝓘(ℝ, ℝ × ℝ))
          (f := ψ') (x := q) ((0, 1) : ℝ × ℝ)
        rw [hcomp]
        exact h.trans rfl
      rw [hchain] at h1
      exact (tangentSpaceCastModel I2 (ψ' q)).injective h1
    have hψ'_inv_all (q : W) : (mfderiv 𝓘(ℝ, ℝ × ℝ) I2 ψ' q).IsInvertible := by
      have hι_inv_q : (mfderiv I2 I2 ι (ψ q)).IsInvertible := by
        have hcomp := mfderiv_comp (ψ q)
          ((contMDiff_subtype_val (I := I2) (U := U)).mdifferentiableAt one_ne_zero)
          (hι_sm.mdifferentiable (by simp) (ψ q))
        have hsub : (Subtype.val : U → Plane) ∘ ι = Subtype.val := rfl
        rw [hsub, TauCeti.Manifold.mfderiv_subtype_val,
          TauCeti.Manifold.mfderiv_subtype_val] at hcomp
        let eV := TauCeti.Manifold.tangentSpaceOpenEquiv (I := I2) (ψ q)
        let eU := TauCeti.Manifold.tangentSpaceOpenEquiv (I := I2) (ι (ψ q))
        refine ⟨eV.trans eU.symm, ?_⟩
        ext v
        have h := DFunLike.congr_fun hcomp v
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.coe_coe] at h
        change (eU.symm (eV v) : TangentSpace I2 (ι (ψ q))) = mfderiv I2 I2 ι (ψ q) v
        exact eU.symm_apply_eq.mpr h
      have hcomp := mfderiv_comp q (hι_sm.mdifferentiable (by simp) (ψ q))
        (ψ.mdifferentiable (by simp) q)
      rw [show ψ' = ι ∘ ψ from rfl, hcomp]
      exact hι_inv_q.comp (ψ.isInvertible_mfderiv (by simp))
    let e₁ : Π q : W, TangentSpace 𝓘(ℝ, ℝ × ℝ) q := fun _ ↦ ((1, 0) : ℝ × ℝ)
    let e₂ : Π q : W, TangentSpace 𝓘(ℝ, ℝ × ℝ) q := fun _ ↦ ((0, 1) : ℝ × ℝ)
    have hpX : VectorField.mpullback 𝓘(ℝ, ℝ × ℝ) I2 ψ' X = e₁ := by
      funext q
      rw [VectorField.mpullback_apply]
      exact ((hψ'_inv_all q).inverse_apply_eq).2 (hψ'_eq_X q).symm
    have hpY : VectorField.mpullback 𝓘(ℝ, ℝ × ℝ) I2 ψ' Y = e₂ := by
      funext q
      rw [VectorField.mpullback_apply]
      exact ((hψ'_inv_all q).inverse_apply_eq).2 (hψ'_eq_Y q).symm
    have hpb := mpullback_mlieBracket (I := 𝓘(ℝ, ℝ × ℝ)) (I' := I2) (f := ψ')
      (V := X) (W := Y) (n := ∞) (hX.mdifferentiable (by simp) (ψ' q₀))
      (hY.mdifferentiable (by simp) (ψ' q₀)) (hψ'_sm q₀) (by simp)
    rw [hpX, hpY] at hpb
    have he_comm : mlieBracket 𝓘(ℝ, ℝ × ℝ) e₁ e₂ q₀ = 0 := by
      let c₁ : Π y : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) y := fun _ ↦ ((1, 0) : ℝ × ℝ)
      let c₂ : Π y : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) y := fun _ ↦ ((0, 1) : ℝ × ℝ)
      have hc₁ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent
          (fun y : ℝ × ℝ ↦ (c₁ y : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) q₀.1 :=
        ((contMDiff_vectorSpace_iff_contDiff (E := ℝ × ℝ) (n := (1 : ℕ∞ω)) (V := c₁)).2
          contDiff_const q₀.1).mdifferentiableAt one_ne_zero
      have hc₂ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent
          (fun y : ℝ × ℝ ↦ (c₂ y : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) q₀.1 :=
        ((contMDiff_vectorSpace_iff_contDiff (E := ℝ × ℝ) (n := (1 : ℕ∞ω)) (V := c₂)).2
          contDiff_const q₀.1).mdifferentiableAt one_ne_zero
      have hpb_W := mpullback_mlieBracket (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ))
        (f := (Subtype.val : W → ℝ × ℝ)) (V := c₁) (W := c₂) (n := (2 : ℕ∞ω))
        hc₁ hc₂ ((contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × ℝ)) (U := W) (n := (2 : ℕ∞ω))).contMDiffAt)
        (by simp)
      have hc0 : mlieBracket 𝓘(ℝ, ℝ × ℝ) c₁ c₂ q₀.1 = 0 :=
        mlieBracket_const_model_space (𝕜 := ℝ) (F := ℝ × ℝ) (1, 0) (0, 1) q₀.1
      have hpb0 : mpullback 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Subtype.val : W → ℝ × ℝ)
          (mlieBracket 𝓘(ℝ, ℝ × ℝ) c₁ c₂) q₀ = 0 := by
        rw [mpullback_apply, hc0, map_zero]
      have hp1 : mpullback 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Subtype.val : W → ℝ × ℝ) c₁ = e₁ := by
        funext q
        rw [mpullback_apply]
        have hinv : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Subtype.val : W → ℝ × ℝ) q).IsInvertible := by
          rw [TauCeti.Manifold.mfderiv_subtype_val]
          exact ContinuousLinearMap.isInvertible_equiv
        refine hinv.inverse_apply_eq.2 ?_
        rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
          TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
      have hp2 : mpullback 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Subtype.val : W → ℝ × ℝ) c₂ = e₂ := by
        funext q
        rw [mpullback_apply]
        have hinv : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Subtype.val : W → ℝ × ℝ) q).IsInvertible := by
          rw [TauCeti.Manifold.mfderiv_subtype_val]
          exact ContinuousLinearMap.isInvertible_equiv
        refine hinv.inverse_apply_eq.2 ?_
        rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
          TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
      rw [hpb0, hp1, hp2] at hpb_W
      exact hpb_W.symm
    rw [he_comm] at hpb
    have hpb0 := hpb.symm
    rw [mpullback_apply] at hpb0
    obtain ⟨L, hL⟩ := hψ'_inv_all q₀
    have hinv_eq : (mfderiv 𝓘(ℝ, ℝ × ℝ) I2 ψ' q₀).inverse = (L.symm : _ →L[ℝ] _) := by
      rw [← hL, ContinuousLinearMap.inverse_equiv]
    rw [hinv_eq] at hpb0
    have hpb0' : L.symm (mlieBracket I2 X Y (ψ' q₀)) = L.symm 0 := by
      change (L.symm : _ →L[ℝ] _) (mlieBracket I2 X Y (ψ' q₀)) = L.symm 0
      rw [← hpb0, map_zero]
    rw [← hψ'0]
    exact L.symm.injective hpb0'

/-- Rectangular flow-box parametrization for two smooth commuting pointwise linearly independent
vector fields `X` and `Y` on `U ⊆ ℝ²`: around every `p ∈ U` there exist `ε₁, ε₂ > 0` and a
smooth map `Γ : ℝ → ℝ → U` on `(-ε₁, ε₁) × (-ε₂, ε₂)` with `Γ 0 0 = p`, `∂_s Γ(s, t) = X(Γ(s, t))`,
and `∂_t Γ(s, t) = Y(Γ(s, t))`. -/
theorem exists_flowBox_rect {U : Opens Plane}
    {X Y : Π p : U, TangentSpace I2 p}
    (hX : ContMDiff I2 I2.tangent ∞ (fun p : U ↦ (X p : TangentBundle I2 U)))
    (hY : ContMDiff I2 I2.tangent ∞ (fun p : U ↦ (Y p : TangentBundle I2 U)))
    (hindep : IsPointwiseIndep X Y)
    (hcomm : ∀ p : U, mlieBracket I2 X Y p = 0) (p : U) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∃ ε₂ : ℝ, 0 < ε₂ ∧ ∃ Γ : ℝ → ℝ → U,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I2 ∞ (fun z : ℝ × ℝ ↦ Γ z.1 z.2)
        (Ioo (-ε₁) ε₁ ×ˢ Ioo (-ε₂) ε₂) ∧
      Γ 0 0 = p ∧
      ∀ s ∈ Ioo (-ε₁) ε₁, ∀ t ∈ Ioo (-ε₂) ε₂,
        TauCeti.Manifold.curveVelocity I2 (fun s' ↦ Γ s' t) s = X (Γ s t) ∧
        TauCeti.Manifold.curveVelocity I2 (fun t' ↦ Γ s t') t = Y (Γ s t) := by
  obtain ⟨W, hW0, V, hpV, hVU, ψ, hψ0, hψX, hψY⟩ :=
    (commuting_vectorFields_iff_exists_flowBox hX hY hindep).1 hcomm p
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.1 W.isOpen (0, 0) hW0
  let ε : ℝ := r / 2
  have hε : 0 < ε := half_pos hr
  have hrect_sub : Ioo (-ε) ε ×ˢ Ioo (-ε) ε ⊆ W := by
    intro q hq
    apply hr_sub
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor <;>
    · rw [Real.dist_eq, sub_zero, abs_lt]
      have hle : ε < r := half_lt_self hr
      have h1 : -r < -ε := neg_lt_neg hle
      exact ⟨lt_trans h1 (by first | exact hq.1.1 | exact hq.2.1),
        lt_trans (by first | exact hq.1.2 | exact hq.2.2) hle⟩
  classical
  let ι : V → U := fun z ↦ ⟨z.1, hVU z.2⟩
  have hι_sm : ContMDiff I2 I2 ∞ ι := by
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff U]
    exact contMDiff_subtype_val
  let ψ' : W → U := ι ∘ ψ
  have hψ'_sm : ContMDiff 𝓘(ℝ, ℝ × ℝ) I2 ∞ ψ' := hι_sm.comp ψ.contMDiff
  let Γ : ℝ → ℝ → U := fun s t ↦
    if h : (s, t) ∈ (W : Set (ℝ × ℝ)) then ψ' ⟨(s, t), h⟩ else p
  have hΓ_eq (s t : ℝ) (h : (s, t) ∈ (W : Set (ℝ × ℝ))) :
      Γ s t = ψ' ⟨(s, t), h⟩ := dite_eq_left h
  have hΓ_sm_on : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I2 ∞ (fun z : ℝ × ℝ ↦ Γ z.1 z.2)
      (Ioo (-ε) ε ×ˢ Ioo (-ε) ε) := by
    intro q hq
    have hqW : q ∈ (W : Set (ℝ × ℝ)) := hrect_sub hq
    let g : ℝ × ℝ → W := fun z ↦ if hz : z ∈ (W : Set (ℝ × ℝ)) then ⟨z, hz⟩ else ⟨q, hqW⟩
    have hg_eq : g q = ⟨q, hqW⟩ := dite_eq_left hqW
    have hg_sm : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ g q := by
      rw [← TauCeti.ContMDiffAt.subtypeVal_comp_iff W]
      have hev_g : (Subtype.val ∘ g) =ᶠ[𝓝 q] id := by
        filter_upwards [W.isOpen.mem_nhds hqW] with z (hz : z ∈ (W : Set (ℝ × ℝ)))
        exact congrArg Subtype.val (dite_eq_left hz)
      exact contMDiffAt_id.congr_of_eventuallyEq hev_g
    have hcomp : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I2 ∞ (ψ' ∘ g) q :=
      (hg_eq ▸ (hψ'_sm ⟨q, hqW⟩)).comp q hg_sm
    have hev_comp : (fun z : ℝ × ℝ ↦ Γ z.1 z.2) =ᶠ[𝓝 q] (ψ' ∘ g) := by
      filter_upwards [W.isOpen.mem_nhds hqW] with z (hz : z ∈ (W : Set (ℝ × ℝ)))
      have hz1 : g z = ⟨z, hz⟩ := dite_eq_left hz
      exact (dite_eq_left hz).trans (congrArg ψ' hz1.symm)
    exact (hcomp.congr_of_eventuallyEq hev_comp).contMDiffWithinAt
  refine ⟨ε, hε, ε, hε, Γ, hΓ_sm_on, ?_, fun s hs t ht ↦ ?_⟩
  · rw [hΓ_eq 0 0 hW0]
    ext1
    exact congrArg (fun z : V ↦ z.1) hψ0
  · have hstW : (s, t) ∈ (W : Set (ℝ × ℝ)) := hrect_sub ⟨hs, ht⟩
    have hrect_open : IsOpen (Ioo (-ε) ε ×ˢ Ioo (-ε) ε) :=
      isOpen_Ioo.prod isOpen_Ioo
    have hsm_st : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I2 ∞ (fun z : ℝ × ℝ ↦ Γ z.1 z.2) (s, t) :=
      hΓ_sm_on.contMDiffAt (hrect_open.mem_nhds ⟨hs, ht⟩)
    have hΓ_ev : (fun z : ℝ × ℝ ↦ Γ z.1 z.2) ∘ (Subtype.val : W → ℝ × ℝ) = ψ' := by
      funext q
      exact hΓ_eq q.1.1 q.1.2 q.2
    have hderiv_at_st : ∀ (v : ℝ × ℝ),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I2 (fun z : ℝ × ℝ ↦ Γ z.1 z.2) (s, t) v =
          mfderiv 𝓘(ℝ, ℝ × ℝ) I2 ψ' ⟨(s, t), hstW⟩ v := by
      intro v
      have h := TauCeti.Manifold.mfderiv_comp_subtype_val_apply
        (J := 𝓘(ℝ, ℝ × ℝ)) (I := I2) (f := fun z : ℝ × ℝ ↦ Γ z.1 z.2)
        (x := (⟨(s, t), hstW⟩ : W)) v
      rw [hΓ_ev] at h
      exact h.symm
    have hψ'X : mfderiv 𝓘(ℝ, ℝ × ℝ) I2 ψ' ⟨(s, t), hstW⟩ ((1, 0) : ℝ × ℝ) =
        X (Γ s t) := by
      have h1 := hψX ⟨(s, t), hstW⟩
      have hchain : mfderiv 𝓘(ℝ, ℝ × ℝ) I2 (Subtype.val ∘ (ψ : W → V)) ⟨(s, t), hstW⟩
          ((1, 0) : ℝ × ℝ) =
          tangentSpaceCastModel I2 (ψ' ⟨(s, t), hstW⟩)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I2 ψ' ⟨(s, t), hstW⟩ ((1, 0) : ℝ × ℝ)) := by
        have hcomp : Subtype.val ∘ (ψ : W → V) = Subtype.val ∘ ψ' := rfl
        have h := TauCeti.Manifold.mfderiv_subtype_val_comp_apply (I := I2) (J := 𝓘(ℝ, ℝ × ℝ))
          (f := ψ') (x := (⟨(s, t), hstW⟩ : W)) ((1, 0) : ℝ × ℝ)
        rw [hcomp]
        exact h.trans rfl
      rw [hchain] at h1
      have hinj := (tangentSpaceCastModel I2 (ψ' ⟨(s, t), hstW⟩)).injective h1
      have hΓst : Γ s t = ψ' ⟨(s, t), hstW⟩ := hΓ_eq s t hstW
      rw [hΓst]
      exact hinj
    have hψ'Y : mfderiv 𝓘(ℝ, ℝ × ℝ) I2 ψ' ⟨(s, t), hstW⟩ ((0, 1) : ℝ × ℝ) =
        Y (Γ s t) := by
      have h1 := hψY ⟨(s, t), hstW⟩
      have hchain : mfderiv 𝓘(ℝ, ℝ × ℝ) I2 (Subtype.val ∘ (ψ : W → V)) ⟨(s, t), hstW⟩
          ((0, 1) : ℝ × ℝ) =
          tangentSpaceCastModel I2 (ψ' ⟨(s, t), hstW⟩)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I2 ψ' ⟨(s, t), hstW⟩ ((0, 1) : ℝ × ℝ)) := by
        have hcomp : Subtype.val ∘ (ψ : W → V) = Subtype.val ∘ ψ' := rfl
        have h := TauCeti.Manifold.mfderiv_subtype_val_comp_apply (I := I2) (J := 𝓘(ℝ, ℝ × ℝ))
          (f := ψ') (x := (⟨(s, t), hstW⟩ : W)) ((0, 1) : ℝ × ℝ)
        rw [hcomp]
        exact h.trans rfl
      rw [hchain] at h1
      have hinj := (tangentSpaceCastModel I2 (ψ' ⟨(s, t), hstW⟩)).injective h1
      have hΓst : Γ s t = ψ' ⟨(s, t), hstW⟩ := hΓ_eq s t hstW
      rw [hΓst]
      exact hinj
    constructor
    · rw [TauCeti.Manifold.curveVelocity_eq_mfderiv_fst (hsm_st.mdifferentiableAt (by simp)),
        hderiv_at_st ((1, 0) : ℝ × ℝ)]
      exact hψ'X
    · rw [TauCeti.Manifold.curveVelocity_eq_mfderiv_snd (hsm_st.mdifferentiableAt (by simp)),
        hderiv_at_st ((0, 1) : ℝ × ℝ)]
      exact hψ'Y

end Papers.arxiv_2312_04489
