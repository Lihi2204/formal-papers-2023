module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Ichiki, "Non-density of C0-Stable
   Mappings on Non-compact Manifolds", arXiv:2301.01553, https://arxiv.org/abs/2301.01553, DOI:
   https://doi.org/10.1093/imrn/rnad288. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.WhitneyTopology.Basic
public import PaperLib.Geometry.Manifold.WhitneyTopology.CriticalPoint
public import Papers.arxiv_2301_01553.CriticalPointLemma
public import Papers.arxiv_2301_01553.ExhaustionFamily

import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Open Neighborhood $\mathscr{U}$ and Critical-Point Density (Step 2)

This module formalizes Step 2 of the proof of Theorem 2.2 in Shunsuke
Ichiki, *"Non-density of $C^0$-stable mappings on non-compact manifolds"* (`arXiv:2301.01553v1`),
building the $2$-jet open neighborhood $\mathscr{U} \subseteq C^\infty(N, P)$ (`openU`) of $f$
and proving Lemma 3.1 (`lemma_3_1`).

## Main declarations

- `Papers.«arxiv-2301.01553».ExhaustionBumpFamily.delta`,
  `Papers.«arxiv-2301.01553».ExhaustionBumpFamily.delta_def`,
  `Papers.«arxiv-2301.01553».ExhaustionBumpFamily.delta_pos`,
  `Papers.«arxiv-2301.01553».ExhaustionBumpFamily.continuous_delta`,
  `Papers.«arxiv-2301.01553».ExhaustionBumpFamily.delta_lt_inv_R`.
- `Papers.«arxiv-2301.01553».ExhaustionBumpFamily.chartJetOpen`,
  `Papers.«arxiv-2301.01553».ExhaustionBumpFamily.isOpen_chartJetOpen`,
  `Papers.«arxiv-2301.01553».ExhaustionBumpFamily.mem_chartJetOpen_jetExt_iff`,
  `Papers.«arxiv-2301.01553».ExhaustionBumpFamily.openO`,
  `Papers.«arxiv-2301.01553».ExhaustionBumpFamily.openO_def`,
  `Papers.«arxiv-2301.01553».ExhaustionBumpFamily.isOpen_openO`,
  `Papers.«arxiv-2301.01553».ExhaustionBumpFamily.openU`,
  `Papers.«arxiv-2301.01553».ExhaustionBumpFamily.openU_def`,
  `Papers.«arxiv-2301.01553».ExhaustionBumpFamily.isOpen_openU`,
  `Papers.«arxiv-2301.01553».ExhaustionBumpFamily.f_mem_openU`,
  `Papers.«arxiv-2301.01553».ExhaustionBumpFamily.nonempty_openU`,
  `Papers.«arxiv-2301.01553».ExhaustionBumpFamily.mapsTo_V_of_mem_openU`,
  `Papers.«arxiv-2301.01553».ExhaustionBumpFamily.mem_chartJetOpen_of_mem_openU_of_mem_closure_U'`,
  `Papers.«arxiv-2301.01553».ExhaustionBumpFamily.lemma_3_1`.

## Source correspondence

- `main.tex`:
  - Section 3, STEP 2 ($O_\alpha$, $\mathscr{U}$, Lemma 3.1):
    `ExhaustionBumpFamily.chartJetOpen`, `ExhaustionBumpFamily.openO`,
    `ExhaustionBumpFamily.openU`, `ExhaustionBumpFamily.lemma_3_1`.
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2301_01553

namespace ExhaustionBumpFamily

/-! ### Affine chain-rule and chart-conversion helpers -/

section ChainRuleHelpers

private theorem fderiv_comp_affine_apply
    {E₀ E F : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Θ : F → ℝ} {G : E → F} {z₀ : E} (L : E₀ →L[ℝ] E) {x₀ : E₀}
    (hG : DifferentiableAt ℝ G (z₀ + L x₀))
    (hΘ : DifferentiableAt ℝ Θ (G (z₀ + L x₀))) :
    fderiv ℝ (fun x ↦ Θ (G (z₀ + L x))) x₀ =
      (fderiv ℝ Θ (G (z₀ + L x₀))).comp ((fderiv ℝ G (z₀ + L x₀)).comp L) := by
  have haff : HasFDerivAt (fun x : E₀ ↦ z₀ + L x) L x₀ := L.hasFDerivAt.const_add z₀
  have hG' : HasFDerivAt (fun x : E₀ ↦ G (z₀ + L x)) ((fderiv ℝ G (z₀ + L x₀)).comp L) x₀ :=
    hG.hasFDerivAt.comp x₀ haff
  exact (hΘ.hasFDerivAt.comp x₀ hG').fderiv

private theorem fderiv_fderiv_comp_affine_apply
    {E₀ E F : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Θ : F → ℝ} {G : E → F} {z₀ : E} (L : E₀ →L[ℝ] E) {x₀ : E₀}
    (hG : ContDiffAt ℝ 2 G (z₀ + L x₀))
    (hΘ : ContDiffAt ℝ 2 Θ (G (z₀ + L x₀))) (v₁ v₂ : E₀) :
    fderiv ℝ (fderiv ℝ (fun x ↦ Θ (G (z₀ + L x)))) x₀ v₁ v₂ =
      fderiv ℝ (fderiv ℝ Θ) (G (z₀ + L x₀))
        (fderiv ℝ G (z₀ + L x₀) (L v₁)) (fderiv ℝ G (z₀ + L x₀) (L v₂)) +
      fderiv ℝ Θ (G (z₀ + L x₀))
        (fderiv ℝ (fderiv ℝ G) (z₀ + L x₀) (L v₁) (L v₂)) := by
  let aff : E₀ → E := fun x ↦ z₀ + L x
  have haff_cd : ContDiff ℝ 2 aff := contDiff_const.add L.contDiff
  have haff_has : ∀ x, HasFDerivAt aff L x := fun x ↦ L.hasFDerivAt.const_add z₀
  have hG_ev : ∀ᶠ z in 𝓝 (aff x₀), ContDiffAt ℝ 2 G z := hG.eventually (by simp)
  have hΘ_ev : ∀ᶠ w in 𝓝 (G (aff x₀)), ContDiffAt ℝ 2 Θ w := hΘ.eventually (by simp)
  have hG_cont : ContinuousAt G (aff x₀) := (hG.differentiableAt two_ne_zero).continuousAt
  have haff_cont : ContinuousAt aff x₀ := haff_cd.continuous.continuousAt
  have hev_eq : (fun x ↦ fderiv ℝ (fun y ↦ Θ (G (aff y))) x v₂) =ᶠ[𝓝 x₀]
      (fun x ↦ fderiv ℝ Θ (G (aff x)) (fderiv ℝ G (aff x) (L v₂))) := by
    filter_upwards [haff_cont.eventually hG_ev,
      (hG_cont.comp haff_cont).eventually hΘ_ev] with x hxG hxΘ
    rw [fderiv_comp_affine_apply L (hxG.differentiableAt two_ne_zero)
      (hxΘ.differentiableAt two_ne_zero)]
    rfl
  have hcomp_c2 : ContDiffAt ℝ 2 (fun y ↦ Θ (G (aff y))) x₀ :=
    hΘ.comp x₀ (hG.comp x₀ haff_cd.contDiffAt)
  have hd_outer : HasFDerivAt (fun y ↦ fderiv ℝ (fun z ↦ Θ (G (aff z))) y v₂)
      ((fderiv ℝ (fderiv ℝ (fun z ↦ Θ (G (aff z)))) x₀).flip v₂) x₀ := by
    have h1 := (hcomp_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact (ContinuousLinearMap.apply ℝ ℝ v₂).hasFDerivAt.comp x₀ h1.hasFDerivAt
  have hd_A : HasFDerivAt (fun x ↦ fderiv ℝ Θ (G (aff x)))
      ((fderiv ℝ (fderiv ℝ Θ) (G (aff x₀))).comp ((fderiv ℝ G (aff x₀)).comp L)) x₀ := by
    have h1 := (hΘ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact h1.hasFDerivAt.comp x₀ ((hG.differentiableAt two_ne_zero).hasFDerivAt.comp x₀
      (haff_has x₀))
  have hd_u : HasFDerivAt (fun x ↦ fderiv ℝ G (aff x) (L v₂))
      ((ContinuousLinearMap.apply ℝ F (L v₂)).comp
        ((fderiv ℝ (fderiv ℝ G) (aff x₀)).comp L)) x₀ := by
    have h1 := (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact (ContinuousLinearMap.apply ℝ F (L v₂)).hasFDerivAt.comp x₀
      (h1.hasFDerivAt.comp x₀ (haff_has x₀))
  have hd_prod := hd_A.clm_apply hd_u
  have huniq := DFunLike.congr_fun ((hd_outer.congr_of_eventuallyEq hev_eq.symm).unique hd_prod) v₁
  simpa only [ContinuousLinearMap.flip_apply, add_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.apply_apply,
    add_comm] using huniq

private noncomputable def coordLinearEquiv
    (E₁ : Type*) [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E₁)) ≃L[ℝ] E₁ :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

private noncomputable def opensDiffeomorphToChart
    {E₁ H₁ M₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) [I₁.Boundaryless]
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    (W : TopologicalSpace.Opens M₁)
    (χ : W ≃ₘ^∞⟮I₁, 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E₁)))⟯
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E₁))) :
    OpenPartialHomeomorph M₁ H₁ := by
  classical
  let eL := coordLinearEquiv E₁
  exact
    { toFun := fun q ↦
        if hq : q ∈ W then I₁.symm (eL (χ ⟨q, hq⟩)) else I₁.symm 0
      invFun := fun h ↦ (χ.symm (eL.symm (I₁ h))).1
      source := (W : Set M₁)
      target := Set.univ
      map_source' := fun _ _ ↦ Set.mem_univ _
      map_target' := fun h _ ↦ (χ.symm (eL.symm (I₁ h))).2
      left_inv' := fun q hq ↦ by
        split_ifs with h
        · rw [I₁.right_inv (by simp [I₁.range_eq_univ]), eL.symm_apply_apply, χ.symm_apply_apply]
        · exact absurd hq h
      right_inv' := fun h _ ↦ by
        have hmem : (χ.symm (eL.symm (I₁ h))).1 ∈ W := (χ.symm _).2
        simp only [dite_eq_left hmem, Subtype.coe_eta, χ.apply_symm_apply, eL.apply_symm_apply]
        exact I₁.left_inv h
      open_source := W.isOpen
      open_target := isOpen_univ
      continuousOn_toFun := by
        have hc : Continuous (fun q : W ↦ I₁.symm (eL (χ q))) :=
          I₁.continuous_symm.comp (eL.continuous.comp χ.continuous)
        rw [continuousOn_iff_continuous_domRestrict]
        refine hc.congr fun ⟨q, hq⟩ ↦ ?_
        change I₁.symm (eL (χ ⟨q, hq⟩)) =
          if hq' : q ∈ W then I₁.symm (eL (χ ⟨q, hq'⟩)) else I₁.symm 0
        rw [dite_eq_left hq]
      continuousOn_invFun :=
        (continuous_subtype_val.comp
          (χ.symm.continuous.comp (eL.symm.continuous.comp I₁.continuous))).continuousOn }

private lemma opensDiffeomorphToChart_extend
    {E₁ H₁ M₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) [I₁.Boundaryless]
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    (W : TopologicalSpace.Opens M₁)
    (χ : W ≃ₘ^∞⟮I₁, 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E₁)))⟯
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E₁)))
    {q : M₁} (hq : q ∈ W) :
    (opensDiffeomorphToChart I₁ W χ).extend I₁ q = coordLinearEquiv E₁ (χ ⟨q, hq⟩) := by
  classical
  change I₁ (if hq' : q ∈ W then I₁.symm (coordLinearEquiv E₁ (χ ⟨q, hq'⟩)) else I₁.symm 0) = _
  rw [dite_eq_left hq, I₁.right_inv (by simp [I₁.range_eq_univ])]

private lemma opensDiffeomorphToChart_extend_symm
    {E₁ H₁ M₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) [I₁.Boundaryless]
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    (W : TopologicalSpace.Opens M₁)
    (χ : W ≃ₘ^∞⟮I₁, 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E₁)))⟯
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E₁)))
    (z : E₁) :
    ((opensDiffeomorphToChart I₁ W χ).extend I₁).symm z =
      (χ.symm ((coordLinearEquiv E₁).symm z)).1 := by
  change (χ.symm ((coordLinearEquiv E₁).symm (I₁ (I₁.symm z)))).1 = _
  rw [I₁.right_inv (by simp [I₁.range_eq_univ])]

private lemma opensDiffeomorphToChart_mem_maximalAtlas
    {E₁ H₁ M₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) [I₁.Boundaryless]
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
    (W : TopologicalSpace.Opens M₁)
    (χ : W ≃ₘ^∞⟮I₁, 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E₁)))⟯
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E₁))) :
    opensDiffeomorphToChart I₁ W χ ∈ IsManifold.maximalAtlas I₁ ∞ M₁ := by
  classical
  let e := opensDiffeomorphToChart I₁ W χ
  let eL := coordLinearEquiv E₁
  refine e.mem_maximalAtlas_of_contMDiffOn ?_ ?_
  · intro q hq
    have hqW : q ∈ W := hq
    let gW : W → H₁ := fun y ↦ I₁.symm (eL (χ y))
    have hchart : ContMDiffAt I₁ I₁ ∞ gW ⟨q, hqW⟩ := by
      have hsub : ContMDiffAt I₁ 𝓘(ℝ, E₁) ∞ (fun y : W ↦ eL (χ y)) ⟨q, hqW⟩ :=
        (eL.contDiff.contMDiff.comp χ.contMDiff) ⟨q, hqW⟩
      have hsymm : ContMDiffWithinAt 𝓘(ℝ, E₁) I₁ ∞ I₁.symm (Set.range I₁) (eL (χ ⟨q, hqW⟩)) :=
        I₁.contMDiffOn_symm _ (by simp [I₁.range_eq_univ])
      rw [I₁.range_eq_univ, contMDiffWithinAt_univ] at hsymm
      exact hsymm.comp (⟨q, hqW⟩ : W) hsub
    let pick : M₁ → W := fun y ↦ if hy : y ∈ W then ⟨y, hy⟩ else ⟨q, hqW⟩
    have hpick_eq : pick q = ⟨q, hqW⟩ := dite_eq_left hqW
    have hchart_pick : ContMDiffAt I₁ I₁ ∞ (Subtype.val ∘ pick) q :=
      contMDiffAt_id.congr_of_eventuallyEq
        (by
          filter_upwards [W.isOpen.mem_nhds hqW] with y hy
          dsimp only [Function.comp_apply, pick, id_eq]
          split_ifs with h
          · rfl
          · exact absurd hy h)
    have hmap : ContMDiffAt I₁ I₁ ∞ pick q :=
      (ContMDiffAt.subtypeVal_comp_iff W pick q).mp hchart_pick
    have hev : (e : M₁ → H₁) =ᶠ[𝓝 q] (gW ∘ pick) := by
      filter_upwards [W.isOpen.mem_nhds hqW] with y hy
      change (if hy' : y ∈ W then I₁.symm (eL (χ ⟨y, hy'⟩)) else I₁.symm 0) =
        gW (if hy' : y ∈ W then ⟨y, hy'⟩ else ⟨q, hqW⟩)
      split_ifs with h
      · rfl
      · exact absurd hy h
    exact ((hpick_eq ▸ hchart).comp q hmap).congr_of_eventuallyEq hev |>.contMDiffWithinAt
  · intro h _
    have hcd : ContMDiff I₁ I₁ ∞ e.symm := by
      have hsub : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E₁))) I₁ ∞
          (fun x ↦ (χ.symm x : M₁)) :=
        contMDiff_subtype_val.comp χ.symm.contMDiff
      exact (hsub.comp eL.symm.contDiff.contMDiff).comp I₁.contMDiff
    exact (hcd h).contMDiffWithinAt

private noncomputable def targetLastCLM
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (idx : Fin (Module.finrank ℝ F)) : F →L[ℝ] ℝ :=
  (EuclideanSpace.proj idx).comp (coordLinearEquiv F).symm.toContinuousLinearMap

private noncomputable def hessBilinOfMultilinear
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (idx : Fin (Module.finrank ℝ F)) (M : E [×2]→L[ℝ] F) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] ℝ := by
  let eE := (coordLinearEquiv E).toContinuousLinearMap
  let Θ := targetLastCLM F idx
  let C : ℝ := ‖Θ‖ * ‖eE‖ * ‖eE‖
  have hbound : ∀ v₁ v₂ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
      ‖Θ (M ![eE v₁, eE v₂])‖ ≤ (C * ‖M‖) * ‖v₁‖ * ‖v₂‖ := fun v₁ v₂ ↦ by
    calc ‖Θ (M ![eE v₁, eE v₂])‖
        ≤ ‖Θ‖ * ‖M ![eE v₁, eE v₂]‖ := Θ.le_opNorm _
      _ ≤ ‖Θ‖ * (‖M‖ * ∏ i : Fin 2, ‖![eE v₁, eE v₂] i‖) := by
          gcongr
          exact M.le_opNorm _
      _ = ‖Θ‖ * (‖M‖ * (‖eE v₁‖ * ‖eE v₂‖)) := by
          rw [Fin.prod_univ_two]
          rfl
      _ ≤ ‖Θ‖ * (‖M‖ * ((‖eE‖ * ‖v₁‖) * (‖eE‖ * ‖v₂‖))) := by
          gcongr
          · exact eE.le_opNorm v₁
          · exact eE.le_opNorm v₂
      _ = (C * ‖M‖) * ‖v₁‖ * ‖v₂‖ := by
          dsimp only [C]
          ring
  refine LinearMap.mkContinuous₂
    { toFun := fun v₁ ↦
        { toFun := fun v₂ ↦ Θ (M ![eE v₁, eE v₂])
          map_add' := fun u₁ u₂ ↦ by
            have hupd : ![eE v₁, eE (u₁ + u₂)] =
                Function.update ![eE v₁, eE u₁] 1 (eE u₁ + eE u₂) := by
              ext i; fin_cases i <;> simp [map_add]
            have h0 : Function.update ![eE v₁, eE u₁] 1 (eE u₁) = ![eE v₁, eE u₁] := by
              ext i; fin_cases i <;> rfl
            have h1 : Function.update ![eE v₁, eE u₁] 1 (eE u₂) = ![eE v₁, eE u₂] := by
              ext i; fin_cases i <;> rfl
            rw [hupd, M.map_update_add, h0, h1, map_add]
          map_smul' := fun c u ↦ by
            have hupd : ![eE v₁, eE (c • u)] =
                Function.update ![eE v₁, eE u] 1 (c • eE u) := by
              ext i; fin_cases i <;> simp [map_smul]
            have h0 : Function.update ![eE v₁, eE u] 1 (eE u) = ![eE v₁, eE u] := by
              ext i; fin_cases i <;> rfl
            rw [hupd, M.map_update_smul, h0, RingHom.id_apply, map_smul, smul_eq_mul] }
      map_add' := fun u₁ u₂ ↦ by
        ext v₂
        have hupd : ![eE (u₁ + u₂), eE v₂] =
            Function.update ![eE u₁, eE v₂] 0 (eE u₁ + eE u₂) := by
          ext i; fin_cases i <;> simp [map_add]
        have h0 : Function.update ![eE u₁, eE v₂] 0 (eE u₁) = ![eE u₁, eE v₂] := by
          ext i; fin_cases i <;> rfl
        have h1 : Function.update ![eE u₁, eE v₂] 0 (eE u₂) = ![eE u₂, eE v₂] := by
          ext i; fin_cases i <;> rfl
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [hupd, M.map_update_add, h0, h1, map_add]
      map_smul' := fun c u ↦ by
        ext v₂
        have hupd : ![eE (c • u), eE v₂] =
            Function.update ![eE u, eE v₂] 0 (c • eE u) := by
          ext i; fin_cases i <;> simp [map_smul]
        have h0 : Function.update ![eE u, eE v₂] 0 (eE u) = ![eE u, eE v₂] := by
          ext i; fin_cases i <;> rfl
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
          smul_eq_mul]
        rw [hupd, M.map_update_smul, h0, map_smul, smul_eq_mul] } (C * ‖M‖) hbound

private lemma hessBilinOfMultilinear_apply
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (idx : Fin (Module.finrank ℝ F)) (M : E [×2]→L[ℝ] F)
    (v₁ v₂ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    hessBilinOfMultilinear E F idx M v₁ v₂ =
      targetLastCLM F idx (M ![coordLinearEquiv E v₁, coordLinearEquiv E v₂]) := rfl

private lemma continuous_hessBilinOfMultilinear
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (idx : Fin (Module.finrank ℝ F)) :
    Continuous (hessBilinOfMultilinear E F idx) := by
  let eE := (coordLinearEquiv E).toContinuousLinearMap
  let Θ := targetLastCLM F idx
  let C : ℝ := ‖Θ‖ * ‖eE‖ * ‖eE‖
  have hC : 0 ≤ C := by positivity
  let lin : (E [×2]→L[ℝ] F) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ]
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] ℝ) :=
    { toFun := hessBilinOfMultilinear E F idx
      map_add' := fun M₁ M₂ ↦ by
        ext v₁ v₂
        simp [hessBilinOfMultilinear_apply]
      map_smul' := fun c M ↦ by
        ext v₁ v₂
        simp [hessBilinOfMultilinear_apply] }
  have hnorm : ∀ M : E [×2]→L[ℝ] F, ‖lin M‖ ≤ C * ‖M‖ := fun M ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (norm_nonneg M)) fun v₁ ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg hC (norm_nonneg M)) (norm_nonneg v₁)) fun v₂ ↦ ?_
    change ‖Θ (M ![eE v₁, eE v₂])‖ ≤ C * ‖M‖ * ‖v₁‖ * ‖v₂‖
    calc ‖Θ (M ![eE v₁, eE v₂])‖
        ≤ ‖Θ‖ * ‖M ![eE v₁, eE v₂]‖ := Θ.le_opNorm _
      _ ≤ ‖Θ‖ * (‖M‖ * ∏ i : Fin 2, ‖![eE v₁, eE v₂] i‖) := by
          gcongr
          exact M.le_opNorm _
      _ = ‖Θ‖ * (‖M‖ * (‖eE v₁‖ * ‖eE v₂‖)) := by
          rw [Fin.prod_univ_two]
          rfl
      _ ≤ ‖Θ‖ * (‖M‖ * ((‖eE‖ * ‖v₁‖) * (‖eE‖ * ‖v₂‖))) := by
          gcongr
          · exact eE.le_opNorm v₁
          · exact eE.le_opNorm v₂
      _ = C * ‖M‖ * ‖v₁‖ * ‖v₂‖ := by
          dsimp only [C]
          ring
  exact (lin.mkContinuous C hnorm).continuous

end ChainRuleHelpers

/-! ### Step 2: Construction of $O_\alpha$, $O$, $\mathscr{U}$, and Lemma 3.1 -/

section Step2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {IN : ModelWithCorners ℝ E H} [IN.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {IP : ModelWithCorners ℝ F G} [IP.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold IN ∞ N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace G P] [IsManifold IP ∞ P]

/-- The continuous strictly positive tolerance function $\delta(q) = \Phi(q)^{-1}$ on $N$. -/
@[expose]
noncomputable def delta (D : ExhaustionBumpFamily IN IP N P) (q : N) : ℝ :=
  (D.Φ q)⁻¹

/-- Defining formula for `ExhaustionBumpFamily.delta`. -/
theorem delta_def (D : ExhaustionBumpFamily IN IP N P) (q : N) :
    D.delta q = (D.Φ q)⁻¹ := rfl

/-- The tolerance function `delta` is strictly positive everywhere on `N`. -/
theorem delta_pos (D : ExhaustionBumpFamily IN IP N P) (q : N) : 0 < D.delta q :=
  inv_pos.mpr (D.hΦ_pos q)

/-- Continuity of the tolerance function `delta`. -/
theorem continuous_delta (D : ExhaustionBumpFamily IN IP N P) : Continuous D.delta :=
  D.Φ.contMDiff.continuous.inv₀ fun q ↦ (D.hΦ_pos q).ne'

/-- On `U α`, the tolerance `delta q` is bounded above by `(R α)⁻¹`. -/
lemma delta_lt_inv_R (D : ExhaustionBumpFamily IN IP N P) {α : ℕ} {q : N} (hq : q ∈ D.U α) :
    D.delta q < (D.R α)⁻¹ :=
  inv_strictAnti₀ (D.hR_pos α) (D.hU_sub_shell α hq).1

private noncomputable def chartComp (D : ExhaustionBumpFamily IN IP N P) (α : ℕ)
    (g : N → P) (x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) :=
  (coordLinearEquiv F).symm
    ((opensDiffeomorphToChart IP D.V D.ψ).extend IP (g ((D.φ α).symm x).1))

private lemma chartComp_eq_psi (D : ExhaustionBumpFamily IN IP N P) (α : ℕ)
    {g : N → P} {y : D.U α} (hyV : g y.1 ∈ D.V) :
    D.chartComp α g (D.φ α y) = D.ψ ⟨g y.1, hyV⟩ := by
  have hy_eq : ((D.φ α).symm (D.φ α y)).1 = y.1 :=
    congrArg Subtype.val ((D.φ α).symm_apply_apply y)
  simp only [chartComp, hy_eq, opensDiffeomorphToChart_extend IP D.V D.ψ hyV,
    ContinuousLinearEquiv.symm_apply_apply]

private lemma chartComp_f_eq_psi (D : ExhaustionBumpFamily IN IP N P) (α : ℕ)
    (x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    D.chartComp α D.f x = D.ψ ⟨D.f ((D.φ α).symm x).1, D.f_mem_V _⟩ := by
  simp only [chartComp, opensDiffeomorphToChart_extend IP D.V D.ψ (D.f_mem_V _),
    ContinuousLinearEquiv.symm_apply_apply]

private lemma chartComp_f_eq_eta (D : ExhaustionBumpFamily IN IP N P) (α : ℕ)
    {x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hx : x ∈ Metric.ball 0 (D.r α)) :
    D.chartComp α D.f x = D.eta α x := by
  rw [← D.hU'_ball α] at hx
  obtain ⟨y, hyU', rfl⟩ := hx
  rw [D.chartComp_eq_psi α (D.f_mem_V y.1), D.f_on_U'_eq α (subset_closure hyU')]

private lemma chartComp_eq_writtenInExtend (D : ExhaustionBumpFamily IN IP N P) (α : ℕ)
    (g : N → P) (x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    D.chartComp α g x = (coordLinearEquiv F).symm
      (((opensDiffeomorphToChart IP D.V D.ψ).extend IP ∘ g ∘
        ((opensDiffeomorphToChart IN (D.U α) (D.φ α)).extend IN).symm)
        (coordLinearEquiv E x)) := by
  simp only [chartComp, Function.comp_apply]
  rw [opensDiffeomorphToChart_extend_symm IN (D.U α) (D.φ α),
    ContinuousLinearEquiv.symm_apply_apply]

private lemma contDiffAt_writtenInExtend_chart (D : ExhaustionBumpFamily IN IP N P) (α : ℕ)
    (g : C^∞⟮IN, N; IP, P⟯) {q : N} (hq : q ∈ D.U α) (hgq : g q ∈ D.V) :
    ContDiffAt ℝ ∞
      ((opensDiffeomorphToChart IP D.V D.ψ).extend IP ∘ g ∘
        ((opensDiffeomorphToChart IN (D.U α) (D.φ α)).extend IN).symm)
      ((opensDiffeomorphToChart IN (D.U α) (D.φ α)).extend IN q) :=
  Manifold.contDiffAt_writtenInExtend (g.contMDiff q)
    (opensDiffeomorphToChart_mem_maximalAtlas IN (D.U α) (D.φ α)) hq
    (opensDiffeomorphToChart_mem_maximalAtlas IP D.V D.ψ) hgq

private lemma contDiffOn_chartComp (D : ExhaustionBumpFamily IN IP N P) (α : ℕ)
    (g : C^∞⟮IN, N; IP, P⟯) {W : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hWV : ∀ x ∈ W, g ((D.φ α).symm x).1 ∈ D.V) :
    ContDiffOn ℝ ∞ (D.chartComp α g) W := by
  have hcomp_eq : D.chartComp α g = fun x ↦ (coordLinearEquiv F).symm
      (((opensDiffeomorphToChart IP D.V D.ψ).extend IP ∘ g ∘
        ((opensDiffeomorphToChart IN (D.U α) (D.φ α)).extend IN).symm)
        (coordLinearEquiv E x)) := funext (D.chartComp_eq_writtenInExtend α g)
  rw [hcomp_eq]
  intro x hx
  have hqU : ((D.φ α).symm x).1 ∈ D.U α := ((D.φ α).symm x).2
  have hG_cd := D.contDiffAt_writtenInExtend_chart α g hqU (hWV x hx)
  have hext_eq : (opensDiffeomorphToChart IN (D.U α) (D.φ α)).extend IN ((D.φ α).symm x).1 =
      coordLinearEquiv E x := by
    rw [opensDiffeomorphToChart_extend IN (D.U α) (D.φ α) hqU, Subtype.coe_eta,
      (D.φ α).apply_symm_apply]
  rw [hext_eq] at hG_cd
  exact ((coordLinearEquiv F).symm.contDiff.contDiffAt.comp _
    (hG_cd.comp x (coordLinearEquiv E).contDiff.contDiffAt)).contDiffWithinAt

private lemma chartComp_last_eq_affine (D : ExhaustionBumpFamily IN IP N P) (α : ℕ)
    (g : N → P) (idx : Fin (Module.finrank ℝ F)) :
    (fun z ↦ D.chartComp α g z idx) = fun z ↦
      targetLastCLM F idx
        (((opensDiffeomorphToChart IP D.V D.ψ).extend IP ∘ g ∘
          ((opensDiffeomorphToChart IN (D.U α) (D.φ α)).extend IN).symm)
          (0 + (coordLinearEquiv E).toContinuousLinearMap z)) := by
  funext z
  rw [D.chartComp_eq_writtenInExtend α g z, zero_add]
  rfl

private lemma fderiv_chartComp_last_apply (D : ExhaustionBumpFamily IN IP N P) (α : ℕ)
    (g : C^∞⟮IN, N; IP, P⟯) {q : N} (hq : q ∈ D.U α) (hgq : g q ∈ D.V)
    (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    fderiv ℝ (fun z ↦ D.chartComp α g z ⟨Module.finrank ℝ F - 1,
        Nat.sub_lt D.one_le_finrank_target Nat.one_pos⟩) (D.φ α ⟨q, hq⟩) v =
      targetLastCLM F ⟨Module.finrank ℝ F - 1, Nat.sub_lt D.one_le_finrank_target Nat.one_pos⟩
        (fderiv ℝ ((opensDiffeomorphToChart IP D.V D.ψ).extend IP ∘ g ∘
          ((opensDiffeomorphToChart IN (D.U α) (D.φ α)).extend IN).symm)
          ((opensDiffeomorphToChart IN (D.U α) (D.φ α)).extend IN q) (coordLinearEquiv E v)) := by
  let idx : Fin (Module.finrank ℝ F) :=
    ⟨Module.finrank ℝ F - 1, Nat.sub_lt D.one_le_finrank_target Nat.one_pos⟩
  let Θ : F →L[ℝ] ℝ := targetLastCLM F idx
  let eE : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E :=
    (coordLinearEquiv E).toContinuousLinearMap
  have hext : 0 + eE (D.φ α ⟨q, hq⟩) =
      (opensDiffeomorphToChart IN (D.U α) (D.φ α)).extend IN q := by
    rw [zero_add]
    exact (opensDiffeomorphToChart_extend IN (D.U α) (D.φ α) hq).symm
  have hG_diff : DifferentiableAt ℝ
      ((opensDiffeomorphToChart IP D.V D.ψ).extend IP ∘ g ∘
        ((opensDiffeomorphToChart IN (D.U α) (D.φ α)).extend IN).symm)
      (0 + eE (D.φ α ⟨q, hq⟩)) := by
    rw [hext]
    exact (D.contDiffAt_writtenInExtend_chart α g hq hgq).differentiableAt (by simp)
  rw [D.chartComp_last_eq_affine α g idx, fderiv_comp_affine_apply eE hG_diff Θ.differentiableAt,
    hext, Θ.hasFDerivAt.fderiv]
  rfl

private lemma fderiv_fderiv_chartComp_last_apply (D : ExhaustionBumpFamily IN IP N P) (α : ℕ)
    (g : C^∞⟮IN, N; IP, P⟯) {q : N} (hq : q ∈ D.U α) (hgq : g q ∈ D.V)
    (v₁ v₂ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    fderiv ℝ (fderiv ℝ (fun z ↦ D.chartComp α g z ⟨Module.finrank ℝ F - 1,
        Nat.sub_lt D.one_le_finrank_target Nat.one_pos⟩)) (D.φ α ⟨q, hq⟩) v₁ v₂ =
      targetLastCLM F ⟨Module.finrank ℝ F - 1, Nat.sub_lt D.one_le_finrank_target Nat.one_pos⟩
        (fderiv ℝ (fderiv ℝ ((opensDiffeomorphToChart IP D.V D.ψ).extend IP ∘ g ∘
          ((opensDiffeomorphToChart IN (D.U α) (D.φ α)).extend IN).symm))
          ((opensDiffeomorphToChart IN (D.U α) (D.φ α)).extend IN q)
          (coordLinearEquiv E v₁) (coordLinearEquiv E v₂)) := by
  let idx : Fin (Module.finrank ℝ F) :=
    ⟨Module.finrank ℝ F - 1, Nat.sub_lt D.one_le_finrank_target Nat.one_pos⟩
  let Θ : F →L[ℝ] ℝ := targetLastCLM F idx
  let eE : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E :=
    (coordLinearEquiv E).toContinuousLinearMap
  have hext : 0 + eE (D.φ α ⟨q, hq⟩) =
      (opensDiffeomorphToChart IN (D.U α) (D.φ α)).extend IN q := by
    rw [zero_add]
    exact (opensDiffeomorphToChart_extend IN (D.U α) (D.φ α) hq).symm
  have hG_c2 : ContDiffAt ℝ 2
      ((opensDiffeomorphToChart IP D.V D.ψ).extend IP ∘ g ∘
        ((opensDiffeomorphToChart IN (D.U α) (D.φ α)).extend IN).symm)
      (0 + eE (D.φ α ⟨q, hq⟩)) := by
    rw [hext]
    exact (D.contDiffAt_writtenInExtend_chart α g hq hgq).of_le (by simp)
  have hΘ_fderiv : fderiv ℝ Θ = fun _ ↦ Θ := by
    ext y w
    rw [Θ.hasFDerivAt.fderiv]
  have hd2_Θ : ∀ y : F, fderiv ℝ (fderiv ℝ Θ) y = 0 := fun y ↦ by
    rw [hΘ_fderiv, fderiv_const_apply]
  rw [D.chartComp_last_eq_affine α g idx,
    fderiv_fderiv_comp_affine_apply eE hG_c2 Θ.contDiff.contDiffAt v₁ v₂, hd2_Θ,
    zero_apply, zero_apply, zero_add, hext, Θ.hasFDerivAt.fderiv]
  rfl

private noncomputable def chartCoordOpen (D : ExhaustionBumpFamily IN IP N P) (α : ℕ) :
    Set (Manifold.JetCoordSpace E F 2) :=
  let idx : Fin (Module.finrank ℝ F) :=
    ⟨Module.finrank ℝ F - 1, Nat.sub_lt D.one_le_finrank_target Nat.one_pos⟩
  let eE := coordLinearEquiv E
  let eF := coordLinearEquiv F
  let Θ := targetLastCLM F idx
  let fp : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ := fun z ↦ D.chartComp α D.f z idx
  { P_jet |
    let x := eE.symm P_jet.1
    let q_U : D.U α := (D.φ α).symm x
    ‖D.ψ ⟨D.f q_U.1, D.f_mem_V q_U.1⟩ - eF.symm (P_jet.2 0 Fin.elim0)‖ < D.delta q_U.1 ∧
    √(∑ i : Fin (Module.finrank ℝ E),
      (fderiv ℝ fp x (EuclideanSpace.single i 1) -
        Θ (P_jet.2 ⟨1, by omega⟩ (fun _ ↦ eE (EuclideanSpace.single i 1)))) ^ 2) < D.r α / 2 ∧
    ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), v ≠ 0 →
      0 < hessBilinOfMultilinear E F idx (P_jet.2 ⟨2, by omega⟩) v v }

private lemma isOpen_chartCoordOpen (D : ExhaustionBumpFamily IN IP N P) (α : ℕ) :
    IsOpen (D.chartCoordOpen α) := by
  let idx : Fin (Module.finrank ℝ F) :=
    ⟨Module.finrank ℝ F - 1, Nat.sub_lt D.one_le_finrank_target Nat.one_pos⟩
  let eE := coordLinearEquiv E
  let eF := coordLinearEquiv F
  let Θ := targetLastCLM F idx
  let fp : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ := fun z ↦ D.chartComp α D.f z idx
  have hx_cont : Continuous (fun P_jet : Manifold.JetCoordSpace E F 2 ↦ eE.symm P_jet.1) :=
    eE.symm.continuous.comp continuous_fst
  have hqU_cont : Continuous (fun P_jet : Manifold.JetCoordSpace E F 2 ↦
      (D.φ α).symm (eE.symm P_jet.1)) :=
    (D.φ α).symm.continuous.comp hx_cont
  have hq_cont : Continuous (fun P_jet : Manifold.JetCoordSpace E F 2 ↦
      ((D.φ α).symm (eE.symm P_jet.1)).1) :=
    continuous_subtype_val.comp hqU_cont
  have hf_val_cont : Continuous (fun P_jet : Manifold.JetCoordSpace E F 2 ↦
      D.ψ ⟨D.f ((D.φ α).symm (eE.symm P_jet.1)).1, D.f_mem_V _⟩) :=
    D.ψ.continuous.comp ((D.f.contMDiff.continuous.comp hq_cont).subtype_mk _)
  have hy_val_cont : Continuous (fun P_jet : Manifold.JetCoordSpace E F 2 ↦
      eF.symm (P_jet.2 0 Fin.elim0)) :=
    eF.symm.continuous.comp
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ E) F Fin.elim0).continuous.comp
        ((continuous_apply (0 : Fin 3)).comp continuous_snd))
  have hopen_a : IsOpen { P_jet : Manifold.JetCoordSpace E F 2 |
      ‖D.ψ ⟨D.f ((D.φ α).symm (eE.symm P_jet.1)).1, D.f_mem_V _⟩ -
        eF.symm (P_jet.2 0 Fin.elim0)‖ < D.delta ((D.φ α).symm (eE.symm P_jet.1)).1 } :=
    isOpen_lt (hf_val_cont.sub hy_val_cont).norm (D.continuous_delta.comp hq_cont)
  have hfp_cd : ContDiff ℝ ∞ fp := by
    have hcd := D.contDiffOn_chartComp α D.f (W := Set.univ) (fun x _ ↦ D.f_mem_V _)
    rw [contDiffOn_univ] at hcd
    exact (EuclideanSpace.proj idx).contDiff.comp hcd
  have hgrad_fp_cont : ∀ i : Fin (Module.finrank ℝ E),
      Continuous (fun P_jet : Manifold.JetCoordSpace E F 2 ↦
        fderiv ℝ fp (eE.symm P_jet.1) (EuclideanSpace.single i 1)) := fun i ↦
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
      (hfp_cd.continuous_fderiv (by simp))).comp hx_cont
  have hgrad_gp_cont : ∀ i : Fin (Module.finrank ℝ E),
      Continuous (fun P_jet : Manifold.JetCoordSpace E F 2 ↦
        Θ (P_jet.2 ⟨1, by omega⟩ (fun _ ↦ eE (EuclideanSpace.single i 1)))) := fun i ↦
    Θ.continuous.comp
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ E) F
        (fun _ ↦ eE (EuclideanSpace.single i 1))).continuous.comp
        ((continuous_apply (⟨1, by omega⟩ : Fin 3)).comp continuous_snd))
  have hsum_cont : Continuous (fun P_jet : Manifold.JetCoordSpace E F 2 ↦
      ∑ i : Fin (Module.finrank ℝ E),
        (fderiv ℝ fp (eE.symm P_jet.1) (EuclideanSpace.single i 1) -
          Θ (P_jet.2 ⟨1, by omega⟩ (fun _ ↦ eE (EuclideanSpace.single i 1)))) ^ 2) := by
    refine Finset.univ.induction_on continuous_const fun a s ha ih ↦ ?_
    have hstep : Continuous (fun P_jet : Manifold.JetCoordSpace E F 2 ↦
        (fderiv ℝ fp (eE.symm P_jet.1) (EuclideanSpace.single a 1) -
          Θ (P_jet.2 ⟨1, by omega⟩ (fun _ ↦ eE (EuclideanSpace.single a 1)))) ^ 2 +
        ∑ i ∈ s, (fderiv ℝ fp (eE.symm P_jet.1) (EuclideanSpace.single i 1) -
          Θ (P_jet.2 ⟨1, by omega⟩ (fun _ ↦ eE (EuclideanSpace.single i 1)))) ^ 2) :=
      (((hgrad_fp_cont a).sub (hgrad_gp_cont a)).pow 2).add ih
    simpa only [Finset.sum_insert ha] using hstep
  have hopen_b : IsOpen { P_jet : Manifold.JetCoordSpace E F 2 |
      √(∑ i : Fin (Module.finrank ℝ E),
        (fderiv ℝ fp (eE.symm P_jet.1) (EuclideanSpace.single i 1) -
          Θ (P_jet.2 ⟨1, by omega⟩ (fun _ ↦ eE (EuclideanSpace.single i 1)))) ^ 2) <
        D.r α / 2 } :=
    isOpen_Iio.preimage (Real.continuous_sqrt.comp hsum_cont)
  have hhess_cont : Continuous (fun P_jet : Manifold.JetCoordSpace E F 2 ↦
      hessBilinOfMultilinear E F idx (P_jet.2 ⟨2, by omega⟩)) :=
    (continuous_hessBilinOfMultilinear E F idx).comp
      ((continuous_apply (⟨2, by omega⟩ : Fin 3)).comp continuous_snd)
  have hopen_c : IsOpen { P_jet : Manifold.JetCoordSpace E F 2 |
      ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), v ≠ 0 →
        0 < hessBilinOfMultilinear E F idx (P_jet.2 ⟨2, by omega⟩) v v } :=
    isOpen_setOf_bilinear_posDef.preimage hhess_cont
  exact hopen_a.inter (hopen_b.inter hopen_c)

/-- The open subset $O_\alpha \subseteq J^2(N, P)$ from Section 3, Step 2. -/
noncomputable def chartJetOpen [T2Space P] (D : ExhaustionBumpFamily IN IP N P) (α : ℕ) :
    Set (Manifold.JetSpace IN IP N P 2) :=
  Manifold.jetChartOpen
    (opensDiffeomorphToChart_mem_maximalAtlas IN (D.U α) (D.φ α))
    (opensDiffeomorphToChart_mem_maximalAtlas IP D.V D.ψ)
    (D.chartCoordOpen α)

/-- Openness of the chart-local $2$-jet set `chartJetOpen α` in $J^2(N, P)$. -/
theorem isOpen_chartJetOpen [T2Space P] (D : ExhaustionBumpFamily IN IP N P) (α : ℕ) :
    IsOpen (D.chartJetOpen α) :=
  Manifold.isOpen_jetChartOpen _ _ (D.isOpen_chartCoordOpen α)

private lemma contDiffAt_chartComp_last (D : ExhaustionBumpFamily IN IP N P)
    (α : ℕ) (g : C^∞⟮IN, N; IP, P⟯) {q : N} (hq : q ∈ D.U α) (hgq : g q ∈ D.V) :
    ContDiffAt ℝ 2 (fun z ↦ D.chartComp α g z
      ⟨Module.finrank ℝ F - 1, Nat.sub_lt D.one_le_finrank_target Nat.one_pos⟩)
      (D.φ α ⟨q, hq⟩) := by
  let idx : Fin (Module.finrank ℝ F) :=
    ⟨Module.finrank ℝ F - 1, Nat.sub_lt D.one_le_finrank_target Nat.one_pos⟩
  have hg_cont : ContinuousAt g q := g.contMDiff.continuous.continuousAt
  have hφ_cont : ContinuousAt (fun z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦
      ((D.φ α).symm z).1) (D.φ α ⟨q, hq⟩) :=
    continuous_subtype_val.continuousAt.comp (D.φ α).symm.continuous.continuousAt
  have hev_V : ∀ᶠ z in 𝓝 (D.φ α ⟨q, hq⟩), g ((D.φ α).symm z).1 ∈ D.V := by
    have hcomp : ContinuousAt (fun z ↦ g ((D.φ α).symm z).1) (D.φ α ⟨q, hq⟩) :=
      hg_cont.comp_of_eq hφ_cont (by simp)
    exact hcomp.preimage_mem_nhds (D.V.isOpen.mem_nhds (by simpa using hgq))
  obtain ⟨W, hWV, hW_open, hzW⟩ := eventually_nhds_iff.mp hev_V
  have hcd := (D.contDiffOn_chartComp α g hWV).contDiffAt (hW_open.mem_nhds hzW)
  let proj : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) →L[ℝ] ℝ := EuclideanSpace.proj idx
  have hproj : ContDiffAt ℝ ∞ proj (D.chartComp α g (D.φ α ⟨q, hq⟩)) :=
    proj.contDiff.contDiffAt
  exact (hproj.comp _ hcd).of_le (by simp)

private lemma jetExt_mem_chartJetOpen_iff [T2Space P] (D : ExhaustionBumpFamily IN IP N P)
    (α : ℕ) (g : C^∞⟮IN, N; IP, P⟯) (q : N) :
    Manifold.jetExt IN IP 2 g q ∈ D.chartJetOpen α ↔
      ∃ (hq : q ∈ D.U α) (hgq : g q ∈ D.V),
        let idx : Fin (Module.finrank ℝ F) :=
          ⟨Module.finrank ℝ F - 1, Nat.sub_lt D.one_le_finrank_target Nat.one_pos⟩
        let x := D.φ α ⟨q, hq⟩
        ‖D.ψ ⟨D.f q, D.f_mem_V q⟩ - D.ψ ⟨g q, hgq⟩‖ < D.delta q ∧
        √(∑ i : Fin (Module.finrank ℝ E),
          (fderiv ℝ (fun z ↦ D.chartComp α D.f z idx) x (EuclideanSpace.single i 1) -
            fderiv ℝ (fun z ↦ D.chartComp α g z idx) x (EuclideanSpace.single i 1)) ^ 2) <
          D.r α / 2 ∧
        (hessianMatrix (fun z ↦ D.chartComp α g z idx) x).PosDef := by
  let eU := opensDiffeomorphToChart IN (D.U α) (D.φ α)
  let eV := opensDiffeomorphToChart IP D.V D.ψ
  have heU : eU ∈ IsManifold.maximalAtlas IN ∞ N :=
    opensDiffeomorphToChart_mem_maximalAtlas IN (D.U α) (D.φ α)
  have heV : eV ∈ IsManifold.maximalAtlas IP ∞ P :=
    opensDiffeomorphToChart_mem_maximalAtlas IP D.V D.ψ
  change Manifold.jetExt IN IP 2 g q ∈ Manifold.jetChartOpen heU heV (D.chartCoordOpen α) ↔ _
  rw [Manifold.jetExt_mem_jetChartOpen_iff]
  change (q ∈ (D.U α : Set N) ∧ g q ∈ (D.V : Set P)) ∧ _ ↔ _
  have hbridge : ∀ (hq : q ∈ D.U α) (hgq : g q ∈ D.V),
      ((eU.extend IN q, fun k : Fin 3 ↦
        iteratedFDeriv ℝ k (eV.extend IP ∘ g ∘ (eU.extend IN).symm) (eU.extend IN q)) ∈
          D.chartCoordOpen α) ↔
      (‖D.ψ ⟨D.f q, D.f_mem_V q⟩ - D.ψ ⟨g q, hgq⟩‖ < D.delta q ∧
        √(∑ i : Fin (Module.finrank ℝ E),
          (fderiv ℝ (fun z ↦ D.chartComp α D.f z
              ⟨Module.finrank ℝ F - 1, Nat.sub_lt D.one_le_finrank_target Nat.one_pos⟩)
              (D.φ α ⟨q, hq⟩) (EuclideanSpace.single i 1) -
            fderiv ℝ (fun z ↦ D.chartComp α g z
              ⟨Module.finrank ℝ F - 1, Nat.sub_lt D.one_le_finrank_target Nat.one_pos⟩)
              (D.φ α ⟨q, hq⟩) (EuclideanSpace.single i 1)) ^ 2) < D.r α / 2 ∧
        (hessianMatrix (fun z ↦ D.chartComp α g z
          ⟨Module.finrank ℝ F - 1, Nat.sub_lt D.one_le_finrank_target Nat.one_pos⟩)
          (D.φ α ⟨q, hq⟩)).PosDef) := by
    intro hq hgq
    have hx_eq : (coordLinearEquiv E).symm (eU.extend IN q) = D.φ α ⟨q, hq⟩ := by
      rw [opensDiffeomorphToChart_extend IN (D.U α) (D.φ α) hq,
        ContinuousLinearEquiv.symm_apply_apply]
    have hq_val : (((D.φ α).symm (D.φ α ⟨q, hq⟩) : D.U α) : N) = q := by
      simp
    have hy_eq : (coordLinearEquiv F).symm
        (iteratedFDeriv ℝ 0 (eV.extend IP ∘ g ∘ (eU.extend IN).symm) (eU.extend IN q) Fin.elim0) =
        D.ψ ⟨g q, hgq⟩ := by
      rw [iteratedFDeriv_zero_apply, Function.comp_apply, Function.comp_apply,
        eU.extend_left_inv hq, opensDiffeomorphToChart_extend IP D.V D.ψ hgq,
        ContinuousLinearEquiv.symm_apply_apply]
    have hderiv : ∀ i : Fin (Module.finrank ℝ E),
        targetLastCLM F ⟨Module.finrank ℝ F - 1, Nat.sub_lt D.one_le_finrank_target Nat.one_pos⟩
          (iteratedFDeriv ℝ 1 (eV.extend IP ∘ g ∘ (eU.extend IN).symm) (eU.extend IN q)
            (fun _ ↦ coordLinearEquiv E (EuclideanSpace.single i 1))) =
        fderiv ℝ (fun z ↦ D.chartComp α g z
          ⟨Module.finrank ℝ F - 1, Nat.sub_lt D.one_le_finrank_target Nat.one_pos⟩)
          (D.φ α ⟨q, hq⟩) (EuclideanSpace.single i 1) := fun i ↦ by
      rw [iteratedFDeriv_one_apply]
      exact (D.fderiv_chartComp_last_apply α g hq hgq (EuclideanSpace.single i 1)).symm
    have hgp_c2 := D.contDiffAt_chartComp_last α g hq hgq
    have hhess_eq : ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
        hessBilinOfMultilinear E F
          ⟨Module.finrank ℝ F - 1, Nat.sub_lt D.one_le_finrank_target Nat.one_pos⟩
          (iteratedFDeriv ℝ 2 (eV.extend IP ∘ g ∘ (eU.extend IN).symm) (eU.extend IN q)) v v =
        fderiv ℝ (fderiv ℝ (fun z ↦ D.chartComp α g z
          ⟨Module.finrank ℝ F - 1, Nat.sub_lt D.one_le_finrank_target Nat.one_pos⟩))
          (D.φ α ⟨q, hq⟩) v v := fun v ↦ by
      rw [hessBilinOfMultilinear_apply, iteratedFDeriv_two_apply]
      exact (D.fderiv_fderiv_chartComp_last_apply α g hq hgq v v).symm
    dsimp only [chartCoordOpen, Set.mem_ofPred_eq]
    simp only [Fin.val_zero, hx_eq, hq_val, hy_eq, hderiv, hhess_eq,
      hessianMatrix_posDef_iff hgp_c2]
  constructor
  · rintro ⟨⟨hq, hgq⟩, hW⟩
    exact ⟨hq, hgq, (hbridge hq hgq).mp hW⟩
  · rintro ⟨hq, hgq, hcond⟩
    exact ⟨⟨hq, hgq⟩, (hbridge hq hgq).mpr hcond⟩

/-- Characterization of $2$-jet membership in `chartJetOpen α` (Section 3, Step 2): for any smooth
map $g \in C^\infty(N, P)$ mapping $U_\alpha$ into $V$ and any $q \in N$, $j^2 g(q) \in O_\alpha$
if and only if $q \in U_\alpha$ and the $0$-, $1$-, and $2$-jet conditions of Section 3, Step 2 hold
in the coordinate charts $(U_\alpha, \varphi_\alpha)$ and $(V, \psi)$. -/
theorem mem_chartJetOpen_jetExt_iff [T2Space P] (D : ExhaustionBumpFamily IN IP N P)
    (α : ℕ) {g : C^∞⟮IN, N; IP, P⟯} (hgV : ∀ y ∈ D.U α, g y ∈ D.V) (q : N) :
    Manifold.jetExt IN IP 2 g q ∈ D.chartJetOpen α ↔
      (∃ hq : q ∈ D.U α,
        let idx : Fin (Module.finrank ℝ F) :=
          ⟨Module.finrank ℝ F - 1, Nat.sub_lt D.one_le_finrank_target Nat.one_pos⟩
        let fp : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
          fun z ↦ D.ψ ⟨D.f ((D.φ α).symm z).1, D.f_mem_V _⟩ idx
        let gp : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
          fun z ↦ D.ψ ⟨g ((D.φ α).symm z).1, hgV _ ((D.φ α).symm z).2⟩ idx
        let x := D.φ α ⟨q, hq⟩
        ‖D.ψ ⟨D.f q, D.f_mem_V q⟩ - D.ψ ⟨g q, hgV q hq⟩‖ < D.delta q ∧
        √(∑ i : Fin (Module.finrank ℝ E),
          (fderiv ℝ fp x (EuclideanSpace.single i 1) -
            fderiv ℝ gp x (EuclideanSpace.single i 1)) ^ 2) < D.r α / 2 ∧
        (hessianMatrix gp x).PosDef) := by
  rw [D.jetExt_mem_chartJetOpen_iff]
  refine exists_congr fun hq ↦ ?_
  dsimp only
  let idx : Fin (Module.finrank ℝ F) :=
    ⟨Module.finrank ℝ F - 1, Nat.sub_lt D.one_le_finrank_target Nat.one_pos⟩
  let fp : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    fun z ↦ D.ψ ⟨D.f ((D.φ α).symm z).1, D.f_mem_V _⟩ idx
  let gp : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    fun z ↦ D.ψ ⟨g ((D.φ α).symm z).1, hgV _ ((D.φ α).symm z).2⟩ idx
  have hfp_eq : (fun z ↦ D.chartComp α D.f z idx) = fp := funext fun z ↦ by
    simp only [fp, D.chartComp_f_eq_psi α z]
  have hgp_eq : (fun z ↦ D.chartComp α g z idx) = gp := funext fun z ↦ by
    have hcc : D.chartComp α g z = D.ψ ⟨g ((D.φ α).symm z).1, hgV _ ((D.φ α).symm z).2⟩ := by
      simpa only [(D.φ α).apply_symm_apply z] using
        D.chartComp_eq_psi α (y := (D.φ α).symm z) (hgV _ ((D.φ α).symm z).2)
    simp only [gp, hcc]
  rw [hfp_eq, hgp_eq]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hgV q hq, h⟩⟩

/-- The open subset $O = (\bigcup_{\alpha \in \mathbb{N}} O_\alpha) \cup
\pi^{-1}((\bigcap_{\alpha \in \mathbb{N}} (\overline{U_\alpha'})^c) \times V) \subseteq J^2(N, P)$
from Step 2 of `main.tex`. -/
@[expose]
noncomputable def openO [T2Space P] (D : ExhaustionBumpFamily IN IP N P) :
    Set (Manifold.JetSpace IN IP N P 2) :=
  (⋃ α : ℕ, D.chartJetOpen α) ∪
    Manifold.jetProj ⁻¹' ((⋂ α : ℕ, (closure (D.U' α))ᶜ) ×ˢ (D.V : Set P))

/-- Defining formula for `ExhaustionBumpFamily.openO`. -/
theorem openO_def [T2Space P] (D : ExhaustionBumpFamily IN IP N P) :
    D.openO = (⋃ α : ℕ, D.chartJetOpen α) ∪
      Manifold.jetProj ⁻¹' ((⋂ α : ℕ, (closure (D.U' α))ᶜ) ×ˢ (D.V : Set P)) := rfl

/-- Openness of `openO` in the $2$-jet space $J^2(N, P)$. -/
theorem isOpen_openO [T2Space P] (D : ExhaustionBumpFamily IN IP N P) : IsOpen D.openO :=
  (isOpen_iUnion fun α ↦ D.isOpen_chartJetOpen α).union
    ((D.isOpen_avoidClosureU'.prod D.V.isOpen).preimage Manifold.continuous_jetProj)

/-- The open neighborhood $\mathscr{U} = \{ g \in C^\infty(N, P) \mid j^2 g(N) \subseteq O \}$
from Section 3, Step 2. -/
@[expose]
noncomputable def openU [T2Space P] (D : ExhaustionBumpFamily IN IP N P) :
    Set C^∞⟮IN, N; IP, P⟯ :=
  Manifold.jetBasicOpen IN IP 2 D.openO

/-- Defining formula for `ExhaustionBumpFamily.openU`. -/
theorem openU_def [T2Space P] (D : ExhaustionBumpFamily IN IP N P) :
    D.openU = Manifold.jetBasicOpen IN IP 2 D.openO := rfl

/-- Openness of `openU` in the strong Whitney $C^\infty$-topology on $C^\infty(N, P)$. -/
theorem isOpen_openU [T2Space P] (D : ExhaustionBumpFamily IN IP N P) :
    @IsOpen _ Manifold.whitneyCInfTopology D.openU := by
  let _ := Manifold.whitneyCInfTopology (IM := IN) (IN := IP) (M := N) (N := P)
  exact Manifold.isOpen_jetBasicOpen D.isOpen_openO

/-- The Step 1 base map `f` belongs to the Step 2 open neighborhood `openU`. -/
theorem f_mem_openU [T2Space P] (D : ExhaustionBumpFamily IN IP N P) : D.f ∈ D.openU := by
  rw [openU, Manifold.mem_jetBasicOpen_iff]
  intro q
  by_cases hcl : ∃ α : ℕ, q ∈ closure (D.U' α)
  · obtain ⟨α, hq_cl⟩ := hcl
    refine Or.inl (Set.mem_iUnion.mpr ⟨α, ?_⟩)
    rw [D.jetExt_mem_chartJetOpen_iff]
    have hq : q ∈ D.U α := D.hU'_closure_sub α hq_cl
    refine ⟨hq, D.f_mem_V q, ?_, ?_, ?_⟩
    · simpa only [sub_self, norm_zero] using D.delta_pos q
    · simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, Real.sqrt_zero]
      exact half_pos (D.hr_pos α)
    · let idx : Fin (Module.finrank ℝ F) :=
        ⟨Module.finrank ℝ F - 1, Nat.sub_lt D.one_le_finrank_target Nat.one_pos⟩
      let quad : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
        fun z ↦ (1 / 2 : ℝ) * ∑ j : Fin (Module.finrank ℝ E), (z j) ^ 2 + (D.γ α idx : ℝ)
      have hquad_cd : ContDiff ℝ ∞ quad := by
        have hproj : ∀ j : Fin (Module.finrank ℝ E),
            ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦ z j) := fun j ↦
          (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] ℝ).contDiff
        exact (contDiff_const.mul (ContDiff.sum fun j _ ↦ (hproj j).pow 2)).add contDiff_const
      have hquad_fderiv : fderiv ℝ quad = innerSL ℝ := by
        ext z v
        have hq_norm : quad = fun w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦
            (1 / 2 : ℝ) * ‖w‖ ^ 2 + (D.γ α idx : ℝ) := by
          funext w
          simp only [quad, EuclideanSpace.real_norm_sq_eq]
        rw [hq_norm]
        have hd := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (1 / 2 : ℝ)).add_const
          (D.γ α idx : ℝ)
        have hd' : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦
            (1 / 2 : ℝ) * ‖w‖ ^ 2 + (D.γ α idx : ℝ)) (innerSL ℝ z) z := by
          refine hd.congr_fderiv ?_
          ext w
          simp
        rw [hd'.fderiv]
      have hρ_nhds : ∀ᶠ y in 𝓝 q, D.ρ α y = 1 :=
        (eventually_nhdsSet_iff_forall.mp (D.hρ_one α)) q hq_cl
      have hφ_cont : ContinuousAt (fun z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦
          ((D.φ α).symm z).1) (D.φ α ⟨q, hq⟩) :=
        continuous_subtype_val.continuousAt.comp (D.φ α).symm.continuous.continuousAt
      have hev_eq : (fun z ↦ D.chartComp α D.f z idx) =ᶠ[𝓝 (D.φ α ⟨q, hq⟩)] quad := by
        have hφ_val : ((D.φ α).symm (D.φ α ⟨q, hq⟩)).1 = q := by simp
        have hev_ρ : ∀ᶠ z in 𝓝 (D.φ α ⟨q, hq⟩), D.ρ α ((D.φ α).symm z).1 = 1 :=
          hφ_cont.tendsto.eventually (hφ_val.symm ▸ hρ_nhds)
        filter_upwards [hev_ρ] with z hz
        rw [D.chartComp_f_eq_psi α z]
        have hval : D.f ((D.φ α).symm z).1 = (D.ψ.symm (D.eta α z) : P) := by
          rw [D.hf_on_U α ((D.φ α).symm z), hz, one_smul, (D.φ α).apply_symm_apply z]
          rfl
        have hψ : D.ψ ⟨D.f ((D.φ α).symm z).1, D.f_mem_V _⟩ = D.eta α z := by
          apply D.ψ.symm.injective
          ext1
          exact (congrArg Subtype.val (D.ψ.symm_apply_apply _)).trans hval
        rw [hψ, D.eta_def]
        change (if (idx : ℕ) = Module.finrank ℝ F - 1 then _ else _) = quad z
        rw [ite_eq_left rfl]
      have hloc_c2 : ContDiffAt ℝ 2 (fun z ↦ D.chartComp α D.f z idx) (D.φ α ⟨q, hq⟩) :=
        (hquad_cd.contDiffAt.of_le (by simp)).congr_of_eventuallyEq hev_eq
      rw [hessianMatrix_posDef_iff hloc_c2]
      intro v hv
      have hd2_eq : fderiv ℝ (fderiv ℝ (fun z ↦ D.chartComp α D.f z idx)) (D.φ α ⟨q, hq⟩) =
          fderiv ℝ (fderiv ℝ quad) (D.φ α ⟨q, hq⟩) :=
        (hev_eq.fderiv (𝕜 := ℝ)).fderiv_eq
      rw [hd2_eq, hquad_fderiv, (innerSL ℝ).hasFDerivAt.fderiv, innerSL_apply_apply,
        real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hv)
  · refine Or.inr ⟨Set.mem_iInter.mpr fun α hqα ↦ hcl ⟨α, hqα⟩, D.f_mem_V q⟩

/-- Nonemptiness of the Step 2 open neighborhood `openU`, witnessed by `f`. -/
theorem nonempty_openU [T2Space P] (D : ExhaustionBumpFamily IN IP N P) : D.openU.Nonempty :=
  ⟨D.f, D.f_mem_openU⟩

/-- Every map `g ∈ openU` maps all of `N` into the target coordinate open neighborhood `V`. -/
lemma mapsTo_V_of_mem_openU [T2Space P] (D : ExhaustionBumpFamily IN IP N P)
    {g : C^∞⟮IN, N; IP, P⟯} (hg : g ∈ D.openU) (y : N) : g y ∈ D.V := by
  rcases hg y with hU | hV
  · obtain ⟨α, hα⟩ := Set.mem_iUnion.mp hU
    exact (D.jetExt_mem_chartJetOpen_iff α g y).mp hα |>.2.1
  · exact hV.2

/-- For any `g ∈ openU` and `q ∈ closure (U' α)`, the $2$-jet `j^2 g(q)` lies in `chartJetOpen α`.
-/
lemma mem_chartJetOpen_of_mem_openU_of_mem_closure_U' [T2Space P]
    (D : ExhaustionBumpFamily IN IP N P) {g : C^∞⟮IN, N; IP, P⟯} (hg : g ∈ D.openU)
    (α : ℕ) {q : N} (hq : q ∈ closure (D.U' α)) :
    Manifold.jetExt IN IP 2 g q ∈ D.chartJetOpen α := by
  rcases hg q with hU | hV
  · obtain ⟨β, hβ⟩ := Set.mem_iUnion.mp hU
    have hqβ : q ∈ D.U β := (D.jetExt_mem_chartJetOpen_iff β g q).mp hβ |>.1
    have hqα : q ∈ D.U α := D.hU'_closure_sub α hq
    have hαβ : α = β := D.eq_of_mem_U_of_mem_U hqα hqβ
    rwa [hαβ]
  · exact False.elim (Set.mem_iInter.mp hV.1 α hq)

private lemma isTopologicallyCriticalPoint_chartComp_iff (D : ExhaustionBumpFamily IN IP N P)
    (α : ℕ) {g : C^∞⟮IN, N; IP, P⟯} (hgV : ∀ y : N, g y ∈ D.V)
    (x₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    Manifold.IsTopologicallyCriticalPoint (D.chartComp α g) x₀ ↔
      Manifold.IsTopologicallyCriticalPoint (g : N → P) ((D.φ α).symm x₀).1 := by
  have heq : ((Subtype.val : D.V → P) ∘ (D.ψ.symm.toHomeomorph ∘ D.chartComp α g)) =
      ((D.U α : Set N).domRestrict g ∘ ((D.φ α).symm.toHomeomorph : _ → D.U α)) := by
    funext x
    simp only [Function.comp_apply, chartComp,
      opensDiffeomorphToChart_extend IP D.V D.ψ (hgV _),
      ContinuousLinearEquiv.symm_apply_apply, Diffeomorph.coe_toHomeomorph,
      D.ψ.symm_apply_apply, Set.domRestrict_apply]
  have h1 : Manifold.IsTopologicallyCriticalPoint
      ((Subtype.val : D.V → P) ∘ (D.ψ.symm.toHomeomorph ∘ D.chartComp α g)) x₀ ↔
      Manifold.IsTopologicallyCriticalPoint (D.chartComp α g) x₀ :=
    (D.V.isOpen.isOpenEmbedding_subtypeVal.isTopologicallyCriticalPoint_comp_iff
      (f := D.ψ.symm.toHomeomorph ∘ D.chartComp α g)).trans
      (D.ψ.symm.toHomeomorph.isTopologicallyCriticalPoint_comp_iff (D.chartComp α g) x₀)
  have h2 : Manifold.IsTopologicallyCriticalPoint
      ((D.U α : Set N).domRestrict g ∘ ((D.φ α).symm.toHomeomorph : _ → D.U α)) x₀ ↔
      Manifold.IsTopologicallyCriticalPoint (g : N → P) ((D.φ α).symm x₀).1 := by
    rw [(D.φ α).symm.toHomeomorph.isTopologicallyCriticalPoint_comp_right_iff]
    exact Manifold.isTopologicallyCriticalPoint_restrict_iff (D.U α).isOpen ((D.φ α).symm x₀).2
  rw [← h1, heq, h2]

private lemma exists_rat_vec_avoiding_finset (D : ExhaustionBumpFamily IN IP N P)
    (S : Finset ℕ) (y₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) {ε : ℝ} (hε : 0 < ε) :
    ∃ α : ℕ, α ∉ S ∧
      ‖WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ F) ↦ (D.γ α i : ℝ)) - y₀‖ < ε := by
  let p := Module.finrank ℝ F
  have hp : 1 ≤ p := D.one_le_finrank_target
  let idx : Fin p := ⟨0, hp⟩
  let bad : Finset (EuclideanSpace ℝ (Fin p)) :=
    S.image (fun α ↦ WithLp.toLp 2 (fun i : Fin p ↦ (D.γ α i : ℝ)))
  let v₀ : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single idx (1 : ℝ)
  have hv₀_norm : ‖v₀‖ = 1 := by simp [v₀]
  let line : ℝ → EuclideanSpace ℝ (Fin p) := fun t ↦ y₀ + t • v₀
  have hline_inj : Function.Injective line := fun t₁ t₂ h ↦ by
    have h1 : (t₁ - t₂) • v₀ = 0 := by
      have := sub_eq_zero.mpr h
      simpa [line, sub_smul, add_sub_add_left_eq_sub] using this
    rcases smul_eq_zero.mp h1 with hsub | hv0
    · exact sub_eq_zero.mp hsub
    · exfalso
      have := congrArg norm hv0
      simp [hv₀_norm] at this
  have hdiff_ne : ((line '' Set.Ioo (0 : ℝ) (ε / 2)) \ (bad : Set _)).Nonempty :=
    (((Set.Ioo_infinite (half_pos hε)).image hline_inj.injOn).sdiff bad.finite_toSet).nonempty
  obtain ⟨y₁, ⟨t, ht, rfl⟩, hy₁_not_bad⟩ := hdiff_ne
  have hy₁_ball : line t ∈ Metric.ball y₀ ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [line, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le, hv₀_norm,
      mul_one]
    linarith [ht.2]
  have hopen_diff : IsOpen (Metric.ball y₀ ε \ (bad : Set _)) :=
    Metric.isOpen_ball.sdiff bad.finite_toSet.isClosed
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.isOpen_iff.mp hopen_diff (line t) ⟨hy₁_ball, hy₁_not_bad⟩
  let step : ℝ := δ / ((p : ℝ) + 1)
  have hstep_pos : 0 < step := by positivity
  have hrat_ex : ∀ i : Fin p, ∃ q : ℚ, |(q : ℝ) - line t i| < step := fun i ↦ by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show line t i - step < line t i + step by linarith)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose qvec hqvec using hrat_ex
  let α : ℕ := D.γ.symm qvec
  have hγ_α : D.γ α = qvec := D.γ.apply_symm_apply qvec
  let w : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (fun i : Fin p ↦ (D.γ α i : ℝ))
  have hw_dist : w ∈ Metric.ball (line t) δ := by
    rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_lt' hδ_pos]
    have hsum_le : ∑ i : Fin p, ‖(w - line t) i‖ ^ 2 ≤ (p : ℝ) * step ^ 2 := by
      calc ∑ i : Fin p, ‖(w - line t) i‖ ^ 2
          ≤ ∑ _i : Fin p, step ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hi : |(qvec i : ℝ) - line t i| < step := hqvec i
            have hwi : ‖(w - line t) i‖ = |(qvec i : ℝ) - line t i| := by
              simp [w, hγ_α, Real.norm_eq_abs]
            rw [hwi]
            exact sq_le_sq.mpr (by rw [abs_of_pos hstep_pos, abs_abs]; exact hi.le)
        _ = (p : ℝ) * step ^ 2 := by simp
    have hp_lt : (p : ℝ) * step ^ 2 < δ ^ 2 := by
      have hp1 : (p : ℝ) < ((p : ℝ) + 1) ^ 2 := by nlinarith
      have hden : (0 : ℝ) < ((p : ℝ) + 1) ^ 2 := by positivity
      calc (p : ℝ) * step ^ 2
          = ((p : ℝ) / ((p : ℝ) + 1) ^ 2) * δ ^ 2 := by
            dsimp only [step]
            field_simp [hden.ne']
        _ < 1 * δ ^ 2 := by
            refine mul_lt_mul_of_pos_right ?_ (sq_pos_of_pos hδ_pos)
            exact (div_lt_one hden).mpr hp1
        _ = δ ^ 2 := one_mul _
    exact hsum_le.trans_lt hp_lt
  have hw_in := hδ_sub hw_dist
  refine ⟨α, fun hαS ↦ hw_in.2 ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨α, hαS, rfl⟩
  · simpa [Metric.mem_ball, dist_eq_norm] using hw_in.1

/-- **Lemma 3.1.** For every smooth map $g \in \mathscr{U}$, we have
$g(N) \subseteq V$ and there exists a sequence $\{q_\alpha'\}_{\alpha \in \mathbb{N}}$ in $N$ such
that each $q_\alpha' \in U_\alpha'$ is a topologically critical point of $g$ and
$\{g(q_\alpha') \mid \alpha \in \mathbb{N}\}$ is dense in $V$. -/
theorem lemma_3_1 [T2Space P] (D : ExhaustionBumpFamily IN IP N P)
    {g : C^∞⟮IN, N; IP, P⟯} (hg : g ∈ D.openU) :
    ∃ (hgV : ∀ y : N, g y ∈ D.V) (q' : ℕ → N),
      (∀ α : ℕ, q' α ∈ D.U' α ∧ Manifold.IsTopologicallyCriticalPoint (g : N → P) (q' α)) ∧
      Dense (Set.range fun α : ℕ ↦ (⟨g (q' α), hgV (q' α)⟩ : D.V)) := by
  have hgV : ∀ y : N, g y ∈ D.V := D.mapsTo_V_of_mem_openU hg
  let p := Module.finrank ℝ F
  have hp : 1 ≤ p := D.one_le_finrank_target
  let idx : Fin p := ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩
  have hcrit_ex : ∀ α : ℕ, ∃ q'α ∈ D.U' α,
      Manifold.IsTopologicallyCriticalPoint (g : N → P) q'α := fun α ↦ by
    have hf_quad : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (D.r α),
        D.chartComp α D.f x idx =
          (1 / 2 : ℝ) * (∑ i : Fin (Module.finrank ℝ E), (x i) ^ 2) + (D.γ α idx : ℝ) := by
      intro x hx
      rw [D.chartComp_f_eq_eta α hx, D.eta_def]
      change (if (idx : ℕ) = Module.finrank ℝ F - 1 then _ else _) = _
      rw [ite_eq_left rfl]
    have hg_cd : ContDiffOn ℝ ∞ (D.chartComp α g)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (D.r α)) :=
      D.contDiffOn_chartComp α g (fun x _ ↦ hgV _)
    have hbound : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (D.r α),
        √(∑ i : Fin (Module.finrank ℝ E),
          (fderiv ℝ (fun y ↦ D.chartComp α D.f y idx) x (EuclideanSpace.single i 1) -
            fderiv ℝ (fun y ↦ D.chartComp α g y idx) x (EuclideanSpace.single i 1)) ^ 2) <
          D.r α / 2 := by
      intro x hx
      have hx_img : x ∈ D.φ α '' ((↑) ⁻¹' D.U' α) := by rwa [D.hU'_ball α]
      obtain ⟨y, hyU', rfl⟩ := hx_img
      have hjet := D.mem_chartJetOpen_of_mem_openU_of_mem_closure_U' hg α (subset_closure hyU')
      exact ((D.jetExt_mem_chartJetOpen_iff α g y.1).mp hjet).2.2.2.1
    obtain ⟨x₀, hx₀, _, hpos_imp⟩ :=
      lemma_2_3 hp (D.hr_pos α) (D.γ α idx : ℝ) hf_quad hg_cd hbound
    have hx₀_img : x₀ ∈ D.φ α '' ((↑) ⁻¹' D.U' α) := by rwa [D.hU'_ball α]
    obtain ⟨q'α, hq'α_U', rfl⟩ := hx₀_img
    have hjet := D.mem_chartJetOpen_of_mem_openU_of_mem_closure_U' hg α (subset_closure hq'α_U')
    have hpos := ((D.jetExt_mem_chartJetOpen_iff α g q'α.1).mp hjet).2.2.2.2
    refine ⟨q'α.1, hq'α_U', ?_⟩
    have hcrit_x₀ := (D.isTopologicallyCriticalPoint_chartComp_iff α hgV (D.φ α q'α)).mp
      (hpos_imp hpos)
    simpa only [(D.φ α).symm_apply_apply] using hcrit_x₀
  choose q' hq'_U' hq'_crit using hcrit_ex
  refine ⟨hgV, q', fun α ↦ ⟨hq'_U' α, hq'_crit α⟩, ?_⟩
  rw [dense_iff_inter_open]
  intro U_V hU_V_open ⟨y_v, hy_v⟩
  let W_coord : Set (EuclideanSpace ℝ (Fin p)) := D.ψ.symm ⁻¹' U_V
  have hW_open : IsOpen W_coord := hU_V_open.preimage D.ψ.symm.continuous
  let y₀ : EuclideanSpace ℝ (Fin p) := D.ψ y_v
  have hy₀ : y₀ ∈ W_coord := by
    change D.ψ.symm (D.ψ y_v) ∈ U_V
    rwa [D.ψ.symm_apply_apply]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW_open y₀ hy₀
  obtain ⟨α₁, hα₁⟩ := tendsto_atTop_atTop.mp D.hR_tendsto (3 / ε + 1)
  obtain ⟨α₂, hα₂⟩ :=
    Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp D.hr_tendsto (ε / 3) (by positivity))
  obtain ⟨α₃, hα₃_not_mem, hα₃_rat⟩ :=
    D.exists_rat_vec_avoiding_finset (Finset.range (max α₁ α₂ + 1)) y₀ (by positivity : 0 < ε / 3)
  have hα₁_le : α₁ ≤ α₃ := by
    have : ¬ α₃ < max α₁ α₂ + 1 := by simpa [Finset.mem_range] using hα₃_not_mem
    omega
  have hα₂_le : α₂ ≤ α₃ := by
    have : ¬ α₃ < max α₁ α₂ + 1 := by simpa [Finset.mem_range] using hα₃_not_mem
    omega
  have hq'α₃_U : q' α₃ ∈ D.U α₃ := D.U'_sub_U α₃ (hq'_U' α₃)
  have hjet₃ := D.mem_chartJetOpen_of_mem_openU_of_mem_closure_U' hg α₃
    (subset_closure (hq'_U' α₃))
  have hterm1 :
      ‖D.ψ ⟨g (q' α₃), hgV (q' α₃)⟩ - D.ψ ⟨D.f (q' α₃), D.f_mem_V (q' α₃)⟩‖ < ε / 3 := by
    have h1 := ((D.jetExt_mem_chartJetOpen_iff α₃ g (q' α₃)).mp hjet₃).2.2.1
    rw [norm_sub_rev] at h1
    have h2 : D.delta (q' α₃) < (D.R α₃)⁻¹ := D.delta_lt_inv_R hq'α₃_U
    have hR_gt : 3 / ε < D.R α₃ := by linarith [hα₁ α₃ hα₁_le]
    have h3 : (D.R α₃)⁻¹ < ε / 3 := by
      have hinv := inv_strictAnti₀ (by positivity : 0 < 3 / ε) hR_gt
      rwa [inv_div] at hinv
    exact h1.trans (h2.trans h3)
  have hterm2 : ‖D.ψ ⟨D.f (q' α₃), D.f_mem_V (q' α₃)⟩ -
      D.ψ ⟨D.f (D.q α₃), D.f_mem_V (D.q α₃)⟩‖ < ε / 3 := by
    let q'U : D.U α₃ := ⟨q' α₃, hq'α₃_U⟩
    have hf1 : D.ψ ⟨D.f (q' α₃), D.f_mem_V (q' α₃)⟩ = D.eta α₃ (D.φ α₃ q'U) :=
      D.f_on_U'_eq α₃ (y := q'U) (subset_closure (hq'_U' α₃))
    have hf2 : D.ψ ⟨D.f (D.q α₃), D.f_mem_V (D.q α₃)⟩ =
        WithLp.toLp 2 (fun i : Fin p ↦ (D.γ α₃ i : ℝ)) := D.f_at_q_eq_gamma α₃
    rw [hf1, hf2]
    let c : ℝ := (1 / 2 : ℝ) * ∑ j : Fin (Module.finrank ℝ E), (D.φ α₃ q'U j) ^ 2
    have hc_nonneg : 0 ≤ c := by positivity
    have hnorm_eq : ‖D.eta α₃ (D.φ α₃ q'U) -
        WithLp.toLp 2 (fun i : Fin p ↦ (D.γ α₃ i : ℝ))‖ = c := by
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ i : Fin p,
          ‖(D.eta α₃ (D.φ α₃ q'U) - WithLp.toLp 2 (fun i : Fin p ↦ (D.γ α₃ i : ℝ))) i‖ ^ 2 =
          c ^ 2 := by
        rw [Finset.sum_eq_single idx]
        · have hidx : (idx : ℕ) = Module.finrank ℝ F - 1 := rfl
          change ‖(if (idx : ℕ) = Module.finrank ℝ F - 1 then c + (D.γ α₃ idx : ℝ)
            else (D.γ α₃ idx : ℝ)) - (D.γ α₃ idx : ℝ)‖ ^ 2 = c ^ 2
          rw [ite_eq_left hidx, add_sub_cancel_right, Real.norm_eq_abs, sq_abs]
        · intro i _ hi
          have hne : (i : ℕ) ≠ Module.finrank ℝ F - 1 := fun h ↦ hi (Fin.ext h)
          change ‖(if (i : ℕ) = Module.finrank ℝ F - 1 then c + (D.γ α₃ i : ℝ)
            else (D.γ α₃ i : ℝ)) - (D.γ α₃ i : ℝ)‖ ^ 2 = 0
          rw [ite_eq_right hne, sub_self, norm_zero, zero_pow two_ne_zero]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ idx))
      rw [hsum, Real.sqrt_sq hc_nonneg]
    have hφ_mem : D.φ α₃ q'U ∈ Metric.ball 0 (D.r α₃) := by
      rw [← D.hU'_ball α₃]
      exact ⟨q'U, hq'_U' α₃, rfl⟩
    have hφ_norm : ‖D.φ α₃ q'U‖ < D.r α₃ := by
      simpa [Metric.mem_ball, dist_zero_right] using hφ_mem
    have hr_lt1 : D.r α₃ < 1 := D.hr_lt_one α₃
    have hr_pos : 0 < D.r α₃ := D.hr_pos α₃
    have hc_lt_r : c < D.r α₃ := by
      have hsq : ∑ j : Fin (Module.finrank ℝ E), (D.φ α₃ q'U j) ^ 2 = ‖D.φ α₃ q'U‖ ^ 2 := by
        simp [EuclideanSpace.real_norm_sq_eq]
      have h1 : ‖D.φ α₃ q'U‖ ^ 2 < D.r α₃ ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hr_pos]; exact hφ_norm)
      have h2 : D.r α₃ ^ 2 < D.r α₃ := by nlinarith
      dsimp only [c]
      rw [hsq]
      linarith
    have hr_eps : D.r α₃ < ε / 3 := by
      have h := hα₂ α₃ hα₂_le
      rwa [Real.dist_eq, sub_zero, abs_of_pos hr_pos] at h
    exact hnorm_eq.le.trans_lt (hc_lt_r.trans hr_eps)
  have hterm3 : ‖WithLp.toLp 2 (fun i : Fin p ↦ (D.γ α₃ i : ℝ)) - y₀‖ < ε / 3 := hα₃_rat
  have htot : ‖D.ψ ⟨g (q' α₃), hgV (q' α₃)⟩ - y₀‖ < ε := by
    have htri : D.ψ ⟨g (q' α₃), hgV (q' α₃)⟩ - y₀ =
        (D.ψ ⟨g (q' α₃), hgV (q' α₃)⟩ - D.ψ ⟨D.f (q' α₃), D.f_mem_V (q' α₃)⟩) +
        ((D.ψ ⟨D.f (q' α₃), D.f_mem_V (q' α₃)⟩ - D.ψ ⟨D.f (D.q α₃), D.f_mem_V (D.q α₃)⟩) +
        (WithLp.toLp 2 (fun i : Fin p ↦ (D.γ α₃ i : ℝ)) - y₀)) := by
      rw [D.f_at_q_eq_gamma α₃]
      abel
    rw [htri]
    calc ‖(D.ψ ⟨g (q' α₃), hgV (q' α₃)⟩ - D.ψ ⟨D.f (q' α₃), D.f_mem_V (q' α₃)⟩) +
          ((D.ψ ⟨D.f (q' α₃), D.f_mem_V (q' α₃)⟩ - D.ψ ⟨D.f (D.q α₃), D.f_mem_V (D.q α₃)⟩) +
          (WithLp.toLp 2 (fun i : Fin p ↦ (D.γ α₃ i : ℝ)) - y₀))‖
        ≤ ‖D.ψ ⟨g (q' α₃), hgV (q' α₃)⟩ - D.ψ ⟨D.f (q' α₃), D.f_mem_V (q' α₃)⟩‖ +
          ‖(D.ψ ⟨D.f (q' α₃), D.f_mem_V (q' α₃)⟩ - D.ψ ⟨D.f (D.q α₃), D.f_mem_V (D.q α₃)⟩) +
          (WithLp.toLp 2 (fun i : Fin p ↦ (D.γ α₃ i : ℝ)) - y₀)‖ := norm_add_le _ _
      _ ≤ ‖D.ψ ⟨g (q' α₃), hgV (q' α₃)⟩ - D.ψ ⟨D.f (q' α₃), D.f_mem_V (q' α₃)⟩‖ +
          (‖D.ψ ⟨D.f (q' α₃), D.f_mem_V (q' α₃)⟩ - D.ψ ⟨D.f (D.q α₃), D.f_mem_V (D.q α₃)⟩‖ +
          ‖WithLp.toLp 2 (fun i : Fin p ↦ (D.γ α₃ i : ℝ)) - y₀‖) := by
          gcongr
          exact norm_add_le _ _
      _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
      _ = ε := by ring
  have hmem_W : D.ψ ⟨g (q' α₃), hgV (q' α₃)⟩ ∈ W_coord :=
    hball (by simpa [Metric.mem_ball, dist_eq_norm] using htot)
  have hmem_UV : (⟨g (q' α₃), hgV (q' α₃)⟩ : D.V) ∈ U_V := by
    have : D.ψ.symm (D.ψ ⟨g (q' α₃), hgV (q' α₃)⟩) ∈ U_V := hmem_W
    rwa [D.ψ.symm_apply_apply] at this
  exact ⟨⟨g (q' α₃), hgV (q' α₃)⟩, hmem_UV, ⟨α₃, rfl⟩⟩

end Step2

end ExhaustionBumpFamily

end Papers.arxiv_2301_01553
