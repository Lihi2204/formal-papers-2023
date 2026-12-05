module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex S. Arvanitakis, "Topological defects
   as lagrangian correspondences", arXiv:2301.04143 (v1), https://arxiv.org/abs/2301.04143v1, DOI:
   https://doi.org/10.1103/PhysRevD.107.066016. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04143.CanonicalExamples
import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Correspondence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Transversality Failure, Coisotropic Reduction, and Errata Witnesses

Formalizes Section 5's transversality failure, Hamiltonian-flow perturbation, and coisotropic
reduction (`arXivV3.tex:276-278`) together with formal counterexamples and non-vacuity witnesses for
the two sign errata (`arXivV3.tex:212, 274`) of `arXiv:2301.04143v1`
(`arXivV3.tex`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_04143.not_transverse_zeroMomentumLocusParam_self`,
  `Papers.arxiv_2301_04143.isLagrangianCorrespondence_perturbedZeroMomentum`,
  `Papers.arxiv_2301_04143.transverse_perturbedZeroMomentum_zeroMomentum`, and
  `Papers.arxiv_2301_04143.isLagrangianCorrespondence_relComp_perturbedZeroMomentum`: failure of
  transversality for `(L_0, L_0)` and restoration by Hamiltonian flow perturbation
  (`arXivV3.tex:276`).
* `Papers.arxiv_2301_04143.isLagrangianCorrespondence_coisotropic_left`,
  `Papers.arxiv_2301_04143.exists_adapted_potential_coisotropic_reduced_defect`, and
  `Papers.arxiv_2301_04143.exists_adapted_potential_hyperplane_reduced_defect`: coisotropic
  reduction topological defects (`arXivV3.tex:278`) and concrete hyperplane realization.
* `Papers.arxiv_2301_04143.counterexample_eq18_sign_arXivV3_line212` and
  `Papers.arxiv_2301_04143.counterexample_timeDep_sign_arXivV3_line274`: explicit `C^∞`
  counterexamples on `CotangentBundle 𝓘(ℝ) ℝ` to the printed signs at `arXivV3.tex:212, 274`.
* `Papers.arxiv_2301_04143.nonvacuity_timeIndep_topologicalDefect_cotangent` and
  `Papers.arxiv_2301_04143.nonvacuity_timeDep_topologicalDefect_cotangent`: joint non-vacuity
  witnesses for the repaired topological defect theorems on `CotangentBundle 𝓘(ℝ) ℝ`.

## Formalization Notes

* `counterexample_eq18_sign_arXivV3_line212`: explicit `C^∞` counterexample on
  `CotangentBundle 𝓘(ℝ) ℝ` satisfying all standing hypotheses of `eq. (18)` (`arXivV3.tex:212`)
  with `dS/dt₁₂ = 1 ≠ h₁ - h₂ = -1`.
* `counterexample_timeDep_sign_arXivV3_line274`: explicit `C^∞` counterexample on
  `CotangentBundle 𝓘(ℝ) ℝ` satisfying all standing hypotheses of `arXivV3.tex:274` with
  `dS/dt₁₂ = 0` and `h₂ = -1 ≠ h₁ + ∂S^D₁₂/∂t₁₂ = 1`.
-/

public noncomputable section

open Bundle Filter Manifold MeasureTheory Module Set TopologicalSpace Topology
open scoped ContDiff Interval Manifold

namespace Papers.arxiv_2301_04143

open TauCeti

private lemma contMDiff_prod_of_contDiff {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ F :=
  contMDiff_iff.2 ⟨hF.continuous, fun _ _ ↦ hF.contDiffOn⟩

section

local notation "IR" => ModelWithCorners.prod 𝓘(ℝ) 𝓘(ℝ, ℝ →L[ℝ] ℝ)
local notation "TR" => TauCeti.CotangentBundle 𝓘(ℝ) ℝ
local notation "IR2" => ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ) 𝓘(ℝ, ℝ →L[ℝ] ℝ)) (ModelWithCorners.prod 𝓘(ℝ) 𝓘(ℝ, ℝ →L[ℝ] ℝ))
local notation "TR2" => TauCeti.CotangentBundle 𝓘(ℝ) ℝ × TauCeti.CotangentBundle 𝓘(ℝ) ℝ
local notation "ωR" => TauCeti.CotangentBundle.symplecticForm 𝓘(ℝ) ℝ

private lemma contMDiff_cotangentEvalOne : ContMDiff IR 𝓘(ℝ) ∞ (fun z : TR ↦ z.2 (1 : ℝ)) := by
  intro z₀; rw [contMDiffAt_iff]
  let L : ℝ × (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ →L[ℝ] ℝ))
  have heq : (fun z : TR ↦ z.2 (1 : ℝ)) = fun z ↦ L (extChartAt IR z₀ z) := funext fun z ↦ by
    rw [TauCeti.CotangentBundle.extChartAt_apply]; simp [L, TangentBundle.symmL_model_space]; rfl
  have hfun : (fun w : ℝ × (ℝ →L[ℝ] ℝ) ↦ ((extChartAt IR z₀).symm w).2 (1 : ℝ)) = L :=
    funext fun w ↦ by
      rw [TauCeti.CotangentBundle.extChartAt_symm_apply z₀ w.2 (by simp)]; simp [L]; rfl
  refine ⟨heq ▸ L.continuous.continuousAt.comp (continuousAt_extChartAt (I := IR) z₀), ?_⟩
  change ContDiffWithinAt ℝ ∞ ((fun z : TR ↦ z.2 (1 : ℝ)) ∘ (extChartAt IR z₀).symm) _ _
  simp only [Function.comp_def, hfun]; exact L.contDiff.contDiffWithinAt

private lemma cotangentReal_eq_of_snd_one {a b : TR} (hp : a.proj = b.proj)
    (h : a.2 (1 : ℝ) = b.2 (1 : ℝ)) : a = b :=
  TauCeti.CotangentBundle.ext hp fun v ↦ by
    let φ : ℝ →L[ℝ] ℝ := a.2; let ψ : ℝ →L[ℝ] ℝ := b.2; let r : ℝ := v
    exact ((congrArg φ (mul_one r).symm).trans (map_smul φ r 1)).trans
      ((congrArg (r • ·) h).trans (((congrArg ψ (mul_one r).symm).trans (map_smul ψ r 1)).symm))

/-! ### 1. Transversality Failure, Perturbation, and Coisotropic Reduction -/

section TransversalityAndReduction

/-- **Non-transverse pair (`arXivV3.tex:276`)**: composing `L₀ = {p = p₂ = 0}` with itself
fails transversality at `((0, 0), (0, 0))` (indeed at every fiber-product point) because both
tangent projections lie in the 1-dimensional tangent line of `realZeroSection`. -/
theorem not_transverse_zeroMomentumLocusParam_self :
    ¬ (∀ p : (ℝ × ℝ) × (ℝ × ℝ),
      (zeroMomentumLocusParam p.1).2 = (zeroMomentumLocusParam p.2).1 →
      (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) IR (fun q ↦ (zeroMomentumLocusParam q).2) p.1).range ⊔
        (((tangentSpaceCast IR (zeroMomentumLocusParam p.2).1
          (zeroMomentumLocusParam p.1).2).toContinuousLinearMap).comp
          (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) IR (fun q ↦ (zeroMomentumLocusParam q).1)
            p.2)).range = ⊤) := by
  intro h
  have htop := h ((0, 0), (0, 0)) (by simp [zeroMomentumLocusParam_apply])
  rw [zeroMomentumLocusParam_def] at htop
  dsimp only at htop
  have h1 : (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) IR (fun q : ℝ × ℝ ↦ realZeroSection q.2) (0, 0)).range ≤
      (mfderiv 𝓘(ℝ) IR realZeroSection 0).range := by
    rintro _ ⟨v, rfl⟩
    rw [show (fun q : ℝ × ℝ ↦ realZeroSection q.2) = realZeroSection ∘ Prod.snd from rfl,
      mfderiv_comp (0, 0) ((isSmoothEmbedding_realZeroSection.contMDiff 0).mdifferentiableAt
        (by simp)) mdifferentiableAt_snd]
    exact ⟨mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) Prod.snd (0, 0) v, rfl⟩
  have h2 : (((tangentSpaceCast IR (realZeroSection 0)
      (realZeroSection 0)).toContinuousLinearMap).comp (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) IR
      (fun q : ℝ × ℝ ↦ realZeroSection q.1) (0, 0))).range ≤
      (mfderiv 𝓘(ℝ) IR realZeroSection 0).range := by
    rintro _ ⟨v, rfl⟩
    rw [show (fun q : ℝ × ℝ ↦ realZeroSection q.1) = realZeroSection ∘ Prod.fst from rfl,
      mfderiv_comp (0, 0) ((isSmoothEmbedding_realZeroSection.contMDiff 0).mdifferentiableAt
        (by simp)) mdifferentiableAt_fst,
      show (tangentSpaceCast IR (realZeroSection 0) (realZeroSection 0)).toContinuousLinearMap =
        ContinuousLinearMap.id ℝ _ from rfl, ContinuousLinearMap.id_comp]
    exact ⟨mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) Prod.fst (0, 0) v, rfl⟩
  have hle : (mfderiv 𝓘(ℝ) IR realZeroSection 0).range = ⊤ :=
    top_le_iff.mp (htop.symm.le.trans (sup_le h1 h2))
  have hfr_top : finrank ℝ (⊤ : Submodule ℝ (TangentSpace IR (realZeroSection 0))) = 2 := by
    rw [finrank_top, finrank_tangentSpace, finrank_prod,
      ContinuousLinearMap.dual_finrank_eq, finrank_self]
  have hfr_rng : finrank ℝ (mfderiv 𝓘(ℝ) IR realZeroSection 0).range ≤ 1 := by
    calc finrank ℝ (mfderiv 𝓘(ℝ) IR realZeroSection 0).range
        ≤ finrank ℝ (TangentSpace 𝓘(ℝ) (0 : ℝ)) :=
          LinearMap.finrank_range_le (mfderiv 𝓘(ℝ) IR realZeroSection 0).toLinearMap
      _ = 1 := by rw [finrank_tangentSpace, finrank_self]
  rw [hle, hfr_top] at hfr_rng; norm_num at hfr_rng

private lemma cotangentCoordDiffeo_contMDiff :
    ContMDiff IR (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (fun z : TR ↦ (z.proj, z.2 (1 : ℝ))) :=
  (contMDiff_proj _).prodMk contMDiff_cotangentEvalOne

private def cotangentCoordInv (q : ℝ × ℝ) : TR :=
  TotalSpace.mk' (ℝ →L[ℝ] ℝ) q.1 (q.2 • ContinuousLinearMap.id ℝ ℝ)

private lemma cotangentCoordInv_eq_generatingSource :
    cotangentCoordInv =
      TauCeti.CotangentBundle.generatingSource 𝓘(ℝ) (fun q : ℝ × ℝ ↦ q.1 * q.2) := by
  funext q
  refine (cotangentReal_eq_of_snd_one (TauCeti.CotangentBundle.proj_generatingSource
    (I := 𝓘(ℝ)) (S := fun p : ℝ × ℝ ↦ p.1 * p.2) q) ?_).symm
  have hs := generatingCorrespondence_real_fst_snd_one (fun p : ℝ × ℝ ↦ p.1 * p.2) q.1 q.2
  rw [TauCeti.CotangentBundle.generatingCorrespondence_apply] at hs
  have hd : deriv (fun u ↦ u * q.2) q.1 = q.2 := by simp
  rw [hd] at hs
  exact hs.trans (by
    change q.2 = (q.2 • ContinuousLinearMap.id ℝ ℝ) (1 : ℝ)
    simp)

private lemma contMDiff_cotangentCoordInv :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) IR ∞ cotangentCoordInv :=
  cotangentCoordInv_eq_generatingSource ▸
    TauCeti.CotangentBundle.contMDiff_generatingSource
      (contMDiff_prod_of_contDiff (contDiff_fst.mul contDiff_snd))

private def cotangentCoordDiffeo : TR ≃ₘ^∞⟮IR, 𝓘(ℝ).prod 𝓘(ℝ)⟯ ℝ × ℝ where
  toFun z := (z.proj, z.2 (1 : ℝ))
  invFun := cotangentCoordInv
  left_inv z := cotangentReal_eq_of_snd_one rfl (by
    change (z.2 (1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) = z.2 (1 : ℝ); simp)
  right_inv q := Prod.ext rfl (by
    change (q.2 • ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) = q.2; simp)
  contMDiff_toFun := cotangentCoordDiffeo_contMDiff
  contMDiff_invFun := contMDiff_cotangentCoordInv

/-- **Hamiltonian-flow perturbation preserves Lagrangian correspondence (`arXivV3.tex:276`)**:
`L_{ε F} = type1HamiltonianFlow (x * x₂) ε ∘ L_0` is a Lagrangian correspondence for every
`ε : ℝ`. -/
theorem isLagrangianCorrespondence_perturbedZeroMomentum (ε : ℝ) :
    IsLagrangianCorrespondence
      (TauCeti.CotangentBundle.isSymplectic_symplecticForm
        (I := 𝓘(ℝ)) (M := ℝ)).isNondegenerate
      (TauCeti.CotangentBundle.isSymplectic_symplecticForm
        (I := 𝓘(ℝ)) (M := ℝ)).isNondegenerate
      (𝓘(ℝ).prod 𝓘(ℝ)) (fun q ↦
        type1HamiltonianFlow sDualMaxwellGenerating contDiff_sDualMaxwellGenerating ε
          (zeroMomentumLocusParam q)) := by
  rw [isLagrangianCorrespondence_iff_twistedProd]
  have hpb : SmoothForm.mpullback
      (type1HamiltonianFlow sDualMaxwellGenerating contDiff_sDualMaxwellGenerating ε)
      (type1HamiltonianFlow sDualMaxwellGenerating contDiff_sDualMaxwellGenerating ε).contMDiff
      (SmoothTwoForm.twistedProd ωR ωR) = SmoothTwoForm.twistedProd ωR ωR := by
    have h := mpullback_type1HamiltonianFlow_symplecticForm sDualMaxwellGenerating
      contDiff_sDualMaxwellGenerating ε
    rw [map_neg] at h
    exact neg_inj.mp h
  exact ((type1HamiltonianFlow sDualMaxwellGenerating contDiff_sDualMaxwellGenerating
    ε).isLagrangianEmbedding_diffeomorph_comp_iff hpb).mpr
    isLagrangianEmbedding_zeroMomentumLocusParam

/-- **Perturbation achieves strict transversality (`arXivV3.tex:276`)**: for any `ε ≠ 0`,
`L_{ε F}` is transverse to `L_0` at every point (its second projection has surjective
differential everywhere). -/
theorem transverse_perturbedZeroMomentum_zeroMomentum {ε : ℝ} (hε : ε ≠ 0) :
    ∀ p : (ℝ × ℝ) × (ℝ × ℝ),
      (type1HamiltonianFlow sDualMaxwellGenerating contDiff_sDualMaxwellGenerating ε
          (zeroMomentumLocusParam p.1)).2 = (zeroMomentumLocusParam p.2).1 →
      (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) IR (fun q ↦ (type1HamiltonianFlow sDualMaxwellGenerating
        contDiff_sDualMaxwellGenerating ε (zeroMomentumLocusParam q)).2) p.1).range ⊔
        (((tangentSpaceCast IR (zeroMomentumLocusParam p.2).1
          (type1HamiltonianFlow sDualMaxwellGenerating contDiff_sDualMaxwellGenerating ε
            (zeroMomentumLocusParam p.1)).2).toContinuousLinearMap).comp
          (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) IR (fun q ↦ (zeroMomentumLocusParam q).1)
            p.2)).range = ⊤ := by
  intro p _
  let A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toFun := fun q ↦ (q.2, -ε * q.1)
      invFun := fun r ↦ (-r.2 / ε, r.1)
      left_inv := fun q ↦ Prod.ext (by simp [hε]) rfl
      right_inv := fun r ↦ Prod.ext rfl (by field_simp [hε])
      map_add' := fun x y ↦ Prod.ext rfl (by dsimp; ring)
      map_smul' := fun _ _ ↦ Prod.ext rfl (by simp; ring) }
  let A_diff : (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ).prod 𝓘(ℝ), 𝓘(ℝ).prod 𝓘(ℝ)⟯ (ℝ × ℝ) :=
    ⟨A.toEquiv, contMDiff_iff.2 ⟨A.continuous, fun _ _ ↦ A.contDiff.contDiffOn⟩,
      contMDiff_iff.2 ⟨A.symm.continuous, fun _ _ ↦ A.symm.contDiff.contDiffOn⟩⟩
  have hcomp : (fun q : ℝ × ℝ ↦ (type1HamiltonianFlow sDualMaxwellGenerating
      contDiff_sDualMaxwellGenerating ε (zeroMomentumLocusParam q)).2) =
      cotangentCoordDiffeo.symm ∘ A_diff := funext fun ⟨q₁, q₂⟩ ↦ by
    apply cotangentReal_eq_of_snd_one
    · rw [type1HamiltonianFlow_snd_proj, zeroMomentumLocusParam_apply, realZeroSection_proj]
      change q₂ = (cotangentCoordInv (A (q₁, q₂))).proj
      simp [cotangentCoordInv, A]
    · rw [type1HamiltonianFlow_snd_snd_one, zeroMomentumLocusParam_apply]
      dsimp only
      have hz : (realZeroSection q₂).2 (1 : ℝ) = 0 := realZeroSection_snd_apply _ _
      rw [hz, zero_sub]
      simp only [realZeroSection_proj]
      have hderiv : deriv (fun v ↦ sDualMaxwellGenerating (q₁, v)) q₂ = q₁ := by
        simp [sDualMaxwellGenerating_apply]
      have hcot : (cotangentCoordDiffeo.symm (A_diff (q₁, q₂))).2 (1 : ℝ) = -ε * q₁ := by
        change ((-ε * q₁) • ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) = -ε * q₁; simp
      rw [hderiv, show ((cotangentCoordDiffeo.symm ∘ A_diff) (q₁, q₂)).2 (1 : ℝ) =
        -ε * q₁ from hcot]
      ring
  have hsurj : Function.Surjective (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) IR
      (cotangentCoordDiffeo.symm ∘ A_diff) p.1) := by
    change Function.Surjective (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) IR
      (A_diff.trans cotangentCoordDiffeo.symm) p.1)
    rw [← Diffeomorph.mfderivToContinuousLinearEquiv_coe
      (A_diff.trans cotangentCoordDiffeo.symm) (by simp)]
    exact ((A_diff.trans cotangentCoordDiffeo.symm).mfderivToContinuousLinearEquiv (by simp)
      p.1).surjective
  have hsurj' : Function.Surjective (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) IR
      (fun q ↦ (type1HamiltonianFlow sDualMaxwellGenerating
        contDiff_sDualMaxwellGenerating ε (zeroMomentumLocusParam q)).2) p.1) :=
    hcomp.symm ▸ hsurj
  rw [LinearMap.range_eq_top.mpr hsurj', top_sup_eq]

/-- For `ε ≠ 0`, the perturbed composite map `(L_{ε F} ; L_0)` into `T^* ℝ × T^* ℝ` is a
topological embedding. -/
theorem isEmbedding_relComp_perturbedZeroMomentum {ε : ℝ} (hε : ε ≠ 0) :
    Topology.IsEmbedding (fun p : { p : (ℝ × ℝ) × (ℝ × ℝ) //
        (type1HamiltonianFlow sDualMaxwellGenerating contDiff_sDualMaxwellGenerating ε
          (zeroMomentumLocusParam p.1)).2 = (zeroMomentumLocusParam p.2).1 } ↦
      ((type1HamiltonianFlow sDualMaxwellGenerating contDiff_sDualMaxwellGenerating ε
        (zeroMomentumLocusParam p.1.1)).1, (zeroMomentumLocusParam p.1.2).2)) := by
  let f := fun q : ℝ × ℝ ↦ type1HamiltonianFlow sDualMaxwellGenerating
    contDiff_sDualMaxwellGenerating ε (zeroMomentumLocusParam q)
  have hg_cont : Continuous zeroMomentumLocusParam := by
    rw [zeroMomentumLocusParam_def]
    exact (isSmoothEmbedding_realZeroSection.isEmbedding.continuous.comp continuous_fst).prodMk
      (isSmoothEmbedding_realZeroSection.isEmbedding.continuous.comp continuous_snd)
  have hf_cont : Continuous f :=
    (type1HamiltonianFlow sDualMaxwellGenerating contDiff_sDualMaxwellGenerating ε).continuous.comp
      hg_cont
  have hmap_cont : Continuous (fun p : { p : (ℝ × ℝ) × (ℝ × ℝ) //
      (f p.1).2 = (zeroMomentumLocusParam p.2).1 } ↦ ((f p.1.1).1,
        (zeroMomentumLocusParam p.1.2).2)) :=
    ((continuous_fst.comp hf_cont).comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((continuous_snd.comp hg_cont).comp (continuous_snd.comp continuous_subtype_val))
  let inv : TR2 → (ℝ × ℝ) × (ℝ × ℝ) := fun z ↦
    ((0, ε⁻¹ * (z.1.2 (1 : ℝ))), (ε⁻¹ * (z.1.2 (1 : ℝ)), z.2.proj))
  have hproj_cont : Continuous (TotalSpace.proj : TR → ℝ) :=
    FiberBundle.continuous_proj (ℝ →L[ℝ] ℝ) (fun q : ℝ ↦ TangentSpace 𝓘(ℝ) q →L[ℝ] ℝ)
  have hinv_cont : Continuous inv :=
    (continuous_const.prodMk (continuous_const.mul
      (contMDiff_cotangentEvalOne.continuous.comp continuous_fst))).prodMk
      ((continuous_const.mul (contMDiff_cotangentEvalOne.continuous.comp continuous_fst)).prodMk
        (hproj_cont.comp continuous_snd))
  have hleft : ∀ p : { p : (ℝ × ℝ) × (ℝ × ℝ) // (f p.1).2 = (zeroMomentumLocusParam p.2).1 },
      inv ((f p.1.1).1, (zeroMomentumLocusParam p.1.2).2) = p.1 := by
    rintro ⟨⟨⟨x, x₂⟩, ⟨y₁, y₂⟩⟩, hp⟩
    dsimp only at hp
    have hf_eq : f (x, x₂) = type1HamiltonianFlow sDualMaxwellGenerating
        contDiff_sDualMaxwellGenerating ε (realZeroSection x, realZeroSection x₂) := by
      simp [f, zeroMomentumLocusParam_apply]
    have hp' : (type1HamiltonianFlow sDualMaxwellGenerating contDiff_sDualMaxwellGenerating ε
        (realZeroSection x, realZeroSection x₂)).2 = realZeroSection y₁ := by
      dsimp only [f] at hp
      rw [zeroMomentumLocusParam_apply, zeroMomentumLocusParam_apply] at hp
      exact hp
    have hproj : x₂ = y₁ := by
      simpa [realZeroSection_proj] using congrArg TotalSpace.proj hp'
    have hsnd : -ε * x = 0 := by
      have hs := congrArg (fun z : TR ↦ z.2 (1 : ℝ)) hp'
      rw [type1HamiltonianFlow_snd_snd_one] at hs
      dsimp only at hs
      have hz₁ : (realZeroSection x₂).2 (1 : ℝ) = 0 := realZeroSection_snd_apply _ _
      have hz₂ : (realZeroSection y₁).2 (1 : ℝ) = 0 := realZeroSection_snd_apply _ _
      rw [hz₁, hz₂, zero_sub] at hs
      simp only [realZeroSection_proj] at hs
      have hderiv : deriv (fun v ↦ sDualMaxwellGenerating (x, v)) x₂ = x := by simp
      rw [hderiv] at hs; linarith
    have hx0 : x = 0 := by
      rcases mul_eq_zero.mp hsnd with hneg | hx
      · exact False.elim (hε (neg_eq_zero.mp hneg))
      · exact hx
    have h1 : ε⁻¹ * (f (x, x₂)).1.2 (1 : ℝ) = x₂ := by
      rw [hf_eq, type1HamiltonianFlow_fst_snd_one]
      dsimp only
      have hz : (realZeroSection x).2 (1 : ℝ) = 0 := realZeroSection_snd_apply _ _
      rw [hz, zero_add]
      simp only [realZeroSection_proj]
      have hderiv : deriv (fun u ↦ sDualMaxwellGenerating (u, x₂)) x = x₂ := by simp
      rw [hderiv]; field_simp [hε]
    dsimp only [inv]; rw [h1, hproj, hx0]
    simp [zeroMomentumLocusParam_apply]
  have hcomp_emb : Topology.IsEmbedding (inv ∘ fun p : { p : (ℝ × ℝ) × (ℝ × ℝ) //
      (f p.1).2 = (zeroMomentumLocusParam p.2).1 } ↦
      ((f p.1.1).1, (zeroMomentumLocusParam p.1.2).2)) := by
    rw [show (inv ∘ fun p : { p : (ℝ × ℝ) × (ℝ × ℝ) //
        (f p.1).2 = (zeroMomentumLocusParam p.2).1 } ↦
        ((f p.1.1).1, (zeroMomentumLocusParam p.1.2).2)) = Subtype.val from funext hleft]
    exact Topology.IsEmbedding.subtypeVal
  exact Topology.IsEmbedding.of_comp hmap_cont hinv_cont hcomp_emb

/-- **Perturbed transverse composition is a Lagrangian correspondence (`arXivV3.tex:276`)**. -/
theorem isLagrangianCorrespondence_relComp_perturbedZeroMomentum {ε : ℝ} (hε : ε ≠ 0) :
    let hN := (TauCeti.CotangentBundle.isSymplectic_symplecticForm
      (I := 𝓘(ℝ)) (M := ℝ)).isNondegenerate;
    let hfL := isLagrangianCorrespondence_perturbedZeroMomentum ε;
    let hgL := (isLagrangianCorrespondence_iff_twistedProd hN hN (𝓘(ℝ).prod 𝓘(ℝ))
      zeroMomentumLocusParam).mpr isLagrangianEmbedding_zeroMomentumLocusParam;
    let inst := TauCeti.transverseFiberProductChartedSpace (by simp)
      ((isLagrangianCorrespondence_iff_twistedProd hN hN (𝓘(ℝ).prod 𝓘(ℝ)) _).1
        hfL).isImmersion.contMDiff.snd
      ((isLagrangianCorrespondence_iff_twistedProd hN hN (𝓘(ℝ).prod 𝓘(ℝ)) _).1
        hgL).isImmersion.contMDiff.fst
      (transverse_perturbedZeroMomentum_zeroMomentum hε);
    IsLagrangianCorrespondence hN hN
      𝓘(ℝ, Fin (finrank ℝ (ℝ × ℝ) + finrank ℝ (ℝ × ℝ) - finrank ℝ (ℝ × (ℝ →L[ℝ] ℝ))) → ℝ)
      (fun p : { p : (ℝ × ℝ) × (ℝ × ℝ) // (type1HamiltonianFlow sDualMaxwellGenerating
        contDiff_sDualMaxwellGenerating ε (zeroMomentumLocusParam p.1)).2 =
          (zeroMomentumLocusParam p.2).1 } ↦
        ((type1HamiltonianFlow sDualMaxwellGenerating contDiff_sDualMaxwellGenerating ε
          (zeroMomentumLocusParam p.1.1)).1, (zeroMomentumLocusParam p.1.2).2)) := by
  let hN := (TauCeti.CotangentBundle.isSymplectic_symplecticForm
    (I := 𝓘(ℝ)) (M := ℝ)).isNondegenerate
  let hfL := isLagrangianCorrespondence_perturbedZeroMomentum ε
  let hgL := (isLagrangianCorrespondence_iff_twistedProd hN hN (𝓘(ℝ).prod 𝓘(ℝ))
    zeroMomentumLocusParam).mpr isLagrangianEmbedding_zeroMomentumLocusParam
  exact isLagrangianCorrespondence_relComp_transverseFiberProduct hN hN hN hfL hgL
    (transverse_perturbedZeroMomentum_zeroMomentum hε)
    (isEmbedding_relComp_perturbedZeroMomentum hε)

/-- **Left coisotropic reduction correspondence (`arXivV3.tex:278`)**: a coisotropic embedding
`i : C → M` and submersion `p : C → Q` with `p^* η = i^* σ` yield a Lagrangian correspondence
`Q ⇝ M` given by `z ↦ (p z, i z)`. -/
theorem isLagrangianCorrespondence_coisotropic_left {E H M F H' Q E' H'' C : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless] [TopologicalSpace Q]
    [ChartedSpace H' Q] [IsManifold J ∞ Q] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [TopologicalSpace H''] {K : ModelWithCorners ℝ E' H''}
    [K.Boundaryless] [TopologicalSpace C] [ChartedSpace H'' C] [IsManifold K ∞ C]
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {η : SmoothTwoForm J Q}
    (hη : η.IsNondegenerate) {i : C → M} {p : C → Q} (hi : ContMDiff K I ∞ i)
    (himm : Manifold.IsImmersion K I ∞ i) (hi_emb : Topology.IsEmbedding i)
    (hC : hσ.IsCoisotropicMap K i) (hp : ContMDiff K J ∞ p)
    (hsurj : ∀ z, Function.Surjective (mfderiv K J p z))
    (hpi : SmoothForm.mpullback p hp η = SmoothForm.mpullback i hi σ) :
    IsLagrangianCorrespondence hη hσ K (fun z ↦ (p z, i z)) := by
  rw [isLagrangianCorrespondence_iff_twistedProd]
  exact (hσ.isLagrangianEmbedding_coisotropicReduction hη hi himm hi_emb hC hp hsurj
    hpi).swap_comp (hσ := hσ) (hτ := hη)

/-- **Coisotropic reduction topological defect (`arXivV3.tex:278`)**: composing a left
coisotropic reduction `Q₁ ⇝ M₁`, a correspondence `L₁₂ : M₁ ⇝ M₂`, and a right coisotropic
reduction `M₂ ⇝ Q₂` under transverse fiber products yields a Lagrangian correspondence
`Q₁ ⇝ Q₂` and an adapted potential making `dS/dt₁₂ = 0` in the reduced theory. -/
theorem exists_adapted_potential_coisotropic_reduced_defect
    {EQ₁ HQ₁ Q₁ EM₁ HM₁ M₁ EM₂ HM₂ M₂ EQ₂ HQ₂ Q₂ EC₁ HC₁ C₁ EL₁₂ HL₁₂ L₁₂ EC₂ HC₂ C₂ : Type*}
    [NormedAddCommGroup EQ₁] [NormedSpace ℝ EQ₁] [FiniteDimensional ℝ EQ₁] [TopologicalSpace HQ₁]
    {IQ₁ : ModelWithCorners ℝ EQ₁ HQ₁} [IQ₁.Boundaryless] [TopologicalSpace Q₁]
    [ChartedSpace HQ₁ Q₁] [IsManifold IQ₁ ∞ Q₁]
    [NormedAddCommGroup EM₁] [NormedSpace ℝ EM₁] [FiniteDimensional ℝ EM₁] [TopologicalSpace HM₁]
    {IM₁ : ModelWithCorners ℝ EM₁ HM₁} [IM₁.Boundaryless] [TopologicalSpace M₁]
    [ChartedSpace HM₁ M₁] [IsManifold IM₁ ∞ M₁]
    [NormedAddCommGroup EM₂] [NormedSpace ℝ EM₂] [FiniteDimensional ℝ EM₂] [TopologicalSpace HM₂]
    {IM₂ : ModelWithCorners ℝ EM₂ HM₂} [IM₂.Boundaryless] [TopologicalSpace M₂]
    [ChartedSpace HM₂ M₂] [IsManifold IM₂ ∞ M₂]
    [NormedAddCommGroup EQ₂] [NormedSpace ℝ EQ₂] [FiniteDimensional ℝ EQ₂] [TopologicalSpace HQ₂]
    {IQ₂ : ModelWithCorners ℝ EQ₂ HQ₂} [IQ₂.Boundaryless] [TopologicalSpace Q₂]
    [ChartedSpace HQ₂ Q₂] [IsManifold IQ₂ ∞ Q₂]
    [NormedAddCommGroup EC₁] [NormedSpace ℝ EC₁] [FiniteDimensional ℝ EC₁] [TopologicalSpace HC₁]
    {KC₁ : ModelWithCorners ℝ EC₁ HC₁} [KC₁.Boundaryless] [TopologicalSpace C₁]
    [ChartedSpace HC₁ C₁] [IsManifold KC₁ ∞ C₁]
    [NormedAddCommGroup EL₁₂] [NormedSpace ℝ EL₁₂] [FiniteDimensional ℝ EL₁₂]
    [TopologicalSpace HL₁₂] {KL₁₂ : ModelWithCorners ℝ EL₁₂ HL₁₂} [KL₁₂.Boundaryless]
    [TopologicalSpace L₁₂] [ChartedSpace HL₁₂ L₁₂] [IsManifold KL₁₂ ∞ L₁₂]
    [NormedAddCommGroup EC₂] [NormedSpace ℝ EC₂] [FiniteDimensional ℝ EC₂] [TopologicalSpace HC₂]
    {KC₂ : ModelWithCorners ℝ EC₂ HC₂} [KC₂.Boundaryless] [TopologicalSpace C₂]
    [ChartedSpace HC₂ C₂] [IsManifold KC₂ ∞ C₂]
    {η₁ : SmoothTwoForm IQ₁ Q₁} (hη₁ : η₁.IsSymplectic)
    {σ₁ : SmoothTwoForm IM₁ M₁} (hσ₁ : σ₁.IsSymplectic)
    {σ₂ : SmoothTwoForm IM₂ M₂} (hσ₂ : σ₂.IsSymplectic)
    {η₂ : SmoothTwoForm IQ₂ Q₂} (hη₂ : η₂.IsSymplectic)
    {i₁ : C₁ → M₁} {p₁ : C₁ → Q₁} (hi₁ : ContMDiff KC₁ IM₁ ∞ i₁)
    (himm₁ : Manifold.IsImmersion KC₁ IM₁ ∞ i₁) (hi₁_emb : Topology.IsEmbedding i₁)
    (hC₁ : hσ₁.isNondegenerate.IsCoisotropicMap KC₁ i₁) (hp₁ : ContMDiff KC₁ IQ₁ ∞ p₁)
    (hsurj₁ : ∀ z, Function.Surjective (mfderiv KC₁ IQ₁ p₁ z))
    (hpi₁ : SmoothForm.mpullback p₁ hp₁ η₁ = SmoothForm.mpullback i₁ hi₁ σ₁)
    {f₁₂ : L₁₂ → M₁ × M₂}
    (hf₁₂ : IsLagrangianCorrespondence hσ₁.isNondegenerate hσ₂.isNondegenerate KL₁₂ f₁₂)
    {i₂ : C₂ → M₂} {p₂ : C₂ → Q₂} (hi₂ : ContMDiff KC₂ IM₂ ∞ i₂)
    (himm₂ : Manifold.IsImmersion KC₂ IM₂ ∞ i₂) (hi₂_emb : Topology.IsEmbedding i₂)
    (hC₂ : hσ₂.isNondegenerate.IsCoisotropicMap KC₂ i₂) (hp₂ : ContMDiff KC₂ IQ₂ ∞ p₂)
    (hsurj₂ : ∀ z, Function.Surjective (mfderiv KC₂ IQ₂ p₂ z))
    (hpi₂ : SmoothForm.mpullback p₂ hp₂ η₂ = SmoothForm.mpullback i₂ hi₂ σ₂)
    (htrans₁ : ∀ q : C₁ × L₁₂, (p₁ q.1, i₁ q.1).2 = (f₁₂ q.2).1 →
      (mfderiv KC₁ IM₁ (fun z ↦ (p₁ z, i₁ z).2) q.1).range ⊔
        (((tangentSpaceCast IM₁ (f₁₂ q.2).1 (p₁ q.1, i₁ q.1).2).toContinuousLinearMap).comp
          (mfderiv KL₁₂ IM₁ (fun y ↦ (f₁₂ y).1) q.2)).range = ⊤)
    (hemb₁ : Topology.IsEmbedding
      (fun q : { q : C₁ × L₁₂ // (p₁ q.1, i₁ q.1).2 = (f₁₂ q.2).1 } ↦
        ((p₁ q.1.1, i₁ q.1.1).1, (f₁₂ q.1.2).2)))
    (htrans₂ :
      let inst₁ := TauCeti.transverseFiberProductChartedSpace (by simp)
        (isLagrangianCorrespondence_coisotropic_left hσ₁.isNondegenerate hη₁.isNondegenerate
          hi₁ himm₁ hi₁_emb hC₁ hp₁ hsurj₁ hpi₁ |> fun h ↦
          ((isLagrangianCorrespondence_iff_twistedProd hη₁.isNondegenerate hσ₁.isNondegenerate
            KC₁ _).1 h).isImmersion.contMDiff.snd)
        ((isLagrangianCorrespondence_iff_twistedProd hσ₁.isNondegenerate hσ₂.isNondegenerate
          KL₁₂ f₁₂).1 hf₁₂).isImmersion.contMDiff.fst htrans₁
      ∀ r : { q : C₁ × L₁₂ // (p₁ q.1, i₁ q.1).2 = (f₁₂ q.2).1 } × C₂,
        ((p₁ r.1.1.1, i₁ r.1.1.1).1, (f₁₂ r.1.1.2).2).2 = (i₂ r.2, p₂ r.2).1 →
        (mfderiv 𝓘(ℝ, Fin (finrank ℝ EC₁ + finrank ℝ EL₁₂ - finrank ℝ EM₁) → ℝ) IM₂
          (fun q : { q : C₁ × L₁₂ // (p₁ q.1, i₁ q.1).2 = (f₁₂ q.2).1 } ↦
            ((p₁ q.1.1, i₁ q.1.1).1, (f₁₂ q.1.2).2).2) r.1).range ⊔
          (((tangentSpaceCast IM₂ (i₂ r.2, p₂ r.2).1
            ((p₁ r.1.1.1, i₁ r.1.1.1).1, (f₁₂ r.1.1.2).2).2).toContinuousLinearMap).comp
            (mfderiv KC₂ IM₂ (fun z ↦ (i₂ z, p₂ z).1) r.2)).range = ⊤)
    (hemb₂ : Topology.IsEmbedding
      (fun r : { r : { q : C₁ × L₁₂ // (p₁ q.1, i₁ q.1).2 = (f₁₂ q.2).1 } × C₂ //
          ((p₁ r.1.1.1, i₁ r.1.1.1).1, (f₁₂ r.1.1.2).2).2 = (i₂ r.2, p₂ r.2).1 } ↦
        (p₁ r.1.1.1.1, p₂ r.1.2)))
    {hQ₁ : Q₁ → ℝ} {h₁ : M₁ → ℝ} {h₂ : M₂ → ℝ} {hQ₂ : Q₂ → ℝ}
    (hcomp₁ : ∀ z₁ : C₁, hQ₁ (p₁ z₁) = h₁ (i₁ z₁))
    (hcomp₁₂ : ∀ y : L₁₂, h₁ (f₁₂ y).1 = h₂ (f₁₂ y).2)
    (hcomp₂ : ∀ z₂ : C₂, h₂ (i₂ z₂) = hQ₂ (p₂ z₂))
    {γ₁ : ℝ → Q₁} {γ₂ : ℝ → Q₂} {t₀ : ℝ}
    {r₀ : { r : { q : C₁ × L₁₂ // (p₁ q.1, i₁ q.1).2 = (f₁₂ q.2).1 } × C₂ //
      ((p₁ r.1.1.1, i₁ r.1.1.1).1, (f₁₂ r.1.1.2).2).2 = (i₂ r.2, p₂ r.2).1 }}
    (hr₀_eq : (p₁ r₀.1.1.1.1, p₂ r₀.1.2) = (γ₁ t₀, γ₂ t₀))
    (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) IQ₁ 2 γ₁) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) IQ₂ 2 γ₂)
    (hhQ₁ : ContMDiff IQ₁ 𝓘(ℝ) 1 hQ₁) (hhQ₂ : ContMDiff IQ₂ 𝓘(ℝ) 1 hQ₂) :
    let hL₁ := isLagrangianCorrespondence_coisotropic_left hσ₁.isNondegenerate hη₁.isNondegenerate
      hi₁ himm₁ hi₁_emb hC₁ hp₁ hsurj₁ hpi₁;
    let _inst₁ := TauCeti.transverseFiberProductChartedSpace (by simp)
      ((isLagrangianCorrespondence_iff_twistedProd hη₁.isNondegenerate hσ₁.isNondegenerate
        KC₁ _).1 hL₁).isImmersion.contMDiff.snd
      ((isLagrangianCorrespondence_iff_twistedProd hσ₁.isNondegenerate hσ₂.isNondegenerate
        KL₁₂ f₁₂).1 hf₁₂).isImmersion.contMDiff.fst htrans₁;
    let instM₁ := TauCeti.isManifold_transverseFiberProduct (by simp)
      ((isLagrangianCorrespondence_iff_twistedProd hη₁.isNondegenerate hσ₁.isNondegenerate
        KC₁ _).1 hL₁).isImmersion.contMDiff.snd
      ((isLagrangianCorrespondence_iff_twistedProd hσ₁.isNondegenerate hσ₂.isNondegenerate
        KL₁₂ f₁₂).1 hf₁₂).isImmersion.contMDiff.fst htrans₁;
    let hL_mid := isLagrangianCorrespondence_relComp_transverseFiberProduct hη₁.isNondegenerate
      hσ₁.isNondegenerate hσ₂.isNondegenerate hL₁ hf₁₂ htrans₁ hemb₁;
    let hL₂ : IsLagrangianCorrespondence hσ₂.isNondegenerate hη₂.isNondegenerate KC₂
        (fun z ↦ (i₂ z, p₂ z)) :=
      (isLagrangianCorrespondence_def _ _ _ _).mpr
        (hσ₂.isNondegenerate.isLagrangianEmbedding_neg_coisotropic hη₂.isNondegenerate
          hi₂ himm₂ hi₂_emb hC₂ hp₂ hsurj₂ hpi₂);
    let inst₂ := TauCeti.transverseFiberProductChartedSpace (by simp)
      ((isLagrangianCorrespondence_iff_twistedProd hη₁.isNondegenerate hσ₂.isNondegenerate
        _ _).1 hL_mid).isImmersion.contMDiff.snd
      ((isLagrangianCorrespondence_iff_twistedProd hσ₂.isNondegenerate hη₂.isNondegenerate
        KC₂ _).1 hL₂).isImmersion.contMDiff.fst htrans₂;
    IsLagrangianCorrespondence hη₁.isNondegenerate hη₂.isNondegenerate
        𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ EC₁ + finrank ℝ EL₁₂ - finrank ℝ EM₁) → ℝ) +
          finrank ℝ EC₂ - finrank ℝ EM₂) → ℝ)
        (fun r : { r : { q : C₁ × L₁₂ // (p₁ q.1, i₁ q.1).2 = (f₁₂ q.2).1 } × C₂ //
            ((p₁ r.1.1.1, i₁ r.1.1.1).1, (f₁₂ r.1.1.2).2).2 = (i₂ r.2, p₂ r.2).1 } ↦
          (p₁ r.1.1.1.1, p₂ r.1.2)) ∧
      ∃ (U_L : Opens (Q₁ × Q₂)) (hx₀ : (γ₁ t₀, γ₂ t₀) ∈ U_L)
        (Θ_L : SmoothForm (IQ₁.prod IQ₂) U_L ℝ 1),
        mextDerivₗ (IQ₁.prod IQ₂) 1 Θ_L = SmoothForm.mpullback (Subtype.val : U_L → Q₁ × Q₂)
          contMDiff_subtype_val (-(η₁.twistedProd η₂)) ∧ Θ_L.1 ⟨(γ₁ t₀, γ₂ t₀), hx₀⟩ = 0 ∧
        (∀ {T : ℝ}, 0 ≤ T → (∀ τ ∈ Icc 0 T, foldedCurve γ₁ γ₂ t₀ τ ∈ U_L) →
          (openOneFormSPairing Θ_L (fun z : ℝ × ℝ ↦ foldedCurve γ₁ γ₂ z.1 z.2) t₀ T -
            (hQ₂ (γ₂ (t₀ + T)) - hQ₁ (γ₁ (t₀ - T))) = 0) →
          HasDerivAt (fun s ↦ openWorldlineAction Θ_L (foldedHamiltonian hQ₁ hQ₂)
            (foldedCurve γ₁ γ₂ s) 0 T) 0 t₀) := by
  let hL₁ := isLagrangianCorrespondence_coisotropic_left hσ₁.isNondegenerate hη₁.isNondegenerate
    hi₁ himm₁ hi₁_emb hC₁ hp₁ hsurj₁ hpi₁
  let inst₁ := TauCeti.transverseFiberProductChartedSpace (by simp)
    ((isLagrangianCorrespondence_iff_twistedProd hη₁.isNondegenerate hσ₁.isNondegenerate
      KC₁ _).1 hL₁).isImmersion.contMDiff.snd
    ((isLagrangianCorrespondence_iff_twistedProd hσ₁.isNondegenerate hσ₂.isNondegenerate
      KL₁₂ f₁₂).1 hf₁₂).isImmersion.contMDiff.fst htrans₁
  let instM₁ := TauCeti.isManifold_transverseFiberProduct (by simp)
    ((isLagrangianCorrespondence_iff_twistedProd hη₁.isNondegenerate hσ₁.isNondegenerate
      KC₁ _).1 hL₁).isImmersion.contMDiff.snd
    ((isLagrangianCorrespondence_iff_twistedProd hσ₁.isNondegenerate hσ₂.isNondegenerate
      KL₁₂ f₁₂).1 hf₁₂).isImmersion.contMDiff.fst htrans₁
  let hL_mid := isLagrangianCorrespondence_relComp_transverseFiberProduct hη₁.isNondegenerate
    hσ₁.isNondegenerate hσ₂.isNondegenerate hL₁ hf₁₂ htrans₁ hemb₁
  let hL₂ : IsLagrangianCorrespondence hσ₂.isNondegenerate hη₂.isNondegenerate KC₂
      (fun z ↦ (i₂ z, p₂ z)) :=
    (isLagrangianCorrespondence_def _ _ _ _).mpr
      (hσ₂.isNondegenerate.isLagrangianEmbedding_neg_coisotropic hη₂.isNondegenerate
        hi₂ himm₂ hi₂_emb hC₂ hp₂ hsurj₂ hpi₂)
  let inst₂ := TauCeti.transverseFiberProductChartedSpace (by simp)
    ((isLagrangianCorrespondence_iff_twistedProd hη₁.isNondegenerate hσ₂.isNondegenerate
      _ _).1 hL_mid).isImmersion.contMDiff.snd
    ((isLagrangianCorrespondence_iff_twistedProd hσ₂.isNondegenerate hη₂.isNondegenerate
      KC₂ _).1 hL₂).isImmersion.contMDiff.fst htrans₂
  have := TauCeti.isManifold_transverseFiberProduct (by simp)
    ((isLagrangianCorrespondence_iff_twistedProd hη₁.isNondegenerate hσ₂.isNondegenerate
      _ _).1 hL_mid).isImmersion.contMDiff.snd
    ((isLagrangianCorrespondence_iff_twistedProd hσ₂.isNondegenerate hη₂.isNondegenerate
      KC₂ _).1 hL₂).isImmersion.contMDiff.fst htrans₂
  have hcomp_red := isLagrangianCorrespondence_relComp_transverseFiberProduct hη₁.isNondegenerate
    hσ₂.isNondegenerate hη₂.isNondegenerate hL_mid hL₂ htrans₂ hemb₂
  have hL_red := (isLagrangianCorrespondence_iff_twistedProd hη₁.isNondegenerate
    hη₂.isNondegenerate _ _).1 hcomp_red
  have hh_eq : hQ₁ (γ₁ t₀) = hQ₂ (γ₂ t₀) := by
    obtain ⟨hq1, hq2⟩ := Prod.mk.inj hr₀_eq
    have hr1 : i₁ r₀.1.1.1.1 = (f₁₂ r₀.1.1.1.2).1 := r₀.1.1.2
    have hr2 : (f₁₂ r₀.1.1.1.2).2 = i₂ r₀.1.2 := r₀.2
    rw [← hq1, ← hq2, hcomp₁, hr1, hcomp₁₂, hr2, hcomp₂]
  obtain ⟨U_L, hx₀, Θ_L, hdΘ, hvan, _, hIcc, _⟩ :=
    exists_adapted_potential_hasDerivAt_defectAction_zero hη₁ hη₂ hL_red.isImmersion.contMDiff
      hL_red.isLagrangianMap hr₀_eq (hL_red.isImmersion.mfderiv_injective (by simp) r₀) hh_eq
      hγ₁ hγ₂ hhQ₁ hhQ₂
  exact ⟨hcomp_red, U_L, hx₀, Θ_L, hdΘ, hvan, hIcc⟩

/-- Linear `π/2`-rotation `(x, (a, b)) ↦ (x, (-b, a))` on `((ℝ × ℝ) × (ℝ × ℝ))`. -/
def hyperplaneRotCLE : ((ℝ × ℝ) × (ℝ × ℝ)) ≃L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) where
  toFun m := (m.1, (-m.2.2, m.2.1))
  invFun m := (m.1, (m.2.2, -m.2.1))
  left_inv m := by simp
  right_inv m := by simp
  map_add' _ _ := by ext <;> simp; ring
  map_smul' _ _ := by ext <;> simp

private lemma contMDiff_prod4_of_contDiff
    {F : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ)} (hF : ContDiff ℝ ∞ F) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) ∞ F :=
  contMDiff_iff.2 ⟨hF.continuous, fun _ _ ↦ hF.contDiffOn⟩

/-- Smooth `π/2`-rotation diffeomorphism `Φ(x, (a, b)) = (x, (-b, a))` on
`((ℝ × ℝ) × (ℝ × ℝ))`. -/
def hyperplaneRotDiffeo :
    ((ℝ × ℝ) × (ℝ × ℝ)) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ),
      𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)⟯ ((ℝ × ℝ) × (ℝ × ℝ)) where
  toFun := hyperplaneRotCLE
  invFun := hyperplaneRotCLE.symm
  left_inv := hyperplaneRotCLE.left_inv
  right_inv := hyperplaneRotCLE.right_inv
  contMDiff_toFun := contMDiff_prod4_of_contDiff hyperplaneRotCLE.toContinuousLinearMap.contDiff
  contMDiff_invFun :=
    contMDiff_prod4_of_contDiff hyperplaneRotCLE.symm.toContinuousLinearMap.contDiff

/-- Evaluation of `hyperplaneRotDiffeo`. -/
@[simp] theorem hyperplaneRotDiffeo_apply (m : (ℝ × ℝ) × (ℝ × ℝ)) :
    hyperplaneRotDiffeo m = (m.1, (-m.2.2, m.2.1)) := (rfl)

private lemma mfderiv_hyperplaneRotDiffeo_apply (m : (ℝ × ℝ) × (ℝ × ℝ))
    (u : TangentSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) m) :
    TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ, ℝ × ℝ))
      (hyperplaneRotDiffeo m) (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ))
        (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) hyperplaneRotDiffeo m u) =
      ((TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ, ℝ × ℝ)) m u).1,
        (-(TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ, ℝ × ℝ))
            m u).2.2,
          (TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ, ℝ × ℝ))
            m u).2.1)) := by
  let Iamb := 𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)
  have hd : MDifferentiableAt Iamb Iamb hyperplaneRotDiffeo m :=
    hyperplaneRotDiffeo.contMDiff.mdifferentiable (by simp) m
  rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply, TauCeti.Manifold.tangentSpaceProdEquiv_apply]
  refine Prod.ext ?_ ?_
  · have h1 := hd.mfderiv_fst_apply u
    rw [show (fun y ↦ (hyperplaneRotDiffeo y).1) = Prod.fst from rfl, mfderiv_fst] at h1
    exact h1.symm
  · let R : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      (-ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
    have h2 := hd.mfderiv_snd_apply u
    have hR : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) R m.2 = R := by
      simpa using R.hasFDerivAt.hasMFDerivAt.mfderiv
    rw [show (fun y ↦ (hyperplaneRotDiffeo y).2) = R ∘ Prod.snd from rfl,
      mfderiv_comp m ((R.contDiff.contMDiff (n := ∞) m.2).mdifferentiableAt (by simp))
        mdifferentiableAt_snd, hR, mfderiv_snd] at h2
    exact h2.symm

private lemma mfderiv_hyperplaneIncl_apply (z : (ℝ × ℝ) × ℝ)
    (u : TangentSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) z) :
    TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ, ℝ × ℝ))
      (SymplecticGeometry.hyperplaneIncl z)
      (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ))
        SymplecticGeometry.hyperplaneIncl z u) =
      ((TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ)) z u).1,
        ((TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ)) z u).2, 0)) := by
  let K₂ := 𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)
  let Iamb := 𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)
  have hd : MDifferentiableAt K₂ Iamb SymplecticGeometry.hyperplaneIncl z :=
    SymplecticGeometry.isSmoothEmbedding_hyperplaneIncl.contMDiff.mdifferentiable (by simp) z
  rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply, TauCeti.Manifold.tangentSpaceProdEquiv_apply]
  refine Prod.ext ?_ ?_
  · have h1 := hd.mfderiv_fst_apply u
    rw [show (fun w ↦ (SymplecticGeometry.hyperplaneIncl w).1) = Prod.fst from rfl,
      mfderiv_fst] at h1
    exact h1.symm
  · let L : ℝ →L[ℝ] (ℝ × ℝ) := ContinuousLinearMap.inl ℝ ℝ ℝ
    have h2 := hd.mfderiv_snd_apply u
    have hL : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) L z.2 = L := by
      simpa using L.hasFDerivAt.hasMFDerivAt.mfderiv
    rw [show (fun w ↦ (SymplecticGeometry.hyperplaneIncl w).2) = L ∘ Prod.snd from rfl,
      mfderiv_comp z ((L.contDiff.contMDiff (n := ∞) z.2).mdifferentiableAt (by simp))
        mdifferentiableAt_snd, hL, mfderiv_snd] at h2
    exact h2.symm

/-- `hyperplaneRotDiffeo` preserves `SymplecticGeometry.hyperplaneAmbientForm` (`ω₀ ⊕ ω₀`). -/
theorem mpullback_hyperplaneRotDiffeo :
    SmoothForm.mpullback hyperplaneRotDiffeo hyperplaneRotDiffeo.contMDiff
        SymplecticGeometry.hyperplaneAmbientForm =
      SymplecticGeometry.hyperplaneAmbientForm := by
  apply SmoothBundleForm.ext_eval₂; intro m v w
  rw [SmoothForm.eval₂_mpullback, SymplecticGeometry.hyperplaneAmbientForm_def,
    SmoothTwoForm.eval₂_prod, SmoothTwoForm.eval₂_prod]
  have hfst : ∀ u : TangentSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) m,
      NormedSpace.fromTangentSpace (hyperplaneRotDiffeo m).1
        (TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ, ℝ × ℝ))
          (hyperplaneRotDiffeo m) (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ))
            (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) hyperplaneRotDiffeo m u)).1 =
      NormedSpace.fromTangentSpace m.1
        (TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ, ℝ × ℝ))
          m u).1 := fun u ↦ by
    have h1 := congrArg Prod.fst (mfderiv_hyperplaneRotDiffeo_apply m u)
    exact (NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) (E := ℝ × ℝ) _ _).trans
      (h1.trans (NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) (E := ℝ × ℝ) _ _).symm)
  have hsnd : ∀ u : TangentSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) m,
      NormedSpace.fromTangentSpace (hyperplaneRotDiffeo m).2
        (TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ, ℝ × ℝ))
          (hyperplaneRotDiffeo m) (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ))
            (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) hyperplaneRotDiffeo m u)).2 =
      (-(NormedSpace.fromTangentSpace m.2
          (TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ, ℝ × ℝ))
            m u).2).2,
        (NormedSpace.fromTangentSpace m.2
          (TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ, ℝ × ℝ))
            m u).2).1) := fun u ↦ by
    have h2 := congrArg Prod.snd (mfderiv_hyperplaneRotDiffeo_apply m u)
    refine Prod.ext ?_ ?_
    · exact (congrArg Prod.fst ((NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) (E := ℝ × ℝ) _ _).trans
        h2)).trans (congrArg (fun p : ℝ × ℝ ↦ -p.2)
          (NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) (E := ℝ × ℝ) _ _).symm)
    · exact (congrArg Prod.snd ((NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) (E := ℝ × ℝ) _ _).trans
        h2)).trans (congrArg Prod.fst
          (NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) (E := ℝ × ℝ) _ _).symm)
  have hcs : ∀ (x : ℝ × ℝ) (a b : TangentSpace 𝓘(ℝ, ℝ × ℝ) x),
      SmoothBundleForm.eval₂ (stdSymplecticForm (V := ℝ)).constSmooth x a b =
        (NormedSpace.fromTangentSpace x a).1 * (NormedSpace.fromTangentSpace x b).2 -
        (NormedSpace.fromTangentSpace x b).1 * (NormedSpace.fromTangentSpace x a).2 :=
      fun x a b ↦ by
    rw [TauCeti.SymplecticForm.fromTangentSpace_constSmooth_apply, TauCeti.stdSymplecticForm_apply]
    simp only [RCLike.inner_apply, conj_trivial]; ring
  rw [SymplecticGeometry.hyperplaneReducedForm_def, hcs, hcs, hcs, hcs, hfst v, hfst w, hsnd v,
    hsnd w]
  ring

/-- Graph of `hyperplaneRotDiffeo` is a Lagrangian correspondence on `((ℝ × ℝ)², ω₀ ⊕ ω₀)`. -/
theorem isLagrangianCorrespondence_hyperplaneRotDiffeo :
    IsLagrangianCorrespondence
      SymplecticGeometry.isSymplectic_hyperplaneAmbientForm.isNondegenerate
      SymplecticGeometry.isSymplectic_hyperplaneAmbientForm.isNondegenerate
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (fun m ↦ (m, hyperplaneRotDiffeo m)) :=
  isLagrangianCorrespondence_graph
    SymplecticGeometry.isSymplectic_hyperplaneAmbientForm.isNondegenerate
    SymplecticGeometry.isSymplectic_hyperplaneAmbientForm.isNondegenerate
    hyperplaneRotDiffeo mpullback_hyperplaneRotDiffeo

/-- **Concrete coisotropic reduction topological defect (`arXivV3.tex:278`)**: reducing
`hyperplaneRotDiffeo` along `hyperplaneIncl`/`hyperplaneProj` from `Q₁ = ℝ × ℝ` to `Q₂ = ℝ × ℝ`
exhibits strict transversality (`range ⊔ range = ⊤`) and an adapted potential with `dS/dt₁₂ = 0`
for nontrivial reduced Hamiltonian `(x₁^2 + x₂^2) / 2` along arbitrary `C²` curves matching at
`(x₀, x₀)`. -/
theorem exists_adapted_potential_hyperplane_reduced_defect {x₀ : ℝ × ℝ} {γ₁ γ₂ : ℝ → ℝ × ℝ}
    {t₀ : ℝ} (hx₀_eq : (x₀, x₀) = (γ₁ t₀, γ₂ t₀))
    (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 2 γ₁)
    (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 2 γ₂) :
    ∃ (U_L : Opens ((ℝ × ℝ) × (ℝ × ℝ))) (hx₀ : (γ₁ t₀, γ₂ t₀) ∈ U_L)
      (Θ_L : SmoothForm (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) U_L ℝ 1),
      mextDerivₗ (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 1 Θ_L =
        SmoothForm.mpullback (Subtype.val : U_L → (ℝ × ℝ) × (ℝ × ℝ)) contMDiff_subtype_val
          (-(SymplecticGeometry.hyperplaneReducedForm.twistedProd
            SymplecticGeometry.hyperplaneReducedForm)) ∧
      Θ_L.1 ⟨(γ₁ t₀, γ₂ t₀), hx₀⟩ = 0 ∧
      (∀ {T : ℝ}, 0 ≤ T → (∀ τ ∈ Icc 0 T, foldedCurve γ₁ γ₂ t₀ τ ∈ U_L) →
        (openOneFormSPairing Θ_L (fun z : ℝ × ℝ ↦ foldedCurve γ₁ γ₂ z.1 z.2) t₀ T -
          (((γ₂ (t₀ + T)).1 ^ 2 + (γ₂ (t₀ + T)).2 ^ 2) / 2 -
            ((γ₁ (t₀ - T)).1 ^ 2 + (γ₁ (t₀ - T)).2 ^ 2) / 2) = 0) →
        HasDerivAt (fun s ↦ openWorldlineAction Θ_L
          (foldedHamiltonian (fun x : ℝ × ℝ ↦ (x.1 ^ 2 + x.2 ^ 2) / 2)
            (fun x : ℝ × ℝ ↦ (x.1 ^ 2 + x.2 ^ 2) / 2))
          (foldedCurve γ₁ γ₂ s) 0 T) 0 t₀) := by
  let hQ : (ℝ × ℝ) → ℝ := fun x ↦ (x.1 ^ 2 + x.2 ^ 2) / 2
  let hM : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ := fun m ↦ (m.1.1 ^ 2 + m.1.2 ^ 2) / 2
  have htrans₁ : ∀ q : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)),
      (SymplecticGeometry.hyperplaneProj q.1, SymplecticGeometry.hyperplaneIncl q.1).2 =
        (q.2, hyperplaneRotDiffeo q.2).1 →
      (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ))
        (fun z ↦ (SymplecticGeometry.hyperplaneProj z,
          SymplecticGeometry.hyperplaneIncl z).2) q.1).range ⊔
        (((tangentSpaceCast (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (q.2, hyperplaneRotDiffeo q.2).1
          (SymplecticGeometry.hyperplaneProj q.1, SymplecticGeometry.hyperplaneIncl q.1).2
          ).toContinuousLinearMap).comp
          (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ))
            (fun y ↦ (y, hyperplaneRotDiffeo y).1) q.2)).range = ⊤ := by
    intro q _
    have hid : mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ))
        (fun y : (ℝ × ℝ) × (ℝ × ℝ) ↦ y) q.2 = ContinuousLinearMap.id ℝ _ := mfderiv_id
    have hsurj : Function.Surjective (((tangentSpaceCast (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) q.2
        (SymplecticGeometry.hyperplaneIncl q.1)).toContinuousLinearMap).comp
        (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ))
          (fun y ↦ (y, hyperplaneRotDiffeo y).1) q.2)) := by
      dsimp only; rw [hid, ContinuousLinearMap.comp_id]
      exact (tangentSpaceCast _ _ _).surjective
    rw [LinearMap.range_eq_top.mpr hsurj, sup_top_eq]
  have hemb₁ : Topology.IsEmbedding
      (fun q : { q : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) //
          (SymplecticGeometry.hyperplaneProj q.1, SymplecticGeometry.hyperplaneIncl q.1).2 =
            (q.2, hyperplaneRotDiffeo q.2).1 } ↦
        ((SymplecticGeometry.hyperplaneProj q.1.1,
          SymplecticGeometry.hyperplaneIncl q.1.1).1, (q.1.2, hyperplaneRotDiffeo q.1.2).2)) := by
    rw [show (fun q : { q : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) //
        (SymplecticGeometry.hyperplaneProj q.1, SymplecticGeometry.hyperplaneIncl q.1).2 =
          (q.2, hyperplaneRotDiffeo q.2).1 } ↦
        ((SymplecticGeometry.hyperplaneProj q.1.1,
          SymplecticGeometry.hyperplaneIncl q.1.1).1, (q.1.2, hyperplaneRotDiffeo q.1.2).2)) =
        fun q ↦ (q.1.1.1, hyperplaneRotDiffeo q.1.2) from
      funext fun q ↦ Prod.ext (SymplecticGeometry.hyperplaneProj_apply _) rfl]
    have hmap : Continuous (fun q : { q : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) //
        SymplecticGeometry.hyperplaneIncl q.1 = q.2 } ↦
        (q.1.1.1, hyperplaneRotDiffeo q.1.2)) :=
      (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (hyperplaneRotDiffeo.continuous.comp (continuous_snd.comp continuous_subtype_val))
    let inv : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) :=
      fun p ↦ ((p.1, (hyperplaneRotDiffeo.symm p.2).2.1), hyperplaneRotDiffeo.symm p.2)
    have hinv : Continuous inv :=
      (continuous_fst.prodMk (continuous_fst.comp (continuous_snd.comp
        (hyperplaneRotDiffeo.symm.continuous.comp continuous_snd)))).prodMk
        (hyperplaneRotDiffeo.symm.continuous.comp continuous_snd)
    have hleft : ∀ q : { q : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) //
        SymplecticGeometry.hyperplaneIncl q.1 = q.2 },
        inv (q.1.1.1, hyperplaneRotDiffeo q.1.2) = q.1 := by
      rintro ⟨⟨⟨x, t⟩, m⟩, hq⟩
      have hq' : (x, (t, 0)) = m := by
        simpa [SymplecticGeometry.hyperplaneIncl_apply] using hq
      have hrot : hyperplaneRotDiffeo.symm (hyperplaneRotDiffeo m) = m :=
        hyperplaneRotDiffeo.left_inv m
      dsimp only [inv]; rw [hrot, ← hq']
    have hcomp_emb : Topology.IsEmbedding (inv ∘ fun q : { q : ((ℝ × ℝ) × ℝ) ×
        ((ℝ × ℝ) × (ℝ × ℝ)) // SymplecticGeometry.hyperplaneIncl q.1 = q.2 } ↦
        (q.1.1.1, hyperplaneRotDiffeo q.1.2)) := by
      rw [show (inv ∘ fun q : { q : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) //
          SymplecticGeometry.hyperplaneIncl q.1 = q.2 } ↦
          (q.1.1.1, hyperplaneRotDiffeo q.1.2)) = Subtype.val from funext hleft]
      exact Topology.IsEmbedding.subtypeVal
    exact Topology.IsEmbedding.of_comp hmap hinv hcomp_emb
  have htrans₂ :
      let inst₁ := TauCeti.transverseFiberProductChartedSpace (by simp)
        (isLagrangianCorrespondence_coisotropic_left
          SymplecticGeometry.isSymplectic_hyperplaneAmbientForm.isNondegenerate
          SymplecticGeometry.isSymplectic_hyperplaneReducedForm.isNondegenerate
          SymplecticGeometry.isSmoothEmbedding_hyperplaneIncl.contMDiff
          SymplecticGeometry.isSmoothEmbedding_hyperplaneIncl.isImmersion
          SymplecticGeometry.isSmoothEmbedding_hyperplaneIncl.isEmbedding
          SymplecticGeometry.isCoisotropicEmbedding_hyperplaneIncl.isCoisotropicMap
          SymplecticGeometry.isSubmersion_hyperplaneProj.contMDiff
          (SymplecticGeometry.isSubmersion_hyperplaneProj.surjective_mfderiv (by simp))
          SymplecticGeometry.mpullback_hyperplaneProj_eq_hyperplaneIncl |> fun h ↦
          ((isLagrangianCorrespondence_iff_twistedProd _ _ _ _).1 h).isImmersion.contMDiff.snd)
        ((isLagrangianCorrespondence_iff_twistedProd _ _ _ _).1
          isLagrangianCorrespondence_hyperplaneRotDiffeo).isImmersion.contMDiff.fst htrans₁
      ∀ r : { q : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) //
          SymplecticGeometry.hyperplaneIncl q.1 = q.2 } × ((ℝ × ℝ) × ℝ),
        hyperplaneRotDiffeo r.1.1.2 = SymplecticGeometry.hyperplaneIncl r.2 →
        (mfderiv 𝓘(ℝ, Fin (finrank ℝ ((ℝ × ℝ) × ℝ) + finrank ℝ ((ℝ × ℝ) × (ℝ × ℝ)) -
            finrank ℝ ((ℝ × ℝ) × (ℝ × ℝ))) → ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ))
          (fun q : { q : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) //
              SymplecticGeometry.hyperplaneIncl q.1 = q.2 } ↦
            hyperplaneRotDiffeo q.1.2) r.1).range ⊔
          (((tangentSpaceCast (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ))
            (SymplecticGeometry.hyperplaneIncl r.2) (hyperplaneRotDiffeo r.1.1.2)
            ).toContinuousLinearMap).comp
            (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ))
              SymplecticGeometry.hyperplaneIncl r.2)).range = ⊤ := by
    intro inst₁ r hr
    let Iamb := 𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)
    let K₂ := 𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)
    let KF := 𝓘(ℝ, Fin (finrank ℝ ((ℝ × ℝ) × ℝ) + finrank ℝ ((ℝ × ℝ) × (ℝ × ℝ)) -
      finrank ℝ ((ℝ × ℝ) × (ℝ × ℝ))) → ℝ)
    let f₁ : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) :=
      fun z ↦ (SymplecticGeometry.hyperplaneProj z, SymplecticGeometry.hyperplaneIncl z).2
    let g₁ : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) :=
      fun y ↦ (y, hyperplaneRotDiffeo y).1
    have hf₁ : ContMDiff K₂ Iamb ∞ f₁ :=
      SymplecticGeometry.isSmoothEmbedding_hyperplaneIncl.contMDiff
    have hg₁ : ContMDiff Iamb Iamb ∞ g₁ := contMDiff_id
    have := TauCeti.isManifold_transverseFiberProduct (by simp) hf₁ hg₁ htrans₁
    have hp₁ : ContMDiff KF Iamb ∞
        (fun q : { q : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) // f₁ q.1 = g₁ q.2 } ↦ q.1.2) :=
      ((TauCeti.isSmoothEmbedding_coe_transverseFiberProduct (by simp) hf₁ hg₁ htrans₁
        ).contMDiff).snd
    rw [eq_top_iff]; rintro v -
    let ev := TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ, ℝ × ℝ))
      (hyperplaneRotDiffeo r.1.1.2) v
    let u₀ : TangentSpace K₂ r.1.1.1 :=
      (TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ)) r.1.1.1).symm
        (ev.1, ev.2.2)
    let u : TangentSpace Iamb r.1.1.2 :=
      (TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ, ℝ × ℝ))
        r.1.1.2).symm (ev.1, (ev.2.2, 0))
    have hdu : mfderiv K₂ Iamb f₁ r.1.1.1 u₀ =
        tangentSpaceCast Iamb (g₁ r.1.1.2) (f₁ r.1.1.1) (mfderiv Iamb Iamb g₁ r.1.1.2 u) := by
      have hg1_eq : mfderiv Iamb Iamb g₁ r.1.1.2 = ContinuousLinearMap.id ℝ _ := mfderiv_id
      apply (TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ, ℝ × ℝ))
        (f₁ r.1.1.1)).injective
      change TauCeti.Manifold.tangentSpaceProdEquiv (SymplecticGeometry.hyperplaneIncl r.1.1.1)
          (mfderiv K₂ Iamb SymplecticGeometry.hyperplaneIncl r.1.1.1 u₀) =
        TauCeti.Manifold.tangentSpaceProdEquiv (f₁ r.1.1.1)
          (tangentSpaceCast Iamb (g₁ r.1.1.2) (f₁ r.1.1.1) (mfderiv Iamb Iamb g₁ r.1.1.2 u))
      rw [mfderiv_hyperplaneIncl_apply, hg1_eq, ContinuousLinearMap.id_apply]
      have hcast_eq : ∀ (a b : (ℝ × ℝ) × (ℝ × ℝ)) (hab : a = b) (ξ : TangentSpace Iamb a),
          TauCeti.Manifold.tangentSpaceProdEquiv b (tangentSpaceCast Iamb a b ξ) =
            TauCeti.Manifold.tangentSpaceProdEquiv a ξ := by
        intro a b hab ξ; cases hab; rfl
      rw [hcast_eq _ _ r.1.2.symm u, ContinuousLinearEquiv.apply_symm_apply,
        ContinuousLinearEquiv.apply_symm_apply]
      rfl
    obtain ⟨ξ, -, hξ⟩ := TauCeti.exists_mfderiv_eq_of_transverseFiberProduct (by simp) hf₁ hg₁
      htrans₁ r.1 u₀ u hdu
    have hcomp_rot : mfderiv KF Iamb (fun q ↦ hyperplaneRotDiffeo q.1.2) r.1 ξ =
        mfderiv Iamb Iamb hyperplaneRotDiffeo r.1.1.2
          (mfderiv KF Iamb (fun q ↦ q.1.2) r.1 ξ) :=
      DFunLike.congr_fun
        (mfderiv_comp r.1
          ((hyperplaneRotDiffeo.contMDiff r.1.1.2).mdifferentiableAt (by simp))
          ((hp₁ r.1).mdifferentiableAt (by simp))) ξ
    let vL : TangentSpace Iamb (hyperplaneRotDiffeo r.1.1.2) :=
      (TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ, ℝ × ℝ))
        (hyperplaneRotDiffeo r.1.1.2)).symm (ev.1, (0, ev.2.2))
    have hrot_u : mfderiv Iamb Iamb hyperplaneRotDiffeo r.1.1.2 u = vL := by
      apply (TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ, ℝ × ℝ))
        (hyperplaneRotDiffeo r.1.1.2)).injective
      rw [mfderiv_hyperplaneRotDiffeo_apply, ContinuousLinearEquiv.apply_symm_apply,
        ContinuousLinearEquiv.apply_symm_apply]
      refine Prod.ext rfl (Prod.ext neg_zero rfl)
    have hmem_L : vL ∈
        (mfderiv KF Iamb (fun q ↦ hyperplaneRotDiffeo q.1.2) r.1).range :=
      ⟨ξ, by
        change mfderiv KF Iamb (fun q ↦ hyperplaneRotDiffeo q.1.2) r.1 ξ = vL
        rw [hcomp_rot, hξ, hrot_u]⟩
    let w : TangentSpace K₂ r.2 :=
      (TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ)) r.2).symm
        ((0, 0), ev.2.1)
    let vR : TangentSpace Iamb (hyperplaneRotDiffeo r.1.1.2) :=
      (TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ, ℝ × ℝ))
        (hyperplaneRotDiffeo r.1.1.2)).symm ((0, 0), (ev.2.1, 0))
    have hinc_w : (((tangentSpaceCast Iamb (SymplecticGeometry.hyperplaneIncl r.2)
        (hyperplaneRotDiffeo r.1.1.2)).toContinuousLinearMap).comp
        (mfderiv K₂ Iamb SymplecticGeometry.hyperplaneIncl r.2)) w = vR := by
      apply (TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ, ℝ × ℝ))
        (hyperplaneRotDiffeo r.1.1.2)).injective
      have hcast_eq : ∀ (a b : (ℝ × ℝ) × (ℝ × ℝ)) (hab : a = b) (ξ : TangentSpace Iamb a),
          TauCeti.Manifold.tangentSpaceProdEquiv b (tangentSpaceCast Iamb a b ξ) =
            TauCeti.Manifold.tangentSpaceProdEquiv a ξ := by
        intro a b hab ξ; cases hab; rfl
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
      change TauCeti.Manifold.tangentSpaceProdEquiv (hyperplaneRotDiffeo r.1.1.2)
          (tangentSpaceCast Iamb (SymplecticGeometry.hyperplaneIncl r.2)
            (hyperplaneRotDiffeo r.1.1.2)
            (mfderiv K₂ Iamb SymplecticGeometry.hyperplaneIncl r.2 w)) = ((0, 0), (ev.2.1, 0))
      rw [hcast_eq _ _ hr.symm _, mfderiv_hyperplaneIncl_apply,
        ContinuousLinearEquiv.apply_symm_apply]
      rfl
    have hmem_R : vR ∈
        (((tangentSpaceCast Iamb (SymplecticGeometry.hyperplaneIncl r.2)
          (hyperplaneRotDiffeo r.1.1.2)).toContinuousLinearMap).comp
          (mfderiv K₂ Iamb SymplecticGeometry.hyperplaneIncl r.2)).range :=
      ⟨w, hinc_w⟩
    have hv_sum : vL + vR = v := by
      apply (TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ, ℝ × ℝ))
        (hyperplaneRotDiffeo r.1.1.2)).injective
      rw [map_add, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
      exact Prod.ext (add_zero (ev.1 : ℝ × ℝ))
        (Prod.ext (zero_add (ev.2 : ℝ × ℝ).1) (add_zero (ev.2 : ℝ × ℝ).2))
    rw [← hv_sum]
    exact Submodule.add_mem_sup hmem_L hmem_R
  have hemb₂ : Topology.IsEmbedding
      (fun r : { r : { q : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) //
          (SymplecticGeometry.hyperplaneProj q.1, SymplecticGeometry.hyperplaneIncl q.1).2 =
            (q.2, hyperplaneRotDiffeo q.2).1 } × ((ℝ × ℝ) × ℝ) //
          ((SymplecticGeometry.hyperplaneProj r.1.1.1,
            SymplecticGeometry.hyperplaneIncl r.1.1.1).1,
            (r.1.1.2, hyperplaneRotDiffeo r.1.1.2).2).2 =
            (SymplecticGeometry.hyperplaneIncl r.2,
              SymplecticGeometry.hyperplaneProj r.2).1 } ↦
        ((SymplecticGeometry.hyperplaneProj r.1.1.1.1,
          SymplecticGeometry.hyperplaneIncl r.1.1.1.1).1,
          SymplecticGeometry.hyperplaneProj r.1.2)) := by
    rw [show (fun r : { r : { q : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) //
        (SymplecticGeometry.hyperplaneProj q.1, SymplecticGeometry.hyperplaneIncl q.1).2 =
          (q.2, hyperplaneRotDiffeo q.2).1 } × ((ℝ × ℝ) × ℝ) //
        ((SymplecticGeometry.hyperplaneProj r.1.1.1,
          SymplecticGeometry.hyperplaneIncl r.1.1.1).1,
          (r.1.1.2, hyperplaneRotDiffeo r.1.1.2).2).2 =
          (SymplecticGeometry.hyperplaneIncl r.2,
            SymplecticGeometry.hyperplaneProj r.2).1 } ↦
        ((SymplecticGeometry.hyperplaneProj r.1.1.1.1,
          SymplecticGeometry.hyperplaneIncl r.1.1.1.1).1,
          SymplecticGeometry.hyperplaneProj r.1.2)) =
        fun r ↦ (r.1.1.1.1.1, r.1.2.1) from
      funext fun r ↦ Prod.ext (SymplecticGeometry.hyperplaneProj_apply _)
        (SymplecticGeometry.hyperplaneProj_apply _)]
    let ι_amb : { r : { q : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) //
        SymplecticGeometry.hyperplaneIncl q.1 = q.2 } × ((ℝ × ℝ) × ℝ) //
        hyperplaneRotDiffeo r.1.1.2 = SymplecticGeometry.hyperplaneIncl r.2 } →
        (((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) × ((ℝ × ℝ) × ℝ) :=
      fun r ↦ (r.1.1.1, r.1.2)
    have hι_amb : Topology.IsEmbedding ι_amb :=
      (Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.id).comp
        Topology.IsEmbedding.subtypeVal
    have hmap₂ : Continuous (fun r : { r : { q : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) //
        SymplecticGeometry.hyperplaneIncl q.1 = q.2 } × ((ℝ × ℝ) × ℝ) //
        hyperplaneRotDiffeo r.1.1.2 = SymplecticGeometry.hyperplaneIncl r.2 } ↦
        (r.1.1.1.1.1, r.1.2.1)) := by
      change Continuous (fun r ↦ ((ι_amb r).1.1.1, (ι_amb r).2.1))
      exact (continuous_fst.comp
        (continuous_fst.comp (continuous_fst.comp hι_amb.continuous))).prodMk
        (continuous_fst.comp (continuous_snd.comp hι_amb.continuous))
    let inv₂ : (ℝ × ℝ) × (ℝ × ℝ) → (((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) × ((ℝ × ℝ) × ℝ) :=
      fun p ↦ (((p.1, 0), (p.1, (0, 0))), (p.2, 0))
    have hinv₂ : Continuous inv₂ :=
      ((continuous_fst.prodMk continuous_const).prodMk
        (continuous_fst.prodMk continuous_const)).prodMk (continuous_snd.prodMk continuous_const)
    have hleft₂ : ∀ r : { r : { q : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) //
        SymplecticGeometry.hyperplaneIncl q.1 = q.2 } × ((ℝ × ℝ) × ℝ) //
        hyperplaneRotDiffeo r.1.1.2 = SymplecticGeometry.hyperplaneIncl r.2 },
        inv₂ (r.1.1.1.1.1, r.1.2.1) = ι_amb r := by
      rintro ⟨⟨⟨⟨⟨x₁, t₁⟩, m⟩, hm⟩, ⟨x₂, t₂⟩⟩, hr⟩
      have hm' : (x₁, (t₁, 0)) = m := by
        simpa [SymplecticGeometry.hyperplaneIncl_apply] using hm
      subst hm'
      have ht₁ : t₁ = 0 := by
        have := congrArg (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.2.2) hr
        simpa [SymplecticGeometry.hyperplaneIncl_apply, hyperplaneRotDiffeo_apply] using this
      have ht₂ : t₂ = 0 := by
        have := congrArg (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.2.1) hr
        simpa [SymplecticGeometry.hyperplaneIncl_apply, hyperplaneRotDiffeo_apply] using this.symm
      subst ht₁; subst ht₂; rfl
    have hcomp_emb₂ : Topology.IsEmbedding (inv₂ ∘ fun r : { r : { q : ((ℝ × ℝ) × ℝ) ×
        ((ℝ × ℝ) × (ℝ × ℝ)) // SymplecticGeometry.hyperplaneIncl q.1 = q.2 } × ((ℝ × ℝ) × ℝ) //
        hyperplaneRotDiffeo r.1.1.2 = SymplecticGeometry.hyperplaneIncl r.2 } ↦
        (r.1.1.1.1.1, r.1.2.1)) := by
      rw [show (inv₂ ∘ fun r : { r : { q : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) //
          SymplecticGeometry.hyperplaneIncl q.1 = q.2 } × ((ℝ × ℝ) × ℝ) //
          hyperplaneRotDiffeo r.1.1.2 = SymplecticGeometry.hyperplaneIncl r.2 } ↦
          (r.1.1.1.1.1, r.1.2.1)) = ι_amb from funext hleft₂]
      exact hι_amb
    exact Topology.IsEmbedding.of_comp hmap₂ hinv₂ hcomp_emb₂
  let r₀ : { r : { q : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) //
      (SymplecticGeometry.hyperplaneProj q.1, SymplecticGeometry.hyperplaneIncl q.1).2 =
        (q.2, hyperplaneRotDiffeo q.2).1 } × ((ℝ × ℝ) × ℝ) //
      ((SymplecticGeometry.hyperplaneProj r.1.1.1,
        SymplecticGeometry.hyperplaneIncl r.1.1.1).1,
        (r.1.1.2, hyperplaneRotDiffeo r.1.1.2).2).2 =
        (SymplecticGeometry.hyperplaneIncl r.2,
          SymplecticGeometry.hyperplaneProj r.2).1 } :=
    ⟨(⟨((x₀, 0), (x₀, (0, 0))), by simp [SymplecticGeometry.hyperplaneIncl_apply]⟩, (x₀, 0)),
      by simp [SymplecticGeometry.hyperplaneIncl_apply, hyperplaneRotDiffeo_apply]⟩
  have hr₀_eq : (SymplecticGeometry.hyperplaneProj r₀.1.1.1.1,
      SymplecticGeometry.hyperplaneProj r₀.1.2) = (γ₁ t₀, γ₂ t₀) := by
    simpa [r₀, SymplecticGeometry.hyperplaneProj_apply] using hx₀_eq
  have hhQ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) 1 hQ := by
    have hd : ContDiff ℝ ∞ hQ :=
      (((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).pow 2).add
        ((contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).pow 2)).div_const 2
    exact hd.contMDiff.of_le (by simp)
  obtain ⟨_, U_L, hx₀, Θ_L, hdΘ, hvan, hIcc⟩ :=
    exists_adapted_potential_coisotropic_reduced_defect
      SymplecticGeometry.isSymplectic_hyperplaneReducedForm
      SymplecticGeometry.isSymplectic_hyperplaneAmbientForm
      SymplecticGeometry.isSymplectic_hyperplaneAmbientForm
      SymplecticGeometry.isSymplectic_hyperplaneReducedForm
      SymplecticGeometry.isSmoothEmbedding_hyperplaneIncl.contMDiff
      SymplecticGeometry.isSmoothEmbedding_hyperplaneIncl.isImmersion
      SymplecticGeometry.isSmoothEmbedding_hyperplaneIncl.isEmbedding
      SymplecticGeometry.isCoisotropicEmbedding_hyperplaneIncl.isCoisotropicMap
      SymplecticGeometry.isSubmersion_hyperplaneProj.contMDiff
      (SymplecticGeometry.isSubmersion_hyperplaneProj.surjective_mfderiv (by simp))
      SymplecticGeometry.mpullback_hyperplaneProj_eq_hyperplaneIncl
      isLagrangianCorrespondence_hyperplaneRotDiffeo
      SymplecticGeometry.isSmoothEmbedding_hyperplaneIncl.contMDiff
      SymplecticGeometry.isSmoothEmbedding_hyperplaneIncl.isImmersion
      SymplecticGeometry.isSmoothEmbedding_hyperplaneIncl.isEmbedding
      SymplecticGeometry.isCoisotropicEmbedding_hyperplaneIncl.isCoisotropicMap
      SymplecticGeometry.isSubmersion_hyperplaneProj.contMDiff
      (SymplecticGeometry.isSubmersion_hyperplaneProj.surjective_mfderiv (by simp))
      SymplecticGeometry.mpullback_hyperplaneProj_eq_hyperplaneIncl
      htrans₁ hemb₁ htrans₂ hemb₂
      (hQ₁ := hQ) (h₁ := hM) (h₂ := hM) (hQ₂ := hQ)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
      hr₀_eq hγ₁ hγ₂ hhQ hhQ
  exact ⟨U_L, hx₀, Θ_L, hdΘ, hvan, hIcc⟩

end TransversalityAndReduction

/-! ### 2. Formal Errata Counterexamples and Non-Vacuity Witnesses -/

section ErrataAndNonVacuity

private lemma inv_one_add_sq_add_bound {s τ : ℝ} (hs : s ∈ Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)) :
    2 * |s + τ| / (1 + (s + τ) ^ 2) ^ 2 ≤ 2 * (1 + τ ^ 2)⁻¹ := by
  have h1 : 0 < 1 + (s + τ) ^ 2 := by positivity
  have h2 : 2 * |s + τ| ≤ 1 + (s + τ) ^ 2 := by nlinarith [sq_abs (s + τ), sq_nonneg (1 - |s + τ|)]
  have h3 : 1 + τ ^ 2 ≤ 2 * (1 + (s + τ) ^ 2) := by
    have hs2 : s ^ 2 ≤ 1 / 4 := by nlinarith [hs.1, hs.2]
    nlinarith [sq_nonneg (2 * (s + τ) - τ)]
  calc 2 * |s + τ| / (1 + (s + τ) ^ 2) ^ 2
      ≤ (1 + (s + τ) ^ 2) / (1 + (s + τ) ^ 2) ^ 2 :=
        div_le_div_of_nonneg_right h2 (sq_nonneg _)
    _ = (1 + (s + τ) ^ 2)⁻¹ := by field_simp
    _ ≤ 2 * (1 + τ ^ 2)⁻¹ := by
        rw [← one_div, ← div_eq_mul_inv]
        exact (div_le_div_iff₀ h1 (by positivity)).2 (by linarith)

private lemma hasDerivAt_inv_one_add_sq_add (s τ : ℝ) :
    HasDerivAt (fun q ↦ (1 + (q + τ) ^ 2)⁻¹)
      (-(2 * (s + τ)) / (1 + (s + τ) ^ 2) ^ 2) s := by
  have hne : 1 + (s + τ) ^ 2 ≠ 0 := by positivity
  have hd : HasDerivAt (fun q ↦ 1 + (q + τ) ^ 2) (2 * (s + τ)) s := by
    have hp := (((hasDerivAt_id s).add_const τ).pow 2).const_add 1
    simpa [Nat.cast_ofNat, pow_one] using hp
  exact ((hasDerivAt_inv hne).comp s hd).congr_deriv (by field_simp [hne])

private lemma hasDerivAt_inv_one_add_sq_sub (s τ : ℝ) :
    HasDerivAt (fun q ↦ (1 + (q - τ) ^ 2)⁻¹)
      (-(2 * (s - τ)) / (1 + (s - τ) ^ 2) ^ 2) s := by
  have hne : 1 + (s - τ) ^ 2 ≠ 0 := by positivity
  have hd : HasDerivAt (fun q ↦ 1 + (q - τ) ^ 2) (2 * (s - τ)) s := by
    have hp := (((hasDerivAt_id s).sub_const τ).pow 2).const_add 1
    simpa [Nat.cast_ofNat, pow_one] using hp
  exact ((hasDerivAt_inv hne).comp s hd).congr_deriv (by field_simp [hne])

private lemma norm_deriv_inv_one_add_sq_add_le {s τ : ℝ}
    (hs : s ∈ Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)) :
    ‖-(2 * (s + τ)) / (1 + (s + τ) ^ 2) ^ 2‖ ≤ 2 * (1 + τ ^ 2)⁻¹ := by
  rw [Real.norm_eq_abs, abs_div, abs_neg, abs_mul, abs_two,
    abs_of_pos (sq_pos_of_pos (by positivity : 0 < 1 + (s + τ) ^ 2))]
  exact inv_one_add_sq_add_bound hs

private lemma norm_deriv_inv_one_add_sq_sub_le {s τ : ℝ}
    (hs : s ∈ Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)) :
    ‖-(2 * (s - τ)) / (1 + (s - τ) ^ 2) ^ 2‖ ≤ 2 * (1 + τ ^ 2)⁻¹ := by
  rw [Real.norm_eq_abs, abs_div, abs_neg, abs_mul, abs_two,
    abs_of_pos (sq_pos_of_pos (by positivity : 0 < 1 + (s - τ) ^ 2))]
  have h := inv_one_add_sq_add_bound (τ := -τ) hs
  simpa [sub_eq_add_neg, neg_sq] using h

private lemma tendsto_type1_foldedCurve_realZeroSection {x₁ x₂ : ℝ → ℝ} {h₁ h₂ : TR → ℝ}
    {g : ℝ → ℝ} (hg : Tendsto g atTop (𝓝 0))
    (heq : ∀ τ : ℝ, -(h₂ (realZeroSection (x₂ (0 + τ))) -
      h₁ (realZeroSection (x₁ (0 - τ)))) = g τ) :
    Tendsto (fun τ ↦ type1AdaptedPotential.1
        (foldedCurve (fun t ↦ realZeroSection (x₁ t)) (fun t ↦ realZeroSection (x₂ t)) 0 τ)
        ![TauCeti.Manifold.curveVelocity IR2
          (fun q ↦ foldedCurve (fun t ↦ realZeroSection (x₁ t))
            (fun t ↦ realZeroSection (x₂ t)) q τ) 0] -
        (h₂ (realZeroSection (x₂ (0 + τ))) - h₁ (realZeroSection (x₁ (0 - τ)))))
      atTop (𝓝 0) := by
  have h0 : (fun τ : ℝ ↦ type1AdaptedPotential.1
      (foldedCurve (fun t ↦ realZeroSection (x₁ t)) (fun t ↦ realZeroSection (x₂ t)) 0 τ)
      ![TauCeti.Manifold.curveVelocity IR2
        (fun q ↦ foldedCurve (fun t ↦ realZeroSection (x₁ t))
          (fun t ↦ realZeroSection (x₂ t)) q τ) 0] -
      (h₂ (realZeroSection (x₂ (0 + τ))) - h₁ (realZeroSection (x₁ (0 - τ))))) = g := by
    funext τ
    rw [foldedCurve_apply, (zeroMomentumLocusParam_apply (x₁ (0 - τ)) (x₂ (0 + τ))).symm,
      type1AdaptedPotential_zeroMomentumLocusParam]
    simpa using heq τ
  rwa [h0]

/-- **Formal counterexample to `eq. (18)` (`arXivV3.tex:212`)**: on `T^* ℝ` with adapted
potential `type1AdaptedPotential` along `L_0 = {p = p₂ = 0}`, all standing hypotheses of
`eq. (18)` hold for `γ₁ s = (0, 0)`, `γ₂ s = (s, 0)`, `h₁ = 0`, `h₂ z = (1 + z.proj^2)⁻¹`,
and `dS/dt₁₂ = 1 ≠ h₁ (γ₁ 0) - h₂ (γ₂ 0) = -1` (confirming `h₂ - h₁ = 1`). -/
theorem counterexample_eq18_sign_arXivV3_line212 :
    let γ₁ : ℝ → TR := fun _ ↦ realZeroSection 0
    let γ₂ : ℝ → TR := fun s ↦ realZeroSection s
    let h₁ : TR → ℝ := fun _ ↦ 0
    let h₂ : TR → ℝ := fun z ↦ (1 + z.proj ^ 2)⁻¹
    ContMDiff 𝓘(ℝ, ℝ) IR 2 γ₁ ∧ ContMDiff 𝓘(ℝ, ℝ) IR 2 γ₂ ∧
      ContMDiff IR 𝓘(ℝ) 1 h₁ ∧ ContMDiff IR 𝓘(ℝ) 1 h₂ ∧
      mextDerivₗ IR2 1 type1AdaptedPotential = -(SmoothTwoForm.twistedProd ωR ωR) ∧
      type1AdaptedPotential.1 (γ₁ 0, γ₂ 0) = 0 ∧
      HasDerivAt (fun s ↦ foldedAction type1AdaptedPotential (foldedHamiltonian h₁ h₂)
        (foldedCurve γ₁ γ₂ s) (fun _ ↦ 0) (γ₁ s, γ₂ s)) 1 0 ∧
      (1 : ℝ) ≠ h₁ (γ₁ 0) - h₂ (γ₂ 0) := by
  intro γ₁ γ₂ h₁ h₂
  have hγ₁ : ContMDiff 𝓘(ℝ, ℝ) IR 2 γ₁ := contMDiff_const
  have hγ₂ : ContMDiff 𝓘(ℝ, ℝ) IR 2 γ₂ :=
    isSmoothEmbedding_realZeroSection.contMDiff.of_le (by simp)
  have hh₁ : ContMDiff IR 𝓘(ℝ) 1 h₁ := contMDiff_const
  have hh₂ : ContMDiff IR 𝓘(ℝ) 1 h₂ :=
    (((contDiff_const.add (contDiff_id.pow 2)).inv fun x ↦ by positivity).contMDiff.comp
      (contMDiff_proj (n := ∞) _)).of_le (by simp)
  have hint_eq : ∀ s τ : ℝ, worldlineIntegrand type1AdaptedPotential (foldedHamiltonian h₁ h₂)
      (foldedCurve γ₁ γ₂ s) τ = -(1 + (s + τ) ^ 2)⁻¹ := fun s τ ↦ by
    rw [worldlineIntegrand_apply, foldedCurve_apply,
      show (γ₁ (s - τ), γ₂ (s + τ)) = zeroMomentumLocusParam (0, s + τ) from
        (zeroMomentumLocusParam_apply 0 (s + τ)).symm,
      type1AdaptedPotential_zeroMomentumLocusParam]
    simp [foldedHamiltonian_apply, h₁, h₂, γ₂]
  have hF_int : IntegrableOn (fun τ ↦ worldlineIntegrand type1AdaptedPotential
      (foldedHamiltonian h₁ h₂) (foldedCurve γ₁ γ₂ 0) τ) (Ici 0) := by
    have h0 : (fun τ : ℝ ↦ worldlineIntegrand type1AdaptedPotential (foldedHamiltonian h₁ h₂)
        (foldedCurve γ₁ γ₂ 0) τ) = fun τ ↦ -(1 + τ ^ 2)⁻¹ :=
      funext fun τ ↦ by rw [hint_eq, zero_add]
    rw [h0]; exact integrable_inv_one_add_sq.neg.integrableOn
  have h_bound : ∀ᵐ τ ∂volume.restrict (Ici 0), ∀ s ∈ Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ),
      ‖deriv (fun q ↦ worldlineIntegrand type1AdaptedPotential (foldedHamiltonian h₁ h₂)
        (foldedCurve γ₁ γ₂ q) τ) s‖ ≤ 2 * (1 + τ ^ 2)⁻¹ :=
    Filter.Eventually.of_forall fun τ s hs ↦ by
      simp_rw [hint_eq]
      have hd : HasDerivAt (fun q ↦ -(1 + (q + τ) ^ 2)⁻¹)
          (-(-(2 * (s + τ)) / (1 + (s + τ) ^ 2) ^ 2)) s :=
        (hasDerivAt_inv_one_add_sq_add s τ).neg
      rw [hd.deriv, norm_neg]
      exact norm_deriv_inv_one_add_sq_add_le hs
  have h_tail := tendsto_type1_foldedCurve_realZeroSection (x₁ := fun _ ↦ 0) (x₂ := id)
    (h₁ := h₁) (h₂ := h₂) (g := fun τ ↦ -(1 + τ ^ 2)⁻¹)
    (by simpa using ((tendsto_atTop_mono (f := id) (g := fun τ : ℝ ↦ 1 + τ ^ 2)
      (fun τ ↦ by dsimp; nlinarith [sq_nonneg (τ - 1 / 2)])
      tendsto_id).inv_tendsto_atTop).neg)
    fun τ ↦ by simp [h₁, h₂]
  have hder := hasDerivAt_foldedAction_Ici_timeIndep ωR ωR type1AdaptedPotential
    mextDerivₗ_type1AdaptedPotential (Ioo_mem_nhds (by norm_num) (by norm_num)) hγ₁ hγ₂ hh₁ hh₂
    hF_int h_bound (integrable_inv_one_add_sq.const_mul 2).integrableOn
    (by
      change type1AdaptedPotential.1 (realZeroSection 0, realZeroSection 0) = 0
      rw [← zeroMomentumLocusParam_apply 0 0]
      exact type1AdaptedPotential_zeroMomentumLocusParam (0, 0))
    h_tail
  have hval : h₂ (γ₂ 0) - h₁ (γ₁ 0) = 1 := by simp [h₁, h₂, γ₂]
  have hbad : (1 : ℝ) ≠ h₁ (γ₁ 0) - h₂ (γ₂ 0) := by simp [h₁, h₂, γ₂]; norm_num
  rw [hval] at hder
  exact ⟨hγ₁, hγ₂, hh₁, hh₂, mextDerivₗ_type1AdaptedPotential,
    by
      change type1AdaptedPotential.1 (realZeroSection 0, realZeroSection 0) = 0
      rw [← zeroMomentumLocusParam_apply 0 0]
      exact type1AdaptedPotential_zeroMomentumLocusParam (0, 0),
    hder, hbad⟩

/-- **Formal counterexample to `arXivV3.tex:274`**: with `S_D_time s = s`, `h₁ = 0`, and
`h₂ z = -(1 + z.proj^2)⁻¹`, all standing hypotheses hold and `dS/dt₁₂ = 0` at `t₀ = 0`, yet
`h₂ (γ₂ 0) = -1 ≠ h₁ (γ₁ 0) + deriv S_D_time 0 = 1` (confirming `h₂ = h₁ - ∂S_D/∂t₁₂`). -/
theorem counterexample_timeDep_sign_arXivV3_line274 :
    let γ₁ : ℝ → TR := fun _ ↦ realZeroSection 0
    let γ₂ : ℝ → TR := fun s ↦ realZeroSection s
    let h₁ : TR → ℝ := fun _ ↦ 0
    let h₂ : TR → ℝ := fun z ↦ -(1 + z.proj ^ 2)⁻¹
    let S_D_time : ℝ → ℝ := id
    ContMDiff 𝓘(ℝ, ℝ) IR 2 γ₁ ∧ ContMDiff 𝓘(ℝ, ℝ) IR 2 γ₂ ∧
      ContMDiff IR 𝓘(ℝ) 1 h₁ ∧ ContMDiff IR 𝓘(ℝ) 1 h₂ ∧
      HasDerivAt (fun s ↦ foldedAction type1AdaptedPotential (foldedHamiltonian h₁ h₂)
        (foldedCurve γ₁ γ₂ s) (fun _ ↦ S_D_time s) (γ₁ s, γ₂ s)) 0 0 ∧
      h₂ (γ₂ 0) ≠ h₁ (γ₁ 0) + deriv S_D_time 0 := by
  intro γ₁ γ₂ h₁ h₂ S_D_time
  have hγ₁ : ContMDiff 𝓘(ℝ, ℝ) IR 2 γ₁ := contMDiff_const
  have hγ₂ : ContMDiff 𝓘(ℝ, ℝ) IR 2 γ₂ :=
    isSmoothEmbedding_realZeroSection.contMDiff.of_le (by simp)
  have hh₁ : ContMDiff IR 𝓘(ℝ) 1 h₁ := contMDiff_const
  have hh₂ : ContMDiff IR 𝓘(ℝ) 1 h₂ :=
    (((contDiff_const.add (contDiff_id.pow 2)).inv fun x ↦ by positivity).neg.contMDiff.comp
      (contMDiff_proj (n := ∞) _)).of_le (by simp)
  have hint_eq : ∀ s τ : ℝ, worldlineIntegrand type1AdaptedPotential (foldedHamiltonian h₁ h₂)
      (foldedCurve γ₁ γ₂ s) τ = (1 + (s + τ) ^ 2)⁻¹ := fun s τ ↦ by
    rw [worldlineIntegrand_apply, foldedCurve_apply,
      show (γ₁ (s - τ), γ₂ (s + τ)) = zeroMomentumLocusParam (0, s + τ) from
        (zeroMomentumLocusParam_apply 0 (s + τ)).symm,
      type1AdaptedPotential_zeroMomentumLocusParam]
    simp [foldedHamiltonian_apply, h₁, h₂, γ₂]
  have hF_int : IntegrableOn (fun τ ↦ worldlineIntegrand type1AdaptedPotential
      (foldedHamiltonian h₁ h₂) (foldedCurve γ₁ γ₂ 0) τ) (Ici 0) := by
    have h0 : (fun τ : ℝ ↦ worldlineIntegrand type1AdaptedPotential (foldedHamiltonian h₁ h₂)
        (foldedCurve γ₁ γ₂ 0) τ) = fun τ ↦ (1 + τ ^ 2)⁻¹ :=
      funext fun τ ↦ by rw [hint_eq, zero_add]
    rw [h0]; exact integrable_inv_one_add_sq.integrableOn
  have h_bound : ∀ᵐ τ ∂volume.restrict (Ici 0), ∀ s ∈ Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ),
      ‖deriv (fun q ↦ worldlineIntegrand type1AdaptedPotential (foldedHamiltonian h₁ h₂)
        (foldedCurve γ₁ γ₂ q) τ) s‖ ≤ 2 * (1 + τ ^ 2)⁻¹ :=
    Filter.Eventually.of_forall fun τ s hs ↦ by
      simp_rw [hint_eq]
      rw [(hasDerivAt_inv_one_add_sq_add s τ).deriv]
      exact norm_deriv_inv_one_add_sq_add_le hs
  have h_tail := tendsto_type1_foldedCurve_realZeroSection (x₁ := fun _ ↦ 0) (x₂ := id)
    (h₁ := h₁) (h₂ := h₂) (g := fun τ ↦ (1 + τ ^ 2)⁻¹)
    ((tendsto_atTop_mono (f := id) (g := fun τ : ℝ ↦ 1 + τ ^ 2)
      (fun τ ↦ by dsimp; nlinarith [sq_nonneg (τ - 1 / 2)])
      tendsto_id).inv_tendsto_atTop)
    fun τ ↦ by simp [h₁, h₂]
  have hder := hasDerivAt_foldedAction_Ici ωR ωR type1AdaptedPotential
    mextDerivₗ_type1AdaptedPotential (Ioo_mem_nhds (by norm_num) (by norm_num)) hγ₁ hγ₂ hh₁ hh₂
    hF_int h_bound (integrable_inv_one_add_sq.const_mul 2).integrableOn
    (by
      change type1AdaptedPotential.1 (realZeroSection 0, realZeroSection 0) = 0
      rw [← zeroMomentumLocusParam_apply 0 0]
      exact type1AdaptedPotential_zeroMomentumLocusParam (0, 0))
    h_tail (hasDerivAt_id 0)
  have hval : (1 : ℝ) + h₂ (γ₂ 0) - h₁ (γ₁ 0) = 0 := by simp [h₁, h₂, γ₂]
  have hbad : h₂ (γ₂ 0) ≠ h₁ (γ₁ 0) + deriv S_D_time 0 := by
    simp [h₁, h₂, γ₂, S_D_time]; norm_num
  rw [hval] at hder
  exact ⟨hγ₁, hγ₂, hh₁, hh₂, hder, hbad⟩

/-- **Time-independent non-vacuity witness**: genuine nontrivial topological defect on `T^* ℝ`
with non-constant curves, non-diagonal defect location `(γ₁ 0, γ₂ 0) ∈ Set.range L_0`,
`h₁ (γ₁ 0) = h₂ (γ₂ 0) = 1 ≠ 0`, and `dS/dt₁₂ = 0`. -/
theorem nonvacuity_timeIndep_topologicalDefect_cotangent :
    let γ₁ : ℝ → TR := fun t ↦ realZeroSection t
    let γ₂ : ℝ → TR := fun t ↦ realZeroSection (t + 1)
    let h₁ : TR → ℝ := fun z ↦ (1 + z.proj ^ 2)⁻¹
    let h₂ : TR → ℝ := fun z ↦ (1 + (z.proj - 1) ^ 2)⁻¹
    γ₁ 0 ≠ γ₁ 1 ∧ γ₂ 0 ≠ γ₂ 1 ∧
      (γ₁ 0, γ₂ 0) ∈ Set.range zeroMomentumLocusParam ∧
      h₁ (γ₁ 0) ≠ 0 ∧ h₂ (γ₂ 0) ≠ 0 ∧ h₂ (γ₂ 0) = h₁ (γ₁ 0) ∧
      HasDerivAt (fun s ↦ foldedAction type1AdaptedPotential (foldedHamiltonian h₁ h₂)
        (foldedCurve γ₁ γ₂ s) (fun _ ↦ 0) (γ₁ s, γ₂ s)) 0 0 := by
  intro γ₁ γ₂ h₁ h₂
  have hγ₁ : ContMDiff 𝓘(ℝ, ℝ) IR 2 γ₁ :=
    isSmoothEmbedding_realZeroSection.contMDiff.of_le (by simp)
  have hγ₂ : ContMDiff 𝓘(ℝ, ℝ) IR 2 γ₂ :=
    (isSmoothEmbedding_realZeroSection.contMDiff.comp (contMDiff_id.add contMDiff_const)).of_le
      (by simp)
  have hh₁ : ContMDiff IR 𝓘(ℝ) 1 h₁ :=
    (((contDiff_const.add (contDiff_id.pow 2)).inv fun x ↦ by positivity).contMDiff.comp
      (contMDiff_proj (n := ∞) _)).of_le (by simp)
  have hh₂ : ContMDiff IR 𝓘(ℝ) 1 h₂ :=
    (((contDiff_const.add ((contDiff_id.sub contDiff_const).pow 2)).inv fun x ↦
      by positivity).contMDiff.comp (contMDiff_proj (n := ∞) _)).of_le (by simp)
  have hint_eq : ∀ s τ : ℝ, worldlineIntegrand type1AdaptedPotential (foldedHamiltonian h₁ h₂)
      (foldedCurve γ₁ γ₂ s) τ = -((1 + (s - τ) ^ 2)⁻¹ + (1 + (s + τ) ^ 2)⁻¹) := fun s τ ↦ by
    rw [worldlineIntegrand_apply, foldedCurve_apply,
      show (γ₁ (s - τ), γ₂ (s + τ)) = zeroMomentumLocusParam (s - τ, s + τ + 1) from
        (zeroMomentumLocusParam_apply (s - τ) (s + τ + 1)).symm,
      type1AdaptedPotential_zeroMomentumLocusParam]
    simp [foldedHamiltonian_apply, h₁, h₂, γ₁, γ₂]
  have hF_int : IntegrableOn (fun τ ↦ worldlineIntegrand type1AdaptedPotential
      (foldedHamiltonian h₁ h₂) (foldedCurve γ₁ γ₂ 0) τ) (Ici 0) := by
    have h0 : (fun τ : ℝ ↦ worldlineIntegrand type1AdaptedPotential (foldedHamiltonian h₁ h₂)
        (foldedCurve γ₁ γ₂ 0) τ) = fun τ ↦ -((1 + τ ^ 2)⁻¹ + (1 + τ ^ 2)⁻¹) := funext fun τ ↦ by
      rw [hint_eq]; simp [zero_sub, zero_add]
    rw [h0]; exact (integrable_inv_one_add_sq.add integrable_inv_one_add_sq).neg.integrableOn
  have h_bound : ∀ᵐ τ ∂volume.restrict (Ici 0), ∀ s ∈ Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ),
      ‖deriv (fun q ↦ worldlineIntegrand type1AdaptedPotential (foldedHamiltonian h₁ h₂)
        (foldedCurve γ₁ γ₂ q) τ) s‖ ≤ 4 * (1 + τ ^ 2)⁻¹ :=
    Filter.Eventually.of_forall fun τ s hs ↦ by
      simp_rw [hint_eq]
      have hd : HasDerivAt (fun q ↦ -((1 + (q - τ) ^ 2)⁻¹ + (1 + (q + τ) ^ 2)⁻¹))
          (-(-(2 * (s - τ)) / (1 + (s - τ) ^ 2) ^ 2 +
            -(2 * (s + τ)) / (1 + (s + τ) ^ 2) ^ 2)) s :=
        ((hasDerivAt_inv_one_add_sq_sub s τ).add (hasDerivAt_inv_one_add_sq_add s τ)).neg
      rw [hd.deriv, norm_neg]
      calc ‖-(2 * (s - τ)) / (1 + (s - τ) ^ 2) ^ 2 + -(2 * (s + τ)) / (1 + (s + τ) ^ 2) ^ 2‖
          ≤ ‖-(2 * (s - τ)) / (1 + (s - τ) ^ 2) ^ 2‖ +
              ‖-(2 * (s + τ)) / (1 + (s + τ) ^ 2) ^ 2‖ := norm_add_le _ _
        _ ≤ 2 * (1 + τ ^ 2)⁻¹ + 2 * (1 + τ ^ 2)⁻¹ :=
            add_le_add (norm_deriv_inv_one_add_sq_sub_le hs)
              (norm_deriv_inv_one_add_sq_add_le hs)
        _ = 4 * (1 + τ ^ 2)⁻¹ := by ring
  have h_tail := tendsto_type1_foldedCurve_realZeroSection (x₁ := id) (x₂ := fun t ↦ t + 1)
    (h₁ := h₁) (h₂ := h₂) (g := fun _ ↦ 0) tendsto_const_nhds fun τ ↦ by simp [h₁, h₂]
  have hder := (hasDerivAt_foldedAction_Ici_timeIndep_iff_eq_zero ωR ωR type1AdaptedPotential
    mextDerivₗ_type1AdaptedPotential (Ioo_mem_nhds (by norm_num) (by norm_num)) hγ₁ hγ₂ hh₁ hh₂
    hF_int h_bound (integrable_inv_one_add_sq.const_mul 4).integrableOn
    (by
      change type1AdaptedPotential.1 (realZeroSection 0, realZeroSection (0 + 1)) = 0
      rw [zero_add, ← zeroMomentumLocusParam_apply 0 1]
      exact type1AdaptedPotential_zeroMomentumLocusParam (0, 1))
    h_tail).mpr (by simp [h₁, h₂, γ₁, γ₂])
  refine ⟨fun h ↦ by
      have hp := congrArg TotalSpace.proj h
      simp [γ₁] at hp,
    fun h ↦ by
      have hp := congrArg TotalSpace.proj h
      simp [γ₂] at hp,
    ⟨(0, 1), by
      rw [zeroMomentumLocusParam_apply]
      exact Prod.ext rfl (congrArg realZeroSection (zero_add 1).symm)⟩,
    by simp [h₁, γ₁], by simp [h₂, γ₂], by simp [h₁, h₂, γ₁, γ₂], hder⟩

/-- **Time-dependent non-vacuity witness**: genuine nontrivial topological defect on `T^* ℝ`
with `deriv S_D_time 0 = 1 ≠ 0`, `h₁ (γ₁ 0) = 2 ≠ 0`, `h₂ (γ₂ 0) = 1 ≠ 0`, and `dS/dt₁₂ = 0`. -/
theorem nonvacuity_timeDep_topologicalDefect_cotangent :
    let γ₁ : ℝ → TR := fun t ↦ realZeroSection t
    let γ₂ : ℝ → TR := fun t ↦ realZeroSection (t + 1)
    let h₁ : TR → ℝ := fun z ↦ 2 * (1 + z.proj ^ 2)⁻¹
    let h₂ : TR → ℝ := fun z ↦ (1 + (z.proj - 1) ^ 2)⁻¹
    let S_D_time : ℝ → ℝ := id
    deriv S_D_time 0 ≠ 0 ∧ h₁ (γ₁ 0) ≠ 0 ∧ h₂ (γ₂ 0) ≠ 0 ∧
      h₂ (γ₂ 0) = h₁ (γ₁ 0) - deriv S_D_time 0 ∧
      HasDerivAt (fun s ↦ foldedAction type1AdaptedPotential (foldedHamiltonian h₁ h₂)
        (foldedCurve γ₁ γ₂ s) (fun _ ↦ S_D_time s) (γ₁ s, γ₂ s)) 0 0 := by
  intro γ₁ γ₂ h₁ h₂ S_D_time
  have hγ₁ : ContMDiff 𝓘(ℝ, ℝ) IR 2 γ₁ :=
    isSmoothEmbedding_realZeroSection.contMDiff.of_le (by simp)
  have hγ₂ : ContMDiff 𝓘(ℝ, ℝ) IR 2 γ₂ :=
    (isSmoothEmbedding_realZeroSection.contMDiff.comp (contMDiff_id.add contMDiff_const)).of_le
      (by simp)
  have hh₁ : ContMDiff IR 𝓘(ℝ) 1 h₁ :=
    ((contDiff_const.mul ((contDiff_const.add (contDiff_id.pow 2)).inv fun x ↦ by
      positivity)).contMDiff.comp (contMDiff_proj (n := ∞) _)).of_le (by simp)
  have hh₂ : ContMDiff IR 𝓘(ℝ) 1 h₂ :=
    (((contDiff_const.add ((contDiff_id.sub contDiff_const).pow 2)).inv fun x ↦
      by positivity).contMDiff.comp (contMDiff_proj (n := ∞) _)).of_le (by simp)
  have hint_eq : ∀ s τ : ℝ, worldlineIntegrand type1AdaptedPotential (foldedHamiltonian h₁ h₂)
      (foldedCurve γ₁ γ₂ s) τ = -(2 * (1 + (s - τ) ^ 2)⁻¹ + (1 + (s + τ) ^ 2)⁻¹) :=
    fun s τ ↦ by
      rw [worldlineIntegrand_apply, foldedCurve_apply,
        show (γ₁ (s - τ), γ₂ (s + τ)) = zeroMomentumLocusParam (s - τ, s + τ + 1) from
          (zeroMomentumLocusParam_apply (s - τ) (s + τ + 1)).symm,
        type1AdaptedPotential_zeroMomentumLocusParam]
      simp [foldedHamiltonian_apply, h₁, h₂, γ₁, γ₂]
  have hF_int : IntegrableOn (fun τ ↦ worldlineIntegrand type1AdaptedPotential
      (foldedHamiltonian h₁ h₂) (foldedCurve γ₁ γ₂ 0) τ) (Ici 0) := by
    have h0 : (fun τ : ℝ ↦ worldlineIntegrand type1AdaptedPotential (foldedHamiltonian h₁ h₂)
        (foldedCurve γ₁ γ₂ 0) τ) = fun τ ↦ -(2 * (1 + τ ^ 2)⁻¹ + (1 + τ ^ 2)⁻¹) :=
      funext fun τ ↦ by rw [hint_eq]; simp [zero_sub, zero_add]
    rw [h0]
    exact ((integrable_inv_one_add_sq.const_mul 2).add integrable_inv_one_add_sq).neg.integrableOn
  have h_bound : ∀ᵐ τ ∂volume.restrict (Ici 0), ∀ s ∈ Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ),
      ‖deriv (fun q ↦ worldlineIntegrand type1AdaptedPotential (foldedHamiltonian h₁ h₂)
        (foldedCurve γ₁ γ₂ q) τ) s‖ ≤ 6 * (1 + τ ^ 2)⁻¹ :=
    Filter.Eventually.of_forall fun τ s hs ↦ by
      simp_rw [hint_eq]
      have hd : HasDerivAt (fun q ↦ -(2 * (1 + (q - τ) ^ 2)⁻¹ + (1 + (q + τ) ^ 2)⁻¹))
          (-(2 * (-(2 * (s - τ)) / (1 + (s - τ) ^ 2) ^ 2) +
            -(2 * (s + τ)) / (1 + (s + τ) ^ 2) ^ 2)) s :=
        (((hasDerivAt_inv_one_add_sq_sub s τ).const_mul 2).add
          (hasDerivAt_inv_one_add_sq_add s τ)).neg
      rw [hd.deriv, norm_neg]
      have b1 : ‖2 * (-(2 * (s - τ)) / (1 + (s - τ) ^ 2) ^ 2)‖ ≤ 4 * (1 + τ ^ 2)⁻¹ := by
        rw [norm_mul, Real.norm_of_nonneg (by norm_num)]
        linarith [norm_deriv_inv_one_add_sq_sub_le (τ := τ) hs]
      calc ‖2 * (-(2 * (s - τ)) / (1 + (s - τ) ^ 2) ^ 2) +
              -(2 * (s + τ)) / (1 + (s + τ) ^ 2) ^ 2‖
          ≤ ‖2 * (-(2 * (s - τ)) / (1 + (s - τ) ^ 2) ^ 2)‖ +
              ‖-(2 * (s + τ)) / (1 + (s + τ) ^ 2) ^ 2‖ := norm_add_le _ _
        _ ≤ 4 * (1 + τ ^ 2)⁻¹ + 2 * (1 + τ ^ 2)⁻¹ :=
            add_le_add b1 (norm_deriv_inv_one_add_sq_add_le hs)
        _ = 6 * (1 + τ ^ 2)⁻¹ := by ring
  have h_tail := tendsto_type1_foldedCurve_realZeroSection (x₁ := id) (x₂ := fun t ↦ t + 1)
    (h₁ := h₁) (h₂ := h₂) (g := fun τ ↦ (1 + τ ^ 2)⁻¹)
    ((tendsto_atTop_mono (f := id) (g := fun τ : ℝ ↦ 1 + τ ^ 2)
      (fun τ ↦ by dsimp; nlinarith [sq_nonneg (τ - 1 / 2)])
      tendsto_id).inv_tendsto_atTop)
    fun τ ↦ by simp only [h₁, h₂, id_eq, zero_sub, zero_add, realZeroSection_proj]; ring
  have hder := (hasDerivAt_foldedAction_Ici_zero_iff_timeDep ωR ωR type1AdaptedPotential
    mextDerivₗ_type1AdaptedPotential (Ioo_mem_nhds (by norm_num) (by norm_num)) hγ₁ hγ₂ hh₁ hh₂
    hF_int h_bound (integrable_inv_one_add_sq.const_mul 6).integrableOn
    (by
      change type1AdaptedPotential.1 (realZeroSection 0, realZeroSection (0 + 1)) = 0
      rw [zero_add, ← zeroMomentumLocusParam_apply 0 1]
      exact type1AdaptedPotential_zeroMomentumLocusParam (0, 1))
    h_tail
    (differentiableAt_id : DifferentiableAt ℝ S_D_time 0)).mpr (by
      simp [h₁, h₂, γ₁, γ₂]; norm_num)
  refine ⟨by simp [S_D_time], by simp [h₁, γ₁], by simp [h₂, γ₂], ?_, hder⟩
  simp [h₁, h₂, γ₁, γ₂, S_D_time]; norm_num

end ErrataAndNonVacuity

end

end Papers.arxiv_2301_04143
