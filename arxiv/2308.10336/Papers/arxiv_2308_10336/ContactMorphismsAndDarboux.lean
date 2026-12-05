module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Begüm Ateşli, Oğul Esen, Manuel de León,
   Cristina Sardón, "On Non-autonomous Hamiltonian Dynamics, Dual Spaces, and Kinetic Lifts",
   arXiv:2308.10336, https://arxiv.org/abs/2308.10336. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2308_10336/README.md.
-/

public import Papers.arxiv_2308_10336.ContactDynamics
public import TauCeti.Geometry.Contact.Standard

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Geometry.Manifold.MFDeriv.Constancy

/-! # Contactization Quantomorphism Isomorphism, Table 2, and Darboux Contact Model

Formalizes the remainder of Section 3.1 and Table 2 of `arXiv:2308.10336`: the Lie algebra
isomorphism `ζ : (C^∞(W), {·, ·}^s) ≃ₗ⁅ℝ⁆ (X_{q-ham}(W × ℝ), -[·, ·])` on contactizations,
the Table 2 summary for `X_H^c`, `E_H`, `ξ_H`, and the Darboux coordinate formulas and Hamilton's
equations on `DarbouxSpace n`. -/

public section
noncomputable section
namespace Papers.arxiv_2308_10336
open Bundle Filter Manifold Module TauCeti VectorField
open scoped ContDiff Manifold Topology

/-! ### Contactization Quantomorphism Lie Isomorphism `ζ` -/

section ContactizationHomomorphism
variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N]

/-- On `(W × ℝ, dz - θ)`, pullback functions `π^* H` satisfy `R^η(π^* H) = 0`. -/
theorem contactization_reebDeriv_comp_fst {θ : SmoothForm I N ℝ 1}
    (hθ : SmoothTwoForm.IsNondegenerate (-mextDerivₗ I 1 θ)) (H : C^∞⟮I, N; ℝ⟯) :
    reebDeriv (SmoothForm.isContactForm_contactization_iff.mpr hθ)
      (H.comp ContMDiffMap.fst) = 0 := by
  ext ⟨w, z⟩
  rw [reebDeriv_apply, contactization_reebVectorField hθ]
  change mvfderiv (I.prod 𝓘(ℝ)) (⇑H ∘ Prod.fst) (w, z)
    ((Manifold.tangentSpaceProdEquiv (w, z)).symm
      (0, (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm 1)) = 0
  rw [mvfderiv_comp (w, z) (H.contMDiff.mdifferentiableAt (by simp)) mdifferentiableAt_fst,
    ContinuousLinearMap.comp_apply]
  have hfst : mfderiv (I.prod 𝓘(ℝ)) I Prod.fst (w, z)
      ((Manifold.tangentSpaceProdEquiv (w, z)).symm
        (0, (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm 1)) = 0 := by
    have hp : mfderiv (I.prod 𝓘(ℝ)) I Prod.fst (w, z)
        ((Manifold.tangentSpaceProdEquiv (w, z)).symm
          (0, (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm 1)) =
        (Manifold.tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ)) (w, z)
          ((Manifold.tangentSpaceProdEquiv (w, z)).symm
            (0, (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm 1))).1 := by
      rw [mfderiv_fst, Manifold.tangentSpaceProdEquiv_apply]; rfl
    rw [hp, ContinuousLinearEquiv.apply_symm_apply]
  rw [hfst, map_zero]

private lemma contactHamVF_add_comp_fst {θ : SmoothForm I N ℝ 1}
    (hη : θ.contactization.IsContactForm) (F H : C^∞⟮I, N; ℝ⟯) :
    contactHamVF hη ((F + H).comp ContMDiffMap.fst) =
      contactHamVF hη (F.comp ContMDiffMap.fst) +
        contactHamVF hη (H.comp ContMDiffMap.fst) := by
  have hcomp : ((F + H).comp (ContMDiffMap.fst : C^∞⟮I.prod 𝓘(ℝ), N × ℝ; I, N⟯) :
      C^∞⟮I.prod 𝓘(ℝ), N × ℝ; ℝ⟯) =
      F.comp ContMDiffMap.fst + H.comp ContMDiffMap.fst := ContMDiffMap.ext fun _ ↦ rfl
  rw [hcomp, map_add]

private lemma contactHamVF_smul_comp_fst {θ : SmoothForm I N ℝ 1}
    (hη : θ.contactization.IsContactForm) (r : ℝ) (H : C^∞⟮I, N; ℝ⟯) :
    contactHamVF hη ((r • H).comp ContMDiffMap.fst) =
      r • contactHamVF hη (H.comp ContMDiffMap.fst) := by
  have hcomp : ((r • H).comp (ContMDiffMap.fst : C^∞⟮I.prod 𝓘(ℝ), N × ℝ; I, N⟯) :
      C^∞⟮I.prod 𝓘(ℝ), N × ℝ; ℝ⟯) =
      r • (H.comp ContMDiffMap.fst) := ContMDiffMap.ext fun _ ↦ rfl
  rw [hcomp, map_smul]

private noncomputable def contactizationQuantomorphismFun {θ : SmoothForm I N ℝ 1}
    (hθ : SmoothTwoForm.IsNondegenerate (-mextDerivₗ I 1 θ)) (H : C^∞⟮I, N; ℝ⟯) :
    strictContactVectorFieldsLieSubalgebra θ.contactization :=
  ⟨(NegLieBracket.equiv ℝ _).symm
    ((LieAlgebroid.tangent (I.prod 𝓘(ℝ)) (N × ℝ)).sectionsEquiv.symm
      (contactHamVF (SmoothForm.isContactForm_contactization_iff.mpr hθ)
        (H.comp ContMDiffMap.fst))),
   by
     rw [mem_strictContactVectorFieldsLieSubalgebra, LinearEquiv.apply_symm_apply,
       LinearEquiv.apply_symm_apply, contactHamVF_mem_strictContact_iff]
     exact contactization_reebDeriv_comp_fst hθ H⟩

private lemma contactizationQuantomorphismFun_add {θ : SmoothForm I N ℝ 1}
    (hθ : SmoothTwoForm.IsNondegenerate (-mextDerivₗ I 1 θ)) (F H : C^∞⟮I, N; ℝ⟯) :
    contactizationQuantomorphismFun hθ (F + H) =
      contactizationQuantomorphismFun hθ F + contactizationQuantomorphismFun hθ H := by
  apply Subtype.ext
  apply (NegLieBracket.equiv ℝ (LieAlgebroid.tangent (I.prod 𝓘(ℝ)) (N × ℝ)).Sections).injective
  have hcoe (a b : strictContactVectorFieldsLieSubalgebra θ.contactization) :
      ((a + b : strictContactVectorFieldsLieSubalgebra θ.contactization) :
        NegLieBracket (LieAlgebroid.tangent (I.prod 𝓘(ℝ)) (N × ℝ)).Sections) =
        (a : _) + (b : _) := rfl
  dsimp only [contactizationQuantomorphismFun]
  rw [LinearEquiv.apply_symm_apply, hcoe, map_add, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  apply (LieAlgebroid.tangent (I.prod 𝓘(ℝ)) (N × ℝ)).sectionsEquiv.injective
  rw [LinearEquiv.apply_symm_apply, map_add, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  exact contactHamVF_add_comp_fst (SmoothForm.isContactForm_contactization_iff.mpr hθ) F H

private lemma contactizationQuantomorphismFun_smul {θ : SmoothForm I N ℝ 1}
    (hθ : SmoothTwoForm.IsNondegenerate (-mextDerivₗ I 1 θ)) (r : ℝ) (H : C^∞⟮I, N; ℝ⟯) :
    contactizationQuantomorphismFun hθ (r • H) =
      r • contactizationQuantomorphismFun hθ H := by
  apply Subtype.ext
  apply (NegLieBracket.equiv ℝ (LieAlgebroid.tangent (I.prod 𝓘(ℝ)) (N × ℝ)).Sections).injective
  dsimp only [contactizationQuantomorphismFun]
  rw [LinearEquiv.apply_symm_apply, SetLike.val_smul, map_smul, LinearEquiv.apply_symm_apply]
  apply (LieAlgebroid.tangent (I.prod 𝓘(ℝ)) (N × ℝ)).sectionsEquiv.injective
  rw [LinearEquiv.apply_symm_apply, LinearMapClass.map_smul_of_tower,
    LinearEquiv.apply_symm_apply]
  exact contactHamVF_smul_comp_fst (SmoothForm.isContactForm_contactization_iff.mpr hθ) r H

/-- Differential of `π` sends `ξ_{π^* H}` on `(W × ℝ, dz - θ)` to `X_H^s` on `(W, -dθ)`. -/
theorem mfderiv_fst_contactHamVF_contactization {θ : SmoothForm I N ℝ 1}
    (hθ : SmoothTwoForm.IsNondegenerate (-mextDerivₗ I 1 θ)) (H : C^∞⟮I, N; ℝ⟯) (p : N × ℝ) :
    mfderiv (I.prod 𝓘(ℝ)) I Prod.fst p
        (contactHamVF (SmoothForm.isContactForm_contactization_iff.mpr hθ)
          (H.comp ContMDiffMap.fst) p) =
      SmoothTwoForm.hamiltonianVectorField (-mextDerivₗ I 1 θ) H p.1 := by
  have hη := SmoothForm.isContactForm_contactization_iff.mpr hθ
  refine (hθ.isInvertible_flat p.1).injective ?_; ext v
  rw [SmoothTwoForm.hamiltonianVectorField_def,
    (hθ.isInvertible_flat p.1).self_apply_inverse, SmoothTwoForm.flat_apply,
    SmoothBundleForm.eval₂_apply]
  let vProd : TangentSpace (I.prod 𝓘(ℝ)) p := (Manifold.tangentSpaceProdEquiv p).symm (v, 0)
  have hΩ := SmoothForm.eval₂_mextDerivₗ_contactization θ p
    (contactHamVF hη (H.comp ContMDiffMap.fst) p) vProd
  rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply, mextDerivₗ_apply,
    (Manifold.tangentSpaceProdEquiv p).apply_symm_apply] at hΩ
  have hmf : mfderiv (I.prod 𝓘(ℝ)) I Prod.fst p
      (contactHamVF hη (H.comp ContMDiffMap.fst) p) =
      (Manifold.tangentSpaceProdEquiv p (contactHamVF hη (H.comp ContMDiffMap.fst) p)).1 := by
    rw [mfderiv_fst, Manifold.tangentSpaceProdEquiv_apply]; rfl
  have hcomp : mvfderiv (I.prod 𝓘(ℝ))
      (H.comp (ContMDiffMap.fst : C^∞⟮I.prod 𝓘(ℝ), N × ℝ; I, N⟯)) p vProd =
      mvfderiv I H p.1 v := by
    change mvfderiv (I.prod 𝓘(ℝ)) (⇑H ∘ Prod.fst) p vProd = _
    rw [mvfderiv_comp p (H.contMDiff.mdifferentiableAt (by simp)) mdifferentiableAt_fst,
      ContinuousLinearMap.comp_apply]
    have hmf_v : mfderiv (I.prod 𝓘(ℝ)) I Prod.fst p vProd = v := by
      have hp : mfderiv (I.prod 𝓘(ℝ)) I Prod.fst p vProd =
          (Manifold.tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ)) p vProd).1 := by
        rw [mfderiv_fst, Manifold.tangentSpaceProdEquiv_apply]; rfl
      rw [hp, ContinuousLinearEquiv.apply_symm_apply]
    rw [hmf_v]
  rw [hmf, ← hΩ, mextDeriv_contactHamVF_left, contactization_reebDeriv_comp_fst hθ H,
    ContMDiffMap.coe_zero, Pi.zero_apply, zero_mul, sub_zero, hcomp]

private lemma contactization_jacobiBracket_comp_fst {θ : SmoothForm I N ℝ 1}
    (hθ : SmoothTwoForm.IsNondegenerate (-mextDerivₗ I 1 θ)) (F H : C^∞⟮I, N; ℝ⟯) (p : N × ℝ) :
    let hη := SmoothForm.isContactForm_contactization_iff.mpr hθ
    contactJacobiBracket hη (F.comp ContMDiffMap.fst) (H.comp ContMDiffMap.fst) p =
      SmoothTwoForm.poissonBracket (-mextDerivₗ I 1 θ) F H p.1 := by
  intro hη
  let F' : C^∞⟮I.prod 𝓘(ℝ), N × ℝ; ℝ⟯ := F.comp ContMDiffMap.fst
  let H' : C^∞⟮I.prod 𝓘(ℝ), N × ℝ; ℝ⟯ := H.comp ContMDiffMap.fst
  change contactJacobiBracket hη F' H' p = _
  rw [contactJacobiBracket_apply, contactAPBideriv_apply, contactBivectorAt_eq_eval_sharpLambdaAt]
  have hsharp :
      contactSharpLambdaAt hη p (mvfderiv (I.prod 𝓘(ℝ)) H' p) =
        contactHamVF hη H' p + H' p • θ.contactization.reebVectorField p := by
    have h := congrArg (· p) (contactEnergyVF_eq_contactHamVF_add hη H')
    simpa [contactEnergyVF_apply, contactSharpLambdaAt_def] using h
  have hRF : mvfderiv (I.prod 𝓘(ℝ)) F' p (θ.contactization.reebVectorField p) = 0 := by
    have h := congrArg (· p) (contactization_reebDeriv_comp_fst hθ F)
    rw [reebDeriv_apply, ContMDiffMap.coe_zero, Pi.zero_apply] at h
    exact h
  rw [hsharp, contactization_reebDeriv_comp_fst hθ F, contactization_reebDeriv_comp_fst hθ H,
    ContMDiffMap.coe_zero, Pi.zero_apply, mul_zero, mul_zero, add_zero, sub_zero, map_add,
    map_smul, smul_eq_mul, hRF, mul_zero, add_zero]
  change mvfderiv (I.prod 𝓘(ℝ)) (⇑F ∘ Prod.fst) p _ = _
  rw [mvfderiv_comp p (F.contMDiff.mdifferentiableAt (by simp)) mdifferentiableAt_fst,
    ContinuousLinearMap.comp_apply, mfderiv_fst_contactHamVF_contactization hθ H p,
    ← hθ.poissonBracket_eq_mvfderiv]

private lemma contactizationQuantomorphismFun_lie {θ : SmoothForm I N ℝ 1}
    (hθ : SmoothTwoForm.IsNondegenerate (-mextDerivₗ I 1 θ)) (K F H : C^∞⟮I, N; ℝ⟯)
    (hK : ∀ x, K x = SmoothTwoForm.poissonBracket (-mextDerivₗ I 1 θ) F H x) :
    contactizationQuantomorphismFun hθ K =
      ⁅contactizationQuantomorphismFun hθ F, contactizationQuantomorphismFun hθ H⁆ := by
  apply Subtype.ext
  apply (NegLieBracket.equiv ℝ (LieAlgebroid.tangent (I.prod 𝓘(ℝ)) (N × ℝ)).Sections).injective
  apply (LieAlgebroid.tangent (I.prod 𝓘(ℝ)) (N × ℝ)).sectionsEquiv.injective
  ext p
  simp only [contactizationQuantomorphismFun, Subtype.coe_mk, LieSubalgebra.coe_bracket,
    NegLieBracket.equiv_lie, map_neg, LinearEquiv.apply_symm_apply,
    LieAlgebroid.sectionsEquiv_lie, ContMDiffSection.coe_neg, Pi.neg_apply,
    LieAlgebroid.tangent_bracket_apply, mlieBracket_contactHamVF, neg_neg]
  exact congrArg
    (fun M₀ ↦ contactHamVF (SmoothForm.isContactForm_contactization_iff.mpr hθ) M₀ p)
    (ContMDiffMap.ext fun q ↦ by
      rw [ContMDiffMap.comp_apply, hK, contactization_jacobiBracket_comp_fst hθ]; rfl)

private noncomputable def contactizationQuantomorphismHom {θ : SmoothForm I N ℝ 1}
    (hΩ : SmoothTwoForm.IsSymplectic (-mextDerivₗ I 1 θ : SmoothTwoForm I N)) :
    SmoothTwoForm.PoissonLieAlgebra (-mextDerivₗ I 1 θ : SmoothTwoForm I N) hΩ →ₗ⁅ℝ⁆
      strictContactVectorFieldsLieSubalgebra θ.contactization where
  toFun H := contactizationQuantomorphismFun hΩ.isNondegenerate
    (SmoothTwoForm.poissonLieAlgebraEquiv (-mextDerivₗ I 1 θ : SmoothTwoForm I N) hΩ H)
  map_add' H₁ H₂ := by
    rw [map_add, contactizationQuantomorphismFun_add]
  map_smul' r H := by
    rw [LinearEquiv.map_smul, RingHom.id_apply, contactizationQuantomorphismFun_smul]
  map_lie' {F H} := contactizationQuantomorphismFun_lie hΩ.isNondegenerate _ _ _
    (SmoothTwoForm.poissonLieAlgebraEquiv_lie_apply F H)

private lemma contactizationQuantomorphismHom_coe {θ : SmoothForm I N ℝ 1}
    (hΩ : SmoothTwoForm.IsSymplectic (-mextDerivₗ I 1 θ : SmoothTwoForm I N))
    (H : SmoothTwoForm.PoissonLieAlgebra (-mextDerivₗ I 1 θ : SmoothTwoForm I N) hΩ) :
    ((contactizationQuantomorphismHom hΩ H :
        strictContactVectorFieldsLieSubalgebra θ.contactization) :
      NegLieBracket (LieAlgebroid.tangent (I.prod 𝓘(ℝ)) (N × ℝ)).Sections) =
      (NegLieBracket.equiv ℝ _).symm
        ((LieAlgebroid.tangent (I.prod 𝓘(ℝ)) (N × ℝ)).sectionsEquiv.symm
          (contactHamVF (SmoothForm.isContactForm_contactization_iff.mpr hΩ.isNondegenerate)
            ((SmoothTwoForm.poissonLieAlgebraEquiv (-mextDerivₗ I 1 θ : SmoothTwoForm I N)
              hΩ H).comp ContMDiffMap.fst))) := rfl

/-- Lie algebra isomorphism `ζ : (C^∞(W), {·, ·}^s) ≃ₗ⁅ℝ⁆ (X_{q-ham}(W × ℝ), -[·, ·])`
on the contactization `(W × ℝ, dz - θ)` of `(W, Ω = -dθ)`. -/
def contactizationQuantomorphismLieEquiv {θ : SmoothForm I N ℝ 1}
    (hΩ : SmoothTwoForm.IsSymplectic (-mextDerivₗ I 1 θ : SmoothTwoForm I N)) :
    SmoothTwoForm.PoissonLieAlgebra (-mextDerivₗ I 1 θ : SmoothTwoForm I N) hΩ ≃ₗ⁅ℝ⁆
      strictContactVectorFieldsLieSubalgebra θ.contactization :=
  let hη := SmoothForm.isContactForm_contactization_iff.mpr hΩ.isNondegenerate
  LieEquiv.ofBijective (contactizationQuantomorphismHom hΩ)
    ⟨fun H₁ H₂ h ↦ (SmoothTwoForm.poissonLieAlgebraEquiv _ hΩ).injective <|
        ContMDiffMap.ext fun w ↦ by
      have hx := congrArg (fun Y : strictContactVectorFieldsLieSubalgebra θ.contactization ↦
        SmoothForm.evalVectorField θ.contactization
          ((LieAlgebroid.tangent (I.prod 𝓘(ℝ)) (N × ℝ)).sectionsEquiv
            (NegLieBracket.equiv ℝ _ (Y : _))) (w, (0 : ℝ))) h
      rw [contactizationQuantomorphismHom_coe, contactizationQuantomorphismHom_coe,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
        SmoothForm.evalVectorField_apply, SmoothForm.evalVectorField_apply,
        SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_apply_apply_vec,
        apply_contactHamVF, apply_contactHamVF] at hx
      exact neg_inj.mp hx,
    fun ⟨X, hX⟩ ↦ by
      let X' : Cₛ^∞⟮I.prod 𝓘(ℝ); E × ℝ, (TangentSpace (I.prod 𝓘(ℝ)) : N × ℝ → Type _)⟯ :=
        (LieAlgebroid.tangent (I.prod 𝓘(ℝ)) (N × ℝ)).sectionsEquiv
          (NegLieBracket.equiv ℝ (LieAlgebroid.tangent (I.prod 𝓘(ℝ)) (N × ℝ)).Sections X)
      rw [mem_strictContactVectorFieldsLieSubalgebra] at hX
      have hX' : IsStrictContactVectorField θ.contactization X' := hX
      let K : C^∞⟮I.prod 𝓘(ℝ), N × ℝ; ℝ⟯ := -SmoothForm.evalVectorField θ.contactization X'
      have hXK : X' = contactHamVF hη K :=
        (isContactVectorField_iff_eq_contactHamVF hη X').mp hX'.isContactVectorField
      have hRK : reebDeriv hη K = 0 := (contactHamVF_mem_strictContact_iff hη K).mp (hXK ▸ hX')
      let H₀ : C^∞⟮I, N; ℝ⟯ :=
        ⟨fun w ↦ K (w, 0), K.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)⟩
      have hHK : H₀.comp ContMDiffMap.fst = K := ContMDiffMap.ext fun ⟨w, z⟩ ↦ by
        let g : ℝ → ℝ := fun t ↦ K (w, t)
        have hg : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ g := K.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
        have hmf0 : ∀ t : ℝ, mfderiv 𝓘(ℝ) 𝓘(ℝ) g t = 0 := fun t ↦ by
          have hpair : mfderiv 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun s : ℝ ↦ (w, s)) t
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1) =
              θ.contactization.reebVectorField (w, t) := by
            rw [contactization_reebVectorField hΩ.isNondegenerate]
            apply (Manifold.tangentSpaceProdEquiv (w, t)).injective
            rw [ContinuousLinearEquiv.apply_symm_apply]
            have hf1 := congrArg
              (fun L : TangentSpace 𝓘(ℝ) t →L[ℝ] TangentSpace I w ↦
                L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1))
              (mfderiv_comp t (mdifferentiableAt_fst (I := I) (I' := 𝓘(ℝ)) (x := (w, t)))
                ((mdifferentiableAt_const (c := w)).prodMk mdifferentiableAt_id))
            have hf2 := congrArg
              (fun L : TangentSpace 𝓘(ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ) t ↦
                L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1))
              (mfderiv_comp t (mdifferentiableAt_snd (I := I) (I' := 𝓘(ℝ)) (x := (w, t)))
                ((mdifferentiableAt_const (c := w)).prodMk mdifferentiableAt_id))
            dsimp only [ContinuousLinearMap.comp_apply] at hf1 hf2
            have hfst_eq : (Manifold.tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ)) (w, t)
                (mfderiv 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun s : ℝ ↦ (w, s)) t
                  ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1))).1 =
                mfderiv (I.prod 𝓘(ℝ)) I Prod.fst (w, t)
                  (mfderiv 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun s : ℝ ↦ (w, s)) t
                    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1)) := by
              rw [mfderiv_fst, Manifold.tangentSpaceProdEquiv_apply]; rfl
            have hsnd_eq : (Manifold.tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ)) (w, t)
                (mfderiv 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun s : ℝ ↦ (w, s)) t
                  ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1))).2 =
                mfderiv (I.prod 𝓘(ℝ)) 𝓘(ℝ) Prod.snd (w, t)
                  (mfderiv 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun s : ℝ ↦ (w, s)) t
                    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1)) := by
              rw [mfderiv_snd, Manifold.tangentSpaceProdEquiv_apply]; rfl
            apply Prod.ext
            · rw [hfst_eq, ← hf1]; change mfderiv 𝓘(ℝ) I (fun _ : ℝ ↦ w) t _ = 0
              rw [mfderiv_const]; rfl
            · rw [hsnd_eq, ← hf2]; change mfderiv 𝓘(ℝ) 𝓘(ℝ) id t _ = _
              rw [mfderiv_id, ContinuousLinearMap.id_apply]
          have hc : mfderiv 𝓘(ℝ) 𝓘(ℝ) g t =
              (mfderiv (I.prod 𝓘(ℝ)) 𝓘(ℝ) K (w, t)).comp
                (mfderiv 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun s : ℝ ↦ (w, s)) t) :=
            mfderiv_comp t (K.contMDiff.mdifferentiableAt (by simp))
              (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
          have h1 : mvfderiv 𝓘(ℝ) g t ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1) = 0 := by
            change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g t))
              (mfderiv 𝓘(ℝ) 𝓘(ℝ) g t ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1)) = 0
            rw [hc, ContinuousLinearMap.comp_apply, hpair]
            have hrk := congrArg (· (w, t)) hRK
            rw [reebDeriv_apply] at hrk
            exact hrk
          refine ContinuousLinearMap.ext fun u ↦ ?_
          let r : ℝ := NormedSpace.fromTangentSpace (𝕜 := ℝ) t u
          have hu : u = r • (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1 := by
            apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).injective
            rw [map_smul, ContinuousLinearEquiv.apply_symm_apply]; simp [r]
          rw [hu, map_smul]
          have h1' : mfderiv 𝓘(ℝ) 𝓘(ℝ) g t
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1) = 0 := by
            apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g t)).injective
            rw [map_zero]; exact h1
          rw [h1', smul_zero]; rfl
        exact (hg.mdifferentiable (by simp)).apply_eq_of_mfderiv_eq_zero (fun t ↦ hmf0 t) 0 z
      refine ⟨(SmoothTwoForm.poissonLieAlgebraEquiv _ hΩ).symm H₀, Subtype.ext ?_⟩
      apply (NegLieBracket.equiv ℝ
        (LieAlgebroid.tangent (I.prod 𝓘(ℝ)) (N × ℝ)).Sections).injective
      apply (LieAlgebroid.tangent (I.prod 𝓘(ℝ)) (N × ℝ)).sectionsEquiv.injective
      rw [contactizationQuantomorphismHom_coe, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hHK, ← hXK]⟩

end ContactizationHomomorphism

/-! ### Table 2: Contact Dynamics Summary -/

section ContactTableSection
variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [T2Space N] [I.Boundaryless]

/-- Bundled Table 2 characterization of `X_H^c`, `E_H`, and `ξ_H` on a `(2n + 1)`-contact
manifold. -/
theorem contact_table_summary {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) {n : ℕ}
    (hn : finrank ℝ E = 2 * n + 1) (H : C^∞⟮I, N; ℝ⟯) :
    (∀ θ x, contactSharpLambda hη θ x =
      contactSharp hη θ x - SmoothForm.evalVectorField θ (contactReebSection hη) x •
        η.reebVectorField x) ∧
    ((∀ x v, mextDeriv η.1 x ![contactHamVF hη H x, v] =
        mvfderiv I H x v - reebDeriv hη H x * η.1 x ![v]) ∧
      (∀ x, η.1 x ![contactHamVF hη H x] = -H x) ∧
      contactHamVF hη H = contactSharp hη (mextDerivₗ I 0 (SmoothForm.ofFunction H)) -
        (H + reebDeriv hη H) • contactReebSection hη ∧
      (contactSignedVolume η n).div (hn.trans (Nat.add_comm _ _))
        (contactSignedVolume_apply_ne_zero hη hn) (contactHamVF hη H) =
        -((n + 1 : ℝ) • reebDeriv hη H) ∧
      (∀ x, mvfderiv I H x (contactHamVF hη H x) = -(reebDeriv hη H x * H x))) ∧
    ((∀ x v, mextDeriv η.1 x ![contactEnergyVF hη H x, v] =
        mvfderiv I H x v - reebDeriv hη H x * η.1 x ![v]) ∧
      (∀ x, η.1 x ![contactEnergyVF hη H x] = 0) ∧
      contactEnergyVF hη H = contactSharp hη (mextDerivₗ I 0 (SmoothForm.ofFunction H)) -
        reebDeriv hη H • contactReebSection hη ∧
      (contactSignedVolume η n).div (hn.trans (Nat.add_comm _ _))
        (contactSignedVolume_apply_ne_zero hη hn) (contactEnergyVF hη H) =
        -((n : ℝ) • reebDeriv hη H) ∧
      (∀ x, mvfderiv I H x (contactEnergyVF hη H x) = 0)) ∧
    (reebDeriv hη H = 0 →
      (∀ x v, mextDeriv η.1 x ![strictContactHamVF hη H x, v] = mvfderiv I H x v) ∧
      (∀ x, η.1 x ![strictContactHamVF hη H x] = -H x) ∧
      strictContactHamVF hη H =
        contactSharp hη (mextDerivₗ I 0 (SmoothForm.ofFunction H)) - H • contactReebSection hη ∧
      (contactSignedVolume η n).div (hn.trans (Nat.add_comm _ _))
        (contactSignedVolume_apply_ne_zero hη hn) (strictContactHamVF hη H) = 0 ∧
      (∀ x, mvfderiv I H x (strictContactHamVF hη H x) = 0)) := by
  refine ⟨fun θ x ↦ by
      rw [contactSharpLambda_apply, contactSharpLambdaAt_def, contactSharp_apply,
        SmoothForm.evalVectorField_apply, contactReebSection_apply],
    ⟨mextDeriv_contactHamVF_left hη H, apply_contactHamVF hη H, ?_,
    div_contactHamVF hη hn H, mvfderiv_contactHamVF_self hη H⟩,
    ⟨mextDeriv_contactEnergyVF_left hη H, apply_contactEnergyVF hη H, ?_,
      div_contactEnergyVF hη hn H, mvfderiv_contactEnergyVF_self hη H⟩,
    fun hH ↦ ⟨mextDeriv_strictContactHamVF_left hη hH, apply_strictContactHamVF hη hH,
      strictContactHamVF_def hη H, div_strictContactHamVF hη hn hH,
      mvfderiv_strictContactHamVF_self hη hH⟩⟩
  · rw [contactHamVF_eq_sharp, add_comm H]
  · ext x; simp [contactEnergyVF_apply, contactSharp_apply]

end ContactTableSection

/-! ### Darboux Contact Coordinate Model on `(Fin n → ℝ) × (Fin n → ℝ) × ℝ` -/

section DarbouxContactModel
open CosymplecticGeometry

/-- Diffeomorphism identifying `DarbouxSpace n` with `EuclideanSpace ℝ (Fin n)² × ℝ`. -/
def darbouxContactDiffeo (n : ℕ) :
    DarbouxSpace n ≃ₘ⟮𝓘(ℝ, DarbouxSpace n),
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)⟯
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) :=
  ((EuclideanSpace.equiv (Fin n) ℝ).symm.prodCongr
    ((EuclideanSpace.equiv (Fin n) ℝ).symm.prodCongr
      (ContinuousLinearEquiv.refl ℝ ℝ))).toDiffeomorph

/-- Standard Darboux contact one-form `η = dz - ∑ p_i dq^i` on `DarbouxSpace n`. -/
def stdContactOneForm (n : ℕ) : SmoothForm 𝓘(ℝ, DarbouxSpace n) (DarbouxSpace n) ℝ 1 :=
  SmoothForm.mpullback (darbouxContactDiffeo n) (darbouxContactDiffeo n).contMDiff
    (innerProductContactForm (EuclideanSpace ℝ (Fin n)))

private lemma mfderiv_darbouxContactDiffeo (n : ℕ) (x : DarbouxSpace n)
    (v : TangentSpace 𝓘(ℝ, DarbouxSpace n) x) :
    mfderiv 𝓘(ℝ, DarbouxSpace n)
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
        (darbouxContactDiffeo n) x v =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (darbouxContactDiffeo n x)).symm
        (((EuclideanSpace.equiv (Fin n) ℝ).symm.prodCongr
          ((EuclideanSpace.equiv (Fin n) ℝ).symm.prodCongr
            (ContinuousLinearEquiv.refl ℝ ℝ)))
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v)) := by
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (darbouxContactDiffeo n x)).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, NormedSpace.fromTangentSpace_apply,
    NormedSpace.fromTangentSpace_apply]
  dsimp only [darbouxContactDiffeo]
  simp only [ContinuousLinearEquiv.coe_toDiffeomorph, ContinuousLinearEquiv.mfderiv_eq]; rfl

@[simp] theorem stdContactOneForm_apply (n : ℕ) (x : DarbouxSpace n)
    (v : TangentSpace 𝓘(ℝ, DarbouxSpace n) x) :
    (stdContactOneForm n).1 x ![v] =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v).2.2 -
        ∑ i : Fin n, x.2.1 i * (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v).1 i := by
  have hv : (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, DarbouxSpace n)
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
      (darbouxContactDiffeo n) x (![v] i)) =
      ![mfderiv 𝓘(ℝ, DarbouxSpace n)
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ)
        (darbouxContactDiffeo n) x v] := by ext i; fin_cases i; rfl
  rw [stdContactOneForm, SmoothForm.mpullback_apply, hv, mfderiv_darbouxContactDiffeo,
    innerProductContactForm_euclideanSpace_apply]
  rw [NormedSpace.fromTangentSpace_symm_apply]
  rfl

theorem mextDeriv_stdContactOneForm_apply (n : ℕ) (x : DarbouxSpace n)
    (v w : TangentSpace 𝓘(ℝ, DarbouxSpace n) x) :
    mextDeriv (stdContactOneForm n).1 x ![v, w] =
      ∑ i : Fin n,
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x v).1 i *
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) x w).2.1 i -
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v).2.1 i *
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) x w).1 i) := by
  have h := SmoothForm.eval₂_mpullback (darbouxContactDiffeo n) (darbouxContactDiffeo n).contMDiff
    (mextDerivₗ _ 1 (innerProductContactForm (EuclideanSpace ℝ (Fin n)))) x v w
  rw [← SmoothForm.mextDerivₗ_mpullback] at h
  rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply, mextDerivₗ_apply,
    mextDerivₗ_apply] at h
  rw [stdContactOneForm, h, mfderiv_darbouxContactDiffeo, mfderiv_darbouxContactDiffeo,
    mextDeriv_innerProductContactForm_euclideanSpace_apply]
  rw [NormedSpace.fromTangentSpace_symm_apply, NormedSpace.fromTangentSpace_symm_apply]
  rfl

theorem isContactForm_stdContactOneForm (n : ℕ) : (stdContactOneForm n).IsContactForm :=
  (Diffeomorph.isContactForm_mpullback_iff (darbouxContactDiffeo n) _).mpr
    (isContactForm_innerProductContactForm (EuclideanSpace ℝ (Fin n)))

@[simp] theorem stdContact_reebVectorField (n : ℕ) (x : DarbouxSpace n) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x ((stdContactOneForm n).reebVectorField x) =
      ((0, 0, 1) : DarbouxSpace n) := by
  let r : TangentSpace 𝓘(ℝ, DarbouxSpace n) x :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (0, 0, 1)
  have hr : (stdContactOneForm n).reebVectorField x = r := by
    refine ((isContactForm_stdContactOneForm n).eq_reebVectorField_iff.mpr ⟨?_, fun w ↦ ?_⟩).symm
    · rw [stdContactOneForm_apply, ContinuousLinearEquiv.apply_symm_apply]
      simp
    · rw [mextDeriv_stdContactOneForm_apply, ContinuousLinearEquiv.apply_symm_apply]
      simp
  rw [hr, ContinuousLinearEquiv.apply_symm_apply]

theorem stdContact_reebDeriv_apply (n : ℕ)
    (H : C^∞⟮𝓘(ℝ, DarbouxSpace n), DarbouxSpace n; ℝ⟯) (x : DarbouxSpace n) :
    reebDeriv (isContactForm_stdContactOneForm n) H x = fderiv ℝ H x (0, 0, 1) := by
  rw [reebDeriv_apply, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, stdContact_reebVectorField]

private lemma darbouxContact_vec_decomp {n : ℕ} (x : DarbouxSpace n)
    (w : TangentSpace 𝓘(ℝ, DarbouxSpace n) x) :
    w = (∑ i : Fin n, (NormedSpace.fromTangentSpace (𝕜 := ℝ) x w).1 i •
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (Pi.single i 1, 0, 0))) +
      (∑ i : Fin n, (NormedSpace.fromTangentSpace (𝕜 := ℝ) x w).2.1 i •
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (0, Pi.single i 1, 0))) +
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x w).2.2 •
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (0, 0, 1)) := by
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective
  rw [map_add, map_add, map_sum, map_sum, map_smul]
  simp only [map_smul, ContinuousLinearEquiv.apply_symm_apply]
  ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, mul_ite]

/-- Coordinate formula for `♯^c` on `DarbouxSpace n`. -/
theorem stdContact_sharpAt_apply (n : ℕ) (x : DarbouxSpace n)
    (α : TangentSpace 𝓘(ℝ, DarbouxSpace n) x →L[ℝ] ℝ) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x
        (contactSharpAt (isContactForm_stdContactOneForm n) x α) =
      ((fun i : Fin n ↦ α ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (0, Pi.single i 1, 0)),
        fun i : Fin n ↦ -(α ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
          (Pi.single i 1, 0, 0)) + x.2.1 i * α ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
          (0, 0, 1))),
        α ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (0, 0, 1)) +
          ∑ i : Fin n, α ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
            (0, Pi.single i 1, 0)) * x.2.1 i) : DarbouxSpace n) := by
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) x
  let rhs : DarbouxSpace n :=
    (fun i ↦ α (e.symm (0, Pi.single i 1, 0)),
     fun i ↦ -(α (e.symm (Pi.single i 1, 0, 0)) + x.2.1 i * α (e.symm (0, 0, 1))),
     α (e.symm (0, 0, 1)) + ∑ i, α (e.symm (0, Pi.single i 1, 0)) * x.2.1 i)
  suffices h : contactSharpAt (isContactForm_stdContactOneForm n) x α = e.symm rhs by
    rw [h, e.apply_symm_apply]
  apply ((isContactForm_stdContactOneForm n).isInvertible_contactFlat x).injective
  rw [contactFlat_contactSharpAt]; ext w
  rw [SmoothForm.contactFlat_apply, mextDeriv_stdContactOneForm_apply, stdContactOneForm_apply,
    stdContactOneForm_apply, e.apply_symm_apply]
  conv_lhs => rw [darbouxContact_vec_decomp x w]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, Finset.sum_sub_distrib, rhs]
  dsimp only [e]
  have h0 : ∑ i : Fin n, α ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (0, Pi.single i 1, 0)) *
      x.2.1 i =
      ∑ i : Fin n, x.2.1 i *
        α ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (0, Pi.single i 1, 0)) :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [h0, add_sub_cancel_right, mul_sub, Finset.mul_sum]
  simp only [neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add, add_mul, Finset.sum_add_distrib]
  have hS1 : ∑ i : Fin n, (NormedSpace.fromTangentSpace (𝕜 := ℝ) x w).1 i *
      α ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (Pi.single i 1, 0, 0)) =
      ∑ i : Fin n, α ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (Pi.single i 1, 0, 0)) *
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x w).1 i :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hS2 : ∑ i : Fin n, (NormedSpace.fromTangentSpace (𝕜 := ℝ) x w).2.1 i *
      α ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (0, Pi.single i 1, 0)) =
      ∑ i : Fin n, α ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (0, Pi.single i 1, 0)) *
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x w).2.1 i :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hS3 : ∑ i : Fin n, x.2.1 i * α ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (0, 0, 1)) *
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x w).1 i =
      ∑ i : Fin n, α ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (0, 0, 1)) *
        (x.2.1 i * (NormedSpace.fromTangentSpace (𝕜 := ℝ) x w).1 i) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hS1, hS2, hS3]; ring

/-- Coordinate formula for `♯_{Λ^c}` on `DarbouxSpace n`. -/
theorem stdContact_sharpLambdaAt_apply (n : ℕ) (x : DarbouxSpace n)
    (α : TangentSpace 𝓘(ℝ, DarbouxSpace n) x →L[ℝ] ℝ) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x
        (contactSharpLambdaAt (isContactForm_stdContactOneForm n) x α) =
      ((fun i : Fin n ↦ α ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (0, Pi.single i 1, 0)),
        fun i : Fin n ↦ -(α ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
          (Pi.single i 1, 0, 0)) + x.2.1 i * α ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
          (0, 0, 1))),
        ∑ i : Fin n, α ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
          (0, Pi.single i 1, 0)) * x.2.1 i) : DarbouxSpace n) := by
  have hr : (stdContactOneForm n).reebVectorField x =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm ((0, 0, 1) : DarbouxSpace n) := by
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, stdContact_reebVectorField]
  rw [contactSharpLambdaAt_def, map_sub, map_smul, stdContact_sharpAt_apply,
    stdContact_reebVectorField, hr]
  ext i <;> simp

/-- Coordinate formula for the almost-Poisson bracket `{F, H}^{(APc)}` on `DarbouxSpace n`. -/
theorem stdContact_almostPoisson_apply (n : ℕ)
    (F H : C^∞⟮𝓘(ℝ, DarbouxSpace n), DarbouxSpace n; ℝ⟯) (x : DarbouxSpace n) :
    contactAPBideriv (isContactForm_stdContactOneForm n) F H x =
      ∑ i : Fin n,
        (fderiv ℝ F x (Pi.single i 1, 0, 0) * fderiv ℝ H x (0, Pi.single i 1, 0) -
          fderiv ℝ F x (0, Pi.single i 1, 0) * fderiv ℝ H x (Pi.single i 1, 0, 0) +
          x.2.1 i * fderiv ℝ F x (0, 0, 1) * fderiv ℝ H x (0, Pi.single i 1, 0) -
          x.2.1 i * fderiv ℝ F x (0, Pi.single i 1, 0) * fderiv ℝ H x (0, 0, 1)) := by
  rw [contactAPBideriv_apply, contactBivectorAt_eq_eval_sharpLambdaAt]
  conv_lhs => rw [darbouxContact_vec_decomp x
    (contactSharpLambdaAt (isContactForm_stdContactOneForm n) x
      (mvfderiv 𝓘(ℝ, DarbouxSpace n) H x))]
  rw [stdContact_sharpLambdaAt_apply, map_add, map_add, map_sum, map_sum, map_smul, smul_eq_mul]
  simp only [map_smul, smul_eq_mul, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]
  have hfrom (v : DarbouxSpace n) :
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v) = v :=
    ContinuousLinearEquiv.apply_symm_apply _ _
  simp_rw [hfrom]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Failure of the Jacobi identity for `{·, ·}^{(APc)}` on `DarbouxSpace (n + 1)`. -/
theorem not_isPoissonBracket_stdContact_almostPoisson (n : ℕ) :
    ¬ (contactAPBideriv (isContactForm_stdContactOneForm (n + 1))).IsPoissonBracket := by
  intro hP
  let Lq : DarbouxSpace (n + 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)
  let Lp : DarbouxSpace (n + 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 0).comp
      ((ContinuousLinearMap.fst ℝ _ ℝ).comp (ContinuousLinearMap.snd ℝ _ _))
  let Lz : DarbouxSpace (n + 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ _ ℝ).comp (ContinuousLinearMap.snd ℝ _ _)
  let q₀ : C^∞⟮𝓘(ℝ, DarbouxSpace (n + 1)), DarbouxSpace (n + 1); ℝ⟯ :=
    ⟨Lq, Lq.contDiff.contMDiff⟩
  let p₀ : C^∞⟮𝓘(ℝ, DarbouxSpace (n + 1)), DarbouxSpace (n + 1); ℝ⟯ :=
    ⟨Lp, Lp.contDiff.contMDiff⟩
  let z : C^∞⟮𝓘(ℝ, DarbouxSpace (n + 1)), DarbouxSpace (n + 1); ℝ⟯ :=
    ⟨Lz, Lz.contDiff.contMDiff⟩
  have hLq_f (y v) : fderiv ℝ (⇑q₀) y v = Lq v := Lq.fderiv ▸ rfl
  have hLp_f (y v) : fderiv ℝ (⇑p₀) y v = Lp v := Lp.fderiv ▸ rfl
  have hLz_f (y v) : fderiv ℝ (⇑z) y v = Lz v := Lz.fderiv ▸ rfl
  have hjac := congrArg (· (0 : DarbouxSpace (n + 1))) (hP.jacobi p₀ z q₀)
  have hpz : contactAPBideriv (isContactForm_stdContactOneForm (n + 1)) p₀ z = -p₀ := by
    ext x; rw [stdContact_almostPoisson_apply, ContMDiffMap.coe_neg, Pi.neg_apply]
    simp_rw [hLp_f, hLz_f]
    change _ = -Lp x
    simp [Lp, Lz, Pi.single_apply]
  have hzq : contactAPBideriv (isContactForm_stdContactOneForm (n + 1)) z q₀ = 0 := by
    ext x; rw [stdContact_almostPoisson_apply]
    simp_rw [hLz_f, hLq_f]
    simp [Lz, Lq]
  have hqp : contactAPBideriv (isContactForm_stdContactOneForm (n + 1)) q₀ p₀ = 1 := by
    ext x; rw [stdContact_almostPoisson_apply]
    simp_rw [hLq_f, hLp_f]
    simp [Lq, Lp, Pi.single_apply]
  have hqnp : contactAPBideriv (isContactForm_stdContactOneForm (n + 1)) q₀ (-p₀) =
      -contactAPBideriv (isContactForm_stdContactOneForm (n + 1)) q₀ p₀ :=
    map_neg _ p₀
  have hp0 : contactAPBideriv (isContactForm_stdContactOneForm (n + 1)) p₀ 0 = 0 :=
    LinearMap.map_zero _
  have hone : contactAPBideriv (isContactForm_stdContactOneForm (n + 1)) z
      (1 : C^∞⟮𝓘(ℝ, DarbouxSpace (n + 1)), DarbouxSpace (n + 1); ℝ⟯) = 0 :=
    hP.isAlternatingBiderivation.apply_one_right z
  rw [hpz, hzq, hqp, hp0, hone, hqnp, hqp] at hjac
  simp only [ContMDiffMap.coe_zero, ContMDiffMap.coe_neg, ContMDiffMap.coe_one,
    Pi.zero_apply, Pi.neg_apply, Pi.one_apply, zero_add] at hjac
  linarith

/-- Coordinate formula for the contact Jacobi bracket `{F, H}^c` on `DarbouxSpace n`. -/
theorem stdContact_jacobiBracket_apply (n : ℕ)
    (F H : C^∞⟮𝓘(ℝ, DarbouxSpace n), DarbouxSpace n; ℝ⟯) (x : DarbouxSpace n) :
    contactJacobiBracket (isContactForm_stdContactOneForm n) F H x =
      ∑ i : Fin n,
          (fderiv ℝ F x (Pi.single i 1, 0, 0) * fderiv ℝ H x (0, Pi.single i 1, 0) -
            fderiv ℝ F x (0, Pi.single i 1, 0) * fderiv ℝ H x (Pi.single i 1, 0, 0)) +
        (F x - ∑ i : Fin n, x.2.1 i * fderiv ℝ F x (0, Pi.single i 1, 0)) *
          fderiv ℝ H x (0, 0, 1) -
        (H x - ∑ i : Fin n, x.2.1 i * fderiv ℝ H x (0, Pi.single i 1, 0)) *
          fderiv ℝ F x (0, 0, 1) := by
  rw [contactJacobiBracket_apply, stdContact_almostPoisson_apply, stdContact_reebDeriv_apply,
    stdContact_reebDeriv_apply]
  simp only [sub_mul, Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have ha : ∑ i : Fin n, x.2.1 i * fderiv ℝ F x (0, 0, 1) * fderiv ℝ H x (0, Pi.single i 1, 0) =
      ∑ i : Fin n, x.2.1 i * fderiv ℝ H x (0, Pi.single i 1, 0) * fderiv ℝ F x (0, 0, 1) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [ha]; ring

/-- Coordinate formula for `X_H^c` on `DarbouxSpace n`. -/
theorem stdContact_hamVF_apply (n : ℕ) (H : C^∞⟮𝓘(ℝ, DarbouxSpace n), DarbouxSpace n; ℝ⟯)
    (x : DarbouxSpace n) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x
        (contactHamVF (isContactForm_stdContactOneForm n) H x) =
      ((fun i : Fin n ↦ fderiv ℝ H x (0, Pi.single i 1, 0),
        fun i : Fin n ↦ -(fderiv ℝ H x (Pi.single i 1, 0, 0) +
          x.2.1 i * fderiv ℝ H x (0, 0, 1)),
        (∑ i : Fin n, x.2.1 i * fderiv ℝ H x (0, Pi.single i 1, 0)) - H x) : DarbouxSpace n) := by
  have h := congrArg (fun V : Cₛ^∞⟮𝓘(ℝ, DarbouxSpace n); DarbouxSpace n,
      TangentSpace 𝓘(ℝ, DarbouxSpace n) (M := DarbouxSpace n)⟯ ↦
      NormedSpace.fromTangentSpace (𝕜 := ℝ) x (V x))
    (contactHamVF_eq_sharp (isContactForm_stdContactOneForm n) H)
  rw [ContMDiffSection.coe_sub, Pi.sub_apply, ContMDiffSection.smul_apply, map_sub, map_smul,
    contactSharp_apply, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, stdContact_sharpAt_apply,
    ContMDiffMap.coe_add, Pi.add_apply, stdContact_reebDeriv_apply, contactReebSection_apply,
    stdContact_reebVectorField] at h
  rw [h]; ext i <;>
    simp [mvfderiv_eq_fderiv, ContinuousLinearEquiv.apply_symm_apply, mul_comm]

/-- Contact Hamilton's equations along an integral curve `γ` of `X_H^c` on `DarbouxSpace n`. -/
theorem stdContact_hamVF_integralCurve_equations (n : ℕ)
    (H : C^∞⟮𝓘(ℝ, DarbouxSpace n), DarbouxSpace n; ℝ⟯) {γ : ℝ → DarbouxSpace n}
    (hγ : IsMIntegralCurve γ (contactHamVF (isContactForm_stdContactOneForm n) H)) (t : ℝ) :
    (∀ i : Fin n, HasDerivAt (fun s ↦ (γ s).1 i)
        (fderiv ℝ H (γ t) (0, Pi.single i 1, 0)) t) ∧
      (∀ i : Fin n, HasDerivAt (fun s ↦ (γ s).2.1 i)
        (-(fderiv ℝ H (γ t) (Pi.single i 1, 0, 0) +
          (γ t).2.1 i * fderiv ℝ H (γ t) (0, 0, 1))) t) ∧
      HasDerivAt (fun s ↦ (γ s).2.2)
        ((∑ i : Fin n, (γ t).2.1 i * fderiv ℝ H (γ t) (0, Pi.single i 1, 0)) - H (γ t)) t := by
  have hode := (TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn.mp
    (hγ.isMIntegralCurveOn Set.univ) t (Set.mem_univ t)).hasDerivAt Filter.univ_mem
  have hvf : (contactHamVF (isContactForm_stdContactOneForm n) H (γ t) : DarbouxSpace n) = _ :=
    (NormedSpace.fromTangentSpace_apply (γ t) _).symm.trans (stdContact_hamVF_apply n H (γ t))
  dsimp only at hode; rw [hvf] at hode
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ))).hasFDerivAt.comp_hasDerivAt
      t hode
  · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
      ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)))).hasFDerivAt.comp_hasDerivAt
      t hode
  · exact ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ))).hasFDerivAt.comp_hasDerivAt
      t hode

/-- Coordinate formula for `E_H` on `DarbouxSpace n`. -/
theorem stdContact_energyVF_apply (n : ℕ) (H : C^∞⟮𝓘(ℝ, DarbouxSpace n), DarbouxSpace n; ℝ⟯)
    (x : DarbouxSpace n) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x
        (contactEnergyVF (isContactForm_stdContactOneForm n) H x) =
      ((fun i : Fin n ↦ fderiv ℝ H x (0, Pi.single i 1, 0),
        fun i : Fin n ↦ -(fderiv ℝ H x (Pi.single i 1, 0, 0) +
          x.2.1 i * fderiv ℝ H x (0, 0, 1)),
        ∑ i : Fin n, x.2.1 i * fderiv ℝ H x (0, Pi.single i 1, 0)) : DarbouxSpace n) := by
  have h := congrArg (fun V : Cₛ^∞⟮𝓘(ℝ, DarbouxSpace n); DarbouxSpace n,
      TangentSpace 𝓘(ℝ, DarbouxSpace n) (M := DarbouxSpace n)⟯ ↦
      NormedSpace.fromTangentSpace (𝕜 := ℝ) x (V x))
    (contactEnergyVF_eq_contactHamVF_add (isContactForm_stdContactOneForm n) H)
  rw [ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.smul_apply, map_add, map_smul,
    stdContact_hamVF_apply, contactReebSection_apply, stdContact_reebVectorField] at h
  rw [h]; ext i <;> simp

/-- Energy (evolution) equations along an integral curve `γ` of `E_H` on `DarbouxSpace n`. -/
theorem stdContact_energyVF_integralCurve_equations (n : ℕ)
    (H : C^∞⟮𝓘(ℝ, DarbouxSpace n), DarbouxSpace n; ℝ⟯) {γ : ℝ → DarbouxSpace n}
    (hγ : IsMIntegralCurve γ (contactEnergyVF (isContactForm_stdContactOneForm n) H)) (t : ℝ) :
    (∀ i : Fin n, HasDerivAt (fun s ↦ (γ s).1 i)
        (fderiv ℝ H (γ t) (0, Pi.single i 1, 0)) t) ∧
      (∀ i : Fin n, HasDerivAt (fun s ↦ (γ s).2.1 i)
        (-(fderiv ℝ H (γ t) (Pi.single i 1, 0, 0) +
          (γ t).2.1 i * fderiv ℝ H (γ t) (0, 0, 1))) t) ∧
      HasDerivAt (fun s ↦ (γ s).2.2)
        (∑ i : Fin n, (γ t).2.1 i * fderiv ℝ H (γ t) (0, Pi.single i 1, 0)) t := by
  have hode := (TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn.mp
    (hγ.isMIntegralCurveOn Set.univ) t (Set.mem_univ t)).hasDerivAt Filter.univ_mem
  have hvf : (contactEnergyVF (isContactForm_stdContactOneForm n) H (γ t) : DarbouxSpace n) = _ :=
    (NormedSpace.fromTangentSpace_apply (γ t) _).symm.trans (stdContact_energyVF_apply n H (γ t))
  dsimp only at hode; rw [hvf] at hode
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ))).hasFDerivAt.comp_hasDerivAt
      t hode
  · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
      ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)))).hasFDerivAt.comp_hasDerivAt
      t hode
  · exact ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ))).hasFDerivAt.comp_hasDerivAt
      t hode

/-- Coordinate divergence formula `div(E_H) = -n ∂H/∂z` on `DarbouxSpace n`. -/
theorem stdContact_div_energyVF (n : ℕ) (H : C^∞⟮𝓘(ℝ, DarbouxSpace n), DarbouxSpace n; ℝ⟯)
    (x : DarbouxSpace n) :
    (contactSignedVolume (stdContactOneForm n) n).div
        ((finrank_darbouxSpace n).trans (Nat.add_comm _ _))
        (contactSignedVolume_apply_ne_zero (isContactForm_stdContactOneForm n)
          (finrank_darbouxSpace n))
        (contactEnergyVF (isContactForm_stdContactOneForm n) H) x =
      -(n : ℝ) * fderiv ℝ H x (0, 0, 1) := by
  rw [div_contactEnergyVF (isContactForm_stdContactOneForm n) (finrank_darbouxSpace n) H,
    ContMDiffMap.coe_neg, Pi.neg_apply, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul,
    stdContact_reebDeriv_apply, neg_mul]

/-- Coordinate formula for `ξ_H` on `DarbouxSpace n` when `∂H/∂z = 0`. -/
theorem stdContact_strictHamVF_apply (n : ℕ)
    {H : C^∞⟮𝓘(ℝ, DarbouxSpace n), DarbouxSpace n; ℝ⟯}
    (hH : reebDeriv (isContactForm_stdContactOneForm n) H = 0) (x : DarbouxSpace n) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x
        (strictContactHamVF (isContactForm_stdContactOneForm n) H x) =
      ((fun i : Fin n ↦ fderiv ℝ H x (0, Pi.single i 1, 0),
        fun i : Fin n ↦ -fderiv ℝ H x (Pi.single i 1, 0, 0),
        (∑ i : Fin n, x.2.1 i * fderiv ℝ H x (0, Pi.single i 1, 0)) - H x) : DarbouxSpace n) := by
  have hz : fderiv ℝ H x (0, 0, 1) = 0 := by
    rw [← stdContact_reebDeriv_apply]; exact congrArg (· x) hH
  rw [← contactHamVF_eq_strictContactHamVF (isContactForm_stdContactOneForm n) hH,
    stdContact_hamVF_apply]
  simp [hz]

/-- Strict contact Hamilton's equations along an integral curve `γ` of `ξ_H` on `DarbouxSpace n`. -/
theorem stdContact_strictHamVF_integralCurve_equations (n : ℕ)
    {H : C^∞⟮𝓘(ℝ, DarbouxSpace n), DarbouxSpace n; ℝ⟯}
    (hH : reebDeriv (isContactForm_stdContactOneForm n) H = 0) {γ : ℝ → DarbouxSpace n}
    (hγ : IsMIntegralCurve γ (strictContactHamVF (isContactForm_stdContactOneForm n) H))
    (t : ℝ) :
    (∀ i : Fin n, HasDerivAt (fun s ↦ (γ s).1 i)
        (fderiv ℝ H (γ t) (0, Pi.single i 1, 0)) t) ∧
      (∀ i : Fin n, HasDerivAt (fun s ↦ (γ s).2.1 i)
        (-fderiv ℝ H (γ t) (Pi.single i 1, 0, 0)) t) ∧
      HasDerivAt (fun s ↦ (γ s).2.2)
        ((∑ i : Fin n, (γ t).2.1 i * fderiv ℝ H (γ t) (0, Pi.single i 1, 0)) - H (γ t)) t := by
  have hz : ∀ x, fderiv ℝ H x (0, 0, 1) = 0 := fun x ↦ by
    rw [← stdContact_reebDeriv_apply]; exact congrArg (· x) hH
  rw [← contactHamVF_eq_strictContactHamVF (isContactForm_stdContactOneForm n) hH] at hγ
  simpa [hz] using stdContact_hamVF_integralCurve_equations n H hγ t

end DarbouxContactModel

end Papers.arxiv_2308_10336
end
