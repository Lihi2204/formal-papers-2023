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

public import PaperLib.Geometry.Contact.Cocontact
public import PaperLib.Geometry.Manifold.CartanDivergence
public import Papers.arxiv_2308_10336.CosymplecticManifolds
public import Papers.arxiv_2308_10336.SymplecticAndJacobiFoundations

import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.Localized

/-! # Cocontact Manifolds, Musical Mappings, and Brackets

Formalizes Section 3.2 of `arXiv:2308.10336`:
1. Signed cocontact volume form `cocontactSignedVolume`, Reeb volume preservation and divergence,
   and commutativity of the extension diagram `\eqref{T}` connecting exact symplectic,
   cosymplectic, contact, and cocontact geometries.
2. Cocontact musical sharp mappings `♯^{cc}` and `♯_{Λ^{cc}}`, bivector `Λ^{cc}`, almost-Poisson
   bracket `{·, ·}^{(APcc)}`, cocontact Jacobi bracket `{·, ·}^{cc}`, and Darboux coordinate
   formulas including failure of the Jacobi identity for `{·, ·}^{(APcc)}`. -/

public section
noncomputable section

namespace Papers.arxiv_2308_10336

open Bundle Filter Manifold Module TauCeti VectorField CocontactGeometry
open scoped ContDiff Manifold Topology

section CocontactVolumeAndReeb

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} (S : CocontactStructure I M n)

/-- Signed cocontact volume form `((-1)^(n(n-1)/2) / n!) τ ∧ η ∧ (dη)^n`
(`\eqref{cocontact-volume}`). -/
def cocontactSignedVolume : SmoothForm I M ℝ (2 * n + 2) :=
  ((-1 : ℝ) ^ (n * (n - 1) / 2)) • cocontactVolumeForm S.tau S.eta n

theorem cocontactSignedVolume_def :
    cocontactSignedVolume S =
      ((-1 : ℝ) ^ (n * (n - 1) / 2)) • cocontactVolumeForm S.tau S.eta n := by rfl

@[simp, grind =] theorem cocontactSignedVolume_apply (x : M) :
    (cocontactSignedVolume S).1 x =
      ((-1 : ℝ) ^ (n * (n - 1) / 2)) • (cocontactVolumeForm S.tau S.eta n).1 x := by rfl

theorem cocontactSignedVolume_apply_ne_zero (x : M) :
    (cocontactSignedVolume S).1 x ≠ 0 := by
  rw [cocontactSignedVolume_apply, smul_ne_zero_iff]
  exact ⟨pow_ne_zero _ (by norm_num),
    (cocontactVolumeForm_ne_zero_iff_isAlmostCocontact S.tau S.eta n).mpr S.nondegenerate x⟩

theorem div_cocontactSignedVolume_eq [FiniteDimensional ℝ E]
    (hn : Module.finrank ℝ E = 2 * n + 2)
    (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) :
    (cocontactSignedVolume S).div hn (cocontactSignedVolume_apply_ne_zero S) X =
      (cocontactVolumeForm S.tau S.eta n).div hn
        ((cocontactVolumeForm_ne_zero_iff_isAlmostCocontact S.tau S.eta n).mpr S.nondegenerate)
        X :=
  SmoothForm.div_smul_const_form (cocontactVolumeForm S.tau S.eta n) hn
    ((cocontactVolumeForm_ne_zero_iff_isAlmostCocontact S.tau S.eta n).mpr S.nondegenerate)
    (pow_ne_zero _ (by norm_num)) X

private lemma lieDeriv_wedgePow_eq_zero_of_eq_zero {k : ℕ}
    (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) (φ : SmoothForm I M ℝ 2)
    (hX : SmoothForm.lieDeriv X φ = 0) :
    SmoothForm.lieDeriv X (SmoothForm.wedgePow φ k) = 0 := by
  induction k with
  | zero =>
    rw [SmoothForm.lieDeriv_zero_eq_interior_mextDeriv]
    have h1 : SmoothForm.wedgePow φ 0 = SmoothForm.ofFunction (1 : C^∞⟮I, M; ℝ⟯) :=
      Subtype.ext <| funext fun _ ↦ by
        ext _; simp [SmoothForm.wedgePow_apply, ContinuousAlternatingMap.wedgePow_zero_apply]
    rw [h1, mextDerivₗ_ofFunction_one, SmoothForm.interior_zero]
  | succ k ih =>
    rw [SmoothForm.wedgePow_succ, SmoothForm.lieDeriv_wedge, ih, hX, LinearMap.map_zero₂,
      map_zero, add_zero]

private lemma lieDeriv_ofFunction (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯)
    (G : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.lieDeriv X (SmoothForm.ofFunction G) =
      SmoothForm.ofFunction (vectorFieldDerivation X G) := by
  rw [SmoothForm.lieDeriv_zero_eq_interior_mextDeriv]
  apply Subtype.ext; funext y; ext u
  rw [SmoothForm.interior_apply, mextDerivₗ_apply, SmoothForm.coe_ofFunction,
    SmoothForm.coe_ofFunction, mextDeriv_ofFunction,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, RoughForm.ofFunction_apply,
    ContMDiffSection.vectorFieldDerivation_apply_apply]; rfl

section BundledReeb

variable [FiniteDimensional ℝ E] (hn : Module.finrank ℝ E = 2 * n + 2)

@[simp] theorem evalVectorField_tau_reebTau :
    SmoothForm.evalVectorField S.tau (S.reebTau hn) = 1 :=
  ContMDiffMap.ext fun x ↦ by
    rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
      S.reebTau_apply hn, S.tau_reebTauAt hn x, ContMDiffMap.coe_one, Pi.one_apply]

@[simp] theorem evalVectorField_eta_reebTau :
    SmoothForm.evalVectorField S.eta (S.reebTau hn) = 0 :=
  ContMDiffMap.ext fun x ↦ by
    rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
      S.reebTau_apply hn, S.eta_reebTauAt hn x, ContMDiffMap.coe_zero, Pi.zero_apply]

@[simp] theorem evalVectorField_tau_reebEta :
    SmoothForm.evalVectorField S.tau (S.reebEta hn) = 0 :=
  ContMDiffMap.ext fun x ↦ by
    rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
      S.reebEta_apply hn, S.tau_reebEtaAt hn x, ContMDiffMap.coe_zero, Pi.zero_apply]

@[simp] theorem evalVectorField_eta_reebEta :
    SmoothForm.evalVectorField S.eta (S.reebEta hn) = 1 :=
  ContMDiffMap.ext fun x ↦ by
    rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
      S.reebEta_apply hn, S.eta_reebEtaAt hn x, ContMDiffMap.coe_one, Pi.one_apply]

/-- Smooth derivation `F ↦ R^τ(F)` on `C^∞⟮I, M; ℝ⟯`. -/
def reebTauDeriv : Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ :=
  vectorFieldDerivation (S.reebTau hn)

/-- Smooth derivation `F ↦ R^η(F)` on `C^∞⟮I, M; ℝ⟯`. -/
def reebEtaDeriv : Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ :=
  vectorFieldDerivation (S.reebEta hn)

@[simp, grind =] theorem reebTauDeriv_apply (F : C^∞⟮I, M; ℝ⟯) (x : M) :
    reebTauDeriv S hn F x = mvfderiv I F x (S.reebTauAt x) := by
  rw [reebTauDeriv, ContMDiffSection.vectorFieldDerivation_apply_apply, S.reebTau_apply hn]

@[simp, grind =] theorem reebEtaDeriv_apply (F : C^∞⟮I, M; ℝ⟯) (x : M) :
    reebEtaDeriv S hn F x = mvfderiv I F x (S.reebEtaAt x) := by
  rw [reebEtaDeriv, ContMDiffSection.vectorFieldDerivation_apply_apply, S.reebEta_apply hn]

theorem reebTauDeriv_reebEtaDeriv_comm (F : C^∞⟮I, M; ℝ⟯) :
    reebTauDeriv S hn (reebEtaDeriv S hn F) = reebEtaDeriv S hn (reebTauDeriv S hn F) := by
  have hsub := SmoothForm.lieDeriv_lieDeriv_sub (S.reebTau hn) (S.reebEta hn)
    (SmoothForm.ofFunction F)
  have hbr : (LieAlgebroid.tangent I M).bracket (S.reebTau hn) (S.reebEta hn) = 0 :=
    ContMDiffSection.ext fun y ↦ by
      rw [LieAlgebroid.tangent_bracket_apply, S.mlieBracket_reebTau_reebEta hn y]; rfl
  rw [hbr, SmoothForm.lieDeriv_zero_field, lieDeriv_ofFunction, lieDeriv_ofFunction,
    lieDeriv_ofFunction, lieDeriv_ofFunction] at hsub
  apply ContMDiffMap.ext; intro x
  have hy := congrArg (fun φ : SmoothForm I M ℝ 0 ↦ φ.1 x 0) hsub
  simp only [sub_eq_add_neg, SmoothForm.add_toRoughForm, SmoothForm.neg_toRoughForm, Pi.add_apply,
    Pi.neg_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply,
    SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply] at hy
  change reebTauDeriv S hn (reebEtaDeriv S hn F) x +
      -(reebEtaDeriv S hn (reebTauDeriv S hn F) x) = 0 at hy
  exact sub_eq_zero.mp (by linarith)

@[simp] theorem lieDeriv_reebTau_cocontactSignedVolume :
    SmoothForm.lieDeriv (S.reebTau hn) (cocontactSignedVolume S) = 0 := by
  rw [cocontactSignedVolume_def, cocontactVolumeForm_def, map_smul, map_smul,
    SmoothForm.lieDeriv_castDegree, SmoothForm.lieDeriv_wedge, S.lieDeriv_reebTau_tau hn,
    LinearMap.map_zero₂, zero_add, SmoothForm.lieDeriv_wedge, S.lieDeriv_reebTau_eta hn,
    LinearMap.map_zero₂, zero_add,
    lieDeriv_wedgePow_eq_zero_of_eq_zero _ _ (S.lieDeriv_reebTau_mextDeriv_eta hn),
    map_zero, map_zero, map_zero, smul_zero, smul_zero]

@[simp] theorem lieDeriv_reebEta_cocontactSignedVolume :
    SmoothForm.lieDeriv (S.reebEta hn) (cocontactSignedVolume S) = 0 := by
  rw [cocontactSignedVolume_def, cocontactVolumeForm_def, map_smul, map_smul,
    SmoothForm.lieDeriv_castDegree, SmoothForm.lieDeriv_wedge, S.lieDeriv_reebEta_tau hn,
    LinearMap.map_zero₂, zero_add, SmoothForm.lieDeriv_wedge, S.lieDeriv_reebEta_eta hn,
    LinearMap.map_zero₂, zero_add,
    lieDeriv_wedgePow_eq_zero_of_eq_zero _ _ (S.lieDeriv_reebEta_mextDeriv_eta hn),
    map_zero, map_zero, map_zero, smul_zero, smul_zero]

@[simp] theorem div_reebTau_eq_zero :
    (cocontactSignedVolume S).div hn (cocontactSignedVolume_apply_ne_zero S)
      (S.reebTau hn) = 0 := by
  refine SmoothForm.div_eq_of_lieDeriv_eq _ _ _ _ ?_
  rw [lieDeriv_reebTau_cocontactSignedVolume, zero_smul]

@[simp] theorem div_reebEta_eq_zero :
    (cocontactSignedVolume S).div hn (cocontactSignedVolume_apply_ne_zero S)
      (S.reebEta hn) = 0 := by
  refine SmoothForm.div_eq_of_lieDeriv_eq _ _ _ _ ?_
  rw [lieDeriv_reebEta_cocontactSignedVolume, zero_smul]

end BundledReeb
end CocontactVolumeAndReeb

/-! ### Diagram `\eqref{T}`: From Symplectic to Cocontact via Cosymplectization / Contactization -/

section DiagramT

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Smooth associator diffeomorphism `ℝ × (M × ℝ) ≃ₘ ((ℝ × M) × ℝ)` linking the two paths
in diagram `\eqref{T}` (`main.tex:1091-1097`). -/
def cocontactProdAssocDiffeo :
    (ℝ × M × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ)),
      (𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ)⟯ ((ℝ × M) × ℝ) where
  toFun p := ((p.1, p.2.1), p.2.2)
  invFun q := (q.1.1, (q.1.2, q.2))
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun :=
    (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  contMDiff_invFun :=
    (contMDiff_fst.comp contMDiff_fst).prodMk
      ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)

/-- Diagram `\eqref{T}` commutativity: pulling back the cocontactization of the cosymplectization
of `(M, -dΘ)` along `(t, (x, z)) ↦ ((t, x), z)` yields `cocontactizationOfExactSymplectic`. -/
theorem cocontactDiagram_pullback {n : ℕ} (hn : Module.finrank ℝ E = 2 * n)
    {Θ : SmoothForm I M ℝ 1} (hΘ : SmoothTwoForm.IsNondegenerate (-mextDerivₗ I 1 Θ)) :
    let Ω : SmoothTwoForm I M := -mextDerivₗ I 1 Θ
    let hΩ : Ω.IsSymplectic :=
      ⟨by
        rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, map_neg]
        change -((mextDerivₗ I (1 + 1) ∘ₗ mextDerivₗ I 1) Θ) = 0
        rw [mextDerivₗ_comp_mextDerivₗ I 1, LinearMap.zero_apply, neg_zero],
       hΘ⟩
    let S_cs := cosymplectization Ω hΩ hn
    let Θ_cs : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1 :=
      SmoothForm.mpullback Prod.snd contMDiff_snd Θ
    let hΘ_cs : -mextDerivₗ (𝓘(ℝ, ℝ).prod I) 1 Θ_cs = S_cs.twoForm := by
      dsimp only [Θ_cs, S_cs, Ω]
      rw [cosymplectization_twoForm, SmoothForm.mextDerivₗ_mpullback, ← map_neg]
    let leftCC := cocontactizationOfExactCosymplectic (I := 𝓘(ℝ, ℝ).prod I) (M := ℝ × M)
      (by simp only [Module.finrank_prod, Module.finrank_self, hn]; ring) S_cs hΘ_cs
    let rightCC := cocontactizationOfExactSymplectic hn hΘ
    SmoothForm.mpullback cocontactProdAssocDiffeo cocontactProdAssocDiffeo.contMDiff leftCC.tau =
        rightCC.tau ∧
      SmoothForm.mpullback cocontactProdAssocDiffeo cocontactProdAssocDiffeo.contMDiff leftCC.eta =
        rightCC.eta := by
  intro Ω hΩ S_cs Θ_cs hΘ_cs leftCC rightCC
  let φ : (ℝ × M × ℝ) → ((ℝ × M) × ℝ) := cocontactProdAssocDiffeo (I := I)
  have hφ : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ)))
      ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ)) ∞ φ := (cocontactProdAssocDiffeo (I := I)).contMDiff
  constructor
  · rw [cocontactizationOfExactCosymplectic_tau, cosymplectization_oneForm]
    have hfst1 : ContMDiff ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod I) ∞
        (Prod.fst : (ℝ × M) × ℝ → ℝ × M) := contMDiff_fst
    have hfst2 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × M → ℝ) := contMDiff_fst
    have hpb1 : SmoothForm.mpullback (Prod.fst : (ℝ × M) × ℝ → ℝ × M) hfst1
        (SmoothForm.mpullback (Prod.fst : ℝ × M → ℝ) hfst2 SmoothForm.realLineCoordForm) =
        SmoothForm.mpullback (Prod.fst ∘ (Prod.fst : (ℝ × M) × ℝ → ℝ × M))
          (hfst2.comp hfst1) SmoothForm.realLineCoordForm :=
      SmoothForm.mpullback_mpullback Prod.fst Prod.fst hfst1 hfst2 SmoothForm.realLineCoordForm
    have hpb2 : SmoothForm.mpullback φ hφ
        (SmoothForm.mpullback (Prod.fst ∘ (Prod.fst : (ℝ × M) × ℝ → ℝ × M))
          (hfst2.comp hfst1) SmoothForm.realLineCoordForm) =
        SmoothForm.mpullback ((Prod.fst ∘ (Prod.fst : (ℝ × M) × ℝ → ℝ × M)) ∘ φ)
          ((hfst2.comp hfst1).comp hφ) SmoothForm.realLineCoordForm :=
      SmoothForm.mpullback_mpullback φ (Prod.fst ∘ (Prod.fst : (ℝ × M) × ℝ → ℝ × M))
        hφ (hfst2.comp hfst1) SmoothForm.realLineCoordForm
    rw [hpb1, hpb2, cocontactizationOfExactSymplectic_tau]
    rfl
  · ext p v
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    have hv1 :
        (fun i : Fin 1 ↦ mfderiv (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ)))
          ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ)) (cocontactProdAssocDiffeo (I := I)) p (![v 0] i)) =
          ![mfderiv (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ)))
            ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ)) φ p (v 0)] := by
      ext i; fin_cases i; rfl
    have hv2 : (fun i : Fin 1 ↦
        ((Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := I.prod 𝓘(ℝ, ℝ)) p)
          (![v 0] i)).2) =
        ![(Manifold.tangentSpaceProdEquiv p (v 0)).2] := by
      ext i; fin_cases i; rfl
    rw [hv, cocontactizationOfExactCosymplectic_eta, cocontactizationOfExactSymplectic_eta,
      SmoothForm.mpullback_apply, SmoothForm.mpullback_snd_apply, hv1, hv2,
      SmoothForm.contactization_apply, SmoothForm.contactization_apply]
    have hmf1 : (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ).prod I) (J := 𝓘(ℝ, ℝ))
        (φ p) (mfderiv (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ))
          φ p (v 0))).2 =
        (Manifold.tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p.2
          (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := I.prod 𝓘(ℝ, ℝ)) p (v 0)).2).2 := by
      have h1 : (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ).prod I) (J := 𝓘(ℝ, ℝ)) (φ p)
          (mfderiv (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ)) φ p
            (v 0))).2 =
          mfderiv ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) Prod.snd (φ p)
            (mfderiv (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ)) φ p
              (v 0)) := by
        rw [Manifold.tangentSpaceProdEquiv_apply, mfderiv_snd]; rfl
      have h2 :
          (Manifold.tangentSpaceProdEquiv p.2 (Manifold.tangentSpaceProdEquiv p (v 0)).2).2 =
          mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) Prod.snd p.2
            (mfderiv (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) Prod.snd p (v 0)) := by
        rw [Manifold.tangentSpaceProdEquiv_apply, Manifold.tangentSpaceProdEquiv_apply,
          mfderiv_snd, mfderiv_snd]; rfl
      have hsnd := congrArg (fun f ↦ f (v 0))
        (mfderiv_comp p (mdifferentiableAt_snd (I := 𝓘(ℝ, ℝ).prod I) (I' := 𝓘(ℝ, ℝ)))
          (hφ.mdifferentiableAt (by simp)))
      have hfst := congrArg (fun f ↦ f (v 0))
        (mfderiv_comp p (mdifferentiableAt_snd (I := I) (I' := 𝓘(ℝ, ℝ)))
          (mdifferentiableAt_snd (I := 𝓘(ℝ, ℝ)) (I' := I.prod 𝓘(ℝ, ℝ))))
      rw [h1, h2, ← ContinuousLinearMap.comp_apply, ← hsnd, ← ContinuousLinearMap.comp_apply,
        ← hfst]; rfl
    let JProd := 𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))
    let KProd := (𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ)
    have hmf2 : (Θ_cs.1 (φ p).1 ![((Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ).prod I)
        (J := 𝓘(ℝ, ℝ)) (φ p)) (mfderiv JProd KProd φ p (v 0))).1]) =
        (Θ.1 p.2.1 ![(Manifold.tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p.2
          (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := I.prod 𝓘(ℝ, ℝ)) p
            (v 0)).2).1]) := by
      rw [show Θ_cs = SmoothForm.mpullback Prod.snd contMDiff_snd Θ from rfl,
        SmoothForm.mpullback_snd_apply]
      have hL1 : (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := I) (φ p).1
          (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ).prod I) (J := 𝓘(ℝ, ℝ)) (φ p)
            (mfderiv JProd KProd φ p (v 0))).1).2 =
          mfderiv (𝓘(ℝ, ℝ).prod I) I Prod.snd (φ p).1
            (mfderiv KProd (𝓘(ℝ, ℝ).prod I) Prod.fst (φ p)
              (mfderiv JProd KProd φ p (v 0))) := by
        rw [Manifold.tangentSpaceProdEquiv_apply, Manifold.tangentSpaceProdEquiv_apply,
          mfderiv_snd, mfderiv_fst]; rfl
      have hR1 : (Manifold.tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p.2
          (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := I.prod 𝓘(ℝ, ℝ)) p (v 0)).2).1 =
          mfderiv (I.prod 𝓘(ℝ, ℝ)) I Prod.fst p.2
            (mfderiv JProd (I.prod 𝓘(ℝ, ℝ)) Prod.snd p (v 0)) := by
        rw [Manifold.tangentSpaceProdEquiv_apply, Manifold.tangentSpaceProdEquiv_apply,
          mfderiv_fst, mfderiv_snd]; rfl
      have hcL1 := congrArg (fun L ↦ L (mfderiv JProd KProd φ p (v 0)))
        (mfderiv_comp (φ p) (mdifferentiableAt_snd (I := 𝓘(ℝ, ℝ)) (I' := I))
          (mdifferentiableAt_fst (I := 𝓘(ℝ, ℝ).prod I) (I' := 𝓘(ℝ, ℝ))))
      have hcL2 := congrArg (fun L ↦ L (v 0))
        (mfderiv_comp p ((contMDiff_snd.comp contMDiff_fst :
          ContMDiff KProd I ∞ (Prod.snd ∘ Prod.fst)).mdifferentiableAt (by simp))
          (hφ.mdifferentiableAt (by simp)))
      have hcR := congrArg (fun L ↦ L (v 0))
        (mfderiv_comp p (mdifferentiableAt_fst (I := I) (I' := 𝓘(ℝ, ℝ)))
          (mdifferentiableAt_snd (I := 𝓘(ℝ, ℝ)) (I' := I.prod 𝓘(ℝ, ℝ))))
      dsimp only [ContinuousLinearMap.comp_apply] at hcL1 hcL2 hcR
      have hL2 :
          Θ.1 (φ p).1.2 (fun i ↦ ((Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := I)
            (φ p).1 (![((Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ).prod I) (J := 𝓘(ℝ, ℝ))
              (φ p)) (mfderiv JProd KProd φ p (v 0))).1] i)).2)) =
          Θ.1 ((Prod.snd ∘ Prod.fst ∘ φ) p)
            ![mfderiv JProd I (Prod.snd ∘ Prod.fst ∘ φ) p (v 0)] := by
        congr 1; ext i; fin_cases i
        exact hL1.trans (hcL1.symm.trans hcL2.symm)
      have hR2 :
          Θ.1 p.2.1 ![(Manifold.tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p.2
            (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := I.prod 𝓘(ℝ, ℝ)) p
              (v 0)).2).1] =
          Θ.1 ((Prod.fst ∘ Prod.snd) p) ![mfderiv JProd I (Prod.fst ∘ Prod.snd) p (v 0)] := by
        congr 1; ext i; fin_cases i
        exact hR1.trans hcR.symm
      exact hL2.trans hR2.symm
    rw [hmf1]; change _ - Θ_cs.1 (φ p).1 _ = _ - _
    rw [hmf2]; rfl

/-- Exact cocontactization `(ℝ × N, dt, η)` is almost cocontact iff symplectization
`(ℝ × N, d(e^t η))` is symplectic (`main.tex:1099-1100`). -/
theorem exactCocontact_prod_iff_isSymplectic {E' H' N : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J ∞ N] {n : ℕ}
    (hn : Module.finrank ℝ E' = 2 * n + 1) (η : SmoothForm J N ℝ 1) :
    IsAlmostCocontact
        (SmoothForm.mpullback Prod.fst contMDiff_fst SmoothForm.realLineCoordForm)
        (SmoothForm.mpullback Prod.snd contMDiff_snd η) n ↔
      SmoothTwoForm.IsSymplectic (mextDerivₗ (𝓘(ℝ, ℝ).prod J) 1 η.symplectization) :=
  isAlmostCocontact_prod_iff_isSymplectic_symplectization hn η

end DiagramT

/-! ### Cocontact Musical Mappings, Bivector, and Jacobi Bracket -/

section MusicalAndBrackets

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} (S : CocontactStructure I M n)

@[simp] theorem tau_sharpAt (hn : Module.finrank ℝ E = 2 * n + 2)
    (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    S.tau.1 x ![S.sharpAt x α] = α (S.reebTauAt x) := by
  have h := congrArg (· (S.reebTauAt x)) (S.flatAt_sharpAt hn x α)
  rw [S.flatAt_apply, S.tau_reebTauAt hn x, mul_one, S.eta_reebTauAt hn x, mul_zero, add_zero,
    TauCeti.mextDerivₗ_apply, S.mextDeriv_eta_reebTauAt_right hn x, add_zero] at h
  exact h

@[simp] theorem eta_sharpAt (hn : Module.finrank ℝ E = 2 * n + 2)
    (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    S.eta.1 x ![S.sharpAt x α] = α (S.reebEtaAt x) := by
  have h := congrArg (· (S.reebEtaAt x)) (S.flatAt_sharpAt hn x α)
  rw [S.flatAt_apply, S.tau_reebEtaAt hn x, mul_zero, zero_add, S.eta_reebEtaAt hn x, mul_one,
    TauCeti.mextDerivₗ_apply, S.mextDeriv_eta_reebEtaAt_right hn x, zero_add] at h
  exact h

theorem mextDeriv_eta_sharpAt_left (hn : Module.finrank ℝ E = 2 * n + 2)
    (x : M) (α : TangentSpace I x →L[ℝ] ℝ) (w : TangentSpace I x) :
    mextDeriv S.eta.1 x ![S.sharpAt x α, w] =
      α w - α (S.reebTauAt x) * S.tau.1 x ![w] - α (S.reebEtaAt x) * S.eta.1 x ![w] := by
  have h := congrArg (· w) (S.flatAt_sharpAt hn x α)
  rw [S.flatAt_apply, tau_sharpAt S hn x α, eta_sharpAt S hn x α, TauCeti.mextDerivₗ_apply] at h
  linarith

/-- Cocontact bivector field `Λ^{cc}_x(α, β) = dη_x(♯^{cc}_x α, ♯^{cc}_x β)`
(`\eqref{Lambda-cc}`). -/
def cocontactBivectorAt (x : M) (α β : TangentSpace I x →L[ℝ] ℝ) : ℝ :=
  mextDeriv S.eta.1 x ![S.sharpAt x α, S.sharpAt x β]

omit [FiniteDimensional ℝ E] in
theorem cocontactBivectorAt_def (x : M) (α β : TangentSpace I x →L[ℝ] ℝ) :
    cocontactBivectorAt S x α β = mextDeriv S.eta.1 x ![S.sharpAt x α, S.sharpAt x β] := by rfl

omit [FiniteDimensional ℝ E] in
theorem cocontactBivectorAt_skew (x : M) (α β : TangentSpace I x →L[ℝ] ℝ) :
    cocontactBivectorAt S x α β = -cocontactBivectorAt S x β α := by
  rw [cocontactBivectorAt_def, cocontactBivectorAt_def, _root_.TauCeti.mextDeriv_apply_swap]

omit [FiniteDimensional ℝ E] in
@[simp] theorem cocontactBivectorAt_self (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    cocontactBivectorAt S x α α = 0 := by
  have h := cocontactBivectorAt_skew S x α α; linarith

/-- Pointwise bivector sharp map `♯_{Λ^{cc}, x} α = ♯^{cc} α - α(R^η) R^η - α(R^τ) R^τ`
(`\eqref{sharp-L-cc}`). -/
def cocontactSharpLambdaAt (x : M) : (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] TangentSpace I x where
  toFun α := S.sharpAt x α - α (S.reebEtaAt x) • S.reebEtaAt x -
    α (S.reebTauAt x) • S.reebTauAt x
  map_add' α β := by simp only [map_add, add_apply, add_smul]; abel
  map_smul' c α := by simp only [map_smul, smul_apply, smul_eq_mul, smul_smul, smul_sub]; rfl
  cont := by fun_prop

omit [FiniteDimensional ℝ E] in
@[simp, grind =] theorem cocontactSharpLambdaAt_apply (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    cocontactSharpLambdaAt S x α =
      S.sharpAt x α - α (S.reebEtaAt x) • S.reebEtaAt x -
        α (S.reebTauAt x) • S.reebTauAt x := by rfl

/-- Smooth musical map `♯_{Λ^{cc}}(α) = ♯^{cc}(α) - ⟨α, R^η⟩ R^η - ⟨α, R^τ⟩ R^τ`. -/
def cocontactSharpLambda (hn : Module.finrank ℝ E = 2 * n + 2) :
    SmoothForm I M ℝ 1 →ₗ[ℝ] Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ where
  toFun α := S.sharp hn α - SmoothForm.evalVectorField α (S.reebEta hn) • S.reebEta hn -
    SmoothForm.evalVectorField α (S.reebTau hn) • S.reebTau hn
  map_add' α β := by
    ext x
    simp only [ContMDiffSection.coe_sub, ContMDiffSection.coe_add, Pi.sub_apply, Pi.add_apply,
      ContMDiffSection.smul_apply, S.sharp_apply hn, SmoothForm.evalVectorField_apply, map_add,
      add_apply, SmoothForm.degreeOneEquiv_apply_apply_vec, add_smul]
    abel
  map_smul' c α := by
    ext x
    simp only [RingHom.id_apply, ContMDiffSection.coe_sub, ContMDiffSection.coe_smul, Pi.sub_apply,
      Pi.smul_apply, ContMDiffSection.smul_apply, S.sharp_apply hn,
      SmoothForm.evalVectorField_apply, map_smul, smul_apply, smul_eq_mul,
      SmoothForm.degreeOneEquiv_apply_apply_vec, smul_smul, smul_sub]

theorem cocontactSharpLambda_def (hn : Module.finrank ℝ E = 2 * n + 2)
    (α : SmoothForm I M ℝ 1) :
    cocontactSharpLambda S hn α =
      S.sharp hn α - SmoothForm.evalVectorField α (S.reebEta hn) • S.reebEta hn -
        SmoothForm.evalVectorField α (S.reebTau hn) • S.reebTau hn := by rfl

@[simp, grind =] theorem cocontactSharpLambda_apply (hn : Module.finrank ℝ E = 2 * n + 2)
    (α : SmoothForm I M ℝ 1) (x : M) :
    cocontactSharpLambda S hn α x =
      cocontactSharpLambdaAt S x (SmoothForm.degreeOneEquiv α x) := by
  rw [cocontactSharpLambda_def, ContMDiffSection.coe_sub, ContMDiffSection.coe_sub,
    Pi.sub_apply, Pi.sub_apply, ContMDiffSection.smul_apply, ContMDiffSection.smul_apply,
    S.sharp_apply hn, SmoothForm.evalVectorField_apply, SmoothForm.evalVectorField_apply,
    S.reebEta_apply hn, S.reebTau_apply hn, cocontactSharpLambdaAt_apply]

theorem tau_cocontactSharpLambdaAt (hn : Module.finrank ℝ E = 2 * n + 2)
    (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    S.tau.1 x ![cocontactSharpLambdaAt S x α] = 0 := by
  rw [cocontactSharpLambdaAt_apply, ← SmoothForm.degreeOneEquiv_apply_apply_vec, map_sub, map_sub,
    map_smul, map_smul, SmoothForm.degreeOneEquiv_apply_apply_vec,
    SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_apply_apply_vec,
    tau_sharpAt S hn x α, S.tau_reebEtaAt hn x, S.tau_reebTauAt hn x, smul_eq_mul, smul_eq_mul]
  ring

theorem eta_cocontactSharpLambdaAt (hn : Module.finrank ℝ E = 2 * n + 2)
    (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    S.eta.1 x ![cocontactSharpLambdaAt S x α] = 0 := by
  rw [cocontactSharpLambdaAt_apply, ← SmoothForm.degreeOneEquiv_apply_apply_vec, map_sub, map_sub,
    map_smul, map_smul, SmoothForm.degreeOneEquiv_apply_apply_vec,
    SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_apply_apply_vec,
    eta_sharpAt S hn x α, S.eta_reebEtaAt hn x, S.eta_reebTauAt hn x, smul_eq_mul, smul_eq_mul]
  ring

@[simp, grind =] theorem cocontactBivectorAt_eq_eval_sharpLambdaAt
    (hn : Module.finrank ℝ E = 2 * n + 2) (x : M) (β α : TangentSpace I x →L[ℝ] ℝ) :
    cocontactBivectorAt S x β α = β (cocontactSharpLambdaAt S x α) := by
  rw [cocontactBivectorAt_def, mextDeriv_eta_sharpAt_left S hn, tau_sharpAt S hn,
    eta_sharpAt S hn, cocontactSharpLambdaAt_apply, map_sub, map_sub, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul]
  ring

@[simp] theorem cocontactSharpLambda_tau (hn : Module.finrank ℝ E = 2 * n + 2) :
    cocontactSharpLambda S hn S.tau = 0 := by
  have hr : ∀ x, S.sharpAt x (SmoothForm.degreeOneEquiv S.tau x) = S.reebTauAt x := fun x ↦ by
    apply S.injective_flatAt hn x; rw [S.flatAt_sharpAt hn, S.flatAt_reebTauAt hn]
  ext x; rw [cocontactSharpLambda_apply, cocontactSharpLambdaAt_apply]
  simp only [SmoothForm.degreeOneEquiv_apply_apply_vec, S.tau_reebEtaAt hn x,
    S.tau_reebTauAt hn x, zero_smul, one_smul, sub_zero, hr x, sub_self]
  rfl

@[simp] theorem cocontactSharpLambda_eta (hn : Module.finrank ℝ E = 2 * n + 2) :
    cocontactSharpLambda S hn S.eta = 0 := by
  have hr : ∀ x, S.sharpAt x (SmoothForm.degreeOneEquiv S.eta x) = S.reebEtaAt x := fun x ↦ by
    apply S.injective_flatAt hn x; rw [S.flatAt_sharpAt hn, S.flatAt_reebEtaAt hn]
  ext x; rw [cocontactSharpLambda_apply, cocontactSharpLambdaAt_apply]
  simp only [SmoothForm.degreeOneEquiv_apply_apply_vec, S.eta_reebEtaAt hn x,
    S.eta_reebTauAt hn x, one_smul, zero_smul, hr x, sub_self]
  rfl

/-- Cocontact almost-Poisson bracket `{F, H}^{(APcc)} = Λ^{cc}(dF, dH)`
(`\eqref{AP-Bracket-cc}`). -/
def cocontactAPBideriv (hn : Module.finrank ℝ E = 2 * n + 2) :
    C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ where
  toFun F :=
    { toFun := fun H ↦
        vectorFieldDerivation (cocontactSharpLambda S hn (mextDerivₗ I 0 (SmoothForm.ofFunction H)))
          F
      map_add' := fun H₁ H₂ ↦ by rw [ofFunction_add, map_add, map_add, map_add]; ext x; simp
      map_smul' := fun c H ↦ by
        rw [ofFunction_smul, map_smul, map_smul, map_smul, RingHom.id_apply]; ext x; simp }
  map_add' F₁ F₂ := LinearMap.ext fun H ↦ by
    change vectorFieldDerivation
      (cocontactSharpLambda S hn (mextDerivₗ I 0 (SmoothForm.ofFunction H))) (F₁ + F₂) = _
    exact map_add _ F₁ F₂
  map_smul' c F := LinearMap.ext fun H ↦ by ext x; simp

@[simp, grind =] theorem cocontactAPBideriv_apply (hn : Module.finrank ℝ E = 2 * n + 2)
    (F H : C^∞⟮I, M; ℝ⟯) (x : M) :
    cocontactAPBideriv S hn F H x =
      cocontactBivectorAt S x (mvfderiv I F x) (mvfderiv I H x) := by
  have heq : cocontactAPBideriv S hn F H =
      vectorFieldDerivation (cocontactSharpLambda S hn (mextDerivₗ I 0 (SmoothForm.ofFunction H)))
        F := rfl
  rw [heq, ContMDiffSection.vectorFieldDerivation_apply_apply, cocontactSharpLambda_apply,
    SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, cocontactBivectorAt_eq_eval_sharpLambdaAt S hn]

theorem isAlternatingBiderivation_cocontactAPBideriv (hn : Module.finrank ℝ E = 2 * n + 2) :
    (cocontactAPBideriv S hn).IsAlternatingBiderivation := by
  rw [LinearMap.isAlternatingBiderivation_iff]
  refine ⟨fun F ↦ ContMDiffMap.ext fun x ↦ by simp, fun F G H ↦ ContMDiffMap.ext fun x ↦ ?_⟩
  simp only [ContMDiffMap.coe_add, Pi.add_apply, cocontactAPBideriv_apply]
  have hb (A : C^∞⟮I, M; ℝ⟯) :
      cocontactBivectorAt S x (mvfderiv I F x) (mvfderiv I A x) =
        -(mvfderiv I A x (cocontactSharpLambdaAt S x (mvfderiv I F x))) := by
    rw [cocontactBivectorAt_skew, cocontactBivectorAt_eq_eval_sharpLambdaAt S hn]
  have hmul : mvfderiv I (⇑G * ⇑H) x = G x • mvfderiv I H x + H x • mvfderiv I G x :=
    mvfderiv_mul (G.contMDiff.mdifferentiableAt (by simp))
      (H.contMDiff.mdifferentiableAt (by simp))
  have h1 := hb (G * H)
  rw [ContMDiffMap.coe_mul] at h1
  simp only [ContMDiffMap.coe_mul, Pi.mul_apply, cocontactAPBideriv_apply]
  rw [h1, hmul, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hb G, hb H]
  ring

/-- Cocontact Jacobi bracket `{F, H}^{cc} = Λ^{cc}(dF, dH) + F R^η(H) - H R^η(F)`
(`\eqref{cocontact-bracket-L}`). -/
def cocontactJacobiBracket (hn : Module.finrank ℝ E = 2 * n + 2) :
    C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ :=
  jacobiBracketOf (cocontactAPBideriv S hn) (reebEtaDeriv S hn)

@[simp, grind =] theorem cocontactJacobiBracket_apply (hn : Module.finrank ℝ E = 2 * n + 2)
    (F H : C^∞⟮I, M; ℝ⟯) (x : M) :
    cocontactJacobiBracket S hn F H x =
      cocontactAPBideriv S hn F H x + F x * reebEtaDeriv S hn H x -
        H x * reebEtaDeriv S hn F x :=
  congrArg (· x) (jacobiBracketOf_apply (cocontactAPBideriv S hn) (reebEtaDeriv S hn) F H)

end MusicalAndBrackets

/-! ### Darboux Musical Mappings and Brackets on `CocontactDarbouxSpace n` -/

section DarbouxMusical

private lemma cocontact_darboux_vec_decomp {n : ℕ} (w : CocontactDarbouxSpace n) :
    w = w.1 • ((1, 0, 0, 0) : CocontactDarbouxSpace n) +
      (∑ i : Fin n, w.2.1 i • ((0, Pi.single i 1, 0, 0) : CocontactDarbouxSpace n)) +
      (∑ i : Fin n, w.2.2.1 i • ((0, 0, Pi.single i 1, 0) : CocontactDarbouxSpace n)) +
      w.2.2.2 • ((0, 0, 0, 1) : CocontactDarbouxSpace n) := by
  ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, mul_ite]

/-- Darboux coordinate formula for `♯_{Λ^{cc}}` (`\eqref{zap-cc}`). -/
theorem stdCocontact_sharpLambdaAt_apply (n : ℕ) (x : CocontactDarbouxSpace n)
    (α : TangentSpace 𝓘(ℝ, CocontactDarbouxSpace n) x →L[ℝ] ℝ) :
    cocontactSharpLambdaAt (stdCocontact n) x α =
      ((0,
        fun i : Fin n ↦ α ((0, 0, Pi.single i 1, 0) : TangentSpace 𝓘(ℝ, CocontactDarbouxSpace n) x),
        fun i : Fin n ↦ -(α ((0, Pi.single i 1, 0, 0) :
            TangentSpace 𝓘(ℝ, CocontactDarbouxSpace n) x) +
          x.2.2.1 i * α ((0, 0, 0, 1) : TangentSpace 𝓘(ℝ, CocontactDarbouxSpace n) x)),
        ∑ i : Fin n, x.2.2.1 i *
          α ((0, 0, Pi.single i 1, 0) : TangentSpace 𝓘(ℝ, CocontactDarbouxSpace n) x)) :
        TangentSpace 𝓘(ℝ, CocontactDarbouxSpace n) x) := by
  rw [cocontactSharpLambdaAt_apply, stdCocontact_sharpAt_apply, stdCocontact_reebEtaAt,
    stdCocontact_reebTauAt]
  let bt : TangentSpace 𝓘(ℝ, CocontactDarbouxSpace n) x := (1, 0, 0, 0)
  let bq : Fin n → TangentSpace 𝓘(ℝ, CocontactDarbouxSpace n) x :=
    fun i ↦ (0, Pi.single i 1, 0, 0)
  let bp : Fin n → TangentSpace 𝓘(ℝ, CocontactDarbouxSpace n) x :=
    fun i ↦ (0, 0, Pi.single i 1, 0)
  let bz : TangentSpace 𝓘(ℝ, CocontactDarbouxSpace n) x := (0, 0, 0, 1)
  let bt₀ : CocontactDarbouxSpace n := bt
  let bz₀ : CocontactDarbouxSpace n := bz
  let v1 : CocontactDarbouxSpace n :=
    (α bt, fun i ↦ α (bp i), fun i ↦ -(α (bq i) + x.2.2.1 i * α bz),
      α bz + ∑ i, x.2.2.1 i * α (bp i))
  change v1 - α bz • bz₀ - α bt • bt₀ =
    ((0, fun i ↦ α (bp i), fun i ↦ -(α (bq i) + x.2.2.1 i * α bz),
      ∑ i, x.2.2.1 i * α (bp i)) : CocontactDarbouxSpace n)
  refine Prod.ext ?_ (Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) ?_)) <;>
    simp only [v1, bt₀, bz₀, bt, bz, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_zero, sub_zero] <;>
    ring

/-- Darboux coordinate formula for `{F, H}^{(APcc)}` (`\eqref{AP-Bra-cont}`). -/
theorem stdCocontact_almostPoisson_apply (n : ℕ)
    (F H : C^∞⟮𝓘(ℝ, CocontactDarbouxSpace n), CocontactDarbouxSpace n; ℝ⟯)
    (x : CocontactDarbouxSpace n) :
    cocontactAPBideriv (stdCocontact n) (finrank_cocontactDarbouxSpace n) F H x =
      ∑ i : Fin n,
        (fderiv ℝ F x (0, Pi.single i 1, 0, 0) * fderiv ℝ H x (0, 0, Pi.single i 1, 0) -
          fderiv ℝ F x (0, 0, Pi.single i 1, 0) * fderiv ℝ H x (0, Pi.single i 1, 0, 0) +
          x.2.2.1 i * fderiv ℝ F x (0, 0, 0, 1) * fderiv ℝ H x (0, 0, Pi.single i 1, 0) -
          x.2.2.1 i * fderiv ℝ F x (0, 0, Pi.single i 1, 0) * fderiv ℝ H x (0, 0, 0, 1)) := by
  rw [cocontactAPBideriv_apply, cocontactBivectorAt_eq_eval_sharpLambdaAt _
      (finrank_cocontactDarbouxSpace n), stdCocontact_sharpLambdaAt_apply]
  simp only [mvfderiv_eq_fderiv]
  change fderiv ℝ F x ((0,
    fun i : Fin n ↦ fderiv ℝ H x (0, 0, Pi.single i 1, 0),
    fun i : Fin n ↦ -(fderiv ℝ H x (0, Pi.single i 1, 0, 0) +
      x.2.2.1 i * fderiv ℝ H x (0, 0, 0, 1)),
    ∑ i : Fin n, x.2.2.1 i * fderiv ℝ H x (0, 0, Pi.single i 1, 0)) :
    CocontactDarbouxSpace n) = _
  conv_lhs => rw [cocontact_darboux_vec_decomp (0,
    fun i ↦ fderiv ℝ H x (0, 0, Pi.single i 1, 0),
    fun i ↦ -(fderiv ℝ H x (0, Pi.single i 1, 0, 0) + x.2.2.1 i * fderiv ℝ H x (0, 0, 0, 1)),
    ∑ i, x.2.2.1 i * fderiv ℝ H x (0, 0, Pi.single i 1, 0))]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, zero_smul, zero_add]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Failure of the Jacobi identity for `{·, ·}^{(APcc)}` on `CocontactDarbouxSpace (n + 1)`. -/
theorem not_isPoissonBracket_stdCocontact_almostPoisson (n : ℕ) :
    ¬ (cocontactAPBideriv (stdCocontact (n + 1))
      (finrank_cocontactDarbouxSpace (n + 1))).IsPoissonBracket := by
  intro hP
  let Lq : CocontactDarbouxSpace (n + 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 0).comp ((ContinuousLinearMap.fst ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ ℝ _))
  let Lp : CocontactDarbouxSpace (n + 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 0).comp ((ContinuousLinearMap.fst ℝ _ ℝ).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ ℝ _)))
  let Lz : CocontactDarbouxSpace (n + 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ _ ℝ).comp ((ContinuousLinearMap.snd ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ ℝ _))
  let q₀ : C^∞⟮𝓘(ℝ, CocontactDarbouxSpace (n + 1)), CocontactDarbouxSpace (n + 1); ℝ⟯ :=
    ⟨Lq, Lq.contDiff.contMDiff⟩
  let p₀ : C^∞⟮𝓘(ℝ, CocontactDarbouxSpace (n + 1)), CocontactDarbouxSpace (n + 1); ℝ⟯ :=
    ⟨Lp, Lp.contDiff.contMDiff⟩
  let z : C^∞⟮𝓘(ℝ, CocontactDarbouxSpace (n + 1)), CocontactDarbouxSpace (n + 1); ℝ⟯ :=
    ⟨Lz, Lz.contDiff.contMDiff⟩
  let B := cocontactAPBideriv (stdCocontact (n + 1)) (finrank_cocontactDarbouxSpace (n + 1))
  have hjac := congrArg (· (0 : CocontactDarbouxSpace (n + 1))) (hP.jacobi p₀ z q₀)
  have hpz : B p₀ z = -p₀ := by
    ext x; rw [stdCocontact_almostPoisson_apply]
    change _ = -(Lp x)
    simp [p₀, z, ContinuousLinearMap.fderiv, Lp, Lz, Pi.single_apply]
  have hzq : B z q₀ = 0 := by
    ext x; rw [stdCocontact_almostPoisson_apply]
    simp [z, q₀, ContinuousLinearMap.fderiv, Lz, Lq]
  have hqp : B q₀ p₀ = 1 := by
    ext x; rw [stdCocontact_almostPoisson_apply]
    simp [q₀, p₀, ContinuousLinearMap.fderiv, Lq, Lp, Pi.single_apply]
  have h1 : B z (B q₀ p₀) = 0 := by rw [hqp]; exact hP.isAlternatingBiderivation.apply_one_right z
  have h2 : B p₀ (B z q₀) = 0 := by rw [hzq]; exact map_zero (B p₀)
  have h3 : B q₀ (B p₀ z) = -1 := by rw [hpz, map_neg, hqp]
  change (B p₀ (B z q₀) + B z (B q₀ p₀) + B q₀ (B p₀ z)) (0 : CocontactDarbouxSpace (n + 1)) = 0
    at hjac
  rw [h2, h1, h3] at hjac
  simp at hjac

/-- Darboux coordinate formula for `{F, H}^{cc}` (`\eqref{Lag-Bra-coco}`). -/
theorem stdCocontact_jacobiBracket_apply (n : ℕ)
    (F H : C^∞⟮𝓘(ℝ, CocontactDarbouxSpace n), CocontactDarbouxSpace n; ℝ⟯)
    (x : CocontactDarbouxSpace n) :
    cocontactJacobiBracket (stdCocontact n) (finrank_cocontactDarbouxSpace n) F H x =
      ∑ i : Fin n,
          (fderiv ℝ F x (0, Pi.single i 1, 0, 0) * fderiv ℝ H x (0, 0, Pi.single i 1, 0) -
            fderiv ℝ F x (0, 0, Pi.single i 1, 0) * fderiv ℝ H x (0, Pi.single i 1, 0, 0)) +
        (F x - ∑ i : Fin n, x.2.2.1 i * fderiv ℝ F x (0, 0, Pi.single i 1, 0)) *
          fderiv ℝ H x (0, 0, 0, 1) -
        (H x - ∑ i : Fin n, x.2.2.1 i * fderiv ℝ H x (0, 0, Pi.single i 1, 0)) *
          fderiv ℝ F x (0, 0, 0, 1) := by
  rw [cocontactJacobiBracket_apply, stdCocontact_almostPoisson_apply, reebEtaDeriv_apply,
    reebEtaDeriv_apply, stdCocontact_reebEtaAt]
  simp only [mvfderiv_eq_fderiv]
  change _ + F x * fderiv ℝ H x (0, 0, 0, 1) - H x * fderiv ℝ F x (0, 0, 0, 1) = _
  have hsplit :
      (∑ i : Fin n,
        (fderiv ℝ F x (0, Pi.single i 1, 0, 0) * fderiv ℝ H x (0, 0, Pi.single i 1, 0) -
          fderiv ℝ F x (0, 0, Pi.single i 1, 0) * fderiv ℝ H x (0, Pi.single i 1, 0, 0) +
          x.2.2.1 i * fderiv ℝ F x (0, 0, 0, 1) * fderiv ℝ H x (0, 0, Pi.single i 1, 0) -
          x.2.2.1 i * fderiv ℝ F x (0, 0, Pi.single i 1, 0) * fderiv ℝ H x (0, 0, 0, 1))) =
      (∑ i : Fin n,
        (fderiv ℝ F x (0, Pi.single i 1, 0, 0) * fderiv ℝ H x (0, 0, Pi.single i 1, 0) -
          fderiv ℝ F x (0, 0, Pi.single i 1, 0) * fderiv ℝ H x (0, Pi.single i 1, 0, 0))) +
      (∑ i : Fin n, x.2.2.1 i * fderiv ℝ H x (0, 0, Pi.single i 1, 0)) *
        fderiv ℝ F x (0, 0, 0, 1) -
      (∑ i : Fin n, x.2.2.1 i * fderiv ℝ F x (0, 0, Pi.single i 1, 0)) *
        fderiv ℝ H x (0, 0, 0, 1) := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit]
  ring

end DarbouxMusical

end Papers.arxiv_2308_10336
end
