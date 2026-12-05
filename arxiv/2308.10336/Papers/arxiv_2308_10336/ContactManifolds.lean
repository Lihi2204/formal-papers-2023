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

public import PaperLib.Geometry.Contact.Cosymplectic
public import PaperLib.Geometry.Contact.VolumeDivergence
public import PaperLib.Geometry.Manifold.CartanDivergence
public import Papers.arxiv_2308_10336.SymplecticAndJacobiFoundations
public import TauCeti.Geometry.Contact.Contactization
public import TauCeti.Geometry.Contact.Jacobi
public import TauCeti.Geometry.Contact.Symplectization.Basic

import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.Localized

/-! # Contact Manifolds, Musical Mappings, and Jacobi Bracket

Formalizes the first half of Section 3.1 of `arXiv:2308.10336`: contact volume forms,
contactization and symplectization, musical mappings `♭^c`, `♯^c`, `Λ^c`, `♯_{Λ^c}`, the
almost-Poisson bracket `{·, ·}^{(APc)}`, and the contact Jacobi bracket `{·, ·}^c`. -/

public section
noncomputable section
namespace Papers.arxiv_2308_10336
open Bundle Filter Manifold Module TauCeti VectorField
open scoped ContDiff Manifold Topology

/-! ### Contact Forms, Signed Volume, Contactization, and Symplectization -/

section ContactVolumeAndConstructions
variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- On a `(2n + 1)`-manifold, `η` is a contact form iff `(dη)^n ∧ η` vanishes nowhere. -/
theorem isContactForm_iff_wedgePow_wedge_ne_zero [FiniteDimensional ℝ E] {n : ℕ}
    (hn : finrank ℝ E = 2 * n + 1) (η : SmoothForm I N ℝ 1) :
    η.IsContactForm ↔ ∀ x : N, (((mextDerivₗ I 1 η).wedgePow n).wedge η).1 x ≠ 0 := by
  rw [SmoothForm.isContactForm_iff_contactTopForm_apply_ne_zero hn]
  refine forall_congr' fun x ↦ ?_
  rw [SmoothForm.contactTopForm_def]
  exact (CosymplecticGeometry.wedgePow_wedge_ne_zero_iff_wedge_wedgePow_ne_zero
    (mextDerivₗ I 1 η) η n x).symm

/-- Conformal rescaling of a contact form by a nowhere-vanishing function preserves contactness
and the kernel distribution. -/
theorem isContactForm_fun_smul_iff {η : SmoothForm I N ℝ 1} {f : C^∞⟮I, N; ℝ⟯}
    (hf : ∀ x : N, f x ≠ 0) :
    ((f • η).IsContactForm ↔ η.IsContactForm) ∧ (f • η).kerDistribution = η.kerDistribution :=
  ⟨SmoothForm.isContactForm_iff_of_eq_smul (f.contMDiff.of_le (by simp)) hf
      (fun x ↦ congrFun (SmoothForm.coe_smul_contMDiffMap f η) x),
    SmoothForm.kerDistribution_of_eq_smul hf
      (fun x ↦ congrFun (SmoothForm.coe_smul_contMDiffMap f η) x)⟩

/-- Signed contact volume form `((-1)^(n(n-1)/2) / n!) η ∧ (dη)^n` of degree `1 + 2n`. -/
def contactSignedVolume (η : SmoothForm I N ℝ 1) (n : ℕ) : SmoothForm I N ℝ (1 + 2 * n) :=
  ((-1 : ℝ) ^ (n * (n - 1) / 2)) • η.contactVolumeForm n

theorem contactSignedVolume_def (η : SmoothForm I N ℝ 1) (n : ℕ) :
    contactSignedVolume η n = ((-1 : ℝ) ^ (n * (n - 1) / 2)) • η.contactVolumeForm n := by rfl

@[simp, grind =] theorem contactSignedVolume_apply (η : SmoothForm I N ℝ 1) (n : ℕ) (x : N) :
    (contactSignedVolume η n).1 x =
      ((-1 : ℝ) ^ (n * (n - 1) / 2)) • (η.contactVolumeForm n).1 x := by rfl

/-- Relation `((-1)^(n(n-1)/2) / n!) (dη)^n ∧ η = contactSignedVolume η n` up to `Fin.cast`. -/
theorem contactSignedVolume_eq_cast_wedge (η : SmoothForm I N ℝ 1) (n : ℕ) :
    SmoothForm.castDegree (Nat.add_comm (2 * n) 1)
        ((symplecticSignedVolume (mextDerivₗ I 1 η) n).wedge η) =
      contactSignedVolume η n := by
  apply Subtype.ext; funext x; ext v
  rw [SmoothForm.castDegree_apply_eval, SmoothForm.wedge_comm, Even.neg_one_pow ⟨n, by ring⟩,
    one_smul]
  simp only [SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
    symplecticSignedVolume_apply, contactSignedVolume_apply, SmoothForm.contactVolumeForm_apply,
    ContinuousAlternatingMap.pairedWedge_smul_right, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, mextDerivₗ_apply]
  rw [mul_assoc]; simp [Function.comp_def]

/-- The signed contact volume form of a contact form on a `(2n + 1)`-manifold vanishes nowhere. -/
theorem contactSignedVolume_apply_ne_zero [FiniteDimensional ℝ E] {η : SmoothForm I N ℝ 1}
    (hη : η.IsContactForm) {n : ℕ} (hn : finrank ℝ E = 2 * n + 1) (x : N) :
    (contactSignedVolume η n).1 x ≠ 0 := by
  rw [contactSignedVolume_apply, smul_ne_zero_iff]
  exact ⟨pow_ne_zero _ (by norm_num), hη.contactVolumeForm_apply_ne_zero hn x⟩

/-- Divergence with respect to `contactSignedVolume` equals divergence with respect to
`contactVolumeForm`. -/
theorem div_contactSignedVolume_eq [FiniteDimensional ℝ E] {η : SmoothForm I N ℝ 1}
    (hη : η.IsContactForm) {n : ℕ} (hn : finrank ℝ E = 2 * n + 1)
    (X : Cₛ^∞⟮I; E, TangentSpace I (M := N)⟯) :
    (contactSignedVolume η n).div (hn.trans (Nat.add_comm _ _))
        (contactSignedVolume_apply_ne_zero hη hn) X =
      (η.contactVolumeForm n).div (hn.trans (Nat.add_comm _ _))
        (hη.contactVolumeForm_apply_ne_zero hn) X :=
  SmoothForm.div_smul_const_form (η.contactVolumeForm n) (hn.trans (Nat.add_comm _ _))
    (hη.contactVolumeForm_apply_ne_zero hn) (pow_ne_zero _ (by norm_num)) X

/-- Contact flat map `♭^c : X(N) → Γ¹(N)` sending `X` to `ι_X dη + ⟨η, X⟩ η`. -/
def contactFlat (η : SmoothForm I N ℝ 1) :
    Cₛ^∞⟮I; E, TangentSpace I (M := N)⟯ →ₗ[ℝ] SmoothForm I N ℝ 1 :=
  η.contactFlatₗ

theorem contactFlat_def (η : SmoothForm I N ℝ 1) : contactFlat η = η.contactFlatₗ := by rfl

@[simp, grind =] theorem contactFlat_apply (η : SmoothForm I N ℝ 1)
    (X : Cₛ^∞⟮I; E, TangentSpace I (M := N)⟯) (x : N) (v : Fin 1 → TangentSpace I x) :
    (contactFlat η X).1 x v =
      mextDeriv η.1 x ![X x, v 0] + η.1 x ![X x] * η.1 x ![v 0] := by
  rw [contactFlat_def, SmoothForm.contactFlatₗ_apply, SmoothForm.contactFlat_apply]

section ReebAndDivergence
variable [FiniteDimensional ℝ E]

/-- Smooth Reeb vector field `R^η` of a contact form `η`. -/
def contactReebSection {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) :
    Cₛ^∞⟮I; E, TangentSpace I (M := N)⟯ :=
  ⟨η.reebVectorField, hη.contMDiff_reebVectorField⟩

theorem contactReebSection_def {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) :
    ⇑(contactReebSection hη) = η.reebVectorField := by rfl

@[simp, grind =] theorem contactReebSection_apply {η : SmoothForm I N ℝ 1}
    (hη : η.IsContactForm) (x : N) : contactReebSection hη x = η.reebVectorField x := by rfl

/-- Smooth Reeb derivation `F ↦ R^η(F)` on `C^∞⟮I, N; ℝ⟯`. -/
def reebDeriv {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) :
    Derivation ℝ C^∞⟮I, N; ℝ⟯ C^∞⟮I, N; ℝ⟯ :=
  vectorFieldDerivation (contactReebSection hη)

theorem reebDeriv_def {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) :
    reebDeriv hη = vectorFieldDerivation (contactReebSection hη) := by rfl

@[simp, grind =] theorem reebDeriv_apply {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (F : C^∞⟮I, N; ℝ⟯) (x : N) : reebDeriv hη F x = mvfderiv I F x (η.reebVectorField x) := by
  rw [reebDeriv_def, ContMDiffSection.vectorFieldDerivation_apply_apply, contactReebSection_apply]

/-- Divergence of the Reeb vector field with respect to `contactSignedVolume` is `0`. -/
theorem div_contactReebSection [T2Space N] [I.Boundaryless] {η : SmoothForm I N ℝ 1}
    (hη : η.IsContactForm) {n : ℕ} (hn : finrank ℝ E = 2 * n + 1) :
    (contactSignedVolume η n).div (hn.trans (Nat.add_comm _ _))
        (contactSignedVolume_apply_ne_zero hη hn) (contactReebSection hη) = 0 := by
  rw [div_contactSignedVolume_eq hη hn]
  refine SmoothForm.div_eq_of_lieDeriv_eq _ _ _ _ (Subtype.ext ?_)
  rw [SmoothForm.coe_lieDeriv, SmoothForm.coe_smul_contMDiffMap, contactReebSection_def,
    hη.mlieDerivForm_reebVectorField_contactVolumeForm n]
  funext x; simp

end ReebAndDivergence

/-- On `(W × ℝ, dz - pr₁^* θ)` with `Ω = -dθ`, `dz - θ` is contact iff `(W, Ω)` is symplectic. -/
theorem isContactForm_contactization_iff_isSymplectic (θ : SmoothForm I N ℝ 1) :
    θ.contactization.IsContactForm ↔ SmoothTwoForm.IsSymplectic (-mextDerivₗ I 1 θ) := by
  rw [SmoothForm.isContactForm_contactization_iff]
  refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.isNondegenerate⟩
  rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, map_neg]
  change -((mextDerivₗ I (1 + 1) ∘ₗ mextDerivₗ I 1) θ) = 0
  rw [mextDerivₗ_comp_mextDerivₗ I 1, LinearMap.zero_apply, neg_zero]

/-- On the contactization `(W × ℝ, dz - θ)` of a finite-dimensional exact symplectic manifold,
the Reeb vector field is `∂/∂z`. -/
theorem contactization_reebVectorField [FiniteDimensional ℝ E] {θ : SmoothForm I N ℝ 1}
    (hθ : SmoothTwoForm.IsNondegenerate (-mextDerivₗ I 1 θ)) (p : N × ℝ) :
    θ.contactization.reebVectorField p =
      (Manifold.tangentSpaceProdEquiv p).symm
        (0, (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.2).symm 1) := by
  have hcont := SmoothForm.isContactForm_contactization_iff.mpr hθ
  refine (hcont.eq_reebVectorField_iff.mpr ⟨?_, fun w ↦ ?_⟩).symm
  · rw [SmoothForm.contactization_apply, ContinuousLinearEquiv.apply_symm_apply]
    dsimp only
    rw [(θ.1 p.1).map_coord_zero (0 : Fin 1) rfl, ContinuousLinearEquiv.apply_symm_apply, sub_zero]
  · rw [← mextDerivₗ_apply]
    have h := SmoothForm.eval₂_mextDerivₗ_contactization θ p
      ((Manifold.tangentSpaceProdEquiv p).symm
        (0, (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.2).symm 1)) w
    rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply,
      ContinuousLinearEquiv.apply_symm_apply] at h
    rw [h]
    exact ((-mextDerivₗ I 1 θ).1 p.1).map_coord_zero (0 : Fin 2) rfl

private lemma mpullback_wedgePow {E' H' N' E₂ H₂ N₂ : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N'] [ChartedSpace H' N']
    [IsManifold I' ∞ N'] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace N₂] [ChartedSpace H₂ N₂]
    [IsManifold I₂ ∞ N₂] {φ : N' → N₂} (hφ : ContMDiff I' I₂ ∞ φ)
    (σ : SmoothTwoForm I₂ N₂) (k : ℕ) :
    SmoothForm.mpullback φ hφ (SmoothForm.wedgePow σ k) =
      SmoothForm.wedgePow (SmoothForm.mpullback φ hφ σ) k := by
  induction k with
  | zero =>
    apply Subtype.ext; funext x; ext v
    rw [SmoothForm.coe_mpullback, TauCeti.mpullback_apply, SmoothForm.wedgePow_apply,
      SmoothForm.wedgePow_apply, ContinuousAlternatingMap.wedgePow_zero_apply,
      ContinuousAlternatingMap.wedgePow_zero_apply]
  | succ k ih =>
    rw [SmoothForm.wedgePow_succ, SmoothForm.mpullback_wedge, ih, SmoothForm.wedgePow_succ]

private lemma symplecticSignedVolume_eq_smul {E' H' N' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N'] [ChartedSpace H' N']
    [IsManifold I' ∞ N'] (σ : SmoothTwoForm I' N') (n : ℕ) :
    symplecticSignedVolume σ n =
      ((-1 : ℝ) ^ (n * (n - 1) / 2) * (n.factorial : ℝ)⁻¹) • SmoothForm.wedgePow σ n := by
  apply Subtype.ext; funext q; ext w; simp [symplecticSignedVolume_apply]

/-- Contact volume formula on contactization: `contactSignedVolume (dz - θ) n = (pr₁^* μ_Ω) ∧ η`. -/
theorem contactization_signedVolume (θ : SmoothForm I N ℝ 1) (n : ℕ) :
    contactSignedVolume θ.contactization n = SmoothForm.castDegree (Nat.add_comm (2 * n) 1)
      ((SmoothForm.mpullback Prod.fst contMDiff_fst
        (symplecticSignedVolume (-mextDerivₗ I 1 θ) n)).wedge θ.contactization) := by
  rw [← contactSignedVolume_eq_cast_wedge]
  have heq : symplecticSignedVolume (mextDerivₗ (I.prod 𝓘(ℝ)) 1 θ.contactization) n =
      SmoothForm.mpullback Prod.fst contMDiff_fst
        (symplecticSignedVolume (-mextDerivₗ I 1 θ) n) := by
    rw [symplecticSignedVolume_eq_smul, symplecticSignedVolume_eq_smul, map_smul,
      mpullback_wedgePow, SmoothForm.mextDerivₗ_contactization]
  rw [heq]

/-- Symplectization: `(ℝ × N, d(e^t η))` is symplectic if and only if `(N, η)` is contact. -/
theorem symplectization_isSymplectic_iff (η : SmoothForm I N ℝ 1) :
    SmoothTwoForm.IsSymplectic (mextDerivₗ (𝓘(ℝ).prod I) 1 η.symplectization) ↔
      η.IsContactForm :=
  SmoothForm.isSymplectic_mextDerivₗ_symplectization_iff

/-- Symplectization exterior derivative: `d(e^t η) = e^t (dt ∧ η + dη)`. -/
theorem mextDeriv_symplectization_eq (η : SmoothForm I N ℝ 1) (p : ℝ × N)
    (v w : TangentSpace (𝓘(ℝ).prod I) p) :
    mextDeriv η.symplectization.1 p ![v, w] =
      Real.exp p.1 *
        (((SmoothForm.mpullback Prod.fst contMDiff_fst SmoothForm.realLineCoordForm).wedge
            (SmoothForm.mpullback Prod.snd contMDiff_snd η) +
          mextDerivₗ (𝓘(ℝ).prod I) 1 (SmoothForm.mpullback Prod.snd contMDiff_snd η)).1 p
          ![v, w]) := by
  rw [SmoothForm.mextDeriv_symplectization_apply, SmoothForm.add_toRoughForm, Pi.add_apply,
    ContinuousAlternatingMap.add_apply, SmoothForm.coe_wedge, RoughForm.wedge_def,
    RoughForm.wedgeWith_apply', ContinuousAlternatingMap.pairedWedge_apply_one_one]
  have hsnd : (mextDerivₗ (𝓘(ℝ).prod I) 1
      (SmoothForm.mpullback Prod.snd contMDiff_snd η)).1 p ![v, w] =
      mextDeriv η.1 p.2 ![((Manifold.tangentSpaceProdEquiv p) v).2,
        ((Manifold.tangentSpaceProdEquiv p) w).2] := by
    rw [SmoothForm.mextDerivₗ_mpullback, ← SmoothBundleForm.eval₂_apply,
      SmoothForm.eval₂_mpullback_snd, SmoothBundleForm.eval₂_apply, mextDerivₗ_apply]
  have hfst (u : TangentSpace (𝓘(ℝ).prod I) p) :
      (SmoothForm.mpullback Prod.fst contMDiff_fst SmoothForm.realLineCoordForm).1 p ![u] =
        NormedSpace.fromTangentSpace p.1 ((Manifold.tangentSpaceProdEquiv p) u).1 := by
    rw [SmoothForm.mpullback_fst_apply, SmoothForm.realLineCoordForm_apply]; rfl
  have hsnd₁ (u : TangentSpace (𝓘(ℝ).prod I) p) :
      (SmoothForm.mpullback Prod.snd contMDiff_snd η).1 p ![u] =
        η.1 p.2 ![((Manifold.tangentSpaceProdEquiv p) u).2] := by
    rw [SmoothForm.mpullback_snd_apply]; congr 1; ext i; fin_cases i; rfl
  rw [hfst v, hfst w, hsnd₁ v, hsnd₁ w, hsnd]
  simp only [ContinuousLinearMap.mul_apply']

end ContactVolumeAndConstructions

/-! ### Musical Mappings, Almost-Poisson Bracket, and Contact Jacobi Bracket -/

section MusicalAndBrackets
variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N]

private def smoothGradForm : C^∞⟮I, N; ℝ⟯ →ₗ[ℝ] SmoothForm I N ℝ 1 where
  toFun H := mextDerivₗ I 0 (SmoothForm.ofFunction H)
  map_add' H₁ H₂ := Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
    rw [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
      mextDerivₗ_apply, mextDerivₗ_apply, mextDerivₗ_apply, SmoothForm.coe_ofFunction,
      SmoothForm.coe_ofFunction, SmoothForm.coe_ofFunction, mextDeriv_ofFunction,
      mextDeriv_ofFunction, mextDeriv_ofFunction,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply, ContMDiffMap.coe_add,
      mvfderiv_add (H₁.contMDiff.mdifferentiableAt (by simp))
        (H₂.contMDiff.mdifferentiableAt (by simp)), add_apply]
  map_smul' c H := Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
    rw [RingHom.id_apply, SmoothForm.smul_toRoughForm, Pi.smul_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, mextDerivₗ_apply, mextDerivₗ_apply,
      SmoothForm.coe_ofFunction, SmoothForm.coe_ofFunction, mextDeriv_ofFunction,
      mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply, ContMDiffMap.coe_smul,
      mvfderiv_const_smul_field, smul_apply, smul_eq_mul]

omit [FiniteDimensional ℝ E] in
private lemma smoothGradForm_apply (H : C^∞⟮I, N; ℝ⟯) :
    smoothGradForm H = mextDerivₗ I 0 (SmoothForm.ofFunction H) := by rfl

/-- Pointwise contact sharp map `♯^c_x : T^*_x N →L[ℝ] T_x N` inverse to `η.contactFlat x`. -/
def contactSharpAt {η : SmoothForm I N ℝ 1} (_hη : η.IsContactForm) (x : N) :
    (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] TangentSpace I x :=
  (η.contactFlat x).inverse

omit [FiniteDimensional ℝ E] in
theorem contactSharpAt_def {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) (x : N) :
    contactSharpAt hη x = (η.contactFlat x).inverse := by rfl

@[simp] theorem contactFlat_contactSharpAt {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (x : N) (α : TangentSpace I x →L[ℝ] ℝ) : η.contactFlat x (contactSharpAt hη x α) = α :=
  (hη.isInvertible_contactFlat x).self_apply_inverse α

@[simp] theorem contactSharpAt_contactFlat {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (x : N) (v : TangentSpace I x) : contactSharpAt hη x (η.contactFlat x v) = v :=
  (hη.isInvertible_contactFlat x).inverse_apply_self v

/-- Smooth contact sharp map `♯^c : Γ¹(N) → X(N)` inverse to `contactFlat`. -/
def contactSharp {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) :
    SmoothForm I N ℝ 1 →ₗ[ℝ] Cₛ^∞⟮I; E, TangentSpace I (M := N)⟯ :=
  hη.contactFlatEquiv.symm.toLinearMap

theorem contactSharp_def {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) :
    contactSharp hη = hη.contactFlatEquiv.symm.toLinearMap := by rfl

@[simp, grind =] theorem contactSharp_apply {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (θ : SmoothForm I N ℝ 1) (x : N) :
    contactSharp hη θ x = contactSharpAt hη x (SmoothForm.degreeOneEquiv θ x) := by
  rw [contactSharp_def, LinearEquiv.coe_coe, hη.contactFlatEquiv_symm_apply, contactSharpAt_def]

@[simp] theorem contactFlat_contactSharp {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (θ : SmoothForm I N ℝ 1) : contactFlat η (contactSharp hη θ) = θ :=
  hη.contactFlatₗ_contactFlatEquiv_symm θ

@[simp] theorem contactSharp_contactFlat {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (X : Cₛ^∞⟮I; E, TangentSpace I (M := N)⟯) : contactSharp hη (contactFlat η X) = X := by
  rw [contactSharp_def, contactFlat_def, LinearEquiv.coe_coe, ← hη.contactFlatEquiv_apply]
  exact hη.contactFlatEquiv.symm_apply_apply X

/-- `♭^c(R^η) = η` and `♯^c(η) = R^η`. -/
@[simp] theorem contactSharp_self {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) :
    contactSharp hη η = contactReebSection hη := by
  ext x; rw [contactSharp_def, LinearEquiv.coe_coe, hη.contactFlatEquiv_symm_self]; rfl

@[simp] theorem apply_contactSharpAt {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (x : N) (α : TangentSpace I x →L[ℝ] ℝ) :
    η.1 x ![contactSharpAt hη x α] = α (η.reebVectorField x) := by
  have h := congrArg (· (η.reebVectorField x)) (contactFlat_contactSharpAt hη x α)
  rw [SmoothForm.contactFlat_apply, hη.mextDeriv_reebVectorField_right, hη.apply_reebVectorField,
    zero_add, mul_one] at h
  exact h

theorem mextDeriv_contactSharpAt_left {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (x : N) (α : TangentSpace I x →L[ℝ] ℝ) (v : TangentSpace I x) :
    mextDeriv η.1 x ![contactSharpAt hη x α, v] =
      α v - α (η.reebVectorField x) * η.1 x ![v] := by
  have h := congrArg (· v) (contactFlat_contactSharpAt hη x α)
  rw [SmoothForm.contactFlat_apply, apply_contactSharpAt] at h; linarith

/-- Contact bivector field `Λ^c_x(α, β) = dη_x(♯^c_x α, ♯^c_x β)`. -/
def contactBivectorAt {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) (x : N)
    (α β : TangentSpace I x →L[ℝ] ℝ) : ℝ :=
  mextDeriv η.1 x ![contactSharpAt hη x α, contactSharpAt hη x β]

omit [FiniteDimensional ℝ E] in
theorem contactBivectorAt_def {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) (x : N)
    (α β : TangentSpace I x →L[ℝ] ℝ) :
    contactBivectorAt hη x α β =
      mextDeriv η.1 x ![contactSharpAt hη x α, contactSharpAt hη x β] := by rfl

omit [FiniteDimensional ℝ E] in
theorem contactBivectorAt_skew {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) (x : N)
    (α β : TangentSpace I x →L[ℝ] ℝ) :
    contactBivectorAt hη x α β = -contactBivectorAt hη x β α := by
  rw [contactBivectorAt_def, contactBivectorAt_def, _root_.TauCeti.mextDeriv_apply_swap]

omit [FiniteDimensional ℝ E] in
@[simp] theorem contactBivectorAt_self {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) (x : N)
    (α : TangentSpace I x →L[ℝ] ℝ) : contactBivectorAt hη x α α = 0 := by
  have h := contactBivectorAt_skew hη x α α; linarith

/-- Pointwise musical map `♯_{Λ^c, x}(α) = ♯^c_x(α) - α(R^η_x) R^η_x`. -/
def contactSharpLambdaAt {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) (x : N)
    (α : TangentSpace I x →L[ℝ] ℝ) : TangentSpace I x :=
  contactSharpAt hη x α - α (η.reebVectorField x) • η.reebVectorField x

omit [FiniteDimensional ℝ E] in
theorem contactSharpLambdaAt_def {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) (x : N)
    (α : TangentSpace I x →L[ℝ] ℝ) :
    contactSharpLambdaAt hη x α =
      contactSharpAt hη x α - α (η.reebVectorField x) • η.reebVectorField x := by rfl

/-- Smooth musical map `♯_{Λ^c}(θ) = ♯^c(θ) - ⟨θ, R^η⟩ R^η`. -/
def contactSharpLambda {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) :
    SmoothForm I N ℝ 1 →ₗ[ℝ] Cₛ^∞⟮I; E, TangentSpace I (M := N)⟯ where
  toFun θ := contactSharp hη θ - SmoothForm.evalVectorField θ (contactReebSection hη) •
    contactReebSection hη
  map_add' θ₁ θ₂ := by
    rw [map_add, SmoothForm.evalVectorField_add_left, add_smul]; abel
  map_smul' c θ := by
    rw [map_smul, SmoothForm.evalVectorField_smul_left, RingHom.id_apply, smul_assoc, smul_sub]

theorem contactSharpLambda_def {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (θ : SmoothForm I N ℝ 1) :
    contactSharpLambda hη θ = contactSharp hη θ -
      SmoothForm.evalVectorField θ (contactReebSection hη) • contactReebSection hη := by rfl

@[simp, grind =] theorem contactSharpLambda_apply {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (θ : SmoothForm I N ℝ 1) (x : N) :
    contactSharpLambda hη θ x = contactSharpLambdaAt hη x (SmoothForm.degreeOneEquiv θ x) := by
  rw [contactSharpLambda_def, ContMDiffSection.coe_sub, Pi.sub_apply,
    ContMDiffSection.smul_apply, contactSharp_apply, SmoothForm.evalVectorField_apply,
    contactReebSection_apply, contactSharpLambdaAt_def]

@[simp, grind =] theorem contactBivectorAt_eq_eval_sharpLambdaAt {η : SmoothForm I N ℝ 1}
    (hη : η.IsContactForm) (x : N) (β α : TangentSpace I x →L[ℝ] ℝ) :
    contactBivectorAt hη x β α = β (contactSharpLambdaAt hη x α) := by
  rw [contactBivectorAt_def, mextDeriv_contactSharpAt_left, apply_contactSharpAt,
    contactSharpLambdaAt_def, map_sub, map_smul, smul_eq_mul]; ring

@[simp] theorem apply_contactSharpLambdaAt {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (x : N) (α : TangentSpace I x →L[ℝ] ℝ) : η.1 x ![contactSharpLambdaAt hη x α] = 0 := by
  rw [contactSharpLambdaAt_def, ← SmoothForm.degreeOneEquiv_apply_apply_vec, map_sub, map_smul,
    SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_apply_apply_vec,
    apply_contactSharpAt, hη.apply_reebVectorField, smul_eq_mul, mul_one, sub_self]

@[simp] theorem contactSharpLambda_self {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) :
    contactSharpLambda hη η = 0 := by
  ext x; rw [contactSharpLambda_apply, contactSharpLambdaAt_def,
    SmoothForm.degreeOneEquiv_apply_apply_vec, hη.apply_reebVectorField, one_smul,
    ← contactSharp_apply, contactSharp_self, contactReebSection_apply, sub_self]; rfl

/-- Almost-Poisson bracket `{F, H}^{(APc)} = Λ^c(dF, dH)` on `C^∞⟮I, N; ℝ⟯`. -/
def contactAPBideriv {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) :
    C^∞⟮I, N; ℝ⟯ →ₗ[ℝ] C^∞⟮I, N; ℝ⟯ →ₗ[ℝ] C^∞⟮I, N; ℝ⟯ where
  toFun F :=
    { toFun := fun H ↦ vectorFieldDerivation (contactSharpLambda hη (smoothGradForm H)) F
      map_add' := fun H₁ H₂ ↦ by rw [map_add, map_add, map_add]; ext x; simp
      map_smul' := fun c H ↦ by rw [map_smul, map_smul, map_smul, RingHom.id_apply]; ext x; simp }
  map_add' F₁ F₂ := LinearMap.ext fun H ↦ by
    change vectorFieldDerivation (contactSharpLambda hη (smoothGradForm H)) (F₁ + F₂) = _
    exact map_add _ F₁ F₂
  map_smul' c F := LinearMap.ext fun H ↦
    (vectorFieldDerivation (contactSharpLambda hη (smoothGradForm H))).toLinearMap.map_smul c F

@[simp, grind =] theorem contactAPBideriv_apply {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (F H : C^∞⟮I, N; ℝ⟯) (x : N) :
    contactAPBideriv hη F H x = contactBivectorAt hη x (mvfderiv I F x) (mvfderiv I H x) := by
  have heq : contactAPBideriv hη F H =
      vectorFieldDerivation (contactSharpLambda hη (smoothGradForm H)) F := rfl
  rw [heq, ContMDiffSection.vectorFieldDerivation_apply_apply, contactSharpLambda_apply,
    smoothGradForm_apply, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction,
    contactBivectorAt_eq_eval_sharpLambdaAt]

theorem isAlternatingBiderivation_contactAPBideriv {η : SmoothForm I N ℝ 1}
    (hη : η.IsContactForm) : (contactAPBideriv hη).IsAlternatingBiderivation := by
  rw [LinearMap.isAlternatingBiderivation_iff]
  refine ⟨fun F ↦ ContMDiffMap.ext fun x ↦ by simp, fun F G H ↦ ContMDiffMap.ext fun x ↦ ?_⟩
  have hb (A : C^∞⟮I, N; ℝ⟯) :
      contactAPBideriv hη F A x =
        -(mvfderiv I A x (contactSharpLambdaAt hη x (mvfderiv I F x))) := by
    rw [contactAPBideriv_apply, contactBivectorAt_skew, contactBivectorAt_eq_eval_sharpLambdaAt]
  conv_lhs =>
    rw [hb (G * H), ContMDiffMap.coe_mul,
      mvfderiv_mul (G.contMDiff.mdifferentiableAt (by simp))
        (H.contMDiff.mdifferentiableAt (by simp)),
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  conv_rhs =>
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply,
      hb G, hb H]
  ring

/-- Contact Jacobi bracket `{F, H}^c = Λ^c(dF, dH) + F R^η(H) - H R^η(F)`. -/
def contactJacobiBracket {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) :
    C^∞⟮I, N; ℝ⟯ →ₗ[ℝ] C^∞⟮I, N; ℝ⟯ →ₗ[ℝ] C^∞⟮I, N; ℝ⟯ :=
  jacobiBracketOf (contactAPBideriv hη) (reebDeriv hη)

@[simp, grind =] theorem contactJacobiBracket_apply {η : SmoothForm I N ℝ 1}
    (hη : η.IsContactForm) (F H : C^∞⟮I, N; ℝ⟯) (x : N) :
    contactJacobiBracket hη F H x =
      contactAPBideriv hη F H x + F x * reebDeriv hη H x - H x * reebDeriv hη F x :=
  congrArg (· x) (jacobiBracketOf_apply (contactAPBideriv hη) (reebDeriv hη) F H)

/-- Identification of `contactJacobiBracket` with `TauCeti.SmoothForm.jacobiBracket`. -/
theorem contactJacobiBracket_eq_tauCeti {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (F H : C^∞⟮I, N; ℝ⟯) (x : N) :
    contactJacobiBracket hη F H x = η.jacobiBracket F H x := by
  rw [contactJacobiBracket_apply, contactAPBideriv_apply, contactBivectorAt_def,
    reebDeriv_apply, reebDeriv_apply, SmoothForm.jacobiBracket_def]
  have hX (G : C^∞⟮I, N; ℝ⟯) :
      η.contactHamiltonianVectorField G x =
        -contactSharpAt hη x (mvfderiv I G x) +
          (G x + mvfderiv I G x (η.reebVectorField x)) • η.reebVectorField x := by
    apply (hη.isInvertible_contactFlat x).injective
    rw [hη.contactFlat_contactHamiltonianVectorField, map_add, map_neg, map_smul,
      contactFlat_contactSharpAt, hη.contactFlat_apply_eq_iff.mpr
        ⟨hη.apply_reebVectorField x, hη.mextDeriv_reebVectorField_left x⟩]; abel
  have hL (v w : TangentSpace I x) (a b : ℝ) :
      mextDeriv η.1 x ![-v + a • η.reebVectorField x, -w + b • η.reebVectorField x] =
        mextDeriv η.1 x ![v, w] := by
    simp only [SmoothForm.mextDeriv_eq_bilinFormAt, map_add, map_neg, map_smul,
      LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul]
    simp only [← SmoothForm.mextDeriv_eq_bilinFormAt, hη.mextDeriv_reebVectorField_left,
      hη.mextDeriv_reebVectorField_right]; ring
  rw [hX F, hX H, hL]

/-- The contact bracket `{·, ·}^c` is a Kirillov–Lichnerowicz Jacobi bracket. -/
theorem isJacobiBracket_contactJacobiBracket {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) :
    (contactJacobiBracket hη).IsJacobiBracket := by
  rw [LinearMap.isJacobiBracket_iff_leibniz]
  have heq (A B : C^∞⟮I, N; ℝ⟯) :
      (contactJacobiBracket hη A B : N → ℝ) = η.jacobiBracket A B :=
    funext (contactJacobiBracket_eq_tauCeti hη A B)
  refine ⟨fun F ↦ ContMDiffMap.ext fun x ↦ by
      rw [contactJacobiBracket_eq_tauCeti, SmoothForm.jacobiBracket_self]; rfl,
    fun F G K ↦ ContMDiffMap.ext fun x ↦ ?_,
    fun F G K ↦ ContMDiffMap.ext fun x ↦ ?_⟩
  · simp only [ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.coe_zero, Pi.zero_apply]
    simp_rw [contactJacobiBracket_eq_tauCeti, heq]
    exact hη.jacobiBracket_jacobi (F.contMDiff.of_le (by simp)) (G.contMDiff.of_le (by simp))
      (K.contMDiff.of_le (by simp)) x
  · have h1 : contactJacobiBracket hη F (1 : C^∞⟮I, N; ℝ⟯) = -reebDeriv hη F := by
      ext y
      rw [contactJacobiBracket_apply,
        (isAlternatingBiderivation_contactAPBideriv hη).apply_one_right,
        Derivation.map_one_eq_zero, ContMDiffMap.coe_zero, Pi.zero_apply, mul_zero, add_zero,
        ContMDiffMap.coe_one, Pi.one_apply, one_mul, ContMDiffMap.coe_neg, Pi.neg_apply,
        zero_sub]
    rw [h1]
    simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, ContMDiffMap.coe_add,
      ContMDiffMap.coe_neg, Pi.sub_apply, Pi.mul_apply, Pi.add_apply, Pi.neg_apply,
      contactJacobiBracket_apply,
      (isAlternatingBiderivation_contactAPBideriv hη).leibniz_right, Derivation.leibniz,
      smul_eq_mul]; ring

/-- Schouten–Lichnerowicz compatibility of `(Λ^c, R^η)`. -/
theorem isJacobiPair_contactAPBideriv_reebDeriv {η : SmoothForm I N ℝ 1}
    (hη : η.IsContactForm) : IsJacobiPair (contactAPBideriv hη) (reebDeriv hη) :=
  (isJacobiBracket_jacobiBracketOf_iff
    (isAlternatingBiderivation_contactAPBideriv hη) (reebDeriv hη)).mp
    (isJacobiBracket_contactJacobiBracket hη)

/-- Pointwise agreement between `biderivSharpAt` of `contactAPBideriv` and
`contactSharpLambdaAt`. -/
@[simp] theorem biderivSharpAt_contactAPBideriv_eq [T2Space N] [BoundarylessManifold I N]
    {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) (x : N)
    (α : TangentSpace I x →L[ℝ] ℝ) :
    biderivSharpAt (isAlternatingBiderivation_contactAPBideriv hη) x α =
      contactSharpLambdaAt hη x α := by
  apply tangentToPointDerivation_injective x; ext (βf : C^∞⟮I, N; ℝ⟯)
  rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply]
  obtain ⟨g, -, rfl⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) x (0 : ℝ) α
  rw [biderivSharpAt_apply_pair, LinearMap.IsAlternatingBiderivation.bivectorAt_mvfderiv,
    contactAPBideriv_apply, contactBivectorAt_eq_eval_sharpLambdaAt]

/-- On any nonempty Hausdorff contact manifold, `{·, ·}^c` is not a Poisson bracket. -/
theorem not_isPoissonBracket_contactJacobiBracket [T2Space N] [Nonempty N]
    {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) :
    ¬ (contactJacobiBracket hη).IsPoissonBracket := by
  intro hP; obtain ⟨x₀⟩ := ‹Nonempty N›
  obtain ⟨f, -, hf⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) x₀ (0 : ℝ)
    (SmoothForm.degreeOneEquiv η x₀)
  have h1 := congrArg (· x₀) (hP.apply_one_left f)
  rw [ContMDiffMap.coe_zero, Pi.zero_apply, contactJacobiBracket_apply,
    (isAlternatingBiderivation_contactAPBideriv hη).apply_one_left] at h1
  simp only [ContMDiffMap.coe_zero, Pi.zero_apply, ContMDiffMap.coe_one, Pi.one_apply,
    Derivation.map_one_eq_zero, mul_zero, sub_zero, zero_add, one_mul, reebDeriv_apply, hf,
    SmoothForm.degreeOneEquiv_apply_apply_vec, hη.apply_reebVectorField] at h1
  exact one_ne_zero h1

end MusicalAndBrackets

end Papers.arxiv_2308_10336
end
