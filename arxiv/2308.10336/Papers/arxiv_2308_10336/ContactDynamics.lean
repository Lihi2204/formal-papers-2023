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

public import Papers.arxiv_2308_10336.ContactManifolds
public import TauCeti.Geometry.Contact.Contactomorphism

import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.Localized

/-! # Contact Diffeomorphisms, Dynamical Vector Fields, and Volume Laws

Formalizes the middle part of Section 3.1 of `arXiv:2308.10336`: contact diffeomorphisms
`Diff_c(N)` and quantomorphisms `Diff_q(N)`, their Lie algebras `X_c(N)` and `X_q(N)`, the three
contact dynamical vector fields (`X_H^c`, `E_H`, `ξ_H`), the Lie algebra isomorphism `Ψ`
(`contactHamLieEquiv`), and the volume Lie derivative / divergence formulas. -/

public section
noncomputable section
namespace Papers.arxiv_2308_10336
open Bundle Filter Manifold Module TauCeti VectorField
open scoped ContDiff Manifold Topology

/-! ### Contact Diffeomorphisms, Contact Vector Fields, `X_H^c`, `E_H`, `ξ_H` -/

section ContactVectorFieldsAndDynamics
variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- Contact diffeomorphism `φ^* η = -h_φ η` (`Diff_c(N)`). -/
def IsContactDiffeo (η : SmoothForm I N ℝ 1) (φ : N ≃ₘ⟮I, I⟯ N) : Prop :=
  ∃ h : C^∞⟮I, N; ℝ⟯, SmoothForm.mpullback φ φ.contMDiff η = (-h) • η

@[simp, grind =] theorem isContactDiffeo_iff (η : SmoothForm I N ℝ 1) (φ : N ≃ₘ⟮I, I⟯ N) :
    IsContactDiffeo η φ ↔ ∃ h : C^∞⟮I, N; ℝ⟯, SmoothForm.mpullback φ φ.contMDiff η = (-h) • η :=
  Iff.rfl

/-- Quantomorphism (strict contact diffeomorphism) `φ^* η = η` (`Diff_q(N)`). -/
def IsQuantomorphism (η : SmoothForm I N ℝ 1) (φ : N ≃ₘ⟮I, I⟯ N) : Prop :=
  φ.IsStrictContactomorphism η η

@[simp, grind =] theorem isQuantomorphism_iff (η : SmoothForm I N ℝ 1) (φ : N ≃ₘ⟮I, I⟯ N) :
    IsQuantomorphism η φ ↔ SmoothForm.mpullback φ φ.contMDiff η = η :=
  φ.isStrictContactomorphism_def

theorem IsQuantomorphism.isContactDiffeo {η : SmoothForm I N ℝ 1} {φ : N ≃ₘ⟮I, I⟯ N}
    (hφ : IsQuantomorphism η φ) : IsContactDiffeo η φ :=
  ⟨-1, by rw [isQuantomorphism_iff] at hφ; rw [hφ, neg_neg, one_smul]⟩

theorem isContactDiffeo_iff_isContactomorphism {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (φ : N ≃ₘ⟮I, I⟯ N) : IsContactDiffeo η φ ↔ φ.IsContactomorphism η η := by
  rw [Diffeomorph.isContactomorphism_iff_existsUnique_fun_smul hη.apply_ne_zero]
  refine ⟨fun ⟨h, hh⟩ ↦ ⟨fun x ↦ -h x, ⟨h.contMDiff.neg, fun x h0 ↦ ?_, fun x ↦ ?_⟩, ?_⟩,
    fun ⟨f, ⟨hf, _, hmul⟩, _⟩ ↦ ⟨-⟨f, hf⟩, Subtype.ext <| funext fun x ↦ ?_⟩⟩
  · have hne := (Diffeomorph.isContactForm_mpullback_iff φ η).mpr hη
    exact hne.apply_ne_zero x (by
      rw [hh, SmoothForm.coe_smul_contMDiffMap]
      change (-h x) • η.1 x = 0; simp [h0])
  · rw [hh, SmoothForm.coe_smul_contMDiffMap]; rfl
  · rintro g ⟨_, _, hg⟩; funext x
    exact smul_left_injective ℝ (hη.apply_ne_zero x)
      ((hg x).symm.trans (by rw [hh, SmoothForm.coe_smul_contMDiffMap]; rfl))
  · rw [SmoothForm.coe_smul_contMDiffMap, hmul x]
    change f x • η.1 x = (-(-(f x))) • η.1 x; rw [neg_neg]

/-- Contact vector field `L_X η = -h_X η` (`X_c(N)`). -/
def IsContactVectorField (η : SmoothForm I N ℝ 1)
    (X : Cₛ^∞⟮I; E, TangentSpace I (M := N)⟯) : Prop :=
  ∃ h : C^∞⟮I, N; ℝ⟯, SmoothForm.lieDeriv X η = (-h) • η

@[simp, grind =] theorem isContactVectorField_iff (η : SmoothForm I N ℝ 1)
    (X : Cₛ^∞⟮I; E, TangentSpace I (M := N)⟯) :
    IsContactVectorField η X ↔ ∃ h : C^∞⟮I, N; ℝ⟯, SmoothForm.lieDeriv X η = (-h) • η :=
  Iff.rfl

/-- Strict contact vector field `L_X η = 0` (`X_q(N)`). -/
def IsStrictContactVectorField (η : SmoothForm I N ℝ 1)
    (X : Cₛ^∞⟮I; E, TangentSpace I (M := N)⟯) : Prop :=
  SmoothForm.lieDeriv X η = 0

@[simp, grind =] theorem isStrictContactVectorField_iff (η : SmoothForm I N ℝ 1)
    (X : Cₛ^∞⟮I; E, TangentSpace I (M := N)⟯) :
    IsStrictContactVectorField η X ↔ SmoothForm.lieDeriv X η = 0 :=
  Iff.rfl

theorem IsStrictContactVectorField.isContactVectorField {η : SmoothForm I N ℝ 1}
    {X : Cₛ^∞⟮I; E, TangentSpace I (M := N)⟯} (hX : IsStrictContactVectorField η X) :
    IsContactVectorField η X :=
  ⟨0, by rw [(isStrictContactVectorField_iff η X).mp hX, neg_zero, zero_smul]⟩

section FiniteDimContactDynamics
variable [FiniteDimensional ℝ E]

/-- Contact vector fields form a Lie subalgebra of `NegLieBracket` of vector fields. -/
def contactVectorFieldsLieSubalgebra (η : SmoothForm I N ℝ 1) :
    LieSubalgebra ℝ (NegLieBracket (LieAlgebroid.tangent I N).Sections) where
  carrier := {X | IsContactVectorField η
    ((LieAlgebroid.tangent I N).sectionsEquiv (NegLieBracket.equiv ℝ _ X))}
  zero_mem' := ⟨0, by simp [SmoothForm.lieDeriv_zero_field]⟩
  add_mem' := fun {X Y} ⟨hX, hLX⟩ ⟨hY, hLY⟩ ↦ ⟨hX + hY, by
    simp only [map_add, SmoothForm.lieDeriv_add_field, hLX, hLY, neg_add, add_smul]⟩
  smul_mem' := fun c {X} ⟨hX, hLX⟩ ↦ ⟨c • hX, by
    change SmoothForm.lieDeriv ((LieAlgebroid.tangent I N).sectionsEquiv
      (NegLieBracket.equiv ℝ _ (c • X))) η = _
    rw [map_smul, LinearMapClass.map_smul_of_tower, SmoothForm.lieDeriv_smul_field, hLX]
    apply Subtype.ext; funext x; ext v
    rw [SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
      SmoothForm.coe_smul_contMDiffMap, SmoothForm.coe_smul_contMDiffMap]
    change c • ((-hX x) • η.1 x v) = (-(c • hX) x) • η.1 x v
    simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring⟩
  lie_mem' := fun {X Y} ⟨hX, hLX⟩ ⟨hY, hLY⟩ ↦ by
    let X' := (LieAlgebroid.tangent I N).sectionsEquiv (NegLieBracket.equiv ℝ _ X)
    let Y' := (LieAlgebroid.tangent I N).sectionsEquiv (NegLieBracket.equiv ℝ _ Y)
    refine ⟨-(vectorFieldDerivation X' hY - vectorFieldDerivation Y' hX), ?_⟩
    rw [NegLieBracket.equiv_lie, map_neg, SmoothForm.lieDeriv_neg_field,
      LieAlgebroid.sectionsEquiv_lie, ← SmoothForm.lieDeriv_lieDeriv_sub]
    change -(SmoothForm.lieDeriv X' (SmoothForm.lieDeriv Y' η) -
      SmoothForm.lieDeriv Y' (SmoothForm.lieDeriv X' η)) = _
    rw [hLX, hLY, SmoothForm.lieDeriv_smul_contMDiffMap, SmoothForm.lieDeriv_smul_contMDiffMap,
      hLX, hLY]
    apply Subtype.ext; funext x; ext v
    simp only [SmoothForm.neg_toRoughForm, SmoothForm.add_toRoughForm, sub_eq_add_neg,
      Pi.neg_apply, Pi.add_apply, ContinuousAlternatingMap.neg_apply,
      ContinuousAlternatingMap.add_apply, SmoothForm.coe_smul_contMDiffMap,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, map_neg, ContMDiffMap.coe_neg,
      ContMDiffMap.coe_add, Pi.add_apply]
    ring

/-- Strict contact vector fields `X_q(N)` form a Lie subalgebra of `NegLieBracket`. -/
def strictContactVectorFieldsLieSubalgebra (η : SmoothForm I N ℝ 1) :
    LieSubalgebra ℝ (NegLieBracket (LieAlgebroid.tangent I N).Sections) where
  carrier := {X | IsStrictContactVectorField η
    ((LieAlgebroid.tangent I N).sectionsEquiv (NegLieBracket.equiv ℝ _ X))}
  zero_mem' := by change SmoothForm.lieDeriv _ η = 0; simp [SmoothForm.lieDeriv_zero_field]
  add_mem' := fun {X Y} hX hY ↦ by
    change SmoothForm.lieDeriv _ η = 0 at hX hY
    change SmoothForm.lieDeriv _ η = 0
    rw [map_add, map_add, SmoothForm.lieDeriv_add_field, hX, hY, add_zero]
  smul_mem' := fun c {X} hX ↦ by
    change SmoothForm.lieDeriv _ η = 0 at hX
    change SmoothForm.lieDeriv _ η = 0
    rw [map_smul, LinearMapClass.map_smul_of_tower, SmoothForm.lieDeriv_smul_field, hX, smul_zero]
  lie_mem' := fun {X Y} hX hY ↦ by
    change SmoothForm.lieDeriv _ η = 0 at hX hY
    change SmoothForm.lieDeriv _ η = 0
    rw [NegLieBracket.equiv_lie, map_neg, SmoothForm.lieDeriv_neg_field,
      LieAlgebroid.sectionsEquiv_lie, ← SmoothForm.lieDeriv_lieDeriv_sub, hX, hY, map_zero,
      map_zero, sub_self, neg_zero]

@[simp] theorem mem_contactVectorFieldsLieSubalgebra (η : SmoothForm I N ℝ 1)
    (X : NegLieBracket (LieAlgebroid.tangent I N).Sections) :
    X ∈ contactVectorFieldsLieSubalgebra η ↔
      IsContactVectorField η
        ((LieAlgebroid.tangent I N).sectionsEquiv (NegLieBracket.equiv ℝ _ X)) := Iff.rfl

@[simp] theorem mem_strictContactVectorFieldsLieSubalgebra (η : SmoothForm I N ℝ 1)
    (X : NegLieBracket (LieAlgebroid.tangent I N).Sections) :
    X ∈ strictContactVectorFieldsLieSubalgebra η ↔
      IsStrictContactVectorField η
        ((LieAlgebroid.tangent I N).sectionsEquiv (NegLieBracket.equiv ℝ _ X)) := Iff.rfl

private def contactHamVFSection {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (H : C^∞⟮I, N; ℝ⟯) : Cₛ^∞⟮I; E, TangentSpace I (M := N)⟯ :=
  ⟨η.contactHamiltonianVectorField H,
    hη.contMDiff_contactHamiltonianVectorField (n := ∞) le_rfl (H.contMDiff.of_le (by simp))⟩

/-- Contact Hamiltonian vector field `X_H^c = -η.contactHamiltonianVectorField H`. -/
def contactHamVF {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) :
    C^∞⟮I, N; ℝ⟯ →ₗ[ℝ] Cₛ^∞⟮I; E, TangentSpace I (M := N)⟯ where
  toFun H := -contactHamVFSection hη H
  map_add' H₁ H₂ := by
    ext x
    change (-contactHamVFSection hη (H₁ + H₂)) x =
      (-contactHamVFSection hη H₁ + -contactHamVFSection hη H₂) x
    rw [ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.coe_neg,
      ContMDiffSection.coe_neg, ContMDiffSection.coe_neg, Pi.neg_apply, Pi.neg_apply, Pi.neg_apply]
    change -(η.contactHamiltonianVectorField (⇑(H₁ + H₂)) x) =
      -(η.contactHamiltonianVectorField (⇑H₁) x) + -(η.contactHamiltonianVectorField (⇑H₂) x)
    rw [ContMDiffMap.coe_add, SmoothForm.contactHamiltonianVectorField_add
      (H₁.contMDiff.mdifferentiableAt (by simp)) (H₂.contMDiff.mdifferentiableAt (by simp))]
    abel
  map_smul' c H := by
    ext x
    change (-contactHamVFSection hη (c • H)) x = (c • (-contactHamVFSection hη H)) x
    rw [ContMDiffSection.coe_smul, Pi.smul_apply, ContMDiffSection.coe_neg,
      ContMDiffSection.coe_neg, Pi.neg_apply, Pi.neg_apply]
    change -(η.contactHamiltonianVectorField (⇑(c • H)) x) =
      c • -(η.contactHamiltonianVectorField (⇑H) x)
    rw [ContMDiffMap.coe_smul, SmoothForm.contactHamiltonianVectorField_const_smul, smul_neg]

theorem contactHamVF_def {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) (H : C^∞⟮I, N; ℝ⟯) :
    ⇑(contactHamVF hη H) = fun x ↦ -η.contactHamiltonianVectorField H x := by
  change ⇑(-contactHamVFSection hη H) = _
  rw [ContMDiffSection.coe_neg]; rfl

@[simp, grind =] theorem contactHamVF_apply {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (H : C^∞⟮I, N; ℝ⟯) (x : N) :
    contactHamVF hη H x = -η.contactHamiltonianVectorField H x :=
  congrFun (contactHamVF_def hη H) x

theorem contactHamVF_eq_tauCeti_neg {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (H : C^∞⟮I, N; ℝ⟯) (x : N) :
    contactHamVF hη H x = η.contactHamiltonianVectorField (-H) x := by
  rw [contactHamVF_apply, SmoothForm.contactHamiltonianVectorField_neg]

theorem isContactHamiltonian_neg_contactHamVF {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (H : C^∞⟮I, N; ℝ⟯) : η.IsContactHamiltonianVectorField (-H) (contactHamVF hη H) := by
  rw [show ⇑(contactHamVF hη H) = η.contactHamiltonianVectorField (-H) from
    funext (contactHamVF_eq_tauCeti_neg hη H)]
  exact hη.isContactHamiltonianVectorField_contactHamiltonianVectorField (-H)

/-- Characteristic equation `ι_{X_H^c} η = -H`. -/
theorem apply_contactHamVF {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (H : C^∞⟮I, N; ℝ⟯) (x : N) : η.1 x ![contactHamVF hη H x] = -H x := by
  rw [contactHamVF_eq_tauCeti_neg, hη.apply_contactHamiltonianVectorField]; rfl

/-- Characteristic equation `ι_{X_H^c} dη = dH - R^η(H) η`. -/
theorem mextDeriv_contactHamVF_left {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (H : C^∞⟮I, N; ℝ⟯) (x : N) (v : TangentSpace I x) :
    mextDeriv η.1 x ![contactHamVF hη H x, v] =
      mvfderiv I H x v - reebDeriv hη H x * η.1 x ![v] := by
  rw [contactHamVF_eq_tauCeti_neg, hη.mextDeriv_contactHamiltonianVectorField_left]
  simp only [mvfderiv_neg, neg_apply, reebDeriv_apply]; ring

/-- Uniqueness characterization of `X_H^c` by `ι_X η = -H` and `ι_X dη = dH - R^η(H) η`. -/
theorem eq_contactHamVF_iff {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) (H : C^∞⟮I, N; ℝ⟯)
    {X : (x : N) → TangentSpace I x} :
    X = contactHamVF hη H ↔
      ∀ x, η.1 x ![X x] = -H x ∧
        ∀ v, mextDeriv η.1 x ![X x, v] =
          mvfderiv I H x v - reebDeriv hη H x * η.1 x ![v] := by
  rw [show ⇑(contactHamVF hη H) = η.contactHamiltonianVectorField (-H) from
      funext (contactHamVF_eq_tauCeti_neg hη H),
    ← hη.isContactHamiltonianVectorField_iff_eq, SmoothForm.isContactHamiltonianVectorField_iff]
  refine forall_congr' fun x ↦ and_congr Iff.rfl (forall_congr' fun v ↦ ?_)
  simp only [mvfderiv_neg, neg_apply, reebDeriv_apply]; constructor <;> intro h <;> linarith

theorem contactHamVF_eq_sharp {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (H : C^∞⟮I, N; ℝ⟯) :
    contactHamVF hη H =
      contactSharp hη (mextDerivₗ I 0 (SmoothForm.ofFunction H)) -
        (reebDeriv hη H + H) • contactReebSection hη := by
  ext x; apply (hη.isInvertible_contactFlat x).injective
  rw [← SmoothForm.degreeOneEquiv_contactFlatₗ, ← contactFlat_def]
  ext v
  have hlhs : (SmoothForm.degreeOneEquiv (contactFlat η (contactHamVF hη H)) x) v =
      (contactFlat η (contactHamVF hη H)).1 x ![v] :=
    SmoothForm.degreeOneEquiv_apply_apply_vec _ x v
  rw [hlhs, contactFlat_apply, mextDeriv_contactHamVF_left, apply_contactHamVF,
    ContMDiffSection.coe_sub, Pi.sub_apply, ContMDiffSection.smul_apply, map_sub, map_smul,
    sub_apply, smul_apply, smul_eq_mul, ← SmoothForm.degreeOneEquiv_contactFlatₗ,
    ← contactFlat_def, contactFlat_contactSharp, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction]
  change mvfderiv I H x v - reebDeriv hη H x * η.1 x ![v] + (-H x) * η.1 x ![v] =
    mvfderiv I H x v - (reebDeriv hη H x + H x) *
      (η.contactFlat x (contactReebSection hη x) v)
  rw [SmoothForm.contactFlat_apply, contactReebSection_apply, hη.mextDeriv_reebVectorField_left,
    hη.apply_reebVectorField]
  ring

theorem contactHamVF_eq_sharpLambda {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (H : C^∞⟮I, N; ℝ⟯) :
    contactHamVF hη H =
      contactSharpLambda hη (mextDerivₗ I 0 (SmoothForm.ofFunction H)) -
        H • contactReebSection hη := by
  ext x
  rw [contactHamVF_eq_sharp, ContMDiffSection.coe_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
    Pi.sub_apply, ContMDiffSection.smul_apply, ContMDiffSection.smul_apply,
    contactSharpLambda_apply, contactSharpLambdaAt_def, contactSharp_apply,
    SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, contactReebSection_apply]
  simp only [ContMDiffMap.coe_add, Pi.add_apply, reebDeriv_apply]; module

/-- Directional derivative along `X_H^c`: `X_H^c(F) = {F, H}^c - F R^η(H)`. -/
theorem mvfderiv_contactHamVF {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (H F : C^∞⟮I, N; ℝ⟯) (x : N) :
    mvfderiv I F x (contactHamVF hη H x) =
      contactJacobiBracket hη F H x - F x * reebDeriv hη H x := by
  rw [contactHamVF_apply, map_neg, contactJacobiBracket_eq_tauCeti,
    hη.jacobiBracket_eq_neg_mvfderiv, reebDeriv_apply]; ring

/-- Dissipation of energy along `X_H^c`: `X_H^c(H) = -R^η(H) H`. -/
theorem mvfderiv_contactHamVF_self {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (H : C^∞⟮I, N; ℝ⟯) (x : N) :
    mvfderiv I H x (contactHamVF hη H x) = -(reebDeriv hη H x * H x) := by
  rw [mvfderiv_contactHamVF, contactJacobiBracket_eq_tauCeti, SmoothForm.jacobiBracket_self,
    zero_sub, mul_comm]

/-- Lie derivative of `η` along `X_H^c`: `L_{X_H^c} η = -R^η(H) η`. -/
theorem lieDeriv_contactHamVF_eta {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (H : C^∞⟮I, N; ℝ⟯) : SmoothForm.lieDeriv (contactHamVF hη H) η = -(reebDeriv hη H) • η := by
  apply Subtype.ext; rw [SmoothForm.coe_lieDeriv, SmoothForm.coe_smul_contMDiffMap]
  rw [(isContactHamiltonian_neg_contactHamVF hη H).mlieDerivForm_eq
    ((contactHamVF hη H).contMDiff.mdifferentiable (by simp))]
  funext x; simp [reebDeriv_apply]

theorem contactHamVF_mem_isContactVectorField {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (H : C^∞⟮I, N; ℝ⟯) : IsContactVectorField η (contactHamVF hη H) :=
  ⟨reebDeriv hη H, lieDeriv_contactHamVF_eta hη H⟩

/-- Every smooth contact vector field is the contact Hamiltonian vector field of `-η(X)`. -/
theorem isContactVectorField_iff_eq_contactHamVF {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (X : Cₛ^∞⟮I; E, TangentSpace I (M := N)⟯) :
    IsContactVectorField η X ↔ X = contactHamVF hη (-SmoothForm.evalVectorField η X) := by
  refine ⟨fun ⟨h, hh⟩ ↦ ?_, fun hX ↦ hX ▸ contactHamVF_mem_isContactVectorField hη _⟩
  have hrough : mlieDerivForm (⇑X) η.1 = fun x ↦ (-h x) • η.1 x := by
    rw [← SmoothForm.coe_lieDeriv, hh, SmoothForm.coe_smul_contMDiffMap]; rfl
  have htau := hη.eq_contactHamiltonianVectorField_of_mlieDerivForm_eq_smul
    (X.contMDiff.mdifferentiable (by simp)) hrough
  have heq : -⇑(-SmoothForm.evalVectorField η X) = fun y ↦ η.1 y ![X y] := by
    ext y; rw [Pi.neg_apply, ContMDiffMap.coe_neg, Pi.neg_apply, neg_neg,
      SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec]
  ext x; rw [contactHamVF_eq_tauCeti_neg, heq]; exact congrFun htau x

/-- Lie bracket of contact Hamiltonian vector fields: `[X_F^c, X_H^c] = -X_{{F, H}^c}^c`. -/
theorem mlieBracket_contactHamVF {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (F H : C^∞⟮I, N; ℝ⟯) (x : N) :
    mlieBracket I (contactHamVF hη F) (contactHamVF hη H) x =
      -contactHamVF hη (contactJacobiBracket hη F H) x := by
  have hfn G : ⇑(contactHamVF hη G) = -η.contactHamiltonianVectorField G := contactHamVF_def hη G
  rw [hfn F, hfn H, mlieBracket_neg_left, mlieBracket_neg_right, neg_neg,
    ← hη.contactHamiltonianVectorField_jacobiBracket (F.contMDiff.of_le (by simp))
      (H.contMDiff.of_le (by simp)), contactHamVF_apply, neg_neg]
  exact congrArg (fun f ↦ η.contactHamiltonianVectorField f x)
    (funext (contactJacobiBracket_eq_tauCeti hη F H)).symm

/-- Lie algebra homomorphism `(C^∞(N), {·, ·}^c) → (X(N), -[·, ·])` sending `H` to `X_H^c`. -/
def contactHamLieHom {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) :
    JacobiLieAlgebra (isJacobiBracket_contactJacobiBracket hη) →ₗ⁅ℝ⁆
      NegLieBracket (LieAlgebroid.tangent I N).Sections where
  toFun H := (NegLieBracket.equiv ℝ _).symm ((LieAlgebroid.tangent I N).sectionsEquiv.symm
    (contactHamVF hη (JacobiLieAlgebra.equiv _ H)))
  map_add' _ _ := by apply (NegLieBracket.equiv ℝ _).injective; simp
  map_smul' r H := by
    apply (NegLieBracket.equiv ℝ _).injective
    simp only [RingHom.id_apply, LinearEquiv.map_smul, LinearEquiv.apply_symm_apply,
      LinearMap.map_smul]
    apply (LieAlgebroid.tangent I N).sectionsEquiv.injective
    rw [LinearEquiv.apply_symm_apply, LinearMapClass.map_smul_of_tower,
      LinearEquiv.apply_symm_apply]
  map_lie' {F H} := by
    apply (NegLieBracket.equiv ℝ _).injective
    simp only [NegLieBracket.equiv_lie, LinearEquiv.apply_symm_apply, JacobiLieAlgebra.equiv_lie]
    apply (LieAlgebroid.tangent I N).sectionsEquiv.injective; ext x
    simp only [map_neg, ContMDiffSection.coe_neg, Pi.neg_apply, LinearEquiv.apply_symm_apply,
      LieAlgebroid.sectionsEquiv_lie, LieAlgebroid.tangent_bracket_apply, mlieBracket_contactHamVF,
      neg_neg]

@[simp, grind =] theorem contactHamLieHom_apply {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (H : JacobiLieAlgebra (isJacobiBracket_contactJacobiBracket hη)) (x : N) :
    (LieAlgebroid.tangent I N).sectionsEquiv
        (NegLieBracket.equiv ℝ _ (contactHamLieHom hη H)) x =
      contactHamVF hη (JacobiLieAlgebra.equiv _ H) x := by
  change (LieAlgebroid.tangent I N).sectionsEquiv
    ((NegLieBracket.equiv ℝ _) ((NegLieBracket.equiv ℝ _).symm _)) x = _
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Lie subalgebra `X_{c-ham}(N)` of contact Hamiltonian vector fields inside `NegLieBracket`. -/
def contactHamLieSubalgebra {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) :
    LieSubalgebra ℝ (NegLieBracket (LieAlgebroid.tangent I N).Sections) :=
  (contactHamLieHom hη).range

theorem contactHamLieSubalgebra_eq_contactVectorFields {η : SmoothForm I N ℝ 1}
    (hη : η.IsContactForm) :
    contactHamLieSubalgebra hη = contactVectorFieldsLieSubalgebra η := by
  ext X; refine ⟨?_, fun hX ↦ ?_⟩
  · rintro ⟨H, rfl⟩
    change IsContactVectorField η _
    have heq : (LieAlgebroid.tangent I N).sectionsEquiv
        (NegLieBracket.equiv ℝ _ (contactHamLieHom hη H)) =
        contactHamVF hη (JacobiLieAlgebra.equiv _ H) :=
      ContMDiffSection.ext (contactHamLieHom_apply hη H)
    change IsContactVectorField η
      ((LieAlgebroid.tangent I N).sectionsEquiv (NegLieBracket.equiv ℝ _ (contactHamLieHom hη H)))
    rw [heq]; exact contactHamVF_mem_isContactVectorField hη _
  · let X' := (LieAlgebroid.tangent I N).sectionsEquiv (NegLieBracket.equiv ℝ _ X)
    refine ⟨(JacobiLieAlgebra.equiv _).symm (-SmoothForm.evalVectorField η X'), ?_⟩
    apply (NegLieBracket.equiv ℝ _).injective
    apply (LieAlgebroid.tangent I N).sectionsEquiv.injective; ext x
    have h1 := contactHamLieHom_apply hη
      ((JacobiLieAlgebra.equiv _).symm (-SmoothForm.evalVectorField η X')) x
    rw [LinearEquiv.apply_symm_apply] at h1
    change (LieAlgebroid.tangent I N).sectionsEquiv
      (NegLieBracket.equiv ℝ _ (contactHamLieHom hη _)) x = X' x
    rw [h1]; exact congrArg (· x) ((isContactVectorField_iff_eq_contactHamVF hη X').mp hX).symm

/-- Lie algebra isomorphism `Ψ : (C^∞(N), {·, ·}^c) ≃ₗ⁅ℝ⁆ (X_{c-ham}(N), -[·, ·])`. -/
def contactHamLieEquiv {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) :
    JacobiLieAlgebra (isJacobiBracket_contactJacobiBracket hη) ≃ₗ⁅ℝ⁆
      contactHamLieSubalgebra hη :=
  LieEquiv.ofBijective (contactHamLieHom hη).rangeRestrict
    ⟨fun H₁ H₂ h ↦ by
      apply (JacobiLieAlgebra.equiv _).injective; ext x
      have hx := congrArg (fun Y : contactHamLieSubalgebra hη ↦ SmoothForm.evalVectorField η
        ((LieAlgebroid.tangent I N).sectionsEquiv (NegLieBracket.equiv ℝ _ (Y : _))) x) h
      change SmoothForm.evalVectorField η ((LieAlgebroid.tangent I N).sectionsEquiv
          (NegLieBracket.equiv ℝ _ (contactHamLieHom hη H₁))) x =
        SmoothForm.evalVectorField η ((LieAlgebroid.tangent I N).sectionsEquiv
          (NegLieBracket.equiv ℝ _ (contactHamLieHom hη H₂))) x at hx
      rw [SmoothForm.evalVectorField_apply, SmoothForm.evalVectorField_apply,
        SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_apply_apply_vec,
        contactHamLieHom_apply, contactHamLieHom_apply, apply_contactHamVF,
        apply_contactHamVF] at hx
      exact neg_inj.mp hx,
    fun ⟨_, H, rfl⟩ ↦ ⟨H, rfl⟩⟩

@[simp, grind =] theorem contactHamLieEquiv_apply {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (H : JacobiLieAlgebra (isJacobiBracket_contactJacobiBracket hη)) (x : N) :
    (LieAlgebroid.tangent I N).sectionsEquiv
        (NegLieBracket.equiv ℝ _ ((contactHamLieEquiv hη H : _))) x =
      contactHamVF hη (JacobiLieAlgebra.equiv _ H) x :=
  contactHamLieHom_apply hη H x

/-- Contact energy (evolution) vector field `E_H = ♯_{Λ^c}(dH) = ♯^c(dH) - R^η(H) R^η`. -/
def contactEnergyVF {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) :
    C^∞⟮I, N; ℝ⟯ →ₗ[ℝ] Cₛ^∞⟮I; E, TangentSpace I (M := N)⟯ where
  toFun H := contactSharpLambda hη (mextDerivₗ I 0 (SmoothForm.ofFunction H))
  map_add' H₁ H₂ := by
    have hof : SmoothForm.ofFunction (H₁ + H₂) =
        SmoothForm.ofFunction H₁ + SmoothForm.ofFunction H₂ := by
      apply Subtype.ext; funext x; ext v; simp [SmoothForm.coe_ofFunction]
    rw [hof, map_add, map_add]
  map_smul' c H := by
    have hof : SmoothForm.ofFunction (c • H) = c • SmoothForm.ofFunction H := by
      apply Subtype.ext; funext x; ext v; simp [SmoothForm.coe_ofFunction]
    rw [hof, map_smul, map_smul, RingHom.id_apply]

theorem contactEnergyVF_def {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) (H : C^∞⟮I, N; ℝ⟯) :
    contactEnergyVF hη H =
      contactSharpLambda hη (mextDerivₗ I 0 (SmoothForm.ofFunction H)) := by rfl

@[simp, grind =] theorem contactEnergyVF_apply {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (H : C^∞⟮I, N; ℝ⟯) (x : N) :
    contactEnergyVF hη H x =
      contactSharpAt hη x (mvfderiv I H x) - reebDeriv hη H x • η.reebVectorField x := by
  rw [contactEnergyVF_def, contactSharpLambda_apply, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction,
    contactSharpLambdaAt_def, reebDeriv_apply]

theorem contactEnergyVF_eq_contactHamVF_add {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (H : C^∞⟮I, N; ℝ⟯) :
    contactEnergyVF hη H = contactHamVF hη H + H • contactReebSection hη := by
  rw [contactHamVF_eq_sharpLambda, contactEnergyVF_def, sub_add_cancel]

theorem apply_contactEnergyVF {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (H : C^∞⟮I, N; ℝ⟯) (x : N) : η.1 x ![contactEnergyVF hη H x] = 0 := by
  rw [contactEnergyVF_def, contactSharpLambda_apply, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction,
    apply_contactSharpLambdaAt]

theorem mextDeriv_contactEnergyVF_left {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (H : C^∞⟮I, N; ℝ⟯) (x : N) (v : TangentSpace I x) :
    mextDeriv η.1 x ![contactEnergyVF hη H x, v] =
      mvfderiv I H x v - reebDeriv hη H x * η.1 x ![v] := by
  have hcf := SmoothForm.contactFlat_apply η x (contactEnergyVF hη H x) v
  rw [apply_contactEnergyVF, zero_mul, add_zero] at hcf
  rw [← hcf, contactEnergyVF_apply, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
    SmoothForm.contactFlat_apply, SmoothForm.contactFlat_apply,
    hη.mextDeriv_reebVectorField_left, hη.apply_reebVectorField, zero_add, one_mul,
    mextDeriv_contactSharpAt_left, apply_contactSharpAt]
  ring

theorem eq_contactEnergyVF_iff {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) (H : C^∞⟮I, N; ℝ⟯)
    {X : (x : N) → TangentSpace I x} :
    X = contactEnergyVF hη H ↔
      ∀ x, η.1 x ![X x] = 0 ∧
        ∀ v, mextDeriv η.1 x ![X x, v] =
          mvfderiv I H x v - reebDeriv hη H x * η.1 x ![v] := by
  refine ⟨fun h x ↦ h ▸ ⟨apply_contactEnergyVF hη H x, mextDeriv_contactEnergyVF_left hη H x⟩,
    fun h ↦ funext fun x ↦ (hη.isInvertible_contactFlat x).injective <| by
      ext v; rw [SmoothForm.contactFlat_apply, SmoothForm.contactFlat_apply, (h x).1, (h x).2 v,
        apply_contactEnergyVF, mextDeriv_contactEnergyVF_left]⟩

/-- Energy conservation along `E_H`: `E_H(H) = 0`. -/
theorem mvfderiv_contactEnergyVF_self {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (H : C^∞⟮I, N; ℝ⟯) (x : N) : mvfderiv I H x (contactEnergyVF hη H x) = 0 := by
  rw [contactEnergyVF_def, contactSharpLambda_apply, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction,
    ← contactBivectorAt_eq_eval_sharpLambdaAt, contactBivectorAt_self]

theorem mvfderiv_contactEnergyVF {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (H F : C^∞⟮I, N; ℝ⟯) (x : N) :
    mvfderiv I F x (contactEnergyVF hη H x) = contactAPBideriv hη F H x := by
  rw [contactAPBideriv_apply, contactBivectorAt_eq_eval_sharpLambdaAt, contactEnergyVF_def,
    contactSharpLambda_apply, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction]

theorem contactEnergyVF_energy_conserved {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (H : C^∞⟮I, N; ℝ⟯) {γ : ℝ → N} (hγ : IsMIntegralCurve γ (contactEnergyVF hη H))
    (t₀ t : ℝ) : H (γ t) = H (γ t₀) :=
  (hγ.isMIntegralCurveOn Set.univ).apply_eq_of_mvfderiv_apply_eq_zero isPreconnected_univ
    (fun u _ ↦ H.contMDiff.mdifferentiableAt (by simp))
    (fun u _ ↦ mvfderiv_contactEnergyVF_self hη H (γ u)) (Set.mem_univ t₀) (Set.mem_univ t)

/-- Lie derivative of `η` along `E_H`: `L_{E_H} η = dH - R^η(H) η`. -/
theorem lieDeriv_contactEnergyVF_eta {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (H : C^∞⟮I, N; ℝ⟯) :
    SmoothForm.lieDeriv (contactEnergyVF hη H) η =
      mextDerivₗ I 0 (SmoothForm.ofFunction H) - (reebDeriv hη H) • η := by
  have hint : η.interior (contactEnergyVF hη H) = 0 := Subtype.ext <| funext fun x ↦ by
    ext v
    have hv : Matrix.vecCons (contactEnergyVF hη H x) v = ![contactEnergyVF hη H x] := by
      ext i; fin_cases i; rfl
    rw [SmoothForm.interior_apply, hv, apply_contactEnergyVF]; rfl
  rw [SmoothForm.lieDeriv_eq_interior_mextDeriv_add, hint, map_zero, add_zero]
  apply Subtype.ext; funext x; ext v
  have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  rw [hv, sub_eq_add_neg, SmoothForm.add_toRoughForm, SmoothForm.neg_toRoughForm,
    SmoothForm.interior_apply, mextDerivₗ_apply, Pi.add_apply, Pi.neg_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply,
    SmoothForm.coe_smul_contMDiffMap]
  dsimp only
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, mextDerivₗ_apply,
    SmoothForm.coe_ofFunction, mextDeriv_ofFunction,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  have hm : Matrix.vecCons (contactEnergyVF hη H x) ![v 0] = ![contactEnergyVF hη H x, v 0] := by
    ext i; fin_cases i <;> rfl
  rw [hm, mextDeriv_contactEnergyVF_left]
  change mvfderiv I H x (v 0) - reebDeriv hη H x * η.1 x ![v 0] =
    mvfderiv I H x (v 0) + -((reebDeriv hη H x) * η.1 x ![v 0])
  ring

/-- Strict contact Hamiltonian vector field `ξ_H = ♯^c(dH) - H R^η`. -/
def strictContactHamVF {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) :
    C^∞⟮I, N; ℝ⟯ →ₗ[ℝ] Cₛ^∞⟮I; E, TangentSpace I (M := N)⟯ where
  toFun H :=
    contactSharp hη (mextDerivₗ I 0 (SmoothForm.ofFunction H)) - H • contactReebSection hη
  map_add' H₁ H₂ := by
    have hof : SmoothForm.ofFunction (H₁ + H₂) =
        SmoothForm.ofFunction H₁ + SmoothForm.ofFunction H₂ := by
      apply Subtype.ext; funext x; ext v; simp [SmoothForm.coe_ofFunction]
    rw [hof, map_add, map_add, add_smul]; abel
  map_smul' c H := by
    have hof : SmoothForm.ofFunction (c • H) = c • SmoothForm.ofFunction H := by
      apply Subtype.ext; funext x; ext v; simp [SmoothForm.coe_ofFunction]
    rw [hof, map_smul, map_smul, RingHom.id_apply, smul_assoc, smul_sub]

theorem strictContactHamVF_def {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (H : C^∞⟮I, N; ℝ⟯) :
    strictContactHamVF hη H =
      contactSharp hη (mextDerivₗ I 0 (SmoothForm.ofFunction H)) - H • contactReebSection hη := by
  rfl

@[simp, grind =] theorem strictContactHamVF_apply {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (H : C^∞⟮I, N; ℝ⟯) (x : N) :
    strictContactHamVF hη H x =
      contactSharpAt hη x (mvfderiv I H x) - H x • η.reebVectorField x := by
  rw [strictContactHamVF_def, ContMDiffSection.coe_sub, Pi.sub_apply,
    ContMDiffSection.smul_apply, contactSharp_apply,
    SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, contactReebSection_apply]

theorem strictContactHamVF_eq_contactHamVF_add {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (H : C^∞⟮I, N; ℝ⟯) :
    strictContactHamVF hη H = contactHamVF hη H + reebDeriv hη H • contactReebSection hη := by
  rw [contactHamVF_eq_sharp]; ext x
  simp only [strictContactHamVF_def, ContMDiffSection.coe_add, ContMDiffSection.coe_sub,
    Pi.add_apply, Pi.sub_apply, ContMDiffSection.smul_apply, add_smul]
  abel

theorem contactHamVF_mem_strictContact_iff {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (H : C^∞⟮I, N; ℝ⟯) :
    IsStrictContactVectorField η (contactHamVF hη H) ↔ reebDeriv hη H = 0 := by
  rw [isStrictContactVectorField_iff, lieDeriv_contactHamVF_eta]
  refine ⟨fun h ↦ ContMDiffMap.ext fun x ↦ ?_, fun h ↦ by rw [h, neg_zero, zero_smul]⟩
  have hx := congrArg (fun φ : SmoothForm I N ℝ 1 ↦ φ.1 x ![η.reebVectorField x]) h
  rw [SmoothForm.coe_smul_contMDiffMap] at hx
  dsimp only at hx
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, hη.apply_reebVectorField, mul_one,
    ContMDiffMap.coe_neg, Pi.neg_apply] at hx
  change -reebDeriv hη H x = 0 at hx
  simpa using neg_eq_zero.mp hx

theorem contactHamVF_eq_strictContactHamVF {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    {H : C^∞⟮I, N; ℝ⟯} (hH : reebDeriv hη H = 0) :
    contactHamVF hη H = strictContactHamVF hη H := by
  rw [strictContactHamVF_eq_contactHamVF_add, hH, zero_smul, add_zero]

theorem isStrictContactVectorField_iff_eq_strictContactHamVF {η : SmoothForm I N ℝ 1}
    (hη : η.IsContactForm) (X : Cₛ^∞⟮I; E, TangentSpace I (M := N)⟯) :
    IsStrictContactVectorField η X ↔
      ∃ H : C^∞⟮I, N; ℝ⟯, reebDeriv hη H = 0 ∧ X = strictContactHamVF hη H := by
  refine ⟨fun hX ↦ ?_, fun ⟨H, hH, hXH⟩ ↦ ?_⟩
  · have hXc := (isContactVectorField_iff_eq_contactHamVF hη X).mp hX.isContactVectorField
    have hR := (contactHamVF_mem_strictContact_iff hη (-SmoothForm.evalVectorField η X)).mp
      (hXc ▸ hX)
    exact ⟨_, hR, hXc.trans (contactHamVF_eq_strictContactHamVF hη hR)⟩
  · rw [hXH, ← contactHamVF_eq_strictContactHamVF hη hH, contactHamVF_mem_strictContact_iff]
    exact hH

theorem apply_strictContactHamVF {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    {H : C^∞⟮I, N; ℝ⟯} (hH : reebDeriv hη H = 0) (x : N) :
    η.1 x ![strictContactHamVF hη H x] = -H x := by
  rw [← contactHamVF_eq_strictContactHamVF hη hH, apply_contactHamVF]

theorem mextDeriv_strictContactHamVF_left {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    {H : C^∞⟮I, N; ℝ⟯} (hH : reebDeriv hη H = 0) (x : N) (v : TangentSpace I x) :
    mextDeriv η.1 x ![strictContactHamVF hη H x, v] = mvfderiv I H x v := by
  have hx := congrArg (· x) hH
  rw [reebDeriv_apply, ContMDiffMap.coe_zero, Pi.zero_apply] at hx
  rw [← contactHamVF_eq_strictContactHamVF hη hH, mextDeriv_contactHamVF_left, reebDeriv_apply,
    hx, zero_mul, sub_zero]

theorem mvfderiv_strictContactHamVF_self {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    {H : C^∞⟮I, N; ℝ⟯} (hH : reebDeriv hη H = 0) (x : N) :
    mvfderiv I H x (strictContactHamVF hη H x) = 0 := by
  have hx := congrArg (· x) hH
  rw [reebDeriv_apply, ContMDiffMap.coe_zero, Pi.zero_apply] at hx
  rw [← contactHamVF_eq_strictContactHamVF hη hH, mvfderiv_contactHamVF_self, reebDeriv_apply,
    hx, zero_mul, neg_zero]

theorem reebDeriv_contactJacobiBracket_eq_zero {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    {F H : C^∞⟮I, N; ℝ⟯} (hF : reebDeriv hη F = 0) (hH : reebDeriv hη H = 0) :
    reebDeriv hη (contactJacobiBracket hη F H) = 0 := by
  ext x; rw [reebDeriv_apply]
  have heq : (contactJacobiBracket hη F H : N → ℝ) = η.jacobiBracket F H :=
    funext (contactJacobiBracket_eq_tauCeti hη F H)
  rw [heq, hη.mvfderiv_jacobiBracket_reebVectorField (F.contMDiff.of_le (by simp))
    (H.contMDiff.of_le (by simp)) x]
  have hRf : (fun y ↦ mvfderiv I F y (η.reebVectorField y)) = fun _ ↦ 0 := funext fun y ↦ by
    have hy := congrArg (· y) hF
    simpa [reebDeriv_apply] using hy
  have hRh : (fun y ↦ mvfderiv I H y (η.reebVectorField y)) = fun _ ↦ 0 := funext fun y ↦ by
    have hy := congrArg (· y) hH
    simpa [reebDeriv_apply] using hy
  rw [hRf, hRh, mvfderiv_const]; simp

theorem mlieBracket_strictContactHamVF {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    {F H : C^∞⟮I, N; ℝ⟯} (hF : reebDeriv hη F = 0) (hH : reebDeriv hη H = 0) (x : N) :
    mlieBracket I (strictContactHamVF hη F) (strictContactHamVF hη H) x =
      -strictContactHamVF hη (contactJacobiBracket hη F H) x := by
  rw [← contactHamVF_eq_strictContactHamVF hη hF, ← contactHamVF_eq_strictContactHamVF hη hH,
    ← contactHamVF_eq_strictContactHamVF hη (reebDeriv_contactJacobiBracket_eq_zero hη hF hH),
    mlieBracket_contactHamVF]

section BoundarylessAndHausdorff
variable [T2Space N] [BoundarylessManifold I N]

/-- Identification `contactHamVF hη H = paperJacobiHamVF (isJacobiBracket_...) H`. -/
theorem contactHamVF_eq_paperJacobiHamVF {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (H : C^∞⟮I, N; ℝ⟯) :
    contactHamVF hη H = paperJacobiHamVF (isJacobiBracket_contactJacobiBracket hη) H := by
  ext x; apply tangentToPointDerivation_injective x; ext (F : C^∞⟮I, N; ℝ⟯)
  rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply, mvfderiv_contactHamVF,
    mvfderiv_paperJacobiHamVF]
  have hr : (isJacobiBracket_contactJacobiBracket hη).reebDerivation H = reebDeriv hη H := by
    rw [← neg_inj,
      ← (isJacobiBracket_contactJacobiBracket hη).apply_one_right_eq_neg_reebDerivation]
    ext y
    rw [contactJacobiBracket_apply,
      (isAlternatingBiderivation_contactAPBideriv hη).apply_one_right,
      Derivation.map_one_eq_zero, ContMDiffMap.coe_zero, Pi.zero_apply, mul_zero, add_zero,
      ContMDiffMap.coe_one, Pi.one_apply, one_mul, ContMDiffMap.coe_neg, Pi.neg_apply, zero_sub]
  rw [hr]

/-- Identification `contactEnergyVF hη H = almostPoissonHamVF (...) H`. -/
theorem contactEnergyVF_eq_almostPoissonHamVF {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (H : C^∞⟮I, N; ℝ⟯) :
    contactEnergyVF hη H =
      almostPoissonHamVF (isAlternatingBiderivation_contactAPBideriv hη) H := by
  ext x; apply tangentToPointDerivation_injective x; ext (F : C^∞⟮I, N; ℝ⟯)
  rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply, mvfderiv_contactEnergyVF,
    mvfderiv_almostPoissonHamVF]

end BoundarylessAndHausdorff

section ContactVolumeDivergence
variable [T2Space N] [I.Boundaryless]

/-- Volume Lie derivative `L_{X_H^c} Ω_{η, n} = -(n + 1) R^η(H) Ω_{η, n}`. -/
theorem lieDeriv_contactHamVF_contactVolumeForm {η : SmoothForm I N ℝ 1}
    (hη : η.IsContactForm) (H : C^∞⟮I, N; ℝ⟯) (n : ℕ) :
    SmoothForm.lieDeriv (contactHamVF hη H) (η.contactVolumeForm n) =
      -(((n + 1 : ℝ)) • reebDeriv hη H) • η.contactVolumeForm n := by
  apply Subtype.ext; rw [SmoothForm.coe_lieDeriv, SmoothForm.coe_smul_contMDiffMap]
  rw [(isContactHamiltonian_neg_contactHamVF hη H).mlieDerivForm_contactVolumeForm hη
    ((-H).contMDiff.of_le (by simp)) n]
  funext x; simp only [Pi.neg_apply, mvfderiv_neg, neg_apply, Pi.smul_apply, smul_eq_mul,
    reebDeriv_apply, ContMDiffMap.coe_neg, ContMDiffMap.coe_smul]; congr 1; ring

/-- Divergence of `X_H^c`: `div(X_H^c) = -(n + 1) R^η(H)`. -/
@[simp] theorem div_contactHamVF {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    {n : ℕ} (hn : finrank ℝ E = 2 * n + 1) (H : C^∞⟮I, N; ℝ⟯) :
    (contactSignedVolume η n).div (hn.trans (Nat.add_comm _ _))
        (contactSignedVolume_apply_ne_zero hη hn) (contactHamVF hη H) =
      -((n + 1 : ℝ) • reebDeriv hη H) := by
  rw [div_contactSignedVolume_eq hη hn]
  exact SmoothForm.div_eq_of_lieDeriv_eq _ _ _ _ (lieDeriv_contactHamVF_contactVolumeForm hη H n)

/-- Divergence of `E_H`: `div(E_H) = -n R^η(H)`. -/
@[simp] theorem div_contactEnergyVF {η : SmoothForm I N ℝ 1}
    (hη : η.IsContactForm) {n : ℕ} (hn : finrank ℝ E = 2 * n + 1) (H : C^∞⟮I, N; ℝ⟯) :
    (contactSignedVolume η n).div (hn.trans (Nat.add_comm _ _))
        (contactSignedVolume_apply_ne_zero hη hn) (contactEnergyVF hη H) =
      -((n : ℝ) • reebDeriv hη H) := by
  rw [contactEnergyVF_eq_contactHamVF_add, SmoothForm.div_add, div_contactHamVF hη hn,
    SmoothForm.div_smul_contMDiffMap, div_contactReebSection hη hn, mul_zero, zero_add]
  ext x; simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_neg, ContMDiffMap.coe_smul,
    Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  change -((n + 1 : ℝ) * reebDeriv hη H x) + vectorFieldDerivation (contactReebSection hη) H x =
    -(n * reebDeriv hη H x)
  rw [← reebDeriv_def]; ring

/-- Volume Lie derivative `L_{E_H} Ω_{η, n} = -n R^η(H) Ω_{η, n}`. -/
theorem lieDeriv_contactEnergyVF_contactVolumeForm {η : SmoothForm I N ℝ 1}
    (hη : η.IsContactForm) {n : ℕ} (hn : finrank ℝ E = 2 * n + 1) (H : C^∞⟮I, N; ℝ⟯) :
    SmoothForm.lieDeriv (contactEnergyVF hη H) (η.contactVolumeForm n) =
      -((n : ℝ) • reebDeriv hη H) • η.contactVolumeForm n := by
  have h := SmoothForm.lieDeriv_eq_div_smul (contactSignedVolume η n)
    (hn.trans (Nat.add_comm _ _)) (contactSignedVolume_apply_ne_zero hη hn) (contactEnergyVF hη H)
  rw [div_contactEnergyVF hη hn] at h
  apply Subtype.ext; funext x
  have hx := congrArg (fun φ : SmoothForm I N ℝ (1 + 2 * n) ↦ φ.1 x) h
  rw [SmoothForm.coe_lieDeriv, contactSignedVolume_def, SmoothForm.smul_toRoughForm,
    TauCeti.mlieDerivForm_smul, Pi.smul_apply, SmoothForm.coe_smul_contMDiffMap] at hx
  dsimp only at hx
  rw [SmoothForm.smul_toRoughForm, Pi.smul_apply, ← SmoothForm.coe_lieDeriv, smul_comm] at hx
  have hne : ((-1 : ℝ) ^ (n * (n - 1) / 2)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hx' := congrArg ((((-1 : ℝ) ^ (n * (n - 1) / 2))⁻¹) • ·) hx
  rw [inv_smul_smul₀ hne, inv_smul_smul₀ hne] at hx'
  rw [SmoothForm.coe_smul_contMDiffMap]
  exact hx'

/-- Divergence of `ξ_H` vanishes when `R^η(H) = 0`. -/
theorem div_strictContactHamVF {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    {n : ℕ} (hn : finrank ℝ E = 2 * n + 1) {H : C^∞⟮I, N; ℝ⟯} (hH : reebDeriv hη H = 0) :
    (contactSignedVolume η n).div (hn.trans (Nat.add_comm _ _))
        (contactSignedVolume_apply_ne_zero hη hn) (strictContactHamVF hη H) = 0 := by
  rw [← contactHamVF_eq_strictContactHamVF hη hH, div_contactHamVF hη hn, hH, smul_zero, neg_zero]

end ContactVolumeDivergence
end FiniteDimContactDynamics
end ContactVectorFieldsAndDynamics

end Papers.arxiv_2308_10336
end
