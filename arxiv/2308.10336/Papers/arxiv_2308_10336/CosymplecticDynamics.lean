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

public import Papers.arxiv_2308_10336.CosymplecticPoisson

import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Geometry.Manifold.MFDeriv.Constancy

/-! # Cosymplectic Dynamics: Weakly Cosymplectic Maps, `X_H^{cs}`, `grad H`, `E_H`, and Table 1

Formalizes Section 2.3 and Table 1 of `arXiv:2308.10336`: weakly cosymplectic diffeomorphisms
`Diff_{cs}`, weakly cosymplectic vector fields `X_{cs}`, the three dynamical vector fields
(`X_H^{cs}`, `grad H`, `E_H`), Lie algebra homomorphism `\bar{\Phi}`, divergence and volume
formulas, Darboux coordinate ODEs, non-conservation witnesses for `grad H`, and Table 1. -/

public section
noncomputable section

namespace Papers.arxiv_2308_10336

open Bundle Filter Manifold Module TauCeti VectorField CosymplecticGeometry
open scoped ContDiff Manifold Topology

section CosymplecticDynamicsSection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} (S : CosymplecticStructure I M n)

/-- Weakly cosymplectic diffeomorphism (`\eqref{Diff-cos}`): `φ^* τ = τ` and
`φ^* Ω = Ω - dh ∧ τ` for some `h : C^∞⟮I, M; ℝ⟯`. -/
def IsWeaklyCosymplecticDiffeo (φ : M ≃ₘ⟮I, I⟯ M) : Prop :=
  SmoothForm.mpullback φ φ.contMDiff S.oneForm = S.oneForm ∧
    ∃ h : C^∞⟮I, M; ℝ⟯,
      SmoothForm.mpullback φ φ.contMDiff S.twoForm =
        S.twoForm - (mextDerivₗ I 0 (SmoothForm.ofFunction h)).wedge S.oneForm

@[simp, grind =] theorem isWeaklyCosymplecticDiffeo_iff (φ : M ≃ₘ⟮I, I⟯ M) :
    IsWeaklyCosymplecticDiffeo S φ ↔
      SmoothForm.mpullback φ φ.contMDiff S.oneForm = S.oneForm ∧
        ∃ h : C^∞⟮I, M; ℝ⟯,
          SmoothForm.mpullback φ φ.contMDiff S.twoForm =
            S.twoForm - (mextDerivₗ I 0 (SmoothForm.ofFunction h)).wedge S.oneForm := Iff.rfl

theorem isWeaklyCosymplecticDiffeo_refl :
    IsWeaklyCosymplecticDiffeo S (Diffeomorph.refl I M ∞) := by
  refine ⟨?_, 0, ?_⟩
  · change SmoothForm.mpullback id contMDiff_id S.oneForm = S.oneForm
    rw [SmoothForm.mpullback_id, LinearMap.id_apply]
  · change SmoothForm.mpullback id contMDiff_id S.twoForm = _
    rw [SmoothForm.mpullback_id, LinearMap.id_apply, ofFunction_zero, map_zero,
      LinearMap.map_zero₂, sub_zero]

private lemma mpullback_d_ofFunction {f : M → M} (hf : ContMDiff I I ∞ f) (h : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.mpullback f hf (mextDerivₗ I 0 (SmoothForm.ofFunction h)) =
      mextDerivₗ I 0 (SmoothForm.ofFunction (h.comp ⟨f, hf⟩)) := by
  rw [← SmoothForm.mextDerivₗ_mpullback]
  congr 1; apply Subtype.ext; funext x; ext u
  rw [SmoothForm.coe_mpullback, TauCeti.mpullback_apply, SmoothForm.coe_ofFunction,
    SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply, RoughForm.ofFunction_apply]
  rfl

theorem IsWeaklyCosymplecticDiffeo.trans {φ ψ : M ≃ₘ⟮I, I⟯ M}
    (hφ : IsWeaklyCosymplecticDiffeo S φ) (hψ : IsWeaklyCosymplecticDiffeo S ψ) :
    IsWeaklyCosymplecticDiffeo S (φ.trans ψ) := by
  rcases hφ with ⟨hτφ, h₁, hΩφ⟩; rcases hψ with ⟨hτψ, h₂, hΩψ⟩
  refine ⟨?_, h₁ + h₂.comp ⟨φ, φ.contMDiff⟩, ?_⟩
  · change SmoothForm.mpullback (ψ ∘ φ) (ψ.contMDiff.comp φ.contMDiff) S.oneForm = S.oneForm
    rw [← SmoothForm.mpullback_mpullback (I' := I) (M' := M) φ ψ φ.contMDiff ψ.contMDiff,
      hτψ, hτφ]
  · change SmoothForm.mpullback (ψ ∘ φ) (ψ.contMDiff.comp φ.contMDiff) S.twoForm = _
    rw [← SmoothForm.mpullback_mpullback (I' := I) (M' := M) φ ψ φ.contMDiff ψ.contMDiff,
      hΩψ, map_sub, SmoothForm.mpullback_wedge (k := 1) (l := 1),
      mpullback_d_ofFunction, hτφ, hΩφ, ofFunction_add, map_add, map_add, LinearMap.add_apply]
    abel

theorem IsWeaklyCosymplecticDiffeo.symm {φ : M ≃ₘ⟮I, I⟯ M}
    (hφ : IsWeaklyCosymplecticDiffeo S φ) :
    IsWeaklyCosymplecticDiffeo S φ.symm := by
  rcases hφ with ⟨hτ, h, hΩ⟩
  refine ⟨SmoothForm.mpullback_symm_eq_of_mpullback_eq hτ,
    -(h.comp ⟨φ.symm, φ.symm.contMDiff⟩), ?_⟩
  have hinv := (SmoothForm.mpullback_symm_eq_of_mpullback_eq hΩ).symm
  rw [map_sub, SmoothForm.mpullback_wedge (k := 1) (l := 1), mpullback_d_ofFunction,
    SmoothForm.mpullback_symm_eq_of_mpullback_eq hτ] at hinv
  rw [ofFunction_neg, map_neg, map_neg, LinearMap.neg_apply, sub_neg_eq_add]
  exact eq_add_of_sub_eq hinv.symm

/-- Weakly cosymplectic vector field (`\eqref{alg-cos}`): `L_X τ = 0` and
`L_X Ω = -dh ∧ τ` for some `h : C^∞⟮I, M; ℝ⟯`. -/
def IsWeaklyCosymplecticVF (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : Prop :=
  SmoothForm.lieDeriv X S.oneForm = 0 ∧
    ∃ h : C^∞⟮I, M; ℝ⟯,
      SmoothForm.lieDeriv X S.twoForm = -(mextDerivₗ I 0 (SmoothForm.ofFunction h)).wedge S.oneForm

@[simp, grind =] theorem isWeaklyCosymplecticVF_iff
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    IsWeaklyCosymplecticVF S X ↔ SmoothForm.lieDeriv X S.oneForm = 0 ∧
      ∃ h : C^∞⟮I, M; ℝ⟯, SmoothForm.lieDeriv X S.twoForm =
        -(mextDerivₗ I 0 (SmoothForm.ofFunction h)).wedge S.oneForm := Iff.rfl

theorem isWeaklyCosymplecticVF_zero : IsWeaklyCosymplecticVF S 0 := by
  refine ⟨SmoothForm.lieDeriv_zero_field S.oneForm, 0, ?_⟩
  rw [SmoothForm.lieDeriv_zero_field, ofFunction_zero, map_zero, LinearMap.map_zero₂, neg_zero]

theorem IsWeaklyCosymplecticVF.add {X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hX : IsWeaklyCosymplecticVF S X) (hY : IsWeaklyCosymplecticVF S Y) :
    IsWeaklyCosymplecticVF S (X + Y) := by
  rcases hX with ⟨hXτ, h₁, hXΩ⟩; rcases hY with ⟨hYτ, h₂, hYΩ⟩
  refine ⟨by rw [SmoothForm.lieDeriv_add_field, hXτ, hYτ, add_zero], h₁ + h₂, ?_⟩
  rw [SmoothForm.lieDeriv_add_field, hXΩ, hYΩ, ofFunction_add, map_add, map_add,
    LinearMap.add_apply, neg_add]

theorem IsWeaklyCosymplecticVF.neg {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hX : IsWeaklyCosymplecticVF S X) : IsWeaklyCosymplecticVF S (-X) := by
  rcases hX with ⟨hXτ, h, hXΩ⟩
  refine ⟨by rw [SmoothForm.lieDeriv_neg_field, hXτ, neg_zero], -h, ?_⟩
  rw [SmoothForm.lieDeriv_neg_field, hXΩ, ofFunction_neg, map_neg, map_neg, LinearMap.neg_apply]

theorem IsWeaklyCosymplecticVF.smul (c : ℝ) {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hX : IsWeaklyCosymplecticVF S X) : IsWeaklyCosymplecticVF S (c • X) := by
  rcases hX with ⟨hXτ, h, hXΩ⟩
  refine ⟨by rw [SmoothForm.lieDeriv_smul_field, hXτ, smul_zero], c • h, ?_⟩
  rw [SmoothForm.lieDeriv_smul_field, hXΩ, ofFunction_smul, map_smul, LinearMap.map_smul₂,
    smul_neg]

theorem IsWeaklyCosymplecticVF.mlieBracket [FiniteDimensional ℝ E]
    {X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hX : IsWeaklyCosymplecticVF S X) (hY : IsWeaklyCosymplecticVF S Y) :
    IsWeaklyCosymplecticVF S ((LieAlgebroid.tangent I M).bracket X Y) := by
  rcases hX with ⟨hXτ, h₁, hXΩ⟩; rcases hY with ⟨hYτ, h₂, hYΩ⟩
  refine ⟨?_, vectorFieldDerivation X h₂ - vectorFieldDerivation Y h₁, ?_⟩
  · rw [← SmoothForm.lieDeriv_lieDeriv_sub, hXτ, hYτ, map_zero, map_zero, sub_self]
  · rw [← SmoothForm.lieDeriv_lieDeriv_sub, hYΩ, hXΩ, map_neg, map_neg,
      SmoothForm.lieDeriv_wedge (p := 1) (q := 1), SmoothForm.lieDeriv_wedge (p := 1) (q := 1),
      hXτ, hYτ, map_zero, map_zero, add_zero, add_zero, ← SmoothForm.mextDerivₗ_lieDeriv,
      ← SmoothForm.mextDerivₗ_lieDeriv, SmoothForm.lieDeriv_zero_eq_interior_mextDeriv,
      SmoothForm.lieDeriv_zero_eq_interior_mextDeriv]
    have hder (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (f : C^∞⟮I, M; ℝ⟯) :
        (mextDerivₗ I 0 (SmoothForm.ofFunction f)).interior Z =
          SmoothForm.ofFunction (vectorFieldDerivation Z f) := by
      apply Subtype.ext; funext x; ext u
      rw [SmoothForm.interior_apply, SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply,
        mextDerivₗ_apply, SmoothForm.coe_ofFunction, mextDeriv_ofFunction,
        ContinuousAlternatingMap.ofSubsingleton_apply_apply,
        ContMDiffSection.vectorFieldDerivation_apply_apply]; rfl
    rw [hder X h₂, hder Y h₁, show SmoothForm.ofFunction (vectorFieldDerivation X h₂ -
        vectorFieldDerivation Y h₁) = SmoothForm.ofFunction (vectorFieldDerivation X h₂) -
        SmoothForm.ofFunction (vectorFieldDerivation Y h₁) from by
      rw [sub_eq_add_neg, ofFunction_add, ofFunction_neg, sub_eq_add_neg],
      map_sub, map_sub, LinearMap.sub_apply]
    abel

/-- Lie subalgebra `X_{cs}(M)` of weakly cosymplectic vector fields inside
`NegLieBracket (LieAlgebroid.tangent I M).Sections`. -/
def weaklyCosymplecticLieSubalgebra [FiniteDimensional ℝ E] :
    LieSubalgebra ℝ (NegLieBracket (LieAlgebroid.tangent I M).Sections) where
  carrier := {X | IsWeaklyCosymplecticVF S
    ((LieAlgebroid.tangent I M).sectionsEquiv (NegLieBracket.equiv ℝ _ X))}
  zero_mem' := by
    change IsWeaklyCosymplecticVF S _
    rw [map_zero, map_zero]
    exact isWeaklyCosymplecticVF_zero S
  add_mem' {X Y} hX hY := by
    change IsWeaklyCosymplecticVF S _ at hX hY ⊢
    rw [map_add, map_add]; exact hX.add S hY
  smul_mem' c {X} hX := by
    change IsWeaklyCosymplecticVF S _ at hX ⊢
    rw [map_smul, LinearMapClass.map_smul_of_tower]; exact hX.smul S c
  lie_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq, NegLieBracket.equiv_lie, map_neg,
      LieAlgebroid.sectionsEquiv_lie]
    exact (hX.mlieBracket S hY).neg

private lemma lieDeriv_wedgePow_of_tau_wedge_eq_zero {k : ℕ}
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hτ : S.oneForm.wedge (SmoothForm.lieDeriv X S.twoForm) = 0) :
    S.oneForm.wedge (SmoothForm.lieDeriv X (SmoothForm.wedgePow S.twoForm k)) = 0 := by
  induction k with
  | zero =>
    have hm : SmoothForm.lieDeriv X (SmoothForm.wedgePow S.twoForm 0) = 0 := by
      rw [SmoothForm.lieDeriv_zero_eq_interior_mextDeriv]
      have h0 : SmoothForm.wedgePow S.twoForm 0 = SmoothForm.ofFunction (1 : C^∞⟮I, M; ℝ⟯) :=
        Subtype.ext <| funext fun _ ↦ by
          ext _; simp [SmoothForm.wedgePow_apply, ContinuousAlternatingMap.wedgePow_zero_apply]
      rw [h0, mextDerivₗ_ofFunction_one, SmoothForm.interior_zero]
    rw [hm, map_zero]
  | succ k ih =>
    rw [SmoothForm.wedgePow_succ, SmoothForm.lieDeriv_wedge, map_add]
    have h1 : S.oneForm.wedge ((SmoothForm.lieDeriv X (SmoothForm.wedgePow S.twoForm k)).wedge
        S.twoForm) = 0 := by
      apply Subtype.ext; funext x; ext v
      have hv : (v ∘ Fin.cast (Nat.add_assoc 1 (2 * k) 2).symm) ∘
          Fin.cast (Nat.add_assoc 1 (2 * k) 2) = v := by ext i; simp
      have hass := (SmoothForm.wedge_assoc_apply S.oneForm
        (SmoothForm.lieDeriv X (SmoothForm.wedgePow S.twoForm k)) S.twoForm x
        (v ∘ Fin.cast (Nat.add_assoc 1 (2 * k) 2).symm)).symm
      rw [ih, LinearMap.map_zero₂, hv] at hass
      exact hass.trans rfl
    have h2 : S.oneForm.wedge ((SmoothForm.wedgePow S.twoForm k).wedge
        (SmoothForm.lieDeriv X S.twoForm)) = 0 := by
      apply Subtype.ext; funext x; ext v
      have h1w : S.oneForm.wedge (SmoothForm.wedgePow S.twoForm k) =
          SmoothForm.castDegree (Nat.add_comm (2 * k) 1)
            ((SmoothForm.wedgePow S.twoForm k).wedge S.oneForm) := by
        apply Subtype.ext; funext y; ext w
        rw [SmoothForm.wedge_comm, Even.neg_one_pow ⟨k, by ring⟩, one_smul,
          SmoothForm.castDegree_apply_eval]
      have hv : (v ∘ Fin.cast (Nat.add_assoc 1 (2 * k) 2).symm) ∘
          Fin.cast (Nat.add_assoc 1 (2 * k) 2) = v := by ext i; simp
      have hass1 := (SmoothForm.wedge_assoc_apply S.oneForm (SmoothForm.wedgePow S.twoForm k)
        (SmoothForm.lieDeriv X S.twoForm) x
        (v ∘ Fin.cast (Nat.add_assoc 1 (2 * k) 2).symm)).symm
      rw [h1w, wedge_castDegree_left, SmoothForm.castDegree_apply_eval,
        SmoothForm.wedge_assoc_apply, hτ, map_zero, hv] at hass1
      exact hass1.trans rfl
    rw [h1, h2, add_zero]

section ThreeVectorFields

variable [FiniteDimensional ℝ E] (hn : Module.finrank ℝ E = 2 * n + 1)

private lemma interior_twoForm_smul_reeb (f : C^∞⟮I, M; ℝ⟯) :
    SmoothTwoForm.interiorₗ S.twoForm (f • S.reeb hn) = 0 := by
  ext x v; rw [SmoothTwoForm.coe_interiorₗ, RoughForm.interior_apply, ContMDiffSection.smul_apply]
  have hf := congrArg (fun α : SmoothForm I M ℝ 1 ↦ α.1 x v) (twoForm_interiorₗ_reeb S hn)
  rw [SmoothTwoForm.coe_interiorₗ, RoughForm.interior_apply] at hf
  have hv : Matrix.vecCons (f x • S.reeb hn x) v =
      Function.update (Matrix.vecCons (S.reeb hn x) v) 0 (f x • S.reeb hn x) := by
    ext i; cases i using Fin.cases with | zero => rfl | succ j => rfl
  have hv0 : Function.update (Matrix.vecCons (S.reeb hn x) v) 0 (S.reeb hn x) =
      Matrix.vecCons (S.reeb hn x) v := by
    ext i; cases i using Fin.cases with | zero => rfl | succ j => rfl
  rw [hv, (S.twoForm.1 x).map_update_smul, hv0, hf]; simp

/-- Characterization of `X_H^{cs}` (`\eqref{Poisson-bra-coi-1}`–`\eqref{Cos-X-H}`). -/
theorem twoForm_interiorₗ_hamiltonianVectorField (H : C^∞⟮I, M; ℝ⟯) :
    SmoothTwoForm.interiorₗ S.twoForm (S.hamiltonianVectorField hn H) =
      mextDerivₗ I 0 (SmoothForm.ofFunction H) -
        vectorFieldDerivation (S.reeb hn) H • S.oneForm := by
  apply SmoothForm.degreeOneEquiv.injective; ext x w
  rw [SmoothTwoForm.degreeOneEquiv_interiorₗ, SmoothTwoForm.flat_apply,
    SmoothBundleForm.eval₂_apply, S.hamiltonianVectorField_apply hn,
    S.twoForm_hamiltonianVectorFieldAt hn H x w, map_sub,
    SmoothForm.degreeOneEquiv_smul_contMDiffMap, ContMDiffSection.coe_sub, Pi.sub_apply,
    sub_apply, ContMDiffSection.smul_apply, smul_apply,
    SmoothForm.degreeOneEquiv_mextDeriv_ofFunction,
    ContMDiffSection.vectorFieldDerivation_apply_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
    smul_eq_mul, S.reeb_apply hn]

@[simp] theorem evalVectorField_oneForm_hamiltonianVectorField (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.evalVectorField S.oneForm (S.hamiltonianVectorField hn H) = 0 :=
  ContMDiffMap.ext fun x ↦ by
    rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
      S.hamiltonianVectorField_apply hn, S.oneForm_hamiltonianVectorFieldAt hn H x,
      ContMDiffMap.coe_zero, Pi.zero_apply]

@[simp] theorem oneForm_interior_hamiltonianVectorField (H : C^∞⟮I, M; ℝ⟯) :
    S.oneForm.interior (S.hamiltonianVectorField hn H) = 0 := by
  apply Subtype.ext; funext x; ext u
  rw [oneForm_interior_apply_zero, evalVectorField_oneForm_hamiltonianVectorField,
    ContMDiffMap.coe_zero, Pi.zero_apply]; rfl

theorem eq_hamiltonianVectorField_iff (H : C^∞⟮I, M; ℝ⟯)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    X = S.hamiltonianVectorField hn H ↔
      SmoothTwoForm.interiorₗ S.twoForm X =
        mextDerivₗ I 0 (SmoothForm.ofFunction H) -
          vectorFieldDerivation (S.reeb hn) H • S.oneForm ∧
      SmoothForm.evalVectorField S.oneForm X = 0 := by
  constructor
  · rintro rfl
    exact ⟨twoForm_interiorₗ_hamiltonianVectorField S hn H,
      evalVectorField_oneForm_hamiltonianVectorField S hn H⟩
  · rintro ⟨hΩ, hτ⟩; ext x; apply S.injective_flatAt hn x; ext w
    rw [S.flatAt_apply, S.hamiltonianVectorField_apply hn, S.flatAt_apply,
      S.twoForm_hamiltonianVectorFieldAt hn H x w, S.oneForm_hamiltonianVectorFieldAt hn H x]
    have hx := congrArg (· x) hτ
    rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
      ContMDiffMap.coe_zero, Pi.zero_apply] at hx
    have hΩx := congrArg (fun α ↦ SmoothForm.degreeOneEquiv α x w) hΩ
    rw [SmoothTwoForm.degreeOneEquiv_interiorₗ, SmoothTwoForm.flat_apply,
      SmoothBundleForm.eval₂_apply, map_sub, SmoothForm.degreeOneEquiv_smul_contMDiffMap,
      ContMDiffSection.coe_sub, Pi.sub_apply, sub_apply,
      ContMDiffSection.smul_apply, smul_apply, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction,
      ContMDiffSection.vectorFieldDerivation_apply_apply,
      SmoothForm.degreeOneEquiv_apply_apply_vec, smul_eq_mul, S.reeb_apply hn] at hΩx
    rw [hΩx, hx, zero_mul, add_zero]

@[simp] theorem lieDeriv_hamiltonianVectorField_oneForm (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.lieDeriv (S.hamiltonianVectorField hn H) S.oneForm = 0 := by
  rw [SmoothForm.lieDeriv_eq_mextDeriv_interior_of_isClosed _ S.closed_oneForm,
    oneForm_interior_hamiltonianVectorField, map_zero]

theorem lieDeriv_hamiltonianVectorField_twoForm (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.lieDeriv (S.hamiltonianVectorField hn H) S.twoForm =
      -(mextDerivₗ I 0 (SmoothForm.ofFunction
        (vectorFieldDerivation (S.reeb hn) H))).wedge S.oneForm := by
  have hm0 : (mextDerivₗ I 1) ((mextDerivₗ I 0) (SmoothForm.ofFunction H)) = 0 :=
    LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 0) (SmoothForm.ofFunction H)
  rw [SmoothForm.lieDeriv_eq_mextDeriv_interior_of_isClosed _ S.closed_twoForm,
    twoForm_interior_eq_interiorₗ, twoForm_interiorₗ_hamiltonianVectorField, map_sub,
    hm0, zero_sub, mextDerivₗ_smul_oneForm _ S.closed_oneForm]

theorem isWeaklyCosymplecticVF_hamiltonianVectorField (H : C^∞⟮I, M; ℝ⟯) :
    IsWeaklyCosymplecticVF S (S.hamiltonianVectorField hn H) :=
  ⟨lieDeriv_hamiltonianVectorField_oneForm S hn H,
    vectorFieldDerivation (S.reeb hn) H,
    lieDeriv_hamiltonianVectorField_twoForm S hn H⟩

@[simp] theorem lieDeriv_hamiltonianVectorField_cosymplecticSignedVolume (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.lieDeriv (S.hamiltonianVectorField hn H) (cosymplecticSignedVolume S) = 0 := by
  rw [cosymplecticSignedVolume_eq_smul_wedge_wedgePow, map_smul, SmoothForm.lieDeriv_wedge,
    lieDeriv_hamiltonianVectorField_oneForm, LinearMap.map_zero₂, zero_add]
  have h0 := lieDeriv_wedgePow_of_tau_wedge_eq_zero S (S.hamiltonianVectorField hn H) (k := n)
    (by rw [lieDeriv_hamiltonianVectorField_twoForm, map_neg, wedge_oneForm_wedge_self, neg_zero])
  rw [h0, smul_zero]

@[simp] theorem div_hamiltonianVectorField (H : C^∞⟮I, M; ℝ⟯) :
    (cosymplecticVolumeTopForm S).div hn (cosymplecticVolumeTopForm_apply_ne_zero S hn)
      (S.hamiltonianVectorField hn H) = 0 := by
  refine SmoothForm.div_eq_of_lieDeriv_eq _ _ _ _ ?_
  rw [cosymplecticVolumeTopForm_def, SmoothForm.lieDeriv_castDegree,
    lieDeriv_hamiltonianVectorField_cosymplecticSignedVolume, map_zero, zero_smul]

@[simp] theorem vectorFieldDerivation_hamiltonianVectorField_self (H : C^∞⟮I, M; ℝ⟯) :
    vectorFieldDerivation (S.hamiltonianVectorField hn H) H = 0 := by
  rw [← cosymplecticPoissonBracket_eq_vectorFieldDerivation,
    (isPoissonBracket_cosymplecticPoissonBracket S hn).apply_self]

theorem hamiltonianVectorField_energy_conserved (H : C^∞⟮I, M; ℝ⟯) {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ (S.hamiltonianVectorField hn H)) (t₀ t : ℝ) :
    H (γ t) = H (γ t₀) :=
  (hγ.isMIntegralCurveOn Set.univ).apply_eq_of_mvfderiv_apply_eq_zero isPreconnected_univ
    (fun u _ ↦ H.contMDiff.mdifferentiableAt (by simp))
    (fun u _ ↦ by
      have h0 := congrArg (· (γ u)) (vectorFieldDerivation_hamiltonianVectorField_self S hn H)
      rw [ContMDiffSection.vectorFieldDerivation_apply_apply, ContMDiffMap.coe_zero,
        Pi.zero_apply] at h0
      exact h0)
    (Set.mem_univ t₀) (Set.mem_univ t)

/-- Lie bracket identity `\eqref{eksi}`: `[X_F^{cs}, X_H^{cs}] = -X_{{F, H}^{cs}}^{cs}`. -/
theorem mlieBracket_hamiltonianVectorField (F H : C^∞⟮I, M; ℝ⟯) (x : M) :
    mlieBracket I (S.hamiltonianVectorField hn F) (S.hamiltonianVectorField hn H) x =
      -S.hamiltonianVectorField hn (cosymplecticPoissonBracket S hn F H) x := by
  let X := S.hamiltonianVectorField hn F
  let Y := S.hamiltonianVectorField hn H
  let Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := (LieAlgebroid.tangent I M).bracket X Y
  have hZτ : S.oneForm.interior Z = 0 := by
    have hi := SmoothForm.lieDeriv_interior X Y S.oneForm
    rw [oneForm_interior_hamiltonianVectorField, lieDeriv_hamiltonianVectorField_oneForm,
      map_zero, SmoothForm.interior_zero, add_zero] at hi
    exact hi.symm
  have hZΩ_eq : SmoothTwoForm.interiorₗ S.twoForm Z =
      -mextDerivₗ I 0 (SmoothForm.ofFunction (cosymplecticPoissonBracket S hn F H)) +
        (vectorFieldDerivation Y (vectorFieldDerivation (S.reeb hn) F) -
          vectorFieldDerivation X (vectorFieldDerivation (S.reeb hn) H)) • S.oneForm := by
    have hi := SmoothForm.lieDeriv_interior X Y S.twoForm
    change SmoothTwoForm.interiorₗ S.twoForm Z = _
    rw [← twoForm_interior_eq_interiorₗ, eq_sub_iff_add_eq.mpr hi.symm,
      twoForm_interior_eq_interiorₗ, twoForm_interiorₗ_hamiltonianVectorField, map_sub,
      ← SmoothForm.mextDerivₗ_lieDeriv, SmoothForm.lieDeriv_zero_eq_interior_mextDeriv,
      SmoothForm.lieDeriv_smul_contMDiffMap, lieDeriv_hamiltonianVectorField_oneForm, smul_zero,
      zero_add (_ • S.oneForm)]
    have hXF : (mextDerivₗ I 0 (SmoothForm.ofFunction H)).interior X =
        SmoothForm.ofFunction (-cosymplecticPoissonBracket S hn F H) := by
      apply Subtype.ext; funext y; ext u
      rw [SmoothForm.interior_apply, SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply,
        mextDerivₗ_apply, SmoothForm.coe_ofFunction, mextDeriv_ofFunction,
        ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_zero,
        ContMDiffMap.coe_neg, Pi.neg_apply,
        ← cosymplecticPoissonBracket_eq_mvfderiv_hamiltonianVectorField S hn H F y]
      exact congrArg (· y) ((isPoissonBracket_cosymplecticPoissonBracket S hn).skew H F)
    rw [hXF, ofFunction_neg, map_neg, lieDeriv_hamiltonianVectorField_twoForm,
      SmoothForm.interior_neg, interior_wedge_oneForm,
      SmoothForm.evalVectorField_mextDeriv_ofFunction,
      evalVectorField_oneForm_hamiltonianVectorField, zero_smul, sub_zero]
    module
  have hReeb_coeff : vectorFieldDerivation Y (vectorFieldDerivation (S.reeb hn) F) -
      vectorFieldDerivation X (vectorFieldDerivation (S.reeb hn) H) =
      vectorFieldDerivation (S.reeb hn) (cosymplecticPoissonBracket S hn F H) := by
    apply ContMDiffMap.ext; intro y
    have hy := congrArg (fun α : SmoothForm I M ℝ 1 ↦
      SmoothForm.degreeOneEquiv α y (S.reebAt y)) hZΩ_eq
    rw [SmoothTwoForm.degreeOneEquiv_interiorₗ, SmoothTwoForm.flat_apply,
      SmoothBundleForm.eval₂_apply, S.twoForm_reebAt_right hn y, map_add, map_neg,
      SmoothForm.degreeOneEquiv_smul_contMDiffMap, ContMDiffSection.coe_add, Pi.add_apply,
      add_apply, ContMDiffSection.coe_neg, Pi.neg_apply,
      neg_apply, ContMDiffSection.smul_apply, smul_apply,
      SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, SmoothForm.degreeOneEquiv_apply_apply_vec,
      smul_eq_mul, S.oneForm_reebAt hn y, mul_one, ← S.reeb_apply hn,
      ← ContMDiffSection.vectorFieldDerivation_apply_apply] at hy
    linarith
  have hfin : Z = -S.hamiltonianVectorField hn (cosymplecticPoissonBracket S hn F H) := by
    have hneg : -Z = S.hamiltonianVectorField hn (cosymplecticPoissonBracket S hn F H) := by
      rw [eq_hamiltonianVectorField_iff]
      refine ⟨?_, ?_⟩
      · rw [map_neg, hZΩ_eq, hReeb_coeff]; abel
      · rw [SmoothForm.evalVectorField_neg_right, neg_eq_zero]; apply ContMDiffMap.ext; intro y
        have hy := congrArg (fun α : SmoothForm I M ℝ 0 ↦ α.1 y 0) hZτ
        rw [oneForm_interior_apply_zero] at hy; exact hy
    exact neg_eq_iff_eq_neg.mp hneg
  rw [← LieAlgebroid.tangent_bracket_apply]
  exact congrArg (fun V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ ↦ V x) hfin

/-- Lie algebra homomorphism `\bar{\Phi}` (`\eqref{Psi}`): `(C^∞(M), {·,·}^{cs}) →
(X_{cs}(M), -[·,·])` sending `H` to `X_H^{cs}`. -/
def cosympHamLieHom :
    (isPoissonBracket_cosymplecticPoissonBracket S hn).PoissonLieAlgebra →ₗ⁅ℝ⁆
      weaklyCosymplecticLieSubalgebra S where
  toFun H :=
    ⟨(NegLieBracket.equiv ℝ _).symm
      ((LieAlgebroid.tangent I M).sectionsEquiv.symm
        (S.hamiltonianVectorField hn
          ((isPoissonBracket_cosymplecticPoissonBracket S hn).poissonLieAlgebraEquiv H))),
     by
       change IsWeaklyCosymplecticVF S _
       rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
       exact isWeaklyCosymplecticVF_hamiltonianVectorField S hn _⟩
  map_add' H₁ H₂ := by
    apply Subtype.ext; apply (NegLieBracket.equiv ℝ _).injective
    have hcoe (a b : weaklyCosymplecticLieSubalgebra S) :
        ((a + b : weaklyCosymplecticLieSubalgebra S) :
          NegLieBracket (LieAlgebroid.tangent I M).Sections) = (a : _) + (b : _) := rfl
    rw [LinearEquiv.apply_symm_apply]
    conv_rhs => rw [hcoe, map_add, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    apply (LieAlgebroid.tangent I M).sectionsEquiv.injective
    rw [LinearEquiv.apply_symm_apply]
    conv_rhs => rw [map_add, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    rw [map_add, eq_comm, eq_hamiltonianVectorField_iff]
    refine ⟨?_, ?_⟩
    · rw [map_add, twoForm_interiorₗ_hamiltonianVectorField,
        twoForm_interiorₗ_hamiltonianVectorField, ofFunction_add, map_add, map_add, add_smul]
      abel
    · rw [SmoothForm.evalVectorField_add_right, evalVectorField_oneForm_hamiltonianVectorField,
        evalVectorField_oneForm_hamiltonianVectorField, add_zero]
  map_smul' r H := by
    apply Subtype.ext; apply (NegLieBracket.equiv ℝ _).injective
    rw [SetLike.val_smul, RingHom.id_apply, LinearEquiv.apply_symm_apply]
    conv_rhs => rw [map_smul, LinearEquiv.apply_symm_apply]
    apply (LieAlgebroid.tangent I M).sectionsEquiv.injective
    rw [LinearEquiv.apply_symm_apply]
    conv_rhs => rw [LinearMapClass.map_smul_of_tower, LinearEquiv.apply_symm_apply]
    rw [LinearEquiv.map_smul, eq_comm, eq_hamiltonianVectorField_iff]
    refine ⟨?_, ?_⟩
    · have hds : vectorFieldDerivation (S.reeb hn)
          (r • (isPoissonBracket_cosymplecticPoissonBracket S hn).poissonLieAlgebraEquiv H) =
          r • vectorFieldDerivation (S.reeb hn)
            ((isPoissonBracket_cosymplecticPoissonBracket S hn).poissonLieAlgebraEquiv H) :=
        (vectorFieldDerivation (S.reeb hn)).toLinearMap.map_smul r _
      rw [map_smul, twoForm_interiorₗ_hamiltonianVectorField, ofFunction_smul, map_smul, hds,
        smul_sub]
      congr 1; apply Subtype.ext; funext x; ext v
      simp [SmoothForm.coe_smul_contMDiffMap]
    · rw [SmoothForm.evalVectorField_smul_right, evalVectorField_oneForm_hamiltonianVectorField,
        smul_zero]
  map_lie' {F H} := by
    apply Subtype.ext; apply (NegLieBracket.equiv ℝ _).injective
    simp only [LieSubalgebra.coe_bracket, NegLieBracket.equiv_lie, LinearEquiv.apply_symm_apply]
    apply (LieAlgebroid.tangent I M).sectionsEquiv.injective; ext x
    simp only [map_neg, ContMDiffSection.coe_neg, Pi.neg_apply, LinearEquiv.apply_symm_apply,
      LieAlgebroid.sectionsEquiv_lie, LieAlgebroid.tangent_bracket_apply,
      LinearMap.IsPoissonBracket.poissonLieAlgebraEquiv_lie, mlieBracket_hamiltonianVectorField,
      neg_neg]

/-- Lie subalgebra of cosymplectic Hamiltonian vector fields `X_H^{cs}` in `X_{cs}(M)`. -/
def cosympHamLieSubalgebra :
    LieSubalgebra ℝ (weaklyCosymplecticLieSubalgebra S) :=
  (cosympHamLieHom S hn).range

/-! #### Gradient and Evolution Vector Fields (`main.tex:451-535`) -/

theorem grad_eq_hamiltonianVectorField_add (H : C^∞⟮I, M; ℝ⟯) :
    S.grad hn H = S.hamiltonianVectorField hn H +
      vectorFieldDerivation (S.reeb hn) H • S.reeb hn := by
  ext x
  rw [ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.smul_apply, S.grad_apply hn,
    S.hamiltonianVectorField_apply hn, ContMDiffSection.vectorFieldDerivation_apply_apply,
    S.reeb_apply hn, gradAt_eq_sharpAt S hn,
    hamiltonianVectorFieldAt_eq_cosympSharpLambdaAt S hn, cosympSharpLambdaAt_apply]
  abel

theorem twoForm_interiorₗ_grad (H : C^∞⟮I, M; ℝ⟯) :
    SmoothTwoForm.interiorₗ S.twoForm (S.grad hn H) =
      mextDerivₗ I 0 (SmoothForm.ofFunction H) -
        vectorFieldDerivation (S.reeb hn) H • S.oneForm := by
  rw [grad_eq_hamiltonianVectorField_add, map_add, interior_twoForm_smul_reeb, add_zero,
    twoForm_interiorₗ_hamiltonianVectorField]

@[simp] theorem evalVectorField_oneForm_grad (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.evalVectorField S.oneForm (S.grad hn H) =
      vectorFieldDerivation (S.reeb hn) H := by
  rw [grad_eq_hamiltonianVectorField_add, SmoothForm.evalVectorField_add_right,
    evalVectorField_oneForm_hamiltonianVectorField, zero_add,
    SmoothForm.evalVectorField_smul_contMDiffMap_right, evalVectorField_oneForm_reeb, mul_one]

theorem lieDeriv_grad_twoForm (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.lieDeriv (S.grad hn H) S.twoForm =
      -(mextDerivₗ I 0 (SmoothForm.ofFunction
        (vectorFieldDerivation (S.reeb hn) H))).wedge S.oneForm := by
  rw [grad_eq_hamiltonianVectorField_add, SmoothForm.lieDeriv_add_field,
    lieDeriv_hamiltonianVectorField_twoForm]
  have hsr : SmoothForm.lieDeriv (vectorFieldDerivation (S.reeb hn) H • S.reeb hn)
      S.twoForm = 0 := by
    rw [SmoothForm.lieDeriv_eq_mextDeriv_interior_of_isClosed _ S.closed_twoForm,
      twoForm_interior_eq_interiorₗ, interior_twoForm_smul_reeb, map_zero]
  rw [hsr, add_zero]

theorem lieDeriv_grad_oneForm (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.lieDeriv (S.grad hn H) S.oneForm =
      mextDerivₗ I 0 (SmoothForm.ofFunction (vectorFieldDerivation (S.reeb hn) H)) := by
  rw [SmoothForm.lieDeriv_eq_mextDeriv_interior_of_isClosed _ S.closed_oneForm]
  congr 1; apply Subtype.ext; funext x; ext u
  rw [oneForm_interior_apply_zero, evalVectorField_oneForm_grad, SmoothForm.coe_ofFunction,
    RoughForm.ofFunction_apply]

@[simp] theorem div_grad (H : C^∞⟮I, M; ℝ⟯) :
    (cosymplecticVolumeTopForm S).div hn (cosymplecticVolumeTopForm_apply_ne_zero S hn)
      (S.grad hn H) =
      vectorFieldDerivation (S.reeb hn) (vectorFieldDerivation (S.reeb hn) H) := by
  rw [grad_eq_hamiltonianVectorField_add, SmoothForm.div_add, div_hamiltonianVectorField,
    SmoothForm.div_smul_contMDiffMap, div_reeb_eq_zero, mul_zero, zero_add, zero_add]

theorem lieDeriv_grad_cosymplecticSignedVolume (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.lieDeriv (S.grad hn H) (cosymplecticSignedVolume S) =
      vectorFieldDerivation (S.reeb hn) (vectorFieldDerivation (S.reeb hn) H) •
        cosymplecticSignedVolume S := by
  have htop := SmoothForm.lieDeriv_eq_div_smul (cosymplecticVolumeTopForm S) hn
    (cosymplecticVolumeTopForm_apply_ne_zero S hn) (S.grad hn H)
  rw [div_grad, cosymplecticVolumeTopForm_def, SmoothForm.lieDeriv_castDegree] at htop
  apply Subtype.ext; funext x; ext v
  have hv := congrArg (fun φ : SmoothForm I M ℝ (2 * n + 1) ↦
    φ.1 x (v ∘ Fin.cast (Nat.add_comm (2 * n) 1))) htop
  rw [SmoothForm.castDegree_apply_eval, SmoothForm.smul_contMDiffMap_apply,
    SmoothForm.castDegree_apply_eval] at hv
  rw [SmoothForm.smul_contMDiffMap_apply]
  simpa [Function.comp_def] using hv

@[simp] theorem vectorFieldDerivation_grad_self (H : C^∞⟮I, M; ℝ⟯) :
    vectorFieldDerivation (S.grad hn H) H = (vectorFieldDerivation (S.reeb hn) H) ^ 2 := by
  rw [grad_eq_hamiltonianVectorField_add, map_add, FunLike.coe_add, Pi.add_apply,
    vectorFieldDerivation_hamiltonianVectorField_self, zero_add]
  refine ContMDiffMap.ext fun x ↦ ?_
  rw [ContMDiffSection.vectorFieldDerivation_apply_apply, ContMDiffSection.smul_apply,
    ContMDiffSection.vectorFieldDerivation_apply_apply, S.reeb_apply hn, map_smul, smul_eq_mul,
    ContMDiffMap.coe_pow, Pi.pow_apply, ContMDiffSection.vectorFieldDerivation_apply_apply,
    S.reeb_apply hn, sq]

theorem evolutionVectorField_eq_hamiltonianVectorField_add (H : C^∞⟮I, M; ℝ⟯) :
    S.evolutionVectorField hn H = S.hamiltonianVectorField hn H + S.reeb hn := by
  ext x; rw [ContMDiffSection.coe_add, Pi.add_apply, S.evolutionVectorField_apply hn,
    S.hamiltonianVectorField_apply hn, S.reeb_apply hn]
  apply S.injective_flatAt hn x; ext w
  rw [congrArg (· w) (S.flatAt_evolutionVectorFieldAt hn H x), map_add,
    add_apply, add_apply, S.flatAt_apply,
    S.twoForm_hamiltonianVectorFieldAt hn H x w, S.oneForm_hamiltonianVectorFieldAt hn H x,
    zero_mul, add_zero, S.flatAt_reebAt hn x, SmoothForm.degreeOneEquiv_apply_apply_vec,
    smul_apply, SmoothForm.degreeOneEquiv_apply_apply_vec, smul_eq_mul]
  ring

theorem evolutionVectorField_eq_grad_add (H : C^∞⟮I, M; ℝ⟯) :
    S.evolutionVectorField hn H = S.grad hn H +
      ((1 : C^∞⟮I, M; ℝ⟯) - vectorFieldDerivation (S.reeb hn) H) • S.reeb hn := by
  ext x
  rw [evolutionVectorField_eq_hamiltonianVectorField_add, grad_eq_hamiltonianVectorField_add,
    ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.coe_add, Pi.add_apply,
    ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.smul_apply,
    ContMDiffSection.smul_apply, ContMDiffMap.coe_sub, ContMDiffMap.coe_one, Pi.sub_apply,
    Pi.one_apply, sub_smul, one_smul]
  abel

theorem twoForm_interiorₗ_evolutionVectorField (H : C^∞⟮I, M; ℝ⟯) :
    SmoothTwoForm.interiorₗ S.twoForm (S.evolutionVectorField hn H) =
      mextDerivₗ I 0 (SmoothForm.ofFunction H) -
        vectorFieldDerivation (S.reeb hn) H • S.oneForm := by
  rw [evolutionVectorField_eq_hamiltonianVectorField_add, map_add, twoForm_interiorₗ_reeb,
    add_zero, twoForm_interiorₗ_hamiltonianVectorField]

@[simp] theorem evalVectorField_oneForm_evolutionVectorField (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.evalVectorField S.oneForm (S.evolutionVectorField hn H) = 1 := by
  rw [evolutionVectorField_eq_hamiltonianVectorField_add, SmoothForm.evalVectorField_add_right,
    evalVectorField_oneForm_hamiltonianVectorField, zero_add, evalVectorField_oneForm_reeb]

@[simp] theorem lieDeriv_evolutionVectorField_oneForm (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.lieDeriv (S.evolutionVectorField hn H) S.oneForm = 0 := by
  rw [evolutionVectorField_eq_hamiltonianVectorField_add, SmoothForm.lieDeriv_add_field,
    lieDeriv_hamiltonianVectorField_oneForm, lieDeriv_reeb_oneForm, add_zero]

theorem lieDeriv_evolutionVectorField_twoForm (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.lieDeriv (S.evolutionVectorField hn H) S.twoForm =
      -(mextDerivₗ I 0 (SmoothForm.ofFunction
        (vectorFieldDerivation (S.reeb hn) H))).wedge S.oneForm := by
  rw [evolutionVectorField_eq_hamiltonianVectorField_add, SmoothForm.lieDeriv_add_field,
    lieDeriv_hamiltonianVectorField_twoForm, lieDeriv_reeb_twoForm, add_zero]

theorem isWeaklyCosymplecticVF_evolutionVectorField (H : C^∞⟮I, M; ℝ⟯) :
    IsWeaklyCosymplecticVF S (S.evolutionVectorField hn H) :=
  ⟨lieDeriv_evolutionVectorField_oneForm S hn H,
    vectorFieldDerivation (S.reeb hn) H,
    lieDeriv_evolutionVectorField_twoForm S hn H⟩

@[simp] theorem lieDeriv_evolutionVectorField_cosymplecticSignedVolume (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.lieDeriv (S.evolutionVectorField hn H) (cosymplecticSignedVolume S) = 0 := by
  rw [evolutionVectorField_eq_hamiltonianVectorField_add, SmoothForm.lieDeriv_add_field,
    lieDeriv_hamiltonianVectorField_cosymplecticSignedVolume,
    lieDeriv_reeb_cosymplecticSignedVolume, add_zero]

@[simp] theorem div_evolutionVectorField (H : C^∞⟮I, M; ℝ⟯) :
    (cosymplecticVolumeTopForm S).div hn (cosymplecticVolumeTopForm_apply_ne_zero S hn)
      (S.evolutionVectorField hn H) = 0 := by
  refine SmoothForm.div_eq_of_lieDeriv_eq _ _ _ _ ?_
  rw [cosymplecticVolumeTopForm_def, SmoothForm.lieDeriv_castDegree,
    lieDeriv_evolutionVectorField_cosymplecticSignedVolume, map_zero, zero_smul]

@[simp] theorem vectorFieldDerivation_evolutionVectorField_self (H : C^∞⟮I, M; ℝ⟯) :
    vectorFieldDerivation (S.evolutionVectorField hn H) H =
      vectorFieldDerivation (S.reeb hn) H := by
  rw [evolutionVectorField_eq_hamiltonianVectorField_add, map_add, FunLike.coe_add, Pi.add_apply,
    vectorFieldDerivation_hamiltonianVectorField_self, zero_add]

/-- **Table 1 Summary (`main.tex:1992-2010`)**: all five dynamical invariants (`ι_X Ω`, `ι_X τ`,
musical formula, `div X`, and `X(H)`) for `X_H^{cs}`, `grad H`, and `E_H`. -/
theorem cosymplectic_table_summary (H : C^∞⟮I, M; ℝ⟯) :
    let dH := mextDerivₗ I 0 (SmoothForm.ofFunction H)
    let RH := vectorFieldDerivation (S.reeb hn) H
    let XH := S.hamiltonianVectorField hn H
    let GH := S.grad hn H
    let EH := S.evolutionVectorField hn H
    let ν := cosymplecticVolumeTopForm S
    let hν := cosymplecticVolumeTopForm_apply_ne_zero S hn
    (SmoothTwoForm.interiorₗ S.twoForm XH = dH - RH • S.oneForm ∧
      SmoothForm.evalVectorField S.oneForm XH = 0 ∧
      XH = GH - RH • S.reeb hn ∧
      ν.div hn hν XH = 0 ∧
      vectorFieldDerivation XH H = 0) ∧
    (SmoothTwoForm.interiorₗ S.twoForm GH = dH - RH • S.oneForm ∧
      SmoothForm.evalVectorField S.oneForm GH = RH ∧
      GH = cosympSharp S hn dH ∧
      ν.div hn hν GH = vectorFieldDerivation (S.reeb hn) RH ∧
      vectorFieldDerivation GH H = RH ^ 2) ∧
    (SmoothTwoForm.interiorₗ S.twoForm EH = dH - RH • S.oneForm ∧
      SmoothForm.evalVectorField S.oneForm EH = 1 ∧
      EH = GH + ((1 : C^∞⟮I, M; ℝ⟯) - RH) • S.reeb hn ∧
      ν.div hn hν EH = 0 ∧
      vectorFieldDerivation EH H = RH) := by
  refine ⟨⟨twoForm_interiorₗ_hamiltonianVectorField S hn H,
    evalVectorField_oneForm_hamiltonianVectorField S hn H, ?_,
    div_hamiltonianVectorField S hn H,
    vectorFieldDerivation_hamiltonianVectorField_self S hn H⟩,
   ⟨twoForm_interiorₗ_grad S hn H,
    evalVectorField_oneForm_grad S hn H, ?_,
    div_grad S hn H,
    vectorFieldDerivation_grad_self S hn H⟩,
   ⟨twoForm_interiorₗ_evolutionVectorField S hn H,
    evalVectorField_oneForm_evolutionVectorField S hn H,
    evolutionVectorField_eq_grad_add S hn H,
    div_evolutionVectorField S hn H,
    vectorFieldDerivation_evolutionVectorField_self S hn H⟩⟩
  · exact eq_sub_of_add_eq (grad_eq_hamiltonianVectorField_add S hn H).symm
  · ext x; rw [S.grad_apply hn, cosympSharp_apply, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction,
      gradAt_eq_sharpAt S hn]

end ThreeVectorFields

section DarbouxDynamics

theorem stdCosymplectic_hamiltonianVectorFieldAt (n : ℕ)
    (H : C^∞⟮𝓘(ℝ, DarbouxSpace n), DarbouxSpace n; ℝ⟯) (x : DarbouxSpace n) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x ((stdCosymplectic n).hamiltonianVectorFieldAt H x) =
      (fun i : Fin n ↦ mvfderiv 𝓘(ℝ, DarbouxSpace n) H x
          ((0, Pi.single i 1, 0) : TangentSpace 𝓘(ℝ, DarbouxSpace n) x),
       fun i : Fin n ↦ -mvfderiv 𝓘(ℝ, DarbouxSpace n) H x
          ((Pi.single i 1, 0, 0) : TangentSpace 𝓘(ℝ, DarbouxSpace n) x),
       0) := by
  rw [hamiltonianVectorFieldAt_eq_cosympSharpLambdaAt _ (finrank_darbouxSpace n),
    stdCosymplectic_cosympSharpLambdaAt_apply]

theorem stdCosymplectic_gradAt (n : ℕ)
    (H : C^∞⟮𝓘(ℝ, DarbouxSpace n), DarbouxSpace n; ℝ⟯) (x : DarbouxSpace n) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x ((stdCosymplectic n).gradAt H x) =
      (fun i : Fin n ↦ mvfderiv 𝓘(ℝ, DarbouxSpace n) H x
          ((0, Pi.single i 1, 0) : TangentSpace 𝓘(ℝ, DarbouxSpace n) x),
       fun i : Fin n ↦ -mvfderiv 𝓘(ℝ, DarbouxSpace n) H x
          ((Pi.single i 1, 0, 0) : TangentSpace 𝓘(ℝ, DarbouxSpace n) x),
       mvfderiv 𝓘(ℝ, DarbouxSpace n) H x ((0, 0, 1) : TangentSpace 𝓘(ℝ, DarbouxSpace n) x)) := by
  rw [gradAt_eq_sharpAt _ (finrank_darbouxSpace n), stdCosymplectic_sharpAt_apply]

theorem stdCosymplectic_hamiltonianVectorField_integralCurve_equations (n : ℕ)
    (H : C^∞⟮𝓘(ℝ, DarbouxSpace n), DarbouxSpace n; ℝ⟯) {γ : ℝ → DarbouxSpace n} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ
      ((stdCosymplectic n).hamiltonianVectorField (finrank_darbouxSpace n) H) s)
    {t : ℝ} (ht : t ∈ s) :
    (∀ i : Fin n, HasDerivWithinAt (fun τ ↦ (γ τ).1 i)
        (mvfderiv 𝓘(ℝ, DarbouxSpace n) H (γ t)
          ((0, Pi.single i 1, 0) : TangentSpace 𝓘(ℝ, DarbouxSpace n) (γ t))) s t) ∧
      (∀ i : Fin n, HasDerivWithinAt (fun τ ↦ (γ τ).2.1 i)
        (-mvfderiv 𝓘(ℝ, DarbouxSpace n) H (γ t)
          ((Pi.single i 1, 0, 0) : TangentSpace 𝓘(ℝ, DarbouxSpace n) (γ t))) s t) ∧
      HasDerivWithinAt (fun τ ↦ (γ τ).2.2) 0 s t := by
  have hm := TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn.mp hγ t ht
  dsimp only at hm
  rw [CosymplecticStructure.hamiltonianVectorField_apply] at hm
  have hvf : ((stdCosymplectic n).hamiltonianVectorFieldAt H (γ t) : DarbouxSpace n) = _ :=
    stdCosymplectic_hamiltonianVectorFieldAt n H (γ t)
  rw [hvf] at hm
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · exact ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ)
      ((Fin n → ℝ) × ℝ))).hasFDerivAt.comp_hasDerivWithinAt t hm
  · exact ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ)
        ((Fin n → ℝ) × ℝ)))).hasFDerivAt.comp_hasDerivWithinAt t hm
  · exact ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ))).hasFDerivAt.comp_hasDerivWithinAt
      t hm

theorem stdCosymplectic_grad_integralCurve_equations (n : ℕ)
    (H : C^∞⟮𝓘(ℝ, DarbouxSpace n), DarbouxSpace n; ℝ⟯) {γ : ℝ → DarbouxSpace n} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ
      ((stdCosymplectic n).grad (finrank_darbouxSpace n) H) s)
    {t : ℝ} (ht : t ∈ s) :
    (∀ i : Fin n, HasDerivWithinAt (fun τ ↦ (γ τ).1 i)
        (mvfderiv 𝓘(ℝ, DarbouxSpace n) H (γ t)
          ((0, Pi.single i 1, 0) : TangentSpace 𝓘(ℝ, DarbouxSpace n) (γ t))) s t) ∧
      (∀ i : Fin n, HasDerivWithinAt (fun τ ↦ (γ τ).2.1 i)
        (-mvfderiv 𝓘(ℝ, DarbouxSpace n) H (γ t)
          ((Pi.single i 1, 0, 0) : TangentSpace 𝓘(ℝ, DarbouxSpace n) (γ t))) s t) ∧
      HasDerivWithinAt (fun τ ↦ (γ τ).2.2)
        (mvfderiv 𝓘(ℝ, DarbouxSpace n) H (γ t)
          ((0, 0, 1) : TangentSpace 𝓘(ℝ, DarbouxSpace n) (γ t))) s t := by
  have hm := TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn.mp hγ t ht
  dsimp only at hm
  rw [CosymplecticStructure.grad_apply] at hm
  have hvf : ((stdCosymplectic n).gradAt H (γ t) : DarbouxSpace n) = _ :=
    stdCosymplectic_gradAt n H (γ t)
  rw [hvf] at hm
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · exact ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ)
      ((Fin n → ℝ) × ℝ))).hasFDerivAt.comp_hasDerivWithinAt t hm
  · exact ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ)
        ((Fin n → ℝ) × ℝ)))).hasFDerivAt.comp_hasDerivWithinAt t hm
  · exact ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ))).hasFDerivAt.comp_hasDerivWithinAt
      t hm

/-- Non-conservation witness on `DarbouxSpace n` for `H(q, p, z) = z^2 / 2`: `grad H` is not
weakly cosymplectic (`L_{grad H} τ ≠ 0`, `div (grad H) ≠ 0`, `(grad H)(H) ≠ 0`) and `E_H` does not
preserve energy (`E_H(H) ≠ 0`). -/
theorem stdCosymplectic_grad_and_evolution_nonconservation (n : ℕ) :
    let H : C^∞⟮𝓘(ℝ, DarbouxSpace n), DarbouxSpace n; ℝ⟯ :=
      ⟨fun x ↦ (x.2.2 ^ 2) / 2, by
        have hz : ContMDiff 𝓘(ℝ, DarbouxSpace n) 𝓘(ℝ, ℝ) ∞ (fun x : DarbouxSpace n ↦ x.2.2) :=
          ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).comp
            (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ))).contMDiff
        exact (hz.pow 2).div_const 2⟩
    let S := stdCosymplectic n; let hn := finrank_darbouxSpace n
    ¬IsWeaklyCosymplecticVF S (S.grad hn H) ∧
      (cosymplecticVolumeTopForm S).div hn (cosymplecticVolumeTopForm_apply_ne_zero S hn)
        (S.grad hn H) (0, 0, 1) ≠ 0 ∧
      vectorFieldDerivation (S.grad hn H) H (0, 0, 1) ≠ 0 ∧
      vectorFieldDerivation (S.evolutionVectorField hn H) H (0, 0, 1) ≠ 0 := by
  intro H S hn
  let zCLM : DarbouxSpace n →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ))
  let zFun : C^∞⟮𝓘(ℝ, DarbouxSpace n), DarbouxSpace n; ℝ⟯ := ⟨⇑zCLM, zCLM.contMDiff⟩
  have hRH : ∀ x : DarbouxSpace n, vectorFieldDerivation (S.reeb hn) H x = zCLM x := fun x ↦ by
    rw [ContMDiffSection.vectorFieldDerivation_apply_apply, S.reeb_apply hn,
      mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, stdCosymplectic_reebAt]
    change fderiv ℝ (⇑H) x ((0, 0, 1) : DarbouxSpace n) = zCLM x
    have hfd := ((zCLM.hasFDerivAt (x := x)).pow 2).mul_const ((2 : ℝ)⁻¹)
    have hfun : (⇑H : DarbouxSpace n → ℝ) = fun y ↦ zCLM y ^ 2 * (2 : ℝ)⁻¹ :=
      funext fun y ↦ by simp [H, zCLM, div_eq_mul_inv]
    rw [hfun, hfd.fderiv]; simp [zCLM]
  have hRHeq : vectorFieldDerivation (S.reeb hn) H = zFun := ContMDiffMap.ext hRH
  have hR2 : vectorFieldDerivation (S.reeb hn) (vectorFieldDerivation (S.reeb hn) H)
      (0, 0, 1) = 1 := by
    rw [hRHeq, ContMDiffSection.vectorFieldDerivation_apply_apply, S.reeb_apply hn,
      mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, stdCosymplectic_reebAt]
    change fderiv ℝ (⇑zFun) (0, 0, 1) ((0, 0, 1) : DarbouxSpace n) = 1
    change fderiv ℝ (⇑zCLM) (0, 0, 1) ((0, 0, 1) : DarbouxSpace n) = 1
    rw [zCLM.fderiv]; rfl
  refine ⟨fun hw ↦ ?_, ?_, ?_, ?_⟩
  · have hL := congrArg (fun α : SmoothForm 𝓘(ℝ, DarbouxSpace n) (DarbouxSpace n) ℝ 1 ↦
      α.1 (0, 0, 1)
        ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) (0, 0, 1)).symm ((0, 0, 1) : DarbouxSpace n)])
      hw.1
    have h0 : ((0 : SmoothForm 𝓘(ℝ, DarbouxSpace n) (DarbouxSpace n) ℝ 1).1 (0, 0, 1)
        ![(NormedSpace.fromTangentSpace (𝕜 := ℝ) (0, 0, 1)).symm ((0, 0, 1) : DarbouxSpace n)]) =
        0 := rfl
    have hr : (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((0, 0, 1) : DarbouxSpace n)).symm
        ((0, 0, 1) : DarbouxSpace n) = S.reebAt (0, 0, 1) := by
      apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((0, 0, 1) : DarbouxSpace n)).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, stdCosymplectic_reebAt]; rfl
    rw [lieDeriv_grad_oneForm, h0, mextDerivₗ_apply, SmoothForm.coe_ofFunction,
      mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
      Matrix.cons_val_zero, hr] at hL
    have hreebL : mvfderiv 𝓘(ℝ, DarbouxSpace n) (vectorFieldDerivation (S.reeb hn) H) (0, 0, 1)
        (S.reebAt (0, 0, 1)) = 1 := by
      rw [← S.reeb_apply hn, ← ContMDiffSection.vectorFieldDerivation_apply_apply]; exact hR2
    rw [hreebL] at hL
    exact one_ne_zero hL
  · rw [div_grad, hR2]; exact one_ne_zero
  · rw [vectorFieldDerivation_grad_self, ContMDiffMap.coe_pow, Pi.pow_apply, hRH]
    simp [zCLM]
  · rw [vectorFieldDerivation_evolutionVectorField_self, hRH]
    simp [zCLM]

end DarbouxDynamics

end CosymplecticDynamicsSection

end Papers.arxiv_2308_10336
end
