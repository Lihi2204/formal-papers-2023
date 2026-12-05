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

public import Papers.arxiv_2308_10336.ContactKineticDensity

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.LieDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.Constancy

/-! # Tables 4–5 Kinetic Summary and Case-1 Errata Witnesses

Formalizes the remaining bundled summary statements and Case-1 statement-discrepancy disproofs
and sharp repairs for `arXiv:2308.10336`:
1. `tables_4_5_contact_cocontact_summary` and `tables_4_5_summary`: complete Tables 4 and 5
   coverage across symplectic, cosymplectic, contact, and cocontact dynamics (momentum Lie–Poisson,
   coadjoint/density pairings, density maps `\Phi^*`, `\bar{\Phi}^*`, `\Psi^*`, `\bar{\Psi}^*`, and
   repaired density dual actions `\Xi^*`, `\bar{\Xi}^*`).
2. Seven standard-Lean-axioms Case-1 disproof & sharp-repair witness theorems (`erratum_*`):
   - `\eqref{iso--}` (`main.tex:1438-1443`): repaired `\bar{\zeta}` on exact cosymplectic
     cocontactization vs `X_{qcc} \ X_{qcc-ham}` and nonconstant Casimir behavior;
   - Table 5 row 1 (`main.tex:2110-2111` vs `\eqref{MV}` `628`): missing time derivative and
     minus sign in `Π = L_{X_H} Π`;
   - Table 5 row 2 (`main.tex:2112` vs `\eqref{den-cos}` `593`): printed `+` vs true `-`;
   - Cocontact & contact density dual actions (`main.tex:1933, 1959`) and Lie–Poisson PDEs
     (`main.tex:1937, 1963, 2116, 2120` vs Darboux PDEs `1941-1942, 1967-1968`). -/

public section
noncomputable section

namespace Papers.arxiv_2308_10336

open Bundle Filter Manifold Module TauCeti VectorField CocontactGeometry CosymplecticGeometry
open scoped ContDiff Manifold Topology

/-! ### Tables 4–5 Bundled Summaries -/

section Tables4And5Summary

/-- Contact and cocontact rows of Tables 4 and 5 (`main.tex:2094-2097, 2114-2120`): Lie algebra
isomorphisms (`contactHamLieEquiv`, `cocontactHamLieEquiv`), dual membership predicates,
bivector-divergence identities, momentum-to-density coadjoint intertwiners, repaired density dual
actions `\Xi^*_{X_H^c}`, `\bar{\Xi}^*_{X_H^{cc}}` (`= -div(f X_H)`), and compact-manifold
duality pairings. Compactness is quantified solely inside the integral-pairing clauses. -/
theorem tables_4_5_contact_cocontact_summary {E H₀ M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H₀]
    {I : ModelWithCorners ℝ E H₀} [TopologicalSpace M] [ChartedSpace H₀ M] [IsManifold I ∞ M] :
    (∀ {η : SmoothForm I M ℝ 1} (hη : η.IsContactForm) {n : ℕ} (hn : finrank ℝ E = 2 * n + 1)
        (H f : C^∞⟮I, M; ℝ⟯) (Υ : SmoothForm I M ℝ 1),
      Nonempty (JacobiLieAlgebra (isJacobiBracket_contactJacobiBracket hη) ≃ₗ⁅ℝ⁆
        contactHamLieSubalgebra hη) ∧
      (contactDualMem hη hn Υ ↔ contactMomentumToDensity hη hn Υ ≠ 0 ∨ Υ = 0) ∧
      (∀ [T2Space M] [I.Boundaryless],
        (contactSignedVolume η n).div (hn.trans (Nat.add_comm _ _))
            (contactSignedVolume_apply_ne_zero hη hn) (contactHamVF hη H) =
          -((n + 1 : ℝ) • reebDeriv hη H) ∧
          contactMomentumToDensity hη hn Υ =
            (contactSignedVolume η n).div (hn.trans (Nat.add_comm _ _))
                (contactSignedVolume_apply_ne_zero hη hn) (contactSharpLambda hη Υ) -
              SmoothForm.evalVectorField Υ (contactReebSection hη) ∧
          contactMomentumToDensity hη hn (contactCoadjointAction hη hn H Υ) =
            contactJacobiBracket hη (contactMomentumToDensity hη hn Υ) H -
              (n + 3 : ℝ) • (contactMomentumToDensity hη hn Υ * reebDeriv hη H) ∧
          contactDensityDualAction hη hn H f =
            -(contactSignedVolume η n).div (hn.trans (Nat.add_comm _ _))
              (contactSignedVolume_apply_ne_zero hη hn) (f • contactHamVF hη H)) ∧
      (∀ [T2Space M] [I.Boundaryless] [CompactSpace M]
          (o : Manifold.Orientation I M (Fin (1 + 2 * n))) (K F : C^∞⟮I, M; ℝ⟯),
        integralTopForm o
            ((SmoothForm.evalVectorField Υ (contactHamVF hη H) • contactSignedVolume η n).1) =
          integralTopForm o
            (((H * contactMomentumToDensity hη hn Υ) • contactSignedVolume η n).1) ∧
        integralTopForm o
            ((SmoothForm.evalVectorField (contactCoadjointAction hη hn H Υ)
              (contactHamVF hη K) • contactSignedVolume η n).1) =
          integralTopForm o
            (((contactMomentumToDensity hη hn Υ * contactJacobiBracket hη H K) •
              contactSignedVolume η n).1) ∧
        integralTopForm o
            (((vectorFieldDerivation (contactHamVF hη H) F * f) • contactSignedVolume η n).1) =
          integralTopForm o
            (((F * contactDensityDualAction hη hn H f) • contactSignedVolume η n).1))) ∧
    (∀ {n : ℕ} (S : CocontactStructure I M n) (hn : finrank ℝ E = 2 * n + 2)
        (H f : C^∞⟮I, M; ℝ⟯) (Υ : SmoothForm I M ℝ 1),
      Nonempty (JacobiLieAlgebra (isJacobiBracket_cocontactJacobiBracket S hn) ≃ₗ⁅ℝ⁆
        cocontactHamLieSubalgebra S hn) ∧
      (cocontactDualMem S hn Υ ↔ cocontactMomentumToDensity S hn Υ ≠ 0 ∨ Υ = 0) ∧
      (cocontactSignedVolume S).div hn (cocontactSignedVolume_apply_ne_zero S)
          (cocontactHamVF S hn H) = -((n + 1 : ℝ) • reebEtaDeriv S hn H) ∧
      cocontactMomentumToDensity S hn Υ =
        (cocontactSignedVolume S).div hn (cocontactSignedVolume_apply_ne_zero S)
            (cocontactSharpLambda S hn Υ) -
          SmoothForm.evalVectorField Υ (S.reebEta hn) ∧
      cocontactMomentumToDensity S hn (cocontactCoadjointAction S hn H Υ) =
        cocontactJacobiBracket S hn (cocontactMomentumToDensity S hn Υ) H -
          (n + 3 : ℝ) • (cocontactMomentumToDensity S hn Υ * reebEtaDeriv S hn H) ∧
      cocontactDensityDualAction S hn H f =
        -(cocontactSignedVolume S).div hn (cocontactSignedVolume_apply_ne_zero S)
          (f • cocontactHamVF S hn H) ∧
      (∀ [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
          (o : Manifold.Orientation I M (Fin (2 * n + 2))) (K F : C^∞⟮I, M; ℝ⟯),
        integralTopForm o
            ((SmoothForm.evalVectorField Υ (cocontactHamVF S hn H) •
              cocontactSignedVolume S).1) =
          integralTopForm o
            (((H * cocontactMomentumToDensity S hn Υ) • cocontactSignedVolume S).1) ∧
        integralTopForm o
            ((SmoothForm.evalVectorField (cocontactCoadjointAction S hn H Υ)
              (cocontactHamVF S hn K) • cocontactSignedVolume S).1) =
          integralTopForm o
            (((cocontactMomentumToDensity S hn Υ * cocontactJacobiBracket S hn H K) •
              cocontactSignedVolume S).1) ∧
        integralTopForm o
            (((vectorFieldDerivation (cocontactHamVF S hn H) F * f) •
              cocontactSignedVolume S).1) =
          integralTopForm o
            (((F * cocontactDensityDualAction S hn H f) • cocontactSignedVolume S).1))) := by
  refine ⟨fun {_} hη {_} hn H f Υ ↦ ?_, fun {_} S hn H f Υ ↦ ?_⟩
  · refine ⟨⟨contactHamLieEquiv hη⟩, contactDualMem_iff hη hn Υ,
      fun [T2Space M] [I.Boundaryless] ↦ ?_,
      fun [T2Space M] [I.Boundaryless] [CompactSpace M] o K F ↦ ?_⟩
    · exact ⟨div_contactHamVF hη hn H,
        contactMomentumToDensity_eq_div_sharpLambda_sub hη hn Υ,
        contactMomentumToDensity_coadjointAction hη hn H Υ,
        contactDensityDualAction_eq_neg_div_smul hη hn H f⟩
    · exact ⟨contactDualPairing_of_compactSpace hη hn o Υ H,
        contactMomentumToDensity_coadjoint_integral hη hn o H K Υ,
        contactDensityDualAction_pairing_of_compactSpace hη hn o H F f⟩
  · refine ⟨⟨cocontactHamLieEquiv S hn⟩, cocontactDualMem_iff S hn Υ,
      div_cocontactHamVF S hn H, cocontactMomentumToDensity_eq_div_sharpLambda_sub S hn Υ,
      cocontactMomentumToDensity_coadjointAction S hn H Υ,
      cocontactDensityDualAction_eq_neg_div_smul S hn H f,
      fun [BoundarylessManifold I M] [T2Space M] [CompactSpace M] o K F ↦ ?_⟩
    exact ⟨cocontactDualPairing_of_compactSpace S hn o Υ H,
      cocontactMomentumToDensity_coadjoint_integral S hn o H K Υ,
      cocontactDensityDualAction_pairing_of_compactSpace S hn o H F f⟩

/-- Complete bundled summary of Tables 4 and 5 (`main.tex:2085-2124`) across all four geometries:
symplectic, cosymplectic, contact, and cocontact (combining pointwise formulas on general manifolds
with compact-manifold integral compatibility pairings). -/
theorem tables_4_5_summary {E H₀ M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀}
    [TopologicalSpace M] [ChartedSpace H₀ M] [IsManifold I ∞ M] :
    (∀ {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) {n : ℕ} (hm : finrank ℝ E = 2 * n)
        (H : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M ℝ 1),
      (symplecticSignedVolume σ n).div hm
          (symplecticSignedVolume_apply_ne_zero hσ.isNondegenerate hm)
          (sympHamVF hσ.isNondegenerate H) = 0 ∧
        sympMomentumToDensity hσ.isNondegenerate hm
            (SmoothForm.lieDeriv (sympHamVF hσ.isNondegenerate H) α) =
          SmoothTwoForm.symplecticPoissonBracket σ hσ.isNondegenerate
            (sympMomentumToDensity hσ.isNondegenerate hm α) H) ∧
    (∀ {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) {n : ℕ} (hn0 : 0 < n)
        (hm : finrank ℝ E = 2 * n) [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
        (o : Manifold.Orientation I M (Fin ((2 * n - 1) + 1))) (H K : C^∞⟮I, M; ℝ⟯)
        (α : SmoothForm I M ℝ 1),
      let ν := SmoothForm.castDegree (Nat.sub_add_cancel (by omega : 1 ≤ 2 * n)).symm
        (symplecticSignedVolume σ n)
      integralTopForm o
          ((SmoothForm.evalVectorField α (sympHamVF hσ.isNondegenerate H) • ν).1) =
        integralTopForm o
          (((H * sympMomentumToDensity hσ.isNondegenerate hm α) • ν).1) ∧
      integralTopForm o
          ((SmoothForm.evalVectorField (SmoothForm.lieDeriv (sympHamVF hσ.isNondegenerate H) α)
            (sympHamVF hσ.isNondegenerate K) • ν).1) =
        integralTopForm o
          (((SmoothTwoForm.symplecticPoissonBracket σ hσ.isNondegenerate
            (sympMomentumToDensity hσ.isNondegenerate hm α) H * K) • ν).1)) ∧
    (∀ {n : ℕ} (S : CosymplecticStructure I M n) (hn : finrank ℝ E = 2 * n + 1)
        (H : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M ℝ 1),
      (cosymplecticVolumeTopForm S).div hn (cosymplecticVolumeTopForm_apply_ne_zero S hn)
          (S.hamiltonianVectorField hn H) = 0 ∧
        cosympMomentumToDensity S hn α =
          (cosymplecticVolumeTopForm S).div hn (cosymplecticVolumeTopForm_apply_ne_zero S hn)
            (cosympSharpLambda S hn α) ∧
        cosympMomentumToDensity S hn (SmoothForm.lieDeriv (S.hamiltonianVectorField hn H) α) =
          cosymplecticPoissonBracket S hn (cosympMomentumToDensity S hn α) H) ∧
    (∀ {n : ℕ} (S : CosymplecticStructure I M n) (hn : finrank ℝ E = 2 * n + 1)
        [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
        (o : Manifold.Orientation I M (Fin (2 * n + 1))) (H K : C^∞⟮I, M; ℝ⟯)
        (α : SmoothForm I M ℝ 1),
      integralTopForm o
          ((SmoothForm.evalVectorField α (S.hamiltonianVectorField hn H) •
            cosymplecticVolumeTopForm S).1) =
        integralTopForm o
          (((H * cosympMomentumToDensity S hn α) • cosymplecticVolumeTopForm S).1) ∧
      integralTopForm o
          ((SmoothForm.evalVectorField (SmoothForm.lieDeriv (S.hamiltonianVectorField hn H) α)
            (S.hamiltonianVectorField hn K) • cosymplecticVolumeTopForm S).1) =
        integralTopForm o
          (((cosymplecticPoissonBracket S hn (cosympMomentumToDensity S hn α) H * K) •
            cosymplecticVolumeTopForm S).1)) ∧
    (∀ {η : SmoothForm I M ℝ 1} (hη : η.IsContactForm) {n : ℕ} (hn : finrank ℝ E = 2 * n + 1)
        (H f : C^∞⟮I, M; ℝ⟯) (Υ : SmoothForm I M ℝ 1),
      Nonempty (JacobiLieAlgebra (isJacobiBracket_contactJacobiBracket hη) ≃ₗ⁅ℝ⁆
        contactHamLieSubalgebra hη) ∧
      (contactDualMem hη hn Υ ↔ contactMomentumToDensity hη hn Υ ≠ 0 ∨ Υ = 0) ∧
      (∀ [T2Space M] [I.Boundaryless],
        (contactSignedVolume η n).div (hn.trans (Nat.add_comm _ _))
            (contactSignedVolume_apply_ne_zero hη hn) (contactHamVF hη H) =
          -((n + 1 : ℝ) • reebDeriv hη H) ∧
        contactMomentumToDensity hη hn Υ =
          (contactSignedVolume η n).div (hn.trans (Nat.add_comm _ _))
              (contactSignedVolume_apply_ne_zero hη hn) (contactSharpLambda hη Υ) -
            SmoothForm.evalVectorField Υ (contactReebSection hη) ∧
        contactMomentumToDensity hη hn (contactCoadjointAction hη hn H Υ) =
          contactJacobiBracket hη (contactMomentumToDensity hη hn Υ) H -
            (n + 3 : ℝ) • (contactMomentumToDensity hη hn Υ * reebDeriv hη H) ∧
        contactDensityDualAction hη hn H f =
          -(contactSignedVolume η n).div (hn.trans (Nat.add_comm _ _))
            (contactSignedVolume_apply_ne_zero hη hn) (f • contactHamVF hη H))) ∧
    (∀ {n : ℕ} (S : CocontactStructure I M n) (hn : finrank ℝ E = 2 * n + 2)
        (H f : C^∞⟮I, M; ℝ⟯) (Υ : SmoothForm I M ℝ 1),
      Nonempty (JacobiLieAlgebra (isJacobiBracket_cocontactJacobiBracket S hn) ≃ₗ⁅ℝ⁆
        cocontactHamLieSubalgebra S hn) ∧
      (cocontactDualMem S hn Υ ↔ cocontactMomentumToDensity S hn Υ ≠ 0 ∨ Υ = 0) ∧
      (cocontactSignedVolume S).div hn (cocontactSignedVolume_apply_ne_zero S)
          (cocontactHamVF S hn H) = -((n + 1 : ℝ) • reebEtaDeriv S hn H) ∧
      cocontactMomentumToDensity S hn Υ =
        (cocontactSignedVolume S).div hn (cocontactSignedVolume_apply_ne_zero S)
            (cocontactSharpLambda S hn Υ) -
          SmoothForm.evalVectorField Υ (S.reebEta hn) ∧
      cocontactMomentumToDensity S hn (cocontactCoadjointAction S hn H Υ) =
        cocontactJacobiBracket S hn (cocontactMomentumToDensity S hn Υ) H -
          (n + 3 : ℝ) • (cocontactMomentumToDensity S hn Υ * reebEtaDeriv S hn H) ∧
      cocontactDensityDualAction S hn H f =
        -(cocontactSignedVolume S).div hn (cocontactSignedVolume_apply_ne_zero S)
          (f • cocontactHamVF S hn H)) := by
  have h12 := tables_4_5_symplectic_cosymplectic_summary (I := I) (M := M)
  have h34 := tables_4_5_contact_cocontact_summary (I := I) (M := M)
  refine ⟨h12.1, fun {_} hσ {_} hn0 hm [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
      o H K α ↦ ?_, h12.2,
    fun {_} S hn [BoundarylessManifold I M] [T2Space M] [CompactSpace M] o H K α ↦ ?_,
    fun {_} hη {_} hn H f Υ ↦ ?_, fun {_} S hn H f Υ ↦ ?_⟩
  · exact ⟨sympDualPairing_of_compactSpace hσ.isNondegenerate hn0 hm o α H,
      sympMomentumToDensity_coadjoint_integral hσ hn0 hm o H K α⟩
  · exact ⟨cosympDualPairing_of_compactSpace S hn o α H,
      cosympMomentumToDensity_coadjoint_integral S hn o H K α⟩
  · rcases h34.1 hη hn H f Υ with ⟨hiso, hmem, hpt, _⟩
    exact ⟨hiso, hmem, hpt⟩
  · rcases h34.2 S hn H f Υ with ⟨hiso, hmem, hdiv, hlam, hmom, hden, _⟩
    exact ⟨hiso, hmem, hdiv, hlam, hmom, hden⟩

end Tables4And5Summary

/-! ### Case-1 Disproof & Sharp-Repair Witnesses (`main.tex:1438-1443, 1933-1968, 2110-2120`) -/

section Case1ErrataWitnesses

private def darboux1Dq0CLM : DarbouxSpace 1 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × ℝ))

private def darboux1Dp0CLM : DarbouxSpace 1 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj 0).comp
    ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × ℝ)))

private def darboux1TimeCLM : DarbouxSpace 1 →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ℝ).comp
    (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × ℝ))

private def stdCosymplecticTheta1Fun (x : DarbouxSpace 1) :
    DarbouxSpace 1 [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (DarbouxSpace 1) ℝ (0 : Fin 1)
    ((darboux1Dp0CLM x) • darboux1Dq0CLM)

private lemma contDiff_stdCosymplecticTheta1Fun : ContDiff ℝ ∞ stdCosymplecticTheta1Fun :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ)
    (E := DarbouxSpace 1) (F := ℝ) (0 : Fin 1)).contDiff.comp <|
    darboux1Dp0CLM.contDiff.smul contDiff_const

private def stdCosymplecticTheta1 : SmoothForm 𝓘(ℝ, DarbouxSpace 1) (DarbouxSpace 1) ℝ 1 :=
  ⟨stdCosymplecticTheta1Fun,
    (TauCeti.isSmoothForm_modelSpace_iff.mpr
      contDiff_stdCosymplecticTheta1Fun).mem_smoothBundleForms⟩

private lemma neg_mextDeriv_stdCosymplecticTheta1 :
    -mextDerivₗ 𝓘(ℝ, DarbouxSpace 1) 1 stdCosymplecticTheta1 = (stdCosymplectic 1).twoForm := by
  ext x vw
  have hvw : vw = ![vw 0, vw 1] := by funext i; fin_cases i <;> rfl
  rw [hvw, SmoothForm.neg_toRoughForm, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
    mextDerivₗ_apply, stdCosymplectic_twoForm_apply]
  let v₀ : DarbouxSpace 1 := vw 0
  let w₀ : DarbouxSpace 1 := vw 1
  have hm : mextDeriv stdCosymplecticTheta1.1 x ![v₀, w₀] =
      extDeriv stdCosymplecticTheta1Fun x ![v₀, w₀] :=
    congrArg (fun A : DarbouxSpace 1 [⋀^Fin 2]→L[ℝ] ℝ ↦ A ![v₀, w₀])
      (TauCeti.mextDeriv_eq_extDeriv stdCosymplecticTheta1.1 x)
  have hdiff : DifferentiableAt ℝ stdCosymplecticTheta1Fun x :=
    contDiff_stdCosymplecticTheta1Fun.differentiable (by simp) x
  have hder (u z : DarbouxSpace 1) :
      fderiv ℝ (fun y ↦ stdCosymplecticTheta1Fun y (fun _ ↦ u)) x z = u.1 0 * z.2.1 0 := by
    let L : DarbouxSpace 1 →L[ℝ] ℝ := u.1 0 • darboux1Dp0CLM
    have hfun : (fun y ↦ stdCosymplecticTheta1Fun y (fun _ ↦ u)) = ⇑L := by
      funext y
      change (darboux1Dp0CLM y • darboux1Dq0CLM) u = L y
      simp only [L, darboux1Dp0CLM, darboux1Dq0CLM, smul_apply, smul_eq_mul,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
      exact mul_comm _ _
    rw [hfun, L.fderiv]
    simp [L, darboux1Dp0CLM]
  change -(mextDeriv stdCosymplecticTheta1.1 x ![v₀, w₀]) = _
  rw [hm, TauCeti.extDeriv_apply_pair_of_differentiableAt hdiff v₀ w₀, hder w₀ v₀, hder v₀ w₀]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
  change -(w₀.1 0 * v₀.2.1 0 - v₀.1 0 * w₀.2.1 0) = v₀.1 0 * w₀.2.1 0 - w₀.1 0 * v₀.2.1 0
  ring

/-- **Case-1 Disproof & Sharp Repair for `\eqref{iso--}` (`main.tex:1438-1443`)**:
there exists an exact potential `Θ` (`Θ = p₀ dq₀`, `-dΘ = Ω`) on
`(DarbouxSpace 1, stdCosymplectic 1)` whose cocontactization `DarbouxSpace 1 × ℝ` (`dim = 4`)
satisfies:
(1) `cocontactizationQuantomorphismLieEquiv` gives the true Lie algebra isomorphism
    `(C^∞(M̄), {·, ·}^{cs}) ≃ₗ⁅ℝ⁆ (X_{qcc-ham}(M̄ × ℝ), -[·, ·])` mapping `H` to `ξ^{cc}_{π^* H}`
    (with `R^η(π^* H) = 0`, matching `cocontactHamVF`, and `π_*` projecting it to `X_H^{cs}`);
(2) `X_{qcc-ham} ⊊ X_{qcc}` strictly via `R^τ` (`reebTau_mem_strictCocontact_notMem_ham`),
    disproving identification of the target with full `X_{qcc}`;
(3) the time coordinate `tFun(q, p, t) = t` is a nonconstant cosymplectic Poisson Casimir
    (`X_t^{cs} = 0`), yet its cocontactization lift `ξ^{cc}_{π^* tFun}` is nonzero at
    `((0, 0, 1), 0)` (equal to `-∂_z`), distinguishing the cosymplectic domain and cocontact target
    from symplectic and autonomous contact formulations. -/
theorem erratum_cocontactization_iso_target_witness :
    let S := stdCosymplectic 1
    let hn := finrank_darbouxSpace 1
    let hdim := cocontactization_dim hn
    let timeCLM : DarbouxSpace 1 →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × ℝ))
    let tFun : C^∞⟮𝓘(ℝ, DarbouxSpace 1), DarbouxSpace 1; ℝ⟯ :=
      ⟨timeCLM, timeCLM.contMDiff⟩
    ∃ (Θ : SmoothForm 𝓘(ℝ, DarbouxSpace 1) (DarbouxSpace 1) ℝ 1)
        (hΘ : -mextDerivₗ 𝓘(ℝ, DarbouxSpace 1) 1 Θ = S.twoForm),
      let SCC := cocontactizationOfExactCosymplectic hn S hΘ
      finrank ℝ (DarbouxSpace 1 × ℝ) = 4 ∧
        Nonempty ((isPoissonBracket_cosymplecticPoissonBracket S hn).PoissonLieAlgebra ≃ₗ⁅ℝ⁆
          strictCocontactHamLieSubalgebra SCC hdim) ∧
        (∀ H : C^∞⟮𝓘(ℝ, DarbouxSpace 1), DarbouxSpace 1; ℝ⟯,
          reebEtaDeriv SCC hdim (H.comp ContMDiffMap.fst) = 0 ∧
          cocontactHamVF SCC hdim (H.comp ContMDiffMap.fst) =
            strictCocontactHamVF SCC hdim (H.comp ContMDiffMap.fst) ∧
          ∀ p : DarbouxSpace 1 × ℝ,
            mfderiv (𝓘(ℝ, DarbouxSpace 1).prod 𝓘(ℝ)) 𝓘(ℝ, DarbouxSpace 1) Prod.fst p
                (strictCocontactHamVF SCC hdim (H.comp ContMDiffMap.fst) p) =
              S.hamiltonianVectorField hn H p.1) ∧
        (∃ R : NegLieBracket (LieAlgebroid.tangent (𝓘(ℝ, DarbouxSpace 1).prod 𝓘(ℝ))
            (DarbouxSpace 1 × ℝ)).Sections,
          IsStrictCocontactVF SCC ((LieAlgebroid.tangent (𝓘(ℝ, DarbouxSpace 1).prod 𝓘(ℝ))
            (DarbouxSpace 1 × ℝ)).sectionsEquiv (NegLieBracket.equiv ℝ _ R)) ∧
          SmoothForm.evalVectorField SCC.tau ((LieAlgebroid.tangent
            (𝓘(ℝ, DarbouxSpace 1).prod 𝓘(ℝ)) (DarbouxSpace 1 × ℝ)).sectionsEquiv
              (NegLieBracket.equiv ℝ _ R)) ≠ 0) ∧
        (tFun ∈ (isPoissonBracket_cosymplecticPoissonBracket S hn).poissonCenter ∧
          tFun ∉ Set.range (algebraMap ℝ C^∞⟮𝓘(ℝ, DarbouxSpace 1), DarbouxSpace 1; ℝ⟯) ∧
          S.hamiltonianVectorField hn tFun = 0 ∧
          strictCocontactHamVF SCC hdim (tFun.comp ContMDiffMap.fst) ((0, 0, 1), (0 : ℝ)) ≠ 0) := by
  intro S hn hdim timeCLM tFun
  refine ⟨stdCosymplecticTheta1, neg_mextDeriv_stdCosymplecticTheta1, ?_⟩
  let hΘ := neg_mextDeriv_stdCosymplecticTheta1
  let SCC := cocontactizationOfExactCosymplectic hn S hΘ
  refine ⟨by simp [hdim],
    ⟨cocontactizationQuantomorphismLieEquiv hn S hΘ⟩,
    fun H ↦ ?_, ⟨_, reebTau_mem_strictCocontact_notMem_ham SCC hdim⟩, ?_⟩
  · have hR := cocontactization_reebEtaDeriv_comp_fst hn S hΘ H
    have heq := cocontactHamVF_eq_strictCocontactHamVF SCC hdim hR
    refine ⟨hR, heq, fun p ↦ ?_⟩
    rw [← heq]
    exact mfderiv_fst_cocontactHamVF_cocontactization hn S hΘ H p
  · have ht_comp : tFun = (ContMDiffMap.id : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯).comp
        ⟨fun x : DarbouxSpace 1 ↦ x.2.2, timeCLM.contMDiff⟩ :=
      ContMDiffMap.ext fun _ ↦ rfl
    have ht_center : tFun ∈ (isPoissonBracket_cosymplecticPoissonBracket S hn).poissonCenter := by
      rw [ht_comp]; exact stdCosymplectic_time_mem_poissonCenter 1 ContMDiffMap.id
    have ht_not_const :
        tFun ∉ Set.range (algebraMap ℝ C^∞⟮𝓘(ℝ, DarbouxSpace 1), DarbouxSpace 1; ℝ⟯) := by
      rintro ⟨c, hc⟩
      have h0 := congrArg (· ((0, 0, 0) : DarbouxSpace 1)) hc
      have h1 := congrArg (· ((0, 0, 1) : DarbouxSpace 1)) hc
      change c = 0 at h0; change c = 1 at h1; linarith
    have ht_cs0 : S.hamiltonianVectorField hn tFun = 0 := by
      ext x
      change S.hamiltonianVectorField hn tFun x = (0 : DarbouxSpace 1)
      have hvf := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) x)
        (S.hamiltonianVectorField_apply hn tFun x)
      rw [stdCosymplectic_hamiltonianVectorFieldAt] at hvf
      have hft : ∀ v : DarbouxSpace 1,
          mvfderiv 𝓘(ℝ, DarbouxSpace 1) tFun x v = timeCLM v := fun v ↦ by
        rw [mvfderiv_eq_fderiv]; change fderiv ℝ (⇑timeCLM) x v = _
        rw [timeCLM.fderiv]
      change S.hamiltonianVectorField hn tFun x = _ at hvf
      rw [hvf]
      simp_rw [hft]
      simp [timeCLM]
      rfl
    have ht_nz :
        strictCocontactHamVF SCC hdim (tFun.comp ContMDiffMap.fst) ((0, 0, 1), (0 : ℝ)) ≠ 0 := by
      intro h0
      have hR := cocontactization_reebEtaDeriv_comp_fst hn S hΘ tFun
      have hev := congrArg (fun α : C^∞⟮_, _; ℝ⟯ ↦ α ((0, 0, 1), (0 : ℝ)))
        (evalVectorField_eta_strictCocontactHamVF SCC hdim hR)
      rw [SmoothForm.evalVectorField_apply, h0, SmoothForm.degreeOneEquiv_apply_apply_vec,
        ContMDiffMap.coe_neg, Pi.neg_apply,
        (SCC.eta.1 _).map_coord_zero (0 : Fin 1) rfl] at hev
      change (0 : ℝ) = -(1 : ℝ) at hev
      norm_num at hev
    exact ⟨ht_center, ht_not_const, ht_cs0, ht_nz⟩

/-- **Case-1 Disproof & Sharp Repair for Table 5 Row 1**
(`main.tex:2110-2111` vs `\eqref{MV}` at `main.tex:628`):
on `(Fin 1 → ℝ) × (Fin 1 → ℝ)` with `stdSymplectic 1` and `H(q, p) = p₀`:
(1) static `mom1 = dq₀ ≠ 0` has `L_{X_H^s} mom1 = 0 ≠ mom1` (disproving `Π = L_{X_H} Π`);
(2) `mom2 = q₀ dq₀` has `L_{X_H^s} mom2 = dq₀`, so `(-L_{X_H^s} mom2)(0, 0)(∂_{q₀}) = -1 ≠ 1` and
    `mom2(0, 0)(∂_{q₀}) = 0 ≠ 1` (disproving the missing minus sign and missing time derivative);
(3) the time-dependent family `momT(s) = (q₀ - s) dq₀` solves the true momentum-Vlasov ODE
    `∂_s momT(s) = -L_{X_H^s} momT(s)` (`\eqref{MV}`). -/
theorem erratum_table5_symp_momentum_eq_witness :
    let E := (Fin 1 → ℝ) × (Fin 1 → ℝ)
    let hσ := (stdSymplectic_isSymplectic 1).isNondegenerate
    let dq0CLM : E →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))
    let dp0CLM : E →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))
    let H : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ := ⟨dp0CLM, dp0CLM.contMDiff⟩
    let q0Fun : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ := ⟨dq0CLM, dq0CLM.contMDiff⟩
    let mom1 : SmoothForm 𝓘(ℝ, E) E ℝ 1 :=
      SmoothForm.const (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) dq0CLM)
    let mom2 : SmoothForm 𝓘(ℝ, E) E ℝ 1 := q0Fun • mom1
    let momT : ℝ → SmoothForm 𝓘(ℝ, E) E ℝ 1 := fun s ↦ (q0Fun - ContMDiffMap.const s) • mom1
    let X := sympHamVF hσ H
    let v0 : Fin 1 → TangentSpace 𝓘(ℝ, E) (0 : E) := ![(fun _ ↦ 1, fun _ ↦ 0)]
    SmoothForm.lieDeriv X mom1 = 0 ∧ mom1.1 0 v0 = 1 ∧ SmoothForm.lieDeriv X mom1 ≠ mom1 ∧
      (-SmoothForm.lieDeriv X mom2).1 0 v0 = -1 ∧ (SmoothForm.lieDeriv X mom2).1 0 v0 = 1 ∧
      mom2.1 0 v0 = 0 ∧ (1 : ℝ) ≠ -1 ∧
      (∀ (s : ℝ) (x : E) (v : Fin 1 → TangentSpace 𝓘(ℝ, E) x),
        HasDerivAt (fun τ ↦ (momT τ).1 x v) ((-SmoothForm.lieDeriv X (momT s)).1 x v) s) := by
  intro E hσ dq0CLM dp0CLM H q0Fun mom1 mom2 momT X v0
  have hX : ∀ y : E, X y = (fun _ ↦ 1, fun _ ↦ 0) := fun y ↦ by
    have hs := stdSymplectic_hamiltonianVectorField_apply 1 H y
    change (stdSymplectic 1).hamiltonianVectorField H y = _ at hs
    have hX' : X y = (stdSymplectic 1).hamiltonianVectorField H y := by
      rw [sympHamVF_apply]
    rw [hX', hs]
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · fin_cases i
      change fderiv ℝ (⇑dp0CLM) y (0, Pi.single 0 1) = 1
      rw [dp0CLM.fderiv]
      change (Pi.single 0 (1 : ℝ) : Fin 1 → ℝ) 0 = 1
      simp
    · fin_cases i
      change -fderiv ℝ (⇑dp0CLM) y (Pi.single 0 1, 0) = 0
      rw [dp0CLM.fderiv]
      change -(0 : Fin 1 → ℝ) 0 = 0
      simp
  have hint : mom1.interior X = SmoothForm.ofFunction (1 : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) := by
    apply Subtype.ext; funext y; ext u
    rw [SmoothForm.interior_apply, SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply,
      SmoothForm.const_apply]
    change dq0CLM (X y) = (1 : ℝ)
    rw [hX y]; rfl
  have hL1 : SmoothForm.lieDeriv X mom1 = 0 := by
    rw [SmoothForm.lieDeriv_eq_mextDeriv_interior_of_isClosed _ (SmoothForm.isClosed_const _),
      hint, ← SmoothForm.extDerivDerivation_apply, Derivation.map_one_eq_zero]
  have hder_q : vectorFieldDerivation X q0Fun = 1 := ContMDiffMap.ext fun y ↦ by
    rw [ContMDiffSection.vectorFieldDerivation_apply_apply, mvfderiv_eq_fderiv]
    change fderiv ℝ (⇑dq0CLM) y (X y) = 1
    rw [dq0CLM.fderiv, hX y]; rfl
  have hL2 : SmoothForm.lieDeriv X mom2 = mom1 := by
    dsimp only [mom2]
    rw [SmoothForm.lieDeriv_smul_contMDiffMap, hL1, smul_zero, zero_add, hder_q, one_smul]
  have hmom10 : mom1.1 0 v0 = 1 := by
    rw [SmoothForm.const_apply]
    rfl
  have hmom20 : mom2.1 0 v0 = 0 := by
    rw [SmoothForm.smul_contMDiffMap_apply]
    change dq0CLM 0 * mom1.1 0 v0 = 0
    simp [dq0CLM]
  have hne : SmoothForm.lieDeriv X mom1 ≠ mom1 := fun h ↦ by
    have h0 := congrArg (fun φ : SmoothForm 𝓘(ℝ, E) E ℝ 1 ↦ φ.1 0 v0) h
    rw [hL1, hmom10] at h0
    exact zero_ne_one h0
  refine ⟨hL1, hmom10, hne, by simp [hL2, hmom10], by simp [hL2, hmom10], hmom20, by norm_num, ?_⟩
  intro s x v
  have hder_c : vectorFieldDerivation X (ContMDiffMap.const s) = 0 := ContMDiffMap.ext fun y ↦ by
    rw [ContMDiffSection.vectorFieldDerivation_apply_apply, mvfderiv_eq_fderiv]
    change fderiv ℝ (fun _ : E ↦ s) y (X y) = 0
    rw [fderiv_fun_const]; rfl
  have hLs : SmoothForm.lieDeriv X (momT s) = mom1 := by
    dsimp only [momT]
    rw [SmoothForm.lieDeriv_smul_contMDiffMap, hL1, smul_zero, zero_add, map_sub, hder_q,
      hder_c, sub_zero, one_smul]
  rw [hLs, SmoothForm.neg_toRoughForm, Pi.neg_apply, ContinuousAlternatingMap.neg_apply]
  have hfun : (fun τ ↦ (momT τ).1 x v) = fun τ ↦ (q0Fun x - τ) * mom1.1 x v := by
    funext τ
    rw [SmoothForm.smul_contMDiffMap_apply]
    rfl
  rw [hfun]
  have hd : HasDerivAt (fun τ ↦ (q0Fun x - τ) * mom1.1 x v) ((0 - 1) * mom1.1 x v) s :=
    ((hasDerivAt_const s (q0Fun x)).sub (hasDerivAt_id s)).mul_const (mom1.1 x v)
  simpa using hd

/-- **Case-1 Disproof & Sharp Repair for Table 5 Row 2**
(`main.tex:2112` vs `\eqref{den-cos}` at `main.tex:593`):
on `DarbouxSpace 1` with `S = stdCosymplectic 1` and `piBar = t • τ`,
`cosympMomentumToDensity S hn piBar 0 = 0` (`div(♯_{Λ^{cs}} piBar) 0 = 0`) and
`R^τ⟨piBar, R^τ⟩ 0 = 1`, so `div(♯^{cs} piBar) 0 = 1`, proving the repaired formula
(`-`, `1 - 1 = 0`) matches `\bar{\Phi}^*`, whereas the printed `+` gives `1 + 1 = 2 ≠ 0`. -/
theorem erratum_table5_cosymp_density_sign_witness :
    let S := stdCosymplectic 1
    let hn := finrank_darbouxSpace 1
    let timeCLM : DarbouxSpace 1 →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × ℝ))
    let zFun : C^∞⟮𝓘(ℝ, DarbouxSpace 1), DarbouxSpace 1; ℝ⟯ :=
      ⟨timeCLM, timeCLM.contMDiff⟩
    let piBar : SmoothForm 𝓘(ℝ, DarbouxSpace 1) (DarbouxSpace 1) ℝ 1 := zFun • S.oneForm
    let divSharp := (cosymplecticVolumeTopForm S).div hn
      (cosymplecticVolumeTopForm_apply_ne_zero S hn) (cosympSharp S hn piBar)
    let reebPairing := vectorFieldDerivation (S.reeb hn)
      (SmoothForm.evalVectorField piBar (S.reeb hn))
    cosympMomentumToDensity S hn piBar 0 = 0 ∧
      divSharp 0 = 1 ∧ reebPairing 0 = 1 ∧
      divSharp 0 - reebPairing 0 = cosympMomentumToDensity S hn piBar 0 ∧
      divSharp 0 + reebPairing 0 = 2 ∧
      cosympMomentumToDensity S hn piBar 0 ≠ divSharp 0 + reebPairing 0 := by
  intro S hn timeCLM zFun piBar divSharp reebPairing
  have hPhi0 : cosympMomentumToDensity S hn piBar 0 = 0 := by
    rw [stdCosymplectic_momentumToDensity_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hq : (fun y : DarbouxSpace 1 ↦ piBar.1 y ![(Pi.single i (1 : ℝ), 0, 0)]) = 0 :=
      funext fun y ↦ by
        have hval : (stdCosymplectic 1).oneForm.1 y
            ![((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm
              (Pi.single i (1 : ℝ), 0, 0))] = 0 := by
          rw [stdCosymplectic_oneForm_apply, ContinuousLinearEquiv.apply_symm_apply]
        have hval' : (stdCosymplectic 1).oneForm.1 y ![(Pi.single i (1 : ℝ), 0, 0)] = 0 := hval
        rw [SmoothForm.smul_contMDiffMap_apply]
        change zFun y * (stdCosymplectic 1).oneForm.1 y ![(Pi.single i (1 : ℝ), 0, 0)] = 0
        rw [hval', mul_zero]
    have hp : (fun y : DarbouxSpace 1 ↦ piBar.1 y ![(0, Pi.single i (1 : ℝ), 0)]) = 0 :=
      funext fun y ↦ by
        have hval : (stdCosymplectic 1).oneForm.1 y
            ![((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm
              (0, Pi.single i (1 : ℝ), 0))] = 0 := by
          rw [stdCosymplectic_oneForm_apply, ContinuousLinearEquiv.apply_symm_apply]
        have hval' : (stdCosymplectic 1).oneForm.1 y ![(0, Pi.single i (1 : ℝ), 0)] = 0 := hval
        rw [SmoothForm.smul_contMDiffMap_apply]
        change zFun y * (stdCosymplectic 1).oneForm.1 y ![(0, Pi.single i (1 : ℝ), 0)] = 0
        rw [hval', mul_zero]
    rw [hp, hq]
    simp
  have hev : SmoothForm.evalVectorField piBar (S.reeb hn) = zFun := by
    dsimp only [piBar]
    rw [SmoothForm.evalVectorField_smul_contMDiffMap_left, evalVectorField_oneForm_reeb, mul_one]
  have hR1 : reebPairing 0 = 1 := by
    dsimp only [reebPairing]
    rw [hev, ContMDiffSection.vectorFieldDerivation_apply_apply,
      CosymplecticStructure.reeb_apply, stdCosymplectic_reebAt, mvfderiv_eq_fderiv]
    change fderiv ℝ (⇑timeCLM) 0 (0, 0, 1) = 1
    rw [timeCLM.fderiv]; rfl
  have hdiv1 : divSharp 0 = 1 := by
    have h0 := congrArg (· (0 : DarbouxSpace 1)) (cosympMomentumToDensity_apply S hn piBar)
    rw [ContMDiffMap.coe_sub, Pi.sub_apply, hPhi0] at h0
    change 0 = divSharp 0 - reebPairing 0 at h0
    linarith
  refine ⟨hPhi0, hdiv1, hR1, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith

/-- **Case-1 Disproof & Sharp Repair for Cocontact Density Dual (`main.tex:1933`)**:
on `CocontactDarbouxSpace 1` (`n = 1`) with `H(t, q, p, z) = z`, `f = 1`, `x₀ = 0`:
`\bar{\Xi}^*_{X_H^{cc}}(f)(0) = {H, f}^{cc}(0) + (n + 2) f(0) R^η(H)(0) = -div(f X_H^{cc})(0) = 2`,
whereas the printed formula `{H, f}^{cc} - (n + 2) f` (`main.tex:1933`) yields `-4 ≠ 2`. -/
theorem erratum_cocontact_density_dual_witness :
    let S := stdCocontact 1
    let hn := finrank_cocontactDarbouxSpace 1
    let zCLM : CocontactDarbouxSpace 1 →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ℝ).comp
        ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ)))
    let H : C^∞⟮𝓘(ℝ, CocontactDarbouxSpace 1), CocontactDarbouxSpace 1; ℝ⟯ :=
      ⟨zCLM, zCLM.contMDiff⟩
    let f : C^∞⟮𝓘(ℝ, CocontactDarbouxSpace 1), CocontactDarbouxSpace 1; ℝ⟯ := 1
    let x₀ : CocontactDarbouxSpace 1 := 0
    cocontactDensityDualAction S hn H f x₀ = 2 ∧
      -(cocontactSignedVolume S).div hn (cocontactSignedVolume_apply_ne_zero S)
        (f • cocontactHamVF S hn H) x₀ = 2 ∧
      cocontactJacobiBracket S hn H f x₀ - ((1 : ℕ) + 2 : ℝ) * f x₀ = -4 ∧
      cocontactDensityDualAction S hn H f x₀ ≠
        cocontactJacobiBracket S hn H f x₀ - ((1 : ℕ) + 2 : ℝ) * f x₀ := by
  intro S hn zCLM H f x₀
  have hR : reebEtaDeriv S hn H x₀ = 1 := by
    rw [stdCocontact_reebEtaDeriv_apply]
    change fderiv ℝ (⇑zCLM) 0 (0, 0, 0, 1) = 1
    rw [zCLM.fderiv]; rfl
  have hfx : f x₀ = 1 := rfl
  have hbr : cocontactJacobiBracket S hn H f x₀ = -1 := by
    rw [stdCocontact_jacobiBracket_apply]
    have hf0 : ∀ v, fderiv ℝ (⇑f) x₀ v = 0 := fun v ↦ by
      change fderiv ℝ (fun _ : CocontactDarbouxSpace 1 ↦ (1 : ℝ)) x₀ v = 0
      rw [fderiv_fun_const]; rfl
    have hH0 : fderiv ℝ (⇑H) x₀ (0, 0, 0, 1) = 1 := by
      change fderiv ℝ (⇑zCLM) 0 (0, 0, 0, 1) = 1
      rw [zCLM.fderiv]; rfl
    have hHx : H x₀ = 0 := rfl
    simp [hf0, hH0, hHx, hfx]
  have htrue : cocontactDensityDualAction S hn H f x₀ = 2 := by
    rw [cocontactDensityDualAction_apply, hbr, hR, hfx]
    norm_num
  have hdiv : -(cocontactSignedVolume S).div hn (cocontactSignedVolume_apply_ne_zero S)
      (f • cocontactHamVF S hn H) x₀ = 2 := by
    have h := congrArg (· x₀) (cocontactDensityDualAction_eq_neg_div_smul S hn H f)
    rw [ContMDiffMap.coe_neg, Pi.neg_apply, htrue] at h
    exact h.symm
  have hprinted : cocontactJacobiBracket S hn H f x₀ - ((1 : ℕ) + 2 : ℝ) * f x₀ = -4 := by
    rw [hbr, hfx]
    norm_num
  exact ⟨htrue, hdiv, hprinted, by linarith⟩

/-- **Case-1 Disproof & Sharp Repair for Cocontact Density Lie–Poisson PDE (`main.tex:1937, 2120`
vs `\eqref{LP-cont-Psi}` `main.tex:1941-1942`)**:
(1) for `(q₀, p₀)` at `0`, the Darboux PDE `stdCocontact_density_vlasov_iff` /
    `cocontactDensityDualAction` yields `fdot = +1`, whereas `-{H, f}^{cc} + (n+2) f R^η(H)` yields
    `-1` (`1 ≠ -1`);
(2) for `(z, 1)` at `0`, `stdCocontact_density_vlasov_iff` / `cocontactDensityDualAction` yields
    `fdot = 2`, whereas `-{H, f}^{cc} + (n+2) f R^η(H)` yields `4` (`2 ≠ 4`). -/
theorem erratum_cocontact_density_pde_sign_witness :
    let S := stdCocontact 1
    let hn := finrank_cocontactDarbouxSpace 1
    let q0CLM : CocontactDarbouxSpace 1 →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj 0).comp
        ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ _))
    let p0CLM : CocontactDarbouxSpace 1 →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj 0).comp
        ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ℝ).comp
          ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ _)))
    let zCLM : CocontactDarbouxSpace 1 →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ℝ).comp
        ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ _))
    let H₁ : C^∞⟮𝓘(ℝ, CocontactDarbouxSpace 1), CocontactDarbouxSpace 1; ℝ⟯ :=
      ⟨q0CLM, q0CLM.contMDiff⟩
    let f₁ : C^∞⟮𝓘(ℝ, CocontactDarbouxSpace 1), CocontactDarbouxSpace 1; ℝ⟯ :=
      ⟨p0CLM, p0CLM.contMDiff⟩
    let H₂ : C^∞⟮𝓘(ℝ, CocontactDarbouxSpace 1), CocontactDarbouxSpace 1; ℝ⟯ :=
      ⟨zCLM, zCLM.contMDiff⟩
    let f₂ : C^∞⟮𝓘(ℝ, CocontactDarbouxSpace 1), CocontactDarbouxSpace 1; ℝ⟯ := 1
    (cocontactDensityDualAction S hn H₁ f₁ 0 = 1 ∧
      (1 : ℝ) + ∑ i : Fin 1,
          (fderiv ℝ H₁ 0 (0, 0, Pi.single i 1, 0) * fderiv ℝ f₁ 0 (0, Pi.single i 1, 0, 0) -
            fderiv ℝ H₁ 0 (0, Pi.single i 1, 0, 0) * fderiv ℝ f₁ 0 (0, 0, Pi.single i 1, 0)) =
        ∑ i : Fin 1, (0 : CocontactDarbouxSpace 1).2.2.1 i *
            (fderiv ℝ f₁ 0 (0, 0, Pi.single i 1, 0) * fderiv ℝ H₁ 0 (0, 0, 0, 1) -
              fderiv ℝ H₁ 0 (0, 0, Pi.single i 1, 0) * fderiv ℝ f₁ 0 (0, 0, 0, 1)) +
          ((1 : ℕ) + 1 : ℝ) * f₁ 0 * fderiv ℝ H₁ 0 (0, 0, 0, 1) +
          fderiv ℝ f₁ 0 (0, 0, 0, 1) * H₁ 0 ∧
      -(cocontactJacobiBracket S hn H₁ f₁ 0) +
        ((1 : ℕ) + 2 : ℝ) * f₁ 0 * reebEtaDeriv S hn H₁ 0 = -1 ∧
      cocontactDensityDualAction S hn H₁ f₁ 0 ≠
        -(cocontactJacobiBracket S hn H₁ f₁ 0) +
          ((1 : ℕ) + 2 : ℝ) * f₁ 0 * reebEtaDeriv S hn H₁ 0) ∧
    (cocontactDensityDualAction S hn H₂ f₂ 0 = 2 ∧
      (2 : ℝ) + ∑ i : Fin 1,
          (fderiv ℝ H₂ 0 (0, 0, Pi.single i 1, 0) * fderiv ℝ f₂ 0 (0, Pi.single i 1, 0, 0) -
            fderiv ℝ H₂ 0 (0, Pi.single i 1, 0, 0) * fderiv ℝ f₂ 0 (0, 0, Pi.single i 1, 0)) =
        ∑ i : Fin 1, (0 : CocontactDarbouxSpace 1).2.2.1 i *
            (fderiv ℝ f₂ 0 (0, 0, Pi.single i 1, 0) * fderiv ℝ H₂ 0 (0, 0, 0, 1) -
              fderiv ℝ H₂ 0 (0, 0, Pi.single i 1, 0) * fderiv ℝ f₂ 0 (0, 0, 0, 1)) +
          ((1 : ℕ) + 1 : ℝ) * f₂ 0 * fderiv ℝ H₂ 0 (0, 0, 0, 1) +
          fderiv ℝ f₂ 0 (0, 0, 0, 1) * H₂ 0 ∧
      -(cocontactJacobiBracket S hn H₂ f₂ 0) +
        ((1 : ℕ) + 2 : ℝ) * f₂ 0 * reebEtaDeriv S hn H₂ 0 = 4 ∧
      cocontactDensityDualAction S hn H₂ f₂ 0 ≠
        -(cocontactJacobiBracket S hn H₂ f₂ 0) +
          ((1 : ℕ) + 2 : ℝ) * f₂ 0 * reebEtaDeriv S hn H₂ 0) := by
  intro S hn q0CLM p0CLM zCLM H₁ f₁ H₂ f₂
  have hq_f : ∀ v, fderiv ℝ (⇑H₁) 0 v = q0CLM v := fun v ↦ by
    change fderiv ℝ (⇑q0CLM) 0 v = _; rw [q0CLM.fderiv]
  have hp_f : ∀ v, fderiv ℝ (⇑f₁) 0 v = p0CLM v := fun v ↦ by
    change fderiv ℝ (⇑p0CLM) 0 v = _; rw [p0CLM.fderiv]
  have hz_f : ∀ v, fderiv ℝ (⇑H₂) 0 v = zCLM v := fun v ↦ by
    change fderiv ℝ (⇑zCLM) 0 v = _; rw [zCLM.fderiv]
  have hf2_f : ∀ v, fderiv ℝ (⇑f₂) 0 v = 0 := fun v ↦ by
    change fderiv ℝ (fun _ : CocontactDarbouxSpace 1 ↦ (1 : ℝ)) 0 v = 0
    rw [fderiv_fun_const]; rfl
  have hR1 : reebEtaDeriv S hn H₁ 0 = 0 := by
    rw [stdCocontact_reebEtaDeriv_apply, hq_f]; simp [q0CLM]
  have hbr1 : cocontactJacobiBracket S hn H₁ f₁ 0 = 1 := by
    rw [stdCocontact_jacobiBracket_apply]
    simp [hq_f, hp_f, q0CLM, p0CLM, Pi.single_apply]
  have hd1 : cocontactDensityDualAction S hn H₁ f₁ 0 = 1 := by
    rw [cocontactDensityDualAction_apply, hbr1, hR1]; ring
  have hpde1 := (stdCocontact_density_vlasov_iff 1 H₁ f₁ 0 1).mp hd1.symm
  have hR2 : reebEtaDeriv S hn H₂ 0 = 1 := by
    rw [stdCocontact_reebEtaDeriv_apply, hz_f]; simp [zCLM]
  have hf20 : f₂ 0 = 1 := rfl
  have hbr2 : cocontactJacobiBracket S hn H₂ f₂ 0 = -1 := by
    rw [stdCocontact_jacobiBracket_apply]
    have hH20 : H₂ 0 = 0 := rfl
    simp [hz_f, hf2_f, hH20, hf20, zCLM]
  have hd2 : cocontactDensityDualAction S hn H₂ f₂ 0 = 2 := by
    rw [cocontactDensityDualAction_apply, hbr2, hR2, hf20]; norm_num
  have hpde2 := (stdCocontact_density_vlasov_iff 1 H₂ f₂ 0 2).mp hd2.symm
  refine ⟨⟨hd1, hpde1, ?_, ?_⟩, ⟨hd2, hpde2, ?_, ?_⟩⟩
  · rw [hbr1, hR1]; simp
  · rw [hd1, hbr1, hR1]; norm_num
  · rw [hbr2, hR2, hf20]; norm_num
  · rw [hd2, hbr2, hR2, hf20]; norm_num

/-- **Case-1 Disproof & Sharp Repair for Contact Density Dual (`main.tex:1959`)**:
on `DarbouxSpace 1` (`n = 1`) with `stdContactOneForm 1`, `H(q, p, z) = z`, `f = 1`, `x₀ = 0`:
`\Xi^*_{X_H^c}(f)(0) = {H, f}^c(0) + (n + 2) f(0) R^η(H)(0) = -div(f X_H^c)(0) = 2`, whereas
the printed formula `{H, f}^c - (n + 2) f` (`main.tex:1959`) yields `-4 ≠ 2`. -/
theorem erratum_contact_density_dual_witness :
    let hη := isContactForm_stdContactOneForm 1
    let hn := finrank_darbouxSpace 1
    let timeCLM : DarbouxSpace 1 →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × ℝ))
    let H : C^∞⟮𝓘(ℝ, DarbouxSpace 1), DarbouxSpace 1; ℝ⟯ :=
      ⟨timeCLM, timeCLM.contMDiff⟩
    let f : C^∞⟮𝓘(ℝ, DarbouxSpace 1), DarbouxSpace 1; ℝ⟯ := 1
    let x₀ : DarbouxSpace 1 := 0
    contactDensityDualAction hη hn H f x₀ = 2 ∧
      -(contactSignedVolume (stdContactOneForm 1) 1).div (hn.trans (Nat.add_comm _ _))
        (contactSignedVolume_apply_ne_zero hη hn) (f • contactHamVF hη H) x₀ = 2 ∧
      contactJacobiBracket hη H f x₀ - ((1 : ℕ) + 2 : ℝ) * f x₀ = -4 ∧
      contactDensityDualAction hη hn H f x₀ ≠
        contactJacobiBracket hη H f x₀ - ((1 : ℕ) + 2 : ℝ) * f x₀ := by
  intro hη hn timeCLM H f x₀
  have hR : reebDeriv hη H x₀ = 1 := by
    rw [stdContact_reebDeriv_apply]
    change fderiv ℝ (⇑timeCLM) 0 (0, 0, 1) = 1
    rw [timeCLM.fderiv]; rfl
  have hfx : f x₀ = 1 := rfl
  have hbr : contactJacobiBracket hη H f x₀ = -1 := by
    rw [stdContact_jacobiBracket_apply]
    have hf0 : ∀ v, fderiv ℝ (⇑f) x₀ v = 0 := fun v ↦ by
      change fderiv ℝ (fun _ : DarbouxSpace 1 ↦ (1 : ℝ)) x₀ v = 0
      rw [fderiv_fun_const]; rfl
    have hH0 : fderiv ℝ (⇑H) x₀ (0, 0, 1) = 1 := by
      change fderiv ℝ (⇑timeCLM) 0 (0, 0, 1) = 1
      rw [timeCLM.fderiv]; rfl
    have hHx : H x₀ = 0 := rfl
    simp [hf0, hH0, hHx, hfx]
  have htrue : contactDensityDualAction hη hn H f x₀ = 2 := by
    rw [contactDensityDualAction_apply, hbr, hR, hfx]; norm_num
  have hdiv : -(contactSignedVolume (stdContactOneForm 1) 1).div (hn.trans (Nat.add_comm _ _))
      (contactSignedVolume_apply_ne_zero hη hn) (f • contactHamVF hη H) x₀ = 2 := by
    have h := congrArg (· x₀) (contactDensityDualAction_eq_neg_div_smul hη hn H f)
    rw [ContMDiffMap.coe_neg, Pi.neg_apply, htrue] at h
    exact h.symm
  have hprinted : contactJacobiBracket hη H f x₀ - ((1 : ℕ) + 2 : ℝ) * f x₀ = -4 := by
    rw [hbr, hfx]; norm_num
  exact ⟨htrue, hdiv, hprinted, by linarith⟩

/-- **Case-1 Disproof & Sharp Repair for Contact Density Lie–Poisson PDE (`main.tex:1963, 2116`
vs `\eqref{LP-cont-Psi-}` `main.tex:1967-1968`)**:
on `DarbouxSpace 1` (`n = 1`) with `stdContactOneForm 1`:
(1) for `(q₀, p₀)` at `0`, `stdContact_density_vlasov_iff` / `contactDensityDualAction` yields `+1`
    whereas `-{H, f}^c + (n+2) f R^η(H)` yields `-1` (`1 ≠ -1`);
(2) for `(z, 1)` at `0`, `stdContact_density_vlasov_iff` / `contactDensityDualAction` yields `2`
    whereas `-{H, f}^c + (n+2) f R^η(H)` yields `4` (`2 ≠ 4`). -/
theorem erratum_contact_density_pde_sign_witness :
    let hη := isContactForm_stdContactOneForm 1
    let hn := finrank_darbouxSpace 1
    let dq0CLM : DarbouxSpace 1 →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj 0).comp
        (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × ℝ))
    let dp0CLM : DarbouxSpace 1 →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj 0).comp
        ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ℝ).comp
          (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × ℝ)))
    let timeCLM : DarbouxSpace 1 →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × ℝ))
    let H₁ : C^∞⟮𝓘(ℝ, DarbouxSpace 1), DarbouxSpace 1; ℝ⟯ :=
      ⟨dq0CLM, dq0CLM.contMDiff⟩
    let f₁ : C^∞⟮𝓘(ℝ, DarbouxSpace 1), DarbouxSpace 1; ℝ⟯ :=
      ⟨dp0CLM, dp0CLM.contMDiff⟩
    let H₂ : C^∞⟮𝓘(ℝ, DarbouxSpace 1), DarbouxSpace 1; ℝ⟯ :=
      ⟨timeCLM, timeCLM.contMDiff⟩
    let f₂ : C^∞⟮𝓘(ℝ, DarbouxSpace 1), DarbouxSpace 1; ℝ⟯ := 1
    (contactDensityDualAction hη hn H₁ f₁ 0 = 1 ∧
      (1 : ℝ) + ∑ i : Fin 1,
          (fderiv ℝ H₁ 0 (0, Pi.single i 1, 0) * fderiv ℝ f₁ 0 (Pi.single i 1, 0, 0) -
            fderiv ℝ H₁ 0 (Pi.single i 1, 0, 0) * fderiv ℝ f₁ 0 (0, Pi.single i 1, 0)) =
        ∑ i : Fin 1, (0 : DarbouxSpace 1).2.1 i *
            (fderiv ℝ f₁ 0 (0, Pi.single i 1, 0) * fderiv ℝ H₁ 0 (0, 0, 1) -
              fderiv ℝ H₁ 0 (0, Pi.single i 1, 0) * fderiv ℝ f₁ 0 (0, 0, 1)) +
          ((1 : ℕ) + 1 : ℝ) * f₁ 0 * fderiv ℝ H₁ 0 (0, 0, 1) +
          fderiv ℝ f₁ 0 (0, 0, 1) * H₁ 0 ∧
      -(contactJacobiBracket hη H₁ f₁ 0) +
        ((1 : ℕ) + 2 : ℝ) * f₁ 0 * reebDeriv hη H₁ 0 = -1 ∧
      contactDensityDualAction hη hn H₁ f₁ 0 ≠
        -(contactJacobiBracket hη H₁ f₁ 0) +
          ((1 : ℕ) + 2 : ℝ) * f₁ 0 * reebDeriv hη H₁ 0) ∧
    (contactDensityDualAction hη hn H₂ f₂ 0 = 2 ∧
      (2 : ℝ) + ∑ i : Fin 1,
          (fderiv ℝ H₂ 0 (0, Pi.single i 1, 0) * fderiv ℝ f₂ 0 (Pi.single i 1, 0, 0) -
            fderiv ℝ H₂ 0 (Pi.single i 1, 0, 0) * fderiv ℝ f₂ 0 (0, Pi.single i 1, 0)) =
        ∑ i : Fin 1, (0 : DarbouxSpace 1).2.1 i *
            (fderiv ℝ f₂ 0 (0, Pi.single i 1, 0) * fderiv ℝ H₂ 0 (0, 0, 1) -
              fderiv ℝ H₂ 0 (0, Pi.single i 1, 0) * fderiv ℝ f₂ 0 (0, 0, 1)) +
          ((1 : ℕ) + 1 : ℝ) * f₂ 0 * fderiv ℝ H₂ 0 (0, 0, 1) +
          fderiv ℝ f₂ 0 (0, 0, 1) * H₂ 0 ∧
      -(contactJacobiBracket hη H₂ f₂ 0) +
        ((1 : ℕ) + 2 : ℝ) * f₂ 0 * reebDeriv hη H₂ 0 = 4 ∧
      contactDensityDualAction hη hn H₂ f₂ 0 ≠
        -(contactJacobiBracket hη H₂ f₂ 0) +
          ((1 : ℕ) + 2 : ℝ) * f₂ 0 * reebDeriv hη H₂ 0) := by
  intro hη hn dq0CLM dp0CLM timeCLM H₁ f₁ H₂ f₂
  have hq_f : ∀ v, fderiv ℝ (⇑H₁) 0 v = dq0CLM v := fun v ↦ by
    change fderiv ℝ (⇑dq0CLM) 0 v = _; rw [dq0CLM.fderiv]
  have hp_f : ∀ v, fderiv ℝ (⇑f₁) 0 v = dp0CLM v := fun v ↦ by
    change fderiv ℝ (⇑dp0CLM) 0 v = _; rw [dp0CLM.fderiv]
  have hz_f : ∀ v, fderiv ℝ (⇑H₂) 0 v = timeCLM v := fun v ↦ by
    change fderiv ℝ (⇑timeCLM) 0 v = _; rw [timeCLM.fderiv]
  have hf2_f : ∀ v, fderiv ℝ (⇑f₂) 0 v = 0 := fun v ↦ by
    change fderiv ℝ (fun _ : DarbouxSpace 1 ↦ (1 : ℝ)) 0 v = 0
    rw [fderiv_fun_const]; rfl
  have hR1 : reebDeriv hη H₁ 0 = 0 := by
    rw [stdContact_reebDeriv_apply, hq_f]; simp [dq0CLM]
  have hbr1 : contactJacobiBracket hη H₁ f₁ 0 = 1 := by
    rw [stdContact_jacobiBracket_apply]
    simp [hq_f, hp_f, dq0CLM, dp0CLM, Pi.single_apply]
  have hd1 : contactDensityDualAction hη hn H₁ f₁ 0 = 1 := by
    rw [contactDensityDualAction_apply, hbr1, hR1]; ring
  have hpde1 := (stdContact_density_vlasov_iff 1 H₁ f₁ 0 1).mp hd1.symm
  have hR2 : reebDeriv hη H₂ 0 = 1 := by
    rw [stdContact_reebDeriv_apply, hz_f]; simp [timeCLM]
  have hf20 : f₂ 0 = 1 := rfl
  have hbr2 : contactJacobiBracket hη H₂ f₂ 0 = -1 := by
    rw [stdContact_jacobiBracket_apply]
    have hH20 : H₂ 0 = 0 := rfl
    simp [hz_f, hf2_f, hH20, hf20, timeCLM]
  have hd2 : contactDensityDualAction hη hn H₂ f₂ 0 = 2 := by
    rw [contactDensityDualAction_apply, hbr2, hR2, hf20]; norm_num
  have hpde2 := (stdContact_density_vlasov_iff 1 H₂ f₂ 0 2).mp hd2.symm
  refine ⟨⟨hd1, hpde1, ?_, ?_⟩, ⟨hd2, hpde2, ?_, ?_⟩⟩
  · rw [hbr1, hR1]; simp
  · rw [hd1, hbr1, hR1]; norm_num
  · rw [hbr2, hR2, hf20]; norm_num
  · rw [hd2, hbr2, hR2, hf20]; norm_num

end Case1ErrataWitnesses

end Papers.arxiv_2308_10336
end
