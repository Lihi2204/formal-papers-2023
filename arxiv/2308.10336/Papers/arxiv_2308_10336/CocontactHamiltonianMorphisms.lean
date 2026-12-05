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

public import Papers.arxiv_2308_10336.CocontactHamiltonian

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.Localized

/-! # Cocontact Hamiltonian Lie Isomorphism and Darboux Dynamics

Formalizes the remainder of Section 3.3 of `arXiv:2308.10336`:
1. Lie bracket identity `[X_F^{cc}, X_H^{cc}] = -X_{{F, H}^{cc}}^{cc}` (`\eqref{jac-cc}`),
   Jacobi and Schouten–Jacobi properties of `{·, ·}^{cc}` and `(Λ^{cc}, R^η)`, Lie isomorphism
   `\bar{\Psi} : (C^∞(N̄), {·, ·}^{cc}) ≃ₗ⁅ℝ⁆ (X_{cc-ham}(N̄), -[·, ·])` (`\eqref{bar-psi}`),
   identifications with `paperJacobiHamVF` and `almostPoissonHamVF`, and strict bracket
   `[ξ_F^{cc}, ξ_H^{cc}] = -ξ_{{F, H}^{cc}}^{cc}`.
2. Darboux coordinate formulas and Hamilton's equations for `X_H^{cc}`, `E_H^{cc}`, and `ξ_H^{cc}`
   on `CocontactDarbouxSpace n` (`\eqref{con-dyn-}`–`\eqref{conham}`). -/

public section
noncomputable section

namespace Papers.arxiv_2308_10336

open Bundle Filter Manifold Module TauCeti VectorField CocontactGeometry
open scoped ContDiff Manifold Topology

/-! ### Lie Bracket, Jacobi Identity, and `\bar{\Psi}` Isomorphism -/

section BracketAndJacobi

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} (S : CocontactStructure I M n) (hn : finrank ℝ E = 2 * n + 2)

omit [FiniteDimensional ℝ E] in
private lemma mextDerivₗ_ofFunction_mul (f g : C^∞⟮I, M; ℝ⟯) :
    mextDerivₗ I 0 (SmoothForm.ofFunction (f * g)) =
      f • mextDerivₗ I 0 (SmoothForm.ofFunction g) +
        g • mextDerivₗ I 0 (SmoothForm.ofFunction f) := by
  simpa only [SmoothForm.extDerivDerivation_apply] using
    SmoothForm.extDerivDerivation.leibniz f g

private lemma cocontactAPBideriv_skew (F H : C^∞⟮I, M; ℝ⟯) :
    cocontactAPBideriv S hn F H = -cocontactAPBideriv S hn H F :=
  (isAlternatingBiderivation_cocontactAPBideriv S hn).skew F H

private lemma cocontactJacobiBracket_skew (F H : C^∞⟮I, M; ℝ⟯) :
    cocontactJacobiBracket S hn F H = -cocontactJacobiBracket S hn H F := by
  ext x; simp only [cocontactJacobiBracket_apply, ContMDiffMap.coe_neg, Pi.neg_apply]
  have hskew := congrArg (· x) (cocontactAPBideriv_skew S hn F H)
  rw [ContMDiffMap.coe_neg, Pi.neg_apply] at hskew; rw [hskew]; ring

private lemma mextDeriv_ofFunction_interior_cocontactHamVF (F H : C^∞⟮I, M; ℝ⟯) :
    (mextDerivₗ I 0 (SmoothForm.ofFunction H)).interior (cocontactHamVF S hn F) =
      SmoothForm.ofFunction (cocontactJacobiBracket S hn H F - H * reebEtaDeriv S hn F) := by
  apply Subtype.ext; funext x; ext u
  rw [SmoothForm.interior_apply, mextDerivₗ_apply, SmoothForm.coe_ofFunction,
    mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    Matrix.cons_val_zero, SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply,
    ← ContMDiffSection.vectorFieldDerivation_apply_apply]
  exact congrArg (· x) (vectorFieldDerivation_cocontactHamVF S hn H F)

private lemma interior_mextDeriv_eta_mlieBracket_cocontactHamVF (F H : C^∞⟮I, M; ℝ⟯) :
    SmoothTwoForm.interiorₗ (mextDerivₗ I 1 S.eta)
        ((LieAlgebroid.tangent I M).bracket (cocontactHamVF S hn F) (cocontactHamVF S hn H)) =
      -mextDerivₗ I 0 (SmoothForm.ofFunction (cocontactJacobiBracket S hn F H)) +
        (vectorFieldDerivation (cocontactHamVF S hn H) (reebEtaDeriv S hn F) -
          vectorFieldDerivation (cocontactHamVF S hn F) (reebEtaDeriv S hn H)) • S.eta +
        (reebEtaDeriv S hn H * reebTauDeriv S hn F -
          reebEtaDeriv S hn F * reebTauDeriv S hn H -
          vectorFieldDerivation (cocontactHamVF S hn F) (reebTauDeriv S hn H) +
          vectorFieldDerivation (cocontactHamVF S hn H) (reebTauDeriv S hn F)) • S.tau := by
  let X := cocontactHamVF S hn F
  let Y := cocontactHamVF S hn H
  let Z := (LieAlgebroid.tangent I M).bracket X Y
  have hi := SmoothForm.lieDeriv_interior X Y (mextDerivₗ I 1 S.eta)
  change SmoothTwoForm.interiorₗ (mextDerivₗ I 1 S.eta) Z = _
  have hL : (mextDerivₗ I 1 S.eta).interior Z =
      SmoothTwoForm.interiorₗ (mextDerivₗ I 1 S.eta) Z := twoForm_interior_eq_interiorₗ _ _
  have hY : (mextDerivₗ I 1 S.eta).interior Y =
      SmoothTwoForm.interiorₗ (mextDerivₗ I 1 S.eta) Y := twoForm_interior_eq_interiorₗ _ _
  have hof_sub : ∀ a b : C^∞⟮I, M; ℝ⟯,
      SmoothForm.ofFunction (a - b) = SmoothForm.ofFunction a - SmoothForm.ofFunction b :=
    fun a b ↦ Subtype.ext <| funext fun _ ↦ by ext _; simp [SmoothForm.coe_ofFunction]
  rw [← hL, eq_sub_iff_add_eq.mpr hi.symm, hY, interior_mextDeriv_eta_cocontactHamVF,
    map_sub, map_sub, ← SmoothForm.mextDerivₗ_lieDeriv,
    SmoothForm.lieDeriv_zero_eq_interior_mextDeriv, mextDeriv_ofFunction_interior_cocontactHamVF,
    hof_sub, cocontactJacobiBracket_skew S hn H F, ofFunction_neg, map_sub, map_neg,
    mextDerivₗ_ofFunction_mul, SmoothForm.lieDeriv_smul_contMDiffMap,
    SmoothForm.lieDeriv_smul_contMDiffMap, lieDeriv_cocontactHamVF_eta,
    lieDeriv_cocontactHamVF_tau, smul_zero,
    zero_add (vectorFieldDerivation X (reebTauDeriv S hn H) • S.tau),
    lieDeriv_cocontactHamVF_mextDeriv_eta,
    SmoothForm.interior_sub, SmoothForm.interior_sub, SmoothForm.interior_neg,
    interior_wedge_oneForm, SmoothForm.evalVectorField_mextDeriv_ofFunction,
    evalVectorField_eta_cocontactHamVF, SmoothForm.interior_smul_contMDiffMap,
    twoForm_interior_eq_interiorₗ, interior_mextDeriv_eta_cocontactHamVF,
    interior_wedge_oneForm, SmoothForm.evalVectorField_mextDeriv_ofFunction,
    evalVectorField_tau_cocontactHamVF, zero_smul, sub_zero]
  apply Subtype.ext; funext y; ext v
  simp only [sub_eq_add_neg, SmoothForm.add_toRoughForm, SmoothForm.neg_toRoughForm,
    SmoothForm.coe_smul_contMDiffMap, ContMDiffMap.coe_add, ContMDiffMap.coe_neg,
    ContMDiffMap.coe_mul, Pi.add_apply, Pi.neg_apply, Pi.mul_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  ring

private lemma coeff_eta_mlieBracket_cocontactHamVF (F H : C^∞⟮I, M; ℝ⟯) :
    vectorFieldDerivation (cocontactHamVF S hn H) (reebEtaDeriv S hn F) -
        vectorFieldDerivation (cocontactHamVF S hn F) (reebEtaDeriv S hn H) =
      reebEtaDeriv S hn (cocontactJacobiBracket S hn F H) := by
  ext y
  have hy := congrArg (fun α : SmoothForm I M ℝ 1 ↦
    SmoothForm.degreeOneEquiv α y (S.reebEtaAt y))
    (interior_mextDeriv_eta_mlieBracket_cocontactHamVF S hn F H)
  rw [SmoothTwoForm.degreeOneEquiv_interiorₗ, SmoothTwoForm.flat_apply,
    SmoothBundleForm.eval₂_apply, mextDerivₗ_apply, S.mextDeriv_eta_reebEtaAt_right hn y,
    map_add, map_add, map_neg, SmoothForm.degreeOneEquiv_smul_contMDiffMap,
    SmoothForm.degreeOneEquiv_smul_contMDiffMap] at hy
  simp only [ContMDiffSection.coe_add, Pi.add_apply, add_apply,
    ContMDiffSection.coe_neg, Pi.neg_apply, neg_apply,
    ContMDiffSection.smul_apply, smul_apply, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction,
    SmoothForm.degreeOneEquiv_apply_apply_vec, smul_eq_mul, S.eta_reebEtaAt hn y,
    S.tau_reebEtaAt hn y, mul_one, mul_zero, add_zero, ContMDiffMap.coe_sub, Pi.sub_apply] at hy ⊢
  rw [reebEtaDeriv_apply]; linarith

private lemma coeff_tau_mlieBracket_cocontactHamVF (F H : C^∞⟮I, M; ℝ⟯) :
    reebEtaDeriv S hn H * reebTauDeriv S hn F -
        reebEtaDeriv S hn F * reebTauDeriv S hn H -
        vectorFieldDerivation (cocontactHamVF S hn F) (reebTauDeriv S hn H) +
        vectorFieldDerivation (cocontactHamVF S hn H) (reebTauDeriv S hn F) =
      reebTauDeriv S hn (cocontactJacobiBracket S hn F H) := by
  ext y
  have hy := congrArg (fun α : SmoothForm I M ℝ 1 ↦
    SmoothForm.degreeOneEquiv α y (S.reebTauAt y))
    (interior_mextDeriv_eta_mlieBracket_cocontactHamVF S hn F H)
  rw [SmoothTwoForm.degreeOneEquiv_interiorₗ, SmoothTwoForm.flat_apply,
    SmoothBundleForm.eval₂_apply, mextDerivₗ_apply, S.mextDeriv_eta_reebTauAt_right hn y,
    map_add, map_add, map_neg, SmoothForm.degreeOneEquiv_smul_contMDiffMap,
    SmoothForm.degreeOneEquiv_smul_contMDiffMap] at hy
  simp only [ContMDiffSection.coe_add, Pi.add_apply, add_apply,
    ContMDiffSection.coe_neg, Pi.neg_apply, neg_apply,
    ContMDiffSection.smul_apply, smul_apply, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction,
    SmoothForm.degreeOneEquiv_apply_apply_vec, smul_eq_mul, S.eta_reebTauAt hn y,
    S.tau_reebTauAt hn y, mul_zero, add_zero, mul_one, ContMDiffMap.coe_add,
    ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, Pi.add_apply, Pi.sub_apply, Pi.mul_apply] at hy ⊢
  simp_rw [reebTauDeriv_apply] at hy ⊢; linarith

/-- Bracket formula `[X_F^{cc}, X_H^{cc}] = -X_{{F, H}^{cc}}^{cc}` (`\eqref{jac-cc}`). -/
theorem mlieBracket_cocontactHamVF (F H : C^∞⟮I, M; ℝ⟯) (x : M) :
    mlieBracket I (cocontactHamVF S hn F) (cocontactHamVF S hn H) x =
      -cocontactHamVF S hn (cocontactJacobiBracket S hn F H) x := by
  let X := cocontactHamVF S hn F
  let Y := cocontactHamVF S hn H
  let Z : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ := (LieAlgebroid.tangent I M).bracket X Y
  have hZτ : SmoothForm.evalVectorField S.tau Z = 0 := by
    have hv := SmoothForm.vectorFieldDerivation_evalVectorField S.tau X Y
    rw [evalVectorField_tau_cocontactHamVF, lieDeriv_cocontactHamVF_tau,
      SmoothForm.evalVectorField_zero_left, map_zero, zero_add] at hv
    exact hv.symm
  have hZη : SmoothForm.evalVectorField S.eta Z = cocontactJacobiBracket S hn F H := by
    have hv := SmoothForm.vectorFieldDerivation_evalVectorField S.eta X Y
    rw [evalVectorField_eta_cocontactHamVF, map_neg, vectorFieldDerivation_cocontactHamVF,
      lieDeriv_cocontactHamVF_eta, SmoothForm.evalVectorField_sub_left,
      SmoothForm.evalVectorField_smul_contMDiffMap_left,
      SmoothForm.evalVectorField_smul_contMDiffMap_left, evalVectorField_eta_cocontactHamVF,
      evalVectorField_tau_cocontactHamVF, mul_zero, sub_zero] at hv
    have hZeq : SmoothForm.evalVectorField S.eta Z =
        -(cocontactJacobiBracket S hn H F - H * reebEtaDeriv S hn F) -
          (-reebEtaDeriv S hn F) * (-H) := eq_sub_of_add_eq' hv.symm
    rw [hZeq, cocontactJacobiBracket_skew S hn H F]; ext y
    simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_neg, ContMDiffMap.coe_mul, Pi.sub_apply,
      Pi.neg_apply, Pi.mul_apply]
    ring
  have hneg : -Z = cocontactHamVF S hn (cocontactJacobiBracket S hn F H) := by
    rw [eq_cocontactHamVF_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [map_neg, interior_mextDeriv_eta_mlieBracket_cocontactHamVF,
        coeff_eta_mlieBracket_cocontactHamVF, coeff_tau_mlieBracket_cocontactHamVF]; abel
    · rw [SmoothForm.evalVectorField_neg_right, hZη]
    · rw [SmoothForm.evalVectorField_neg_right, hZτ, neg_zero]
  have hfin : Z = -cocontactHamVF S hn (cocontactJacobiBracket S hn F H) :=
    neg_eq_iff_eq_neg.mp hneg
  have hx := congrArg (fun V : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ ↦ V x) hfin
  rw [← LieAlgebroid.tangent_bracket_apply]
  exact hx

private noncomputable def hamToNegBracket :
    C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] NegLieBracket (LieAlgebroid.tangent I M).Sections :=
  (NegLieBracket.equiv ℝ _).symm.toLinearMap ∘ₗ
    (LieAlgebroid.tangent I M).sectionsEquiv.symm.toLinearMap ∘ₗ cocontactHamVF S hn

private lemma hamToNegBracket_apply (H : C^∞⟮I, M; ℝ⟯) :
    hamToNegBracket S hn H =
      (NegLieBracket.equiv ℝ _).symm
        ((LieAlgebroid.tangent I M).sectionsEquiv.symm (cocontactHamVF S hn H)) := by rfl

private lemma hamToNegBracket_bracket (F H : C^∞⟮I, M; ℝ⟯) :
    ⁅hamToNegBracket S hn F, hamToNegBracket S hn H⁆ =
      hamToNegBracket S hn (cocontactJacobiBracket S hn F H) := by
  apply (NegLieBracket.equiv ℝ _).injective
  rw [hamToNegBracket_apply, hamToNegBracket_apply, hamToNegBracket_apply,
    NegLieBracket.equiv_lie, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  apply (LieAlgebroid.tangent I M).sectionsEquiv.injective; ext x
  simp only [map_neg, ContMDiffSection.coe_neg, Pi.neg_apply, LinearEquiv.apply_symm_apply,
    LieAlgebroid.sectionsEquiv_lie, LieAlgebroid.tangent_bracket_apply,
    mlieBracket_cocontactHamVF, neg_neg]

private lemma hamToNegBracket_injective : Function.Injective (hamToNegBracket S hn) := by
  intro F H h
  have h1 := congrArg (fun V : NegLieBracket (LieAlgebroid.tangent I M).Sections ↦
    SmoothForm.evalVectorField S.eta
      ((LieAlgebroid.tangent I M).sectionsEquiv (NegLieBracket.equiv ℝ _ V))) h
  simpa [hamToNegBracket_apply] using h1

/-- `{·, ·}^{cc}` is a Kirillov–Lichnerowicz Jacobi bracket on `C^∞⟮I, M; ℝ⟯`. -/
theorem isJacobiBracket_cocontactJacobiBracket :
    (cocontactJacobiBracket S hn).IsJacobiBracket := by
  rw [LinearMap.isJacobiBracket_iff_leibniz]
  refine ⟨fun F ↦ ContMDiffMap.ext fun x ↦ ?_, fun F G H ↦ ?_, fun F K H ↦ ?_⟩
  · simp [cocontactJacobiBracket_apply,
      (isAlternatingBiderivation_cocontactAPBideriv S hn).apply_self]
  · apply hamToNegBracket_injective S hn
    simp only [map_zero, map_add, ← hamToNegBracket_bracket]
    have h1 := leibniz_lie (hamToNegBracket S hn F) (hamToNegBracket S hn G)
      (hamToNegBracket S hn H)
    rw [← lie_skew (hamToNegBracket S hn F) (hamToNegBracket S hn H),
      ← lie_skew ⁅hamToNegBracket S hn F, hamToNegBracket S hn G⁆ (hamToNegBracket S hn H)]
      at h1
    rw [lie_neg] at h1
    rw [h1]; abel
  · have h1 : cocontactJacobiBracket S hn F (1 : C^∞⟮I, M; ℝ⟯) = -reebEtaDeriv S hn F := by
      ext y
      rw [cocontactJacobiBracket_apply,
        (isAlternatingBiderivation_cocontactAPBideriv S hn).apply_one_right,
        Derivation.map_one_eq_zero, ContMDiffMap.coe_zero, Pi.zero_apply, mul_zero, add_zero,
        ContMDiffMap.coe_one, Pi.one_apply, one_mul, ContMDiffMap.coe_neg, Pi.neg_apply, zero_sub]
    rw [h1]; ext x
    simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, ContMDiffMap.coe_add,
      ContMDiffMap.coe_neg, Pi.sub_apply, Pi.mul_apply, Pi.add_apply, Pi.neg_apply,
      cocontactJacobiBracket_apply,
      (isAlternatingBiderivation_cocontactAPBideriv S hn).leibniz_right, Derivation.leibniz,
      smul_eq_mul]
    ring

/-- Schouten–Jacobi compatibility of `(Λ^{cc}, R^η)`. -/
theorem isJacobiPair_cocontactAPBideriv_reebEtaDeriv :
    IsJacobiPair (cocontactAPBideriv S hn) (reebEtaDeriv S hn) := by
  have hjac : jacobiBracketOf (cocontactAPBideriv S hn) (reebEtaDeriv S hn) =
      cocontactJacobiBracket S hn :=
    LinearMap.ext fun F ↦ LinearMap.ext fun H ↦ ContMDiffMap.ext fun x ↦ by
      rw [cocontactJacobiBracket_apply, jacobiBracketOf_apply]
      simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_add, ContMDiffMap.coe_mul,
        Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
  rw [← isJacobiBracket_jacobiBracketOf_iff
    (isAlternatingBiderivation_cocontactAPBideriv S hn) (reebEtaDeriv S hn), hjac]
  exact isJacobiBracket_cocontactJacobiBracket S hn

/-- On any nonempty Hausdorff cocontact manifold, `{·, ·}^{cc}` is not a Poisson bracket. -/
theorem not_isPoissonBracket_cocontactJacobiBracket [T2Space M] [Nonempty M] :
    ¬ (cocontactJacobiBracket S hn).IsPoissonBracket := by
  intro hP; obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨f, -, hf⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) x₀ (0 : ℝ)
    (SmoothForm.degreeOneEquiv S.eta x₀)
  have h1 := congrArg (· x₀) (hP.apply_one_left f)
  rw [ContMDiffMap.coe_zero, Pi.zero_apply, cocontactJacobiBracket_apply,
    (isAlternatingBiderivation_cocontactAPBideriv S hn).apply_one_left] at h1
  simp only [ContMDiffMap.coe_zero, Pi.zero_apply, ContMDiffMap.coe_one, Pi.one_apply,
    Derivation.map_one_eq_zero, mul_zero, sub_zero, zero_add, one_mul, reebEtaDeriv_apply, hf,
    SmoothForm.degreeOneEquiv_apply_apply_vec, S.eta_reebEtaAt hn x₀] at h1
  exact one_ne_zero h1

/-- Lie algebra homomorphism `\bar{\Psi}` mapping `(C^∞(N̄), {·, ·}^{cc})` into
`X_{cc}(N̄)` with minus the Jacobi–Lie bracket. -/
def cocontactHamLieHom :
    JacobiLieAlgebra (isJacobiBracket_cocontactJacobiBracket S hn) →ₗ⁅ℝ⁆
      cocontactVectorFieldsLieSubalgebra S where
  toFun H :=
    ⟨(NegLieBracket.equiv ℝ _).symm ((LieAlgebroid.tangent I M).sectionsEquiv.symm
        (cocontactHamVF S hn (JacobiLieAlgebra.equiv _ H))),
      by rw [mem_cocontactVectorFieldsLieSubalgebra, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]; exact isCocontactVF_cocontactHamVF S hn _⟩
  map_add' _ _ := Subtype.ext <| (NegLieBracket.equiv ℝ _).injective <| by simp
  map_smul' r H := Subtype.ext <| by
    apply (NegLieBracket.equiv ℝ _).injective
    simp only [SetLike.val_smul, RingHom.id_apply, LinearEquiv.map_smul,
      LinearEquiv.apply_symm_apply, LinearMap.map_smul]
    apply (LieAlgebroid.tangent I M).sectionsEquiv.injective
    rw [LinearEquiv.apply_symm_apply, LinearMapClass.map_smul_of_tower,
      LinearEquiv.apply_symm_apply]
  map_lie' {F H} := Subtype.ext <| by
    apply (NegLieBracket.equiv ℝ _).injective
    simp only [LieSubalgebra.coe_bracket, NegLieBracket.equiv_lie, LinearEquiv.apply_symm_apply,
      JacobiLieAlgebra.equiv_lie]
    apply (LieAlgebroid.tangent I M).sectionsEquiv.injective; ext x
    simp only [map_neg, ContMDiffSection.coe_neg, Pi.neg_apply, LinearEquiv.apply_symm_apply,
      LieAlgebroid.sectionsEquiv_lie, LieAlgebroid.tangent_bracket_apply,
      mlieBracket_cocontactHamVF, neg_neg]

@[simp, grind =] theorem cocontactHamLieHom_apply
    (H : JacobiLieAlgebra (isJacobiBracket_cocontactJacobiBracket S hn)) (x : M) :
    (LieAlgebroid.tangent I M).sectionsEquiv
        (NegLieBracket.equiv ℝ _ (cocontactHamLieHom S hn H : _)) x =
      cocontactHamVF S hn (JacobiLieAlgebra.equiv _ H) x := by
  change (LieAlgebroid.tangent I M).sectionsEquiv
    ((NegLieBracket.equiv ℝ _) ((NegLieBracket.equiv ℝ _).symm _)) x = _
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Lie subalgebra `X_{cc-ham}(N̄)` of cocontact Hamiltonian vector fields (`\eqref{X-cc-ham}`). -/
def cocontactHamLieSubalgebra :
    LieSubalgebra ℝ (cocontactVectorFieldsLieSubalgebra S) :=
  (cocontactHamLieHom S hn).range

/-- Lie algebra isomorphism `\bar{\Psi}` (`\eqref{bar-psi}`):
`(C^∞(N̄), {·, ·}^{cc}) ≃ₗ⁅ℝ⁆ (X_{cc-ham}(N̄), -[·, ·])`. -/
def cocontactHamLieEquiv :
    JacobiLieAlgebra (isJacobiBracket_cocontactJacobiBracket S hn) ≃ₗ⁅ℝ⁆
      cocontactHamLieSubalgebra S hn :=
  LieEquiv.ofBijective (cocontactHamLieHom S hn).rangeRestrict
    ⟨fun H₁ H₂ h ↦ by
      apply (JacobiLieAlgebra.equiv _).injective; ext x
      have hx := congrArg (fun Y : cocontactHamLieSubalgebra S hn ↦
        SmoothForm.evalVectorField S.eta
          ((LieAlgebroid.tangent I M).sectionsEquiv (NegLieBracket.equiv ℝ _ (Y : _).1)) x) h
      change SmoothForm.evalVectorField S.eta ((LieAlgebroid.tangent I M).sectionsEquiv
          (NegLieBracket.equiv ℝ _ (cocontactHamLieHom S hn H₁ : _))) x =
        SmoothForm.evalVectorField S.eta ((LieAlgebroid.tangent I M).sectionsEquiv
          (NegLieBracket.equiv ℝ _ (cocontactHamLieHom S hn H₂ : _))) x at hx
      simp only [SmoothForm.evalVectorField_apply, cocontactHamLieHom_apply,
        SmoothForm.degreeOneEquiv_apply_apply_vec] at hx
      have hev1 := congrArg (· x) (evalVectorField_eta_cocontactHamVF S hn
        (JacobiLieAlgebra.equiv _ H₁))
      have hev2 := congrArg (· x) (evalVectorField_eta_cocontactHamVF S hn
        (JacobiLieAlgebra.equiv _ H₂))
      simp only [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
        ContMDiffMap.coe_neg, Pi.neg_apply] at hev1 hev2
      linarith,
    fun ⟨_, H, rfl⟩ ↦ ⟨H, rfl⟩⟩

@[simp, grind =] theorem cocontactHamLieEquiv_apply
    (H : JacobiLieAlgebra (isJacobiBracket_cocontactJacobiBracket S hn)) (x : M) :
    (LieAlgebroid.tangent I M).sectionsEquiv
        (NegLieBracket.equiv ℝ _ ((cocontactHamLieEquiv S hn H : _).1)) x =
      cocontactHamVF S hn (JacobiLieAlgebra.equiv _ H) x :=
  cocontactHamLieHom_apply S hn H x

section BoundarylessAndHausdorff
variable [T2Space M] [BoundarylessManifold I M]

/-- Identification `cocontactHamVF S hn H = paperJacobiHamVF (isJacobiBracket_...) H`. -/
theorem cocontactHamVF_eq_paperJacobiHamVF (H : C^∞⟮I, M; ℝ⟯) :
    cocontactHamVF S hn H =
      paperJacobiHamVF (isJacobiBracket_cocontactJacobiBracket S hn) H := by
  ext x; apply tangentToPointDerivation_injective x; ext (F : C^∞⟮I, M; ℝ⟯)
  rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply,
    ← ContMDiffSection.vectorFieldDerivation_apply_apply, vectorFieldDerivation_cocontactHamVF,
    mvfderiv_paperJacobiHamVF]
  have h1 : (isJacobiBracket_cocontactJacobiBracket S hn).reebDerivation =
      reebEtaDeriv S hn := by
    rw [eq_comm]; apply Derivation.ext; intro G
    have ha := (isJacobiBracket_cocontactJacobiBracket S hn).apply_one_right_eq_neg_reebDerivation
      G
    have hne : reebEtaDeriv S hn G =
        (isJacobiBracket_cocontactJacobiBracket S hn).reebDerivation G := by
      ext y
      have hay := congrArg (· y) ha
      rw [cocontactJacobiBracket_apply,
        (isAlternatingBiderivation_cocontactAPBideriv S hn).apply_one_right,
        Derivation.map_one_eq_zero, ContMDiffMap.coe_zero, Pi.zero_apply, mul_zero, add_zero,
        ContMDiffMap.coe_one, Pi.one_apply, one_mul, ContMDiffMap.coe_neg, Pi.neg_apply,
        zero_sub] at hay
      exact neg_inj.mp hay
    exact hne
  rw [h1]
  rfl

/-- Identification `cocontactEnergyVF S hn H = almostPoissonHamVF (...) H`. -/
theorem cocontactEnergyVF_eq_almostPoissonHamVF (H : C^∞⟮I, M; ℝ⟯) :
    cocontactEnergyVF S hn H =
      almostPoissonHamVF (isAlternatingBiderivation_cocontactAPBideriv S hn) H := by
  ext x; apply tangentToPointDerivation_injective x; ext (F : C^∞⟮I, M; ℝ⟯)
  rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply,
    ← ContMDiffSection.vectorFieldDerivation_apply_apply, vectorFieldDerivation_cocontactEnergyVF,
    mvfderiv_almostPoissonHamVF]

end BoundarylessAndHausdorff

theorem reebEtaDeriv_cocontactJacobiBracket_eq_zero {F H : C^∞⟮I, M; ℝ⟯}
    (hF : reebEtaDeriv S hn F = 0) (hH : reebEtaDeriv S hn H = 0) :
    reebEtaDeriv S hn (cocontactJacobiBracket S hn F H) = 0 := by
  have heq : cocontactJacobiBracket S hn F H = cocontactAPBideriv S hn F H := by
    ext x; simp [cocontactJacobiBracket_apply, hF, hH]
  have hp := (isJacobiPair_iff _ _).mp (isJacobiPair_cocontactAPBideriv_reebEtaDeriv S hn)
  rw [heq, hp.2.1 F H, hF, hH, map_zero, LinearMap.zero_apply, map_zero, add_zero]

theorem mlieBracket_strictCocontactHamVF {F H : C^∞⟮I, M; ℝ⟯}
    (hF : reebEtaDeriv S hn F = 0) (hH : reebEtaDeriv S hn H = 0) (x : M) :
    mlieBracket I (strictCocontactHamVF S hn F) (strictCocontactHamVF S hn H) x =
      -strictCocontactHamVF S hn (cocontactJacobiBracket S hn F H) x := by
  rw [← cocontactHamVF_eq_strictCocontactHamVF S hn hF,
    ← cocontactHamVF_eq_strictCocontactHamVF S hn hH,
    ← cocontactHamVF_eq_strictCocontactHamVF S hn
      (reebEtaDeriv_cocontactJacobiBracket_eq_zero S hn hF hH),
    mlieBracket_cocontactHamVF]

end BracketAndJacobi

/-! ### Section 3.3 Darboux Coordinates on `CocontactDarbouxSpace n` -/

section DarbouxSection33

theorem stdCocontact_reebTauDeriv_apply (n : ℕ)
    (H : C^∞⟮𝓘(ℝ, CocontactDarbouxSpace n), CocontactDarbouxSpace n; ℝ⟯)
    (x : CocontactDarbouxSpace n) :
    reebTauDeriv (stdCocontact n) (finrank_cocontactDarbouxSpace n) H x =
      fderiv ℝ H x (1, 0, 0, 0) := by
  rw [reebTauDeriv_apply, stdCocontact_reebTauAt, mvfderiv_eq_fderiv]; rfl

theorem stdCocontact_reebEtaDeriv_apply (n : ℕ)
    (H : C^∞⟮𝓘(ℝ, CocontactDarbouxSpace n), CocontactDarbouxSpace n; ℝ⟯)
    (x : CocontactDarbouxSpace n) :
    reebEtaDeriv (stdCocontact n) (finrank_cocontactDarbouxSpace n) H x =
      fderiv ℝ H x (0, 0, 0, 1) := by
  rw [reebEtaDeriv_apply, stdCocontact_reebEtaAt, mvfderiv_eq_fderiv]; rfl

/-- Darboux coordinate formula for `X_H^{cc}` (`\eqref{con-dyn-}`). -/
theorem stdCocontact_hamVF_apply (n : ℕ)
    (H : C^∞⟮𝓘(ℝ, CocontactDarbouxSpace n), CocontactDarbouxSpace n; ℝ⟯)
    (x : CocontactDarbouxSpace n) :
    cocontactHamVF (stdCocontact n) (finrank_cocontactDarbouxSpace n) H x =
      ((0,
        fun i : Fin n ↦ fderiv ℝ H x (0, 0, Pi.single i 1, 0),
        fun i : Fin n ↦ -(fderiv ℝ H x (0, Pi.single i 1, 0, 0) +
          x.2.2.1 i * fderiv ℝ H x (0, 0, 0, 1)),
        (∑ i : Fin n, x.2.2.1 i * fderiv ℝ H x (0, 0, Pi.single i 1, 0)) - H x) :
        CocontactDarbouxSpace n) := by
  rw [cocontactHamVF_apply, stdCocontact_sharpLambdaAt_apply, stdCocontact_reebEtaAt,
    mvfderiv_eq_fderiv]
  change ((0,
    fun i : Fin n ↦ fderiv ℝ H x (0, 0, Pi.single i 1, 0),
    fun i : Fin n ↦ -(fderiv ℝ H x (0, Pi.single i 1, 0, 0) +
      x.2.2.1 i * fderiv ℝ H x (0, 0, 0, 1)),
    ∑ i : Fin n, x.2.2.1 i * fderiv ℝ H x (0, 0, Pi.single i 1, 0)) :
      CocontactDarbouxSpace n) - H x • ((0, 0, 0, 1) : CocontactDarbouxSpace n) = _
  ext i <;> simp

/-- Cocontact Hamilton's equations along an integral curve of `X_H^{cc}` (`\eqref{conham-}`). -/
theorem stdCocontact_hamVF_integralCurve_equations (n : ℕ)
    (H : C^∞⟮𝓘(ℝ, CocontactDarbouxSpace n), CocontactDarbouxSpace n; ℝ⟯)
    {γ : ℝ → CocontactDarbouxSpace n}
    (hγ : IsMIntegralCurve γ
      (cocontactHamVF (stdCocontact n) (finrank_cocontactDarbouxSpace n) H)) (s : ℝ) :
    HasDerivAt (fun τ ↦ (γ τ).1) 0 s ∧
      (∀ i : Fin n, HasDerivAt (fun τ ↦ (γ τ).2.1 i)
        (fderiv ℝ H (γ s) (0, 0, Pi.single i 1, 0)) s) ∧
      (∀ i : Fin n, HasDerivAt (fun τ ↦ (γ τ).2.2.1 i)
        (-(fderiv ℝ H (γ s) (0, Pi.single i 1, 0, 0) +
          (γ s).2.2.1 i * fderiv ℝ H (γ s) (0, 0, 0, 1))) s) ∧
      HasDerivAt (fun τ ↦ (γ τ).2.2.2)
        ((∑ i : Fin n, (γ s).2.2.1 i * fderiv ℝ H (γ s) (0, 0, Pi.single i 1, 0)) -
          H (γ s)) s := by
  have hode := (TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn.mp
    (hγ.isMIntegralCurveOn Set.univ) s (Set.mem_univ s)).hasDerivAt Filter.univ_mem
  have hvf : (cocontactHamVF (stdCocontact n) (finrank_cocontactDarbouxSpace n) H (γ s) :
      CocontactDarbouxSpace n) = _ := stdCocontact_hamVF_apply n H (γ s)
  dsimp only at hode; rw [hvf] at hode
  refine ⟨?_, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · exact (ContinuousLinearMap.fst ℝ ℝ
      ((Fin n → ℝ) × (Fin n → ℝ) × ℝ)).hasFDerivAt.comp_hasDerivAt s hode
  · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
      ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ
          ((Fin n → ℝ) × (Fin n → ℝ) × ℝ)))).hasFDerivAt.comp_hasDerivAt s hode
  · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
      ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).comp
        ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ
            ((Fin n → ℝ) × (Fin n → ℝ) × ℝ))))).hasFDerivAt.comp_hasDerivAt s hode
  · exact ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).comp
      ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ
          ((Fin n → ℝ) × (Fin n → ℝ) × ℝ)))).hasFDerivAt.comp_hasDerivAt s hode

/-- Darboux coordinate formula for `E_H^{cc}` (`\eqref{evo-dyn-cc}`). -/
theorem stdCocontact_energyVF_apply (n : ℕ)
    (H : C^∞⟮𝓘(ℝ, CocontactDarbouxSpace n), CocontactDarbouxSpace n; ℝ⟯)
    (x : CocontactDarbouxSpace n) :
    cocontactEnergyVF (stdCocontact n) (finrank_cocontactDarbouxSpace n) H x =
      ((0,
        fun i : Fin n ↦ fderiv ℝ H x (0, 0, Pi.single i 1, 0),
        fun i : Fin n ↦ -(fderiv ℝ H x (0, Pi.single i 1, 0, 0) +
          x.2.2.1 i * fderiv ℝ H x (0, 0, 0, 1)),
        ∑ i : Fin n, x.2.2.1 i * fderiv ℝ H x (0, 0, Pi.single i 1, 0)) :
        CocontactDarbouxSpace n) := by
  rw [cocontactEnergyVF_apply, stdCocontact_sharpLambdaAt_apply, mvfderiv_eq_fderiv]; rfl

/-- Energy equations along an integral curve of `E_H^{cc}` (`\eqref{evo-eq-cc}`). -/
theorem stdCocontact_energyVF_integralCurve_equations (n : ℕ)
    (H : C^∞⟮𝓘(ℝ, CocontactDarbouxSpace n), CocontactDarbouxSpace n; ℝ⟯)
    {γ : ℝ → CocontactDarbouxSpace n}
    (hγ : IsMIntegralCurve γ
      (cocontactEnergyVF (stdCocontact n) (finrank_cocontactDarbouxSpace n) H)) (s : ℝ) :
    HasDerivAt (fun τ ↦ (γ τ).1) 0 s ∧
      (∀ i : Fin n, HasDerivAt (fun τ ↦ (γ τ).2.1 i)
        (fderiv ℝ H (γ s) (0, 0, Pi.single i 1, 0)) s) ∧
      (∀ i : Fin n, HasDerivAt (fun τ ↦ (γ τ).2.2.1 i)
        (-(fderiv ℝ H (γ s) (0, Pi.single i 1, 0, 0) +
          (γ s).2.2.1 i * fderiv ℝ H (γ s) (0, 0, 0, 1))) s) ∧
      HasDerivAt (fun τ ↦ (γ τ).2.2.2)
        (∑ i : Fin n, (γ s).2.2.1 i * fderiv ℝ H (γ s) (0, 0, Pi.single i 1, 0)) s := by
  have hode := (TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn.mp
    (hγ.isMIntegralCurveOn Set.univ) s (Set.mem_univ s)).hasDerivAt Filter.univ_mem
  have hvf : (cocontactEnergyVF (stdCocontact n) (finrank_cocontactDarbouxSpace n) H (γ s) :
      CocontactDarbouxSpace n) = _ := stdCocontact_energyVF_apply n H (γ s)
  dsimp only at hode; rw [hvf] at hode
  refine ⟨?_, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · exact (ContinuousLinearMap.fst ℝ ℝ
      ((Fin n → ℝ) × (Fin n → ℝ) × ℝ)).hasFDerivAt.comp_hasDerivAt s hode
  · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
      ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ
          ((Fin n → ℝ) × (Fin n → ℝ) × ℝ)))).hasFDerivAt.comp_hasDerivAt s hode
  · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
      ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).comp
        ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ
            ((Fin n → ℝ) × (Fin n → ℝ) × ℝ))))).hasFDerivAt.comp_hasDerivAt s hode
  · exact ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).comp
      ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ
          ((Fin n → ℝ) × (Fin n → ℝ) × ℝ)))).hasFDerivAt.comp_hasDerivAt s hode

theorem stdCocontact_div_energyVF (n : ℕ)
    (H : C^∞⟮𝓘(ℝ, CocontactDarbouxSpace n), CocontactDarbouxSpace n; ℝ⟯)
    (x : CocontactDarbouxSpace n) :
    (cocontactSignedVolume (stdCocontact n)).div (finrank_cocontactDarbouxSpace n)
        (cocontactSignedVolume_apply_ne_zero _)
        (cocontactEnergyVF (stdCocontact n) (finrank_cocontactDarbouxSpace n) H) x =
      -(n : ℝ) * fderiv ℝ H x (0, 0, 0, 1) := by
  rw [div_cocontactEnergyVF, ContMDiffMap.coe_neg, Pi.neg_apply, ContMDiffMap.coe_smul,
    Pi.smul_apply, smul_eq_mul, stdCocontact_reebEtaDeriv_apply, neg_mul]

/-- Darboux coordinate formula for `ξ_H^{cc}` when `R^η(H) = 0` (`\eqref{con-dyn}`). -/
theorem stdCocontact_strictHamVF_apply (n : ℕ)
    {H : C^∞⟮𝓘(ℝ, CocontactDarbouxSpace n), CocontactDarbouxSpace n; ℝ⟯}
    (hH : reebEtaDeriv (stdCocontact n) (finrank_cocontactDarbouxSpace n) H = 0)
    (x : CocontactDarbouxSpace n) :
    strictCocontactHamVF (stdCocontact n) (finrank_cocontactDarbouxSpace n) H x =
      ((0,
        fun i : Fin n ↦ fderiv ℝ H x (0, 0, Pi.single i 1, 0),
        fun i : Fin n ↦ -fderiv ℝ H x (0, Pi.single i 1, 0, 0),
        (∑ i : Fin n, x.2.2.1 i * fderiv ℝ H x (0, 0, Pi.single i 1, 0)) - H x) :
        CocontactDarbouxSpace n) := by
  have hz : fderiv ℝ H x (0, 0, 0, 1) = 0 := by
    rw [← stdCocontact_reebEtaDeriv_apply]; exact congrArg (· x) hH
  rw [← cocontactHamVF_eq_strictCocontactHamVF _ _ hH]
  refine (stdCocontact_hamVF_apply n H x).trans ?_
  change ((0,
    fun i : Fin n ↦ fderiv ℝ H x (0, 0, Pi.single i 1, 0),
    fun i : Fin n ↦ -(fderiv ℝ H x (0, Pi.single i 1, 0, 0) +
      x.2.2.1 i * fderiv ℝ H x (0, 0, 0, 1)),
    (∑ i : Fin n, x.2.2.1 i * fderiv ℝ H x (0, 0, Pi.single i 1, 0)) - H x) :
      CocontactDarbouxSpace n) =
    ((0,
      fun i : Fin n ↦ fderiv ℝ H x (0, 0, Pi.single i 1, 0),
      fun i : Fin n ↦ -fderiv ℝ H x (0, Pi.single i 1, 0, 0),
      (∑ i : Fin n, x.2.2.1 i * fderiv ℝ H x (0, 0, Pi.single i 1, 0)) - H x) :
      CocontactDarbouxSpace n)
  simp [hz]

/-- Strict cocontact Hamilton's equations along an integral curve of `ξ_H^{cc}`
(`\eqref{conham}`). -/
theorem stdCocontact_strictHamVF_integralCurve_equations (n : ℕ)
    {H : C^∞⟮𝓘(ℝ, CocontactDarbouxSpace n), CocontactDarbouxSpace n; ℝ⟯}
    (hH : reebEtaDeriv (stdCocontact n) (finrank_cocontactDarbouxSpace n) H = 0)
    {γ : ℝ → CocontactDarbouxSpace n}
    (hγ : IsMIntegralCurve γ
      (strictCocontactHamVF (stdCocontact n) (finrank_cocontactDarbouxSpace n) H)) (s : ℝ) :
    HasDerivAt (fun τ ↦ (γ τ).1) 0 s ∧
      (∀ i : Fin n, HasDerivAt (fun τ ↦ (γ τ).2.1 i)
        (fderiv ℝ H (γ s) (0, 0, Pi.single i 1, 0)) s) ∧
      (∀ i : Fin n, HasDerivAt (fun τ ↦ (γ τ).2.2.1 i)
        (-fderiv ℝ H (γ s) (0, Pi.single i 1, 0, 0)) s) ∧
      HasDerivAt (fun τ ↦ (γ τ).2.2.2)
        ((∑ i : Fin n, (γ s).2.2.1 i * fderiv ℝ H (γ s) (0, 0, Pi.single i 1, 0)) -
          H (γ s)) s := by
  have hz : ∀ x, fderiv ℝ H x (0, 0, 0, 1) = 0 := fun x ↦ by
    rw [← stdCocontact_reebEtaDeriv_apply]; exact congrArg (· x) hH
  rw [← cocontactHamVF_eq_strictCocontactHamVF _ _ hH] at hγ
  simpa [hz] using stdCocontact_hamVF_integralCurve_equations n H hγ s

end DarbouxSection33

end Papers.arxiv_2308_10336
end
