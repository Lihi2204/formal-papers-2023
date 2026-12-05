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

public import Papers.arxiv_2308_10336.CocontactHamiltonianMorphisms
public import Papers.arxiv_2308_10336.CosymplecticPoisson

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.Localized

/-! # Cocontactization Quantomorphism Isomorphism `\bar{\zeta}` and Evolution Dynamics

Formalizes the end of Section 3.3 and Section 3.4 of `arXiv:2308.10336`:
1. The Lie subalgebra `X_{qcc-ham}` inside `X_{qcc}` and the repaired Lie algebra isomorphism
   `\bar{\zeta} : (C^∞(M̄), {·, ·}^{cs}) ≃ₗ⁅ℝ⁆ (X_{qcc-ham}(M̄ × ℝ), -[·, ·])` on the
   cocontactization of an exact cosymplectic manifold (`\eqref{iso--}`), plus the strict inclusion
   `X_{qcc-ham} ⊊ X_{qcc}` witnessed by `R^τ`.
2. Section 3.4 cocontact evolution vector fields: `cocontactEvolutionVF` (`\bar{X}_H^{cc}`),
   `cocontactEnergyEvolutionVF` (`\bar{E}_H^{cc}`), and `strictCocontactEvolutionVF`
   (`\bar{\xi}_H^{cc}`), their characteristic contractions, Lie derivatives, divergences, energy
   rates, and Darboux coordinate formulas / ODEs (`\eqref{con-dyn-Xbar}`–
   `\eqref{L-xibar-eta-cc-vol}`). -/

public section
noncomputable section

namespace Papers.arxiv_2308_10336

open Bundle Filter Manifold Module TauCeti VectorField CocontactGeometry
open scoped ContDiff Manifold Topology

/-! ### Strict Cocontact Hamiltonian Subalgebra and `\bar{\zeta}` -/

section CocontactizationQuantomorphism

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private lemma neg_smul_contMDiffMap_evo {k : ℕ} (f : C^∞⟮I, M; ℝ⟯) (φ : SmoothForm I M ℝ k) :
    (-f) • φ = -(f • φ) := by
  apply Subtype.ext; funext x; ext v; simp [SmoothForm.coe_smul_contMDiffMap]

/-- Lie subalgebra `X_{qcc-ham}(N̄) = {X ∈ X_{qcc}(N̄) | ι_X τ = 0}` inside `X_{qcc}(N̄)`. -/
def strictCocontactHamLieSubalgebra {n : ℕ} (S : CocontactStructure I M n)
    (_hn : finrank ℝ E = 2 * n + 2) :
    LieSubalgebra ℝ (strictCocontactVectorFieldsLieSubalgebra S) where
  carrier := {X | SmoothForm.evalVectorField S.tau
    ((LieAlgebroid.tangent I M).sectionsEquiv (NegLieBracket.equiv ℝ _ (X : _))) = 0}
  zero_mem' := by simp [SmoothForm.evalVectorField_zero_right]
  add_mem' {X Y} hX hY := by
    have hcoe : ((X + Y : strictCocontactVectorFieldsLieSubalgebra S) :
        NegLieBracket (LieAlgebroid.tangent I M).Sections) = (X : _) + (Y : _) := rfl
    rw [Set.mem_ofPred_eq] at hX hY ⊢
    rw [hcoe, map_add, map_add, SmoothForm.evalVectorField_add_right, hX, hY, add_zero]
  smul_mem' c {X} hX := by
    rw [Set.mem_ofPred_eq] at hX ⊢
    rw [SetLike.val_smul, map_smul, LinearMapClass.map_smul_of_tower,
      SmoothForm.evalVectorField_smul_right, hX, smul_zero]
  lie_mem' {X Y} hX hY := by
    let X' := (LieAlgebroid.tangent I M).sectionsEquiv (NegLieBracket.equiv ℝ _ (X : _))
    let Y' := (LieAlgebroid.tangent I M).sectionsEquiv (NegLieBracket.equiv ℝ _ (Y : _))
    have hXτ : SmoothForm.lieDeriv X' S.tau = 0 :=
      ((isStrictCocontactVF_iff S _).mp
        ((mem_strictCocontactVectorFieldsLieSubalgebra S _).mp X.2)).1
    have hX0 : SmoothForm.evalVectorField S.tau X' = 0 := hX
    have hY0 : SmoothForm.evalVectorField S.tau Y' = 0 := hY
    have hv := SmoothForm.vectorFieldDerivation_evalVectorField S.tau X' Y'
    rw [hY0, map_zero, hXτ, SmoothForm.evalVectorField_zero_left, zero_add] at hv
    simp only [Set.mem_ofPred_eq, LieSubalgebra.coe_bracket, NegLieBracket.equiv_lie, map_neg,
      LieAlgebroid.sectionsEquiv_lie, SmoothForm.evalVectorField_neg_right, neg_eq_zero]
    exact hv.symm

/-- Every `X ∈ strictCocontactHamLieSubalgebra S hn` is `ξ_H^{cc}` with `R^η(H) = 0`. -/
theorem mem_strictCocontactHamLieSubalgebra_iff {n : ℕ} (S : CocontactStructure I M n)
    (hn : finrank ℝ E = 2 * n + 2)
    (X : strictCocontactVectorFieldsLieSubalgebra S) :
    X ∈ strictCocontactHamLieSubalgebra S hn ↔
      ∃ H : C^∞⟮I, M; ℝ⟯, reebEtaDeriv S hn H = 0 ∧
        (LieAlgebroid.tangent I M).sectionsEquiv (NegLieBracket.equiv ℝ _ (X : _)) =
          strictCocontactHamVF S hn H := by
  let X' := (LieAlgebroid.tangent I M).sectionsEquiv (NegLieBracket.equiv ℝ _ (X : _))
  refine ⟨fun hτ ↦ ?_, fun ⟨H, _, hX⟩ ↦ ?_⟩
  · have hstrict : IsStrictCocontactVF S X' :=
      (mem_strictCocontactVectorFieldsLieSubalgebra S _).mp X.2
    rcases (isStrictCocontactVF_iff S X').mp hstrict with ⟨_, g, hg⟩
    let H : C^∞⟮I, M; ℝ⟯ := -SmoothForm.evalVectorField S.eta X'
    have hηX : SmoothForm.evalVectorField S.eta X' = -H := by simp [H]
    have hdη : SmoothTwoForm.interiorₗ (mextDerivₗ I 1 S.eta) X' =
        mextDerivₗ I 0 (SmoothForm.ofFunction H) - g • S.tau := by
      have hi : S.eta.interior X' = SmoothForm.ofFunction (-H) := by
        apply Subtype.ext; funext x; ext u
        rw [oneForm_interior_apply_zero, hηX]; simp [SmoothForm.coe_ofFunction]
      have hL := SmoothForm.lieDeriv_eq_interior_mextDeriv_add X' S.eta
      rw [hg, neg_smul_contMDiffMap_evo, hi, ofFunction_neg, map_neg,
        twoForm_interior_eq_interiorₗ] at hL
      rw [sub_eq_add_neg]
      exact (eq_add_of_add_neg_eq hL.symm).trans (add_comm _ _)
    have hRη : reebEtaDeriv S hn H = 0 := by
      ext x
      rw [reebEtaDeriv_apply, ContMDiffMap.coe_zero, Pi.zero_apply]
      have hx := congrArg (fun α : SmoothForm I M ℝ 1 ↦
        SmoothForm.degreeOneEquiv α x (S.reebEtaAt x)) hdη
      rw [SmoothTwoForm.degreeOneEquiv_interiorₗ, SmoothTwoForm.flat_apply,
        SmoothBundleForm.eval₂_apply, mextDerivₗ_apply, S.mextDeriv_eta_reebEtaAt_right hn x,
        map_sub] at hx
      simp only [ContMDiffSection.coe_sub, Pi.sub_apply, sub_apply,
        SmoothForm.degreeOneEquiv_mextDeriv_ofFunction,
        SmoothForm.degreeOneEquiv_smul_contMDiffMap,
        ContMDiffSection.smul_apply, smul_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
        smul_eq_mul, S.tau_reebEtaAt hn x, mul_zero, sub_zero] at hx
      exact hx.symm
    have hg_eq : g = reebTauDeriv S hn H := by
      ext x
      rw [reebTauDeriv_apply]
      have hx := congrArg (fun α : SmoothForm I M ℝ 1 ↦
        SmoothForm.degreeOneEquiv α x (S.reebTauAt x)) hdη
      rw [SmoothTwoForm.degreeOneEquiv_interiorₗ, SmoothTwoForm.flat_apply,
        SmoothBundleForm.eval₂_apply, mextDerivₗ_apply, S.mextDeriv_eta_reebTauAt_right hn x,
        map_sub] at hx
      simp only [ContMDiffSection.coe_sub, Pi.sub_apply, sub_apply,
        SmoothForm.degreeOneEquiv_mextDeriv_ofFunction,
        SmoothForm.degreeOneEquiv_smul_contMDiffMap,
        ContMDiffSection.smul_apply, smul_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
        smul_eq_mul, S.tau_reebTauAt hn x, mul_one] at hx
      linarith
    rw [hg_eq] at hdη
    have hX_ham : X' = cocontactHamVF S hn H :=
      (eq_cocontactHamVF_iff S hn H X').mpr ⟨by rw [hdη, hRη, zero_smul, sub_zero], hηX, hτ⟩
    exact ⟨H, hRη, hX_ham.trans (cocontactHamVF_eq_strictCocontactHamVF S hn hRη)⟩
  · change SmoothForm.evalVectorField S.tau X' = 0
    dsimp only [X']
    rw [hX, evalVectorField_tau_strictCocontactHamVF]

/-- Strict inclusion: `R^τ ∈ X_{qcc}(N̄) \ X_{qcc-ham}(N̄)` whenever `N̄` is nonempty. -/
theorem reebTau_mem_strictCocontact_notMem_ham [Nonempty M] {n : ℕ}
    (S : CocontactStructure I M n) (hn : finrank ℝ E = 2 * n + 2) :
    let R : NegLieBracket (LieAlgebroid.tangent I M).Sections :=
      (NegLieBracket.equiv ℝ _).symm ((LieAlgebroid.tangent I M).sectionsEquiv.symm
        (S.reebTau hn))
    IsStrictCocontactVF S
        ((LieAlgebroid.tangent I M).sectionsEquiv (NegLieBracket.equiv ℝ _ R)) ∧
      SmoothForm.evalVectorField S.tau
        ((LieAlgebroid.tangent I M).sectionsEquiv (NegLieBracket.equiv ℝ _ R)) ≠ 0 := by
  intro R
  have hR : (LieAlgebroid.tangent I M).sectionsEquiv (NegLieBracket.equiv ℝ _ R) =
      S.reebTau hn := by simp [R]
  rw [hR]
  refine ⟨(isStrictCocontactVF_iff S _).mpr
      ⟨S.lieDeriv_reebTau_tau hn, 0, by simp [S.lieDeriv_reebTau_eta hn]⟩, fun h0 ↦ ?_⟩
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have hx := congrArg (· x₀) h0
  rw [evalVectorField_tau_reebTau, ContMDiffMap.coe_one, Pi.one_apply,
    ContMDiffMap.coe_zero, Pi.zero_apply] at hx
  exact one_ne_zero hx

theorem cocontactization_dim {n : ℕ} (hn : finrank ℝ E = 2 * n + 1) :
    finrank ℝ (E × ℝ) = 2 * n + 2 := by
  simp only [Module.finrank_prod, Module.finrank_self, hn]

/-- On `(M × ℝ, pr₁^* τ, dz - pr₁^* Θ)`, pullbacks `H ∘ pr₁` satisfy `R^η(π^* H) = 0`. -/
theorem cocontactization_reebEtaDeriv_comp_fst {n : ℕ} (hn : finrank ℝ E = 2 * n + 1)
    (S : CosymplecticGeometry.CosymplecticStructure I M n) {Θ : SmoothForm I M ℝ 1}
    (hΘ : -mextDerivₗ I 1 Θ = S.twoForm) (H : C^∞⟮I, M; ℝ⟯) :
    reebEtaDeriv (cocontactizationOfExactCosymplectic hn S hΘ) (cocontactization_dim hn)
        (H.comp ContMDiffMap.fst) = 0 := by
  ext p
  rw [reebEtaDeriv_apply, cocontactizationOfExactCosymplectic_reebEtaAt]
  change mvfderiv (I.prod 𝓘(ℝ)) (⇑H ∘ Prod.fst) p
    ((Manifold.tangentSpaceProdEquiv p).symm
      (0, (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.2).symm 1)) = 0
  rw [mvfderiv_comp p (H.contMDiff.mdifferentiableAt (by simp)) mdifferentiableAt_fst,
    ContinuousLinearMap.comp_apply]
  have hfst : mfderiv (I.prod 𝓘(ℝ)) I Prod.fst p
      ((Manifold.tangentSpaceProdEquiv p).symm
        (0, (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.2).symm 1)) = 0 := by
    have hp : mfderiv (I.prod 𝓘(ℝ)) I Prod.fst p
        ((Manifold.tangentSpaceProdEquiv p).symm
          (0, (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.2).symm 1)) =
        (Manifold.tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ)) p
          ((Manifold.tangentSpaceProdEquiv p).symm
            (0, (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.2).symm 1))).1 := by
      rw [mfderiv_fst, Manifold.tangentSpaceProdEquiv_apply]; rfl
    rw [hp, ContinuousLinearEquiv.apply_symm_apply]
  rw [hfst, map_zero]

/-- Differential of `pr₁` sends `X_{π^* H}^{cc}` on `M × ℝ` to `X_H^{cs}` on `M`. -/
theorem mfderiv_fst_cocontactHamVF_cocontactization {n : ℕ} (hn : finrank ℝ E = 2 * n + 1)
    (S : CosymplecticGeometry.CosymplecticStructure I M n) {Θ : SmoothForm I M ℝ 1}
    (hΘ : -mextDerivₗ I 1 Θ = S.twoForm) (H : C^∞⟮I, M; ℝ⟯) (p : M × ℝ) :
    mfderiv (I.prod 𝓘(ℝ)) I Prod.fst p
        (cocontactHamVF (cocontactizationOfExactCosymplectic hn S hΘ) (cocontactization_dim hn)
          (H.comp ContMDiffMap.fst) p) =
      S.hamiltonianVectorField hn H p.1 := by
  let SCC := cocontactizationOfExactCosymplectic hn S hΘ
  let hdim := cocontactization_dim hn
  let X_p := cocontactHamVF SCC hdim (H.comp ContMDiffMap.fst) p
  apply S.injective_flatAt hn p.1; ext w
  rw [S.flatAt_apply, S.flatAt_apply, S.hamiltonianVectorField_apply hn,
    S.twoForm_hamiltonianVectorFieldAt hn H p.1 w, S.oneForm_hamiltonianVectorFieldAt hn H p.1,
    zero_mul, add_zero]
  have hmf : mfderiv (I.prod 𝓘(ℝ)) I Prod.fst p X_p =
      (Manifold.tangentSpaceProdEquiv p X_p).1 := by
    rw [mfderiv_fst, Manifold.tangentSpaceProdEquiv_apply]; rfl
  have hτ : S.oneForm.1 p.1 ![mfderiv (I.prod 𝓘(ℝ)) I Prod.fst p X_p] = 0 := by
    have h0 := congrArg (· p) (evalVectorField_tau_cocontactHamVF SCC hdim
      (H.comp ContMDiffMap.fst))
    rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
      cocontactizationOfExactCosymplectic_tau, SmoothForm.mpullback_fst_apply,
      ContMDiffMap.coe_zero, Pi.zero_apply] at h0
    have hv : (fun i : Fin 1 ↦ (Manifold.tangentSpaceProdEquiv p (![X_p] i)).1) =
        ![(Manifold.tangentSpaceProdEquiv p X_p).1] := by ext i; fin_cases i; rfl
    rw [hv] at h0
    rw [hmf]
    exact h0
  let wtilde : TangentSpace (I.prod 𝓘(ℝ)) p := (Manifold.tangentSpaceProdEquiv p).symm (w, 0)
  have hΩ : S.twoForm.1 p.1 ![mfderiv (I.prod 𝓘(ℝ)) I Prod.fst p X_p, w] =
      mextDeriv SCC.eta.1 p ![X_p, wtilde] := by
    rw [cocontactizationOfExactCosymplectic_eta, SmoothForm.mextDeriv_contactization_apply,
      SmoothBundleForm.eval₂_apply, hΘ, (Manifold.tangentSpaceProdEquiv p).apply_symm_apply, hmf]
  have hdη := congrArg (fun α : SmoothForm (I.prod 𝓘(ℝ)) (M × ℝ) ℝ 1 ↦
    SmoothForm.degreeOneEquiv α p wtilde)
    (interior_mextDeriv_eta_cocontactHamVF SCC hdim (H.comp ContMDiffMap.fst))
  rw [SmoothTwoForm.degreeOneEquiv_interiorₗ, SmoothTwoForm.flat_apply,
    SmoothBundleForm.eval₂_apply, mextDerivₗ_apply,
    cocontactization_reebEtaDeriv_comp_fst hn S hΘ H, zero_smul, sub_zero, map_sub,
    ContMDiffSection.coe_sub, Pi.sub_apply, sub_apply,
    SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, SmoothForm.degreeOneEquiv_smul_contMDiffMap,
    ContMDiffSection.smul_apply, smul_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
    smul_eq_mul, reebTauDeriv_apply] at hdη
  have hdH : mvfderiv (I.prod 𝓘(ℝ))
      (⇑(H.comp (ContMDiffMap.fst : C^∞⟮I.prod 𝓘(ℝ), M × ℝ; I, M⟯))) p wtilde =
      mvfderiv I H p.1 w := by
    change mvfderiv (I.prod 𝓘(ℝ)) (⇑H ∘ Prod.fst) p wtilde = _
    rw [mvfderiv_comp p (H.contMDiff.mdifferentiableAt (by simp)) mdifferentiableAt_fst,
      ContinuousLinearMap.comp_apply]
    have hmf_w : mfderiv (I.prod 𝓘(ℝ)) I Prod.fst p wtilde = w := by
      have hp : mfderiv (I.prod 𝓘(ℝ)) I Prod.fst p wtilde =
          (Manifold.tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ)) p wtilde).1 := by
        rw [mfderiv_fst, Manifold.tangentSpaceProdEquiv_apply]; rfl
      rw [hp, ContinuousLinearEquiv.apply_symm_apply]
    rw [hmf_w]
  have hRτH : mvfderiv (I.prod 𝓘(ℝ))
      (⇑(H.comp (ContMDiffMap.fst : C^∞⟮I.prod 𝓘(ℝ), M × ℝ; I, M⟯))) p (SCC.reebTauAt p) =
      mvfderiv I H p.1 (S.reebAt p.1) := by
    change mvfderiv (I.prod 𝓘(ℝ)) (⇑H ∘ Prod.fst) p (SCC.reebTauAt p) = _
    rw [mvfderiv_comp p (H.contMDiff.mdifferentiableAt (by simp)) mdifferentiableAt_fst,
      ContinuousLinearMap.comp_apply]
    have hp : mfderiv (I.prod 𝓘(ℝ)) I Prod.fst p (SCC.reebTauAt p) =
        (Manifold.tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ)) p (SCC.reebTauAt p)).1 := by
      rw [mfderiv_fst, Manifold.tangentSpaceProdEquiv_apply]; rfl
    rw [hp, cocontactizationOfExactCosymplectic_reebTauAt, ContinuousLinearEquiv.apply_symm_apply]
  have hτw : SCC.tau.1 p ![wtilde] = S.oneForm.1 p.1 ![w] := by
    rw [cocontactizationOfExactCosymplectic_tau, SmoothForm.mpullback_fst_apply]
    have hv : (fun i : Fin 1 ↦ (Manifold.tangentSpaceProdEquiv p (![wtilde] i)).1) =
        ![(Manifold.tangentSpaceProdEquiv p wtilde).1] := by ext i; fin_cases i; rfl
    rw [hv, (Manifold.tangentSpaceProdEquiv p).apply_symm_apply]
  rw [hdH, hRτH, hτw] at hdη
  change S.twoForm.1 p.1 ![mfderiv (I.prod 𝓘(ℝ)) I Prod.fst p X_p, w] +
      S.oneForm.1 p.1 ![mfderiv (I.prod 𝓘(ℝ)) I Prod.fst p X_p] * S.oneForm.1 p.1 ![w] = _
  change mextDeriv SCC.eta.1 p ![X_p, wtilde] = _ at hdη
  rw [hΩ, hdη, hτ, zero_mul, add_zero]

private lemma cocontactization_jacobiBracket_comp_fst {n : ℕ} (hn : finrank ℝ E = 2 * n + 1)
    (S : CosymplecticGeometry.CosymplecticStructure I M n) {Θ : SmoothForm I M ℝ 1}
    (hΘ : -mextDerivₗ I 1 Θ = S.twoForm) (F H : C^∞⟮I, M; ℝ⟯) (p : M × ℝ) :
    cocontactJacobiBracket (cocontactizationOfExactCosymplectic hn S hΘ)
        (cocontactization_dim hn) (F.comp ContMDiffMap.fst) (H.comp ContMDiffMap.fst) p =
      cosymplecticPoissonBracket S hn F H p.1 := by
  let SCC := cocontactizationOfExactCosymplectic hn S hΘ
  let hdim := cocontactization_dim hn
  let F' : C^∞⟮I.prod 𝓘(ℝ), M × ℝ; ℝ⟯ := F.comp ContMDiffMap.fst
  let H' : C^∞⟮I.prod 𝓘(ℝ), M × ℝ; ℝ⟯ := H.comp ContMDiffMap.fst
  change cocontactJacobiBracket SCC hdim F' H' p = _
  rw [cocontactJacobiBracket_apply, cocontactization_reebEtaDeriv_comp_fst hn S hΘ F,
    cocontactization_reebEtaDeriv_comp_fst hn S hΘ H, ContMDiffMap.coe_zero, Pi.zero_apply,
    mul_zero, mul_zero, add_zero, sub_zero, cocontactAPBideriv_apply,
    cocontactBivectorAt_eq_eval_sharpLambdaAt SCC hdim]
  have hsharp :
      cocontactSharpLambdaAt SCC p (mvfderiv (I.prod 𝓘(ℝ)) H' p) =
        cocontactHamVF SCC hdim H' p + H p.1 • SCC.reebEtaAt p := by
    have h := cocontactHamVF_apply SCC hdim H' p
    change _ = _ - H p.1 • SCC.reebEtaAt p at h
    exact eq_add_of_sub_eq h.symm
  have hRF : mvfderiv (I.prod 𝓘(ℝ)) F' p (SCC.reebEtaAt p) = 0 := by
    have hr := congrArg (· p) (cocontactization_reebEtaDeriv_comp_fst hn S hΘ F)
    rwa [reebEtaDeriv_apply] at hr
  rw [hsharp, map_add, map_smul, smul_eq_mul, hRF, mul_zero, add_zero]
  change mvfderiv (I.prod 𝓘(ℝ)) (⇑F ∘ Prod.fst) p _ = _
  rw [mvfderiv_comp p (F.contMDiff.mdifferentiableAt (by simp)) mdifferentiableAt_fst,
    ContinuousLinearMap.comp_apply, mfderiv_fst_cocontactHamVF_cocontactization hn S hΘ H p,
    cosymplecticPoissonBracket_eq_mvfderiv_hamiltonianVectorField]

private lemma cocontactHamVF_add_comp_fst {n : ℕ} (hn : finrank ℝ E = 2 * n + 1)
    (S : CosymplecticGeometry.CosymplecticStructure I M n) {Θ : SmoothForm I M ℝ 1}
    (hΘ : -mextDerivₗ I 1 Θ = S.twoForm) (F H : C^∞⟮I, M; ℝ⟯) :
    cocontactHamVF (cocontactizationOfExactCosymplectic hn S hΘ) (cocontactization_dim hn)
        ((F + H).comp ContMDiffMap.fst) =
      cocontactHamVF (cocontactizationOfExactCosymplectic hn S hΘ) (cocontactization_dim hn)
          (F.comp ContMDiffMap.fst) +
        cocontactHamVF (cocontactizationOfExactCosymplectic hn S hΘ) (cocontactization_dim hn)
          (H.comp ContMDiffMap.fst) := by
  have hcomp : ((F + H).comp (ContMDiffMap.fst : C^∞⟮I.prod 𝓘(ℝ), M × ℝ; I, M⟯) :
      C^∞⟮I.prod 𝓘(ℝ), M × ℝ; ℝ⟯) =
      F.comp ContMDiffMap.fst + H.comp ContMDiffMap.fst := ContMDiffMap.ext fun _ ↦ rfl
  rw [hcomp, map_add]

private lemma cocontactHamVF_smul_comp_fst {n : ℕ} (hn : finrank ℝ E = 2 * n + 1)
    (S : CosymplecticGeometry.CosymplecticStructure I M n) {Θ : SmoothForm I M ℝ 1}
    (hΘ : -mextDerivₗ I 1 Θ = S.twoForm) (r : ℝ) (H : C^∞⟮I, M; ℝ⟯) :
    cocontactHamVF (cocontactizationOfExactCosymplectic hn S hΘ) (cocontactization_dim hn)
        ((r • H).comp ContMDiffMap.fst) =
      r • cocontactHamVF (cocontactizationOfExactCosymplectic hn S hΘ) (cocontactization_dim hn)
        (H.comp ContMDiffMap.fst) := by
  have hcomp : ((r • H).comp (ContMDiffMap.fst : C^∞⟮I.prod 𝓘(ℝ), M × ℝ; I, M⟯) :
      C^∞⟮I.prod 𝓘(ℝ), M × ℝ; ℝ⟯) =
      r • (H.comp ContMDiffMap.fst) := ContMDiffMap.ext fun _ ↦ rfl
  rw [hcomp, map_smul]

private def cocontactizationQuantomorphismFun {n : ℕ} (hn : finrank ℝ E = 2 * n + 1)
    (S : CosymplecticGeometry.CosymplecticStructure I M n) {Θ : SmoothForm I M ℝ 1}
    (hΘ : -mextDerivₗ I 1 Θ = S.twoForm) (H : C^∞⟮I, M; ℝ⟯) :
    strictCocontactHamLieSubalgebra (cocontactizationOfExactCosymplectic hn S hΘ)
      (cocontactization_dim hn) :=
  ⟨⟨(NegLieBracket.equiv ℝ _).symm ((LieAlgebroid.tangent (I.prod 𝓘(ℝ))
      (M × ℝ)).sectionsEquiv.symm
      (cocontactHamVF (cocontactizationOfExactCosymplectic hn S hΘ) (cocontactization_dim hn)
        (H.comp ContMDiffMap.fst))),
    by
      rw [mem_strictCocontactVectorFieldsLieSubalgebra, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply, isStrictCocontactVF_cocontactHamVF_iff]
      exact cocontactization_reebEtaDeriv_comp_fst hn S hΘ H⟩,
   by
     change SmoothForm.evalVectorField (cocontactizationOfExactCosymplectic hn S hΘ).tau _ = 0
     rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
       evalVectorField_tau_cocontactHamVF]⟩

private lemma cocontactizationQuantomorphismFun_add {n : ℕ} (hn : finrank ℝ E = 2 * n + 1)
    (S : CosymplecticGeometry.CosymplecticStructure I M n) {Θ : SmoothForm I M ℝ 1}
    (hΘ : -mextDerivₗ I 1 Θ = S.twoForm) (F H : C^∞⟮I, M; ℝ⟯) :
    cocontactizationQuantomorphismFun hn S hΘ (F + H) =
      cocontactizationQuantomorphismFun hn S hΘ F +
        cocontactizationQuantomorphismFun hn S hΘ H := by
  let SCC := cocontactizationOfExactCosymplectic hn S hΘ
  let hdim := cocontactization_dim hn
  have hcoe1 (a b : strictCocontactHamLieSubalgebra SCC hdim) :
      ((a + b : strictCocontactHamLieSubalgebra SCC hdim) :
        strictCocontactVectorFieldsLieSubalgebra SCC) = (a : _) + (b : _) := rfl
  have hcoe2 (a b : strictCocontactVectorFieldsLieSubalgebra SCC) :
      ((a + b : strictCocontactVectorFieldsLieSubalgebra SCC) :
        NegLieBracket (LieAlgebroid.tangent (I.prod 𝓘(ℝ)) (M × ℝ)).Sections) =
        (a : _) + (b : _) := rfl
  apply Subtype.ext; apply Subtype.ext
  apply (NegLieBracket.equiv ℝ (LieAlgebroid.tangent (I.prod 𝓘(ℝ)) (M × ℝ)).Sections).injective
  dsimp only [cocontactizationQuantomorphismFun]
  rw [LinearEquiv.apply_symm_apply, hcoe1, hcoe2, map_add, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  apply (LieAlgebroid.tangent (I.prod 𝓘(ℝ)) (M × ℝ)).sectionsEquiv.injective
  rw [LinearEquiv.apply_symm_apply, map_add, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  exact cocontactHamVF_add_comp_fst hn S hΘ F H

private lemma cocontactizationQuantomorphismFun_smul {n : ℕ} (hn : finrank ℝ E = 2 * n + 1)
    (S : CosymplecticGeometry.CosymplecticStructure I M n) {Θ : SmoothForm I M ℝ 1}
    (hΘ : -mextDerivₗ I 1 Θ = S.twoForm) (r : ℝ) (H : C^∞⟮I, M; ℝ⟯) :
    cocontactizationQuantomorphismFun hn S hΘ (r • H) =
      r • cocontactizationQuantomorphismFun hn S hΘ H := by
  let SCC := cocontactizationOfExactCosymplectic hn S hΘ
  let hdim := cocontactization_dim hn
  have hsmul1 (c : ℝ) (a : strictCocontactHamLieSubalgebra SCC hdim) :
      ((c • a : strictCocontactHamLieSubalgebra SCC hdim) :
        strictCocontactVectorFieldsLieSubalgebra SCC) = c • (a : _) := rfl
  have hsmul2 (c : ℝ) (a : strictCocontactVectorFieldsLieSubalgebra SCC) :
      ((c • a : strictCocontactVectorFieldsLieSubalgebra SCC) :
        NegLieBracket (LieAlgebroid.tangent (I.prod 𝓘(ℝ)) (M × ℝ)).Sections) =
        c • (a : _) := rfl
  apply Subtype.ext; apply Subtype.ext
  apply (NegLieBracket.equiv ℝ (LieAlgebroid.tangent (I.prod 𝓘(ℝ)) (M × ℝ)).Sections).injective
  dsimp only [cocontactizationQuantomorphismFun]
  rw [LinearEquiv.apply_symm_apply, hsmul1, hsmul2, map_smul, LinearEquiv.apply_symm_apply]
  apply (LieAlgebroid.tangent (I.prod 𝓘(ℝ)) (M × ℝ)).sectionsEquiv.injective
  rw [LinearEquiv.apply_symm_apply, LinearMapClass.map_smul_of_tower,
    LinearEquiv.apply_symm_apply]
  exact cocontactHamVF_smul_comp_fst hn S hΘ r H

private lemma cocontactizationQuantomorphismFun_lie {n : ℕ} (hn : finrank ℝ E = 2 * n + 1)
    (S : CosymplecticGeometry.CosymplecticStructure I M n) {Θ : SmoothForm I M ℝ 1}
    (hΘ : -mextDerivₗ I 1 Θ = S.twoForm) (K F H : C^∞⟮I, M; ℝ⟯)
    (hK : ∀ x, K x = cosymplecticPoissonBracket S hn F H x) :
    cocontactizationQuantomorphismFun hn S hΘ K =
      ⁅cocontactizationQuantomorphismFun hn S hΘ F,
        cocontactizationQuantomorphismFun hn S hΘ H⁆ := by
  apply Subtype.ext; apply Subtype.ext
  apply (NegLieBracket.equiv ℝ (LieAlgebroid.tangent (I.prod 𝓘(ℝ)) (M × ℝ)).Sections).injective
  apply (LieAlgebroid.tangent (I.prod 𝓘(ℝ)) (M × ℝ)).sectionsEquiv.injective
  ext p
  simp only [cocontactizationQuantomorphismFun, Subtype.coe_mk, LieSubalgebra.coe_bracket,
    NegLieBracket.equiv_lie, map_neg, LinearEquiv.apply_symm_apply,
    LieAlgebroid.sectionsEquiv_lie, ContMDiffSection.coe_neg, Pi.neg_apply,
    LieAlgebroid.tangent_bracket_apply, mlieBracket_cocontactHamVF, neg_neg]
  exact congrArg (fun M₀ ↦ cocontactHamVF (cocontactizationOfExactCosymplectic hn S hΘ)
      (cocontactization_dim hn) M₀ p)
    (ContMDiffMap.ext fun q ↦ by
      rw [ContMDiffMap.comp_apply, hK, cocontactization_jacobiBracket_comp_fst hn S hΘ]; rfl)

private def cocontactizationQuantomorphismLieHom {n : ℕ} (hn : finrank ℝ E = 2 * n + 1)
    (S : CosymplecticGeometry.CosymplecticStructure I M n) {Θ : SmoothForm I M ℝ 1}
    (hΘ : -mextDerivₗ I 1 Θ = S.twoForm) :
    (isPoissonBracket_cosymplecticPoissonBracket S hn).PoissonLieAlgebra →ₗ⁅ℝ⁆
      strictCocontactHamLieSubalgebra (cocontactizationOfExactCosymplectic hn S hΘ)
        (cocontactization_dim hn) where
  toFun H := cocontactizationQuantomorphismFun hn S hΘ
    ((isPoissonBracket_cosymplecticPoissonBracket S hn).poissonLieAlgebraEquiv H)
  map_add' H₁ H₂ := by
    have h1 :
        (isPoissonBracket_cosymplecticPoissonBracket S hn).poissonLieAlgebraEquiv (H₁ + H₂) =
          (isPoissonBracket_cosymplecticPoissonBracket S hn).poissonLieAlgebraEquiv H₁ +
            (isPoissonBracket_cosymplecticPoissonBracket S hn).poissonLieAlgebraEquiv H₂ :=
      LinearEquiv.map_add _ H₁ H₂
    rw [h1]
    exact cocontactizationQuantomorphismFun_add hn S hΘ _ _
  map_smul' r H := by
    have h1 :
        (isPoissonBracket_cosymplecticPoissonBracket S hn).poissonLieAlgebraEquiv (r • H) =
          r • (isPoissonBracket_cosymplecticPoissonBracket S hn).poissonLieAlgebraEquiv H := by
      simp
    change cocontactizationQuantomorphismFun hn S hΘ
        ((isPoissonBracket_cosymplecticPoissonBracket S hn).poissonLieAlgebraEquiv (r • H)) =
      r • cocontactizationQuantomorphismFun hn S hΘ
        ((isPoissonBracket_cosymplecticPoissonBracket S hn).poissonLieAlgebraEquiv H)
    rw [h1]
    exact cocontactizationQuantomorphismFun_smul hn S hΘ r _
  map_lie' {F H} := cocontactizationQuantomorphismFun_lie hn S hΘ _ _ _ fun q ↦
    congrArg (· q)
      ((isPoissonBracket_cosymplecticPoissonBracket S hn).poissonLieAlgebraEquiv_lie F H)

private lemma cocontactizationQuantomorphismLieHom_apply_sectionsEquiv {n : ℕ}
    (hn : finrank ℝ E = 2 * n + 1) (S : CosymplecticGeometry.CosymplecticStructure I M n)
    {Θ : SmoothForm I M ℝ 1} (hΘ : -mextDerivₗ I 1 Θ = S.twoForm)
    (H : (isPoissonBracket_cosymplecticPoissonBracket S hn).PoissonLieAlgebra) :
    (LieAlgebroid.tangent (I.prod 𝓘(ℝ)) (M × ℝ)).sectionsEquiv (NegLieBracket.equiv ℝ _
        ((cocontactizationQuantomorphismLieHom hn S hΘ H : _).1)) =
      cocontactHamVF (cocontactizationOfExactCosymplectic hn S hΘ) (cocontactization_dim hn)
        (((isPoissonBracket_cosymplecticPoissonBracket S hn).poissonLieAlgebraEquiv H).comp
          ContMDiffMap.fst) := by
  change (LieAlgebroid.tangent (I.prod 𝓘(ℝ)) (M × ℝ)).sectionsEquiv
    (NegLieBracket.equiv ℝ _ ((NegLieBracket.equiv ℝ _).symm
      ((LieAlgebroid.tangent (I.prod 𝓘(ℝ)) (M × ℝ)).sectionsEquiv.symm _))) = _
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

private lemma cocontactization_comp_fst_eq_of_reebEtaDeriv_eq_zero {n : ℕ}
    (hn : finrank ℝ E = 2 * n + 1) (S : CosymplecticGeometry.CosymplecticStructure I M n)
    {Θ : SmoothForm I M ℝ 1} (hΘ : -mextDerivₗ I 1 Θ = S.twoForm)
    {K : C^∞⟮I.prod 𝓘(ℝ), M × ℝ; ℝ⟯}
    (hRK : reebEtaDeriv (cocontactizationOfExactCosymplectic hn S hΘ)
      (cocontactization_dim hn) K = 0) :
    let H₀ : C^∞⟮I, M; ℝ⟯ :=
      ⟨fun m ↦ K (m, 0), K.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)⟩
    H₀.comp (ContMDiffMap.fst : C^∞⟮I.prod 𝓘(ℝ), M × ℝ; I, M⟯) = K := by
  intro H₀
  refine ContMDiffMap.ext fun ⟨m, z⟩ ↦ ?_
  let g : ℝ → ℝ := fun s ↦ K (m, s)
  have hg : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ g :=
    K.contMDiff.comp ((contMDiff_const (I := 𝓘(ℝ)) (I' := I) (c := m)).prodMk
      (contMDiff_id (I := 𝓘(ℝ))))
  have hmf0 : ∀ t : ℝ, mfderiv 𝓘(ℝ) 𝓘(ℝ) g t = 0 := fun t ↦ by
    let ι : ℝ → M × ℝ := fun s ↦ (m, s)
    have hι : MDifferentiableAt 𝓘(ℝ) (I.prod 𝓘(ℝ)) ι t :=
      (mdifferentiableAt_const (I := 𝓘(ℝ)) (I' := I) (c := m)).prodMk
        (mdifferentiableAt_id (I := 𝓘(ℝ)))
    have hpair : mfderiv 𝓘(ℝ) (I.prod 𝓘(ℝ)) ι t
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1) =
        (cocontactizationOfExactCosymplectic hn S hΘ).reebEtaAt (m, t) := by
      rw [cocontactizationOfExactCosymplectic_reebEtaAt]
      apply (Manifold.tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ)) (m, t)).injective
      rw [ContinuousLinearEquiv.apply_symm_apply]
      have hf1 := congrArg
        (fun L : TangentSpace 𝓘(ℝ) t →L[ℝ] TangentSpace I m ↦
          L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1))
        (mfderiv_comp t (mdifferentiableAt_fst (I := I) (I' := 𝓘(ℝ)) (x := (m, t))) hι)
      have hf2 := congrArg
        (fun L : TangentSpace 𝓘(ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ) t ↦
          L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1))
        (mfderiv_comp t (mdifferentiableAt_snd (I := I) (I' := 𝓘(ℝ)) (x := (m, t))) hι)
      dsimp only [ContinuousLinearMap.comp_apply] at hf1 hf2
      have hfst_eq : (Manifold.tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ)) (m, t)
          (mfderiv 𝓘(ℝ) (I.prod 𝓘(ℝ)) ι t
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1))).1 =
          mfderiv (I.prod 𝓘(ℝ)) I Prod.fst (m, t)
            (mfderiv 𝓘(ℝ) (I.prod 𝓘(ℝ)) ι t
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1)) := by
        rw [mfderiv_fst, Manifold.tangentSpaceProdEquiv_apply]; rfl
      have hsnd_eq : (Manifold.tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ)) (m, t)
          (mfderiv 𝓘(ℝ) (I.prod 𝓘(ℝ)) ι t
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1))).2 =
          mfderiv (I.prod 𝓘(ℝ)) 𝓘(ℝ) Prod.snd (m, t)
            (mfderiv 𝓘(ℝ) (I.prod 𝓘(ℝ)) ι t
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1)) := by
        rw [mfderiv_snd, Manifold.tangentSpaceProdEquiv_apply]; rfl
      apply Prod.ext
      · rw [hfst_eq, ← hf1]; change mfderiv 𝓘(ℝ) I (fun _ : ℝ ↦ m) t _ = 0
        rw [mfderiv_const]; rfl
      · rw [hsnd_eq, ← hf2]; change mfderiv 𝓘(ℝ) 𝓘(ℝ) id t _ = _
        rw [mfderiv_id, ContinuousLinearMap.id_apply, NormedSpace.fromTangentSpace_symm_apply]
    have hc : mfderiv 𝓘(ℝ) 𝓘(ℝ) g t =
        (mfderiv (I.prod 𝓘(ℝ)) 𝓘(ℝ) K (m, t)).comp (mfderiv 𝓘(ℝ) (I.prod 𝓘(ℝ)) ι t) :=
      mfderiv_comp t (K.contMDiff.mdifferentiableAt (by simp)) hι
    have h1 : mvfderiv 𝓘(ℝ) g t ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1) = 0 := by
      change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g t))
        (mfderiv 𝓘(ℝ) 𝓘(ℝ) g t ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1)) = 0
      rw [hc, ContinuousLinearMap.comp_apply, hpair]
      have hrk := congrArg (· (m, t)) hRK
      rw [reebEtaDeriv_apply] at hrk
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
  exact (hg.mdifferentiable (by simp)).apply_eq_of_mfderiv_eq_zero hmf0 0 z

/-- Repaired Lie algebra isomorphism `\bar{\zeta}` (`\eqref{iso--}`):
`(C^∞(M̄), {·, ·}^{cs}) ≃ₗ⁅ℝ⁆ (X_{qcc-ham}(M̄ × ℝ), -[·, ·])`. -/
def cocontactizationQuantomorphismLieEquiv {n : ℕ} (hn : finrank ℝ E = 2 * n + 1)
    (S : CosymplecticGeometry.CosymplecticStructure I M n) {Θ : SmoothForm I M ℝ 1}
    (hΘ : -mextDerivₗ I 1 Θ = S.twoForm) :
    (isPoissonBracket_cosymplecticPoissonBracket S hn).PoissonLieAlgebra ≃ₗ⁅ℝ⁆
      strictCocontactHamLieSubalgebra (cocontactizationOfExactCosymplectic hn S hΘ)
        (cocontactization_dim hn) :=
  let SCC := cocontactizationOfExactCosymplectic hn S hΘ
  let hdim := cocontactization_dim hn
  let P := isPoissonBracket_cosymplecticPoissonBracket S hn
  LieEquiv.ofBijective (cocontactizationQuantomorphismLieHom hn S hΘ)
    ⟨fun H₁ H₂ h ↦ P.poissonLieAlgebraEquiv.injective <| ContMDiffMap.ext fun m ↦ by
      have hx := congrArg (fun Y : strictCocontactHamLieSubalgebra SCC hdim ↦
        SmoothForm.evalVectorField SCC.eta ((LieAlgebroid.tangent (I.prod 𝓘(ℝ))
          (M × ℝ)).sectionsEquiv (NegLieBracket.equiv ℝ _ (Y : _).1)) (m, (0 : ℝ))) h
      rw [cocontactizationQuantomorphismLieHom_apply_sectionsEquiv,
        cocontactizationQuantomorphismLieHom_apply_sectionsEquiv,
        evalVectorField_eta_cocontactHamVF, evalVectorField_eta_cocontactHamVF,
        ContMDiffMap.coe_neg, ContMDiffMap.coe_neg, Pi.neg_apply, Pi.neg_apply,
        ContMDiffMap.comp_apply, ContMDiffMap.comp_apply, neg_inj] at hx
      exact hx,
    fun ⟨X, hX⟩ ↦ by
      obtain ⟨K, hRK, hXK⟩ := (mem_strictCocontactHamLieSubalgebra_iff SCC hdim X).mp hX
      let H₀ : C^∞⟮I, M; ℝ⟯ :=
        ⟨fun m ↦ K (m, 0), K.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)⟩
      have hHK : H₀.comp (ContMDiffMap.fst : C^∞⟮I.prod 𝓘(ℝ), M × ℝ; I, M⟯) = K :=
        cocontactization_comp_fst_eq_of_reebEtaDeriv_eq_zero hn S hΘ hRK
      refine ⟨P.poissonLieAlgebraEquiv.symm H₀, Subtype.ext <| Subtype.ext ?_⟩
      apply (NegLieBracket.equiv ℝ _).injective
      apply (LieAlgebroid.tangent (I.prod 𝓘(ℝ)) (M × ℝ)).sectionsEquiv.injective
      rw [cocontactizationQuantomorphismLieHom_apply_sectionsEquiv, LinearEquiv.apply_symm_apply,
        hHK]
      change cocontactHamVF SCC hdim K = _
      rw [cocontactHamVF_eq_strictCocontactHamVF SCC hdim hRK]
      exact hXK.symm⟩

end CocontactizationQuantomorphism

/-! ### Section 3.4: Cocontact Evolution Vector Fields -/

section CocontactEvolution

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} (S : CocontactStructure I M n) (hn : finrank ℝ E = 2 * n + 2)

/-- Cocontact evolution vector field `\bar{X}_H^{cc} = X_H^{cc} + R^τ` (`main.tex:1452-1465`). -/
def cocontactEvolutionVF (H : C^∞⟮I, M; ℝ⟯) : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ :=
  cocontactHamVF S hn H + S.reebTau hn

theorem cocontactEvolutionVF_def (H : C^∞⟮I, M; ℝ⟯) :
    cocontactEvolutionVF S hn H = cocontactHamVF S hn H + S.reebTau hn := by rfl

theorem cocontactEvolutionVF_eq_sharp (H : C^∞⟮I, M; ℝ⟯) :
    cocontactEvolutionVF S hn H =
      S.sharp hn (mextDerivₗ I 0 (SmoothForm.ofFunction H)) -
        (H + reebEtaDeriv S hn H) • S.reebEta hn +
        ((1 : C^∞⟮I, M; ℝ⟯) - reebTauDeriv S hn H) • S.reebTau hn := by
  rw [cocontactEvolutionVF_def, cocontactHamVF_eq_sharp, sub_smul, one_smul, add_comm H]
  abel

@[simp, grind =] theorem cocontactEvolutionVF_apply (H : C^∞⟮I, M; ℝ⟯) (x : M) :
    cocontactEvolutionVF S hn H x =
      cocontactSharpLambdaAt S x (mvfderiv I H x) + S.reebTauAt x - H x • S.reebEtaAt x := by
  rw [cocontactEvolutionVF_def, ContMDiffSection.coe_add, Pi.add_apply, cocontactHamVF_apply,
    S.reebTau_apply hn]
  abel

@[simp] theorem evalVectorField_tau_cocontactEvolutionVF (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.evalVectorField S.tau (cocontactEvolutionVF S hn H) = 1 := by
  rw [cocontactEvolutionVF_def, SmoothForm.evalVectorField_add_right,
    evalVectorField_tau_cocontactHamVF, zero_add, evalVectorField_tau_reebTau]

@[simp] theorem evalVectorField_eta_cocontactEvolutionVF (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.evalVectorField S.eta (cocontactEvolutionVF S hn H) = -H := by
  rw [cocontactEvolutionVF_def, SmoothForm.evalVectorField_add_right,
    evalVectorField_eta_cocontactHamVF, evalVectorField_eta_reebTau, add_zero]

theorem interior_mextDeriv_eta_cocontactEvolutionVF (H : C^∞⟮I, M; ℝ⟯) :
    SmoothTwoForm.interiorₗ (mextDerivₗ I 1 S.eta) (cocontactEvolutionVF S hn H) =
      mextDerivₗ I 0 (SmoothForm.ofFunction H) -
        reebEtaDeriv S hn H • S.eta - reebTauDeriv S hn H • S.tau := by
  rw [cocontactEvolutionVF_def, map_add, interior_mextDeriv_eta_reebTau, add_zero,
    interior_mextDeriv_eta_cocontactHamVF]

theorem eq_cocontactEvolutionVF_iff (H : C^∞⟮I, M; ℝ⟯)
    (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) :
    X = cocontactEvolutionVF S hn H ↔
      SmoothTwoForm.interiorₗ (mextDerivₗ I 1 S.eta) X =
        mextDerivₗ I 0 (SmoothForm.ofFunction H) -
          reebEtaDeriv S hn H • S.eta - reebTauDeriv S hn H • S.tau ∧
      SmoothForm.evalVectorField S.eta X = -H ∧
      SmoothForm.evalVectorField S.tau X = 1 := by
  refine ⟨by rintro rfl; exact ⟨interior_mextDeriv_eta_cocontactEvolutionVF S hn H,
    evalVectorField_eta_cocontactEvolutionVF S hn H,
    evalVectorField_tau_cocontactEvolutionVF S hn H⟩,
    fun ⟨hdη, hη, hτ⟩ ↦ ?_⟩
  have hsub : X - S.reebTau hn = cocontactHamVF S hn H := by
    rw [eq_cocontactHamVF_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [map_sub, interior_mextDeriv_eta_reebTau, sub_zero, hdη]
    · rw [SmoothForm.evalVectorField_sub_right, evalVectorField_eta_reebTau, sub_zero, hη]
    · rw [SmoothForm.evalVectorField_sub_right, evalVectorField_tau_reebTau, hτ, sub_self]
  exact eq_add_of_sub_eq hsub

@[simp] theorem lieDeriv_cocontactEvolutionVF_tau (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.lieDeriv (cocontactEvolutionVF S hn H) S.tau = 0 := by
  rw [cocontactEvolutionVF_def, SmoothForm.lieDeriv_add_field, lieDeriv_cocontactHamVF_tau,
    S.lieDeriv_reebTau_tau hn, add_zero]

theorem lieDeriv_cocontactEvolutionVF_eta (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.lieDeriv (cocontactEvolutionVF S hn H) S.eta =
      (-reebEtaDeriv S hn H) • S.eta - reebTauDeriv S hn H • S.tau := by
  rw [cocontactEvolutionVF_def, SmoothForm.lieDeriv_add_field, lieDeriv_cocontactHamVF_eta,
    S.lieDeriv_reebTau_eta hn, add_zero]

theorem lieDeriv_cocontactEvolutionVF_mextDeriv_eta (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.lieDeriv (cocontactEvolutionVF S hn H) (mextDerivₗ I 1 S.eta) =
      -(mextDerivₗ I 0 (SmoothForm.ofFunction (reebEtaDeriv S hn H))).wedge S.eta -
        reebEtaDeriv S hn H • mextDerivₗ I 1 S.eta -
        (mextDerivₗ I 0 (SmoothForm.ofFunction (reebTauDeriv S hn H))).wedge S.tau := by
  rw [cocontactEvolutionVF_def, SmoothForm.lieDeriv_add_field,
    lieDeriv_cocontactHamVF_mextDeriv_eta, S.lieDeriv_reebTau_mextDeriv_eta hn, add_zero]

theorem isCocontactVF_cocontactEvolutionVF (H : C^∞⟮I, M; ℝ⟯) :
    IsCocontactVF S (cocontactEvolutionVF S hn H) :=
  (isCocontactVF_iff S _).mpr ⟨lieDeriv_cocontactEvolutionVF_tau S hn H, reebEtaDeriv S hn H,
    reebTauDeriv S hn H, lieDeriv_cocontactEvolutionVF_eta S hn H⟩

theorem lieDeriv_cocontactEvolutionVF_cocontactSignedVolume (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.lieDeriv (cocontactEvolutionVF S hn H) (cocontactSignedVolume S) =
      (-((n + 1 : ℝ) • reebEtaDeriv S hn H)) • cocontactSignedVolume S := by
  rw [cocontactEvolutionVF_def, SmoothForm.lieDeriv_add_field,
    lieDeriv_cocontactHamVF_cocontactSignedVolume, lieDeriv_reebTau_cocontactSignedVolume,
    add_zero]

@[simp] theorem div_cocontactEvolutionVF (H : C^∞⟮I, M; ℝ⟯) :
    (cocontactSignedVolume S).div hn (cocontactSignedVolume_apply_ne_zero S)
        (cocontactEvolutionVF S hn H) =
      -((n + 1 : ℝ) • reebEtaDeriv S hn H) := by
  rw [cocontactEvolutionVF_def, SmoothForm.div_add, div_cocontactHamVF, div_reebTau_eq_zero,
    add_zero]

@[simp] theorem vectorFieldDerivation_cocontactEvolutionVF_self (H : C^∞⟮I, M; ℝ⟯) :
    vectorFieldDerivation (cocontactEvolutionVF S hn H) H =
      reebTauDeriv S hn H - reebEtaDeriv S hn H * H := by
  rw [cocontactEvolutionVF_def, map_add, FunLike.coe_add, Pi.add_apply,
    vectorFieldDerivation_cocontactHamVF_self, ← reebTauDeriv_eq_vectorFieldDerivation S hn]
  change -(reebEtaDeriv S hn H * H) + reebTauDeriv S hn H = _
  ring

/-- Cocontact energy evolution vector field `\bar{E}_H^{cc} = E_H^{cc} + R^τ`
(`main.tex:1512-1522`). -/
def cocontactEnergyEvolutionVF (H : C^∞⟮I, M; ℝ⟯) : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ :=
  cocontactEnergyVF S hn H + S.reebTau hn

theorem cocontactEnergyEvolutionVF_def (H : C^∞⟮I, M; ℝ⟯) :
    cocontactEnergyEvolutionVF S hn H = cocontactEnergyVF S hn H + S.reebTau hn := by rfl

theorem cocontactEnergyEvolutionVF_eq_sharp (H : C^∞⟮I, M; ℝ⟯) :
    cocontactEnergyEvolutionVF S hn H =
      S.sharp hn (mextDerivₗ I 0 (SmoothForm.ofFunction H)) -
        reebEtaDeriv S hn H • S.reebEta hn +
        ((1 : C^∞⟮I, M; ℝ⟯) - reebTauDeriv S hn H) • S.reebTau hn := by
  rw [cocontactEnergyEvolutionVF_def, cocontactEnergyVF_eq_sharp, sub_smul, one_smul]
  abel

@[simp, grind =] theorem cocontactEnergyEvolutionVF_apply (H : C^∞⟮I, M; ℝ⟯) (x : M) :
    cocontactEnergyEvolutionVF S hn H x =
      cocontactSharpLambdaAt S x (mvfderiv I H x) + S.reebTauAt x := by
  rw [cocontactEnergyEvolutionVF_def, ContMDiffSection.coe_add, Pi.add_apply,
    cocontactEnergyVF_apply, S.reebTau_apply hn]

@[simp] theorem evalVectorField_tau_cocontactEnergyEvolutionVF (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.evalVectorField S.tau (cocontactEnergyEvolutionVF S hn H) = 1 := by
  rw [cocontactEnergyEvolutionVF_def, SmoothForm.evalVectorField_add_right,
    evalVectorField_tau_cocontactEnergyVF, zero_add, evalVectorField_tau_reebTau]

@[simp] theorem evalVectorField_eta_cocontactEnergyEvolutionVF (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.evalVectorField S.eta (cocontactEnergyEvolutionVF S hn H) = 0 := by
  rw [cocontactEnergyEvolutionVF_def, SmoothForm.evalVectorField_add_right,
    evalVectorField_eta_cocontactEnergyVF, evalVectorField_eta_reebTau, add_zero]

theorem interior_mextDeriv_eta_cocontactEnergyEvolutionVF (H : C^∞⟮I, M; ℝ⟯) :
    SmoothTwoForm.interiorₗ (mextDerivₗ I 1 S.eta) (cocontactEnergyEvolutionVF S hn H) =
      mextDerivₗ I 0 (SmoothForm.ofFunction H) -
        reebEtaDeriv S hn H • S.eta - reebTauDeriv S hn H • S.tau := by
  rw [cocontactEnergyEvolutionVF_def, map_add, interior_mextDeriv_eta_reebTau, add_zero,
    interior_mextDeriv_eta_cocontactEnergyVF]

@[simp] theorem lieDeriv_cocontactEnergyEvolutionVF_tau (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.lieDeriv (cocontactEnergyEvolutionVF S hn H) S.tau = 0 := by
  rw [cocontactEnergyEvolutionVF_def, SmoothForm.lieDeriv_add_field, lieDeriv_cocontactEnergyVF_tau,
    S.lieDeriv_reebTau_tau hn, add_zero]

theorem lieDeriv_cocontactEnergyEvolutionVF_eta (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.lieDeriv (cocontactEnergyEvolutionVF S hn H) S.eta =
      mextDerivₗ I 0 (SmoothForm.ofFunction H) -
        reebEtaDeriv S hn H • S.eta - reebTauDeriv S hn H • S.tau := by
  rw [cocontactEnergyEvolutionVF_def, SmoothForm.lieDeriv_add_field, lieDeriv_cocontactEnergyVF_eta,
    S.lieDeriv_reebTau_eta hn, add_zero]

@[simp] theorem div_cocontactEnergyEvolutionVF (H : C^∞⟮I, M; ℝ⟯) :
    (cocontactSignedVolume S).div hn (cocontactSignedVolume_apply_ne_zero S)
        (cocontactEnergyEvolutionVF S hn H) =
      -((n : ℝ) • reebEtaDeriv S hn H) := by
  rw [cocontactEnergyEvolutionVF_def, SmoothForm.div_add, div_cocontactEnergyVF,
    div_reebTau_eq_zero, add_zero]

theorem lieDeriv_cocontactEnergyEvolutionVF_cocontactSignedVolume (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.lieDeriv (cocontactEnergyEvolutionVF S hn H) (cocontactSignedVolume S) =
      (-((n : ℝ) • reebEtaDeriv S hn H)) • cocontactSignedVolume S := by
  rw [SmoothForm.lieDeriv_eq_div_smul _ hn (cocontactSignedVolume_apply_ne_zero S),
    div_cocontactEnergyEvolutionVF]

@[simp] theorem vectorFieldDerivation_cocontactEnergyEvolutionVF_self (H : C^∞⟮I, M; ℝ⟯) :
    vectorFieldDerivation (cocontactEnergyEvolutionVF S hn H) H = reebTauDeriv S hn H := by
  rw [cocontactEnergyEvolutionVF_def, map_add, FunLike.coe_add, Pi.add_apply,
    vectorFieldDerivation_cocontactEnergyVF_self, zero_add,
    ← reebTauDeriv_eq_vectorFieldDerivation S hn]

/-- Strict cocontact evolution vector field `\bar{\xi}_H^{cc} = ξ_H^{cc} + R^τ`
(`main.tex:1564-1572`). -/
def strictCocontactEvolutionVF (H : C^∞⟮I, M; ℝ⟯) :
    Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ :=
  strictCocontactHamVF S hn H + S.reebTau hn

theorem strictCocontactEvolutionVF_def (H : C^∞⟮I, M; ℝ⟯) :
    strictCocontactEvolutionVF S hn H = strictCocontactHamVF S hn H + S.reebTau hn := by rfl

theorem strictCocontactEvolutionVF_eq_sharp (H : C^∞⟮I, M; ℝ⟯) :
    strictCocontactEvolutionVF S hn H =
      S.sharp hn (mextDerivₗ I 0 (SmoothForm.ofFunction H)) +
        ((1 : C^∞⟮I, M; ℝ⟯) - reebTauDeriv S hn H) • S.reebTau hn - H • S.reebEta hn := by
  rw [strictCocontactEvolutionVF_def, strictCocontactHamVF_def, sub_smul, one_smul]; abel

theorem cocontactEvolutionVF_eq_strictCocontactEvolutionVF {H : C^∞⟮I, M; ℝ⟯}
    (hH : reebEtaDeriv S hn H = 0) :
    cocontactEvolutionVF S hn H = strictCocontactEvolutionVF S hn H := by
  rw [cocontactEvolutionVF_def, strictCocontactEvolutionVF_def,
    cocontactHamVF_eq_strictCocontactHamVF S hn hH]

@[simp] theorem evalVectorField_tau_strictCocontactEvolutionVF (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.evalVectorField S.tau (strictCocontactEvolutionVF S hn H) = 1 := by
  rw [strictCocontactEvolutionVF_def, SmoothForm.evalVectorField_add_right,
    evalVectorField_tau_strictCocontactHamVF, zero_add, evalVectorField_tau_reebTau]

@[simp] theorem evalVectorField_eta_strictCocontactEvolutionVF {H : C^∞⟮I, M; ℝ⟯}
    (hH : reebEtaDeriv S hn H = 0) :
    SmoothForm.evalVectorField S.eta (strictCocontactEvolutionVF S hn H) = -H := by
  rw [← cocontactEvolutionVF_eq_strictCocontactEvolutionVF S hn hH,
    evalVectorField_eta_cocontactEvolutionVF]

theorem interior_mextDeriv_eta_strictCocontactEvolutionVF {H : C^∞⟮I, M; ℝ⟯}
    (hH : reebEtaDeriv S hn H = 0) :
    SmoothTwoForm.interiorₗ (mextDerivₗ I 1 S.eta) (strictCocontactEvolutionVF S hn H) =
      mextDerivₗ I 0 (SmoothForm.ofFunction H) - reebTauDeriv S hn H • S.tau := by
  rw [← cocontactEvolutionVF_eq_strictCocontactEvolutionVF S hn hH,
    interior_mextDeriv_eta_cocontactEvolutionVF, hH, zero_smul, sub_zero]

@[simp] theorem lieDeriv_strictCocontactEvolutionVF_tau (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.lieDeriv (strictCocontactEvolutionVF S hn H) S.tau = 0 := by
  rw [strictCocontactEvolutionVF_def, SmoothForm.lieDeriv_add_field,
    lieDeriv_strictCocontactHamVF_tau, S.lieDeriv_reebTau_tau hn, add_zero]

theorem lieDeriv_strictCocontactEvolutionVF_eta {H : C^∞⟮I, M; ℝ⟯}
    (hH : reebEtaDeriv S hn H = 0) :
    SmoothForm.lieDeriv (strictCocontactEvolutionVF S hn H) S.eta =
      -reebTauDeriv S hn H • S.tau := by
  rw [← cocontactEvolutionVF_eq_strictCocontactEvolutionVF S hn hH,
    lieDeriv_cocontactEvolutionVF_eta, hH, neg_zero, zero_smul, zero_sub,
    ← neg_smul_contMDiffMap_evo]

theorem isStrictCocontactVF_strictCocontactEvolutionVF {H : C^∞⟮I, M; ℝ⟯}
    (hH : reebEtaDeriv S hn H = 0) :
    IsStrictCocontactVF S (strictCocontactEvolutionVF S hn H) :=
  (isStrictCocontactVF_iff S _).mpr ⟨lieDeriv_strictCocontactEvolutionVF_tau S hn H,
    reebTauDeriv S hn H, lieDeriv_strictCocontactEvolutionVF_eta S hn hH⟩

theorem div_strictCocontactEvolutionVF {H : C^∞⟮I, M; ℝ⟯}
    (hH : reebEtaDeriv S hn H = 0) :
    (cocontactSignedVolume S).div hn (cocontactSignedVolume_apply_ne_zero S)
        (strictCocontactEvolutionVF S hn H) = 0 := by
  rw [← cocontactEvolutionVF_eq_strictCocontactEvolutionVF S hn hH, div_cocontactEvolutionVF, hH,
    smul_zero, neg_zero]

theorem vectorFieldDerivation_strictCocontactEvolutionVF_self {H : C^∞⟮I, M; ℝ⟯}
    (hH : reebEtaDeriv S hn H = 0) :
    vectorFieldDerivation (strictCocontactEvolutionVF S hn H) H = reebTauDeriv S hn H := by
  rw [← cocontactEvolutionVF_eq_strictCocontactEvolutionVF S hn hH,
    vectorFieldDerivation_cocontactEvolutionVF_self, hH, zero_mul, sub_zero]

end CocontactEvolution

/-! ### Section 3.4 Darboux Coordinates on `CocontactDarbouxSpace n` -/

section DarbouxSection34

/-- Darboux formula for `\bar{X}_H^{cc}` (`\eqref{con-dyn-Xbar}`). -/
theorem stdCocontact_evolutionVF_apply (n : ℕ)
    (H : C^∞⟮𝓘(ℝ, CocontactDarbouxSpace n), CocontactDarbouxSpace n; ℝ⟯)
    (x : CocontactDarbouxSpace n) :
    cocontactEvolutionVF (stdCocontact n) (finrank_cocontactDarbouxSpace n) H x =
      ((1,
        fun i : Fin n ↦ fderiv ℝ H x (0, 0, Pi.single i 1, 0),
        fun i : Fin n ↦ -(fderiv ℝ H x (0, Pi.single i 1, 0, 0) +
          x.2.2.1 i * fderiv ℝ H x (0, 0, 0, 1)),
        (∑ i : Fin n, x.2.2.1 i * fderiv ℝ H x (0, 0, Pi.single i 1, 0)) - H x) :
        CocontactDarbouxSpace n) := by
  rw [cocontactEvolutionVF_def, ContMDiffSection.coe_add, Pi.add_apply, stdCocontact_hamVF_apply,
    CocontactStructure.reebTau_apply, stdCocontact_reebTauAt]
  change ((0,
    fun i : Fin n ↦ fderiv ℝ H x (0, 0, Pi.single i 1, 0),
    fun i : Fin n ↦ -(fderiv ℝ H x (0, Pi.single i 1, 0, 0) +
      x.2.2.1 i * fderiv ℝ H x (0, 0, 0, 1)),
    (∑ i : Fin n, x.2.2.1 i * fderiv ℝ H x (0, 0, Pi.single i 1, 0)) - H x) :
      CocontactDarbouxSpace n) + ((1, 0, 0, 0) : CocontactDarbouxSpace n) = _
  ext i <;> simp

/-- Integral curve ODEs for `\bar{X}_H^{cc}` (`\eqref{conham-Xbar}`): `ṫ = 1`, etc. -/
theorem stdCocontact_evolutionVF_integralCurve_equations (n : ℕ)
    (H : C^∞⟮𝓘(ℝ, CocontactDarbouxSpace n), CocontactDarbouxSpace n; ℝ⟯)
    {γ : ℝ → CocontactDarbouxSpace n}
    (hγ : IsMIntegralCurve γ
      (cocontactEvolutionVF (stdCocontact n) (finrank_cocontactDarbouxSpace n) H)) (s : ℝ) :
    HasDerivAt (fun τ ↦ (γ τ).1) 1 s ∧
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
  have hvf : (cocontactEvolutionVF (stdCocontact n) (finrank_cocontactDarbouxSpace n) H (γ s) :
      CocontactDarbouxSpace n) = _ := stdCocontact_evolutionVF_apply n H (γ s)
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

/-- Darboux formula for `\bar{E}_H^{cc}` (`\eqref{evo-dyn-coco}`). -/
theorem stdCocontact_energyEvolutionVF_apply (n : ℕ)
    (H : C^∞⟮𝓘(ℝ, CocontactDarbouxSpace n), CocontactDarbouxSpace n; ℝ⟯)
    (x : CocontactDarbouxSpace n) :
    cocontactEnergyEvolutionVF (stdCocontact n) (finrank_cocontactDarbouxSpace n) H x =
      ((1,
        fun i : Fin n ↦ fderiv ℝ H x (0, 0, Pi.single i 1, 0),
        fun i : Fin n ↦ -(fderiv ℝ H x (0, Pi.single i 1, 0, 0) +
          x.2.2.1 i * fderiv ℝ H x (0, 0, 0, 1)),
        ∑ i : Fin n, x.2.2.1 i * fderiv ℝ H x (0, 0, Pi.single i 1, 0)) :
        CocontactDarbouxSpace n) := by
  rw [cocontactEnergyEvolutionVF_def, ContMDiffSection.coe_add, Pi.add_apply,
    stdCocontact_energyVF_apply, CocontactStructure.reebTau_apply, stdCocontact_reebTauAt]
  change ((0,
    fun i : Fin n ↦ fderiv ℝ H x (0, 0, Pi.single i 1, 0),
    fun i : Fin n ↦ -(fderiv ℝ H x (0, Pi.single i 1, 0, 0) +
      x.2.2.1 i * fderiv ℝ H x (0, 0, 0, 1)),
    ∑ i : Fin n, x.2.2.1 i * fderiv ℝ H x (0, 0, Pi.single i 1, 0)) :
      CocontactDarbouxSpace n) + ((1, 0, 0, 0) : CocontactDarbouxSpace n) = _
  ext i <;> simp

/-- Integral curve ODEs for `\bar{E}_H^{cc}` (`\eqref{evo-eq-}`): `ṫ = 1`, etc. -/
theorem stdCocontact_energyEvolutionVF_integralCurve_equations (n : ℕ)
    (H : C^∞⟮𝓘(ℝ, CocontactDarbouxSpace n), CocontactDarbouxSpace n; ℝ⟯)
    {γ : ℝ → CocontactDarbouxSpace n}
    (hγ : IsMIntegralCurve γ
      (cocontactEnergyEvolutionVF (stdCocontact n) (finrank_cocontactDarbouxSpace n) H))
    (s : ℝ) :
    HasDerivAt (fun τ ↦ (γ τ).1) 1 s ∧
      (∀ i : Fin n, HasDerivAt (fun τ ↦ (γ τ).2.1 i)
        (fderiv ℝ H (γ s) (0, 0, Pi.single i 1, 0)) s) ∧
      (∀ i : Fin n, HasDerivAt (fun τ ↦ (γ τ).2.2.1 i)
        (-(fderiv ℝ H (γ s) (0, Pi.single i 1, 0, 0) +
          (γ s).2.2.1 i * fderiv ℝ H (γ s) (0, 0, 0, 1))) s) ∧
      HasDerivAt (fun τ ↦ (γ τ).2.2.2)
        (∑ i : Fin n, (γ s).2.2.1 i * fderiv ℝ H (γ s) (0, 0, Pi.single i 1, 0)) s := by
  have hode := (TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn.mp
    (hγ.isMIntegralCurveOn Set.univ) s (Set.mem_univ s)).hasDerivAt Filter.univ_mem
  have hvf : (cocontactEnergyEvolutionVF (stdCocontact n) (finrank_cocontactDarbouxSpace n) H
      (γ s) : CocontactDarbouxSpace n) = _ := stdCocontact_energyEvolutionVF_apply n H (γ s)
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

/-- Darboux formula for `\bar{\xi}_H^{cc}` when `R^η(H) = 0` (`\eqref{con-dyn-xibar}`). -/
theorem stdCocontact_strictEvolutionVF_apply (n : ℕ)
    {H : C^∞⟮𝓘(ℝ, CocontactDarbouxSpace n), CocontactDarbouxSpace n; ℝ⟯}
    (hH : reebEtaDeriv (stdCocontact n) (finrank_cocontactDarbouxSpace n) H = 0)
    (x : CocontactDarbouxSpace n) :
    strictCocontactEvolutionVF (stdCocontact n) (finrank_cocontactDarbouxSpace n) H x =
      ((1,
        fun i : Fin n ↦ fderiv ℝ H x (0, 0, Pi.single i 1, 0),
        fun i : Fin n ↦ -fderiv ℝ H x (0, Pi.single i 1, 0, 0),
        (∑ i : Fin n, x.2.2.1 i * fderiv ℝ H x (0, 0, Pi.single i 1, 0)) - H x) :
        CocontactDarbouxSpace n) := by
  have hz : fderiv ℝ H x (0, 0, 0, 1) = 0 := by
    rw [← stdCocontact_reebEtaDeriv_apply]; exact congrArg (· x) hH
  rw [← cocontactEvolutionVF_eq_strictCocontactEvolutionVF _ _ hH]
  refine (stdCocontact_evolutionVF_apply n H x).trans ?_
  change ((1,
    fun i : Fin n ↦ fderiv ℝ H x (0, 0, Pi.single i 1, 0),
    fun i : Fin n ↦ -(fderiv ℝ H x (0, Pi.single i 1, 0, 0) +
      x.2.2.1 i * fderiv ℝ H x (0, 0, 0, 1)),
    (∑ i : Fin n, x.2.2.1 i * fderiv ℝ H x (0, 0, Pi.single i 1, 0)) - H x) :
      CocontactDarbouxSpace n) =
    ((1,
      fun i : Fin n ↦ fderiv ℝ H x (0, 0, Pi.single i 1, 0),
      fun i : Fin n ↦ -fderiv ℝ H x (0, Pi.single i 1, 0, 0),
      (∑ i : Fin n, x.2.2.1 i * fderiv ℝ H x (0, 0, Pi.single i 1, 0)) - H x) :
      CocontactDarbouxSpace n)
  simp [hz]

/-- Integral curve ODEs for `\bar{\xi}_H^{cc}` (`\eqref{conham-xibar}`): `ṫ = 1`, etc. -/
theorem stdCocontact_strictEvolutionVF_integralCurve_equations (n : ℕ)
    {H : C^∞⟮𝓘(ℝ, CocontactDarbouxSpace n), CocontactDarbouxSpace n; ℝ⟯}
    (hH : reebEtaDeriv (stdCocontact n) (finrank_cocontactDarbouxSpace n) H = 0)
    {γ : ℝ → CocontactDarbouxSpace n}
    (hγ : IsMIntegralCurve γ
      (strictCocontactEvolutionVF (stdCocontact n) (finrank_cocontactDarbouxSpace n) H))
    (s : ℝ) :
    HasDerivAt (fun τ ↦ (γ τ).1) 1 s ∧
      (∀ i : Fin n, HasDerivAt (fun τ ↦ (γ τ).2.1 i)
        (fderiv ℝ H (γ s) (0, 0, Pi.single i 1, 0)) s) ∧
      (∀ i : Fin n, HasDerivAt (fun τ ↦ (γ τ).2.2.1 i)
        (-fderiv ℝ H (γ s) (0, Pi.single i 1, 0, 0)) s) ∧
      HasDerivAt (fun τ ↦ (γ τ).2.2.2)
        ((∑ i : Fin n, (γ s).2.2.1 i * fderiv ℝ H (γ s) (0, 0, Pi.single i 1, 0)) -
          H (γ s)) s := by
  have hz : ∀ x, fderiv ℝ H x (0, 0, 0, 1) = 0 := fun x ↦ by
    rw [← stdCocontact_reebEtaDeriv_apply]; exact congrArg (· x) hH
  rw [← cocontactEvolutionVF_eq_strictCocontactEvolutionVF _ _ hH] at hγ
  simpa [hz] using stdCocontact_evolutionVF_integralCurve_equations n H hγ s

end DarbouxSection34

end Papers.arxiv_2308_10336
end
