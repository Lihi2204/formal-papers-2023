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

public import Papers.arxiv_2308_10336.CocontactGradientAndTable
public import Papers.arxiv_2308_10336.ContactMorphismsAndDarboux
public import Papers.arxiv_2308_10336.CosymplecticKinetic

import TauCeti.Analysis.Calculus.DifferentialForm.LieDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.VectorField.ModelChart
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree

/-! # Kinetic Lifts of Cocontact & Contact Dynamics: Momentum Formulation (§3.6)

Formalizes Section 3.6 of `arXiv:2308.10336`:
1. Cocontact momentum-to-density map `\bar{\Psi}^*` (`\eqref{Delta-*}`), regular dual space
   `\mathfrak{X}^*_{\mathrm{cc-ham}}(\bar{N})` (`\eqref{cc-Ham-alg}`), L² pairing
   (`\eqref{cc-dual-comp}`), coadjoint action `ad^*_{X_H^{cc}} \bar{\Upsilon} =
   \mathcal{L}_{X_H^{cc}} \bar{\Upsilon} - (n + 1) R^\eta(H) \bar{\Upsilon}`, and Darboux
   formulas (`main.tex:1835, 1843`).
2. Autonomous contact momentum-to-density map `\Psi^*` (`\eqref{Psi-*}`), dual space
   `\mathfrak{X}^*_{\mathrm{c-ham}}(N)` (`\eqref{c-Ham-alg}`), L² pairing, coadjoint action
   `ad^*_{X_H^c} \Upsilon`, and Darboux coordinate formula (`main.tex:1871`). -/

public section
noncomputable section

namespace Papers.arxiv_2308_10336

open Bundle Filter Manifold Module TauCeti VectorField CocontactGeometry
open scoped ContDiff Manifold Topology

section CompactSupportHelpers

private lemma isCompact_tsupport_interior_of_tsupport_fun {E H₀ M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H₀]
    {I : ModelWithCorners ℝ E H₀} [TopologicalSpace M] [ChartedSpace H₀ M] [IsManifold I ∞ M]
    {k : ℕ} (ν : SmoothForm I M ℝ (k + 1)) (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯)
    (f : C^∞⟮I, M; ℝ⟯) (hc : IsCompact (_root_.tsupport (α := ℝ) ⇑f)) :
    IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (((f • ν).interior X).1)) := by
  refine hc.of_isClosed_subset (_root_.isClosed_tsupport _)
    (closure_minimal (fun x hx ↦ by_contra fun hmem ↦ hx ?_) (_root_.isClosed_tsupport _))
  have hf0 : f x = 0 := _root_.image_eq_zero_of_notMem_tsupport hmem
  ext v
  rw [SmoothForm.interior_apply, SmoothForm.smul_contMDiffMap_apply, hf0, zero_smul]
  rfl

private lemma isCompact_tsupport_smul_mul_of_tsupport_fun {E H₀ M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H₀]
    {I : ModelWithCorners ℝ E H₀} [TopologicalSpace M] [ChartedSpace H₀ M] [IsManifold I ∞ M]
    {k : ℕ} (ν : SmoothForm I M ℝ k) (f g : C^∞⟮I, M; ℝ⟯)
    (hc : IsCompact (_root_.tsupport (α := ℝ) ⇑f)) :
    IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (((f * g) • ν).1)) := by
  refine hc.of_isClosed_subset (_root_.isClosed_tsupport _)
    (closure_minimal (fun x hx ↦ by_contra fun hmem ↦ hx ?_) (_root_.isClosed_tsupport _))
  have hf0 : f x = 0 := _root_.image_eq_zero_of_notMem_tsupport hmem
  ext v
  rw [SmoothForm.smul_contMDiffMap_apply, ContMDiffMap.coe_mul, Pi.mul_apply, hf0, zero_mul,
    zero_smul]
  rfl

private lemma isCompact_tsupport_derivation_of_tsupport_fun {E H₀ M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H₀]
    {I : ModelWithCorners ℝ E H₀} [TopologicalSpace M] [ChartedSpace H₀ M] [IsManifold I ∞ M]
    {k : ℕ} (ν : SmoothForm I M ℝ k) (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯)
    (f : C^∞⟮I, M; ℝ⟯) (hc : IsCompact (_root_.tsupport (α := ℝ) ⇑f)) :
    IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ)
      ((vectorFieldDerivation X f • ν).1)) := by
  refine hc.of_isClosed_subset (_root_.isClosed_tsupport _)
    (closure_minimal (fun x hx ↦ by_contra fun hmem ↦ hx ?_) (_root_.isClosed_tsupport _))
  have hfev : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [(_root_.isClosed_tsupport _).isOpen_compl.mem_nhds hmem] with y hy
    exact _root_.image_eq_zero_of_notMem_tsupport hy
  have hdx : vectorFieldDerivation X f x = 0 := by
    have hdf : mvfderiv I f x = 0 := by
      rw [Filter.EventuallyEq.mvfderiv_eq hfev]
      change mvfderiv I (fun _ ↦ (0 : ℝ)) x = 0; rw [mvfderiv_const]
    simp [ContMDiffSection.vectorFieldDerivation_apply_apply, hdf]
  ext v
  rw [SmoothForm.smul_contMDiffMap_apply, hdx, zero_smul]
  rfl

private lemma neg_smul_toRoughForm {E H₀ M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀} [TopologicalSpace M] [ChartedSpace H₀ M]
    [IsManifold I ∞ M] {k : ℕ} (f : C^∞⟮I, M; ℝ⟯) (ν : SmoothForm I M ℝ k) :
    ((-f) • ν).1 = (-1 : ℝ) • (f • ν).1 := by
  funext x; ext v; simp [SmoothForm.coe_smul_contMDiffMap]

private lemma neg_smul_contMDiffMap' {E H₀ M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀} [TopologicalSpace M] [ChartedSpace H₀ M]
    [IsManifold I ∞ M] {k : ℕ} (f : C^∞⟮I, M; ℝ⟯) (φ : SmoothForm I M ℝ k) :
    (-f) • φ = -(f • φ) := by
  apply Subtype.ext; funext x; ext v; simp [SmoothForm.coe_smul_contMDiffMap]

private lemma integralTopForm_reindex_finCongr {E H₀ M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H₀]
    {I : ModelWithCorners ℝ E H₀} [TopologicalSpace M] [ChartedSpace H₀ M] [IsManifold I 1 M]
    {k k' : ℕ} (h : k = k') (o : Manifold.Orientation I M (Fin k)) (φ : SmoothForm I M ℝ k) :
    integralTopForm (o.reindex (finCongr h)) (SmoothForm.castDegree h φ).1 =
      integralTopForm o φ.1 := by
  subst h
  rw [SmoothForm.castDegree_rfl]
  have ho : o.reindex (finCongr rfl) = o := by
    apply Manifold.Orientation.ext
    intro x
    rw [Manifold.Orientation.orientationAt_reindex]
    have hrfl : finCongr (rfl : k = k) = Equiv.refl (Fin k) := by ext i; rfl
    rw [hrfl, _root_.Orientation.reindex_refl]
    rfl
  rw [ho]

end CompactSupportHelpers

/-! ### Cocontact Momentum Formulation (`main.tex:1767-1853`) -/

section CocontactMomentum

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} (S : CocontactStructure I M n) (hn : finrank ℝ E = 2 * n + 2)

private lemma cocontact_sharp_add (α β : SmoothForm I M ℝ 1) :
    S.sharp hn (α + β) = S.sharp hn α + S.sharp hn β := by
  rw [← S.flatEquiv_symm_apply hn, ← S.flatEquiv_symm_apply hn, ← S.flatEquiv_symm_apply hn,
    map_add]

private lemma cocontact_sharp_smul (c : ℝ) (α : SmoothForm I M ℝ 1) :
    S.sharp hn (c • α) = c • S.sharp hn α := by
  rw [← S.flatEquiv_symm_apply hn, ← S.flatEquiv_symm_apply hn, map_smul]

/-- Cocontact momentum-to-density map `\bar{\Psi}^* : \Gamma^1(\bar{N}) → C^∞(\bar{N})`
(`\eqref{Delta-*}`): `div(\sharp^{cc} \bar{\Upsilon}) - R^\eta⟨\bar{\Upsilon}, R^\eta⟩ -
R^\tau⟨\bar{\Upsilon}, R^\tau⟩ - ⟨\bar{\Upsilon}, R^\eta⟩`. -/
def cocontactMomentumToDensity : SmoothForm I M ℝ 1 →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ where
  toFun Υ :=
    (cocontactSignedVolume S).div hn (cocontactSignedVolume_apply_ne_zero S) (S.sharp hn Υ) -
      reebEtaDeriv S hn (SmoothForm.evalVectorField Υ (S.reebEta hn)) -
      reebTauDeriv S hn (SmoothForm.evalVectorField Υ (S.reebTau hn)) -
      SmoothForm.evalVectorField Υ (S.reebEta hn)
  map_add' Υ₁ Υ₂ := by
    rw [cocontact_sharp_add, SmoothForm.div_add, SmoothForm.evalVectorField_add_left,
      SmoothForm.evalVectorField_add_left, map_add, map_add]
    abel
  map_smul' c Υ := by
    rw [cocontact_sharp_smul, SmoothForm.div_smul, SmoothForm.evalVectorField_smul_left,
      SmoothForm.evalVectorField_smul_left, (reebEtaDeriv S hn).map_smul,
      (reebTauDeriv S hn).map_smul, RingHom.id_apply, smul_sub, smul_sub, smul_sub]

@[simp, grind =] theorem cocontactMomentumToDensity_apply (Υ : SmoothForm I M ℝ 1) :
    cocontactMomentumToDensity S hn Υ =
      (cocontactSignedVolume S).div hn (cocontactSignedVolume_apply_ne_zero S) (S.sharp hn Υ) -
        reebEtaDeriv S hn (SmoothForm.evalVectorField Υ (S.reebEta hn)) -
        reebTauDeriv S hn (SmoothForm.evalVectorField Υ (S.reebTau hn)) -
        SmoothForm.evalVectorField Υ (S.reebEta hn) := by rfl

/-- Equivalent bivector-divergence formula for `\bar{\Psi}^*`:
`\bar{\Psi}^*(\bar{\Upsilon}) = div(\sharp_{\Lambda^{cc}} \bar{\Upsilon}) -
⟨\bar{\Upsilon}, R^\eta⟩`. -/
theorem cocontactMomentumToDensity_eq_div_sharpLambda_sub (Υ : SmoothForm I M ℝ 1) :
    cocontactMomentumToDensity S hn Υ =
      (cocontactSignedVolume S).div hn (cocontactSignedVolume_apply_ne_zero S)
          (cocontactSharpLambda S hn Υ) -
        SmoothForm.evalVectorField Υ (S.reebEta hn) := by
  have hdef := cocontactSharpLambda_def S hn Υ
  have hrη : vectorFieldDerivation (S.reebEta hn) (SmoothForm.evalVectorField Υ (S.reebEta hn)) =
      reebEtaDeriv S hn (SmoothForm.evalVectorField Υ (S.reebEta hn)) :=
    ContMDiffMap.ext fun x ↦ by
      rw [ContMDiffSection.vectorFieldDerivation_apply_apply, S.reebEta_apply hn,
        reebEtaDeriv_apply]
  have hrτ : vectorFieldDerivation (S.reebTau hn) (SmoothForm.evalVectorField Υ (S.reebTau hn)) =
      reebTauDeriv S hn (SmoothForm.evalVectorField Υ (S.reebTau hn)) :=
    ContMDiffMap.ext fun x ↦ by
      rw [ContMDiffSection.vectorFieldDerivation_apply_apply, S.reebTau_apply hn,
        reebTauDeriv_apply]
  rw [cocontactMomentumToDensity_apply, hdef, SmoothForm.div_sub, SmoothForm.div_sub,
    SmoothForm.div_smul_contMDiffMap, SmoothForm.div_smul_contMDiffMap, div_reebEta_eq_zero,
    div_reebTau_eq_zero, mul_zero, mul_zero, zero_add, zero_add, hrη, hrτ]

/-- Regular dual space `\mathfrak{X}^*_{\mathrm{cc-ham}}(\bar{N})` (`\eqref{cc-Ham-alg}`). -/
def cocontactDualMem (Υ : SmoothForm I M ℝ 1) : Prop :=
  cocontactMomentumToDensity S hn Υ ≠ 0 ∨ Υ = 0

@[simp, grind =] theorem cocontactDualMem_iff (Υ : SmoothForm I M ℝ 1) :
    cocontactDualMem S hn Υ ↔ cocontactMomentumToDensity S hn Υ ≠ 0 ∨ Υ = 0 := Iff.rfl

private lemma evalVectorField_cocontactHamVF_eq (Υ : SmoothForm I M ℝ 1) (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.evalVectorField Υ (cocontactHamVF S hn H) =
      -vectorFieldDerivation (cocontactSharpLambda S hn Υ) H -
        H * SmoothForm.evalVectorField Υ (S.reebEta hn) := by
  refine ContMDiffMap.ext fun x ↦ ?_
  rw [SmoothForm.evalVectorField_apply, cocontactHamVF_apply, map_sub, map_smul,
    ← cocontactBivectorAt_eq_eval_sharpLambdaAt S hn, cocontactBivectorAt_skew,
    cocontactBivectorAt_eq_eval_sharpLambdaAt S hn, ContMDiffMap.coe_sub, ContMDiffMap.coe_neg,
    ContMDiffMap.coe_mul, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply,
    ContMDiffSection.vectorFieldDerivation_apply_apply, cocontactSharpLambda_apply,
    SmoothForm.evalVectorField_apply, S.reebEta_apply hn, smul_eq_mul, mul_comm]

/-- Cocontact L² duality pairing (`\eqref{cc-dual-comp}`):
`∫ ⟨\bar{\Upsilon}, X_H^{cc}⟩ \bar{\nu} = ∫ H \cdot \bar{\Psi}^*(\bar{\Upsilon}) \bar{\nu}`. -/
theorem cocontactDualPairing [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
    (o : Manifold.Orientation I M (Fin (2 * n + 2))) (Υ : SmoothForm I M ℝ 1)
    (H : C^∞⟮I, M; ℝ⟯) (hc : IsCompact (_root_.tsupport (α := ℝ) ⇑H)) :
    integralTopForm o
        ((SmoothForm.evalVectorField Υ (cocontactHamVF S hn H) • cocontactSignedVolume S).1) =
      integralTopForm o (((H * cocontactMomentumToDensity S hn Υ) •
        cocontactSignedVolume S).1) := by
  let ν := cocontactSignedVolume S
  let X := cocontactSharpLambda S hn Υ
  let g := SmoothForm.evalVectorField Υ (S.reebEta hn)
  have hν : ∀ x, ν.1 x ≠ 0 := cocontactSignedVolume_apply_ne_zero S
  have hibp := SmoothForm.integralTopForm_vectorFieldDerivation_mul_eq_neg ν hn hν o X H 1
    (by
      have heq1 : ((H * (1 : C^∞⟮I, M; ℝ⟯)) • ν).interior X = (H • ν).interior X := by
        rw [mul_one]
      rw [heq1]
      exact isCompact_tsupport_interior_of_tsupport_fun ν X H hc)
  have hder1 : vectorFieldDerivation X (1 : C^∞⟮I, M; ℝ⟯) = 0 := Derivation.map_one_eq_zero _
  rw [hder1, zero_add, one_mul, mul_one] at hibp
  have hL : (SmoothForm.evalVectorField Υ (cocontactHamVF S hn H) • ν).1 =
      (-(vectorFieldDerivation X H) • ν).1 + ((-(H * g)) • ν).1 := by
    rw [evalVectorField_cocontactHamVF_eq S hn Υ H, sub_eq_add_neg, add_smul,
      SmoothForm.add_toRoughForm]
  have hR : ((H * cocontactMomentumToDensity S hn Υ) • ν).1 =
      ((H * ν.div hn hν X) • ν).1 + ((-(H * g)) • ν).1 := by
    rw [cocontactMomentumToDensity_eq_div_sharpLambda_sub S hn Υ, mul_sub, sub_eq_add_neg,
      add_smul, SmoothForm.add_toRoughForm]
  have hc1 : IsCompact (_root_.tsupport (α := E [⋀^Fin (2 * n + 2)]→L[ℝ] ℝ)
      ((-(vectorFieldDerivation X H) • ν).1)) := by
    rw [neg_smul_toRoughForm]
    exact (isCompact_tsupport_derivation_of_tsupport_fun ν X H hc).of_isClosed_subset
      (_root_.isClosed_tsupport _) (RoughForm.tsupport_smul_subset _ _)
  have hc2 : IsCompact (_root_.tsupport (α := E [⋀^Fin (2 * n + 2)]→L[ℝ] ℝ)
      (((-(H * g)) • ν).1)) := by
    have heq : (-(H * g) • ν).1 = ((H * (-g)) • ν).1 := by rw [mul_neg]
    rw [heq]
    exact isCompact_tsupport_smul_mul_of_tsupport_fun ν H (-g) hc
  have hc3 : IsCompact (_root_.tsupport (α := E [⋀^Fin (2 * n + 2)]→L[ℝ] ℝ)
      (((H * ν.div hn hν X) • ν).1)) :=
    isCompact_tsupport_smul_mul_of_tsupport_fun ν H (ν.div hn hν X) hc
  have haddL := integralTopForm_add o
    (((-(vectorFieldDerivation X H) • ν).isSmoothForm).of_le (by simp))
    ((((-(H * g)) • ν).isSmoothForm).of_le (by simp)) hc1 hc2
  have haddR := integralTopForm_add o
    ((((H * ν.div hn hν X) • ν).isSmoothForm).of_le (by simp))
    ((((-(H * g)) • ν).isSmoothForm).of_le (by simp)) hc3 hc2
  rw [hL, haddL, hR, haddR, neg_smul_toRoughForm, integralTopForm_smul, hibp,
    neg_one_mul, neg_neg]

/-- Compact-manifold version of `cocontactDualPairing`. -/
theorem cocontactDualPairing_of_compactSpace [BoundarylessManifold I M] [T2Space M]
    [CompactSpace M] (o : Manifold.Orientation I M (Fin (2 * n + 2)))
    (Υ : SmoothForm I M ℝ 1) (H : C^∞⟮I, M; ℝ⟯) :
    integralTopForm o
        ((SmoothForm.evalVectorField Υ (cocontactHamVF S hn H) • cocontactSignedVolume S).1) =
      integralTopForm o (((H * cocontactMomentumToDensity S hn Υ) •
        cocontactSignedVolume S).1) :=
  cocontactDualPairing S hn o Υ H (isClosed_tsupport _).isCompact

/-- Cocontact coadjoint action (`main.tex:1848`):
`ad^*_{X_H^{cc}} \bar{\Upsilon} = \mathcal{L}_{X_H^{cc}} \bar{\Upsilon} -
(n + 1) R^\eta(H) \bar{\Upsilon}`. -/
def cocontactCoadjointAction (H : C^∞⟮I, M; ℝ⟯) (Υ : SmoothForm I M ℝ 1) :
    SmoothForm I M ℝ 1 :=
  SmoothForm.lieDeriv (cocontactHamVF S hn H) Υ -
    ((n + 1 : ℝ) • reebEtaDeriv S hn H) • Υ

theorem cocontactCoadjointAction_def (H : C^∞⟮I, M; ℝ⟯) (Υ : SmoothForm I M ℝ 1) :
    cocontactCoadjointAction S hn H Υ =
      SmoothForm.lieDeriv (cocontactHamVF S hn H) Υ -
        ((n + 1 : ℝ) • reebEtaDeriv S hn H) • Υ := by rfl

/-- Coadjoint pairing identity on a closed cocontact manifold:
`∫ ⟨\bar{\Upsilon}, -[X_H^{cc}, X_K^{cc}]⟩ \bar{\nu} =
∫ ⟨ad^*_{X_H^{cc}} \bar{\Upsilon}, X_K^{cc}⟩ \bar{\nu}`. -/
theorem cocontactCoadjointAction_pairing [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin (2 * n + 2)))
    (H K : C^∞⟮I, M; ℝ⟯) (Υ : SmoothForm I M ℝ 1) :
    integralTopForm o
        ((SmoothForm.evalVectorField Υ (cocontactHamVF S hn (cocontactJacobiBracket S hn H K)) •
          cocontactSignedVolume S).1) =
      integralTopForm o
        ((SmoothForm.evalVectorField (cocontactCoadjointAction S hn H Υ)
          (cocontactHamVF S hn K) • cocontactSignedVolume S).1) := by
  have hbr : cocontactHamVF S hn (cocontactJacobiBracket S hn H K) =
      -((LieAlgebroid.tangent I M).bracket (cocontactHamVF S hn H) (cocontactHamVF S hn K)) := by
    ext x
    rw [ContMDiffSection.coe_neg, Pi.neg_apply, LieAlgebroid.tangent_bracket_apply,
      mlieBracket_cocontactHamVF S hn H K x, neg_neg]
  rw [hbr,
    SmoothForm.integralTopForm_evalVectorField_neg_bracket_eq_lieDeriv_add_div_of_compactSpace
      (cocontactSignedVolume S) hn (cocontactSignedVolume_apply_ne_zero S) o
      (cocontactHamVF S hn H) (cocontactHamVF S hn K) Υ, div_cocontactHamVF S hn H,
    neg_smul_contMDiffMap', ← sub_eq_add_neg, ← cocontactCoadjointAction_def]

end CocontactMomentum

/-! ### Cocontact Darboux Momentum Formula (`main.tex:1835, 1843`) -/

section CocontactDarbouxMomentum

private def stdOmegaQP (n : ℕ) : ((Fin n → ℝ) × (Fin n → ℝ)) [⋀^Fin 2]→L[ℝ] ℝ where
  toFun v := ∑ i : Fin n, ((v 0).1 i * (v 1).2 i - (v 1).1 i * (v 0).2 i)
  map_update_add' v i x y := by
    fin_cases i <;> simp [Finset.sum_add_distrib, add_mul, mul_add] <;> ring
  map_update_smul' v i c x := by
    fin_cases i <;> simp [smul_eq_mul, Finset.mul_sum, mul_sub, mul_left_comm, mul_assoc]
  map_eq_zero_of_eq' v i j hij h := by fin_cases i <;> fin_cases j <;> simp_all [sub_self]
  cont := by fun_prop

private def stdCocontactDtCLM (n : ℕ) : CocontactDarbouxSpace n →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ((Fin n → ℝ) × (Fin n → ℝ) × ℝ)

private def stdCocontactDtAlt (n : ℕ) : CocontactDarbouxSpace n [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (CocontactDarbouxSpace n) ℝ (0 : Fin 1)
    (stdCocontactDtCLM n)

private def stdCocontactDzCLM (n : ℕ) : CocontactDarbouxSpace n →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).comp
    ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ _))

private def stdCocontactDzAlt (n : ℕ) : CocontactDarbouxSpace n [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (CocontactDarbouxSpace n) ℝ (0 : Fin 1)
    (stdCocontactDzCLM n)

private def stdCocontactPrQP (n : ℕ) :
    CocontactDarbouxSpace n →L[ℝ] (Fin n → ℝ) × (Fin n → ℝ) :=
  ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)).comp
    (ContinuousLinearMap.snd ℝ ℝ _)).prod
  ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).comp
    ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ _)))

private lemma stdCocontact_mextDeriv_oneFormEta (n : ℕ) :
    mextDerivₗ 𝓘(ℝ, CocontactDarbouxSpace n) 1 (stdCocontactOneFormEta n) =
      SmoothForm.const ((stdOmegaQP n).compContinuousLinearMap (stdCocontactPrQP n)) := by
  ext x v
  have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  rw [hv, mextDerivₗ_apply, mextDeriv_stdCocontactOneFormEta_apply, SmoothForm.const_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rfl

private lemma stdCocontact_eta_wedge_pow_eq (n : ℕ) (x : CocontactDarbouxSpace n) :
    ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        ((stdCocontactOneFormEta n).1 x)
        (((SmoothForm.const ((stdOmegaQP n).compContinuousLinearMap
          (stdCocontactPrQP n))).1 x).wedgePow n) =
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        ((SmoothForm.const (stdCocontactDzAlt n)).1 x)
        (((SmoothForm.const ((stdOmegaQP n).compContinuousLinearMap
          (stdCocontactPrQP n))).1 x).wedgePow n) := by
  let dzForm : SmoothForm 𝓘(ℝ, CocontactDarbouxSpace n) (CocontactDarbouxSpace n) ℝ 1 :=
    SmoothForm.const (stdCocontactDzAlt n)
  let ωForm : SmoothForm 𝓘(ℝ, CocontactDarbouxSpace n) (CocontactDarbouxSpace n) ℝ 2 :=
    SmoothForm.const ((stdOmegaQP n).compContinuousLinearMap (stdCocontactPrQP n))
  let βx : ((Fin n → ℝ) × (Fin n → ℝ)) [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingleton ℝ ((Fin n → ℝ) × (Fin n → ℝ)) ℝ (0 : Fin 1)
      (-∑ i : Fin n, x.2.2.1 i •
        ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))))
  let prQPx : TangentSpace 𝓘(ℝ, CocontactDarbouxSpace n) x →L[ℝ] (Fin n → ℝ) × (Fin n → ℝ) :=
    (stdCocontactPrQP n).comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap
  have h1 : (stdCocontactOneFormEta n - dzForm).1 x = βx.compContinuousLinearMap prQPx := by
    ext v
    have hv : v = ![v 0] := by funext i; fin_cases i; rfl
    rw [sub_eq_add_neg, SmoothForm.add_toRoughForm, SmoothForm.neg_toRoughForm, Pi.add_apply,
      Pi.neg_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply,
      hv, stdCocontactOneFormEta_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have hdz_v : dzForm.1 x ![v 0] = (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (v 0)).2.2.2 := by
      simp only [dzForm, SmoothForm.const_apply, stdCocontactDzAlt,
        ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_zero,
        stdCocontactDzCLM]
      rfl
    have hβ_v : βx (⇑prQPx ∘ ![v 0]) =
        -∑ i : Fin n, x.2.2.1 i * (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (v 0)).2.1 i := by
      dsimp only [βx, prQPx]
      rw [ContinuousAlternatingMap.ofSubsingleton_apply_apply]
      simp only [Function.comp_apply, Matrix.cons_val_zero, neg_apply, sum_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      rfl
    rw [hdz_v, hβ_v]
    change (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (v 0)).2.2.2 -
        ∑ i : Fin n, x.2.2.1 i * (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (v 0)).2.1 i +
        -(NormedSpace.fromTangentSpace (𝕜 := ℝ) x (v 0)).2.2.2 = _
    ring
  have h2 : (ωForm.1 x).wedgePow n = ((stdOmegaQP n).wedgePow n).compContinuousLinearMap prQPx := by
    ext w
    rw [SmoothForm.const_toRoughForm, ContinuousAlternatingMap.wedgePow_compContinuousLinearMap]
    rfl
  have hzero : ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂ βx ((stdOmegaQP n).wedgePow n) = 0 :=
    ContinuousAlternatingMap.eq_zero_of_finrank_lt _ (by simp [Module.finrank_prod]; omega)
  have hdiff : ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂ ((stdCocontactOneFormEta n - dzForm).1 x)
      ((ωForm.1 x).wedgePow n) = 0 := by
    rw [h1, h2, ← ContinuousAlternatingMap.pairedWedge_compContinuousLinearMap, hzero]; rfl
  have hsub : (stdCocontactOneFormEta n).1 x =
      (stdCocontactOneFormEta n - dzForm).1 x + dzForm.1 x := by
    rw [sub_eq_add_neg, SmoothForm.add_toRoughForm, SmoothForm.neg_toRoughForm, Pi.add_apply,
      Pi.neg_apply, neg_add_cancel_right]
  rw [hsub, ContinuousAlternatingMap.pairedWedge_add_left, hdiff, zero_add]

private lemma stdCocontact_signedVolume_const (n : ℕ) (y z : CocontactDarbouxSpace n)
    (v : Fin (2 * n + 2) → CocontactDarbouxSpace n) :
    (cocontactSignedVolume (stdCocontact n)).1 y
        (fun i ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (v i)) =
      (cocontactSignedVolume (stdCocontact n)).1 z
        (fun i ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (v i)) := by
  let dtAlt := stdCocontactDtAlt n
  let dzAlt := stdCocontactDzAlt n
  let prQP := stdCocontactPrQP n
  let ωQP := stdOmegaQP n
  let dzForm : SmoothForm 𝓘(ℝ, CocontactDarbouxSpace n) (CocontactDarbouxSpace n) ℝ 1 :=
    SmoothForm.const dzAlt
  let ωForm : SmoothForm 𝓘(ℝ, CocontactDarbouxSpace n) (CocontactDarbouxSpace n) ℝ 2 :=
    SmoothForm.const (ωQP.compContinuousLinearMap prQP)
  let eSymm (p : CocontactDarbouxSpace n) :
      CocontactDarbouxSpace n →L[ℝ] TangentSpace 𝓘(ℝ, CocontactDarbouxSpace n) p :=
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm : _ →L[ℝ] _)
  have hτ : ∀ p, (((stdCocontact n).tau.1 p).compContinuousLinearMap (eSymm p)) = dtAlt :=
    fun p ↦ ContinuousAlternatingMap.ext fun w ↦ by
      have hw : w = ![w 0] := by funext i; fin_cases i; rfl
      have hcomp_vec : (⇑(eSymm p) ∘ ![w 0]) = ![eSymm p (w 0)] := by
        funext i; fin_cases i; rfl
      rw [hw, ContinuousAlternatingMap.compContinuousLinearMap_apply, hcomp_vec]
      have hτp := congrArg (fun α : SmoothForm _ _ ℝ 1 ↦ α.1 p ![eSymm p (w 0)])
        (stdCocontact_tau n)
      rw [hτp, stdCocontactOneFormTau_apply]; rfl
  have hη_p : ∀ p, (stdCocontact n).eta.1 p = (stdCocontactOneFormEta n).1 p := fun p ↦
    congrArg (fun α : SmoothForm _ _ ℝ 1 ↦ α.1 p) (stdCocontact_eta n)
  have hdη_p : ∀ p, (mextDerivₗ 𝓘(ℝ, CocontactDarbouxSpace n) 1 (stdCocontact n).eta).1 p =
      ωForm.1 p := fun p ↦ by
    have h1 : mextDerivₗ 𝓘(ℝ, CocontactDarbouxSpace n) 1 (stdCocontact n).eta = ωForm := by
      rw [stdCocontact_eta, stdCocontact_mextDeriv_oneFormEta]
    exact congrArg (fun α : SmoothForm _ _ ℝ 2 ↦ α.1 p) h1
  have hdz : ∀ p, (dzForm.1 p).compContinuousLinearMap (eSymm p) = dzAlt := fun p ↦ by
    ext w
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_apply,
      dzForm, SmoothForm.const_apply, eSymm, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
  have hω_p : ∀ p, ((ωForm.1 p).wedgePow n).compContinuousLinearMap (eSymm p) =
      (ωQP.compContinuousLinearMap prQP).wedgePow n := fun p ↦ by
    rw [ContinuousAlternatingMap.wedgePow_compContinuousLinearMap]
    congr 1; ext w
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_apply,
      ωForm, SmoothForm.const_apply, eSymm, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
  have hval : ∀ p, (cocontactSignedVolume (stdCocontact n)).1 p
      (fun i ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (v i)) =
      ((-1 : ℝ) ^ (n * (n - 1) / 2) * (n.factorial : ℝ)⁻¹) *
        (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂ dtAlt
          (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
            (ContinuousLinearMap.mul ℝ ℝ).continuous₂ dzAlt
            ((ωQP.compContinuousLinearMap prQP).wedgePow n)))
          (v ∘ Fin.cast (by omega : 1 + (1 + 2 * n) = 2 * n + 2)) := fun p ↦ by
    have hvec : ((fun i ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (v i)) ∘
        Fin.cast (by omega : 1 + 2 * n + 1 = 2 * n + 2)) ∘
        Fin.cast (by omega : 1 + (1 + 2 * n) = 1 + 2 * n + 1) =
        ⇑(eSymm p) ∘ (v ∘ Fin.cast (by omega : 1 + (1 + 2 * n) = 2 * n + 2)) :=
      funext fun i ↦ congrArg (fun j ↦ eSymm p (v j)) (Fin.ext rfl)
    rw [cocontactSignedVolume_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      cocontactVolumeForm_apply_eq, cocontactTopForm_apply_eq_wedge_wedge, ← mul_assoc, hvec]
    congr 1
    rw [SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
      SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
      SmoothForm.wedgePow_apply, hη_p p, hdη_p p, stdCocontact_eta_wedge_pow_eq n p,
      ← ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.pairedWedge_compContinuousLinearMap,
      ContinuousAlternatingMap.pairedWedge_compContinuousLinearMap, hτ p, hdz p, hω_p p]
  rw [hval y, hval z]


/-- Cocontact Darboux coordinate formula for `\bar{\Psi}^*` (`main.tex:1843`):
`\bar{\Psi}^*(\bar{\Upsilon}) = ∑ i, (∂\bar{\Upsilon}^i/∂q^i - ∂\bar{\Upsilon}_i/∂p_i -
p_i (∂\bar{\Upsilon}_z/∂p_i - ∂\bar{\Upsilon}^i/∂z)) - (n + 1) \bar{\Upsilon}_z`. -/
theorem stdCocontact_momentumToDensity_apply (n : ℕ)
    (Υ : SmoothForm 𝓘(ℝ, CocontactDarbouxSpace n) (CocontactDarbouxSpace n) ℝ 1)
    (x : CocontactDarbouxSpace n) :
    cocontactMomentumToDensity (stdCocontact n) (finrank_cocontactDarbouxSpace n) Υ x =
      ∑ i : Fin n,
        (fderiv ℝ (fun y : CocontactDarbouxSpace n ↦ Υ.1 y ![(0, 0, Pi.single i (1 : ℝ), 0)]) x
            (0, Pi.single i 1, 0, 0) -
          fderiv ℝ (fun y : CocontactDarbouxSpace n ↦ Υ.1 y ![(0, Pi.single i (1 : ℝ), 0, 0)]) x
            (0, 0, Pi.single i 1, 0) -
          x.2.2.1 i *
            (fderiv ℝ (fun y : CocontactDarbouxSpace n ↦ Υ.1 y ![(0, 0, 0, (1 : ℝ))]) x
                (0, 0, Pi.single i 1, 0) -
              fderiv ℝ (fun y : CocontactDarbouxSpace n ↦
                  Υ.1 y ![(0, 0, Pi.single i (1 : ℝ), 0)]) x (0, 0, 0, 1))) -
        (n + 1 : ℝ) * Υ.1 x ![(0, 0, 0, 1)] := by
  let bProd : Module.Basis (Unit ⊕ (Fin n ⊕ (Fin n ⊕ Unit))) ℝ (CocontactDarbouxSpace n) :=
    (Module.Basis.singleton Unit ℝ).prod ((Pi.basisFun ℝ (Fin n)).prod
      ((Pi.basisFun ℝ (Fin n)).prod (Module.Basis.singleton Unit ℝ)))
  let eUnit : Unit ≃ Fin 1 :=
    ⟨fun _ ↦ 0, fun _ ↦ (), fun () ↦ rfl, fun i ↦ Subsingleton.elim _ _⟩
  let eIdx : Unit ⊕ (Fin n ⊕ (Fin n ⊕ Unit)) ≃ Fin (2 * n + 2) :=
    (eUnit.sumCongr
      ((Equiv.sumAssoc (Fin n) (Fin n) Unit).symm.trans
        (((finSumFinEquiv.sumCongr eUnit).trans
          finSumFinEquiv).trans (finCongr (by omega : n + n + 1 = 2 * n + 1))))).trans
      (finSumFinEquiv.trans (finCongr (by omega : 1 + (2 * n + 1) = 2 * n + 2)))
  let b : Module.Basis (Fin (2 * n + 2)) ℝ (CocontactDarbouxSpace n) := bProd.reindex eIdx
  rw [cocontactMomentumToDensity_eq_div_sharpLambda_sub, ContMDiffMap.coe_sub, Pi.sub_apply,
    div_const_topForm (cocontactSignedVolume (stdCocontact n))
      (finrank_cocontactDarbouxSpace n) _ (stdCocontact_signedVolume_const n) b]
  let fP : Fin n → CocontactDarbouxSpace n → ℝ := fun j y ↦ Υ.1 y ![(0, 0, Pi.single j 1, 0)]
  let fQ : Fin n → CocontactDarbouxSpace n → ℝ := fun j y ↦ Υ.1 y ![(0, Pi.single j 1, 0, 0)]
  let fZ : CocontactDarbouxSpace n → ℝ := fun y ↦ Υ.1 y ![(0, 0, 0, 1)]
  have hsharp : (fun y : CocontactDarbouxSpace n ↦
      (cocontactSharpLambda (stdCocontact n) (finrank_cocontactDarbouxSpace n) Υ y :
        CocontactDarbouxSpace n)) =
      fun y ↦ (0, fun i : Fin n ↦ fP i y,
        fun i : Fin n ↦ -(fQ i y + y.2.2.1 i * fZ y),
        ∑ i : Fin n, y.2.2.1 i * fP i y) := by
    funext y
    have hs := stdCocontact_sharpLambdaAt_apply n y (SmoothForm.degreeOneEquiv Υ y)
    rw [← cocontactSharpLambda_apply] at hs
    refine hs.trans ?_
    refine Prod.ext rfl (Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) ?_))
    · exact SmoothForm.degreeOneEquiv_apply_apply_vec Υ y
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (0, 0, Pi.single i 1, 0))
    · refine congrArg Neg.neg (congrArg₂ HAdd.hAdd
        (SmoothForm.degreeOneEquiv_apply_apply_vec Υ y
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (0, Pi.single i 1, 0, 0)))
        (congrArg (y.2.2.1 i * ·)
          (SmoothForm.degreeOneEquiv_apply_apply_vec Υ y
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (0, 0, 0, 1)))))
    · dsimp only [fP]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact congrArg (y.2.2.1 i * ·)
        (SmoothForm.degreeOneEquiv_apply_apply_vec Υ y
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (0, 0, Pi.single i 1, 0)))
  rw [hsharp]
  have hsum : ∀ F : Fin (2 * n + 2) → ℝ,
      ∑ k : Fin (2 * n + 2), F k =
        F (eIdx (Sum.inl ())) +
          (∑ i : Fin n, F (eIdx (Sum.inr (Sum.inl i)))) +
          (∑ i : Fin n, F (eIdx (Sum.inr (Sum.inr (Sum.inl i))))) +
          F (eIdx (Sum.inr (Sum.inr (Sum.inr ())))) := by
    intro F
    rw [← Equiv.sum_comp eIdx F]
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, add_assoc]
  rw [hsum]
  have hbT : b (eIdx (Sum.inl ())) = ((1, 0, 0, 0) : CocontactDarbouxSpace n) := by
    ext <;> simp [b, bProd]
  have hbQ : ∀ i : Fin n, b (eIdx (Sum.inr (Sum.inl i))) =
      ((0, Pi.single i 1, 0, 0) : CocontactDarbouxSpace n) := fun i ↦ by
    ext <;> simp [b, bProd]
  have hbP : ∀ i : Fin n, b (eIdx (Sum.inr (Sum.inr (Sum.inl i)))) =
      ((0, 0, Pi.single i 1, 0) : CocontactDarbouxSpace n) := fun i ↦ by
    ext <;> simp [b, bProd]
  have hbZ : b (eIdx (Sum.inr (Sum.inr (Sum.inr ())))) =
      ((0, 0, 0, 1) : CocontactDarbouxSpace n) := by ext <;> simp [b, bProd]
  have hrT : ∀ w : CocontactDarbouxSpace n,
      b.repr w (eIdx (Sum.inl ())) = w.1 := fun w ↦ by simp [b, bProd]
  have hrQ : ∀ (w : CocontactDarbouxSpace n) (i : Fin n),
      b.repr w (eIdx (Sum.inr (Sum.inl i))) = w.2.1 i := fun w i ↦ by simp [b, bProd]
  have hrP : ∀ (w : CocontactDarbouxSpace n) (i : Fin n),
      b.repr w (eIdx (Sum.inr (Sum.inr (Sum.inl i)))) = w.2.2.1 i := fun w i ↦ by
    simp [b, bProd]
  have hrZ : ∀ w : CocontactDarbouxSpace n,
      b.repr w (eIdx (Sum.inr (Sum.inr (Sum.inr ())))) = w.2.2.2 := fun w ↦ by simp [b, bProd]
  simp_rw [hbT, hbQ, hbP, hbZ, hrT, hrQ, hrP, hrZ]
  have hdP : ∀ j, DifferentiableAt ℝ (fP j) x := fun j ↦ by
    have hf : fP j = ⇑(SmoothForm.evalVectorField Υ
        ⟨TauCeti.constVectorField ((0, 0, Pi.single j (1 : ℝ), 0) : CocontactDarbouxSpace n),
          TauCeti.contMDiff_constVectorField _⟩) :=
      funext fun y ↦ by
        dsimp only [fP]
        rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
          ContMDiffSection.coeFn_mk, TauCeti.constVectorField_apply,
          NormedSpace.fromTangentSpace_symm_apply]
    rw [hf]
    exact ((contMDiff_iff_contDiff.mp (SmoothForm.evalVectorField Υ _).contMDiff).differentiable
      (by simp)).differentiableAt
  have hdQ : ∀ j, DifferentiableAt ℝ (fQ j) x := fun j ↦ by
    have hf : fQ j = ⇑(SmoothForm.evalVectorField Υ
        ⟨TauCeti.constVectorField ((0, Pi.single j (1 : ℝ), 0, 0) : CocontactDarbouxSpace n),
          TauCeti.contMDiff_constVectorField _⟩) :=
      funext fun y ↦ by
        dsimp only [fQ]
        rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
          ContMDiffSection.coeFn_mk, TauCeti.constVectorField_apply,
          NormedSpace.fromTangentSpace_symm_apply]
    rw [hf]
    exact ((contMDiff_iff_contDiff.mp (SmoothForm.evalVectorField Υ _).contMDiff).differentiable
      (by simp)).differentiableAt
  have hdZ : DifferentiableAt ℝ fZ x := by
    have hf : fZ = ⇑(SmoothForm.evalVectorField Υ
        ⟨TauCeti.constVectorField ((0, 0, 0, (1 : ℝ)) : CocontactDarbouxSpace n),
          TauCeti.contMDiff_constVectorField _⟩) :=
      funext fun y ↦ by
        dsimp only [fZ]
        rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
          ContMDiffSection.coeFn_mk, TauCeti.constVectorField_apply,
          NormedSpace.fromTangentSpace_symm_apply]
    rw [hf]
    exact ((contMDiff_iff_contDiff.mp (SmoothForm.evalVectorField Υ _).contMDiff).differentiable
      (by simp)).differentiableAt
  let pCLM : Fin n → CocontactDarbouxSpace n →L[ℝ] ℝ := fun j ↦
    (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).comp
      ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ _)))
  have hdpCLM : ∀ j, DifferentiableAt ℝ (pCLM j) x := fun j ↦ (pCLM j).differentiableAt
  have hdiff : DifferentiableAt ℝ (fun y : CocontactDarbouxSpace n ↦
      ((0 : ℝ), fun j : Fin n ↦ fP j y,
        fun j : Fin n ↦ -(fQ j y + y.2.2.1 j * fZ y),
        ∑ j : Fin n, y.2.2.1 j * fP j y)) x := by
    refine DifferentiableAt.prodMk (differentiableAt_const _)
      (DifferentiableAt.prodMk (differentiableAt_pi.mpr hdP)
        (DifferentiableAt.prodMk (differentiableAt_pi.mpr fun j ↦
          ((hdQ j).add ((hdpCLM j).mul hdZ)).neg)
          (DifferentiableAt.fun_sum fun j _ ↦ (hdpCLM j).mul (hdP j))))
  have hT0 : (fderiv ℝ (fun y : CocontactDarbouxSpace n ↦
      ((0 : ℝ), fun j ↦ fP j y, fun j ↦ -(fQ j y + y.2.2.1 j * fZ y),
        ∑ j, y.2.2.1 j * fP j y)) x (1, 0, 0, 0)).1 = 0 := by
    let hcomp := ContinuousLinearMap.fst ℝ ℝ ((Fin n → ℝ) × (Fin n → ℝ) × ℝ)
    have hev := congrArg (fun L : _ →L[ℝ] ℝ ↦ L ((1, 0, 0, 0) : CocontactDarbouxSpace n))
      (hcomp.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv.symm
    rw [ContinuousLinearMap.comp_apply] at hev
    dsimp only [hcomp] at hev
    change _ = fderiv ℝ (fun _ : CocontactDarbouxSpace n ↦ (0 : ℝ)) x (1, 0, 0, 0) at hev
    rw [fderiv_fun_const] at hev
    exact hev
  have hQd : ∀ i : Fin n, (fderiv ℝ (fun y : CocontactDarbouxSpace n ↦
      ((0 : ℝ), fun j ↦ fP j y, fun j ↦ -(fQ j y + y.2.2.1 j * fZ y),
        ∑ j, y.2.2.1 j * fP j y)) x (0, Pi.single i 1, 0, 0)).2.1 i =
      fderiv ℝ (fP i) x (0, Pi.single i 1, 0, 0) := fun i ↦ by
    let hcomp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
      ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ ((Fin n → ℝ) × (Fin n → ℝ) × ℝ)))
    have hev := congrArg
      (fun L : _ →L[ℝ] ℝ ↦ L ((0, Pi.single i 1, 0, 0) : CocontactDarbouxSpace n))
      (hcomp.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv.symm
    rw [ContinuousLinearMap.comp_apply] at hev
    dsimp only [hcomp] at hev
    exact hev
  have hPd : ∀ i : Fin n, (fderiv ℝ (fun y : CocontactDarbouxSpace n ↦
      ((0 : ℝ), fun j ↦ fP j y, fun j ↦ -(fQ j y + y.2.2.1 j * fZ y),
        ∑ j, y.2.2.1 j * fP j y)) x (0, 0, Pi.single i 1, 0)).2.2.1 i =
      -(fderiv ℝ (fQ i) x (0, 0, Pi.single i 1, 0) +
        fZ x + x.2.2.1 i * fderiv ℝ fZ x (0, 0, Pi.single i 1, 0)) := fun i ↦ by
    let hcomp := pCLM i
    have hev := congrArg
      (fun L : _ →L[ℝ] ℝ ↦ L ((0, 0, Pi.single i 1, 0) : CocontactDarbouxSpace n))
      (hcomp.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv.symm
    rw [ContinuousLinearMap.comp_apply] at hev
    dsimp only [hcomp] at hev
    have hprod :
        fderiv ℝ (fun y ↦ -(fQ i y + pCLM i y * fZ y)) x =
          -(fderiv ℝ (fQ i) x + ((pCLM i) x • fderiv ℝ fZ x + fZ x • pCLM i)) :=
      (((hdQ i).hasFDerivAt.add ((pCLM i).hasFDerivAt.mul hdZ.hasFDerivAt)).neg).fderiv
    change hcomp _ = _
    rw [hev]
    change fderiv ℝ (fun y ↦ -(fQ i y + pCLM i y * fZ y)) x (0, 0, Pi.single i 1, 0) = _
    rw [hprod]
    simp [pCLM, smul_eq_mul]; ring
  have hZd : (fderiv ℝ (fun y : CocontactDarbouxSpace n ↦
      ((0 : ℝ), fun j ↦ fP j y, fun j ↦ -(fQ j y + y.2.2.1 j * fZ y),
        ∑ j, y.2.2.1 j * fP j y)) x (0, 0, 0, 1)).2.2.2 =
      ∑ i : Fin n, x.2.2.1 i * fderiv ℝ (fP i) x (0, 0, 0, 1) := by
    let hcomp := (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).comp
      ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ ((Fin n → ℝ) × (Fin n → ℝ) × ℝ)))
    have hev := congrArg (fun L : _ →L[ℝ] ℝ ↦ L ((0, 0, 0, 1) : CocontactDarbouxSpace n))
      (hcomp.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv.symm
    rw [ContinuousLinearMap.comp_apply] at hev
    dsimp only [hcomp] at hev
    have hsumf : HasFDerivAt (fun y : CocontactDarbouxSpace n ↦ ∑ j : Fin n, pCLM j y * fP j y)
        (∑ j : Fin n, (pCLM j x • fderiv ℝ (fP j) x + fP j x • pCLM j)) x :=
      HasFDerivAt.fun_sum fun j _ ↦ (pCLM j).hasFDerivAt.mul (hdP j).hasFDerivAt
    change _ = fderiv ℝ (fun y ↦ ∑ j : Fin n, pCLM j y * fP j y) x (0, 0, 0, 1) at hev
    change hcomp _ = _
    rw [hev, hsumf.fderiv]
    simp [pCLM, smul_eq_mul]
  have hRη : SmoothForm.evalVectorField Υ ((stdCocontact n).reebEta
      (finrank_cocontactDarbouxSpace n)) x = fZ x := by
    rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
      CocontactStructure.reebEta_apply, stdCocontact_reebEtaAt]
  have hL1 : (∑ i : Fin n, (fderiv ℝ (fun y : CocontactDarbouxSpace n ↦
        ((0 : ℝ), fun j ↦ fP j y, fun j ↦ -(fQ j y + y.2.2.1 j * fZ y),
          ∑ j, y.2.2.1 j * fP j y)) x (0, Pi.single i 1, 0, 0)).2.1 i) =
      ∑ i : Fin n, fderiv ℝ (fP i) x (0, Pi.single i 1, 0, 0) :=
    Finset.sum_congr rfl fun i _ ↦ hQd i
  have hL2 : (∑ i : Fin n, (fderiv ℝ (fun y : CocontactDarbouxSpace n ↦
        ((0 : ℝ), fun j ↦ fP j y, fun j ↦ -(fQ j y + y.2.2.1 j * fZ y),
          ∑ j, y.2.2.1 j * fP j y)) x (0, 0, Pi.single i 1, 0)).2.2.1 i) =
      ∑ i : Fin n, -(fderiv ℝ (fQ i) x (0, 0, Pi.single i 1, 0) + fZ x +
        x.2.2.1 i * fderiv ℝ fZ x (0, 0, Pi.single i 1, 0)) :=
    Finset.sum_congr rfl fun i _ ↦ hPd i
  rw [hT0, zero_add, hZd, hRη, hL1, hL2]
  have hrw :
      (∑ i : Fin n, fderiv ℝ (fP i) x (0, Pi.single i 1, 0, 0) +
        ∑ i : Fin n, -(fderiv ℝ (fQ i) x (0, 0, Pi.single i 1, 0) + fZ x +
          x.2.2.1 i * fderiv ℝ fZ x (0, 0, Pi.single i 1, 0)) +
        ∑ i : Fin n, x.2.2.1 i * fderiv ℝ (fP i) x (0, 0, 0, 1)) - fZ x =
      ∑ i : Fin n,
        (fderiv ℝ (fP i) x (0, Pi.single i 1, 0, 0) -
          fderiv ℝ (fQ i) x (0, 0, Pi.single i 1, 0) -
          x.2.2.1 i *
            (fderiv ℝ fZ x (0, 0, Pi.single i 1, 0) - fderiv ℝ (fP i) x (0, 0, 0, 1))) -
        (n + 1 : ℝ) * fZ x := by
    simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub]
    ring
  exact hrw

end CocontactDarbouxMomentum

/-! ### Contact (Autonomous) Momentum Formulation (`main.tex:1855-1880`) -/

section ContactMomentum

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N]

/-- Contact momentum-to-density map `\Psi^* : \Gamma^1(N) → C^∞(N)` (`\eqref{Psi-*}`):
`div(\sharp^c \Upsilon) - R^\eta⟨\Upsilon, R^\eta⟩ - ⟨\Upsilon, R^\eta⟩`. -/
def contactMomentumToDensity {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) {n : ℕ}
    (hn : finrank ℝ E = 2 * n + 1) : SmoothForm I N ℝ 1 →ₗ[ℝ] C^∞⟮I, N; ℝ⟯ where
  toFun Υ :=
    (contactSignedVolume η n).div (hn.trans (Nat.add_comm _ _))
        (contactSignedVolume_apply_ne_zero hη hn) (contactSharp hη Υ) -
      reebDeriv hη (SmoothForm.evalVectorField Υ (contactReebSection hη)) -
      SmoothForm.evalVectorField Υ (contactReebSection hη)
  map_add' Υ₁ Υ₂ := by
    rw [map_add, SmoothForm.div_add, SmoothForm.evalVectorField_add_left, map_add]; abel
  map_smul' c Υ := by
    rw [map_smul, SmoothForm.div_smul, SmoothForm.evalVectorField_smul_left,
      (reebDeriv hη).map_smul, RingHom.id_apply, smul_sub, smul_sub]

@[simp, grind =] theorem contactMomentumToDensity_apply {η : SmoothForm I N ℝ 1}
    (hη : η.IsContactForm) {n : ℕ} (hn : finrank ℝ E = 2 * n + 1) (Υ : SmoothForm I N ℝ 1) :
    contactMomentumToDensity hη hn Υ =
      (contactSignedVolume η n).div (hn.trans (Nat.add_comm _ _))
          (contactSignedVolume_apply_ne_zero hη hn) (contactSharp hη Υ) -
        reebDeriv hη (SmoothForm.evalVectorField Υ (contactReebSection hη)) -
        SmoothForm.evalVectorField Υ (contactReebSection hη) := by rfl

theorem contactMomentumToDensity_eq_div_sharpLambda_sub [T2Space N] [I.Boundaryless]
    {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) {n : ℕ} (hn : finrank ℝ E = 2 * n + 1)
    (Υ : SmoothForm I N ℝ 1) :
    contactMomentumToDensity hη hn Υ =
      (contactSignedVolume η n).div (hn.trans (Nat.add_comm _ _))
          (contactSignedVolume_apply_ne_zero hη hn) (contactSharpLambda hη Υ) -
        SmoothForm.evalVectorField Υ (contactReebSection hη) := by
  rw [contactMomentumToDensity_apply, contactSharpLambda_def, SmoothForm.div_sub,
    SmoothForm.div_smul_contMDiffMap, div_contactReebSection hη hn, mul_zero, zero_add,
    ← reebDeriv_def]

/-- Regular dual space `\mathfrak{X}^*_{\mathrm{c-ham}}(N)` (`\eqref{c-Ham-alg}`). -/
def contactDualMem {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) {n : ℕ}
    (hn : finrank ℝ E = 2 * n + 1) (Υ : SmoothForm I N ℝ 1) : Prop :=
  contactMomentumToDensity hη hn Υ ≠ 0 ∨ Υ = 0

@[simp, grind =] theorem contactDualMem_iff {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    {n : ℕ} (hn : finrank ℝ E = 2 * n + 1) (Υ : SmoothForm I N ℝ 1) :
    contactDualMem hη hn Υ ↔ contactMomentumToDensity hη hn Υ ≠ 0 ∨ Υ = 0 := Iff.rfl

private lemma evalVectorField_contactHamVF_eq {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (Υ : SmoothForm I N ℝ 1) (H : C^∞⟮I, N; ℝ⟯) :
    SmoothForm.evalVectorField Υ (contactHamVF hη H) =
      -vectorFieldDerivation (contactSharpLambda hη Υ) H -
        H * SmoothForm.evalVectorField Υ (contactReebSection hη) := by
  refine ContMDiffMap.ext fun x ↦ ?_
  rw [SmoothForm.evalVectorField_apply, contactHamVF_eq_sharpLambda, ContMDiffSection.coe_sub,
    Pi.sub_apply, ContMDiffSection.smul_apply, map_sub, map_smul, contactSharpLambda_apply,
    SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, ← contactBivectorAt_eq_eval_sharpLambdaAt hη,
    contactBivectorAt_skew, contactBivectorAt_eq_eval_sharpLambdaAt hη, ContMDiffMap.coe_sub,
    ContMDiffMap.coe_neg, ContMDiffMap.coe_mul, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply,
    ContMDiffSection.vectorFieldDerivation_apply_apply, contactSharpLambda_apply,
    SmoothForm.evalVectorField_apply, smul_eq_mul, mul_comm]

/-- Contact L² duality pairing (`main.tex:1864-1866`). -/
theorem contactDualPairing [T2Space N] [I.Boundaryless] [SigmaCompactSpace N]
    {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) {n : ℕ} (hn : finrank ℝ E = 2 * n + 1)
    (o : Manifold.Orientation I N (Fin (1 + 2 * n))) (Υ : SmoothForm I N ℝ 1)
    (H : C^∞⟮I, N; ℝ⟯) (hc : IsCompact (_root_.tsupport (α := ℝ) ⇑H)) :
    integralTopForm o
        ((SmoothForm.evalVectorField Υ (contactHamVF hη H) • contactSignedVolume η n).1) =
      integralTopForm o (((H * contactMomentumToDensity hη hn Υ) •
        contactSignedVolume η n).1) := by
  let ν := contactSignedVolume η n
  let X := contactSharpLambda hη Υ
  let g := SmoothForm.evalVectorField Υ (contactReebSection hη)
  have hν : ∀ x, ν.1 x ≠ 0 := contactSignedVolume_apply_ne_zero hη hn
  let o' : Manifold.Orientation I N (Fin (2 * n + 1)) :=
    o.reindex (finCongr (Nat.add_comm 1 (2 * n)))
  let ν' : SmoothForm I N ℝ (2 * n + 1) := SmoothForm.castDegree (Nat.add_comm 1 (2 * n)) ν
  have hν' : ∀ x, ν'.1 x ≠ 0 := fun x hx ↦ hν x <| by
    ext v
    have hv := congrArg (fun φ ↦ φ (v ∘ Fin.cast (Nat.add_comm 1 (2 * n)).symm)) hx
    rw [SmoothForm.castDegree_apply_eval] at hv
    simpa [Function.comp_def] using hv
  have hdiv' : ν'.div hn hν' X = ν.div (hn.trans (Nat.add_comm _ _)) hν X := by
    refine SmoothForm.div_eq_of_lieDeriv_eq ν' hn hν' X ?_
    rw [SmoothForm.lieDeriv_castDegree, SmoothForm.lieDeriv_eq_div_smul ν
      (hn.trans (Nat.add_comm _ _)) hν X]
    apply Subtype.ext; funext x; ext v
    simp only [ν', SmoothForm.castDegree_apply_eval, SmoothForm.smul_contMDiffMap_apply]
  have hibp := SmoothForm.integralTopForm_vectorFieldDerivation_mul_eq_neg ν' hn hν' o' X H 1
    (by
      have heq1 : ((H * (1 : C^∞⟮I, N; ℝ⟯)) • ν').interior X = (H • ν').interior X := by
        rw [mul_one]
      rw [heq1]
      exact isCompact_tsupport_interior_of_tsupport_fun ν' X H hc)
  have hder1 : vectorFieldDerivation X (1 : C^∞⟮I, N; ℝ⟯) = 0 := Derivation.map_one_eq_zero _
  rw [hder1, zero_add, one_mul, mul_one, hdiv'] at hibp
  have hcast_smul : ∀ f : C^∞⟮I, N; ℝ⟯,
      SmoothForm.castDegree (Nat.add_comm 1 (2 * n)) (f • ν) = f • ν' := by
    intro f; apply Subtype.ext; funext x; ext v
    rw [SmoothForm.castDegree_apply_eval, SmoothForm.smul_contMDiffMap_apply,
      SmoothForm.smul_contMDiffMap_apply, SmoothForm.castDegree_apply_eval]
  have hL : integralTopForm o' ((vectorFieldDerivation X H • ν').1) =
      integralTopForm o ((vectorFieldDerivation X H • ν).1) := by
    rw [← hcast_smul]
    exact integralTopForm_reindex_finCongr (Nat.add_comm 1 (2 * n)) o
      (vectorFieldDerivation X H • ν)
  have hR : integralTopForm o' (((H * ν.div (hn.trans (Nat.add_comm _ _)) hν X) • ν').1) =
      integralTopForm o (((H * ν.div (hn.trans (Nat.add_comm _ _)) hν X) • ν).1) := by
    rw [← hcast_smul]
    exact integralTopForm_reindex_finCongr (Nat.add_comm 1 (2 * n)) o
      ((H * ν.div (hn.trans (Nat.add_comm _ _)) hν X) • ν)
  have hibp' : -integralTopForm o ((vectorFieldDerivation X H • ν).1) =
      integralTopForm o (((H * ν.div (hn.trans (Nat.add_comm _ _)) hν X) • ν).1) := by
    rw [← hL, ← hR]; exact neg_eq_iff_eq_neg.mpr hibp
  have hEqL : (SmoothForm.evalVectorField Υ (contactHamVF hη H) • ν).1 =
      (-(vectorFieldDerivation X H) • ν).1 + ((-(H * g)) • ν).1 := by
    rw [evalVectorField_contactHamVF_eq hη Υ H, sub_eq_add_neg, add_smul,
      SmoothForm.add_toRoughForm]
  have hEqR : ((H * contactMomentumToDensity hη hn Υ) • ν).1 =
      ((H * ν.div (hn.trans (Nat.add_comm _ _)) hν X) • ν).1 + ((-(H * g)) • ν).1 := by
    rw [contactMomentumToDensity_eq_div_sharpLambda_sub hη hn Υ, mul_sub, sub_eq_add_neg,
      add_smul, SmoothForm.add_toRoughForm]
  have hc1 : IsCompact (_root_.tsupport (α := E [⋀^Fin (1 + 2 * n)]→L[ℝ] ℝ)
      ((-(vectorFieldDerivation X H) • ν).1)) := by
    rw [neg_smul_toRoughForm]
    exact (isCompact_tsupport_derivation_of_tsupport_fun ν X H hc).of_isClosed_subset
      (_root_.isClosed_tsupport _) (RoughForm.tsupport_smul_subset _ _)
  have hc2 : IsCompact (_root_.tsupport (α := E [⋀^Fin (1 + 2 * n)]→L[ℝ] ℝ)
      (((-(H * g)) • ν).1)) := by
    have heq : (-(H * g) • ν).1 = ((H * (-g)) • ν).1 := by rw [mul_neg]
    rw [heq]
    exact isCompact_tsupport_smul_mul_of_tsupport_fun ν H (-g) hc
  have hc3 : IsCompact (_root_.tsupport (α := E [⋀^Fin (1 + 2 * n)]→L[ℝ] ℝ)
      (((H * ν.div (hn.trans (Nat.add_comm _ _)) hν X) • ν).1)) :=
    isCompact_tsupport_smul_mul_of_tsupport_fun ν H (ν.div (hn.trans (Nat.add_comm _ _)) hν X) hc
  have haddL := integralTopForm_add o
    (((-(vectorFieldDerivation X H) • ν).isSmoothForm).of_le (by simp))
    ((((-(H * g)) • ν).isSmoothForm).of_le (by simp)) hc1 hc2
  have haddR := integralTopForm_add o
    ((((H * ν.div (hn.trans (Nat.add_comm _ _)) hν X) • ν).isSmoothForm).of_le (by simp))
    ((((-(H * g)) • ν).isSmoothForm).of_le (by simp)) hc3 hc2
  rw [hEqL, haddL, hEqR, haddR, neg_smul_toRoughForm, integralTopForm_smul, neg_one_mul, hibp']

/-- Compact-manifold version of `contactDualPairing`. -/
theorem contactDualPairing_of_compactSpace [T2Space N] [I.Boundaryless] [CompactSpace N]
    {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) {n : ℕ} (hn : finrank ℝ E = 2 * n + 1)
    (o : Manifold.Orientation I N (Fin (1 + 2 * n))) (Υ : SmoothForm I N ℝ 1)
    (H : C^∞⟮I, N; ℝ⟯) :
    integralTopForm o
        ((SmoothForm.evalVectorField Υ (contactHamVF hη H) • contactSignedVolume η n).1) =
      integralTopForm o (((H * contactMomentumToDensity hη hn Υ) •
        contactSignedVolume η n).1) :=
  contactDualPairing hη hn o Υ H (isClosed_tsupport _).isCompact

/-- Contact coadjoint action (`main.tex:1875`):
`ad^*_{X_H^c} \Upsilon = \mathcal{L}_{X_H^c} \Upsilon - (n + 1) R^\eta(H) \Upsilon`. -/
def contactCoadjointAction {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) {n : ℕ}
    (_hn : finrank ℝ E = 2 * n + 1) (H : C^∞⟮I, N; ℝ⟯) (Υ : SmoothForm I N ℝ 1) :
    SmoothForm I N ℝ 1 :=
  SmoothForm.lieDeriv (contactHamVF hη H) Υ -
    ((n + 1 : ℝ) • reebDeriv hη H) • Υ

theorem contactCoadjointAction_def {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) {n : ℕ}
    (hn : finrank ℝ E = 2 * n + 1) (H : C^∞⟮I, N; ℝ⟯) (Υ : SmoothForm I N ℝ 1) :
    contactCoadjointAction hη hn H Υ =
      SmoothForm.lieDeriv (contactHamVF hη H) Υ -
        ((n + 1 : ℝ) • reebDeriv hη H) • Υ := by rfl

/-- Coadjoint pairing identity on a closed contact manifold:
`∫ ⟨\Upsilon, -[X_H^c, X_K^c]⟩ \nu = ∫ ⟨ad^*_{X_H^c} \Upsilon, X_K^c⟩ \nu`. -/
theorem contactCoadjointAction_pairing [T2Space N] [I.Boundaryless] [CompactSpace N]
    {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) {n : ℕ} (hn : finrank ℝ E = 2 * n + 1)
    (o : Manifold.Orientation I N (Fin (1 + 2 * n)))
    (H K : C^∞⟮I, N; ℝ⟯) (Υ : SmoothForm I N ℝ 1) :
    integralTopForm o
        ((SmoothForm.evalVectorField Υ (contactHamVF hη (contactJacobiBracket hη H K)) •
          contactSignedVolume η n).1) =
      integralTopForm o
        ((SmoothForm.evalVectorField (contactCoadjointAction hη hn H Υ)
          (contactHamVF hη K) • contactSignedVolume η n).1) := by
  let ν := contactSignedVolume η n
  have hν : ∀ x, ν.1 x ≠ 0 := contactSignedVolume_apply_ne_zero hη hn
  let o' : Manifold.Orientation I N (Fin (2 * n + 1)) :=
    o.reindex (finCongr (Nat.add_comm 1 (2 * n)))
  let ν' : SmoothForm I N ℝ (2 * n + 1) := SmoothForm.castDegree (Nat.add_comm 1 (2 * n)) ν
  have hν' : ∀ x, ν'.1 x ≠ 0 := fun x hx ↦ hν x <| by
    ext v
    have hv := congrArg (fun φ ↦ φ (v ∘ Fin.cast (Nat.add_comm 1 (2 * n)).symm)) hx
    rw [SmoothForm.castDegree_apply_eval] at hv
    simpa [Function.comp_def] using hv
  have hdiv' : ν'.div hn hν' (contactHamVF hη H) =
      ν.div (hn.trans (Nat.add_comm _ _)) hν (contactHamVF hη H) := by
    refine SmoothForm.div_eq_of_lieDeriv_eq ν' hn hν' (contactHamVF hη H) ?_
    rw [SmoothForm.lieDeriv_castDegree, SmoothForm.lieDeriv_eq_div_smul ν
      (hn.trans (Nat.add_comm _ _)) hν (contactHamVF hη H)]
    apply Subtype.ext; funext x; ext v
    simp only [ν', SmoothForm.castDegree_apply_eval, SmoothForm.smul_contMDiffMap_apply]
  have hcast_smul : ∀ f : C^∞⟮I, N; ℝ⟯,
      SmoothForm.castDegree (Nat.add_comm 1 (2 * n)) (f • ν) = f • ν' := by
    intro f; apply Subtype.ext; funext x; ext v
    rw [SmoothForm.castDegree_apply_eval, SmoothForm.smul_contMDiffMap_apply,
      SmoothForm.smul_contMDiffMap_apply, SmoothForm.castDegree_apply_eval]
  have hbr : contactHamVF hη (contactJacobiBracket hη H K) =
      -((LieAlgebroid.tangent I N).bracket (contactHamVF hη H) (contactHamVF hη K)) := by
    ext x
    rw [ContMDiffSection.coe_neg, Pi.neg_apply, LieAlgebroid.tangent_bracket_apply,
      mlieBracket_contactHamVF hη H K x, neg_neg]
  rw [hbr, ← integralTopForm_reindex_finCongr (Nat.add_comm 1 (2 * n)) o
      (SmoothForm.evalVectorField Υ (-((LieAlgebroid.tangent I N).bracket (contactHamVF hη H)
        (contactHamVF hη K))) • ν),
    hcast_smul,
    SmoothForm.integralTopForm_evalVectorField_neg_bracket_eq_lieDeriv_add_div_of_compactSpace
      ν' hn hν' o' (contactHamVF hη H) (contactHamVF hη K) Υ,
    hdiv', div_contactHamVF hη hn H, neg_smul_contMDiffMap', ← sub_eq_add_neg,
    ← contactCoadjointAction_def, ← hcast_smul,
    integralTopForm_reindex_finCongr (Nat.add_comm 1 (2 * n)) o]

end ContactMomentum

/-! ### Contact Darboux Momentum Formula (`main.tex:1871`) -/

section ContactDarbouxMomentum
open CosymplecticGeometry

private def stdContactDzCLM (n : ℕ) : DarbouxSpace n →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).comp
    (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ))

private def stdContactDzAlt (n : ℕ) : DarbouxSpace n [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (DarbouxSpace n) ℝ (0 : Fin 1)
    (stdContactDzCLM n)

private def stdContactPrQP (n : ℕ) : DarbouxSpace n →L[ℝ] (Fin n → ℝ) × (Fin n → ℝ) :=
  (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)))

private lemma stdContact_signedVolume_const (n : ℕ) (y z : DarbouxSpace n)
    (v : Fin (1 + 2 * n) → DarbouxSpace n) :
    (contactSignedVolume (stdContactOneForm n) n).1 y
        (fun i ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (v i)) =
      (contactSignedVolume (stdContactOneForm n) n).1 z
        (fun i ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (v i)) := by
  let dzAlt := stdContactDzAlt n
  let dzForm : SmoothForm 𝓘(ℝ, DarbouxSpace n) (DarbouxSpace n) ℝ 1 := SmoothForm.const dzAlt
  let prQP := stdContactPrQP n
  let ωQP := stdOmegaQP n
  have hdη : mextDerivₗ 𝓘(ℝ, DarbouxSpace n) 1 (stdContactOneForm n) =
      SmoothForm.const (ωQP.compContinuousLinearMap prQP) := by
    ext x v
    have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
    rw [hv, mextDerivₗ_apply, mextDeriv_stdContactOneForm_apply, SmoothForm.const_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    simp only [ωQP, stdOmegaQP, ContinuousAlternatingMap.coe_mk]
    exact Finset.sum_congr rfl fun i _ ↦ by
      change (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (v 0)).1 i *
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (v 1)).2.1 i -
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (v 0)).2.1 i *
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (v 1)).1 i =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (v 0)).1 i *
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (v 1)).2.1 i -
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (v 1)).1 i *
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (v 0)).2.1 i
      ring
  have hdiff_wedge : ∀ x : DarbouxSpace n,
      (((SmoothForm.wedgePow (SmoothForm.const (ωQP.compContinuousLinearMap prQP)) n).wedge
        (stdContactOneForm n - dzForm)).1 x) = 0 := by
    intro x
    let βx : ((Fin n → ℝ) × (Fin n → ℝ)) [⋀^Fin 1]→L[ℝ] ℝ :=
      ContinuousAlternatingMap.ofSubsingleton ℝ ((Fin n → ℝ) × (Fin n → ℝ)) ℝ (0 : Fin 1)
        (-∑ i : Fin n, x.2.1 i •
          ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))))
    let prQPx : TangentSpace 𝓘(ℝ, DarbouxSpace n) x →L[ℝ] (Fin n → ℝ) × (Fin n → ℝ) :=
      prQP.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap
    have h1 : (stdContactOneForm n - dzForm).1 x = βx.compContinuousLinearMap prQPx := by
      ext v
      have hv : v = ![v 0] := by funext i; fin_cases i; rfl
      rw [sub_eq_add_neg, SmoothForm.add_toRoughForm, SmoothForm.neg_toRoughForm, Pi.add_apply,
        Pi.neg_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply,
        hv, stdContactOneForm_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
      have hdz_v : dzForm.1 x ![v 0] = (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (v 0)).2.2 := by
        simp only [dzForm, SmoothForm.const_apply, dzAlt, stdContactDzAlt,
          ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_zero,
          stdContactDzCLM]
        rfl
      have hβ_v : βx (⇑prQPx ∘ ![v 0]) =
          -∑ i : Fin n, x.2.1 i * (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (v 0)).1 i := by
        dsimp only [βx, prQPx]
        rw [ContinuousAlternatingMap.ofSubsingleton_apply_apply]
        simp only [Function.comp_apply, Matrix.cons_val_zero, neg_apply, sum_apply, smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
        rfl
      rw [hdz_v, hβ_v]
      ring
    have h2 : (SmoothForm.wedgePow (SmoothForm.const (ωQP.compContinuousLinearMap prQP)) n).1 x =
        (ωQP.wedgePow n).compContinuousLinearMap prQPx := by
      ext w
      rw [SmoothForm.wedgePow_apply, SmoothForm.const_toRoughForm,
        ContinuousAlternatingMap.wedgePow_compContinuousLinearMap]
      rfl
    have hzero : ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (ωQP.wedgePow n) βx = 0 :=
      ContinuousAlternatingMap.eq_zero_of_finrank_lt _ (by simp [Module.finrank_prod]; omega)
    rw [SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply', h2, h1,
      ← ContinuousAlternatingMap.pairedWedge_compContinuousLinearMap, hzero]
    rfl
  have heta_eq : ∀ x : DarbouxSpace n,
      ((SmoothForm.wedgePow (SmoothForm.const (ωQP.compContinuousLinearMap prQP)) n).wedge
        (stdContactOneForm n)).1 x =
        ((SmoothForm.wedgePow (SmoothForm.const (ωQP.compContinuousLinearMap prQP)) n).wedge
          dzForm).1 x := by
    intro x
    have hsub := congrArg (fun φ : SmoothForm _ _ ℝ (2 * n + 1) ↦ φ.1 x)
      (by rw [← map_add, sub_add_cancel] :
        (SmoothForm.wedgePow (SmoothForm.const (ωQP.compContinuousLinearMap prQP)) n).wedge
          (stdContactOneForm n - dzForm) +
        (SmoothForm.wedgePow (SmoothForm.const (ωQP.compContinuousLinearMap prQP)) n).wedge
          dzForm =
        (SmoothForm.wedgePow (SmoothForm.const (ωQP.compContinuousLinearMap prQP)) n).wedge
          (stdContactOneForm n))
    rw [SmoothForm.add_toRoughForm, Pi.add_apply, hdiff_wedge x, zero_add] at hsub
    exact hsub.symm
  let eSymm (p : DarbouxSpace n) :
      DarbouxSpace n →L[ℝ] TangentSpace 𝓘(ℝ, DarbouxSpace n) p :=
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm : _ →L[ℝ] _)
  have hval : ∀ p, (contactSignedVolume (stdContactOneForm n) n).1 p
      (fun i ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (v i)) =
      ((-1 : ℝ) ^ (n * (n - 1) / 2) * (n.factorial : ℝ)⁻¹) *
        (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂
          ((ωQP.compContinuousLinearMap prQP).wedgePow n) dzAlt)
          (v ∘ Fin.cast (Nat.add_comm (2 * n) 1)) := fun p ↦ by
    have hsmul : ((symplecticSignedVolume (mextDerivₗ 𝓘(ℝ, DarbouxSpace n) 1
        (stdContactOneForm n)) n).wedge (stdContactOneForm n)).1 p =
        ((-1 : ℝ) ^ (n * (n - 1) / 2) * (n.factorial : ℝ)⁻¹) •
          ((SmoothForm.wedgePow (SmoothForm.const (ωQP.compContinuousLinearMap prQP)) n).wedge
            (stdContactOneForm n)).1 p := by
      ext w
      rw [hdη]
      simp only [SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
        symplecticSignedVolume_apply, SmoothForm.wedgePow_apply,
        ContinuousAlternatingMap.pairedWedge_smul_left,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    have hω : ((SmoothForm.const (ωQP.compContinuousLinearMap prQP)).1 p).compContinuousLinearMap
        (eSymm p) = ωQP.compContinuousLinearMap prQP := by
      ext w
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_apply,
        SmoothForm.const_apply, eSymm, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply]
    have hdz : (dzForm.1 p).compContinuousLinearMap (eSymm p) = dzAlt := by
      ext w
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_apply,
        dzForm, SmoothForm.const_apply, eSymm, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply]
    have houter :
        (((SmoothForm.wedgePow (SmoothForm.const (ωQP.compContinuousLinearMap prQP)) n).wedge
          (stdContactOneForm n)).1 p).compContinuousLinearMap (eSymm p) =
        ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂
          ((ωQP.compContinuousLinearMap prQP).wedgePow n) dzAlt := by
      rw [heta_eq p, SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
        ContinuousAlternatingMap.pairedWedge_compContinuousLinearMap, SmoothForm.wedgePow_apply,
        ContinuousAlternatingMap.wedgePow_compContinuousLinearMap, hω, hdz]
    have hvec : (fun i ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (v i)) ∘
        Fin.cast (Nat.add_comm (2 * n) 1) =
        ⇑(eSymm p) ∘ (v ∘ Fin.cast (Nat.add_comm (2 * n) 1)) := rfl
    rw [← contactSignedVolume_eq_cast_wedge, SmoothForm.castDegree_apply_eval, hsmul,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, hvec,
      ← ContinuousAlternatingMap.compContinuousLinearMap_apply, houter]
  rw [hval y, hval z]

/-- Contact Darboux coordinate formula for `\Psi^*` (`main.tex:1871`):
`\Psi^*(\Upsilon) = ∑ i, (∂\Upsilon^i/∂q^i - ∂\Upsilon_i/∂p_i -
p_i (∂\Upsilon_z/∂p_i - ∂\Upsilon^i/∂z)) - (n + 1) \Upsilon_z`. -/
theorem stdContact_momentumToDensity_apply (n : ℕ)
    (Υ : SmoothForm 𝓘(ℝ, DarbouxSpace n) (DarbouxSpace n) ℝ 1) (x : DarbouxSpace n) :
    contactMomentumToDensity (isContactForm_stdContactOneForm n) (finrank_darbouxSpace n) Υ x =
      ∑ i : Fin n,
        (fderiv ℝ (fun y : DarbouxSpace n ↦ Υ.1 y ![(0, Pi.single i (1 : ℝ), 0)]) x
            (Pi.single i 1, 0, 0) -
          fderiv ℝ (fun y : DarbouxSpace n ↦ Υ.1 y ![(Pi.single i (1 : ℝ), 0, 0)]) x
            (0, Pi.single i 1, 0) -
          x.2.1 i *
            (fderiv ℝ (fun y : DarbouxSpace n ↦ Υ.1 y ![(0, 0, (1 : ℝ))]) x
                (0, Pi.single i 1, 0) -
              fderiv ℝ (fun y : DarbouxSpace n ↦ Υ.1 y ![(0, Pi.single i (1 : ℝ), 0)]) x
                (0, 0, 1))) -
        (n + 1 : ℝ) * Υ.1 x ![(0, 0, 1)] := by
  let bProd : Module.Basis (Fin n ⊕ (Fin n ⊕ Unit)) ℝ (DarbouxSpace n) :=
    (Pi.basisFun ℝ (Fin n)).prod ((Pi.basisFun ℝ (Fin n)).prod (Module.Basis.singleton Unit ℝ))
  let eUnit : Unit ≃ Fin 1 :=
    ⟨fun _ ↦ 0, fun _ ↦ (), fun () ↦ rfl, fun i ↦ Subsingleton.elim _ _⟩
  let eIdx : Fin n ⊕ (Fin n ⊕ Unit) ≃ Fin (1 + 2 * n) :=
    (Equiv.sumAssoc (Fin n) (Fin n) Unit).symm.trans
      (((finSumFinEquiv.sumCongr eUnit).trans finSumFinEquiv).trans
        (finCongr (by omega : n + n + 1 = 1 + 2 * n)))
  let b : Module.Basis (Fin (1 + 2 * n)) ℝ (DarbouxSpace n) := bProd.reindex eIdx
  rw [contactMomentumToDensity_eq_div_sharpLambda_sub, ContMDiffMap.coe_sub, Pi.sub_apply,
    div_const_topForm (contactSignedVolume (stdContactOneForm n) n)
      ((finrank_darbouxSpace n).trans (Nat.add_comm _ _)) _
      (stdContact_signedVolume_const n) b]
  let fP : Fin n → DarbouxSpace n → ℝ := fun j y ↦ Υ.1 y ![(0, Pi.single j 1, 0)]
  let fQ : Fin n → DarbouxSpace n → ℝ := fun j y ↦ Υ.1 y ![(Pi.single j 1, 0, 0)]
  let fZ : DarbouxSpace n → ℝ := fun y ↦ Υ.1 y ![(0, 0, 1)]
  have hsharp : (fun y : DarbouxSpace n ↦
      (contactSharpLambda (isContactForm_stdContactOneForm n) Υ y : DarbouxSpace n)) =
      fun y ↦ (fun i : Fin n ↦ fP i y,
        fun i : Fin n ↦ -(fQ i y + y.2.1 i * fZ y),
        ∑ i : Fin n, y.2.1 i * fP i y) := by
    funext y
    have hs := stdContact_sharpLambdaAt_apply n y (SmoothForm.degreeOneEquiv Υ y)
    rw [← contactSharpLambda_apply] at hs
    refine hs.trans ?_
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) ?_)
    · dsimp only [fP]; rw [SmoothForm.degreeOneEquiv_apply_apply_vec]; rfl
    · dsimp only [fQ, fZ]
      rw [SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_apply_apply_vec]
      rfl
    · dsimp only
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm (y.2.1 i) (fP i y)]
      congr 1
      dsimp only [fP]; rw [SmoothForm.degreeOneEquiv_apply_apply_vec]; rfl
  rw [hsharp]
  have hsum : ∀ F : Fin (1 + 2 * n) → ℝ,
      ∑ k : Fin (1 + 2 * n), F k =
        (∑ i : Fin n, F (eIdx (Sum.inl i))) +
          (∑ i : Fin n, F (eIdx (Sum.inr (Sum.inl i)))) +
          F (eIdx (Sum.inr (Sum.inr ()))) := by
    intro F
    rw [← Equiv.sum_comp eIdx F]
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, add_assoc]
  rw [hsum]
  have hbQ : ∀ i : Fin n, b (eIdx (Sum.inl i)) = ((Pi.single i 1, 0, 0) : DarbouxSpace n) :=
    fun i ↦ by ext <;> simp [b, bProd]
  have hbP : ∀ i : Fin n,
      b (eIdx (Sum.inr (Sum.inl i))) = ((0, Pi.single i 1, 0) : DarbouxSpace n) :=
    fun i ↦ by ext <;> simp [b, bProd]
  have hbZ : b (eIdx (Sum.inr (Sum.inr ()))) = ((0, 0, 1) : DarbouxSpace n) := by
    ext <;> simp [b, bProd]
  have hrQ : ∀ (w : DarbouxSpace n) (i : Fin n),
      b.repr w (eIdx (Sum.inl i)) = w.1 i := fun w i ↦ by simp [b, bProd]
  have hrP : ∀ (w : DarbouxSpace n) (i : Fin n),
      b.repr w (eIdx (Sum.inr (Sum.inl i))) = w.2.1 i := fun w i ↦ by simp [b, bProd]
  have hrZ : ∀ w : DarbouxSpace n,
      b.repr w (eIdx (Sum.inr (Sum.inr ()))) = w.2.2 := fun w ↦ by simp [b, bProd]
  simp_rw [hbQ, hbP, hbZ, hrQ, hrP, hrZ]
  have hdP : ∀ j, DifferentiableAt ℝ (fP j) x := fun j ↦ by
    have hf : fP j = ⇑(SmoothForm.evalVectorField Υ
        ⟨TauCeti.constVectorField ((0, Pi.single j (1 : ℝ), 0) : DarbouxSpace n),
          TauCeti.contMDiff_constVectorField _⟩) :=
      funext fun y ↦ by
        dsimp only [fP]
        rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
          ContMDiffSection.coeFn_mk, TauCeti.constVectorField_apply,
          NormedSpace.fromTangentSpace_symm_apply]
    rw [hf]
    exact ((contMDiff_iff_contDiff.mp (SmoothForm.evalVectorField Υ _).contMDiff).differentiable
      (by simp)).differentiableAt
  have hdQ : ∀ j, DifferentiableAt ℝ (fQ j) x := fun j ↦ by
    have hf : fQ j = ⇑(SmoothForm.evalVectorField Υ
        ⟨TauCeti.constVectorField ((Pi.single j (1 : ℝ), 0, 0) : DarbouxSpace n),
          TauCeti.contMDiff_constVectorField _⟩) :=
      funext fun y ↦ by
        dsimp only [fQ]
        rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
          ContMDiffSection.coeFn_mk, TauCeti.constVectorField_apply,
          NormedSpace.fromTangentSpace_symm_apply]
    rw [hf]
    exact ((contMDiff_iff_contDiff.mp (SmoothForm.evalVectorField Υ _).contMDiff).differentiable
      (by simp)).differentiableAt
  have hdZ : DifferentiableAt ℝ fZ x := by
    have hf : fZ = ⇑(SmoothForm.evalVectorField Υ
        ⟨TauCeti.constVectorField ((0, 0, (1 : ℝ)) : DarbouxSpace n),
          TauCeti.contMDiff_constVectorField _⟩) :=
      funext fun y ↦ by
        dsimp only [fZ]
        rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
          ContMDiffSection.coeFn_mk, TauCeti.constVectorField_apply,
          NormedSpace.fromTangentSpace_symm_apply]
    rw [hf]
    exact ((contMDiff_iff_contDiff.mp (SmoothForm.evalVectorField Υ _).contMDiff).differentiable
      (by simp)).differentiableAt
  let pCLM : Fin n → DarbouxSpace n →L[ℝ] ℝ := fun j ↦
    (ContinuousLinearMap.proj j).comp
      ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)))
  have hdpCLM : ∀ j, DifferentiableAt ℝ (pCLM j) x := fun j ↦ (pCLM j).differentiableAt
  have hdiff : DifferentiableAt ℝ (fun y : DarbouxSpace n ↦
      (fun j : Fin n ↦ fP j y, fun j : Fin n ↦ -(fQ j y + y.2.1 j * fZ y),
        ∑ j : Fin n, y.2.1 j * fP j y)) x := by
    refine DifferentiableAt.prodMk (differentiableAt_pi.mpr hdP)
      (DifferentiableAt.prodMk (differentiableAt_pi.mpr fun j ↦
        ((hdQ j).add ((hdpCLM j).mul hdZ)).neg)
        (DifferentiableAt.fun_sum fun j _ ↦ (hdpCLM j).mul (hdP j)))
  have hQd : ∀ i : Fin n, (fderiv ℝ (fun y : DarbouxSpace n ↦
      (fun j ↦ fP j y, fun j ↦ -(fQ j y + y.2.1 j * fZ y),
        ∑ j, y.2.1 j * fP j y)) x (Pi.single i 1, 0, 0)).1 i =
      fderiv ℝ (fP i) x (Pi.single i 1, 0, 0) := fun i ↦ by
    let hcomp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ))
    have hev := congrArg (fun L : _ →L[ℝ] ℝ ↦ L ((Pi.single i 1, 0, 0) : DarbouxSpace n))
      (hcomp.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv.symm
    rw [ContinuousLinearMap.comp_apply] at hev
    dsimp only [hcomp] at hev
    exact hev
  have hPd : ∀ i : Fin n, (fderiv ℝ (fun y : DarbouxSpace n ↦
      (fun j ↦ fP j y, fun j ↦ -(fQ j y + y.2.1 j * fZ y),
        ∑ j, y.2.1 j * fP j y)) x (0, Pi.single i 1, 0)).2.1 i =
      -(fderiv ℝ (fQ i) x (0, Pi.single i 1, 0) +
        fZ x + x.2.1 i * fderiv ℝ fZ x (0, Pi.single i 1, 0)) := fun i ↦ by
    let hcomp := pCLM i
    have hev := congrArg (fun L : _ →L[ℝ] ℝ ↦ L ((0, Pi.single i 1, 0) : DarbouxSpace n))
      (hcomp.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv.symm
    rw [ContinuousLinearMap.comp_apply] at hev
    dsimp only [hcomp] at hev
    have hprod :
        fderiv ℝ (fun y ↦ -(fQ i y + pCLM i y * fZ y)) x =
          -(fderiv ℝ (fQ i) x + ((pCLM i) x • fderiv ℝ fZ x + fZ x • pCLM i)) :=
      (((hdQ i).hasFDerivAt.add ((pCLM i).hasFDerivAt.mul hdZ.hasFDerivAt)).neg).fderiv
    change hcomp _ = _
    rw [hev]
    change fderiv ℝ (fun y ↦ -(fQ i y + pCLM i y * fZ y)) x (0, Pi.single i 1, 0) = _
    rw [hprod]
    simp [pCLM, smul_eq_mul]; ring
  have hZd : (fderiv ℝ (fun y : DarbouxSpace n ↦
      (fun j ↦ fP j y, fun j ↦ -(fQ j y + y.2.1 j * fZ y),
        ∑ j, y.2.1 j * fP j y)) x (0, 0, 1)).2.2 =
      ∑ i : Fin n, x.2.1 i * fderiv ℝ (fP i) x (0, 0, 1) := by
    let hcomp := (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ))
    have hev := congrArg (fun L : _ →L[ℝ] ℝ ↦ L ((0, 0, 1) : DarbouxSpace n))
      (hcomp.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv.symm
    rw [ContinuousLinearMap.comp_apply] at hev
    dsimp only [hcomp] at hev
    have hsumf : HasFDerivAt (fun y : DarbouxSpace n ↦ ∑ j : Fin n, pCLM j y * fP j y)
        (∑ j : Fin n, (pCLM j x • fderiv ℝ (fP j) x + fP j x • pCLM j)) x :=
      HasFDerivAt.fun_sum fun j _ ↦ (pCLM j).hasFDerivAt.mul (hdP j).hasFDerivAt
    change _ = fderiv ℝ (fun y ↦ ∑ j : Fin n, pCLM j y * fP j y) x (0, 0, 1) at hev
    change hcomp _ = _
    rw [hev, hsumf.fderiv]
    simp [pCLM, smul_eq_mul]
  have hRη : SmoothForm.evalVectorField Υ (contactReebSection (isContactForm_stdContactOneForm n))
      x = fZ x := by
    rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
      contactReebSection_apply]
    have hr := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
      (stdContact_reebVectorField n x)
    rw [ContinuousLinearEquiv.symm_apply_apply] at hr
    rw [hr]
    rfl
  have hL1 : (∑ i : Fin n, (fderiv ℝ (fun y : DarbouxSpace n ↦
        (fun j ↦ fP j y, fun j ↦ -(fQ j y + y.2.1 j * fZ y),
          ∑ j, y.2.1 j * fP j y)) x (Pi.single i 1, 0, 0)).1 i) =
      ∑ i : Fin n, fderiv ℝ (fP i) x (Pi.single i 1, 0, 0) :=
    Finset.sum_congr rfl fun i _ ↦ hQd i
  have hL2 : (∑ i : Fin n, (fderiv ℝ (fun y : DarbouxSpace n ↦
        (fun j ↦ fP j y, fun j ↦ -(fQ j y + y.2.1 j * fZ y),
          ∑ j, y.2.1 j * fP j y)) x (0, Pi.single i 1, 0)).2.1 i) =
      ∑ i : Fin n, -(fderiv ℝ (fQ i) x (0, Pi.single i 1, 0) + fZ x +
        x.2.1 i * fderiv ℝ fZ x (0, Pi.single i 1, 0)) :=
    Finset.sum_congr rfl fun i _ ↦ hPd i
  rw [hZd, hRη, hL1, hL2]
  have hrw :
      (∑ i : Fin n, fderiv ℝ (fP i) x (Pi.single i 1, 0, 0) +
        ∑ i : Fin n, -(fderiv ℝ (fQ i) x (0, Pi.single i 1, 0) + fZ x +
          x.2.1 i * fderiv ℝ fZ x (0, Pi.single i 1, 0)) +
        ∑ i : Fin n, x.2.1 i * fderiv ℝ (fP i) x (0, 0, 1)) - fZ x =
      ∑ i : Fin n,
        (fderiv ℝ (fP i) x (Pi.single i 1, 0, 0) -
          fderiv ℝ (fQ i) x (0, Pi.single i 1, 0) -
          x.2.1 i *
            (fderiv ℝ fZ x (0, Pi.single i 1, 0) - fderiv ℝ (fP i) x (0, 0, 1))) -
        (n + 1 : ℝ) * fZ x := by
    simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub]
    ring
  exact hrw

end ContactDarbouxMomentum

end Papers.arxiv_2308_10336
end
