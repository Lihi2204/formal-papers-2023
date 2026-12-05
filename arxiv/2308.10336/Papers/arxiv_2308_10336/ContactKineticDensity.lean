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

public import Papers.arxiv_2308_10336.CocontactKineticDensity

import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Constancy

/-! # Kinetic Lifts of Contact (Autonomous) Dynamics: Density Formulation (§3.7)

Formalizes the autonomous contact half of Section 3.7 of `arXiv:2308.10336`:
1. Contact integral flip-flow identities (`\eqref{flip-flow-1}`, `\eqref{flip-flow--1}`).
2. Repaired L² dual action `\Xi^*_{X_H^c}(f) = {H, f}^c + (n + 2) f R^η(H) = -div(f X_H^c)`
   (`main.tex:1959, 1963`).
3. Musical and pointwise momentum-to-density intertwiners for `ad^*_{X_H^c}` (`(n + 3)`).
4. Contact Darboux Vlasov PDE equivalence (`\eqref{LP-cont-Psi-}`, `main.tex:1967-1968`). -/

public section
noncomputable section

namespace Papers.arxiv_2308_10336

open Bundle Filter Manifold Module TauCeti VectorField CosymplecticGeometry
open scoped ContDiff Manifold Topology

section ContactDensityHelpers

private lemma isCompact_tsupport_interior_mul_right_contact {E H₀ N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H₀]
    {I : ModelWithCorners ℝ E H₀} [TopologicalSpace N] [ChartedSpace H₀ N] [IsManifold I ∞ N]
    {k : ℕ} (ν : SmoothForm I N ℝ (k + 1)) (X : Cₛ^∞⟮I; E, TangentSpace I (M := N)⟯)
    (f g : C^∞⟮I, N; ℝ⟯) (hc : IsCompact (_root_.tsupport (α := ℝ) ⇑g)) :
    IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) ((((f * g) • ν).interior X).1)) := by
  refine hc.of_isClosed_subset (_root_.isClosed_tsupport _)
    (closure_minimal (fun x hx ↦ by_contra fun hmem ↦ hx ?_) (_root_.isClosed_tsupport _))
  have hg0 : g x = 0 := _root_.image_eq_zero_of_notMem_tsupport hmem
  ext v
  rw [SmoothForm.interior_apply, SmoothForm.smul_contMDiffMap_apply, ContMDiffMap.coe_mul,
    Pi.mul_apply, hg0, mul_zero, zero_smul]
  rfl

private lemma isCompact_tsupport_mul_left_contact {E H₀ N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H₀]
    {I : ModelWithCorners ℝ E H₀} [TopologicalSpace N] [ChartedSpace H₀ N] [IsManifold I ∞ N]
    {k : ℕ} (ν : SmoothForm I N ℝ k) (f g : C^∞⟮I, N; ℝ⟯)
    (hc : IsCompact (_root_.tsupport (α := ℝ) ⇑f)) :
    IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (((f * g) • ν).1)) := by
  refine hc.of_isClosed_subset (_root_.isClosed_tsupport _)
    (closure_minimal (fun x hx ↦ by_contra fun hmem ↦ hx ?_) (_root_.isClosed_tsupport _))
  have hf0 : f x = 0 := _root_.image_eq_zero_of_notMem_tsupport hmem
  ext v
  rw [SmoothForm.smul_contMDiffMap_apply, ContMDiffMap.coe_mul, Pi.mul_apply, hf0, zero_mul,
    zero_smul]
  rfl

private lemma neg_smul_contMDiffMap_contact {E H₀ N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀} [TopologicalSpace N]
    [ChartedSpace H₀ N] [IsManifold I ∞ N] {k : ℕ} (f : C^∞⟮I, N; ℝ⟯)
    (φ : SmoothForm I N ℝ k) :
    (-f) • φ = -(f • φ) := by
  apply Subtype.ext; funext x; ext v; simp [SmoothForm.coe_smul_contMDiffMap]

private lemma integralTopForm_reindex_contact {E H₀ N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H₀]
    {I : ModelWithCorners ℝ E H₀} [TopologicalSpace N] [ChartedSpace H₀ N] [IsManifold I 1 N]
    {k k' : ℕ} (h : k = k') (o : Manifold.Orientation I N (Fin k)) (φ : SmoothForm I N ℝ k) :
    integralTopForm (o.reindex (finCongr h)) (SmoothForm.castDegree h φ).1 =
      integralTopForm o φ.1 := by
  subst h
  rw [SmoothForm.castDegree_rfl]
  have ho : o.reindex (finCongr rfl) = o := by
    apply Manifold.Orientation.ext; intro x
    rw [Manifold.Orientation.orientationAt_reindex]
    have hrfl : finCongr (rfl : k = k) = Equiv.refl (Fin k) := by ext i; rfl
    rw [hrfl, _root_.Orientation.reindex_refl]; rfl
  rw [ho]

end ContactDensityHelpers

/-! ### Contact (Autonomous) Density Formulation (`main.tex:1945-1970`) -/

section ContactDensity

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N]

private lemma vectorFieldDerivation_contactHamVF {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (F H : C^∞⟮I, N; ℝ⟯) :
    vectorFieldDerivation (contactHamVF hη H) F =
      contactJacobiBracket hη F H - F * reebDeriv hη H :=
  ContMDiffMap.ext fun x ↦ by
    rw [ContMDiffSection.vectorFieldDerivation_apply_apply, mvfderiv_contactHamVF]
    rfl

private lemma evalVectorField_contactHamVF_eq' {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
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
    SmoothForm.evalVectorField_apply, contactReebSection_apply, smul_eq_mul, mul_comm]

/-- Contact vector-field flip-flow identity (`\eqref{flip-flow--1}`):
`∫ X_H^c(F) K ν = ∫ F {H, K}^c ν + (n + 2) ∫ F K R^η(H) ν`. -/
theorem contactHamVF_integral_flip [T2Space N] [I.Boundaryless] [SigmaCompactSpace N]
    {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) {n : ℕ} (hn : finrank ℝ E = 2 * n + 1)
    (o : Manifold.Orientation I N (Fin (1 + 2 * n))) (F H K : C^∞⟮I, N; ℝ⟯)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin (2 * n)]→L[ℝ] ℝ)
      (((F * K) • SmoothForm.castDegree (Nat.add_comm 1 (2 * n))
        (contactSignedVolume η n)).interior (contactHamVF hη H)).1))
    (hcK : IsCompact (_root_.tsupport (α := E [⋀^Fin (1 + 2 * n)]→L[ℝ] ℝ)
      (((F * contactJacobiBracket hη H K) • contactSignedVolume η n).1)))
    (hcR : IsCompact (_root_.tsupport (α := E [⋀^Fin (1 + 2 * n)]→L[ℝ] ℝ)
      (((F * (K * reebDeriv hη H)) • contactSignedVolume η n).1))) :
    integralTopForm o
        (((vectorFieldDerivation (contactHamVF hη H) F * K) • contactSignedVolume η n).1) =
      integralTopForm o (((F * contactJacobiBracket hη H K) • contactSignedVolume η n).1) +
        (n + 2 : ℝ) * integralTopForm o
          (((F * (K * reebDeriv hη H)) • contactSignedVolume η n).1) := by
  let ν := contactSignedVolume η n
  have hν : ∀ x, ν.1 x ≠ 0 := contactSignedVolume_apply_ne_zero hη hn
  have hdim : finrank ℝ E = 1 + 2 * n := hn.trans (Nat.add_comm _ _)
  let o' : Manifold.Orientation I N (Fin (2 * n + 1)) :=
    o.reindex (finCongr (Nat.add_comm 1 (2 * n)))
  let ν' : SmoothForm I N ℝ (2 * n + 1) := SmoothForm.castDegree (Nat.add_comm 1 (2 * n)) ν
  have hν' : ∀ x, ν'.1 x ≠ 0 := fun x hx ↦ hν x <| by
    ext v
    have hv := congrArg (fun φ ↦ φ (v ∘ Fin.cast (Nat.add_comm 1 (2 * n)).symm)) hx
    rw [SmoothForm.castDegree_apply_eval] at hv
    simpa [Function.comp_def] using hv
  have hdiv' : ν'.div hn hν' (contactHamVF hη H) = ν.div hdim hν (contactHamVF hη H) := by
    refine SmoothForm.div_eq_of_lieDeriv_eq ν' hn hν' (contactHamVF hη H) ?_
    rw [SmoothForm.lieDeriv_castDegree, SmoothForm.lieDeriv_eq_div_smul ν hdim hν]
    apply Subtype.ext; funext x; ext v
    simp only [ν', SmoothForm.castDegree_apply_eval, SmoothForm.smul_contMDiffMap_apply]
  have hibp0 := SmoothForm.integralTopForm_vectorFieldDerivation_mul_eq_neg ν' hn hν' o'
    (contactHamVF hη H) F K hc
  rw [hdiv'] at hibp0
  have hcast_smul : ∀ f : C^∞⟮I, N; ℝ⟯,
      SmoothForm.castDegree (Nat.add_comm 1 (2 * n)) (f • ν) = f • ν' := by
    intro f; apply Subtype.ext; funext x; ext v
    rw [SmoothForm.castDegree_apply_eval, SmoothForm.smul_contMDiffMap_apply,
      SmoothForm.smul_contMDiffMap_apply, SmoothForm.castDegree_apply_eval]
  have hL : integralTopForm o' (((vectorFieldDerivation (contactHamVF hη H) F * K) • ν').1) =
      integralTopForm o (((vectorFieldDerivation (contactHamVF hη H) F * K) • ν).1) := by
    rw [← hcast_smul]
    exact integralTopForm_reindex_contact (Nat.add_comm 1 (2 * n)) o _
  have hR : integralTopForm o'
        (((F * (vectorFieldDerivation (contactHamVF hη H) K +
          K * ν.div hdim hν (contactHamVF hη H))) • ν').1) =
      integralTopForm o
        (((F * (vectorFieldDerivation (contactHamVF hη H) K +
          K * ν.div hdim hν (contactHamVF hη H))) • ν).1) := by
    rw [← hcast_smul]
    exact integralTopForm_reindex_contact (Nat.add_comm 1 (2 * n)) o _
  have hibp :
      integralTopForm o (((vectorFieldDerivation (contactHamVF hη H) F * K) • ν).1) =
        -integralTopForm o (((F * (vectorFieldDerivation (contactHamVF hη H) K +
          K * ν.div hdim hν (contactHamVF hη H))) • ν).1) := by
    rw [← hL, ← hR]; exact hibp0
  have hskew : contactJacobiBracket hη K H = -contactJacobiBracket hη H K :=
    (isJacobiBracket_contactJacobiBracket hη).skew K H
  have hterm : vectorFieldDerivation (contactHamVF hη H) K +
      K * ν.div hdim hν (contactHamVF hη H) =
      -(contactJacobiBracket hη H K + (n + 2 : ℝ) • (K * reebDeriv hη H)) := by
    rw [vectorFieldDerivation_contactHamVF, div_contactHamVF hη hn, hskew]
    ext x
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_sub, ContMDiffMap.coe_neg,
      ContMDiffMap.coe_mul, ContMDiffMap.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
      Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hterm] at hibp
  have hsplit : ((F * -(contactJacobiBracket hη H K +
      (n + 2 : ℝ) • (K * reebDeriv hη H))) • ν).1 =
      (-1 : ℝ) • (((F * contactJacobiBracket hη H K) • ν).1 +
        ((n + 2 : ℝ) • ((F * (K * reebDeriv hη H)) • ν)).1) := by
    funext x; ext v
    simp only [SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, SmoothForm.coe_smul_contMDiffMap, Pi.add_apply,
      ContinuousAlternatingMap.add_apply, ContMDiffMap.coe_mul, ContMDiffMap.coe_neg,
      ContMDiffMap.coe_add, ContMDiffMap.coe_smul, Pi.mul_apply, Pi.neg_apply]
    ring
  have hcR' : IsCompact (_root_.tsupport (α := E [⋀^Fin (1 + 2 * n)]→L[ℝ] ℝ)
      ((n + 2 : ℝ) • ((F * (K * reebDeriv hη H)) • ν).1)) :=
    hcR.of_isClosed_subset (_root_.isClosed_tsupport _) (RoughForm.tsupport_smul_subset _ _)
  have hadd := integralTopForm_add o
    (((F * contactJacobiBracket hη H K) • ν).isSmoothForm.of_le (by simp))
    (((n + 2 : ℝ) • ((F * (K * reebDeriv hη H)) • ν)).isSmoothForm.of_le (by simp)) hcK hcR'
  have hsmul : (((n + 2 : ℝ) • ((F * (K * reebDeriv hη H)) • ν)).1) =
      (n + 2 : ℝ) • ((F * (K * reebDeriv hη H)) • ν).1 := rfl
  rw [hsplit, integralTopForm_smul, neg_one_mul, hadd, hsmul, integralTopForm_smul,
    neg_neg] at hibp
  exact hibp

/-- Compact-manifold version of `contactHamVF_integral_flip`. -/
theorem contactHamVF_integral_flip_of_compactSpace [T2Space N] [I.Boundaryless] [CompactSpace N]
    {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) {n : ℕ} (hn : finrank ℝ E = 2 * n + 1)
    (o : Manifold.Orientation I N (Fin (1 + 2 * n))) (F H K : C^∞⟮I, N; ℝ⟯) :
    integralTopForm o
        (((vectorFieldDerivation (contactHamVF hη H) F * K) • contactSignedVolume η n).1) =
      integralTopForm o (((F * contactJacobiBracket hη H K) • contactSignedVolume η n).1) +
        (n + 2 : ℝ) * integralTopForm o
          (((F * (K * reebDeriv hη H)) • contactSignedVolume η n).1) :=
  contactHamVF_integral_flip hη hn o F H K (isClosed_tsupport _).isCompact
    (isClosed_tsupport _).isCompact (isClosed_tsupport _).isCompact

/-- Contact Jacobi-bracket flip-flow identity (`\eqref{flip-flow-1}`):
`∫ {F, H}^c K ν = ∫ F {H, K}^c ν + (n + 3) ∫ F K R^η(H) ν`. -/
theorem contactJacobiBracket_integral_flip [T2Space N] [I.Boundaryless] [SigmaCompactSpace N]
    {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) {n : ℕ} (hn : finrank ℝ E = 2 * n + 1)
    (o : Manifold.Orientation I N (Fin (1 + 2 * n))) (F H K : C^∞⟮I, N; ℝ⟯)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin (2 * n)]→L[ℝ] ℝ)
      (((F * K) • SmoothForm.castDegree (Nat.add_comm 1 (2 * n))
        (contactSignedVolume η n)).interior (contactHamVF hη H)).1))
    (hcK : IsCompact (_root_.tsupport (α := E [⋀^Fin (1 + 2 * n)]→L[ℝ] ℝ)
      (((F * contactJacobiBracket hη H K) • contactSignedVolume η n).1)))
    (hcR : IsCompact (_root_.tsupport (α := E [⋀^Fin (1 + 2 * n)]→L[ℝ] ℝ)
      (((F * (K * reebDeriv hη H)) • contactSignedVolume η n).1)))
    (hcXH : IsCompact (_root_.tsupport (α := E [⋀^Fin (1 + 2 * n)]→L[ℝ] ℝ)
      (((vectorFieldDerivation (contactHamVF hη H) F * K) • contactSignedVolume η n).1))) :
    integralTopForm o (((contactJacobiBracket hη F H * K) • contactSignedVolume η n).1) =
      integralTopForm o (((F * contactJacobiBracket hη H K) • contactSignedVolume η n).1) +
        (n + 3 : ℝ) * integralTopForm o
          (((F * (K * reebDeriv hη H)) • contactSignedVolume η n).1) := by
  let ν := contactSignedVolume η n
  have hrel : ((contactJacobiBracket hη F H * K) • ν).1 =
      ((vectorFieldDerivation (contactHamVF hη H) F * K) • ν).1 +
        ((F * (K * reebDeriv hη H)) • ν).1 := by
    rw [vectorFieldDerivation_contactHamVF]
    funext x; ext v
    simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, SmoothForm.coe_smul_contMDiffMap,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, ContMDiffMap.coe_mul,
      ContMDiffMap.coe_sub, Pi.mul_apply, Pi.sub_apply]
    ring
  have hadd := integralTopForm_add o
    (((vectorFieldDerivation (contactHamVF hη H) F * K) • ν).isSmoothForm.of_le (by simp))
    (((F * (K * reebDeriv hη H)) • ν).isSmoothForm.of_le (by simp)) hcXH hcR
  rw [hrel, hadd, contactHamVF_integral_flip hη hn o F H K hc hcK hcR]
  ring

/-- Compact-manifold version of `contactJacobiBracket_integral_flip`. -/
theorem contactJacobiBracket_integral_flip_of_compactSpace [T2Space N] [I.Boundaryless]
    [CompactSpace N] {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) {n : ℕ}
    (hn : finrank ℝ E = 2 * n + 1)
    (o : Manifold.Orientation I N (Fin (1 + 2 * n))) (F H K : C^∞⟮I, N; ℝ⟯) :
    integralTopForm o (((contactJacobiBracket hη F H * K) • contactSignedVolume η n).1) =
      integralTopForm o (((F * contactJacobiBracket hη H K) • contactSignedVolume η n).1) +
        (n + 3 : ℝ) * integralTopForm o
          (((F * (K * reebDeriv hη H)) • contactSignedVolume η n).1) :=
  contactJacobiBracket_integral_flip hη hn o F H K (isClosed_tsupport _).isCompact
    (isClosed_tsupport _).isCompact (isClosed_tsupport _).isCompact
    (isClosed_tsupport _).isCompact

/-- Repaired dual action of `X_H^c` on density functions (`main.tex:1959, 1963`):
`\Xi^*_{X_H^c}(f) = {H, f}^c + (n + 2) f R^η(H) = -div(f X_H^c)`. -/
def contactDensityDualAction {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) {n : ℕ}
    (_hn : finrank ℝ E = 2 * n + 1) (H f : C^∞⟮I, N; ℝ⟯) : C^∞⟮I, N; ℝ⟯ :=
  contactJacobiBracket hη H f + ((n + 2 : ℝ) • (f * reebDeriv hη H))

theorem contactDensityDualAction_def {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) {n : ℕ}
    (hn : finrank ℝ E = 2 * n + 1) (H f : C^∞⟮I, N; ℝ⟯) :
    contactDensityDualAction hη hn H f =
      contactJacobiBracket hη H f + ((n + 2 : ℝ) • (f * reebDeriv hη H)) := by rfl

@[simp, grind =] theorem contactDensityDualAction_apply {η : SmoothForm I N ℝ 1}
    (hη : η.IsContactForm) {n : ℕ} (hn : finrank ℝ E = 2 * n + 1)
    (H f : C^∞⟮I, N; ℝ⟯) (x : N) :
    contactDensityDualAction hη hn H f x =
      contactJacobiBracket hη H f x + (n + 2 : ℝ) * f x * reebDeriv hη H x := by
  rw [contactDensityDualAction_def, ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.coe_smul,
    Pi.smul_apply, smul_eq_mul, ContMDiffMap.coe_mul, Pi.mul_apply, mul_assoc]

/-- Pointwise divergence characterization `\Xi^*_{X_H^c}(f) = -div(f X_H^c)`. -/
theorem contactDensityDualAction_eq_neg_div_smul [T2Space N] [I.Boundaryless]
    {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) {n : ℕ} (hn : finrank ℝ E = 2 * n + 1)
    (H f : C^∞⟮I, N; ℝ⟯) :
    contactDensityDualAction hη hn H f =
      -(contactSignedVolume η n).div (hn.trans (Nat.add_comm _ _))
        (contactSignedVolume_apply_ne_zero hη hn) (f • contactHamVF hη H) := by
  rw [SmoothForm.div_smul_contMDiffMap, vectorFieldDerivation_contactHamVF, div_contactHamVF hη hn,
    (isJacobiBracket_contactJacobiBracket hη).skew f H]
  ext x
  simp only [contactDensityDualAction_apply, ContMDiffMap.coe_neg, ContMDiffMap.coe_add,
    ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, ContMDiffMap.coe_smul, Pi.neg_apply, Pi.add_apply,
    Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- L² duality pairing for `\Xi^*_{X_H^c}`:
`∫ X_H^c(F) f ν = ∫ F \Xi^*_{X_H^c}(f) ν`. -/
theorem contactDensityDualAction_pairing [T2Space N] [I.Boundaryless] [SigmaCompactSpace N]
    {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) {n : ℕ} (hn : finrank ℝ E = 2 * n + 1)
    (o : Manifold.Orientation I N (Fin (1 + 2 * n))) (H F f : C^∞⟮I, N; ℝ⟯)
    (hcF : IsCompact (_root_.tsupport (α := ℝ) ⇑F)) :
    integralTopForm o
        (((vectorFieldDerivation (contactHamVF hη H) F * f) • contactSignedVolume η n).1) =
      integralTopForm o (((F * contactDensityDualAction hη hn H f) •
        contactSignedVolume η n).1) := by
  let ν := contactSignedVolume η n
  let ν' : SmoothForm I N ℝ (2 * n + 1) := SmoothForm.castDegree (Nat.add_comm 1 (2 * n)) ν
  have hc1 : IsCompact (_root_.tsupport (α := E [⋀^Fin (2 * n)]→L[ℝ] ℝ)
      (((F * f) • ν').interior (contactHamVF hη H)).1) := by
    rw [mul_comm F f]
    exact isCompact_tsupport_interior_mul_right_contact ν' (contactHamVF hη H) f F hcF
  have hcK : IsCompact (_root_.tsupport (α := E [⋀^Fin (1 + 2 * n)]→L[ℝ] ℝ)
      (((F * contactJacobiBracket hη H f) • ν).1)) :=
    isCompact_tsupport_mul_left_contact ν F _ hcF
  have hcR : IsCompact (_root_.tsupport (α := E [⋀^Fin (1 + 2 * n)]→L[ℝ] ℝ)
      (((F * (f * reebDeriv hη H)) • ν).1)) :=
    isCompact_tsupport_mul_left_contact ν F _ hcF
  rw [contactHamVF_integral_flip hη hn o F H f hc1 hcK hcR,
    contactDensityDualAction_def, mul_add, add_smul, SmoothForm.add_toRoughForm]
  have hc2 : IsCompact (_root_.tsupport (α := E [⋀^Fin (1 + 2 * n)]→L[ℝ] ℝ)
      (((F * ((n + 2 : ℝ) • (f * reebDeriv hη H))) • ν).1)) :=
    isCompact_tsupport_mul_left_contact ν F _ hcF
  have hadd := integralTopForm_add o
    (((F * contactJacobiBracket hη H f) • ν).isSmoothForm.of_le (by simp))
    (((F * ((n + 2 : ℝ) • (f * reebDeriv hη H))) • ν).isSmoothForm.of_le (by simp)) hcK hc2
  rw [hadd]
  have hsmul : ((F * ((n + 2 : ℝ) • (f * reebDeriv hη H))) • ν).1 =
      (n + 2 : ℝ) • ((F * (f * reebDeriv hη H)) • ν).1 := by
    funext x; ext v
    simp [SmoothForm.coe_smul_contMDiffMap]
  rw [hsmul, integralTopForm_smul]

/-- Compact-manifold version of `contactDensityDualAction_pairing`. -/
theorem contactDensityDualAction_pairing_of_compactSpace [T2Space N] [I.Boundaryless]
    [CompactSpace N] {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) {n : ℕ}
    (hn : finrank ℝ E = 2 * n + 1)
    (o : Manifold.Orientation I N (Fin (1 + 2 * n))) (H F f : C^∞⟮I, N; ℝ⟯) :
    integralTopForm o
        (((vectorFieldDerivation (contactHamVF hη H) F * f) • contactSignedVolume η n).1) =
      integralTopForm o (((F * contactDensityDualAction hη hn H f) •
        contactSignedVolume η n).1) :=
  contactDensityDualAction_pairing hη hn o H F f (isClosed_tsupport _).isCompact

private lemma contactSharpLambda_smul_contMDiffMap {η : SmoothForm I N ℝ 1}
    (hη : η.IsContactForm) (f : C^∞⟮I, N; ℝ⟯) (β : SmoothForm I N ℝ 1) :
    contactSharpLambda hη (f • β) = f • contactSharpLambda hη β := by
  ext x
  simp only [ContMDiffSection.smul_apply, contactSharpLambda_apply,
    SmoothForm.degreeOneEquiv_smul_contMDiffMap, contactSharpLambdaAt_def,
    smul_apply, smul_eq_mul, map_smul, smul_sub, smul_smul]

private lemma evalVectorField_eta_contactReebSection {η : SmoothForm I N ℝ 1}
    (hη : η.IsContactForm) :
    SmoothForm.evalVectorField η (contactReebSection hη) = 1 :=
  ContMDiffMap.ext fun x ↦ by
    rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
      contactReebSection_apply, hη.apply_reebVectorField, ContMDiffMap.coe_one, Pi.one_apply]

private lemma interior_mextDeriv_eta_contactReebSection {η : SmoothForm I N ℝ 1}
    (hη : η.IsContactForm) :
    SmoothTwoForm.interiorₗ (mextDerivₗ I 1 η) (contactReebSection hη) = 0 := by
  ext x v
  rw [SmoothTwoForm.coe_interiorₗ, RoughForm.interior_apply, contactReebSection_apply]
  have hv : Matrix.vecCons (η.reebVectorField x) v = ![η.reebVectorField x, v 0] := by
    ext i; fin_cases i <;> rfl
  rw [hv, mextDerivₗ_apply, hη.mextDeriv_reebVectorField_left]; rfl

theorem lieDeriv_contactHamVF_mextDeriv_eta {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (H : C^∞⟮I, N; ℝ⟯) :
    SmoothForm.lieDeriv (contactHamVF hη H) (mextDerivₗ I 1 η) =
      -(mextDerivₗ I 0 (SmoothForm.ofFunction (reebDeriv hη H))).wedge η -
        reebDeriv hη H • mextDerivₗ I 1 η := by
  rw [← SmoothForm.mextDerivₗ_lieDeriv, lieDeriv_contactHamVF_eta,
    mextDerivₗ_smul_oneForm_add, ofFunction_neg, map_neg, LinearMap.map_neg₂,
    neg_smul_contMDiffMap_contact]
  abel

private lemma lieBracket_contactHamVF_reeb {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    (H : C^∞⟮I, N; ℝ⟯) :
    (LieAlgebroid.tangent I N).bracket (contactHamVF hη H) (contactReebSection hη) =
      -contactHamVF hη (reebDeriv hη H) := by
  let X := contactHamVF hη H
  let R := contactReebSection hη
  let Z := (LieAlgebroid.tangent I N).bracket X R
  suffices hneg : ⇑(-Z) = ⇑(contactHamVF hη (reebDeriv hη H)) from
    neg_eq_iff_eq_neg.mp (ContMDiffSection.ext (congrFun hneg))
  rw [eq_contactHamVF_iff]
  intro x
  refine ⟨?_, fun v ↦ ?_⟩
  · have hv := SmoothForm.vectorFieldDerivation_evalVectorField η X R
    rw [evalVectorField_eta_contactReebSection, Derivation.map_one_eq_zero,
      lieDeriv_contactHamVF_eta, SmoothForm.evalVectorField_smul_contMDiffMap_left,
      evalVectorField_eta_contactReebSection, mul_one] at hv
    have hx := congrArg (· x) hv
    simp only [ContMDiffMap.coe_zero, ContMDiffMap.coe_add, ContMDiffMap.coe_neg,
      Pi.zero_apply, Pi.add_apply, Pi.neg_apply] at hx
    rw [← SmoothForm.degreeOneEquiv_apply_apply_vec, ← SmoothForm.evalVectorField_apply,
      SmoothForm.evalVectorField_neg_right, ContMDiffMap.coe_neg, Pi.neg_apply]
    linarith
  · have hi := SmoothForm.lieDeriv_interior X R (mextDerivₗ I 1 η)
    rw [twoForm_interior_eq_interiorₗ, twoForm_interior_eq_interiorₗ,
      interior_mextDeriv_eta_contactReebSection, map_zero,
      lieDeriv_contactHamVF_mextDeriv_eta] at hi
    have hZ := neg_eq_iff_add_eq_zero.mpr hi.symm
    rw [SmoothForm.interior_sub, SmoothForm.interior_neg, interior_wedge_oneForm,
      SmoothForm.evalVectorField_mextDeriv_ofFunction, evalVectorField_eta_contactReebSection,
      one_smul, SmoothForm.interior_smul_contMDiffMap, twoForm_interior_eq_interiorₗ,
      interior_mextDeriv_eta_contactReebSection, smul_zero, sub_zero, ← reebDeriv_def] at hZ
    have hlhs : mextDeriv η.1 x ![(-Z) x, v] =
        (-(SmoothTwoForm.interiorₗ (mextDerivₗ I 1 η) Z)).1 x ![v] := by
      have hm : Matrix.vecCons ((-Z) x) ![v] = ![(-Z) x, v] := by
        ext i; fin_cases i <;> rfl
      have hd : mextDeriv η.1 x ![(-Z) x, v] =
          (mextDerivₗ I 1 η).1 x (Matrix.vecCons ((-Z) x) ![v]) := by
        rw [hm]
        exact (congrArg (fun f : RoughForm I N ℝ 2 ↦ f x ![(-Z) x, v])
          (mextDerivₗ_apply I 1 η)).symm
      rw [hd]
      have hint : (mextDerivₗ I 1 η).1 x (Matrix.vecCons ((-Z) x) ![v]) =
          (SmoothTwoForm.interiorₗ (mextDerivₗ I 1 η) (-Z)).1 x ![v] := by
        rw [SmoothTwoForm.coe_interiorₗ, RoughForm.interior_apply]
      rw [hint, map_neg]
    rw [hlhs, hZ]
    simp only [sub_eq_add_neg, SmoothForm.add_toRoughForm, SmoothForm.neg_toRoughForm,
      SmoothForm.coe_smul_contMDiffMap, Pi.add_apply, Pi.neg_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, mextDerivₗ_apply,
      SmoothForm.coe_ofFunction, mextDeriv_ofFunction,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_zero]
    ring

omit [FiniteDimensional ℝ E] in
private lemma interior_twoForm_mextDeriv_eta_smul_contact (η : SmoothForm I N ℝ 1)
    (f : C^∞⟮I, N; ℝ⟯) (R : Cₛ^∞⟮I; E, TangentSpace I (M := N)⟯)
    (hR : SmoothTwoForm.interiorₗ (mextDerivₗ I 1 η) R = 0) :
    SmoothTwoForm.interiorₗ (mextDerivₗ I 1 η) (f • R) = 0 := by
  ext x v
  rw [SmoothTwoForm.coe_interiorₗ, RoughForm.interior_apply, ContMDiffSection.smul_apply]
  have hf := congrArg (fun α : SmoothForm I N ℝ 1 ↦ α.1 x v) hR
  rw [SmoothTwoForm.coe_interiorₗ, RoughForm.interior_apply] at hf
  have hv : Matrix.vecCons (f x • R x) v =
      Function.update (Matrix.vecCons (R x) v) 0 (f x • R x) := by
    ext i; cases i using Fin.cases with | zero => rfl | succ j => rfl
  have hv0 : Function.update (Matrix.vecCons (R x) v) 0 (R x) = Matrix.vecCons (R x) v := by
    ext i; cases i using Fin.cases with | zero => rfl | succ j => rfl
  rw [hv, ((mextDerivₗ I 1 η).1 x).map_update_smul, hv0, hf]; simp

private lemma contactSharpLambda_interior_mextDeriv_eta {η : SmoothForm I N ℝ 1}
    (hη : η.IsContactForm) (β : SmoothForm I N ℝ 1) :
    SmoothTwoForm.interiorₗ (mextDerivₗ I 1 η) (contactSharpLambda hη β) =
      β - SmoothForm.evalVectorField β (contactReebSection hη) • η := by
  rw [contactSharpLambda_def, map_sub,
    interior_twoForm_mextDeriv_eta_smul_contact η _ _
      (interior_mextDeriv_eta_contactReebSection hη),
    sub_zero]
  apply SmoothForm.degreeOneEquiv.injective; ext x w
  rw [SmoothTwoForm.degreeOneEquiv_interiorₗ, SmoothTwoForm.flat_apply,
    SmoothBundleForm.eval₂_apply, mextDerivₗ_apply, contactSharp_apply,
    mextDeriv_contactSharpAt_left, map_sub, SmoothForm.degreeOneEquiv_smul_contMDiffMap,
    ContMDiffSection.coe_sub, Pi.sub_apply, sub_apply, ContMDiffSection.smul_apply, smul_apply,
    smul_eq_mul, SmoothForm.evalVectorField_apply, contactReebSection_apply]
  simp_rw [SmoothForm.degreeOneEquiv_apply_apply_vec]

/-- Musical intertwining identity for contact Hamiltonian vector fields:
`♯_{Λ^c}(L_{X_H^c} Υ) + R^η(H) ♯_{Λ^c} Υ = [X_H^c, ♯_{Λ^c} Υ]`. -/
theorem contactSharpLambda_lieDeriv_contactHamVF {η : SmoothForm I N ℝ 1}
    (hη : η.IsContactForm) (H : C^∞⟮I, N; ℝ⟯) (Υ : SmoothForm I N ℝ 1) :
    contactSharpLambda hη (SmoothForm.lieDeriv (contactHamVF hη H) Υ) +
        reebDeriv hη H • contactSharpLambda hη Υ =
      (LieAlgebroid.tangent I N).bracket (contactHamVF hη H) (contactSharpLambda hη Υ) := by
  let X := contactHamVF hη H
  let Y := contactSharpLambda hη Υ
  let α' := SmoothForm.lieDeriv X Υ + reebDeriv hη H • Υ
  let L := contactSharpLambda hη α'
  let R := (LieAlgebroid.tangent I N).bracket X Y
  have hL_eq : L = contactSharpLambda hη (SmoothForm.lieDeriv X Υ) +
      reebDeriv hη H • Y := by
    rw [show L = contactSharpLambda hη (SmoothForm.lieDeriv X Υ + reebDeriv hη H • Υ) from rfl,
      map_add, contactSharpLambda_smul_contMDiffMap]
  rw [← hL_eq]
  have hYη : SmoothForm.evalVectorField η Y = 0 := ContMDiffMap.ext fun x ↦ by
    rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
      contactSharpLambda_apply, apply_contactSharpLambdaAt, ContMDiffMap.coe_zero,
      Pi.zero_apply]
  have hLη : SmoothForm.evalVectorField η L = 0 := ContMDiffMap.ext fun x ↦ by
    rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
      contactSharpLambda_apply, apply_contactSharpLambdaAt, ContMDiffMap.coe_zero,
      Pi.zero_apply]
  have hRη : SmoothForm.evalVectorField η R = 0 := by
    have hv := SmoothForm.vectorFieldDerivation_evalVectorField η X Y
    rw [hYη, map_zero, lieDeriv_contactHamVF_eta,
      SmoothForm.evalVectorField_smul_contMDiffMap_left, hYη, mul_zero, zero_add] at hv
    exact hv.symm
  have hcoeff_eta : SmoothForm.evalVectorField α' (contactReebSection hη) =
      vectorFieldDerivation X (SmoothForm.evalVectorField Υ (contactReebSection hη)) -
        vectorFieldDerivation Y (reebDeriv hη H) := by
    have hv := SmoothForm.vectorFieldDerivation_evalVectorField Υ X (contactReebSection hη)
    rw [lieBracket_contactHamVF_reeb, SmoothForm.evalVectorField_neg_right,
      evalVectorField_contactHamVF_eq'] at hv
    ext z
    have hz := congrArg (· z) hv
    simp only [α', SmoothForm.evalVectorField_add_left,
      SmoothForm.evalVectorField_smul_contMDiffMap_left, ContMDiffMap.coe_add,
      ContMDiffMap.coe_sub, ContMDiffMap.coe_neg, ContMDiffMap.coe_mul, Pi.add_apply,
      Pi.sub_apply, Pi.neg_apply, Pi.mul_apply] at hz ⊢
    linarith
  have hRdη : SmoothTwoForm.interiorₗ (mextDerivₗ I 1 η) R =
      SmoothTwoForm.interiorₗ (mextDerivₗ I 1 η) L := by
    have hi := SmoothForm.lieDeriv_interior X Y (mextDerivₗ I 1 η)
    have hYdη : (mextDerivₗ I 1 η).interior Y =
        Υ - SmoothForm.evalVectorField Υ (contactReebSection hη) • η :=
      (twoForm_interior_eq_interiorₗ (mextDerivₗ I 1 η) Y).trans
        (contactSharpLambda_interior_mextDeriv_eta hη Υ)
    have hR' : SmoothTwoForm.interiorₗ (mextDerivₗ I 1 η) R =
        SmoothForm.lieDeriv X ((mextDerivₗ I 1 η).interior Y) -
          (SmoothForm.lieDeriv X (mextDerivₗ I 1 η)).interior Y := by
      rw [← twoForm_interior_eq_interiorₗ]
      exact eq_sub_iff_add_eq.mpr hi.symm
    rw [hR', hYdη, map_sub, SmoothForm.lieDeriv_smul_contMDiffMap, lieDeriv_contactHamVF_eta,
      lieDeriv_contactHamVF_mextDeriv_eta, SmoothForm.interior_sub, SmoothForm.interior_neg,
      interior_wedge_oneForm, SmoothForm.evalVectorField_mextDeriv_ofFunction, hYη, zero_smul,
      sub_zero, SmoothForm.interior_smul_contMDiffMap, hYdη,
      contactSharpLambda_interior_mextDeriv_eta, hcoeff_eta]
    apply Subtype.ext; funext z; ext u
    simp only [α', sub_eq_add_neg, SmoothForm.add_toRoughForm, SmoothForm.neg_toRoughForm,
      SmoothForm.coe_smul_contMDiffMap, ContMDiffMap.coe_add, ContMDiffMap.coe_neg,
      Pi.add_apply, Pi.neg_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    ring
  ext x; apply (hη.isInvertible_contactFlat x).injective; ext w
  have hxη := congrArg (· x) (hLη.trans hRη.symm)
  have hxdη := congrArg (fun β : SmoothForm I N ℝ 1 ↦ SmoothForm.degreeOneEquiv β x w)
    hRdη.symm
  rw [SmoothForm.evalVectorField_apply, SmoothForm.evalVectorField_apply,
    SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_apply_apply_vec]
    at hxη
  rw [SmoothTwoForm.degreeOneEquiv_interiorₗ, SmoothTwoForm.degreeOneEquiv_interiorₗ,
    SmoothTwoForm.flat_apply, SmoothTwoForm.flat_apply, SmoothBundleForm.eval₂_apply,
    SmoothBundleForm.eval₂_apply, mextDerivₗ_apply] at hxdη
  rw [SmoothForm.contactFlat_apply, SmoothForm.contactFlat_apply, hxη, hxdη]

/-- Musical intertwining identity for the contact coadjoint action:
`♯_{Λ^c}(ad^*_{X_H^c} Υ) = [X_H^c, ♯_{Λ^c} Υ] - (n + 2) R^η(H) ♯_{Λ^c} Υ`. -/
theorem contactSharpLambda_coadjointAction {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm)
    {n : ℕ} (hn : finrank ℝ E = 2 * n + 1) (H : C^∞⟮I, N; ℝ⟯)
    (Υ : SmoothForm I N ℝ 1) :
    contactSharpLambda hη (contactCoadjointAction hη hn H Υ) =
      (LieAlgebroid.tangent I N).bracket (contactHamVF hη H) (contactSharpLambda hη Υ) -
        ((n + 2 : ℝ) • reebDeriv hη H) • contactSharpLambda hη Υ := by
  rw [contactCoadjointAction_def, map_sub, contactSharpLambda_smul_contMDiffMap,
    ← contactSharpLambda_lieDeriv_contactHamVF hη H Υ]
  ext x
  simp only [ContMDiffSection.coe_add, ContMDiffSection.coe_sub, Pi.add_apply, Pi.sub_apply,
    ContMDiffSection.smul_apply, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, add_smul,
    one_smul]
  module

/-- Pointwise contact momentum-to-density intertwiner for `ad^*_{X_H^c}`:
`\Psi^*(ad^*_{X_H^c} Υ) = {\Psi^*(Υ), H}^c - (n + 3) \Psi^*(Υ) R^η(H)`. -/
theorem contactMomentumToDensity_coadjointAction [T2Space N] [I.Boundaryless]
    {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) {n : ℕ} (hn : finrank ℝ E = 2 * n + 1)
    (H : C^∞⟮I, N; ℝ⟯) (Υ : SmoothForm I N ℝ 1) :
    contactMomentumToDensity hη hn (contactCoadjointAction hη hn H Υ) =
      contactJacobiBracket hη (contactMomentumToDensity hη hn Υ) H -
        (n + 3 : ℝ) • (contactMomentumToDensity hη hn Υ * reebDeriv hη H) := by
  let X := contactHamVF hη H
  let Y := contactSharpLambda hη Υ
  let ν := contactSignedVolume η n
  have hν : ∀ x, ν.1 x ≠ 0 := contactSignedVolume_apply_ne_zero hη hn
  have hdim : finrank ℝ E = 1 + 2 * n := hn.trans (Nat.add_comm _ _)
  have hRη_ad :
      SmoothForm.evalVectorField (contactCoadjointAction hη hn H Υ) (contactReebSection hη) =
      vectorFieldDerivation X (SmoothForm.evalVectorField Υ (contactReebSection hη)) -
        vectorFieldDerivation Y (reebDeriv hη H) -
        ((n + 2 : ℝ) • reebDeriv hη H) *
          SmoothForm.evalVectorField Υ (contactReebSection hη) := by
    have hv := SmoothForm.vectorFieldDerivation_evalVectorField Υ X (contactReebSection hη)
    rw [lieBracket_contactHamVF_reeb, SmoothForm.evalVectorField_neg_right,
      evalVectorField_contactHamVF_eq'] at hv
    ext z
    have hz := congrArg (· z) hv
    simp only [contactCoadjointAction_def, SmoothForm.evalVectorField_sub_left,
      SmoothForm.evalVectorField_smul_contMDiffMap_left, ContMDiffMap.coe_sub,
      ContMDiffMap.coe_add, ContMDiffMap.coe_neg, ContMDiffMap.coe_mul, ContMDiffMap.coe_smul,
      Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at hz ⊢
    linarith
  have hbr : contactJacobiBracket hη (contactMomentumToDensity hη hn Υ) H =
      vectorFieldDerivation X (contactMomentumToDensity hη hn Υ) +
        contactMomentumToDensity hη hn Υ * reebDeriv hη H :=
    eq_add_of_sub_eq
      (vectorFieldDerivation_contactHamVF hη (contactMomentumToDensity hη hn Υ) H).symm
  rw [hbr]
  simp_rw [contactMomentumToDensity_eq_div_sharpLambda_sub]
  rw [contactSharpLambda_coadjointAction, SmoothForm.div_sub, div_lieBracket,
    div_contactHamVF hη hn, SmoothForm.div_smul_contMDiffMap, hRη_ad]
  ext z
  have hder_X : vectorFieldDerivation X
      (ν.div hdim hν Y - SmoothForm.evalVectorField Υ (contactReebSection hη)) z =
      vectorFieldDerivation X (ν.div hdim hν Y) z -
        vectorFieldDerivation X (SmoothForm.evalVectorField Υ (contactReebSection hη)) z :=
    congrArg (· z) (map_sub (vectorFieldDerivation X) _ _)
  have hder_Y1 : vectorFieldDerivation Y (-((n + 1 : ℝ) • reebDeriv hη H)) z =
      -((n + 1 : ℝ) * vectorFieldDerivation Y (reebDeriv hη H) z) := by
    rw [map_neg, (vectorFieldDerivation Y).map_smul, ContMDiffMap.coe_neg, Pi.neg_apply,
      ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hder_Y2 : vectorFieldDerivation Y ((n + 2 : ℝ) • reebDeriv hη H) z =
      (n + 2 : ℝ) * vectorFieldDerivation Y (reebDeriv hη H) z := by
    rw [(vectorFieldDerivation Y).map_smul, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_add, ContMDiffMap.coe_mul,
    ContMDiffMap.coe_smul, Pi.sub_apply, Pi.add_apply, Pi.mul_apply,
    Pi.smul_apply, smul_eq_mul] at hder_X hder_Y1 hder_Y2 ⊢
  change (vectorFieldDerivation X (ν.div hdim hν Y) z -
      vectorFieldDerivation Y (-((n + 1 : ℝ) • reebDeriv hη H)) z -
      (((n + 2 : ℝ) * reebDeriv hη H z) * ν.div hdim hν Y z +
        vectorFieldDerivation Y ((n + 2 : ℝ) • reebDeriv hη H) z)) -
      (vectorFieldDerivation X (SmoothForm.evalVectorField Υ (contactReebSection hη)) z -
        vectorFieldDerivation Y (reebDeriv hη H) z -
        (n + 2 : ℝ) * reebDeriv hη H z *
          SmoothForm.evalVectorField Υ (contactReebSection hη) z) =
    (vectorFieldDerivation X (ν.div hdim hν Y -
        SmoothForm.evalVectorField Υ (contactReebSection hη)) z +
      (ν.div hdim hν Y z - SmoothForm.evalVectorField Υ (contactReebSection hη) z) *
        reebDeriv hη H z) -
      (n + 3 : ℝ) *
        ((ν.div hdim hν Y z - SmoothForm.evalVectorField Υ (contactReebSection hη) z) *
          reebDeriv hη H z)
  rw [hder_X, hder_Y1, hder_Y2]
  ring

/-- Negative coadjoint intertwiner (`\Psi^*(-ad^*_{X_H^c} Υ)`):
`\Psi^*(-ad^*_{X_H^c} Υ) = {H, \Psi^*(Υ)}^c + (n + 3) \Psi^*(Υ) R^η(H)`. -/
theorem contactMomentumToDensity_neg_coadjointAction [T2Space N] [I.Boundaryless]
    {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) {n : ℕ} (hn : finrank ℝ E = 2 * n + 1)
    (H : C^∞⟮I, N; ℝ⟯) (Υ : SmoothForm I N ℝ 1) :
    contactMomentumToDensity hη hn (-contactCoadjointAction hη hn H Υ) =
      contactJacobiBracket hη H (contactMomentumToDensity hη hn Υ) +
        (n + 3 : ℝ) • (contactMomentumToDensity hη hn Υ * reebDeriv hη H) := by
  rw [map_neg, contactMomentumToDensity_coadjointAction,
    (isJacobiBracket_contactJacobiBracket hη).skew H (contactMomentumToDensity hη hn Υ)]
  ext x; simp [smul_eq_mul]; ring

/-- Compact-manifold integral compatibility between coadjoint pairing and Jacobi flip-flow:
`∫ ⟨ad^*_{X_H^c} Υ, X_K^c⟩ ν = ∫ \Psi^*(Υ) {H, K}^c ν`. -/
theorem contactMomentumToDensity_coadjoint_integral [T2Space N] [I.Boundaryless] [CompactSpace N]
    {η : SmoothForm I N ℝ 1} (hη : η.IsContactForm) {n : ℕ} (hn : finrank ℝ E = 2 * n + 1)
    (o : Manifold.Orientation I N (Fin (1 + 2 * n))) (H K : C^∞⟮I, N; ℝ⟯)
    (Υ : SmoothForm I N ℝ 1) :
    integralTopForm o
        ((SmoothForm.evalVectorField (contactCoadjointAction hη hn H Υ) (contactHamVF hη K) •
          contactSignedVolume η n).1) =
      integralTopForm o
        (((contactMomentumToDensity hη hn Υ * contactJacobiBracket hη H K) •
          contactSignedVolume η n).1) := by
  rw [← contactCoadjointAction_pairing hη hn o H K Υ,
    contactDualPairing_of_compactSpace hη hn o Υ (contactJacobiBracket hη H K),
    mul_comm (contactJacobiBracket hη H K)]

end ContactDensity

/-! ### Contact Darboux Vlasov PDE (`main.tex:1967-1968`) -/

section ContactDarbouxVlasov

/-- Contact Darboux density Vlasov PDE (`\eqref{LP-cont-Psi-}`, `main.tex:1967-1968`):
`fdot = \Xi^*_{X_H^c}(f)` iff
`fdot + ∑ i, (∂H/∂p_i ∂f/∂q^i - ∂H/∂q^i ∂f/∂p_i) =
∑ i, p_i (∂f/∂p_i ∂H/∂z - ∂H/∂p_i ∂f/∂z) + (n + 1) f ∂H/∂z + ∂f/∂z H`. -/
theorem stdContact_density_vlasov_iff (n : ℕ)
    (H f : C^∞⟮𝓘(ℝ, DarbouxSpace n), DarbouxSpace n; ℝ⟯)
    (x : DarbouxSpace n) (fdot : ℝ) :
    fdot = contactDensityDualAction (isContactForm_stdContactOneForm n)
        (finrank_darbouxSpace n) H f x ↔
      fdot + ∑ i : Fin n,
          (fderiv ℝ H x (0, Pi.single i 1, 0) * fderiv ℝ f x (Pi.single i 1, 0, 0) -
            fderiv ℝ H x (Pi.single i 1, 0, 0) * fderiv ℝ f x (0, Pi.single i 1, 0)) =
        ∑ i : Fin n, x.2.1 i *
            (fderiv ℝ f x (0, Pi.single i 1, 0) * fderiv ℝ H x (0, 0, 1) -
              fderiv ℝ H x (0, Pi.single i 1, 0) * fderiv ℝ f x (0, 0, 1)) +
          (n + 1 : ℝ) * f x * fderiv ℝ H x (0, 0, 1) +
          fderiv ℝ f x (0, 0, 1) * H x := by
  rw [contactDensityDualAction_apply, stdContact_jacobiBracket_apply, stdContact_reebDeriv_apply]
  simp only [Finset.sum_sub_distrib, Finset.sum_mul, sub_mul, mul_sub, mul_assoc]
  constructor <;> intro h <;> linarith

end ContactDarbouxVlasov

end Papers.arxiv_2308_10336
end
