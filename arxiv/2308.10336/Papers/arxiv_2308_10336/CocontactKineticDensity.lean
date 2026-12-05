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

public import Papers.arxiv_2308_10336.CocontactKineticMomentum

import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Constancy

/-! # Kinetic Lifts of Cocontact Dynamics: Density Formulation (§3.7)

Formalizes the cocontact half of Section 3.7 of `arXiv:2308.10336`:
1. Cocontact integral flip-flow identities (`\eqref{flip-flow-}`, `\eqref{flip-flow--}`).
2. Repaired L² dual action `\bar{\Xi}^*_{X_H^{cc}}(f) = {H, f}^{cc} + (n + 2) f R^\eta(H) =
   -div(f X_H^{cc})` (`main.tex:1933`).
3. Musical and pointwise momentum-to-density intertwiners for `ad^*_{X_H^{cc}}` (`(n + 3)`).
4. Conservation identity `div(f \bar{X}_H^{cc}) = R^\tau(f) - \bar{\Xi}^*_{X_H^{cc}}(f)` and
   cocontact Darboux Vlasov PDE equivalence (`\eqref{LP-cont-Psi}`, `main.tex:1941-1942`). -/

public section
noncomputable section

namespace Papers.arxiv_2308_10336

open Bundle Filter Manifold Module TauCeti VectorField CocontactGeometry
open scoped ContDiff Manifold Topology

section DensityHelpers

private lemma isCompact_tsupport_interior_fun {E H₀ M : Type*}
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

private lemma isCompact_tsupport_mul_left_fun {E H₀ M : Type*}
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

private lemma isCompact_tsupport_mul_right_fun {E H₀ M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H₀]
    {I : ModelWithCorners ℝ E H₀} [TopologicalSpace M] [ChartedSpace H₀ M] [IsManifold I ∞ M]
    {k : ℕ} (ν : SmoothForm I M ℝ k) (f g : C^∞⟮I, M; ℝ⟯)
    (hc : IsCompact (_root_.tsupport (α := ℝ) ⇑g)) :
    IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (((f * g) • ν).1)) := by
  rw [mul_comm]
  exact isCompact_tsupport_mul_left_fun ν g f hc

private lemma isCompact_tsupport_interior_mul_right_fun {E H₀ M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H₀]
    {I : ModelWithCorners ℝ E H₀} [TopologicalSpace M] [ChartedSpace H₀ M] [IsManifold I ∞ M]
    {k : ℕ} (ν : SmoothForm I M ℝ (k + 1)) (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯)
    (f g : C^∞⟮I, M; ℝ⟯) (hc : IsCompact (_root_.tsupport (α := ℝ) ⇑g)) :
    IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) ((((f * g) • ν).interior X).1)) := by
  refine hc.of_isClosed_subset (_root_.isClosed_tsupport _)
    (closure_minimal (fun x hx ↦ by_contra fun hmem ↦ hx ?_) (_root_.isClosed_tsupport _))
  have hg0 : g x = 0 := _root_.image_eq_zero_of_notMem_tsupport hmem
  ext v
  rw [SmoothForm.interior_apply, SmoothForm.smul_contMDiffMap_apply, ContMDiffMap.coe_mul,
    Pi.mul_apply, hg0, mul_zero, zero_smul]
  rfl

private lemma neg_smul_toRough {E H₀ M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀} [TopologicalSpace M] [ChartedSpace H₀ M]
    [IsManifold I ∞ M] {k : ℕ} (f : C^∞⟮I, M; ℝ⟯) (ν : SmoothForm I M ℝ k) :
    ((-f) • ν).1 = (-1 : ℝ) • (f • ν).1 := by
  funext x; ext v; simp [SmoothForm.coe_smul_contMDiffMap]

private lemma integralTopForm_reindex {E H₀ M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀}
    [TopologicalSpace M] [ChartedSpace H₀ M] [IsManifold I 1 M] {k k' : ℕ} (h : k = k')
    (o : Manifold.Orientation I M (Fin k)) (φ : SmoothForm I M ℝ k) :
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

end DensityHelpers

/-! ### Cocontact Density Formulation (`main.tex:1883-1938`) -/

section CocontactDensity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} (S : CocontactStructure I M n) (hn : finrank ℝ E = 2 * n + 2)

/-- Cocontact vector-field flip-flow identity (`\eqref{flip-flow--}`):
`∫ X_H^{cc}(F) K \bar{ν} = ∫ F {H, K}^{cc} \bar{ν} + (n + 2) ∫ F K R^η(H) \bar{ν}`. -/
theorem cocontactHamVF_integral_flip [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
    (o : Manifold.Orientation I M (Fin (2 * n + 2))) (F H K : C^∞⟮I, M; ℝ⟯)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin (2 * n + 1)]→L[ℝ] ℝ)
      (((F * K) • cocontactSignedVolume S).interior (cocontactHamVF S hn H)).1))
    (hcK : IsCompact (_root_.tsupport (α := E [⋀^Fin (2 * n + 2)]→L[ℝ] ℝ)
      (((F * cocontactJacobiBracket S hn H K) • cocontactSignedVolume S).1)))
    (hcR : IsCompact (_root_.tsupport (α := E [⋀^Fin (2 * n + 2)]→L[ℝ] ℝ)
      (((F * (K * reebEtaDeriv S hn H)) • cocontactSignedVolume S).1))) :
    integralTopForm o
        (((vectorFieldDerivation (cocontactHamVF S hn H) F * K) • cocontactSignedVolume S).1) =
      integralTopForm o
          (((F * cocontactJacobiBracket S hn H K) • cocontactSignedVolume S).1) +
        (n + 2 : ℝ) * integralTopForm o
          (((F * (K * reebEtaDeriv S hn H)) • cocontactSignedVolume S).1) := by
  let ν := cocontactSignedVolume S
  have hν : ∀ x, ν.1 x ≠ 0 := cocontactSignedVolume_apply_ne_zero S
  have hibp := SmoothForm.integralTopForm_vectorFieldDerivation_mul_eq_neg ν hn hν o
    (cocontactHamVF S hn H) F K hc
  have hskew : cocontactJacobiBracket S hn K H = -cocontactJacobiBracket S hn H K :=
    (isJacobiBracket_cocontactJacobiBracket S hn).skew K H
  have hterm : vectorFieldDerivation (cocontactHamVF S hn H) K +
      K * ν.div hn hν (cocontactHamVF S hn H) =
      -(cocontactJacobiBracket S hn H K + (n + 2 : ℝ) • (K * reebEtaDeriv S hn H)) := by
    rw [vectorFieldDerivation_cocontactHamVF, div_cocontactHamVF, hskew]
    ext x; simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_sub, ContMDiffMap.coe_neg,
      ContMDiffMap.coe_mul, ContMDiffMap.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
      Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hterm] at hibp
  have hsplit : ((F * -(cocontactJacobiBracket S hn H K +
      (n + 2 : ℝ) • (K * reebEtaDeriv S hn H))) • ν).1 =
      (-1 : ℝ) • (((F * cocontactJacobiBracket S hn H K) • ν).1 +
        ((n + 2 : ℝ) • ((F * (K * reebEtaDeriv S hn H)) • ν)).1) := by
    funext x; ext v
    simp only [SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, SmoothForm.coe_smul_contMDiffMap, Pi.add_apply,
      ContinuousAlternatingMap.add_apply, ContMDiffMap.coe_mul, ContMDiffMap.coe_neg,
      ContMDiffMap.coe_add, ContMDiffMap.coe_smul, Pi.mul_apply, Pi.neg_apply]
    ring
  have hcR' : IsCompact (_root_.tsupport (α := E [⋀^Fin (2 * n + 2)]→L[ℝ] ℝ)
      ((n + 2 : ℝ) • ((F * (K * reebEtaDeriv S hn H)) • ν).1)) :=
    hcR.of_isClosed_subset (_root_.isClosed_tsupport _) (RoughForm.tsupport_smul_subset _ _)
  have hadd := integralTopForm_add o
    (((F * cocontactJacobiBracket S hn H K) • ν).isSmoothForm.of_le (by simp))
    (((n + 2 : ℝ) • ((F * (K * reebEtaDeriv S hn H)) • ν)).isSmoothForm.of_le (by simp))
    hcK hcR'
  have hsmul : (((n + 2 : ℝ) • ((F * (K * reebEtaDeriv S hn H)) • ν)).1) =
      (n + 2 : ℝ) • ((F * (K * reebEtaDeriv S hn H)) • ν).1 := rfl
  rw [hsplit, integralTopForm_smul, neg_one_mul, hadd, hsmul, integralTopForm_smul,
    neg_neg] at hibp
  exact hibp

/-- Closed-manifold version of `cocontactHamVF_integral_flip`. -/
theorem cocontactHamVF_integral_flip_of_compactSpace [BoundarylessManifold I M] [T2Space M]
    [CompactSpace M] (o : Manifold.Orientation I M (Fin (2 * n + 2)))
    (F H K : C^∞⟮I, M; ℝ⟯) :
    integralTopForm o
        (((vectorFieldDerivation (cocontactHamVF S hn H) F * K) • cocontactSignedVolume S).1) =
      integralTopForm o
          (((F * cocontactJacobiBracket S hn H K) • cocontactSignedVolume S).1) +
        (n + 2 : ℝ) * integralTopForm o
          (((F * (K * reebEtaDeriv S hn H)) • cocontactSignedVolume S).1) :=
  cocontactHamVF_integral_flip S hn o F H K (isClosed_tsupport _).isCompact
    (isClosed_tsupport _).isCompact (isClosed_tsupport _).isCompact

/-- Cocontact Jacobi-bracket flip-flow identity (`\eqref{flip-flow-}`):
`∫ {F, H}^{cc} K \bar{ν} = ∫ F {H, K}^{cc} \bar{ν} + (n + 3) ∫ F K R^η(H) \bar{ν}`. -/
theorem cocontactJacobiBracket_integral_flip [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] (o : Manifold.Orientation I M (Fin (2 * n + 2)))
    (F H K : C^∞⟮I, M; ℝ⟯)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin (2 * n + 1)]→L[ℝ] ℝ)
      (((F * K) • cocontactSignedVolume S).interior (cocontactHamVF S hn H)).1))
    (hcK : IsCompact (_root_.tsupport (α := E [⋀^Fin (2 * n + 2)]→L[ℝ] ℝ)
      (((F * cocontactJacobiBracket S hn H K) • cocontactSignedVolume S).1)))
    (hcR : IsCompact (_root_.tsupport (α := E [⋀^Fin (2 * n + 2)]→L[ℝ] ℝ)
      (((F * (K * reebEtaDeriv S hn H)) • cocontactSignedVolume S).1)))
    (hcXH : IsCompact (_root_.tsupport (α := E [⋀^Fin (2 * n + 2)]→L[ℝ] ℝ)
      (((vectorFieldDerivation (cocontactHamVF S hn H) F * K) • cocontactSignedVolume S).1))) :
    integralTopForm o
        (((cocontactJacobiBracket S hn F H * K) • cocontactSignedVolume S).1) =
      integralTopForm o
          (((F * cocontactJacobiBracket S hn H K) • cocontactSignedVolume S).1) +
        (n + 3 : ℝ) * integralTopForm o
          (((F * (K * reebEtaDeriv S hn H)) • cocontactSignedVolume S).1) := by
  let ν := cocontactSignedVolume S
  have hrel : ((cocontactJacobiBracket S hn F H * K) • ν).1 =
      ((vectorFieldDerivation (cocontactHamVF S hn H) F * K) • ν).1 +
        ((F * (K * reebEtaDeriv S hn H)) • ν).1 := by
    rw [vectorFieldDerivation_cocontactHamVF]
    funext x; ext v
    simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, SmoothForm.coe_smul_contMDiffMap,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, ContMDiffMap.coe_mul,
      ContMDiffMap.coe_sub, Pi.mul_apply, Pi.sub_apply]
    ring
  have hadd := integralTopForm_add o
    (((vectorFieldDerivation (cocontactHamVF S hn H) F * K) • ν).isSmoothForm.of_le (by simp))
    (((F * (K * reebEtaDeriv S hn H)) • ν).isSmoothForm.of_le (by simp)) hcXH hcR
  rw [hrel, hadd, cocontactHamVF_integral_flip S hn o F H K hc hcK hcR]
  ring

/-- Closed-manifold version of `cocontactJacobiBracket_integral_flip`. -/
theorem cocontactJacobiBracket_integral_flip_of_compactSpace [BoundarylessManifold I M]
    [T2Space M] [CompactSpace M] (o : Manifold.Orientation I M (Fin (2 * n + 2)))
    (F H K : C^∞⟮I, M; ℝ⟯) :
    integralTopForm o
        (((cocontactJacobiBracket S hn F H * K) • cocontactSignedVolume S).1) =
      integralTopForm o
          (((F * cocontactJacobiBracket S hn H K) • cocontactSignedVolume S).1) +
        (n + 3 : ℝ) * integralTopForm o
          (((F * (K * reebEtaDeriv S hn H)) • cocontactSignedVolume S).1) :=
  cocontactJacobiBracket_integral_flip S hn o F H K (isClosed_tsupport _).isCompact
    (isClosed_tsupport _).isCompact (isClosed_tsupport _).isCompact
    (isClosed_tsupport _).isCompact

/-- Repaired dual action of `X_H^{cc}` on density functions (`main.tex:1933`):
`\bar{\Xi}^*_{X_H^{cc}}(f) = {H, f}^{cc} + (n + 2) f R^η(H) = -div(f X_H^{cc})`. -/
def cocontactDensityDualAction (H f : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  cocontactJacobiBracket S hn H f + ((n + 2 : ℝ) • (f * reebEtaDeriv S hn H))

theorem cocontactDensityDualAction_def (H f : C^∞⟮I, M; ℝ⟯) :
    cocontactDensityDualAction S hn H f =
      cocontactJacobiBracket S hn H f + ((n + 2 : ℝ) • (f * reebEtaDeriv S hn H)) := by rfl

@[simp, grind =] theorem cocontactDensityDualAction_apply (H f : C^∞⟮I, M; ℝ⟯) (x : M) :
    cocontactDensityDualAction S hn H f x =
      cocontactJacobiBracket S hn H f x + (n + 2 : ℝ) * f x * reebEtaDeriv S hn H x := by
  rw [cocontactDensityDualAction_def, ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.coe_smul,
    Pi.smul_apply, smul_eq_mul, ContMDiffMap.coe_mul, Pi.mul_apply, mul_assoc]

/-- Pointwise divergence characterization `\bar{\Xi}^*_{X_H^{cc}}(f) = -div(f X_H^{cc})`. -/
theorem cocontactDensityDualAction_eq_neg_div_smul (H f : C^∞⟮I, M; ℝ⟯) :
    cocontactDensityDualAction S hn H f =
      -(cocontactSignedVolume S).div hn (cocontactSignedVolume_apply_ne_zero S)
        (f • cocontactHamVF S hn H) := by
  rw [SmoothForm.div_smul_contMDiffMap, vectorFieldDerivation_cocontactHamVF, div_cocontactHamVF,
    (isJacobiBracket_cocontactJacobiBracket S hn).skew f H]
  ext x
  simp only [cocontactDensityDualAction_apply, ContMDiffMap.coe_neg, ContMDiffMap.coe_add,
    ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, ContMDiffMap.coe_smul, Pi.neg_apply, Pi.add_apply,
    Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- L² duality pairing for `\bar{\Xi}^*_{X_H^{cc}}`:
`∫ X_H^{cc}(F) f \bar{ν} = ∫ F \bar{\Xi}^*_{X_H^{cc}}(f) \bar{ν}`. -/
theorem cocontactDensityDualAction_pairing [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] (o : Manifold.Orientation I M (Fin (2 * n + 2)))
    (H F f : C^∞⟮I, M; ℝ⟯) (hcF : IsCompact (_root_.tsupport (α := ℝ) ⇑F)) :
    integralTopForm o
        (((vectorFieldDerivation (cocontactHamVF S hn H) F * f) • cocontactSignedVolume S).1) =
      integralTopForm o (((F * cocontactDensityDualAction S hn H f) •
        cocontactSignedVolume S).1) := by
  let ν := cocontactSignedVolume S
  have hν : ∀ x, ν.1 x ≠ 0 := cocontactSignedVolume_apply_ne_zero S
  have hc1 : IsCompact (_root_.tsupport (α := E [⋀^Fin (2 * n + 1)]→L[ℝ] ℝ)
      (((F * f) • ν).interior (cocontactHamVF S hn H)).1) := by
    rw [mul_comm F f]
    exact isCompact_tsupport_interior_mul_right_fun ν (cocontactHamVF S hn H) f F hcF
  have hcK : IsCompact (_root_.tsupport (α := E [⋀^Fin (2 * n + 2)]→L[ℝ] ℝ)
      (((F * cocontactJacobiBracket S hn H f) • ν).1)) :=
    isCompact_tsupport_mul_left_fun ν F _ hcF
  have hcR : IsCompact (_root_.tsupport (α := E [⋀^Fin (2 * n + 2)]→L[ℝ] ℝ)
      (((F * (f * reebEtaDeriv S hn H)) • ν).1)) :=
    isCompact_tsupport_mul_left_fun ν F _ hcF
  rw [cocontactHamVF_integral_flip S hn o F H f hc1 hcK hcR,
    cocontactDensityDualAction_def, mul_add, add_smul, SmoothForm.add_toRoughForm]
  have hc2 : IsCompact (_root_.tsupport (α := E [⋀^Fin (2 * n + 2)]→L[ℝ] ℝ)
      (((F * ((n + 2 : ℝ) • (f * reebEtaDeriv S hn H))) • ν).1)) :=
    isCompact_tsupport_mul_left_fun ν F _ hcF
  have hadd := integralTopForm_add o
    (((F * cocontactJacobiBracket S hn H f) • ν).isSmoothForm.of_le (by simp))
    (((F * ((n + 2 : ℝ) • (f * reebEtaDeriv S hn H))) • ν).isSmoothForm.of_le (by simp)) hcK hc2
  rw [hadd]
  have hsmul : ((F * ((n + 2 : ℝ) • (f * reebEtaDeriv S hn H))) • ν).1 =
      (n + 2 : ℝ) • ((F * (f * reebEtaDeriv S hn H)) • ν).1 := by
    funext x; ext v
    simp [SmoothForm.coe_smul_contMDiffMap]
  rw [hsmul, integralTopForm_smul]

/-- Closed-manifold version of `cocontactDensityDualAction_pairing`. -/
theorem cocontactDensityDualAction_pairing_of_compactSpace [BoundarylessManifold I M] [T2Space M]
    [CompactSpace M] (o : Manifold.Orientation I M (Fin (2 * n + 2)))
    (H F f : C^∞⟮I, M; ℝ⟯) :
    integralTopForm o
        (((vectorFieldDerivation (cocontactHamVF S hn H) F * f) • cocontactSignedVolume S).1) =
      integralTopForm o (((F * cocontactDensityDualAction S hn H f) •
        cocontactSignedVolume S).1) :=
  cocontactDensityDualAction_pairing S hn o H F f (isClosed_tsupport _).isCompact

private lemma evalVectorField_cocontactHamVF_eq' (Υ : SmoothForm I M ℝ 1) (H : C^∞⟮I, M; ℝ⟯) :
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

private lemma cocontactSharpLambda_smul_contMDiffMap (f : C^∞⟮I, M; ℝ⟯)
    (β : SmoothForm I M ℝ 1) :
    cocontactSharpLambda S hn (f • β) = f • cocontactSharpLambda S hn β := by
  ext x
  simp only [ContMDiffSection.smul_apply, cocontactSharpLambda_apply,
    SmoothForm.degreeOneEquiv_smul_contMDiffMap, map_smul]

private lemma lieBracket_cocontactHamVF_reebEta (H : C^∞⟮I, M; ℝ⟯) :
    (LieAlgebroid.tangent I M).bracket (cocontactHamVF S hn H) (S.reebEta hn) =
      -cocontactHamVF S hn (reebEtaDeriv S hn H) := by
  let X := cocontactHamVF S hn H
  let R := S.reebEta hn
  let Z := (LieAlgebroid.tangent I M).bracket X R
  suffices hneg : -Z = cocontactHamVF S hn (reebEtaDeriv S hn H) from
    neg_eq_iff_eq_neg.mp hneg
  rw [eq_cocontactHamVF_iff]
  refine ⟨?_, ?_, ?_⟩
  · have hi := SmoothForm.lieDeriv_interior X R (mextDerivₗ I 1 S.eta)
    rw [twoForm_interior_eq_interiorₗ, twoForm_interior_eq_interiorₗ,
      interior_mextDeriv_eta_reebEta, map_zero, lieDeriv_cocontactHamVF_mextDeriv_eta] at hi
    rw [map_neg, neg_eq_iff_add_eq_zero.mpr hi.symm, SmoothForm.interior_sub,
      SmoothForm.interior_sub, SmoothForm.interior_neg, interior_wedge_oneForm,
      interior_wedge_oneForm, SmoothForm.evalVectorField_mextDeriv_ofFunction,
      SmoothForm.evalVectorField_mextDeriv_ofFunction, evalVectorField_eta_reebEta,
      evalVectorField_tau_reebEta, zero_smul, sub_zero, one_smul,
      SmoothForm.interior_smul_contMDiffMap, twoForm_interior_eq_interiorₗ,
      interior_mextDeriv_eta_reebEta, smul_zero, sub_zero,
      ← reebEtaDeriv_eq_vectorFieldDerivation, ← reebTauDeriv_reebEtaDeriv_comm]
    abel
  · have hv := SmoothForm.vectorFieldDerivation_evalVectorField S.eta X R
    rw [evalVectorField_eta_reebEta, Derivation.map_one_eq_zero, lieDeriv_cocontactHamVF_eta,
      SmoothForm.evalVectorField_sub_left, SmoothForm.evalVectorField_smul_contMDiffMap_left,
      SmoothForm.evalVectorField_smul_contMDiffMap_left, evalVectorField_eta_reebEta,
      evalVectorField_tau_reebEta, mul_one, mul_zero, sub_zero] at hv
    rw [SmoothForm.evalVectorField_neg_right]
    ext x
    have hx := congrArg (· x) hv
    simp only [ContMDiffMap.coe_zero, ContMDiffMap.coe_add, ContMDiffMap.coe_neg,
      Pi.zero_apply, Pi.add_apply, Pi.neg_apply] at hx ⊢
    linarith
  · have hv := SmoothForm.vectorFieldDerivation_evalVectorField S.tau X R
    rw [evalVectorField_tau_reebEta, map_zero, lieDeriv_cocontactHamVF_tau,
      SmoothForm.evalVectorField_zero_left, zero_add] at hv
    rw [SmoothForm.evalVectorField_neg_right, neg_eq_zero]
    exact hv.symm

private lemma lieBracket_cocontactHamVF_reebTau (H : C^∞⟮I, M; ℝ⟯) :
    (LieAlgebroid.tangent I M).bracket (cocontactHamVF S hn H) (S.reebTau hn) =
      -cocontactHamVF S hn (reebTauDeriv S hn H) := by
  let X := cocontactHamVF S hn H
  let R := S.reebTau hn
  let Z := (LieAlgebroid.tangent I M).bracket X R
  suffices hneg : -Z = cocontactHamVF S hn (reebTauDeriv S hn H) from
    neg_eq_iff_eq_neg.mp hneg
  rw [eq_cocontactHamVF_iff]
  refine ⟨?_, ?_, ?_⟩
  · have hi := SmoothForm.lieDeriv_interior X R (mextDerivₗ I 1 S.eta)
    rw [twoForm_interior_eq_interiorₗ, twoForm_interior_eq_interiorₗ,
      interior_mextDeriv_eta_reebTau, map_zero, lieDeriv_cocontactHamVF_mextDeriv_eta] at hi
    rw [map_neg, neg_eq_iff_add_eq_zero.mpr hi.symm, SmoothForm.interior_sub,
      SmoothForm.interior_sub, SmoothForm.interior_neg, interior_wedge_oneForm,
      interior_wedge_oneForm, SmoothForm.evalVectorField_mextDeriv_ofFunction,
      SmoothForm.evalVectorField_mextDeriv_ofFunction, evalVectorField_eta_reebTau,
      evalVectorField_tau_reebTau, zero_smul, sub_zero, one_smul,
      SmoothForm.interior_smul_contMDiffMap, twoForm_interior_eq_interiorₗ,
      interior_mextDeriv_eta_reebTau, smul_zero, sub_zero,
      ← reebTauDeriv_eq_vectorFieldDerivation, reebTauDeriv_reebEtaDeriv_comm]
    abel
  · have hv := SmoothForm.vectorFieldDerivation_evalVectorField S.eta X R
    rw [evalVectorField_eta_reebTau, map_zero, lieDeriv_cocontactHamVF_eta,
      SmoothForm.evalVectorField_sub_left, SmoothForm.evalVectorField_smul_contMDiffMap_left,
      SmoothForm.evalVectorField_smul_contMDiffMap_left, evalVectorField_eta_reebTau,
      evalVectorField_tau_reebTau, mul_zero, mul_one, zero_sub] at hv
    rw [SmoothForm.evalVectorField_neg_right]
    ext x
    have hx := congrArg (· x) hv
    simp only [ContMDiffMap.coe_zero, ContMDiffMap.coe_add, ContMDiffMap.coe_neg,
      Pi.zero_apply, Pi.add_apply, Pi.neg_apply] at hx ⊢
    linarith
  · have hv := SmoothForm.vectorFieldDerivation_evalVectorField S.tau X R
    rw [evalVectorField_tau_reebTau, Derivation.map_one_eq_zero, lieDeriv_cocontactHamVF_tau,
      SmoothForm.evalVectorField_zero_left, zero_add] at hv
    rw [SmoothForm.evalVectorField_neg_right, neg_eq_zero]
    exact hv.symm

omit [FiniteDimensional ℝ E] in
private lemma interior_twoForm_mextDeriv_eta_smul' (f : C^∞⟮I, M; ℝ⟯)
    (R : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯)
    (hR : SmoothTwoForm.interiorₗ (mextDerivₗ I 1 S.eta) R = 0) :
    SmoothTwoForm.interiorₗ (mextDerivₗ I 1 S.eta) (f • R) = 0 := by
  ext x v
  rw [SmoothTwoForm.coe_interiorₗ, RoughForm.interior_apply, ContMDiffSection.smul_apply]
  have hf := congrArg (fun α : SmoothForm I M ℝ 1 ↦ α.1 x v) hR
  rw [SmoothTwoForm.coe_interiorₗ, RoughForm.interior_apply] at hf
  have hv : Matrix.vecCons (f x • R x) v =
      Function.update (Matrix.vecCons (R x) v) 0 (f x • R x) := by
    ext i; cases i using Fin.cases with | zero => rfl | succ j => rfl
  have hv0 : Function.update (Matrix.vecCons (R x) v) 0 (R x) = Matrix.vecCons (R x) v := by
    ext i; cases i using Fin.cases with | zero => rfl | succ j => rfl
  rw [hv, ((mextDerivₗ I 1 S.eta).1 x).map_update_smul, hv0, hf]; simp

private lemma cocontactSharpLambda_interior_mextDeriv_eta (β : SmoothForm I M ℝ 1) :
    SmoothTwoForm.interiorₗ (mextDerivₗ I 1 S.eta) (cocontactSharpLambda S hn β) =
      β - SmoothForm.evalVectorField β (S.reebEta hn) • S.eta -
        SmoothForm.evalVectorField β (S.reebTau hn) • S.tau := by
  rw [cocontactSharpLambda_def, map_sub, map_sub,
    interior_twoForm_mextDeriv_eta_smul' S _ _ (interior_mextDeriv_eta_reebEta S hn),
    interior_twoForm_mextDeriv_eta_smul' S _ _ (interior_mextDeriv_eta_reebTau S hn),
    sub_zero, sub_zero]
  apply SmoothForm.degreeOneEquiv.injective; ext x w
  rw [SmoothTwoForm.degreeOneEquiv_interiorₗ, SmoothTwoForm.flat_apply,
    SmoothBundleForm.eval₂_apply, mextDerivₗ_apply, S.sharp_apply hn,
    mextDeriv_eta_sharpAt_left S hn, map_sub, map_sub,
    SmoothForm.degreeOneEquiv_smul_contMDiffMap, SmoothForm.degreeOneEquiv_smul_contMDiffMap,
    ContMDiffSection.coe_sub, ContMDiffSection.coe_sub, Pi.sub_apply, Pi.sub_apply,
    sub_apply, sub_apply, ContMDiffSection.smul_apply, ContMDiffSection.smul_apply,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, SmoothForm.evalVectorField_apply,
    SmoothForm.evalVectorField_apply, S.reebEta_apply hn, S.reebTau_apply hn]
  simp_rw [SmoothForm.degreeOneEquiv_apply_apply_vec]
  ring

/-- Musical intertwining identity for cocontact Hamiltonian vector fields:
`♯_{Λ^{cc}}(L_{X_H^{cc}} Υ) + R^η(H) ♯_{Λ^{cc}} Υ = [X_H^{cc}, ♯_{Λ^{cc}} Υ]`. -/
theorem cocontactSharpLambda_lieDeriv_cocontactHamVF (H : C^∞⟮I, M; ℝ⟯)
    (Υ : SmoothForm I M ℝ 1) :
    cocontactSharpLambda S hn (SmoothForm.lieDeriv (cocontactHamVF S hn H) Υ) +
        reebEtaDeriv S hn H • cocontactSharpLambda S hn Υ =
      (LieAlgebroid.tangent I M).bracket (cocontactHamVF S hn H)
        (cocontactSharpLambda S hn Υ) := by
  let X := cocontactHamVF S hn H
  let Y := cocontactSharpLambda S hn Υ
  let α' := SmoothForm.lieDeriv X Υ + reebEtaDeriv S hn H • Υ
  let L := cocontactSharpLambda S hn α'
  let R := (LieAlgebroid.tangent I M).bracket X Y
  have hL_eq : L = cocontactSharpLambda S hn (SmoothForm.lieDeriv X Υ) +
      reebEtaDeriv S hn H • Y := by
    rw [show L = cocontactSharpLambda S hn (SmoothForm.lieDeriv X Υ + reebEtaDeriv S hn H • Υ)
        from rfl, map_add, cocontactSharpLambda_smul_contMDiffMap]
  rw [← hL_eq]
  have hYτ : SmoothForm.evalVectorField S.tau Y = 0 := ContMDiffMap.ext fun x ↦ by
    rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
      cocontactSharpLambda_apply, tau_cocontactSharpLambdaAt S hn, ContMDiffMap.coe_zero,
      Pi.zero_apply]
  have hYη : SmoothForm.evalVectorField S.eta Y = 0 := ContMDiffMap.ext fun x ↦ by
    rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
      cocontactSharpLambda_apply, eta_cocontactSharpLambdaAt S hn, ContMDiffMap.coe_zero,
      Pi.zero_apply]
  have hLτ : SmoothForm.evalVectorField S.tau L = 0 := ContMDiffMap.ext fun x ↦ by
    rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
      cocontactSharpLambda_apply, tau_cocontactSharpLambdaAt S hn, ContMDiffMap.coe_zero,
      Pi.zero_apply]
  have hLη : SmoothForm.evalVectorField S.eta L = 0 := ContMDiffMap.ext fun x ↦ by
    rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
      cocontactSharpLambda_apply, eta_cocontactSharpLambdaAt S hn, ContMDiffMap.coe_zero,
      Pi.zero_apply]
  have hRτ : SmoothForm.evalVectorField S.tau R = 0 := by
    have hv := SmoothForm.vectorFieldDerivation_evalVectorField S.tau X Y
    rw [hYτ, map_zero, lieDeriv_cocontactHamVF_tau, SmoothForm.evalVectorField_zero_left,
      zero_add] at hv
    exact hv.symm
  have hRη : SmoothForm.evalVectorField S.eta R = 0 := by
    have hv := SmoothForm.vectorFieldDerivation_evalVectorField S.eta X Y
    rw [hYη, map_zero, lieDeriv_cocontactHamVF_eta, SmoothForm.evalVectorField_sub_left,
      SmoothForm.evalVectorField_smul_contMDiffMap_left,
      SmoothForm.evalVectorField_smul_contMDiffMap_left, hYη, hYτ, mul_zero, mul_zero, sub_zero,
      zero_add] at hv
    exact hv.symm
  have hcoeff_eta : SmoothForm.evalVectorField α' (S.reebEta hn) =
      vectorFieldDerivation X (SmoothForm.evalVectorField Υ (S.reebEta hn)) -
        vectorFieldDerivation Y (reebEtaDeriv S hn H) := by
    have hv := SmoothForm.vectorFieldDerivation_evalVectorField Υ X (S.reebEta hn)
    rw [lieBracket_cocontactHamVF_reebEta, SmoothForm.evalVectorField_neg_right,
      evalVectorField_cocontactHamVF_eq'] at hv
    ext z
    have hz := congrArg (· z) hv
    simp only [α', SmoothForm.evalVectorField_add_left,
      SmoothForm.evalVectorField_smul_contMDiffMap_left, ContMDiffMap.coe_add,
      ContMDiffMap.coe_sub, ContMDiffMap.coe_neg, ContMDiffMap.coe_mul, Pi.add_apply,
      Pi.sub_apply, Pi.neg_apply, Pi.mul_apply] at hz ⊢
    linarith
  have hcoeff_tau : SmoothForm.evalVectorField α' (S.reebTau hn) =
      vectorFieldDerivation X (SmoothForm.evalVectorField Υ (S.reebTau hn)) -
        vectorFieldDerivation Y (reebTauDeriv S hn H) -
        reebTauDeriv S hn H * SmoothForm.evalVectorField Υ (S.reebEta hn) +
        reebEtaDeriv S hn H * SmoothForm.evalVectorField Υ (S.reebTau hn) := by
    have hv := SmoothForm.vectorFieldDerivation_evalVectorField Υ X (S.reebTau hn)
    rw [lieBracket_cocontactHamVF_reebTau, SmoothForm.evalVectorField_neg_right,
      evalVectorField_cocontactHamVF_eq'] at hv
    ext z
    have hz := congrArg (· z) hv
    simp only [α', SmoothForm.evalVectorField_add_left,
      SmoothForm.evalVectorField_smul_contMDiffMap_left, ContMDiffMap.coe_add,
      ContMDiffMap.coe_sub, ContMDiffMap.coe_neg, ContMDiffMap.coe_mul, Pi.add_apply,
      Pi.sub_apply, Pi.neg_apply, Pi.mul_apply] at hz ⊢
    linarith
  have hRdη : SmoothTwoForm.interiorₗ (mextDerivₗ I 1 S.eta) R =
      SmoothTwoForm.interiorₗ (mextDerivₗ I 1 S.eta) L := by
    have hi := SmoothForm.lieDeriv_interior X Y (mextDerivₗ I 1 S.eta)
    have hYdη : (mextDerivₗ I 1 S.eta).interior Y =
        Υ - SmoothForm.evalVectorField Υ (S.reebEta hn) • S.eta -
          SmoothForm.evalVectorField Υ (S.reebTau hn) • S.tau :=
      (twoForm_interior_eq_interiorₗ (mextDerivₗ I 1 S.eta) Y).trans
        (cocontactSharpLambda_interior_mextDeriv_eta S hn Υ)
    have hR' : SmoothTwoForm.interiorₗ (mextDerivₗ I 1 S.eta) R =
        SmoothForm.lieDeriv X ((mextDerivₗ I 1 S.eta).interior Y) -
          (SmoothForm.lieDeriv X (mextDerivₗ I 1 S.eta)).interior Y := by
      rw [← twoForm_interior_eq_interiorₗ]
      exact eq_sub_iff_add_eq.mpr hi.symm
    rw [hR', hYdη, map_sub, map_sub, SmoothForm.lieDeriv_smul_contMDiffMap,
      SmoothForm.lieDeriv_smul_contMDiffMap, lieDeriv_cocontactHamVF_eta,
      lieDeriv_cocontactHamVF_tau, smul_zero, zero_add, lieDeriv_cocontactHamVF_mextDeriv_eta,
      SmoothForm.interior_sub, SmoothForm.interior_sub, SmoothForm.interior_neg,
      interior_wedge_oneForm, interior_wedge_oneForm,
      SmoothForm.evalVectorField_mextDeriv_ofFunction,
      SmoothForm.evalVectorField_mextDeriv_ofFunction, hYη, hYτ]
    simp_rw [zero_smul, sub_zero]
    rw [SmoothForm.interior_smul_contMDiffMap, hYdη,
      cocontactSharpLambda_interior_mextDeriv_eta, hcoeff_eta, hcoeff_tau]
    apply Subtype.ext; funext z; ext u
    simp only [α', sub_eq_add_neg, SmoothForm.add_toRoughForm, SmoothForm.neg_toRoughForm,
      SmoothForm.coe_smul_contMDiffMap, ContMDiffMap.coe_add, ContMDiffMap.coe_neg,
      ContMDiffMap.coe_mul, Pi.add_apply, Pi.neg_apply, Pi.mul_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    ring
  ext x; apply S.injective_flatAt hn x; ext w
  have hxτ := congrArg (· x) (hLτ.trans hRτ.symm)
  have hxη := congrArg (· x) (hLη.trans hRη.symm)
  have hxdη := congrArg (fun β : SmoothForm I M ℝ 1 ↦ SmoothForm.degreeOneEquiv β x w)
    hRdη.symm
  rw [SmoothForm.evalVectorField_apply, SmoothForm.evalVectorField_apply,
    SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_apply_apply_vec]
    at hxτ hxη
  rw [SmoothTwoForm.degreeOneEquiv_interiorₗ, SmoothTwoForm.degreeOneEquiv_interiorₗ,
    SmoothTwoForm.flat_apply, SmoothTwoForm.flat_apply, SmoothBundleForm.eval₂_apply,
    SmoothBundleForm.eval₂_apply] at hxdη
  rw [S.flatAt_apply, S.flatAt_apply, hxτ, hxη, hxdη]

/-- Musical intertwining identity for the cocontact coadjoint action:
`♯_{Λ^{cc}}(ad^*_{X_H^{cc}} Υ) = [X_H^{cc}, ♯_{Λ^{cc}} Υ] - (n + 2) R^η(H) ♯_{Λ^{cc}} Υ`. -/
theorem cocontactSharpLambda_coadjointAction (H : C^∞⟮I, M; ℝ⟯) (Υ : SmoothForm I M ℝ 1) :
    cocontactSharpLambda S hn (cocontactCoadjointAction S hn H Υ) =
      (LieAlgebroid.tangent I M).bracket (cocontactHamVF S hn H)
          (cocontactSharpLambda S hn Υ) -
        ((n + 2 : ℝ) • reebEtaDeriv S hn H) • cocontactSharpLambda S hn Υ := by
  rw [cocontactCoadjointAction_def, map_sub, cocontactSharpLambda_smul_contMDiffMap,
    ← cocontactSharpLambda_lieDeriv_cocontactHamVF S hn H Υ]
  ext x
  simp only [ContMDiffSection.coe_add, ContMDiffSection.coe_sub, Pi.add_apply, Pi.sub_apply,
    ContMDiffSection.smul_apply, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, add_smul,
    one_smul]
  module

/-- Pointwise cocontact momentum-to-density intertwiner for `ad^*_{X_H^{cc}}`:
`\bar{\Psi}^*(ad^*_{X_H^{cc}} Υ) = {\bar{\Psi}^*(Υ), H}^{cc} - (n + 3) \bar{\Psi}^*(Υ) R^η(H)`. -/
theorem cocontactMomentumToDensity_coadjointAction (H : C^∞⟮I, M; ℝ⟯)
    (Υ : SmoothForm I M ℝ 1) :
    cocontactMomentumToDensity S hn (cocontactCoadjointAction S hn H Υ) =
      cocontactJacobiBracket S hn (cocontactMomentumToDensity S hn Υ) H -
        (n + 3 : ℝ) • (cocontactMomentumToDensity S hn Υ * reebEtaDeriv S hn H) := by
  let X := cocontactHamVF S hn H
  let Y := cocontactSharpLambda S hn Υ
  let ν := cocontactSignedVolume S
  have hν : ∀ x, ν.1 x ≠ 0 := cocontactSignedVolume_apply_ne_zero S
  have hRη_ad :
      SmoothForm.evalVectorField (cocontactCoadjointAction S hn H Υ) (S.reebEta hn) =
      vectorFieldDerivation X (SmoothForm.evalVectorField Υ (S.reebEta hn)) -
        vectorFieldDerivation Y (reebEtaDeriv S hn H) -
        ((n + 2 : ℝ) • reebEtaDeriv S hn H) * SmoothForm.evalVectorField Υ (S.reebEta hn) := by
    have hv := SmoothForm.vectorFieldDerivation_evalVectorField Υ X (S.reebEta hn)
    rw [lieBracket_cocontactHamVF_reebEta, SmoothForm.evalVectorField_neg_right,
      evalVectorField_cocontactHamVF_eq'] at hv
    ext z
    have hz := congrArg (· z) hv
    simp only [cocontactCoadjointAction_def, SmoothForm.evalVectorField_sub_left,
      SmoothForm.evalVectorField_smul_contMDiffMap_left, ContMDiffMap.coe_sub,
      ContMDiffMap.coe_add, ContMDiffMap.coe_neg, ContMDiffMap.coe_mul, ContMDiffMap.coe_smul,
      Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at hz ⊢
    linarith
  have hbr : cocontactJacobiBracket S hn (cocontactMomentumToDensity S hn Υ) H =
      vectorFieldDerivation X (cocontactMomentumToDensity S hn Υ) +
        cocontactMomentumToDensity S hn Υ * reebEtaDeriv S hn H :=
    eq_add_of_sub_eq
      (vectorFieldDerivation_cocontactHamVF S hn (cocontactMomentumToDensity S hn Υ) H).symm
  rw [hbr]
  simp_rw [cocontactMomentumToDensity_eq_div_sharpLambda_sub]
  rw [cocontactSharpLambda_coadjointAction, SmoothForm.div_sub, div_lieBracket,
    div_cocontactHamVF, SmoothForm.div_smul_contMDiffMap, hRη_ad]
  ext z
  have hder_X : vectorFieldDerivation X
      (ν.div hn hν Y - SmoothForm.evalVectorField Υ (S.reebEta hn)) z =
      vectorFieldDerivation X (ν.div hn hν Y) z -
        vectorFieldDerivation X (SmoothForm.evalVectorField Υ (S.reebEta hn)) z :=
    congrArg (· z) (map_sub (vectorFieldDerivation X) _ _)
  have hder_Y1 : vectorFieldDerivation Y (-((n + 1 : ℝ) • reebEtaDeriv S hn H)) z =
      -((n + 1 : ℝ) * vectorFieldDerivation Y (reebEtaDeriv S hn H) z) := by
    rw [map_neg, (vectorFieldDerivation Y).map_smul, ContMDiffMap.coe_neg, Pi.neg_apply,
      ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hder_Y2 : vectorFieldDerivation Y ((n + 2 : ℝ) • reebEtaDeriv S hn H) z =
      (n + 2 : ℝ) * vectorFieldDerivation Y (reebEtaDeriv S hn H) z := by
    rw [(vectorFieldDerivation Y).map_smul, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_add, ContMDiffMap.coe_mul,
    ContMDiffMap.coe_smul, Pi.sub_apply, Pi.add_apply, Pi.mul_apply,
    Pi.smul_apply, smul_eq_mul] at hder_X hder_Y1 hder_Y2 ⊢
  change (vectorFieldDerivation X (ν.div hn hν Y) z -
      vectorFieldDerivation Y (-((n + 1 : ℝ) • reebEtaDeriv S hn H)) z -
      (((n + 2 : ℝ) * reebEtaDeriv S hn H z) * ν.div hn hν Y z +
        vectorFieldDerivation Y ((n + 2 : ℝ) • reebEtaDeriv S hn H) z)) -
      (vectorFieldDerivation X (SmoothForm.evalVectorField Υ (S.reebEta hn)) z -
        vectorFieldDerivation Y (reebEtaDeriv S hn H) z -
        (n + 2 : ℝ) * reebEtaDeriv S hn H z * SmoothForm.evalVectorField Υ (S.reebEta hn) z) =
    (vectorFieldDerivation X (ν.div hn hν Y - SmoothForm.evalVectorField Υ (S.reebEta hn)) z +
      (ν.div hn hν Y z - SmoothForm.evalVectorField Υ (S.reebEta hn) z) *
        reebEtaDeriv S hn H z) -
      (n + 3 : ℝ) *
        ((ν.div hn hν Y z - SmoothForm.evalVectorField Υ (S.reebEta hn) z) *
          reebEtaDeriv S hn H z)
  rw [hder_X, hder_Y1, hder_Y2]
  ring

/-- Negative coadjoint intertwiner (`\bar{\Psi}^*(-ad^*_{X_H^{cc}} Υ)`):
`\bar{\Psi}^*(-ad^*_{X_H^{cc}} Υ) = {H, \bar{\Psi}^*(Υ)}^{cc} + (n + 3) \bar{\Psi}^*(Υ) R^η(H)`. -/
theorem cocontactMomentumToDensity_neg_coadjointAction (H : C^∞⟮I, M; ℝ⟯)
    (Υ : SmoothForm I M ℝ 1) :
    cocontactMomentumToDensity S hn (-cocontactCoadjointAction S hn H Υ) =
      cocontactJacobiBracket S hn H (cocontactMomentumToDensity S hn Υ) +
        (n + 3 : ℝ) • (cocontactMomentumToDensity S hn Υ * reebEtaDeriv S hn H) := by
  rw [map_neg, cocontactMomentumToDensity_coadjointAction,
    (isJacobiBracket_cocontactJacobiBracket S hn).skew H (cocontactMomentumToDensity S hn Υ)]
  ext x; simp [smul_eq_mul]; ring

/-- Closed-manifold integral compatibility between coadjoint pairing and Jacobi flip-flow:
`∫ ⟨ad^*_{X_H^{cc}} Υ, X_K^{cc}⟩ \bar{ν} = ∫ \bar{\Psi}^*(Υ) {H, K}^{cc} \bar{ν}`. -/
theorem cocontactMomentumToDensity_coadjoint_integral [BoundarylessManifold I M] [T2Space M]
    [CompactSpace M] (o : Manifold.Orientation I M (Fin (2 * n + 2)))
    (H K : C^∞⟮I, M; ℝ⟯) (Υ : SmoothForm I M ℝ 1) :
    integralTopForm o
        ((SmoothForm.evalVectorField (cocontactCoadjointAction S hn H Υ)
          (cocontactHamVF S hn K) • cocontactSignedVolume S).1) =
      integralTopForm o (((cocontactMomentumToDensity S hn Υ *
        cocontactJacobiBracket S hn H K) • cocontactSignedVolume S).1) := by
  rw [← cocontactCoadjointAction_pairing S hn o H K Υ,
    cocontactDualPairing_of_compactSpace S hn o Υ (cocontactJacobiBracket S hn H K),
    mul_comm (cocontactJacobiBracket S hn H K)]

end CocontactDensity

/-! ### Cocontact Darboux Vlasov PDE (`main.tex:1941-1942`) -/

section CocontactDarbouxVlasov

/-- Conservation form for evolution vector field `\bar{X}_H^{cc}`:
`div(f \bar{X}_H^{cc}) = R^τ(f) - \bar{\Xi}^*_{X_H^{cc}}(f)`. -/
theorem div_smul_cocontactEvolutionVF {E H₀ M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀}
    [TopologicalSpace M] [ChartedSpace H₀ M] [IsManifold I ∞ M] {n : ℕ}
    (S : CocontactStructure I M n) (hn : finrank ℝ E = 2 * n + 2)
    (H f : C^∞⟮I, M; ℝ⟯) :
    (cocontactSignedVolume S).div hn (cocontactSignedVolume_apply_ne_zero S)
        (f • cocontactEvolutionVF S hn H) =
      reebTauDeriv S hn f - cocontactDensityDualAction S hn H f := by
  have hτ0 : (cocontactSignedVolume S).div hn (cocontactSignedVolume_apply_ne_zero S)
      (f • S.reebTau hn) = reebTauDeriv S hn f := by
    rw [SmoothForm.div_smul_contMDiffMap, div_reebTau_eq_zero, mul_zero, zero_add,
      ← reebTauDeriv_eq_vectorFieldDerivation S hn]
  rw [cocontactEvolutionVF_def, smul_add, SmoothForm.div_add, hτ0,
    cocontactDensityDualAction_eq_neg_div_smul]
  ring

/-- Cocontact Darboux density Vlasov PDE (`\eqref{LP-cont-Psi}`, `main.tex:1941-1942`):
`fdot = \bar{\Xi}^*_{X_H^{cc}}(f)` iff
`fdot + ∑ i, (∂H/∂p_i ∂f/∂q^i - ∂H/∂q^i ∂f/∂p_i) =
∑ i, p_i (∂f/∂p_i ∂H/∂z - ∂H/∂p_i ∂f/∂z) + (n + 1) f ∂H/∂z + ∂f/∂z H`. -/
theorem stdCocontact_density_vlasov_iff (n : ℕ)
    (H f : C^∞⟮𝓘(ℝ, CocontactDarbouxSpace n), CocontactDarbouxSpace n; ℝ⟯)
    (x : CocontactDarbouxSpace n) (fdot : ℝ) :
    fdot = cocontactDensityDualAction (stdCocontact n) (finrank_cocontactDarbouxSpace n) H f x ↔
      fdot + ∑ i : Fin n,
          (fderiv ℝ H x (0, 0, Pi.single i 1, 0) * fderiv ℝ f x (0, Pi.single i 1, 0, 0) -
            fderiv ℝ H x (0, Pi.single i 1, 0, 0) * fderiv ℝ f x (0, 0, Pi.single i 1, 0)) =
        ∑ i : Fin n, x.2.2.1 i *
            (fderiv ℝ f x (0, 0, Pi.single i 1, 0) * fderiv ℝ H x (0, 0, 0, 1) -
              fderiv ℝ H x (0, 0, Pi.single i 1, 0) * fderiv ℝ f x (0, 0, 0, 1)) +
          (n + 1 : ℝ) * f x * fderiv ℝ H x (0, 0, 0, 1) +
          fderiv ℝ f x (0, 0, 0, 1) * H x := by
  rw [cocontactDensityDualAction_apply, stdCocontact_jacobiBracket_apply,
    stdCocontact_reebEtaDeriv_apply]
  simp only [Finset.sum_sub_distrib, Finset.sum_mul, sub_mul, mul_sub, mul_assoc]
  constructor <;> intro h <;> linarith

/-- Explicit `∂f/∂t` form (`main.tex:1941-1942`) corresponding to `div(f \bar{X}_H^{cc}) = 0`. -/
theorem stdCocontact_density_evolution_vlasov_iff (n : ℕ)
    (H f : C^∞⟮𝓘(ℝ, CocontactDarbouxSpace n), CocontactDarbouxSpace n; ℝ⟯)
    (x : CocontactDarbouxSpace n) :
    (cocontactSignedVolume (stdCocontact n)).div (finrank_cocontactDarbouxSpace n)
          (cocontactSignedVolume_apply_ne_zero _)
          (f • cocontactEvolutionVF (stdCocontact n) (finrank_cocontactDarbouxSpace n) H) x = 0 ↔
      fderiv ℝ f x (1, 0, 0, 0) + ∑ i : Fin n,
          (fderiv ℝ H x (0, 0, Pi.single i 1, 0) * fderiv ℝ f x (0, Pi.single i 1, 0, 0) -
            fderiv ℝ H x (0, Pi.single i 1, 0, 0) * fderiv ℝ f x (0, 0, Pi.single i 1, 0)) =
        ∑ i : Fin n, x.2.2.1 i *
            (fderiv ℝ f x (0, 0, Pi.single i 1, 0) * fderiv ℝ H x (0, 0, 0, 1) -
              fderiv ℝ H x (0, 0, Pi.single i 1, 0) * fderiv ℝ f x (0, 0, 0, 1)) +
          (n + 1 : ℝ) * f x * fderiv ℝ H x (0, 0, 0, 1) +
          fderiv ℝ f x (0, 0, 0, 1) * H x := by
  rw [div_smul_cocontactEvolutionVF, ContMDiffMap.coe_sub, Pi.sub_apply, sub_eq_zero,
    stdCocontact_reebTauDeriv_apply]
  exact stdCocontact_density_vlasov_iff n H f x (fderiv ℝ f x (1, 0, 0, 0))

end CocontactDarbouxVlasov

end Papers.arxiv_2308_10336
end
