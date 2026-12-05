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

public import Papers.arxiv_2308_10336.CocontactCocontactizationAndEvolution

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.Localized

/-! # Cocontact Gradient Dynamics and Table 3 Summary

Formalizes Section 3.5 and Table 3 of `arXiv:2308.10336`:
1. The three gradient-type cocontact vector fields: `cocontactGradVF` (`grad X_H^{cc}`),
   `cocontactEnergyGradVF` (`grad E_H^{cc}`), and `strictCocontactGradVF` (`grad ξ_H^{cc}`),
   together with their contractions, Lie derivatives, divergences `(R^τ)^2(H) - ...`, and
   energy variation rates.
2. Darboux coordinate formulas and integral curve ODEs (`\eqref{con-dyn-grad}`–
   `\eqref{conham-gradxi}`), plus non-preservation witness `H = t^2 / 2`.
3. `cocontact_table_summary`: bundled invariants of all nine vector fields from Table 3. -/

public section
noncomputable section

namespace Papers.arxiv_2308_10336

open Bundle Filter Manifold Module TauCeti VectorField CocontactGeometry
open scoped ContDiff Manifold Topology

/-! ### Section 3.5: Cocontact Gradient Vector Fields -/

section CocontactGradient

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} (S : CocontactStructure I M n) (hn : finrank ℝ E = 2 * n + 2)

/-- Cocontact gradient vector field `grad X_H^{cc} = X_H^{cc} + R^τ(H) R^τ`
(`main.tex:1621-1629`). -/
def cocontactGradVF (H : C^∞⟮I, M; ℝ⟯) : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ :=
  cocontactHamVF S hn H + reebTauDeriv S hn H • S.reebTau hn

theorem cocontactGradVF_def (H : C^∞⟮I, M; ℝ⟯) :
    cocontactGradVF S hn H = cocontactHamVF S hn H + reebTauDeriv S hn H • S.reebTau hn := by rfl

theorem cocontactGradVF_eq_sharp (H : C^∞⟮I, M; ℝ⟯) :
    cocontactGradVF S hn H =
      S.sharp hn (mextDerivₗ I 0 (SmoothForm.ofFunction H)) -
        (H + reebEtaDeriv S hn H) • S.reebEta hn := by
  rw [cocontactGradVF_def, cocontactHamVF_eq_sharp, add_comm H]
  abel

@[simp, grind =] theorem cocontactGradVF_apply (H : C^∞⟮I, M; ℝ⟯) (x : M) :
    cocontactGradVF S hn H x =
      cocontactSharpLambdaAt S x (mvfderiv I H x) +
        mvfderiv I H x (S.reebTauAt x) • S.reebTauAt x - H x • S.reebEtaAt x := by
  rw [cocontactGradVF_def, ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.smul_apply,
    cocontactHamVF_apply, reebTauDeriv_apply, S.reebTau_apply hn]
  abel

@[simp] theorem evalVectorField_tau_cocontactGradVF (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.evalVectorField S.tau (cocontactGradVF S hn H) = reebTauDeriv S hn H := by
  rw [cocontactGradVF_def, SmoothForm.evalVectorField_add_right, evalVectorField_tau_cocontactHamVF,
    zero_add, SmoothForm.evalVectorField_smul_contMDiffMap_right, evalVectorField_tau_reebTau,
    mul_one]

@[simp] theorem evalVectorField_eta_cocontactGradVF (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.evalVectorField S.eta (cocontactGradVF S hn H) = -H := by
  rw [cocontactGradVF_def, SmoothForm.evalVectorField_add_right, evalVectorField_eta_cocontactHamVF,
    SmoothForm.evalVectorField_smul_contMDiffMap_right, evalVectorField_eta_reebTau, mul_zero,
    add_zero]

theorem interior_mextDeriv_eta_cocontactGradVF (H : C^∞⟮I, M; ℝ⟯) :
    SmoothTwoForm.interiorₗ (mextDerivₗ I 1 S.eta) (cocontactGradVF S hn H) =
      mextDerivₗ I 0 (SmoothForm.ofFunction H) -
        reebEtaDeriv S hn H • S.eta - reebTauDeriv S hn H • S.tau := by
  rw [cocontactGradVF_def, map_add]
  have h1 : SmoothTwoForm.interiorₗ (mextDerivₗ I 1 S.eta)
      (reebTauDeriv S hn H • S.reebTau hn) = 0 := by
    ext x v
    rw [SmoothTwoForm.coe_interiorₗ, RoughForm.interior_apply, ContMDiffSection.smul_apply,
      S.reebTau_apply hn]
    have hv : Matrix.vecCons (reebTauDeriv S hn H x • S.reebTauAt x) v =
        Function.update (Matrix.vecCons (S.reebTauAt x) v) 0
          (reebTauDeriv S hn H x • S.reebTauAt x) := by
      ext i; cases i using Fin.cases with | zero => rfl | succ j => rfl
    have hv0 : Function.update (Matrix.vecCons (S.reebTauAt x) v) 0 (S.reebTauAt x) =
        Matrix.vecCons (S.reebTauAt x) v := by
      ext i; cases i using Fin.cases with | zero => rfl | succ j => rfl
    have hcons : Matrix.vecCons (S.reebTauAt x) v = ![S.reebTauAt x, v 0] := by
      ext i; fin_cases i <;> rfl
    rw [hv, ((mextDerivₗ I 1 S.eta).1 x).map_update_smul, hv0, hcons, mextDerivₗ_apply,
      S.mextDeriv_eta_reebTauAt_left hn, smul_zero]; rfl
  rw [h1, add_zero, interior_mextDeriv_eta_cocontactHamVF]

theorem lieDeriv_cocontactGradVF_tau (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.lieDeriv (cocontactGradVF S hn H) S.tau =
      mextDerivₗ I 0 (SmoothForm.ofFunction (reebTauDeriv S hn H)) := by
  rw [SmoothForm.lieDeriv_eq_mextDeriv_interior_of_isClosed _ S.closed_tau]
  congr 1; apply Subtype.ext; funext x; ext u
  rw [oneForm_interior_apply_zero, evalVectorField_tau_cocontactGradVF,
    SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]

omit [FiniteDimensional ℝ E] in
private lemma neg_smul_contMDiffMap' {k : ℕ} (f : C^∞⟮I, M; ℝ⟯) (φ : SmoothForm I M ℝ k) :
    (-f) • φ = -(f • φ) := by
  apply Subtype.ext; funext x; ext v; simp [SmoothForm.coe_smul_contMDiffMap]

theorem lieDeriv_cocontactGradVF_eta (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.lieDeriv (cocontactGradVF S hn H) S.eta =
      (-reebEtaDeriv S hn H) • S.eta - reebTauDeriv S hn H • S.tau := by
  rw [SmoothForm.lieDeriv_eq_interior_mextDeriv_add, twoForm_interior_eq_interiorₗ,
    interior_mextDeriv_eta_cocontactGradVF]
  have hi : S.eta.interior (cocontactGradVF S hn H) = SmoothForm.ofFunction (-H) := by
    apply Subtype.ext; funext x; ext u
    rw [oneForm_interior_apply_zero, evalVectorField_eta_cocontactGradVF]
    simp [SmoothForm.coe_ofFunction]
  rw [hi, ofFunction_neg, map_neg, neg_smul_contMDiffMap']; abel

theorem lieDeriv_cocontactGradVF_mextDeriv_eta (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.lieDeriv (cocontactGradVF S hn H) (mextDerivₗ I 1 S.eta) =
      -(mextDerivₗ I 0 (SmoothForm.ofFunction (reebEtaDeriv S hn H))).wedge S.eta -
        reebEtaDeriv S hn H • mextDerivₗ I 1 S.eta -
        (mextDerivₗ I 0 (SmoothForm.ofFunction (reebTauDeriv S hn H))).wedge S.tau := by
  rw [← SmoothForm.mextDerivₗ_lieDeriv, lieDeriv_cocontactGradVF_eta, map_sub,
    mextDerivₗ_smul_oneForm_add, mextDerivₗ_smul_oneForm_add,
    (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mp S.closed_tau, smul_zero, add_zero,
    ofFunction_neg, map_neg, LinearMap.map_neg₂, neg_smul_contMDiffMap']
  abel

@[simp] theorem div_cocontactGradVF (H : C^∞⟮I, M; ℝ⟯) :
    (cocontactSignedVolume S).div hn (cocontactSignedVolume_apply_ne_zero S)
        (cocontactGradVF S hn H) =
      reebTauDeriv S hn (reebTauDeriv S hn H) - (n + 1 : ℝ) • reebEtaDeriv S hn H := by
  rw [cocontactGradVF_def, SmoothForm.div_add, div_cocontactHamVF,
    SmoothForm.div_smul_contMDiffMap, div_reebTau_eq_zero, mul_zero, zero_add,
    ← reebTauDeriv_eq_vectorFieldDerivation S hn]
  abel

theorem lieDeriv_cocontactGradVF_cocontactSignedVolume (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.lieDeriv (cocontactGradVF S hn H) (cocontactSignedVolume S) =
      (reebTauDeriv S hn (reebTauDeriv S hn H) - (n + 1 : ℝ) • reebEtaDeriv S hn H) •
        cocontactSignedVolume S := by
  rw [SmoothForm.lieDeriv_eq_div_smul _ hn (cocontactSignedVolume_apply_ne_zero S),
    div_cocontactGradVF]

@[simp] theorem vectorFieldDerivation_cocontactGradVF_self (H : C^∞⟮I, M; ℝ⟯) :
    vectorFieldDerivation (cocontactGradVF S hn H) H =
      (reebTauDeriv S hn H) ^ 2 - reebEtaDeriv S hn H * H := by
  ext x
  rw [ContMDiffSection.vectorFieldDerivation_apply_apply, cocontactGradVF_def,
    ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.smul_apply, map_add, map_smul,
    smul_eq_mul, ← ContMDiffSection.vectorFieldDerivation_apply_apply,
    vectorFieldDerivation_cocontactHamVF_self, ← ContMDiffSection.vectorFieldDerivation_apply_apply,
    ← reebTauDeriv_eq_vectorFieldDerivation]
  simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_pow, ContMDiffMap.coe_neg,
    ContMDiffMap.coe_mul, Pi.sub_apply, Pi.pow_apply, Pi.neg_apply, Pi.mul_apply]
  ring

/-- Energy gradient vector field `grad E_H^{cc} = E_H^{cc} + R^τ(H) R^τ`
(`main.tex:1674-1682`). -/
def cocontactEnergyGradVF (H : C^∞⟮I, M; ℝ⟯) : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ :=
  cocontactEnergyVF S hn H + reebTauDeriv S hn H • S.reebTau hn

theorem cocontactEnergyGradVF_def (H : C^∞⟮I, M; ℝ⟯) :
    cocontactEnergyGradVF S hn H =
      cocontactEnergyVF S hn H + reebTauDeriv S hn H • S.reebTau hn := by rfl

theorem cocontactEnergyGradVF_eq_sharp (H : C^∞⟮I, M; ℝ⟯) :
    cocontactEnergyGradVF S hn H =
      S.sharp hn (mextDerivₗ I 0 (SmoothForm.ofFunction H)) -
        reebEtaDeriv S hn H • S.reebEta hn := by
  rw [cocontactEnergyGradVF_def, cocontactEnergyVF_eq_sharp]; abel

@[simp, grind =] theorem cocontactEnergyGradVF_apply (H : C^∞⟮I, M; ℝ⟯) (x : M) :
    cocontactEnergyGradVF S hn H x =
      cocontactSharpLambdaAt S x (mvfderiv I H x) +
        mvfderiv I H x (S.reebTauAt x) • S.reebTauAt x := by
  rw [cocontactEnergyGradVF_def, ContMDiffSection.coe_add, Pi.add_apply,
    ContMDiffSection.smul_apply, cocontactEnergyVF_apply, reebTauDeriv_apply, S.reebTau_apply hn]

@[simp] theorem evalVectorField_tau_cocontactEnergyGradVF (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.evalVectorField S.tau (cocontactEnergyGradVF S hn H) = reebTauDeriv S hn H := by
  rw [cocontactEnergyGradVF_def, SmoothForm.evalVectorField_add_right,
    evalVectorField_tau_cocontactEnergyVF, zero_add,
    SmoothForm.evalVectorField_smul_contMDiffMap_right, evalVectorField_tau_reebTau, mul_one]

@[simp] theorem evalVectorField_eta_cocontactEnergyGradVF (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.evalVectorField S.eta (cocontactEnergyGradVF S hn H) = 0 := by
  rw [cocontactEnergyGradVF_def, SmoothForm.evalVectorField_add_right,
    evalVectorField_eta_cocontactEnergyVF, SmoothForm.evalVectorField_smul_contMDiffMap_right,
    evalVectorField_eta_reebTau, mul_zero, add_zero]

theorem interior_mextDeriv_eta_cocontactEnergyGradVF (H : C^∞⟮I, M; ℝ⟯) :
    SmoothTwoForm.interiorₗ (mextDerivₗ I 1 S.eta) (cocontactEnergyGradVF S hn H) =
      mextDerivₗ I 0 (SmoothForm.ofFunction H) -
        reebEtaDeriv S hn H • S.eta - reebTauDeriv S hn H • S.tau := by
  have heq : cocontactEnergyGradVF S hn H = cocontactGradVF S hn H + H • S.reebEta hn := by
    rw [cocontactEnergyGradVF_def, cocontactEnergyVF_eq_cocontactHamVF_add, cocontactGradVF_def]
    abel
  have h1 : SmoothTwoForm.interiorₗ (mextDerivₗ I 1 S.eta) (H • S.reebEta hn) = 0 := by
    ext x v
    rw [SmoothTwoForm.coe_interiorₗ, RoughForm.interior_apply, ContMDiffSection.smul_apply,
      S.reebEta_apply hn]
    have hv : Matrix.vecCons (H x • S.reebEtaAt x) v =
        Function.update (Matrix.vecCons (S.reebEtaAt x) v) 0 (H x • S.reebEtaAt x) := by
      ext i; cases i using Fin.cases with | zero => rfl | succ j => rfl
    have hv0 : Function.update (Matrix.vecCons (S.reebEtaAt x) v) 0 (S.reebEtaAt x) =
        Matrix.vecCons (S.reebEtaAt x) v := by
      ext i; cases i using Fin.cases with | zero => rfl | succ j => rfl
    have hcons : Matrix.vecCons (S.reebEtaAt x) v = ![S.reebEtaAt x, v 0] := by
      ext i; fin_cases i <;> rfl
    rw [hv, ((mextDerivₗ I 1 S.eta).1 x).map_update_smul, hv0, hcons, mextDerivₗ_apply,
      S.mextDeriv_eta_reebEtaAt_left hn, smul_zero]; rfl
  rw [heq, map_add, h1, add_zero, interior_mextDeriv_eta_cocontactGradVF]

theorem lieDeriv_cocontactEnergyGradVF_tau (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.lieDeriv (cocontactEnergyGradVF S hn H) S.tau =
      mextDerivₗ I 0 (SmoothForm.ofFunction (reebTauDeriv S hn H)) := by
  rw [SmoothForm.lieDeriv_eq_mextDeriv_interior_of_isClosed _ S.closed_tau]
  congr 1; apply Subtype.ext; funext x; ext u
  rw [oneForm_interior_apply_zero, evalVectorField_tau_cocontactEnergyGradVF,
    SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]

theorem lieDeriv_cocontactEnergyGradVF_eta (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.lieDeriv (cocontactEnergyGradVF S hn H) S.eta =
      mextDerivₗ I 0 (SmoothForm.ofFunction H) -
        reebEtaDeriv S hn H • S.eta - reebTauDeriv S hn H • S.tau := by
  rw [SmoothForm.lieDeriv_eq_interior_mextDeriv_add, twoForm_interior_eq_interiorₗ,
    interior_mextDeriv_eta_cocontactEnergyGradVF]
  have hi : S.eta.interior (cocontactEnergyGradVF S hn H) = 0 := by
    apply Subtype.ext; funext x; ext u
    rw [oneForm_interior_apply_zero, evalVectorField_eta_cocontactEnergyGradVF]; rfl
  rw [hi, map_zero, add_zero]

@[simp] theorem div_cocontactEnergyGradVF (H : C^∞⟮I, M; ℝ⟯) :
    (cocontactSignedVolume S).div hn (cocontactSignedVolume_apply_ne_zero S)
        (cocontactEnergyGradVF S hn H) =
      reebTauDeriv S hn (reebTauDeriv S hn H) - (n : ℝ) • reebEtaDeriv S hn H := by
  rw [cocontactEnergyGradVF_def, SmoothForm.div_add, div_cocontactEnergyVF,
    SmoothForm.div_smul_contMDiffMap, div_reebTau_eq_zero, mul_zero, zero_add,
    ← reebTauDeriv_eq_vectorFieldDerivation S hn]
  abel

theorem lieDeriv_cocontactEnergyGradVF_cocontactSignedVolume (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.lieDeriv (cocontactEnergyGradVF S hn H) (cocontactSignedVolume S) =
      (reebTauDeriv S hn (reebTauDeriv S hn H) - (n : ℝ) • reebEtaDeriv S hn H) •
        cocontactSignedVolume S := by
  rw [SmoothForm.lieDeriv_eq_div_smul _ hn (cocontactSignedVolume_apply_ne_zero S),
    div_cocontactEnergyGradVF]

@[simp] theorem vectorFieldDerivation_cocontactEnergyGradVF_self (H : C^∞⟮I, M; ℝ⟯) :
    vectorFieldDerivation (cocontactEnergyGradVF S hn H) H = (reebTauDeriv S hn H) ^ 2 := by
  ext x
  rw [ContMDiffSection.vectorFieldDerivation_apply_apply, cocontactEnergyGradVF_def,
    ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.smul_apply, map_add, map_smul,
    smul_eq_mul, ← ContMDiffSection.vectorFieldDerivation_apply_apply,
    vectorFieldDerivation_cocontactEnergyVF_self, ContMDiffMap.coe_zero, Pi.zero_apply,
    zero_add, ← ContMDiffSection.vectorFieldDerivation_apply_apply,
    ← reebTauDeriv_eq_vectorFieldDerivation, ContMDiffMap.coe_pow, Pi.pow_apply, sq]

/-- Strict gradient vector field `grad ξ_H^{cc} = ξ_H^{cc} + R^τ(H) R^τ = ♯^{cc}(dH) - H R^η`
(`main.tex:1722-1730`). -/
def strictCocontactGradVF (H : C^∞⟮I, M; ℝ⟯) : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ :=
  strictCocontactHamVF S hn H + reebTauDeriv S hn H • S.reebTau hn

theorem strictCocontactGradVF_def (H : C^∞⟮I, M; ℝ⟯) :
    strictCocontactGradVF S hn H =
      strictCocontactHamVF S hn H + reebTauDeriv S hn H • S.reebTau hn := by rfl

theorem strictCocontactGradVF_eq_sharp (H : C^∞⟮I, M; ℝ⟯) :
    strictCocontactGradVF S hn H =
      S.sharp hn (mextDerivₗ I 0 (SmoothForm.ofFunction H)) - H • S.reebEta hn := by
  rw [strictCocontactGradVF_def, strictCocontactHamVF_def]; abel

theorem cocontactGradVF_eq_strictCocontactGradVF {H : C^∞⟮I, M; ℝ⟯}
    (hH : reebEtaDeriv S hn H = 0) :
    cocontactGradVF S hn H = strictCocontactGradVF S hn H := by
  rw [cocontactGradVF_def, strictCocontactGradVF_def,
    cocontactHamVF_eq_strictCocontactHamVF S hn hH]

@[simp] theorem evalVectorField_tau_strictCocontactGradVF (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.evalVectorField S.tau (strictCocontactGradVF S hn H) = reebTauDeriv S hn H := by
  rw [strictCocontactGradVF_def, SmoothForm.evalVectorField_add_right,
    evalVectorField_tau_strictCocontactHamVF, zero_add,
    SmoothForm.evalVectorField_smul_contMDiffMap_right, evalVectorField_tau_reebTau, mul_one]

@[simp] theorem evalVectorField_eta_strictCocontactGradVF {H : C^∞⟮I, M; ℝ⟯}
    (hH : reebEtaDeriv S hn H = 0) :
    SmoothForm.evalVectorField S.eta (strictCocontactGradVF S hn H) = -H := by
  rw [← cocontactGradVF_eq_strictCocontactGradVF S hn hH, evalVectorField_eta_cocontactGradVF]

theorem interior_mextDeriv_eta_strictCocontactGradVF {H : C^∞⟮I, M; ℝ⟯}
    (hH : reebEtaDeriv S hn H = 0) :
    SmoothTwoForm.interiorₗ (mextDerivₗ I 1 S.eta) (strictCocontactGradVF S hn H) =
      mextDerivₗ I 0 (SmoothForm.ofFunction H) - reebTauDeriv S hn H • S.tau := by
  rw [← cocontactGradVF_eq_strictCocontactGradVF S hn hH,
    interior_mextDeriv_eta_cocontactGradVF, hH, zero_smul, sub_zero]

theorem div_strictCocontactGradVF {H : C^∞⟮I, M; ℝ⟯} (hH : reebEtaDeriv S hn H = 0) :
    (cocontactSignedVolume S).div hn (cocontactSignedVolume_apply_ne_zero S)
        (strictCocontactGradVF S hn H) =
      reebTauDeriv S hn (reebTauDeriv S hn H) := by
  rw [← cocontactGradVF_eq_strictCocontactGradVF S hn hH, div_cocontactGradVF, hH, smul_zero,
    sub_zero]

theorem lieDeriv_strictCocontactGradVF_cocontactSignedVolume {H : C^∞⟮I, M; ℝ⟯}
    (hH : reebEtaDeriv S hn H = 0) :
    SmoothForm.lieDeriv (strictCocontactGradVF S hn H) (cocontactSignedVolume S) =
      reebTauDeriv S hn (reebTauDeriv S hn H) • cocontactSignedVolume S := by
  rw [SmoothForm.lieDeriv_eq_div_smul _ hn (cocontactSignedVolume_apply_ne_zero S),
    div_strictCocontactGradVF S hn hH]

theorem vectorFieldDerivation_strictCocontactGradVF_self {H : C^∞⟮I, M; ℝ⟯}
    (hH : reebEtaDeriv S hn H = 0) :
    vectorFieldDerivation (strictCocontactGradVF S hn H) H = (reebTauDeriv S hn H) ^ 2 := by
  rw [← cocontactGradVF_eq_strictCocontactGradVF S hn hH,
    vectorFieldDerivation_cocontactGradVF_self, hH, zero_mul, sub_zero]

end CocontactGradient

/-! ### Table 3 Summary (`main.tex:2030-2081`) -/

section CocontactTable3

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} (S : CocontactStructure I M n) (hn : finrank ℝ E = 2 * n + 2)

/-- **Table 3 Summary (`main.tex:2030-2081`)**: characterizes all nine cocontact vector fields
(`X_H^{cc}, E_H^{cc}, ξ_H^{cc}, \bar{X}_H^{cc}, \bar{E}_H^{cc}, \bar{ξ}_H^{cc},
\mathrm{grad} X_H^{cc}, \mathrm{grad} E_H^{cc}, \mathrm{grad} ξ_H^{cc}`) by their five invariants
(`ι dη`, `ι η`, `ι τ`, `div`, `X(H)`). -/
theorem cocontact_table_summary (H : C^∞⟮I, M; ℝ⟯) :
    let dH := mextDerivₗ I 0 (SmoothForm.ofFunction H)
    let Rη := reebEtaDeriv S hn H
    let Rτ := reebTauDeriv S hn H
    let Rτ2 := reebTauDeriv S hn Rτ
    let dη := mextDerivₗ I 1 S.eta
    let div := (cocontactSignedVolume S).div hn (cocontactSignedVolume_apply_ne_zero S)
    let XH := cocontactHamVF S hn H
    let EH := cocontactEnergyVF S hn H
    let ξH := strictCocontactHamVF S hn H
    let Xbar := cocontactEvolutionVF S hn H
    let Ebar := cocontactEnergyEvolutionVF S hn H
    let ξbar := strictCocontactEvolutionVF S hn H
    let GX := cocontactGradVF S hn H
    let GE := cocontactEnergyGradVF S hn H
    let Gξ := strictCocontactGradVF S hn H
    (SmoothTwoForm.interiorₗ dη XH = dH - Rη • S.eta - Rτ • S.tau ∧
      SmoothForm.evalVectorField S.eta XH = -H ∧
      SmoothForm.evalVectorField S.tau XH = 0 ∧
      div XH = -((n + 1 : ℝ) • Rη) ∧ vectorFieldDerivation XH H = -(Rη * H)) ∧
    (SmoothTwoForm.interiorₗ dη EH = dH - Rη • S.eta - Rτ • S.tau ∧
      SmoothForm.evalVectorField S.eta EH = 0 ∧
      SmoothForm.evalVectorField S.tau EH = 0 ∧
      div EH = -((n : ℝ) • Rη) ∧ vectorFieldDerivation EH H = 0) ∧
    (Rη = 0 → SmoothTwoForm.interiorₗ dη ξH = dH - Rτ • S.tau ∧
      SmoothForm.evalVectorField S.eta ξH = -H ∧
      SmoothForm.evalVectorField S.tau ξH = 0 ∧
      div ξH = 0 ∧ vectorFieldDerivation ξH H = 0) ∧
    (SmoothTwoForm.interiorₗ dη Xbar = dH - Rη • S.eta - Rτ • S.tau ∧
      SmoothForm.evalVectorField S.eta Xbar = -H ∧
      SmoothForm.evalVectorField S.tau Xbar = 1 ∧
      div Xbar = -((n + 1 : ℝ) • Rη) ∧ vectorFieldDerivation Xbar H = Rτ - Rη * H) ∧
    (SmoothTwoForm.interiorₗ dη Ebar = dH - Rη • S.eta - Rτ • S.tau ∧
      SmoothForm.evalVectorField S.eta Ebar = 0 ∧
      SmoothForm.evalVectorField S.tau Ebar = 1 ∧
      div Ebar = -((n : ℝ) • Rη) ∧ vectorFieldDerivation Ebar H = Rτ) ∧
    (Rη = 0 → SmoothTwoForm.interiorₗ dη ξbar = dH - Rτ • S.tau ∧
      SmoothForm.evalVectorField S.eta ξbar = -H ∧
      SmoothForm.evalVectorField S.tau ξbar = 1 ∧
      div ξbar = 0 ∧ vectorFieldDerivation ξbar H = Rτ) ∧
    (SmoothTwoForm.interiorₗ dη GX = dH - Rη • S.eta - Rτ • S.tau ∧
      SmoothForm.evalVectorField S.eta GX = -H ∧
      SmoothForm.evalVectorField S.tau GX = Rτ ∧
      div GX = Rτ2 - (n + 1 : ℝ) • Rη ∧ vectorFieldDerivation GX H = Rτ ^ 2 - Rη * H) ∧
    (SmoothTwoForm.interiorₗ dη GE = dH - Rη • S.eta - Rτ • S.tau ∧
      SmoothForm.evalVectorField S.eta GE = 0 ∧
      SmoothForm.evalVectorField S.tau GE = Rτ ∧
      div GE = Rτ2 - (n : ℝ) • Rη ∧ vectorFieldDerivation GE H = Rτ ^ 2) ∧
    (Rη = 0 → SmoothTwoForm.interiorₗ dη Gξ = dH - Rτ • S.tau ∧
      SmoothForm.evalVectorField S.eta Gξ = -H ∧
      SmoothForm.evalVectorField S.tau Gξ = Rτ ∧
      div Gξ = Rτ2 ∧ vectorFieldDerivation Gξ H = Rτ ^ 2) :=
  ⟨⟨interior_mextDeriv_eta_cocontactHamVF S hn H, evalVectorField_eta_cocontactHamVF S hn H,
      evalVectorField_tau_cocontactHamVF S hn H, div_cocontactHamVF S hn H,
      vectorFieldDerivation_cocontactHamVF_self S hn H⟩,
   ⟨interior_mextDeriv_eta_cocontactEnergyVF S hn H, evalVectorField_eta_cocontactEnergyVF S hn H,
      evalVectorField_tau_cocontactEnergyVF S hn H, div_cocontactEnergyVF S hn H,
      vectorFieldDerivation_cocontactEnergyVF_self S hn H⟩,
   fun hH ↦ ⟨interior_mextDeriv_eta_strictCocontactHamVF S hn hH,
      evalVectorField_eta_strictCocontactHamVF S hn hH,
      evalVectorField_tau_strictCocontactHamVF S hn H, div_strictCocontactHamVF S hn hH,
      vectorFieldDerivation_strictCocontactHamVF_self S hn hH⟩,
   ⟨interior_mextDeriv_eta_cocontactEvolutionVF S hn H,
      evalVectorField_eta_cocontactEvolutionVF S hn H,
      evalVectorField_tau_cocontactEvolutionVF S hn H, div_cocontactEvolutionVF S hn H,
      vectorFieldDerivation_cocontactEvolutionVF_self S hn H⟩,
   ⟨interior_mextDeriv_eta_cocontactEnergyEvolutionVF S hn H,
      evalVectorField_eta_cocontactEnergyEvolutionVF S hn H,
      evalVectorField_tau_cocontactEnergyEvolutionVF S hn H,
      div_cocontactEnergyEvolutionVF S hn H,
      vectorFieldDerivation_cocontactEnergyEvolutionVF_self S hn H⟩,
   fun hH ↦ ⟨interior_mextDeriv_eta_strictCocontactEvolutionVF S hn hH,
      evalVectorField_eta_strictCocontactEvolutionVF S hn hH,
      evalVectorField_tau_strictCocontactEvolutionVF S hn H,
      div_strictCocontactEvolutionVF S hn hH,
      vectorFieldDerivation_strictCocontactEvolutionVF_self S hn hH⟩,
   ⟨interior_mextDeriv_eta_cocontactGradVF S hn H, evalVectorField_eta_cocontactGradVF S hn H,
      evalVectorField_tau_cocontactGradVF S hn H, div_cocontactGradVF S hn H,
      vectorFieldDerivation_cocontactGradVF_self S hn H⟩,
   ⟨interior_mextDeriv_eta_cocontactEnergyGradVF S hn H,
      evalVectorField_eta_cocontactEnergyGradVF S hn H,
      evalVectorField_tau_cocontactEnergyGradVF S hn H, div_cocontactEnergyGradVF S hn H,
      vectorFieldDerivation_cocontactEnergyGradVF_self S hn H⟩,
   fun hH ↦ ⟨interior_mextDeriv_eta_strictCocontactGradVF S hn hH,
      evalVectorField_eta_strictCocontactGradVF S hn hH,
      evalVectorField_tau_strictCocontactGradVF S hn H, div_strictCocontactGradVF S hn hH,
      vectorFieldDerivation_strictCocontactGradVF_self S hn hH⟩⟩

end CocontactTable3

/-! ### Section 3.5 Darboux Coordinates and Non-Conservation Witness -/

section DarbouxSection35

/-- Darboux coordinate formula for `grad X_H^{cc}` (`\eqref{con-dyn-grad}`). -/
theorem stdCocontact_gradVF_apply (n : ℕ)
    (H : C^∞⟮𝓘(ℝ, CocontactDarbouxSpace n), CocontactDarbouxSpace n; ℝ⟯)
    (x : CocontactDarbouxSpace n) :
    cocontactGradVF (stdCocontact n) (finrank_cocontactDarbouxSpace n) H x =
      ((fderiv ℝ H x (1, 0, 0, 0),
        fun i : Fin n ↦ fderiv ℝ H x (0, 0, Pi.single i 1, 0),
        fun i : Fin n ↦ -(fderiv ℝ H x (0, Pi.single i 1, 0, 0) +
          x.2.2.1 i * fderiv ℝ H x (0, 0, 0, 1)),
        (∑ i : Fin n, x.2.2.1 i * fderiv ℝ H x (0, 0, Pi.single i 1, 0)) - H x) :
        CocontactDarbouxSpace n) := by
  rw [cocontactGradVF_def, ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.smul_apply,
    stdCocontact_hamVF_apply, CocontactStructure.reebTau_apply, stdCocontact_reebTauAt,
    stdCocontact_reebTauDeriv_apply]
  change ((0,
    fun i : Fin n ↦ fderiv ℝ H x (0, 0, Pi.single i 1, 0),
    fun i : Fin n ↦ -(fderiv ℝ H x (0, Pi.single i 1, 0, 0) +
      x.2.2.1 i * fderiv ℝ H x (0, 0, 0, 1)),
    (∑ i : Fin n, x.2.2.1 i * fderiv ℝ H x (0, 0, Pi.single i 1, 0)) - H x) :
      CocontactDarbouxSpace n) +
    fderiv ℝ H x (1, 0, 0, 0) • ((1, 0, 0, 0) : CocontactDarbouxSpace n) = _
  ext i <;> simp

/-- Integral curve ODEs for `grad X_H^{cc}` (`\eqref{conham-grad}`). -/
theorem stdCocontact_gradVF_integralCurve_equations (n : ℕ)
    (H : C^∞⟮𝓘(ℝ, CocontactDarbouxSpace n), CocontactDarbouxSpace n; ℝ⟯)
    {γ : ℝ → CocontactDarbouxSpace n}
    (hγ : IsMIntegralCurve γ
      (cocontactGradVF (stdCocontact n) (finrank_cocontactDarbouxSpace n) H)) (s : ℝ) :
    HasDerivAt (fun τ ↦ (γ τ).1) (fderiv ℝ H (γ s) (1, 0, 0, 0)) s ∧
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
  have hvf : (cocontactGradVF (stdCocontact n) (finrank_cocontactDarbouxSpace n) H (γ s) :
      CocontactDarbouxSpace n) = _ := stdCocontact_gradVF_apply n H (γ s)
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

/-- Darboux coordinate formula for `grad E_H^{cc}` (`\eqref{evo-dyn-cc-}`). -/
theorem stdCocontact_energyGradVF_apply (n : ℕ)
    (H : C^∞⟮𝓘(ℝ, CocontactDarbouxSpace n), CocontactDarbouxSpace n; ℝ⟯)
    (x : CocontactDarbouxSpace n) :
    cocontactEnergyGradVF (stdCocontact n) (finrank_cocontactDarbouxSpace n) H x =
      ((fderiv ℝ H x (1, 0, 0, 0),
        fun i : Fin n ↦ fderiv ℝ H x (0, 0, Pi.single i 1, 0),
        fun i : Fin n ↦ -(fderiv ℝ H x (0, Pi.single i 1, 0, 0) +
          x.2.2.1 i * fderiv ℝ H x (0, 0, 0, 1)),
        ∑ i : Fin n, x.2.2.1 i * fderiv ℝ H x (0, 0, Pi.single i 1, 0)) :
        CocontactDarbouxSpace n) := by
  rw [cocontactEnergyGradVF_def, ContMDiffSection.coe_add, Pi.add_apply,
    ContMDiffSection.smul_apply, stdCocontact_energyVF_apply, CocontactStructure.reebTau_apply,
    stdCocontact_reebTauAt, stdCocontact_reebTauDeriv_apply]
  change ((0,
    fun i : Fin n ↦ fderiv ℝ H x (0, 0, Pi.single i 1, 0),
    fun i : Fin n ↦ -(fderiv ℝ H x (0, Pi.single i 1, 0, 0) +
      x.2.2.1 i * fderiv ℝ H x (0, 0, 0, 1)),
    ∑ i : Fin n, x.2.2.1 i * fderiv ℝ H x (0, 0, Pi.single i 1, 0)) :
      CocontactDarbouxSpace n) +
    fderiv ℝ H x (1, 0, 0, 0) • ((1, 0, 0, 0) : CocontactDarbouxSpace n) = _
  ext i <;> simp

/-- Integral curve ODEs for `grad E_H^{cc}` (`\eqref{evo-eq-cc-grad}`). -/
theorem stdCocontact_energyGradVF_integralCurve_equations (n : ℕ)
    (H : C^∞⟮𝓘(ℝ, CocontactDarbouxSpace n), CocontactDarbouxSpace n; ℝ⟯)
    {γ : ℝ → CocontactDarbouxSpace n}
    (hγ : IsMIntegralCurve γ
      (cocontactEnergyGradVF (stdCocontact n) (finrank_cocontactDarbouxSpace n) H)) (s : ℝ) :
    HasDerivAt (fun τ ↦ (γ τ).1) (fderiv ℝ H (γ s) (1, 0, 0, 0)) s ∧
      (∀ i : Fin n, HasDerivAt (fun τ ↦ (γ τ).2.1 i)
        (fderiv ℝ H (γ s) (0, 0, Pi.single i 1, 0)) s) ∧
      (∀ i : Fin n, HasDerivAt (fun τ ↦ (γ τ).2.2.1 i)
        (-(fderiv ℝ H (γ s) (0, Pi.single i 1, 0, 0) +
          (γ s).2.2.1 i * fderiv ℝ H (γ s) (0, 0, 0, 1))) s) ∧
      HasDerivAt (fun τ ↦ (γ τ).2.2.2)
        (∑ i : Fin n, (γ s).2.2.1 i * fderiv ℝ H (γ s) (0, 0, Pi.single i 1, 0)) s := by
  have hode := (TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn.mp
    (hγ.isMIntegralCurveOn Set.univ) s (Set.mem_univ s)).hasDerivAt Filter.univ_mem
  have hvf : (cocontactEnergyGradVF (stdCocontact n) (finrank_cocontactDarbouxSpace n) H
      (γ s) : CocontactDarbouxSpace n) = _ := stdCocontact_energyGradVF_apply n H (γ s)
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

/-- Darboux coordinate formula for `grad ξ_H^{cc}` when `R^η(H) = 0`
(`\eqref{con-dyn-gradxi}`). -/
theorem stdCocontact_strictGradVF_apply (n : ℕ)
    {H : C^∞⟮𝓘(ℝ, CocontactDarbouxSpace n), CocontactDarbouxSpace n; ℝ⟯}
    (hH : reebEtaDeriv (stdCocontact n) (finrank_cocontactDarbouxSpace n) H = 0)
    (x : CocontactDarbouxSpace n) :
    strictCocontactGradVF (stdCocontact n) (finrank_cocontactDarbouxSpace n) H x =
      ((fderiv ℝ H x (1, 0, 0, 0),
        fun i : Fin n ↦ fderiv ℝ H x (0, 0, Pi.single i 1, 0),
        fun i : Fin n ↦ -fderiv ℝ H x (0, Pi.single i 1, 0, 0),
        (∑ i : Fin n, x.2.2.1 i * fderiv ℝ H x (0, 0, Pi.single i 1, 0)) - H x) :
        CocontactDarbouxSpace n) := by
  have hz : fderiv ℝ H x (0, 0, 0, 1) = 0 := by
    rw [← stdCocontact_reebEtaDeriv_apply]; exact congrArg (· x) hH
  rw [← cocontactGradVF_eq_strictCocontactGradVF _ _ hH]
  refine (stdCocontact_gradVF_apply n H x).trans ?_
  change ((fderiv ℝ H x (1, 0, 0, 0),
    fun i : Fin n ↦ fderiv ℝ H x (0, 0, Pi.single i 1, 0),
    fun i : Fin n ↦ -(fderiv ℝ H x (0, Pi.single i 1, 0, 0) +
      x.2.2.1 i * fderiv ℝ H x (0, 0, 0, 1)),
    (∑ i : Fin n, x.2.2.1 i * fderiv ℝ H x (0, 0, Pi.single i 1, 0)) - H x) :
      CocontactDarbouxSpace n) =
    ((fderiv ℝ H x (1, 0, 0, 0),
      fun i : Fin n ↦ fderiv ℝ H x (0, 0, Pi.single i 1, 0),
      fun i : Fin n ↦ -fderiv ℝ H x (0, Pi.single i 1, 0, 0),
      (∑ i : Fin n, x.2.2.1 i * fderiv ℝ H x (0, 0, Pi.single i 1, 0)) - H x) :
      CocontactDarbouxSpace n)
  simp [hz]

/-- Non-conservation witness on `CocontactDarbouxSpace n` for `H(t, q, p, z) = t^2 / 2`:
`grad X_H^{cc}` is not cocontact (`L τ ≠ 0`, `div ≠ 0`) and `grad E_H^{cc}` does not preserve
`H`. -/
theorem stdCocontact_grad_nonconservation_witness (n : ℕ) :
    let H : C^∞⟮𝓘(ℝ, CocontactDarbouxSpace n), CocontactDarbouxSpace n; ℝ⟯ :=
      ⟨fun x ↦ x.1 ^ 2 / 2, by
        have ht : ContMDiff 𝓘(ℝ, CocontactDarbouxSpace n) 𝓘(ℝ, ℝ) ∞
            (fun x : CocontactDarbouxSpace n ↦ x.1) :=
          (ContinuousLinearMap.fst ℝ ℝ ((Fin n → ℝ) × (Fin n → ℝ) × ℝ)).contMDiff
        exact (ht.pow 2).div_const 2⟩
    let S := stdCocontact n; let hn := finrank_cocontactDarbouxSpace n
    ¬ IsCocontactVF S (cocontactGradVF S hn H) ∧
      (cocontactSignedVolume S).div hn (cocontactSignedVolume_apply_ne_zero S)
        (cocontactGradVF S hn H) (1, 0, 0, 0) ≠ 0 ∧
      vectorFieldDerivation (cocontactEnergyGradVF S hn H) H (1, 0, 0, 0) ≠ 0 := by
  intro H S hn
  let tProj : CocontactDarbouxSpace n →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ ((Fin n → ℝ) × (Fin n → ℝ) × ℝ)
  let tMap : C^∞⟮𝓘(ℝ, CocontactDarbouxSpace n), CocontactDarbouxSpace n; ℝ⟯ :=
    ⟨⇑tProj, tProj.contMDiff⟩
  have hRτ : ∀ x : CocontactDarbouxSpace n, reebTauDeriv S hn H x = x.1 := fun x ↦ by
    rw [stdCocontact_reebTauDeriv_apply]
    have hfd := ((tProj.hasFDerivAt (x := x)).pow 2).mul_const ((2 : ℝ)⁻¹)
    have hfun : (⇑H : CocontactDarbouxSpace n → ℝ) = fun y ↦ tProj y ^ 2 * (2 : ℝ)⁻¹ :=
      funext fun y ↦ by simp [H, tProj, div_eq_mul_inv]
    rw [hfun, hfd.fderiv]; simp [tProj]
  have hRη : reebEtaDeriv S hn H = 0 := ContMDiffMap.ext fun x ↦ by
    rw [stdCocontact_reebEtaDeriv_apply, ContMDiffMap.coe_zero, Pi.zero_apply]
    have hfd := ((tProj.hasFDerivAt (x := x)).pow 2).mul_const ((2 : ℝ)⁻¹)
    have hfun : (⇑H : CocontactDarbouxSpace n → ℝ) = fun y ↦ tProj y ^ 2 * (2 : ℝ)⁻¹ :=
      funext fun y ↦ by simp [H, tProj, div_eq_mul_inv]
    rw [hfun, hfd.fderiv]; simp [tProj]
  have hRτ_eq : reebTauDeriv S hn H = tMap := ContMDiffMap.ext hRτ
  let x₀ : CocontactDarbouxSpace n := (1, 0, 0, 0)
  have hRτ2 : reebTauDeriv S hn (reebTauDeriv S hn H) x₀ = 1 := by
    dsimp only [S, hn]
    rw [hRτ_eq, stdCocontact_reebTauDeriv_apply]
    change fderiv ℝ (⇑tProj) x₀ (1, 0, 0, 0) = 1
    rw [tProj.fderiv]; rfl
  refine ⟨fun hcc ↦ ?_, ?_, ?_⟩
  · rw [isCocontactVF_iff] at hcc
    rcases hcc with ⟨hccτ, _⟩
    let v₀ : TangentSpace 𝓘(ℝ, CocontactDarbouxSpace n) x₀ :=
      ((1, 0, 0, 0) : CocontactDarbouxSpace n)
    have hL := congrArg (fun α : SmoothForm 𝓘(ℝ, CocontactDarbouxSpace n)
        (CocontactDarbouxSpace n) ℝ 1 ↦ α.1 x₀ ![v₀]) hccτ
    have h0 : ((0 : SmoothForm 𝓘(ℝ, CocontactDarbouxSpace n)
        (CocontactDarbouxSpace n) ℝ 1).1 x₀ ![v₀]) = 0 := rfl
    rw [lieDeriv_cocontactGradVF_tau, h0, mextDerivₗ_apply, SmoothForm.coe_ofFunction,
      mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply] at hL
    have hv₀ : (![v₀] : Fin 1 → TangentSpace 𝓘(ℝ, CocontactDarbouxSpace n) x₀) 0 =
        S.reebTauAt x₀ := (stdCocontact_reebTauAt n x₀).symm
    rw [hv₀, ← reebTauDeriv_apply S hn, hRτ2] at hL
    exact one_ne_zero hL
  · rw [div_cocontactGradVF, hRη, smul_zero, sub_zero]
    change reebTauDeriv S hn (reebTauDeriv S hn H) x₀ ≠ 0
    rw [hRτ2]; exact one_ne_zero
  · rw [vectorFieldDerivation_cocontactEnergyGradVF_self, ContMDiffMap.coe_pow, Pi.pow_apply,
      hRτ]; norm_num

end DarbouxSection35

end Papers.arxiv_2308_10336
end
