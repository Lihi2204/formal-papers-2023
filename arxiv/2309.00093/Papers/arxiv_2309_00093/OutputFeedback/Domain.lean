module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ala' Alalabi, Kirsten Morris, "Boundary
   Control and Observer Design Via Backstepping for a Coupled Parabolic-Elliptic System",
   arXiv:2309.00093, https://arxiv.org/abs/2309.00093. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00093.Kernels
public import Papers.arxiv_2309_00093.WellPosedness
public import Papers.arxiv_2309_00093.Stabilization
public import Papers.arxiv_2309_00093.Observer.RobinLaplacian
public import Papers.arxiv_2309_00093.Observer.TwoMeasurements

import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Closed-Loop Output Feedback State Space, Domains, and Coordinate Equivalence

This module defines the closed-loop plant-observer state space `OutputFeedbackState`, the
estimated-state boundary feedback domain `outputFeedbackDomain`, the elliptic state and
estimated-state recovery operators, the closed-loop generator `outputFeedbackOp`, and the
backstepping coordinate equivalence `outputFeedbackCoordEquiv` together with the target domain
`outputFeedbackTargetDomain` for Section 4 of Alalabi and Morris (2023, `arXiv:2309.00093v1`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2309_00093.OutputFeedbackState`, `outputFeedbackH2Submodule`,
  `outputFeedbackDomain`, `outputFeedbackH2Equiv`
* `Papers.arxiv_2309_00093.outputFeedbackPlantEllipticL2`, `outputFeedbackEstEllipticL2`,
  `outputFeedback_elliptic_recovery`, `outputFeedbackOp`
* `Papers.arxiv_2309_00093.outputFeedbackCoordEquiv`, `outputFeedbackCoordEquivH2`,
  `outputFeedbackTargetH2Submodule`, `outputFeedbackTargetDomain`

## Source correspondence

* `autosam.tex` (`arXiv:2309.00093v1`):
  Section 4 (`\label{section4}`, plant `\eqref{1}`--`\eqref{4}`, observer `\eqref{equation56}`, and
  estimated-state boundary feedback `\eqref{cs}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval NNReal Topology

namespace Papers.arxiv_2309_00093

/-! ### 1. Product state space, closed-loop domain, elliptic recovery, and `outputFeedbackOp` -/

/-- The real Hilbert product state space $L^2(0, 1) \times L^2(0, 1)$ equipped with the Euclidean
$\ell^2$-product norm and inner product, modeling the combined plant-observer parabolic state
$(w, \hat{w})$. -/
abbrev OutputFeedbackState : Type := WithLp 2 (L2Unit × L2Unit)

private lemma value_backsteppingEquivH2_of (c₂ : ℝ) (u : H2Unit) :
    TauCeti.Wkp.value 2 (backsteppingEquivH2 c₂ u) =
      backsteppingEquivL2 c₂ (TauCeti.Wkp.value 2 u) := by
  rw [backsteppingEquivH2_apply, ← TauCeti.Wkp.valueL_apply 2, map_sub,
    TauCeti.Wkp.valueL_apply 2, TauCeti.Wkp.valueL_apply 2, value_lowerVolterraH2CLM,
    backsteppingEquivL2_apply, volterraKaCLM_def]

private lemma value_observerBacksteppingEquivH2_of (o₂ : ℝ) (u : H2Unit) :
    TauCeti.Wkp.value 2 (observerBacksteppingEquivH2 o₂ u) =
      observerBacksteppingEquivL2 o₂ (TauCeti.Wkp.value 2 u) := by
  rw [observerBacksteppingEquivH2_apply, ← TauCeti.Wkp.valueL_apply 2, map_sub,
    TauCeti.Wkp.valueL_apply 2, TauCeti.Wkp.valueL_apply 2, value_upperVolterraH2CLM,
    observerBacksteppingEquivL2_apply, ← volterraKbCLM_def o₂]

private lemma evalH1_at_one_observerBacksteppingEquivH2_of (o₂ : ℝ) (uTilde : H2Unit) :
    evalH1 (toH1 (observerBacksteppingEquivH2 o₂ uTilde)) 1 (right_mem_Icc.2 zero_le_one) =
      evalH1 (toH1 uTilde) 1 (right_mem_Icc.2 zero_le_one) := by
  have hto : toH1 (observerBacksteppingEquivH2 o₂ uTilde) =
      observerBacksteppingEquivH1 o₂ (toH1 uTilde) := by
    apply TauCeti.W1p.ext_value
    rw [← valH1_def, valH1_toH1, value_observerBacksteppingEquivH2_of,
      observerBacksteppingEquivH1_apply, ← TauCeti.W1p.valueL_apply, map_sub,
      TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply, value_upperVolterraH1CLM,
      observerBacksteppingEquivL2_apply, ← valH1_def, valH1_toH1, volterraKbCLM_def]
  rw [hto, evalH1_def, repH1_def, observerBacksteppingEquivH1_apply, map_sub,
    ContinuousMap.sub_apply, intervalRepresentativeL_upperVolterraH1CLM_one, sub_zero,
    ← repH1_def, ← evalH1_def]

private def outputFeedbackTraceDiffL (c₂ o₂ : ℝ) :
    (H2Unit × H2Unit) →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) :=
  let fstH2 : H2Unit × H2Unit →L[ℝ] H2Unit := ContinuousLinearMap.fst ℝ H2Unit H2Unit
  let sndH2 : H2Unit × H2Unit →L[ℝ] H2Unit := ContinuousLinearMap.snd ℝ H2Unit H2Unit
  let ev1 : H2Unit →L[ℝ] ℝ := (evalH1CLM 1 (right_mem_Icc.2 zero_le_one)).comp toH1L
  let uLaw : H2Unit × H2Unit →L[ℝ] ℝ := ((ctrlFeedbackFunctional c₂).comp toH1L).comp sndH2
  let err1 : H2Unit × H2Unit →L[ℝ] ℝ := ev1.comp fstH2 - ev1.comp sndH2
  let t1 : H2Unit × H2Unit →L[ℝ] ℝ × ℝ :=
    neumannTraceL.comp fstH2 - (0 : H2Unit × H2Unit →L[ℝ] ℝ).prod uLaw
  let t2 : H2Unit × H2Unit →L[ℝ] ℝ × ℝ :=
    neumannTraceL.comp sndH2 -
      (0 : H2Unit × H2Unit →L[ℝ] ℝ).prod (uLaw + (obs2BdryGain o₂) • err1)
  t1.prod t2

private lemma outputFeedbackTraceDiffL_apply (c₂ o₂ : ℝ) (p : H2Unit × H2Unit) :
    outputFeedbackTraceDiffL c₂ o₂ p =
      (((neumannTraceL p.1).1,
        (neumannTraceL p.1).2 - ctrlFeedbackFunctional c₂ (toH1 p.2)),
       ((neumannTraceL p.2).1,
        (neumannTraceL p.2).2 -
          (ctrlFeedbackFunctional c₂ (toH1 p.2) +
            obs2BdryGain o₂ *
              (evalH1 (toH1 p.1) 1 (right_mem_Icc.2 zero_le_one) -
                evalH1 (toH1 p.2) 1 (right_mem_Icc.2 zero_le_one))))) := by
  dsimp only [outputFeedbackTraceDiffL]
  ext
  · simp only [ContinuousLinearMap.prod_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', zero_apply, Prod.fst_sub, sub_zero]
  · simp only [ContinuousLinearMap.prod_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.snd_sub]
    rw [toH1L_apply]
  · simp only [ContinuousLinearMap.prod_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', zero_apply, Prod.fst_sub, sub_zero]
  · simp only [ContinuousLinearMap.prod_apply, sub_apply, add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Prod.snd_sub, evalH1CLM_apply]
    rw [toH1L_apply, toH1L_apply]

/-- Closed subspace of $H^2(0, 1) \times H^2(0, 1)$ enforcing the plant and two-measurement
observer boundary conditions with estimated-state feedback:
$w'(0) = 0$, $w'(1) = \int_0^1 k_x^a(c_2; 1, y)\,\hat{w}(y)\,dy + k^a(c_2; 1, 1)\,\hat{w}(1)$,
$\hat{w}'(0) = 0$, and $\hat{w}'(1) = w'(1) + \eta_3 (w(1) - \hat{w}(1))$. -/
def outputFeedbackH2Submodule (c₂ o₂ : ℝ) : Submodule ℝ (H2Unit × H2Unit) :=
  LinearMap.ker (outputFeedbackTraceDiffL c₂ o₂).toLinearMap

theorem mem_outputFeedbackH2Submodule_iff (c₂ o₂ : ℝ) (p : H2Unit × H2Unit) :
    p ∈ outputFeedbackH2Submodule c₂ o₂ ↔
      (neumannTraceL p.1).1 = 0 ∧
      (neumannTraceL p.1).2 = ctrlFeedbackFunctional c₂ (toH1 p.2) ∧
      (neumannTraceL p.2).1 = 0 ∧
      (neumannTraceL p.2).2 =
        ctrlFeedbackFunctional c₂ (toH1 p.2) +
          obs2BdryGain o₂ *
            (evalH1 (toH1 p.1) 1 (right_mem_Icc.2 zero_le_one) -
              evalH1 (toH1 p.2) 1 (right_mem_Icc.2 zero_le_one)) := by
  rw [outputFeedbackH2Submodule, LinearMap.mem_ker]
  change outputFeedbackTraceDiffL c₂ o₂ p = ((0, 0), (0, 0)) ↔ _
  rw [outputFeedbackTraceDiffL_apply, Prod.ext_iff, Prod.ext_iff, Prod.ext_iff]
  dsimp only
  rw [sub_eq_zero, sub_eq_zero]
  tauto

theorem isClosed_outputFeedbackH2Submodule (c₂ o₂ : ℝ) :
    IsClosed (outputFeedbackH2Submodule c₂ o₂ : Set (H2Unit × H2Unit)) := by
  change IsClosed {p : H2Unit × H2Unit | outputFeedbackTraceDiffL c₂ o₂ p = ((0, 0), (0, 0))}
  exact isClosed_eq (outputFeedbackTraceDiffL c₂ o₂).continuous continuous_const

/-- Continuous linear value embedding $H^2(0, 1) \times H^2(0, 1) \to \mathrm{OutputFeedbackState}$
mapping $(u, \hat{u})$ to $(u, \hat{u})$ in $L^2(0, 1) \times L^2(0, 1)$. -/
def valH2ProdCLM : (H2Unit × H2Unit) →L[ℝ] OutputFeedbackState :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ L2Unit L2Unit).symm.toContinuousLinearMap.comp
    (((TauCeti.Wkp.valueL (mu := volume) (Omega := unitIntervalOpen) (p := 2) 2).comp
      (ContinuousLinearMap.fst ℝ H2Unit H2Unit)).prod
    ((TauCeti.Wkp.valueL (mu := volume) (Omega := unitIntervalOpen) (p := 2) 2).comp
      (ContinuousLinearMap.snd ℝ H2Unit H2Unit)))

theorem valH2ProdCLM_apply (p : H2Unit × H2Unit) :
    valH2ProdCLM p = WithLp.toLp 2 (TauCeti.Wkp.value 2 p.1, TauCeti.Wkp.value 2 p.2) := by
  dsimp only [valH2ProdCLM]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply,
    TauCeti.Wkp.valueL_apply, TauCeti.Wkp.valueL_apply]

theorem valH2ProdCLM_apply_fst (p : H2Unit × H2Unit) :
    (valH2ProdCLM p).fst = TauCeti.Wkp.value 2 p.1 := by
  rw [valH2ProdCLM_apply, WithLp.toLp_fst]

theorem valH2ProdCLM_apply_snd (p : H2Unit × H2Unit) :
    (valH2ProdCLM p).snd = TauCeti.Wkp.value 2 p.2 := by
  rw [valH2ProdCLM_apply, WithLp.toLp_snd]

theorem valH2ProdCLM_injective : Function.Injective valH2ProdCLM := fun p q h => by
  have h1 : (valH2ProdCLM p).fst = (valH2ProdCLM q).fst := congrArg WithLp.fst h
  have h2 : (valH2ProdCLM p).snd = (valH2ProdCLM q).snd := congrArg WithLp.snd h
  rw [valH2ProdCLM_apply_fst, valH2ProdCLM_apply_fst] at h1
  rw [valH2ProdCLM_apply_snd, valH2ProdCLM_apply_snd] at h2
  exact Prod.ext (TauCeti.Wkp.ext 2 h1) (TauCeti.Wkp.ext 2 h2)

/-- Closed-loop output-feedback operator domain in `OutputFeedbackState`. -/
def outputFeedbackDomain (c₂ o₂ : ℝ) : Submodule ℝ OutputFeedbackState :=
  LinearMap.range (valH2ProdCLM.toLinearMap.comp (outputFeedbackH2Submodule c₂ o₂).subtype)

theorem mem_outputFeedbackDomain_iff_exists (c₂ o₂ : ℝ) (z : OutputFeedbackState) :
    z ∈ outputFeedbackDomain c₂ o₂ ↔
      ∃ (u uHat : H2Unit),
        (neumannTraceL u).1 = 0 ∧
        (neumannTraceL u).2 = ctrlFeedbackFunctional c₂ (toH1 uHat) ∧
        (neumannTraceL uHat).1 = 0 ∧
        (neumannTraceL uHat).2 =
          ctrlFeedbackFunctional c₂ (toH1 uHat) +
            obs2BdryGain o₂ *
              (evalH1 (toH1 u) 1 (right_mem_Icc.2 zero_le_one) -
                evalH1 (toH1 uHat) 1 (right_mem_Icc.2 zero_le_one)) ∧
        TauCeti.Wkp.value 2 u = z.fst ∧
        TauCeti.Wkp.value 2 uHat = z.snd := by
  constructor
  · rintro ⟨⟨⟨u, uHat⟩, hp⟩, hz⟩
    obtain ⟨h1, h2, h3, h4⟩ := (mem_outputFeedbackH2Submodule_iff c₂ o₂ (u, uHat)).mp hp
    change valH2ProdCLM (u, uHat) = z at hz
    refine ⟨u, uHat, h1, h2, h3, h4, ?_, ?_⟩
    · rw [← hz, valH2ProdCLM_apply_fst]
    · rw [← hz, valH2ProdCLM_apply_snd]
  · rintro ⟨u, uHat, h1, h2, h3, h4, hv1, hv2⟩
    refine ⟨⟨(u, uHat), (mem_outputFeedbackH2Submodule_iff c₂ o₂ (u, uHat)).mpr ⟨h1, h2, h3, h4⟩⟩,
      ?_⟩
    change valH2ProdCLM (u, uHat) = z
    apply WithLp.ofLp_injective
    refine Prod.ext ?_ ?_
    · rw [WithLp.ofLp_fst, valH2ProdCLM_apply_fst, hv1, WithLp.ofLp_fst]
    · rw [WithLp.ofLp_snd, valH2ProdCLM_apply_snd, hv2, WithLp.ofLp_snd]

private theorem valH2ProdCLM_comp_subtype_injective {S : Submodule ℝ (H2Unit × H2Unit)} :
    Function.Injective (valH2ProdCLM.toLinearMap.comp S.subtype) := fun _ _ h =>
  Subtype.ext (valH2ProdCLM_injective h)

/-- Canonical linear equivalence between `outputFeedbackH2Submodule c₂ o₂` and
`outputFeedbackDomain c₂ o₂`. -/
def outputFeedbackH2Equiv (c₂ o₂ : ℝ) :
    outputFeedbackH2Submodule c₂ o₂ ≃ₗ[ℝ] outputFeedbackDomain c₂ o₂ :=
  LinearEquiv.ofInjective _ valH2ProdCLM_comp_subtype_injective

theorem coe_outputFeedbackH2Equiv_apply (c₂ o₂ : ℝ) (p : outputFeedbackH2Submodule c₂ o₂) :
    (outputFeedbackH2Equiv c₂ o₂ p : OutputFeedbackState) = valH2ProdCLM (p : H2Unit × H2Unit) := by
  rfl

theorem valH2ProdCLM_coe_outputFeedbackH2Equiv_symm (c₂ o₂ : ℝ)
    (z : outputFeedbackDomain c₂ o₂) :
    valH2ProdCLM ((outputFeedbackH2Equiv c₂ o₂).symm z : H2Unit × H2Unit) =
      (z : OutputFeedbackState) :=
  congrArg Subtype.val ((outputFeedbackH2Equiv c₂ o₂).apply_symm_apply z)

/-- Plant elliptic state recovery map $w \mapsto v = \beta (\gamma I - \Delta)^{-1} w$ in $L^2$. -/
def outputFeedbackPlantEllipticL2 (β γ : ℝ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    L2Unit →L[ℝ] L2Unit :=
  β • ellipticOpInv γ hγ

@[simp]
theorem outputFeedbackPlantEllipticL2_apply (β γ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) (w : L2Unit) :
    outputFeedbackPlantEllipticL2 β γ hγ w = β • ellipticOpInv γ hγ w := by
  rfl

theorem outputFeedbackPlantEllipticL2_mem_neumannDomain (β γ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) (w : L2Unit) :
    outputFeedbackPlantEllipticL2 β γ hγ w ∈ neumannDomain :=
  neumannDomain.smul_mem β (ellipticOpInv_mem_neumannDomain γ hγ w)

/-- Observer elliptic estimation-error recovery map
$(w, \hat{w}) \mapsto e^v = \beta E_{\mathrm{obs2}}(\gamma, o_2)^{-1}(w - \hat{w})$. -/
def outputFeedbackErrEllipticL2 (β γ o₂ : ℝ)
    (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    OutputFeedbackState →L[ℝ] L2Unit :=
  (β • obs2EllipticOpInv γ o₂ ho₂γ).comp
    (WithLp.fstL 2 ℝ L2Unit L2Unit - WithLp.sndL 2 ℝ L2Unit L2Unit)

@[simp]
theorem outputFeedbackErrEllipticL2_apply (β γ o₂ : ℝ)
    (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2) (z : OutputFeedbackState) :
    outputFeedbackErrEllipticL2 β γ o₂ ho₂γ z =
      β • obs2EllipticOpInv γ o₂ ho₂γ (z.fst - z.snd) := by
  rfl

theorem outputFeedbackErrEllipticL2_mem_obs2ErrDomain (β γ o₂ : ℝ)
    (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2) (z : OutputFeedbackState) :
    outputFeedbackErrEllipticL2 β γ o₂ ho₂γ z ∈ obs2ErrDomain o₂ :=
  (obs2ErrDomain o₂).smul_mem β (obs2EllipticOpInv_mem_domain γ o₂ ho₂γ (z.fst - z.snd))

/-- Observer estimated elliptic state recovery map
$(w, \hat{w}) \mapsto \hat{v} = v - e^v \in L^2(0, 1)$. -/
def outputFeedbackEstEllipticL2 (β γ o₂ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    OutputFeedbackState →L[ℝ] L2Unit :=
  (outputFeedbackPlantEllipticL2 β γ hγ).comp (WithLp.fstL 2 ℝ L2Unit L2Unit) -
    outputFeedbackErrEllipticL2 β γ o₂ ho₂γ

@[simp]
theorem outputFeedbackEstEllipticL2_apply (β γ o₂ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2) (z : OutputFeedbackState) :
    outputFeedbackEstEllipticL2 β γ o₂ hγ ho₂γ z =
      β • ellipticOpInv γ hγ z.fst - β • obs2EllipticOpInv γ o₂ ho₂γ (z.fst - z.snd) := by
  rfl

/-- Exact elliptic PDE and boundary verification for the plant elliptic state $v$ and observer
estimated elliptic state $\hat{v}$ recovered from any $(w, \hat{w}) \in L^2(0, 1)^2$. -/
theorem outputFeedback_elliptic_recovery (β γ o₂ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2) (z : OutputFeedbackState) :
    let v : L2Unit := outputFeedbackPlantEllipticL2 β γ hγ z.fst
    let ev : L2Unit := outputFeedbackErrEllipticL2 β γ o₂ ho₂γ z
    let vHat : L2Unit := outputFeedbackEstEllipticL2 β γ o₂ hγ ho₂γ z
    let vH2 : H2Unit :=
      (neumannH2Equiv.symm ⟨v, outputFeedbackPlantEllipticL2_mem_neumannDomain β γ hγ z.fst⟩ :
        H2Unit)
    let evH2 : H2Unit :=
      ((obs2RobinH2Equiv o₂).symm
        ⟨ev, outputFeedbackErrEllipticL2_mem_obs2ErrDomain β γ o₂ ho₂γ z⟩ : H2Unit)
    let vHatH2 : H2Unit := vH2 - evH2
    TauCeti.Wkp.value 2 vH2 = v ∧
    TauCeti.Wkp.value 2 vHatH2 = vHat ∧
    secondDerivL vH2 - γ • v + β • z.fst = 0 ∧
    neumannTraceL vH2 = (0, 0) ∧
    secondDerivL vHatH2 - γ • vHat + β • z.snd +
      (evalH1 (toH1 vH2) 1 (right_mem_Icc.2 zero_le_one) -
        evalH1 (toH1 vHatH2) 1 (right_mem_Icc.2 zero_le_one)) • obs2InjectionL2 o₂ = 0 ∧
    neumannTraceL vHatH2 =
      (0, obs2BdryGain o₂ *
        (evalH1 (toH1 vH2) 1 (right_mem_Icc.2 zero_le_one) -
          evalH1 (toH1 vHatH2) 1 (right_mem_Icc.2 zero_le_one))) := by
  intro v ev vHat vH2 evH2 vHatH2
  have hv_val : TauCeti.Wkp.value 2 vH2 = v :=
    value_coe_neumannH2Equiv_symm ⟨v, outputFeedbackPlantEllipticL2_mem_neumannDomain β γ hγ z.fst⟩
  have hev_val : TauCeti.Wkp.value 2 evH2 = ev :=
    value_coe_obs2RobinH2Equiv_symm o₂
      ⟨ev, outputFeedbackErrEllipticL2_mem_obs2ErrDomain β γ o₂ ho₂γ z⟩
  have hvHat_val : TauCeti.Wkp.value 2 vHatH2 = vHat := by
    dsimp only [vHatH2, vHat]
    rw [← TauCeti.Wkp.valueL_apply 2, map_sub, TauCeti.Wkp.valueL_apply 2,
      TauCeti.Wkp.valueL_apply 2, hv_val, hev_val]
    rfl
  have hell_v : secondDerivL vH2 - γ • v + β • z.fst = 0 := by
    have heq := ellipticOp_comp_ellipticOpInv γ hγ z.fst
    rw [ellipticOp_apply] at heq
    have hs := congrArg (fun u : L2Unit => β • u) heq
    rw [smul_sub, smul_comm β γ _] at hs
    have hlap : β • laplacianNeumann ⟨ellipticOpInv γ hγ z.fst,
        by rw [laplacianNeumann_domain]; exact ellipticOpInv_mem_neumannDomain γ hγ z.fst⟩ =
        secondDerivL vH2 := by
      have hv_coe :
          (⟨v, outputFeedbackPlantEllipticL2_mem_neumannDomain β γ hγ z.fst⟩ : neumannDomain) =
            β • ⟨ellipticOpInv γ hγ z.fst, ellipticOpInv_mem_neumannDomain γ hγ z.fst⟩ := rfl
      have hsymm : neumannH2Equiv.symm
          ⟨v, outputFeedbackPlantEllipticL2_mem_neumannDomain β γ hγ z.fst⟩ =
          β • neumannH2Equiv.symm
            ⟨ellipticOpInv γ hγ z.fst, ellipticOpInv_mem_neumannDomain γ hγ z.fst⟩ := by
        rw [hv_coe, map_smul]
      have hval_symm : (vH2 : H2Unit) =
          β • (neumannH2Equiv.symm
            ⟨ellipticOpInv γ hγ z.fst, ellipticOpInv_mem_neumannDomain γ hγ z.fst⟩ : H2Unit) :=
        congrArg Subtype.val hsymm
      rw [hval_symm, map_smul, laplacianNeumann_apply]
    rw [hlap] at hs
    change γ • v - secondDerivL vH2 = β • z.fst at hs
    rw [← hs]
    abel
  have htr_v : neumannTraceL vH2 = (0, 0) :=
    (mem_neumannH2Submodule_iff vH2).mp
      (neumannH2Equiv.symm ⟨v, outputFeedbackPlantEllipticL2_mem_neumannDomain β γ hγ z.fst⟩).2
  have hell_ev : secondDerivL evH2 - γ • ev + β • (z.fst - z.snd) -
      evalH1 (toH1 evH2) 1 (right_mem_Icc.2 zero_le_one) • obs2InjectionL2 o₂ = 0 := by
    let u₀ : L2Unit := obs2EllipticOpInv γ o₂ ho₂γ (z.fst - z.snd)
    have hu₀_mem : u₀ ∈ obs2ErrDomain o₂ := obs2EllipticOpInv_mem_domain γ o₂ ho₂γ (z.fst - z.snd)
    have heq := obs2EllipticOp_comp_obs2EllipticOpInv γ o₂ ho₂γ (z.fst - z.snd) hu₀_mem
    rw [obs2EllipticOp_apply] at heq
    dsimp only at heq
    have hs := congrArg (fun u : L2Unit => β • u) heq
    rw [smul_add, smul_sub, smul_comm β γ _] at hs
    have hsymm : (obs2RobinH2Equiv o₂).symm
        ⟨ev, outputFeedbackErrEllipticL2_mem_obs2ErrDomain β γ o₂ ho₂γ z⟩ =
        β • (obs2RobinH2Equiv o₂).symm ⟨u₀, hu₀_mem⟩ := by
      have hv_coe :
          (⟨ev, outputFeedbackErrEllipticL2_mem_obs2ErrDomain β γ o₂ ho₂γ z⟩ : obs2ErrDomain o₂) =
            β • ⟨u₀, hu₀_mem⟩ := rfl
      rw [hv_coe, map_smul]
    have hval_ev : evH2 = β • ((obs2RobinH2Equiv o₂).symm ⟨u₀, hu₀_mem⟩ : H2Unit) :=
      congrArg Subtype.val hsymm
    have hlap : β • secondDerivL ((obs2RobinH2Equiv o₂).symm ⟨u₀, hu₀_mem⟩ : H2Unit) =
        secondDerivL evH2 := by
      rw [hval_ev, map_smul]
    have heval_smul : β • (evalH1 (toH1 ((obs2RobinH2Equiv o₂).symm ⟨u₀, hu₀_mem⟩ : H2Unit)) 1
        (right_mem_Icc.2 zero_le_one) • obs2InjectionL2 o₂) =
        evalH1 (toH1 evH2) 1 (right_mem_Icc.2 zero_le_one) • obs2InjectionL2 o₂ := by
      rw [smul_smul, hval_ev, toH1_map_smul, evalH1_smul]
    change γ • (β • u₀) - β • secondDerivL ((obs2RobinH2Equiv o₂).symm ⟨u₀, hu₀_mem⟩ : H2Unit) +
        β • (evalH1 (toH1 ((obs2RobinH2Equiv o₂).symm ⟨u₀, hu₀_mem⟩ : H2Unit)) 1
          (right_mem_Icc.2 zero_le_one) • obs2InjectionL2 o₂) = β • (z.fst - z.snd) at hs
    rw [hlap, heval_smul] at hs
    change γ • ev - secondDerivL evH2 +
        evalH1 (toH1 evH2) 1 (right_mem_Icc.2 zero_le_one) • obs2InjectionL2 o₂ =
      β • (z.fst - z.snd) at hs
    rw [← hs]
    abel
  have htr_ev : neumannTraceL evH2 =
      (0, -obs2BdryGain o₂ * evalH1 (toH1 evH2) 1 (right_mem_Icc.2 zero_le_one)) := by
    have hm := (mem_obs2RobinH2Submodule_iff o₂ evH2).mp
      ((obs2RobinH2Equiv o₂).symm
        ⟨ev, outputFeedbackErrEllipticL2_mem_obs2ErrDomain β γ o₂ ho₂γ z⟩).2
    exact Prod.ext hm.1 hm.2
  have heval_diff : evalH1 (toH1 vH2) 1 (right_mem_Icc.2 zero_le_one) -
      evalH1 (toH1 vHatH2) 1 (right_mem_Icc.2 zero_le_one) =
      evalH1 (toH1 evH2) 1 (right_mem_Icc.2 zero_le_one) := by
    dsimp only [vHatH2]
    have hsub : toH1 (vH2 - evH2) = toH1 vH2 - toH1 evH2 := by
      rw [← toH1L_apply, map_sub, toH1L_apply, toH1L_apply]
    have hev_sub : evalH1 (toH1 vH2 - toH1 evH2) 1 (right_mem_Icc.2 zero_le_one) =
        evalH1 (toH1 vH2) 1 (right_mem_Icc.2 zero_le_one) -
          evalH1 (toH1 evH2) 1 (right_mem_Icc.2 zero_le_one) :=
      (evalH1CLM 1 (right_mem_Icc.2 zero_le_one)).map_sub _ _
    rw [hsub, hev_sub]
    ring
  have hell_vHat : secondDerivL vHatH2 - γ • vHat + β • z.snd +
      (evalH1 (toH1 vH2) 1 (right_mem_Icc.2 zero_le_one) -
        evalH1 (toH1 vHatH2) 1 (right_mem_Icc.2 zero_le_one)) • obs2InjectionL2 o₂ = 0 := by
    rw [heval_diff]
    have hdd : secondDerivL vHatH2 = secondDerivL vH2 - secondDerivL evH2 := map_sub _ _ _
    have hvHat_eq : vHat = v - ev := rfl
    rw [hdd, hvHat_eq, smul_sub]
    have hsub_eq := congrArg₂ (· - ·) hell_v hell_ev
    rw [sub_zero, smul_sub] at hsub_eq
    rw [← hsub_eq]
    abel
  have htr_vHat : neumannTraceL vHatH2 =
      (0, obs2BdryGain o₂ *
        (evalH1 (toH1 vH2) 1 (right_mem_Icc.2 zero_le_one) -
          evalH1 (toH1 vHatH2) 1 (right_mem_Icc.2 zero_le_one))) := by
    rw [heval_diff]
    have htr_sub : neumannTraceL vHatH2 = neumannTraceL vH2 - neumannTraceL evH2 := map_sub _ _ _
    rw [htr_sub, htr_v, htr_ev]
    refine Prod.ext ?_ ?_
    · change (0 : ℝ) - 0 = 0; ring
    · change (0 : ℝ) - (-obs2BdryGain o₂ * evalH1 (toH1 evH2) 1 (right_mem_Icc.2 zero_le_one)) = _
      ring
  exact ⟨hv_val, hvHat_val, hell_v, htr_v, hell_vHat, htr_vHat⟩

/-- Closed-loop output-feedback generator on `outputFeedbackDomain c₂ o₂`, coupling the plant
parabolic-elliptic dynamics with the two-measurement observer under estimated-state boundary
control. -/
def outputFeedbackOp (ρ α β γ c₂ o₂ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    OutputFeedbackState →ₗ.[ℝ] OutputFeedbackState where
  domain := outputFeedbackDomain c₂ o₂
  toFun :=
    let H2Map : outputFeedbackDomain c₂ o₂ →ₗ[ℝ] H2Unit × H2Unit :=
      (outputFeedbackH2Submodule c₂ o₂).subtype.comp (outputFeedbackH2Equiv c₂ o₂).symm.toLinearMap
    let fstH2 : outputFeedbackDomain c₂ o₂ →ₗ[ℝ] H2Unit :=
      (LinearMap.fst ℝ H2Unit H2Unit).comp H2Map
    let sndH2 : outputFeedbackDomain c₂ o₂ →ₗ[ℝ] H2Unit :=
      (LinearMap.snd ℝ H2Unit H2Unit).comp H2Map
    let S : outputFeedbackDomain c₂ o₂ →ₗ[ℝ] OutputFeedbackState :=
      (outputFeedbackDomain c₂ o₂).subtype
    let fstL2 : outputFeedbackDomain c₂ o₂ →ₗ[ℝ] L2Unit :=
      (WithLp.fstL 2 ℝ L2Unit L2Unit).toLinearMap.comp S
    let sndL2 : outputFeedbackDomain c₂ o₂ →ₗ[ℝ] L2Unit :=
      (WithLp.sndL 2 ℝ L2Unit L2Unit).toLinearMap.comp S
    let vMap : outputFeedbackDomain c₂ o₂ →ₗ[ℝ] L2Unit :=
      (outputFeedbackPlantEllipticL2 β γ hγ).toLinearMap.comp fstL2
    let vHatMap : outputFeedbackDomain c₂ o₂ →ₗ[ℝ] L2Unit :=
      (outputFeedbackEstEllipticL2 β γ o₂ hγ ho₂γ).toLinearMap.comp S
    let ev1 : H2Unit →ₗ[ℝ] ℝ :=
      ((evalH1CLM 1 (right_mem_Icc.2 zero_le_one)).comp toH1L).toLinearMap
    let injMap : outputFeedbackDomain c₂ o₂ →ₗ[ℝ] L2Unit :=
      (LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (obs2InjectionL2 o₂)).comp
        (ev1.comp fstH2 - ev1.comp sndH2)
    let op1 : outputFeedbackDomain c₂ o₂ →ₗ[ℝ] L2Unit :=
      secondDerivL.toLinearMap.comp fstH2 - ρ • fstL2 + α • vMap
    let op2 : outputFeedbackDomain c₂ o₂ →ₗ[ℝ] L2Unit :=
      secondDerivL.toLinearMap.comp sndH2 - ρ • sndL2 + α • vHatMap + injMap
    (WithLp.linearEquiv 2 ℝ (L2Unit × L2Unit)).symm.toLinearMap.comp (op1.prod op2)

@[simp]
theorem outputFeedbackOp_domain (ρ α β γ c₂ o₂ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    (outputFeedbackOp ρ α β γ c₂ o₂ hγ ho₂γ).domain = outputFeedbackDomain c₂ o₂ := by
  rfl

theorem outputFeedbackOp_apply (ρ α β γ c₂ o₂ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (z : (outputFeedbackOp ρ α β γ c₂ o₂ hγ ho₂γ).domain) :
    let hz : (z : OutputFeedbackState) ∈ outputFeedbackDomain c₂ o₂ := by
      rw [← outputFeedbackOp_domain ρ α β γ c₂ o₂ hγ ho₂γ]; exact z.property
    let p : H2Unit × H2Unit := ((outputFeedbackH2Equiv c₂ o₂).symm ⟨z, hz⟩ : H2Unit × H2Unit)
    outputFeedbackOp ρ α β γ c₂ o₂ hγ ho₂γ z =
      WithLp.toLp 2
        (secondDerivL p.1 - ρ • (z : OutputFeedbackState).fst +
          α • outputFeedbackPlantEllipticL2 β γ hγ (z : OutputFeedbackState).fst,
         secondDerivL p.2 - ρ • (z : OutputFeedbackState).snd +
          α • outputFeedbackEstEllipticL2 β γ o₂ hγ ho₂γ (z : OutputFeedbackState) +
          (evalH1 (toH1 p.1) 1 (right_mem_Icc.2 zero_le_one) -
            evalH1 (toH1 p.2) 1 (right_mem_Icc.2 zero_le_one)) • obs2InjectionL2 o₂) := by
  intro hz p
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_
  · rw [WithLp.ofLp_fst, WithLp.toLp_fst]
    rfl
  · rw [WithLp.ofLp_snd, WithLp.toLp_snd]
    change secondDerivL p.2 - ρ • (z : OutputFeedbackState).snd +
        α • outputFeedbackEstEllipticL2 β γ o₂ hγ ho₂γ (z : OutputFeedbackState) +
        (evalH1CLM 1 (right_mem_Icc.2 zero_le_one) (toH1L p.1) -
          evalH1CLM 1 (right_mem_Icc.2 zero_le_one) (toH1L p.2)) • obs2InjectionL2 o₂ = _
    rw [toH1L_apply, toH1L_apply, evalH1CLM_apply, evalH1CLM_apply]

/-! ### 2. Backstepping coordinates $(\tilde{w}, \tilde{e})$ and target domain -/

/-- Continuous linear equivalence between physical plant-observer coordinates $(w, \hat{w})$ and
backstepped control-error coordinates
$(\tilde{w}, \tilde{e}) = ((I - K^a) w, (I - K^b)^{-1}(w - \hat{w}))$ on
`OutputFeedbackState`. -/
def outputFeedbackCoordEquiv (c₂ o₂ : ℝ) : OutputFeedbackState ≃L[ℝ] OutputFeedbackState :=
  let fstL : OutputFeedbackState →L[ℝ] L2Unit := WithLp.fstL 2 ℝ L2Unit L2Unit
  let sndL : OutputFeedbackState →L[ℝ] L2Unit := WithLp.sndL 2 ℝ L2Unit L2Unit
  let toLpL : (L2Unit × L2Unit) →L[ℝ] OutputFeedbackState :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ L2Unit L2Unit).symm.toContinuousLinearMap
  let fwd : OutputFeedbackState →L[ℝ] OutputFeedbackState :=
    toLpL.comp
      (((backsteppingEquivL2 c₂).toContinuousLinearMap.comp fstL).prod
        ((observerBacksteppingEquivL2 o₂).symm.toContinuousLinearMap.comp (fstL - sndL)))
  let inv : OutputFeedbackState →L[ℝ] OutputFeedbackState :=
    toLpL.comp
      (((backsteppingEquivL2 c₂).symm.toContinuousLinearMap.comp fstL).prod
        ((backsteppingEquivL2 c₂).symm.toContinuousLinearMap.comp fstL -
          (observerBacksteppingEquivL2 o₂).toContinuousLinearMap.comp sndL))
  { toLinearEquiv :=
      { toFun := fwd
        invFun := inv
        map_add' := fwd.map_add
        map_smul' := fwd.map_smul
        left_inv := fun z => by
          apply WithLp.ofLp_injective
          refine Prod.ext ?_ ?_
          · change (backsteppingEquivL2 c₂).symm (backsteppingEquivL2 c₂ z.fst) = z.fst
            exact (backsteppingEquivL2 c₂).symm_apply_apply z.fst
          · change (backsteppingEquivL2 c₂).symm (backsteppingEquivL2 c₂ z.fst) -
                observerBacksteppingEquivL2 o₂
                  ((observerBacksteppingEquivL2 o₂).symm (z.fst - z.snd)) = z.snd
            rw [(backsteppingEquivL2 c₂).symm_apply_apply,
              (observerBacksteppingEquivL2 o₂).apply_symm_apply]
            abel
        right_inv := fun z => by
          apply WithLp.ofLp_injective
          refine Prod.ext ?_ ?_
          · change backsteppingEquivL2 c₂ ((backsteppingEquivL2 c₂).symm z.fst) = z.fst
            exact (backsteppingEquivL2 c₂).apply_symm_apply z.fst
          · change (observerBacksteppingEquivL2 o₂).symm
                ((backsteppingEquivL2 c₂).symm z.fst -
                  ((backsteppingEquivL2 c₂).symm z.fst -
                    observerBacksteppingEquivL2 o₂ z.snd)) = z.snd
            rw [sub_sub_cancel, (observerBacksteppingEquivL2 o₂).symm_apply_apply] }
    continuous_toFun := fwd.continuous
    continuous_invFun := inv.continuous }

@[simp]
theorem outputFeedbackCoordEquiv_apply (c₂ o₂ : ℝ) (z : OutputFeedbackState) :
    outputFeedbackCoordEquiv c₂ o₂ z =
      WithLp.toLp 2
        (backsteppingEquivL2 c₂ z.fst,
          (observerBacksteppingEquivL2 o₂).symm (z.fst - z.snd)) := by
  rfl

@[simp]
theorem outputFeedbackCoordEquiv_symm_apply (c₂ o₂ : ℝ) (z : OutputFeedbackState) :
    (outputFeedbackCoordEquiv c₂ o₂).symm z =
      WithLp.toLp 2
        ((backsteppingEquivL2 c₂).symm z.fst,
          (backsteppingEquivL2 c₂).symm z.fst - observerBacksteppingEquivL2 o₂ z.snd) := by
  rfl

/-- The $H^2(0, 1) \times H^2(0, 1)$ counterpart of `outputFeedbackCoordEquiv`. -/
def outputFeedbackCoordEquivH2 (c₂ o₂ : ℝ) : (H2Unit × H2Unit) ≃L[ℝ] (H2Unit × H2Unit) :=
  let fstH2 : H2Unit × H2Unit →L[ℝ] H2Unit := ContinuousLinearMap.fst ℝ H2Unit H2Unit
  let sndH2 : H2Unit × H2Unit →L[ℝ] H2Unit := ContinuousLinearMap.snd ℝ H2Unit H2Unit
  let fwd : (H2Unit × H2Unit) →L[ℝ] (H2Unit × H2Unit) :=
    ((backsteppingEquivH2 c₂).toContinuousLinearMap.comp fstH2).prod
      ((observerBacksteppingEquivH2 o₂).symm.toContinuousLinearMap.comp (fstH2 - sndH2))
  let inv : (H2Unit × H2Unit) →L[ℝ] (H2Unit × H2Unit) :=
    ((backsteppingEquivH2 c₂).symm.toContinuousLinearMap.comp fstH2).prod
      ((backsteppingEquivH2 c₂).symm.toContinuousLinearMap.comp fstH2 -
        (observerBacksteppingEquivH2 o₂).toContinuousLinearMap.comp sndH2)
  { toLinearEquiv :=
      { toFun := fwd
        invFun := inv
        map_add' := fwd.map_add
        map_smul' := fwd.map_smul
        left_inv := fun p => by
          refine Prod.ext ?_ ?_
          · change (backsteppingEquivH2 c₂).symm (backsteppingEquivH2 c₂ p.1) = p.1
            exact (backsteppingEquivH2 c₂).symm_apply_apply p.1
          · change (backsteppingEquivH2 c₂).symm (backsteppingEquivH2 c₂ p.1) -
                observerBacksteppingEquivH2 o₂
                  ((observerBacksteppingEquivH2 o₂).symm (p.1 - p.2)) = p.2
            rw [(backsteppingEquivH2 c₂).symm_apply_apply,
              (observerBacksteppingEquivH2 o₂).apply_symm_apply]
            abel
        right_inv := fun p => by
          refine Prod.ext ?_ ?_
          · change backsteppingEquivH2 c₂ ((backsteppingEquivH2 c₂).symm p.1) = p.1
            exact (backsteppingEquivH2 c₂).apply_symm_apply p.1
          · change (observerBacksteppingEquivH2 o₂).symm
                ((backsteppingEquivH2 c₂).symm p.1 -
                  ((backsteppingEquivH2 c₂).symm p.1 -
                    observerBacksteppingEquivH2 o₂ p.2)) = p.2
            rw [sub_sub_cancel, (observerBacksteppingEquivH2 o₂).symm_apply_apply] }
    continuous_toFun := fwd.continuous
    continuous_invFun := inv.continuous }

theorem outputFeedbackCoordEquivH2_apply (c₂ o₂ : ℝ) (p : H2Unit × H2Unit) :
    outputFeedbackCoordEquivH2 c₂ o₂ p =
      (backsteppingEquivH2 c₂ p.1, (observerBacksteppingEquivH2 o₂).symm (p.1 - p.2)) := by
  rfl

theorem outputFeedbackCoordEquivH2_symm_apply (c₂ o₂ : ℝ) (p : H2Unit × H2Unit) :
    (outputFeedbackCoordEquivH2 c₂ o₂).symm p =
      ((backsteppingEquivH2 c₂).symm p.1,
        (backsteppingEquivH2 c₂).symm p.1 - observerBacksteppingEquivH2 o₂ p.2) := by
  rfl

theorem valH2ProdCLM_outputFeedbackCoordEquivH2 (c₂ o₂ : ℝ) (p : H2Unit × H2Unit) :
    valH2ProdCLM (outputFeedbackCoordEquivH2 c₂ o₂ p) =
      outputFeedbackCoordEquiv c₂ o₂ (valH2ProdCLM p) := by
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_
  · rw [WithLp.ofLp_fst, WithLp.ofLp_fst, valH2ProdCLM_apply_fst,
      outputFeedbackCoordEquiv_apply, WithLp.toLp_fst, valH2ProdCLM_apply_fst,
      outputFeedbackCoordEquivH2_apply]
    exact value_backsteppingEquivH2_of c₂ p.1
  · rw [WithLp.ofLp_snd, WithLp.ofLp_snd, valH2ProdCLM_apply_snd,
      outputFeedbackCoordEquiv_apply, WithLp.toLp_snd, valH2ProdCLM_apply_fst,
      valH2ProdCLM_apply_snd, outputFeedbackCoordEquivH2_apply]
    apply (observerBacksteppingEquivL2 o₂).injective
    rw [← value_observerBacksteppingEquivH2_of o₂,
      (observerBacksteppingEquivH2 o₂).apply_symm_apply,
      (observerBacksteppingEquivL2 o₂).apply_symm_apply,
      ← TauCeti.Wkp.valueL_apply 2, map_sub, TauCeti.Wkp.valueL_apply 2,
      TauCeti.Wkp.valueL_apply 2]

/-- Target right-boundary coupling functional $B_{\mathrm{target}}(\tilde{e}) =
-\mathrm{ctrlFeedbackFunctional}\;c_2\;((I - K^b) \tilde{e})$ on $H^2(0, 1)$, decomposed as an
$L^2$ functional plus a scalar multiple of $\tilde{e}(1)$. -/
def outputFeedbackTargetBdryL2Part (c₂ o₂ : ℝ) : L2Unit →L[ℝ] ℝ :=
  -((innerSL ℝ (kernelKaDerivXAtOneL2 c₂)).comp
    (observerBacksteppingEquivL2 o₂).toContinuousLinearMap)

theorem outputFeedbackTargetBdryL2Part_apply (c₂ o₂ : ℝ) (eTilde : L2Unit) :
    outputFeedbackTargetBdryL2Part c₂ o₂ eTilde =
      -⟪kernelKaDerivXAtOneL2 c₂, observerBacksteppingEquivL2 o₂ eTilde⟫_ℝ := by
  dsimp only [outputFeedbackTargetBdryL2Part]
  rw [neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, innerSL_apply_apply]

/-- Full right-boundary coupling functional
$\tilde{e} \mapsto -\mathrm{ctrlFeedbackFunctional}\;c_2\;(\mathrm{toH1}\;((I - K^b)\tilde{e}))$
on $H^2(0, 1)$. -/
def outputFeedbackTargetBdryH2 (c₂ o₂ : ℝ) : H2Unit →L[ℝ] ℝ :=
  -((ctrlFeedbackFunctional c₂).comp (toH1L.comp
    (observerBacksteppingEquivH2 o₂).toContinuousLinearMap))

theorem outputFeedbackTargetBdryH2_eq (c₂ o₂ : ℝ) (uETilde : H2Unit) :
    outputFeedbackTargetBdryH2 c₂ o₂ uETilde =
      outputFeedbackTargetBdryL2Part c₂ o₂ (TauCeti.Wkp.value 2 uETilde) -
        kernelKa c₂ 1 1 * evalH1 (toH1 uETilde) 1 (right_mem_Icc.2 zero_le_one) := by
  dsimp only [outputFeedbackTargetBdryH2]
  rw [neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, toH1L_apply,
    ctrlFeedbackFunctional_def, valH1_toH1, value_observerBacksteppingEquivH2_of,
    evalH1_at_one_observerBacksteppingEquivH2_of, outputFeedbackTargetBdryL2Part_apply]
  ring

private def outputFeedbackTargetTraceDiffL (c₂ o₂ : ℝ) :
    (H2Unit × H2Unit) →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) :=
  let fstH2 : H2Unit × H2Unit →L[ℝ] H2Unit := ContinuousLinearMap.fst ℝ H2Unit H2Unit
  let sndH2 : H2Unit × H2Unit →L[ℝ] H2Unit := ContinuousLinearMap.snd ℝ H2Unit H2Unit
  let t1 : H2Unit × H2Unit →L[ℝ] ℝ × ℝ :=
    neumannTraceL.comp fstH2 -
      (0 : H2Unit × H2Unit →L[ℝ] ℝ).prod ((outputFeedbackTargetBdryH2 c₂ o₂).comp sndH2)
  let t2 : H2Unit × H2Unit →L[ℝ] ℝ × ℝ := neumannTraceL.comp sndH2
  t1.prod t2

private lemma outputFeedbackTargetTraceDiffL_apply (c₂ o₂ : ℝ) (p : H2Unit × H2Unit) :
    outputFeedbackTargetTraceDiffL c₂ o₂ p =
      (((neumannTraceL p.1).1,
        (neumannTraceL p.1).2 - outputFeedbackTargetBdryH2 c₂ o₂ p.2),
       neumannTraceL p.2) := by
  dsimp only [outputFeedbackTargetTraceDiffL]
  ext <;> simp

/-- Closed subspace of $H^2(0, 1) \times H^2(0, 1)$ for the backstepped target coordinates
$(\tilde{w}, \tilde{e})$: $\tilde{w}'(0) = 0$,
$\tilde{w}'(1) = -\mathrm{ctrlFeedbackFunctional}\;c_2\;((I - K^b) \tilde{e})$, and
$\tilde{e}'(0) = \tilde{e}'(1) = 0$. -/
def outputFeedbackTargetH2Submodule (c₂ o₂ : ℝ) : Submodule ℝ (H2Unit × H2Unit) :=
  LinearMap.ker (outputFeedbackTargetTraceDiffL c₂ o₂).toLinearMap

theorem mem_outputFeedbackTargetH2Submodule_iff (c₂ o₂ : ℝ) (p : H2Unit × H2Unit) :
    p ∈ outputFeedbackTargetH2Submodule c₂ o₂ ↔
      (neumannTraceL p.1).1 = 0 ∧
      (neumannTraceL p.1).2 = outputFeedbackTargetBdryH2 c₂ o₂ p.2 ∧
      neumannTraceL p.2 = (0, 0) := by
  rw [outputFeedbackTargetH2Submodule, LinearMap.mem_ker]
  change outputFeedbackTargetTraceDiffL c₂ o₂ p = ((0, 0), (0, 0)) ↔ _
  rw [outputFeedbackTargetTraceDiffL_apply, Prod.ext_iff, Prod.ext_iff]
  dsimp only
  rw [sub_eq_zero]
  tauto

/-- Target operator domain in `OutputFeedbackState`. -/
def outputFeedbackTargetDomain (c₂ o₂ : ℝ) : Submodule ℝ OutputFeedbackState :=
  LinearMap.range (valH2ProdCLM.toLinearMap.comp (outputFeedbackTargetH2Submodule c₂ o₂).subtype)

theorem mem_outputFeedbackTargetDomain_iff_exists (c₂ o₂ : ℝ) (z : OutputFeedbackState) :
    z ∈ outputFeedbackTargetDomain c₂ o₂ ↔
      ∃ (uTilde uETilde : H2Unit),
        (neumannTraceL uTilde).1 = 0 ∧
        (neumannTraceL uTilde).2 = outputFeedbackTargetBdryH2 c₂ o₂ uETilde ∧
        neumannTraceL uETilde = (0, 0) ∧
        TauCeti.Wkp.value 2 uTilde = z.fst ∧
        TauCeti.Wkp.value 2 uETilde = z.snd := by
  constructor
  · rintro ⟨⟨⟨uTilde, uETilde⟩, hp⟩, hz⟩
    obtain ⟨h1, h2, h3⟩ := (mem_outputFeedbackTargetH2Submodule_iff c₂ o₂ (uTilde, uETilde)).mp hp
    change valH2ProdCLM (uTilde, uETilde) = z at hz
    refine ⟨uTilde, uETilde, h1, h2, h3, ?_, ?_⟩
    · rw [← hz, valH2ProdCLM_apply_fst]
    · rw [← hz, valH2ProdCLM_apply_snd]
  · rintro ⟨uTilde, uETilde, h1, h2, h3, hv1, hv2⟩
    refine ⟨⟨(uTilde, uETilde),
      (mem_outputFeedbackTargetH2Submodule_iff c₂ o₂ (uTilde, uETilde)).mpr ⟨h1, h2, h3⟩⟩, ?_⟩
    change valH2ProdCLM (uTilde, uETilde) = z
    apply WithLp.ofLp_injective
    refine Prod.ext ?_ ?_
    · rw [WithLp.ofLp_fst, valH2ProdCLM_apply_fst, hv1, WithLp.ofLp_fst]
    · rw [WithLp.ofLp_snd, valH2ProdCLM_apply_snd, hv2, WithLp.ofLp_snd]

/-- Canonical linear equivalence between `outputFeedbackTargetH2Submodule c₂ o₂` and
`outputFeedbackTargetDomain c₂ o₂`. -/
def outputFeedbackTargetH2Equiv (c₂ o₂ : ℝ) :
    outputFeedbackTargetH2Submodule c₂ o₂ ≃ₗ[ℝ] outputFeedbackTargetDomain c₂ o₂ :=
  LinearEquiv.ofInjective _ valH2ProdCLM_comp_subtype_injective

theorem coe_outputFeedbackTargetH2Equiv_apply (c₂ o₂ : ℝ)
    (p : outputFeedbackTargetH2Submodule c₂ o₂) :
    (outputFeedbackTargetH2Equiv c₂ o₂ p : OutputFeedbackState) =
      valH2ProdCLM (p : H2Unit × H2Unit) := by
  rfl

theorem valH2ProdCLM_coe_outputFeedbackTargetH2Equiv_symm (c₂ o₂ : ℝ)
    (z : outputFeedbackTargetDomain c₂ o₂) :
    valH2ProdCLM ((outputFeedbackTargetH2Equiv c₂ o₂).symm z : H2Unit × H2Unit) =
      (z : OutputFeedbackState) :=
  congrArg Subtype.val ((outputFeedbackTargetH2Equiv c₂ o₂).apply_symm_apply z)

/-- Exact $H^2(0, 1) \times H^2(0, 1)$ domain correspondence under `outputFeedbackCoordEquivH2`. -/
theorem outputFeedbackCoordEquivH2_mem_target_iff (c₂ o₂ : ℝ) (p : H2Unit × H2Unit) :
    outputFeedbackCoordEquivH2 c₂ o₂ p ∈ outputFeedbackTargetH2Submodule c₂ o₂ ↔
      p ∈ outputFeedbackH2Submodule c₂ o₂ := by
  rw [mem_outputFeedbackTargetH2Submodule_iff, mem_outputFeedbackH2Submodule_iff,
    outputFeedbackCoordEquivH2_apply]
  dsimp only
  set eTilde : H2Unit := (observerBacksteppingEquivH2 o₂).symm (p.1 - p.2)
  have he_eq : observerBacksteppingEquivH2 o₂ eTilde = p.1 - p.2 :=
    (observerBacksteppingEquivH2 o₂).apply_symm_apply (p.1 - p.2)
  have hbdry : outputFeedbackTargetBdryH2 c₂ o₂ eTilde =
      ctrlFeedbackFunctional c₂ (toH1 p.2) - ctrlFeedbackFunctional c₂ (toH1 p.1) := by
    dsimp only [outputFeedbackTargetBdryH2]
    rw [neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, he_eq, toH1L_apply]
    have hsub : toH1 (p.1 - p.2) = toH1 p.1 - toH1 p.2 := by
      rw [← toH1L_apply, map_sub, toH1L_apply, toH1L_apply]
    rw [hsub, map_sub]
    ring
  have htr_wTilde := neumannTraceL_backsteppingEquivH2 c₂ p.1
  have htr_e_mem : eTilde ∈ neumannH2Submodule ↔ p.1 - p.2 ∈ obs2RobinH2Submodule o₂ := by
    rw [← observerBacksteppingEquivH2_mem_obs2RobinH2Submodule_iff o₂ eTilde, he_eq]
  rw [← mem_neumannH2Submodule_iff, htr_e_mem, mem_obs2RobinH2Submodule_iff, htr_wTilde, hbdry]
  have htr_sub : neumannTraceL (p.1 - p.2) = neumannTraceL p.1 - neumannTraceL p.2 := map_sub _ _ _
  have hev_sub : evalH1 (toH1 (p.1 - p.2)) 1 (right_mem_Icc.2 zero_le_one) =
      evalH1 (toH1 p.1) 1 (right_mem_Icc.2 zero_le_one) -
        evalH1 (toH1 p.2) 1 (right_mem_Icc.2 zero_le_one) := by
    have hsub : toH1 (p.1 - p.2) = toH1 p.1 - toH1 p.2 := by
      rw [← toH1L_apply, map_sub, toH1L_apply, toH1L_apply]
    rw [hsub]
    exact (evalH1CLM 1 (right_mem_Icc.2 zero_le_one)).map_sub _ _
  rw [htr_sub, hev_sub]
  change (neumannTraceL p.1).1 = 0 ∧
      (neumannTraceL p.1).2 - ctrlFeedbackFunctional c₂ (toH1 p.1) =
        ctrlFeedbackFunctional c₂ (toH1 p.2) - ctrlFeedbackFunctional c₂ (toH1 p.1) ∧
      ((neumannTraceL p.1).1 - (neumannTraceL p.2).1 = 0 ∧
        (neumannTraceL p.1).2 - (neumannTraceL p.2).2 =
          -obs2BdryGain o₂ *
            (evalH1 (toH1 p.1) 1 (right_mem_Icc.2 zero_le_one) -
              evalH1 (toH1 p.2) 1 (right_mem_Icc.2 zero_le_one))) ↔ _
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, by linarith, by linarith, by linarith⟩

/-- Exact $L^2(0, 1) \times L^2(0, 1)$ domain correspondence under `outputFeedbackCoordEquiv`. -/
theorem outputFeedbackCoordEquiv_mem_targetDomain_iff (c₂ o₂ : ℝ) (z : OutputFeedbackState) :
    outputFeedbackCoordEquiv c₂ o₂ z ∈ outputFeedbackTargetDomain c₂ o₂ ↔
      z ∈ outputFeedbackDomain c₂ o₂ := by
  constructor
  · intro hz
    obtain ⟨uTilde, uETilde, h1, h2, h3, hv1, hv2⟩ :=
      (mem_outputFeedbackTargetDomain_iff_exists c₂ o₂ _).mp hz
    let p : H2Unit × H2Unit := (outputFeedbackCoordEquivH2 c₂ o₂).symm (uTilde, uETilde)
    have hp_mem : p ∈ outputFeedbackH2Submodule c₂ o₂ := by
      rw [← outputFeedbackCoordEquivH2_mem_target_iff]
      simp only [p, ContinuousLinearEquiv.apply_symm_apply]
      exact (mem_outputFeedbackTargetH2Submodule_iff c₂ o₂ _).mpr ⟨h1, h2, h3⟩
    have hp_val : valH2ProdCLM p = z := by
      apply (outputFeedbackCoordEquiv c₂ o₂).injective
      rw [← valH2ProdCLM_outputFeedbackCoordEquivH2]
      simp only [p, ContinuousLinearEquiv.apply_symm_apply]
      apply WithLp.ofLp_injective
      refine Prod.ext ?_ ?_
      · rw [WithLp.ofLp_fst, valH2ProdCLM_apply_fst, hv1, WithLp.ofLp_fst]
      · rw [WithLp.ofLp_snd, valH2ProdCLM_apply_snd, hv2, WithLp.ofLp_snd]
    obtain ⟨hb1, hb2, hb3, hb4⟩ := (mem_outputFeedbackH2Submodule_iff c₂ o₂ p).mp hp_mem
    refine (mem_outputFeedbackDomain_iff_exists c₂ o₂ z).mpr ⟨p.1, p.2, hb1, hb2, hb3, hb4, ?_, ?_⟩
    · rw [← hp_val, valH2ProdCLM_apply_fst]
    · rw [← hp_val, valH2ProdCLM_apply_snd]
  · intro hz
    obtain ⟨u, uHat, hb1, hb2, hb3, hb4, hv1, hv2⟩ :=
      (mem_outputFeedbackDomain_iff_exists c₂ o₂ z).mp hz
    have hp_mem : (u, uHat) ∈ outputFeedbackH2Submodule c₂ o₂ :=
      (mem_outputFeedbackH2Submodule_iff c₂ o₂ _).mpr ⟨hb1, hb2, hb3, hb4⟩
    let q : H2Unit × H2Unit := outputFeedbackCoordEquivH2 c₂ o₂ (u, uHat)
    have hq_mem : q ∈ outputFeedbackTargetH2Submodule c₂ o₂ :=
      (outputFeedbackCoordEquivH2_mem_target_iff c₂ o₂ (u, uHat)).mpr hp_mem
    have hq_val : valH2ProdCLM q = outputFeedbackCoordEquiv c₂ o₂ z := by
      dsimp only [q]
      rw [valH2ProdCLM_outputFeedbackCoordEquivH2]
      congr 1
      apply WithLp.ofLp_injective
      refine Prod.ext ?_ ?_
      · rw [WithLp.ofLp_fst, valH2ProdCLM_apply_fst, hv1, WithLp.ofLp_fst]
      · rw [WithLp.ofLp_snd, valH2ProdCLM_apply_snd, hv2, WithLp.ofLp_snd]
    obtain ⟨h1, h2, h3⟩ := (mem_outputFeedbackTargetH2Submodule_iff c₂ o₂ q).mp hq_mem
    refine (mem_outputFeedbackTargetDomain_iff_exists c₂ o₂ _).mpr ⟨q.1, q.2, h1, h2, h3, ?_, ?_⟩
    · rw [← hq_val, valH2ProdCLM_apply_fst]
    · rw [← hq_val, valH2ProdCLM_apply_snd]

end Papers.arxiv_2309_00093

end
