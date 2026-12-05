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

public import Papers.arxiv_2309_00093.OutputFeedback.Domain

import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generation.BoundedPerturbation
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.Analysis.Semigroups.Generator.ExponentialShift
import TauCeti.Analysis.Semigroups.Generator.Similarity

/-!
# Closed-Loop Output Feedback Semigroup Generation and Classical PDE Solutions

This module constructs via Lumer--Phillips, bounded perturbation, and similarity conjugation the
unique closed-loop $C_0$-semigroups `outputFeedbackTargetSemigroup` and `outputFeedbackSemigroup`,
and verifies classical $H^2(0, 1) \times H^2(0, 1)$ PDE solutions for Section 4 of Alalabi and
Morris (2023, `arXiv:2309.00093v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2309_00093.outputFeedbackTargetPrincipalOp`, `dense_outputFeedbackTargetDomain`,
  `outputFeedbackTargetPrincipalSemigroup`
* `Papers.arxiv_2309_00093.outputFeedbackTargetOp`, `outputFeedbackTargetSemigroup`,
  `outputFeedbackCoordEquiv_intertwines_outputFeedbackOp`
* `Papers.arxiv_2309_00093.outputFeedbackSemigroup`, `existsUnique_outputFeedbackSemigroup`,
  `outputFeedback_classicalPDESolution`

## Source correspondence

* `autosam.tex` (`arXiv:2309.00093v1`):
  Section 4 (`\label{section4}`, well-posedness part of the output-feedback theorem for
  `\eqref{1}`--`\eqref{4}`, `\eqref{equation56}`, and `\eqref{cs}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval NNReal Topology

namespace Papers.arxiv_2309_00093

private lemma linearPMap_congr_apply_of {X : Type*} [AddCommGroup X] [Module ℝ X]
    {A B : X →ₗ.[ℝ] X} (h : A = B) {x : X} (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) :
    A ⟨x, hxA⟩ = B ⟨x, hxB⟩ := by
  subst h; rfl

/-! ### 1. Principal target Laplacian, m-dissipativity, and density -/

/-- Principal Laplacian operator $A_0(\tilde{w}, \tilde{e}) = (\tilde{w}'', \tilde{e}'')$ on the
coupled boundary target domain `outputFeedbackTargetDomain c₂ o₂`. -/
def outputFeedbackTargetPrincipalOp (c₂ o₂ : ℝ) :
    OutputFeedbackState →ₗ.[ℝ] OutputFeedbackState where
  domain := outputFeedbackTargetDomain c₂ o₂
  toFun :=
    let H2Map : outputFeedbackTargetDomain c₂ o₂ →ₗ[ℝ] H2Unit × H2Unit :=
      (outputFeedbackTargetH2Submodule c₂ o₂).subtype.comp
        (outputFeedbackTargetH2Equiv c₂ o₂).symm.toLinearMap
    let op1 : outputFeedbackTargetDomain c₂ o₂ →ₗ[ℝ] L2Unit :=
      secondDerivL.toLinearMap.comp ((LinearMap.fst ℝ H2Unit H2Unit).comp H2Map)
    let op2 : outputFeedbackTargetDomain c₂ o₂ →ₗ[ℝ] L2Unit :=
      secondDerivL.toLinearMap.comp ((LinearMap.snd ℝ H2Unit H2Unit).comp H2Map)
    (WithLp.linearEquiv 2 ℝ (L2Unit × L2Unit)).symm.toLinearMap.comp (op1.prod op2)

@[simp]
theorem outputFeedbackTargetPrincipalOp_domain (c₂ o₂ : ℝ) :
    (outputFeedbackTargetPrincipalOp c₂ o₂).domain = outputFeedbackTargetDomain c₂ o₂ := by
  rfl

theorem outputFeedbackTargetPrincipalOp_apply (c₂ o₂ : ℝ)
    (z : (outputFeedbackTargetPrincipalOp c₂ o₂).domain) :
    let hz : (z : OutputFeedbackState) ∈ outputFeedbackTargetDomain c₂ o₂ := by
      rw [← outputFeedbackTargetPrincipalOp_domain c₂ o₂]; exact z.property
    let p : H2Unit × H2Unit :=
      ((outputFeedbackTargetH2Equiv c₂ o₂).symm ⟨z, hz⟩ : H2Unit × H2Unit)
    outputFeedbackTargetPrincipalOp c₂ o₂ z =
      WithLp.toLp 2 (secondDerivL p.1, secondDerivL p.2) := by
  intro hz p
  rfl

private def omegaTargetPrincipal (c₂ o₂ : ℝ) : ℝ :=
  let C1 : ℝ := ‖outputFeedbackTargetBdryL2Part c₂ o₂‖
  let K : ℝ := |kernelKa c₂ 1 1|
  let α : ℝ := C1 ^ 2 + K ^ 2 + 1
  max 0 (α * (1 + α) + 2)

private lemma omegaTargetPrincipal_nonneg (c₂ o₂ : ℝ) : 0 ≤ omegaTargetPrincipal c₂ o₂ :=
  le_max_left _ _

private lemma isDissipative_targetPrincipal_subScalar (c₂ o₂ : ℝ) :
    TauCeti.Semigroups.IsDissipative
      (LinearPMap.subScalar (outputFeedbackTargetPrincipalOp c₂ o₂)
        (omegaTargetPrincipal c₂ o₂)) := by
  rw [TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos]
  intro z
  rw [LinearPMap.subScalar_apply, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq]
  have hz_dom : (z : OutputFeedbackState) ∈ (outputFeedbackTargetPrincipalOp c₂ o₂).domain := by
    rw [← LinearPMap.subScalar_domain (outputFeedbackTargetPrincipalOp c₂ o₂)
      (omegaTargetPrincipal c₂ o₂)]
    exact z.property
  have hz_mem : (z : OutputFeedbackState) ∈ outputFeedbackTargetDomain c₂ o₂ := by
    rwa [← outputFeedbackTargetPrincipalOp_domain c₂ o₂]
  let p : H2Unit × H2Unit :=
    ((outputFeedbackTargetH2Equiv c₂ o₂).symm ⟨(z : OutputFeedbackState), hz_mem⟩ : H2Unit × H2Unit)
  have hp_tr := (mem_outputFeedbackTargetH2Submodule_iff c₂ o₂ p).mp
    ((outputFeedbackTargetH2Equiv c₂ o₂).symm ⟨(z : OutputFeedbackState), hz_mem⟩).property
  have hp_val := valH2ProdCLM_coe_outputFeedbackTargetH2Equiv_symm c₂ o₂
    ⟨(z : OutputFeedbackState), hz_mem⟩
  have hp1_val : TauCeti.Wkp.value 2 p.1 = (z : OutputFeedbackState).fst := by
    rw [← hp_val, valH2ProdCLM_apply_fst]
  have hp2_val : TauCeti.Wkp.value 2 p.2 = (z : OutputFeedbackState).snd := by
    rw [← hp_val, valH2ProdCLM_apply_snd]
  have hv1 : valH1 (toH1 p.1) = (z : OutputFeedbackState).fst := (valH1_toH1 p.1).trans hp1_val
  have hv2 : valH1 (toH1 p.2) = (z : OutputFeedbackState).snd := (valH1_toH1 p.2).trans hp2_val
  have hibp1 : ⟪secondDerivL p.1, (z : OutputFeedbackState).fst⟫_ℝ =
      outputFeedbackTargetBdryH2 c₂ o₂ p.2 *
          evalH1 (toH1 p.1) 1 (right_mem_Icc.2 zero_le_one) -
        ‖derivH1 (toH1 p.1)‖ ^ 2 := by
    rw [← hv1, inner_secondDerivL_valH1 p.1 (toH1 p.1)]
    have h0 : evalDerivH2 p.1 0 (left_mem_Icc.2 zero_le_one) = 0 := by
      have h := hp_tr.1; rwa [neumannTraceL_eq_evalDerivH2] at h
    have h1 : evalDerivH2 p.1 1 (right_mem_Icc.2 zero_le_one) =
        outputFeedbackTargetBdryH2 c₂ o₂ p.2 := by
      have h := hp_tr.2.1; rwa [neumannTraceL_eq_evalDerivH2] at h
    rw [h0, h1, zero_mul, sub_zero, real_inner_self_eq_norm_sq]
  have hibp2 : ⟪secondDerivL p.2, (z : OutputFeedbackState).snd⟫_ℝ =
      -‖derivH1 (toH1 p.2)‖ ^ 2 := by
    rw [← hv2, inner_secondDerivL_valH1 p.2 (toH1 p.2)]
    have h0 : evalDerivH2 p.2 0 (left_mem_Icc.2 zero_le_one) = 0 := by
      have h := congrArg Prod.fst hp_tr.2.2; rwa [neumannTraceL_eq_evalDerivH2] at h
    have h1 : evalDerivH2 p.2 1 (right_mem_Icc.2 zero_le_one) = 0 := by
      have h := congrArg Prod.snd hp_tr.2.2; rwa [neumannTraceL_eq_evalDerivH2] at h
    rw [h0, h1, zero_mul, zero_mul, sub_zero, zero_sub, real_inner_self_eq_norm_sq]
  have hop_eq : outputFeedbackTargetPrincipalOp c₂ o₂ ⟨(z : OutputFeedbackState), hz_dom⟩ =
      WithLp.toLp 2 (secondDerivL p.1, secondDerivL p.2) :=
    outputFeedbackTargetPrincipalOp_apply c₂ o₂ ⟨(z : OutputFeedbackState), hz_dom⟩
  have hz_coe : (⟨(z : OutputFeedbackState), hz_dom⟩ :
      (outputFeedbackTargetPrincipalOp c₂ o₂).domain) =
      ⟨(z : OutputFeedbackState), by
        rw [← LinearPMap.subScalar_domain (outputFeedbackTargetPrincipalOp c₂ o₂)
          (omegaTargetPrincipal c₂ o₂)]
        exact z.property⟩ := rfl
  change ⟪outputFeedbackTargetPrincipalOp c₂ o₂ ⟨(z : OutputFeedbackState), _⟩,
      (z : OutputFeedbackState)⟫_ℝ -
    omegaTargetPrincipal c₂ o₂ * ‖(z : OutputFeedbackState)‖ ^ 2 ≤ 0
  rw [← hz_coe, hop_eq, WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd,
    WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.toLp_fst, WithLp.toLp_snd, hibp1, hibp2,
    WithLp.prod_norm_sq_eq_of_L2]
  let C1 : ℝ := ‖outputFeedbackTargetBdryL2Part c₂ o₂‖
  let K : ℝ := |kernelKa c₂ 1 1|
  let α : ℝ := C1 ^ 2 + K ^ 2 + 1
  have hα_pos : 0 < α := by positivity
  set w1 : ℝ := evalH1 (toH1 p.1) 1 (right_mem_Icc.2 zero_le_one)
  set e1 : ℝ := evalH1 (toH1 p.2) 1 (right_mem_Icc.2 zero_le_one)
  have hbdry_abs : |outputFeedbackTargetBdryH2 c₂ o₂ p.2| ≤
      C1 * ‖(z : OutputFeedbackState).snd‖ + K * |e1| := by
    rw [outputFeedbackTargetBdryH2_eq, hp2_val]
    refine (abs_sub _ _).trans ?_
    refine add_le_add ?_ ?_
    · exact (outputFeedbackTargetBdryL2Part c₂ o₂).le_opNorm _
    · rw [abs_mul]
  have hbdry_sq : outputFeedbackTargetBdryH2 c₂ o₂ p.2 ^ 2 ≤
      2 * C1 ^ 2 * ‖(z : OutputFeedbackState).snd‖ ^ 2 + 2 * K ^ 2 * e1 ^ 2 := by
    have h1 : outputFeedbackTargetBdryH2 c₂ o₂ p.2 ^ 2 ≤
        (C1 * ‖(z : OutputFeedbackState).snd‖ + K * |e1|) ^ 2 := by
      rw [← sq_abs (outputFeedbackTargetBdryH2 c₂ o₂ p.2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hbdry_abs 2
    have h2 : (C1 * ‖(z : OutputFeedbackState).snd‖ - K * |e1|) ^ 2 ≥ 0 := sq_nonneg _
    have h3 : |e1| ^ 2 = e1 ^ 2 := sq_abs e1
    nlinarith
  have hprod_le : outputFeedbackTargetBdryH2 c₂ o₂ p.2 * w1 ≤
      (1 / (4 * α)) * outputFeedbackTargetBdryH2 c₂ o₂ p.2 ^ 2 + α * w1 ^ 2 := by
    have hsq : 0 ≤ (outputFeedbackTargetBdryH2 c₂ o₂ p.2 - 2 * α * w1) ^ 2 := sq_nonneg _
    have hmul : 4 * α * (outputFeedbackTargetBdryH2 c₂ o₂ p.2 * w1) ≤
        outputFeedbackTargetBdryH2 c₂ o₂ p.2 ^ 2 + 4 * α ^ 2 * w1 ^ 2 := by linarith
    have hdiv := div_le_div_of_nonneg_right hmul (show (0 : ℝ) ≤ 4 * α by positivity)
    have hne : (4 * α : ℝ) ≠ 0 := by positivity
    calc outputFeedbackTargetBdryH2 c₂ o₂ p.2 * w1
        = (4 * α * (outputFeedbackTargetBdryH2 c₂ o₂ p.2 * w1)) / (4 * α) := by field_simp [hne]
      _ ≤ (outputFeedbackTargetBdryH2 c₂ o₂ p.2 ^ 2 + 4 * α ^ 2 * w1 ^ 2) / (4 * α) := hdiv
      _ = (1 / (4 * α)) * outputFeedbackTargetBdryH2 c₂ o₂ p.2 ^ 2 + α * w1 ^ 2 := by
          field_simp [hne]
  have hag_w := evalH1_sq_le_weighted (toH1 p.1) (right_mem_Icc.2 zero_le_one) (inv_pos.mpr hα_pos)
  rw [hv1, inv_inv] at hag_w
  have hα_w1 : α * w1 ^ 2 ≤ α * (1 + α) * ‖(z : OutputFeedbackState).fst‖ ^ 2 +
      ‖derivH1 (toH1 p.1)‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hag_w hα_pos.le
    have hα_inv : α * α⁻¹ = 1 := mul_inv_cancel₀ hα_pos.ne'
    calc α * w1 ^ 2
        ≤ α * ((1 + α) * ‖(z : OutputFeedbackState).fst‖ ^ 2 + α⁻¹ * ‖derivH1 (toH1 p.1)‖ ^ 2) :=
          hm
      _ = α * (1 + α) * ‖(z : OutputFeedbackState).fst‖ ^ 2 +
          (α * α⁻¹) * ‖derivH1 (toH1 p.1)‖ ^ 2 := by ring
      _ = α * (1 + α) * ‖(z : OutputFeedbackState).fst‖ ^ 2 + ‖derivH1 (toH1 p.1)‖ ^ 2 := by
          rw [hα_inv, one_mul]
  have hag_e := evalH1_sq_le_two_mul (toH1 p.2) (right_mem_Icc.2 zero_le_one)
  rw [hv2] at hag_e
  have hC1_le : C1 ^ 2 ≤ 2 * α := by dsimp only [α]; nlinarith [sq_nonneg K]
  have hK_le : K ^ 2 ≤ α := by dsimp only [α]; nlinarith [sq_nonneg C1]
  have hcoeff1 : (1 / (4 * α)) * (2 * C1 ^ 2) ≤ 1 := by
    rw [show (1 / (4 * α)) * (2 * C1 ^ 2) = (2 * C1 ^ 2) / (4 * α) by ring,
      div_le_one (by positivity)]
    linarith
  have hcoeff2 : (1 / (4 * α)) * (2 * K ^ 2) ≤ 1 / 2 := by
    rw [show (1 / (4 * α)) * (2 * K ^ 2) = (2 * K ^ 2) / (4 * α) by ring,
      div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hterm_b : (1 / (4 * α)) * outputFeedbackTargetBdryH2 c₂ o₂ p.2 ^ 2 ≤
      2 * ‖(z : OutputFeedbackState).snd‖ ^ 2 + ‖derivH1 (toH1 p.2)‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hbdry_sq (show (0 : ℝ) ≤ 1 / (4 * α) by positivity)
    have h2 : (1 / (4 * α)) * (2 * C1 ^ 2) * ‖(z : OutputFeedbackState).snd‖ ^ 2 ≤
        1 * ‖(z : OutputFeedbackState).snd‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcoeff1 (sq_nonneg _)
    have h3 : (1 / (4 * α)) * (2 * K ^ 2) * e1 ^ 2 ≤ (1 / 2) * e1 ^ 2 :=
      mul_le_mul_of_nonneg_right hcoeff2 (sq_nonneg _)
    have h4 : (1 / 2) * e1 ^ 2 ≤
        ‖(z : OutputFeedbackState).snd‖ ^ 2 + ‖derivH1 (toH1 p.2)‖ ^ 2 := by
      linarith
    linarith
  have hω_le : α * (1 + α) + 2 ≤ omegaTargetPrincipal c₂ o₂ := le_max_right _ _
  have hω1 : α * (1 + α) ≤ omegaTargetPrincipal c₂ o₂ := by linarith
  have hω2 : 2 ≤ omegaTargetPrincipal c₂ o₂ := by
    have hpos_a : 0 ≤ α * (1 + α) := by positivity
    linarith
  nlinarith [sq_nonneg ‖(z : OutputFeedbackState).fst‖,
    sq_nonneg ‖(z : OutputFeedbackState).snd‖]

private lemma isMDissipative_targetPrincipal_subScalar (c₂ o₂ : ℝ) :
    TauCeti.Semigroups.IsMDissipative
      (LinearPMap.subScalar (outputFeedbackTargetPrincipalOp c₂ o₂)
        (omegaTargetPrincipal c₂ o₂)) := by
  refine TauCeti.Semigroups.isMDissipative_iff.mpr
    ⟨isDissipative_targetPrincipal_subScalar c₂ o₂, ?_⟩
  let μ : ℝ := omegaTargetPrincipal c₂ o₂ + 1
  have hμ_pos : 0 < μ := by
    have := omegaTargetPrincipal_nonneg c₂ o₂
    dsimp only [μ]; linarith
  have hμ_ne : ∀ n : ℕ, μ ≠ -((n : ℝ) * Real.pi) ^ 2 := fun n h => by
    linarith [sq_nonneg ((n : ℝ) * Real.pi)]
  obtain ⟨ψH2, hψ_pde, -, hψ_tr⟩ := exists_coshProfileH2 hμ_pos
  have hr_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ_pos
  have hsinh_pos : 0 < Real.sinh (Real.sqrt μ) := by
    rw [Real.sinh_eq]
    have h1 : Real.exp (-Real.sqrt μ) < Real.exp (Real.sqrt μ) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hdenom_pos : 0 < Real.sqrt μ * Real.sinh (Real.sqrt μ) := mul_pos hr_pos hsinh_pos
  refine ⟨1, zero_lt_one, fun f => ?_⟩
  let eL2 : L2Unit := ellipticOpInv μ hμ_ne f.snd
  have he_mem : eL2 ∈ neumannDomain := ellipticOpInv_mem_neumannDomain μ hμ_ne f.snd
  let eH2 : H2Unit := (neumannH2Equiv.symm ⟨eL2, he_mem⟩ : H2Unit)
  have he_tr : neumannTraceL eH2 = (0, 0) :=
    (mem_neumannH2Submodule_iff eH2).mp (neumannH2Equiv.symm ⟨eL2, he_mem⟩).property
  have he_val : TauCeti.Wkp.value 2 eH2 = eL2 := value_coe_neumannH2Equiv_symm ⟨eL2, he_mem⟩
  have he_pde : μ • eL2 - secondDerivL eH2 = f.snd := by
    have heq := ellipticOp_comp_ellipticOpInv μ hμ_ne f.snd
    rwa [ellipticOp_apply] at heq
  let w0L2 : L2Unit := ellipticOpInv μ hμ_ne f.fst
  have hw0_mem : w0L2 ∈ neumannDomain := ellipticOpInv_mem_neumannDomain μ hμ_ne f.fst
  let w0H2 : H2Unit := (neumannH2Equiv.symm ⟨w0L2, hw0_mem⟩ : H2Unit)
  have hw0_tr : neumannTraceL w0H2 = (0, 0) :=
    (mem_neumannH2Submodule_iff w0H2).mp (neumannH2Equiv.symm ⟨w0L2, hw0_mem⟩).property
  have hw0_val : TauCeti.Wkp.value 2 w0H2 = w0L2 := value_coe_neumannH2Equiv_symm ⟨w0L2, hw0_mem⟩
  have hw0_pde : μ • w0L2 - secondDerivL w0H2 = f.fst := by
    have heq := ellipticOp_comp_ellipticOpInv μ hμ_ne f.fst
    rwa [ellipticOp_apply] at heq
  let β₁ : ℝ := outputFeedbackTargetBdryH2 c₂ o₂ eH2
  let s : ℝ := β₁ / (Real.sqrt μ * Real.sinh (Real.sqrt μ))
  let wH2 : H2Unit := w0H2 + s • ψH2
  have hw_tr : neumannTraceL wH2 = (0, β₁) := by
    have htr : neumannTraceL wH2 = neumannTraceL w0H2 + s • neumannTraceL ψH2 := by
      dsimp only [wH2]; rw [map_add, map_smul]
    rw [htr, hw0_tr, hψ_tr]
    refine Prod.ext ?_ ?_
    · change (0 : ℝ) + s * 0 = 0; ring
    · change (0 : ℝ) + s * (Real.sqrt μ * Real.sinh (Real.sqrt μ)) = β₁
      dsimp only [s]
      rw [zero_add, div_mul_cancel₀ _ hdenom_pos.ne']
  have hw_val : TauCeti.Wkp.value 2 wH2 = w0L2 + s • TauCeti.Wkp.value 2 ψH2 := by
    dsimp only [wH2]
    rw [← TauCeti.Wkp.valueL_apply 2, map_add, map_smul, TauCeti.Wkp.valueL_apply 2,
      TauCeti.Wkp.valueL_apply 2, hw0_val]
  have hw_dd : secondDerivL wH2 = secondDerivL w0H2 + s • (μ • TauCeti.Wkp.value 2 ψH2) := by
    dsimp only [wH2]
    rw [map_add, map_smul, hψ_pde]
  let z : OutputFeedbackState := valH2ProdCLM (wH2, eH2)
  have hz_mem : z ∈ outputFeedbackTargetDomain c₂ o₂ := by
    refine (mem_outputFeedbackTargetDomain_iff_exists c₂ o₂ z).mpr
      ⟨wH2, eH2, congrArg Prod.fst hw_tr, congrArg Prod.snd hw_tr, he_tr, ?_, ?_⟩
    · rw [valH2ProdCLM_apply_fst]
    · rw [valH2ProdCLM_apply_snd]
  have hz_dom : z ∈ (LinearPMap.subScalar (outputFeedbackTargetPrincipalOp c₂ o₂)
      (omegaTargetPrincipal c₂ o₂)).domain := by
    rw [LinearPMap.subScalar_domain, outputFeedbackTargetPrincipalOp_domain]
    exact hz_mem
  refine ⟨⟨z, hz_dom⟩, ?_⟩
  dsimp only
  rw [LinearPMap.subScalar_apply, one_smul]
  have hpop : outputFeedbackTargetPrincipalOp c₂ o₂ ⟨z, by
      rwa [← LinearPMap.subScalar_domain (outputFeedbackTargetPrincipalOp c₂ o₂)
        (omegaTargetPrincipal c₂ o₂)]⟩ =
      WithLp.toLp 2 (secondDerivL wH2, secondDerivL eH2) := by
    rw [outputFeedbackTargetPrincipalOp_apply]
    have hp_eq : ((outputFeedbackTargetH2Equiv c₂ o₂).symm ⟨z, hz_mem⟩ : H2Unit × H2Unit) =
        (wH2, eH2) :=
      valH2ProdCLM_injective (valH2ProdCLM_coe_outputFeedbackTargetH2Equiv_symm c₂ o₂ ⟨z, hz_mem⟩)
    rw [hp_eq]
  have hpop_eq :
      (outputFeedbackTargetPrincipalOp c₂ o₂)
          ⟨z, (LinearPMap.subScalar_domain (outputFeedbackTargetPrincipalOp c₂ o₂)
            (omegaTargetPrincipal c₂ o₂) ▸ hz_dom)⟩ =
        WithLp.toLp 2 (secondDerivL wH2, secondDerivL eH2) := hpop
  rw [hpop_eq]
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_
  · simp only [WithLp.ofLp_fst, WithLp.sub_fst, WithLp.smul_fst, WithLp.toLp_fst, z]
    rw [valH2ProdCLM_apply_fst]
    have hμ_eq : TauCeti.Wkp.value 2 wH2 -
        (secondDerivL wH2 - omegaTargetPrincipal c₂ o₂ • TauCeti.Wkp.value 2 wH2) =
        μ • TauCeti.Wkp.value 2 wH2 - secondDerivL wH2 := by
      dsimp only [μ]; rw [add_smul, one_smul]; abel
    rw [hμ_eq, hw_val, hw_dd, smul_add, smul_comm μ s (TauCeti.Wkp.value 2 ψH2)]
    calc μ • w0L2 + s • (μ • TauCeti.Wkp.value 2 ψH2) -
          (secondDerivL w0H2 + s • (μ • TauCeti.Wkp.value 2 ψH2))
        = μ • w0L2 - secondDerivL w0H2 := by abel
      _ = f.fst := hw0_pde
  · simp only [WithLp.ofLp_snd, WithLp.sub_snd, WithLp.smul_snd, WithLp.toLp_snd, z]
    rw [valH2ProdCLM_apply_snd, he_val]
    have hμ_eq : eL2 - (secondDerivL eH2 - omegaTargetPrincipal c₂ o₂ • eL2) =
        μ • eL2 - secondDerivL eH2 := by
      dsimp only [μ]; rw [add_smul, one_smul]; abel
    rw [hμ_eq]
    exact he_pde

/-- The target domain `outputFeedbackTargetDomain c₂ o₂` is dense in `OutputFeedbackState`. -/
theorem dense_outputFeedbackTargetDomain (c₂ o₂ : ℝ) :
    Dense (outputFeedbackTargetDomain c₂ o₂ : Set OutputFeedbackState) := by
  rw [Metric.dense_iff]
  intro z ε hε
  let hγ₁ : ∀ n : ℕ, (1 : ℝ) ≠ -((n : ℝ) * Real.pi) ^ 2 := fun n h => by
    linarith [sq_nonneg ((n : ℝ) * Real.pi)]
  have hdense_N : Dense (neumannDomain : Set L2Unit) := by
    have h := (coupledSemigroup 0 0 0 1 hγ₁).dense_domain
    rwa [← (coupledSemigroup 0 0 0 1 hγ₁).generator_domain, coupledSemigroup_generator,
      coupledOp_domain] at h
  obtain ⟨w₀, hw₀_ball, hw₀_mem⟩ := Metric.dense_iff.mp hdense_N z.fst (ε / 4) (by linarith)
  obtain ⟨e₀, he₀_ball, he₀_mem⟩ := Metric.dense_iff.mp hdense_N z.snd (ε / 4) (by linarith)
  let u₀ : H2Unit := (neumannH2Equiv.symm ⟨w₀, hw₀_mem⟩ : H2Unit)
  let eH2 : H2Unit := (neumannH2Equiv.symm ⟨e₀, he₀_mem⟩ : H2Unit)
  have hu₀_tr : neumannTraceL u₀ = (0, 0) :=
    (mem_neumannH2Submodule_iff u₀).mp (neumannH2Equiv.symm ⟨w₀, hw₀_mem⟩).property
  have he_tr : neumannTraceL eH2 = (0, 0) :=
    (mem_neumannH2Submodule_iff eH2).mp (neumannH2Equiv.symm ⟨e₀, he₀_mem⟩).property
  have hu₀_val : TauCeti.Wkp.value 2 u₀ = w₀ := value_coe_neumannH2Equiv_symm ⟨w₀, hw₀_mem⟩
  have he_val : TauCeti.Wkp.value 2 eH2 = e₀ := value_coe_neumannH2Equiv_symm ⟨e₀, he₀_mem⟩
  let β₁ : ℝ := outputFeedbackTargetBdryH2 c₂ o₂ eH2
  let δ : ℝ := (ε / 4) / (|β₁| + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨b, -, hb_tr, hb_norm⟩ := exists_robinBoundaryBump hδ
  let u : H2Unit := u₀ + β₁ • b
  have hu_tr : neumannTraceL u = (0, β₁) := by
    have h : neumannTraceL u = neumannTraceL u₀ + β₁ • neumannTraceL b := by
      dsimp only [u]; rw [map_add, map_smul]
    rw [h, hu₀_tr, hb_tr]
    refine Prod.ext ?_ ?_
    · change (0 : ℝ) + β₁ * 0 = 0; ring
    · change (0 : ℝ) + β₁ * 1 = β₁; ring
  let q : OutputFeedbackState := valH2ProdCLM (u, eH2)
  have hq_mem : q ∈ outputFeedbackTargetDomain c₂ o₂ :=
    (mem_outputFeedbackTargetDomain_iff_exists c₂ o₂ q).mpr
      ⟨u, eH2, congrArg Prod.fst hu_tr, congrArg Prod.snd hu_tr, he_tr,
        (valH2ProdCLM_apply_fst (u, eH2)).symm, (valH2ProdCLM_apply_snd (u, eH2)).symm⟩
  have hq1_dist : dist q.fst z.fst < ε / 2 := by
    have h1 : dist w₀ z.fst < ε / 4 := by simpa [Metric.mem_ball] using hw₀_ball
    have h2 : dist q.fst w₀ < ε / 4 := by
      rw [dist_eq_norm, valH2ProdCLM_apply_fst]
      have hdiff : TauCeti.Wkp.value 2 u - w₀ = β₁ • TauCeti.Wkp.value 2 b := by
        dsimp only [u]
        rw [← TauCeti.Wkp.valueL_apply 2, map_add, map_smul, TauCeti.Wkp.valueL_apply 2,
          TauCeti.Wkp.valueL_apply 2, hu₀_val]
        abel
      rw [hdiff, norm_smul, Real.norm_eq_abs]
      calc |β₁| * ‖TauCeti.Wkp.value 2 b‖
          ≤ |β₁| * δ := mul_le_mul_of_nonneg_left hb_norm.le (abs_nonneg β₁)
        _ < (|β₁| + 1) * δ := mul_lt_mul_of_pos_right (by linarith) hδ
        _ = ε / 4 := by dsimp only [δ]; field_simp [show |β₁| + 1 ≠ 0 by positivity]
    exact (dist_triangle q.fst w₀ z.fst).trans_lt (by linarith)
  have hq2_dist : dist q.snd z.snd < ε / 4 := by
    rw [valH2ProdCLM_apply_snd, he_val]
    simpa [Metric.mem_ball] using he₀_ball
  refine ⟨q, ?_, hq_mem⟩
  rw [Metric.mem_ball, WithLp.prod_dist_eq_of_L2]
  have hsq : dist q.fst z.fst ^ 2 + dist q.snd z.snd ^ 2 < ε ^ 2 := by
    nlinarith [dist_nonneg (x := q.fst) (y := z.fst), dist_nonneg (x := q.snd) (y := z.snd)]
  calc √(dist q.fst z.fst ^ 2 + dist q.snd z.snd ^ 2)
      < √(ε ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq
    _ = ε := Real.sqrt_sq hε.le

private lemma dense_subScalar_targetPrincipal (c₂ o₂ : ℝ) :
    Dense ((LinearPMap.subScalar (outputFeedbackTargetPrincipalOp c₂ o₂)
      (omegaTargetPrincipal c₂ o₂)).domain : Set OutputFeedbackState) := by
  rw [LinearPMap.subScalar_domain, outputFeedbackTargetPrincipalOp_domain]
  exact dense_outputFeedbackTargetDomain c₂ o₂

/-! ### 2. Semigroup generation, intertwining, and classical PDE solutions -/

/-- The unique $C_0$-semigroup generated by `outputFeedbackTargetPrincipalOp c₂ o₂`, obtained via
the Lumer--Phillips theorem. -/
def outputFeedbackTargetPrincipalSemigroup (c₂ o₂ : ℝ) :
    TauCeti.Semigroups.StronglyContinuousSemigroup OutputFeedbackState :=
  ((isMDissipative_targetPrincipal_subScalar c₂ o₂).exists_contractionSemigroup_generator_eq
    (dense_subScalar_targetPrincipal c₂ o₂)).choose
    |>.toStronglyContinuousSemigroup.expShift (-omegaTargetPrincipal c₂ o₂)

@[simp]
theorem outputFeedbackTargetPrincipalSemigroup_generator (c₂ o₂ : ℝ) :
    (outputFeedbackTargetPrincipalSemigroup c₂ o₂).generator =
      outputFeedbackTargetPrincipalOp c₂ o₂ := by
  let S₀ := ((isMDissipative_targetPrincipal_subScalar c₂ o₂)
    |>.exists_contractionSemigroup_generator_eq
      (dense_subScalar_targetPrincipal c₂ o₂)).choose.toStronglyContinuousSemigroup
  have hS₀_gen : S₀.generator =
      LinearPMap.subScalar (outputFeedbackTargetPrincipalOp c₂ o₂)
        (omegaTargetPrincipal c₂ o₂) :=
    ((isMDissipative_targetPrincipal_subScalar c₂ o₂)
      |>.exists_contractionSemigroup_generator_eq
        (dense_subScalar_targetPrincipal c₂ o₂)).choose_spec
  change (S₀.expShift (-omegaTargetPrincipal c₂ o₂)).generator =
    outputFeedbackTargetPrincipalOp c₂ o₂
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_expShift, hS₀_gen]
  refine LinearPMap.ext ?_ fun z hz1 hz2 => ?_
  · rw [LinearPMap.subScalar_domain, LinearPMap.subScalar_domain]
  · rw [LinearPMap.subScalar_apply, LinearPMap.subScalar_apply, neg_smul, sub_neg_eq_add]
    have heq : (⟨z, hz2⟩ : (outputFeedbackTargetPrincipalOp c₂ o₂).domain) = ⟨z, by
        rw [← LinearPMap.subScalar_domain (outputFeedbackTargetPrincipalOp c₂ o₂)
            (omegaTargetPrincipal c₂ o₂),
          ← LinearPMap.subScalar_domain _ (-omegaTargetPrincipal c₂ o₂)]
        exact hz1⟩ := rfl
    rw [← heq]
    abel

/-- Bounded reaction and elliptic-coupling perturbation in the backstepped target coordinates
$(\tilde{w}, \tilde{e})$:
- first component: `targetCtrlPerturb ρ α β γ c₂ hγ wTilde`,
- second component: `-(o₂ + ρ) • eTilde + (α * β) • ellipticOpInv (o₂ + γ) ho₂γ eTilde`. -/
def outputFeedbackTargetPerturb (ρ α β γ c₂ o₂ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    OutputFeedbackState →L[ℝ] OutputFeedbackState :=
  let toLpL : (L2Unit × L2Unit) →L[ℝ] OutputFeedbackState :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ L2Unit L2Unit).symm.toContinuousLinearMap
  let B1 : L2Unit →L[ℝ] L2Unit := targetCtrlPerturb ρ α β γ c₂ hγ
  let B2 : L2Unit →L[ℝ] L2Unit :=
    -(o₂ + ρ) • ContinuousLinearMap.id ℝ L2Unit + (α * β) • ellipticOpInv (o₂ + γ) ho₂γ
  toLpL.comp
    ((B1.comp (WithLp.fstL 2 ℝ L2Unit L2Unit)).prod
      (B2.comp (WithLp.sndL 2 ℝ L2Unit L2Unit)))

theorem outputFeedbackTargetPerturb_apply (ρ α β γ c₂ o₂ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2) (z : OutputFeedbackState) :
    outputFeedbackTargetPerturb ρ α β γ c₂ o₂ hγ ho₂γ z =
      WithLp.toLp 2
        (targetCtrlPerturb ρ α β γ c₂ hγ z.fst,
          -(o₂ + ρ) • z.snd + (α * β) • ellipticOpInv (o₂ + γ) ho₂γ z.snd) := by
  dsimp only [outputFeedbackTargetPerturb]
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_
  · simp
  · simp

/-- Full target generator in $(\tilde{w}, \tilde{e})$ coordinates on
`outputFeedbackTargetDomain c₂ o₂`. -/
def outputFeedbackTargetOp (ρ α β γ c₂ o₂ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    OutputFeedbackState →ₗ.[ℝ] OutputFeedbackState :=
  (outputFeedbackTargetPerturb ρ α β γ c₂ o₂ hγ ho₂γ :
      OutputFeedbackState →ₗ[ℝ] OutputFeedbackState) +ᵥ
    outputFeedbackTargetPrincipalOp c₂ o₂

@[simp]
theorem outputFeedbackTargetOp_domain (ρ α β γ c₂ o₂ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    (outputFeedbackTargetOp ρ α β γ c₂ o₂ hγ ho₂γ).domain =
      outputFeedbackTargetDomain c₂ o₂ := by
  rw [outputFeedbackTargetOp, LinearPMap.vadd_domain, outputFeedbackTargetPrincipalOp_domain]

theorem outputFeedbackTargetOp_apply (ρ α β γ c₂ o₂ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (z : (outputFeedbackTargetOp ρ α β γ c₂ o₂ hγ ho₂γ).domain) :
    let hz : (z : OutputFeedbackState) ∈ outputFeedbackTargetDomain c₂ o₂ := by
      rw [← outputFeedbackTargetOp_domain ρ α β γ c₂ o₂ hγ ho₂γ]; exact z.property
    let p : H2Unit × H2Unit :=
      ((outputFeedbackTargetH2Equiv c₂ o₂).symm ⟨z, hz⟩ : H2Unit × H2Unit)
    outputFeedbackTargetOp ρ α β γ c₂ o₂ hγ ho₂γ z =
      WithLp.toLp 2
        (secondDerivL p.1 + targetCtrlPerturb ρ α β γ c₂ hγ (z : OutputFeedbackState).fst,
          secondDerivL p.2 - (o₂ + ρ) • (z : OutputFeedbackState).snd +
            (α * β) • ellipticOpInv (o₂ + γ) ho₂γ (z : OutputFeedbackState).snd) := by
  intro hz p
  have hz_pop : (z : OutputFeedbackState) ∈ (outputFeedbackTargetPrincipalOp c₂ o₂).domain := hz
  have hvadd : outputFeedbackTargetOp ρ α β γ c₂ o₂ hγ ho₂γ z =
      outputFeedbackTargetPerturb ρ α β γ c₂ o₂ hγ ho₂γ (z : OutputFeedbackState) +
        outputFeedbackTargetPrincipalOp c₂ o₂ ⟨(z : OutputFeedbackState), hz_pop⟩ := rfl
  rw [hvadd, outputFeedbackTargetPerturb_apply, outputFeedbackTargetPrincipalOp_apply]
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_
  · simp only [WithLp.ofLp_fst, WithLp.add_fst, WithLp.toLp_fst]
    abel
  · simp only [WithLp.ofLp_snd, WithLp.add_snd, WithLp.toLp_snd, neg_smul]
    abel

private theorem exists_outputFeedbackTargetSemigroup (ρ α β γ c₂ o₂ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    ∃ T : TauCeti.Semigroups.StronglyContinuousSemigroup OutputFeedbackState,
      T.generator = outputFeedbackTargetOp ρ α β γ c₂ o₂ hγ ho₂γ := by
  let S₀ := outputFeedbackTargetPrincipalSemigroup c₂ o₂
  obtain ⟨ω₀, M₀, hb₀⟩ := S₀.existsGrowthBound
  obtain ⟨T, hTgen, _⟩ := S₀.exists_generator_eq_vadd hb₀
    (outputFeedbackTargetPerturb ρ α β γ c₂ o₂ hγ ho₂γ)
  refine ⟨T, ?_⟩
  rw [outputFeedbackTargetPrincipalSemigroup_generator] at hTgen
  exact hTgen

/-- The unique $C_0$-semigroup on `OutputFeedbackState` generated by the backstepped target
generator `outputFeedbackTargetOp`. -/
def outputFeedbackTargetSemigroup (ρ α β γ c₂ o₂ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    TauCeti.Semigroups.StronglyContinuousSemigroup OutputFeedbackState :=
  (exists_outputFeedbackTargetSemigroup ρ α β γ c₂ o₂ hγ ho₂γ).choose

@[simp]
theorem outputFeedbackTargetSemigroup_generator (ρ α β γ c₂ o₂ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    (outputFeedbackTargetSemigroup ρ α β γ c₂ o₂ hγ ho₂γ).generator =
      outputFeedbackTargetOp ρ α β γ c₂ o₂ hγ ho₂γ :=
  (exists_outputFeedbackTargetSemigroup ρ α β γ c₂ o₂ hγ ho₂γ).choose_spec

/-- Exact operator intertwining: `outputFeedbackCoordEquiv c₂ o₂` conjugates `outputFeedbackOp`
onto `outputFeedbackTargetOp`. -/
theorem outputFeedbackCoordEquiv_intertwines_outputFeedbackOp (ρ α β γ c₂ o₂ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2) {z : OutputFeedbackState}
    (hz : z ∈ outputFeedbackDomain c₂ o₂) :
    outputFeedbackCoordEquiv c₂ o₂
        (outputFeedbackOp ρ α β γ c₂ o₂ hγ ho₂γ ⟨z, by
          rw [outputFeedbackOp_domain]; exact hz⟩) =
      outputFeedbackTargetOp ρ α β γ c₂ o₂ hγ ho₂γ
        ⟨outputFeedbackCoordEquiv c₂ o₂ z, by
          rw [outputFeedbackTargetOp_domain]
          exact (outputFeedbackCoordEquiv_mem_targetDomain_iff c₂ o₂ z).mpr hz⟩ := by
  let p := (outputFeedbackH2Equiv c₂ o₂).symm ⟨z, hz⟩
  have hp_tr := (mem_outputFeedbackH2Submodule_iff c₂ o₂ (p : H2Unit × H2Unit)).mp p.property
  have hp_val : valH2ProdCLM (p : H2Unit × H2Unit) = z :=
    valH2ProdCLM_coe_outputFeedbackH2Equiv_symm c₂ o₂ ⟨z, hz⟩
  have hp1_val : TauCeti.Wkp.value 2 (p : H2Unit × H2Unit).1 = z.fst := by
    rw [← hp_val, valH2ProdCLM_apply_fst]
  have hp2_val : TauCeti.Wkp.value 2 (p : H2Unit × H2Unit).2 = z.snd := by
    rw [← hp_val, valH2ProdCLM_apply_snd]
  let q : H2Unit × H2Unit := outputFeedbackCoordEquivH2 c₂ o₂ (p : H2Unit × H2Unit)
  have hq_mem : q ∈ outputFeedbackTargetH2Submodule c₂ o₂ :=
    (outputFeedbackCoordEquivH2_mem_target_iff c₂ o₂ (p : H2Unit × H2Unit)).mpr p.property
  have hq_val : valH2ProdCLM q = outputFeedbackCoordEquiv c₂ o₂ z := by
    dsimp only [q]
    rw [valH2ProdCLM_outputFeedbackCoordEquivH2, hp_val]
  have hq_eq : ((outputFeedbackTargetH2Equiv c₂ o₂).symm
      ⟨outputFeedbackCoordEquiv c₂ o₂ z,
        (outputFeedbackCoordEquiv_mem_targetDomain_iff c₂ o₂ z).mpr hz⟩ : H2Unit × H2Unit) = q :=
    valH2ProdCLM_injective
      ((valH2ProdCLM_coe_outputFeedbackTargetH2Equiv_symm c₂ o₂ _).trans hq_val.symm)
  have hq2_tr : neumannTraceL q.2 = (0, 0) :=
    ((mem_outputFeedbackTargetH2Submodule_iff c₂ o₂ q).mp hq_mem).2.2
  have hq2_val : TauCeti.Wkp.value 2 q.2 =
      (observerBacksteppingEquivL2 o₂).symm (z.fst - z.snd) := by
    rw [← valH2ProdCLM_apply_snd q, hq_val, outputFeedbackCoordEquiv_apply, WithLp.toLp_snd]
  have hq2_mem_N : (observerBacksteppingEquivL2 o₂).symm (z.fst - z.snd) ∈ neumannDomain :=
    (mem_neumannDomain_iff_exists _).mpr ⟨q.2, hq2_tr, hq2_val⟩
  have hq2_N_eq : (neumannH2Equiv.symm
      ⟨(observerBacksteppingEquivL2 o₂).symm (z.fst - z.snd), hq2_mem_N⟩ : H2Unit) = q.2 := by
    apply TauCeti.Wkp.ext 2
    exact (value_coe_neumannH2Equiv_symm _).trans hq2_val.symm
  have hq1_val : TauCeti.Wkp.value 2 q.1 = backsteppingEquivL2 c₂ z.fst := by
    rw [← valH2ProdCLM_apply_fst q, hq_val, outputFeedbackCoordEquiv_apply, WithLp.toLp_fst]
  have hinter1 := backstepping_intertwines_secondDerivL c₂ (p : H2Unit × H2Unit).1 hp_tr.1
  have hq1_def : q.1 = backsteppingEquivH2 c₂ (p : H2Unit × H2Unit).1 := by
    dsimp only [q]; rw [outputFeedbackCoordEquivH2_apply]
  rw [← hq1_def, hq1_val] at hinter1
  have hinter2 := observerBackstepping_intertwines_obs2ErrOp ρ α β γ o₂ ho₂γ hq2_mem_N
  set ew : L2Unit :=
    observerBacksteppingEquivL2 o₂ ((observerBacksteppingEquivL2 o₂).symm (z.fst - z.snd))
  have hew_eq : ew = z.fst - z.snd := (observerBacksteppingEquivL2 o₂).apply_symm_apply _
  have hew_mem : ew ∈ obs2ErrDomain o₂ :=
    (observerBacksteppingEquivL2_mem_obs2ErrDomain_iff o₂ _).mpr hq2_mem_N
  have he_obs_eq : ((obs2RobinH2Equiv o₂).symm ⟨ew, hew_mem⟩ : H2Unit) =
      (p : H2Unit × H2Unit).1 - (p : H2Unit × H2Unit).2 := by
    apply TauCeti.Wkp.ext 2
    have hv : TauCeti.Wkp.value 2 ((obs2RobinH2Equiv o₂).symm ⟨ew, hew_mem⟩ : H2Unit) = ew :=
      value_coe_obs2RobinH2Equiv_symm o₂ ⟨ew, hew_mem⟩
    rw [hv, hew_eq, ← TauCeti.Wkp.valueL_apply 2, map_sub, TauCeti.Wkp.valueL_apply 2,
      TauCeti.Wkp.valueL_apply 2, hp1_val, hp2_val]
  have he_eval_sub : evalH1 (toH1 ((p : H2Unit × H2Unit).1 - (p : H2Unit × H2Unit).2)) 1
      (right_mem_Icc.2 zero_le_one) =
      evalH1 (toH1 (p : H2Unit × H2Unit).1) 1 (right_mem_Icc.2 zero_le_one) -
        evalH1 (toH1 (p : H2Unit × H2Unit).2) 1 (right_mem_Icc.2 zero_le_one) := by
    have hsub : toH1 ((p : H2Unit × H2Unit).1 - (p : H2Unit × H2Unit).2) =
        toH1 (p : H2Unit × H2Unit).1 - toH1 (p : H2Unit × H2Unit).2 := by
      rw [← toH1L_apply, map_sub, toH1L_apply, toH1L_apply]
    rw [hsub]
    exact (evalH1CLM 1 (right_mem_Icc.2 zero_le_one)).map_sub _ _
  have hdiff_op :
      (secondDerivL (p : H2Unit × H2Unit).1 - ρ • z.fst +
          α • outputFeedbackPlantEllipticL2 β γ hγ z.fst) -
        (secondDerivL (p : H2Unit × H2Unit).2 - ρ • z.snd +
          α • outputFeedbackEstEllipticL2 β γ o₂ hγ ho₂γ z +
          (evalH1 (toH1 (p : H2Unit × H2Unit).1) 1 (right_mem_Icc.2 zero_le_one) -
            evalH1 (toH1 (p : H2Unit × H2Unit).2) 1 (right_mem_Icc.2 zero_le_one)) •
            obs2InjectionL2 o₂) =
      obs2ErrOp ρ α β γ o₂ ho₂γ ⟨ew, by rw [obs2ErrOp_domain]; exact hew_mem⟩ := by
    rw [obs2ErrOp_apply]
    change _ = secondDerivL ((obs2RobinH2Equiv o₂).symm ⟨ew, hew_mem⟩ : H2Unit) - ρ • ew -
        evalH1 (toH1 ((obs2RobinH2Equiv o₂).symm ⟨ew, hew_mem⟩ : H2Unit)) 1
          (right_mem_Icc.2 zero_le_one) • obs2InjectionL2 o₂ +
        (α * β) • obs2EllipticOpInv γ o₂ ho₂γ ew
    rw [he_obs_eq, map_sub, he_eval_sub, hew_eq,
      outputFeedbackPlantEllipticL2_apply, outputFeedbackEstEllipticL2_apply, smul_sub, smul_sub,
      smul_smul, smul_smul]
    abel
  rw [outputFeedbackOp_apply, outputFeedbackTargetOp_apply, hq_eq, outputFeedbackCoordEquiv_apply]
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_
  · simp only [WithLp.toLp_fst, outputFeedbackCoordEquiv_apply]
    rw [targetCtrlPerturb_apply, outputFeedbackPlantEllipticL2_apply, map_add, map_sub, map_smul,
      map_smul, hinter1, ContinuousLinearEquiv.symm_apply_apply,
      (backsteppingEquivL2 c₂).map_smul, smul_smul, neg_smul, add_smul]
    abel
  · simp only [WithLp.toLp_snd, outputFeedbackCoordEquiv_apply, WithLp.toLp_fst]
    rw [hdiff_op, ← hinter2, (observerBacksteppingEquivL2 o₂).symm_apply_apply, coupledOp_apply,
      laplacianNeumann_apply, hq2_N_eq]

/-- The unique closed-loop output-feedback $C_0$-semigroup on `OutputFeedbackState`, obtained by
similarity conjugation of `outputFeedbackTargetSemigroup` along
`(outputFeedbackCoordEquiv c₂ o₂).symm`. -/
def outputFeedbackSemigroup (ρ α β γ c₂ o₂ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    TauCeti.Semigroups.StronglyContinuousSemigroup OutputFeedbackState :=
  (outputFeedbackTargetSemigroup ρ α β γ c₂ o₂ hγ ho₂γ).similar
    (outputFeedbackCoordEquiv c₂ o₂).symm

theorem outputFeedbackSemigroup_def (ρ α β γ c₂ o₂ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    outputFeedbackSemigroup ρ α β γ c₂ o₂ hγ ho₂γ =
      (outputFeedbackTargetSemigroup ρ α β γ c₂ o₂ hγ ho₂γ).similar
        (outputFeedbackCoordEquiv c₂ o₂).symm := by
  rfl

@[simp]
theorem outputFeedbackSemigroup_generator (ρ α β γ c₂ o₂ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    (outputFeedbackSemigroup ρ α β γ c₂ o₂ hγ ho₂γ).generator =
      outputFeedbackOp ρ α β γ c₂ o₂ hγ ho₂γ := by
  let T := outputFeedbackTargetSemigroup ρ α β γ c₂ o₂ hγ ho₂γ
  let e := (outputFeedbackCoordEquiv c₂ o₂).symm
  have hdom : (outputFeedbackSemigroup ρ α β γ c₂ o₂ hγ ho₂γ).generator.domain =
      (outputFeedbackOp ρ α β γ c₂ o₂ hγ ho₂γ).domain := by
    rw [outputFeedbackOp_domain]
    ext z
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain, outputFeedbackSemigroup,
      TauCeti.Semigroups.StronglyContinuousSemigroup.mem_similar_domain_iff,
      ← T.generator_domain, outputFeedbackTargetSemigroup_generator, outputFeedbackTargetOp_domain]
    change outputFeedbackCoordEquiv c₂ o₂ z ∈ outputFeedbackTargetDomain c₂ o₂ ↔
      z ∈ outputFeedbackDomain c₂ o₂
    exact outputFeedbackCoordEquiv_mem_targetDomain_iff c₂ o₂ z
  refine LinearPMap.ext hdom fun z hz1 hz2 => ?_
  have hz_dom : z ∈ (T.similar e).domain := by
    rwa [← TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]
  change (T.similar e).generator ⟨z, hz1⟩ = outputFeedbackOp ρ α β γ c₂ o₂ hγ ho₂γ ⟨z, hz2⟩
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.similar_generator_apply T e hz_dom]
  apply (outputFeedbackCoordEquiv c₂ o₂).injective
  have he_symm : e.symm = outputFeedbackCoordEquiv c₂ o₂ := ContinuousLinearEquiv.symm_symm _
  have hz_mem : z ∈ outputFeedbackDomain c₂ o₂ := by
    rwa [← outputFeedbackOp_domain ρ α β γ c₂ o₂ hγ ho₂γ]
  have hz_back : outputFeedbackCoordEquiv c₂ o₂ z ∈
      (outputFeedbackTargetOp ρ α β γ c₂ o₂ hγ ho₂γ).domain := by
    rw [outputFeedbackTargetOp_domain]
    exact (outputFeedbackCoordEquiv_mem_targetDomain_iff c₂ o₂ z).mpr hz_mem
  have hgen_T : T.generator ⟨e.symm z, by
      rw [T.generator_domain]; exact (T.mem_similar_domain_iff e z).mp hz_dom⟩ =
      outputFeedbackTargetOp ρ α β γ c₂ o₂ hγ ho₂γ ⟨outputFeedbackCoordEquiv c₂ o₂ z, hz_back⟩ := by
    have hmem1 : e.symm z ∈ T.generator.domain := by
      rw [T.generator_domain]; exact (T.mem_similar_domain_iff e z).mp hz_dom
    have hmem2 : e.symm z ∈ (outputFeedbackTargetOp ρ α β γ c₂ o₂ hγ ho₂γ).domain := by
      rw [← outputFeedbackTargetSemigroup_generator ρ α β γ c₂ o₂ hγ ho₂γ]; exact hmem1
    have h1 := linearPMap_congr_apply_of
      (outputFeedbackTargetSemigroup_generator ρ α β γ c₂ o₂ hγ ho₂γ) hmem1 hmem2
    have heq : (⟨e.symm z, hmem2⟩ : (outputFeedbackTargetOp ρ α β γ c₂ o₂ hγ ho₂γ).domain) =
        ⟨outputFeedbackCoordEquiv c₂ o₂ z, hz_back⟩ := by
      ext1; simp [he_symm]
    rwa [heq] at h1
  rw [show e (T.generator _) = (outputFeedbackCoordEquiv c₂ o₂).symm (T.generator _) from rfl,
    ContinuousLinearEquiv.apply_symm_apply, hgen_T,
    outputFeedbackCoordEquiv_intertwines_outputFeedbackOp ρ α β γ c₂ o₂ hγ ho₂γ hz_mem]

/-- Existence and uniqueness of the closed-loop output-feedback $C_0$-semigroup generated by
`outputFeedbackOp`. -/
theorem existsUnique_outputFeedbackSemigroup (ρ α β γ c₂ o₂ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    ∃! S : TauCeti.Semigroups.StronglyContinuousSemigroup OutputFeedbackState,
      S.generator = outputFeedbackOp ρ α β γ c₂ o₂ hγ ho₂γ :=
  ⟨outputFeedbackSemigroup ρ α β γ c₂ o₂ hγ ho₂γ,
    outputFeedbackSemigroup_generator ρ α β γ c₂ o₂ hγ ho₂γ,
    fun _ hS => TauCeti.Semigroups.StronglyContinuousSemigroup.eq_of_generator_eq
      (hS.trans (outputFeedbackSemigroup_generator ρ α β γ c₂ o₂ hγ ho₂γ).symm)⟩

/-- Classical $H^2(0, 1)$ closed-loop PDE solution for output feedback: for every initial pair
$z_0 = (w_0, \hat{w}_0) \in \mathrm{outputFeedbackDomain}\;c_2\;o_2$, the semigroup orbit
$(w(t), \hat{w}(t)) = S_{\mathrm{of}}(t) z_0$ together with elliptic states $v(t), \hat{v}(t)$
satisfies the plant equations, the two-measurement observer equations, and the estimated-state
boundary feedback law $u(t) = \int_0^1 k_x^a(c_2; 1, y)\,\hat{w}(y, t)\,dy +
k^a(c_2; 1, 1)\,\hat{w}(1, t)$ for all $t \ge 0$. -/
theorem outputFeedback_classicalPDESolution (ρ α β γ c₂ o₂ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (ho₂γ : ∀ n : ℕ, o₂ + γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    {z₀ : OutputFeedbackState} (hz₀ : z₀ ∈ outputFeedbackDomain c₂ o₂) :
    let S := outputFeedbackSemigroup ρ α β γ c₂ o₂ hγ ho₂γ
    let z : ℝ → OutputFeedbackState := fun t => S.realOperator t z₀
    let w : ℝ → L2Unit := fun t => (z t).fst
    let wHat : ℝ → L2Unit := fun t => (z t).snd
    z 0 = z₀ ∧
    (∀ t : ℝ, 0 ≤ t →
      ∃ (hz_mem : z t ∈ outputFeedbackDomain c₂ o₂),
      let p : H2Unit × H2Unit :=
        ((outputFeedbackH2Equiv c₂ o₂).symm ⟨z t, hz_mem⟩ : H2Unit × H2Unit)
      let v : L2Unit := outputFeedbackPlantEllipticL2 β γ hγ (w t)
      let vHat : L2Unit := outputFeedbackEstEllipticL2 β γ o₂ hγ ho₂γ (z t)
      let vH2 : H2Unit :=
        (neumannH2Equiv.symm ⟨v, outputFeedbackPlantEllipticL2_mem_neumannDomain β γ hγ (w t)⟩ :
          H2Unit)
      let evH2 : H2Unit :=
        ((obs2RobinH2Equiv o₂).symm
          ⟨outputFeedbackErrEllipticL2 β γ o₂ ho₂γ (z t),
            outputFeedbackErrEllipticL2_mem_obs2ErrDomain β γ o₂ ho₂γ (z t)⟩ : H2Unit)
      let vHatH2 : H2Unit := vH2 - evH2
      let u : ℝ := (∫ y in (0 : ℝ)..1, pderivX (kernelKa c₂) 1 y * (wHat t : ℝ → ℝ) y) +
        kernelKa c₂ 1 1 * evalH1 (toH1 p.2) 1 (right_mem_Icc.2 zero_le_one)
      TauCeti.Wkp.value 2 p.1 = w t ∧
      TauCeti.Wkp.value 2 p.2 = wHat t ∧
      TauCeti.Wkp.value 2 vH2 = v ∧
      TauCeti.Wkp.value 2 vHatH2 = vHat ∧
      HasDerivWithinAt w (secondDerivL p.1 - ρ • w t + α • v) (Set.Ici 0) t ∧
      HasDerivWithinAt wHat
        (secondDerivL p.2 - ρ • wHat t + α • vHat +
          (evalH1 (toH1 p.1) 1 (right_mem_Icc.2 zero_le_one) -
            evalH1 (toH1 p.2) 1 (right_mem_Icc.2 zero_le_one)) • obs2InjectionL2 o₂)
        (Set.Ici 0) t ∧
      secondDerivL vH2 - γ • v + β • w t = 0 ∧
      secondDerivL vHatH2 - γ • vHat + β • wHat t +
        (evalH1 (toH1 vH2) 1 (right_mem_Icc.2 zero_le_one) -
          evalH1 (toH1 vHatH2) 1 (right_mem_Icc.2 zero_le_one)) • obs2InjectionL2 o₂ = 0 ∧
      neumannTraceL p.1 = (0, u) ∧
      neumannTraceL vH2 = (0, 0) ∧
      neumannTraceL p.2 =
        (0, u + obs2BdryGain o₂ *
          (evalH1 (toH1 p.1) 1 (right_mem_Icc.2 zero_le_one) -
            evalH1 (toH1 p.2) 1 (right_mem_Icc.2 zero_le_one))) ∧
      neumannTraceL vHatH2 =
        (0, obs2BdryGain o₂ *
          (evalH1 (toH1 vH2) 1 (right_mem_Icc.2 zero_le_one) -
            evalH1 (toH1 vHatH2) 1 (right_mem_Icc.2 zero_le_one)))) := by
  intro S z w wHat
  have hz₀S : z₀ ∈ S.domain := by
    rw [← S.generator_domain, outputFeedbackSemigroup_generator, outputFeedbackOp_domain]
    exact hz₀
  refine ⟨S.realOperator_zero_apply z₀, fun t ht => ?_⟩
  have hz_mem : z t ∈ outputFeedbackDomain c₂ o₂ := by
    have hm := S.realOperator_mem_domain (s := t) hz₀S
    rwa [← S.generator_domain, outputFeedbackSemigroup_generator, outputFeedbackOp_domain] at hm
  refine ⟨hz_mem, ?_⟩
  dsimp only
  set p : H2Unit × H2Unit :=
    ((outputFeedbackH2Equiv c₂ o₂).symm ⟨z t, hz_mem⟩ : H2Unit × H2Unit)
  have hp_val : valH2ProdCLM p = z t :=
    valH2ProdCLM_coe_outputFeedbackH2Equiv_symm c₂ o₂ ⟨z t, hz_mem⟩
  have hp1_val : TauCeti.Wkp.value 2 p.1 = w t := by
    dsimp only [w]; rw [← hp_val, valH2ProdCLM_apply_fst]
  have hp2_val : TauCeti.Wkp.value 2 p.2 = wHat t := by
    dsimp only [wHat]; rw [← hp_val, valH2ProdCLM_apply_snd]
  have hp_tr := (mem_outputFeedbackH2Submodule_iff c₂ o₂ p).mp
    ((outputFeedbackH2Equiv c₂ o₂).symm ⟨z t, hz_mem⟩).property
  have hell := outputFeedback_elliptic_recovery β γ o₂ hγ ho₂γ (z t)
  dsimp only at hell
  have hderiv_z := S.realOperator_hasDerivWithinAt_Ici ⟨z₀, hz₀S⟩ ht
  have hgen_eq : S.generator ⟨z t, by
      rw [S.generator_domain]; exact S.realOperator_mem_domain hz₀S⟩ =
      outputFeedbackOp ρ α β γ c₂ o₂ hγ ho₂γ ⟨z t, by
        rw [outputFeedbackOp_domain]; exact hz_mem⟩ :=
    linearPMap_congr_apply_of (outputFeedbackSemigroup_generator ρ α β γ c₂ o₂ hγ ho₂γ) _ _
  rw [hgen_eq, outputFeedbackOp_apply] at hderiv_z
  have hderiv_w : HasDerivWithinAt w
      (secondDerivL p.1 - ρ • w t + α • outputFeedbackPlantEllipticL2 β γ hγ (w t))
      (Set.Ici 0) t := by
    have h1 := (WithLp.fstL 2 ℝ L2Unit L2Unit).hasFDerivAt.comp_hasDerivWithinAt t hderiv_z
    simpa only [Function.comp_def, WithLp.fstL_apply, WithLp.toLp_fst] using h1
  have hderiv_wHat : HasDerivWithinAt wHat
      (secondDerivL p.2 - ρ • wHat t +
        α • outputFeedbackEstEllipticL2 β γ o₂ hγ ho₂γ (z t) +
        (evalH1 (toH1 p.1) 1 (right_mem_Icc.2 zero_le_one) -
          evalH1 (toH1 p.2) 1 (right_mem_Icc.2 zero_le_one)) • obs2InjectionL2 o₂)
      (Set.Ici 0) t := by
    have h2 := (WithLp.sndL 2 ℝ L2Unit L2Unit).hasFDerivAt.comp_hasDerivWithinAt t hderiv_z
    simpa only [Function.comp_def, WithLp.sndL_apply, WithLp.toLp_snd] using h2
  have hctrl : ctrlFeedbackFunctional c₂ (toH1 p.2) =
      (∫ y in (0 : ℝ)..1, pderivX (kernelKa c₂) 1 y * (wHat t : ℝ → ℝ) y) +
        kernelKa c₂ 1 1 * evalH1 (toH1 p.2) 1 (right_mem_Icc.2 zero_le_one) := by
    have hval_h1 : TauCeti.W1p.value (toH1 p.2) = wHat t := by
      rw [← valH1_def, valH1_toH1, hp2_val]
    have hfb := ctrlFeedbackFunctional_eq_integral c₂ (toH1 p.2)
    rwa [hval_h1] at hfb
  have htr_p1 : neumannTraceL p.1 =
      (0, (∫ y in (0 : ℝ)..1, pderivX (kernelKa c₂) 1 y * (wHat t : ℝ → ℝ) y) +
        kernelKa c₂ 1 1 * evalH1 (toH1 p.2) 1 (right_mem_Icc.2 zero_le_one)) :=
    Prod.ext hp_tr.1 (hp_tr.2.1.trans hctrl)
  have htr_p2 : neumannTraceL p.2 =
      (0, ((∫ y in (0 : ℝ)..1, pderivX (kernelKa c₂) 1 y * (wHat t : ℝ → ℝ) y) +
        kernelKa c₂ 1 1 * evalH1 (toH1 p.2) 1 (right_mem_Icc.2 zero_le_one)) +
        obs2BdryGain o₂ *
          (evalH1 (toH1 p.1) 1 (right_mem_Icc.2 zero_le_one) -
            evalH1 (toH1 p.2) 1 (right_mem_Icc.2 zero_le_one))) :=
    Prod.ext hp_tr.2.2.1 (by rw [hp_tr.2.2.2, hctrl])
  exact ⟨hp1_val, hp2_val, hell.1, hell.2.1, hderiv_w, hderiv_wHat, hell.2.2.1, hell.2.2.2.2.1,
    htr_p1, hell.2.2.2.1, htr_p2, hell.2.2.2.2.2⟩

end Papers.arxiv_2309_00093

end
