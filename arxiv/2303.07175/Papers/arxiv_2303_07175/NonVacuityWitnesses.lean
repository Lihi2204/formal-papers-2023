/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Mielke, "Non-equilibrium steady
   states as saddle points and EDP-convergence for slow-fast gradient systems",
   arXiv:2303.07175, https://arxiv.org/abs/2303.07175, DOI: https://doi.org/10.1063/5.0149910.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07175.Basic
public import Papers.arxiv_2303_07175.SaddleExamples
public import Papers.arxiv_2303_07175.ConstrainedSaddle
public import Papers.arxiv_2303_07175.BERStructure
public import Papers.arxiv_2303_07175.SlowFastReduction
public import Papers.arxiv_2303_07175.SlowFastApplications
public import Papers.arxiv_2303_07175.MembranePDE
public import Papers.arxiv_2303_07175.MembraneRDS
public import Papers.arxiv_2303_07175.MembraneApplications
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

/-!
# Unconditional Non-Vacuity Witnesses on Non-Degenerate Carriers

Constructs concrete, non-degenerate, unconditional joint-hypothesis witnesses (with zero unproved
`: Prop` input binders, on `EuclideanSpace ℝ (Fin 2)` and non-constant membrane coefficients on
`[-1, 1]`) for all headline predicates, classes, existence theorems, and slow-fast / membrane
BER reductions in `Papers.arxiv_2303_07175`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2303_07175

private lemma ofLp_neg_apply {n : ℕ} (x : PiLp 2 (fun _ : Fin n ↦ ℝ)) (i : Fin n) :
    (-x).ofLp i = -x.ofLp i := rfl

private lemma ofLp_add_apply {n : ℕ} (x y : PiLp 2 (fun _ : Fin n ↦ ℝ)) (i : Fin n) :
    (x + y).ofLp i = x.ofLp i + y.ofLp i := rfl

private lemma ofLp_smul_apply {n : ℕ} (c : ℝ) (x : PiLp 2 (fun _ : Fin n ↦ ℝ)) (i : Fin n) :
    (c • x).ofLp i = c * x.ofLp i := rfl

private lemma norm_sq_hasFDerivAt_toDual {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (x : E) :
    HasFDerivAt (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
      (InnerProductSpace.toDual ℝ E x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem : (fun h : E ↦ (1 / 2 : ℝ) * ‖x + h‖ ^ 2 - (1 / 2 : ℝ) * ‖x‖ ^ 2 -
      (InnerProductSpace.toDual ℝ E x) h) = fun h : E ↦ (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
    ext h
    rw [norm_add_sq_real, InnerProductSpace.toDual_apply_apply]
    ring
  rw [hrem, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : E) (mul_pos two_pos hc)] with h hh
  rw [mem_ball_zero_iff] at hh
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    (1 / 2 : ℝ) * ‖h‖ ^ 2 = (1 / 2 : ℝ) * ‖h‖ * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)

private lemma tendsto_norm_sq_cobounded {E : Type*} [NormedAddCommGroup E]
    (c : ℝ) (hc : 0 < c) (d : ℝ) :
    Tendsto (fun x : E ↦ c * ‖x‖ ^ 2 + d) (Bornology.cobounded E) atTop := by
  have hpow : Tendsto (fun r : ℝ ↦ r ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hmul : Tendsto (fun r : ℝ ↦ c * r ^ 2) atTop atTop :=
    hpow.const_mul_atTop hc
  have hadd : Tendsto (fun r : ℝ ↦ c * r ^ 2 + d) atTop atTop :=
    tendsto_atTop_add_const_right atTop d hmul
  exact hadd.comp (tendsto_norm_cobounded_atTop (E := E))

private lemma tendsto_norm_sq_cobounded_inf {E : Type*} [NormedAddCommGroup E]
    (S : Set E) (c : ℝ) (hc : 0 < c) (d : ℝ) :
    Tendsto (fun x : E ↦ c * ‖x‖ ^ 2 + d) (Bornology.cobounded E ⊓ principal S) atTop :=
  (tendsto_norm_sq_cobounded c hc d).mono_left inf_le_left

private lemma strictConvexOn_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    StrictConvexOn ℝ Set.univ (fun u : E ↦ ‖u‖ ^ 2) := by
  have hstrong : StrongConvexOn Set.univ 2 (fun u : E ↦ ‖u‖ ^ 2) := by
    rw [strongConvexOn_iff_convex]
    have hzero : (fun u : E ↦ ‖u‖ ^ 2 - (2 : ℝ) / 2 * ‖u‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
      ext u; ring
    rw [hzero]
    exact convexOn_const 0 convex_univ
  exact hstrong.strictConvexOn (by norm_num)

private lemma strictConvexOn_half_norm_sq_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S : Set E} (hS : Convex ℝ S) (d : ℝ) :
    StrictConvexOn ℝ S (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + d) := by
  refine ⟨hS, fun x _ y _ hne a b ha hb hab ↦ ?_⟩
  have h := (strictConvexOn_norm_sq (E := E)).2 (mem_univ x) (mem_univ y) hne ha hb hab
  have hd : a * d + b * d = d := by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul] at h ⊢
  linarith

private def hilbertDualInv (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : StrongDual ℝ H →L[ℝ] H :=
  (InnerProductSpace.toDual ℝ H).symm.toContinuousLinearEquiv.toContinuousLinearMap

private lemma hilbertDualInv_apply_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (ξ₁ ξ₂ : StrongDual ℝ H) :
    ξ₁ (hilbertDualInv H ξ₂) = inner ℝ (hilbertDualInv H ξ₁) (hilbertDualInv H ξ₂) := by
  have h : (InnerProductSpace.toDual ℝ H (hilbertDualInv H ξ₁)) (hilbertDualInv H ξ₂) =
      inner ℝ (hilbertDualInv H ξ₁) (hilbertDualInv H ξ₂) :=
    InnerProductSpace.toDual_apply_apply
  have h1 : InnerProductSpace.toDual ℝ H (hilbertDualInv H ξ₁) = ξ₁ :=
    (InnerProductSpace.toDual ℝ H).apply_symm_apply ξ₁
  simpa [h1] using h

private lemma hilbertDualInv_symm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (ξ₁ ξ₂ : StrongDual ℝ H) :
    ξ₁ (hilbertDualInv H ξ₂) = ξ₂ (hilbertDualInv H ξ₁) := by
  rw [hilbertDualInv_apply_eq, hilbertDualInv_apply_eq, real_inner_comm]

private lemma hilbertDualInv_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (ξ : StrongDual ℝ H) :
    0 ≤ ξ (hilbertDualInv H ξ) := by
  rw [hilbertDualInv_apply_eq]
  exact real_inner_self_nonneg

/-- Unconditional non-degenerate witness on `X = Y = EuclideanSpace ℝ (Fin 2)` inhabiting
`IsDissipPotential`, `IsPortGradFlow` (with explicit power balance), `IsNESSEqn`, `IsNESS` (with
strictly positive dissipation `ηBar yBar = 5 > 0`), `IsGlobalSaddle`, `IsConstrainedSaddle`,
and `IsNullConstrainedSaddle`. -/
theorem pgs_ness_nonvacuity_witness :
    let X := EuclideanSpace ℝ (Fin 2)
    let K : StrongDual ℝ X →L[ℝ] X :=
      (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap
    let R : X → X → EReal := quadBlockR K
    let DE : X → StrongDual ℝ X := fun u ↦ InnerProductSpace.toDual ℝ X u
    let P : X →L[ℝ] X := ContinuousLinearMap.id ℝ X
    let uTraj : ℝ → X := fun t ↦ Real.exp (-t) • !₂[1, 2]
    let uTraj' : ℝ → X := fun t ↦ (-Real.exp (-t)) • !₂[1, 2]
    let yTraj : ℝ → X := fun _ ↦ 0
    let ηTraj : ℝ → StrongDual ℝ X := fun t ↦ -DE (uTraj t)
    let uBar : X := !₂[1, 2]
    let yBar : X := !₂[-1, -2]
    let ηBar : StrongDual ℝ X := InnerProductSpace.toDual ℝ X !₂[-1, -2]
    IsDissipPotential R ∧
      IsPortGradFlow R DE P uTraj uTraj' yTraj ηTraj ∧
      IsNESSEqn R DE P uBar yBar ηBar ∧
      IsNESS R DE P uBar ∧
      0 < ηBar yBar ∧
      IsGlobalSaddle (bFun R DE) 0 0 ∧
      IsConstrainedSaddle R DE P ηBar uBar (-DE uBar) ∧
      IsNullConstrainedSaddle R DE P ηBar uBar (-DE uBar) := by
  intro X K R DE P uTraj uTraj' yTraj ηTraj uBar yBar ηBar
  have hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) :=
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
  have hKsym : ∀ ξ η : StrongDual ℝ X, ξ (K η) = η (K ξ) :=
    fun ξ η ↦ hilbertDualInv_symm ξ η
  have hKpos : ∀ ξ : StrongDual ℝ X, 0 ≤ ξ (K ξ) :=
    fun ξ ↦ hilbertDualInv_nonneg ξ
  have hR : IsDissipPotential R := isDissipPotential_quadBlockR hKpos
  have hsub_iff := mem_subdifferential_dissipConj_quadBlockR_iff hX hKsym hKpos
  have hK_toDual : ∀ x : X, K (InnerProductSpace.toDual ℝ X x) = x := fun x ↦
    (InnerProductSpace.toDual ℝ X).symm_apply_apply x
  have hflow : IsPortGradFlow R DE P uTraj uTraj' yTraj ηTraj := by
    intro t
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      have hcomp := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      have hmul : Real.exp (-t) * -1 = -Real.exp (-t) := by ring
      rwa [hmul] at hcomp
    have hderiv : HasDerivAt uTraj (uTraj' t) t := hexp.smul_const !₂[1, 2]
    have hmem : uTraj' t + P (yTraj t) ∈
        TauCeti.subdifferential TauCeti.strongDualPairing.flip
          (dissipConj R (uTraj t)) (-DE (uTraj t)) := by
      rw [hsub_iff]
      simp only [yTraj, map_zero, add_zero, DE, map_neg, hK_toDual, uTraj', uTraj, neg_smul]
    have hport : ContinuousLinearMap.precomp ℝ P (DE (uTraj t)) = -ηTraj t := by
      ext x; simp [P, ηTraj]
    exact ⟨hderiv, hmem, hport⟩
  have heqn : IsNESSEqn R DE P uBar yBar ηBar := by
    refine ⟨?_, ?_⟩
    · rw [hsub_iff]
      simp only [P, ContinuousLinearMap.id_apply, DE, map_neg, hK_toDual]
      refine PiLp.ext fun i ↦ ?_
      fin_cases i <;>
        · rw [ofLp_neg_apply]
          simp [uBar, yBar]
    · ext x
      simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply, P,
        ContinuousLinearMap.id_apply, DE, ηBar, neg_apply, InnerProductSpace.toDual_apply_apply]
      rw [← inner_neg_left]
      congr 1
      refine PiLp.ext fun i ↦ ?_
      fin_cases i <;>
        · rw [ofLp_neg_apply]
          simp [uBar]
  have hpos_dissip : 0 < ηBar yBar := by
    have hval : ηBar yBar = 5 := by
      dsimp only [ηBar, yBar]
      rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
      simp [Fin.sum_univ_two]
      norm_num
    linarith
  have hness : IsNESS R DE P uBar := ⟨yBar, ηBar, heqn, hpos_dissip.ne'⟩
  have hsaddle_glob : IsGlobalSaddle (bFun R DE) 0 0 := by
    intro u ξ
    simp only [bFun_apply, R, dissipConj_quadBlockR hX hKpos, DE, map_zero, neg_zero, mul_zero,
      EReal.coe_zero, sub_zero, zero_sub, neg_apply, map_neg, neg_neg]
    exact ⟨EReal.coe_nonpos.mpr (neg_nonpos.mpr (mul_nonneg (by norm_num) (hKpos (DE u)))),
      EReal.coe_nonneg.mpr (mul_nonneg (by norm_num) (hKpos ξ))⟩
  have hcsad : IsConstrainedSaddle R DE P ηBar uBar (-DE uBar) := by
    refine ⟨heqn.2, ?_, fun u hu ξ hξ ↦ ?_⟩
    · ext x
      simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply, P,
        ContinuousLinearMap.id_apply, neg_apply, DE, ηBar, InnerProductSpace.toDual_apply_apply]
      rw [← inner_neg_left]
      congr 1
      refine PiLp.ext fun i ↦ ?_
      fin_cases i <;>
        · rw [ofLp_neg_apply]
          simp [uBar]
    · have hu_eq : u = uBar := by
        apply (InnerProductSpace.toDual ℝ X).injective
        have hu' : DE u = -ηBar := by ext x; simpa [P] using congrArg (fun f ↦ f x) hu
        have huBar' : DE uBar = -ηBar := by
          ext x; simpa [P] using congrArg (fun f ↦ f x) heqn.2
        exact hu'.trans huBar'.symm
      have hξ_eq : ξ = -DE uBar := by
        ext x
        have hξ' : ξ x = ηBar x := by simpa [P] using congrArg (fun f ↦ f x) hξ
        have hDE' : (-DE uBar) x = ηBar x := by
          have := congrArg (fun f ↦ f x) heqn.2
          simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply, P,
            ContinuousLinearMap.id_apply, neg_apply] at this ⊢
          linarith
        exact hξ'.trans hDE'.symm
      subst hu_eq hξ_eq
      exact ⟨le_rfl, le_rfl⟩
  have hb_zero : bFun R DE uBar (-DE uBar) = 0 := by
    rw [bFun_apply, dissipConj_quadBlockR hX hKpos, ← EReal.coe_sub, sub_self, EReal.coe_zero]
  exact ⟨hR, hflow, heqn, hness, hpos_dissip, hsaddle_glob, hcsad, ⟨hcsad, hb_zero⟩⟩

/-- Unconditional joint-hypothesis witness on `X = EuclideanSpace ℝ (Fin 4)` and
`Y = EuclideanSpace ℝ (Fin 2)` satisfying all hypotheses of
`existsUnique_isConstrainedSaddle`, `isNullConstrainedSaddle_of_surjective_deriv`, and
`isNESSEqn_of_surjective_deriv` for nonzero port forcing `η = toDual !₂[1, -2]`. -/
theorem constrainedSaddle_existence_nonvacuity_witness :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let X := EuclideanSpace ℝ (Fin 4)
    let K : StrongDual ℝ X →L[ℝ] X :=
      (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap
    let R : X → X → EReal := quadBlockR K
    let DE : X → StrongDual ℝ X := fun u ↦ InnerProductSpace.toDual ℝ X u
    let P : E2 →L[ℝ] X :=
      LinearMap.toContinuousLinearMap
        { toFun := fun y ↦ !₂[y 0, y 1, 0, 0]
          map_add' := fun a b ↦ PiLp.ext fun i ↦ by
            fin_cases i
            · rfl
            · rfl
            · rw [ofLp_add_apply]; symm; rw [ofLp_add_apply]; simp
            · rw [ofLp_add_apply]; symm; rw [ofLp_add_apply]; simp
          map_smul' := fun c a ↦ PiLp.ext fun i ↦ by
            fin_cases i
            · rfl
            · rfl
            · rw [ofLp_smul_apply]; symm; rw [ofLp_smul_apply]; simp
            · rw [ofLp_smul_apply]; symm; rw [ofLp_smul_apply]; simp }
    let η : StrongDual ℝ E2 := InnerProductSpace.toDual ℝ E2 !₂[1, -2]
    IsDissipPotential R ∧
      IsClosed (P.range : Set X) ∧
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) ∧
      (∀ u ξ, dissipConj R u ξ ≠ ⊤) ∧
      Function.Surjective DE ∧
      ({u : X | ContinuousLinearMap.precomp ℝ P (DE u) = -η}).Nonempty ∧
      IsClosed {u : X | ContinuousLinearMap.precomp ℝ P (DE u) = -η} ∧
      (∃ (uBar v : X) (y : E2), P y = v ∧ IsNESSEqn R DE P uBar y η ∧
        IsNESS R DE P uBar ∧ IsNullConstrainedSaddle R DE P η uBar (-DE uBar)) := by
  intro E2 X K R DE P η
  have hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) :=
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
  have hKsym : ∀ ξ₁ ξ₂ : StrongDual ℝ X, ξ₁ (K ξ₂) = ξ₂ (K ξ₁) :=
    fun ξ₁ ξ₂ ↦ hilbertDualInv_symm ξ₁ ξ₂
  have hK_toDual : ∀ x : X, K (InnerProductSpace.toDual ℝ X x) = x := fun x ↦
    (InnerProductSpace.toDual ℝ X).symm_apply_apply x
  have hKpos : ∀ ξ : StrongDual ℝ X, 0 ≤ ξ (K ξ) :=
    fun ξ ↦ hilbertDualInv_nonneg ξ
  have hK_norm : ∀ ξ : StrongDual ℝ X, ξ (K ξ) = ‖K ξ‖ ^ 2 := fun ξ ↦ by
    change ξ (hilbertDualInv X ξ) = ‖hilbertDualInv X ξ‖ ^ 2
    rw [hilbertDualInv_apply_eq ξ ξ, real_inner_self_eq_norm_sq]
  have hR : IsDissipPotential R := isDissipPotential_quadBlockR hKpos
  have hsub_iff := mem_subdifferential_dissipConj_quadBlockR_iff hX hKsym hKpos
  have hP_closed : IsClosed (P.range : Set X) := P.range.isClosed_of_finiteDimensional
  have hfin : ∀ u ξ, dissipConj R u ξ ≠ ⊤ := fun u ξ ↦ by
    rw [dissipConj_quadBlockR hX hKpos]; exact EReal.coe_ne_top _
  have hDE_surj : Function.Surjective DE := (InnerProductSpace.toDual ℝ X).surjective
  let U₀ : Set X := {u : X | ContinuousLinearMap.precomp ℝ P (DE u) = -η}
  let V₀ : Set (StrongDual ℝ X) := {ξ : StrongDual ℝ X | ContinuousLinearMap.precomp ℝ P ξ = η}
  have hU₀_eq : U₀ = {u : X | u 0 = -1 ∧ u 1 = 2} := by
    ext u
    dsimp only [U₀, X, E2, Set.mem_ofPred_eq, DE, η]
    rw [ContinuousLinearMap.ext_iff]
    simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply, neg_apply,
      InnerProductSpace.toDual_apply_apply]
    have hinner4 : ∀ y : E2, inner ℝ u (P y) = u 0 * y 0 + u 1 * y 1 := fun y ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_four]
      have hp0 : (P y).ofLp 0 = y.ofLp 0 := rfl
      have hp1 : (P y).ofLp 1 = y.ofLp 1 := rfl
      have hp2 : (P y).ofLp 2 = 0 := rfl
      have hp3 : (P y).ofLp 3 = 0 := rfl
      simp only [hp0, hp1, hp2, hp3, RCLike.inner_apply, conj_trivial, zero_mul, add_zero]
      ring
    have hinner2 : ∀ y : E2, inner ℝ (!₂[1, -2] : E2) y = y 0 - 2 * y 1 := fun y ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    simp_rw [hinner4, hinner2]
    constructor
    · intro h
      have h0 := h !₂[1, 0]
      have h1 := h !₂[0, 1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hu0, hu1⟩ y
      rw [hu0, hu1]
      ring
  have hU₀_ne : U₀.Nonempty :=
    ⟨!₂[-1, 2, 0, 0], by rw [hU₀_eq]; dsimp [Set.mem_ofPred_eq]; norm_num⟩
  have hU₀_closed : IsClosed U₀ :=
    isClosed_singleton.preimage ((ContinuousLinearMap.precomp ℝ P).continuous.comp
      (InnerProductSpace.toDual ℝ X).continuous)
  have hU₀_conv : Convex ℝ U₀ := by
    rw [hU₀_eq]
    rintro u ⟨hu0, hu1⟩ v ⟨hv0, hv1⟩ a b _ _ hab
    change a * u 0 + b * v 0 = -1 ∧ a * u 1 + b * v 1 = 2
    exact ⟨by rw [hu0, hv0]; linarith, by rw [hu1, hv1]; linarith⟩
  have hV₀_conv : Convex ℝ V₀ := fun ξ₁ h₁ ξ₂ h₂ a b _ _ hab ↦ by
    change ContinuousLinearMap.precomp ℝ P (a • ξ₁ + b • ξ₂) = η
    rw [map_add, map_smul, map_smul, h₁, h₂, ← add_smul, hab, one_smul]
  have hb_toReal (u : X) (ξ : StrongDual ℝ X) :
      (bFun R DE u ξ).toReal = (1 / 2 : ℝ) * ‖K ξ‖ ^ 2 - (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
    rw [bFun_apply, dissipConj_quadBlockR hX hKpos, dissipConj_quadBlockR hX hKpos,
      ← EReal.coe_sub, EReal.toReal_coe, hK_norm,
      show -DE u = InnerProductSpace.toDual ℝ X (-u) from
        (map_neg (InnerProductSpace.toDual ℝ X) u).symm,
      hK_norm, hK_toDual, norm_neg]
  have hlsc_u : ∀ ξ ∈ V₀, LowerSemicontinuousOn (fun u ↦ -(bFun R DE u ξ).toReal) U₀ := by
    intro ξ _
    have hcont : Continuous (fun u : X ↦ -(bFun R DE u ξ).toReal) := by
      simp_rw [hb_toReal]
      exact (continuous_const.sub (continuous_const.mul (continuous_norm.pow 2))).neg
    exact hcont.continuousOn.lowerSemicontinuousOn
  have hsconv_u : ∀ ξ ∈ V₀, StrictConvexOn ℝ U₀ (fun u ↦ -(bFun R DE u ξ).toReal) := by
    intro ξ _
    have heq : (fun u : X ↦ -(bFun R DE u ξ).toReal) =
        fun u : X ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 + (-(1 / 2 : ℝ) * ‖K ξ‖ ^ 2) := by
      ext u; rw [hb_toReal]; ring
    rw [heq]
    exact strictConvexOn_half_norm_sq_add hU₀_conv _
  have hcoerc_u : ∀ ξ ∈ V₀,
      Tendsto (fun u ↦ -(bFun R DE u ξ).toReal) (Bornology.cobounded X ⊓ principal U₀) atTop := by
    intro ξ _
    have heq : (fun u : X ↦ -(bFun R DE u ξ).toReal) =
        fun u : X ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 + (-(1 / 2 : ℝ) * ‖K ξ‖ ^ 2) := by
      ext u; rw [hb_toReal]; ring
    rw [heq]
    exact tendsto_norm_sq_cobounded_inf U₀ (1 / 2) (by norm_num) _
  have hlsc_ξ : ∀ u ∈ U₀, LowerSemicontinuousOn (fun ξ ↦ (bFun R DE u ξ).toReal) V₀ := by
    intro u _
    have hcont : Continuous (fun ξ : StrongDual ℝ X ↦ (bFun R DE u ξ).toReal) := by
      simp_rw [hb_toReal]
      exact ((continuous_const.mul ((K.continuous.norm).pow 2)).sub continuous_const)
    exact hcont.continuousOn.lowerSemicontinuousOn
  have hsconv_ξ : ∀ u ∈ U₀, StrictConvexOn ℝ V₀ (fun ξ ↦ (bFun R DE u ξ).toReal) := by
    intro u _
    refine ⟨hV₀_conv, fun ξ₁ _ ξ₂ _ hne a b ha hb hab ↦ ?_⟩
    have hK_inj : Function.Injective K :=
      (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.injective
    have h := (strictConvexOn_norm_sq (E := X)).2
      (mem_univ (K ξ₁)) (mem_univ (K ξ₂)) (fun hk ↦ hne (hK_inj hk)) ha hb hab
    simp only [hb_toReal, smul_eq_mul, map_add, map_smul] at h ⊢
    have hu_sum : a * ((1 / 2 : ℝ) * ‖u‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖u‖ ^ 2) =
        (1 / 2 : ℝ) * ‖u‖ ^ 2 := by rw [← add_mul, hab, one_mul]
    linarith
  have hcoerc_ξ : ∀ u ∈ U₀, Tendsto (fun ξ ↦ (bFun R DE u ξ).toReal)
      (Bornology.cobounded (StrongDual ℝ X) ⊓ principal V₀) atTop := by
    intro u _
    have heq : (fun ξ : StrongDual ℝ X ↦ (bFun R DE u ξ).toReal) =
        fun ξ ↦ (1 / 2 : ℝ) * ‖K ξ‖ ^ 2 + (-(1 / 2 : ℝ) * ‖u‖ ^ 2) := by
      ext ξ; rw [hb_toReal]; ring
    rw [heq]
    have hK_norm_eq : ∀ ξ : StrongDual ℝ X, ‖K ξ‖ = ‖ξ‖ := fun ξ ↦
      (InnerProductSpace.toDual ℝ X).symm.norm_map ξ
    simp_rw [hK_norm_eq]
    exact tendsto_norm_sq_cobounded_inf V₀ (1 / 2) (by norm_num) _
  have hdiff : ∀ u : X, ∃ v : X, HasFDerivAt (fun ξ ↦ (dissipConj R u ξ).toReal)
      (NormedSpace.inclusionInDoubleDual ℝ X v) (-DE u) := by
    intro u
    refine ⟨K (-DE u), ?_⟩
    have heq : (fun ξ : StrongDual ℝ X ↦ (dissipConj R u ξ).toReal) =
        fun ξ ↦ (1 / 2 : ℝ) * ‖K ξ‖ ^ 2 := by
      ext ξ; rw [dissipConj_quadBlockR hX hKpos, EReal.toReal_coe, hK_norm]
    rw [heq]
    have hcomp := (norm_sq_hasFDerivAt_toDual (K (-DE u))).comp (-DE u) K.hasFDerivAt
    refine hcomp.congr_fderiv ?_
    ext ξ
    simp only [ContinuousLinearMap.comp_apply, NormedSpace.dual_def]
    rw [InnerProductSpace.toDual_apply_apply]
    change inner ℝ (hilbertDualInv X (-DE u)) (hilbertDualInv X ξ) = ξ (hilbertDualInv X (-DE u))
    rw [real_inner_comm]
    exact (hilbertDualInv_apply_eq ξ (-DE u)).symm
  obtain ⟨uBar, v, y, hy, heqn, hnull⟩ := isNESSEqn_of_surjective_deriv hR hP_closed hX hfin
    hDE_surj hU₀_ne hU₀_closed hlsc_u hsconv_u hcoerc_u hlsc_ξ hsconv_ξ hcoerc_ξ hdiff
  have hness : IsNESS R DE P uBar := by
    refine ⟨y, η, heqn, ?_⟩
    have huBar_mem : uBar ∈ U₀ := heqn.2
    rw [hU₀_eq] at huBar_mem
    have hv_eq : v = K (-DE uBar) := (hsub_iff uBar v (-DE uBar)).mp (hy ▸ heqn.1)
    have hPy0 : (P y) 0 = y 0 := rfl
    have hPy1 : (P y) 1 = y 1 := rfl
    have hy0 : y 0 = 1 := by
      have h0 := congrArg (fun z : X ↦ z 0) (hy.trans hv_eq)
      simp only [hPy0, DE, map_neg, hK_toDual] at h0
      have hu0 : uBar 0 = -1 := huBar_mem.1
      change y 0 = -uBar 0 at h0
      linarith
    have hy1 : y 1 = -2 := by
      have h1 := congrArg (fun z : X ↦ z 1) (hy.trans hv_eq)
      simp only [hPy1, DE, map_neg, hK_toDual] at h1
      have hu1 : uBar 1 = 2 := huBar_mem.2
      change y 1 = -uBar 1 at h1
      linarith
    have hval : η y = 5 := by
      dsimp only [η]
      rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
      simp [Fin.sum_univ_two, hy0, hy1]
      norm_num
    linarith
  exact ⟨hR, hP_closed, hX, hfin, hDE_surj, hU₀_ne, hU₀_closed,
    ⟨uBar, v, y, hy, heqn, hness, hnull⟩⟩

/-- Unconditional joint-hypothesis witness on `EuclideanSpace ℝ (Fin 2)` and
`EuclideanSpace ℝ (Fin 3)` for the Section 2.5 / Section 3 / Section 4 BER reduction theorems
`hasBERStructure_bFunRed`, `case1_hasBERStructure`, `case2_hasBERStructure`,
`quad_bFunRed_eq_bQuad`, and `react_case1_bFun_red_eq_ber` with non-zero off-diagonal coupling
`K_sf, K_fs ≠ 0`. -/
theorem ber_and_slowfast_nonvacuity_witness :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let K₀ : StrongDual ℝ E2 →L[ℝ] E2 :=
      (InnerProductSpace.toDual ℝ E2).symm.toContinuousLinearEquiv.toContinuousLinearMap
    let K_ss : StrongDual ℝ E2 →L[ℝ] E2 := (2 : ℝ) • K₀
    let K_ff : StrongDual ℝ E2 ≃L[ℝ] E2 :=
      (InnerProductSpace.toDual ℝ E2).symm.toContinuousLinearEquiv
    let A_s : E2 →L[ℝ] StrongDual ℝ E2 := (InnerProductSpace.toDual ℝ E2).toContinuousLinearMap
    let A_f : E2 →L[ℝ] StrongDual ℝ E2 :=
      (2 : ℝ) • (InnerProductSpace.toDual ℝ E2).toContinuousLinearMap
    let μ_s : StrongDual ℝ E2 := InnerProductSpace.toDual ℝ E2 !₂[1, -1]
    let μ_f : StrongDual ℝ E2 := InnerProductSpace.toDual ℝ E2 !₂[2, 3]
    let DE_s : E2 → StrongDual ℝ E2 := fun x ↦ A_s x - μ_s
    let De_f : E2 → StrongDual ℝ E2 := fun y ↦ A_f y - μ_f
    let DE : E2 × E2 → StrongDual ℝ (E2 × E2) := fun p ↦ (DE_s p.1).coprod (De_f p.2)
    let R_bar := quadBlockR (quadBlockK K_ss K₀ K₀ K_ff.toContinuousLinearMap)
    let K_eff := quadEffK K_ss K₀ K₀ K_ff
    (∀ U Ξ, bFunRed R_bar DE (ContinuousLinearMap.fst ℝ E2 E2)
      (ContinuousLinearMap.inl ℝ E2 E2) U Ξ = (bQuad A_s K_eff μ_s U Ξ : EReal)) ∧
    (∃ R_eff : E2 → E2 → EReal,
      HasBERStructure (bFunRed R_bar DE (ContinuousLinearMap.fst ℝ E2 E2)
        (ContinuousLinearMap.inl ℝ E2 E2)) DE_s R_eff) ∧
    (∃ R_case2 : E2 → E2 → EReal,
      IsDissipPotential R_case2 ∧
      ∀ U Ξ, dissipConj R_case2 U Ξ =
        dissipConj (quadBlockR K₀) U Ξ + dissipConj (quadBlockR K₀) U Ξ) ∧
    (∀ Ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)),
      (⨆ w ∈ Set.Ioi (0 : ℝ), ⨅ ζ : StrongDual ℝ ℝ,
        bFun (reactFastPrimalR 2 3 1 2 3 (1 / 2))
          (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
            (reactSlowBoltzmannDE 1 2 3 p.1).coprod (reactFastBoltzmannDe (1 / 2) p.2))
          (!₂[2, 1, 3], w) (Ξ.coprod ζ)) =
        bFun (reactEffPrimalR 2 3 1 2 3) (reactSlowBoltzmannDE 1 2 3) !₂[2, 1, 3] Ξ) := by
  intro E2 K₀ K_ss K_ff A_s A_f μ_s μ_f DE_s De_f DE R_bar K_eff
  have hE2 : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E2) :=
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
  have hAf_surj : Function.Surjective A_f := by
    intro ξ
    refine ⟨(1 / 2 : ℝ) • (InnerProductSpace.toDual ℝ E2).symm ξ, ?_⟩
    ext x
    simp [A_f, map_smul, smul_smul]
  have hK₀_sym : ∀ ξ η : StrongDual ℝ E2, ξ (K₀ η) = η (K₀ ξ) :=
    fun ξ η ↦ hilbertDualInv_symm ξ η
  have hK₀_pos : ∀ ξ : StrongDual ℝ E2, 0 ≤ ξ (K₀ ξ) :=
    fun ξ ↦ hilbertDualInv_nonneg ξ
  have hpair : ∀ (f : StrongDual ℝ (E2 × E2)) (a b : E2),
      f (a, b) = (f.comp (ContinuousLinearMap.inl ℝ E2 E2)) a +
        (f.comp (ContinuousLinearMap.inr ℝ E2 E2)) b := by
    intro f a b
    have hab : (a, b) = ContinuousLinearMap.inl ℝ E2 E2 a +
        ContinuousLinearMap.inr ℝ E2 E2 b := by ext <;> simp
    rw [hab, map_add]
    rfl
  have hKsym : ∀ ξ η : StrongDual ℝ (E2 × E2),
      ξ (quadBlockK K_ss K₀ K₀ K_ff.toContinuousLinearMap η) =
        η (quadBlockK K_ss K₀ K₀ K_ff.toContinuousLinearMap ξ) := by
    intro ξ η
    let ξ₁ := ξ.comp (ContinuousLinearMap.inl ℝ E2 E2)
    let ξ₂ := ξ.comp (ContinuousLinearMap.inr ℝ E2 E2)
    let η₁ := η.comp (ContinuousLinearMap.inl ℝ E2 E2)
    let η₂ := η.comp (ContinuousLinearMap.inr ℝ E2 E2)
    have hKff_coe : K_ff.toContinuousLinearMap = K₀ := rfl
    have h1 : ξ (quadBlockK K_ss K₀ K₀ K_ff.toContinuousLinearMap η) =
        2 * ξ₁ (K₀ η₁) + ξ₁ (K₀ η₂) + ξ₂ (K₀ η₁) + ξ₂ (K₀ η₂) := by
      rw [hKff_coe, quadBlockK_apply, hpair]
      simp only [K_ss, map_add, map_smul, smul_apply, smul_eq_mul]
      change 2 * ξ₁ (K₀ η₁) + ξ₁ (K₀ η₂) + (ξ₂ (K₀ η₁) + ξ₂ (K₀ η₂)) = _
      ring
    have h2 : η (quadBlockK K_ss K₀ K₀ K_ff.toContinuousLinearMap ξ) =
        2 * η₁ (K₀ ξ₁) + η₁ (K₀ ξ₂) + η₂ (K₀ ξ₁) + η₂ (K₀ ξ₂) := by
      rw [hKff_coe, quadBlockK_apply, hpair]
      simp only [K_ss, map_add, map_smul, smul_apply, smul_eq_mul]
      change 2 * η₁ (K₀ ξ₁) + η₁ (K₀ ξ₂) + (η₂ (K₀ ξ₁) + η₂ (K₀ ξ₂)) = _
      ring
    rw [h1, h2, hK₀_sym ξ₁ η₁, hK₀_sym ξ₁ η₂, hK₀_sym ξ₂ η₁, hK₀_sym ξ₂ η₂]
    ring
  have hKpos : ∀ ξ : StrongDual ℝ (E2 × E2),
      0 ≤ ξ (quadBlockK K_ss K₀ K₀ K_ff.toContinuousLinearMap ξ) := by
    intro ξ
    let ξ₁ := ξ.comp (ContinuousLinearMap.inl ℝ E2 E2)
    let ξ₂ := ξ.comp (ContinuousLinearMap.inr ℝ E2 E2)
    have hKff_coe : K_ff.toContinuousLinearMap = K₀ := rfl
    have hval : ξ (quadBlockK K_ss K₀ K₀ K_ff.toContinuousLinearMap ξ) =
        2 * ‖K₀ ξ₁‖ ^ 2 + 2 * inner ℝ (K₀ ξ₁) (K₀ ξ₂) + ‖K₀ ξ₂‖ ^ 2 := by
      rw [hKff_coe, quadBlockK_apply, hpair]
      have p11 : ξ₁ (K₀ ξ₁) = ‖K₀ ξ₁‖ ^ 2 := by
        change ξ₁ (hilbertDualInv E2 ξ₁) = ‖hilbertDualInv E2 ξ₁‖ ^ 2
        rw [hilbertDualInv_apply_eq, real_inner_self_eq_norm_sq]
      have p22 : ξ₂ (K₀ ξ₂) = ‖K₀ ξ₂‖ ^ 2 := by
        change ξ₂ (hilbertDualInv E2 ξ₂) = ‖hilbertDualInv E2 ξ₂‖ ^ 2
        rw [hilbertDualInv_apply_eq, real_inner_self_eq_norm_sq]
      have p12 : ξ₁ (K₀ ξ₂) = inner ℝ (K₀ ξ₁) (K₀ ξ₂) := by
        change ξ₁ (hilbertDualInv E2 ξ₂) = inner ℝ (hilbertDualInv E2 ξ₁) (hilbertDualInv E2 ξ₂)
        exact hilbertDualInv_apply_eq ξ₁ ξ₂
      have p21 : ξ₂ (K₀ ξ₁) = inner ℝ (K₀ ξ₁) (K₀ ξ₂) := by
        change ξ₂ (hilbertDualInv E2 ξ₁) = inner ℝ (hilbertDualInv E2 ξ₁) (hilbertDualInv E2 ξ₂)
        rw [hilbertDualInv_apply_eq, real_inner_comm]
      simp only [K_ss, map_add, map_smul, smul_apply, smul_eq_mul]
      change 2 * ξ₁ (K₀ ξ₁) + ξ₁ (K₀ ξ₂) + (ξ₂ (K₀ ξ₁) + ξ₂ (K₀ ξ₂)) = _
      rw [p11, p22, p12, p21]; ring
    rw [hval]
    have hcs : |inner ℝ (K₀ ξ₁) (K₀ ξ₂)| ≤ ‖K₀ ξ₁‖ * ‖K₀ ξ₂‖ := abs_real_inner_le_norm _ _
    have hneg : -(‖K₀ ξ₁‖ * ‖K₀ ξ₂‖) ≤ inner ℝ (K₀ ξ₁) (K₀ ξ₂) := (abs_le.mp hcs).1
    nlinarith [sq_nonneg (‖K₀ ξ₁‖ - ‖K₀ ξ₂‖), sq_nonneg ‖K₀ ξ₁‖]
  obtain ⟨hb_eq, R_eff, hBER, _⟩ :=
    quad_bFunRed_eq_bQuad hE2 hE2 A_s A_f hAf_surj μ_s μ_f K_ss K₀ K₀ K_ff hKsym hKpos
  have hR₀ := isDissipPotential_quadBlockR hK₀_pos
  obtain ⟨hR_case2, hconj_case2, _, _, _⟩ :=
    case2_hasBERStructure hE2 hR₀ hR₀ (ContinuousLinearMap.id ℝ E2)
      (ContinuousLinearMap.id ℝ E2) DE_s DE_s (fun U ↦ by ext x; simp)
  have hreact := react_case1_bFun_red_eq_ber (κ₁ := 2) (κ₂ := 3) (aStar := 1) (bStar := 2)
    (cStar := 3) (wStar := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (U := !₂[2, 1, 3]) (by simp) (by simp) (by simp)
  refine ⟨hb_eq, ⟨R_eff, hBER⟩, ⟨_, hR_case2, fun U Ξ ↦ ?_⟩, hreact.2.1⟩
  simpa using hconj_case2 U Ξ

/-- Unconditional joint-hypothesis witness for Section 5 membrane reductions on `[-1, 1]` with
strictly positive non-constant smooth coefficients `K(x) = 2 + x^2`, `A(x) = 1 + x^2`,
`B(x) = 1 + x^2`, 2D diagonal matrix `K_mat(x) = diag(2 + x^2, 3 + x^2)`, and asymmetric
boundary data `wMinus = 1, wPlus = 2, zetaMinus = -1, zetaPlus = 1`. -/
theorem membrane_nonvacuity_witness :
    let K : ℝ → ℝ := fun x ↦ 2 + x ^ 2
    let A : ℝ → ℝ := fun x ↦ 1 + x ^ 2
    let B : ℝ → ℝ := fun x ↦ 1 + x ^ 2
    let K_mat : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦ !![2 + x ^ 2, 0; 0, 3 + x ^ 2]
    let E2 := EuclideanSpace ℝ (Fin 2)
    let E4 := EuclideanSpace ℝ (Fin 4)
    IsLeast ((fun q : (ℝ → Fin 2 → ℝ) × (ℝ → Fin 2 → ℝ) ↦
        membraneQuadFastRStar K_mat q.2) '' {q | IsAdmMembraneForce ![-1, 1] ![2, -1] q})
      (membraneQuadEffDual K_mat ![-1, 1] ![2, -1]) ∧
    (∃ pStar qStar : (ℝ → ℝ) × (ℝ → ℝ),
      IsAdmOttoDensity A 1 2 pStar ∧
      IsAdmOttoForce (-1) 1 qStar ∧
      IsSaddlePointOn {q | IsAdmOttoForce (-1) 1 q} {p | IsAdmOttoDensity A 1 2 p}
        (fun q p ↦ ottoFastB K A p.1 p.2 q.2) qStar pStar) ∧
    (∃ HMinus H1Minus HPlus H1Plus wStar vStar' zetaStar zetaStar' : ℝ → ℝ,
      ODE.IsSturmLiouvilleSolOn (fun x ↦ K x / A x) (fun x ↦ -(B x / Real.sqrt (A x)))
        HMinus H1Minus (Icc (-1) 1) ∧
      ODE.IsSturmLiouvilleSolOn (fun x ↦ K x / A x) (fun x ↦ -(B x / Real.sqrt (A x)))
        HPlus H1Plus (Icc (-1) 1) ∧
      IsAdmRDSDensity A 1 2 (wStar, vStar') ∧
      IsAdmRDSForce (-1) 1 (zetaStar, zetaStar')) ∧
    (∃ R_quad : E4 → E4 → EReal,
      IsDissipPotential R_quad) ∧
    (∃ R_otto : E2 → E2 → EReal,
      IsDissipPotential R_otto) ∧
    (∃ R_rds : E2 → E2 → EReal,
      IsDissipPotential R_rds) := by
  intro K A B K_mat E2 E4
  have hE2 : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E2) :=
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
  have hE4 : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E4) :=
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
  have hKc : ContinuousOn K (Icc (-1 : ℝ) 1) := by fun_prop
  have hAc : ContinuousOn A (Icc (-1 : ℝ) 1) := by fun_prop
  have hBc : ContinuousOn B (Icc (-1 : ℝ) 1) := by fun_prop
  have hKpos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < K x := fun x _ ↦ by dsimp [K]; positivity
  have hApos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < A x := fun x _ ↦ by dsimp [A]; positivity
  have hBnn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ B x := fun x _ ↦ by dsimp [B]; positivity
  have hKmat_c : ContinuousOn K_mat (Icc (-1 : ℝ) 1) := by
    refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [K_mat, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one] <;> fun_prop
  have hKmat_pos : ∀ x ∈ Icc (-1 : ℝ) 1, (K_mat x).PosDef := by
    intro x _
    refine matrixPosDef_of_isSymm_of_uniform_lower (κ := 1) one_pos ?_ fun v ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [K_mat]
    · have hdot : v ⬝ᵥ (Matrix.mulVec (K_mat x) v) =
          (2 + x ^ 2) * v 0 ^ 2 + (3 + x ^ 2) * v 1 ^ 2 := by
        simp [K_mat, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
      have hnorm : v ⬝ᵥ v = v 0 ^ 2 + v 1 ^ 2 := by
        simp [dotProduct, Fin.sum_univ_two]; ring
      have hrem : 0 ≤ (1 + x ^ 2) * v 0 ^ 2 + (2 + x ^ 2) * v 1 ^ 2 := by positivity
      linarith
  have hleast := isLeast_membraneQuadFastRStar hKmat_c hKmat_pos ![-1, 1] ![2, -1]
  obtain ⟨hpStar, hqStar, hsaddle_otto, _, _, _, _⟩ :=
    membrane_formula_saddle_and_minimax hKc hAc hKpos hApos one_pos two_pos (-1) 1
  obtain ⟨HMinus, H1Minus, HPlus, H1Plus, wStar, vStar', zetaStar, zetaStar',
    hHm, hHp, _, _, _, _, _, _, _, _, _, hw_rds, hz_rds, _, _, _, _, _, _, _⟩ :=
    membrane_rds_saddle_and_minimax (zetaMinus := -1) (zetaPlus := 1)
      hKc hAc hBc hKpos hApos hBnn one_pos two_pos
  have hRs_E4 := isDissipPotential_quadBlockR (fun ξ : StrongDual ℝ E4 ↦ hilbertDualInv_nonneg ξ)
  have hRs_E2 := isDissipPotential_quadBlockR (fun ξ : StrongDual ℝ E2 ↦ hilbertDualInv_nonneg ξ)
  let P_q : E4 →L[ℝ] E2 × E2 :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ (!₂[u 0, u 1], !₂[u 2, u 3])
        map_add' := fun a b ↦ Prod.ext (PiLp.ext fun i ↦ by fin_cases i <;> rfl)
          (PiLp.ext fun i ↦ by fin_cases i <;> rfl)
        map_smul' := fun c a ↦ Prod.ext (PiLp.ext fun i ↦ by fin_cases i <;> rfl)
          (PiLp.ext fun i ↦ by fin_cases i <;> rfl) }
  let P_q_port : E2 × E2 →L[ℝ] E4 :=
    LinearMap.toContinuousLinearMap
      { toFun := fun p ↦ !₂[p.1 0, p.1 1, p.2 0, p.2 1]
        map_add' := fun a b ↦ PiLp.ext fun i ↦ by fin_cases i <;> rfl
        map_smul' := fun c a ↦ PiLp.ext fun i ↦ by fin_cases i <;> rfl }
  let DE_Y_q : E2 × E2 → StrongDual ℝ (E2 × E2) :=
    fun p ↦ (InnerProductSpace.toDual ℝ E2 p.1).coprod (InnerProductSpace.toDual ℝ E2 p.2)
  let DE_q : E4 → StrongDual ℝ E4 := fun u ↦ (DE_Y_q (P_q u)).comp P_q
  have hcompat_q : ∀ u : E4, ContinuousLinearMap.precomp ℝ P_q_port (DE_q u) = DE_Y_q (P_q u) := by
    intro u
    refine ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ ?_
    have hcomp : P_q (P_q_port (a, b)) = (a, b) :=
      Prod.ext (PiLp.ext fun i ↦ by fin_cases i <;> rfl)
        (PiLp.ext fun i ↦ by fin_cases i <;> rfl)
    simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply, DE_q]
    rw [hcomp]
  obtain ⟨hR_quad, _, _⟩ := membraneQuad_case2_reduction hKmat_c hKmat_pos
    hE4 hRs_E4 P_q P_q_port DE_q DE_Y_q hcompat_q
  obtain ⟨hR_otto, _, _⟩ := ottoMembrane_case2_reduction hKc hAc hKpos hApos hE2 hRs_E2
    (ContinuousLinearMap.id ℝ E2) (ContinuousLinearMap.id ℝ E2) (ottoMembraneDE_Y A)
    (fun U ↦ by
      ext x
      rw [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply])
  obtain ⟨hR_rds, _, _⟩ := rdsReduced_case2_reduction (mEff := 1) (mMinus := 1 / 2)
    (mPlus := 1 / 2) (aMinus := A (-1)) (aPlus := A 1) one_pos.le (by norm_num) (by norm_num)
    hE2 hRs_E2 (ContinuousLinearMap.id ℝ E2) (ContinuousLinearMap.id ℝ E2)
    (rdsReducedDE_Y (A (-1)) (A 1))
    (fun U ↦ by
      ext x
      rw [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply])
  exact ⟨hleast, ⟨_, _, hpStar, hqStar, hsaddle_otto⟩,
    ⟨HMinus, H1Minus, HPlus, H1Plus, wStar, vStar', zetaStar, zetaStar',
      hHm, hHp, hw_rds, hz_rds⟩,
    ⟨_, hR_quad⟩, ⟨_, hR_otto⟩, ⟨_, hR_rds⟩⟩

/-- Admissibility of the reaction-diffusion saddle density pair `(w_*, v'_*)`. -/
theorem isAdmRDSDensity_rdsSaddle
    {K A B HMinus H1Minus HPlus H1Plus : ℝ → ℝ} {wMinus wPlus zetaMinus zetaPlus : ℝ}
    (hK : ContinuousOn K (Icc (-1 : ℝ) 1)) (hA : ContinuousOn A (Icc (-1 : ℝ) 1))
    (hB : ContinuousOn B (Icc (-1 : ℝ) 1))
    (hK_pos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < K x) (hA_pos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < A x)
    (hB_nn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ B x) (hwm : 0 < wMinus) (hwp : 0 < wPlus)
    (hHm : ODE.IsSturmLiouvilleSolOn (fun x ↦ K x / A x) (fun x ↦ -(B x / Real.sqrt (A x)))
      HMinus H1Minus (Icc (-1) 1))
    (hHp : ODE.IsSturmLiouvilleSolOn (fun x ↦ K x / A x) (fun x ↦ -(B x / Real.sqrt (A x)))
      HPlus H1Plus (Icc (-1) 1))
    (hHm_l : HMinus (-1) = 1) (hHm_r : HMinus 1 = 0)
    (hHp_l : HPlus (-1) = 0) (hHp_r : HPlus 1 = 1) :
    IsAdmRDSDensity A wMinus wPlus
      (rdsSaddleW A HMinus HPlus wMinus wPlus zetaMinus zetaPlus,
        rdsSaddleVDeriv K A HMinus H1Minus HPlus H1Plus wMinus wPlus zetaMinus zetaPlus) :=
  (rdsFastB_saddle_eval hK hA hB hK_pos hA_pos hB_nn hwm hwp
    hHm hHp hHm_l hHm_r hHp_l hHp_r).1

/-- Admissibility of the reaction-diffusion saddle driving-force pair `(ζ_*, ζ'_*)`. -/
theorem isAdmRDSForce_rdsSaddle
    {K A B HMinus H1Minus HPlus H1Plus : ℝ → ℝ} {wMinus wPlus zetaMinus zetaPlus : ℝ}
    (hK : ContinuousOn K (Icc (-1 : ℝ) 1)) (hA : ContinuousOn A (Icc (-1 : ℝ) 1))
    (hB : ContinuousOn B (Icc (-1 : ℝ) 1))
    (hK_pos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < K x) (hA_pos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < A x)
    (hB_nn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ B x) (hwm : 0 < wMinus) (hwp : 0 < wPlus)
    (hHm : ODE.IsSturmLiouvilleSolOn (fun x ↦ K x / A x) (fun x ↦ -(B x / Real.sqrt (A x)))
      HMinus H1Minus (Icc (-1) 1))
    (hHp : ODE.IsSturmLiouvilleSolOn (fun x ↦ K x / A x) (fun x ↦ -(B x / Real.sqrt (A x)))
      HPlus H1Plus (Icc (-1) 1))
    (hHm_l : HMinus (-1) = 1) (hHm_r : HMinus 1 = 0)
    (hHp_l : HPlus (-1) = 0) (hHp_r : HPlus 1 = 1) :
    IsAdmRDSForce zetaMinus zetaPlus
      (rdsSaddleZeta A HMinus HPlus wMinus wPlus zetaMinus zetaPlus,
        rdsSaddleZetaDeriv K A HMinus H1Minus HPlus H1Plus wMinus wPlus zetaMinus zetaPlus) :=
  (rdsFastB_saddle_eval hK hA hB hK_pos hA_pos hB_nn hwm hwp
    hHm hHp hHm_l hHm_r hHp_l hHp_r).2.1

end Papers.arxiv_2303_07175

end

end
