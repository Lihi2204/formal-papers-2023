module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenzheng Guo, Jing Zhao, "Two-step
   inertial Bregman proximal alternating linearized minimization algorithm for nonconvex and
   nonsmooth problems", arXiv:2306.07614 (v1), https://arxiv.org/abs/2306.07614v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2306_07614.Algorithm

import PaperLib.Optimization.FirstOrder.BregmanProximal
import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Auxiliary Benefit Function, Monotone Sufficient Decrease, and Subgradient Bounds

This module formalizes the auxiliary benefit function Eq. (3.3), `Lemma 3.1`, and
`Lemma 3.2` of Chenzheng Guo and Jing Zhao, *"Two-step inertial Bregman proximal
alternating linearized minimization algorithm for nonconvex and nonsmooth problems"*,
`arXiv:2306.07614v1`, under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_07614

open Filter Set Topology
open scoped ENNReal InnerProductSpace NNReal

private lemma lowerSemicontinuous_add_coe {E : Type*} [TopologicalSpace E]
    {σ : E → EReal} {q : E → ℝ} (hσ : LowerSemicontinuous σ) (hq : Continuous q) :
    LowerSemicontinuous (fun z ↦ σ z + (q z : EReal)) := by
  intro z y hy; change y < σ z + (q z : EReal) at hy
  cases y with
  | bot =>
    have hσz : (⊥ : EReal) < σ z := bot_lt_iff_ne_bot.2 fun hb ↦ by
      rw [hb, EReal.bot_add] at hy; exact not_lt_bot hy
    filter_upwards [hσ z ⊥ hσz] with w hw
    exact bot_lt_iff_ne_bot.2 (EReal.add_ne_bot_iff.2 ⟨bot_lt_iff_ne_bot.1 hw, EReal.coe_ne_bot _⟩)
  | top => exact False.elim (not_top_lt hy)
  | coe r =>
    have hσz : ((r - q z : ℝ) : EReal) < σ z := by
      rcases eq_or_ne (σ z) ⊥ with hb | hb
      · rw [hb, EReal.bot_add] at hy; exact False.elim (not_lt_bot hy)
      · rcases eq_or_ne (σ z) ⊤ with ht | ht
        · rw [ht]; exact EReal.coe_lt_top _
        · rw [← EReal.coe_toReal ht hb, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hy
          rw [← EReal.coe_toReal ht hb, EReal.coe_lt_coe_iff]; linarith
    obtain ⟨t, ht1, ht2⟩ := exists_between hσz
    obtain ⟨s, rfl⟩ : ∃ s : ℝ, t = (s : EReal) := by
      cases t with
      | bot => exact False.elim (not_lt_bot ht1)
      | top => exact False.elim (not_top_lt ht2)
      | coe s => exact ⟨s, rfl⟩
    have hrs : r - q z < s := EReal.coe_lt_coe_iff.1 ht1
    filter_upwards [hσ z (s : EReal) ht2,
      (hq.continuousAt (x := z)).eventually (Ioi_mem_nhds (by linarith : r - s < q z))] with w hw hq
    calc (r : EReal) = (s : EReal) + ((r - s : ℝ) : EReal) := by rw [← EReal.coe_add]; congr 1; ring
      _ < σ w + (q w : EReal) := EReal.add_lt_add_of_lt_of_le hw (EReal.coe_le_coe_iff.2 hq.le)
          (EReal.coe_ne_bot _) (EReal.coe_ne_top _)


/-! ### Benefit function (3.3), Lemma 3.1, and Lemma 3.2 -/

section BenefitAndLemmas
/-- Auxiliary benefit function Eq. (3.3):
`H(u, v, w) = L(u) + ((α₁ + α₂)/2) ‖u - v‖² + (α₂/2) ‖v - w‖²`. -/
@[nolint defsWithUnderscore]
def benefitFun {Z : Type*} [SeminormedAddCommGroup Z]
    (L : Z → EReal) (α₁ α₂ : ℝ) (p : ThreeStepSpace Z) : EReal :=
  L (threeStepFst p) + (((α₁ + α₂) / 2 * ‖threeStepFst p - threeStepSnd p‖ ^ 2 +
    α₂ / 2 * ‖threeStepSnd p - threeStepTrd p‖ ^ 2 : ℝ) : EReal)
theorem benefitFun_def {Z : Type*} [SeminormedAddCommGroup Z]
    (L : Z → EReal) (α₁ α₂ : ℝ) (p : ThreeStepSpace Z) : benefitFun L α₁ α₂ p =
      L (threeStepFst p) + (((α₁ + α₂) / 2 * ‖threeStepFst p - threeStepSnd p‖ ^ 2 +
        α₂ / 2 * ‖threeStepSnd p - threeStepTrd p‖ ^ 2 : ℝ) : EReal) := by rfl
@[simp, grind =] theorem benefitFun_apply {Z : Type*} [SeminormedAddCommGroup Z]
    (L : Z → EReal) (α₁ α₂ : ℝ) (p : ThreeStepSpace Z) : benefitFun L α₁ α₂ p =
      L (threeStepFst p) + (((α₁ + α₂) / 2 * ‖threeStepFst p - threeStepSnd p‖ ^ 2 +
        α₂ / 2 * ‖threeStepSnd p - threeStepTrd p‖ ^ 2 : ℝ) : EReal) := by rfl
/-- On the diagonal `(u, u, u)`, `benefitFun L α₁ α₂ (u, u, u) = L u`. -/
theorem benefitFun_diag {Z : Type*} [SeminormedAddCommGroup Z]
    (L : Z → EReal) (α₁ α₂ : ℝ) (u : Z) : benefitFun L α₁ α₂ (threeStepMk u u u) = L u := by simp
/-- For `α₁, α₂ ≥ 0`, `L (threeStepFst p) ≤ benefitFun L α₁ α₂ p`. -/
theorem le_benefitFun {Z : Type*} [SeminormedAddCommGroup Z] {L : Z → EReal} {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (p : ThreeStepSpace Z) :
    L (threeStepFst p) ≤ benefitFun L α₁ α₂ p := by
  rw [benefitFun_apply]; exact le_add_of_nonneg_right (EReal.coe_nonneg.2 (by positivity))
/-- Properness and lower semicontinuity of `benefitFun L α₁ α₂` inherited from `L`. -/
theorem isProperPotential_and_lsc_benefitFun {Z : Type*} [SeminormedAddCommGroup Z]
    {L : Z → EReal} (hprop : VariationalAnalysis.IsProperPotential L)
    (hlsc : LowerSemicontinuous L) (α₁ α₂ : ℝ) :
    VariationalAnalysis.IsProperPotential (benefitFun L α₁ α₂) ∧
      LowerSemicontinuous (benefitFun L α₁ α₂) := by
  refine ⟨VariationalAnalysis.isProperPotential_iff.2 ⟨fun p ↦ by
    rw [benefitFun_apply]; exact EReal.add_ne_bot_iff.2 ⟨hprop.ne_bot _, EReal.coe_ne_bot _⟩,
    let ⟨z₀, hz₀⟩ := hprop.exists_ne_top
    ⟨threeStepMk z₀ z₀ z₀, by rwa [benefitFun_diag]⟩⟩, ?_⟩
  exact lowerSemicontinuous_add_coe (hlsc.comp continuous_threeStepFst)
    ((continuous_const.mul
      (((continuous_threeStepFst.sub continuous_threeStepSnd).norm).pow 2)).add
      (continuous_const.mul (((continuous_threeStepSnd.sub continuous_threeStepTrd).norm).pow 2)))

private lemma seqExt_twoBlockMk {X Y : Type*} (x : ℕ → X) (y : ℕ → Y) (n : ℕ) :
    seqExt (twoBlockMk (x 0) (y 0)) (twoBlockMk (x 0) (y 0)) (fun k ↦ twoBlockMk (x k) (y k)) n =
      twoBlockMk (seqExt (x 0) (x 0) x n) (seqExt (y 0) (y 0) y n) := by
  rcases n with _ | _ | k <;> simp [seqExt_zero, seqExt_one, seqExt_add_two]

private lemma singleBlock_descent {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {σ : E → EReal} {h φ : E → ℝ} {θ Lh L_plus α₁k α₂k : ℝ} {uNext uk uPrev uPrev2 : E}
    (hh_c1 : ContDiff ℝ 1 h) (hh_lip : ∀ u v, ‖gradient h u - gradient h v‖ ≤ Lh * ‖u - v‖)
    (hφ_sc : StrongConvexOn Set.univ θ φ) (hφ_c1 : ContDiff ℝ 1 φ) (hL_le : Lh ≤ L_plus)
    (hmin : IsMinOn (fun u ↦ σ u + ((⟪u, gradient h uk⟫_ℝ + bregmanDivergence φ u uk +
      α₁k * ⟪u, uPrev - uk⟫_ℝ + α₂k * ⟪u, uPrev2 - uPrev⟫_ℝ : ℝ) : EReal)) Set.univ uNext) :
    σ uNext + ((h uNext + (θ - L_plus) / 2 * ‖uNext - uk‖ ^ 2 : ℝ) : EReal) ≤
      σ uk + ((h uk + α₁k * ⟪uNext - uk, uk - uPrev⟫_ℝ +
        α₂k * ⟪uNext - uk, uPrev - uPrev2⟫_ℝ : ℝ) : EReal) := by
  have hopt : σ uNext + ((⟪uNext, gradient h uk⟫_ℝ + bregmanDivergence φ uNext uk +
      α₁k * ⟪uNext, uPrev - uk⟫_ℝ + α₂k * ⟪uNext, uPrev2 - uPrev⟫_ℝ : ℝ) : EReal) ≤
      σ uk + ((⟪uk, gradient h uk⟫_ℝ + α₁k * ⟪uk, uPrev - uk⟫_ℝ +
        α₂k * ⟪uk, uPrev2 - uPrev⟫_ℝ : ℝ) : EReal) := by
    simpa only [bregmanDivergence_self, add_zero] using isMinOn_univ_iff.1 hmin uk
  have hdesc : h uNext ≤ h uk + ⟪uNext - uk, gradient h uk⟫_ℝ + (Lh / 2) * ‖uNext - uk‖ ^ 2 := by
    linarith [(abs_le.1 (descent_lemma_gradient hh_c1 hh_lip uNext uk)).2]
  have hbreg := bregmanDivergence_ge_of_strongConvexOn hφ_sc (mem_univ uNext) (mem_univ uk)
    (hφ_c1.differentiable one_ne_zero uk)
  have hL : (Lh / 2) * ‖uNext - uk‖ ^ 2 ≤ (L_plus / 2) * ‖uNext - uk‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hL_le zero_le_two) (sq_nonneg _)
  have h1 : ⟪uNext - uk, gradient h uk⟫_ℝ = ⟪uNext, gradient h uk⟫_ℝ - ⟪uk, gradient h uk⟫_ℝ :=
    inner_sub_left _ _ _
  have h2 : ⟪uNext - uk, uk - uPrev⟫_ℝ = -(⟪uNext, uPrev - uk⟫_ℝ - ⟪uk, uPrev - uk⟫_ℝ) := by
    rw [← neg_sub uPrev uk, inner_neg_right, inner_sub_left]
  have h3 : ⟪uNext - uk, uPrev - uPrev2⟫_ℝ =
      -(⟪uNext, uPrev2 - uPrev⟫_ℝ - ⟪uk, uPrev2 - uPrev⟫_ℝ) := by
    rw [← neg_sub uPrev2 uPrev, inner_neg_right, inner_sub_left]
  let c : ℝ := h uk - ⟪uk, gradient h uk⟫_ℝ - α₁k * ⟪uk, uPrev - uk⟫_ℝ -
    α₂k * ⟪uk, uPrev2 - uPrev⟫_ℝ + α₁k * ⟪uNext - uk, uk - uPrev⟫_ℝ +
    α₂k * ⟪uNext - uk, uPrev - uPrev2⟫_ℝ
  have hreal : h uNext + (θ - L_plus) / 2 * ‖uNext - uk‖ ^ 2 ≤
      (⟪uNext, gradient h uk⟫_ℝ + bregmanDivergence φ uNext uk +
        α₁k * ⟪uNext, uPrev - uk⟫_ℝ + α₂k * ⟪uNext, uPrev2 - uPrev⟫_ℝ) + c := by
    have hsplit : (θ - L_plus) / 2 * ‖uNext - uk‖ ^ 2 =
        (θ / 2) * ‖uNext - uk‖ ^ 2 - (L_plus / 2) * ‖uNext - uk‖ ^ 2 := by ring
    have h2m : α₁k * ⟪uNext - uk, uk - uPrev⟫_ℝ =
        α₁k * ⟪uk, uPrev - uk⟫_ℝ - α₁k * ⟪uNext, uPrev - uk⟫_ℝ := by rw [h2]; ring
    have h3m : α₂k * ⟪uNext - uk, uPrev - uPrev2⟫_ℝ =
        α₂k * ⟪uk, uPrev2 - uPrev⟫_ℝ - α₂k * ⟪uNext, uPrev2 - uPrev⟫_ℝ := by rw [h3]; ring
    dsimp only [c]; linarith
  calc σ uNext + ((h uNext + (θ - L_plus) / 2 * ‖uNext - uk‖ ^ 2 : ℝ) : EReal)
      ≤ σ uNext + (((⟪uNext, gradient h uk⟫_ℝ + bregmanDivergence φ uNext uk +
          α₁k * ⟪uNext, uPrev - uk⟫_ℝ + α₂k * ⟪uNext, uPrev2 - uPrev⟫_ℝ) + c : ℝ) : EReal) :=
        add_le_add le_rfl (EReal.coe_le_coe_iff.2 hreal)
    _ = (σ uNext + ((⟪uNext, gradient h uk⟫_ℝ + bregmanDivergence φ uNext uk +
          α₁k * ⟪uNext, uPrev - uk⟫_ℝ + α₂k * ⟪uNext, uPrev2 - uPrev⟫_ℝ : ℝ) : EReal)) +
          (c : EReal) := by rw [EReal.coe_add, ← add_assoc]
    _ ≤ (σ uk + ((⟪uk, gradient h uk⟫_ℝ + α₁k * ⟪uk, uPrev - uk⟫_ℝ +
          α₂k * ⟪uk, uPrev2 - uPrev⟫_ℝ : ℝ) : EReal)) + (c : EReal) := add_le_add hopt le_rfl
    _ = σ uk + ((h uk + α₁k * ⟪uNext - uk, uk - uPrev⟫_ℝ +
          α₂k * ⟪uNext - uk, uPrev - uPrev2⟫_ℝ : ℝ) : EReal) := by
        rw [add_assoc, ← EReal.coe_add]; congr 2; dsimp only [c]; ring

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private lemma tiBPALM_x_descent {f : X → EReal} {Q : TwoBlockSpace X Y → ℝ} {g : Y → EReal}
    {φ₁ : X → ℝ} {θ₁ L₁_plus α₁k α₂k : ℝ} {L₁ : Y → ℝ} {L₂ : X → ℝ}
    {xNext xk xPrev xPrev2 : X} {yk : Y}
    (hQ_c1 : ContDiff ℝ 1 Q) (hlip : HasBlockLipschitzGrad Q L₁ L₂)
    (hφ₁_sc : StrongConvexOn Set.univ θ₁ φ₁) (hφ₁_c1 : ContDiff ℝ 1 φ₁) (hL₁_le : L₁ yk ≤ L₁_plus)
    (hmin : IsMinOn (tiBPALMXSubObj f Q φ₁ α₁k α₂k xk xPrev xPrev2 yk) Set.univ xNext) :
    twoBlockObj f Q g (twoBlockMk xNext yk) +
        (((θ₁ - L₁_plus) / 2 * ‖xNext - xk‖ ^ 2 : ℝ) : EReal) ≤
      twoBlockObj f Q g (twoBlockMk xk yk) + ((α₁k * ⟪xNext - xk, xk - xPrev⟫_ℝ +
        α₂k * ⟪xNext - xk, xPrev - xPrev2⟫_ℝ : ℝ) : EReal) := by
  have hx := singleBlock_descent (contDiff_blockX hQ_c1 yk)
    (fun u v ↦ by simpa only [blockGradX_apply] using (hasBlockLipschitzGrad_iff.1 hlip).1 yk u v)
    hφ₁_sc hφ₁_c1 hL₁_le
    (isMinOn_iff.2 fun z hz ↦ by
      simpa only [tiBPALMXSubObj_apply, blockGradX_apply] using isMinOn_iff.1 hmin z hz)
  rw [twoBlockObj_mk, twoBlockObj_mk]
  calc f xNext + (Q (twoBlockMk xNext yk) : EReal) + g yk +
        (((θ₁ - L₁_plus) / 2 * ‖xNext - xk‖ ^ 2 : ℝ) : EReal)
      = f xNext + ((Q (twoBlockMk xNext yk) +
          (θ₁ - L₁_plus) / 2 * ‖xNext - xk‖ ^ 2 : ℝ) : EReal) + g yk := by
        rw [EReal.coe_add]; ac_rfl
    _ ≤ f xk + ((Q (twoBlockMk xk yk) + α₁k * ⟪xNext - xk, xk - xPrev⟫_ℝ +
          α₂k * ⟪xNext - xk, xPrev - xPrev2⟫_ℝ : ℝ) : EReal) + g yk := add_le_add hx le_rfl
    _ = f xk + (Q (twoBlockMk xk yk) : EReal) + g yk + ((α₁k * ⟪xNext - xk, xk - xPrev⟫_ℝ +
          α₂k * ⟪xNext - xk, xPrev - xPrev2⟫_ℝ : ℝ) : EReal) := by
        rw [add_assoc (Q (twoBlockMk xk yk)), EReal.coe_add]; ac_rfl

private lemma tiBPALM_y_descent {f : X → EReal} {Q : TwoBlockSpace X Y → ℝ} {g : Y → EReal}
    {φ₂ : Y → ℝ} {θ₂ L₂_plus β₁k β₂k : ℝ} {L₁ : Y → ℝ} {L₂ : X → ℝ}
    {xNext : X} {yNext yk yPrev yPrev2 : Y}
    (hQ_c1 : ContDiff ℝ 1 Q) (hlip : HasBlockLipschitzGrad Q L₁ L₂)
    (hφ₂_sc : StrongConvexOn Set.univ θ₂ φ₂) (hφ₂_c1 : ContDiff ℝ 1 φ₂)
    (hL₂_le : L₂ xNext ≤ L₂_plus)
    (hmin : IsMinOn (tiBPALMYSubObj g Q φ₂ β₁k β₂k xNext yk yPrev yPrev2) Set.univ yNext) :
    twoBlockObj f Q g (twoBlockMk xNext yNext) +
        (((θ₂ - L₂_plus) / 2 * ‖yNext - yk‖ ^ 2 : ℝ) : EReal) ≤
      twoBlockObj f Q g (twoBlockMk xNext yk) + ((β₁k * ⟪yNext - yk, yk - yPrev⟫_ℝ +
        β₂k * ⟪yNext - yk, yPrev - yPrev2⟫_ℝ : ℝ) : EReal) := by
  have hy := singleBlock_descent (contDiff_blockY hQ_c1 xNext)
    (fun u v ↦ by
      simpa only [blockGradY_apply] using (hasBlockLipschitzGrad_iff.1 hlip).2 xNext u v)
    hφ₂_sc hφ₂_c1 hL₂_le
    (isMinOn_iff.2 fun z hz ↦ by
      simpa only [tiBPALMYSubObj_apply, blockGradY_apply] using isMinOn_iff.1 hmin z hz)
  rw [twoBlockObj_mk, twoBlockObj_mk]
  calc f xNext + (Q (twoBlockMk xNext yNext) : EReal) + g yNext +
        (((θ₂ - L₂_plus) / 2 * ‖yNext - yk‖ ^ 2 : ℝ) : EReal)
      = f xNext + (g yNext + ((Q (twoBlockMk xNext yNext) +
          (θ₂ - L₂_plus) / 2 * ‖yNext - yk‖ ^ 2 : ℝ) : EReal)) := by rw [EReal.coe_add]; ac_rfl
    _ ≤ f xNext + (g yk + ((Q (twoBlockMk xNext yk) + β₁k * ⟪yNext - yk, yk - yPrev⟫_ℝ +
          β₂k * ⟪yNext - yk, yPrev - yPrev2⟫_ℝ : ℝ) : EReal)) := add_le_add le_rfl hy
    _ = f xNext + (Q (twoBlockMk xNext yk) : EReal) + g yk + ((β₁k * ⟪yNext - yk, yk - yPrev⟫_ℝ +
          β₂k * ⟪yNext - yk, yPrev - yPrev2⟫_ℝ : ℝ) : EReal) := by
        rw [add_assoc (Q (twoBlockMk xNext yk)), EReal.coe_add]; ac_rfl

private lemma ereal_chain_add {A B C : EReal} {c₁ d₁ c₂ d₂ : ℝ}
    (h1 : A + (c₁ : EReal) ≤ B + (d₁ : EReal)) (h2 : B + (c₂ : EReal) ≤ C + (d₂ : EReal)) :
    A + ((c₂ + c₁ : ℝ) : EReal) ≤ C + ((d₂ + d₁ : ℝ) : EReal) := by
  calc A + ((c₂ + c₁ : ℝ) : EReal) = (A + (c₁ : EReal)) + (c₂ : EReal) := by
        rw [EReal.coe_add]; ac_rfl
    _ ≤ (B + (d₁ : EReal)) + (c₂ : EReal) := add_le_add h1 le_rfl
    _ = (B + (c₂ : EReal)) + (d₁ : EReal) := by ac_rfl
    _ ≤ (C + (d₂ : EReal)) + (d₁ : EReal) := add_le_add h2 le_rfl
    _ = C + ((d₂ + d₁ : ℝ) : EReal) := by rw [EReal.coe_add]; ac_rfl

private lemma mul_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α c : ℝ} (h0 : 0 ≤ c) (hc : c ≤ α) (u v : E) :
    c * ⟪u, v⟫_ℝ ≤ (α / 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have h : ⟪u, v⟫_ℝ ≤ (1 / 2 : ℝ) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    nlinarith [(abs_le.1 (abs_real_inner_le_norm u v)).2, sq_nonneg (‖u‖ - ‖v‖)]
  nlinarith [mul_le_mul_of_nonneg_left h h0, sq_nonneg ‖u‖, sq_nonneg ‖v‖]

/-- Lemma 3.1: Under repaired Assumption 3.1 and
`2 * (α₁ + α₂) < min (θ₁ - L₁⁺) (θ₂ - L₂⁺)`, letting `z k = (x k, y k)`, `ρ = min (θ₁ - L₁⁺)
(θ₂ - L₂⁺)`, and `a = (ρ - 2 * (α₁ + α₂)) / 2 > 0`: (i) `SatisfiesH1 H a (z 0) (z 0) z`,
monotonicity, finiteness, and convergence of `H(z_k, z_{k-1}, z_{k-2})`; (ii) square summability
of `‖z_{k+1} - z_k‖` and convergence to `0`; (iii) convergence of `L(z_k)` to the same limit. -/
theorem tiBPALM_lemma31 {f : X → EReal} {Q : TwoBlockSpace X Y → ℝ} {g : Y → EReal}
    {φ₁ : X → ℝ} {φ₂ : Y → ℝ} {L₁ : Y → ℝ} {L₂ : X → ℝ}
    {L₁_minus L₂_minus L₁_plus L₂_plus θ₁ θ₂ α₁ α₂ : ℝ}
    {α₁k β₁k α₂k β₂k : ℕ → ℝ} {x : ℕ → X} {y : ℕ → Y}
    (hL_bdd : ∃ mL : ℝ, ∀ z, (mL : EReal) ≤ twoBlockObj f Q g z)
    (hQ_c1 : ContDiff ℝ 1 Q) (hlip : HasBlockLipschitzGrad Q L₁ L₂)
    (hφ₁_sc : StrongConvexOn Set.univ θ₁ φ₁) (hφ₁_c1 : ContDiff ℝ 1 φ₁)
    (hφ₂_sc : StrongConvexOn Set.univ θ₂ φ₂) (hφ₂_c1 : ContDiff ℝ 1 φ₂)
    (hmod : HasBoundedModuli L₁ L₂ x y L₁_minus L₂_minus L₁_plus L₂_plus θ₁ θ₂)
    (hstep : 2 * (α₁ + α₂) < min (θ₁ - L₁_plus) (θ₂ - L₂_plus))
    (hseq : IsTiBPALMSeq f Q g φ₁ φ₂ α₁ α₂ α₁k β₁k α₂k β₂k x y) :
    let L := twoBlockObj f Q g
    let H := benefitFun L α₁ α₂
    let z : ℕ → TwoBlockSpace X Y := fun k ↦ twoBlockMk (x k) (y k)
    let u : ℕ → ThreeStepSpace (TwoBlockSpace X Y) := twoStepTripleSeq (z 0) (z 0) z
    let ρ : ℝ := min (θ₁ - L₁_plus) (θ₂ - L₂_plus)
    let a : ℝ := (ρ - 2 * (α₁ + α₂)) / 2
    SatisfiesH1 H a (z 0) (z 0) z ∧ Antitone (fun k ↦ H (u k)) ∧
      (∀ k : ℕ, H (u k) ≠ ⊥ ∧ H (u k) ≠ ⊤ ∧ L (z k) ≠ ⊥ ∧ L (z k) ≠ ⊤) ∧
      (∃ H_inf : ℝ,
        Tendsto (fun k ↦ (H (u k)).toReal) atTop (𝓝 H_inf) ∧
        Tendsto (fun k ↦ H (u k)) atTop (𝓝 (H_inf : EReal)) ∧
        Tendsto (fun k ↦ (L (z k)).toReal) atTop (𝓝 H_inf) ∧
        Tendsto (fun k ↦ L (z k)) atTop (𝓝 (H_inf : EReal))) ∧
      Summable (fun k : ℕ ↦ ‖z (k + 1) - z k‖ ^ 2) ∧
      Tendsto (fun k : ℕ ↦ ‖z (k + 1) - z k‖) atTop (𝓝 0) := by
  intro L H z u ρ a; rcases hL_bdd with ⟨mL, hmL⟩
  rcases isTiBPALMSeq_iff.1 hseq with ⟨hdom0, hα₁, hα₂, hweights, hxmin, hymin⟩
  rcases hasBoundedModuli_iff.1 hmod with ⟨_, _, hL₁_b, hL₂_b, _, _⟩
  have ha_pos : 0 < a := by dsimp [a, ρ]; linarith
  have hH_expand : ∀ k : ℕ, H (u k) = L (z k) +
      (((α₁ + α₂) / 2 * ‖z k - seqExt (z 0) (z 0) z (k + 1)‖ ^ 2 +
        α₂ / 2 * ‖seqExt (z 0) (z 0) z (k + 1) - seqExt (z 0) (z 0) z k‖ ^ 2 : ℝ) : EReal) :=
    fun k ↦ by
      dsimp only [H, u]; rw [benefitFun_apply, twoStepTripleSeq_def, threeStepFst_mk,
        threeStepSnd_mk, threeStepTrd_mk, seqExt_add_two]
  have hdesc : ∀ k : ℕ, H (u (k + 1)) + ((a * ‖z (k + 1) - z k‖ ^ 2 : ℝ) : EReal) ≤ H (u k) := by
    intro k
    have hx_desc := tiBPALM_x_descent (g := g) hQ_c1 hlip hφ₁_sc hφ₁_c1 (hL₁_b k).2 (hxmin k)
    have hy_desc := tiBPALM_y_descent (f := f) hQ_c1 hlip hφ₂_sc hφ₂_c1 (hL₂_b (k + 1)).2 (hymin k)
    let sx := seqExt (x 0) (x 0) x; let sy := seqExt (y 0) (y 0) y; let sz := seqExt (z 0) (z 0) z
    have hsz_eq : ∀ n, sz n = twoBlockMk (sx n) (sy n) := seqExt_twoBlockMk x y
    have hcomb := ereal_chain_add hy_desc hx_desc
    rcases hweights k with ⟨⟨hα10, hα1le⟩, ⟨hβ10, hβ1le⟩, ⟨hα20, hα2le⟩, ⟨hβ20, hβ2le⟩⟩
    have hnz1 : ‖z (k + 1) - z k‖ ^ 2 = ‖x (k + 1) - x k‖ ^ 2 + ‖y (k + 1) - y k‖ ^ 2 := by
      dsimp [z]; rw [twoBlockMk_sub, norm_twoBlockMk_sq]
    have hnz0 : ‖z k - sz (k + 1)‖ ^ 2 = ‖x k - sx (k + 1)‖ ^ 2 + ‖y k - sy (k + 1)‖ ^ 2 := by
      rw [hsz_eq (k + 1)]; dsimp [z]; rw [twoBlockMk_sub, norm_twoBlockMk_sq]
    have hnz_prev : ‖sz (k + 1) - sz k‖ ^ 2 =
        ‖sx (k + 1) - sx k‖ ^ 2 + ‖sy (k + 1) - sy k‖ ^ 2 := by
      rw [hsz_eq (k + 1), hsz_eq k, twoBlockMk_sub, norm_twoBlockMk_sq]
    have hrhs_le : (α₁k k * ⟪x (k + 1) - x k, x k - sx (k + 1)⟫_ℝ +
          α₂k k * ⟪x (k + 1) - x k, sx (k + 1) - sx k⟫_ℝ) +
        (β₁k k * ⟪y (k + 1) - y k, y k - sy (k + 1)⟫_ℝ +
          β₂k k * ⟪y (k + 1) - y k, sy (k + 1) - sy k⟫_ℝ) ≤
        (α₁ + α₂) / 2 * ‖z (k + 1) - z k‖ ^ 2 + (α₁ / 2) * ‖z k - sz (k + 1)‖ ^ 2 +
        (α₂ / 2) * ‖sz (k + 1) - sz k‖ ^ 2 := by
      rw [hnz1, hnz0, hnz_prev]
      linarith [mul_inner_le hα10 hα1le (x (k + 1) - x k) (x k - sx (k + 1)),
        mul_inner_le hα20 hα2le (x (k + 1) - x k) (sx (k + 1) - sx k),
        mul_inner_le hβ10 hβ1le (y (k + 1) - y k) (y k - sy (k + 1)),
        mul_inner_le hβ20 hβ2le (y (k + 1) - y k) (sy (k + 1) - sy k)]
    have hlhs_ge : (ρ / 2) * ‖z (k + 1) - z k‖ ^ 2 ≤
        (θ₁ - L₁_plus) / 2 * ‖x (k + 1) - x k‖ ^ 2 +
        (θ₂ - L₂_plus) / 2 * ‖y (k + 1) - y k‖ ^ 2 := by
      rw [hnz1]; nlinarith [min_le_left (θ₁ - L₁_plus) (θ₂ - L₂_plus),
        min_le_right (θ₁ - L₁_plus) (θ₂ - L₂_plus),
        sq_nonneg ‖x (k + 1) - x k‖, sq_nonneg ‖y (k + 1) - y k‖]
    have hcore : L (z (k + 1)) + (((ρ / 2) * ‖z (k + 1) - z k‖ ^ 2 : ℝ) : EReal) ≤
        L (z k) + (((α₁ + α₂) / 2 * ‖z (k + 1) - z k‖ ^ 2 +
          (α₁ / 2) * ‖z k - sz (k + 1)‖ ^ 2 + (α₂ / 2) * ‖sz (k + 1) - sz k‖ ^ 2 : ℝ) : EReal) :=
      (add_le_add le_rfl (EReal.coe_le_coe_iff.2 hlhs_ge)).trans
        (hcomb.trans (add_le_add le_rfl (EReal.coe_le_coe_iff.2 hrhs_le)))
    let shift : ℝ := (α₂ / 2) * ‖z k - sz (k + 1)‖ ^ 2 - (α₁ + α₂) / 2 * ‖z (k + 1) - z k‖ ^ 2
    have hshifted := add_le_add hcore (le_rfl : (shift : EReal) ≤ _)
    have hL_eq : L (z (k + 1)) + (((ρ / 2) * ‖z (k + 1) - z k‖ ^ 2 : ℝ) : EReal) +
        (shift : EReal) = H (u (k + 1)) + ((a * ‖z (k + 1) - z k‖ ^ 2 : ℝ) : EReal) := by
      rw [hH_expand (k + 1), seqExt_add_two, add_assoc (L (z (k + 1))), add_assoc (L (z (k + 1))),
        ← EReal.coe_add, ← EReal.coe_add]; congr 2; dsimp only [a, shift, sz]; ring
    have hR_eq : L (z k) + (((α₁ + α₂) / 2 * ‖z (k + 1) - z k‖ ^ 2 +
        (α₁ / 2) * ‖z k - sz (k + 1)‖ ^ 2 + (α₂ / 2) * ‖sz (k + 1) - sz k‖ ^ 2 : ℝ) : EReal) +
        (shift : EReal) = H (u k) := by
      rw [hH_expand k, add_assoc (L (z k)), ← EReal.coe_add]; congr 2; dsimp only [shift, sz]; ring
    rwa [hL_eq, hR_eq] at hshifted
  have hanti : Antitone (fun k ↦ H (u k)) := antitone_nat_of_succ_le fun k ↦
    (le_add_of_nonneg_right
      (EReal.coe_nonneg.2 (mul_nonneg ha_pos.le (sq_nonneg _)))).trans (hdesc k)
  have hH0_top : H (u 0) ≠ ⊤ := by
    dsimp only [H]; rw [show u 0 = threeStepMk (z 0) (z 0) (z 0) from
      twoStepTripleSeq_zero (z 0) (z 0) z, benefitFun_diag]
    exact mem_effectiveDom_iff_ne_top.1 hdom0
  have hL_le_H : ∀ k : ℕ, L (z k) ≤ H (u k) := fun k ↦ by
    have h := le_benefitFun (L := L) hα₁ hα₂ (u k)
    rwa [show threeStepFst (u k) = z k from threeStepFst_twoStepTripleSeq (z 0) (z 0) z k] at h
  have hfin : ∀ k : ℕ, H (u k) ≠ ⊥ ∧ H (u k) ≠ ⊤ ∧ L (z k) ≠ ⊥ ∧ L (z k) ≠ ⊤ := fun k ↦ by
    have hL_bot : L (z k) ≠ ⊥ := fun hb ↦
      absurd (le_bot_iff.1 (hb ▸ hmL (z k))) (EReal.coe_ne_bot mL)
    have hH_top : H (u k) ≠ ⊤ :=
      lt_top_iff_ne_top.1 ((hanti (Nat.zero_le k)).trans_lt (lt_top_iff_ne_top.2 hH0_top))
    exact ⟨fun hb ↦ hL_bot (le_bot_iff.1 (hb ▸ hL_le_H k)), hH_top, hL_bot,
      lt_top_iff_ne_top.1 ((hL_le_H k).trans_lt (lt_top_iff_ne_top.2 hH_top))⟩
  let hReal : ℕ → ℝ := fun k ↦ (H (u k)).toReal
  have hhReal_desc : ∀ k : ℕ, hReal (k + 1) + a * ‖z (k + 1) - z k‖ ^ 2 ≤ hReal k := fun k ↦ by
    have hk := hdesc k
    rw [← EReal.coe_toReal (hfin (k + 1)).2.1 (hfin (k + 1)).1,
      ← EReal.coe_toReal (hfin k).2.1 (hfin k).1, ← EReal.coe_add, EReal.coe_le_coe_iff] at hk
    exact hk
  have hhReal_anti : Antitone hReal := antitone_nat_of_succ_le fun k ↦ by
    linarith [hhReal_desc k, mul_nonneg ha_pos.le (sq_nonneg ‖z (k + 1) - z k‖)]
  have hhReal_ge : ∀ k : ℕ, mL ≤ hReal k := fun k ↦ by
    have h1 : (mL : EReal) ≤ H (u k) := (hmL (z k)).trans (hL_le_H k)
    rwa [← EReal.coe_toReal (hfin k).2.1 (hfin k).1, EReal.coe_le_coe_iff] at h1
  let H_inf : ℝ := ⨅ k : ℕ, hReal k
  have hhReal_lim : Tendsto hReal atTop (𝓝 H_inf) :=
    tendsto_atTop_ciInf hhReal_anti ⟨mL, by rintro _ ⟨k, rfl⟩; exact hhReal_ge k⟩
  have hH_lim : Tendsto (fun k ↦ H (u k)) atTop (𝓝 (H_inf : EReal)) :=
    (tendsto_ereal_iff_tendsto_toReal (EReal.coe_ne_bot H_inf) (EReal.coe_ne_top H_inf)
      (Eventually.of_forall fun k ↦ ⟨(hfin k).1, (hfin k).2.1⟩)).2 (by simpa using hhReal_lim)
  have hsumm : Summable (fun k : ℕ ↦ ‖z (k + 1) - z k‖ ^ 2) := by
    have hsum_a : Summable (fun k : ℕ ↦ a * ‖z (k + 1) - z k‖ ^ 2) :=
      summable_of_sum_range_le (c := hReal 0 - mL) (fun _ ↦ mul_nonneg ha_pos.le (sq_nonneg _))
        fun K ↦ by
          have htel : ∑ k ∈ Finset.range K, (hReal k - hReal (k + 1)) = hReal 0 - hReal K := by
            induction K with | zero => simp | succ K ih => rw [Finset.sum_range_succ, ih]; ring
          exact (Finset.sum_le_sum fun k _ ↦ show _ ≤ hReal k - hReal (k + 1) by
            linarith [hhReal_desc k]).trans (by linarith [htel, hhReal_ge K])
    exact (hsum_a.mul_left a⁻¹).congr fun k ↦ inv_mul_cancel_left₀ ha_pos.ne' _
  have hdiff_lim : Tendsto (fun k : ℕ ↦ ‖z (k + 1) - z k‖) atTop (𝓝 0) := by
    simpa [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp
      hsumm.tendsto_atTop_zero).congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hΔ_lim : Tendsto (stepNormDiff (z 0) (z 0) z) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 2).1
      (hdiff_lim.congr fun k ↦ (stepNormDiff_add_two (z 0) (z 0) z k).symm)
  have hLReal_eq : ∀ k : ℕ, (L (z k)).toReal = hReal k -
      ((α₁ + α₂) / 2 * stepNormDiff (z 0) (z 0) z (k + 1) ^ 2 +
        α₂ / 2 * stepNormDiff (z 0) (z 0) z k ^ 2) := fun k ↦ by
    have heq2 : H (u k) = (((L (z k)).toReal +
        ((α₁ + α₂) / 2 * stepNormDiff (z 0) (z 0) z (k + 1) ^ 2 +
          α₂ / 2 * stepNormDiff (z 0) (z 0) z k ^ 2) : ℝ) : EReal) := by
      rw [hH_expand k, stepNormDiff_def, stepNormDiff_def, seqExt_add_two]
      conv_lhs => rw [← EReal.coe_toReal (hfin k).2.2.2 (hfin k).2.2.1, ← EReal.coe_add]
    have hreal : hReal k = (L (z k)).toReal +
        ((α₁ + α₂) / 2 * stepNormDiff (z 0) (z 0) z (k + 1) ^ 2 +
          α₂ / 2 * stepNormDiff (z 0) (z 0) z k ^ 2) := by
      dsimp only [hReal]; rw [heq2, EReal.toReal_coe]
    linarith
  have hquad0 : Tendsto (fun k : ℕ ↦ (α₁ + α₂) / 2 * stepNormDiff (z 0) (z 0) z (k + 1) ^ 2 +
      α₂ / 2 * stepNormDiff (z 0) (z 0) z k ^ 2) atTop (𝓝 0) := by
    simpa using (((hΔ_lim.comp (tendsto_add_atTop_nat 1)).pow 2).const_mul ((α₁ + α₂) / 2)).add
      ((hΔ_lim.pow 2).const_mul (α₂ / 2))
  have hLReal_lim : Tendsto (fun k ↦ (L (z k)).toReal) atTop (𝓝 H_inf) := by
    simpa [sub_zero] using (hhReal_lim.sub hquad0).congr fun k ↦ (hLReal_eq k).symm
  have hL_lim : Tendsto (fun k ↦ L (z k)) atTop (𝓝 (H_inf : EReal)) :=
    (tendsto_ereal_iff_tendsto_toReal (EReal.coe_ne_bot H_inf) (EReal.coe_ne_top H_inf)
      (Eventually.of_forall fun k ↦ ⟨(hfin k).2.2.1, (hfin k).2.2.2⟩)).2 (by simpa using hLReal_lim)
  exact ⟨satisfiesH1_iff.2 ⟨ha_pos, hdesc⟩, hanti, hfin,
    ⟨H_inf, hhReal_lim, hH_lim, hLReal_lim, hL_lim⟩, hsumm, hdiff_lim⟩

/-- Block subgradient `s_{k+1} ∈ ∂L(x_{k+1}, y_{k+1})` from Eqs. (3.18)–(3.19) of Lemma 3.2. -/
@[nolint defsWithUnderscore]
def tiBPALMBlockSubgrad (Q : TwoBlockSpace X Y → ℝ) (φ₁ : X → ℝ) (φ₂ : Y → ℝ)
    (α₁k β₁k α₂k β₂k : ℕ → ℝ) (x : ℕ → X) (y : ℕ → Y) (k : ℕ) : TwoBlockSpace X Y :=
  let sx := seqExt (x 0) (x 0) x; let sy := seqExt (y 0) (y 0) y
  twoBlockMk (blockGradX Q (x (k + 1)) (y (k + 1)) - blockGradX Q (x k) (y k) +
      gradient φ₁ (x k) - gradient φ₁ (x (k + 1)) + α₁k k • (x k - sx (k + 1)) +
      α₂k k • (sx (k + 1) - sx k))
    (blockGradY Q (x (k + 1)) (y (k + 1)) - blockGradY Q (x (k + 1)) (y k) +
      gradient φ₂ (y k) - gradient φ₂ (y (k + 1)) + β₁k k • (y k - sy (k + 1)) +
      β₂k k • (sy (k + 1) - sy k))
@[simp, grind =] theorem tiBPALMBlockSubgrad_apply (Q : TwoBlockSpace X Y → ℝ)
    (φ₁ : X → ℝ) (φ₂ : Y → ℝ) (α₁k β₁k α₂k β₂k : ℕ → ℝ) (x : ℕ → X) (y : ℕ → Y) (k : ℕ) :
    tiBPALMBlockSubgrad Q φ₁ φ₂ α₁k β₁k α₂k β₂k x y k = twoBlockMk
      (blockGradX Q (x (k + 1)) (y (k + 1)) - blockGradX Q (x k) (y k) + gradient φ₁ (x k) -
        gradient φ₁ (x (k + 1)) + α₁k k • (x k - seqExt (x 0) (x 0) x (k + 1)) +
        α₂k k • (seqExt (x 0) (x 0) x (k + 1) - seqExt (x 0) (x 0) x k))
      (blockGradY Q (x (k + 1)) (y (k + 1)) - blockGradY Q (x (k + 1)) (y k) + gradient φ₂ (y k) -
        gradient φ₂ (y (k + 1)) + β₁k k • (y k - seqExt (y 0) (y 0) y (k + 1)) +
        β₂k k • (seqExt (y 0) (y 0) y (k + 1) - seqExt (y 0) (y 0) y k)) := by rfl
theorem tiBPALMBlockSubgrad_def (Q : TwoBlockSpace X Y → ℝ) (φ₁ : X → ℝ) (φ₂ : Y → ℝ)
    (α₁k β₁k α₂k β₂k : ℕ → ℝ) (x : ℕ → X) (y : ℕ → Y) (k : ℕ) :
    tiBPALMBlockSubgrad Q φ₁ φ₂ α₁k β₁k α₂k β₂k x y k = twoBlockMk
      (blockGradX Q (x (k + 1)) (y (k + 1)) - blockGradX Q (x k) (y k) + gradient φ₁ (x k) -
        gradient φ₁ (x (k + 1)) + α₁k k • (x k - seqExt (x 0) (x 0) x (k + 1)) +
        α₂k k • (seqExt (x 0) (x 0) x (k + 1) - seqExt (x 0) (x 0) x k))
      (blockGradY Q (x (k + 1)) (y (k + 1)) - blockGradY Q (x (k + 1)) (y k) + gradient φ₂ (y k) -
        gradient φ₂ (y (k + 1)) + β₁k k • (y k - seqExt (y 0) (y 0) y (k + 1)) +
        β₂k k • (seqExt (y 0) (y 0) y (k + 1) - seqExt (y 0) (y 0) y k)) := by rfl

/-- Benefit-function subgradient `w_{k+1} ∈ ∂H(z_{k+1}, z_k, z_{k-1})` from Eq. (3.13). -/
@[nolint defsWithUnderscore]
def tiBPALMSubgradSeq (Q : TwoBlockSpace X Y → ℝ) (φ₁ : X → ℝ) (φ₂ : Y → ℝ)
    (α₁ α₂ : ℝ) (α₁k β₁k α₂k β₂k : ℕ → ℝ) (x : ℕ → X) (y : ℕ → Y) (k : ℕ) :
    ThreeStepSpace (TwoBlockSpace X Y) :=
  let z : ℕ → TwoBlockSpace X Y := fun n ↦ twoBlockMk (x n) (y n)
  let sz := seqExt (z 0) (z 0) z
  threeStepMk (tiBPALMBlockSubgrad Q φ₁ φ₂ α₁k β₁k α₂k β₂k x y k + (α₁ + α₂) • (z (k + 1) - z k))
    ((α₁ + α₂) • (z k - z (k + 1)) + α₂ • (z k - sz (k + 1))) (α₂ • (sz (k + 1) - z k))
@[simp, grind =] theorem tiBPALMSubgradSeq_apply (Q : TwoBlockSpace X Y → ℝ)
    (φ₁ : X → ℝ) (φ₂ : Y → ℝ) (α₁ α₂ : ℝ) (α₁k β₁k α₂k β₂k : ℕ → ℝ) (x : ℕ → X) (y : ℕ → Y)
    (k : ℕ) : tiBPALMSubgradSeq Q φ₁ φ₂ α₁ α₂ α₁k β₁k α₂k β₂k x y k = threeStepMk
      (tiBPALMBlockSubgrad Q φ₁ φ₂ α₁k β₁k α₂k β₂k x y k +
        (α₁ + α₂) • (twoBlockMk (x (k + 1)) (y (k + 1)) - twoBlockMk (x k) (y k)))
      ((α₁ + α₂) • (twoBlockMk (x k) (y k) - twoBlockMk (x (k + 1)) (y (k + 1))) +
        α₂ • (twoBlockMk (x k) (y k) - seqExt (twoBlockMk (x 0) (y 0))
          (twoBlockMk (x 0) (y 0)) (fun n ↦ twoBlockMk (x n) (y n)) (k + 1)))
      (α₂ • (seqExt (twoBlockMk (x 0) (y 0)) (twoBlockMk (x 0) (y 0))
        (fun n ↦ twoBlockMk (x n) (y n)) (k + 1) - twoBlockMk (x k) (y k))) := by rfl
theorem tiBPALMSubgradSeq_def (Q : TwoBlockSpace X Y → ℝ) (φ₁ : X → ℝ) (φ₂ : Y → ℝ)
    (α₁ α₂ : ℝ) (α₁k β₁k α₂k β₂k : ℕ → ℝ) (x : ℕ → X) (y : ℕ → Y) (k : ℕ) :
    tiBPALMSubgradSeq Q φ₁ φ₂ α₁ α₂ α₁k β₁k α₂k β₂k x y k = threeStepMk
      (tiBPALMBlockSubgrad Q φ₁ φ₂ α₁k β₁k α₂k β₂k x y k +
        (α₁ + α₂) • (twoBlockMk (x (k + 1)) (y (k + 1)) - twoBlockMk (x k) (y k)))
      ((α₁ + α₂) • (twoBlockMk (x k) (y k) - twoBlockMk (x (k + 1)) (y (k + 1))) +
        α₂ • (twoBlockMk (x k) (y k) - seqExt (twoBlockMk (x 0) (y 0))
          (twoBlockMk (x 0) (y 0)) (fun n ↦ twoBlockMk (x n) (y n)) (k + 1)))
      (α₂ • (seqExt (twoBlockMk (x 0) (y 0)) (twoBlockMk (x 0) (y 0))
        (fun n ↦ twoBlockMk (x n) (y n)) (k + 1) - twoBlockMk (x k) (y k))) := by rfl

private lemma singleBlock_subgrad_mem {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {σ : E → EReal} {φ : E → ℝ} {α₁k α₂k : ℝ} {gQ uNext uk uPrev uPrev2 : E}
    (hprop : VariationalAnalysis.IsProperPotential σ) (hφ_c1 : ContDiff ℝ 1 φ)
    (hmin : IsMinOn (fun z ↦ σ z + ((⟪z, gQ⟫_ℝ + bregmanDivergence φ z uk +
      α₁k * ⟪z, uPrev - uk⟫_ℝ + α₂k * ⟪z, uPrev2 - uPrev⟫_ℝ : ℝ) : EReal)) Set.univ uNext) :
    -gQ + gradient φ uk - gradient φ uNext + α₁k • (uk - uPrev) + α₂k • (uPrev - uPrev2) ∈
      VariationalAnalysis.innerLimitingSubdiff σ uNext := by
  let v : E := gQ + α₁k • (uPrev - uk) + α₂k • (uPrev2 - uPrev)
  let hφuk : DifferentiableAt ℝ φ uk := hφ_c1.differentiable one_ne_zero uk
  let q : E → ℝ := fun z ↦ (innerSL ℝ v) z + (φ z - φ uk - (innerSL ℝ (gradient φ uk)) (z - uk))
  have hq_eq : (fun z ↦ σ z + ((⟪z, gQ⟫_ℝ + bregmanDivergence φ z uk +
      α₁k * ⟪z, uPrev - uk⟫_ℝ + α₂k * ⟪z, uPrev2 - uPrev⟫_ℝ : ℝ) : EReal)) =
      fun z ↦ σ z + (q z : EReal) := funext fun z ↦ by
    simp only [q, v, bregmanDivergence_eq_sub_inner_gradient hφuk z, innerSL_apply_apply,
      inner_add_left, inner_smul_left, conj_trivial]
    rw [real_inner_comm gQ z, real_inner_comm (uPrev - uk) z, real_inner_comm (uPrev2 - uPrev) z]
    congr 1; congr 1; ring
  have hq_c1 : ContDiff ℝ 1 q := (innerSL ℝ v).contDiff.add ((hφ_c1.sub contDiff_const).sub
    ((innerSL ℝ (gradient φ uk)).contDiff.comp (contDiff_id.sub contDiff_const)))
  have hq_grad : HasGradientAt q (v + gradient φ uNext - gradient φ uk) uNext := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := (innerSL ℝ v).hasFDerivAt (x := uNext)
    have h2 := (hφ_c1.differentiable one_ne_zero uNext).hasGradientAt.hasFDerivAt
    have h3 : HasFDerivAt (fun z ↦ (innerSL ℝ (gradient φ uk)) (z - uk))
        (innerSL ℝ (gradient φ uk)) uNext :=
      (((innerSL ℝ (gradient φ uk)).hasFDerivAt.comp uNext
        ((hasFDerivAt_id uNext).sub_const uk))).congr_fderiv (ContinuousLinearMap.comp_id _)
    refine (h1.add ((h2.sub_const (φ uk)).sub h3)).congr_fderiv ?_
    ext w; simp [innerSL_apply_apply]; ring
  have hprop_q : VariationalAnalysis.IsProperPotential (fun z ↦ σ z + (q z : EReal)) := by
    obtain ⟨z₀, hz₀⟩ := hprop.exists_ne_top
    refine VariationalAnalysis.isProperPotential_iff.2
      ⟨fun z ↦ EReal.add_ne_bot_iff.2 ⟨hprop.ne_bot z, EReal.coe_ne_bot _⟩, z₀, ?_⟩
    rw [← EReal.coe_toReal hz₀ (hprop.ne_bot z₀), ← EReal.coe_add]; exact EReal.coe_ne_top _
  have h0 : (0 : E) ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ σ z + (q z : EReal))
      uNext := mem_criticalSet_iff.1 (mem_criticalSet_of_isMinOn_univ hprop_q (hq_eq ▸ hmin))
  rw [mem_innerLimitingSubdiff_add_coe_iff_of_contDiffAt hq_c1.contDiffAt, hq_grad.gradient] at h0
  convert h0 using 1; dsimp only [v]
  rw [← neg_sub uk uPrev, ← neg_sub uPrev uPrev2, smul_neg, smul_neg]; abel

/-- Eqs. (3.18)–(3.19) of Lemma 3.2: `tiBPALMBlockSubgrad ... k ∈ ∂L(x_{k+1}, y_{k+1})`. -/
theorem mem_innerLimitingSubdiff_twoBlockObj_tiBPALMBlockSubgrad
    {f : X → EReal} {Q : TwoBlockSpace X Y → ℝ} {g : Y → EReal} {φ₁ : X → ℝ} {φ₂ : Y → ℝ}
    {α₁ α₂ : ℝ} {α₁k β₁k α₂k β₂k : ℕ → ℝ} {x : ℕ → X} {y : ℕ → Y}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hQ_c1 : ContDiff ℝ 1 Q) (hφ₁_c1 : ContDiff ℝ 1 φ₁) (hφ₂_c1 : ContDiff ℝ 1 φ₂)
    (hseq : IsTiBPALMSeq f Q g φ₁ φ₂ α₁ α₂ α₁k β₁k α₂k β₂k x y) (k : ℕ) :
    tiBPALMBlockSubgrad Q φ₁ φ₂ α₁k β₁k α₂k β₂k x y k ∈
      VariationalAnalysis.innerLimitingSubdiff (twoBlockObj f Q g)
        (twoBlockMk (x (k + 1)) (y (k + 1))) := by
  rcases isTiBPALMSeq_iff.1 hseq with ⟨_, _, _, _, hxmin, hymin⟩
  convert mem_innerLimitingSubdiff_twoBlockObj hQ_c1.contDiffAt
    (singleBlock_subgrad_mem hf_prop hφ₁_c1
      (isMinOn_iff.2 fun z hz ↦ by
        simpa only [tiBPALMXSubObj_apply] using isMinOn_iff.1 (hxmin k) z hz))
    (singleBlock_subgrad_mem hg_prop hφ₂_c1
      (isMinOn_iff.2 fun z hz ↦ by
        simpa only [tiBPALMYSubObj_apply] using isMinOn_iff.1 (hymin k) z hz))
    using 1
  rw [tiBPALMBlockSubgrad_apply]; congr 1 <;> abel

private lemma hasGradientAt_and_contDiff_benefitQuad {Z : Type*}
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z] (α₁ α₂ : ℝ)
    (p : ThreeStepSpace Z) :
    HasGradientAt (fun q : ThreeStepSpace Z ↦
        (α₁ + α₂) / 2 * ‖threeStepFst q - threeStepSnd q‖ ^ 2 +
          α₂ / 2 * ‖threeStepSnd q - threeStepTrd q‖ ^ 2)
      (threeStepMk ((α₁ + α₂) • (threeStepFst p - threeStepSnd p))
        ((α₁ + α₂) • (threeStepSnd p - threeStepFst p) + α₂ • (threeStepSnd p - threeStepTrd p))
        (α₂ • (threeStepTrd p - threeStepSnd p))) p ∧
      ContDiff ℝ 1 (fun q : ThreeStepSpace Z ↦
        (α₁ + α₂) / 2 * ‖threeStepFst q - threeStepSnd q‖ ^ 2 +
          α₂ / 2 * ‖threeStepSnd q - threeStepTrd q‖ ^ 2) := by
  let e1 := (WithLp.prodContinuousLinearEquiv 2 ℝ Z (WithLp 2 (Z × Z))).toContinuousLinearMap
  let e2 := (WithLp.prodContinuousLinearEquiv 2 ℝ Z Z).toContinuousLinearMap
  let L₁ : ThreeStepSpace Z →L[ℝ] Z := (ContinuousLinearMap.fst ℝ Z (WithLp 2 (Z × Z))).comp e1
  let L₂ : ThreeStepSpace Z →L[ℝ] Z :=
    (ContinuousLinearMap.fst ℝ Z Z).comp (e2.comp ((ContinuousLinearMap.snd ℝ Z _).comp e1))
  let L₃ : ThreeStepSpace Z →L[ℝ] Z :=
    (ContinuousLinearMap.snd ℝ Z Z).comp (e2.comp ((ContinuousLinearMap.snd ℝ Z _).comp e1))
  have hL₁ : ∀ q, L₁ q = threeStepFst q := fun q ↦ (threeStepFst_def q).symm
  have hL₂ : ∀ q, L₂ q = threeStepSnd q := fun q ↦ (threeStepSnd_def q).symm
  have hL₃ : ∀ q, L₃ q = threeStepTrd q := fun q ↦ (threeStepTrd_def q).symm
  have hfun : (fun q : ThreeStepSpace Z ↦
        (α₁ + α₂) / 2 * ‖threeStepFst q - threeStepSnd q‖ ^ 2 +
          α₂ / 2 * ‖threeStepSnd q - threeStepTrd q‖ ^ 2) =
      fun q ↦ (α₁ + α₂) / 2 * ‖(L₁ - L₂) q‖ ^ 2 + α₂ / 2 * ‖(L₂ - L₃) q‖ ^ 2 :=
    funext fun q ↦ by simp only [sub_apply, hL₁, hL₂, hL₃]
  rw [hfun]; refine ⟨?_, ?_⟩
  · have h12 : HasFDerivAt (fun q : ThreeStepSpace Z ↦ (α₁ + α₂) / 2 * ‖(L₁ - L₂) q‖ ^ 2)
        ((α₁ + α₂) • (innerSL ℝ ((L₁ - L₂) p)).comp (L₁ - L₂)) p := by
      convert ((hasFDerivAt_half_norm_sq ((L₁ - L₂) p)).comp p
        (L₁ - L₂).hasFDerivAt).const_mul (α₁ + α₂) using 1
      ext q; simp [mul_assoc, div_eq_mul_inv]
    have h23 : HasFDerivAt (fun q : ThreeStepSpace Z ↦ α₂ / 2 * ‖(L₂ - L₃) q‖ ^ 2)
        (α₂ • (innerSL ℝ ((L₂ - L₃) p)).comp (L₂ - L₃)) p := by
      convert ((hasFDerivAt_half_norm_sq ((L₂ - L₃) p)).comp p
        (L₂ - L₃).hasFDerivAt).const_mul α₂ using 1
      ext q; simp [mul_assoc, div_eq_mul_inv]
    rw [hasGradientAt_iff_hasFDerivAt]; refine (h12.add h23).congr_fderiv ?_
    ext q; simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
      innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul, hL₁, hL₂, hL₃]
    rw [← threeStepMk_eta q, inner_threeStepMk]
    simp only [threeStepFst_mk, threeStepSnd_mk, threeStepTrd_mk, inner_add_left,
      inner_smul_left, inner_sub_right, inner_sub_left, conj_trivial]; ring
  · have hns : ∀ M : ThreeStepSpace Z →L[ℝ] Z, ContDiff ℝ 1 (fun q ↦ ‖M q‖ ^ 2) := fun M ↦ by
      rw [show (fun q ↦ ‖M q‖ ^ 2) = fun q ↦ ⟪M q, M q⟫_ℝ from
        funext fun q ↦ (real_inner_self_eq_norm_sq (M q)).symm]
      exact M.contDiff.inner ℝ M.contDiff
    exact (contDiff_const.mul (hns (L₁ - L₂))).add (contDiff_const.mul (hns (L₂ - L₃)))

/-- Subdifferential characterization of `benefitFun L α₁ α₂` via `innerLimitingSubdiff L`. -/
theorem mem_innerLimitingSubdiff_benefitFun_iff {Z : Type*}
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    {L : Z → EReal} {α₁ α₂ : ℝ} {p w : ThreeStepSpace Z} :
    w ∈ VariationalAnalysis.innerLimitingSubdiff (benefitFun L α₁ α₂) p ↔
      threeStepFst w - (α₁ + α₂) • (threeStepFst p - threeStepSnd p) ∈
          VariationalAnalysis.innerLimitingSubdiff L (threeStepFst p) ∧
        threeStepSnd w = (α₁ + α₂) • (threeStepSnd p - threeStepFst p) +
          α₂ • (threeStepSnd p - threeStepTrd p) ∧
        threeStepTrd w = α₂ • (threeStepTrd p - threeStepSnd p) := by
  let q : ThreeStepSpace Z → ℝ := fun r ↦
    (α₁ + α₂) / 2 * ‖threeStepFst r - threeStepSnd r‖ ^ 2 +
      α₂ / 2 * ‖threeStepSnd r - threeStepTrd r‖ ^ 2
  obtain ⟨hq_grad, hq_c1⟩ := hasGradientAt_and_contDiff_benefitQuad α₁ α₂ p
  have hfun : benefitFun L α₁ α₂ = fun r ↦ L (threeStepFst r) + (q r : EReal) :=
    funext fun r ↦ benefitFun_apply L α₁ α₂ r
  rw [hfun, mem_innerLimitingSubdiff_add_coe_iff_of_contDiffAt hq_c1.contDiffAt, hq_grad.gradient,
    VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    show (fun r : ThreeStepSpace Z ↦ L (threeStepFst r)) = fun r ↦ L r.fst from
      funext fun r ↦ by rw [threeStepFst_def]; rfl,
    VariationalAnalysis.mem_limitingSubdiff_withLp_fst_iff]
  let g1 : Z := (α₁ + α₂) • (threeStepFst p - threeStepSnd p)
  let g2 : Z := (α₁ + α₂) • (threeStepSnd p - threeStepFst p) +
    α₂ • (threeStepSnd p - threeStepTrd p)
  let g3 : Z := α₂ • (threeStepTrd p - threeStepSnd p)
  let d : ThreeStepSpace Z := w - threeStepMk g1 g2 g3
  let sym : Z × WithLp 2 (Z × Z) →L[ℝ] ThreeStepSpace Z :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ Z (WithLp 2 (Z × Z))).symm
  have hd1 : (innerSL ℝ d).comp (sym.comp (.inl ℝ Z (WithLp 2 (Z × Z)))) =
      innerSL ℝ (threeStepFst w - g1) := by
    ext v; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      innerSL_apply_apply]
    rw [show sym (v, 0) = threeStepMk v 0 0 from (threeStepMk_def v 0 0).symm,
      ← threeStepMk_eta d, inner_threeStepMk]; simp [d]
  have hd2 : (innerSL ℝ d).comp (sym.comp (.inr ℝ Z (WithLp 2 (Z × Z)))) = 0 ↔
      threeStepSnd w = g2 ∧ threeStepTrd w = g3 := by
    refine ⟨fun h0 ↦ ?_, fun ⟨h2, h3⟩ ↦ ?_⟩
    · have hev : ∀ u v : Z, ⟪threeStepSnd d, u⟫_ℝ + ⟪threeStepTrd d, v⟫_ℝ = 0 := fun u v ↦ by
        have h := congrArg (fun f ↦ f (WithLp.toLp 2 (u, v))) h0
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
          zero_apply, innerSL_apply_apply] at h
        rw [show sym (0, WithLp.toLp 2 (u, v)) = threeStepMk 0 u v from
          (threeStepMk_def 0 u v).symm, ← threeStepMk_eta d, inner_threeStepMk] at h
        simpa using h
      exact ⟨sub_eq_zero.1 (by simpa [d, real_inner_self_eq_norm_sq] using hev (threeStepSnd d) 0),
        sub_eq_zero.1 (by simpa [d, real_inner_self_eq_norm_sq] using hev 0 (threeStepTrd d))⟩
    · ext r; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        zero_apply, innerSL_apply_apply]
      rw [show sym (0, r) = threeStepMk 0 (WithLp.ofLp r).1 (WithLp.ofLp r).2 from
        (threeStepMk_def 0 (WithLp.ofLp r).1 (WithLp.ofLp r).2).symm,
        ← threeStepMk_eta d, inner_threeStepMk]; simp [d, h2, h3]
  change (innerSL ℝ d).comp _ ∈ _ ∧ (innerSL ℝ d).comp _ = 0 ↔ _
  rw [hd1, hd2, ← VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    show p.fst = threeStepFst p from (threeStepFst_def p).symm]

/-- Diagonal critical-point equivalence `(z, z, z) ∈ crit H ↔ z ∈ crit L` (Lemma 3.3(iii)). -/
theorem threeStepMk_mem_criticalSet_benefitFun_iff {Z : Type*}
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    {L : Z → EReal} {α₁ α₂ : ℝ} {z : Z} :
    threeStepMk z z z ∈ criticalSet (benefitFun L α₁ α₂) ↔ z ∈ criticalSet L := by
  have h0 : (0 : ThreeStepSpace Z) = threeStepMk 0 0 0 := by rw [threeStepMk_def]; rfl
  rw [mem_criticalSet_iff, mem_criticalSet_iff, mem_innerLimitingSubdiff_benefitFun_iff, h0]; simp

/-- Lemma 3.2 Eq. (3.14): `tiBPALMSubgradSeq ... k ∈ ∂H(z_{k+1}, z_k, z_{k-1})`. -/
theorem mem_innerLimitingSubdiff_benefitFun_tiBPALMSubgradSeq
    {f : X → EReal} {Q : TwoBlockSpace X Y → ℝ} {g : Y → EReal} {φ₁ : X → ℝ} {φ₂ : Y → ℝ}
    {α₁ α₂ : ℝ} {α₁k β₁k α₂k β₂k : ℕ → ℝ} {x : ℕ → X} {y : ℕ → Y}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hQ_c1 : ContDiff ℝ 1 Q) (hφ₁_c1 : ContDiff ℝ 1 φ₁) (hφ₂_c1 : ContDiff ℝ 1 φ₂)
    (hseq : IsTiBPALMSeq f Q g φ₁ φ₂ α₁ α₂ α₁k β₁k α₂k β₂k x y) (k : ℕ) :
    tiBPALMSubgradSeq Q φ₁ φ₂ α₁ α₂ α₁k β₁k α₂k β₂k x y k ∈
      VariationalAnalysis.innerLimitingSubdiff (benefitFun (twoBlockObj f Q g) α₁ α₂)
        (twoStepTripleSeq (twoBlockMk (x 0) (y 0)) (twoBlockMk (x 0) (y 0))
          (fun n ↦ twoBlockMk (x n) (y n)) (k + 1)) := by
  rw [mem_innerLimitingSubdiff_benefitFun_iff, tiBPALMSubgradSeq_apply]
  refine ⟨?_, by simp [twoStepTripleSeq_def], by simp [twoStepTripleSeq_def]⟩
  simp only [threeStepFst_mk, threeStepSnd_mk, twoStepTripleSeq_def, seqExt_add_two,
    add_sub_cancel_right]
  exact mem_innerLimitingSubdiff_twoBlockObj_tiBPALMBlockSubgrad hf_prop hg_prop hQ_c1
    hφ₁_c1 hφ₂_c1 hseq k

private lemma norm_subgrad_combo_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (a b c d e : E) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ‖a + b - c + α • d + β • e‖ ≤ ‖a‖ + ‖b - c‖ + α * ‖d‖ + β * ‖e‖ := by
  rw [show a + b - c + α • d + β • e = (a + (b - c)) + (α • d + β • e) by abel]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans_eq ?_)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]; ring

/-- Lemma 3.2 Eq. (3.15): under boundedness of `{z_k}`, bounded-set Lipschitz continuity of `∇Q`,
and Lipschitz continuity of `∇φ₁, ∇φ₂`, `‖w_{k+1}‖` satisfies the relative error bound (3.15). -/
theorem norm_tiBPALMSubgradSeq_le {f : X → EReal} {Q : TwoBlockSpace X Y → ℝ} {g : Y → EReal}
    {φ₁ : X → ℝ} {φ₂ : Y → ℝ} {L₁ : Y → ℝ} {L₂ : X → ℝ}
    {Lgradφ₁ Lgradφ₂ α₁ α₂ : ℝ} {α₁k β₁k α₂k β₂k : ℕ → ℝ} {x : ℕ → X} {y : ℕ → Y}
    (hQ_c1 : ContDiff ℝ 1 Q)
    (hQ_lip_bdd : ∀ s : Set (TwoBlockSpace X Y), Bornology.IsBounded s →
      ∃ M > (0 : ℝ), ∀ z₁ ∈ s, ∀ z₂ ∈ s, ‖gradient Q z₁ - gradient Q z₂‖ ≤ M * ‖z₁ - z₂‖)
    (hlip : HasBlockLipschitzGrad Q L₁ L₂)
    (hφ₁_lip : ∀ u v : X, ‖gradient φ₁ u - gradient φ₁ v‖ ≤ Lgradφ₁ * ‖u - v‖)
    (hφ₂_lip : ∀ u v : Y, ‖gradient φ₂ u - gradient φ₂ v‖ ≤ Lgradφ₂ * ‖u - v‖)
    (hseq : IsTiBPALMSeq f Q g φ₁ φ₂ α₁ α₂ α₁k β₁k α₂k β₂k x y)
    (hbdd : Bornology.IsBounded (Set.range fun n ↦ twoBlockMk (x n) (y n))) :
    ∃ M > (0 : ℝ), ∀ k : ℕ,
      ‖tiBPALMSubgradSeq Q φ₁ φ₂ α₁ α₂ α₁k β₁k α₂k β₂k x y k‖ ≤
        (M + Lgradφ₁ + 2 * α₁ + 2 * α₂) * ‖x (k + 1) - x k‖ +
        (M + L₂ (x (k + 1)) + Lgradφ₂ + 2 * α₁ + 2 * α₂) * ‖y (k + 1) - y k‖ +
        (α₁ + 2 * α₂) * (‖seqExt (x 0) (x 0) x (k + 2) - seqExt (x 0) (x 0) x (k + 1)‖ +
          ‖seqExt (y 0) (y 0) y (k + 2) - seqExt (y 0) (y 0) y (k + 1)‖) +
        α₂ * (‖seqExt (x 0) (x 0) x (k + 1) - seqExt (x 0) (x 0) x k‖ +
          ‖seqExt (y 0) (y 0) y (k + 1) - seqExt (y 0) (y 0) y k‖) := by
  rcases isTiBPALMSeq_iff.1 hseq with ⟨_, hα₁, hα₂, hweights, _, _⟩
  obtain ⟨M, hM_pos, hM⟩ := hQ_lip_bdd (Set.range fun n ↦ twoBlockMk (x n) (y n)) hbdd
  refine ⟨M, hM_pos, fun k ↦ ?_⟩
  let z : ℕ → TwoBlockSpace X Y := fun n ↦ twoBlockMk (x n) (y n)
  let sx := seqExt (x 0) (x 0) x; let sy := seqExt (y 0) (y 0) y; let sz := seqExt (z 0) (z 0) z
  have hsz_eq : ∀ n, sz n = twoBlockMk (sx n) (sy n) := seqExt_twoBlockMk x y
  rcases hweights k with ⟨⟨hα10, hα1le⟩, ⟨hβ10, hβ1le⟩, ⟨hα20, hα2le⟩, ⟨hβ20, hβ2le⟩⟩
  have hzk1 : ‖z (k + 1) - z k‖ ≤ ‖x (k + 1) - x k‖ + ‖y (k + 1) - y k‖ := by
    dsimp [z]; rw [twoBlockMk_sub]; exact norm_twoBlockMk_le_add _ _
  have hzk0 : ‖z k - sz (k + 1)‖ ≤ ‖sx (k + 2) - sx (k + 1)‖ + ‖sy (k + 2) - sy (k + 1)‖ := by
    rw [hsz_eq (k + 1)]; dsimp [z, sx, sy]; rw [seqExt_add_two, seqExt_add_two, twoBlockMk_sub]
    exact norm_twoBlockMk_le_add _ _
  have hQx : ‖blockGradX Q (x (k + 1)) (y (k + 1)) - blockGradX Q (x k) (y k)‖ ≤
      M * (‖x (k + 1) - x k‖ + ‖y (k + 1) - y k‖) := by
    have h1 : ‖blockGradX Q (x (k + 1)) (y (k + 1)) - blockGradX Q (x k) (y k)‖ ≤
        ‖gradient Q (z (k + 1)) - gradient Q (z k)‖ := by
      rw [gradient_eq_twoBlockMk_blockGrad (hQ_c1.differentiable one_ne_zero (z (k + 1))),
        gradient_eq_twoBlockMk_blockGrad (hQ_c1.differentiable one_ne_zero (z k)), twoBlockMk_sub]
      exact (norm_le_norm_twoBlockMk _ _).1
    exact h1.trans ((hM (z (k + 1)) ⟨k + 1, rfl⟩ (z k) ⟨k, rfl⟩).trans
      (mul_le_mul_of_nonneg_left hzk1 hM_pos.le))
  have hQy := (hasBlockLipschitzGrad_iff.1 hlip).2 (x (k + 1)) (y (k + 1)) (y k)
  have hφ1 : ‖gradient φ₁ (x k) - gradient φ₁ (x (k + 1))‖ ≤ Lgradφ₁ * ‖x (k + 1) - x k‖ := by
    simpa [norm_sub_rev] using hφ₁_lip (x k) (x (k + 1))
  have hφ2 : ‖gradient φ₂ (y k) - gradient φ₂ (y (k + 1))‖ ≤ Lgradφ₂ * ‖y (k + 1) - y k‖ := by
    simpa [norm_sub_rev] using hφ₂_lip (y k) (y (k + 1))
  have hs_le : ‖tiBPALMBlockSubgrad Q φ₁ φ₂ α₁k β₁k α₂k β₂k x y k‖ ≤
      (M + Lgradφ₁) * ‖x (k + 1) - x k‖ + (M + L₂ (x (k + 1)) + Lgradφ₂) * ‖y (k + 1) - y k‖ +
      α₁ * (‖sx (k + 2) - sx (k + 1)‖ + ‖sy (k + 2) - sy (k + 1)‖) +
      α₂ * (‖sx (k + 1) - sx k‖ + ‖sy (k + 1) - sy k‖) := by
    rw [tiBPALMBlockSubgrad_apply]; refine (norm_twoBlockMk_le_add _ _).trans ?_
    have hbx := norm_subgrad_combo_le
      (blockGradX Q (x (k + 1)) (y (k + 1)) - blockGradX Q (x k) (y k))
      (gradient φ₁ (x k)) (gradient φ₁ (x (k + 1))) (x k - sx (k + 1)) (sx (k + 1) - sx k)
      hα10 hα20
    have hby := norm_subgrad_combo_le
      (blockGradY Q (x (k + 1)) (y (k + 1)) - blockGradY Q (x (k + 1)) (y k))
      (gradient φ₂ (y k)) (gradient φ₂ (y (k + 1))) (y k - sy (k + 1)) (sy (k + 1) - sy k)
      hβ10 hβ20
    rw [show sx (k + 2) = x k from seqExt_add_two (x 0) (x 0) x k,
      show sy (k + 2) = y k from seqExt_add_two (y 0) (y 0) y k]
    nlinarith [norm_nonneg (x k - sx (k + 1)), norm_nonneg (sx (k + 1) - sx k),
      norm_nonneg (y k - sy (k + 1)), norm_nonneg (sy (k + 1) - sy k)]
  let s := tiBPALMBlockSubgrad Q φ₁ φ₂ α₁k β₁k α₂k β₂k x y k
  have h3le : ∀ a b c : TwoBlockSpace X Y, ‖threeStepMk a b c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := fun a b c ↦ by
    nlinarith [norm_threeStepMk_sq a b c, norm_nonneg a, norm_nonneg b, norm_nonneg c,
      norm_nonneg (threeStepMk a b c)]
  have hw_le := h3le (s + (α₁ + α₂) • (z (k + 1) - z k))
    ((α₁ + α₂) • (z k - z (k + 1)) + α₂ • (z k - sz (k + 1))) (α₂ • (sz (k + 1) - z k))
  have hc1 : ‖s + (α₁ + α₂) • (z (k + 1) - z k)‖ ≤
      ‖s‖ + (α₁ + α₂) * (‖x (k + 1) - x k‖ + ‖y (k + 1) - y k‖) :=
    (norm_add_le s _).trans (add_le_add le_rfl (by
      rw [norm_smul, Real.norm_of_nonneg (add_nonneg hα₁ hα₂)]
      exact mul_le_mul_of_nonneg_left hzk1 (add_nonneg hα₁ hα₂)))
  have hc2 : ‖(α₁ + α₂) • (z k - z (k + 1)) + α₂ • (z k - sz (k + 1))‖ ≤
      (α₁ + α₂) * (‖x (k + 1) - x k‖ + ‖y (k + 1) - y k‖) +
      α₂ * (‖sx (k + 2) - sx (k + 1)‖ + ‖sy (k + 2) - sy (k + 1)‖) :=
    (norm_add_le ((α₁ + α₂) • (z k - z (k + 1))) _).trans (add_le_add
      (by rw [norm_smul, Real.norm_of_nonneg (add_nonneg hα₁ hα₂), norm_sub_rev]
          exact mul_le_mul_of_nonneg_left hzk1 (add_nonneg hα₁ hα₂))
      (by rw [norm_smul, Real.norm_of_nonneg hα₂]; exact mul_le_mul_of_nonneg_left hzk0 hα₂))
  have hc3 : ‖α₂ • (sz (k + 1) - z k)‖ ≤
      α₂ * (‖sx (k + 2) - sx (k + 1)‖ + ‖sy (k + 2) - sy (k + 1)‖) := by
    rw [norm_smul, Real.norm_of_nonneg hα₂, norm_sub_rev]; exact mul_le_mul_of_nonneg_left hzk0 hα₂
  rw [tiBPALMSubgradSeq_apply]; change ‖threeStepMk _ _ _‖ ≤ _; linarith
end BenefitAndLemmas
end Papers.arxiv_2306_07614
end
end
