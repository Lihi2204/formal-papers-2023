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

public import Papers.arxiv_2306_07614.BenefitFunction

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Calculus.Gradient

/-!
# Global Convergence of TiBPALM (`Lemma 3.3` and `Theorem 3.1`)

This module formalizes Section 3 (`Lemma 3.3`, and `Theorem 3.1`)
of Chenzheng Guo and Jing Zhao, *"Two-step inertial Bregman proximal alternating linearized
minimization algorithm for nonconvex and nonsmooth problems"*, `arXiv:2306.07614v1`, under standard
Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- `Papers.arxiv_2306_07614.exists_real_lowerBound_of_isCoercive`: any proper, lower
  semicontinuous, coercive `EReal`-valued functional on a proper normed space is bounded below by a
  finite real constant.
- `Papers.arxiv_2306_07614.tiBPALM_lemma33`: boundedness of iterates, nonemptiness of
  `PaperLib.Optimization.omegaLimitSet`, objective and benefit convergence along cluster
  subsequences, and limiting criticality `ω(z_k) ⊆ criticalSet L`.
- `Papers.arxiv_2306_07614.tiBPALM_theorem31`: verification of `(H1)`–`(H3)` for `benefitFun L`,
  finite length `Summable (fun k ↦ ‖z (k + 1) - z k‖)`, and global convergence to a critical point
  under `HasKLPropertyAt`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_07614

open Filter Set Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### Coercive lower bounds and two-block regularity -/

private lemma exists_isMinOn_compact_lsc {E : Type*} [TopologicalSpace E] [T2Space E]
    {K : Set E} (hK : IsCompact K) (hKne : K.Nonempty) {Φ : E → EReal}
    (hΦ : LowerSemicontinuous Φ) : ∃ y ∈ K, IsMinOn Φ K y := by
  let S : K → Set E := fun z ↦ K ∩ {w | Φ w ≤ Φ z.1}
  have hS_dir : Directed (· ⊇ ·) S := fun z₁ z₂ ↦ by
    rcases le_total (Φ z₁.1) (Φ z₂.1) with hle | hle
    · exact ⟨z₁, fun _ h ↦ h, fun _ h ↦ ⟨h.1, h.2.trans hle⟩⟩
    · exact ⟨z₂, fun _ h ↦ ⟨h.1, h.2.trans hle⟩, fun _ h ↦ h⟩
  have : Nonempty K := hKne.to_subtype
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S hS_dir
    (fun z ↦ ⟨z.1, z.2, show Φ z.1 ≤ Φ z.1 from le_rfl⟩)
    (fun z ↦ hK.inter_right (hΦ.isClosed_preimage (Φ z.1)))
    (fun z ↦ hK.isClosed.inter (hΦ.isClosed_preimage (Φ z.1)))
  obtain ⟨z₀, hz₀⟩ := hKne
  exact ⟨y, (mem_iInter.1 hy ⟨z₀, hz₀⟩).1, fun z hz ↦ (mem_iInter.1 hy ⟨z, hz⟩).2⟩

/-- Any proper, lower semicontinuous, coercive functional on a proper normed group is bounded below
by a finite real constant. -/
theorem exists_real_lowerBound_of_isCoercive {Z : Type*} [NormedAddCommGroup Z] [ProperSpace Z]
    {L : Z → EReal} (hprop : VariationalAnalysis.IsProperPotential L)
    (hlsc : LowerSemicontinuous L) (hcoer : VariationalAnalysis.IsCoercive L) :
    ∃ mL : ℝ, ∀ z : Z, (mL : EReal) ≤ L z := by
  obtain ⟨R, hR⟩ := VariationalAnalysis.isCoercive_iff_forall_exists.1 hcoer 0
  let R' : ℝ := max R 0
  obtain ⟨zMin, _, hmin⟩ := exists_isMinOn_compact_lsc (isCompact_closedBall (0 : Z) R')
    ⟨0, Metric.mem_closedBall_self (le_max_right R 0)⟩ hlsc
  refine ⟨min 0 (L zMin).toReal, fun z ↦ ?_⟩
  by_cases hz : z ∈ Metric.closedBall (0 : Z) R'
  · rcases eq_or_ne (L zMin) ⊤ with htop | htop
    · calc ((min 0 (L zMin).toReal : ℝ) : EReal) ≤ (⊤ : EReal) := le_top
        _ = L zMin := htop.symm
        _ ≤ L z := hmin hz
    · calc ((min 0 (L zMin).toReal : ℝ) : EReal) ≤ ((L zMin).toReal : EReal) :=
          EReal.coe_le_coe_iff.2 (min_le_right _ _)
        _ = L zMin := EReal.coe_toReal htop (hprop.ne_bot zMin)
        _ ≤ L z := hmin hz
  · have hR_le : R ≤ ‖z‖ := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
      exact (le_max_left R 0).trans hz.le
    exact (EReal.coe_le_coe_iff.2 (min_le_left _ _)).trans (hR z hR_le)

/-- Properness of `twoBlockObj f Q g` inherited from `f` and `g`. -/
theorem isProperPotential_twoBlockObj {X Y : Type*}
    {f : X → EReal} {Q : TwoBlockSpace X Y → ℝ} {g : Y → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hg_prop : VariationalAnalysis.IsProperPotential g) :
    VariationalAnalysis.IsProperPotential (twoBlockObj f Q g) := by
  refine VariationalAnalysis.isProperPotential_iff.2 ⟨fun z ↦ ?_, ?_⟩
  · rw [twoBlockObj_apply]
    exact EReal.add_ne_bot_iff.2 ⟨EReal.add_ne_bot_iff.2
      ⟨hf_prop.ne_bot _, EReal.coe_ne_bot _⟩, hg_prop.ne_bot _⟩
  · obtain ⟨x₀, hx₀⟩ := hf_prop.exists_ne_top
    obtain ⟨y₀, hy₀⟩ := hg_prop.exists_ne_top
    refine ⟨twoBlockMk x₀ y₀, ?_⟩
    rw [twoBlockObj_mk, ← EReal.coe_toReal hx₀ (hf_prop.ne_bot x₀),
      ← EReal.coe_toReal hy₀ (hg_prop.ne_bot y₀), ← EReal.coe_add, ← EReal.coe_add]
    exact EReal.coe_ne_top _

private lemma lowerSemicontinuous_ereal_add_left {α : Type*} [TopologicalSpace α] {f g : α → EReal}
    (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g)
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ x, g x ≠ ⊥) :
    LowerSemicontinuous (fun x ↦ f x + g x) := by
  intro x y hy; dsimp only at hy
  have hlt : ∀ z : EReal, z ≠ ⊥ → ∃ c : ℝ, (c : EReal) < z := fun z hz ↦ by
    cases z with
    | bot => exact absurd rfl hz
    | top => exact ⟨0, EReal.coe_lt_top 0⟩
    | coe v => exact ⟨v - 1, EReal.coe_lt_coe_iff.2 (by linarith)⟩
  cases y with
  | bot => exact Eventually.of_forall fun z ↦
      bot_lt_iff_ne_bot.2 (EReal.add_ne_bot_iff.2 ⟨hf_bot z, hg_bot z⟩)
  | top => exact absurd hy (not_lt_of_ge le_top)
  | coe r =>
    obtain ⟨a, b, ha, hb, hrab⟩ :
        ∃ a b : ℝ, (a : EReal) < f x ∧ (b : EReal) < g x ∧ r < a + b := by
      cases hfx : f x with
      | bot => exact absurd hfx (hf_bot x)
      | top => obtain ⟨b, hb⟩ := hlt (g x) (hg_bot x); exact ⟨r - b + 1, b, EReal.coe_lt_top _, hb,
          by linarith⟩
      | coe u =>
        cases hgx : g x with
        | bot => exact absurd hgx (hg_bot x)
        | top => exact ⟨u - 1, r - u + 2, EReal.coe_lt_coe_iff.2 (by linarith),
            EReal.coe_lt_top _, by linarith⟩
        | coe v =>
          have hruv := EReal.coe_lt_coe_iff.1 (by simpa only [hfx, hgx, ← EReal.coe_add] using hy)
          exact ⟨u - (u + v - r) / 3, v - (u + v - r) / 3, EReal.coe_lt_coe_iff.2 (by linarith),
            EReal.coe_lt_coe_iff.2 (by linarith), by linarith⟩
    filter_upwards [hf x (a : EReal) ha, hg x (b : EReal) hb] with z hfz hgz
    exact (EReal.coe_lt_coe_iff.2 hrab).trans_le
      (by rw [EReal.coe_add]; exact add_le_add hfz.le hgz.le)

/-- Lower semicontinuity of `twoBlockObj f Q g` inherited from `f`, `g`, and continuous `Q`. -/
theorem lowerSemicontinuous_twoBlockObj {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {f : X → EReal} {Q : TwoBlockSpace X Y → ℝ} {g : Y → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f) (hf_lsc : LowerSemicontinuous f)
    (hQ_cont : Continuous Q)
    (hg_prop : VariationalAnalysis.IsProperPotential g) (hg_lsc : LowerSemicontinuous g) :
    LowerSemicontinuous (twoBlockObj f Q g) := by
  rw [show twoBlockObj f Q g = fun z : TwoBlockSpace X Y ↦
      (f (twoBlockFst z) + (Q z : EReal)) + g (twoBlockSnd z) from
    funext fun z ↦ twoBlockObj_apply f Q g z]
  refine lowerSemicontinuous_ereal_add_left
    (lowerSemicontinuous_ereal_add_left (hf_lsc.comp continuous_twoBlockFst)
      (EReal.continuous_coe_iff.2 hQ_cont).lowerSemicontinuous
      (fun z ↦ hf_prop.ne_bot _) (fun z ↦ EReal.coe_ne_bot _))
    (hg_lsc.comp continuous_twoBlockSnd)
    (fun z ↦ EReal.add_ne_bot_iff.2 ⟨hf_prop.ne_bot _, EReal.coe_ne_bot _⟩)
    (fun z ↦ hg_prop.ne_bot _)

private lemma properSpace_twoBlockSpace {X Y : Type*}
    [NormedAddCommGroup X] [ProperSpace X] [NormedAddCommGroup Y] [ProperSpace Y] :
    ProperSpace (TwoBlockSpace X Y) := by
  refine ⟨fun z r ↦ ?_⟩
  let K : Set (X × Y) := Metric.closedBall (twoBlockFst z) r ×ˢ Metric.closedBall (twoBlockSnd z) r
  have hKc : IsCompact K :=
    (isCompact_closedBall (twoBlockFst z) r).prod (isCompact_closedBall (twoBlockSnd z) r)
  have hsub : Metric.closedBall z r ⊆ (fun p : X × Y ↦ twoBlockMk p.1 p.2) '' K := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have hnorm := norm_le_norm_twoBlockMk (twoBlockFst w - twoBlockFst z)
      (twoBlockSnd w - twoBlockSnd z)
    rw [← twoBlockMk_sub, twoBlockMk_eta, twoBlockMk_eta] at hnorm
    refine ⟨(twoBlockFst w, twoBlockSnd w), ⟨?_, ?_⟩, twoBlockMk_eta w⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]; exact hnorm.1.trans hw
    · rw [Metric.mem_closedBall, dist_eq_norm]; exact hnorm.2.trans hw
  exact IsCompact.of_isClosed_subset (hKc.image continuous_twoBlockMk)
    Metric.isClosed_closedBall hsub

private lemma add_sq_le_two_mul_sq_add_sq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

private lemma norm_add_norm_le_sqrt_two_mul_twoBlockMk {X Y : Type*}
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y] (x : X) (y : Y) :
    ‖x‖ + ‖y‖ ≤ Real.sqrt 2 * ‖twoBlockMk x y‖ := by
  have hsq : (‖x‖ + ‖y‖) ^ 2 ≤ (Real.sqrt 2 * ‖twoBlockMk x y‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two, norm_twoBlockMk_sq]
    exact add_sq_le_two_mul_sq_add_sq ‖x‖ ‖y‖
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [sq] using hsq)

private lemma seqExt_twoBlockMk {X Y : Type*} (x : ℕ → X) (y : ℕ → Y) (n : ℕ) :
    seqExt (twoBlockMk (x 0) (y 0)) (twoBlockMk (x 0) (y 0)) (fun k ↦ twoBlockMk (x k) (y k)) n =
      twoBlockMk (seqExt (x 0) (x 0) x n) (seqExt (y 0) (y 0) y n) := by
  rcases n with _ | _ | k <;> simp [seqExt_zero, seqExt_one, seqExt_add_two]

private lemma stepNormDiff_nonneg {Z : Type*} [SeminormedAddCommGroup Z]
    (z_neg2 z_neg1 : Z) (z : ℕ → Z) (k : ℕ) : 0 ≤ stepNormDiff z_neg2 z_neg1 z k := by
  rw [stepNormDiff_def]; exact norm_nonneg _

private lemma tendsto_twoBlockMk {X Y : Type*}
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    {aSeq : ℕ → X} {bSeq : ℕ → Y} {a₀ : X} {b₀ : Y}
    (ha : Tendsto aSeq atTop (𝓝 a₀)) (hb : Tendsto bSeq atTop (𝓝 b₀)) :
    Tendsto (fun j ↦ twoBlockMk (aSeq j) (bSeq j)) atTop (𝓝 (twoBlockMk a₀ b₀)) :=
  (continuous_twoBlockMk.tendsto (a₀, b₀)).comp (ha.prodMk_nhds hb)

private lemma tendsto_threeStepMk {Z : Type*} [SeminormedAddCommGroup Z]
    {uSeq vSeq wSeq : ℕ → Z} {u₀ v₀ w₀ : Z}
    (hu : Tendsto uSeq atTop (𝓝 u₀)) (hv : Tendsto vSeq atTop (𝓝 v₀))
    (hw : Tendsto wSeq atTop (𝓝 w₀)) :
    Tendsto (fun j ↦ threeStepMk (uSeq j) (vSeq j) (wSeq j)) atTop
      (𝓝 (threeStepMk u₀ v₀ w₀)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
  have hsq : Tendsto (fun j ↦ ‖threeStepMk (uSeq j) (vSeq j) (wSeq j) - threeStepMk u₀ v₀ w₀‖ ^ 2)
      atTop (𝓝 0) := by
    simp_rw [threeStepMk_sub, norm_threeStepMk_sq]
    have h1 := ((tendsto_sub_nhds_zero_iff.2 hu).norm).pow 2
    have h2 := ((tendsto_sub_nhds_zero_iff.2 hv).norm).pow 2
    have h3 := ((tendsto_sub_nhds_zero_iff.2 hw).norm).pow 2
    simpa using (h1.add h2).add h3
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

/-! ### Lemma 3.3: Boundedness, limit-set nonemptiness, and criticality -/

section Lemma33AndTheorem31

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private lemma subseq_pred_tendsto {Z : Type*} [NormedAddCommGroup Z] {z : ℕ → Z} {zTilde : Z}
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (hσ_lim : Tendsto (fun j ↦ z (σ j)) atTop (𝓝 zTilde))
    (hdiff : Tendsto (fun k ↦ ‖z (k + 1) - z k‖) atTop (𝓝 0)) :
    Tendsto (fun j ↦ z (σ j - 1)) atTop (𝓝 zTilde) := by
  have hstep : Tendsto (fun j ↦ z (σ j - 1) - z (σ j)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (hdiff.comp ((tendsto_sub_atTop_nat 1).comp hσ.tendsto_atTop)))
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hσj : 1 ≤ σ j := hj.trans (hσ.id_le j)
    dsimp only [Function.comp_apply]
    rw [norm_sub_rev, Nat.sub_add_cancel hσj]
  simpa using hσ_lim.add hstep

private lemma subseq_pred_two_tendsto {Z : Type*} [NormedAddCommGroup Z] {z : ℕ → Z} {zTilde : Z}
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (hσ_lim : Tendsto (fun j ↦ z (σ j)) atTop (𝓝 zTilde))
    (hdiff : Tendsto (fun k ↦ ‖z (k + 1) - z k‖) atTop (𝓝 0)) :
    Tendsto (fun j ↦ z (σ j - 2)) atTop (𝓝 zTilde) := by
  have h1 := subseq_pred_tendsto hσ hσ_lim hdiff
  have hstep : Tendsto (fun j ↦ z (σ j - 2) - z (σ j - 1)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (hdiff.comp ((tendsto_sub_atTop_nat 2).comp hσ.tendsto_atTop)))
    filter_upwards [eventually_ge_atTop 2] with j hj
    have hσj : 2 ≤ σ j := hj.trans (hσ.id_le j)
    dsimp only [Function.comp_apply]
    rw [norm_sub_rev, show σ j - 2 + 1 = σ j - 1 by omega]
  simpa using h1.add hstep

private lemma subseq_pred_three_tendsto {Z : Type*} [NormedAddCommGroup Z] {z : ℕ → Z} {zTilde : Z}
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (hσ_lim : Tendsto (fun j ↦ z (σ j)) atTop (𝓝 zTilde))
    (hdiff : Tendsto (fun k ↦ ‖z (k + 1) - z k‖) atTop (𝓝 0)) :
    Tendsto (fun j ↦ z (σ j - 3)) atTop (𝓝 zTilde) := by
  have h2 := subseq_pred_two_tendsto hσ hσ_lim hdiff
  have hstep : Tendsto (fun j ↦ z (σ j - 3) - z (σ j - 2)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (hdiff.comp ((tendsto_sub_atTop_nat 3).comp hσ.tendsto_atTop)))
    filter_upwards [eventually_ge_atTop 3] with j hj
    have hσj : 3 ≤ σ j := hj.trans (hσ.id_le j)
    dsimp only [Function.comp_apply]
    rw [norm_sub_rev, show σ j - 3 + 1 = σ j - 2 by omega]
  simpa using h2.add hstep

private lemma tendsto_bdd_mul_inner_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {w : ℕ → ℝ} {W : ℝ}
    (hw : ∀ k, w k ∈ Set.Icc 0 W) {a b : ℕ → E} {a₀ : E}
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun j ↦ w j * ⟪a j, b j⟫_ℝ) atTop (𝓝 0) := by
  have h_inner : Tendsto (fun j ↦ ‖⟪a j, b j⟫_ℝ‖) atTop (𝓝 0) := by
    simpa [inner_zero_right] using (ha.inner (𝕜 := ℝ) hb).norm
  exact tendsto_zero_iff_norm_tendsto_zero.2 <|
    squeeze_zero (g := fun j ↦ W * ‖⟪a j, b j⟫_ℝ‖) (fun _ ↦ norm_nonneg _)
      (fun j ↦ by
        calc ‖w j * ⟪a j, b j⟫_ℝ‖ = w j * ‖⟪a j, b j⟫_ℝ‖ := by
              rw [norm_mul, Real.norm_of_nonneg (hw j).1]
          _ ≤ W * ‖⟪a j, b j⟫_ℝ‖ := mul_le_mul_of_nonneg_right (hw j).2 (norm_nonneg _))
      (by simpa [mul_zero] using h_inner.const_mul W)

private lemma tendsto_bdd_smul_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℕ → ℝ} {W : ℝ} (hw : ∀ k, w k ∈ Set.Icc 0 W) {v : ℕ → E}
    (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun j ↦ w j • v j) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.2 <|
    squeeze_zero (g := fun j ↦ W * ‖v j‖) (fun _ ↦ norm_nonneg _)
      (fun j ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hw j).1]
        exact mul_le_mul_of_nonneg_right (hw j).2 (norm_nonneg _))
      (by simpa [mul_zero] using hv.norm.const_mul W)

private lemma tendsto_bregmanDivergence_zero_of_contDiff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {φ : E → ℝ} (hφ_c1 : ContDiff ℝ 1 φ) {aSeq bSeq : ℕ → E} {xTilde : E}
    (ha : Tendsto aSeq atTop (𝓝 xTilde)) (hb : Tendsto bSeq atTop (𝓝 xTilde)) :
    Tendsto (fun j ↦ bregmanDivergence φ (aSeq j) (bSeq j)) atTop (𝓝 0) := by
  have hdiff : ∀ z, DifferentiableAt ℝ φ z := fun z ↦ hφ_c1.differentiable one_ne_zero z
  have hfun : (fun j ↦ bregmanDivergence φ (aSeq j) (bSeq j)) =
      fun j ↦ φ (aSeq j) - φ (bSeq j) - ⟪gradient φ (bSeq j), aSeq j - bSeq j⟫_ℝ :=
    funext fun j ↦ bregmanDivergence_eq_sub_inner_gradient (hdiff (bSeq j)) (aSeq j)
  rw [hfun]
  have hgrad_cont : Continuous (gradient φ) := ContDiff.continuous_gradient hφ_c1 one_ne_zero
  have h1 : Tendsto (fun j ↦ φ (aSeq j) - φ (bSeq j)) atTop (𝓝 0) := by
    simpa [sub_self] using ((hφ_c1.continuous.tendsto xTilde).comp ha).sub
      ((hφ_c1.continuous.tendsto xTilde).comp hb)
  have h2 : Tendsto (fun j ↦ ⟪gradient φ (bSeq j), aSeq j - bSeq j⟫_ℝ) atTop (𝓝 0) := by
    simpa [sub_self, inner_zero_right] using
      (((hgrad_cont.tendsto xTilde).comp hb).inner (𝕜 := ℝ) (ha.sub hb))
  simpa [sub_zero] using h1.sub h2

private lemma tendsto_bregmanDivergence_point_of_contDiff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {φ : E → ℝ} (hφ_c1 : ContDiff ℝ 1 φ) {bSeq : ℕ → E} {xTilde : E}
    (hb : Tendsto bSeq atTop (𝓝 xTilde)) :
    Tendsto (fun j ↦ bregmanDivergence φ xTilde (bSeq j)) atTop (𝓝 0) :=
  tendsto_bregmanDivergence_zero_of_contDiff hφ_c1 tendsto_const_nhds hb

private lemma tendsto_blockGradX_comp {Q : TwoBlockSpace X Y → ℝ} (hQ_c1 : ContDiff ℝ 1 Q)
    {xSeq : ℕ → X} {ySeq : ℕ → Y} {xTilde : X} {yTilde : Y}
    (hx : Tendsto xSeq atTop (𝓝 xTilde)) (hy : Tendsto ySeq atTop (𝓝 yTilde)) :
    Tendsto (fun j ↦ blockGradX Q (xSeq j) (ySeq j)) atTop (𝓝 (blockGradX Q xTilde yTilde)) := by
  have hz : Tendsto (fun j ↦ twoBlockMk (xSeq j) (ySeq j)) atTop
      (𝓝 (twoBlockMk xTilde yTilde)) :=
    tendsto_twoBlockMk hx hy
  have hgrad := ((ContDiff.continuous_gradient hQ_c1 one_ne_zero).tendsto
    (twoBlockMk xTilde yTilde)).comp hz
  have hlim : twoBlockFst (gradient Q (twoBlockMk xTilde yTilde)) = blockGradX Q xTilde yTilde := by
    rw [gradient_eq_twoBlockMk_blockGrad (hQ_c1.differentiable one_ne_zero _), twoBlockFst_mk]
  rw [← hlim]
  refine (continuous_twoBlockFst.continuousAt.tendsto.comp hgrad).congr fun j ↦ ?_
  dsimp only [Function.comp_apply]
  rw [gradient_eq_twoBlockMk_blockGrad (hQ_c1.differentiable one_ne_zero _), twoBlockFst_mk]

private lemma tendsto_blockGradY_comp {Q : TwoBlockSpace X Y → ℝ} (hQ_c1 : ContDiff ℝ 1 Q)
    {xSeq : ℕ → X} {ySeq : ℕ → Y} {xTilde : X} {yTilde : Y}
    (hx : Tendsto xSeq atTop (𝓝 xTilde)) (hy : Tendsto ySeq atTop (𝓝 yTilde)) :
    Tendsto (fun j ↦ blockGradY Q (xSeq j) (ySeq j)) atTop (𝓝 (blockGradY Q xTilde yTilde)) := by
  have hz : Tendsto (fun j ↦ twoBlockMk (xSeq j) (ySeq j)) atTop
      (𝓝 (twoBlockMk xTilde yTilde)) :=
    tendsto_twoBlockMk hx hy
  have hgrad := ((ContDiff.continuous_gradient hQ_c1 one_ne_zero).tendsto
    (twoBlockMk xTilde yTilde)).comp hz
  have hlim : twoBlockSnd (gradient Q (twoBlockMk xTilde yTilde)) = blockGradY Q xTilde yTilde := by
    rw [gradient_eq_twoBlockMk_blockGrad (hQ_c1.differentiable one_ne_zero _), twoBlockSnd_mk]
  rw [← hlim]
  refine (continuous_twoBlockSnd.continuousAt.tendsto.comp hgrad).congr fun j ↦ ?_
  dsimp only [Function.comp_apply]
  rw [gradient_eq_twoBlockMk_blockGrad (hQ_c1.differentiable one_ne_zero _), twoBlockSnd_mk]

private lemma ereal_subseq_tendsto_of_lsc_and_upper {aSeq : ℕ → EReal} {c : EReal}
    {errL errR : ℕ → ℝ} (hbot : ∀ j, aSeq j ≠ ⊥) (hc_bot : c ≠ ⊥) (hc_top : c ≠ ⊤)
    (herrL : Tendsto errL atTop (𝓝 0)) (herrR : Tendsto errR atTop (𝓝 0))
    (hlsc : ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, c - (ε : EReal) ≤ aSeq j)
    (hup : ∀ᶠ j in atTop, aSeq j + (errL j : EReal) ≤ c + (errR j : EReal)) :
    Tendsto aSeq atTop (𝓝 c) := by
  let cR : ℝ := c.toReal
  have hc_eq : c = (cR : EReal) := (EReal.coe_toReal hc_top hc_bot).symm
  rw [hc_eq]
  have htop_ev : ∀ᶠ j in atTop, aSeq j ≠ ⊤ := by
    filter_upwards [hup, herrL.eventually (Metric.ball_mem_nhds 0 one_pos),
      herrR.eventually (Metric.ball_mem_nhds 0 one_pos)] with j hj _ _
    intro htop
    rw [htop, EReal.top_add_coe, hc_eq, ← EReal.coe_add] at hj
    exact absurd (top_le_iff.1 hj) (EReal.coe_ne_top _)
  have hreal : Tendsto (fun j ↦ (aSeq j).toReal) atTop (𝓝 cR) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hlsc' := hlsc (ε / 2) (half_pos hε)
    filter_upwards [htop_ev, hlsc', hup,
      herrL.eventually (Metric.ball_mem_nhds 0 (half_pos (half_pos hε))),
      herrR.eventually (Metric.ball_mem_nhds 0 (half_pos (half_pos hε)))] with j htop hj_lsc hj_up
        hL hR
    rw [Real.dist_eq, abs_lt]
    rw [← EReal.coe_toReal htop (hbot j)] at hj_lsc hj_up
    rw [hc_eq, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hj_lsc
    rw [hc_eq, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hj_up
    rw [Real.dist_eq, sub_zero, abs_lt] at hL hR
    constructor <;> linarith
  have hcoe : Tendsto (fun j ↦ ((aSeq j).toReal : EReal)) atTop (𝓝 (cR : EReal)) :=
    EReal.tendsto_coe.2 hreal
  exact hcoe.congr' (by filter_upwards [htop_ev] with j hj; exact EReal.coe_toReal hj (hbot j))

private lemma tendsto_fst_of_tiBPALM_subseq
    {f : X → EReal} {Q : TwoBlockSpace X Y → ℝ} {g : Y → EReal} {φ₁ : X → ℝ} {φ₂ : Y → ℝ}
    {α₁ α₂ : ℝ} {α₁k β₁k α₂k β₂k : ℕ → ℝ} {x : ℕ → X} {y : ℕ → Y}
    (hf_prop : VariationalAnalysis.IsProperPotential f) (hf_lsc : LowerSemicontinuous f)
    (hQ_c1 : ContDiff ℝ 1 Q) (hφ₁_c1 : ContDiff ℝ 1 φ₁)
    (hseq : IsTiBPALMSeq f Q g φ₁ φ₂ α₁ α₂ α₁k β₁k α₂k β₂k x y)
    (hdiff : Tendsto (fun k ↦ ‖twoBlockMk (x (k + 1)) (y (k + 1)) - twoBlockMk (x k) (y k)‖)
      atTop (𝓝 0))
    {σ : ℕ → ℕ} (hσ : StrictMono σ)
    {xTilde : X} {yTilde : Y}
    (hx_lim : Tendsto (fun j ↦ x (σ j)) atTop (𝓝 xTilde))
    (hy_lim : Tendsto (fun j ↦ y (σ j)) atTop (𝓝 yTilde))
    (hxTilde_top : f xTilde ≠ ⊤) :
    Tendsto (fun j ↦ f (x (σ j))) atTop (𝓝 (f xTilde)) := by
  have hxdiff : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by simpa [twoBlockMk_sub] using (norm_le_norm_twoBlockMk
        (x (k + 1) - x k) (y (k + 1) - y k)).1) hdiff
  have hydiff : Tendsto (fun k ↦ ‖y (k + 1) - y k‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by simpa [twoBlockMk_sub] using (norm_le_norm_twoBlockMk
        (x (k + 1) - x k) (y (k + 1) - y k)).2) hdiff
  have hx1 := subseq_pred_tendsto hσ hx_lim hxdiff
  have hx2 := subseq_pred_two_tendsto hσ hx_lim hxdiff
  have hx3 := subseq_pred_three_tendsto hσ hx_lim hxdiff
  have hy1 := subseq_pred_tendsto hσ hy_lim hydiff
  rcases isTiBPALMSeq_iff.1 hseq with ⟨_, _, _, hweights, hxmin, _⟩
  let errL : ℕ → ℝ := fun j ↦
    ⟪x (σ j), blockGradX Q (x (σ j - 1)) (y (σ j - 1))⟫_ℝ +
    bregmanDivergence φ₁ (x (σ j)) (x (σ j - 1)) +
    α₁k (σ j - 1) * ⟪x (σ j), x (σ j - 2) - x (σ j - 1)⟫_ℝ +
    α₂k (σ j - 1) * ⟪x (σ j), x (σ j - 3) - x (σ j - 2)⟫_ℝ
  let errR : ℕ → ℝ := fun j ↦
    ⟪xTilde, blockGradX Q (x (σ j - 1)) (y (σ j - 1))⟫_ℝ +
    bregmanDivergence φ₁ xTilde (x (σ j - 1)) +
    α₁k (σ j - 1) * ⟪xTilde, x (σ j - 2) - x (σ j - 1)⟫_ℝ +
    α₂k (σ j - 1) * ⟪xTilde, x (σ j - 3) - x (σ j - 2)⟫_ℝ
  let c₀ : ℝ := ⟪xTilde, blockGradX Q xTilde yTilde⟫_ℝ
  have hgrad := tendsto_blockGradX_comp hQ_c1 hx1 hy1
  have herrL : Tendsto (fun j ↦ errL j - c₀) atTop (𝓝 0) := by
    have h_in1 : Tendsto (fun j ↦ ⟪x (σ j), blockGradX Q (x (σ j - 1)) (y (σ j - 1))⟫_ℝ - c₀)
        atTop (𝓝 0) := by
      simpa [c₀, sub_self] using (hx_lim.inner (𝕜 := ℝ) hgrad).sub_const c₀
    have h_breg := tendsto_bregmanDivergence_zero_of_contDiff hφ₁_c1 hx_lim hx1
    have h_i1 := tendsto_bdd_mul_inner_zero (fun j ↦ (hweights (σ j - 1)).1) hx_lim
      (by simpa [sub_self] using hx2.sub hx1)
    have h_i2 := tendsto_bdd_mul_inner_zero (fun j ↦ (hweights (σ j - 1)).2.2.1)
      hx_lim (by simpa [sub_self] using hx3.sub hx2)
    have hsum := ((h_in1.add h_breg).add h_i1).add h_i2
    rw [add_zero, add_zero, add_zero] at hsum
    exact hsum.congr' (Eventually.of_forall fun j ↦ by dsimp only [errL]; ring)
  have herrR : Tendsto (fun j ↦ errR j - c₀) atTop (𝓝 0) := by
    have h_in1 : Tendsto (fun j ↦ ⟪xTilde, blockGradX Q (x (σ j - 1)) (y (σ j - 1))⟫_ℝ - c₀)
        atTop (𝓝 0) := by
      simpa [c₀, sub_self] using
        ((tendsto_const_nhds (x := xTilde)).inner (𝕜 := ℝ) hgrad).sub_const c₀
    have h_breg := tendsto_bregmanDivergence_point_of_contDiff hφ₁_c1 hx1
    have h_i1 := tendsto_bdd_mul_inner_zero (fun j ↦ (hweights (σ j - 1)).1)
      (tendsto_const_nhds (x := xTilde)) (by simpa [sub_self] using hx2.sub hx1)
    have h_i2 := tendsto_bdd_mul_inner_zero (fun j ↦ (hweights (σ j - 1)).2.2.1)
      (tendsto_const_nhds (x := xTilde)) (by simpa [sub_self] using hx3.sub hx2)
    have hsum := ((h_in1.add h_breg).add h_i1).add h_i2
    rw [add_zero, add_zero, add_zero] at hsum
    exact hsum.congr' (Eventually.of_forall fun j ↦ by dsimp only [errR]; ring)
  have hup : ∀ᶠ j in atTop,
      f (x (σ j)) + ((errL j - c₀ : ℝ) : EReal) ≤ f xTilde + ((errR j - c₀ : ℝ) : EReal) := by
    filter_upwards [eventually_ge_atTop 3] with j hj
    have hσj : 3 ≤ σ j := hj.trans (hσ.id_le j)
    let m := σ j - 1
    have hm1 : m + 1 = σ j := by omega
    have hmin_j := isMinOn_univ_iff.1 (hxmin m) xTilde
    rw [tiBPALMXSubObj_apply, tiBPALMXSubObj_apply, hm1] at hmin_j
    have hs1 : seqExt (x 0) (x 0) x (σ j) = x (σ j - 2) := by
      obtain ⟨r, hr⟩ : ∃ r, σ j = r + 2 := ⟨σ j - 2, by omega⟩
      rw [hr, seqExt_add_two]; rfl
    have hs0 : seqExt (x 0) (x 0) x m = x (σ j - 3) := by
      obtain ⟨r, hr⟩ : ∃ r, m = r + 2 := ⟨σ j - 3, by omega⟩
      rw [hr, seqExt_add_two]; congr 1; omega
    rw [hs1, hs0] at hmin_j
    have hshift := add_le_add hmin_j (le_rfl : ((-c₀ : ℝ) : EReal) ≤ _)
    rwa [add_assoc (f (x (σ j))), ← EReal.coe_add, add_assoc (f xTilde), ← EReal.coe_add]
      at hshift
  have hlsc_ev : ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, f xTilde - (ε : EReal) ≤ f (x (σ j)) := by
    intro ε hε
    have hlt : f xTilde - (ε : EReal) < f xTilde := by
      rw [← EReal.coe_toReal hxTilde_top (hf_prop.ne_bot xTilde), ← EReal.coe_sub,
        EReal.coe_lt_coe_iff]
      linarith
    exact Filter.Eventually.mono (hx_lim (hf_lsc xTilde (f xTilde - (ε : EReal)) hlt))
      fun _ h ↦ h.le
  exact ereal_subseq_tendsto_of_lsc_and_upper (fun j ↦ hf_prop.ne_bot _) (hf_prop.ne_bot xTilde)
    hxTilde_top herrL herrR hlsc_ev hup

private lemma tendsto_snd_of_tiBPALM_subseq
    {f : X → EReal} {Q : TwoBlockSpace X Y → ℝ} {g : Y → EReal} {φ₁ : X → ℝ} {φ₂ : Y → ℝ}
    {α₁ α₂ : ℝ} {α₁k β₁k α₂k β₂k : ℕ → ℝ} {x : ℕ → X} {y : ℕ → Y}
    (hg_prop : VariationalAnalysis.IsProperPotential g) (hg_lsc : LowerSemicontinuous g)
    (hQ_c1 : ContDiff ℝ 1 Q) (hφ₂_c1 : ContDiff ℝ 1 φ₂)
    (hseq : IsTiBPALMSeq f Q g φ₁ φ₂ α₁ α₂ α₁k β₁k α₂k β₂k x y)
    (hdiff : Tendsto (fun k ↦ ‖twoBlockMk (x (k + 1)) (y (k + 1)) - twoBlockMk (x k) (y k)‖)
      atTop (𝓝 0))
    {σ : ℕ → ℕ} (hσ : StrictMono σ)
    {xTilde : X} {yTilde : Y}
    (hx_lim : Tendsto (fun j ↦ x (σ j)) atTop (𝓝 xTilde))
    (hy_lim : Tendsto (fun j ↦ y (σ j)) atTop (𝓝 yTilde))
    (hyTilde_top : g yTilde ≠ ⊤) :
    Tendsto (fun j ↦ g (y (σ j))) atTop (𝓝 (g yTilde)) := by
  have hydiff : Tendsto (fun k ↦ ‖y (k + 1) - y k‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by simpa [twoBlockMk_sub] using (norm_le_norm_twoBlockMk
        (x (k + 1) - x k) (y (k + 1) - y k)).2) hdiff
  have hy1 := subseq_pred_tendsto hσ hy_lim hydiff
  have hy2 := subseq_pred_two_tendsto hσ hy_lim hydiff
  have hy3 := subseq_pred_three_tendsto hσ hy_lim hydiff
  rcases isTiBPALMSeq_iff.1 hseq with ⟨_, _, _, hweights, _, hymin⟩
  let errL : ℕ → ℝ := fun j ↦
    ⟪y (σ j), blockGradY Q (x (σ j)) (y (σ j - 1))⟫_ℝ +
    bregmanDivergence φ₂ (y (σ j)) (y (σ j - 1)) +
    β₁k (σ j - 1) * ⟪y (σ j), y (σ j - 2) - y (σ j - 1)⟫_ℝ +
    β₂k (σ j - 1) * ⟪y (σ j), y (σ j - 3) - y (σ j - 2)⟫_ℝ
  let errR : ℕ → ℝ := fun j ↦
    ⟪yTilde, blockGradY Q (x (σ j)) (y (σ j - 1))⟫_ℝ +
    bregmanDivergence φ₂ yTilde (y (σ j - 1)) +
    β₁k (σ j - 1) * ⟪yTilde, y (σ j - 2) - y (σ j - 1)⟫_ℝ +
    β₂k (σ j - 1) * ⟪yTilde, y (σ j - 3) - y (σ j - 2)⟫_ℝ
  let c₀ : ℝ := ⟪yTilde, blockGradY Q xTilde yTilde⟫_ℝ
  have hgrad := tendsto_blockGradY_comp hQ_c1 hx_lim hy1
  have herrL : Tendsto (fun j ↦ errL j - c₀) atTop (𝓝 0) := by
    have h_in1 : Tendsto (fun j ↦ ⟪y (σ j), blockGradY Q (x (σ j)) (y (σ j - 1))⟫_ℝ - c₀)
        atTop (𝓝 0) := by
      simpa [c₀, sub_self] using (hy_lim.inner (𝕜 := ℝ) hgrad).sub_const c₀
    have h_breg := tendsto_bregmanDivergence_zero_of_contDiff hφ₂_c1 hy_lim hy1
    have h_i1 := tendsto_bdd_mul_inner_zero (fun j ↦ (hweights (σ j - 1)).2.1)
      hy_lim (by simpa [sub_self] using hy2.sub hy1)
    have h_i2 := tendsto_bdd_mul_inner_zero (fun j ↦ (hweights (σ j - 1)).2.2.2)
      hy_lim (by simpa [sub_self] using hy3.sub hy2)
    have hsum := ((h_in1.add h_breg).add h_i1).add h_i2
    rw [add_zero, add_zero, add_zero] at hsum
    exact hsum.congr' (Eventually.of_forall fun j ↦ by dsimp only [errL]; ring)
  have herrR : Tendsto (fun j ↦ errR j - c₀) atTop (𝓝 0) := by
    have h_in1 : Tendsto (fun j ↦ ⟪yTilde, blockGradY Q (x (σ j)) (y (σ j - 1))⟫_ℝ - c₀)
        atTop (𝓝 0) := by
      simpa [c₀, sub_self] using
        ((tendsto_const_nhds (x := yTilde)).inner (𝕜 := ℝ) hgrad).sub_const c₀
    have h_breg := tendsto_bregmanDivergence_point_of_contDiff hφ₂_c1 hy1
    have h_i1 := tendsto_bdd_mul_inner_zero (fun j ↦ (hweights (σ j - 1)).2.1)
      (tendsto_const_nhds (x := yTilde)) (by simpa [sub_self] using hy2.sub hy1)
    have h_i2 := tendsto_bdd_mul_inner_zero (fun j ↦ (hweights (σ j - 1)).2.2.2)
      (tendsto_const_nhds (x := yTilde)) (by simpa [sub_self] using hy3.sub hy2)
    have hsum := ((h_in1.add h_breg).add h_i1).add h_i2
    rw [add_zero, add_zero, add_zero] at hsum
    exact hsum.congr' (Eventually.of_forall fun j ↦ by dsimp only [errR]; ring)
  have hup : ∀ᶠ j in atTop,
      g (y (σ j)) + ((errL j - c₀ : ℝ) : EReal) ≤ g yTilde + ((errR j - c₀ : ℝ) : EReal) := by
    filter_upwards [eventually_ge_atTop 3] with j hj
    have hσj : 3 ≤ σ j := hj.trans (hσ.id_le j)
    let m := σ j - 1
    have hm1 : m + 1 = σ j := by omega
    have hmin_j := isMinOn_univ_iff.1 (hymin m) yTilde
    rw [tiBPALMYSubObj_apply, tiBPALMYSubObj_apply, hm1] at hmin_j
    have hs1 : seqExt (y 0) (y 0) y (σ j) = y (σ j - 2) := by
      obtain ⟨r, hr⟩ : ∃ r, σ j = r + 2 := ⟨σ j - 2, by omega⟩
      rw [hr, seqExt_add_two]; rfl
    have hs0 : seqExt (y 0) (y 0) y m = y (σ j - 3) := by
      obtain ⟨r, hr⟩ : ∃ r, m = r + 2 := ⟨σ j - 3, by omega⟩
      rw [hr, seqExt_add_two]; congr 1; omega
    rw [hs1, hs0] at hmin_j
    have hshift := add_le_add hmin_j (le_rfl : ((-c₀ : ℝ) : EReal) ≤ _)
    rwa [add_assoc (g (y (σ j))), ← EReal.coe_add, add_assoc (g yTilde), ← EReal.coe_add]
      at hshift
  have hlsc_ev : ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, g yTilde - (ε : EReal) ≤ g (y (σ j)) := by
    intro ε hε
    have hlt : g yTilde - (ε : EReal) < g yTilde := by
      rw [← EReal.coe_toReal hyTilde_top (hg_prop.ne_bot yTilde), ← EReal.coe_sub,
        EReal.coe_lt_coe_iff]
      linarith
    exact Filter.Eventually.mono (hy_lim (hg_lsc yTilde (g yTilde - (ε : EReal)) hlt))
      fun _ h ↦ h.le
  exact ereal_subseq_tendsto_of_lsc_and_upper (fun j ↦ hg_prop.ne_bot _) (hg_prop.ne_bot yTilde)
    hyTilde_top herrL herrR hlsc_ev hup

/-- Lemma 3.3: Under coercivity of `L`, repaired Assumption 3.1, and
`2 * (α₁ + α₂) < min (θ₁ - L₁⁺) (θ₂ - L₂⁺)`:
(i) the sequence `{z k}` is bounded and its cluster set
`PaperLib.Optimization.omegaLimitSet z` is nonempty;
(ii) for every `zTilde ∈ PaperLib.Optimization.omegaLimitSet z` and every convergent subsequence
`z (σ j) → zTilde` with `StrictMono σ`, `L (z (σ j)) → L zTilde`,
`H (z (σ j), z (σ j - 1), z (σ j - 2)) → H (zTilde, zTilde, zTilde)`, and
`zTilde ∈ criticalSet L`. -/
theorem tiBPALM_lemma33 [ProperSpace X] [ProperSpace Y]
    {f : X → EReal} {Q : TwoBlockSpace X Y → ℝ} {g : Y → EReal}
    {φ₁ : X → ℝ} {φ₂ : Y → ℝ} {L₁ : Y → ℝ} {L₂ : X → ℝ}
    {L₁_minus L₂_minus L₁_plus L₂_plus θ₁ θ₂ α₁ α₂ : ℝ}
    {α₁k β₁k α₂k β₂k : ℕ → ℝ} {x : ℕ → X} {y : ℕ → Y}
    (hf_prop : VariationalAnalysis.IsProperPotential f) (hf_lsc : LowerSemicontinuous f)
    (hg_prop : VariationalAnalysis.IsProperPotential g) (hg_lsc : LowerSemicontinuous g)
    (hQ_c1 : ContDiff ℝ 1 Q) (hlip : HasBlockLipschitzGrad Q L₁ L₂)
    (hL_coer : VariationalAnalysis.IsCoercive (twoBlockObj f Q g))
    (hφ₁_sc : StrongConvexOn Set.univ θ₁ φ₁) (hφ₁_c1 : ContDiff ℝ 1 φ₁)
    (hφ₂_sc : StrongConvexOn Set.univ θ₂ φ₂) (hφ₂_c1 : ContDiff ℝ 1 φ₂)
    (hmod : HasBoundedModuli L₁ L₂ x y L₁_minus L₂_minus L₁_plus L₂_plus θ₁ θ₂)
    (hstep : 2 * (α₁ + α₂) < min (θ₁ - L₁_plus) (θ₂ - L₂_plus))
    (hseq : IsTiBPALMSeq f Q g φ₁ φ₂ α₁ α₂ α₁k β₁k α₂k β₂k x y) :
    let L := twoBlockObj f Q g
    let H := benefitFun L α₁ α₂
    let z : ℕ → TwoBlockSpace X Y := fun k ↦ twoBlockMk (x k) (y k)
    let u : ℕ → ThreeStepSpace (TwoBlockSpace X Y) := twoStepTripleSeq (z 0) (z 0) z
    Bornology.IsBounded (Set.range z) ∧ (PaperLib.Optimization.omegaLimitSet z).Nonempty ∧
      ∀ zTilde ∈ PaperLib.Optimization.omegaLimitSet z, ∀ σ : ℕ → ℕ, StrictMono σ →
        Tendsto (fun j ↦ z (σ j)) atTop (𝓝 zTilde) →
          Tendsto (fun j ↦ L (z (σ j))) atTop (𝓝 (L zTilde)) ∧
            Tendsto (fun j ↦ H (u (σ j))) atTop (𝓝 (H (threeStepMk zTilde zTilde zTilde))) ∧
            zTilde ∈ criticalSet L := by
  intro L H z u
  have hL_prop : VariationalAnalysis.IsProperPotential L :=
    isProperPotential_twoBlockObj hf_prop hg_prop
  have hL_lsc : LowerSemicontinuous L :=
    lowerSemicontinuous_twoBlockObj hf_prop hf_lsc hQ_c1.continuous hg_prop hg_lsc
  have : ProperSpace (TwoBlockSpace X Y) := properSpace_twoBlockSpace
  obtain ⟨mL, hmL⟩ := exists_real_lowerBound_of_isCoercive hL_prop hL_lsc hL_coer
  obtain ⟨_, hanti, hfin, ⟨H_inf, _, hH_lim, _, hL_lim⟩, _, hdiff⟩ :=
    tiBPALM_lemma31 ⟨mL, hmL⟩ hQ_c1 hlip hφ₁_sc hφ₁_c1 hφ₂_sc hφ₂_c1 hmod hstep hseq
  rcases isTiBPALMSeq_iff.1 hseq with ⟨hdom0, hα₁, hα₂, hweights, _, _⟩
  have hbdd : Bornology.IsBounded (Set.range z) := by
    let c₀ : ℝ := (L (z 0)).toReal
    have hc₀_eq : L (z 0) = (c₀ : EReal) :=
      (EReal.coe_toReal (mem_effectiveDom_iff_ne_top.1 hdom0) (hL_prop.ne_bot (z 0))).symm
    obtain ⟨R, hR⟩ := VariationalAnalysis.isCoercive_iff_forall_exists.1 hL_coer (c₀ + 1)
    have hz_norm : ∀ k : ℕ, ‖z k‖ ≤ max R 0 := fun k ↦ by
      by_contra hlt; push Not at hlt
      have hR_le : R ≤ ‖z k‖ := (le_max_left R 0).trans hlt.le
      have hge : ((c₀ + 1 : ℝ) : EReal) ≤ L (z k) := hR (z k) hR_le
      have hle_H0 : L (z k) ≤ L (z 0) :=
        calc L (z k) ≤ H (u k) := by
              have h := le_benefitFun (L := L) hα₁ hα₂ (u k)
              rwa [threeStepFst_twoStepTripleSeq] at h
          _ ≤ H (u 0) := hanti (Nat.zero_le k)
          _ = L (z 0) := by
              dsimp only [H, u]; rw [twoStepTripleSeq_zero, benefitFun_diag]
      have h10 := hge.trans (hle_H0.trans_eq hc₀_eq)
      rw [EReal.coe_le_coe_iff] at h10; linarith
    refine (Metric.isBounded_closedBall (x := (0 : TwoBlockSpace X Y)) (r := max R 0)).subset ?_
    rintro _ ⟨k, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]; exact hz_norm k
  have hne_omega : (PaperLib.Optimization.omegaLimitSet z).Nonempty := by
    obtain ⟨x₀, _, σ, hσ, hlim⟩ := hbdd.isCompact_closure.tendsto_subseq
      (fun k ↦ subset_closure (Set.mem_range_self k))
    exact ⟨x₀, mem_omegaLimitSet_iff_subseq.2 ⟨σ, hσ, hlim⟩⟩
  refine ⟨hbdd, hne_omega, fun zTilde _ σ hσ hσ_lim ↦ ?_⟩
  have hx_lim : Tendsto (fun j ↦ x (σ j)) atTop (𝓝 (twoBlockFst zTilde)) :=
    ((continuous_twoBlockFst.tendsto zTilde).comp hσ_lim).congr fun j ↦ twoBlockFst_mk _ _
  have hy_lim : Tendsto (fun j ↦ y (σ j)) atTop (𝓝 (twoBlockSnd zTilde)) :=
    ((continuous_twoBlockSnd.tendsto zTilde).comp hσ_lim).congr fun j ↦ twoBlockSnd_mk _ _
  have hL_le : L zTilde ≤ (H_inf : EReal) := by
    by_contra hgt; push Not at hgt
    obtain ⟨b, hb1, hb2⟩ := exists_between hgt
    obtain ⟨r, rfl⟩ : ∃ r : ℝ, b = (r : EReal) := by
      cases b with
      | bot => exact False.elim (not_lt_bot hb1)
      | top => exact False.elim (not_top_lt hb2)
      | coe r => exact ⟨r, rfl⟩
    have hr_gt : H_inf < r := EReal.coe_lt_coe_iff.1 hb1
    have hev1 := hσ_lim.eventually (hL_lsc zTilde (r : EReal) hb2)
    have hev2 := (hL_lim.comp hσ.tendsto_atTop).eventually
      (Iio_mem_nhds (EReal.coe_lt_coe_iff.2 hr_gt))
    obtain ⟨j, hj1, hj2⟩ := (hev1.and hev2).exists
    exact absurd (hj1.trans hj2) (lt_irrefl _)
  have hL_top : L zTilde ≠ ⊤ := ne_of_lt (hL_le.trans_lt (EReal.coe_lt_top H_inf))
  have hf_top : f (twoBlockFst zTilde) ≠ ⊤ := fun htop ↦ by
    have hL_eq : L zTilde = ⊤ := by
      dsimp only [L]; rw [twoBlockObj_apply, htop, EReal.top_add_coe,
        EReal.top_add_of_ne_bot (hg_prop.ne_bot _)]
    exact hL_top hL_eq
  have hg_top : g (twoBlockSnd zTilde) ≠ ⊤ := fun htop ↦ by
    have hL_eq : L zTilde = ⊤ := by
      dsimp only [L]; rw [twoBlockObj_apply, htop,
        EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.2
          ⟨hf_prop.ne_bot _, EReal.coe_ne_bot _⟩)]
    exact hL_top hL_eq
  have hf_lim := tendsto_fst_of_tiBPALM_subseq hf_prop hf_lsc hQ_c1 hφ₁_c1 hseq hdiff hσ
    hx_lim hy_lim hf_top
  have hg_lim := tendsto_snd_of_tiBPALM_subseq hg_prop hg_lsc hQ_c1 hφ₂_c1 hseq hdiff hσ
    hx_lim hy_lim hg_top
  have hfx_toReal : Tendsto (fun j ↦ (f (x (σ j))).toReal) atTop
      (𝓝 (f (twoBlockFst zTilde)).toReal) :=
    (tendsto_ereal_iff_tendsto_toReal (hf_prop.ne_bot _) hf_top
      (Eventually.of_forall fun j ↦ by
        refine ⟨hf_prop.ne_bot _, fun htop ↦ ?_⟩
        have hLk := (hfin (σ j)).2.2.2
        dsimp only [L, z] at hLk
        rw [twoBlockObj_mk, htop, EReal.top_add_coe,
          EReal.top_add_of_ne_bot (hg_prop.ne_bot _)] at hLk
        exact hLk rfl)).1 hf_lim
  have hgy_toReal : Tendsto (fun j ↦ (g (y (σ j))).toReal) atTop
      (𝓝 (g (twoBlockSnd zTilde)).toReal) :=
    (tendsto_ereal_iff_tendsto_toReal (hg_prop.ne_bot _) hg_top
      (Eventually.of_forall fun j ↦ by
        refine ⟨hg_prop.ne_bot _, fun htop ↦ ?_⟩
        have hLk := (hfin (σ j)).2.2.2
        dsimp only [L, z] at hLk
        rw [twoBlockObj_mk, htop, EReal.add_top_of_ne_bot
          (EReal.add_ne_bot_iff.2 ⟨hf_prop.ne_bot _, EReal.coe_ne_bot _⟩)] at hLk
        exact hLk rfl)).1 hg_lim
  have hQ_toReal : Tendsto (fun j ↦ Q (z (σ j))) atTop (𝓝 (Q zTilde)) :=
    (hQ_c1.continuous.tendsto zTilde).comp hσ_lim
  have hf_coe : f (twoBlockFst zTilde) = ((f (twoBlockFst zTilde)).toReal : EReal) :=
    (EReal.coe_toReal hf_top (hf_prop.ne_bot _)).symm
  have hg_coe : g (twoBlockSnd zTilde) = ((g (twoBlockSnd zTilde)).toReal : EReal) :=
    (EReal.coe_toReal hg_top (hg_prop.ne_bot _)).symm
  have hL_toReal_eq : (L zTilde).toReal =
      (f (twoBlockFst zTilde)).toReal + Q zTilde + (g (twoBlockSnd zTilde)).toReal := by
    have hLz : L zTilde =
        (((f (twoBlockFst zTilde)).toReal + Q zTilde + (g (twoBlockSnd zTilde)).toReal : ℝ) :
          EReal) := by
      dsimp only [L]; rw [twoBlockObj_apply]
      conv_lhs => rw [hf_coe, hg_coe]
      rw [← EReal.coe_add, ← EReal.coe_add]
    rw [hLz, EReal.toReal_coe]
  have hL_seq_toReal : ∀ j : ℕ, (L (z (σ j))).toReal =
      (f (x (σ j))).toReal + Q (z (σ j)) + (g (y (σ j))).toReal := fun j ↦ by
    have hfx_top : f (x (σ j)) ≠ ⊤ := fun htop ↦ by
      have hLk := (hfin (σ j)).2.2.2; dsimp only [L, z] at hLk
      rw [twoBlockObj_mk, htop, EReal.top_add_coe,
        EReal.top_add_of_ne_bot (hg_prop.ne_bot _)] at hLk
      exact hLk rfl
    have hgy_top : g (y (σ j)) ≠ ⊤ := fun htop ↦ by
      have hLk := (hfin (σ j)).2.2.2; dsimp only [L, z] at hLk
      rw [twoBlockObj_mk, htop, EReal.add_top_of_ne_bot
        (EReal.add_ne_bot_iff.2 ⟨hf_prop.ne_bot _, EReal.coe_ne_bot _⟩)] at hLk
      exact hLk rfl
    have hL_coe : L (z (σ j)) =
        (((f (x (σ j))).toReal + Q (z (σ j)) + (g (y (σ j))).toReal : ℝ) : EReal) := by
      dsimp only [L, z]; rw [twoBlockObj_mk]
      conv_lhs =>
        rw [← EReal.coe_toReal hfx_top (hf_prop.ne_bot _),
          ← EReal.coe_toReal hgy_top (hg_prop.ne_bot _)]
      rw [← EReal.coe_add, ← EReal.coe_add]
    rw [hL_coe, EReal.toReal_coe]
  have hL_toReal_sub : Tendsto (fun j ↦ (L (z (σ j))).toReal) atTop (𝓝 (L zTilde).toReal) := by
    rw [hL_toReal_eq]
    exact ((hfx_toReal.add hQ_toReal).add hgy_toReal).congr fun j ↦ (hL_seq_toReal j).symm
  have hL_sub : Tendsto (fun j ↦ L (z (σ j))) atTop (𝓝 (L zTilde)) :=
    (tendsto_ereal_iff_tendsto_toReal (hL_prop.ne_bot zTilde) hL_top
      (Eventually.of_forall fun j ↦ ⟨(hfin (σ j)).2.2.1, (hfin (σ j)).2.2.2⟩)).2
      hL_toReal_sub
  have hL_eq_Hinf : L zTilde = (H_inf : EReal) :=
    tendsto_nhds_unique hL_sub (hL_lim.comp hσ.tendsto_atTop)
  have hH_sub : Tendsto (fun j ↦ H (u (σ j))) atTop
      (𝓝 (H (threeStepMk zTilde zTilde zTilde))) := by
    rw [show H (threeStepMk zTilde zTilde zTilde) = L zTilde from benefitFun_diag L α₁ α₂ zTilde,
      hL_eq_Hinf]
    exact hH_lim.comp hσ.tendsto_atTop
  refine ⟨hL_sub, hH_sub, ?_⟩
  have hxdiff : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by simpa [twoBlockMk_sub] using (norm_le_norm_twoBlockMk
        (x (k + 1) - x k) (y (k + 1) - y k)).1) hdiff
  have hydiff : Tendsto (fun k ↦ ‖y (k + 1) - y k‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by simpa [twoBlockMk_sub] using (norm_le_norm_twoBlockMk
        (x (k + 1) - x k) (y (k + 1) - y k)).2) hdiff
  have hx1 := subseq_pred_tendsto hσ hx_lim hxdiff
  have hx2 := subseq_pred_two_tendsto hσ hx_lim hxdiff
  have hx3 := subseq_pred_three_tendsto hσ hx_lim hxdiff
  have hy1 := subseq_pred_tendsto hσ hy_lim hydiff
  have hy2 := subseq_pred_two_tendsto hσ hy_lim hydiff
  have hy3 := subseq_pred_three_tendsto hσ hy_lim hydiff
  let sSeq : ℕ → TwoBlockSpace X Y := fun j ↦
    if 3 ≤ σ j then tiBPALMBlockSubgrad Q φ₁ φ₂ α₁k β₁k α₂k β₂k x y (σ j - 1) else 0
  have hs_mem : ∀ᶠ j in atTop,
      sSeq j ∈ VariationalAnalysis.innerLimitingSubdiff L (z (σ j)) := by
    filter_upwards [eventually_ge_atTop 3] with j hj
    have hσj : 3 ≤ σ j := hj.trans (hσ.id_le j)
    dsimp only [sSeq]; rw [ite_eq_left_iff.2 fun h ↦ absurd hσj h]
    have hmem := mem_innerLimitingSubdiff_twoBlockObj_tiBPALMBlockSubgrad hf_prop hg_prop hQ_c1
      hφ₁_c1 hφ₂_c1 hseq (σ j - 1)
    rwa [show σ j - 1 + 1 = σ j by omega] at hmem
  have hs_zero : Tendsto sSeq atTop (𝓝 (0 : TwoBlockSpace X Y)) := by
    have hQx_0 : Tendsto (fun j ↦ blockGradX Q (x (σ j)) (y (σ j)) -
        blockGradX Q (x (σ j - 1)) (y (σ j - 1))) atTop (𝓝 0) := by
      simpa [sub_self] using (tendsto_blockGradX_comp hQ_c1 hx_lim hy_lim).sub
        (tendsto_blockGradX_comp hQ_c1 hx1 hy1)
    have hQy_0 : Tendsto (fun j ↦ blockGradY Q (x (σ j)) (y (σ j)) -
        blockGradY Q (x (σ j)) (y (σ j - 1))) atTop (𝓝 0) := by
      simpa [sub_self] using (tendsto_blockGradY_comp hQ_c1 hx_lim hy_lim).sub
        (tendsto_blockGradY_comp hQ_c1 hx_lim hy1)
    have hφ1_0 : Tendsto (fun j ↦ gradient φ₁ (x (σ j - 1)) - gradient φ₁ (x (σ j)))
        atTop (𝓝 0) := by
      have hc := hφ₁_c1.continuous_gradient one_ne_zero
      simpa [sub_self] using ((hc.tendsto _).comp hx1).sub ((hc.tendsto _).comp hx_lim)
    have hφ2_0 : Tendsto (fun j ↦ gradient φ₂ (y (σ j - 1)) - gradient φ₂ (y (σ j)))
        atTop (𝓝 0) := by
      have hc := hφ₂_c1.continuous_gradient one_ne_zero
      simpa [sub_self] using ((hc.tendsto _).comp hy1).sub ((hc.tendsto _).comp hy_lim)
    have ha1_0 := tendsto_bdd_smul_zero (fun j ↦ (hweights (σ j - 1)).1)
      (by simpa [sub_self] using hx1.sub hx2)
    have ha2_0 := tendsto_bdd_smul_zero (fun j ↦ (hweights (σ j - 1)).2.2.1)
      (by simpa [sub_self] using hx2.sub hx3)
    have hb1_0 := tendsto_bdd_smul_zero (fun j ↦ (hweights (σ j - 1)).2.1)
      (by simpa [sub_self] using hy1.sub hy2)
    have hb2_0 := tendsto_bdd_smul_zero (fun j ↦ (hweights (σ j - 1)).2.2.2)
      (by simpa [sub_self] using hy2.sub hy3)
    have hxcomp : Tendsto (fun j ↦
        blockGradX Q (x (σ j)) (y (σ j)) - blockGradX Q (x (σ j - 1)) (y (σ j - 1)) +
          (gradient φ₁ (x (σ j - 1)) - gradient φ₁ (x (σ j))) +
          α₁k (σ j - 1) • (x (σ j - 1) - x (σ j - 2)) +
          α₂k (σ j - 1) • (x (σ j - 2) - x (σ j - 3))) atTop (𝓝 0) := by
      have hs := ((hQx_0.add hφ1_0).add ha1_0).add ha2_0
      rwa [add_zero, add_zero, add_zero] at hs
    have hycomp : Tendsto (fun j ↦
        blockGradY Q (x (σ j)) (y (σ j)) - blockGradY Q (x (σ j)) (y (σ j - 1)) +
          (gradient φ₂ (y (σ j - 1)) - gradient φ₂ (y (σ j))) +
          β₁k (σ j - 1) • (y (σ j - 1) - y (σ j - 2)) +
          β₂k (σ j - 1) • (y (σ j - 2) - y (σ j - 3))) atTop (𝓝 0) := by
      have hs := ((hQy_0.add hφ2_0).add hb1_0).add hb2_0
      rwa [add_zero, add_zero, add_zero] at hs
    have hpair : Tendsto (fun j ↦ twoBlockMk
        (blockGradX Q (x (σ j)) (y (σ j)) - blockGradX Q (x (σ j - 1)) (y (σ j - 1)) +
          (gradient φ₁ (x (σ j - 1)) - gradient φ₁ (x (σ j))) +
          α₁k (σ j - 1) • (x (σ j - 1) - x (σ j - 2)) +
          α₂k (σ j - 1) • (x (σ j - 2) - x (σ j - 3)))
        (blockGradY Q (x (σ j)) (y (σ j)) - blockGradY Q (x (σ j)) (y (σ j - 1)) +
          (gradient φ₂ (y (σ j - 1)) - gradient φ₂ (y (σ j))) +
          β₁k (σ j - 1) • (y (σ j - 1) - y (σ j - 2)) +
          β₂k (σ j - 1) • (y (σ j - 2) - y (σ j - 3))))
        atTop (𝓝 (0 : TwoBlockSpace X Y)) := by
      simpa only [twoBlockMk_zero] using tendsto_twoBlockMk hxcomp hycomp
    refine hpair.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with j hj
    have hσj : 3 ≤ σ j := hj.trans (hσ.id_le j)
    dsimp only [sSeq]; rw [ite_eq_left_iff.2 fun h ↦ absurd hσj h, tiBPALMBlockSubgrad_apply]
    have hm1 : σ j - 1 + 1 = σ j := by omega
    have hsx1 : seqExt (x 0) (x 0) x (σ j) = x (σ j - 2) := by
      obtain ⟨r, hr⟩ : ∃ r, σ j = r + 2 := ⟨σ j - 2, by omega⟩
      rw [hr, seqExt_add_two]; rfl
    have hsx0 : seqExt (x 0) (x 0) x (σ j - 1) = x (σ j - 3) := by
      obtain ⟨r, hr⟩ : ∃ r, σ j - 1 = r + 2 := ⟨σ j - 3, by omega⟩
      rw [hr, seqExt_add_two]; congr 1; omega
    have hsy1 : seqExt (y 0) (y 0) y (σ j) = y (σ j - 2) := by
      obtain ⟨r, hr⟩ : ∃ r, σ j = r + 2 := ⟨σ j - 2, by omega⟩
      rw [hr, seqExt_add_two]; rfl
    have hsy0 : seqExt (y 0) (y 0) y (σ j - 1) = y (σ j - 3) := by
      obtain ⟨r, hr⟩ : ∃ r, σ j - 1 = r + 2 := ⟨σ j - 3, by omega⟩
      rw [hr, seqExt_add_two]; congr 1; omega
    rw [hm1, hsx1, hsx0, hsy1, hsy0]
    congr 1 <;> abel
  obtain ⟨N, hN⟩ := eventually_atTop.1 hs_mem
  rw [mem_criticalSet_iff]
  exact mem_innerLimitingSubdiff_of_seq_tendsto_ereal (hL_prop.ne_bot zTilde)
    (mem_effectiveDom_iff_ne_top.2 hL_top) (fun j ↦ hN (j + N) (Nat.le_add_left N j))
    (hσ_lim.comp (tendsto_add_atTop_nat N)) (hL_sub.comp (tendsto_add_atTop_nat N))
    (hs_zero.comp (tendsto_add_atTop_nat N))

/-! ### Theorem 3.1: Global finite-length convergence of TiBPALM -/

/-- Theorem 3.1: Under coercivity of `L`, bounded-set Lipschitz continuity of
`∇Q`, Lipschitz continuity of `∇φ₁` and `∇φ₂`, repaired Assumption 3.1, and
`2 * (α₁ + α₂) < min (θ₁ - L₁⁺) (θ₂ - L₂⁺)`, letting `L := twoBlockObj f Q g`,
`H := benefitFun L α₁ α₂`, and `z k := twoBlockMk (x k) (y k)`:
1. `(H1)` and `(H2)` hold for `H`, and `(H3)` holds at `threeStepMk zTilde zTilde zTilde` for every
   cluster point `zTilde ∈ PaperLib.Optimization.omegaLimitSet z`;
2. for any cluster point `zStar ∈ PaperLib.Optimization.omegaLimitSet z` at which `H` satisfies
   the KL property `HasKLPropertyAt H (threeStepMk zStar zStar zStar)`, the sequence `{z k}` has
   finite length (`Summable (fun k ↦ ‖z (k + 1) - z k‖)`), `z k → zStar`,
   `threeStepMk zStar zStar zStar ∈ criticalSet H`, and `zStar ∈ criticalSet L`. -/
theorem tiBPALM_theorem31 [ProperSpace X] [ProperSpace Y]
    {f : X → EReal} {Q : TwoBlockSpace X Y → ℝ} {g : Y → EReal}
    {φ₁ : X → ℝ} {φ₂ : Y → ℝ} {L₁ : Y → ℝ} {L₂ : X → ℝ}
    {L₁_minus L₂_minus L₁_plus L₂_plus Lgradφ₁ Lgradφ₂ θ₁ θ₂ α₁ α₂ : ℝ}
    {α₁k β₁k α₂k β₂k : ℕ → ℝ} {x : ℕ → X} {y : ℕ → Y}
    (hf_prop : VariationalAnalysis.IsProperPotential f) (hf_lsc : LowerSemicontinuous f)
    (hg_prop : VariationalAnalysis.IsProperPotential g) (hg_lsc : LowerSemicontinuous g)
    (hQ_c1 : ContDiff ℝ 1 Q)
    (hQ_lip_bdd : ∀ s : Set (TwoBlockSpace X Y), Bornology.IsBounded s →
      ∃ M > (0 : ℝ), ∀ z₁ ∈ s, ∀ z₂ ∈ s, ‖gradient Q z₁ - gradient Q z₂‖ ≤ M * ‖z₁ - z₂‖)
    (hlip : HasBlockLipschitzGrad Q L₁ L₂)
    (hL_coer : VariationalAnalysis.IsCoercive (twoBlockObj f Q g))
    (hφ₁_sc : StrongConvexOn Set.univ θ₁ φ₁) (hφ₁_c1 : ContDiff ℝ 1 φ₁)
    (hφ₁_lip : ∀ u v : X, ‖gradient φ₁ u - gradient φ₁ v‖ ≤ Lgradφ₁ * ‖u - v‖)
    (hφ₂_sc : StrongConvexOn Set.univ θ₂ φ₂) (hφ₂_c1 : ContDiff ℝ 1 φ₂)
    (hφ₂_lip : ∀ u v : Y, ‖gradient φ₂ u - gradient φ₂ v‖ ≤ Lgradφ₂ * ‖u - v‖)
    (hmod : HasBoundedModuli L₁ L₂ x y L₁_minus L₂_minus L₁_plus L₂_plus θ₁ θ₂)
    (hstep : 2 * (α₁ + α₂) < min (θ₁ - L₁_plus) (θ₂ - L₂_plus))
    (hseq : IsTiBPALMSeq f Q g φ₁ φ₂ α₁ α₂ α₁k β₁k α₂k β₂k x y) :
    let L := twoBlockObj f Q g
    let H := benefitFun L α₁ α₂
    let z : ℕ → TwoBlockSpace X Y := fun k ↦ twoBlockMk (x k) (y k)
    let ρ : ℝ := min (θ₁ - L₁_plus) (θ₂ - L₂_plus)
    let a : ℝ := (ρ - 2 * (α₁ + α₂)) / 2
    SatisfiesH1 H a (z 0) (z 0) z ∧
      (∃ b : ℝ, SatisfiesH2 H b (z 0) (z 0) z) ∧
      (PaperLib.Optimization.omegaLimitSet z).Nonempty ∧
      (∀ zTilde ∈ PaperLib.Optimization.omegaLimitSet z,
        SatisfiesH3 H (threeStepMk zTilde zTilde zTilde) (z 0) (z 0) z) ∧
      (∀ zStar ∈ PaperLib.Optimization.omegaLimitSet z,
        HasKLPropertyAt H (threeStepMk zStar zStar zStar) →
          Summable (fun k : ℕ ↦ ‖z (k + 1) - z k‖) ∧
          Tendsto z atTop (𝓝 zStar) ∧
          threeStepMk zStar zStar zStar ∈ criticalSet H ∧
          zStar ∈ criticalSet L) := by
  intro L H z ρ a
  let u : ℕ → ThreeStepSpace (TwoBlockSpace X Y) := twoStepTripleSeq (z 0) (z 0) z
  have hL_prop : VariationalAnalysis.IsProperPotential L :=
    isProperPotential_twoBlockObj hf_prop hg_prop
  have hL_lsc : LowerSemicontinuous L :=
    lowerSemicontinuous_twoBlockObj hf_prop hf_lsc hQ_c1.continuous hg_prop hg_lsc
  have : ProperSpace (TwoBlockSpace X Y) := properSpace_twoBlockSpace
  obtain ⟨mL, hmL⟩ := exists_real_lowerBound_of_isCoercive hL_prop hL_lsc hL_coer
  obtain ⟨hH1, _, _, _, _, hdiff⟩ :=
    tiBPALM_lemma31 ⟨mL, hmL⟩ hQ_c1 hlip hφ₁_sc hφ₁_c1 hφ₂_sc hφ₂_c1 hmod hstep hseq
  obtain ⟨hbdd, hωne, hω_prop⟩ :=
    tiBPALM_lemma33 hf_prop hf_lsc hg_prop hg_lsc hQ_c1 hlip hL_coer hφ₁_sc hφ₁_c1
      hφ₂_sc hφ₂_c1 hmod hstep hseq
  obtain ⟨M, hM_pos, hw_norm⟩ :=
    norm_tiBPALMSubgradSeq_le hQ_c1 hQ_lip_bdd hlip hφ₁_lip hφ₂_lip hseq hbdd
  rcases isTiBPALMSeq_iff.1 hseq with ⟨_, hα₁, hα₂, _, _, _⟩
  rcases hasBoundedModuli_iff.1 hmod with ⟨_, hL₂_pos, _, hL₂_b, _, _⟩
  let c : ℝ := max (0 : ℝ) (max Lgradφ₁ Lgradφ₂)
  let d : ℝ := M + L₂_plus
  let b : ℝ := Real.sqrt 2 * (c + d + 2 * α₁ + 2 * α₂)
  have hb_pos : 0 < b := by
    have : 0 < c + d + 2 * α₁ + 2 * α₂ := by
      have := le_max_left (0 : ℝ) (max Lgradφ₁ Lgradφ₂)
      dsimp only [c, d]; linarith
    exact mul_pos (Real.sqrt_pos.2 zero_lt_two) this
  have hH2 : SatisfiesH2 H b (z 0) (z 0) z := by
    refine satisfiesH2_iff.2 ⟨hb_pos, fun k ↦
      ⟨tiBPALMSubgradSeq Q φ₁ φ₂ α₁ α₂ α₁k β₁k α₂k β₂k x y k,
      mem_innerLimitingSubdiff_benefitFun_tiBPALMSubgradSeq hf_prop hg_prop hQ_c1 hφ₁_c1 hφ₂_c1
        hseq k, ?_⟩⟩
    have hk := hw_norm k
    have hL2 : L₂ (x (k + 1)) ≤ L₂_plus := (hL₂_b (k + 1)).2
    have hφ1_c : Lgradφ₁ ≤ c := (le_max_left _ _).trans (le_max_right _ _)
    have hφ2_c : Lgradφ₂ ≤ c := (le_max_right _ _).trans (le_max_right _ _)
    have hc1 : M + Lgradφ₁ + 2 * α₁ + 2 * α₂ ≤ c + d + 2 * α₁ + 2 * α₂ := by
      dsimp only [d]; linarith [hL₂_pos]
    have hc2 : M + L₂ (x (k + 1)) + Lgradφ₂ + 2 * α₁ + 2 * α₂ ≤
        c + d + 2 * α₁ + 2 * α₂ := by
      dsimp only [d]; linarith
    have ha12 : α₁ + 2 * α₂ ≤ c + d + 2 * α₁ + 2 * α₂ := by
      have : 0 ≤ c := le_max_left _ _
      dsimp only [d]; linarith
    have ha2 : α₂ ≤ c + d + 2 * α₁ + 2 * α₂ := by
      have : 0 ≤ c := le_max_left _ _
      dsimp only [d]; linarith
    have hbd1 : ‖x (k + 1) - x k‖ + ‖y (k + 1) - y k‖ ≤
        Real.sqrt 2 * stepNormDiff (z 0) (z 0) z (k + 2) := by
      rw [stepNormDiff_add_two]; dsimp only [z]; rw [twoBlockMk_sub]
      exact norm_add_norm_le_sqrt_two_mul_twoBlockMk _ _
    have hbd2 : ‖seqExt (x 0) (x 0) x (k + 2) - seqExt (x 0) (x 0) x (k + 1)‖ +
        ‖seqExt (y 0) (y 0) y (k + 2) - seqExt (y 0) (y 0) y (k + 1)‖ ≤
        Real.sqrt 2 * stepNormDiff (z 0) (z 0) z (k + 1) := by
      rw [stepNormDiff_def, seqExt_twoBlockMk, seqExt_twoBlockMk, twoBlockMk_sub]
      exact norm_add_norm_le_sqrt_two_mul_twoBlockMk _ _
    have hbd3 : ‖seqExt (x 0) (x 0) x (k + 1) - seqExt (x 0) (x 0) x k‖ +
        ‖seqExt (y 0) (y 0) y (k + 1) - seqExt (y 0) (y 0) y k‖ ≤
        Real.sqrt 2 * stepNormDiff (z 0) (z 0) z k := by
      rw [stepNormDiff_def, seqExt_twoBlockMk, seqExt_twoBlockMk, twoBlockMk_sub]
      exact norm_add_norm_le_sqrt_two_mul_twoBlockMk _ _
    have hterm1 : (M + Lgradφ₁ + 2 * α₁ + 2 * α₂) * ‖x (k + 1) - x k‖ +
        (M + L₂ (x (k + 1)) + Lgradφ₂ + 2 * α₁ + 2 * α₂) * ‖y (k + 1) - y k‖ ≤
        (c + d + 2 * α₁ + 2 * α₂) * (Real.sqrt 2 * stepNormDiff (z 0) (z 0) z (k + 2)) := by
      have hsum : (M + Lgradφ₁ + 2 * α₁ + 2 * α₂) * ‖x (k + 1) - x k‖ +
          (M + L₂ (x (k + 1)) + Lgradφ₂ + 2 * α₁ + 2 * α₂) * ‖y (k + 1) - y k‖ ≤
          (c + d + 2 * α₁ + 2 * α₂) * (‖x (k + 1) - x k‖ + ‖y (k + 1) - y k‖) := by
        nlinarith [norm_nonneg (x (k + 1) - x k), norm_nonneg (y (k + 1) - y k)]
      exact hsum.trans (mul_le_mul_of_nonneg_left hbd1 (by
        have := le_max_left (0 : ℝ) (max Lgradφ₁ Lgradφ₂); dsimp only [c, d]; linarith))
    have hterm2 :
        (α₁ + 2 * α₂) * (‖seqExt (x 0) (x 0) x (k + 2) - seqExt (x 0) (x 0) x (k + 1)‖ +
          ‖seqExt (y 0) (y 0) y (k + 2) - seqExt (y 0) (y 0) y (k + 1)‖) ≤
        (c + d + 2 * α₁ + 2 * α₂) * (Real.sqrt 2 * stepNormDiff (z 0) (z 0) z (k + 1)) :=
      (mul_le_mul_of_nonneg_left hbd2 (by linarith)).trans
        (mul_le_mul_of_nonneg_right ha12
          (mul_nonneg (Real.sqrt_nonneg 2) (stepNormDiff_nonneg _ _ _ _)))
    have hterm3 : α₂ * (‖seqExt (x 0) (x 0) x (k + 1) - seqExt (x 0) (x 0) x k‖ +
          ‖seqExt (y 0) (y 0) y (k + 1) - seqExt (y 0) (y 0) y k‖) ≤
        (c + d + 2 * α₁ + 2 * α₂) * (Real.sqrt 2 * stepNormDiff (z 0) (z 0) z k) :=
      (mul_le_mul_of_nonneg_left hbd3 hα₂).trans
        (mul_le_mul_of_nonneg_right ha2
          (mul_nonneg (Real.sqrt_nonneg 2) (stepNormDiff_nonneg _ _ _ _)))
    calc ‖tiBPALMSubgradSeq Q φ₁ φ₂ α₁ α₂ α₁k β₁k α₂k β₂k x y k‖
        ≤ (c + d + 2 * α₁ + 2 * α₂) * (Real.sqrt 2 * stepNormDiff (z 0) (z 0) z (k + 2)) +
            (c + d + 2 * α₁ + 2 * α₂) * (Real.sqrt 2 * stepNormDiff (z 0) (z 0) z (k + 1)) +
            (c + d + 2 * α₁ + 2 * α₂) * (Real.sqrt 2 * stepNormDiff (z 0) (z 0) z k) := by
          linarith
      _ = b * (stepNormDiff (z 0) (z 0) z (k + 2) + stepNormDiff (z 0) (z 0) z (k + 1) +
            stepNormDiff (z 0) (z 0) z k) := by dsimp only [b]; ring
  have hH3 : ∀ zTilde ∈ PaperLib.Optimization.omegaLimitSet z,
      SatisfiesH3 H (threeStepMk zTilde zTilde zTilde) (z 0) (z 0) z := fun zTilde hzTilde ↦ by
    obtain ⟨σ, hσ, hσ_lim⟩ := mem_omegaLimitSet_iff_subseq.1 hzTilde
    have hu_lim : Tendsto (fun j ↦ u (σ j)) atTop (𝓝 (threeStepMk zTilde zTilde zTilde)) := by
      have hz1 := subseq_pred_tendsto hσ hσ_lim hdiff
      have hz2 := subseq_pred_two_tendsto hσ hσ_lim hdiff
      have hpair : Tendsto (fun j ↦ threeStepMk (z (σ j)) (z (σ j - 1)) (z (σ j - 2)))
          atTop (𝓝 (threeStepMk zTilde zTilde zTilde)) :=
        tendsto_threeStepMk hσ_lim hz1 hz2
      refine hpair.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with j hj
      have hσj : 2 ≤ σ j := hj.trans (hσ.id_le j)
      dsimp only [u]
      obtain ⟨r, hr⟩ : ∃ r, σ j = r + 2 := ⟨σ j - 2, by omega⟩
      rw [hr, twoStepTripleSeq_add_two, show r + 2 - 1 = r + 1 by omega,
        show r + 2 - 2 = r by omega]
    exact satisfiesH3_iff.2 ⟨σ, hσ, hu_lim, (hω_prop zTilde hzTilde σ hσ hσ_lim).2.1⟩
  refine ⟨hH1, ⟨b, hH2⟩, hωne, hH3, fun zStar hzStar hKL ↦ ?_⟩
  obtain ⟨_, hsumm, hlim, hcritH⟩ :=
    summable_and_tendsto_of_twoStepKL hH1 hH2 (hH3 zStar hzStar) hKL
  rw [threeStepFst_mk] at hlim
  exact ⟨hsumm, hlim, hcritH, threeStepMk_mem_criticalSet_benefitFun_iff.1 hcritH⟩

end Lemma33AndTheorem31

end Papers.arxiv_2306_07614
end
end
