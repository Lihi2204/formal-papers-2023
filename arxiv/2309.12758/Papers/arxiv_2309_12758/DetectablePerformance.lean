module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert D. McAllister, Peyman Mohajerin
   Esfahani, "Distributionally Robust Model Predictive Control: Closed-loop Guarantees and
   Scalable Algorithms", arXiv:2309.12758v2, https://arxiv.org/abs/2309.12758v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12758.DetectableStageCost
public import Papers.arxiv_2309_12758.StagewisePerformance

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Remark 3.1 Extensions: Stage-Wise Performance and Mean-Squared ISS

Formalization of the Remark 3.1 (`\label{rem:detectable}`, `paper.tex:516-518`) extensions of
Theorem 3.2 (`\label{thm:resie}`) and Corollary 3.3 (`\label{cor:mss}`) of Robert D. McAllister
and Peyman Mohajerin Esfahani, *Distributionally Robust Model Predictive Control: Closed-loop
Guarantees and Scalable Algorithms*, `arXiv:2309.12758v2`, under `DetectableStageCost`, $R \succ 0$,
and $P \succ 0$, all under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2309.12758».theorem_resie_of_detectable`: Remark 3.1 extension of Theorem 3.2
  under `DetectableStageCost`, $R \succ 0$, and $P \succ 0$.
- `Papers.«arxiv-2309.12758».corollary_mss_of_detectable`: Remark 3.1 extension of Corollary 3.3
  (mean-squared ISS) under `DetectableStageCost`, $R \succ 0$, and $P \succ 0$.

## Source correspondence

In `paper.tex` (`arXiv:2309.12758v2`):
- Section 3.3, Remark 3.1 (`516-518`): `theorem_resie_of_detectable`,
  `corollary_mss_of_detectable`.

## Formalization notes

Remark 3.1 relies tacitly on $R \succ 0$ and $P \succ 0$, which are made explicit here.
-/

public section

namespace Papers.arxiv_2309_12758

open MeasureTheory ProbabilityTheory Matrix
open scoped InnerProductSpace BigOperators MatrixOrder

section DetectablePerformance

private lemma integral_quadForm_G_le_worstCaseStageTrace {n q : ℕ}
    {G : Matrix (Fin n) (Fin q) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {W : Set (DistSpace q)} {d : AmbiguityParam q} {μ : Measure (ℕ → DistSpace q)}
    (hd : d ∈ compatibleAmbiguityParams W) (hμ : μ ∈ infiniteAmbiguitySet W d) (k : ℕ) :
    Integrable (fun w : ℕ → DistSpace q ↦ quadForm P (G.toEuclideanLin (w k))) μ ∧
      ∫ w, quadForm P (G.toEuclideanLin (w k)) ∂μ ≤ worstCaseStageTrace G P d := by
  have hd_mem := (mem_compatibleAmbiguityParams_iff).mp hd
  have hmarg : μ.map (fun w : ℕ → DistSpace q ↦ w k) ∈ gelbrichAmbiguitySet W d :=
    ((mem_infiniteAmbiguitySet_iff).mp hμ).2.2.2 k
  obtain ⟨_, hlp, hgb⟩ := (mem_gelbrichAmbiguitySet_iff).mp hmarg
  have hq := integral_quadForm_eq_trace_secondMoment (Gᵀ * P * G) hlp
  have hcont : Continuous (fun z : DistSpace q ↦ ⟪z, (Gᵀ * P * G).toEuclideanLin z⟫_ℝ) :=
    continuous_id.inner (Gᵀ * P * G).toEuclideanLin.toContinuousLinearMap.continuous
  have heval_m : Measurable (fun w : ℕ → DistSpace q ↦ w k) := measurable_pi_apply k
  have hint_pull : Integrable (fun w : ℕ → DistSpace q ↦
      ⟪w k, (Gᵀ * P * G).toEuclideanLin (w k)⟫_ℝ) μ :=
    (integrable_map_measure hcont.aestronglyMeasurable heval_m.aemeasurable).mp hq.1
  have hval_pull : ∫ w, ⟪w k, (Gᵀ * P * G).toEuclideanLin (w k)⟫_ℝ ∂μ =
      (Gᵀ * P * G * secondMomentMatrix (μ.map fun w ↦ w k)).trace := by
    rw [← hq.2, integral_map heval_m.aemeasurable hcont.aestronglyMeasurable]
  have hrew : (fun w : ℕ → DistSpace q ↦ quadForm P (G.toEuclideanLin (w k))) =
      fun w ↦ ⟪w k, (Gᵀ * P * G).toEuclideanLin (w k)⟫_ℝ :=
    funext fun w ↦ quadForm_mul_matrix G P (w k)
  rw [hrew]
  exact ⟨hint_pull,
    hval_pull.trans_le (trace_mul_le_worstCaseStageTrace G P hd_mem.1 hd_mem.2.1 hgb)⟩

private lemma integral_composite_ioss_closedLoopTraj_le {n m q N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {U : Set (InputSpace m)} {W : Set (DistSpace q)}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}
    (hreg : DynamicsRegularities U W Z Xf) (hcost : PosSemidefCost Q R P)
    (hterm : TerminalCostConstraint A B G Q R P Z Xf W)
    (hdet : DetectableStageCost A B G Q Z Xf W N) (hR : R.PosDef) (hP : P.PosDef)
    {κ : AmbiguityParam q → StateSpace n → InputSpace m}
    (hκ : IsDRMPCControlLaw A B G Q R P Z Xf W N κ) :
    ∃ (W_ioss : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (lam : ℝ) (c : ℝ) (γ : ℝ),
      W_ioss.PosDef ∧ 0 < α ∧ lam ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < c ∧ 0 < γ ∧
      ∀ k : ℕ, ∀ x ∈ feasibleSet A B G Z Xf W N, ∀ d ∈ compatibleAmbiguityParams W,
        ∀ μ ∈ infiniteAmbiguitySet W d,
          Integrable (fun w ↦ optimalValue A B G Q R P Z Xf W N d
            (closedLoopTraj A B G κ d k x w)) μ ∧
          Integrable (fun w ↦ quadForm W_ioss (closedLoopTraj A B G κ d k x w)) μ ∧
          ∫ w, (optimalValue A B G Q R P Z Xf W N d (closedLoopTraj A B G κ d k x w) +
            α * quadForm W_ioss (closedLoopTraj A B G κ d k x w)) ∂μ ≤
            lam ^ k * c * ‖x‖ ^ 2 + γ * worstCaseStageTrace G P d := by
  rcases (detectableStageCost_iff).mp hdet with ⟨hQ_psd, hdet_pair, hdom⟩
  obtain ⟨W_ioss, ρ, C_l, C_w, hW_pd, hρ_mem, hC_l_pos, hC_w_pos, hW_step⟩ :=
    exists_ioss_lyapunov (B := B) (G := G) hQ_psd hdet_pair hR
  obtain ⟨cW_min, hcW_min_pos, hcW_min_le⟩ :=
    exists_pos_mul_norm_sq_le_quadForm_of_posDef hW_pd
  obtain ⟨cP_min, hcP_min_pos, hcP_min_le⟩ := exists_pos_mul_norm_sq_le_quadForm_of_posDef hP
  obtain ⟨c₂₀, hc₂₀_pos, hc₂₀_le⟩ := optimalValue_upperbound_of_bdd_or_univ hreg hcost hterm hdom
  let cW_max : ℝ := ‖W_ioss.toEuclideanLin.toContinuousLinearMap‖ + 1
  have hcW_max_pos : 0 < cW_max := by positivity
  have hW_ub (y : StateSpace n) : quadForm W_ioss y ≤ cW_max * ‖y‖ ^ 2 :=
    (quadForm_le_opNorm_mul_norm_sq W_ioss y).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))
  let α : ℝ := 1 / (2 * C_l)
  have hα_pos : 0 < α := by positivity
  have hαCl : α * C_l = 1 / 2 := by dsimp only [α]; field_simp [hC_l_pos.ne']
  let cY : ℝ := c₂₀ + α * cW_max
  have hcY_pos : 0 < cY := by positivity
  let M_Y : ℝ := max (cY / cW_min) (α * (1 - ρ) + 1)
  have hα_drop_pos : 0 < α * (1 - ρ) := mul_pos hα_pos (sub_pos.mpr hρ_mem.2)
  have hM_Y_gt : α * (1 - ρ) < M_Y := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hM_Y_pos : 0 < M_Y := hα_drop_pos.trans hM_Y_gt
  let η : ℝ := α * (1 - ρ) / M_Y
  have hη_pos : 0 < η := div_pos hα_drop_pos hM_Y_pos
  have hη_lt : η < 1 := (div_lt_one hM_Y_pos).mpr hM_Y_gt
  let lam : ℝ := 1 - η
  have hlam_mem : lam ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h1_lam_pos : 0 < 1 - lam := sub_pos.mpr hlam_mem.2
  let B_Y : ℝ := 1 + α * C_w * cP_min⁻¹ + η * (N : ℝ)
  have hB_Y_pos : 0 < B_Y := by positivity
  let γ : ℝ := (N : ℝ) + B_Y / (1 - lam)
  have hγ_pos : 0 < γ := by positivity
  refine ⟨W_ioss, α, lam, cY, γ, hW_pd, hα_pos, hlam_mem, hcY_pos, hγ_pos,
    fun k x hx d hd μ hμ ↦ ?_⟩
  have : IsProbabilityMeasure μ := ((mem_infiniteAmbiguitySet_iff).mp hμ).1
  have hd_mem := (mem_compatibleAmbiguityParams_iff).mp hd
  have hd1 := hd_mem.1; have hd2 := hd_mem.2.1
  have hδ_nn : 0 ≤ worstCaseStageTrace G P d := worstCaseStageTrace_nonneg G hP.posSemidef hd1 hd2
  have hκ_d := ((isDRMPCControlLaw_iff).mp hκ).2 d hd
  have hlyap := closedLoopTraj_lyap hN hreg hcost hterm hκ hx hd hμ
  let V_pos : StateSpace n → ℝ := fun y ↦
    max 0 ((feasibleSet A B G Z Xf W N).indicator (optimalValue A B G Q R P Z Xf W N d) y)
  have hV_eq {y : StateSpace n} (hy : y ∈ feasibleSet A B G Z Xf W N) :
      V_pos y = optimalValue A B G Q R P Z Xf W N d y := by
    dsimp only [V_pos]
    rw [Set.indicator_of_mem hy, max_eq_right (optimalValue_nonneg hreg hcost hd hy)]
  have hV_ae (j : ℕ) : (fun w ↦ V_pos (closedLoopTraj A B G κ d j x w)) =ᵐ[μ]
      fun w ↦ optimalValue A B G Q R P Z Xf W N d (closedLoopTraj A B G κ d j x w) :=
    (hlyap j).1.mono fun w hw ↦ hV_eq hw
  have hW_cont : Continuous (quadForm W_ioss) := by
    rw [show quadForm W_ioss = fun y ↦ ⟪y, W_ioss.toEuclideanLin y⟫_ℝ from
      funext fun y ↦ quadForm_def W_ioss y]
    exact continuous_id.inner W_ioss.toEuclideanLin.toContinuousLinearMap.continuous
  have hGw_int_le (j : ℕ) :
      Integrable (fun w ↦ ‖G.toEuclideanLin (w j)‖ ^ 2) μ ∧
      ∫ w, ‖G.toEuclideanLin (w j)‖ ^ 2 ∂μ ≤ cP_min⁻¹ * worstCaseStageTrace G P d := by
    obtain ⟨hP_int, hP_le⟩ :=
      integral_quadForm_G_le_worstCaseStageTrace (G := G) (P := P) hd hμ j
    have hpt (w : ℕ → DistSpace q) :
        ‖G.toEuclideanLin (w j)‖ ^ 2 ≤ cP_min⁻¹ * quadForm P (G.toEuclideanLin (w j)) := by
      have hmul := mul_le_mul_of_nonneg_left (hcP_min_le (G.toEuclideanLin (w j)))
        (inv_nonneg.mpr hcP_min_pos.le)
      have hc : cP_min⁻¹ * (cP_min * ‖G.toEuclideanLin (w j)‖ ^ 2) =
          ‖G.toEuclideanLin (w j)‖ ^ 2 := by field_simp [hcP_min_pos.ne']
      linarith
    have hmeas : AEStronglyMeasurable (fun w : ℕ → DistSpace q ↦ ‖G.toEuclideanLin (w j)‖ ^ 2) μ :=
      ((continuous_norm.pow 2).comp
        (G.toEuclideanLin.toContinuousLinearMap.continuous.comp
          (continuous_apply j))).aestronglyMeasurable
    have hint : Integrable (fun w ↦ ‖G.toEuclideanLin (w j)‖ ^ 2) μ :=
      (hP_int.const_mul cP_min⁻¹).mono' hmeas (ae_of_all μ fun w ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt w)
    have hle : ∫ w, ‖G.toEuclideanLin (w j)‖ ^ 2 ∂μ ≤
        cP_min⁻¹ * ∫ w, quadForm P (G.toEuclideanLin (w j)) ∂μ := by
      rw [← integral_const_mul]
      exact integral_mono hint (hP_int.const_mul cP_min⁻¹) hpt
    exact ⟨hint, hle.trans (mul_le_mul_of_nonneg_left hP_le (inv_nonneg.mpr hcP_min_pos.le))⟩
  have hWk_int_rec : ∀ j : ℕ,
      Integrable (fun w ↦ quadForm W_ioss (closedLoopTraj A B G κ d j x w)) μ ∧
      ∫ w, quadForm W_ioss (closedLoopTraj A B G κ d (j + 1) x w) ∂μ ≤
        ρ * ∫ w, quadForm W_ioss (closedLoopTraj A B G κ d j x w) ∂μ +
          C_l * ∫ w, stageCost Q R (closedLoopTraj A B G κ d j x w)
            (κ d (closedLoopTraj A B G κ d j x w)) ∂μ +
          C_w * cP_min⁻¹ * worstCaseStageTrace G P d := by
    have hstep_from (j : ℕ)
        (hWj : Integrable (fun w ↦ quadForm W_ioss (closedLoopTraj A B G κ d j x w)) μ) :
        Integrable (fun w ↦ quadForm W_ioss (closedLoopTraj A B G κ d (j + 1) x w)) μ ∧
        ∫ w, quadForm W_ioss (closedLoopTraj A B G κ d (j + 1) x w) ∂μ ≤
          ρ * ∫ w, quadForm W_ioss (closedLoopTraj A B G κ d j x w) ∂μ +
            C_l * ∫ w, stageCost Q R (closedLoopTraj A B G κ d j x w)
              (κ d (closedLoopTraj A B G κ d j x w)) ∂μ +
            C_w * cP_min⁻¹ * worstCaseStageTrace G P d := by
      have hpt (w : ℕ → DistSpace q) :
          quadForm W_ioss (closedLoopTraj A B G κ d (j + 1) x w) ≤
            ρ * quadForm W_ioss (closedLoopTraj A B G κ d j x w) +
              C_l * stageCost Q R (closedLoopTraj A B G κ d j x w)
                (κ d (closedLoopTraj A B G κ d j x w)) +
              C_w * ‖G.toEuclideanLin (w j)‖ ^ 2 := by
        rw [closedLoopTraj_succ, closedLoopStep_apply]
        exact hW_step _ _ _
      have hrhs_int : Integrable (fun w ↦
          ρ * quadForm W_ioss (closedLoopTraj A B G κ d j x w) +
            C_l * stageCost Q R (closedLoopTraj A B G κ d j x w)
              (κ d (closedLoopTraj A B G κ d j x w)) +
            C_w * ‖G.toEuclideanLin (w j)‖ ^ 2) μ :=
        ((hWj.const_mul ρ).add ((hlyap j).2.2.1.const_mul C_l)).add
          ((hGw_int_le j).1.const_mul C_w)
      have hmeas_next : AEStronglyMeasurable
          (fun w ↦ quadForm W_ioss (closedLoopTraj A B G κ d (j + 1) x w)) μ :=
        (hW_cont.measurable.comp
          (measurable_closedLoopTraj A B G hκ_d x (j + 1))).aestronglyMeasurable
      have hWj1 : Integrable (fun w ↦ quadForm W_ioss (closedLoopTraj A B G κ d (j + 1) x w)) μ :=
        hrhs_int.mono' hmeas_next (ae_of_all μ fun w ↦ by
          rw [Real.norm_of_nonneg (quadForm_nonneg_of_posSemidef hW_pd.posSemidef _)]
          exact hpt w)
      have hmono := integral_mono hWj1 hrhs_int hpt
      rw [integral_add
          (f := fun w ↦ ρ * quadForm W_ioss (closedLoopTraj A B G κ d j x w) +
            C_l * stageCost Q R (closedLoopTraj A B G κ d j x w)
              (κ d (closedLoopTraj A B G κ d j x w)))
          (g := fun w ↦ C_w * ‖G.toEuclideanLin (w j)‖ ^ 2)
          ((hWj.const_mul ρ).add ((hlyap j).2.2.1.const_mul C_l))
          ((hGw_int_le j).1.const_mul C_w),
        integral_add (f := fun w ↦ ρ * quadForm W_ioss (closedLoopTraj A B G κ d j x w))
          (g := fun w ↦ C_l * stageCost Q R (closedLoopTraj A B G κ d j x w)
            (κ d (closedLoopTraj A B G κ d j x w)))
          (hWj.const_mul ρ) ((hlyap j).2.2.1.const_mul C_l),
        integral_const_mul, integral_const_mul, integral_const_mul] at hmono
      have hGw_term : C_w * ∫ w, ‖G.toEuclideanLin (w j)‖ ^ 2 ∂μ ≤
          C_w * cP_min⁻¹ * worstCaseStageTrace G P d := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hGw_int_le j).2 hC_w_pos.le
      exact ⟨hWj1, by linarith⟩
    have hall :
        ∀ j : ℕ, Integrable (fun w ↦ quadForm W_ioss (closedLoopTraj A B G κ d j x w)) μ := by
      intro j
      induction j with
      | zero => simp [closedLoopTraj_zero]
      | succ j ih => exact (hstep_from j ih).1
    exact fun j ↦ ⟨hall j, (hstep_from j (hall j)).2⟩
  let Y_pos : StateSpace n → ℝ := fun y ↦ V_pos y + α * quadForm W_ioss y
  have hY_int (j : ℕ) : Integrable (fun w ↦ Y_pos (closedLoopTraj A B G κ d j x w)) μ :=
    (hlyap j).2.1.add ((hWk_int_rec j).1.const_mul α)
  have hY_eq_int (j : ℕ) :
      ∫ w, Y_pos (closedLoopTraj A B G κ d j x w) ∂μ =
        ∫ w, V_pos (closedLoopTraj A B G κ d j x w) ∂μ +
          α * ∫ w, quadForm W_ioss (closedLoopTraj A B G κ d j x w) ∂μ := by
    dsimp only [Y_pos]
    rw [integral_add (hlyap j).2.1 ((hWk_int_rec j).1.const_mul α), integral_const_mul]
  have hY_ub {y : StateSpace n} (hy : y ∈ feasibleSet A B G Z Xf W N) :
      Y_pos y ≤ cY * ‖y‖ ^ 2 + (N : ℝ) * worstCaseStageTrace G P d := by
    dsimp only [Y_pos, cY]
    rw [hV_eq hy]
    have h1 := hc₂₀_le d hd y hy
    have h2 := mul_le_mul_of_nonneg_left (hW_ub y) hα_pos.le
    linarith
  have hstep_Y (j : ℕ) :
      ∫ w, Y_pos (closedLoopTraj A B G κ d (j + 1) x w) ∂μ ≤
        lam * ∫ w, Y_pos (closedLoopTraj A B G κ d j x w) ∂μ +
          B_Y * worstCaseStageTrace G P d := by
    have hV_dec := (hlyap j).2.2.2
    have hW_dec := mul_le_mul_of_nonneg_left (hWk_int_rec j).2 hα_pos.le
    have hstage_nn : 0 ≤ ∫ w, stageCost Q R (closedLoopTraj A B G κ d j x w)
        (κ d (closedLoopTraj A B G κ d j x w)) ∂μ :=
      integral_nonneg fun _ ↦ stageCost_nonneg hcost _ _
    have hcomb : ∫ w, Y_pos (closedLoopTraj A B G κ d (j + 1) x w) ∂μ ≤
        ∫ w, Y_pos (closedLoopTraj A B G κ d j x w) ∂μ -
          α * (1 - ρ) * ∫ w, quadForm W_ioss (closedLoopTraj A B G κ d j x w) ∂μ +
          (1 + α * C_w * cP_min⁻¹) * worstCaseStageTrace G P d := by
      rw [hY_eq_int (j + 1), hY_eq_int j]
      have h1 : α * (C_l * ∫ w, stageCost Q R (closedLoopTraj A B G κ d j x w)
            (κ d (closedLoopTraj A B G κ d j x w)) ∂μ) =
          (1 / 2 : ℝ) * ∫ w, stageCost Q R (closedLoopTraj A B G κ d j x w)
            (κ d (closedLoopTraj A B G κ d j x w)) ∂μ := by
        rw [← mul_assoc, hαCl]
      nlinarith
    have hpt_ae : ∀ᵐ w ∂μ,
        η * Y_pos (closedLoopTraj A B G κ d j x w) -
          η * (N : ℝ) * worstCaseStageTrace G P d ≤
          α * (1 - ρ) * quadForm W_ioss (closedLoopTraj A B G κ d j x w) := by
      refine (hlyap j).1.mono fun w hw ↦ ?_
      let y := closedLoopTraj A B G κ d j x w
      have h1 : Y_pos y ≤ M_Y * quadForm W_ioss y + (N : ℝ) * worstCaseStageTrace G P d := by
        have hyu := hY_ub hw
        have hW_nn := quadForm_nonneg_of_posSemidef hW_pd.posSemidef y
        have hnorm_W : cY * ‖y‖ ^ 2 ≤ (cY / cW_min) * quadForm W_ioss y := by
          have hmul := mul_le_mul_of_nonneg_left (hcW_min_le y)
            (div_nonneg hcY_pos.le hcW_min_pos.le)
          have hcancel : (cY / cW_min) * (cW_min * ‖y‖ ^ 2) = cY * ‖y‖ ^ 2 := by
            field_simp [hcW_min_pos.ne']
          linarith
        have hM_le : (cY / cW_min) * quadForm W_ioss y ≤ M_Y * quadForm W_ioss y :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hW_nn
        linarith
      have hηM : η * M_Y = α * (1 - ρ) := by dsimp only [η]; field_simp [hM_Y_pos.ne']
      have h2 : η * Y_pos y ≤
          α * (1 - ρ) * quadForm W_ioss y + η * (N : ℝ) * worstCaseStageTrace G P d := by
        calc η * Y_pos y
            ≤ η * (M_Y * quadForm W_ioss y + (N : ℝ) * worstCaseStageTrace G P d) :=
              mul_le_mul_of_nonneg_left h1 hη_pos.le
          _ = (η * M_Y) * quadForm W_ioss y + η * (N : ℝ) * worstCaseStageTrace G P d := by ring
          _ = α * (1 - ρ) * quadForm W_ioss y + η * (N : ℝ) * worstCaseStageTrace G P d := by
              rw [hηM]
      linarith
    have hint_sub : Integrable (fun w ↦ η * Y_pos (closedLoopTraj A B G κ d j x w) -
        η * (N : ℝ) * worstCaseStageTrace G P d) μ :=
      ((hY_int j).const_mul η).sub (integrable_const _)
    have hint_dom := integral_mono_ae hint_sub
      ((hWk_int_rec j).1.const_mul (α * (1 - ρ))) hpt_ae
    rw [integral_sub ((hY_int j).const_mul η) (integrable_const _),
      integral_const_mul, integral_const_mul (α * (1 - ρ)), integral_const, probReal_univ,
      smul_eq_mul, one_mul] at hint_dom
    have hlam_eq : lam * ∫ w, Y_pos (closedLoopTraj A B G κ d j x w) ∂μ =
        ∫ w, Y_pos (closedLoopTraj A B G κ d j x w) ∂μ -
          η * ∫ w, Y_pos (closedLoopTraj A B G κ d j x w) ∂μ := by
      dsimp only [lam]; ring
    have hB_eq : B_Y * worstCaseStageTrace G P d =
        (1 + α * C_w * cP_min⁻¹) * worstCaseStageTrace G P d +
          η * (N : ℝ) * worstCaseStageTrace G P d := by
      dsimp only [B_Y]; ring
    linarith
  have hiter :
      ∫ w, Y_pos (closedLoopTraj A B G κ d k x w) ∂μ ≤
        lam ^ k * Y_pos x + (B_Y / (1 - lam)) * worstCaseStageTrace G P d := by
    induction k with
    | zero =>
        simp only [closedLoopTraj_zero, integral_const, probReal_univ, smul_eq_mul, one_mul,
          pow_zero]
        have hrem_nn : 0 ≤ (B_Y / (1 - lam)) * worstCaseStageTrace G P d :=
          mul_nonneg (div_nonneg hB_Y_pos.le h1_lam_pos.le) hδ_nn
        linarith
    | succ k ih =>
        have hrec := hstep_Y k
        have hmul := mul_le_mul_of_nonneg_left ih hlam_mem.1.le
        have h1ne : 1 - lam ≠ 0 := h1_lam_pos.ne'
        have hgeom : lam * ((B_Y / (1 - lam)) * worstCaseStageTrace G P d) +
            B_Y * worstCaseStageTrace G P d = (B_Y / (1 - lam)) * worstCaseStageTrace G P d := by
          field_simp; ring
        calc ∫ w, Y_pos (closedLoopTraj A B G κ d (k + 1) x w) ∂μ
            ≤ lam * ∫ w, Y_pos (closedLoopTraj A B G κ d k x w) ∂μ +
                B_Y * worstCaseStageTrace G P d := hrec
          _ ≤ lam * (lam ^ k * Y_pos x + (B_Y / (1 - lam)) * worstCaseStageTrace G P d) +
                B_Y * worstCaseStageTrace G P d := add_le_add hmul le_rfl
          _ = lam ^ (k + 1) * Y_pos x + (B_Y / (1 - lam)) * worstCaseStageTrace G P d := by
              rw [pow_succ', mul_add, ← mul_assoc, add_assoc, hgeom]
  have hpow_mul : lam ^ k * ((N : ℝ) * worstCaseStageTrace G P d) ≤
      (N : ℝ) * worstCaseStageTrace G P d :=
    mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg N) hδ_nn)
      (pow_le_one₀ hlam_mem.1.le hlam_mem.2.le)
  have hfinal_Y : ∫ w, Y_pos (closedLoopTraj A B G κ d k x w) ∂μ ≤
      lam ^ k * cY * ‖x‖ ^ 2 + γ * worstCaseStageTrace G P d := by
    calc ∫ w, Y_pos (closedLoopTraj A B G κ d k x w) ∂μ
        ≤ lam ^ k * Y_pos x + (B_Y / (1 - lam)) * worstCaseStageTrace G P d := hiter
      _ ≤ lam ^ k * (cY * ‖x‖ ^ 2 + (N : ℝ) * worstCaseStageTrace G P d) +
            (B_Y / (1 - lam)) * worstCaseStageTrace G P d :=
          add_le_add (mul_le_mul_of_nonneg_left (hY_ub hx) (pow_nonneg hlam_mem.1.le k)) le_rfl
      _ = lam ^ k * cY * ‖x‖ ^ 2 +
            (lam ^ k * ((N : ℝ) * worstCaseStageTrace G P d) +
              (B_Y / (1 - lam)) * worstCaseStageTrace G P d) := by ring
      _ ≤ lam ^ k * cY * ‖x‖ ^ 2 +
            ((N : ℝ) * worstCaseStageTrace G P d +
              (B_Y / (1 - lam)) * worstCaseStageTrace G P d) :=
          add_le_add le_rfl (add_le_add hpow_mul le_rfl)
      _ = lam ^ k * cY * ‖x‖ ^ 2 + γ * worstCaseStageTrace G P d := by
          dsimp only [γ]; ring
  have hint_V : Integrable (fun w ↦ optimalValue A B G Q R P Z Xf W N d
      (closedLoopTraj A B G κ d k x w)) μ :=
    (hlyap k).2.1.congr (hV_ae k)
  have hY_ae : (fun w ↦ Y_pos (closedLoopTraj A B G κ d k x w)) =ᵐ[μ]
      fun w ↦ optimalValue A B G Q R P Z Xf W N d (closedLoopTraj A B G κ d k x w) +
        α * quadForm W_ioss (closedLoopTraj A B G κ d k x w) :=
    (hV_ae k).mono fun w hw ↦ by
      have hw' : V_pos (closedLoopTraj A B G κ d k x w) =
          optimalValue A B G Q R P Z Xf W N d (closedLoopTraj A B G κ d k x w) := hw
      change V_pos (closedLoopTraj A B G κ d k x w) + _ = _
      rw [hw']
  rw [integral_congr_ae hY_ae] at hfinal_Y
  exact ⟨hint_V, (hWk_int_rec k).1, hfinal_Y⟩

/-- **Remark 3.1 extension of Theorem 3.2 (`\label{rem:detectable}`, `\label{thm:resie}`,
`paper.tex:516-518`)**: under `DetectableStageCost`, $R \succ 0$, and $P \succ 0$, the closed-loop
DRMPC stage cost satisfies the same exponential stage-wise performance bound as `theorem_resie`. -/
theorem theorem_resie_of_detectable {n m q N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {U : Set (InputSpace m)} {W : Set (DistSpace q)}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}
    (hreg : DynamicsRegularities U W Z Xf) (hcost : PosSemidefCost Q R P)
    (hterm : TerminalCostConstraint A B G Q R P Z Xf W)
    (hdet : DetectableStageCost A B G Q Z Xf W N) (hR : R.PosDef) (hP : P.PosDef)
    {κ : AmbiguityParam q → StateSpace n → InputSpace m}
    (hκ : IsDRMPCControlLaw A B G Q R P Z Xf W N κ) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ c > 0, ∃ γ > 0,
      ∀ k : ℕ, ∀ x ∈ feasibleSet A B G Z Xf W N, ∀ d ∈ compatibleAmbiguityParams W,
        ∀ μ ∈ infiniteAmbiguitySet W d,
          Integrable (fun w ↦ stageCost Q R (closedLoopTraj A B G κ d k x w)
            (κ d (closedLoopTraj A B G κ d k x w))) μ ∧
          ∫ w, stageCost Q R (closedLoopTraj A B G κ d k x w)
            (κ d (closedLoopTraj A B G κ d k x w)) ∂μ ≤
            lam ^ k * c * ‖x‖ ^ 2 + γ * worstCaseStageTrace G P d := by
  obtain ⟨W_ioss, α, lam, c, γ, hW_pd, hα_pos, hlam, hc, hγ, hbound⟩ :=
    integral_composite_ioss_closedLoopTraj_le hN hreg hcost hterm hdet hR hP hκ
  refine ⟨lam, hlam, c, hc, γ, hγ, fun k x hx d hd μ hμ ↦ ?_⟩
  have hlyap := closedLoopTraj_lyap hN hreg hcost hterm hκ hx hd hμ
  obtain ⟨hint_V, hint_W, hY_le⟩ := hbound k x hx d hd μ hμ
  have hκ_pt := ((isDRMPCControlLaw_iff).mp hκ).1
  have hstage_le_ae : ∀ᵐ w ∂μ,
      stageCost Q R (closedLoopTraj A B G κ d k x w)
        (κ d (closedLoopTraj A B G κ d k x w)) ≤
      optimalValue A B G Q R P Z Xf W N d (closedLoopTraj A B G κ d k x w) +
        α * quadForm W_ioss (closedLoopTraj A B G κ d k x w) :=
    (hlyap k).1.mono fun w hw ↦ by
      have h1 := stageCost_le_optimalValue hN hcost hd
        ((isPointwiseOptimalControl_iff).mp hκ_pt d hd _ hw)
      have h2 : 0 ≤ α * quadForm W_ioss (closedLoopTraj A B G κ d k x w) :=
        mul_nonneg hα_pos.le (quadForm_nonneg_of_posSemidef hW_pd.posSemidef _)
      linarith
  exact ⟨(hlyap k).2.2.1,
    (integral_mono_ae (hlyap k).2.2.1 (hint_V.add (hint_W.const_mul α)) hstage_le_ae).trans hY_le⟩

/-- **Remark 3.1 extension of Corollary 3.3 (`\label{rem:detectable}`, `\label{cor:mss}`,
`paper.tex:516-518`)**: under `DetectableStageCost`, $R \succ 0$, and $P \succ 0$, the closed-loop
DRMPC system is mean-squared ISS. -/
theorem corollary_mss_of_detectable {n m q N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {U : Set (InputSpace m)} {W : Set (DistSpace q)}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}
    (hreg : DynamicsRegularities U W Z Xf) (hcost : PosSemidefCost Q R P)
    (hterm : TerminalCostConstraint A B G Q R P Z Xf W)
    (hdet : DetectableStageCost A B G Q Z Xf W N) (hR : R.PosDef) (hP : P.PosDef)
    {κ : AmbiguityParam q → StateSpace n → InputSpace m}
    (hκ : IsDRMPCControlLaw A B G Q R P Z Xf W N κ) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ c > 0, ∃ γ > 0,
      ∀ k : ℕ, ∀ x ∈ feasibleSet A B G Z Xf W N, ∀ d ∈ compatibleAmbiguityParams W,
        ∀ μ ∈ infiniteAmbiguitySet W d,
          Integrable (fun w ↦ ‖closedLoopTraj A B G κ d k x w‖ ^ 2) μ ∧
          ∫ w, ‖closedLoopTraj A B G κ d k x w‖ ^ 2 ∂μ ≤
            lam ^ k * c * ‖x‖ ^ 2 + γ * worstCaseStageTrace G P d := by
  obtain ⟨W_ioss, α, lam, c₀, γ₀, hW_pd, hα_pos, hlam, hc₀, hγ₀, hbound⟩ :=
    integral_composite_ioss_closedLoopTraj_le hN hreg hcost hterm hdet hR hP hκ
  obtain ⟨cW_min, hcW_min_pos, hcW_min_le⟩ :=
    exists_pos_mul_norm_sq_le_quadForm_of_posDef hW_pd
  let c₁ : ℝ := α * cW_min
  have hc₁_pos : 0 < c₁ := mul_pos hα_pos hcW_min_pos
  refine ⟨lam, hlam, c₀ / c₁, div_pos hc₀ hc₁_pos, γ₀ / c₁, div_pos hγ₀ hc₁_pos,
    fun k x hx d hd μ hμ ↦ ?_⟩
  have hlyap := closedLoopTraj_lyap hN hreg hcost hterm hκ hx hd hμ
  obtain ⟨hint_V, hint_W, hY_le⟩ := hbound k x hx d hd μ hμ
  have hκ_d := ((isDRMPCControlLaw_iff).mp hκ).2 d hd
  have hmeas_sq : AEStronglyMeasurable (fun w ↦ ‖closedLoopTraj A B G κ d k x w‖ ^ 2) μ :=
    ((continuous_norm.pow 2).measurable.comp
      (measurable_closedLoopTraj A B G hκ_d x k)).aestronglyMeasurable
  have hpt_W (w : ℕ → DistSpace q) :
      ‖closedLoopTraj A B G κ d k x w‖ ^ 2 ≤
        cW_min⁻¹ * quadForm W_ioss (closedLoopTraj A B G κ d k x w) := by
    have hmul := mul_le_mul_of_nonneg_left (hcW_min_le (closedLoopTraj A B G κ d k x w))
      (inv_nonneg.mpr hcW_min_pos.le)
    have hc : cW_min⁻¹ * (cW_min * ‖closedLoopTraj A B G κ d k x w‖ ^ 2) =
        ‖closedLoopTraj A B G κ d k x w‖ ^ 2 := by field_simp [hcW_min_pos.ne']
    linarith
  have hint_sq : Integrable (fun w ↦ ‖closedLoopTraj A B G κ d k x w‖ ^ 2) μ :=
    (hint_W.const_mul cW_min⁻¹).mono' hmeas_sq (ae_of_all μ fun w ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_W w)
  have hpt_Y_ae : ∀ᵐ w ∂μ,
      ‖closedLoopTraj A B G κ d k x w‖ ^ 2 ≤
        c₁⁻¹ * (optimalValue A B G Q R P Z Xf W N d (closedLoopTraj A B G κ d k x w) +
          α * quadForm W_ioss (closedLoopTraj A B G κ d k x w)) :=
    (hlyap k).1.mono fun w hw ↦ by
      have hV_nn := optimalValue_nonneg hreg hcost hd hw
      have h1 : c₁ * ‖closedLoopTraj A B G κ d k x w‖ ^ 2 ≤
          optimalValue A B G Q R P Z Xf W N d (closedLoopTraj A B G κ d k x w) +
            α * quadForm W_ioss (closedLoopTraj A B G κ d k x w) := by
        dsimp only [c₁]
        have := mul_le_mul_of_nonneg_left (hcW_min_le (closedLoopTraj A B G κ d k x w)) hα_pos.le
        linarith
      have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc₁_pos.le)
      have hc : c₁⁻¹ * (c₁ * ‖closedLoopTraj A B G κ d k x w‖ ^ 2) =
          ‖closedLoopTraj A B G κ d k x w‖ ^ 2 := by field_simp [hc₁_pos.ne']
      linarith
  have hint_le : ∫ w, ‖closedLoopTraj A B G κ d k x w‖ ^ 2 ∂μ ≤
      c₁⁻¹ * ∫ w, (optimalValue A B G Q R P Z Xf W N d (closedLoopTraj A B G κ d k x w) +
        α * quadForm W_ioss (closedLoopTraj A B G κ d k x w)) ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono_ae hint_sq ((hint_V.add (hint_W.const_mul α)).const_mul c₁⁻¹) hpt_Y_ae
  have hfin : c₁⁻¹ * (lam ^ k * c₀ * ‖x‖ ^ 2 + γ₀ * worstCaseStageTrace G P d) =
      lam ^ k * (c₀ / c₁) * ‖x‖ ^ 2 + (γ₀ / c₁) * worstCaseStageTrace G P d := by ring
  exact ⟨hint_sq,
    hint_le.trans ((mul_le_mul_of_nonneg_left hY_le (inv_nonneg.mpr hc₁_pos.le)).trans_eq hfin)⟩

end DetectablePerformance

end Papers.arxiv_2309_12758
