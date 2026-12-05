module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos García-Meixide, Marcos Matabuena,
   "Causal survival embeddings: non-parametric counterfactual inference under censoring",
   arXiv:2306.11704, https://arxiv.org/abs/2306.11704, DOI:
   https://doi.org/10.1177/09622802241311455. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11704.StochasticError

import Mathlib.Probability.Independence.Conditional
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Final Convergence Rate under Source Conditions and Joint Intended-Domain Witness

Formalization of Corollary 2 (`Chapter1.tex` lines 721--730 and 979--982) of
*Causal survival embeddings: non-parametric counterfactual inference under censoring*
(`arXiv:2306.11704v1`) under standard Lean axioms, together with a joint intended-domain non-vacuity
witness (`causal_survival_embeddings_joint_witness`) simultaneously inhabiting all population,
censoring, exogeneity, and source-condition hypotheses.

## Main declarations

- `Papers.arxiv_2306_11704.stochastic_error_rate_source_condition`
- `Papers.arxiv_2306_11704.corollary2_convergence_rate`,
  `Papers.arxiv_2306_11704.corollary2_convergence_rate_potentialOutcome`
- `Papers.arxiv_2306_11704.causal_survival_embeddings_joint_witness`

## Source correspondence

- `Chapter1.tex` line 981: `stochastic_error_rate_source_condition`
- `Chapter1.tex` lines 721--730, 979--982:
  `corollary2_convergence_rate`, `corollary2_convergence_rate_potentialOutcome`

## Formalization Notes

None (uses `CausalSurvivalSampleSetup` and the sharp `[cme]` source conditions with `0 ≤ α`,
`0 ≤ β`, `α + β ≤ 1`).
-/

namespace Papers.arxiv_2306_11704

public section

open MeasureTheory ProbabilityTheory Filter ContinuousLinearMap Set
open scoped ENNReal NNReal Topology InnerProductSpace ProbabilityTheory BigOperators

private lemma sqrt_le_add_one' {u : ℝ} (hu : 0 ≤ u) : Real.sqrt u ≤ u + 1 := by
  nlinarith [Real.sq_sqrt hu, sq_nonneg (Real.sqrt u - 1 / 2)]

private lemma nat_rpow_neg_half' (n : ℕ) : (n : ℝ) ^ (-1 / 2 : ℝ) = (Real.sqrt (n : ℝ))⁻¹ := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg (Nat.cast_nonneg n), Real.sqrt_eq_rpow]

private lemma inv_sqrt_eq_rpow' {x : ℝ} (hx : 0 < x) : (Real.sqrt x)⁻¹ = x ^ (-1 / 2 : ℝ) := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hx.le, Real.sqrt_eq_rpow]

/-! ### Corollary 2: Final Convergence Rate under Source Conditions -/

section Corollary2ConvergenceRate

private lemma rpow_le_const_mul_rpow_of_le {x E_max p q : ℝ} (hx : 0 < x) (hle : x ≤ E_max)
    (hpq : p ≤ q) :
    x ^ q ≤ (max E_max 1) ^ (q - p) * x ^ p := by
  let E₁ : ℝ := max E_max 1
  have hE₁ : 0 < E₁ := zero_lt_one.trans_le (le_max_right _ _)
  have hxE : x / E₁ ≤ 1 := div_le_one_of_le₀ (hle.trans (le_max_left _ _)) hE₁.le
  have hdiv := Real.rpow_le_rpow_of_exponent_ge (div_pos hx hE₁) hxE hpq
  rw [Real.div_rpow hx.le hE₁.le, Real.div_rpow hx.le hE₁.le,
    div_le_div_iff₀ (Real.rpow_pos_of_pos hE₁ q) (Real.rpow_pos_of_pos hE₁ p)] at hdiv
  have hexp : E₁ ^ q = E₁ ^ (q - p) * E₁ ^ p := by
    rw [← Real.rpow_add hE₁]; ring_nf
  have hmul : x ^ q * E₁ ^ p ≤ ((max E_max 1) ^ (q - p) * x ^ p) * E₁ ^ p := by
    calc x ^ q * E₁ ^ p ≤ x ^ p * E₁ ^ q := hdiv
      _ = x ^ p * (E₁ ^ (q - p) * E₁ ^ p) := by rw [hexp]
      _ = ((max E_max 1) ^ (q - p) * x ^ p) * E₁ ^ p := by dsimp [E₁]; ring
  exact le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hE₁ p)

private lemma norm_tikhonovOp_rpow_all_pos {G K : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (S : G →L[ℝ] K) {α : ℝ} (hα : 0 ≤ α) (u : K) :
    let M : ℝ := max ‖u‖ (‖S.comp S.adjoint‖ ^ (α - 1 / 2) * ‖u‖)
    0 ≤ M ∧ ∀ (ε : ℝ) (hε : 0 < ε),
      ‖(S.tikhonovNormalEquiv hε).symm (S.adjoint (((S.comp S.adjoint) ^ α) u))‖ ≤
        M * ε ^ min (α - 1 / 2) 0 := by
  intro M
  refine ⟨le_trans (norm_nonneg u) (le_max_left _ _), fun ε hε ↦ ?_⟩
  by_cases hhalf : α ≤ 1 / 2
  · rw [min_eq_left (by linarith)]
    refine (norm_tikhonovOp_rpow_le_of_le_half S hα hhalf hε u).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hε.le _)
  · push Not at hhalf
    rw [min_eq_right (by linarith), Real.rpow_zero, mul_one]
    exact (norm_tikhonovOp_rpow_le_of_half_le S hhalf.le hε u).trans (le_max_right _ _)

/-- **Refined Stochastic Error Rate under Covariate-Shift Source Condition (`Chapter1.tex` L981)**:
Under `gL2 = (S S^*)^α u` (`0 ≤ α`) and bounded `0 < ε_k ≤ E_max`, the stochastic error satisfies
`O_p(n_k^{-1/2} ε_k^{\min(-1 + α, -1/2)})`. -/
theorem stochastic_error_rate_source_condition
    {Ω_pop 𝒳 : Type*} [MeasurableSpace Ω_pop] [StandardBorelSpace Ω_pop] [MeasurableSpace 𝒳]
    {P_pop : Measure Ω_pop} [IsProbabilityMeasure P_pop]
    {Z_pop : Ω_pop → Bool} {T_pop C_pop : Ω_pop → ℝ} {X_pop : Ω_pop → 𝒳}
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {n m : ℕ → ℕ}
    {T_s C_s : ∀ k, Fin (n k) → Ω k → ℝ} {X_s : ∀ k, Fin (n k) → Ω k → 𝒳}
    {X1_s : ∀ k, Fin (m k) → Ω k → 𝒳} {τ : ℝ}
    (hSetup : CausalSurvivalSampleSetup P_pop Z_pop T_pop C_pop X_pop P n m T_s C_s X_s X1_s τ)
    (G H : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ G 𝒳 ℝ] [RKHS ℝ H ℝ ℝ]
    (hG_meas : AEStronglyMeasurable (fun x : 𝒳 ↦ RKHS.kerFun G x 1)
      ((armMeasure P_pop Z_pop false).map X_pop))
    (hH_meas : AEStronglyMeasurable (fun t : ℝ ↦ RKHS.kerFun H t 1)
      ((armMeasure P_pop Z_pop false).map T_pop))
    {Ck Cl : ℝ} (hCk : (∀ x : 𝒳, RKHS.kernel G x x 1 ≤ Ck) ∧ 0 ≤ Ck)
    (hCl : (∀ t : ℝ, RKHS.kernel H t t 1 ≤ Cl) ∧ 0 ≤ Cl)
    {α : ℝ} (hα : 0 ≤ α)
    (hSource_α :
      let S := rkhsToL2 G ((armMeasure P_pop Z_pop false).map X_pop) hG_meas hCk
      ∃ u : Lp ℝ 2 ((armMeasure P_pop Z_pop false).map X_pop),
        hSetup.rnDeriv_L2.toLp _ = ((S.comp S.adjoint) ^ α) u)
    {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) (hε_bdd : ∃ E_max : ℝ, ∀ k, ε k ≤ E_max) :
    let P0 := armMeasure P_pop Z_pop false
    let μX0 := P0.map X_pop
    let μX1 := (armMeasure P_pop Z_pop true).map X_pop
    let μTX0 := P0.map (fun ω ↦ (X_pop ω, T_pop ω))
    let hint := integrable_kerFun_sq_of_diag_le G μX0 hG_meas hCk
    IsBigOInProbability P
      (fun k ω ↦
        let tStar := fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω
        let δ := fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω
        ‖empiricalCausalSurvivalEmbedding G H (fun i ↦ X_s k i ω) tStar δ
            (fun j ↦ X1_s k j ω) (hε k) -
          covOp G H μTX0 ((covOpResolventEquiv G μX0 hG_meas hint (hε k)).symm
            (rkhsMeanEmbedding G μX1))‖)
      (fun k ↦ (n k : ℝ) ^ (-1 / 2 : ℝ) * (ε k) ^ min (-1 + α) (-1 / 2)) := by
  intro P0 μX0 μX1 μTX0 hint
  obtain ⟨E_max, hE⟩ := hε_bdd
  obtain ⟨u, hu⟩ := hSource_α
  have : IsProbabilityMeasure (armMeasure P_pop Z_pop true) :=
    isProbabilityMeasure_armMeasure hSetup.hZ1
  have : IsProbabilityMeasure μX1 :=
    (Measure.isProbabilityMeasure_map_iff hSetup.ctrl.hX_meas.aemeasurable).mpr inferInstance
  let S := rkhsToL2 G μX0 hG_meas hCk
  obtain ⟨hM_nn, hM_spec⟩ := norm_tikhonovOp_rpow_all_pos S hα u
  let M_R : ℝ := max ‖u‖ (‖S.comp S.adjoint‖ ^ (α - 1 / 2) * ‖u‖)
  have hRpop_le : ∀ k,
      ‖(covOpResolventEquiv G μX0 hG_meas hint (hε k)).symm (rkhsMeanEmbedding G μX1)‖ ≤
        M_R * (ε k) ^ min (α - 1 / 2) 0 := fun k ↦ by
    rw [covOpResolventEquiv_eq_tikhonovNormalEquiv G μX0 hG_meas hCk hint (hε k),
      rkhsMeanEmbedding_eq_adjoint_rnDeriv G μX0 hG_meas hCk hSetup.ac_X1_X0 hSetup.rnDeriv_L2,
      hu]
    exact hM_spec (ε k) (hε k)
  have hW_bo := (isBigOInProbability_ipcwWeightMean_sub_one hSetup.ctrl).2.2
  have hconst1 : IsBigOInProbability P (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ 1) :=
    isBigOInProbability_of_le_const (C := 1) fun _ _ ↦ by simp
  have hW1_bo := hW_bo.add hconst1
  have hBaker_bo : IsBigOInProbability P
      (fun k ω ↦
        let tStar := fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω
        let δ := fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω
        let W := ipcwSampleWeights tStar δ
        Real.sqrt Cl * (((n k : ℝ)⁻¹ * ∑ i : Fin (n k), W i) + 1) * (2 * Real.sqrt (ε k))⁻¹)
      (fun k ↦ (ε k) ^ (-1 / 2 : ℝ)) := by
    have hdet : IsBigOInProbability P
        (fun k _ ↦ Real.sqrt Cl * (2 * Real.sqrt (ε k))⁻¹)
        (fun k ↦ (ε k) ^ (-1 / 2 : ℝ)) :=
      isBigOInProbability_of_le_const (C := Real.sqrt Cl / 2) fun k _ ↦ by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (Real.rpow_nonneg (hε k).le _),
          ← inv_sqrt_eq_rpow' (hε k)]
        have hpos : 0 < Real.sqrt (ε k) := Real.sqrt_pos.mpr (hε k)
        exact le_of_eq (by field_simp [hpos.ne'])
    refine isBigOInProbability_of_ae_le ((hW1_bo.mul hdet).mono (C := 1) fun k ↦ by simp)
      fun k ↦ .of_forall fun ω ↦ ?_
    exact le_of_eq (congr_arg abs (by dsimp only; ring))
  have hμ1_bo := isBigOInProbability_empMeanEmbedding_sub_of_ge μX1 G
    (hG_meas.mono_ac hSetup.ac_X1_X0) hCk hSetup.ctrl.hn hSetup.hm hSetup.hm_ge
    hSetup.indep_X1 hSetup.law_X1
  have hTX_bo := (isBigOInProbability_empCovOpTX_sub_covOp hSetup.ctrl G H
    hG_meas hH_meas hCk hCl).2
  have hXX_bo := (isBigOInProbability_empCovOpXX_sub_covOpSelf hSetup.ctrl G hG_meas hCk).2
  let p_exp : ℝ := min (-1 + α) (-1 / 2)
  let r_src : ℕ → ℝ := fun k ↦ (n k : ℝ) ^ (-1 / 2 : ℝ) * (ε k) ^ p_exp
  have hp_add : (-1 / 2 : ℝ) + min (α - 1 / 2) 0 = p_exp := by
    dsimp [p_exp]
    rcases le_total α (1 / 2) with h | h
    · rw [min_eq_left (by linarith), min_eq_left (by linarith)]; ring
    · rw [min_eq_right (by linarith), min_eq_right (by linarith)]; ring
  have hA_bo : IsBigOInProbability P
      (fun k ω ↦
        let tStar := fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω
        let δ := fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω
        let W := ipcwSampleWeights tStar δ
        (Real.sqrt Cl * (((n k : ℝ)⁻¹ * ∑ i : Fin (n k), W i) + 1) * (2 * Real.sqrt (ε k))⁻¹) *
          ‖empMeanEmbedding G (fun j ↦ X1_s k j ω) - rkhsMeanEmbedding G μX1‖)
      r_src :=
    (hBaker_bo.mul hμ1_bo).mono (C := (max E_max 1) ^ ((-1 / 2 : ℝ) - p_exp)) fun k ↦ by
      have hle_e := rpow_le_const_mul_rpow_of_le (hε k) (hE k)
        (min_le_right (-1 + α) (-1 / 2))
      dsimp only [r_src]
      rw [nat_rpow_neg_half',
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hε k).le _) (by positivity)),
        abs_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (hε k).le _))]
      exact (mul_le_mul_of_nonneg_right hle_e (by positivity)).trans_eq (by ring)
  have hB_bo : IsBigOInProbability P
      (fun k ω ↦
        let tStar := fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω
        let δ := fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω
        let W := ipcwSampleWeights tStar δ
        ‖empCovOpTX G H (fun i ↦ X_s k i ω) tStar W - covOp G H μTX0‖ *
          (M_R * (ε k) ^ min (α - 1 / 2) 0))
      r_src := by
    have hdet : IsBigOInProbability P
        (fun k _ ↦ M_R * (ε k) ^ min (α - 1 / 2) 0)
        (fun k ↦ (ε k) ^ min (α - 1 / 2) 0) :=
      isBigOInProbability_of_le_const (C := M_R) fun k _ ↦ by
        rw [abs_of_nonneg (mul_nonneg hM_nn (Real.rpow_nonneg (hε k).le _)),
          abs_of_nonneg (Real.rpow_nonneg (hε k).le _)]
    refine (hTX_bo.mul hdet).mono (C := (max E_max 1) ^ (min (α - 1 / 2) 0 - p_exp)) fun k ↦ ?_
    have hle_e := rpow_le_const_mul_rpow_of_le (hε k) (hE k)
      (by linarith [hp_add] : p_exp ≤ min (α - 1 / 2) 0)
    dsimp only [r_src]
    rw [nat_rpow_neg_half',
      abs_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (hε k).le _)),
      abs_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (hε k).le _))]
    exact (mul_le_mul_of_nonneg_left hle_e (by positivity)).trans_eq (by ring)
  have hC_bo : IsBigOInProbability P
      (fun k ω ↦
        let tStar := fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω
        let δ := fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω
        let W := ipcwSampleWeights tStar δ
        (Real.sqrt Cl * (((n k : ℝ)⁻¹ * ∑ i : Fin (n k), W i) + 1) * (2 * Real.sqrt (ε k))⁻¹) *
          ‖empCovOpXX G (fun i ↦ X_s k i ω) W - covOpSelf G μX0‖ *
          (M_R * (ε k) ^ min (α - 1 / 2) 0))
      r_src := by
    have hdet : IsBigOInProbability P
        (fun k _ ↦ M_R * (ε k) ^ min (α - 1 / 2) 0)
        (fun k ↦ (ε k) ^ min (α - 1 / 2) 0) :=
      isBigOInProbability_of_le_const (C := M_R) fun k _ ↦ by
        rw [abs_of_nonneg (mul_nonneg hM_nn (Real.rpow_nonneg (hε k).le _)),
          abs_of_nonneg (Real.rpow_nonneg (hε k).le _)]
    refine ((hBaker_bo.mul hXX_bo).mul hdet).mono (C := 1) fun k ↦ ?_
    have hprod_e : (ε k) ^ (-1 / 2 : ℝ) * (ε k) ^ min (α - 1 / 2) 0 = (ε k) ^ p_exp := by
      rw [← Real.rpow_add (hε k), hp_add]
    dsimp only [r_src]
    rw [one_mul, nat_rpow_neg_half', mul_right_comm ((ε k) ^ (-1 / 2 : ℝ)), hprod_e,
      mul_comm ((ε k) ^ p_exp)]
  refine isBigOInProbability_of_ae_le ((hA_bo.add hB_bo).add hC_bo) fun k ↦ .of_forall fun ω ↦ ?_
  let tStar := fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω
  let δ := fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω
  let W := ipcwSampleWeights tStar δ
  have hW : ∀ i, 0 ≤ W i := ipcwSampleWeights_nonneg tStar δ
  have hsum_nn : 0 ≤ (n k : ℝ)⁻¹ * ∑ i : Fin (n k), W i :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ ↦ hW i)
  have hBaker_pt :
      ‖(empCovOpTX G H (fun i ↦ X_s k i ω) tStar W).comp
          (empCovResolventEquiv G (fun i ↦ X_s k i ω) W hW (hε k)).symm.toContinuousLinearMap‖ ≤
        Real.sqrt Cl * (((n k : ℝ)⁻¹ * ∑ i : Fin (n k), W i) + 1) * (2 * Real.sqrt (ε k))⁻¹ :=
    (norm_empCovOpTX_comp_resolvent_le G H (fun i ↦ X_s k i ω) tStar hW (hε k)
      ⟨fun i ↦ hCl.1 (tStar i), hCl.2⟩).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sqrt_le_add_one' hsum_nn) (Real.sqrt_nonneg Cl))
        (by positivity))
  have hdecomp := stochasticError_decomposition_le G H (fun i ↦ X_s k i ω) tStar hW
    μTX0 μX0 hG_meas hint (hε k) (empMeanEmbedding G (fun j ↦ X1_s k j ω))
    (rkhsMeanEmbedding G μX1)
  rw [abs_of_nonneg (norm_nonneg _), empiricalCausalSurvivalEmbedding_def]
  refine (hdecomp.trans ?_).trans (le_abs_self _)
  rw [norm_sub_rev (covOpSelf G μX0)]
  refine add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right hBaker_pt (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (hRpop_le k) (norm_nonneg _))) ?_
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right hBaker_pt (norm_nonneg _))
    (hRpop_le k) (norm_nonneg _) (by positivity)

/-- **Corollary 2 (`\label{final_rate}`, `Chapter1.tex` L721--730, L979--982)**:
Final convergence rate of the causal survival embedding estimator: under Assumptions `(i)`--`(vi)`
and `[cme]` source conditions `(α, β)` with `0 ≤ α`, `0 ≤ β`, `α + β ≤ 1`, for any constant
`c > 0` and regularization schedule `ε_k = c * n_k^{-1 / (1 + β + max(1 - α, α))}`,
`‖μ̂_{T⟨0|1⟩} - μ_{T⟨0|1⟩}‖_H = O_p(n_k^{-(α + β) / (2 * (1 + β + max(1 - α, α)))})`. -/
theorem corollary2_convergence_rate
    {Ω_pop 𝒳 : Type*} [MeasurableSpace Ω_pop] [StandardBorelSpace Ω_pop] [MeasurableSpace 𝒳]
    {P_pop : Measure Ω_pop} [IsProbabilityMeasure P_pop]
    {Z_pop : Ω_pop → Bool} {T_pop C_pop : Ω_pop → ℝ} {X_pop : Ω_pop → 𝒳}
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {n m : ℕ → ℕ}
    {T_s C_s : ∀ k, Fin (n k) → Ω k → ℝ} {X_s : ∀ k, Fin (n k) → Ω k → 𝒳}
    {X1_s : ∀ k, Fin (m k) → Ω k → 𝒳} {τ : ℝ}
    (hSetup : CausalSurvivalSampleSetup P_pop Z_pop T_pop C_pop X_pop P n m T_s C_s X_s X1_s τ)
    (G H : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ G 𝒳 ℝ] [RKHS ℝ H ℝ ℝ]
    (hG_meas : AEStronglyMeasurable (fun x : 𝒳 ↦ RKHS.kerFun G x 1)
      ((armMeasure P_pop Z_pop false).map X_pop))
    (hH_meas : AEStronglyMeasurable (fun t : ℝ ↦ RKHS.kerFun H t 1)
      ((armMeasure P_pop Z_pop false).map T_pop))
    {Ck Cl : ℝ} (hCk : (∀ x : 𝒳, RKHS.kernel G x x 1 ≤ Ck) ∧ 0 ≤ Ck)
    (hCl : (∀ t : ℝ, RKHS.kernel H t t 1 ≤ Cl) ∧ 0 ≤ Cl)
    {α β c : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β ≤ 1) (hc : 0 < c)
    (hSource_α :
      let S := rkhsToL2 G ((armMeasure P_pop Z_pop false).map X_pop) hG_meas hCk
      ∃ u : Lp ℝ 2 ((armMeasure P_pop Z_pop false).map X_pop),
        hSetup.rnDeriv_L2.toLp _ = ((S.comp S.adjoint) ^ α) u)
    (hSource_β :
      let μX0 := (armMeasure P_pop Z_pop false).map X_pop
      let S := rkhsToL2 G μX0 hG_meas hCk
      let hmH := (condMeanEmbedding_measurable_and_disintegration
        hSetup.ctrl.hZ0 hSetup.ctrl.hX_meas hSetup.ctrl.hT_meas G H hG_meas hH_meas hCk hCl).1
      let R := condExpToL2 H μX0 (condMeanEmbedding H P_pop Z_pop T_pop X_pop false) hmH
        ⟨fun x ↦ norm_condMeanEmbedding_le_of_diag_le H P_pop Z_pop T_pop X_pop false x hCl, hCl.2⟩
      ∃ M_op : Lp ℝ 2 μX0 →L[ℝ] H, R.adjoint = M_op.comp ((S.comp S.adjoint) ^ (β / 2))) :
    let d : ℝ := 1 + β + max (1 - α) α
    let ε : ℕ → ℝ := fun k ↦ c * (n k : ℝ) ^ (-(1 / d))
    have hε : ∀ k, 0 < ε k := fun k ↦
      mul_pos hc (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hSetup.ctrl.hn k)) _)
    IsBigOInProbability P
      (fun k ω ↦
        ‖empiricalCausalSurvivalEmbedding G H (fun i ↦ X_s k i ω)
            (fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω)
            (fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω)
            (fun j ↦ X1_s k j ω) (hε k) -
          counterfactualMeanEmbedding H P_pop Z_pop T_pop X_pop false true‖)
      (fun k ↦ (n k : ℝ) ^ (-(α + β) / (2 * d))) := by
  intro d ε hε
  have hmax : (1 / 2 : ℝ) ≤ max (1 - α) α := by
    rcases le_total α (1 / 2) with h | h <;>
      [exact le_trans (by linarith) (le_max_left _ _); exact le_trans h (le_max_right _ _)]
  have hd : 0 < d := by dsimp [d]; linarith
  have hε_le_c : ∀ k, ε k ≤ c := fun k ↦ by
    have hn1 : (1 : ℝ) ≤ n k := Nat.one_le_cast.mpr (hSetup.ctrl.hn k)
    have hr_le : (n k : ℝ) ^ (-(1 / d)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn1 (neg_nonpos.mpr (div_nonneg zero_le_one hd.le))
    exact (mul_le_mul_of_nonneg_left hr_le hc.le).trans_eq (mul_one c)
  obtain ⟨C₁, C₂, hC₁, hC₂, _, _⟩ := corollary2_rate_balance (α := α) hβ hc (hSetup.ctrl.hn 0)
  have hbal : ∀ k,
      (n k : ℝ) ^ (-1 / 2 : ℝ) * (ε k) ^ min (-1 + α) (-1 / 2) ≤
        c ^ min (-1 + α) (-1 / 2) * (n k : ℝ) ^ (-(α + β) / (2 * d)) ∧
      (ε k) ^ ((α + β) / 2) ≤ c ^ ((α + β) / 2) * (n k : ℝ) ^ (-(α + β) / (2 * d)) := fun k ↦ by
    have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (hSetup.ctrl.hn k)
    refine ⟨le_of_eq ?_, le_of_eq ?_⟩
    · have hexp : (-1 / 2 : ℝ) + -(1 / d) * min (-1 + α) (-1 / 2) = -(α + β) / (2 * d) := by
        rcases le_total α (1 / 2) with h | h
        · have hd_eq : d = 1 + β + (1 - α) := by dsimp [d]; rw [max_eq_left (by linarith)]
          have hnz : 1 + β + (1 - α) ≠ 0 := by linarith
          rw [min_eq_left (by linarith), hd_eq]; field_simp [hd.ne', hnz]; ring
        · have hd_eq : d = 1 + β + α := by dsimp [d]; rw [max_eq_right (by linarith)]
          have hnz : 1 + β + α ≠ 0 := by linarith
          rw [min_eq_right (by linarith), hd_eq]; field_simp [hd.ne', hnz]; ring
      dsimp [ε]
      rw [Real.mul_rpow hc.le (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le,
        mul_left_comm, ← Real.rpow_add hn_pos, hexp]
    · have hexp : -(1 / d) * ((α + β) / 2) = -(α + β) / (2 * d) := by field_simp [hd.ne']
      dsimp [ε]
      rw [Real.mul_rpow hc.le (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le, hexp]
  have _ := C₁; have _ := C₂; have _ := hC₁; have _ := hC₂
  let P0 := armMeasure P_pop Z_pop false
  let μX0 := P0.map X_pop
  let μX1 := (armMeasure P_pop Z_pop true).map X_pop
  let μTX0 := P0.map (fun ω ↦ (X_pop ω, T_pop ω))
  let hint := integrable_kerFun_sq_of_diag_le G μX0 hG_meas hCk
  have hstoch_final : IsBigOInProbability P
      (fun k ω ↦
        ‖empiricalCausalSurvivalEmbedding G H (fun i ↦ X_s k i ω)
            (fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω)
            (fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω)
            (fun j ↦ X1_s k j ω) (hε k) -
          covOp G H μTX0 ((covOpResolventEquiv G μX0 hG_meas hint (hε k)).symm
            (rkhsMeanEmbedding G μX1))‖)
      (fun k ↦ (n k : ℝ) ^ (-(α + β) / (2 * d))) :=
    (stochastic_error_rate_source_condition hSetup G H hG_meas hH_meas hCk hCl hα hSource_α hε
      ⟨c, hε_le_c⟩).mono (C := c ^ min (-1 + α) (-1 / 2)) fun k ↦ by
      have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (hSetup.ctrl.hn k)
      rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hn_pos.le _)
          (Real.rpow_nonneg (hε k).le _)),
        abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
      exact (hbal k).1
  obtain ⟨hmH, hdis⟩ := condMeanEmbedding_measurable_and_disintegration
    hSetup.ctrl.hZ0 hSetup.ctrl.hX_meas hSetup.ctrl.hT_meas G H hG_meas hH_meas hCk hCl
  let S := rkhsToL2 G μX0 hG_meas hCk
  let R := condExpToL2 H μX0 (condMeanEmbedding H P_pop Z_pop T_pop X_pop false) hmH
    ⟨fun x ↦ norm_condMeanEmbedding_le_of_diag_le H P_pop Z_pop T_pop X_pop false x hCl, hCl.2⟩
  obtain ⟨u, hu⟩ := hSource_α
  obtain ⟨M_op, hM_op⟩ := hSource_β
  have hfst_map : μTX0.map Prod.fst = (armMeasure P_pop Z_pop false).map X_pop := by
    rw [Measure.map_map measurable_fst (hSetup.ctrl.hX_meas.prodMk hSetup.ctrl.hT_meas)]; rfl
  have hsnd_map : μTX0.map Prod.snd = (armMeasure P_pop Z_pop false).map T_pop := by
    rw [Measure.map_map measurable_snd (hSetup.ctrl.hX_meas.prodMk hSetup.ctrl.hT_meas)]; rfl
  have hGj : AEStronglyMeasurable (fun xt : 𝒳 × ℝ ↦ RKHS.kerFun G xt.1 1) μTX0 :=
    (hfst_map ▸ hG_meas).comp_measurable measurable_fst
  have hHj : AEStronglyMeasurable (fun xt : 𝒳 × ℝ ↦ RKHS.kerFun H xt.2 1) μTX0 :=
    (hsnd_map ▸ hH_meas).comp_measurable measurable_snd
  have hintj : Integrable (fun xt : 𝒳 × ℝ ↦ ‖RKHS.kerFun H xt.2 1‖ * ‖RKHS.kerFun G xt.1 1‖)
      μTX0 :=
    Integrable.of_bound (hHj.norm.mul hGj.norm) (Real.sqrt Cl * Real.sqrt Ck)
      (.of_forall fun xt ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul (by rw [norm_kerFun_one H xt.2]; exact Real.sqrt_le_sqrt (hCl.1 xt.2))
          (by rw [norm_kerFun_one G xt.1]; exact Real.sqrt_le_sqrt (hCk.1 xt.1))
          (norm_nonneg _) (Real.sqrt_nonneg _))
  let C_app : ℝ := ‖M_op‖ * ‖u‖ * (max c 1) ^ ((α + β / 2) - (α + β) / 2) * c ^ ((α + β) / 2)
  have happrox_bo : IsBigOInProbability P
      (fun k _ ↦
        ‖covOp G H μTX0 ((covOpResolventEquiv G μX0 hG_meas hint (hε k)).symm
            (rkhsMeanEmbedding G μX1)) -
          counterfactualMeanEmbedding H P_pop Z_pop T_pop X_pop false true‖)
      (fun k ↦ (n k : ℝ) ^ (-(α + β) / (2 * d))) :=
    isBigOInProbability_of_le_const (C := C_app) fun k _ ↦ by
      have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (hSetup.ctrl.hn k)
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Real.rpow_nonneg hn_pos.le _),
        covOpResolventEquiv_eq_tikhonovNormalEquiv G μX0 hG_meas hCk hint (hε k),
        rkhsMeanEmbedding_eq_adjoint_rnDeriv G μX0 hG_meas hCk hSetup.ac_X1_X0 hSetup.rnDeriv_L2,
        ← adjoint_condExpToL2_comp_rkhsToL2_eq_covOp H μX0 G hG_meas hCk
          (condMeanEmbedding H P_pop Z_pop T_pop X_pop false) hmH
          ⟨fun x ↦ norm_condMeanEmbedding_le_of_diag_le H P_pop Z_pop T_pop X_pop false x hCl,
            hCl.2⟩ μTX0 hGj hHj hintj hdis,
        ← adjoint_condExpToL2_condMeanEmbedding_eq H P_pop Z_pop T_pop X_pop hmH hCl
          hSetup.ac_X1_X0 hSetup.rnDeriv_L2, hu]
      have h1 := norm_approxError_rpow_le S R M_op hα (by positivity) (by linarith) (hε k) u hM_op
      have h2 := rpow_le_const_mul_rpow_of_le (hε k) (hε_le_c k)
        (by linarith : (α + β) / 2 ≤ α + β / 2)
      calc ‖(R.adjoint.comp S) ((S.tikhonovNormalEquiv (hε k)).symm
              (S.adjoint (((S.comp S.adjoint) ^ α) u))) -
            R.adjoint (((S.comp S.adjoint) ^ α) u)‖
          ≤ ‖M_op‖ * ‖u‖ * (ε k) ^ (α + β / 2) := h1
        _ ≤ ‖M_op‖ * ‖u‖ * ((max c 1) ^ ((α + β / 2) - (α + β) / 2) * (ε k) ^ ((α + β) / 2)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ C_app * (n k : ℝ) ^ (-(α + β) / (2 * d)) := by
            dsimp [C_app]
            have h3 := (hbal k).2
            calc ‖M_op‖ * ‖u‖ * ((max c 1) ^ ((α + β / 2) - (α + β) / 2) * (ε k) ^ ((α + β) / 2))
                = (‖M_op‖ * ‖u‖ * (max c 1) ^ ((α + β / 2) - (α + β) / 2)) *
                    (ε k) ^ ((α + β) / 2) := by ring
              _ ≤ (‖M_op‖ * ‖u‖ * (max c 1) ^ ((α + β / 2) - (α + β) / 2)) *
                    (c ^ ((α + β) / 2) * (n k : ℝ) ^ (-(α + β) / (2 * d))) :=
                  mul_le_mul_of_nonneg_left h3 (by positivity)
              _ = _ := by ring
  refine isBigOInProbability_of_ae_le (hstoch_final.add happrox_bo) fun k ↦ .of_forall fun ω ↦ ?_
  let tStar := fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω
  let δ := fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω
  let μhat := empiricalCausalSurvivalEmbedding G H (fun i ↦ X_s k i ω) tStar δ
    (fun j ↦ X1_s k j ω) (hε k)
  let μreg := covOp G H μTX0 ((covOpResolventEquiv G μX0 hG_meas hint (hε k)).symm
    (rkhsMeanEmbedding G μX1))
  let μcf := counterfactualMeanEmbedding H P_pop Z_pop T_pop X_pop false true
  rw [abs_of_nonneg (norm_nonneg _)]
  have htri : ‖μhat - μcf‖ ≤ ‖μhat - μreg‖ + ‖μreg - μcf‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (μhat - μreg) (μreg - μcf)
  exact htri.trans (le_abs_self _)

/-- **Corollary 2 with Potential-Outcome Identification**:
Under conditional exogeneity `Tpot false ⟂ᵢ[X_pop; P_pop] Z_pop`, `empiricalCausalSurvivalEmbedding`
converges to the counterfactual potential-outcome survival embedding
`rkhsMeanEmbedding H ((armMeasure P_pop Z_pop true).map (Tpot false))` at rate
`O_p(n_k^{-(α + β) / (2 * (1 + β + max(1 - α, α)))})`. -/
theorem corollary2_convergence_rate_potentialOutcome
    {Ω_pop 𝒳 : Type*} [MeasurableSpace Ω_pop] [StandardBorelSpace Ω_pop] [MeasurableSpace 𝒳]
    {P_pop : Measure Ω_pop} [IsProbabilityMeasure P_pop]
    {Z_pop : Ω_pop → Bool} (hZ : Measurable Z_pop) {Tpot : Bool → Ω_pop → ℝ}
    (hT0 : Measurable (Tpot false)) {C_pop : Ω_pop → ℝ} {X_pop : Ω_pop → 𝒳}
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {n m : ℕ → ℕ}
    {T_s C_s : ∀ k, Fin (n k) → Ω k → ℝ} {X_s : ∀ k, Fin (n k) → Ω k → 𝒳}
    {X1_s : ∀ k, Fin (m k) → Ω k → 𝒳} {τ : ℝ}
    (hSetup : CausalSurvivalSampleSetup P_pop Z_pop (realizedTime Z_pop Tpot) C_pop X_pop P n m
      T_s C_s X_s X1_s τ)
    (hExog : Tpot false ⟂ᵢ[X_pop, hSetup.ctrl.hX_meas; P_pop] Z_pop)
    (G H : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ G 𝒳 ℝ] [RKHS ℝ H ℝ ℝ]
    (hG_meas : AEStronglyMeasurable (fun x : 𝒳 ↦ RKHS.kerFun G x 1)
      ((armMeasure P_pop Z_pop false).map X_pop))
    (hH_meas : AEStronglyMeasurable (fun t : ℝ ↦ RKHS.kerFun H t 1)
      ((armMeasure P_pop Z_pop false).map (realizedTime Z_pop Tpot)))
    {Ck Cl : ℝ} (hCk : (∀ x : 𝒳, RKHS.kernel G x x 1 ≤ Ck) ∧ 0 ≤ Ck)
    (hCl : (∀ t : ℝ, RKHS.kernel H t t 1 ≤ Cl) ∧ 0 ≤ Cl)
    {α β c : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β ≤ 1) (hc : 0 < c)
    (hSource_α :
      let S := rkhsToL2 G ((armMeasure P_pop Z_pop false).map X_pop) hG_meas hCk
      ∃ u : Lp ℝ 2 ((armMeasure P_pop Z_pop false).map X_pop),
        hSetup.rnDeriv_L2.toLp _ = ((S.comp S.adjoint) ^ α) u)
    (hSource_β :
      let μX0 := (armMeasure P_pop Z_pop false).map X_pop
      let S := rkhsToL2 G μX0 hG_meas hCk
      let hmH := (condMeanEmbedding_measurable_and_disintegration
        hSetup.ctrl.hZ0 hSetup.ctrl.hX_meas hSetup.ctrl.hT_meas G H hG_meas hH_meas hCk hCl).1
      let R := condExpToL2 H μX0 (condMeanEmbedding H P_pop Z_pop
        (realizedTime Z_pop Tpot) X_pop false) hmH
        ⟨fun x ↦ norm_condMeanEmbedding_le_of_diag_le H P_pop Z_pop
          (realizedTime Z_pop Tpot) X_pop false x hCl, hCl.2⟩
      ∃ M_op : Lp ℝ 2 μX0 →L[ℝ] H, R.adjoint = M_op.comp ((S.comp S.adjoint) ^ (β / 2))) :
    let d : ℝ := 1 + β + max (1 - α) α
    let ε : ℕ → ℝ := fun k ↦ c * (n k : ℝ) ^ (-(1 / d))
    have hε : ∀ k, 0 < ε k := fun k ↦
      mul_pos hc (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hSetup.ctrl.hn k)) _)
    IsBigOInProbability P
      (fun k ω ↦
        ‖empiricalCausalSurvivalEmbedding G H (fun i ↦ X_s k i ω)
            (fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω)
            (fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω)
            (fun j ↦ X1_s k j ω) (hε k) -
          rkhsMeanEmbedding H ((armMeasure P_pop Z_pop true).map (Tpot false))‖)
      (fun k ↦ (n k : ℝ) ^ (-(α + β) / (2 * d))) := by
  intro d ε hε
  have hac_cf := counterfactualMeasure_absolutelyContinuous hSetup.ctrl.hZ0 hSetup.ctrl.hX_meas
    hSetup.ctrl.hT_meas hSetup.ac_X1_X0
  have hmeas_cross := counterfactualMeasure_cross (P := P_pop) hZ Tpot hSetup.ctrl.hX_meas hT0
    hExog hSetup.ac_X1_X0
  have hH_T01 : AEStronglyMeasurable (fun t : ℝ ↦ RKHS.kerFun H t 1)
      ((armMeasure P_pop Z_pop true).map (Tpot false)) :=
    hH_meas.mono_ac (hmeas_cross ▸ hac_cf)
  have hint_T01 : Integrable (fun t : ℝ ↦ RKHS.kerFun H t 1)
      ((armMeasure P_pop Z_pop true).map (Tpot false)) :=
    Integrable.of_bound hH_T01 (Real.sqrt Cl) (.of_forall fun t ↦ by
      rw [norm_kerFun_one H t]; exact Real.sqrt_le_sqrt (hCl.1 t))
  rw [← counterfactualMeanEmbedding_cross H hZ Tpot hSetup.ctrl.hX_meas hT0 hExog hSetup.ac_X1_X0
    hint_T01]
  exact corollary2_convergence_rate hSetup G H hG_meas hH_meas hCk hCl hα hβ hαβ hc
    hSource_α hSource_β

end Corollary2ConvergenceRate

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

section JointWitness

private lemma bvFeat_ext {x y : BVFeatRKHS} (h : x.val = y.val) : x = y := by
  cases x; cases y; exact congrArg BVFeatRKHS.mk h

private lemma cfc_rpow_eq_smul_of_mul_self {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K] {B : K →L[ℝ] K} (hB : (0 : K →L[ℝ] K) ≤ B)
    {lam0 : ℝ} (hlam : 0 < lam0) (hsq : B * B = lam0 • B) {s : ℝ} (hs : 0 < s) :
    B ^ s = (lam0 ^ (s - 1)) • B := by
  have hspec : ∀ x ∈ spectrum ℝ B, x = 0 ∨ x = lam0 := fun x hx ↦ by
    by_contra! hne
    rcases hne with ⟨hx0, hxlam⟩
    have hsub_ne : x - lam0 ≠ 0 := sub_ne_zero.mpr hxlam
    let A : K →L[ℝ] K := algebraMap ℝ (K →L[ℝ] K) x - B
    let A_inv : K →L[ℝ] K :=
      x⁻¹ • (1 : K →L[ℝ] K) + (x * (x - lam0))⁻¹ • B
    have h1 : A * A_inv = 1 := by
      dsimp [A, A_inv]
      rw [Algebra.algebraMap_eq_smul_one, sub_mul, mul_add, mul_add, smul_mul_smul_comm,
        smul_mul_smul_comm, mul_smul_comm, mul_smul_comm, one_mul, one_mul, mul_one, hsq,
        smul_smul, sub_eq_add_neg, neg_add_rev, add_assoc]
      have hcoef : x * (x * (x - lam0))⁻¹ + (-((x * (x - lam0))⁻¹ * lam0) + -(x⁻¹)) = 0 := by
        field_simp [hx0, hsub_ne]; ring
      rw [← neg_smul, ← neg_smul, ← add_smul, ← add_smul, hcoef, zero_smul, add_zero,
        mul_inv_cancel₀ hx0, one_smul]
    have h2 : A_inv * A = 1 := by
      dsimp [A, A_inv]
      rw [Algebra.algebraMap_eq_smul_one, mul_sub, add_mul, add_mul, smul_mul_smul_comm,
        smul_mul_smul_comm, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul, mul_one, hsq,
        smul_smul, sub_eq_add_neg, neg_add_rev, add_assoc]
      have hcoef : (x * (x - lam0))⁻¹ * x + (-((x * (x - lam0))⁻¹ * lam0) + -(x⁻¹)) = 0 := by
        field_simp [hx0, hsub_ne]; ring
      rw [← neg_smul, ← neg_smul, ← add_smul, ← add_smul, hcoef, zero_smul, add_zero,
        inv_mul_cancel₀ hx0, one_smul]
    exact hx ⟨⟨A, A_inv, h1, h2⟩, rfl⟩
  have hid : (lam0 ^ (s - 1)) • B = cfc (fun x : ℝ ↦ lam0 ^ (s - 1) * x) B := by
    rw [cfc_const_mul _ _ B, cfc_id' ℝ B]
  rw [CFC.rpow_eq_cfc_real hB, hid]
  refine cfc_congr fun x hx ↦ ?_
  rcases hspec x hx with rfl | hxl
  · rw [Real.zero_rpow hs.ne', mul_zero]
  · rw [hxl]
    calc lam0 ^ s = lam0 ^ ((s - 1) + 1) := by ring_nf
      _ = lam0 ^ (s - 1) * lam0 := by rw [Real.rpow_add hlam, Real.rpow_one]

/-- **Joint Intended-Domain Non-Vacuity Witness for Theorem 3 and Corollary 2**:
Exhibits a concrete Borel population model, i.i.d. two-sample censoring spaces
(`n_k = m_k = k + 1`),
non-degenerate RKHSs (`G = H = BVFeatRKHS`, `k(1, 1) = l(1, 1) = 1`), non-trivial covariate shift
(`μX1 ≠ μX0`), atomless right-censoring (`NullSingletonClass`), conditional exogeneity
(`Tpot false ⟂ᵢ[X_pop; P_pop] Z_pop`), and strictly positive source-condition exponents
`α = 1 / 2`, `β = 1 / 2` (`α + β = 1`), simultaneously inhabiting `CausalSurvivalSampleSetup`,
`theorem3_stochastic_error_rate`, and `corollary2_convergence_rate_potentialOutcome` at polynomial
rate `O_p((k + 1)^{-1/4})`. -/
theorem causal_survival_embeddings_joint_witness :
    ∃ (Ω_pop : Type) (_ : MeasurableSpace Ω_pop) (_ : StandardBorelSpace Ω_pop)
      (P_pop : Measure Ω_pop) (_ : IsProbabilityMeasure P_pop)
      (Z_pop : Ω_pop → Bool) (Tpot : Bool → Ω_pop → ℝ) (C_pop X_pop : Ω_pop → ℝ)
      (Ω : ℕ → Type) (_ : ∀ k, MeasurableSpace (Ω k)) (P : ∀ k, Measure (Ω k))
      (_ : ∀ k, IsProbabilityMeasure (P k)) (n m : ℕ → ℕ)
      (T_s C_s X_s : ∀ k, Fin (n k) → Ω k → ℝ) (X1_s : ∀ k, Fin (m k) → Ω k → ℝ)
      (_ : Measurable Z_pop) (_ : Measurable (Tpot false))
      (hSetup : CausalSurvivalSampleSetup P_pop Z_pop (realizedTime Z_pop Tpot) C_pop X_pop P n m
        T_s C_s X_s X1_s (1 / 2))
      (_ : AEStronglyMeasurable (fun x : ℝ ↦ RKHS.kerFun BVFeatRKHS x 1)
        ((armMeasure P_pop Z_pop false).map X_pop))
      (_ : AEStronglyMeasurable (fun t : ℝ ↦ RKHS.kerFun BVFeatRKHS t 1)
        ((armMeasure P_pop Z_pop false).map (realizedTime Z_pop Tpot)))
      (_ : (∀ x : ℝ, RKHS.kernel BVFeatRKHS x x 1 ≤ 1) ∧ (0 : ℝ) ≤ 1)
      (_ : (∀ t : ℝ, RKHS.kernel BVFeatRKHS t t 1 ≤ 1) ∧ (0 : ℝ) ≤ 1),
      RKHS.kernel BVFeatRKHS 1 1 1 = 1 ∧
      (armMeasure P_pop Z_pop true).map X_pop ≠ (armMeasure P_pop Z_pop false).map X_pop ∧
      (Tpot false ⟂ᵢ[X_pop, hSetup.ctrl.hX_meas; P_pop] Z_pop) ∧
      (let ε : ℕ → ℝ := fun k ↦ (n k : ℝ) ^ (-(1 / (2 : ℝ)))
       have hε : ∀ k, 0 < ε k := fun k ↦
         Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hSetup.ctrl.hn k)) _
       IsBigOInProbability P
         (fun k ω ↦
           ‖empiricalCausalSurvivalEmbedding BVFeatRKHS BVFeatRKHS (fun i ↦ X_s k i ω)
               (fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω)
               (fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω)
               (fun j ↦ X1_s k j ω) (hε k) -
             rkhsMeanEmbedding BVFeatRKHS ((armMeasure P_pop Z_pop true).map (Tpot false))‖)
         (fun k ↦ (n k : ℝ) ^ (-1 / 4 : ℝ))) := by
  let μU : Measure ℝ := ProbabilityTheory.uniformUnitMeasure
  have hprobU : IsProbabilityMeasure μU := ProbabilityTheory.isProbabilityMeasure_uniformUnitMeasure
  have hnullU : NullSingletonClass μU := ⟨fun x ↦ by
    dsimp only [μU]
    rw [ProbabilityTheory.uniformUnitMeasure_def,
      Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton x)⟩
  let μ0_raw : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • μU + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 : ℝ)
  have hprob0_raw : IsProbabilityMeasure μ0_raw :=
    ⟨by dsimp only [μ0_raw]; simp [measure_univ, ENNReal.inv_two_add_inv_two]⟩
  have hclamp_meas : Measurable clampUnit := continuous_clampUnit.measurable
  let μX0 : Measure ℝ := μ0_raw.map clampUnit
  have hprobX0 : IsProbabilityMeasure μX0 :=
    (Measure.isProbabilityMeasure_map_iff hclamp_meas.aemeasurable).mpr inferInstance
  have hclamp_idem : clampUnit ∘ clampUnit = clampUnit := by
    ext x; dsimp only [Function.comp_apply]
    rw [clampUnit_def, min_eq_left (clampUnit_le_one x), max_eq_right (clampUnit_nonneg x)]
  have hX0_one : μX0 {(1 : ℝ)} ≥ (2 : ℝ≥0∞)⁻¹ := by
    dsimp only [μX0]
    rw [Measure.map_apply hclamp_meas (measurableSet_singleton 1)]
    have hmem1 : (1 : ℝ) ∈ clampUnit ⁻¹' {(1 : ℝ)} := by simp [clampUnit_def]
    calc (2 : ℝ≥0∞)⁻¹ = ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 : ℝ)) (clampUnit ⁻¹' {1}) := by
          simp [Measure.dirac_apply' _ (hclamp_meas (measurableSet_singleton 1)), hmem1]
      _ ≤ μ0_raw (clampUnit ⁻¹' {1}) := by
          dsimp only [μ0_raw]; rw [FunLike.coe_add, Pi.add_apply]; exact le_add_self
  let m0 : ℝ := ∫ x, clampUnit x ∂μX0
  have hm0_int : Integrable clampUnit μX0 :=
    Integrable.of_bound continuous_clampUnit.aestronglyMeasurable 1
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (clampUnit_nonneg x)]; exact clampUnit_le_one x)
  have hm0_pos : 0 < m0 := by
    have hge : ∫ x in {(1 : ℝ)}, clampUnit x ∂μX0 ≤ m0 :=
      setIntegral_le_integral hm0_int (.of_forall clampUnit_nonneg)
    rw [integral_singleton, show clampUnit 1 = 1 by simp [clampUnit_def],
      smul_eq_mul, mul_one] at hge
    have h1_pos : 0 < μX0.real {(1 : ℝ)} := by
      rw [measureReal_def, ENNReal.toReal_pos_iff]
      exact ⟨lt_of_lt_of_le (by norm_num) hX0_one, measure_lt_top μX0 _⟩
    exact h1_pos.trans_le hge
  let w_dens : ℝ → ℝ := fun x ↦ m0⁻¹ * clampUnit x
  have hw_nn : ∀ x, 0 ≤ w_dens x := fun x ↦
    mul_nonneg (inv_nonneg.mpr hm0_pos.le) (clampUnit_nonneg x)
  have hw_meas : Measurable w_dens := measurable_const.mul hclamp_meas
  have hw_int1 : ∫ x, w_dens x ∂μX0 = 1 := by
    dsimp [w_dens]; rw [integral_const_mul, show ∫ x, clampUnit x ∂μX0 = m0 from rfl,
      inv_mul_cancel₀ hm0_pos.ne']
  let μX1 : Measure ℝ := μX0.withDensity (fun x ↦ ENNReal.ofReal (w_dens x))
  have hprobX1 : IsProbabilityMeasure μX1 := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hm0_int.const_mul m0⁻¹) (.of_forall hw_nn), hw_int1,
      ENNReal.ofReal_one]⟩
  have hX1_ne_X0 : μX1 ≠ μX0 := by
    intro heq
    have hm0_le1 : m0 ≤ 1 :=
      (integral_mono hm0_int (integrable_const 1) clampUnit_le_one).trans (by simp [probReal_univ])
    let A : Set ℝ := Set.Iic (1 / 2 * m0)
    have hA_meas : MeasurableSet A := measurableSet_Iic
    have hU_pos : 0 < μU A := by
      have hreal : 0 < μU.real A := by
        rw [ProbabilityTheory.uniformUnitMeasure_real_Iic]
        have hlt1 : 1 / 2 * m0 ≤ 1 := by linarith
        rw [min_eq_left hlt1, max_eq_right (by positivity)]
        positivity
      exact (ENNReal.toReal_pos_iff.mp hreal).1
    have hX0_pos : 0 < μX0 A := by
      dsimp only [μX0]
      rw [Measure.map_apply hclamp_meas hA_meas]
      have hsub : A ∩ Set.Icc 0 1 ⊆ clampUnit ⁻¹' A := fun x ⟨hxA, hx0, hx1⟩ ↦ by
        dsimp only [A] at hxA
        change clampUnit x ≤ 1 / 2 * m0
        simpa [clampUnit_def, min_eq_left hx1, max_eq_right hx0] using hxA
      have hU_inter : μU (A ∩ Set.Icc 0 1) = μU A := by
        dsimp only [μU]
        rw [ProbabilityTheory.uniformUnitMeasure_def, Measure.restrict_apply hA_meas,
          Measure.restrict_apply (hA_meas.inter measurableSet_Icc), Set.inter_assoc, Set.inter_self]
      have hle : (2 : ℝ≥0∞)⁻¹ * μU A ≤ μ0_raw (clampUnit ⁻¹' A) := by
        calc (2 : ℝ≥0∞)⁻¹ * μU A = ((2 : ℝ≥0∞)⁻¹ • μU) (A ∩ Set.Icc 0 1) := by simp [hU_inter]
          _ ≤ ((2 : ℝ≥0∞)⁻¹ • μU) (clampUnit ⁻¹' A) := measure_mono hsub
          _ ≤ μ0_raw (clampUnit ⁻¹' A) := by
              dsimp only [μ0_raw]; rw [FunLike.coe_add, Pi.add_apply]; exact le_self_add
      exact lt_of_lt_of_le (ENNReal.mul_pos (by norm_num) hU_pos.ne') hle
    have hX1_le : μX1 A ≤ (2 : ℝ≥0∞)⁻¹ * μX0 A := by
      dsimp only [μX1]
      rw [withDensity_apply _ hA_meas]
      calc ∫⁻ x in A, ENNReal.ofReal (w_dens x) ∂μX0
          ≤ ∫⁻ _x in A, (2 : ℝ≥0∞)⁻¹ ∂μX0 := setLIntegral_mono (by fun_prop) fun x hx ↦ by
            have hwx : w_dens x ≤ 1 / 2 := by
              dsimp only [w_dens]
              have hcx : clampUnit x ≤ 1 / 2 * m0 := by
                rcases le_total x 0 with hx0 | hx0
                · simp only [clampUnit_def, min_eq_left (hx0.trans zero_le_one), max_eq_left hx0]
                  positivity
                · dsimp only [A] at hx
                  have hx1 : x ≤ 1 := (Set.mem_Iic.mp hx).trans (by linarith)
                  simpa [clampUnit_def, min_eq_left hx1, max_eq_right hx0] using Set.mem_Iic.mp hx
              calc m0⁻¹ * clampUnit x ≤ m0⁻¹ * (1 / 2 * m0) :=
                    mul_le_mul_of_nonneg_left hcx (inv_nonneg.mpr hm0_pos.le)
                _ = 1 / 2 := by field_simp [hm0_pos.ne']
            exact (ENNReal.ofReal_le_ofReal hwx).trans_eq (by
              rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat])
        _ = (2 : ℝ≥0∞)⁻¹ * μX0 A := by simp
    rw [heq] at hX1_le
    have hreal_le := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (by norm_num) (measure_ne_top μX0 A)) hX1_le
    rw [ENNReal.toReal_mul, show ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 by norm_num] at hreal_le
    have hreal_pos : 0 < (μX0 A).toReal :=
      ENNReal.toReal_pos hX0_pos.ne' (measure_ne_top μX0 A)
    linarith
  let Ω_pop := Bool × ℝ × ℝ
  let P_pop : Measure Ω_pop :=
    (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false).prod (μU.prod μX0) +
      (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true).prod (μU.prod μX1)
  have hprob_pop : IsProbabilityMeasure P_pop :=
    ⟨by dsimp only [P_pop]; simp [measure_univ, ENNReal.inv_two_add_inv_two]⟩
  let Z_pop : Ω_pop → Bool := Prod.fst
  let C_pop : Ω_pop → ℝ := fun ω ↦ ω.2.1
  let X_pop : Ω_pop → ℝ := fun ω ↦ clampUnit ω.2.2
  let Tpot : Bool → Ω_pop → ℝ := fun _ ω ↦ (1 / 2 : ℝ) * X_pop ω
  have hZ : Measurable Z_pop := measurable_fst
  have hC_meas : Measurable C_pop := measurable_snd.fst
  have hX_meas : Measurable X_pop := hclamp_meas.comp measurable_snd.snd
  have hT0 : Measurable (Tpot false) := measurable_const.mul hX_meas
  have hreal_T : realizedTime Z_pop Tpot = Tpot false := by
    ext ω; rw [realizedTime_apply]
  have hZ0_mass : P_pop {ω | Z_pop ω = false} = (2 : ℝ≥0∞)⁻¹ := by
    have hs : {ω : Ω_pop | Z_pop ω = false} = ({false} : Set Bool) ×ˢ Set.univ := by
      ext ω; dsimp only [Ω_pop, Z_pop] at ω ⊢; simp
    rw [hs]; dsimp only [P_pop]
    rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, Measure.prod_prod, Measure.prod_prod]
    simp
  have hZ1_mass : P_pop {ω | Z_pop ω = true} = (2 : ℝ≥0∞)⁻¹ := by
    have hs : {ω : Ω_pop | Z_pop ω = true} = ({true} : Set Bool) ×ˢ Set.univ := by
      ext ω; dsimp only [Ω_pop, Z_pop] at ω ⊢; simp
    rw [hs]; dsimp only [P_pop]
    rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, Measure.prod_prod, Measure.prod_prod]
    simp
  have hZ0_ne : P_pop {ω | Z_pop ω = false} ≠ 0 := by rw [hZ0_mass]; norm_num
  have hZ1_ne : P_pop {ω | Z_pop ω = true} ≠ 0 := by rw [hZ1_mass]; norm_num
  have harm0 : armMeasure P_pop Z_pop false = (Measure.dirac false).prod (μU.prod μX0) := by
    ext s hs
    have hz_meas : MeasurableSet {ω : Ω_pop | Z_pop ω = false} := hZ (measurableSet_singleton false)
    rw [armMeasure_def, cond_apply hz_meas, hZ0_mass]
    have h1 : ((Measure.dirac true).prod (μU.prod μX1)) ({ω | Z_pop ω = false} ∩ s) = 0 := by
      refine measure_mono_null Set.inter_subset_left ?_
      have heq : {ω : Ω_pop | Z_pop ω = false} = ({false} : Set Bool) ×ˢ Set.univ := by
        ext ω; dsimp only [Ω_pop, Z_pop] at ω ⊢; simp
      rw [heq, Measure.prod_prod]; simp
    have h2 : ((Measure.dirac false).prod (μU.prod μX0)) ({ω | Z_pop ω = false} ∩ s) =
        ((Measure.dirac false).prod (μU.prod μX0)) s := by
      refine le_antisymm (measure_mono Set.inter_subset_right) ?_
      have hsub_s : s ⊆ ({ω | Z_pop ω = false} ∩ s) ∪ (({true} : Set Bool) ×ˢ Set.univ) :=
        fun ω hy ↦ by dsimp only [Ω_pop, Z_pop] at ω ⊢; cases h : ω.1 <;> simp [h, hy]
      exact (measure_mono hsub_s).trans
        ((measure_union_le _ _).trans_eq (by rw [Measure.prod_prod]; simp; rfl))
    dsimp only [P_pop]
    rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, h1, mul_zero, add_zero, h2, ← mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  have harm1 : armMeasure P_pop Z_pop true = (Measure.dirac true).prod (μU.prod μX1) := by
    ext s hs
    have hz_meas : MeasurableSet {ω : Ω_pop | Z_pop ω = true} := hZ (measurableSet_singleton true)
    rw [armMeasure_def, cond_apply hz_meas, hZ1_mass]
    have h1 : ((Measure.dirac false).prod (μU.prod μX0)) ({ω | Z_pop ω = true} ∩ s) = 0 := by
      refine measure_mono_null Set.inter_subset_left ?_
      have heq : {ω : Ω_pop | Z_pop ω = true} = ({true} : Set Bool) ×ˢ Set.univ := by
        ext ω; dsimp only [Ω_pop, Z_pop] at ω ⊢; simp
      rw [heq, Measure.prod_prod]; simp
    have h2 : ((Measure.dirac true).prod (μU.prod μX1)) ({ω | Z_pop ω = true} ∩ s) =
        ((Measure.dirac true).prod (μU.prod μX1)) s := by
      refine le_antisymm (measure_mono Set.inter_subset_right) ?_
      have hsub_s : s ⊆ ({ω | Z_pop ω = true} ∩ s) ∪ (({false} : Set Bool) ×ˢ Set.univ) :=
        fun ω hy ↦ by dsimp only [Ω_pop, Z_pop] at ω ⊢; cases h : ω.1 <;> simp [h, hy]
      exact (measure_mono hsub_s).trans
        ((measure_union_le _ _).trans_eq (by rw [Measure.prod_prod]; simp; rfl))
    dsimp only [P_pop]
    rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, h1, mul_zero, zero_add, h2, ← mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  have hmap_X0 : (armMeasure P_pop Z_pop false).map X_pop = μX0 := by
    have h1 : ((Measure.dirac false).prod (μU.prod μX0)).map (fun ω : Ω_pop ↦ ω.2.2) = μX0 := by
      have hmp := (measurePreserving_snd (μ := μU) (ν := μX0)).comp
        (measurePreserving_snd (μ := Measure.dirac false) (ν := μU.prod μX0))
      exact hmp.map_eq
    calc (armMeasure P_pop Z_pop false).map X_pop
        = (((Measure.dirac false).prod (μU.prod μX0)).map
            (fun ω : Ω_pop ↦ ω.2.2)).map clampUnit := by
            rw [harm0, Measure.map_map hclamp_meas measurable_snd.snd]; rfl
      _ = μX0.map clampUnit := by rw [h1]
      _ = μX0 := by
            dsimp [μX0]
            rw [Measure.map_map hclamp_meas hclamp_meas, hclamp_idem]
  have hmap_X1 : (armMeasure P_pop Z_pop true).map X_pop = μX1 := by
    have h1 : ((Measure.dirac true).prod (μU.prod μX1)).map (fun ω : Ω_pop ↦ ω.2.2) = μX1 := by
      have hmp := (measurePreserving_snd (μ := μU) (ν := μX1)).comp
        (measurePreserving_snd (μ := Measure.dirac true) (ν := μU.prod μX1))
      exact hmp.map_eq
    have hae_clamp : clampUnit =ᵐ[μX1] id := by
      have hae0 : ∀ᵐ x ∂μX0, clampUnit x = x := by
        rw [ae_iff]; dsimp only [μX0]
        rw [Measure.map_apply hclamp_meas
          (show MeasurableSet {a : ℝ | ¬ clampUnit a = a} from
            (measurableSet_eq_fun hclamp_meas measurable_id).compl)]
        have hemp : (fun x ↦ clampUnit (clampUnit x)) = clampUnit := funext (congr_fun hclamp_idem)
        have h0 : clampUnit ⁻¹' {x | clampUnit x ≠ x} = ∅ := by
          ext x; simp [congr_fun hemp x]
        rw [h0, measure_empty]
      exact (withDensity_absolutelyContinuous μX0 _).ae_le hae0
    calc (armMeasure P_pop Z_pop true).map X_pop
        = (((Measure.dirac true).prod (μU.prod μX1)).map
            (fun ω : Ω_pop ↦ ω.2.2)).map clampUnit := by
            rw [harm1, Measure.map_map hclamp_meas measurable_snd.snd]; rfl
      _ = μX1.map clampUnit := by rw [h1]
      _ = μX1 := by rw [Measure.map_congr hae_clamp, Measure.map_id]
  have hmap_C0 : (armMeasure P_pop Z_pop false).map C_pop = μU := by
    rw [harm0]
    exact ((measurePreserving_fst (μ := μU) (ν := μX0)).comp
      (measurePreserving_snd (μ := Measure.dirac false) (ν := μU.prod μX0))).map_eq
  have hindep_CX0 : IndepFun C_pop X_pop (armMeasure P_pop Z_pop false) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hC_meas.aemeasurable hX_meas.aemeasurable,
      hmap_C0, hmap_X0, harm0]
    have hmp2 := measurePreserving_snd (μ := Measure.dirac false) (ν := μU.prod μX0)
    have hmap2 : ((Measure.dirac false).prod (μU.prod μX0)).map
        (fun ω : Ω_pop ↦ (C_pop ω, X_pop ω)) =
        (μU.prod μX0).map (Prod.map id clampUnit) := by
      calc ((Measure.dirac false).prod (μU.prod μX0)).map
            (fun ω : Ω_pop ↦ (C_pop ω, X_pop ω))
          = (((Measure.dirac false).prod (μU.prod μX0)).map Prod.snd).map
              (Prod.map id clampUnit) := by
              rw [Measure.map_map (measurable_id.prodMap hclamp_meas) measurable_snd]; rfl
        _ = (μU.prod μX0).map (Prod.map id clampUnit) := by rw [hmp2.map_eq]
    have hcx0 : μX0.map clampUnit = μX0 := by
      dsimp [μX0]; rw [Measure.map_map hclamp_meas hclamp_meas, hclamp_idem]
    rw [hmap2, ← Measure.map_prod_map _ _ measurable_id hclamp_meas, Measure.map_id, hcx0]
  have hindep_CT0 : IndepFun C_pop (realizedTime Z_pop Tpot) (armMeasure P_pop Z_pop false) := by
    rw [hreal_T]
    exact hindep_CX0.comp measurable_id (measurable_const.mul measurable_id)
  have hcond_ΔX :
      ProbabilityTheory.eventIndicator (realizedTime Z_pop Tpot) C_pop
        ⟂ᵢ[realizedTime Z_pop Tpot, measurable_realizedTime hZ (fun _ ↦ hT0);
          armMeasure P_pop Z_pop false] X_pop := by
    refine ProbabilityTheory.condIndepFun_of_measurable_right
      (ProbabilityTheory.measurable_eventIndicator (measurable_realizedTime hZ (fun _ ↦ hT0))
        hC_meas) ?_
    have hX_eq : X_pop = (fun t : ℝ ↦ 2 * t) ∘ realizedTime Z_pop Tpot := by
      ext ω; rw [hreal_T]; dsimp [Tpot]; ring
    rw [hX_eq]
    exact (measurable_const.mul measurable_id).comp (comap_measurable _)
  have hExog : Tpot false ⟂ᵢ[X_pop, hX_meas; P_pop] Z_pop := by
    refine ProbabilityTheory.condIndepFun_of_measurable_left ?_ hZ
    exact (measurable_const.mul measurable_id).comp (comap_measurable X_pop)
  have hsupp_T : (armMeasure P_pop Z_pop false)
      {ω | (1 / 2 : ℝ) < realizedTime Z_pop Tpot ω} = 0 := by
    have hemp : {ω : Ω_pop | (1 / 2 : ℝ) < realizedTime Z_pop Tpot ω} = ∅ := by
      ext ω; constructor
      · intro h
        rw [hreal_T] at h
        change (1 / 2 : ℝ) < (1 / 2 : ℝ) * clampUnit ω.2.2 at h
        linarith [clampUnit_le_one ω.2.2]
      · exact False.elim
    rw [hemp, measure_empty]
  have hpos_hor :
      0 < ProbabilityTheory.survivalFun ((armMeasure P_pop Z_pop false).map C_pop) (1 / 2) *
        ((armMeasure P_pop Z_pop false).map (realizedTime Z_pop Tpot)).real (Set.Ici (1 / 2)) := by
    have hS_half : ProbabilityTheory.survivalFun μU (1 / 2) = 1 / 2 := by
      dsimp only [μU]
      rw [ProbabilityTheory.survivalFun_def, ProbabilityTheory.cdf_eq_real,
        ProbabilityTheory.uniformUnitMeasure_real_Iic]; norm_num
    have hT_half : 0 < ((armMeasure P_pop Z_pop false).map (realizedTime Z_pop Tpot)).real
        (Set.Ici (1 / 2)) := by
      rw [hreal_T]
      have hmap_T : (armMeasure P_pop Z_pop false).map (Tpot false) =
          μX0.map (fun x : ℝ ↦ (1 / 2 : ℝ) * x) := by
        rw [← hmap_X0, Measure.map_map (measurable_const_mul (1 / 2 : ℝ)) hX_meas]; rfl
      rw [hmap_T, measureReal_def,
        Measure.map_apply (measurable_const_mul (1 / 2 : ℝ)) measurableSet_Ici]
      have h1_mem : ({(1 : ℝ)} : Set ℝ) ⊆ (fun x : ℝ ↦ (1 / 2 : ℝ) * x) ⁻¹' Set.Ici (1 / 2) := by
        intro x hx; rw [Set.mem_singleton_iff.mp hx]; norm_num
      have hge := hX0_one.trans (measure_mono h1_mem)
      rw [ENNReal.toReal_pos_iff]
      exact ⟨lt_of_lt_of_le (by norm_num) hge, measure_lt_top _ _⟩
    rw [hmap_C0, hS_half]
    positivity
  let ν0 : Measure (ℝ × ℝ × ℝ) :=
    (armMeasure P_pop Z_pop false).map
      (fun ω ↦ (realizedTime Z_pop Tpot ω, C_pop ω, X_pop ω))
  have hν0_prob : IsProbabilityMeasure ν0 :=
    have : IsProbabilityMeasure (armMeasure P_pop Z_pop false) :=
      isProbabilityMeasure_armMeasure hZ0_ne
    (Measure.isProbabilityMeasure_map_iff
      ((measurable_realizedTime hZ (fun _ ↦ hT0)).prodMk
        (hC_meas.prodMk hX_meas)).aemeasurable).mpr inferInstance
  let n : ℕ → ℕ := fun k ↦ k + 1
  let Ω : ℕ → Type := fun k ↦ (Fin (n k) → ℝ × ℝ × ℝ) × (Fin (n k) → ℝ)
  let P : ∀ k, Measure (Ω k) := fun k ↦
    (Measure.pi fun _ : Fin (n k) ↦ ν0).prod (Measure.pi fun _ : Fin (n k) ↦ μX1)
  let T_s : ∀ k, Fin (n k) → Ω k → ℝ := fun _ i ω ↦ (ω.1 i).1
  let C_s : ∀ k, Fin (n k) → Ω k → ℝ := fun _ i ω ↦ (ω.1 i).2.1
  let X_s : ∀ k, Fin (n k) → Ω k → ℝ := fun _ i ω ↦ (ω.1 i).2.2
  let X1_s : ∀ k, Fin (n k) → Ω k → ℝ := fun _ j ω ↦ ω.2 j
  have hindep_ctrl : ∀ k, iIndepFun (fun i ω ↦ (T_s k i ω, C_s k i ω, X_s k i ω)) (P k) :=
    fun k ↦ by
      have hpi := iIndepFun_pi (μ := fun _ : Fin (n k) ↦ ν0) fun _ ↦ aemeasurable_id
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hpi ⊢
      simp only [id_eq] at hpi
      intro S sets hsets
      have h1 : ∀ i, (fun ω : Ω k ↦ (T_s k i ω, C_s k i ω, X_s k i ω)) ⁻¹' sets i =
          ((fun u : Fin (n k) → ℝ × ℝ × ℝ ↦ u i) ⁻¹' sets i) ×ˢ Set.univ := fun i ↦ by
        ext ω; dsimp only [Ω, T_s, C_s, X_s] at ω ⊢; simp
      have hinter : (⋂ i ∈ S, (fun ω : Ω k ↦ (T_s k i ω, C_s k i ω, X_s k i ω)) ⁻¹' sets i) =
          (⋂ i ∈ S, (fun u : Fin (n k) → ℝ × ℝ × ℝ ↦ u i) ⁻¹' sets i) ×ˢ Set.univ := by
        ext ω; dsimp only [Ω, T_s, C_s, X_s] at ω ⊢; simp
      dsimp only [P]
      rw [hinter, Measure.prod_prod, measure_univ, mul_one, hpi S hsets]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [h1 i, Measure.prod_prod, measure_univ, mul_one]
  have hlaw_ctrl : ∀ k i, HasLaw (fun ω ↦ (T_s k i ω, C_s k i ω, X_s k i ω)) ν0 (P k) :=
    fun k i ↦
      ((measurePreserving_eval (fun _ : Fin (n k) ↦ ν0) i).comp
        (measurePreserving_fst (μ := Measure.pi fun _ : Fin (n k) ↦ ν0)
          (ν := Measure.pi fun _ : Fin (n k) ↦ μX1))).hasLaw
  have hindep_X1 : ∀ k, iIndepFun (X1_s k) (P k) := fun k ↦ by
    have hpi := iIndepFun_pi (μ := fun _ : Fin (n k) ↦ μX1) fun _ ↦ aemeasurable_id
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hpi ⊢
    simp only [id_eq] at hpi
    intro S sets hsets
    have h1 : ∀ j, X1_s k j ⁻¹' sets j =
        Set.univ ×ˢ ((fun v : Fin (n k) → ℝ ↦ v j) ⁻¹' sets j) := fun j ↦ by
      ext ω; dsimp only [Ω, X1_s] at ω ⊢; simp
    have hinter : (⋂ j ∈ S, X1_s k j ⁻¹' sets j) =
        Set.univ ×ˢ (⋂ j ∈ S, (fun v : Fin (n k) → ℝ ↦ v j) ⁻¹' sets j) := by
      ext ω; dsimp only [Ω, X1_s] at ω ⊢; simp
    dsimp only [P]
    rw [hinter, Measure.prod_prod, measure_univ, one_mul, hpi S hsets]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [h1 j, Measure.prod_prod, measure_univ, one_mul]
  have hlaw_X1 : ∀ k j, HasLaw (X1_s k j) ((armMeasure P_pop Z_pop true).map X_pop) (P k) :=
    fun k j ↦ by
      rw [hmap_X1]
      exact ((measurePreserving_eval (fun _ : Fin (n k) ↦ μX1) j).comp
        (measurePreserving_snd (μ := Measure.pi fun _ : Fin (n k) ↦ ν0)
          (ν := Measure.pi fun _ : Fin (n k) ↦ μX1))).hasLaw
  have hnull_C0 : NullSingletonClass ((armMeasure P_pop Z_pop false).map C_pop) := by
    rwa [hmap_C0]
  have hac_X10 : (armMeasure P_pop Z_pop true).map X_pop ≪
      (armMeasure P_pop Z_pop false).map X_pop := by
    rw [hmap_X1, hmap_X0]
    exact withDensity_absolutelyContinuous _ _
  have hrn_ae : (fun x ↦ (((armMeasure P_pop Z_pop true).map X_pop).rnDeriv
        ((armMeasure P_pop Z_pop false).map X_pop) x).toReal) =ᵐ[(armMeasure P_pop Z_pop false).map
        X_pop] w_dens := by
    rw [hmap_X1, hmap_X0]
    filter_upwards [Measure.rnDeriv_withDensity μX0 hw_meas.ennreal_ofReal] with x hx
    dsimp only [μX1]
    rw [hx, ENNReal.toReal_ofReal (hw_nn x)]
  have hrn_L2 : MemLp (fun x ↦ (((armMeasure P_pop Z_pop true).map X_pop).rnDeriv
        ((armMeasure P_pop Z_pop false).map X_pop) x).toReal) 2
        ((armMeasure P_pop Z_pop false).map X_pop) := by
    refine (MemLp.of_bound ?_ m0⁻¹ ?_).ae_eq hrn_ae.symm
    · rw [hmap_X0]; exact hw_meas.aestronglyMeasurable
    · refine .of_forall fun x ↦ ?_
      rw [Real.norm_of_nonneg (hw_nn x)]
      exact mul_le_of_le_one_right (inv_nonneg.mpr hm0_pos.le) (clampUnit_le_one x)
  have hSetup : CausalSurvivalSampleSetup P_pop Z_pop (realizedTime Z_pop Tpot) C_pop X_pop P n n
      T_s C_s X_s X1_s (1 / 2) :=
    { ctrl :=
        { hZ0 := hZ0_ne
          hT_meas := measurable_realizedTime hZ (fun _ ↦ hT0)
          hC_meas := hC_meas
          hX_meas := hX_meas
          nullSingleton_C := hnull_C0
          indep_CT := hindep_CT0
          condIndep_ΔX := hcond_ΔX
          support_T_le_τ := hsupp_T
          pos_horizon := hpos_hor
          hn := fun k ↦ Nat.succ_pos k
          hn_top := tendsto_add_atTop_nat 1
          indep_samples := hindep_ctrl
          law_samples := hlaw_ctrl }
      hZ1 := hZ1_ne
      ac_X1_X0 := hac_X10
      rnDeriv_L2 := hrn_L2
      hm := fun k ↦ Nat.succ_pos k
      hm_ge := ⟨1, zero_lt_one, fun _ ↦ by simp⟩
      indep_X1 := hindep_X1
      law_X1 := hlaw_X1 }
  have hiso : Isometry (fun r : ℝ ↦ (⟨r⟩ : BVFeatRKHS)) :=
    isometry_iff_dist_eq.mpr fun x y ↦ by rw [dist_eq_norm, bvFeat_norm, bvFeat_sub, Real.dist_eq]
  have hker_cont : Continuous (fun x : ℝ ↦ RKHS.kerFun BVFeatRKHS x 1) := by
    rw [funext bvFeatRKHS_kerFun_one]
    exact hiso.continuous.comp continuous_clampUnit
  have hG_meas : AEStronglyMeasurable (fun x : ℝ ↦ RKHS.kerFun BVFeatRKHS x 1)
      ((armMeasure P_pop Z_pop false).map X_pop) := hker_cont.aestronglyMeasurable
  have hH_meas : AEStronglyMeasurable (fun t : ℝ ↦ RKHS.kerFun BVFeatRKHS t 1)
      ((armMeasure P_pop Z_pop false).map (realizedTime Z_pop Tpot)) :=
    hker_cont.aestronglyMeasurable
  have hCk : (∀ x : ℝ, RKHS.kernel BVFeatRKHS x x 1 ≤ 1) ∧ (0 : ℝ) ≤ 1 :=
    ⟨fun x ↦ by
      rw [bvFeatRKHS_kernel_one]
      nlinarith [clampUnit_nonneg x, clampUnit_le_one x],
      zero_le_one⟩
  let μ0_map := (armMeasure P_pop Z_pop false).map X_pop
  let S := rkhsToL2 BVFeatRKHS μ0_map hG_meas hCk
  let B_op := S.comp S.adjoint
  let e₀ : Lp ℝ 2 μ0_map := S ⟨1⟩
  have he0_ae : (e₀ : ℝ → ℝ) =ᵐ[μ0_map] clampUnit := by
    filter_upwards [rkhsToL2_ae_eq BVFeatRKHS μ0_map hG_meas hCk ⟨1⟩] with x hx
    rw [hx, bvFeat_coe]; simp
  have hS_adj : ∀ u : Lp ℝ 2 μ0_map, S.adjoint u = ⟨⟪e₀, u⟫_ℝ⟩ := fun u ↦ by
    apply ext_inner_left ℝ fun v ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, bvFeat_inner]
    have hv : v = v.val • (⟨1⟩ : BVFeatRKHS) := bvFeat_ext (by rw [bvFeat_smul, mul_one])
    conv_lhs => rw [hv, map_smul, real_inner_smul_left]
  have hB_apply : ∀ u : Lp ℝ 2 μ0_map, B_op u = ⟪e₀, u⟫_ℝ • e₀ := fun u ↦ by
    change S (S.adjoint u) = _
    rw [hS_adj u]
    have heq : (⟨⟪e₀, u⟫_ℝ⟩ : BVFeatRKHS) = ⟪e₀, u⟫_ℝ • (⟨1⟩ : BVFeatRKHS) :=
      bvFeat_ext (by rw [bvFeat_smul, mul_one])
    rw [heq, map_smul]
  let lam0 : ℝ := ‖e₀‖ ^ 2
  have hlam0_pos : 0 < lam0 := by
    have hne : e₀ ≠ 0 := by
      intro hz
      have h0 : ∫ x, (e₀ : ℝ → ℝ) x ∂μ0_map = 0 := by
        rw [hz]
        exact (integral_congr_ae (Lp.coeFn_zero ℝ 2 μ0_map)).trans (by simp)
      have h1 : ∫ x, (e₀ : ℝ → ℝ) x ∂μ0_map = m0 := by
        rw [integral_congr_ae he0_ae]; dsimp only [μ0_map]; rw [hmap_X0]
      linarith
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hB_nonneg : (0 : Lp ℝ 2 μ0_map →L[ℝ] Lp ℝ 2 μ0_map) ≤ B_op :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (by
      dsimp only [B_op]
      simpa [ContinuousLinearMap.tikhonovNormalOp_def, ContinuousLinearMap.adjoint_adjoint] using
        (S.adjoint).isPositive_tikhonovNormalOp le_rfl)
  have hB_sq : B_op * B_op = lam0 • B_op :=
    ContinuousLinearMap.ext fun u ↦ by
      change B_op (B_op u) = lam0 • B_op u
      rw [hB_apply u, map_smul, hB_apply e₀, real_inner_self_eq_norm_sq]
      dsimp only [lam0]; exact smul_comm _ _ _
  have hSource_α : ∃ u : Lp ℝ 2 μ0_map, hSetup.rnDeriv_L2.toLp _ = (B_op ^ (1 / 2 : ℝ)) u := by
    have hg_eq : hSetup.rnDeriv_L2.toLp _ = m0⁻¹ • e₀ := by
      refine Lp.ext ?_
      filter_upwards [hSetup.rnDeriv_L2.coeFn_toLp, Lp.coeFn_smul m0⁻¹ e₀, he0_ae, hrn_ae] with
        x h1 h2 h3 h4
      rw [h1, h4, h2, Pi.smul_apply, h3, smul_eq_mul]
    have hrpow := cfc_rpow_eq_smul_of_mul_self hB_nonneg hlam0_pos hB_sq
      (by norm_num : (0 : ℝ) < 1 / 2)
    refine ⟨(m0⁻¹ * lam0 ^ (-1 / 2 : ℝ)) • e₀, ?_⟩
    rw [hg_eq, hrpow, smul_apply, map_smul, hB_apply e₀, real_inner_self_eq_norm_sq]
    change m0⁻¹ • e₀ = (lam0 ^ ((1 / 2 : ℝ) - 1)) • ((m0⁻¹ * lam0 ^ (-1 / 2 : ℝ)) • (lam0 • e₀))
    rw [smul_smul, smul_smul]
    congr 1
    have hmul : lam0 ^ ((1 / 2 : ℝ) - 1) * (lam0 ^ (-1 / 2 : ℝ) * lam0) = 1 := by
      calc lam0 ^ ((1 / 2 : ℝ) - 1) * (lam0 ^ (-1 / 2 : ℝ) * lam0)
          = lam0 ^ (-1 / 2 : ℝ) * lam0 ^ (-1 / 2 : ℝ) * lam0 ^ (1 : ℝ) := by
            rw [Real.rpow_one]; ring_nf
        _ = lam0 ^ (0 : ℝ) := by rw [← Real.rpow_add hlam0_pos, ← Real.rpow_add hlam0_pos]; ring_nf
        _ = 1 := Real.rpow_zero lam0
    calc m0⁻¹ = m0⁻¹ * 1 := (mul_one _).symm
      _ = m0⁻¹ * (lam0 ^ ((1 / 2 : ℝ) - 1) * (lam0 ^ (-1 / 2 : ℝ) * lam0)) := by rw [hmul]
      _ = _ := by ring
  let hmH := (condMeanEmbedding_measurable_and_disintegration
    hSetup.ctrl.hZ0 hSetup.ctrl.hX_meas hSetup.ctrl.hT_meas BVFeatRKHS BVFeatRKHS
    hG_meas hH_meas hCk hCk).1
  let R := condExpToL2 BVFeatRKHS μ0_map
    (condMeanEmbedding BVFeatRKHS P_pop Z_pop (realizedTime Z_pop Tpot) X_pop false) hmH
    ⟨fun x ↦ norm_condMeanEmbedding_le_of_diag_le BVFeatRKHS P_pop Z_pop
      (realizedTime Z_pop Tpot) X_pop false x hCk, hCk.2⟩
  have hmH_ae : condMeanEmbedding BVFeatRKHS P_pop Z_pop (realizedTime Z_pop Tpot) X_pop false
      =ᵐ[μ0_map] fun x ↦ ⟨(1 / 2 : ℝ) * clampUnit x⟩ := by
    have hcd := ProbabilityTheory.condDistrib_comp_self (μ := armMeasure P_pop Z_pop false)
      hX_meas.aemeasurable (f := fun x : ℝ ↦ (1 / 2 : ℝ) * x) (measurable_const_mul (1 / 2 : ℝ))
    have hT_comp : realizedTime Z_pop Tpot = (fun x : ℝ ↦ (1 / 2 : ℝ) * x) ∘ X_pop := by
      ext ω; rw [hreal_T]; rfl
    rw [← hT_comp] at hcd
    have hae_x01 : ∀ᵐ x ∂μ0_map, 0 ≤ x ∧ x ≤ 1 := by
      rw [ae_iff]; dsimp only [μ0_map]
      rw [Measure.map_apply hX_meas
        (show MeasurableSet {a : ℝ | ¬ (0 ≤ a ∧ a ≤ 1)} from
          ((measurableSet_le measurable_const measurable_id).inter
            (measurableSet_le measurable_id measurable_const)).compl)]
      have hemp : X_pop ⁻¹' {x : ℝ | ¬ (0 ≤ x ∧ x ≤ 1)} = ∅ := by
        ext ω; dsimp only [X_pop]; simp [clampUnit_nonneg, clampUnit_le_one]
      rw [hemp, measure_empty]
    filter_upwards [hcd, hae_x01] with x hx hx01
    rw [condMeanEmbedding_def]
    dsimp only
    rw [hx, ProbabilityTheory.Kernel.deterministic_apply, rkhsMeanEmbedding_def,
      integral_dirac, bvFeatRKHS_kerFun_one]
    have hcx : clampUnit x = x := by
      rw [clampUnit_def, min_eq_left hx01.2, max_eq_right hx01.1]
    have hc_half : clampUnit ((1 / 2 : ℝ) * x) = (1 / 2 : ℝ) * clampUnit x := by
      rw [hcx, clampUnit_def, min_eq_left (by linarith [hx01.2]),
        max_eq_right (by linarith [hx01.1])]
    exact bvFeat_ext hc_half
  have hR_adj : ∀ u : Lp ℝ 2 μ0_map, R.adjoint u = ⟨(1 / 2 : ℝ) * ⟪e₀, u⟫_ℝ⟩ := fun u ↦ by
    apply ext_inner_left ℝ fun h ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, bvFeat_inner, L2.inner_def]
    have hR_ae : (R h : ℝ → ℝ) =ᵐ[μ0_map] fun x ↦ (h.val * (1 / 2 : ℝ)) * (e₀ : ℝ → ℝ) x := by
      filter_upwards [condExpToL2_ae_eq BVFeatRKHS μ0_map _ hmH _ h, hmH_ae, he0_ae] with
        x hx1 hx2 hx3
      rw [hx1, hx2, bvFeat_inner, hx3]; ring
    have hpt : (fun x ↦ ⟪(R h : ℝ → ℝ) x, (u : ℝ → ℝ) x⟫_ℝ) =ᵐ[μ0_map]
        fun x ↦ (h.val * (1 / 2 : ℝ)) * ⟪(e₀ : ℝ → ℝ) x, (u : ℝ → ℝ) x⟫_ℝ := by
      filter_upwards [hR_ae] with x hx
      rw [hx, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial]; ring
    rw [integral_congr_ae hpt, integral_const_mul, ← L2.inner_def]; ring
  have hSource_β : ∃ M_op : Lp ℝ 2 μ0_map →L[ℝ] BVFeatRKHS,
      R.adjoint = M_op.comp (B_op ^ ((1 / 2 : ℝ) / 2)) := by
    have hrpow := cfc_rpow_eq_smul_of_mul_self hB_nonneg hlam0_pos hB_sq
      (by norm_num : (0 : ℝ) < (1 / 2 : ℝ) / 2)
    let M_op : Lp ℝ 2 μ0_map →L[ℝ] BVFeatRKHS :=
      ((1 / 2 : ℝ) * lam0 ^ (-1 / 4 : ℝ)) •
        ContinuousLinearMap.smulRight (innerSL ℝ e₀) (⟨1⟩ : BVFeatRKHS)
    refine ⟨M_op, ContinuousLinearMap.ext fun u ↦ ?_⟩
    rw [hR_adj u, ContinuousLinearMap.comp_apply, hrpow]
    change (⟨(1 / 2 : ℝ) * ⟪e₀, u⟫_ℝ⟩ : BVFeatRKHS) =
      ((1 / 2 : ℝ) * lam0 ^ (-1 / 4 : ℝ)) •
        ContinuousLinearMap.smulRight (innerSL ℝ e₀) (⟨1⟩ : BVFeatRKHS)
          (lam0 ^ ((1 / 2 : ℝ) / 2 - 1) • B_op u)
    rw [hB_apply u]
    refine bvFeat_ext ?_
    simp only [bvFeat_smul, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, mul_one]
    have hmul : lam0 ^ (-1 / 4 : ℝ) * (lam0 ^ ((1 / 2 : ℝ) / 2 - 1) * ‖e₀‖ ^ 2) = 1 := by
      change lam0 ^ (-1 / 4 : ℝ) * (lam0 ^ ((1 / 2 : ℝ) / 2 - 1) * lam0) = 1
      calc lam0 ^ (-1 / 4 : ℝ) * (lam0 ^ ((1 / 2 : ℝ) / 2 - 1) * lam0)
          = lam0 ^ (-1 / 4 : ℝ) * lam0 ^ (-3 / 4 : ℝ) * lam0 ^ (1 : ℝ) := by
            rw [Real.rpow_one]; ring_nf
        _ = lam0 ^ (0 : ℝ) := by
            rw [← Real.rpow_add hlam0_pos, ← Real.rpow_add hlam0_pos]; ring_nf
        _ = 1 := Real.rpow_zero lam0
    calc (1 / 2 : ℝ) * ⟪e₀, u⟫_ℝ
        = (1 / 2 : ℝ) * ⟪e₀, u⟫_ℝ *
            (lam0 ^ (-1 / 4 : ℝ) * (lam0 ^ ((1 / 2 : ℝ) / 2 - 1) * ‖e₀‖ ^ 2)) :=
          by rw [hmul, mul_one]
      _ = _ := by ring
  have hcor2 := corollary2_convergence_rate_potentialOutcome hZ hT0 hSetup hExog
    BVFeatRKHS BVFeatRKHS hG_meas hH_meas hCk hCk
    (α := 1 / 2) (β := 1 / 2) (c := 1) (by norm_num) (by norm_num) (by norm_num) zero_lt_one
    hSource_α hSource_β
  have hd_eq : (1 : ℝ) + 1 / 2 + max (1 - 1 / 2) (1 / 2) = 2 := by norm_num
  have hexp_eq : -((1 / 2 : ℝ) + 1 / 2) / (2 * ((1 : ℝ) + 1 / 2 + max (1 - 1 / 2) (1 / 2))) =
      -1 / 4 := by norm_num
  refine ⟨Ω_pop, inferInstance, inferInstance, P_pop, hprob_pop, Z_pop, Tpot, C_pop, X_pop,
    Ω, fun _ ↦ inferInstance, P, fun k ↦ by dsimp only [P]; infer_instance,
    n, n, T_s, C_s, X_s, X1_s, hZ, hT0,
    hSetup, hG_meas, hH_meas, hCk, hCk, ?_, ?_, hExog, ?_⟩
  · rw [bvFeatRKHS_kernel_one]; simp [clampUnit_def]
  · rw [hmap_X1, hmap_X0]; exact hX1_ne_X0
  · intro ε_goal hε_goal
    have hE_eq : ∀ (k : ℕ) (ω : Ω k) {e₁ e₂ : ℝ} (_ : e₁ = e₂) (h₁ : 0 < e₁) (h₂ : 0 < e₂),
        ‖empiricalCausalSurvivalEmbedding BVFeatRKHS BVFeatRKHS (fun i ↦ X_s k i ω)
            (fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω)
            (fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω)
            (fun j ↦ X1_s k j ω) h₁ -
          rkhsMeanEmbedding BVFeatRKHS ((armMeasure P_pop Z_pop true).map (Tpot false))‖ =
        ‖empiricalCausalSurvivalEmbedding BVFeatRKHS BVFeatRKHS (fun i ↦ X_s k i ω)
            (fun i ↦ ProbabilityTheory.censoredTime (T_s k i) (C_s k i) ω)
            (fun i ↦ ProbabilityTheory.eventIndicator (T_s k i) (C_s k i) ω)
            (fun j ↦ X1_s k j ω) h₂ -
          rkhsMeanEmbedding BVFeatRKHS ((armMeasure P_pop Z_pop true).map (Tpot false))‖ := by
      rintro _ _ _ _ rfl _ _; rfl
    have hcor2_mono := hcor2.mono (C := 1) fun k ↦ by
      rw [one_mul, hexp_eq]
    refine isBigOInProbability_of_ae_le hcor2_mono fun k ↦ .of_forall fun ω ↦ ?_
    have hε_eq : ε_goal k =
        (1 : ℝ) * (n k : ℝ) ^ (-(1 / ((1 : ℝ) + 1 / 2 + max (1 - 1 / 2) (1 / 2)))) := by
      dsimp only [ε_goal]
      rw [hd_eq, one_mul]
    exact le_of_eq (congr_arg abs (hE_eq k ω hε_eq (hε_goal k) _))

end JointWitness

end

end Papers.arxiv_2306_11704
