module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangchen Lan, Han Wang, James Anderson,
   Christopher Brinton, Vaneet Aggarwal, "Improved Communication Efficiency in Federated Natural
   Policy Gradient via ADMM-based Gradient Updates", arXiv:2310.19807 (v1),
   https://arxiv.org/abs/2310.19807. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19807.MdpWitness
public import Papers.arxiv_2310_19807.ProductSpace

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Formalization Notes Counterexamples and Case-2 Disproofs

Constructs compiling counterexamples and formal disproofs under standard Lean axioms for the
source discrepancies documented in `Papers/arxiv_2310_19807/README.md` (`## Formalization Notes`
and `## Refuted Key Results`), reusing the canonical trigonometric MDP witness from `MdpWitness` and
product probability spaces from `ProductSpace`.

## Main declarations

- **Source-discrepancy counterexamples**: `errata_lemma_j_value_rhs_counterexample` (Eq. (23)),
  `errata_eq24_concave_npg_loss_unbounded_below` (Eqs. (24)/(26)),
  `errata_eq27_primal_only_contraction_counterexample` (Eq. (27)),
  `errata_error_decrease_missing_factor_counterexample` (Eq. (35)),
  `errata_iteration_formula_neg_denom_counterexample` (Eqs. (21)/(37)),
  `errata_iterConst_gamma_fourth_lower_bound` (`O((1 - γ)⁻⁴)` vs. claimed `O((1 - γ)⁻²)`),
  `errata_eq21_gamma_exponent_counterexample` (Eqs. (21)/(37) `γ`-exponent),
  `errata_onestep_admm_stat_error_no_agent_speedup` (1-step ADMM dual disagreement vs. `1 / N`),
  `errata_unregularized_fisher_rank_deficiency` (unregularized empirical Fisher singularity).
- **Case-2 multi-step ADMM communication disproofs**: `errata_multistep_comm_reduction_impossible`
  (general MDP refutation of `2 * T < 1 + d` and
  `fedNpgTotalCommPerAgent < fedNpgAdmmTotalCommPerAgent`),
  `errata_multistep_comm_reduction_impossible_witness` (standing-hypothesis non-vacuity and concrete
  refutation on the trigonometric MDP witness).
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal RealInnerProductSpace

namespace Papers.arxiv_2310_19807

local notation:100 "Euc " d:arg => EuclideanSpace ℝ (Fin d)
local notation:100 "Mat " d:arg => Matrix (Fin d) (Fin d) ℝ

/-! ### Source discrepancy counterexamples under standard Lean axioms -/

section ErrataCounterexamples

private theorem witness_grad_coord0_of_cos_zero {θ : Euc 2}
    (hcos : ∀ s, Real.cos (WithLp.ofLp θ s) = 0) :
    WithLp.ofLp (mdpPolicyGrad (pmfKernel witnessTrans) witnessReward (1 / 2)
      witnessInit.toMeasure (witnessPolicy θ) (witnessScore θ)) 0 =
      -(1 / 4 : ℝ) *
        (stateVisitationMeasure (pmfKernel witnessTrans) (1 / 2) witnessInit.toMeasure
          (witnessPolicy θ)).real {0} *
        Real.sin (WithLp.ofLp θ 0) := by
  have hV : stateValue (pmfKernel witnessTrans) witnessReward (1 / 2) (witnessPolicy θ) 0 =
      stateValue (pmfKernel witnessTrans) witnessReward (1 / 2) (witnessPolicy θ) 1 := by
    simp_rw [stateValue_def, witness_stepExpectedReward_quarter hcos]
  have hQ_diff : advantage (pmfKernel witnessTrans) witnessReward (1 / 2) (witnessPolicy θ) 0 0 -
      advantage (pmfKernel witnessTrans) witnessReward (1 / 2) (witnessPolicy θ) 0 1 = 1 := by
    simp only [advantage_def, actionValue_def, witnessReward_apply, pmfKernel_apply,
      witnessTrans_apply, ite_true, one_ne_zero, ite_false, PMF.toMeasure_pure,
      integral_dirac' _ _ (Measurable.of_discrete).stronglyMeasurable]
    rw [hV]; norm_num
  have hprob_vis : IsProbabilityMeasure (visitationMeasure (pmfKernel witnessTrans) (1 / 2)
      witnessInit.toMeasure (witnessPolicy θ)) :=
    isProbabilityMeasure_visitationMeasure (pmfKernel witnessTrans) (by norm_num) (by norm_num)
      witnessInit.toMeasure (witnessPolicy θ) (witnessPolicy_measurable θ)
  have hprob_sv : IsProbabilityMeasure (stateVisitationMeasure (pmfKernel witnessTrans) (1 / 2)
      witnessInit.toMeasure (witnessPolicy θ)) :=
    isProbabilityMeasure_stateVisitationMeasure (pmfKernel witnessTrans) (by norm_num)
      (by norm_num) witnessInit.toMeasure (witnessPolicy θ) (witnessPolicy_measurable θ)
  have hadv_bd := abs_advantage_le (R := 1) (γ := 1 / 2) (pmfKernel witnessTrans)
    (by norm_num) (by norm_num) (fun s a ↦ witness_joint_assumptions_satisfied.1 s a |>.1)
    (fun s a ↦ witness_joint_assumptions_satisfied.1 s a |>.2)
    witnessReward_measurable (witnessPolicy θ) (witnessPolicy_measurable θ)
  have hscore_bd := witness_joint_assumptions_satisfied.2.2.1 θ
  have hf_bd : ∀ p : Fin 2 × Fin 4,
      ‖advantage (pmfKernel witnessTrans) witnessReward (1 / 2) (witnessPolicy θ) p.1 p.2 •
        witnessScore θ p.1 p.2‖ ≤ 2 := fun p ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    have h1 := hadv_bd p.1 p.2
    norm_num at h1
    exact (mul_le_mul h1 (hscore_bd p.1 p.2) (norm_nonneg _) (by norm_num)).trans_eq (mul_one _)
  rw [mdpPolicyGrad_def, policyGradFromVisitation_def,
    integral_visitationMeasure_eq_state (pmfKernel witnessTrans) (by norm_num) (by norm_num)
      witnessInit.toMeasure (witnessPolicy θ) (witnessPolicy_measurable θ)
      (Measurable.of_discrete).stronglyMeasurable hf_bd,
    integral_fintype .of_finite]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, Fin.sum_univ_four,
    witnessScore_apply, witnessPolicy_toReal, trigProb_zero, trigProb_one, trigProb_two,
    trigProb_three, trigDeriv_zero, trigDeriv_one, trigDeriv_two, trigDeriv_three, hcos]
  norm_num
  linear_combination (-(1 / 4 : ℝ) *
    (stateVisitationMeasure (pmfKernel witnessTrans) (1 / 2) witnessInit.toMeasure
      (witnessPolicy θ)).real {0} * Real.sin (WithLp.ofLp θ 0)) * hQ_diff

/-- Counterexample to Lemma A.1 (`\label{lemma:j_value}`, Eq. (23), `main.tex:724`) on the
genuine trigonometric MDP satisfying Assumptions 4.1 (`G = 1, M = 4, r ∈ [0, 1]`) and 4.2
(`F ≽ (1/48) I`): at `θ₁ = (π/2, π/2)` and `θ₂ = (-π/2, -π/2)`, `J(θ₁) = J(θ₂)` so
`L_J * ‖J(θ₁) - J(θ₂)‖ = 0`, whereas `‖∇ J(θ₁) - ∇ J(θ₂)‖ ≥ 1 / 8 > 0`. -/
theorem errata_lemma_j_value_rhs_counterexample :
    ∃ (θ₁ θ₂ : Euc 2),
      let J := fun θ ↦ expectedReturn (pmfKernel witnessTrans) witnessReward (1 / 2)
        witnessInit.toMeasure (witnessPolicy θ)
      let gradJ := fun θ ↦ mdpPolicyGrad (pmfKernel witnessTrans) witnessReward (1 / 2)
        witnessInit.toMeasure (witnessPolicy θ) (witnessScore θ)
      let LJ := smoothnessConst 4 1 1 (1 / 2)
      J θ₁ = J θ₂ ∧ LJ * ‖J θ₁ - J θ₂‖ < ‖gradJ θ₁ - gradJ θ₂‖ := by
  let θ₁ : Euc 2 := WithLp.toLp 2 (fun _ : Fin 2 ↦ Real.pi / 2)
  let θ₂ : Euc 2 := WithLp.toLp 2 (fun _ : Fin 2 ↦ -(Real.pi / 2))
  refine ⟨θ₁, θ₂, ?_⟩
  dsimp only
  have hcos1 : ∀ s, Real.cos (WithLp.ofLp θ₁ s) = 0 := fun _ ↦ Real.cos_pi_div_two
  have hcos2 : ∀ s, Real.cos (WithLp.ofLp θ₂ s) = 0 := fun _ ↦ by
    simp [θ₂, Real.cos_neg, Real.cos_pi_div_two]
  have hJ_eq : expectedReturn (pmfKernel witnessTrans) witnessReward (1 / 2)
      witnessInit.toMeasure (witnessPolicy θ₁) =
      expectedReturn (pmfKernel witnessTrans) witnessReward (1 / 2)
        witnessInit.toMeasure (witnessPolicy θ₂) := by
    simp only [expectedReturn_def, stateValue_def,
      witness_stepExpectedReward_quarter hcos1, witness_stepExpectedReward_quarter hcos2]
  have hsv1 := witness_stateVisitation_ge θ₁ 0
  have hsv2 := witness_stateVisitation_ge θ₂ 0
  have hg1 : WithLp.ofLp (mdpPolicyGrad (pmfKernel witnessTrans) witnessReward (1 / 2)
      witnessInit.toMeasure (witnessPolicy θ₁) (witnessScore θ₁)) 0 ≤ -(1 / 16 : ℝ) := by
    rw [witness_grad_coord0_of_cos_zero hcos1]
    simp only [θ₁, Real.sin_pi_div_two, mul_one]
    linarith
  have hg2 : (1 / 16 : ℝ) ≤ WithLp.ofLp (mdpPolicyGrad (pmfKernel witnessTrans) witnessReward
      (1 / 2) witnessInit.toMeasure (witnessPolicy θ₂) (witnessScore θ₂)) 0 := by
    rw [witness_grad_coord0_of_cos_zero hcos2]
    simp only [θ₂, Real.sin_neg, Real.sin_pi_div_two, mul_neg, mul_one]
    linarith
  refine ⟨hJ_eq, ?_⟩
  rw [hJ_eq, sub_self, norm_zero, mul_zero]
  have hcoord := PiLp.norm_apply_le (mdpPolicyGrad (pmfKernel witnessTrans) witnessReward (1 / 2)
    witnessInit.toMeasure (witnessPolicy θ₁) (witnessScore θ₁) -
    mdpPolicyGrad (pmfKernel witnessTrans) witnessReward (1 / 2) witnessInit.toMeasure
      (witnessPolicy θ₂) (witnessScore θ₂)) 0
  rw [PiLp.sub_apply, Real.norm_eq_abs, abs_of_neg (by linarith)] at hcoord
  linarith

/-- Counterexample to the concave quadratic loss sign in Eqs. (24)/(26) (`main.tex:740,759`):
the negated objective `⟪w, g⟫ - ⟪w, matVec F w⟫` is unbounded below for positive definite `F`
and admits no global minimizer, whereas `npgQuadLoss F g w = (1/2) * ⟪w, F w⟫ - ⟪w, g⟫` has
unique minimizer `exactNpgDir F g`. -/
theorem errata_eq24_concave_npg_loss_unbounded_below :
    ∀ B : ℝ, ∃ w : Euc 2, ⟪w, (0 : Euc 2)⟫ - ⟪w, matVec (1 : Mat 2) w⟫ < B := by
  intro B
  let r : ℝ := max 1 (|B| + 1)
  refine ⟨r • EuclideanSpace.single 0 1, ?_⟩
  rw [inner_zero_right, zero_sub, one_matVec, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, EuclideanSpace.inner_single_left, conj_trivial, ofLp_single_fin2]
  simp only [↓reduceIte, mul_one]
  have hr1 : 1 ≤ r := le_max_left _ _
  have hrB : |B| + 1 ≤ r := le_max_right _ _
  nlinarith [le_abs_self B, neg_le_abs B]

/-- Counterexample to the primal-only one-step ADMM contraction claimed in Appendix A Eq. (27)
(`main.tex:767`): with `N = 2`, `d = 2`, `μ_F = 1 ≤ G^2 = 4`, `H_0 = I`, `H_1 = 2I`, `g_i = 0`,
and zero-sum duals `λ = ![e₀, -e₀]` starting at `y^0 = ŵ = 0`, one step produces
`‖y^1 - ŵ‖^2 = 1 / 3600 > 0 = (1 - μ_F / G^2) * ‖y^0 - ŵ‖^2`. -/
theorem errata_eq27_primal_only_contraction_counterexample :
    let μF : ℝ := 1; let G : ℝ := 2
    let H : Fin 2 → Mat 2 := ![1, (2 : ℝ) • 1]
    let g : Fin 2 → Euc 2 := 0
    let e0 : Euc 2 := EuclideanSpace.single 0 1
    let st0 : FedNpgAdmmIterate (Fin 2) 2 := { theta := 0, y := 0, yi := 0, lam := ![e0, -e0] }
    let wHat := matVec (∑ i : Fin 2, H i)⁻¹ (∑ i : Fin 2, g i)
    let st1 := fedNpgAdmmConstStep H g (G ^ 2) 1 st0
    (∀ i, (H i).PosSemidef ∧ (∀ v, μF * ‖v‖ ^ 2 ≤ ⟪v, matVec (H i) v⟫) ∧
      (∀ v, ⟪v, matVec (H i) v⟫ ≤ G ^ 2 * ‖v‖ ^ 2)) ∧
      st0.y = serverUpdate st0.yi ∧ ∑ i : Fin 2, st0.lam i = 0 ∧
      (1 - μF / G ^ 2) * ‖st0.y - wHat‖ ^ 2 < ‖st1.y - wHat‖ ^ 2 := by
  intro μF G H g e0 st0 wHat st1
  have hH_psd : ∀ i : Fin 2, (H i).PosSemidef := fun i ↦ by
    fin_cases i
    · exact Matrix.PosSemidef.one
    · exact Matrix.PosSemidef.one.smul (by norm_num)
  have hH_low : ∀ i v, μF * ‖v‖ ^ 2 ≤ ⟪v, matVec (H i) v⟫ := fun i v ↦ by
    fin_cases i
    · simp [H, μF]
    · simp only [Fin.mk_one, H, Matrix.cons_val_one, Matrix.cons_val_zero, smul_matVec, one_matVec,
        inner_smul_right, real_inner_self_eq_norm_sq, μF]
      nlinarith [sq_nonneg ‖v‖]
  have hH_high : ∀ i v, ⟪v, matVec (H i) v⟫ ≤ G ^ 2 * ‖v‖ ^ 2 := fun i v ↦ by
    fin_cases i
    · simp only [Fin.zero_eta, H, Matrix.cons_val_zero, one_matVec, real_inner_self_eq_norm_sq, G]
      nlinarith [sq_nonneg ‖v‖]
    · simp only [Fin.mk_one, H, Matrix.cons_val_one, Matrix.cons_val_zero, smul_matVec, one_matVec,
        inner_smul_right, real_inner_self_eq_norm_sq, G]
      nlinarith [sq_nonneg ‖v‖]
  have hy0 : st0.y = serverUpdate st0.yi := by
    simp [st0, serverUpdate_def]
  have hlam0 : ∑ i : Fin 2, st0.lam i = 0 := by
    rw [Fin.sum_univ_two]; simp [st0]
  have hwHat : wHat = 0 := by
    dsimp only [wHat]; simp [g]
  have hinv5 : ((1 : Mat 2) + (4 : ℝ) • 1)⁻¹ = (1 / 5 : ℝ) • 1 := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j; simp; ring
  have hinv6 : ((2 : ℝ) • (1 : Mat 2) + (4 : ℝ) • 1)⁻¹ = (1 / 6 : ℝ) • 1 := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j; simp; ring
  have hy1 : st1.y = (-(1 / 60 : ℝ)) • e0 := by
    dsimp only [st1]
    rw [fedNpgAdmmConstStep_y, serverUpdate_def, Fin.sum_univ_two]
    simp only [st0, dualUpdate_def, agentUpdate_def, H, g, G, Pi.zero_apply, sub_zero, smul_zero,
      add_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [hinv5, hinv6, smul_matVec, one_matVec, matVec_neg, smul_neg]
    module
  refine ⟨fun i ↦ ⟨hH_psd i, hH_low i, hH_high i⟩, hy0, hlam0, ?_⟩
  rw [hwHat, hy1, sub_zero, sub_zero, show st0.y = 0 from rfl, norm_zero, norm_smul,
    norm_single_fin2, Real.norm_eq_abs, mul_one]
  norm_num

/-- Counterexample to the omitted Lyapunov multiplier on `γ_k` in Appendix A Eq. (35)
(`\label{eq:error_decrease}`, `main.tex:836`): for the `1`-smooth objective `J θ = -(1/2) ‖θ‖^2`
with `μ_F = 1, G = 2, η = 1/16, L_J = 1`, `Ψ_{k+1}` violates `Ψ_{k+1} ≥ Ψ_k + ... - γ_k`
(and `γ_k < C_Φ * γ_k = 264 * γ_k`). -/
theorem errata_error_decrease_missing_factor_counterexample :
    let μF : ℝ := 1; let G : ℝ := 2; let η : ℝ := 1 / 16; let LJ : ℝ := 1
    let J : Euc 2 → ℝ := fun θ ↦ -(1 / 2 : ℝ) * ‖θ‖ ^ 2
    let gradJ : Euc 2 → Euc 2 := fun θ ↦ -θ
    let e0 : Euc 2 := EuclideanSpace.single 0 1
    let yCurr := e0; let wHatCurr := e0
    let θPrev : Euc 2 := 0; let θStarPrev : Euc 2 := 0
    let θCurr : Euc 2 := θPrev + η • yCurr
    let θStarCurr : Euc 2 := θPrev + η • exactNpgDir (1 : Mat 2) (gradJ θPrev)
    let Φ := lyapunovWeight μF G η LJ
    let γk := gammaNoiseTerm μF G η (‖gradJ θPrev‖ ^ 2) (‖(0 : Euc 2)‖ ^ 2) (‖0 - wHatCurr‖ ^ 2)
    TauCeti.HasLipschitzGrad LJ J gradJ ∧
      ‖yCurr - wHatCurr‖ ^ 2 ≤ admmContractionRate μF G * ‖(0 : Euc 2) - wHatCurr‖ ^ 2 ∧
      lyapunovPotential J Φ θCurr θStarCurr <
        lyapunovPotential J Φ θPrev θStarPrev +
          (η / (2 * G ^ 2) - LJ * η ^ 2 / μF ^ 2) * ‖gradJ θPrev‖ ^ 2 - γk ∧
      γk < lyapunovCoeff μF G η LJ * γk := by
  intro μF G η LJ J gradJ e0 yCurr wHatCurr θPrev θStarPrev θCurr θStarCurr Φ γk
  have hhalf := TauCeti.hasLipschitzGrad_half_norm_sq (E := Euc 2)
  have hL : TauCeti.HasLipschitzGrad LJ J gradJ := by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨by norm_num [LJ], fun θ ↦ ?_, fun θ₁ θ₂ ↦ ?_⟩
    · have hd := (hhalf.hasFDerivAt θ).neg
      have hfun : (-(fun x : Euc 2 ↦ ‖x‖ ^ 2 / 2)) = J := by
        ext x; simp only [Pi.neg_apply, J]; ring
      rw [hfun, ← map_neg (innerSL ℝ)] at hd
      exact hd
    · dsimp only [gradJ, LJ]
      rw [show -θ₁ - -θ₂ = -(θ₁ - θ₂) by abel, norm_neg, one_mul]
  have hadmm : ‖yCurr - wHatCurr‖ ^ 2 ≤
      admmContractionRate μF G * ‖(0 : Euc 2) - wHatCurr‖ ^ 2 := by
    simp [yCurr, wHatCurr, admmContractionRate_def, μF, G]; norm_num
  have hΦ : Φ = 231 := by
    dsimp only [Φ]; rw [lyapunovWeight_def, lyapunovContractionRate_def]
    norm_num [μF, G, η, LJ]
  have hC : lyapunovCoeff μF G η LJ = 264 := by
    rw [lyapunovCoeff_eq (by norm_num) (by norm_num)]; norm_num [μF, G, η, LJ]
  have he0_norm : ‖e0‖ = 1 := norm_single_fin2 0
  have hΨ_curr : lyapunovPotential J Φ θCurr θStarCurr = -(463 / 512 : ℝ) := by
    rw [lyapunovPotential_def, hΦ]
    simp only [J, gradJ, θCurr, θStarCurr, θPrev, yCurr, exactNpgDir_def, neg_zero, matVec_zero,
      smul_zero, zero_add, sub_zero, norm_smul, he0_norm, mul_one, Real.norm_eq_abs]
    norm_num [η]
  have hΨ_prev : lyapunovPotential J Φ θPrev θStarPrev = 0 := by
    simp [lyapunovPotential_def, J, θPrev, θStarPrev]
  have hγ_eq : γk = 22515 / 57344 := by
    dsimp only [γk]
    rw [gammaNoiseTerm_def, youngConst_def, admmContractionRate_def]
    simp [gradJ, θPrev, wHatCurr, he0_norm, μF, G, η]
    norm_num
  refine ⟨hL, hadmm, ?_, ?_⟩
  · rw [hΨ_curr, hΨ_prev, hγ_eq]; simp [gradJ, θPrev]; norm_num
  · rw [hC, hγ_eq]; norm_num

/-- Counterexample to the closed-form iteration formula in Theorem 4.3 (Eq. (21), `main.tex:424`)
and Appendix A Eq. (37) (`main.tex:855`): for valid parameters `G = 2, μ_F = 3, L_J = 10`
(`0 < μ_F ≤ G^2 = 4`), `eps = 1/10`, and `Δ = 1`, the displayed formula evaluates strictly
below zero (`-649520 / 73 < 0`). -/
theorem errata_iteration_formula_neg_denom_counterexample :
    ∃ (G μF LJ eps Δ : ℝ), 0 < μF ∧ μF ≤ G ^ 2 ∧ 0 < LJ ∧ 0 < eps ∧ 0 < Δ ∧
      (Δ * (56 * G ^ 2 + LJ) ^ 2 * 16 * G ^ 2 + 28 * G ^ 2 * μF ^ 3) /
        ((56 * G ^ 2 + LJ - 56 * G ^ 2 * μF) * μF ^ 2 * eps) < 0 := by
  refine ⟨2, 3, 10, 1 / 10, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

/-- Exact `(1 - γ)⁻⁴` lower bound on `fedNpgAdmmIterConst` when `R > 0`, refuting the paper's
claimed `O((1 - γ)⁻² ε⁻¹)` iteration complexity exponent (Theorem 4.3, `main.tex:424,855`). -/
theorem errata_iterConst_gamma_fourth_lower_bound {M G R γ μF E0 : ℝ}
    (hM : 0 ≤ M) (hG : 0 < G) (hR : 0 < R) (hγ1 : γ < 1) (hμF : 0 < μF) (hE0 : 0 ≤ E0) :
    128 * G ^ 6 * R ^ 2 / (μF ^ 2 * (1 - γ) ^ 4) ≤ fedNpgAdmmIterConst M G R γ μF E0 := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  set LJ := smoothnessConst M G R γ
  set Lw := npgDirLipschitzConst M G R γ μF
  set η := fedNpgAdmmStepsize μF G LJ Lw
  set D := 8 * G ^ 2 * (7 * G ^ 2 + LJ) + 32 * μF * G ^ 2 * Lw + 90 * G ^ 4 * Lw
  have hLJ : 2 * G ^ 2 * R / (1 - γ) ^ 3 ≤ LJ := by
    dsimp only [LJ]; rw [smoothnessConst_def]
    linarith [div_nonneg (mul_nonneg hM hR.le) (sq_nonneg (1 - γ))]
  have hLw : 0 ≤ Lw := npgDirLipschitzConst_nonneg hM hG.le hR.le hγ1 hμF
  have hη : 0 < η := fedNpgAdmmStepsize_pos hμF hG
    (smoothnessConst_nonneg (G := G) hM hR.le hγ1) hLw
  have hD_ge : 8 * G ^ 2 * LJ ≤ D := by
    dsimp only [D]
    have h1 : 0 ≤ 8 * G ^ 2 * (7 * G ^ 2) := by positivity
    have h2 : 0 ≤ 32 * μF * G ^ 2 * Lw := by positivity
    have h3 : 0 ≤ 90 * G ^ 4 * Lw := by positivity
    linarith
  have hR_le : R / (1 - γ) ≤ R / (1 - γ) + (16 * G ^ 4 / μF) * η * E0 := by
    linarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ 16 * G ^ 4 / μF) hη.le) hE0]
  have hη_eq : η = μF ^ 2 / D := fedNpgAdmmStepsize_def μF G LJ Lw
  rw [fedNpgAdmmIterConst_def]; dsimp only
  set num := 8 * G ^ 2 * (R / (1 - γ) + (16 * G ^ 4 / μF) * η * E0)
  change _ ≤ num / η
  have hrewrite : num / η = num * D / μF ^ 2 := by
    rw [hη_eq, div_div_eq_mul_div]
  rw [hrewrite, le_div_iff₀ (sq_pos_of_pos hμF)]
  calc (128 * G ^ 6 * R ^ 2 / (μF ^ 2 * (1 - γ) ^ 4)) * μF ^ 2
      = (8 * G ^ 2 * (R / (1 - γ))) * (8 * G ^ 2 * (2 * G ^ 2 * R / (1 - γ) ^ 3)) := by
        field_simp [hμF.ne', h1γ.ne']; ring
    _ ≤ num * D := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hR_le (by positivity))
          (hD_ge.trans' (mul_le_mul_of_nonneg_left hLJ (by positivity)))
          (by positivity) (by positivity)

/-- Direct asymptotic counterexample to the claimed `O((1 - γ)⁻² ε⁻¹)` rate of the displayed
Eq. (21) / Eq. (37) iteration formula (`main.tex:424,855`): even in the positive-denominator regime
`G = 1, M = 0, R = 1, μ_F = 1/2, ε = 1` with `Δ(γ) = 1 / (1 - γ)` and
`L_J(γ) = smoothnessConst 0 1 1 γ = 2 / (1 - γ)³`, the displayed formula exceeds `C / (1 - γ)²`
for every constant `C` as `γ → 1⁻`. -/
theorem errata_eq21_gamma_exponent_counterexample :
    ∀ C : ℝ, ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧
      let LJ := smoothnessConst 0 1 1 γ
      let Δ := 1 / (1 - γ)
      let μF : ℝ := 1 / 2
      C / (1 - γ) ^ 2 <
        (Δ * (56 + LJ) ^ 2 * 16 + 28 * μF ^ 3) / ((56 + LJ - 56 * μF) * μF ^ 2) := by
  intro C
  set t : ℝ := min (1 / 2) (1 / (max 1 (|C| + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_le_inv : t ≤ 1 / (max 1 (|C| + 1)) := min_le_right _ _
  refine ⟨1 - t, by linarith, by linarith, ?_⟩
  dsimp only
  have h1γ : 1 - (1 - t) = t := by ring
  rw [smoothnessConst_def, h1γ]
  have hLJ_eq : 0 * 1 / t ^ 2 + 2 * 1 ^ 2 * 1 / t ^ 3 = 2 / t ^ 3 := by ring
  rw [hLJ_eq]
  have hden_pos : 0 < (56 + 2 / t ^ 3 - 56 * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ 2 := by
    have : 0 < 2 / t ^ 3 := by positivity
    nlinarith
  have h56_pos : 0 < 56 + 2 / t ^ 3 := by positivity
  have hstep1 : 128 / t ^ 4 ≤
      (1 / t * (56 + 2 / t ^ 3) ^ 2 * 16 + 28 * (1 / 2 : ℝ) ^ 3) /
        ((56 + 2 / t ^ 3 - 56 * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ 2) := by
    rw [le_div_iff₀ hden_pos]
    have hnum_ge : 128 / t ^ 4 * ((56 + 2 / t ^ 3 - 56 * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ 2) ≤
        1 / t * (56 + 2 / t ^ 3) ^ 2 * 16 := by
      have hlj : 2 / t ^ 3 ≤ 56 + 2 / t ^ 3 := by linarith
      have hid : 128 / t ^ 4 * ((56 + 2 / t ^ 3 - 56 * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ 2) =
          1 / t * (2 / t ^ 3) * (56 + 2 / t ^ 3 - 56 * (1 / 2 : ℝ)) * 16 := by ring
      rw [hid]
      have h1 : 1 / t * (2 / t ^ 3) * (56 + 2 / t ^ 3 - 56 * (1 / 2 : ℝ)) ≤
          1 / t * (56 + 2 / t ^ 3) * (56 + 2 / t ^ 3) := by
        have hpos1 : 0 < 1 / t := by positivity
        have hpos2 : 0 < 56 + 2 / t ^ 3 - 56 * (1 / 2 : ℝ) := by
          have : 0 < 2 / t ^ 3 := by positivity
          linarith
        nlinarith [mul_le_mul_of_nonneg_left hlj hpos1.le]
      nlinarith
    linarith
  have hC_lt : C < 128 / t ^ 2 := by
    have hmax : max 1 (|C| + 1) ≤ 1 / t := by
      rw [le_div_iff₀ ht_pos]
      have h1 := (le_div_iff₀ (by positivity : 0 < max 1 (|C| + 1))).mp ht_le_inv
      linarith
    have hinv_ge1 : 1 ≤ 1 / t := (le_max_left _ _).trans hmax
    have hC_lt_inv : C < 1 / t := by
      have h1 : |C| + 1 ≤ 1 / t := (le_max_right _ _).trans hmax
      linarith [le_abs_self C]
    have hsq : 1 / t ≤ 1 / t ^ 2 := by
      rw [show (1 / t ^ 2 : ℝ) = (1 / t) * (1 / t) by ring]
      nlinarith
    have h128 : 1 / t ^ 2 ≤ 128 / t ^ 2 :=
      div_le_div_of_nonneg_right (by norm_num) (sq_nonneg t)
    linarith
  have hstrict : C / t ^ 2 < 128 / t ^ 4 := by
    rw [show (128 / t ^ 4 : ℝ) = (128 / t ^ 2) / t ^ 2 by ring]
    exact div_lt_div_of_pos_right hC_lt (sq_pos_of_pos ht_pos)
  exact hstrict.trans_le hstep1

/-- Counterexample showing why 1-step ADMM dual-disagreement error (`admmStatError`) does not
achieve linear `1 / N` agent speedup: for every `m ≥ 1` (`N = 2 m` agents) in dimension `d = 1`
with `G = 1`, `H_i = I`, and balanced zero-sum local gradients `g_i = ±e_0`, the global NPG
direction has zero error (`ŵ = w_⋆ = 0`), yet the primal-dual residual satisfies
`admmStatError 1 H g 0 = 1` independently of `N`. Running `T = O((G²/μ_F) log(1/((1-γ)ε)))`
inner ADMM rounds (`fednpg_admm_mdp_sample_complexity`) eliminates this residual and restores
linear `1 / N` speedup. -/
theorem errata_onestep_admm_stat_error_no_agent_speedup (m : ℕ) (hm : 1 ≤ m) :
    let H : Fin (2 * m) → Mat 1 := fun _ ↦ 1
    let g : Fin (2 * m) → Euc 1 :=
      fun i ↦ if i.val < m then EuclideanSpace.single 0 1 else -(EuclideanSpace.single 0 1)
    (∑ i : Fin (2 * m), g i = 0) ∧
      (∀ i v, 1 * ‖v‖ ^ 2 ≤ ⟪v, matVec (H i) v⟫ ∧ ⟪v, matVec (H i) v⟫ ≤ 1 ^ 2 * ‖v‖ ^ 2) ∧
      admmStatError 1 H g 0 = 1 := by
  intro H g
  have h2m_pos : 0 < 2 * m := by omega
  have : Nonempty (Fin (2 * m)) := ⟨⟨0, h2m_pos⟩⟩
  have h0_val : WithLp.ofLp (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 := by
    have h := EuclideanSpace.inner_single_left (0 : Fin 1) (1 : ℝ) (EuclideanSpace.single 0 1)
    have horth := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
    rw [conj_trivial, one_mul, real_inner_self_eq_norm_sq, horth, one_pow] at h
    exact h.symm
  have hsum_g : ∑ i : Fin (2 * m), g i = 0 := by
    ext j
    fin_cases j
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_zero, Pi.zero_apply]
    have hsplit : (Finset.univ : Finset (Fin (2 * m))) =
        (Finset.univ.filter (fun i : Fin (2 * m) ↦ i.val < m)) ∪
        (Finset.univ.filter (fun i : Fin (2 * m) ↦ ¬i.val < m)) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      exact em _
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin (2 * m) ↦ i.val < m))
        (Finset.univ.filter (fun i : Fin (2 * m) ↦ ¬i.val < m)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    rw [hsplit, Finset.sum_union hdisj]
    have hcard1 : (Finset.univ.filter (fun i : Fin (2 * m) ↦ i.val < m)).card = m := by
      have heq : Finset.univ.filter (fun i : Fin (2 * m) ↦ i.val < m) =
          Finset.univ.image (fun j : Fin m ↦ (⟨j.val, by omega⟩ : Fin (2 * m))) := by
        ext ⟨k, hk⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hlt; exact ⟨⟨k, hlt⟩, rfl⟩
        · rintro ⟨⟨j, hj⟩, hEq⟩; cases hEq; exact hj
      rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (Fin.mk.inj h)),
        Finset.card_univ, Fintype.card_fin]
    have hcard2 : (Finset.univ.filter (fun i : Fin (2 * m) ↦ ¬i.val < m)).card = m := by
      have htot := Finset.card_union_of_disjoint hdisj
      rw [← hsplit, Finset.card_univ, Fintype.card_fin, hcard1] at htot
      omega
    have hs1 : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) ↦ i.val < m), WithLp.ofLp (g i) 0 =
        (m : ℝ) := by
      have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin (2 * m) ↦ i.val < m),
          WithLp.ofLp (g i) 0 = (1 : ℝ) := fun i hi ↦ by
        have hlt : i.val < m := (Finset.mem_filter.mp hi).2
        simp only [g, hlt, ↓reduceIte, h0_val]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard1, nsmul_eq_mul, mul_one]
    have hs2 : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) ↦ ¬i.val < m), WithLp.ofLp (g i) 0 =
        -(m : ℝ) := by
      have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin (2 * m) ↦ ¬i.val < m),
          WithLp.ofLp (g i) 0 = (-1 : ℝ) := fun i hi ↦ by
        have hge : ¬i.val < m := (Finset.mem_filter.mp hi).2
        simp only [g, hge, ↓reduceIte, WithLp.ofLp_neg, Pi.neg_apply, h0_val]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard2, nsmul_eq_mul]; ring
    change (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) ↦ i.val < m), WithLp.ofLp (g i) 0) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) ↦ ¬i.val < m), WithLp.ofLp (g i) 0) = 0
    rw [hs1, hs2]; ring
  have hcurv : ∀ i v, 1 * ‖v‖ ^ 2 ≤ ⟪v, matVec (H i) v⟫ ∧ ⟪v, matVec (H i) v⟫ ≤ 1 ^ 2 * ‖v‖ ^ 2 :=
    fun _ v ↦ by
      dsimp only [H]; rw [one_matVec, real_inner_self_eq_norm_sq]; constructor <;> linarith
  refine ⟨hsum_g, hcurv, ?_⟩
  rw [admmStatError_def, hsum_g, matVec_zero, admmPrimalDualError_def]
  have hnorm_g : ∀ i : Fin (2 * m),
      ‖(0 : Euc 1) - admmOptimalDual H g 0 i‖ ^ 2 = 1 := fun i ↦ by
    rw [admmOptimalDual_def, matVec_zero, sub_zero, zero_sub, norm_neg]
    have h1 : ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
    dsimp only [g]; split_ifs
    · rw [h1, one_pow]
    · rw [norm_neg, h1, one_pow]
  have hsum_norm : ∑ i : Fin (2 * m), ‖(0 : Euc 1) - admmOptimalDual H g 0 i‖ ^ 2 =
      ((2 * m : ℕ) : ℝ) := by
    simp_rw [hnorm_g, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  simp only [sub_self, norm_zero, zero_pow two_ne_zero, add_zero, Pi.zero_apply, Fintype.card_fin]
  rw [hsum_norm]
  have h2m_ne : ((2 * m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h2m_pos.ne'
  field_simp [h2m_ne]

/-- Counterexample showing why unregularized empirical Fisher matrices cannot satisfy a uniform
pointwise lower bound `μHat > 0` on `d = 2` i.i.d. product spaces (`\label{lemma:sample_complexity}`
in Appendix A): for every `N ≥ 1` and `B ≥ 1`, under i.i.d. uniform coordinate scores on `Fin 2`,
the population Fisher matrix satisfies `FTrue = (1 / 2) I ≽ (1 / 2) I`, yet the all-zero outcome
`ω₀` has strictly positive measure `prob {ω₀} = (1 / 2)^(N B) > 0` and rank-1 singular
unregularized empirical Fisher (`⟪e_0, F̂(ω₀) e_0⟫ = 1` and `⟪e_1, F̂(ω₀) e_1⟫ = 0`). Vanishing
ridge damping `dampedReg G N B` (`FisherConcentration.lean`) repairs Lemma A.2 unconditionally. -/
theorem errata_unregularized_fisher_rank_deficiency (N B : ℕ) (hN : 0 < N) (hB : 0 < B) :
    let q : Measure (Fin 2) := witnessInit.toMeasure
    let prob := iidProdMeasure (κ := Fin N × Fin B) q
    let sVec : (Fin N × Fin B → Fin 2) → Fin N → Fin B → Euc 2 :=
      fun ω i b ↦ EuclideanSpace.single (ω (i, b)) (1 : ℝ)
    let FTrue : Mat 2 :=
      Matrix.of fun r c ↦ ∫ a : Fin 2, sampleFisherMatrix (EuclideanSpace.single a (1 : ℝ)) r c ∂q
    (∀ v : Euc 2, (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ ⟪v, matVec FTrue v⟫) ∧
      ∃ ω : Fin N × Fin B → Fin 2, 0 < prob {ω} ∧
        ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
          matVec (fedEmpiricalFisher 0 sVec ω)
            (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))⟫ = 1 ∧
        ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
          matVec (fedEmpiricalFisher 0 sVec ω)
            (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))⟫ = 0 := by
  intro q prob sVec FTrue
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hFTrue_eq : FTrue = (1 / 2 : ℝ) • (1 : Mat 2) := by
    ext r c
    dsimp only [FTrue]
    rw [Matrix.of_apply, integral_fintype .of_finite]
    have hq_real : ∀ a : Fin 2, q.real {a} = 1 / 2 := fun a ↦ by
      rw [measureReal_def, PMF.toMeasure_apply_singleton _ a (MeasurableSet.singleton a),
        witnessInit_toReal]
    simp_rw [smul_eq_mul, hq_real, ← Finset.mul_sum]
    fin_cases r <;> fin_cases c <;> simp [sampleFisherMatrix_def]
  have hFTrue : ∀ v : Euc 2, ⟪v, matVec FTrue v⟫ = (1 / 2 : ℝ) * ‖v‖ ^ 2 := fun v ↦ by
    rw [hFTrue_eq, smul_matVec, one_matVec, inner_smul_right, real_inner_self_eq_norm_sq]
  refine ⟨fun v ↦ (hFTrue v).ge, fun _ ↦ 0, ?_, ?_, ?_⟩
  · dsimp only [prob]
    rw [iidProdMeasure_def, Measure.pi_singleton, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro _ _
    dsimp only [q]
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), witnessInit_apply]
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
    rw [fedEmpiricalFisher_def, smul_matVec, sum_matVec, inner_smul_right, inner_sum]
    have hone : ∀ i : Fin N, ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
        matVec (agentEmpiricalFisher 0 sVec (fun _ ↦ 0) i)
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))⟫ = 1 := fun i ↦ by
      rw [agentEmpiricalFisher_def, zero_smul, add_zero, smul_matVec, sum_matVec,
        inner_smul_right, inner_sum]
      have hterm : ∀ b : Fin B, ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
          matVec (sampleFisherMatrix (sVec (fun _ ↦ 0) i b))
            (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))⟫ = 1 := fun b ↦ by
        rw [inner_sampleFisherMatrix_eq]; dsimp only [sVec]
        rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul, ofLp_single_fin2]; simp
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ hB_ne
    simp_rw [hone, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hN_ne
  · rw [fedEmpiricalFisher_def, smul_matVec, sum_matVec, inner_smul_right, inner_sum]
    have hzero : ∀ i : Fin N, ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
        matVec (agentEmpiricalFisher 0 sVec (fun _ ↦ 0) i)
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))⟫ = 0 := fun i ↦ by
      rw [agentEmpiricalFisher_def, zero_smul, add_zero, smul_matVec, sum_matVec,
        inner_smul_right, inner_sum]
      have hterm : ∀ b : Fin B, ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
          matVec (sampleFisherMatrix (sVec (fun _ ↦ 0) i b))
            (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))⟫ = 0 := fun b ↦ by
        rw [inner_sampleFisherMatrix_eq]; dsimp only [sVec]
        rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul, ofLp_single_fin2]; simp
      simp_rw [hterm, Finset.sum_const_zero, mul_zero]
    simp_rw [hzero, Finset.sum_const_zero, mul_zero]

/-! ### Case-2 disproofs for multi-step ADMM communication reduction -/

/-- General MDP Case-2 disproof of the multi-step ADMM communication-reduction claims in
Theorem 4.3 (`\label{fednpg_admm_converge_rate}`, `main.tex:424`) and Table 1: under Assumptions
4.1–4.2 (`‖score‖ ≤ G` and `F(θ) ≽ μ_F I` on `Euc d`), the trace-spectral constraint
`d * μ_F ≤ G^2` forces any `T` satisfying the logarithmic inner-round sufficiency bound
`T ≥ (72 * G^2 / μ_F) * log(max 1 (fedNpgAdmmInnerRoundsConst G R γ μ_F / ε))` to satisfy
`¬ (2 * T < 1 + d)` and `fedNpgTotalCommPerAgent K d ≤ fedNpgAdmmTotalCommPerAgent K T d` whenever
`ε ≤ 413 * G^2 * R^2 / (1 - γ)^4`, and strictly
`fedNpgTotalCommPerAgent K d < fedNpgAdmmTotalCommPerAgent K T d` whenever
`ε ≤ 100 * G^2 * R^2 / (1 - γ)^4` and `0 < K`. -/
theorem errata_multistep_comm_reduction_impossible {S A : Type*} [MeasurableSpace S] [Finite A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {d : ℕ}
    (P : ProbabilityTheory.Kernel (S × A) S) [ProbabilityTheory.IsMarkovKernel P]
    {G R γ μF eps : ℝ} (hd : 1 ≤ d) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hR : 0 < R) (hG_pos : 0 < G)
    (hμF : 0 < μF) (heps : 0 < eps) (heps_le : eps ≤ 413 * G ^ 2 * R ^ 2 / (1 - γ) ^ 4)
    (ρ : Measure S) [IsProbabilityMeasure ρ] {π : Euc d → S → PMF A}
    {score : Euc d → S → A → Euc d}
    (hπ_meas : ∀ θ a, Measurable (fun s ↦ (π θ s a).toReal))
    (hscore_meas : ∀ θ a, Measurable (fun s ↦ score θ s a))
    (hG : ∀ θ s a, ‖score θ s a‖ ≤ G)
    (hF_low : ∀ θ (v : Euc d),
      μF * ‖v‖ ^ 2 ≤ ⟪v, matVec (fisherMatrix (visitationMeasure P γ ρ (π θ)) (score θ)) v⟫)
    {K T : ℕ}
    (hT_low : (72 * G ^ 2 / μF) * Real.log (max 1 (fedNpgAdmmInnerRoundsConst G R γ μF / eps)) ≤
      (T : ℝ)) :
    ¬ (2 * T < 1 + d) ∧
      (0 < K → fedNpgTotalCommPerAgent K d ≤ fedNpgAdmmTotalCommPerAgent K T d) ∧
      (eps ≤ 100 * G ^ 2 * R ^ 2 / (1 - γ) ^ 4 → 0 < K →
        fedNpgTotalCommPerAgent K d < fedNpgAdmmTotalCommPerAgent K T d) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hprob : IsProbabilityMeasure (visitationMeasure P γ ρ (π 0)) :=
    isProbabilityMeasure_visitationMeasure P hγ0 hγ1 ρ (π 0) (hπ_meas 0)
  have hdim : (d : ℝ) * μF ≤ G ^ 2 :=
    muF_mul_dim_le_sq (integrable_fisherMatrix_entry_of_forall _ (hscore_meas 0) (hG 0))
      (hG 0) (hF_low 0)
  have hd_le : (d : ℝ) ≤ G ^ 2 / μF := (le_div_iff₀ hμF).mpr hdim
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hG2μ_ge1 : 1 ≤ G ^ 2 / μF := hd_ge1.trans hd_le
  have hG2μ_sq : 1 ≤ (G ^ 2 / μF) ^ 2 := one_le_pow₀ hG2μ_ge1
  set X : ℝ := fedNpgAdmmInnerRoundsConst G R γ μF / eps
  have hX_eq : X = 416 * (G ^ 2 / μF) ^ 2 * (G ^ 2 * R ^ 2 / ((1 - γ) ^ 4 * eps)) := by
    dsimp only [X]
    rw [fedNpgAdmmInnerRoundsConst_def]
    field_simp [hμF.ne', h1γ.ne', heps.ne']
  have hX_ge : (416 / 413 : ℝ) ≤ X := by
    have hfrac : (1 / 413 : ℝ) ≤ G ^ 2 * R ^ 2 / ((1 - γ) ^ 4 * eps) := by
      rw [le_div_iff₀ (mul_pos (pow_pos h1γ 4) heps)]
      have h1 := mul_le_mul_of_nonneg_left heps_le (pow_pos h1γ 4).le
      have hid : (1 - γ) ^ 4 * (413 * G ^ 2 * R ^ 2 / (1 - γ) ^ 4) = 413 * G ^ 2 * R ^ 2 := by
        field_simp [h1γ.ne']
      linarith
    rw [hX_eq]
    calc (416 / 413 : ℝ) = 416 * 1 * (1 / 413) := by norm_num
      _ ≤ 416 * (G ^ 2 / μF) ^ 2 * (G ^ 2 * R ^ 2 / ((1 - γ) ^ 4 * eps)) := by
          gcongr
  have hexp_lt : Real.exp (1 / 144 : ℝ) < 416 / 413 := by
    have h1 : (-1 / 144 : ℝ) + 1 < Real.exp (-1 / 144 : ℝ) :=
      Real.add_one_lt_exp (by norm_num)
    rw [show (-1 / 144 : ℝ) = -(1 / 144 : ℝ) by norm_num, Real.exp_neg] at h1
    have h2 : Real.exp (1 / 144 : ℝ) < 144 / 143 := by
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 143)]
      have hmul := mul_lt_mul_of_pos_left h1 (Real.exp_pos (1 / 144 : ℝ))
      rw [mul_inv_cancel₀ (Real.exp_pos (1 / 144 : ℝ)).ne'] at hmul
      linarith
    linarith [show (144 / 143 : ℝ) < 416 / 413 by norm_num]
  have hlog_gt : (1 / 144 : ℝ) < Real.log (max 1 X) := by
    rw [Real.lt_log_iff_exp_lt (lt_of_lt_of_le zero_lt_one (le_max_left 1 X))]
    exact hexp_lt.trans_le (hX_ge.trans (le_max_right 1 X))
  have hT_gt : (d : ℝ) / 2 < (T : ℝ) := by
    have h1 : (d : ℝ) / 2 = (72 * (d : ℝ)) * (1 / 144) := by ring
    have h2 : (72 * (d : ℝ)) * (1 / 144) ≤ (72 * (G ^ 2 / μF)) * (1 / 144) := by gcongr
    have h3 : (72 * (G ^ 2 / μF)) * (1 / 144) < (72 * (G ^ 2 / μF)) * Real.log (max 1 X) := by
      gcongr
    have h4 : (72 * (G ^ 2 / μF)) * Real.log (max 1 X) =
        (72 * G ^ 2 / μF) * Real.log (max 1 X) := by ring
    linarith
  have hd_lt_2T : d < 2 * T := by
    have hcast : (d : ℝ) < ((2 * T : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.cast_lt.mp hcast
  have h2T_ge : 1 + d ≤ 2 * T := by omega
  refine ⟨by omega, fun hK ↦ ?_, fun heps100 hK ↦ ?_⟩
  · rw [fedNpgTotalCommPerAgent_def, fedNpgAdmmTotalCommPerAgent_def]
    calc K * (d + d ^ 2) = K * ((1 + d) * d) := by ring
      _ ≤ K * ((2 * T) * d) := Nat.mul_le_mul_left K (Nat.mul_le_mul_right d h2T_ge)
      _ = K * T * (2 * d) := by ring
  · have hX_ge100 : (416 / 100 : ℝ) ≤ X := by
      have hfrac : (1 / 100 : ℝ) ≤ G ^ 2 * R ^ 2 / ((1 - γ) ^ 4 * eps) := by
        rw [le_div_iff₀ (mul_pos (pow_pos h1γ 4) heps)]
        have h1 := mul_le_mul_of_nonneg_left heps100 (pow_pos h1γ 4).le
        have hid : (1 - γ) ^ 4 * (100 * G ^ 2 * R ^ 2 / (1 - γ) ^ 4) = 100 * G ^ 2 * R ^ 2 := by
          field_simp [h1γ.ne']
        linarith
      rw [hX_eq]
      calc (416 / 100 : ℝ) = 416 * 1 * (1 / 100) := by norm_num
        _ ≤ 416 * (G ^ 2 / μF) ^ 2 * (G ^ 2 * R ^ 2 / ((1 - γ) ^ 4 * eps)) := by gcongr
    have hexp1_lt : Real.exp (1 : ℝ) < 416 / 100 := by
      have hhalf : Real.exp (1 / 2 : ℝ) < 2 := by
        have h1 : (-1 / 2 : ℝ) + 1 < Real.exp (-1 / 2 : ℝ) := Real.add_one_lt_exp (by norm_num)
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.exp_neg] at h1
        have hmul := mul_lt_mul_of_pos_left h1 (Real.exp_pos (1 / 2 : ℝ))
        rw [mul_inv_cancel₀ (Real.exp_pos (1 / 2 : ℝ)).ne'] at hmul
        linarith
      have hexp1 : Real.exp (1 : ℝ) = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
        rw [← Real.exp_add]; norm_num
      rw [hexp1]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hlog1 : (1 : ℝ) < Real.log (max 1 X) := by
      rw [Real.lt_log_iff_exp_lt (lt_of_lt_of_le zero_lt_one (le_max_left 1 X))]
      exact hexp1_lt.trans_le (hX_ge100.trans (le_max_right 1 X))
    have hT_big : (72 * d : ℕ) < T := by
      have hcast : ((72 * d : ℕ) : ℝ) < (T : ℝ) := by
        push_cast
        have h1 : 72 * (d : ℝ) ≤ (72 * (G ^ 2 / μF)) * 1 := by linarith
        have h2 : (72 * (G ^ 2 / μF)) * 1 < (72 * (G ^ 2 / μF)) * Real.log (max 1 X) := by
          gcongr
        have h3 : (72 * (G ^ 2 / μF)) * Real.log (max 1 X) =
            (72 * G ^ 2 / μF) * Real.log (max 1 X) := by ring
        linarith
      exact Nat.cast_lt.mp hcast
    have h1d_lt_2T : 1 + d < 2 * T := by omega
    rw [fedNpgTotalCommPerAgent_def, fedNpgAdmmTotalCommPerAgent_def]
    calc K * (d + d ^ 2) = K * ((1 + d) * d) := by ring
      _ < K * ((2 * T) * d) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h1d_lt_2T hd) hK
      _ = K * T * (2 * d) := by ring

/-- Standing-hypothesis non-vacuity and concrete Case-2 refutation on the trigonometric MDP
witness (`witnessTrans`, `witnessReward`, `witnessInit`, `witnessPolicy`, `witnessScore`): all
standing and local assumptions (`1 ≤ d`, `γ = 1/2`, `R = 1`, `M = 4`, `G = 1`, `μ_F = 1/48`,
`ε = 1/1000 < ‖∇ J(θ⁰)‖²`, and Assumptions 4.1–4.2) hold unconditionally, and for every `K ≥ 1`
and `T` meeting the inner-round requirement `hT_low`, `¬ (2 * T < 1 + 2)` and
`fedNpgTotalCommPerAgent K 2 < fedNpgAdmmTotalCommPerAgent K T 2`. -/
theorem errata_multistep_comm_reduction_impossible_witness :
    let γ : ℝ := 1 / 2; let R : ℝ := 1; let G : ℝ := 1; let M : ℝ := 4; let μF : ℝ := 1 / 48
    let eps : ℝ := 1 / 1000
    (1 : ℕ) ≤ 2 ∧ (0 : ℝ) ≤ γ ∧ γ < 1 ∧ 0 < R ∧ 0 ≤ M ∧ 0 < G ∧ 0 < μF ∧ 0 < eps ∧
      (∀ s a, 0 ≤ witnessReward s a ∧ witnessReward s a ≤ R) ∧
      (∀ θ s a, ‖witnessScore θ s a‖ ≤ G) ∧
      (∀ θ (v : Euc 2), μF * ‖v‖ ^ 2 ≤ ⟪v, matVec (fisherMatrix (visitationMeasure
        (pmfKernel witnessTrans) γ witnessInit.toMeasure (witnessPolicy θ))
        (witnessScore θ)) v⟫) ∧
      eps < ‖mdpPolicyGrad (pmfKernel witnessTrans) witnessReward γ witnessInit.toMeasure
        (witnessPolicy witnessInitIterate.theta) (witnessScore witnessInitIterate.theta)‖ ^ 2 ∧
      ∀ K T : ℕ,
        (72 * G ^ 2 / μF) * Real.log (max 1 (fedNpgAdmmInnerRoundsConst G R γ μF / eps)) ≤
          (T : ℝ) →
        ¬ (2 * T < 1 + 2) ∧
          (0 < K → fedNpgTotalCommPerAgent K 2 < fedNpgAdmmTotalCommPerAgent K T 2) := by
  intro γ R G M μF eps
  have hj := witness_joint_assumptions_satisfied
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, hj.1, hj.2.2.1, hj.2.2.2.2, ?_, fun K T hT_low ↦ ?_⟩
  · dsimp only [γ, eps]
    linarith [witness_init_grad_norm_sq_ge]
  · have h := errata_multistep_comm_reduction_impossible (K := K) (T := T) (pmfKernel witnessTrans)
      (by norm_num : (1 : ℕ) ≤ 2) (by norm_num : (0 : ℝ) ≤ γ) (by norm_num : γ < 1)
      (by norm_num : 0 < R) (by norm_num : 0 < G) (by norm_num : 0 < μF) (by norm_num : 0 < eps)
      (by dsimp only [γ, R, G, eps]; norm_num) witnessInit.toMeasure witnessPolicy_measurable
      witnessScore_measurable hj.2.2.1 hj.2.2.2.2 hT_low
    exact ⟨h.1, fun hK ↦ h.2.2 (by dsimp only [γ, R, G, eps]; norm_num) hK⟩

end ErrataCounterexamples

end Papers.arxiv_2310_19807
