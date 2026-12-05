module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Botao Hao, Rahul Jain, Tor Lattimore,
   Benjamin Van Roy, Zheng Wen, "Leveraging Demonstrations to Improve Online Learning: Quality
   Matters", arXiv:2302.03319 (v1), https://arxiv.org/abs/2302.03319. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03319.InformedTSGeneralBound
public import Papers.arxiv_2302_03319.GaussianBanditBound
public import Papers.arxiv_2302_03319.InformedTSBanditReduction
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# Final Bayesian Regret Bound and Non-Vacuity Witnesses for Informed Thompson Sampling

Formalizes the prior-dependent Bayesian regret bound of Section 4.3 (`theory.tex`, Theorem 4.6
`thm:main-regretbound`, Eq. `eqn:final_bound`) of Botao Hao, Rahul Jain, Tor Lattimore, Benjamin
Van Roy, and Zheng Wen, *"Leveraging Demonstrations to Improve Online Learning: Quality Matters"*
(`arXiv:2302.03319v1`) with zero smuggled hypotheses on `InformedTSGaussianModel`, together with
unconditional concrete non-vacuity witnesses for Theorem 4.4, Lemma 4.5, and Theorem 4.6.

## Main declarations

- `Papers.«arxiv-2302.03319».informedTS_gaussian_bandit_regret_bound`: Theorem 4.6
  (`thm:main-regretbound`, Eq. `eqn:final_bound`).
- `Papers.«arxiv-2302.03319».lemma4_5_nonvacuous_witness`,
  `Papers.«arxiv-2302.03319».theorem4_4_nonvacuous_witness`, and
  `Papers.«arxiv-2302.03319».theorem4_6_nonvacuous_witness`: unconditional non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2302_03319

open scoped BigOperators ENNReal NNReal Real
open MeasureTheory ProbabilityTheory InformationTheory

section FinalRegretBound

private lemma integrable_of_nonneg_le_final {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f) (C : ℝ)
    (h0 : ∀ ω, 0 ≤ f ω) (hC : ∀ ω, f ω ≤ C) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (h0 ω)]; exact hC ω)

private lemma integral_const_prob_final {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (c : ℝ) : ∫ _ω : Ω, c ∂P = c := by
  simp [Measure.real]

/-- **Theorem 4.6** (`theory.tex`, `thm:main-regretbound`, Eq. `eqn:final_bound`): Bayesian regret
bound for Informed Thompson Sampling on a $K$-armed Gaussian bandit with prior
$\theta \sim \mathcal{N}(0, I_K)$ and $N$ softmax demonstrations of deliberateness $\beta$ and
knowledgeability $\lambda$ (`InformedTSGaussianModel`). -/
theorem informedTS_gaussian_bandit_regret_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K N T : ℕ} (hK : 2 ≤ K) (hN : 1 ≤ N)
    (hT : 1 ≤ T) (hlog2 : Real.logb 2 (T : ℝ) ≤ (K : ℝ))
    {β lam : ℝ} (hβ : 0 < β) (hTβ : 1 < (T : ℝ) * β)
    (hα₁ : deliberatenessPenalty K T β < 1)
    (hf₁_le_one : informativeFailureBound K N T
      (deliberatenessPenalty K T β) (knowledgeabilityPenalty K T β lam) β ≤ 1)
    (M : InformedTSGaussianModel K N T β lam P) :
    let α₁ := deliberatenessPenalty K T β
    let α₂ := knowledgeabilityPenalty K T β lam
    let f₁ := informativeFailureBound K N T α₁ α₂ β
    let f₂ := informativeCardBound K N T α₁ α₂ β
    bayesianRegret T (stdBasisArm K) M.θ (fun ω ↦ M.optArmFn (M.θ ω)) M.rew P ≤
      Real.sqrt (4 * (T : ℝ) * f₂ *
        (Real.log f₂ + f₁ * Real.log ((K : ℝ) / f₁) + f₁)) +
        2 * (T : ℝ) * f₁ * Real.sqrt (2 * Real.log ((K : ℝ) / f₁)) := by
  classical
  dsimp only
  have : StandardBorelSpace Ω := M.hΩ_std
  have : NeZero K := ⟨by omega⟩
  let B := M.toThompsonSamplingBandit
  let Ufn : ((Fin N → Fin K) × (Fin N → ℝ)) → Finset (Fin K) :=
    fun d ↦ demonstratedActions d.1
  have hU_meas : ∀ a : Fin K, MeasurableSet {d : (Fin N → Fin K) × (Fin N → ℝ) | a ∈ Ufn d} :=
    fun a ↦ (Set.toFinite {d₁ : Fin N → Fin K | a ∈ demonstratedActions d₁}).measurableSet.preimage
      measurable_fst
  have hU_nonempty : ∀ d : (Fin N → Fin K) × (Fin N → ℝ), 1 ≤ (Ufn d).card :=
    fun d ↦ card_demonstratedActions_pos hN d.1
  have hlemma := demonstratedActions_isInformative_and_card_le hK hT hlog2 hβ M.hlam hTβ
    hα₁ hf₁_le_one M.θ M.ϑ M.hθ_meas M.hϑ_meas M.hθ_law M.hθ_indep M.hϑ_diff_indep
    M.hϑ_diff_law M.hϑ_diff_iIndep M.optArmFn M.hopt_meas M.hopt M.demoActions M.hdemo_meas
    M.hdemo_cond
  set f₁ := informativeFailureBound K N T
    (deliberatenessPenalty K T β) (knowledgeabilityPenalty K T β lam) β
  set f₂ := informativeCardBound K N T
    (deliberatenessPenalty K T β) (knowledgeabilityPenalty K T β lam) β
  have hinfo : IsInformativeSet (fun ω ↦ Ufn (B.D₀ ω)) B.optimalArm P f₁ := by
    simpa only [B, Ufn, InformedTSGaussianModel.toThompsonSamplingBandit_D₀,
      InformedTSGaussianModel.toThompsonSamplingBandit_optimalArm] using hlemma.1
  have hcard_le : ∫ ω, ((Ufn (B.D₀ ω)).card : ℝ) ∂P ≤ f₂ := by
    simpa only [B, Ufn, InformedTSGaussianModel.toThompsonSamplingBandit_D₀] using hlemma.2
  have hθ_lawB : ∀ k : Fin K, HasLaw (fun ω ↦ (B.θ ω).ofLp k) (gaussianReal 0 1) P := by
    simpa only [B, InformedTSGaussianModel.toThompsonSamplingBandit_θ] using M.hθ_law
  have hreg := bayesianRegret_ts_gaussian_le_of_informativeSet hK B Ufn hU_meas hU_nonempty
    hinfo hθ_lawB
  rw [show 2 * (B.totalVarProxy : ℝ) = 4 by
    simp [B, ThompsonSamplingBandit.totalVarProxy_def]; norm_num] at hreg
  have hU_int : Integrable (fun ω ↦ ((Ufn (B.D₀ ω)).card : ℝ)) P := by
    simpa only [B, Ufn, InformedTSGaussianModel.toThompsonSamplingBandit_D₀] using
      integrable_of_nonneg_le_final (measurable_card_demonstratedActions M.demoActions M.hdemo_meas)
        (K : ℝ) (fun _ ↦ Nat.cast_nonneg _)
        (fun ω ↦ Nat.cast_le.mpr (card_demonstratedActions_le _))
  have hE_ge_one : 1 ≤ ∫ ω, ((Ufn (B.D₀ ω)).card : ℝ) ∂P :=
    (le_of_eq (integral_const_prob_final (P := P) (1 : ℝ)).symm).trans
      (integral_mono (integrable_const 1) hU_int fun ω ↦ Nat.one_le_cast.mpr (hU_nonempty _))
  have hK_ge_two : (2 : ℝ) ≤ (K : ℝ) := Nat.ofNat_le_cast.mpr hK
  have hf₁_pos : 0 < f₁ := by
    have hα₁_pos : 0 < deliberatenessPenalty K T β :=
      mul_pos (by positivity) (lt_min (div_pos (Real.log_pos hTβ) hβ) zero_lt_one)
    have hα₂_ge := one_le_knowledgeabilityPenalty K T (le_of_lt hβ) M.hlam
      (by nlinarith [show (1 : ℝ) ≤ (T : ℝ) from Nat.one_le_cast.mpr hT])
    have hlog_nn : 0 ≤ Real.log (T : ℝ) / Real.log (1 / deliberatenessPenalty K T β) :=
      div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hT))
        (le_of_lt (Real.log_pos (one_lt_one_div hα₁_pos hα₁)))
    have hdenom_ge : 1 ≤ knowledgeabilityPenalty K T β lam *
        (1 + deliberatenessPenalty K T β + Real.log (T : ℝ) /
          Real.log (1 / deliberatenessPenalty K T β) + (K : ℝ) / ((T : ℝ) * β)) := by
      have hfac_ge : 1 ≤ 1 + deliberatenessPenalty K T β +
          Real.log (T : ℝ) / Real.log (1 / deliberatenessPenalty K T β) +
          (K : ℝ) / ((T : ℝ) * β) := by
        have : 0 ≤ (K : ℝ) / ((T : ℝ) * β) := by positivity
        linarith
      nlinarith
    have hpow_nn : 0 ≤ (1 - 1 / (knowledgeabilityPenalty K T β lam *
        (1 + deliberatenessPenalty K T β + Real.log (T : ℝ) /
          Real.log (1 / deliberatenessPenalty K T β) + (K : ℝ) / ((T : ℝ) * β)))) ^ N := by
      rw [one_div]; exact pow_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hdenom_ge)) N
    dsimp only [f₁]; rw [informativeFailureBound_def]
    linarith [show (0 : ℝ) < 3 / (T : ℝ) by positivity]
  obtain ⟨hf₁_nn, hf₁_le1, _⟩ := hinfo
  have hlog_ratio_nn : 0 ≤ Real.log ((K : ℝ) / f₁) :=
    Real.log_nonneg ((one_le_div hf₁_pos).mpr (by linarith))
  have hfac2_nn : 0 ≤ Real.log (∫ ω, ((Ufn (B.D₀ ω)).card : ℝ) ∂P) +
      f₁ * Real.log ((K : ℝ) / f₁) + f₁ := by
    have hlogE_nn := Real.log_nonneg hE_ge_one; nlinarith
  have hlog_card_le : Real.log (∫ ω, ((Ufn (B.D₀ ω)).card : ℝ) ∂P) ≤ Real.log f₂ :=
    Real.log_le_log (by linarith) hcard_le
  have hsqrt_le : Real.sqrt (4 * (T : ℝ) * (∫ ω, ((Ufn (B.D₀ ω)).card : ℝ) ∂P) *
      (Real.log (∫ ω, ((Ufn (B.D₀ ω)).card : ℝ) ∂P) + f₁ * Real.log ((K : ℝ) / f₁) + f₁)) ≤
      Real.sqrt (4 * (T : ℝ) * f₂ * (Real.log f₂ + f₁ * Real.log ((K : ℝ) / f₁) + f₁)) :=
    Real.sqrt_le_sqrt (mul_le_mul (mul_le_mul_of_nonneg_left hcard_le (by positivity))
      (by linarith) hfac2_nn (mul_nonneg (by positivity) (by linarith)))
  simpa only [B, InformedTSGaussianModel.toThompsonSamplingBandit_θ,
    InformedTSGaussianModel.toThompsonSamplingBandit_optimalArm,
    InformedTSGaussianModel.toThompsonSamplingBandit_rew] using
    hreg.trans (add_le_add_left hsqrt_le _)

end FinalRegretBound

section NonVacuityWitnesses

private lemma exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h6 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6) := by linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]
  have h16 : Real.exp (1 / 6) ≤ 6 / 5 := by
    have hpos : (0 : ℝ) < Real.exp (1 / 6) := Real.exp_pos _
    rw [show (-1 / 6 : ℝ) = -(1 / 6) by ring, Real.exp_neg] at h6
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [mul_inv_cancel₀ hpos.ne']
  calc Real.exp 1 = (Real.exp (1 / 6)) ^ (6 : ℕ) := by
        rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (6 / 5 : ℝ) ^ (6 : ℕ) := pow_le_pow_left₀ (Real.exp_pos _).le h16 6
    _ ≤ 3 := by norm_num

private lemma log_le_of_le_two_pow {x : ℝ} (hx : 0 < x) (n : ℕ) (hxn : x ≤ (2 : ℝ) ^ n) :
    Real.log x ≤ (n : ℝ) := by
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc Real.log x ≤ Real.log ((2 : ℝ) ^ n) := Real.log_le_log hx hxn
    _ ≤ Real.log (Real.exp (n : ℝ)) := by
      refine Real.log_le_log (by positivity) ?_
      simpa [Real.exp_nat_mul] using pow_le_pow_left₀ zero_le_two he2 n
    _ = (n : ℝ) := Real.log_exp _

private lemma log_ge_of_three_pow_le {x : ℝ} (n : ℕ) (hnx : (3 : ℝ) ^ n ≤ x) :
    (n : ℝ) ≤ Real.log x := by
  have he3 : Real.exp 1 ≤ 3 := exp_one_le_three
  calc (n : ℝ) = Real.log (Real.exp (n : ℝ)) := (Real.log_exp _).symm
    _ ≤ Real.log x := by
      refine Real.log_le_log (Real.exp_pos _) ?_
      simpa [Real.exp_nat_mul] using (pow_le_pow_left₀ (Real.exp_pos _).le he3 n).trans hnx

private lemma concrete_regime_bounds :
    Real.logb 2 ((100 : ℕ) : ℝ) ≤ ((7 : ℕ) : ℝ) ∧
    deliberatenessPenalty 7 100 100 < 1 ∧
    informativeFailureBound 7 2000 100
      (deliberatenessPenalty 7 100 100) (knowledgeabilityPenalty 7 100 100 1000) 100 ≤ 1 := by
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have he3 : Real.exp 1 ≤ 3 := exp_one_le_three
  have hlog2_100 : Real.logb 2 ((100 : ℕ) : ℝ) ≤ ((7 : ℕ) : ℝ) := by
    calc Real.logb 2 ((100 : ℕ) : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (7 : ℕ)) :=
          (Real.logb_le_logb one_lt_two (by norm_num) (by norm_num)).mpr (by norm_num)
      _ = ((7 : ℕ) : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have hlog10000_le : Real.log ((100 : ℝ) * 100) ≤ 14 :=
    log_le_of_le_two_pow (by norm_num) 14 (by norm_num)
  have hlog10000_ge : 8 ≤ Real.log ((100 : ℝ) * 100) := log_ge_of_three_pow_le 8 (by norm_num)
  have hα₁_le : deliberatenessPenalty 7 100 100 ≤ 98 / 100 := by
    rw [deliberatenessPenalty_def]; push_cast
    calc (7 : ℝ) * min (Real.log (100 * 100) / 100) 1
        ≤ 7 * (Real.log (100 * 100) / 100) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
      _ ≤ 7 * (14 / 100) := by gcongr
      _ = 98 / 100 := by norm_num
  have hα₁_ge : 56 / 100 ≤ deliberatenessPenalty 7 100 100 := by
    rw [deliberatenessPenalty_def]; push_cast
    have hdiv : (8 : ℝ) / 100 ≤ Real.log (100 * 100) / 100 :=
      div_le_div_of_nonneg_right hlog10000_ge (by norm_num)
    have hmin : (8 : ℝ) / 100 ≤ min (Real.log (100 * 100) / 100) 1 :=
      le_min hdiv (by norm_num)
    nlinarith
  have hα₁_lt1 : deliberatenessPenalty 7 100 100 < 1 := by linarith
  have hlog700_le : Real.log ((100 : ℝ) * 7) ≤ 10 :=
    log_le_of_le_two_pow (by norm_num) 10 (by norm_num)
  have hsqrt_le5 : Real.sqrt (2 * Real.log ((100 : ℝ) * 7)) ≤ 5 := by
    calc Real.sqrt (2 * Real.log ((100 : ℝ) * 7))
        ≤ Real.sqrt (5 ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 5 := Real.sqrt_sq (by norm_num)
  have hα₂_le3 : knowledgeabilityPenalty 7 100 100 1000 ≤ 3 := by
    rw [knowledgeabilityPenalty_def]
    have hsqrt_le5' :
        Real.sqrt (2 * Real.log (((100 : ℕ) : ℝ) * ((7 : ℕ) : ℝ))) ≤ 5 := by
      simpa using hsqrt_le5
    have hexp_arg :
        2 * ((100 : ℕ) : ℝ) * Real.sqrt (2 * Real.log (((100 : ℕ) : ℝ) * ((7 : ℕ) : ℝ))) /
          (1000 : ℝ) ≤ 1 := by
      calc 2 * ((100 : ℕ) : ℝ) *
            Real.sqrt (2 * Real.log (((100 : ℕ) : ℝ) * ((7 : ℕ) : ℝ))) / (1000 : ℝ)
          ≤ 2 * ((100 : ℕ) : ℝ) * 5 / (1000 : ℝ) := by gcongr
        _ = 1 := by norm_num
    exact (Real.exp_le_exp.mpr hexp_arg).trans he3
  have hlog_inv_ge : 1 / 50 ≤ Real.log (1 / deliberatenessPenalty 7 100 100) := by
    have hlog_neg := Real.log_le_sub_one_of_pos (by linarith : 0 < deliberatenessPenalty 7 100 100)
    rw [show (1 : ℝ) / deliberatenessPenalty 7 100 100 = (deliberatenessPenalty 7 100 100)⁻¹ from
      one_div _, Real.log_inv]
    linarith
  have hlog100_le7 : Real.log ((100 : ℕ) : ℝ) ≤ 7 :=
    log_le_of_le_two_pow (by norm_num) 7 (by norm_num)
  have hquot_le350 : Real.log ((100 : ℕ) : ℝ) /
      Real.log (1 / deliberatenessPenalty 7 100 100) ≤ 350 := by
    rw [div_le_iff₀ (by linarith)]
    calc Real.log ((100 : ℕ) : ℝ) ≤ 7 := hlog100_le7
      _ = 350 * (1 / 50) := by norm_num
      _ ≤ 350 * Real.log (1 / deliberatenessPenalty 7 100 100) := by gcongr
  have hα₂_ge1 : 1 ≤ knowledgeabilityPenalty 7 100 100 1000 :=
    one_le_knowledgeabilityPenalty 7 100 (by norm_num) (by norm_num) (by norm_num)
  set D := knowledgeabilityPenalty 7 100 100 1000 *
    (1 + deliberatenessPenalty 7 100 100 +
      Real.log ((100 : ℕ) : ℝ) / Real.log (1 / deliberatenessPenalty 7 100 100) +
      ((7 : ℕ) : ℝ) / (((100 : ℕ) : ℝ) * 100))
  have hquot_nn : 0 ≤ Real.log ((100 : ℕ) : ℝ) /
      Real.log (1 / deliberatenessPenalty 7 100 100) :=
    div_nonneg (Real.log_nonneg (by norm_num)) (by linarith)
  have hD_le2000 : D ≤ 2000 := by
    have hfac_le : 1 + deliberatenessPenalty 7 100 100 +
        Real.log ((100 : ℕ) : ℝ) / Real.log (1 / deliberatenessPenalty 7 100 100) +
        ((7 : ℕ) : ℝ) / (((100 : ℕ) : ℝ) * 100) ≤ 353 := by
      have h7 : ((7 : ℕ) : ℝ) / (((100 : ℕ) : ℝ) * 100) ≤ 1 := by norm_num
      linarith
    have hα₂_nn : 0 ≤ knowledgeabilityPenalty 7 100 100 1000 := by linarith
    have hfac_nn : 0 ≤ 1 + deliberatenessPenalty 7 100 100 +
        Real.log ((100 : ℕ) : ℝ) / Real.log (1 / deliberatenessPenalty 7 100 100) +
        ((7 : ℕ) : ℝ) / (((100 : ℕ) : ℝ) * 100) := by
      have h7_nn : 0 ≤ ((7 : ℕ) : ℝ) / (((100 : ℕ) : ℝ) * 100) := by norm_num
      linarith
    calc D ≤ 3 * 353 := mul_le_mul hα₂_le3 hfac_le hfac_nn (by norm_num)
      _ ≤ 2000 := by norm_num
  have hD_ge1 : 1 ≤ D := by
    have h7_nn : 0 ≤ ((7 : ℕ) : ℝ) / (((100 : ℕ) : ℝ) * 100) := by norm_num
    have hfac_ge : 1 ≤ 1 + deliberatenessPenalty 7 100 100 +
        Real.log ((100 : ℕ) : ℝ) / Real.log (1 / deliberatenessPenalty 7 100 100) +
        ((7 : ℕ) : ℝ) / (((100 : ℕ) : ℝ) * 100) := by linarith
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ D := mul_le_mul hα₂_ge1 hfac_ge (by norm_num) (by linarith)
  have hbase_le : 1 - 1 / D ≤ Real.exp (-1 / 2000) := by
    have hinv_ge : 1 / 2000 ≤ 1 / D := one_div_le_one_div_of_le (by linarith) hD_le2000
    linarith [Real.add_one_le_exp (-1 / 2000)]
  have hpow_le : (1 - 1 / D) ^ (2000 : ℕ) ≤ 1 / 2 := by
    have hbase_nn : 0 ≤ 1 - 1 / D := sub_nonneg.mpr (div_le_one_of_le₀ hD_ge1 (by linarith))
    calc (1 - 1 / D) ^ (2000 : ℕ) ≤ (Real.exp (-1 / 2000)) ^ (2000 : ℕ) :=
          pow_le_pow_left₀ hbase_nn hbase_le 2000
      _ = Real.exp (-1) := by rw [← Real.exp_nat_mul]; congr 1; norm_num
      _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
      _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ zero_lt_two he2
  refine ⟨hlog2_100, hα₁_lt1, ?_⟩
  rw [informativeFailureBound_def]
  have hadd : (3 : ℝ) / ((100 : ℕ) : ℝ) + (1 - 1 / D) ^ (2000 : ℕ) ≤
      (3 : ℝ) / ((100 : ℕ) : ℝ) + 1 / 2 := by gcongr
  exact hadd.trans (by norm_num)

/-- **Non-vacuity witness for Lemma 4.5** (`demonstratedActions_isInformative_and_card_le`):
constructs a nontrivial concrete `InformedTSGaussianModel` instance with
$(K, T, \beta, \lambda, N) = (7, 100, 100, 1000, 2000)$ satisfying all regime hypotheses. -/
theorem lemma4_5_nonvacuous_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (M : InformedTSGaussianModel 7 2000 100 100 1000 P),
      IsInformativeSet (fun ω ↦ demonstratedActions (fun n ↦ M.demoActions n ω))
        (fun ω ↦ M.optArmFn (M.θ ω)) P
        (informativeFailureBound 7 2000 100
          (deliberatenessPenalty 7 100 100) (knowledgeabilityPenalty 7 100 100 1000) 100) ∧
      ∫ ω, ((demonstratedActions (fun n ↦ M.demoActions n ω)).card : ℝ) ∂P ≤
        informativeCardBound 7 2000 100
          (deliberatenessPenalty 7 100 100) (knowledgeabilityPenalty 7 100 100 1000) 100 := by
  obtain ⟨Ω, instM, P, instP, ⟨M⟩⟩ :=
    exists_informedTSGaussianModel (K := 7) (N := 2000) (T := 100) (β := 100) (lam := 1000)
      (by omega) (by norm_num)
  obtain ⟨hlog2, hα₁, hf₁⟩ := concrete_regime_bounds
  exact ⟨Ω, instM, P, instP, M,
    demonstratedActions_isInformative_and_card_le (by omega) (by omega) hlog2
      (by norm_num) (by norm_num) (by norm_num) hα₁ hf₁
      M.θ M.ϑ M.hθ_meas M.hϑ_meas M.hθ_law M.hθ_indep M.hϑ_diff_indep
      M.hϑ_diff_law M.hϑ_diff_iIndep M.optArmFn M.hopt_meas M.hopt M.demoActions
      M.hdemo_meas M.hdemo_cond⟩

/-- **Non-vacuity witness for Theorem 4.4** (`bayesianRegret_ts_gaussian_le_of_informativeSet`):
inhabits `ThompsonSamplingBandit` via `InformedTSGaussianModel.toThompsonSamplingBandit` and
jointly witnesses the $(1 - f_1)$-informative set property, i.i.d. standard Gaussian coordinate
laws, and the informative-set Gaussian Bayesian regret bound. -/
theorem theorem4_4_nonvacuous_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (B : ThompsonSamplingBandit Ω ((Fin 2000 → Fin 7) × (Fin 2000 → ℝ))
        (Fin 7) 100 P (stdBasisArm 7)),
      let f₁ := informativeFailureBound 7 2000 100
        (deliberatenessPenalty 7 100 100) (knowledgeabilityPenalty 7 100 100 1000) 100
      IsInformativeSet (fun ω ↦ demonstratedActions (B.D₀ ω).1) B.optimalArm P f₁ ∧
        (∀ k : Fin 7, HasLaw (fun ω ↦ (B.θ ω).ofLp k) (gaussianReal 0 1) P) ∧
        bayesianRegret 100 (stdBasisArm 7) B.θ B.optimalArm B.rew P ≤
          Real.sqrt (2 * (B.totalVarProxy : ℝ) * (100 : ℝ) *
            (∫ ω, ((demonstratedActions (B.D₀ ω).1).card : ℝ) ∂P) *
            (Real.log (∫ ω, ((demonstratedActions (B.D₀ ω).1).card : ℝ) ∂P) +
              f₁ * Real.log ((7 : ℝ) / f₁) + f₁)) +
            2 * (100 : ℝ) * f₁ * Real.sqrt (2 * Real.log ((7 : ℝ) / f₁)) := by
  obtain ⟨Ω, instM, P, instP, M, hinfo, _⟩ := lemma4_5_nonvacuous_witness
  have : StandardBorelSpace Ω := M.hΩ_std
  let B := M.toThompsonSamplingBandit
  have hD₀ : ∀ ω, (B.D₀ ω).1 = fun n ↦ M.demoActions n ω := fun ω ↦ by simp [B]
  have hopt : B.optimalArm = fun ω ↦ M.optArmFn (M.θ ω) := by simp [B]
  have hinfoB : IsInformativeSet (fun ω ↦ demonstratedActions (B.D₀ ω).1) B.optimalArm P
      (informativeFailureBound 7 2000 100
        (deliberatenessPenalty 7 100 100) (knowledgeabilityPenalty 7 100 100 1000) 100) := by
    simp only [hD₀, hopt]
    exact hinfo
  have hθ_lawB : ∀ k : Fin 7, HasLaw (fun ω ↦ (B.θ ω).ofLp k) (gaussianReal 0 1) P := by
    simpa only [B, InformedTSGaussianModel.toThompsonSamplingBandit_θ] using M.hθ_law
  have hU_measB : ∀ a : Fin 7,
      MeasurableSet {d : (Fin 2000 → Fin 7) × (Fin 2000 → ℝ) | a ∈ demonstratedActions d.1} := by
    intro a
    have h_eq : {d : (Fin 2000 → Fin 7) × (Fin 2000 → ℝ) | a ∈ demonstratedActions d.1} =
        ⋃ n : Fin 2000, (fun d : (Fin 2000 → Fin 7) × (Fin 2000 → ℝ) ↦ d.1 n) ⁻¹' {a} := by
      ext d; simp [mem_demonstratedActions]
    rw [h_eq]
    exact MeasurableSet.iUnion fun n ↦
      ((measurable_pi_apply n).comp measurable_fst) (measurableSet_singleton a)
  refine ⟨Ω, instM, M.hΩ_std, P, instP, B, hinfoB, hθ_lawB, ?_⟩
  exact bayesianRegret_ts_gaussian_le_of_informativeSet (by omega) B
    (fun d ↦ demonstratedActions d.1) hU_measB
    (fun d ↦ card_demonstratedActions_pos (by omega) d.1)
    hinfoB hθ_lawB

/-- **Non-vacuity witness for Theorem 4.6** (`informedTS_gaussian_bandit_regret_bound`):
inhabits every parameter and probabilistic hypothesis of Theorem 4.6 on a concrete instance
$(K, T, \beta, \lambda, N) = (7, 100, 100, 1000, 2000)$. -/
theorem theorem4_6_nonvacuous_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (M : InformedTSGaussianModel 7 2000 100 100 1000 P),
      let α₁ := deliberatenessPenalty 7 100 100
      let α₂ := knowledgeabilityPenalty 7 100 100 1000
      let f₁ := informativeFailureBound 7 2000 100 α₁ α₂ 100
      let f₂ := informativeCardBound 7 2000 100 α₁ α₂ 100
      bayesianRegret 100 (stdBasisArm 7) M.θ (fun ω ↦ M.optArmFn (M.θ ω)) M.rew P ≤
        Real.sqrt (4 * (100 : ℝ) * f₂ *
          (Real.log f₂ + f₁ * Real.log ((7 : ℝ) / f₁) + f₁)) +
          2 * (100 : ℝ) * f₁ * Real.sqrt (2 * Real.log ((7 : ℝ) / f₁)) := by
  obtain ⟨Ω, instM, P, instP, ⟨M⟩⟩ :=
    exists_informedTSGaussianModel (K := 7) (N := 2000) (T := 100) (β := 100) (lam := 1000)
      (by omega) (by norm_num)
  obtain ⟨hlog2, hα₁, hf₁⟩ := concrete_regime_bounds
  exact ⟨Ω, instM, P, instP, M,
    informedTS_gaussian_bandit_regret_bound (by omega) (by omega) (by omega) hlog2
      (by norm_num) (by norm_num) hα₁ hf₁ M⟩

end NonVacuityWitnesses

end Papers.arxiv_2302_03319
