module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Becker, Davide Cenzato, Sung-Hwan
   Kim, Bojana Kodric, Riccardo Maso, Nicola Prezza, "Random Wheeler Automata",
   arXiv:2307.07267, https://arxiv.org/abs/2307.07267. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2307_07267.Streaming
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Runtime, Rejection-Rate, and Main Theorem Analysis (Section 4.1, Appendix B, Theorem 1)

This module formalizes Section 4.1, Appendix B (Lemma `lem: rejection rate`,
`main.tex:619-627, 769-784`), and Theorem 1 (`th:main theorem`, `main.tex:233-236`) of
*Random Wheeler Automata* (`arXiv:2307.07267`):

* Union bound on the single-trial rejection probability of Algorithms 2 and 5
  (`trialRejectProb_sampleOTrial_toReal_le_sigma_mul_pow`).
* Expected trial count (`expectedIterations`), finite-horizon termination probability
  (`probTerminatesWithin`), and exact total expected loop steps (`exactExpectedSteps`).
* Lemma `lem: rejection rate`: under `m ≥ σ ln(e σ)`, the rejection probability is at most
  `1 / e`, expected iterations are at most `1.6` (`expectedIterations_sampleOTrial_le`,
  `expectedIterations_streamTrial_le`), and termination occurs within `⌈c ln m⌉` iterations with
  probability at least `1 - m^{-c}` (`probTerminatesWithin_sampleOTrial_ge`,
  `probTerminatesWithin_streamTrial_ge`).
* Full alphabet regime `σ ≤ m / ln m`: proves rejection probability `≤ 1 / 2` for all valid
  parameters (and `≤ 1 / e` for `m ≥ 16`), establishing Theorem 1 (`main_theorem_random_wdfa`):
  exact streaming uniformity over `\mathcal{D}_{n, m, \sigma}`, `11`-word (`O(1)`) working space,
  `≤ 2 m` (`O(m)`) expected loop steps, and `≤ ⌈c log₂ m⌉ m` (`O(m log m)`) worst-case loop steps
  with probability `≥ 1 - m^{-c}` for every `c > 0`.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2307_07267

open Cslib.Probability.PMF

/-! ## General Rejection-Sampling Runtime and Termination Measures -/

/-- Exact expected number of rejection-sampling trials `∑_{k ≥ 0} p_rej^k` until the first
acceptance (tail-sum formula for a `Geometric(p_acc)` stopping time). -/
@[expose]
noncomputable def expectedIterations {α : Type*} (trial : PMF (Option α)) : ℝ≥0∞ :=
  ∑' k : ℕ, (trialRejectProb trial) ^ k

/-- Closed form: `expectedIterations trial = (trialAcceptProb trial)⁻¹`. -/
theorem expectedIterations_eq_inv_acceptProb {α : Type*} (trial : PMF (Option α)) :
    expectedIterations trial = (trialAcceptProb trial)⁻¹ := by
  rw [expectedIterations, ENNReal.tsum_geometric, one_sub_trialRejectProb]

/-- Probability that rejection sampling terminates (accepts) within at most `T` trials. -/
@[expose]
noncomputable def probTerminatesWithin {α : Type*} (trial : PMF (Option α)) (T : ℕ) : ℝ≥0∞ :=
  1 - runTrials trial T none

/-- Closed form: `probTerminatesWithin trial T = 1 - (trialRejectProb trial) ^ T`. -/
theorem probTerminatesWithin_eq_one_sub_pow {α : Type*} (trial : PMF (Option α)) (T : ℕ) :
    probTerminatesWithin trial T = 1 - (trialRejectProb trial) ^ T := by
  rw [probTerminatesWithin, runTrials_none]

/-- `probTerminatesWithin trial T` equals the total accepted mass
`∑' a, runTrials trial T (some a)`. -/
theorem probTerminatesWithin_eq_tsum_some {α : Type*} (trial : PMF (Option α)) (T : ℕ) :
    probTerminatesWithin trial T = ∑' a : α, runTrials trial T (some a) := by
  have hsum := runTrials_tsum_some_add_none trial T
  have hne : runTrials trial T none ≠ ⊤ := trialRejectProb_ne_top (runTrials trial T)
  unfold probTerminatesWithin
  rw [← hsum, ENNReal.add_sub_cancel_right hne]

/-- Expected number of while-loop steps executed during a single trial of a step-instrumented
rejection sampler `stepTrial : PMF (Option α × ℕ)`. -/
@[expose]
noncomputable def expectedTrialSteps {α : Type*} (stepTrial : PMF (Option α × ℕ)) : ℝ≥0∞ :=
  ∑' res : Option α × ℕ, stepTrial res * (res.2 : ℝ≥0∞)

/-- If every execution in the support of `stepTrial` takes at most `B` steps, then
`expectedTrialSteps stepTrial ≤ B`. -/
theorem expectedTrialSteps_le_of_support {α : Type*} (stepTrial : PMF (Option α × ℕ)) (B : ℕ)
    (hB : ∀ res ∈ stepTrial.support, res.2 ≤ B) :
    expectedTrialSteps stepTrial ≤ (B : ℝ≥0∞) := by
  unfold expectedTrialSteps
  calc
    (∑' res : Option α × ℕ, stepTrial res * (res.2 : ℝ≥0∞))
      ≤ ∑' res : Option α × ℕ, stepTrial res * (B : ℝ≥0∞) := by
          refine tsum_le_tsum fun res ↦ ?_
          by_cases h0 : stepTrial res = 0
          · simp [h0]
          · exact mul_le_mul_of_nonneg_left
              (Nat.cast_le.mpr (hB res ((PMF.mem_support_iff _ _).mpr h0))) zero_le
    _ = (∑' res : Option α × ℕ, stepTrial res) * (B : ℝ≥0∞) := ENNReal.tsum_mul_right
    _ = (B : ℝ≥0∞) := by rw [stepTrial.tsum_coe, one_mul]

/-- Exact total expected while-loop steps across all independent trials until acceptance:
trial `k` is reached with probability `p_rej^k` and incurs expected cost `expectedTrialSteps`. -/
@[expose]
noncomputable def exactExpectedSteps {α : Type*} (stepTrial : PMF (Option α × ℕ)) : ℝ≥0∞ :=
  ∑' k : ℕ, (trialRejectProb (stepTrial.map Prod.fst)) ^ k * expectedTrialSteps stepTrial

/-- Wald factorization: `exactExpectedSteps = expectedIterations * expectedTrialSteps`. -/
theorem exactExpectedSteps_eq {α : Type*} (stepTrial : PMF (Option α × ℕ)) :
    exactExpectedSteps stepTrial =
      expectedIterations (stepTrial.map Prod.fst) * expectedTrialSteps stepTrial := by
  unfold exactExpectedSteps expectedIterations
  exact ENNReal.tsum_mul_right

/-- Expected total loop steps of Algorithm 5 are at most `expectedIterations * m`. -/
theorem exactExpectedSteps_streamTrial_le (n m σ : ℕ) :
    exactExpectedSteps (streamTrial n m σ) ≤
      expectedIterations ((streamTrial n m σ).map Prod.fst) * (m : ℝ≥0∞) := by
  rw [exactExpectedSteps_eq]
  exact mul_le_mul_of_nonneg_left
    (expectedTrialSteps_le_of_support (streamTrial n m σ) m fun _ h ↦ streamTrial_steps_le h)
    zero_le

/-! ## Rejection Probability Union Bound (Appendix B, `main.tex:771-783`) -/

/-- Exact count of `n × σ` bit-matrices of norm `m` whose `c`-th column is all-zero. -/
private theorem card_single_zero_col {n σ m : ℕ} (c : Fin σ) :
    (Finset.univ.filter fun O : { O : Matrix (Fin n) (Fin σ) Bool // matNorm O = m } ↦
      colNorm O.1 c = 0).card = (n * (σ - 1)).choose m := by
  classical
  set allowed : Finset (Fin n × Fin σ) := (Finset.univ : Finset (Fin n)) ×ˢ ({c}ᶜ : Finset (Fin σ))
  have hcard_allowed : allowed.card = n * (σ - 1) := by
    rw [Finset.card_product, Finset.card_fin, Finset.card_compl, Finset.card_singleton,
      Fintype.card_fin]
  have hbij :
      (Finset.univ.filter fun O : { O : Matrix (Fin n) (Fin σ) Bool // matNorm O = m } ↦
        colNorm O.1 c = 0).card = (allowed.powersetCard m).card := by
    refine Finset.card_bij
      (fun O _ ↦ Finset.univ.filter fun p : Fin n × Fin σ ↦ O.1 p.1 p.2 = true) ?_ ?_ ?_
    · intro O hO
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hO
      rw [Finset.mem_powersetCard]
      refine ⟨?_, O.2⟩
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [allowed, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_compl,
        Finset.mem_singleton]
      intro hpc
      subst hpc
      have hpos : 1 ≤ colNorm O.1 p.2 := (colNorm_pos_iff O.1 p.2).mpr ⟨p.1, hp⟩
      omega
    · intro O₁ _ O₂ _ heq
      apply Subtype.ext
      funext u j
      have hmem := Finset.ext_iff.mp heq (u, j)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact Bool.eq_iff_iff.mpr hmem
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      refine ⟨⟨fun u j ↦ decide ((u, j) ∈ S), by rw [matNorm_decide_mem, hS.2]⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (colNorm_eq_zero_iff (O := fun u j ↦ decide ((u, j) ∈ S)) c).mpr fun u ↦ by
          rw [decide_eq_false_iff_not]
          intro hu
          have hmem := hS.1 hu
          simp [allowed] at hmem
      · ext p; simp
  rw [hbij, Finset.card_powersetCard, hcard_allowed]

/-- Total count of `n × σ` bit-matrices with `L₁,₁`-norm `m` equals `\binom{n \sigma}{m}`. -/
private theorem card_matWithNorm (n σ m : ℕ) :
    Fintype.card { O : Matrix (Fin n) (Fin σ) Bool // matNorm O = m } = (n * σ).choose m := by
  classical
  have heq :
      { O : Matrix (Fin n) (Fin σ) Bool // matNorm O = m } ≃
        { x : Fin (n * σ) → Bool // x ∈ bitVecWithNormFinset (n * σ) m } :=
    { toFun := fun O ↦
        ⟨(reshapeEquiv n σ).symm O.1, by
          rw [mem_bitVecWithNormFinset_iff, ← matNorm_reshape]
          have happ : reshape n σ ((reshapeEquiv n σ).symm O.1) = O.1 :=
            (reshapeEquiv n σ).apply_symm_apply O.1
          rw [happ, O.2]⟩
      invFun := fun x ↦
        ⟨reshape n σ x.1, by
          rw [matNorm_reshape]
          exact (Finset.mem_filter.mp x.2).2⟩
      left_inv := fun O ↦ Subtype.ext ((reshapeEquiv n σ).apply_symm_apply O.1)
      right_inv := fun x ↦ Subtype.ext ((reshapeEquiv n σ).symm_apply_apply x.1) }
  rw [Fintype.card_congr heq, Fintype.card_coe, card_bitVecWithNormFinset]

/-- Falling-factorial ratio bound: for `k ≤ a ≤ b` with `0 < b`,
`(a.descFactorial k : ℝ) / (b.descFactorial k : ℝ) ≤ (a / b) ^ k` (`main.tex:777-779`). -/
private theorem descFactorial_div_le_pow {a b : ℕ} (hab : a ≤ b) (hb : 0 < b) :
    ∀ k : ℕ, k ≤ a →
      (a.descFactorial k : ℝ) / (b.descFactorial k : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ k
  | 0, _ => by simp
  | k + 1, hka => by
    have hkb : k < b := lt_of_lt_of_le (Nat.lt_of_succ_le hka) hab
    have hih := descFactorial_div_le_pow hab hb k (Nat.le_of_succ_le hka)
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_comm, pow_succ']
    have hstep : ((a - k : ℕ) : ℝ) / ((b - k : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
      have hbk_pos : (0 : ℝ) < ((b - k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkb)
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
      rw [div_le_div_iff₀ hbk_pos hb_pos]
      rw [Nat.cast_sub (Nat.le_of_succ_le hka), Nat.cast_sub (le_of_lt hkb)]
      have hab_r : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    exact mul_le_mul hstep hih (by positivity) (by positivity)

/-- Binomial ratio inequality: for `a ≤ b` and `0 < b`,
`\binom{a}{k} / \binom{b}{k} ≤ (a / b)^k` (`main.tex:777-779`). -/
private theorem choose_div_choose_le_pow {a b k : ℕ} (hab : a ≤ b) (hb : 0 < b) :
    (a.choose k : ℝ) / (b.choose k : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ k := by
  by_cases hka : k ≤ a
  · have hkb : k ≤ b := le_trans hka hab
    have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hfact_ne : (k.factorial : ℝ) ≠ 0 := ne_of_gt hfact_pos
    have hEq : (a.choose k : ℝ) / (b.choose k : ℝ) =
        (a.descFactorial k : ℝ) / (b.descFactorial k : ℝ) := by
      have ha : (a.descFactorial k : ℝ) = (k.factorial : ℝ) * (a.choose k : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose a k
      have hb' : (b.descFactorial k : ℝ) = (k.factorial : ℝ) * (b.choose k : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose b k
      rw [ha, hb', mul_div_mul_left _ _ hfact_ne]
    rw [hEq]
    exact descFactorial_div_le_pow hab hb k hka
  · have h0 : a.choose k = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hka)
    rw [h0, Nat.cast_zero, zero_div]
    positivity

/-- Exact union-bound inequality on the rejection probability of Algorithm 2:
`Pr[sampleOTrial = none] ≤ σ * (1 - 1 / σ) ^ m` for `1 ≤ n`, `1 ≤ σ`, `m ≤ n * σ`
(`main.tex:778-783`). -/
theorem trialRejectProb_sampleOTrial_toReal_le_sigma_mul_pow {n σ m : ℕ}
    (hn : 1 ≤ n) (hσ : 1 ≤ σ) (hm : m ≤ n * σ) :
    (trialRejectProb (sampleOTrial n σ m)).toReal ≤ (σ : ℝ) * (1 - 1 / (σ : ℝ)) ^ m := by
  classical
  set MatM := { O : Matrix (Fin n) (Fin σ) Bool // matNorm O = m }
  set bad : Finset MatM := Finset.univ.filter fun O : MatM ↦ ∃ j : Fin σ, colNorm O.1 j = 0
  set good : Finset MatM := Finset.univ.filter fun O : MatM ↦ ¬ ∃ j : Fin σ, colNorm O.1 j = 0
  have hgood_card : good.card = Fintype.card (OutMatrix n σ m) := by
    have heq : { O : MatM // O ∈ good } ≃ OutMatrix n σ m :=
      { toFun := fun O ↦
          ⟨O.1.1, O.1.2, fun j ↦ by
            have hng := (Finset.mem_filter.mp O.2).2
            push Not at hng
            exact Nat.pos_of_ne_zero (hng j)⟩
        invFun := fun O ↦
          ⟨⟨O.val, O.norm_eq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ⟨j, hj⟩ ↦ by
            dsimp only at hj
            have := O.colNorm_pos j; omega⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_coe, Fintype.card_congr heq]
  have hsum_card : Fintype.card (OutMatrix n σ m) + bad.card = (n * σ).choose m := by
    rw [← hgood_card]
    have hdisj : Disjoint good bad := by
      rw [Finset.disjoint_left]
      intro O hOg hOb
      exact (Finset.mem_filter.mp hOg).2 (Finset.mem_filter.mp hOb).2
    have hunion : good ∪ bad = Finset.univ := by
      ext O
      simp only [good, bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact (em _).symm
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, card_matWithNorm]
  have hbad_le : bad.card ≤ σ * (n * (σ - 1)).choose m := by
    have hsub : bad ⊆ Finset.univ.biUnion fun j : Fin σ ↦
        Finset.univ.filter fun O : MatM ↦ colNorm O.1 j = 0 := by
      intro O hO
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hO
      rcases hO with ⟨j, hj⟩
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp [hj]⟩
    calc
      bad.card ≤ (Finset.univ.biUnion fun j : Fin σ ↦
          Finset.univ.filter fun O : MatM ↦ colNorm O.1 j = 0).card := Finset.card_le_card hsub
      _ ≤ ∑ j : Fin σ, (Finset.univ.filter fun O : MatM ↦ colNorm O.1 j = 0).card :=
          Finset.card_biUnion_le
      _ = ∑ _j : Fin σ, (n * (σ - 1)).choose m := by
          refine Finset.sum_congr rfl fun j _ ↦ card_single_zero_col j
      _ = σ * (n * (σ - 1)).choose m := by simp
  have hch_pos_nat : 0 < (n * σ).choose m := Nat.choose_pos hm
  have hch_pos : (0 : ℝ) < ((n * σ).choose m : ℝ) := Nat.cast_pos.mpr hch_pos_nat
  -- Express `(trialRejectProb (sampleOTrial n σ m)).toReal` as `bad.card / (n * σ).choose m`.
  have hrej_eq :
      (trialRejectProb (sampleOTrial n σ m)).toReal =
        (bad.card : ℝ) / ((n * σ).choose m : ℝ) := by
    have hsum_enn := trialAcceptProb_add_rejectProb (sampleOTrial n σ m)
    have hsum_real :
        (trialAcceptProb (sampleOTrial n σ m)).toReal +
          (trialRejectProb (sampleOTrial n σ m)).toReal = 1 := by
      rw [← ENNReal.toReal_add (trialAcceptProb_ne_top _) (trialRejectProb_ne_top _), hsum_enn,
        ENNReal.toReal_one]
    have hacc_real :
        (trialAcceptProb (sampleOTrial n σ m)).toReal =
          (Fintype.card (OutMatrix n σ m) : ℝ) / ((n * σ).choose m : ℝ) := by
      rw [trialAcceptProb_sampleOTrial hm, ENNReal.toReal_div, ENNReal.toReal_natCast,
        ENNReal.toReal_natCast]
    have hsum_cast :
        (Fintype.card (OutMatrix n σ m) : ℝ) + (bad.card : ℝ) = ((n * σ).choose m : ℝ) := by
      exact_mod_cast hsum_card
    have hne : ((n * σ).choose m : ℝ) ≠ 0 := ne_of_gt hch_pos
    field_simp at hacc_real ⊢
    nlinarith
  rw [hrej_eq]
  have hchoose_le :
      ((n * (σ - 1)).choose m : ℝ) / ((n * σ).choose m : ℝ) ≤
        (((n * (σ - 1) : ℕ) : ℝ) / ((n * σ : ℕ) : ℝ)) ^ m :=
    choose_div_choose_le_pow (Nat.mul_le_mul_left n (Nat.sub_le σ 1)) (Nat.mul_pos hn hσ)
  have hratio : (((n * (σ - 1) : ℕ) : ℝ) / ((n * σ : ℕ) : ℝ)) = 1 - 1 / (σ : ℝ) := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hσ_ne : (σ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hσ, Nat.cast_one]
    field_simp
  rw [hratio] at hchoose_le
  calc
    (bad.card : ℝ) / ((n * σ).choose m : ℝ)
      ≤ ((σ * (n * (σ - 1)).choose m : ℕ) : ℝ) / ((n * σ).choose m : ℝ) := by
          exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hbad_le) (le_of_lt hch_pos)
    _ = (σ : ℝ) * (((n * (σ - 1)).choose m : ℝ) / ((n * σ).choose m : ℝ)) := by
          rw [Nat.cast_mul, mul_div_assoc]
    _ ≤ (σ : ℝ) * (1 - 1 / (σ : ℝ)) ^ m := by
          exact mul_le_mul_of_nonneg_left hchoose_le (Nat.cast_nonneg σ)

/-- Identical union-bound inequality for Algorithm 5 (`streamTrial`). -/
theorem trialRejectProb_streamTrial_toReal_le_sigma_mul_pow {n m σ : ℕ}
    (hσ1 : 1 ≤ σ) (hσ : σ ≤ n - 1) (hlo : n - 1 ≤ m) (hhi : m ≤ n * σ) :
    (trialRejectProb ((streamTrial n m σ).map Prod.fst)).toReal ≤
      (σ : ℝ) * (1 - 1 / (σ : ℝ)) ^ m := by
  rw [trialRejectProb_streamTrial_eq hσ hlo hhi]
  exact trialRejectProb_sampleOTrial_toReal_le_sigma_mul_pow (by omega) hσ1 hhi

/-! ## Elementary Exponential and Geometric Bounds -/

/-- `(1 - 1 / σ)^m ≤ exp(-m / σ)` for all `1 ≤ σ` and `m : ℕ`. -/
private theorem one_sub_inv_pow_le_exp {σ m : ℕ} (hσ : 1 ≤ σ) :
    (1 - 1 / (σ : ℝ)) ^ m ≤ Real.exp (-(m : ℝ) / (σ : ℝ)) := by
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := Nat.cast_pos.mpr hσ
  have h1le : (1 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ
  have hbase_nn : (0 : ℝ) ≤ 1 - 1 / (σ : ℝ) := by
    have : 1 / (σ : ℝ) ≤ 1 := (div_le_one hσ_pos).mpr h1le
    linarith
  have hbase_le : 1 - 1 / (σ : ℝ) ≤ Real.exp (-(1 / (σ : ℝ))) := by
    have h := Real.add_one_le_exp (-(1 / (σ : ℝ)))
    linarith
  calc
    (1 - 1 / (σ : ℝ)) ^ m ≤ (Real.exp (-(1 / (σ : ℝ)))) ^ m := pow_le_pow_left₀ hbase_nn hbase_le m
    _ = Real.exp ((m : ℝ) * -(1 / (σ : ℝ))) := (Real.exp_nat_mul _ m).symm
    _ = Real.exp (-(m : ℝ) / (σ : ℝ)) := by ring_nf

/-- Under `σ * ln(e * σ) ≤ m`, `σ * (1 - 1 / σ)^m ≤ e⁻¹` (`main.tex:780-782`). -/
private theorem sigma_mul_pow_le_inv_exp {σ m : ℕ} (hσ : 1 ≤ σ)
    (hm : (σ : ℝ) * Real.log (Real.exp 1 * (σ : ℝ)) ≤ (m : ℝ)) :
    (σ : ℝ) * (1 - 1 / (σ : ℝ)) ^ m ≤ (Real.exp 1)⁻¹ := by
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := Nat.cast_pos.mpr hσ
  have heσ_pos : (0 : ℝ) < Real.exp 1 * (σ : ℝ) := mul_pos (Real.exp_pos 1) hσ_pos
  have hdiv : Real.log (Real.exp 1 * (σ : ℝ)) ≤ (m : ℝ) / (σ : ℝ) :=
    (le_div_iff₀' hσ_pos).mpr hm
  calc
    (σ : ℝ) * (1 - 1 / (σ : ℝ)) ^ m
      ≤ (σ : ℝ) * Real.exp (-(m : ℝ) / (σ : ℝ)) :=
          mul_le_mul_of_nonneg_left (one_sub_inv_pow_le_exp hσ) (le_of_lt hσ_pos)
    _ ≤ (σ : ℝ) * Real.exp (-Real.log (Real.exp 1 * (σ : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (le_of_lt hσ_pos)
          have : -(m : ℝ) / (σ : ℝ) = -((m : ℝ) / (σ : ℝ)) := neg_div _ _
          linarith
    _ = (σ : ℝ) * (Real.exp 1 * (σ : ℝ))⁻¹ := by
          rw [Real.exp_neg, Real.exp_log heσ_pos]
    _ = (Real.exp 1)⁻¹ := by
          have hσ_ne : (σ : ℝ) ≠ 0 := ne_of_gt hσ_pos
          have he_ne : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
          field_simp

/-- Converting a real upper bound `p_rej ≤ r < 1` into
`(expectedIterations trial).toReal ≤ (1 - r)⁻¹`. -/
private theorem expectedIterations_toReal_le_of_reject_le {α : Type*} (trial : PMF (Option α))
    {r : ℝ} (hr1 : r < 1) (hrej : (trialRejectProb trial).toReal ≤ r) :
    (expectedIterations trial).toReal ≤ (1 - r)⁻¹ := by
  have hsum_real :
      (trialAcceptProb trial).toReal + (trialRejectProb trial).toReal = 1 := by
    rw [← ENNReal.toReal_add (trialAcceptProb_ne_top _) (trialRejectProb_ne_top _),
      trialAcceptProb_add_rejectProb, ENNReal.toReal_one]
  have hacc_ge : 1 - r ≤ (trialAcceptProb trial).toReal := by linarith
  have h1r_pos : 0 < 1 - r := by linarith
  rw [expectedIterations_eq_inv_acceptProb, ENNReal.toReal_inv]
  exact inv_anti₀ h1r_pos hacc_ge

/-- Converting a real upper bound `p_rej ≤ r` into
`1 - r ^ T ≤ (probTerminatesWithin trial T).toReal`. -/
private theorem probTerminatesWithin_toReal_ge_of_reject_le {α : Type*} (trial : PMF (Option α))
    {r : ℝ} (hrej : (trialRejectProb trial).toReal ≤ r) (T : ℕ) :
    1 - r ^ T ≤ (probTerminatesWithin trial T).toReal := by
  rw [probTerminatesWithin_eq_one_sub_pow]
  have hpow_le : (trialRejectProb trial) ^ T ≤ 1 :=
    pow_le_one₀ zero_le (trialRejectProb_le_one trial)
  have hpow_ne_top : (trialRejectProb trial) ^ T ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top hpow_le
  rw [ENNReal.toReal_sub_of_le hpow_le ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_pow]
  have hpow_real : (trialRejectProb trial).toReal ^ T ≤ r ^ T :=
    pow_le_pow_left₀ ENNReal.toReal_nonneg hrej T
  linarith

/-! ## Lemma `lem: rejection rate` (`main.tex:619, 769`) -/

/-- **Rejection-rate bound (Lemma `lem: rejection rate`, `main.tex:782`)**:
under `m ≥ σ ln(e σ)`, a single iteration of Algorithm 2 rejects with probability at most `e⁻¹`. -/
theorem trialRejectProb_sampleOTrial_le_inv_exp {n σ m : ℕ}
    (hn : 1 ≤ n) (hσ : 1 ≤ σ) (hm_hi : m ≤ n * σ)
    (hm_lo : (σ : ℝ) * Real.log (Real.exp 1 * (σ : ℝ)) ≤ (m : ℝ)) :
    (trialRejectProb (sampleOTrial n σ m)).toReal ≤ (Real.exp 1)⁻¹ :=
  le_trans (trialRejectProb_sampleOTrial_toReal_le_sigma_mul_pow hn hσ hm_hi)
    (sigma_mul_pow_le_inv_exp hσ hm_lo)

/-- Numerical bound `(1 - e⁻¹)⁻¹ ≤ 1.6` (`main.tex:783`). -/
private theorem inv_one_sub_inv_exp_le : (1 - (Real.exp 1)⁻¹)⁻¹ ≤ (1.6 : ℝ) := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hsub_pos : (0 : ℝ) < 1 - (Real.exp 1)⁻¹ := by
    have : (Real.exp 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  rw [inv_le_comm₀ hsub_pos (by norm_num : (0 : ℝ) < 1.6)]
  have hinv_le : (Real.exp 1)⁻¹ ≤ (2.7182818283 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (le_of_lt he)
  linarith [show (1 : ℝ) / 1.6 ≤ 1 - (2.7182818283 : ℝ)⁻¹ by norm_num]

/-- **Lemma `lem: rejection rate`, Part 1 (`main.tex:619`)**:
under `m ≥ σ ln(e σ)`, the expected number of iterations of Algorithm 2 (`sample_O`) is at most
`1.6`. -/
theorem expectedIterations_sampleOTrial_le {n σ m : ℕ}
    (hn : 1 ≤ n) (hσ : 1 ≤ σ) (hm_hi : m ≤ n * σ)
    (hm_lo : (σ : ℝ) * Real.log (Real.exp 1 * (σ : ℝ)) ≤ (m : ℝ)) :
    (expectedIterations (sampleOTrial n σ m)).toReal ≤ (1.6 : ℝ) := by
  have hlt1 : (Real.exp 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [Real.exp_one_gt_d9])
  exact le_trans
    (expectedIterations_toReal_le_of_reject_le (sampleOTrial n σ m) hlt1
      (trialRejectProb_sampleOTrial_le_inv_exp hn hσ hm_hi hm_lo))
    inv_one_sub_inv_exp_le

/-- **Lemma `lem: rejection rate`, Part 1 for Algorithm 5 (`main.tex:619`)**:
under `m ≥ σ ln(e σ)`, the expected number of trials of Algorithm 5 (`sample_D_constant_space`)
is at most `1.6`. -/
theorem expectedIterations_streamTrial_le {n m σ : ℕ}
    (hσ1 : 1 ≤ σ) (hσ : σ ≤ n - 1) (hlo : n - 1 ≤ m) (hhi : m ≤ n * σ)
    (hm_lo : (σ : ℝ) * Real.log (Real.exp 1 * (σ : ℝ)) ≤ (m : ℝ)) :
    (expectedIterations ((streamTrial n m σ).map Prod.fst)).toReal ≤ (1.6 : ℝ) := by
  have heq : expectedIterations ((streamTrial n m σ).map Prod.fst) =
      expectedIterations (sampleOTrial n σ m) := by
    unfold expectedIterations
    rw [trialRejectProb_streamTrial_eq hσ hlo hhi]
  rw [heq]
  exact expectedIterations_sampleOTrial_le (by omega) hσ1 hhi hm_lo

/-- Automatic positivity `1 ≤ m` from `1 ≤ σ` and `σ ln(e σ) ≤ m`. -/
private theorem one_le_m_of_sigma_log {σ m : ℕ} (hσ : 1 ≤ σ)
    (hm_lo : (σ : ℝ) * Real.log (Real.exp 1 * (σ : ℝ)) ≤ (m : ℝ)) : 1 ≤ m := by
  have hσ_ge : (1 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ
  have he_le : Real.exp 1 ≤ Real.exp 1 * (σ : ℝ) := by nlinarith [Real.exp_pos 1]
  have hlog_ge : (1 : ℝ) ≤ Real.log (Real.exp 1 * (σ : ℝ)) := by
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 * (σ : ℝ)) := Real.log_le_log (Real.exp_pos 1) he_le
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by nlinarith
  exact_mod_cast hm_ge

/-- **Lemma `lem: rejection rate`, Part 2 (`main.tex:620, 783`)**:
under `m ≥ σ ln(e σ)`, for every `c : ℝ` (in particular every constant `c > 0`), Algorithm 2
terminates within `⌈c ln m⌉` iterations with probability at least `1 - m^{-c}`. -/
theorem probTerminatesWithin_sampleOTrial_ge {n σ m : ℕ}
    (hn : 1 ≤ n) (hσ : 1 ≤ σ) (hm_hi : m ≤ n * σ)
    (hm_lo : (σ : ℝ) * Real.log (Real.exp 1 * (σ : ℝ)) ≤ (m : ℝ))
    (c : ℝ) :
    1 - (m : ℝ) ^ (-c) ≤
      (probTerminatesWithin (sampleOTrial n σ m) ⌈c * Real.log (m : ℝ)⌉₊).toReal := by
  have hm1 : 1 ≤ m := one_le_m_of_sigma_log hσ hm_lo
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hceil : c * Real.log (m : ℝ) ≤ (⌈c * Real.log (m : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hpow : ((Real.exp 1)⁻¹) ^ ⌈c * Real.log (m : ℝ)⌉₊ ≤ (m : ℝ) ^ (-c) := by
    calc
      ((Real.exp 1)⁻¹) ^ ⌈c * Real.log (m : ℝ)⌉₊
        = (Real.exp (-1)) ^ ⌈c * Real.log (m : ℝ)⌉₊ := by rw [Real.exp_neg]
      _ = Real.exp ((⌈c * Real.log (m : ℝ)⌉₊ : ℝ) * (-1)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (Real.log (m : ℝ) * (-c)) := Real.exp_le_exp.mpr (by linarith)
      _ = (m : ℝ) ^ (-c) := (Real.rpow_def_of_pos hm_pos (-c)).symm
  have hbase := probTerminatesWithin_toReal_ge_of_reject_le (sampleOTrial n σ m)
    (trialRejectProb_sampleOTrial_le_inv_exp hn hσ hm_hi hm_lo) ⌈c * Real.log (m : ℝ)⌉₊
  linarith

/-- **Lemma `lem: rejection rate`, Part 2 for Algorithm 5 (`main.tex:620`)**:
under `m ≥ σ ln(e σ)`, for every `c : ℝ` (in particular every constant `c > 0`), Algorithm 5
terminates within `⌈c ln m⌉` trials with probability at least `1 - m^{-c}`. -/
theorem probTerminatesWithin_streamTrial_ge {n m σ : ℕ}
    (hσ1 : 1 ≤ σ) (hσ : σ ≤ n - 1) (hlo : n - 1 ≤ m) (hhi : m ≤ n * σ)
    (hm_lo : (σ : ℝ) * Real.log (Real.exp 1 * (σ : ℝ)) ≤ (m : ℝ))
    (c : ℝ) :
    1 - (m : ℝ) ^ (-c) ≤
      (probTerminatesWithin ((streamTrial n m σ).map Prod.fst) ⌈c * Real.log (m : ℝ)⌉₊).toReal := by
  have heq : probTerminatesWithin ((streamTrial n m σ).map Prod.fst) ⌈c * Real.log (m : ℝ)⌉₊ =
      probTerminatesWithin (sampleOTrial n σ m) ⌈c * Real.log (m : ℝ)⌉₊ := by
    rw [probTerminatesWithin_eq_one_sub_pow, probTerminatesWithin_eq_one_sub_pow,
      trialRejectProb_streamTrial_eq hσ hlo hhi]
  rw [heq]
  exact probTerminatesWithin_sampleOTrial_ge (by omega) hσ1 hhi hm_lo c

/-! ## Alphabet Regime `σ ≤ m / ln m` and Main Theorem 1 (`main.tex:233-236, 624-627`) -/

/-- `1 ≤ σ` and `σ ≤ m / ln m` automatically force `2 ≤ m` (since `ln 0 = ln 1 = 0`). -/
private theorem two_le_m_of_sigma_le_m_div_log {σ m : ℕ} (hσ : 1 ≤ σ)
    (hreg : (σ : ℝ) ≤ (m : ℝ) / Real.log (m : ℝ)) : 2 ≤ m := by
  by_contra hlt
  have h01 : m = 0 ∨ m = 1 := by omega
  rcases h01 with rfl | rfl
  · simp at hreg
    have : (1 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ
    linarith
  · simp at hreg
    have : (1 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ
    linarith

/-- For `m ≥ 16`, `σ ≤ m / ln m` implies `σ ln(e σ) ≤ m` (`main.tex:624-625`), since
`ln 16 = 4 ln 2 > e`. -/
theorem sigma_mul_log_exp_mul_le_of_ge_16 {σ m : ℕ} (hσ : 1 ≤ σ) (hm16 : 16 ≤ m)
    (hreg : (σ : ℝ) ≤ (m : ℝ) / Real.log (m : ℝ)) :
    (σ : ℝ) * Real.log (Real.exp 1 * (σ : ℝ)) ≤ (m : ℝ) := by
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have he : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hlog16 : Real.exp 1 ≤ Real.log (16 : ℝ) := by
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h16, Real.log_pow]
    norm_num
    linarith
  have hm_ge16 : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm16
  have he_le_logm : Real.exp 1 ≤ Real.log (m : ℝ) :=
    le_trans hlog16 (Real.log_le_log (by norm_num) hm_ge16)
  have hlogm_pos : (0 : ℝ) < Real.log (m : ℝ) := lt_of_lt_of_le (Real.exp_pos 1) he_le_logm
  have hσ_mul : (σ : ℝ) * Real.log (m : ℝ) ≤ (m : ℝ) := (le_div_iff₀ hlogm_pos).mp hreg
  have heσ_le_m : Real.exp 1 * (σ : ℝ) ≤ (m : ℝ) := by
    calc
      Real.exp 1 * (σ : ℝ) ≤ Real.log (m : ℝ) * (σ : ℝ) :=
        mul_le_mul_of_nonneg_right he_le_logm (Nat.cast_nonneg σ)
      _ = (σ : ℝ) * Real.log (m : ℝ) := mul_comm _ _
      _ ≤ (m : ℝ) := hσ_mul
  have heσ_pos : (0 : ℝ) < Real.exp 1 * (σ : ℝ) :=
    mul_pos (Real.exp_pos 1) (Nat.cast_pos.mpr hσ)
  calc
    (σ : ℝ) * Real.log (Real.exp 1 * (σ : ℝ))
      ≤ (σ : ℝ) * Real.log (m : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log heσ_pos heσ_le_m) (Nat.cast_nonneg σ)
    _ ≤ (m : ℝ) := hσ_mul

/-- Small-`m` bound: `σ ≤ m / ln m` implies `(m : ℝ) ^ σ ≤ (Real.exp 1) ^ m`. -/
private theorem m_pow_sigma_le_exp_pow {σ m : ℕ} (hm2 : 2 ≤ m)
    (hreg : (σ : ℝ) ≤ (m : ℝ) / Real.log (m : ℝ)) :
    (m : ℝ) ^ σ ≤ (Real.exp 1) ^ m := by
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hlogm_pos : (0 : ℝ) < Real.log (m : ℝ) := Real.log_pos hm_gt1
  have hmul : (σ : ℝ) * Real.log (m : ℝ) ≤ (m : ℝ) := (le_div_iff₀ hlogm_pos).mp hreg
  have hexp : Real.exp ((σ : ℝ) * Real.log (m : ℝ)) ≤ Real.exp (m : ℝ) := Real.exp_le_exp.mpr hmul
  rw [Real.exp_nat_mul, Real.exp_log hm_pos] at hexp
  have hrhs : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
    rw [← Real.exp_nat_mul, mul_one]
  rwa [hrhs] at hexp

/-- For ALL valid parameters with `1 ≤ σ ≤ m / ln m` (including small `m ∈ {2, ..., 15}`),
`σ * (1 - 1 / σ)^m ≤ 1 / 2`. -/
private theorem sigma_mul_pow_le_half_of_sigma_le_m_div_log {σ m : ℕ} (hσ : 1 ≤ σ)
    (hreg : (σ : ℝ) ≤ (m : ℝ) / Real.log (m : ℝ)) :
    (σ : ℝ) * (1 - 1 / (σ : ℝ)) ^ m ≤ (1 / 2 : ℝ) := by
  have hm2 : 2 ≤ m := two_le_m_of_sigma_le_m_div_log hσ hreg
  by_cases hm16 : 16 ≤ m
  · have h1 := sigma_mul_pow_le_inv_exp hσ (sigma_mul_log_exp_mul_le_of_ge_16 hσ hm16 hreg)
    have h2 : (Real.exp 1)⁻¹ ≤ (1 / 2 : ℝ) := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [one_div]
      exact inv_anti₀ (by norm_num) he
    exact le_trans h1 h2
  · have hpow := m_pow_sigma_le_exp_pow hm2 hreg
    have he272 : (Real.exp 1) ^ m ≤ (2.72 : ℝ) ^ m :=
      pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (by linarith [Real.exp_one_lt_d9]) m
    have hpow272 : (m : ℝ) ^ σ ≤ (2.72 : ℝ) ^ m := le_trans hpow he272
    -- Helper: if `(2.72 : ℝ) ^ m < (m : ℝ) ^ k`, then `σ < k`.
    have hlt_of_gt : ∀ k : ℕ, (2.72 : ℝ) ^ m < (m : ℝ) ^ k → σ < k := by
      intro k hk
      by_contra hge
      push Not at hge
      have hmono : (m : ℝ) ^ k ≤ (m : ℝ) ^ σ :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ m)) hge
      linarith
    -- Helper: for concrete `σ` and `m₀ ≤ m`, reduce `(1 - 1/σ)^m ≤ (1 - 1/σ)^m₀`.
    have hmono_m : ∀ (m₀ : ℕ), m₀ ≤ m →
        (σ : ℝ) * (1 - 1 / (σ : ℝ)) ^ m ≤ (σ : ℝ) * (1 - 1 / (σ : ℝ)) ^ m₀ := by
      intro m₀ hm₀
      have hσ_pos : (0 : ℝ) < (σ : ℝ) := Nat.cast_pos.mpr hσ
      have h1le : (1 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ
      have h0 : (0 : ℝ) ≤ 1 - 1 / (σ : ℝ) := by
        have : 1 / (σ : ℝ) ≤ 1 := (div_le_one hσ_pos).mpr h1le; linarith
      have h1 : 1 - 1 / (σ : ℝ) ≤ 1 := by
        have : (0 : ℝ) ≤ 1 / (σ : ℝ) := by positivity
        linarith
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0 h1 hm₀) (le_of_lt hσ_pos)
    have hm15 : m ≤ 15 := by omega
    by_cases hm4 : m ≤ 4
    · have hσ_lt : σ < 3 := by
        refine hlt_of_gt 3 ?_
        interval_cases m <;> norm_num
      have hle := hmono_m 2 (by omega)
      interval_cases σ <;> norm_num at hle ⊢ <;> linarith
    · by_cases hm8 : m ≤ 8
      · have hσ_lt : σ < 4 := by
          refine hlt_of_gt 4 ?_
          interval_cases m <;> norm_num
        have hle := hmono_m 5 (by omega)
        interval_cases σ <;> norm_num at hle ⊢ <;> linarith
      · by_cases hm12 : m ≤ 12
        · have hσ_lt : σ < 5 := by
            refine hlt_of_gt 5 ?_
            interval_cases m <;> norm_num
          have hle := hmono_m 9 (by omega)
          interval_cases σ <;> norm_num at hle ⊢ <;> linarith
        · have hσ_lt : σ < 6 := by
            refine hlt_of_gt 6 ?_
            interval_cases m <;> norm_num
          have hle := hmono_m 13 (by omega)
          interval_cases σ <;> norm_num at hle ⊢ <;> linarith

/-- Under `σ ≤ m / ln m`, the single-trial rejection probability of Algorithm 2 (and Algorithm 5)
is at most `1 / 2` for ALL valid parameter triples `(n, m, σ)`. -/
theorem trialRejectProb_sampleOTrial_le_half_of_sigma_le_m_div_log {n σ m : ℕ}
    (hn : 1 ≤ n) (hσ : 1 ≤ σ) (hm_hi : m ≤ n * σ)
    (hreg : (σ : ℝ) ≤ (m : ℝ) / Real.log (m : ℝ)) :
    (trialRejectProb (sampleOTrial n σ m)).toReal ≤ (1 / 2 : ℝ) :=
  le_trans (trialRejectProb_sampleOTrial_toReal_le_sigma_mul_pow hn hσ hm_hi)
    (sigma_mul_pow_le_half_of_sigma_le_m_div_log hσ hreg)

/-- Under `σ ≤ m / ln m`, the expected number of trials of Algorithm 5 is at most `2` (`O(1)`). -/
theorem expectedIterations_streamTrial_le_two {n m σ : ℕ}
    (hσ1 : 1 ≤ σ) (hσ : σ ≤ n - 1) (hlo : n - 1 ≤ m) (hhi : m ≤ n * σ)
    (hreg : (σ : ℝ) ≤ (m : ℝ) / Real.log (m : ℝ)) :
    (expectedIterations ((streamTrial n m σ).map Prod.fst)).toReal ≤ (2 : ℝ) := by
  have heq : expectedIterations ((streamTrial n m σ).map Prod.fst) =
      expectedIterations (sampleOTrial n σ m) := by
    unfold expectedIterations
    rw [trialRejectProb_streamTrial_eq hσ hlo hhi]
  rw [heq]
  have h1 := expectedIterations_toReal_le_of_reject_le (sampleOTrial n σ m) (by norm_num)
    (trialRejectProb_sampleOTrial_le_half_of_sigma_le_m_div_log (by omega) hσ1 hhi hreg)
  linarith [show (1 - (1 / 2 : ℝ))⁻¹ = (2 : ℝ) by norm_num]

/-- **Main Theorem 1 (`th:main theorem`, `main.tex:233-236`)**:
For every valid parameter triple `(n, m, σ)` with `1 ≤ σ ≤ m / ln m`, Algorithm 5
(`sampleDConstSpace` / `streamTrial`):
1. Generates a uniformly distributed WDFA from `\mathcal{D}_{n, m, \sigma}`, streamed directly as a
   labeled edge list (`toEdgeList`).
2. Uses `streamWorkingSpaceWords = 11` (`O(1)`) integer words of working space, independent of
   `n, m, σ`.
3. Runs each trial in at most `m` iterations of its `while` loop (`res.2 ≤ m`).
4. Runs in at most `2 m` (`O(m)`) expected `while`-loop steps (`exactExpectedSteps`).
5. For every constant `c > 0`, terminates within `⌈c log₂ m⌉` trials (hence at most
   `⌈c log₂ m⌉ * m = O(m log m)` total `while`-loop steps) with probability at least
   `1 - m^{-c}`. -/
theorem main_theorem_random_wdfa {n m σ : ℕ}
    (hσ1 : 1 ≤ σ) (hσ : σ ≤ n - 1) (hlo : n - 1 ≤ m) (hhi : m ≤ n * σ)
    (hreg : (σ : ℝ) ≤ (m : ℝ) / Real.log (m : ℝ)) :
    have : Nonempty (WDFA n m σ) := (nonempty_wdfa_iff n m σ).mpr ⟨hσ, hlo, hhi⟩
    sampleDConstSpace n m σ hσ hlo hhi = (uniformOfFintype (WDFA n m σ)).map toEdgeList ∧
    streamWorkingSpaceWords = 11 ∧
    (∀ res ∈ (streamTrial n m σ).support, res.2 ≤ m) ∧
    (exactExpectedSteps (streamTrial n m σ)).toReal ≤ 2 * (m : ℝ) ∧
    (∀ c : ℝ,
      1 - (m : ℝ) ^ (-c) ≤
        (probTerminatesWithin ((streamTrial n m σ).map Prod.fst)
          ⌈c * Real.logb 2 (m : ℝ)⌉₊).toReal) := by
  have : Nonempty (WDFA n m σ) := (nonempty_wdfa_iff n m σ).mpr ⟨hσ, hlo, hhi⟩
  refine ⟨sampleDConstSpace_eq_uniform hσ hlo hhi, rfl, fun _ h ↦ streamTrial_steps_le h, ?_, ?_⟩
  · have hsteps_le := exactExpectedSteps_streamTrial_le n m σ
    have hiters_le := expectedIterations_streamTrial_le_two hσ1 hσ hlo hhi hreg
    have hiters_ne_top : expectedIterations ((streamTrial n m σ).map Prod.fst) ≠ ⊤ := by
      rw [expectedIterations_eq_inv_acceptProb, ENNReal.inv_ne_top,
        trialAcceptProb_streamTrial_eq hσ hlo hhi]
      exact trialAcceptProb_sampleOTrial_ne_zero (le_trans hσ hlo) hhi
    have hprod_ne_top :
        expectedIterations ((streamTrial n m σ).map Prod.fst) * (m : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.mul_ne_top hiters_ne_top (ENNReal.natCast_ne_top m)
    have htoReal_le :
        (exactExpectedSteps (streamTrial n m σ)).toReal ≤
          (expectedIterations ((streamTrial n m σ).map Prod.fst) * (m : ℝ≥0∞)).toReal :=
      ENNReal.toReal_mono hprod_ne_top hsteps_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at htoReal_le
    exact le_trans htoReal_le (mul_le_mul_of_nonneg_right hiters_le (Nat.cast_nonneg m))
  · intro c
    have hm2 : 2 ≤ m := two_le_m_of_sigma_le_m_div_log hσ1 hreg
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrej : (trialRejectProb ((streamTrial n m σ).map Prod.fst)).toReal ≤ (1 / 2 : ℝ) := by
      rw [trialRejectProb_streamTrial_eq hσ hlo hhi]
      exact trialRejectProb_sampleOTrial_le_half_of_sigma_le_m_div_log (by omega) hσ1 hhi hreg
    have hbase := probTerminatesWithin_toReal_ge_of_reject_le ((streamTrial n m σ).map Prod.fst)
      hrej ⌈c * Real.logb 2 (m : ℝ)⌉₊
    set T : ℕ := ⌈c * Real.logb 2 (m : ℝ)⌉₊
    have hT_ge : c * Real.logb 2 (m : ℝ) ≤ (T : ℝ) := Nat.le_ceil _
    have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hpow : ((1 / 2 : ℝ)) ^ T ≤ (m : ℝ) ^ (-c) := by
      have h12 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
      calc
        ((1 / 2 : ℝ)) ^ T
          = (Real.exp (-Real.log 2)) ^ T := by rw [h12]
        _ = Real.exp ((T : ℝ) * (-Real.log 2)) := (Real.exp_nat_mul _ T).symm
        _ ≤ Real.exp ((c * Real.logb 2 (m : ℝ)) * (-Real.log 2)) := by
            refine Real.exp_le_exp.mpr ?_
            nlinarith
        _ = Real.exp (Real.log (m : ℝ) * (-c)) := by
            congr 1
            rw [Real.logb]
            have hne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
            field_simp
        _ = (m : ℝ) ^ (-c) := (Real.rpow_def_of_pos hm_pos (-c)).symm
    linarith

/-- Sharper constant for `m ≥ 16` (`main.tex:624-627`): under `σ ≤ m / ln m` and `16 ≤ m`,
Algorithm 5 runs in at most `1.6 m` expected `while`-loop steps and terminates within `⌈c ln m⌉`
trials with probability at least `1 - m^{-c}` for every `c : ℝ` (in particular `c > 0`). -/
theorem main_theorem_random_wdfa_large_m {n m σ : ℕ}
    (hσ1 : 1 ≤ σ) (hσ : σ ≤ n - 1) (hlo : n - 1 ≤ m) (hhi : m ≤ n * σ) (hm16 : 16 ≤ m)
    (hreg : (σ : ℝ) ≤ (m : ℝ) / Real.log (m : ℝ)) :
    (exactExpectedSteps (streamTrial n m σ)).toReal ≤ (1.6 : ℝ) * (m : ℝ) ∧
    (∀ c : ℝ,
      1 - (m : ℝ) ^ (-c) ≤
        (probTerminatesWithin ((streamTrial n m σ).map Prod.fst)
          ⌈c * Real.log (m : ℝ)⌉₊).toReal) := by
  have hcond := sigma_mul_log_exp_mul_le_of_ge_16 hσ1 hm16 hreg
  refine ⟨?_, fun c ↦ probTerminatesWithin_streamTrial_ge hσ1 hσ hlo hhi hcond c⟩
  have hsteps_le := exactExpectedSteps_streamTrial_le n m σ
  have hiters_le := expectedIterations_streamTrial_le hσ1 hσ hlo hhi hcond
  have hiters_ne_top : expectedIterations ((streamTrial n m σ).map Prod.fst) ≠ ⊤ := by
    rw [expectedIterations_eq_inv_acceptProb, ENNReal.inv_ne_top,
      trialAcceptProb_streamTrial_eq hσ hlo hhi]
    exact trialAcceptProb_sampleOTrial_ne_zero (le_trans hσ hlo) hhi
  have hprod_ne_top :
      expectedIterations ((streamTrial n m σ).map Prod.fst) * (m : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top hiters_ne_top (ENNReal.natCast_ne_top m)
  have htoReal_le :
      (exactExpectedSteps (streamTrial n m σ)).toReal ≤
        (expectedIterations ((streamTrial n m σ).map Prod.fst) * (m : ℝ≥0∞)).toReal :=
    ENNReal.toReal_mono hprod_ne_top hsteps_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at htoReal_le
  exact le_trans htoReal_le (mul_le_mul_of_nonneg_right hiters_le (Nat.cast_nonneg m))

end Papers.arxiv_2307_07267
