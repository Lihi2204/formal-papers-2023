module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Banghua Zhu, Ziao Wang, Nadim Ghaddar,
   Jiantao Jiao, Lele Wang, "Noisy Computing of the $\mathsf{OR}$ and $\mathsf{MAX}$ Functions",
   arXiv:2309.03986 (v1), https://arxiv.org/abs/2309.03986. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03986.NoisyOR
public import Papers.arxiv_2309_03986.NoisyORLower
public import Papers.arxiv_2309_03986.ProdBernoulli

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Papers.arxiv_2309_03986.SeqCompose
import Papers.arxiv_2309_03986.TournamentSeq

/-!
# Actual Algorithm 3 (`NoisyOR`) Sequential Strategies and Performance Guarantees

This module constructs the literal and repaired two-stage `\textsc{NoisyOR}` adaptive sequential
algorithms (`noisyOrSeq`, `noisyOrRepairedSeq`, `noisyOrRescaledSeq`, Algorithm 3) from
Banghua Zhu, Ziao Wang, Nadim Ghaddar, Jiantao Jiao, and Lele Wang, *"Noisy Computing of the
$\mathsf{OR}$ and $\mathsf{MAX}$ Functions"* (`arXiv:2309.03986v1`), and proves:
- exact finite expected total query bounds (Lemma 3.4);
- worst-case $\mathsf{OR}(\mathbf{x}) = 1$ error bounds `≤ 2δ`
  (`noisyOrRepairedSeq_errorProb_true_le`) and `≤ 3δ` (`noisyOrSeq_errorProb_true_le`);
- all-zero ($\mathsf{OR}(\mathbf{x}) = 0$) finite-sample bounds (`noisyOrSeq_errorProb_false_le`,
  `noisyOrRepairedSeq_errorProb_false_le`) and uniform vanishing-`δ` Lemma 3.3 bound
  (`noisyOr_stage1_tail_eventually_le`, `noisyOrRepairedSeq_errorProb_le_eventually`);
- explicit fixed-`δ < 1/2` counterexamples to literal Lemma 3.3 on all-zero inputs when `δ > 1/e`
  (`noisyOrSeq_fixed_delta_counterexample`, `noisyOrRepairedSeq_fixed_delta_counterexample`);
- joint Theorem 2.2 summaries on `noisyOrRescaledSeq` (`thm_or_upper_summary`) and on the
  canonical `RandSeqPolicy` interface `noisyOrRescaledPolicy` (`thm_or_upper_policy_summary`,
  `thm_or_upper_policy_uniform`);
- concrete intended-domain witness for `noisyOrRescaledPolicy`
  (`exists_noisyOrAlgo_intended_domain_witness`).

## Main declarations

- `activeIndices`, `noisyOrSeq`, `noisyOrRepairedSeq`, `noisyOrRescaledSeq`,
  `noisyOrRescaledPolicy`, `noisyOrSeq_expectedTotalQueries_le`,
  `noisyOrRepairedSeq_expectedTotalQueries_le`, `noisyOrRescaledSeq_expectedTotalQueries_le`,
  `noisyOrRepairedSeq_errorProb_true_le`, `noisyOrSeq_errorProb_true_le`,
  `noisyOrSeq_errorProb_false_le`, `noisyOrRepairedSeq_errorProb_false_le`,
  `noisyOr_stage1_tail_eventually_le`, `noisyOrRepairedSeq_errorProb_le_eventually`,
  `noisyOrSeq_fixed_delta_counterexample`, `noisyOrRepairedSeq_fixed_delta_counterexample`,
  `thm_or_upper_summary`, `thm_or_upper_policy_summary`, `thm_or_upper_policy_uniform`,
  `exists_noisyOrAlgo_intended_domain_witness`.

## Source correspondence

- `journal_paper.tex`:
  - Section 2.3 (lines 244–250).
  - Section 3.2 (lines 381–478).

## Formalization Notes

- **Lemma 3.3 fixed-`δ < 1/2` hypothesis (`arXiv:2309.03986v1`, lines 409–411)**:
  1. Line 11 of Algorithm 3 calls `\textsc{Tournament\_OR}(y, δ, p)` without `δ/2` rescaling;
     replacing it by `tournamentOrRescaledSeq` yields `≤ 2δ` on `OR(x) = 1`
     (`noisyOrRepairedSeq_errorProb_true_le`).
  2. Even with `tournamentOrRescaledSeq`, the Lemma 3.3 claim for arbitrary fixed `δ < 1/2` fails
     on all-zero inputs when `δ > 1/e` (so `δ log(1/δ) < δ`): at `n = 1000, δ = p = 9/20 < 1/2`,
     `Bin(n, δ)` exceeds the Line 8 threshold with probability `> 0.94 > 2δ = 9/10`
     (`noisyOrSeq_fixed_delta_counterexample`, `noisyOrRepairedSeq_fixed_delta_counterexample`).
     In the vanishing-`δ` regime `δ → 0` (Lemma 3.3 proof, lines 426–450), the Stage 1 tail is
     eventually `≤ δ`, so `noisyOrRepairedSeq` achieves error `≤ 2δ` across all `x : Fin n → Bool`
     (`noisyOrRepairedSeq_errorProb_le_eventually`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2309_03986

/-! ### Actual Algorithm 3 (`NoisyOR`) Realizations and Finite/Asymptotic Guarantees -/

/-- Active candidate index list $\mathbf{y}$ collected in Lines 1–5 of Algorithm 3
(`\textsc{NoisyOR}`). -/
def activeIndices {n : ℕ} (v : Fin n → Bool) : List (Fin n) :=
  (List.finRange n).filter fun i ↦ v i

theorem activeIndices_def {n : ℕ} (v : Fin n → Bool) :
    activeIndices v = (List.finRange n).filter fun i ↦ v i := by
  unfold activeIndices; rfl

theorem mem_activeIndices_iff {n : ℕ} (v : Fin n → Bool) (i : Fin n) :
    i ∈ activeIndices v ↔ v i = true := by
  simp [activeIndices_def]

theorem activeIndices_nodup {n : ℕ} (v : Fin n → Bool) : (activeIndices v).Nodup := by
  rw [activeIndices_def]
  exact (List.nodup_finRange n).filter _

theorem activeIndices_length {n : ℕ} (v : Fin n → Bool) :
    (activeIndices v).length = boolCountTrue v := by
  rw [boolCountTrue_def, ← List.toFinset_card_of_nodup (activeIndices_nodup v)]
  congr 1; ext i; simp [mem_activeIndices_iff]

theorem activeIndices_length_le {n : ℕ} (v : Fin n → Bool) :
    (activeIndices v).length ≤ n := by
  rw [activeIndices_length, boolCountTrue_def]
  simpa using (Finset.univ.filter fun i : Fin n ↦ v i = true).card_le_univ

private noncomputable def noisyOrCont {n : ℕ} (δ : ℝ)
    (tor : (r : ℕ) → (Fin r → Fin n) → SeqStrategy (Fin n) Bool)
    (v : Fin n → Bool) : SeqStrategy (Fin n) Bool :=
  let S := activeIndices v
  if S.length = 0 then SeqStrategy.pure false
  else if noisyOrStage1Cutoff n δ ≤ (S.length : ℝ) then SeqStrategy.pure true
  else tor S.length fun j ↦ S[j]

private noncomputable def noisyOrWith (n : ℕ) (δ p : ℝ)
    (tor : (r : ℕ) → (Fin r → Fin n) → SeqStrategy (Fin n) Bool) :
    SeqStrategy (Fin n) Bool :=
  (SeqStrategy.seqFinM n fun i ↦ checkBitSeq δ p i).bind (noisyOrCont δ tor)

/-- Literal Algorithm 3 (`\textsc{NoisyOR}`): runs `CheckBit(x_i, δ, p)` on
all `n` bits, collects active indices `S`, returns `false` if `S = []`, `true` if `|S| ≥
max(log n, n δ log(1/δ))`, and `Tournament_OR(S, δ, p)` (`tournamentOrSeq`) otherwise. -/
noncomputable def noisyOrSeq (n : ℕ) (δ p : ℝ) : SeqStrategy (Fin n) Bool :=
  noisyOrWith n δ p (tournamentOrSeq δ p)

private theorem noisyOrSeq_def (n : ℕ) (δ p : ℝ) :
    noisyOrSeq n δ p = noisyOrWith n δ p (tournamentOrSeq δ p) := by
  unfold noisyOrSeq; rfl

/-- Algorithm 3 (`\textsc{NoisyOR}`) using rescaled `\textsc{Tournament\_OR}` (`δ/2` subroutine
tolerance via Lemma 3.2) on Line 11 so that `OR(x) = 1` error probability is `≤ 2δ`. -/
noncomputable def noisyOrRepairedSeq (n : ℕ) (δ p : ℝ) : SeqStrategy (Fin n) Bool :=
  noisyOrWith n δ p (tournamentOrRescaledSeq δ p)

private theorem noisyOrRepairedSeq_def (n : ℕ) (δ p : ℝ) :
    noisyOrRepairedSeq n δ p = noisyOrWith n δ p (tournamentOrRescaledSeq δ p) := by
  unfold noisyOrRepairedSeq; rfl

/-- Rescaled Algorithm 3 (`\textsc{NoisyOR}`) run with tolerance `δ / 2` for Theorem 2.2 so that
the overall error probability is at most `δ`. -/
noncomputable def noisyOrRescaledSeq (n : ℕ) (δ p : ℝ) : SeqStrategy (Fin n) Bool :=
  noisyOrRepairedSeq n (δ / 2) p

theorem noisyOrRescaledSeq_def (n : ℕ) (δ p : ℝ) :
    noisyOrRescaledSeq n δ p = noisyOrRepairedSeq n (δ / 2) p := by
  unfold noisyOrRescaledSeq; rfl

/-- Rescaled Algorithm 3 (`\textsc{NoisyOR}`) packaged as a `RandSeqPolicy Unit (Fin n) Bool`
via `RandSeqPolicy.deterministic`, sharing the canonical carrier of Theorem 2.1. -/
noncomputable def noisyOrRescaledPolicy (n : ℕ) (δ p : ℝ) :
    RandSeqPolicy Unit (Fin n) Bool :=
  RandSeqPolicy.deterministic (noisyOrRescaledSeq n δ p)

/-- Definitional unfolding of `noisyOrRescaledPolicy`. -/
theorem noisyOrRescaledPolicy_def (n : ℕ) (δ p : ℝ) :
    noisyOrRescaledPolicy n δ p = RandSeqPolicy.deterministic (noisyOrRescaledSeq n δ p) := by
  unfold noisyOrRescaledPolicy; rfl

private lemma orQueryEnv_mem_Icc_or {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : Fin n → Bool) (q : Fin n) : orQueryEnv p x q ∈ Set.Icc 0 1 := by
  rw [orQueryEnv_def]; exact bscBitParam_mem_Icc hp0 hp1 _

private lemma sum_outputProb_eq_one_fin {Q α : Type*} [Fintype α] [DecidableEq α]
    (s : SeqStrategy Q α) {ν : Q → ℝ} (hν : ∀ q, ν q ∈ Set.Icc 0 1)
    (hfin : s.ennrealExpectedTotalQueries ν ≠ ⊤) :
    ∑ a : α, s.outputProb ν a = 1 := by
  have hbound : ∀ n : ℕ, (n : ℝ) * (s.evalTree n).outputProb ν none ≤
      s.expectedTotalQueries ν := fun n ↦ by
    rw [SeqStrategy.evalTree_def]
    exact (s.nat_mul_outputProb_none_le_expectedTotalQueries hν n []).trans
      ((SeqStrategy.evalTree_def s n) ▸ s.evalTree_expectedTotalQueries_le ν n hfin)
  have hdiv : Tendsto (fun n : ℕ ↦ s.expectedTotalQueries ν / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hnone : Tendsto (fun n : ℕ ↦ (s.evalTree n).outputProb ν none) atTop (nhds 0) := by
    refine squeeze_zero'
      (Eventually.of_forall fun n ↦ (s.evalTree n).outputProb_nonneg hν none) ?_ hdiv
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (le_div_iff₀' (Nat.cast_pos.mpr hn)).mpr (hbound n)
  have hsum := s.sum_ennrealOutputProb_eq_one_of_tendsto_none hν hnone
  simp_rw [SeqStrategy.outputProb_def]
  rw [← ENNReal.toReal_sum (fun a _ ↦ s.ennrealOutputProb_ne_top hν a), hsum, ENNReal.toReal_one]

private lemma sum_bool_outputProb_eq_one_or {Q : Type*} (s : SeqStrategy Q Bool) {ν : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) (hfin : s.ennrealExpectedTotalQueries ν ≠ ⊤) :
    s.outputProb ν false + s.outputProb ν true = 1 := by
  have h := sum_outputProb_eq_one_fin s hν hfin
  rwa [Fintype.sum_bool, add_comm] at h

private lemma stage1_outputProb_eq_prodBernoulliWeight {n : ℕ} {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (x : Fin n → Bool) (v : Fin n → Bool) :
    (SeqStrategy.seqFinM n fun i ↦ checkBitSeq δ p i).outputProb (orQueryEnv p x) v =
      prodBernoulliWeight
        (fun i ↦ (checkBitSeq δ p i).outputProb (orQueryEnv p x) true) v := by
  have hν := orQueryEnv_mem_Icc_or hp0.le (by linarith) x
  rw [SeqStrategy.outputProb_seqFinM _ _ hν, prodBernoulliWeight_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hfin := (checkBitSeq_expectedTotalQueries_eq hδ0 hδ12 hp0 hp12 x i).left
  have hsum := sum_bool_outputProb_eq_one_or (checkBitSeq δ p i) hν hfin
  cases hvi : v i
  · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
  · simp only [↓reduceIte]

private lemma stage1_coord_good_prob_sum {n : ℕ} {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (x : Fin n → Bool) (i₀ : Fin n) (hxi : x i₀ = true) :
    1 - checkBitErrorProb δ p ≤
      ∑ v ∈ Finset.univ.filter (fun v : Fin n → Bool ↦ v i₀ = true),
        (SeqStrategy.seqFinM n fun i ↦ checkBitSeq δ p i).outputProb (orQueryEnv p x) v := by
  have hν := orQueryEnv_mem_Icc_or hp0.le (by linarith) x
  let f : Fin n → SeqStrategy (Fin n) Bool := fun i ↦ checkBitSeq δ p i
  let g : Fin n → Bool → ℝ := fun i b ↦
    if i = i₀ then (if b = true then (f i).outputProb (orQueryEnv p x) b else 0)
    else (f i).outputProb (orQueryEnv p x) b
  have hterm : ∀ v : Fin n → Bool,
      (if v i₀ = true then (SeqStrategy.seqFinM n f).outputProb (orQueryEnv p x) v else 0) =
        ∏ i : Fin n, g i (v i) := fun v ↦ by
    split_ifs with hv
    · rw [SeqStrategy.outputProb_seqFinM n f hν v]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [g]
      by_cases hi : i = i₀
      · subst hi; simp [hv]
      · simp [hi]
    · symm; refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_; simp [g, hv]
  change 1 - checkBitErrorProb δ p ≤
    ∑ v ∈ Finset.univ.filter (fun v : Fin n → Bool ↦ v i₀ = true),
      (SeqStrategy.seqFinM n f).outputProb (orQueryEnv p x) v
  rw [Finset.sum_filter]
  simp_rw [hterm]
  rw [← Fintype.prod_sum g]
  have hcoord : ∀ i : Fin n, ∑ b : Bool, g i b =
      if i = i₀ then (f i₀).outputProb (orQueryEnv p x) true else 1 := fun i ↦ by
    rw [Fintype.sum_bool]; dsimp only [g]
    by_cases hi : i = i₀
    · subst hi; simp
    · simp [hi, add_comm, sum_bool_outputProb_eq_one_or (f i) hν
        (checkBitSeq_expectedTotalQueries_eq hδ0 hδ12 hp0 hp12 x i).left]
  simp_rw [hcoord, Finset.prod_ite_eq', Finset.mem_univ]
  simp only [↓reduceIte]
  have herr := checkBitSeq_errorProb_eq hδ0 hδ12 hp0 hp12 x i₀
  rw [hxi, SeqStrategy.errorProb_def] at herr
  linarith

private lemma checkBitErrorProb_half_le {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2) :
    checkBitErrorProb (δ / 2) p ≤ checkBitErrorProb δ p := by
  have hδ2_pos : 0 < δ / 2 := by linarith
  have hK_le : checkBitThreshold δ p ≤ checkBitThreshold (δ / 2) p := by
    rw [checkBitThreshold_def, checkBitThreshold_def]
    refine Nat.ceil_mono (div_le_div_of_nonneg_right ?_ ?_)
    · exact Real.log_le_log (div_pos (sub_pos.mpr (by linarith)) hδ0)
        (by rw [div_le_div_iff₀ hδ0 hδ2_pos]; nlinarith)
    · exact (Real.log_pos ((one_lt_div hp0).mpr (by linarith))).le
  have hr : 1 < (1 - p) / p := (one_lt_div hp0).mpr (by linarith)
  have hpow : ((1 - p) / p) ^ checkBitThreshold δ p ≤
      ((1 - p) / p) ^ checkBitThreshold (δ / 2) p := by
    exact_mod_cast pow_le_pow_right₀ hr.le hK_le
  rw [checkBitErrorProb_def, checkBitErrorProb_def]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

private lemma noisyOrWith_expectedTotalQueries_le {n : ℕ} {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (x : Fin n → Bool) (tor : (r : ℕ) → (Fin r → Fin n) → SeqStrategy (Fin n) Bool)
    {torMax : ℝ} (htor_nn : 0 ≤ torMax)
    (htor_fin : ∀ (r : ℕ) (ys : Fin r → Fin n), 1 ≤ r → (r : ℝ) < noisyOrStage1Cutoff n δ →
      (tor r ys).ennrealExpectedTotalQueries (orQueryEnv p x) ≠ ⊤ ∧
      (tor r ys).expectedTotalQueries (orQueryEnv p x) ≤ torMax) :
    (noisyOrWith n δ p tor).ennrealExpectedTotalQueries (orQueryEnv p x) ≠ ⊤ ∧
    (noisyOrWith n δ p tor).expectedTotalQueries (orQueryEnv p x) ≤
      (n : ℝ) * checkBitExpectedQueries δ p + torMax := by
  have hν := orQueryEnv_mem_Icc_or hp0.le (by linarith) x
  let s₁ := SeqStrategy.seqFinM n fun i ↦ checkBitSeq δ p i
  have hf_eq : ∀ i : Fin n,
      (checkBitSeq δ p i).ennrealExpectedTotalQueries (orQueryEnv p x) ≠ ⊤ ∧
      (checkBitSeq δ p i).expectedTotalQueries (orQueryEnv p x) = checkBitExpectedQueries δ p :=
    fun i ↦ checkBitSeq_expectedTotalQueries_eq hδ0 hδ12 hp0 hp12 x i
  obtain ⟨hs₁_fin, hs₁_le⟩ :=
    SeqStrategy.expectedTotalQueries_seqFinM_le n (fun i ↦ checkBitSeq δ p i) hν
      (fun i ↦ (hf_eq i).left)
  have hs₁_bound : s₁.expectedTotalQueries (orQueryEnv p x) ≤
      (n : ℝ) * checkBitExpectedQueries δ p := by
    refine hs₁_le.trans (le_of_eq ?_)
    simp_rw [fun i ↦ (hf_eq i).right]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hk_bound : ∀ v : Fin n → Bool,
      (noisyOrCont δ tor v).ennrealExpectedTotalQueries (orQueryEnv p x) ≠ ⊤ ∧
      (noisyOrCont δ tor v).expectedTotalQueries (orQueryEnv p x) ≤ torMax := fun v ↦ by
    dsimp only [noisyOrCont]
    split_ifs with hr0 hcut
    · simp [SeqStrategy.ennrealExpectedTotalQueries_pure,
        SeqStrategy.expectedTotalQueries_pure, htor_nn]
    · simp [SeqStrategy.ennrealExpectedTotalQueries_pure,
        SeqStrategy.expectedTotalQueries_pure, htor_nn]
    · push Not at hcut
      exact htor_fin (activeIndices v).length (fun j ↦ (activeIndices v)[j])
        (Nat.pos_of_ne_zero hr0) hcut
  obtain ⟨htot_fin, htot_eq⟩ := SeqStrategy.expectedTotalQueries_bind s₁ (noisyOrCont δ tor) hν
    hs₁_fin (fun v ↦ (hk_bound v).left)
  refine ⟨htot_fin, htot_eq.le.trans ?_⟩
  have hsum1 : ∑ v : Fin n → Bool, s₁.outputProb (orQueryEnv p x) v = 1 :=
    sum_outputProb_eq_one_fin s₁ hν hs₁_fin
  have hk_sum : ∑ v : Fin n → Bool,
      s₁.outputProb (orQueryEnv p x) v *
        (noisyOrCont δ tor v).expectedTotalQueries (orQueryEnv p x) ≤ torMax := by
    calc ∑ v : Fin n → Bool, s₁.outputProb (orQueryEnv p x) v *
          (noisyOrCont δ tor v).expectedTotalQueries (orQueryEnv p x)
      _ ≤ ∑ v : Fin n → Bool, s₁.outputProb (orQueryEnv p x) v * torMax :=
          Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hk_bound v).right
            (s₁.outputProb_nonneg (orQueryEnv p x) v)
      _ = (∑ v : Fin n → Bool, s₁.outputProb (orQueryEnv p x) v) * torMax :=
          (Finset.sum_mul _ _ _).symm
      _ = torMax := by rw [hsum1, one_mul]
  exact add_le_add hs₁_bound hk_sum

/-- Finite expected total queries bound for literal Algorithm 3 (`noisyOrSeq`): for all
`n : ℕ`, `δ ∈ (0, 1/2)`, `p ∈ (0, 1/2)`, and every input `x : Fin n → Bool`,
`(noisyOrSeq n δ p).expectedTotalQueries (orQueryEnv p x) ≤ noisyOrExpectedQueriesBound n δ p`.
-/
theorem noisyOrSeq_expectedTotalQueries_le (n : ℕ) {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2) (x : Fin n → Bool) :
    (noisyOrSeq n δ p).ennrealExpectedTotalQueries (orQueryEnv p x) ≠ ⊤ ∧
    (noisyOrSeq n δ p).expectedTotalQueries (orQueryEnv p x) ≤
      noisyOrExpectedQueriesBound n δ p := by
  have hent_pos : 0 < 1 - Real.binEntropy p := one_sub_binEntropy_pos p
  have hkl_pos : 0 < bscKL p := bscKL_pos hp0 hp12
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  have hcut_nn : 0 ≤ noisyOrStage1Cutoff n δ :=
    noisyOrStage1Cutoff_nonneg n hδ0.le (by linarith)
  have hC_pos : 0 < tournamentConst := tournamentConst_pos
  let torMax : ℝ := tournamentConst *
    (noisyOrStage1Cutoff n δ / (1 - Real.binEntropy p) +
      noisyOrStage1Cutoff n δ * Real.log (1 / δ) / bscKL p)
  have hres := noisyOrWith_expectedTotalQueries_le hδ0 hδ12 hp0 hp12 x (tournamentOrSeq δ p)
    (torMax := torMax) (by positivity) fun r ys _ hr_lt ↦ by
      refine ⟨tournamentOrSeq_ennrealExpectedTotalQueries_ne_top hδ0 hδ12 hp0 hp12 x r ys, ?_⟩
      refine (tournamentOrSeq_expectedTotalQueries_le hδ0 hδ12 hp0 hp12 x r ys).trans ?_
      obtain ⟨_, _, _, _, hq_bd⟩ := tournamentOr_error_and_queries_bounds r hδ0 hδ12 hp0 hp12
      refine hq_bd.trans ?_
      dsimp only [torMax]
      gcongr
  simpa [noisyOrSeq_def, noisyOrExpectedQueriesBound_def, torMax] using hres

/-- Finite expected total queries bound for `noisyOrRepairedSeq`: for all `n : ℕ`,
`δ ∈ (0, 1/2)`, `p ∈ (0, 1/2)`, and every input `x : Fin n → Bool`,
`(noisyOrRepairedSeq n δ p).expectedTotalQueries (orQueryEnv p x) ≤
  noisyOrRepairedExpectedQueriesBound n δ p`. -/
theorem noisyOrRepairedSeq_expectedTotalQueries_le (n : ℕ) {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2) (x : Fin n → Bool) :
    (noisyOrRepairedSeq n δ p).ennrealExpectedTotalQueries (orQueryEnv p x) ≠ ⊤ ∧
    (noisyOrRepairedSeq n δ p).expectedTotalQueries (orQueryEnv p x) ≤
      noisyOrRepairedExpectedQueriesBound n δ p := by
  have hδ2_pos : 0 < δ / 2 := by linarith
  have hδ2_lt : δ / 2 < 1 / 2 := by linarith
  have hent_pos : 0 < 1 - Real.binEntropy p := one_sub_binEntropy_pos p
  have hkl_pos : 0 < bscKL p := bscKL_pos hp0 hp12
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  have hcut_nn : 0 ≤ noisyOrStage1Cutoff n δ :=
    noisyOrStage1Cutoff_nonneg n hδ0.le (by linarith)
  have hC_pos : 0 < tournamentConst := tournamentConst_pos
  have hlog_le : Real.log (1 / (δ / 2)) ≤ 2 * Real.log (1 / δ) := by
    have hlog2_le : Real.log 2 ≤ Real.log (1 / δ) :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith)
    have hadd : Real.log (1 / (δ / 2)) = Real.log (1 / δ) + Real.log 2 := by
      rw [show 1 / (δ / 2) = (1 / δ) * 2 by ring,
        Real.log_mul (one_div_pos.mpr hδ0).ne' (by norm_num)]
    linarith
  let torMax : ℝ := 2 * tournamentConst *
    (noisyOrStage1Cutoff n δ / (1 - Real.binEntropy p) +
      noisyOrStage1Cutoff n δ * Real.log (1 / δ) / bscKL p)
  have hres := noisyOrWith_expectedTotalQueries_le hδ0 hδ12 hp0 hp12 x
    (tournamentOrRescaledSeq δ p) (torMax := torMax) (by positivity) fun r ys _ hr_lt ↦ by
      simp_rw [tournamentOrRescaledSeq_def]
      refine ⟨tournamentOrSeq_ennrealExpectedTotalQueries_ne_top hδ2_pos hδ2_lt hp0 hp12 x r ys,
        ?_⟩
      refine (tournamentOrSeq_expectedTotalQueries_le hδ2_pos hδ2_lt hp0 hp12 x r ys).trans ?_
      obtain ⟨_, _, _, _, hq_bd⟩ := tournamentOr_error_and_queries_bounds r hδ2_pos hδ2_lt hp0 hp12
      refine hq_bd.trans ?_
      dsimp only [torMax]
      have hlog2_nn : 0 ≤ Real.log (1 / (δ / 2)) :=
        (Real.log_pos ((one_lt_div hδ2_pos).mpr (by linarith))).le
      have hdiv_le : (r : ℝ) * Real.log (1 / (δ / 2)) / bscKL p ≤
          2 * (noisyOrStage1Cutoff n δ * Real.log (1 / δ) / bscKL p) := by
        calc (r : ℝ) * Real.log (1 / (δ / 2)) / bscKL p
          _ ≤ noisyOrStage1Cutoff n δ * (2 * Real.log (1 / δ)) / bscKL p := by gcongr
          _ = 2 * (noisyOrStage1Cutoff n δ * Real.log (1 / δ) / bscKL p) := by ring
      have hfirst : (r : ℝ) / (1 - Real.binEntropy p) ≤
          2 * (noisyOrStage1Cutoff n δ / (1 - Real.binEntropy p)) := by
        have hle : (r : ℝ) / (1 - Real.binEntropy p) ≤
            noisyOrStage1Cutoff n δ / (1 - Real.binEntropy p) := by gcongr
        linarith [show 0 ≤ noisyOrStage1Cutoff n δ / (1 - Real.binEntropy p) by positivity]
      nlinarith
  simpa [noisyOrRepairedSeq_def, noisyOrRepairedExpectedQueriesBound_def, torMax] using hres

theorem noisyOrRescaledSeq_expectedTotalQueries_le (n : ℕ) {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2) (x : Fin n → Bool) :
    (noisyOrRescaledSeq n δ p).ennrealExpectedTotalQueries (orQueryEnv p x) ≠ ⊤ ∧
    (noisyOrRescaledSeq n δ p).expectedTotalQueries (orQueryEnv p x) ≤
      noisyOrRepairedExpectedQueriesBound n (δ / 2) p := by
  rw [noisyOrRescaledSeq_def]
  exact noisyOrRepairedSeq_expectedTotalQueries_le n (by linarith) (by linarith) hp0 hp12 x

private lemma noisyOrWith_errorProb_true_le {n : ℕ} {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2)
    {x : Fin n → Bool} (hx : noisyOrFun x = true)
    (tor : (r : ℕ) → (Fin r → Fin n) → SeqStrategy (Fin n) Bool)
    {e₂ : ℝ} (he₂0 : 0 ≤ e₂) (he₂1 : e₂ ≤ 1)
    (htor : ∀ (r : ℕ) (ys : Fin r → Fin n), (∃ m : Fin r, x (ys m) = true) →
      1 - e₂ ≤ (tor r ys).outputProb (orQueryEnv p x) true) :
    (noisyOrWith n δ p tor).errorProb (orQueryEnv p x) true ≤ checkBitErrorProb δ p + e₂ := by
  have hν := orQueryEnv_mem_Icc_or hp0.le (by linarith) x
  obtain ⟨i₀, hi₀⟩ := noisyOrFun_eq_true_iff.mp hx
  let s₁ := SeqStrategy.seqFinM n fun i ↦ checkBitSeq δ p i
  let goodA : Finset (Fin n → Bool) := Finset.univ.filter fun v ↦ v i₀ = true
  have hs₁_good : 1 - checkBitErrorProb δ p ≤ ∑ v ∈ goodA, s₁.outputProb (orQueryEnv p x) v :=
    stage1_coord_good_prob_sum hδ0 hδ12 hp0 hp12 x i₀ hi₀
  have hcont_good : ∀ v ∈ goodA,
      1 - e₂ ≤ (noisyOrCont δ tor v).outputProb (orQueryEnv p x) true := fun v hv ↦ by
    have hvi : v i₀ = true := (Finset.mem_filter.mp hv).right
    have hmem : i₀ ∈ activeIndices v := (mem_activeIndices_iff v i₀).mpr hvi
    obtain ⟨j₀, hj₀_lt, hj₀_eq⟩ := List.getElem_of_mem hmem
    have hr_pos : 0 < (activeIndices v).length := by
      rw [List.length_pos_iff_exists_mem]; exact ⟨i₀, hmem⟩
    dsimp only [noisyOrCont]
    split_ifs with hr0 hcut
    · omega
    · simp only [SeqStrategy.outputProb_pure, ↓reduceIte]; linarith
    · refine htor (activeIndices v).length (fun j ↦ (activeIndices v)[j]) ⟨⟨j₀, ?_⟩, ?_⟩
      · exact hj₀_lt
      · simpa [hj₀_eq] using hi₀
  obtain ⟨hcb, hcb_le, _⟩ := checkBit_error_and_queries_bounds hδ0 hδ12 hp0 hp12
  have hcb1 : checkBitErrorProb δ p ≤ 1 := hcb_le.trans (by linarith)
  have h1e₂ : 0 ≤ 1 - e₂ := by linarith
  have h1cb : 0 ≤ 1 - checkBitErrorProb δ p := by linarith
  have hprod : 1 - (checkBitErrorProb δ p + e₂) ≤
      (noisyOrWith n δ p tor).outputProb (orQueryEnv p x) true := by
    calc 1 - (checkBitErrorProb δ p + e₂)
      _ ≤ (1 - checkBitErrorProb δ p) * (1 - e₂) := by nlinarith
      _ ≤ (∑ v ∈ goodA, s₁.outputProb (orQueryEnv p x) v) * (1 - e₂) :=
          mul_le_mul_of_nonneg_right hs₁_good h1e₂
      _ = ∑ v ∈ goodA, s₁.outputProb (orQueryEnv p x) v * (1 - e₂) := Finset.sum_mul _ _ _
      _ ≤ ∑ v ∈ goodA, s₁.outputProb (orQueryEnv p x) v *
            (noisyOrCont δ tor v).outputProb (orQueryEnv p x) true :=
          Finset.sum_le_sum fun v hv ↦
            mul_le_mul_of_nonneg_left (hcont_good v hv) (s₁.outputProb_nonneg (orQueryEnv p x) v)
      _ ≤ ∑ v : Fin n → Bool, s₁.outputProb (orQueryEnv p x) v *
            (noisyOrCont δ tor v).outputProb (orQueryEnv p x) true :=
          Finset.sum_le_univ_sum_of_nonneg fun v ↦ mul_nonneg
            (s₁.outputProb_nonneg (orQueryEnv p x) v)
            ((noisyOrCont δ tor v).outputProb_nonneg (orQueryEnv p x) true)
      _ = (noisyOrWith n δ p tor).outputProb (orQueryEnv p x) true :=
          (SeqStrategy.outputProb_bind s₁ (noisyOrCont δ tor) hν true).symm
  rw [SeqStrategy.errorProb_def]
  linarith

/-- **Lemma 3.3 Case 1 (lines 416–420)** for `noisyOrRepairedSeq`:
for any `n : ℕ`, `δ ∈ (0, 1/2)`, `p ∈ (0, 1/2)`, and `x : Fin n → Bool` with
`noisyOrFun x = true`,
`(noisyOrRepairedSeq n δ p).errorProb (orQueryEnv p x) true ≤ checkBitErrorProb δ p + δ ≤ 2 * δ`.
-/
theorem noisyOrRepairedSeq_errorProb_true_le {n : ℕ} {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2)
    {x : Fin n → Bool} (hx : noisyOrFun x = true) :
    (noisyOrRepairedSeq n δ p).errorProb (orQueryEnv p x) true ≤ checkBitErrorProb δ p + δ ∧
    (noisyOrRepairedSeq n δ p).errorProb (orQueryEnv p x) true ≤ 2 * δ := by
  obtain ⟨_, hcb_err, _⟩ := checkBit_error_and_queries_bounds hδ0 hδ12 hp0 hp12
  have hle : (noisyOrRepairedSeq n δ p).errorProb (orQueryEnv p x) true ≤
      checkBitErrorProb δ p + δ := by
    rw [noisyOrRepairedSeq_def]
    refine noisyOrWith_errorProb_true_le hδ0 hδ12 hp0 hp12 hx
      (tournamentOrRescaledSeq δ p) hδ0.le (by linarith) fun r ys hhas ↦ ?_
    have hδ2_pos : 0 < δ / 2 := by linarith
    have hδ2_lt : δ / 2 < 1 / 2 := by linarith
    have htor := tournamentOrSeq_errorProb_true_le hδ2_pos hδ2_lt hp0 hp12 ys hhas
    obtain ⟨_, hbd, _⟩ := tournamentOr_error_and_queries_bounds r hδ0 hδ12 hp0 hp12
    rw [tournamentOrRescaledSeq_def]
    rw [SeqStrategy.errorProb_def] at htor
    rw [tournamentOrErrorBound_def] at hbd
    linarith
  exact ⟨hle, by linarith⟩

/-- Worst-case `OR(x) = 1` error bound `≤ 3δ` for literal unrescaled Algorithm 3 (`noisyOrSeq`).
-/
theorem noisyOrSeq_errorProb_true_le {n : ℕ} {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2)
    {x : Fin n → Bool} (hx : noisyOrFun x = true) :
    (noisyOrSeq n δ p).errorProb (orQueryEnv p x) true ≤ 3 * δ := by
  obtain ⟨_, hcb_err, _⟩ := checkBit_error_and_queries_bounds hδ0 hδ12 hp0 hp12
  have hle : (noisyOrSeq n δ p).errorProb (orQueryEnv p x) true ≤
      checkBitErrorProb δ p + 2 * δ := by
    rw [noisyOrSeq_def]
    refine noisyOrWith_errorProb_true_le hδ0 hδ12 hp0 hp12 hx
      (tournamentOrSeq δ p) (e₂ := 2 * δ) (by linarith) (by linarith) fun r ys hhas ↦ ?_
    have htor := tournamentOrSeq_errorProb_true_le hδ0 hδ12 hp0 hp12 ys hhas
    obtain ⟨_, hmax, _⟩ := tournamentMax_error_and_queries_bounds r hδ0 hδ12 hp0 hp12
    rw [SeqStrategy.errorProb_def] at htor
    linarith
  linarith

private lemma noisyOrWith_errorProb_false_le {n : ℕ} {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2)
    {x : Fin n → Bool} (hx : noisyOrFun x = false)
    (tor : (r : ℕ) → (Fin r → Fin n) → SeqStrategy (Fin n) Bool)
    {e₂ : ℝ} (he₂0 : 0 ≤ e₂)
    (htor : ∀ (r : ℕ) (ys : Fin r → Fin n), 1 ≤ r →
      (tor r ys).errorProb (orQueryEnv p x) false ≤ e₂) :
    (noisyOrWith n δ p tor).errorProb (orQueryEnv p x) false ≤
      Bin(n, ⟨δ, hδ0.le, by linarith⟩).real
        {k : ℕ | noisyOrStage1Cutoff n δ ≤ (k : ℝ)} + e₂ := by
  have hν := orQueryEnv_mem_Icc_or hp0.le (by linarith) x
  have hallZero : ∀ i : Fin n, x i = false := noisyOrFun_eq_false_iff.mp hx
  let s₁ := SeqStrategy.seqFinM n fun i ↦ checkBitSeq δ p i
  have hs₁_fin : s₁.ennrealExpectedTotalQueries (orQueryEnv p x) ≠ ⊤ :=
    (SeqStrategy.expectedTotalQueries_seqFinM_le n (fun i ↦ checkBitSeq δ p i) hν
      fun i ↦ (checkBitSeq_expectedTotalQueries_eq hδ0 hδ12 hp0 hp12 x i).left).left
  have hsum1 : ∑ v : Fin n → Bool, s₁.outputProb (orQueryEnv p x) v = 1 :=
    sum_outputProb_eq_one_fin s₁ hν hs₁_fin
  have herr_sum : (noisyOrWith n δ p tor).errorProb (orQueryEnv p x) false =
      ∑ v : Fin n → Bool, s₁.outputProb (orQueryEnv p x) v *
        (noisyOrCont δ tor v).errorProb (orQueryEnv p x) false := by
    dsimp only [noisyOrWith]
    rw [SeqStrategy.errorProb_def, SeqStrategy.outputProb_bind s₁ (noisyOrCont δ tor) hν false]
    simp_rw [SeqStrategy.errorProb_def, mul_sub, mul_one, Finset.sum_sub_distrib, hsum1]
  have hpt : ∀ v : Fin n → Bool,
      s₁.outputProb (orQueryEnv p x) v *
          (noisyOrCont δ tor v).errorProb (orQueryEnv p x) false ≤
        s₁.outputProb (orQueryEnv p x) v *
          (if noisyOrStage1Cutoff n δ ≤ (boolCountTrue v : ℝ) then (1 : ℝ) else e₂) := by
    intro v
    refine mul_le_mul_of_nonneg_left ?_ (s₁.outputProb_nonneg (orQueryEnv p x) v)
    dsimp only [noisyOrCont]
    by_cases hr0 : (activeIndices v).length = 0
    · simp only [hr0, ↓reduceIte, SeqStrategy.errorProb_def,
        SeqStrategy.outputProb_pure, sub_self]
      split_ifs <;> linarith
    · simp only [hr0, ↓reduceIte]
      by_cases hcut : noisyOrStage1Cutoff n δ ≤ ((activeIndices v).length : ℝ)
      · have hcut' : noisyOrStage1Cutoff n δ ≤ (boolCountTrue v : ℝ) := by
          rwa [← activeIndices_length v]
        simp [hcut, hcut', SeqStrategy.errorProb_def, SeqStrategy.outputProb_pure]
      · have hcut' : ¬ noisyOrStage1Cutoff n δ ≤ (boolCountTrue v : ℝ) := by
          rwa [← activeIndices_length v]
        simp only [hcut, hcut', ↓reduceIte]
        exact htor (activeIndices v).length (fun j ↦ (activeIndices v)[j])
          (Nat.pos_of_ne_zero hr0)
  let q_real : Fin n → ℝ := fun i ↦ (checkBitSeq δ p i).outputProb (orQueryEnv p x) true
  have hq_val : ∀ i : Fin n, q_real i = checkBitErrorProb δ p := fun i ↦ by
    dsimp only [q_real]
    have hc := checkBitSeq_errorProb_eq hδ0 hδ12 hp0 hp12 x i
    have hsum := sum_bool_outputProb_eq_one_or (checkBitSeq δ p i) hν
      (checkBitSeq_expectedTotalQueries_eq hδ0 hδ12 hp0 hp12 x i).left
    rw [hallZero i, SeqStrategy.errorProb_def] at hc
    linarith
  obtain ⟨hcb_nn, hcb_err, _⟩ := checkBit_error_and_queries_bounds hδ0 hδ12 hp0 hp12
  have hq_le : ∀ i : Fin n, q_real i ≤ δ := fun i ↦ by rw [hq_val i]; exact hcb_err
  have hq_nn : ∀ i : Fin n, 0 ≤ q_real i := fun i ↦ by rw [hq_val i]; exact hcb_nn
  have hind_mono : Monotone
      (fun v : Fin n → Bool ↦
        if noisyOrStage1Cutoff n δ ≤ (boolCountTrue v : ℝ) then (1 : ℝ) else 0) := by
    intro v₁ v₂ hle
    have hcnt : boolCountTrue v₁ ≤ boolCountTrue v₂ := by
      rw [boolCountTrue_def, boolCountTrue_def]
      exact Finset.card_le_card fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have := hle i; rw [hi] at this; exact Bool.eq_true_of_true_le this
    dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2; exact h1.trans (by exact_mod_cast hcnt)
    · exact zero_le_one
    · exact le_rfl
  let δ_ui : unitInterval := ⟨δ, hδ0.le, by linarith⟩
  have htail_le :
      (∑ v : Fin n → Bool, s₁.outputProb (orQueryEnv p x) v *
          (if noisyOrStage1Cutoff n δ ≤ (boolCountTrue v : ℝ) then (1 : ℝ) else 0)) ≤
        Bin(n, δ_ui).real {k : ℕ | noisyOrStage1Cutoff n δ ≤ (k : ℝ)} := by
    dsimp only [s₁]
    simp_rw [stage1_outputProb_eq_prodBernoulliWeight hδ0 hδ12 hp0 hp12 x]
    have hmono := prodBernoulli_expectation_mono hq_nn hq_le (fun _ ↦ by linarith) hind_mono
    refine hmono.trans_eq ?_
    rw [← prodBernoulli_countTrue_eq_binomial n δ_ui
      {k : ℕ | noisyOrStage1Cutoff n δ ≤ (k : ℝ)}]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp only [δ_ui]
    simp only [Set.mem_ofPred_eq]
    split_ifs <;> simp
  have hrewrite :
      (∑ v : Fin n → Bool, s₁.outputProb (orQueryEnv p x) v *
          (if noisyOrStage1Cutoff n δ ≤ (boolCountTrue v : ℝ) then (1 : ℝ) else e₂)) =
        (1 - e₂) * (∑ v : Fin n → Bool, s₁.outputProb (orQueryEnv p x) v *
          (if noisyOrStage1Cutoff n δ ≤ (boolCountTrue v : ℝ) then (1 : ℝ) else 0)) + e₂ := by
    have hpt_eq : ∀ v : Fin n → Bool,
        s₁.outputProb (orQueryEnv p x) v *
            (if noisyOrStage1Cutoff n δ ≤ (boolCountTrue v : ℝ) then (1 : ℝ) else e₂) =
          (1 - e₂) * (s₁.outputProb (orQueryEnv p x) v *
            (if noisyOrStage1Cutoff n δ ≤ (boolCountTrue v : ℝ) then (1 : ℝ) else 0)) +
            s₁.outputProb (orQueryEnv p x) v * e₂ := fun v ↦ by
      split_ifs <;> ring
    simp_rw [hpt_eq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsum1, one_mul]
  have htail_nn : 0 ≤ ∑ v : Fin n → Bool, s₁.outputProb (orQueryEnv p x) v *
      (if noisyOrStage1Cutoff n δ ≤ (boolCountTrue v : ℝ) then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (s₁.outputProb_nonneg (orQueryEnv p x) v)
      (by split_ifs <;> norm_num)
  rw [herr_sum]
  refine (Finset.sum_le_sum fun v _ ↦ hpt v).trans ?_
  rw [hrewrite]
  calc (1 - e₂) * (∑ v : Fin n → Bool, s₁.outputProb (orQueryEnv p x) v *
          (if noisyOrStage1Cutoff n δ ≤ (boolCountTrue v : ℝ) then (1 : ℝ) else 0)) + e₂
    _ ≤ 1 * (∑ v : Fin n → Bool, s₁.outputProb (orQueryEnv p x) v *
          (if noisyOrStage1Cutoff n δ ≤ (boolCountTrue v : ℝ) then (1 : ℝ) else 0)) + e₂ := by
        gcongr; linarith
    _ ≤ Bin(n, δ_ui).real {k : ℕ | noisyOrStage1Cutoff n δ ≤ (k : ℝ)} + e₂ := by
        linarith

/-- **Lemma 3.3 Case 2 (lines 422–427)** for literal `noisyOrSeq`:
on any all-zero input `x` (`noisyOrFun x = false`), `(noisyOrSeq n δ p).errorProb (orQueryEnv p x)
false ≤ noisyOrZeroErrorBound n δ_ui p_ui`. -/
theorem noisyOrSeq_errorProb_false_le (n : ℕ) (δ p : unitInterval)
    (hδ0 : 0 < (δ : ℝ)) (hδ12 : (δ : ℝ) < 1 / 2)
    (hp0 : 0 < (p : ℝ)) (hp12 : (p : ℝ) < 1 / 2)
    {x : Fin n → Bool} (hx : noisyOrFun x = false) :
    (noisyOrSeq n (δ : ℝ) (p : ℝ)).errorProb (orQueryEnv (p : ℝ) x) false ≤
      noisyOrZeroErrorBound n δ p := by
  have hallZero := noisyOrFun_eq_false_iff.mp hx
  obtain ⟨hcb_nn, _⟩ := checkBit_error_and_queries_bounds hδ0 hδ12 hp0 hp12
  rw [noisyOrSeq_def]
  refine (noisyOrWith_errorProb_false_le hδ0 hδ12 hp0 hp12 hx (tournamentOrSeq (δ : ℝ) (p : ℝ))
    hcb_nn fun r ys hr ↦ ?_).trans_eq ?_
  · rw [tournamentOrSeq_errorProb_false hδ0 hδ12 hp0 hp12 ys (fun m ↦ hallZero (ys m))]
    split_ifs <;> linarith
  · rw [noisyOrZeroErrorBound_def]

/-- **Lemma 3.3 Case 2 (lines 422–427)** for `noisyOrRepairedSeq`:
on any all-zero input `x` (`noisyOrFun x = false`), `(noisyOrRepairedSeq n δ p).errorProb
(orQueryEnv p x) false ≤ noisyOrZeroErrorBound n δ_ui p_ui`. -/
theorem noisyOrRepairedSeq_errorProb_false_le (n : ℕ) (δ p : unitInterval)
    (hδ0 : 0 < (δ : ℝ)) (hδ12 : (δ : ℝ) < 1 / 2)
    (hp0 : 0 < (p : ℝ)) (hp12 : (p : ℝ) < 1 / 2)
    {x : Fin n → Bool} (hx : noisyOrFun x = false) :
    (noisyOrRepairedSeq n (δ : ℝ) (p : ℝ)).errorProb (orQueryEnv (p : ℝ) x) false ≤
      noisyOrZeroErrorBound n δ p := by
  have hallZero := noisyOrFun_eq_false_iff.mp hx
  obtain ⟨hcb_nn, _⟩ := checkBit_error_and_queries_bounds hδ0 hδ12 hp0 hp12
  rw [noisyOrRepairedSeq_def]
  refine (noisyOrWith_errorProb_false_le hδ0 hδ12 hp0 hp12 hx
    (tournamentOrRescaledSeq (δ : ℝ) (p : ℝ)) hcb_nn
    fun r ys hr ↦ ?_).trans_eq ?_
  · rw [tournamentOrRescaledSeq_def,
      tournamentOrSeq_errorProb_false (by linarith) (by linarith) hp0 hp12 ys
        (fun m ↦ hallZero (ys m))]
    split_ifs
    · exact hcb_nn
    · exact checkBitErrorProb_half_le hδ0 hδ12 hp0 hp12
  · rw [noisyOrZeroErrorBound_def]

/-- **Uniform vanishing-$\delta$ Stage 1 tail bound (Lemma 3.3 proof, lines 428–451)**: for any
sequence $\delta_n \in (0, 1/2)$ with $\delta_n \to 0^+$, the Stage 1 false-positive binomial tail
$\mathbb{P}(\mathrm{Binom}(n, \delta_n) \ge \mathrm{noisyOrStage1Cutoff}(n, \delta_n))$ is
eventually at most $\delta_n$. -/
theorem noisyOr_stage1_tail_eventually_le {δ : ℕ → ℝ}
    (hδ0 : ∀ n, 0 < δ n) (hδ12 : ∀ n, δ n < 1 / 2) (hδ_lim : Tendsto δ atTop (nhds 0)) :
    ∀ᶠ n : ℕ in atTop,
      Bin(n, ⟨δ n, (hδ0 n).le, (hδ12 n).le.trans (by norm_num)⟩).real
        {k : ℕ | noisyOrStage1Cutoff n (δ n) ≤ (k : ℝ)} ≤ δ n := by
  have hlog_top := tendsto_log_one_div_atTop_or hδ0 hδ_lim
  have hloglog_δ : Tendsto (fun n ↦ Real.log (Real.log (1 / δ n))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  have hloglog_n : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlog_n : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_δ_exp : ∀ᶠ n : ℕ in atTop, δ n ≤ 1 / Real.exp 1 :=
    hδ_lim.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / Real.exp 1))
  filter_upwards [eventually_ge_atTop 3, hlog_n.eventually_ge_atTop 1,
    hloglog_n.eventually_ge_atTop 2, hloglog_δ.eventually_ge_atTop 2, hev_δ_exp] with
    n hn3 hlogn1 hloglogn hloglogδ hδ_exp
  let δ_ui : unitInterval := ⟨δ n, (hδ0 n).le, (hδ12 n).le.trans (by norm_num)⟩
  have hδ1 : δ n < 1 := (hδ12 n).trans (by norm_num)
  by_cases hnδ : 1 ≤ (n : ℝ) * δ n
  · obtain ⟨h1a, h1b⟩ := noisyOr_allZero_tail_regime1 n δ_ui (hδ0 n) hδ_exp
    have h2 := (noisyOr_regime1_exp_neg_kl_le_delta (hδ0 n) hδ1 hnδ hloglogδ).right
    exact (h1a.trans h1b).trans h2
  · push Not at hnδ
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hδ_le_inv : δ n ≤ 1 / (n : ℝ) := (le_div_iff₀ hn_pos).mpr (by linarith)
    have hδ_le_log : δ n ≤ Real.log (n : ℝ) / (n : ℝ) :=
      hδ_le_inv.trans (div_le_div_of_nonneg_right hlogn1 hn_pos.le)
    obtain ⟨h1a, h1b⟩ := noisyOr_allZero_tail_regime2 (by omega : 1 ≤ n) δ_ui (hδ0 n) hδ1 hδ_le_log
    have h2 := (noisyOr_regime2_exp_neg_kl_le_delta hn3 (hδ0 n) hδ_le_inv hloglogn).right
    exact (h1a.trans h1b).trans h2

/-- **Lemma 3.3 in the Vanishing-$\delta$ Regime**: for any
$p \in (0, 1/2)$ and $\delta_n \in (0, 1/2)$ with $\delta_n \to 0^+$, `noisyOrRepairedSeq`
eventually achieves worst-case error probability at most $2\delta_n$ on every bit sequence
$\mathbf{x} \in \{0, 1\}^n$. -/
theorem noisyOrRepairedSeq_errorProb_le_eventually {p : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2)
    {δ : ℕ → ℝ} (hδ0 : ∀ n, 0 < δ n) (hδ12 : ∀ n, δ n < 1 / 2)
    (hδ_lim : Tendsto δ atTop (nhds 0)) :
    ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → Bool,
      (noisyOrRepairedSeq n (δ n) p).errorProb (orQueryEnv p x) (noisyOrFun x) ≤ 2 * δ n := by
  let p_ui : unitInterval := ⟨p, hp0.le, (hp12.trans (by norm_num)).le⟩
  filter_upwards [noisyOr_stage1_tail_eventually_le hδ0 hδ12 hδ_lim] with n htail x
  let δ_ui : unitInterval := ⟨δ n, (hδ0 n).le, (hδ12 n).le.trans (by norm_num)⟩
  by_cases hor : noisyOrFun x = true
  · rw [hor]
    exact (noisyOrRepairedSeq_errorProb_true_le (hδ0 n) (hδ12 n) hp0 hp12 hor).right
  · have hfx : noisyOrFun x = false := Bool.eq_false_iff.mpr hor
    rw [hfx]
    have h1 := noisyOrRepairedSeq_errorProb_false_le n δ_ui p_ui (hδ0 n) (hδ12 n) hp0 hp12 hfx
    have h2 := (noisyOrZeroErrorBound_le_two_mul_delta n δ_ui p_ui (hδ0 n) (hδ12 n)
      hp0 hp12 htail).right
    exact h1.trans h2

/-! ### Fixed-`δ < 1/2` Counterexample to Literal Lemma 3.3 -/

private lemma prodBernoulli_mean_var_countTrue (q : ℝ) :
    ∀ (n : ℕ),
      (∑ y : Fin n → Bool, prodBernoulliWeight (fun _ ↦ q) y * (boolCountTrue y : ℝ)) =
        (n : ℝ) * q ∧
      (∑ y : Fin n → Bool,
        prodBernoulliWeight (fun _ ↦ q) y * ((boolCountTrue y : ℝ) - (n : ℝ) * q) ^ 2) =
        (n : ℝ) * q * (1 - q)
  | 0 => by simp [prodBernoulliWeight_def, boolCountTrue_def]
  | n + 1 => by
    obtain ⟨ih_mean, ih_var⟩ := prodBernoulli_mean_var_countTrue q n
    let e : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
      { toFun := fun y ↦ (y 0, Fin.tail y)
        invFun := fun p ↦ Fin.cons p.fst p.snd
        left_inv := fun y ↦ Fin.cons_self_tail y
        right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp }
    have hcntT : ∀ (y' : Fin n → Bool),
        (boolCountTrue (Fin.cons true y') : ℝ) = 1 + boolCountTrue y' := fun y' ↦ by
      rw [boolCountTrue_def, boolCountTrue_def]
      have hcard :
          (Finset.univ.filter fun i : Fin (n + 1) ↦
            (Fin.cons true y' : Fin (n + 1) → Bool) i = true).card =
          1 + (Finset.univ.filter fun i : Fin n ↦ y' i = true).card := by
        simp [Finset.card_filter, Fin.sum_univ_succ, -Finset.sum_boole]
      exact_mod_cast hcard
    have hcntF : ∀ (y' : Fin n → Bool),
        (boolCountTrue (Fin.cons false y') : ℝ) = boolCountTrue y' := fun y' ↦ by
      rw [boolCountTrue_def, boolCountTrue_def]
      have hcard :
          (Finset.univ.filter fun i : Fin (n + 1) ↦
            (Fin.cons false y' : Fin (n + 1) → Bool) i = true).card =
          (Finset.univ.filter fun i : Fin n ↦ y' i = true).card := by
        simp [Finset.card_filter, Fin.sum_univ_succ, -Finset.sum_boole]
      exact_mod_cast hcard
    have hw : ∀ (b : Bool) (y' : Fin n → Bool),
        prodBernoulliWeight (fun _ : Fin (n + 1) ↦ q) (Fin.cons b y') =
          (if b then q else 1 - q) * prodBernoulliWeight (fun _ : Fin n ↦ q) y' := by
      intro b y'; rw [prodBernoulliWeight_def, prodBernoulliWeight_def, Fin.prod_univ_succ]; simp
    have hsum_w : (∑ y' : Fin n → Bool, prodBernoulliWeight (fun _ : Fin n ↦ q) y') = 1 :=
      sum_prodBernoulliWeight_eq_one _
    have hsum_d :
        (∑ y' : Fin n → Bool,
          prodBernoulliWeight (fun _ ↦ q) y' * ((boolCountTrue y' : ℝ) - (n : ℝ) * q)) =
        0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ih_mean, ← Finset.sum_mul, hsum_w, one_mul,
        sub_self]
    have heT : ∀ y', e.symm (true, y') = Fin.cons true y' := fun _ ↦ rfl
    have heF : ∀ y', e.symm (false, y') = Fin.cons false y' := fun _ ↦ rfl
    constructor
    · rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fintype.sum_bool]
      have hT : (∑ y' : Fin n → Bool,
          prodBernoulliWeight (fun _ ↦ q) (Fin.cons true y') *
            (boolCountTrue (Fin.cons true y') : ℝ)) =
          q * (1 + (n : ℝ) * q) := by
        simp_rw [hw, hcntT]; simp only [↓reduceIte, mul_assoc, mul_add, mul_one,
          Finset.sum_add_distrib, ← Finset.mul_sum, hsum_w, ih_mean]
      have hF : (∑ y' : Fin n → Bool,
          prodBernoulliWeight (fun _ ↦ q) (Fin.cons false y') *
            (boolCountTrue (Fin.cons false y') : ℝ)) =
          (1 - q) * ((n : ℝ) * q) := by
        simp_rw [hw, hcntF]; simp only [Bool.false_eq_true, ↓reduceIte, mul_assoc,
          ← Finset.mul_sum, ih_mean]
      simp_rw [heT, heF]; rw [hT, hF]; push_cast; ring
    · rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fintype.sum_bool]
      simp_rw [heT, heF]
      have hT : (∑ y' : Fin n → Bool,
          prodBernoulliWeight (fun _ ↦ q) (Fin.cons true y') *
            ((boolCountTrue (Fin.cons true y') : ℝ) - ((n + 1 : ℕ) : ℝ) * q) ^ 2) =
          q * ((n : ℝ) * q * (1 - q) + (1 - q) ^ 2) := by
        have hsq : ∀ y' : Fin n → Bool,
            ((boolCountTrue (Fin.cons true y') : ℝ) - ((n + 1 : ℕ) : ℝ) * q) ^ 2 =
              ((boolCountTrue y' : ℝ) - (n : ℝ) * q) ^ 2 +
                2 * (1 - q) * ((boolCountTrue y' : ℝ) - (n : ℝ) * q) + (1 - q) ^ 2 := fun y' ↦ by
          rw [hcntT]; push_cast; ring
        have hpt : ∀ y' : Fin n → Bool,
            prodBernoulliWeight (fun _ ↦ q) (Fin.cons true y') *
                ((boolCountTrue (Fin.cons true y') : ℝ) - ((n + 1 : ℕ) : ℝ) * q) ^ 2 =
              q * (prodBernoulliWeight (fun _ ↦ q) y' *
                    ((boolCountTrue y' : ℝ) - (n : ℝ) * q) ^ 2) +
                (2 * q * (1 - q)) * (prodBernoulliWeight (fun _ ↦ q) y' *
                    ((boolCountTrue y' : ℝ) - (n : ℝ) * q)) +
                (q * (1 - q) ^ 2) * prodBernoulliWeight (fun _ ↦ q) y' := fun y' ↦ by
          rw [hw, hsq]; simp only [↓reduceIte]; ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ih_var, hsum_d, hsum_w]
        ring
      have hF : (∑ y' : Fin n → Bool,
          prodBernoulliWeight (fun _ ↦ q) (Fin.cons false y') *
            ((boolCountTrue (Fin.cons false y') : ℝ) - ((n + 1 : ℕ) : ℝ) * q) ^ 2) =
          (1 - q) * ((n : ℝ) * q * (1 - q) + q ^ 2) := by
        have hsq : ∀ y' : Fin n → Bool,
            ((boolCountTrue (Fin.cons false y') : ℝ) - ((n + 1 : ℕ) : ℝ) * q) ^ 2 =
              ((boolCountTrue y' : ℝ) - (n : ℝ) * q) ^ 2 -
                2 * q * ((boolCountTrue y' : ℝ) - (n : ℝ) * q) + q ^ 2 := fun y' ↦ by
          rw [hcntF]; push_cast; ring
        have hpt : ∀ y' : Fin n → Bool,
            prodBernoulliWeight (fun _ ↦ q) (Fin.cons false y') *
                ((boolCountTrue (Fin.cons false y') : ℝ) - ((n + 1 : ℕ) : ℝ) * q) ^ 2 =
              (1 - q) * (prodBernoulliWeight (fun _ ↦ q) y' *
                    ((boolCountTrue y' : ℝ) - (n : ℝ) * q) ^ 2) -
                (2 * (1 - q) * q) * (prodBernoulliWeight (fun _ ↦ q) y' *
                    ((boolCountTrue y' : ℝ) - (n : ℝ) * q)) +
                ((1 - q) * q ^ 2) * prodBernoulliWeight (fun _ ↦ q) y' := fun y' ↦ by
          rw [hw, hsq]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ih_var, hsum_d, hsum_w]
        ring
      rw [hT, hF]; push_cast; ring

private lemma prodBernoulli_chebyshev_ge {n : ℕ} {q c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hc : c < (n : ℝ) * q) :
    1 - (n : ℝ) * q * (1 - q) / ((n : ℝ) * q - c) ^ 2 ≤
      ∑ y : Fin n → Bool,
        if c ≤ (boolCountTrue y : ℝ) then prodBernoulliWeight (fun _ ↦ q) y else 0 := by
  have hvar := (prodBernoulli_mean_var_countTrue q n).right
  have hgap : 0 < (n : ℝ) * q - c := by linarith
  have hlow : (∑ y : Fin n → Bool,
      if (boolCountTrue y : ℝ) < c then
        prodBernoulliWeight (fun _ ↦ q) y * ((n : ℝ) * q - c) ^ 2 else 0) ≤
      (n : ℝ) * q * (1 - q) := by
    rw [← hvar]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    have hw_nn : 0 ≤ prodBernoulliWeight (fun _ ↦ q) y :=
      prodBernoulliWeight_nonneg (fun _ ↦ ⟨hq0, hq1⟩) y
    split_ifs with hy
    · refine mul_le_mul_of_nonneg_left ?_ hw_nn
      have h1 : (n : ℝ) * q - c ≤ (n : ℝ) * q - (boolCountTrue y : ℝ) := by linarith
      have hsq := sq_le_sq' (by linarith) h1
      linarith [show ((boolCountTrue y : ℝ) - (n : ℝ) * q) ^ 2 =
        ((n : ℝ) * q - (boolCountTrue y : ℝ)) ^ 2 by ring]
    · exact mul_nonneg hw_nn (sq_nonneg _)
  have hsum_lt :
      (∑ y : Fin n → Bool,
          if (boolCountTrue y : ℝ) < c then prodBernoulliWeight (fun _ ↦ q) y else 0) ≤
        (n : ℝ) * q * (1 - q) / ((n : ℝ) * q - c) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hgap)]
    simpa [Finset.sum_mul, apply_ite (fun t ↦ t * ((n : ℝ) * q - c) ^ 2)] using hlow
  have hpart :
      (∑ y : Fin n → Bool,
          if (boolCountTrue y : ℝ) < c then prodBernoulliWeight (fun _ ↦ q) y else 0) +
        (∑ y : Fin n → Bool,
          if c ≤ (boolCountTrue y : ℝ) then prodBernoulliWeight (fun _ ↦ q) y else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← sum_prodBernoulliWeight_eq_one (n := n) (fun _ ↦ q)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases h : (boolCountTrue y : ℝ) < c
    · simp [h, not_le.mpr h]
    · simp [h, le_of_not_gt h]
  linarith

private lemma noisyOrWith_errorProb_false_ge_tail {n : ℕ} {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (hcut_pos : 0 < noisyOrStage1Cutoff n δ) (x : Fin n → Bool)
    (tor : (r : ℕ) → (Fin r → Fin n) → SeqStrategy (Fin n) Bool) :
    (∑ v : Fin n → Bool,
      if noisyOrStage1Cutoff n δ ≤ (boolCountTrue v : ℝ) then
        (SeqStrategy.seqFinM n fun i ↦ checkBitSeq δ p i).outputProb (orQueryEnv p x) v
      else 0) ≤ (noisyOrWith n δ p tor).errorProb (orQueryEnv p x) false := by
  have hν := orQueryEnv_mem_Icc_or hp0.le (by linarith) x
  let s₁ := SeqStrategy.seqFinM n fun i ↦ checkBitSeq δ p i
  have hs₁_fin : s₁.ennrealExpectedTotalQueries (orQueryEnv p x) ≠ ⊤ :=
    (SeqStrategy.expectedTotalQueries_seqFinM_le n (fun i ↦ checkBitSeq δ p i) hν
      fun i ↦ (checkBitSeq_expectedTotalQueries_eq hδ0 hδ12 hp0 hp12 x i).left).left
  have hsum1 := sum_outputProb_eq_one_fin s₁ hν hs₁_fin
  have herr_sum : (noisyOrWith n δ p tor).errorProb (orQueryEnv p x) false =
      ∑ v : Fin n → Bool, s₁.outputProb (orQueryEnv p x) v *
        (noisyOrCont δ tor v).errorProb (orQueryEnv p x) false := by
    dsimp only [noisyOrWith]
    rw [SeqStrategy.errorProb_def, SeqStrategy.outputProb_bind s₁ (noisyOrCont δ tor) hν false]
    simp_rw [SeqStrategy.errorProb_def, mul_sub, mul_one, Finset.sum_sub_distrib, hsum1]
  rw [herr_sum]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  split_ifs with hcut
  · have hlen_pos : 0 < (activeIndices v).length := by
      have h1 : (0 : ℝ) < ((activeIndices v).length : ℝ) := hcut_pos.trans_le (by
        rwa [activeIndices_length])
      exact_mod_cast h1
    have hcont : (noisyOrCont δ tor v).errorProb (orQueryEnv p x) false = 1 := by
      dsimp only [noisyOrCont]
      split_ifs with hr0 hcut'
      · omega
      · simp [SeqStrategy.errorProb_def, SeqStrategy.outputProb_pure]
      · rw [activeIndices_length] at hcut'
        exact absurd hcut hcut'
    rw [hcont, mul_one]
  · rw [SeqStrategy.errorProb_def]
    exact mul_nonneg (s₁.outputProb_nonneg (orQueryEnv p x) v)
      (sub_nonneg.mpr ((noisyOrCont δ tor v).outputProb_le_one hν false))

private lemma noisyOr_fixed_delta_counterexample_core :
    let n : ℕ := 1000
    let δ : ℝ := 9 / 20
    let p : ℝ := 9 / 20
    let x : Fin n → Bool := orZeroVec n
    0 < δ ∧ δ < 1 / 2 ∧ 0 < p ∧ p < 1 / 2 ∧ noisyOrFun x = false ∧
      noisyOrStage1Cutoff n δ < (382.5 : ℝ) ∧
      2 * δ <
        (∑ v : Fin n → Bool,
          if noisyOrStage1Cutoff n δ ≤ (boolCountTrue v : ℝ) then
            (SeqStrategy.seqFinM n fun i ↦ checkBitSeq δ p i).outputProb (orQueryEnv p x) v
          else 0) := by
  dsimp only
  have hδ0 : (0 : ℝ) < 9 / 20 := by norm_num
  have hδ12 : (9 / 20 : ℝ) < 1 / 2 := by norm_num
  have hp0 : (0 : ℝ) < 9 / 20 := by norm_num
  have hp12 : (9 / 20 : ℝ) < 1 / 2 := by norm_num
  have hν := orQueryEnv_mem_Icc_or hp0.le (by linarith) (orZeroVec 1000)
  have hlog1000 : Real.log (1000 : ℝ) < 10 := by
    have hexp2 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have h1000 : (1000 : ℝ) < Real.exp 10 := by
      calc (1000 : ℝ) < (2 : ℝ) ^ (10 : ℕ) := by norm_num
        _ < (Real.exp 1) ^ (10 : ℕ) := pow_lt_pow_left₀ hexp2 (by norm_num) (by omega)
        _ = Real.exp ((10 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 10).symm
        _ = Real.exp 10 := by norm_num
    calc Real.log (1000 : ℝ) < Real.log (Real.exp 10) := Real.log_lt_log (by norm_num) h1000
      _ = 10 := Real.log_exp 10
  have hlog_inv : Real.log (1 / (9 / 20 : ℝ)) < 17 / 20 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (17 / 20 : ℝ)) (by norm_num) 5
    have hnum : (20 / 9 : ℝ) < ∑ i ∈ Finset.range 5, (17 / 20 : ℝ) ^ i / (Nat.factorial i) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hlt : (1 / (9 / 20 : ℝ)) < Real.exp (17 / 20) := by
      rw [show (1 / (9 / 20 : ℝ)) = 20 / 9 by norm_num]; exact hnum.trans_le hsum
    calc Real.log (1 / (9 / 20 : ℝ)) < Real.log (Real.exp (17 / 20)) :=
          Real.log_lt_log (by norm_num) hlt
      _ = 17 / 20 := Real.log_exp _
  have hcut : noisyOrStage1Cutoff 1000 (9 / 20) < 382.5 := by
    rw [noisyOrStage1Cutoff_def]
    refine max_lt (hlog1000.trans (by norm_num)) ?_
    linarith
  have hK1 : checkBitThreshold (9 / 20 : ℝ) (9 / 20 : ℝ) = 1 := by
    rw [checkBitThreshold_def]
    have hpos : 0 < Real.log ((1 - (9 / 20 : ℝ)) / (9 / 20 : ℝ)) :=
      Real.log_pos (by norm_num)
    rw [div_self hpos.ne', Nat.ceil_one]
  have herr1 : checkBitErrorProb (9 / 20 : ℝ) (9 / 20 : ℝ) = 9 / 20 := by
    rw [checkBitErrorProb_def, hK1]; norm_num
  have hq_eq : ∀ i : Fin 1000,
      (checkBitSeq (9 / 20) (9 / 20) i).outputProb (orQueryEnv (9 / 20) (orZeroVec 1000)) true =
        9 / 20 := fun i ↦ by
    have hc := checkBitSeq_errorProb_eq hδ0 hδ12 hp0 hp12 (orZeroVec 1000) i
    have hsum := sum_bool_outputProb_eq_one_or (checkBitSeq (9 / 20) (9 / 20) i) hν
      (checkBitSeq_expectedTotalQueries_eq hδ0 hδ12 hp0 hp12 (orZeroVec 1000) i).left
    rw [orZeroVec_apply, SeqStrategy.errorProb_def, herr1] at hc
    linarith
  have hprob_eq :
      (∑ v : Fin 1000 → Bool,
        if noisyOrStage1Cutoff 1000 (9 / 20) ≤ (boolCountTrue v : ℝ) then
          (SeqStrategy.seqFinM 1000 fun i ↦ checkBitSeq (9 / 20) (9 / 20) i).outputProb
            (orQueryEnv (9 / 20) (orZeroVec 1000)) v
        else 0) =
      ∑ v : Fin 1000 → Bool,
        if noisyOrStage1Cutoff 1000 (9 / 20) ≤ (boolCountTrue v : ℝ) then
          prodBernoulliWeight (fun _ ↦ (9 / 20 : ℝ)) v
        else 0 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs
    · rw [stage1_outputProb_eq_prodBernoulliWeight hδ0 hδ12 hp0 hp12 (orZeroVec 1000) v]
      simp_rw [hq_eq]
    · rfl
  have hmono_sum :
      (∑ v : Fin 1000 → Bool,
        if (382.5 : ℝ) ≤ (boolCountTrue v : ℝ) then prodBernoulliWeight (fun _ ↦ (9 / 20 : ℝ)) v
        else 0) ≤
      ∑ v : Fin 1000 → Bool,
        if noisyOrStage1Cutoff 1000 (9 / 20) ≤ (boolCountTrue v : ℝ) then
          prodBernoulliWeight (fun _ ↦ (9 / 20 : ℝ)) v
        else 0 := by
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have hw_nn : 0 ≤ prodBernoulliWeight (fun _ ↦ (9 / 20 : ℝ)) v :=
      prodBernoulliWeight_nonneg (fun _ ↦ by norm_num) v
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; exact h2 (hcut.le.trans h1)
    · exact hw_nn
    · exact le_rfl
  have hcheb := prodBernoulli_chebyshev_ge (n := 1000) (q := 9 / 20) (c := 382.5)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hδ0, hδ12, hp0, hp12, noisyOrFun_orZeroVec 1000, hcut, ?_⟩
  rw [hprob_eq]
  have hnum : 2 * (9 / 20 : ℝ) <
      1 - ((1000 : ℕ) : ℝ) * (9 / 20) * (1 - 9 / 20) /
        (((1000 : ℕ) : ℝ) * (9 / 20) - 382.5) ^ 2 := by norm_num
  linarith [hcheb.trans hmono_sum]

/-- **Explicit Fixed-`δ < 1/2` Counterexample to Literal Lemma 3.3**:
at `n = 1000`, `δ = 9 / 20 < 1/2`, `p = 9 / 20 < 1/2`, and `x = orZeroVec 1000` (`OR(x) = false`),
because `δ log(1/δ) < δ` when `δ > 1/e`, the Stage 1 Line 8 threshold falls strictly below the
mean `n δ`, so literal `noisyOrSeq` errors with probability `> 2δ = 9/10`. -/
theorem noisyOrSeq_fixed_delta_counterexample :
    let n : ℕ := 1000
    let δ : ℝ := 9 / 20
    let p : ℝ := 9 / 20
    let x : Fin n → Bool := orZeroVec n
    0 < δ ∧ δ < 1 / 2 ∧ 0 < p ∧ p < 1 / 2 ∧ noisyOrFun x = false ∧
      2 * δ < (noisyOrSeq n δ p).errorProb (orQueryEnv p x) (noisyOrFun x) := by
  obtain ⟨hδ0, hδ12, hp0, hp12, hor, _, htail⟩ := noisyOr_fixed_delta_counterexample_core
  have hcut_pos : 0 < noisyOrStage1Cutoff 1000 (9 / 20) := by
    refine lt_of_lt_of_le ?_ (le_noisyOrStage1Cutoff_left 1000 (9 / 20))
    exact Real.log_pos (by norm_num)
  have hge := noisyOrWith_errorProb_false_ge_tail hδ0 hδ12 hp0 hp12 hcut_pos
    (orZeroVec 1000) (tournamentOrSeq (9 / 20) (9 / 20))
  exact ⟨hδ0, hδ12, hp0, hp12, hor, by rw [hor, noisyOrSeq_def]; exact htail.trans_le hge⟩

/-- **Explicit Fixed-`δ < 1/2` Counterexample for `noisyOrRepairedSeq`**: the same `n = 1000`,
`δ = p = 9 / 20`, `x = orZeroVec 1000` counterexample also shows `errorProb > 2δ` even when
Line 11 uses `tournamentOrRescaledSeq`, confirming that vanishing `δ = o(1)` is essential. -/
theorem noisyOrRepairedSeq_fixed_delta_counterexample :
    let n : ℕ := 1000
    let δ : ℝ := 9 / 20
    let p : ℝ := 9 / 20
    let x : Fin n → Bool := orZeroVec n
    0 < δ ∧ δ < 1 / 2 ∧ 0 < p ∧ p < 1 / 2 ∧ noisyOrFun x = false ∧
      2 * δ < (noisyOrRepairedSeq n δ p).errorProb (orQueryEnv p x) (noisyOrFun x) := by
  obtain ⟨hδ0, hδ12, hp0, hp12, hor, _, htail⟩ := noisyOr_fixed_delta_counterexample_core
  have hcut_pos : 0 < noisyOrStage1Cutoff 1000 (9 / 20) := by
    refine lt_of_lt_of_le ?_ (le_noisyOrStage1Cutoff_left 1000 (9 / 20))
    exact Real.log_pos (by norm_num)
  have hge := noisyOrWith_errorProb_false_ge_tail hδ0 hδ12 hp0 hp12 hcut_pos
    (orZeroVec 1000) (tournamentOrRescaledSeq (9 / 20) (9 / 20))
  exact ⟨hδ0, hδ12, hp0, hp12, hor, by rw [hor, noisyOrRepairedSeq_def]; exact htail.trans_le hge⟩

/-- **Theorem 2.2 Joint Summary (Section 2.3 lines 244–250 &
Section 3.2)**:
for any $p \in (0, 1/2)$ and vanishing error parameter sequence $\delta_n \in (0, 1/2)$ with
$\delta_n \to 0^+$, running `noisyOrRescaledSeq n (δ n) p` (Algorithm 3 with tolerance
$\delta_n/2$ and rescaled `\textsc{Tournament\_OR}`):
1. Achieves error probability at most $\delta_n$ on every $\mathsf{OR}(\mathbf{x}) = 1$ input
   for all $n$, and eventually across all $\mathbf{x} \in \{0, 1\}^n$ (both $\mathsf{OR} = 0$ and
   $\mathsf{OR} = 1$);
2. Makes finite expected queries bounded by `noisyOrRepairedExpectedQueriesBound n (δ n / 2) p` on
   every $\mathbf{x} \in \{0, 1\}^n$; and
3. Achieves asymptotic query complexity
   $(1 + o(1)) \frac{n \log(1 / \delta_n)}{D_{\mathsf{KL}}(p \| 1-p)}$ as $n \to \infty$. -/
theorem thm_or_upper_summary {p : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2)
    {δ : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δ n) (hδ_lt : ∀ n, δ n < 1 / 2)
    (hδ_tendsto : Tendsto δ atTop (nhds 0)) :
    (∀ n (x : Fin n → Bool), noisyOrFun x = true →
      (noisyOrRescaledSeq n (δ n) p).errorProb (orQueryEnv p x) (noisyOrFun x) ≤ δ n) ∧
    (∀ᶠ n in atTop, ∀ x : Fin n → Bool,
      (noisyOrRescaledSeq n (δ n) p).errorProb (orQueryEnv p x) (noisyOrFun x) ≤ δ n) ∧
    (∀ n (x : Fin n → Bool),
      (noisyOrRescaledSeq n (δ n) p).expectedTotalQueries (orQueryEnv p x) ≤
        noisyOrRepairedExpectedQueriesBound n (δ n / 2) p) ∧
    Tendsto
      (fun n : ℕ ↦
        noisyOrRepairedExpectedQueriesBound n (δ n / 2) p /
          ((n : ℝ) * Real.log (1 / δ n) / bscKL p))
      atTop (nhds 1) := by
  have hδ2_pos : ∀ n, 0 < δ n / 2 := fun n ↦ div_pos (hδ_pos n) (by norm_num)
  have hδ2_lt : ∀ n, δ n / 2 < 1 / 2 := fun n ↦ by linarith [hδ_lt n]
  have hδ2_tendsto : Tendsto (fun n : ℕ ↦ δ n / 2) atTop (nhds 0) := by
    simpa using hδ_tendsto.div_const (2 : ℝ)
  refine ⟨fun n x hx ↦ ?_, ?_, fun n x ↦ ?_, ?_⟩
  · rw [hx, noisyOrRescaledSeq_def]
    have h := (noisyOrRepairedSeq_errorProb_true_le (hδ2_pos n) (hδ2_lt n) hp0 hp12 hx).right
    linarith
  · filter_upwards [noisyOrRepairedSeq_errorProb_le_eventually hp0 hp12 hδ2_pos hδ2_lt
      hδ2_tendsto] with n hn x
    rw [noisyOrRescaledSeq_def]
    linarith [hn x]
  · exact (noisyOrRescaledSeq_expectedTotalQueries_le n (hδ_pos n) (hδ_lt n) hp0 hp12 x).right
  · have hmain := noisyOrRepaired_upper_bound_asymptotic_ratio hp0 hp12 hδ2_pos hδ2_lt hδ2_tendsto
    have hlog_top := tendsto_log_one_div_atTop_or hδ_pos hδ_tendsto
    have hlog_inv_zero : Tendsto (fun n : ℕ ↦ (Real.log (1 / δ n))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hlog_top
    have hlog_ratio :
        Tendsto (fun n : ℕ ↦ 1 + Real.log 2 * (Real.log (1 / δ n))⁻¹) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (hlog_inv_zero.const_mul (Real.log 2))
    have hprod :
        Tendsto
          (fun n : ℕ ↦
            (noisyOrRepairedExpectedQueriesBound n (δ n / 2) p /
              ((n : ℝ) * Real.log (1 / (δ n / 2)) / bscKL p)) *
              (1 + Real.log 2 * (Real.log (1 / δ n))⁻¹))
          atTop (nhds 1) := by
      simpa using hmain.mul hlog_ratio
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkl_ne : bscKL p ≠ 0 := (bscKL_pos hp0 hp12).ne'
    have hδn0 : 0 < δ n := hδ_pos n
    have hδn1 : δ n < 1 := (hδ_lt n).trans (by norm_num)
    have hlog_ne : Real.log (1 / δ n) ≠ 0 := (Real.log_pos ((one_lt_div hδn0).mpr hδn1)).ne'
    have hlog2_ne : Real.log (1 / (δ n / 2)) ≠ 0 :=
      (Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith))).ne'
    have hlog_eq : Real.log (1 / (δ n / 2)) = Real.log (1 / δ n) + Real.log 2 := by
      rw [show 1 / (δ n / 2) = (1 / δ n) * 2 by ring,
        Real.log_mul (div_pos one_pos hδn0).ne' (by norm_num)]
    rw [hlog_eq] at hlog2_ne ⊢
    field_simp [hn_ne, hkl_ne, hlog_ne, hlog2_ne]

/-- **Theorem 2.2 Joint Summary on `RandSeqPolicy` (Section 2.3
lines 244–250 & Section 3.2)**:
exact analogue of `thm_or_upper_summary` packaged on the canonical
`RandSeqPolicy Unit (Fin n) Bool` policy `noisyOrRescaledPolicy n (δ n) p`, sharing the same
`RandSeqPolicy` interface as Theorem 2.1 and recording finiteness of
`ennrealExpectedTotalQueries`. -/
theorem thm_or_upper_policy_summary {p : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2)
    {δ : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δ n) (hδ_lt : ∀ n, δ n < 1 / 2)
    (hδ_tendsto : Tendsto δ atTop (nhds 0)) :
    (∀ n (x : Fin n → Bool), noisyOrFun x = true →
      (noisyOrRescaledPolicy n (δ n) p).errorProb (orQueryEnv p x) (noisyOrFun x) ≤ δ n) ∧
    (∀ᶠ n in atTop, ∀ x : Fin n → Bool,
      (noisyOrRescaledPolicy n (δ n) p).errorProb (orQueryEnv p x) (noisyOrFun x) ≤ δ n) ∧
    (∀ n (x : Fin n → Bool),
      (noisyOrRescaledPolicy n (δ n) p).ennrealExpectedTotalQueries (orQueryEnv p x) ≠ ⊤) ∧
    (∀ n (x : Fin n → Bool),
      (noisyOrRescaledPolicy n (δ n) p).expectedTotalQueries (orQueryEnv p x) ≤
        noisyOrRepairedExpectedQueriesBound n (δ n / 2) p) ∧
    Tendsto
      (fun n : ℕ ↦
        noisyOrRepairedExpectedQueriesBound n (δ n / 2) p /
          ((n : ℝ) * Real.log (1 / δ n) / bscKL p))
      atTop (nhds 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := thm_or_upper_summary hp0 hp12 hδ_pos hδ_lt hδ_tendsto
  simp_rw [noisyOrRescaledPolicy_def, RandSeqPolicy.deterministic_errorProb,
    RandSeqPolicy.deterministic_ennrealExpectedTotalQueries,
    RandSeqPolicy.deterministic_expectedTotalQueries]
  refine ⟨h1, h2, fun n x ↦ ?_, h3, h4⟩
  exact (noisyOrRescaledSeq_expectedTotalQueries_le n (hδ_pos n) (hδ_lt n) hp0 hp12 x).left

/-- **Uniform $(1 + \varepsilon)$ Theorem 2.2 Corollary (Section 2.3
lines 244–250)**: for any $p \in (0, 1/2)$, any eventually positive sequence
$\delta : \mathbb{N} \to \mathbb{R}$ with $\delta_n \to 0^+$, and any $\varepsilon > 0$,
eventually as $n \to \infty$, `noisyOrRescaledPolicy n (δ n) p` simultaneously achieves worst-case
error at most $\delta_n$, finite `ennrealExpectedTotalQueries`, and expected total queries at most
$(1 + \varepsilon) \frac{n \log(1 / \delta_n)}{D_{\mathsf{KL}}(p \| 1-p)}$ uniformly across all
inputs $\mathbf{x} \in \{0, 1\}^n$. -/
theorem thm_or_upper_policy_uniform {p : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2)
    {δ : ℕ → ℝ} (hδ_pos : ∀ᶠ n in atTop, 0 < δ n) (hδ_tendsto : Tendsto δ atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → Bool,
      (noisyOrRescaledPolicy n (δ n) p).errorProb (orQueryEnv p x) (noisyOrFun x) ≤ δ n ∧
      (noisyOrRescaledPolicy n (δ n) p).ennrealExpectedTotalQueries (orQueryEnv p x) ≠ ⊤ ∧
      (noisyOrRescaledPolicy n (δ n) p).expectedTotalQueries (orQueryEnv p x) ≤
        (1 + ε) * ((n : ℝ) * Real.log (1 / δ n) / bscKL p) := by
  classical
  let δ' : ℕ → ℝ := fun n ↦ if 0 < δ n ∧ δ n < 1 / 2 then δ n else 1 / ((n : ℝ) + 4)
  have hδ'_pos : ∀ n, 0 < δ' n := fun n ↦ by
    dsimp only [δ']
    split_ifs with h
    · exact h.left
    · positivity
  have hδ'_lt : ∀ n, δ' n < 1 / 2 := fun n ↦ by
    dsimp only [δ']
    split_ifs with h
    · exact h.right
    · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
  have hδ_lt : ∀ᶠ n in atTop, δ n < 1 / 2 :=
    hδ_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hδ_eq : ∀ᶠ n in atTop, δ' n = δ n := by
    filter_upwards [hδ_pos, hδ_lt] with n hn0 hn12
    dsimp only [δ']
    split_ifs with h
    · rfl
    · exact absurd ⟨hn0, hn12⟩ h
  have hδ'_tendsto : Tendsto δ' atTop (nhds 0) :=
    hδ_tendsto.congr' (hδ_eq.mono fun _ h ↦ h.symm)
  obtain ⟨_, herr_ev, hfin_all, hq_all, hratio⟩ :=
    thm_or_upper_policy_summary hp0 hp12 hδ'_pos hδ'_lt hδ'_tendsto
  have hrat_ev : ∀ᶠ n in atTop,
      noisyOrRepairedExpectedQueriesBound n (δ' n / 2) p /
        ((n : ℝ) * Real.log (1 / δ' n) / bscKL p) < 1 + ε :=
    hratio.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + ε))
  have hkl_pos : 0 < bscKL p := bscKL_pos hp0 hp12
  filter_upwards [eventually_ge_atTop 1, hδ_pos, hδ_lt, hδ_eq, herr_ev, hrat_ev] with
    n hn1 hn0 hn12 hδn_eq herr_n hrat_n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hlog_pos : 0 < Real.log (1 / δ n) := Real.log_pos ((one_lt_div hn0).mpr (by linarith))
  have hden_pos : 0 < (n : ℝ) * Real.log (1 / δ n) / bscKL p := by positivity
  rw [hδn_eq] at hrat_n
  have hbound_le :
      noisyOrRepairedExpectedQueriesBound n (δ n / 2) p ≤
        (1 + ε) * ((n : ℝ) * Real.log (1 / δ n) / bscKL p) :=
    ((div_lt_iff₀ hden_pos).mp hrat_n).le
  intro x
  refine ⟨?_, ?_, ?_⟩
  · rw [← hδn_eq]; exact herr_n x
  · rw [← hδn_eq]; exact hfin_all n x
  · rw [← hδn_eq]; exact (hq_all n x).trans (by rw [hδn_eq]; exact hbound_le)

private lemma noisyOr_expectedTotalQueries_pos_of_errorProb_le {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} [NeZero n] (pol : RandSeqPolicy Ω (Fin n) Bool) {p δ : ℝ}
    (hp0 : 0 < p) (hp12 : p < 1 / 2) (hδ0 : 0 < δ) (hδ14 : δ < 1 / 4)
    (herr : ∀ y : Fin n → Bool, pol.errorProb (orQueryEnv p y) (noisyOrFun y) ≤ δ)
    (x : Fin n → Bool) (hfin : pol.ennrealExpectedTotalQueries (orQueryEnv p x) ≠ ⊤) :
    0 < pol.expectedTotalQueries (orQueryEnv p x) := by
  have hp1 : p < 1 := by linarith
  have hkl_pos : 0 < bscKL p := bscKL_pos hp0 hp12
  have hlog_pos : 0 < Real.log (1 / (4 * δ)) :=
    Real.log_pos ((one_lt_div (by positivity : 0 < 4 * δ)).mpr (by linarith))
  by_cases hor : noisyOrFun x = true
  · have hν₀ : ∀ q : Fin n, orQueryEnv p x q ∈ Set.Ioo 0 1 := fun q ↦ by
      rw [orQueryEnv_def]; exact bscBitParam_mem_Ioo hp0 hp1 _
    have hν₁ : ∀ q : Fin n, orQueryEnv p (orZeroVec n) q ∈ Set.Ioo 0 1 := fun q ↦ by
      rw [orQueryEnv_def]; exact bscBitParam_mem_Ioo hp0 hp1 _
    have hν₀_icc : ∀ q : Fin n, orQueryEnv p x q ∈ Set.Icc 0 1 :=
      fun q ↦ ⟨(hν₀ q).left.le, (hν₀ q).right.le⟩
    obtain ⟨hbh1, hbh2⟩ :=
      pol.leCam_bretagnolle_huber_errorProb hν₀ hν₁ (by decide : true ≠ false) hfin
    have herr_x : pol.errorProb (orQueryEnv p x) true ≤ δ := by simpa [hor] using herr x
    have herr_0 : pol.errorProb (orQueryEnv p (orZeroVec n)) false ≤ δ := by
      simpa using herr (orZeroVec n)
    have hle_δ :
        (1 / 4) * Real.exp (-∑ q : Fin n, pol.expectedQueryCount (orQueryEnv p x) q *
          InformationTheory.binaryKLDiv (orQueryEnv p x q) (orQueryEnv p (orZeroVec n) q)) ≤
        δ :=
      (hbh1.trans hbh2).trans (max_le herr_x herr_0)
    have hexp_le :
        Real.exp (-∑ q : Fin n, pol.expectedQueryCount (orQueryEnv p x) q *
          InformationTheory.binaryKLDiv (orQueryEnv p x q) (orQueryEnv p (orZeroVec n) q)) ≤
        4 * δ := by linarith
    have hlog_le : Real.log (1 / (4 * δ)) ≤
        ∑ q : Fin n, pol.expectedQueryCount (orQueryEnv p x) q *
          InformationTheory.binaryKLDiv (orQueryEnv p x q) (orQueryEnv p (orZeroVec n) q) := by
      have h1 := Real.log_le_log (Real.exp_pos _) hexp_le
      rw [Real.log_exp] at h1
      rw [show Real.log (1 / (4 * δ)) = -Real.log (4 * δ) by rw [one_div, Real.log_inv]]
      linarith
    have hsum_le :
        ∑ q : Fin n, pol.expectedQueryCount (orQueryEnv p x) q *
            InformationTheory.binaryKLDiv (orQueryEnv p x q) (orQueryEnv p (orZeroVec n) q) ≤
          pol.expectedTotalQueries (orQueryEnv p x) * bscKL p := by
      have hpt : ∀ q : Fin n,
          pol.expectedQueryCount (orQueryEnv p x) q *
              InformationTheory.binaryKLDiv (orQueryEnv p x q) (orQueryEnv p (orZeroVec n) q) ≤
            pol.expectedQueryCount (orQueryEnv p x) q * bscKL p := fun q ↦ by
        refine mul_le_mul_of_nonneg_left ?_ ?_
        · rw [orQueryEnv_def, orQueryEnv_def, binaryKLDiv_bscBitParam]
          split_ifs
          · exact hkl_pos.le
          · exact le_rfl
        · rw [RandSeqPolicy.expectedQueryCount_def]; exact ENNReal.toReal_nonneg
      refine (Finset.sum_le_sum fun q _ ↦ hpt q).trans_eq ?_
      rw [← Finset.sum_mul, pol.sum_expectedQueryCount_eq_expectedTotalQueries hν₀_icc hfin]
    have hmul_pos : 0 < pol.expectedTotalQueries (orQueryEnv p x) * bscKL p :=
      hlog_pos.trans_le (hlog_le.trans hsum_le)
    exact (mul_pos_iff_of_pos_right hkl_pos).mp hmul_pos
  · have hfx : noisyOrFun x = false := Bool.eq_false_iff.mpr hor
    have hx0 : x = orZeroVec n := funext fun i ↦ by
      rw [orZeroVec_apply]; exact noisyOrFun_eq_false_iff.mp hfx i
    subst hx0
    have hlow := noisyOr_query_complexity_lower_bound_seq pol hp0 hp12 hδ0 herr hfin le_rfl
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    exact (by positivity : 0 < (n : ℝ) * Real.log (1 / (4 * δ)) / bscKL p).trans_le hlow

private lemma noisyOrRescaledPolicy_errorProb_le_of_exp_neg_three {n : ℕ} {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (hδ_exp : δ / 2 ≤ Real.exp (-3)) (hnδ : 3 ≤ (n : ℝ) * (δ / 2)) (x : Fin n → Bool) :
    (noisyOrRescaledPolicy n δ p).errorProb (orQueryEnv p x) (noisyOrFun x) ≤ δ := by
  rw [noisyOrRescaledPolicy_def, RandSeqPolicy.deterministic_errorProb, noisyOrRescaledSeq_def]
  have hδ2_pos : 0 < δ / 2 := by linarith
  have hδ2_lt : δ / 2 < 1 / 2 := by linarith
  by_cases hor : noisyOrFun x = true
  · rw [hor]
    have h := (noisyOrRepairedSeq_errorProb_true_le hδ2_pos hδ2_lt hp0 hp12 hor).right
    linarith
  · have hfx : noisyOrFun x = false := Bool.eq_false_iff.mpr hor
    rw [hfx]
    have hδ2_exp1 : δ / 2 ≤ 1 / Real.exp 1 := by
      refine hδ_exp.trans ?_
      rw [one_div, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by norm_num)
    let δ_ui : unitInterval := ⟨δ / 2, hδ2_pos.le, by linarith⟩
    let p_ui : unitInterval := ⟨p, hp0.le, by linarith⟩
    obtain ⟨htail1a, htail1b⟩ := noisyOr_allZero_tail_regime1 n δ_ui hδ2_pos hδ2_exp1
    have htail2 := noisyOr_regime1_exp_neg_kl_le_delta_of_exp_neg_three hδ2_pos hδ_exp hnδ
    have htail : Bin(n, δ_ui).real {k : ℕ | noisyOrStage1Cutoff n (δ / 2) ≤ (k : ℝ)} ≤ δ / 2 :=
      (htail1a.trans htail1b).trans htail2
    have herr := noisyOrRepairedSeq_errorProb_false_le n δ_ui p_ui hδ2_pos hδ2_lt hp0 hp12 hfx
    have hbd := (noisyOrZeroErrorBound_le_two_mul_delta n δ_ui p_ui hδ2_pos hδ2_lt hp0 hp12
      htail).right
    dsimp only [δ_ui, p_ui] at herr hbd
    linarith [herr.trans hbd]

/-- **Concrete intended-domain witness for `noisyOrRescaledSeq` on a uniform `Fin 2` `RandSeqPolicy`
at `n = 192`, `δ = 1 / 32`, `p = 1 / 4`**: unconditionally satisfies every parameter and
Regime-1 tail hypothesis (`2 ≤ n`, `δ / 2 = 1 / 64 ≤ exp(-3)`, `n * (δ / 2) = 3`), achieving error
probability at most `δ`, finite strictly positive expected queries bounded by
`noisyOrRepairedExpectedQueriesBound n (δ / 2) p` for every `x : Fin n → Bool`, and explicit error,
positive-query, and Theorem 2.1 lower-bound guarantees on `orZeroVec n` and
`orUnitVec (0 : Fin n)`. -/
theorem exists_noisyOrAlgo_intended_domain_witness :
    let n : ℕ := 192
    let δ : ℝ := 1 / 32
    let p : ℝ := 1 / 4
    let pol : RandSeqPolicy (Fin 2) (Fin n) Bool :=
      { μ := (PMF.ofFintype (fun _ : Fin 2 ↦ (2⁻¹ : ℝ≥0∞))
          (by simp [ENNReal.mul_inv_cancel])).toMeasure
        isProb := PMF.toMeasure.isProbabilityMeasure _
        strategy := fun _ ↦ noisyOrRescaledSeq n δ p
        measurable_step := fun _ _ ↦ MeasurableSet.of_discrete }
    2 ≤ n ∧ 0 < δ ∧ δ < 1 / 2 ∧ 0 < p ∧ p < 1 / 2 ∧
      δ / 2 ≤ Real.exp (-3) ∧ 3 ≤ (n : ℝ) * (δ / 2) ∧
      noisyOrFun (orZeroVec n) = false ∧ noisyOrFun (orUnitVec (0 : Fin n)) = true ∧
      (∀ x : Fin n → Bool,
        pol.errorProb (orQueryEnv p x) (noisyOrFun x) ≤ δ ∧
        pol.ennrealExpectedTotalQueries (orQueryEnv p x) ≠ ⊤ ∧
        0 < pol.expectedTotalQueries (orQueryEnv p x) ∧
        pol.expectedTotalQueries (orQueryEnv p x) ≤
          noisyOrRepairedExpectedQueriesBound n (δ / 2) p) ∧
      pol.errorProb (orQueryEnv p (orZeroVec n)) false ≤ δ ∧
      0 < pol.expectedTotalQueries (orQueryEnv p (orZeroVec n)) ∧
      pol.expectedTotalQueries (orQueryEnv p (orZeroVec n)) ≤
        noisyOrRepairedExpectedQueriesBound n (δ / 2) p ∧
      pol.errorProb (orQueryEnv p (orUnitVec (0 : Fin n))) true ≤ δ ∧
      0 < pol.expectedTotalQueries (orQueryEnv p (orUnitVec (0 : Fin n))) ∧
      pol.expectedTotalQueries (orQueryEnv p (orUnitVec (0 : Fin n))) ≤
        noisyOrRepairedExpectedQueriesBound n (δ / 2) p ∧
      (n : ℝ) * Real.log (1 / (4 * δ)) / bscKL p ≤
        pol.expectedTotalQueries (orQueryEnv p (orZeroVec n)) := by
  dsimp only
  set pol : RandSeqPolicy (Fin 2) (Fin 192) Bool :=
    { μ := (PMF.ofFintype (fun _ : Fin 2 ↦ (2⁻¹ : ℝ≥0∞))
        (by simp [ENNReal.mul_inv_cancel])).toMeasure
      isProb := PMF.toMeasure.isProbabilityMeasure _
      strategy := fun _ ↦ noisyOrRescaledSeq 192 (1 / 32) (1 / 4)
      measurable_step := fun _ _ ↦ MeasurableSet.of_discrete }
  have henn (ν : Fin 192 → ℝ) : pol.ennrealExpectedTotalQueries ν =
      (noisyOrRescaledPolicy 192 (1 / 32) (1 / 4)).ennrealExpectedTotalQueries ν := by
    rw [RandSeqPolicy.ennrealExpectedTotalQueries_def, noisyOrRescaledPolicy_def]
    dsimp only [pol]
    rw [lintegral_const, measure_univ, mul_one,
      RandSeqPolicy.deterministic_ennrealExpectedTotalQueries]
  have hqt_eq (ν : Fin 192 → ℝ) : pol.expectedTotalQueries ν =
      (noisyOrRescaledPolicy 192 (1 / 32) (1 / 4)).expectedTotalQueries ν := by
    rw [RandSeqPolicy.expectedTotalQueries_def, henn, RandSeqPolicy.expectedTotalQueries_def]
  have herr_eq (ν : Fin 192 → ℝ) (a : Bool) : pol.errorProb ν a =
      (noisyOrRescaledPolicy 192 (1 / 32) (1 / 4)).errorProb ν a := by
    rw [RandSeqPolicy.errorProb_def, RandSeqPolicy.outputProb_def,
      RandSeqPolicy.ennrealOutputProb_def, noisyOrRescaledPolicy_def]
    dsimp only [pol]
    rw [lintegral_const, measure_univ, mul_one, ← RandSeqPolicy.deterministic_ennrealOutputProb,
      ← RandSeqPolicy.outputProb_def, ← RandSeqPolicy.errorProb_def]
  have hδ0 : (0 : ℝ) < 1 / 32 := by norm_num
  have hδ12 : (1 / 32 : ℝ) < 1 / 2 := by norm_num
  have hδ14 : (1 / 32 : ℝ) < 1 / 4 := by norm_num
  have hp0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hp12 : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  have hexp3 : Real.exp (3 : ℝ) < 64 := by
    have hpow : (Real.exp 1) ^ (3 : ℕ) < (3 : ℝ) ^ (3 : ℕ) :=
      pow_lt_pow_left₀ exp_one_lt_three (Real.exp_pos 1).le (by norm_num)
    calc Real.exp (3 : ℝ) = Real.exp ((3 : ℕ) * (1 : ℝ)) := by norm_num
      _ = (Real.exp 1) ^ (3 : ℕ) := Real.exp_nat_mul 1 3
      _ < (3 : ℝ) ^ (3 : ℕ) := hpow
      _ < 64 := by norm_num
  have hδ_exp : (1 / 32 : ℝ) / 2 ≤ Real.exp (-3) := by
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 3)]
    linarith
  have hnδ : (3 : ℝ) ≤ (192 : ℝ) * ((1 / 32 : ℝ) / 2) := by norm_num
  have herr_all : ∀ x : Fin 192 → Bool,
      pol.errorProb (orQueryEnv (1 / 4) x) (noisyOrFun x) ≤ 1 / 32 := fun x ↦ by
    rw [herr_eq]
    exact noisyOrRescaledPolicy_errorProb_le_of_exp_neg_three hδ0 hδ12 hp0 hp12 hδ_exp hnδ x
  have hq_all : ∀ x : Fin 192 → Bool,
      pol.ennrealExpectedTotalQueries (orQueryEnv (1 / 4) x) ≠ ⊤ ∧
      pol.expectedTotalQueries (orQueryEnv (1 / 4) x) ≤
        noisyOrRepairedExpectedQueriesBound 192 ((1 / 32) / 2) (1 / 4) := fun x ↦ by
    rw [henn, hqt_eq]
    have hq := noisyOrRescaledSeq_expectedTotalQueries_le 192 hδ0 hδ12 hp0 hp12 x
    simpa [noisyOrRescaledPolicy_def] using hq
  have hall : ∀ x : Fin 192 → Bool,
      pol.errorProb (orQueryEnv (1 / 4) x) (noisyOrFun x) ≤ 1 / 32 ∧
      pol.ennrealExpectedTotalQueries (orQueryEnv (1 / 4) x) ≠ ⊤ ∧
      0 < pol.expectedTotalQueries (orQueryEnv (1 / 4) x) ∧
      pol.expectedTotalQueries (orQueryEnv (1 / 4) x) ≤
        noisyOrRepairedExpectedQueriesBound 192 ((1 / 32) / 2) (1 / 4) := fun x ↦ by
    obtain ⟨hqx1, hqx2⟩ := hq_all x
    exact ⟨herr_all x, hqx1,
      noisyOr_expectedTotalQueries_pos_of_errorProb_le pol hp0 hp12 hδ0 hδ14 herr_all x hqx1,
      hqx2⟩
  obtain ⟨h0_err, h0_fin, h0_pos, h0_le⟩ := hall (orZeroVec 192)
  obtain ⟨h1_err, _, h1_pos, h1_le⟩ := hall (orUnitVec (0 : Fin 192))
  have hlow : (192 : ℝ) * Real.log (1 / (4 * (1 / 32))) / bscKL (1 / 4) ≤
      pol.expectedTotalQueries (orQueryEnv (1 / 4) (orZeroVec 192)) :=
    noisyOr_query_complexity_lower_bound_seq pol hp0 hp12 hδ0 herr_all h0_fin le_rfl
  refine ⟨by decide, hδ0, hδ12, hp0, hp12, hδ_exp, hnδ, noisyOrFun_orZeroVec 192,
    noisyOrFun_orUnitVec (0 : Fin 192), hall, ?_, h0_pos, h0_le, ?_, h1_pos, h1_le, hlow⟩
  · simpa [noisyOrFun_orZeroVec] using h0_err
  · simpa [noisyOrFun_orUnitVec] using h1_err

end Papers.arxiv_2309_03986
