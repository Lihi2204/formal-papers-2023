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

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Statistics.Sequential.InformationBound
public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2309_03986.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Adaptive Binary Query Trees and Appendix A Information-Concentration Lemmas

This module formalizes finite-horizon adaptive binary query trees (`QueryTree`) and Appendix A
(`leCam_two_point_pmf`, `bretagnolle_huber_pmf`, adaptive divergence decomposition, and
multiplicative and additive-KL binomial Chernoff bounds) from Banghua Zhu, Ziao Wang, Nadim
Ghaddar, Jiantao Jiao, and Lele Wang, *"Noisy Computing of the $\mathsf{OR}$ and $\mathsf{MAX}$
Functions"* (`arXiv:2309.03986v1`), under standard Lean axioms.

## Main declarations

- **Adaptive Binary Query Trees (`QueryTree`)**:
  - `QueryTree`, `QueryTree.Transcript`, `QueryTree.output`, `QueryTree.prob`,
    `QueryTree.queryCount`, `QueryTree.totalQueries`, `QueryTree.expectedQueryCount`,
    `QueryTree.expectedTotalQueries`, `QueryTree.outputProb`, `QueryTree.errorProb`,
    `QueryTree.lossExpectation`, `QueryTree.transcriptKL`, `QueryTree.transcriptTV`.
  - `QueryTree.transcriptKL_eq_sum_expectedQueryCount_mul` (Lemma A.3).
- **Le Cam, Bretagnolle–Huber, and Chernoff Bounds (Appendix A)**:
  - `leCam_two_point_pmf`, `QueryTree.leCam_two_point`, `QueryTree.leCam_two_point_errorProb`
    (Lemma A.1).
  - `bretagnolle_huber_pmf`, `QueryTree.transcriptTV_le_one_sub_half_exp_neg_transcriptKL`,
    `QueryTree.leCam_bretagnolle_huber_errorProb`, `bretagnolle_huber_measure` (Lemma A.2).
  - `binaryKLDiv_ge_mul_log_div_add_sub`, `chernoff_binom_multiplicative`,
    `chernoff_binom_kl_threshold`, `chernoff_binom_additive_kl` (Lemma A.4).

## Source correspondence

- `journal_paper.tex`:
  - Appendix A (`\label{app:lemma}`, `\label{lem:lecam}`, `\label{lem:bh}`, `\label{lem:div}`,
    `\label{lemma:chernoff}`): `leCam_two_point_pmf`, `bretagnolle_huber_pmf`,
    `QueryTree.transcriptKL_eq_sum_expectedQueryCount_mul`, `chernoff_binom_multiplicative`,
    `chernoff_binom_additive_kl`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2309_03986

/-! ### Appendix A: Adaptive Binary Query Trees, Divergence Decomposition, Le Cam,
Bretagnolle–Huber, and Chernoff Bounds -/

/-- A finite-horizon adaptive binary query tree with query alphabet `Q` and output type `α`,
modeling an adaptive querying strategy with variable stopping time where each query $q \in Q$
produces a binary response (`onFalse` for $0$/`false`, `onTrue` for $1$/`true`). -/
inductive QueryTree (Q α : Type*) where
  | leaf (out : α) : QueryTree Q α
  | node (q : Q) (onFalse onTrue : QueryTree Q α) : QueryTree Q α

namespace QueryTree

variable {Q α : Type*}

/-- The finite type of root-to-leaf execution transcripts of an adaptive binary query tree `T`. -/
@[expose]
def Transcript : QueryTree Q α → Type _
  | leaf _ => Unit
  | node _ onFalse onTrue => onFalse.Transcript ⊕ onTrue.Transcript

/-- `T.Transcript` is a `Fintype` for every `QueryTree` `T`. -/
instance instFintypeTranscript : (T : QueryTree Q α) → Fintype T.Transcript
  | leaf _ => inferInstanceAs (Fintype Unit)
  | node _ onFalse onTrue =>
      @instFintypeSum _ _ (instFintypeTranscript onFalse) (instFintypeTranscript onTrue)

/-- `T.Transcript` has decidable equality for every `QueryTree` `T`. -/
instance instDecidableEqTranscript : (T : QueryTree Q α) → DecidableEq T.Transcript
  | leaf _ => inferInstanceAs (DecidableEq Unit)
  | node _ onFalse onTrue =>
      @instDecidableEqSum _ _ (instDecidableEqTranscript onFalse)
        (instDecidableEqTranscript onTrue)

/-- `T.Transcript` is nonempty for every `QueryTree` `T`. -/
instance instNonemptyTranscript : (T : QueryTree Q α) → Nonempty T.Transcript
  | leaf _ => ⟨()⟩
  | node _ onFalse _ => ⟨Sum.inl (@Classical.arbitrary _ (instNonemptyTranscript onFalse))⟩

/-- Summation over transcripts of a leaf `QueryTree` evaluates at `()`. -/
theorem sum_transcript_leaf {β : Type*} [AddCommMonoid β] (out : α)
    (f : (leaf out : QueryTree Q α).Transcript → β) :
    ∑ ω : (leaf out : QueryTree Q α).Transcript, f ω = f () := by
  let _ : Unique (leaf out : QueryTree Q α).Transcript := inferInstanceAs (Unique Unit)
  exact Fintype.sum_unique f

/-- Summation over transcripts of a branch `QueryTree` splits into `onFalse` and `onTrue`. -/
theorem sum_transcript_node {β : Type*} [AddCommMonoid β] (q : Q)
    (onFalse onTrue : QueryTree Q α) (f : (node q onFalse onTrue).Transcript → β) :
    ∑ ω : (node q onFalse onTrue).Transcript, f ω =
      (∑ ω : onFalse.Transcript, f (Sum.inl ω)) +
        (∑ ω : onTrue.Transcript, f (Sum.inr ω)) :=
  Fintype.sum_sum_type f

/-- Terminal estimate $\hat{\mu}(\omega) \in \alpha$ returned by `T` on transcript $\omega$. -/
def output : (T : QueryTree Q α) → T.Transcript → α
  | leaf out, _ => out
  | node _ onFalse _, Sum.inl ω => onFalse.output ω
  | node _ _ onTrue, Sum.inr ω => onTrue.output ω

/-- Evaluation of `QueryTree.output` at a leaf. -/
@[simp, grind =]
theorem output_leaf (out : α) (ω : (leaf out : QueryTree Q α).Transcript) :
    (leaf out : QueryTree Q α).output ω = out := (rfl)

/-- Evaluation of `QueryTree.output` on the `false` branch of a node. -/
@[simp, grind =]
theorem output_node_inl (q : Q) (onFalse onTrue : QueryTree Q α) (ω : onFalse.Transcript) :
    (node q onFalse onTrue).output (Sum.inl ω) = onFalse.output ω := (rfl)

/-- Evaluation of `QueryTree.output` on the `true` branch of a node. -/
@[simp, grind =]
theorem output_node_inr (q : Q) (onFalse onTrue : QueryTree Q α) (ω : onTrue.Transcript) :
    (node q onFalse onTrue).output (Sum.inr ω) = onTrue.output ω := (rfl)

/-- Probability mass $\mathbb{P}_\nu(\omega)$ of transcript $\omega$ when each query $q \in Q$
returns `true` independently with probability $\nu(q)$ and `false` with probability $1 - \nu(q)$. -/
def prob : (T : QueryTree Q α) → (Q → ℝ) → T.Transcript → ℝ
  | leaf _, _, _ => 1
  | node q onFalse _, ν, Sum.inl ω => (1 - ν q) * onFalse.prob ν ω
  | node q _ onTrue, ν, Sum.inr ω => ν q * onTrue.prob ν ω

/-- Evaluation of `QueryTree.prob` at a leaf. -/
@[simp, grind =]
theorem prob_leaf (out : α) (ν : Q → ℝ) (ω : (leaf out : QueryTree Q α).Transcript) :
    (leaf out : QueryTree Q α).prob ν ω = 1 := (rfl)

/-- Evaluation of `QueryTree.prob` on the `false` branch of a node. -/
@[simp, grind =]
theorem prob_node_inl (q : Q) (onFalse onTrue : QueryTree Q α) (ν : Q → ℝ)
    (ω : onFalse.Transcript) :
    (node q onFalse onTrue).prob ν (Sum.inl ω) = (1 - ν q) * onFalse.prob ν ω := (rfl)

/-- Evaluation of `QueryTree.prob` on the `true` branch of a node. -/
@[simp, grind =]
theorem prob_node_inr (q : Q) (onFalse onTrue : QueryTree Q α) (ν : Q → ℝ)
    (ω : onTrue.Transcript) :
    (node q onFalse onTrue).prob ν (Sum.inr ω) = ν q * onTrue.prob ν ω := (rfl)

/-- Number of times $M_q(\omega)$ query $q \in Q$ is submitted along transcript $\omega$. -/
def queryCount [DecidableEq Q] : (T : QueryTree Q α) → Q → T.Transcript → ℕ
  | leaf _, _, _ => 0
  | node q₀ onFalse _, q, Sum.inl ω => (if q₀ = q then 1 else 0) + onFalse.queryCount q ω
  | node q₀ _ onTrue, q, Sum.inr ω => (if q₀ = q then 1 else 0) + onTrue.queryCount q ω

/-- Evaluation of `QueryTree.queryCount` at a leaf. -/
@[simp, grind =]
theorem queryCount_leaf [DecidableEq Q] (out : α) (q : Q)
    (ω : (leaf out : QueryTree Q α).Transcript) :
    (leaf out : QueryTree Q α).queryCount q ω = 0 := (rfl)

/-- Evaluation of `QueryTree.queryCount` on the `false` branch of a node. -/
@[simp, grind =]
theorem queryCount_node_inl [DecidableEq Q] (q₀ : Q) (onFalse onTrue : QueryTree Q α) (q : Q)
    (ω : onFalse.Transcript) :
    (node q₀ onFalse onTrue).queryCount q (Sum.inl ω) =
      (if q₀ = q then 1 else 0) + onFalse.queryCount q ω := (rfl)

/-- Evaluation of `QueryTree.queryCount` on the `true` branch of a node. -/
@[simp, grind =]
theorem queryCount_node_inr [DecidableEq Q] (q₀ : Q) (onFalse onTrue : QueryTree Q α) (q : Q)
    (ω : onTrue.Transcript) :
    (node q₀ onFalse onTrue).queryCount q (Sum.inr ω) =
      (if q₀ = q then 1 else 0) + onTrue.queryCount q ω := (rfl)

/-- Total number of queries $M(\omega)$ submitted along transcript $\omega$. -/
def totalQueries : (T : QueryTree Q α) → T.Transcript → ℕ
  | leaf _, _ => 0
  | node _ onFalse _, Sum.inl ω => 1 + onFalse.totalQueries ω
  | node _ _ onTrue, Sum.inr ω => 1 + onTrue.totalQueries ω

/-- Evaluation of `QueryTree.totalQueries` at a leaf. -/
@[simp, grind =]
theorem totalQueries_leaf (out : α) (ω : (leaf out : QueryTree Q α).Transcript) :
    (leaf out : QueryTree Q α).totalQueries ω = 0 := (rfl)

/-- Evaluation of `QueryTree.totalQueries` on the `false` branch of a node. -/
@[simp, grind =]
theorem totalQueries_node_inl (q : Q) (onFalse onTrue : QueryTree Q α) (ω : onFalse.Transcript) :
    (node q onFalse onTrue).totalQueries (Sum.inl ω) = 1 + onFalse.totalQueries ω := (rfl)

/-- Evaluation of `QueryTree.totalQueries` on the `true` branch of a node. -/
@[simp, grind =]
theorem totalQueries_node_inr (q : Q) (onFalse onTrue : QueryTree Q α) (ω : onTrue.Transcript) :
    (node q onFalse onTrue).totalQueries (Sum.inr ω) = 1 + onTrue.totalQueries ω := (rfl)

/-- The transcript probabilities of any `QueryTree` sum to $1$. -/
@[simp, grind =]
theorem sum_prob_eq_one (T : QueryTree Q α) (ν : Q → ℝ) :
    ∑ ω : T.Transcript, T.prob ν ω = 1 := by
  induction T with
  | leaf out => rw [sum_transcript_leaf]; rfl
  | node q onFalse onTrue ihF ihT =>
    rw [sum_transcript_node]
    simp only [prob, ← Finset.mul_sum, ihF, ihT]; ring

/-- If $\nu(q) \in [0, 1]$ for all $q \in Q$, every transcript probability is nonnegative. -/
theorem prob_nonneg (T : QueryTree Q α) {ν : Q → ℝ} (hν : ∀ q, ν q ∈ Set.Icc 0 1)
    (ω : T.Transcript) : 0 ≤ T.prob ν ω := by
  induction T with
  | leaf _ => exact zero_le_one
  | node q onFalse onTrue ihF ihT =>
    rcases ω with ωF | ωT
    · exact mul_nonneg (sub_nonneg.mpr (hν q).2) (ihF ωF)
    · exact mul_nonneg (hν q).1 (ihT ωT)

/-- If $\nu(q) \in (0, 1)$ for all $q \in Q$, every transcript probability is strictly positive. -/
theorem prob_pos (T : QueryTree Q α) {ν : Q → ℝ} (hν : ∀ q, ν q ∈ Set.Ioo 0 1)
    (ω : T.Transcript) : 0 < T.prob ν ω := by
  induction T with
  | leaf _ => exact zero_lt_one
  | node q onFalse onTrue ihF ihT =>
    rcases ω with ωF | ωT
    · exact mul_pos (sub_pos.mpr (hν q).2) (ihF ωF)
    · exact mul_pos (hν q).1 (ihT ωT)

/-- Pointwise decomposition $\sum_{q \in Q} M_q(\omega) = M(\omega)$ along every transcript
$\omega$. -/
theorem sum_queryCount_eq_totalQueries [Fintype Q] [DecidableEq Q]
    (T : QueryTree Q α) (ω : T.Transcript) :
    ∑ q : Q, T.queryCount q ω = T.totalQueries ω := by
  induction T with
  | leaf _ => simp [queryCount, totalQueries]
  | node q₀ onFalse onTrue ihF ihT =>
    rcases ω with ωF | ωT
    · simp only [queryCount, totalQueries, Finset.sum_add_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, ihF ωF]
    · simp only [queryCount, totalQueries, Finset.sum_add_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, ihT ωT]

/-- Expected number of times $\mathbb{E}_\nu[M_q]$ query $q \in Q$ is submitted by `T` under
environment $\nu$. -/
def expectedQueryCount [DecidableEq Q] (T : QueryTree Q α) (ν : Q → ℝ) (q : Q) : ℝ :=
  ∑ ω : T.Transcript, T.prob ν ω * (T.queryCount q ω : ℝ)

/-- Definitional unfolding of `QueryTree.expectedQueryCount`. -/
theorem expectedQueryCount_def [DecidableEq Q] (T : QueryTree Q α) (ν : Q → ℝ) (q : Q) :
    T.expectedQueryCount ν q = ∑ ω : T.Transcript, T.prob ν ω * (T.queryCount q ω : ℝ) := (rfl)

/-- Expected total number of queries $\mathbb{E}_\nu[M]$ submitted by `T` under environment
$\nu$. -/
def expectedTotalQueries (T : QueryTree Q α) (ν : Q → ℝ) : ℝ :=
  ∑ ω : T.Transcript, T.prob ν ω * (T.totalQueries ω : ℝ)

/-- Definitional unfolding of `QueryTree.expectedTotalQueries`. -/
theorem expectedTotalQueries_def (T : QueryTree Q α) (ν : Q → ℝ) :
    T.expectedTotalQueries ν = ∑ ω : T.Transcript, T.prob ν ω * (T.totalQueries ω : ℝ) := (rfl)

/-- Expected total queries at a leaf is zero. -/
@[simp, grind =]
theorem expectedTotalQueries_leaf (out : α) (ν : Q → ℝ) :
    (leaf out : QueryTree Q α).expectedTotalQueries ν = 0 := by
  unfold expectedTotalQueries; rw [sum_transcript_leaf]; simp [prob, totalQueries]

/-- Recursive decomposition of `expectedTotalQueries` at an internal query node. -/
theorem expectedTotalQueries_node (q₀ : Q) (onFalse onTrue : QueryTree Q α) (ν : Q → ℝ) :
    (node q₀ onFalse onTrue).expectedTotalQueries ν =
      1 + (1 - ν q₀) * onFalse.expectedTotalQueries ν + ν q₀ * onTrue.expectedTotalQueries ν := by
  unfold expectedTotalQueries
  rw [sum_transcript_node]
  simp only [prob, totalQueries, Nat.cast_add, Nat.cast_one]
  have hL :
      ∑ x : onFalse.Transcript,
          (1 - ν q₀) * onFalse.prob ν x * (1 + (onFalse.totalQueries x : ℝ)) =
        (1 - ν q₀) * (∑ x : onFalse.Transcript, onFalse.prob ν x) +
          (1 - ν q₀) * ∑ x : onFalse.Transcript,
            onFalse.prob ν x * (onFalse.totalQueries x : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hR :
      ∑ x : onTrue.Transcript,
          ν q₀ * onTrue.prob ν x * (1 + (onTrue.totalQueries x : ℝ)) =
        ν q₀ * (∑ x : onTrue.Transcript, onTrue.prob ν x) +
          ν q₀ * ∑ x : onTrue.Transcript, onTrue.prob ν x * (onTrue.totalQueries x : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hL, hR, sum_prob_eq_one, sum_prob_eq_one]; ring

/-- Expected query count at a leaf is zero. -/
@[simp, grind =]
theorem expectedQueryCount_leaf [DecidableEq Q] (out : α) (ν : Q → ℝ) (q : Q) :
    (leaf out : QueryTree Q α).expectedQueryCount ν q = 0 := by
  unfold expectedQueryCount; rw [sum_transcript_leaf]; simp [queryCount]

/-- Recursive decomposition of `expectedQueryCount` at an internal query node. -/
theorem expectedQueryCount_node [DecidableEq Q] (q₀ : Q) (onFalse onTrue : QueryTree Q α)
    (ν : Q → ℝ) (q : Q) :
    (node q₀ onFalse onTrue).expectedQueryCount ν q =
      (if q₀ = q then 1 else 0) + (1 - ν q₀) * onFalse.expectedQueryCount ν q +
        ν q₀ * onTrue.expectedQueryCount ν q := by
  unfold expectedQueryCount
  rw [sum_transcript_node]
  simp only [prob, queryCount, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hL :
      ∑ x : onFalse.Transcript,
          (1 - ν q₀) * onFalse.prob ν x *
            ((if q₀ = q then (1 : ℝ) else 0) + onFalse.queryCount q x) =
        (1 - ν q₀) * (if q₀ = q then 1 else 0) * (∑ x : onFalse.Transcript, onFalse.prob ν x) +
          (1 - ν q₀) * ∑ x : onFalse.Transcript, onFalse.prob ν x * onFalse.queryCount q x := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hR :
      ∑ x : onTrue.Transcript,
          ν q₀ * onTrue.prob ν x * ((if q₀ = q then (1 : ℝ) else 0) + onTrue.queryCount q x) =
        ν q₀ * (if q₀ = q then 1 else 0) * (∑ x : onTrue.Transcript, onTrue.prob ν x) +
          ν q₀ * ∑ x : onTrue.Transcript, onTrue.prob ν x * onTrue.queryCount q x := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hL, hR, sum_prob_eq_one, sum_prob_eq_one]; ring

/-- Nonnegativity of `expectedQueryCount` whenever $\nu(q) \in [0, 1]$ for all $q$. -/
theorem expectedQueryCount_nonneg [DecidableEq Q] (T : QueryTree Q α) {ν : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) (q : Q) : 0 ≤ T.expectedQueryCount ν q :=
  Finset.sum_nonneg fun ω _ ↦ mul_nonneg (T.prob_nonneg hν ω) (Nat.cast_nonneg _)

/-- Nonnegativity of `expectedTotalQueries` whenever $\nu(q) \in [0, 1]$ for all $q$. -/
theorem expectedTotalQueries_nonneg (T : QueryTree Q α) {ν : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) : 0 ≤ T.expectedTotalQueries ν :=
  Finset.sum_nonneg fun ω _ ↦ mul_nonneg (T.prob_nonneg hν ω) (Nat.cast_nonneg _)

/-- Linearity of expectation $\sum_{q \in Q} \mathbb{E}_\nu[M_q] = \mathbb{E}_\nu[M]$. -/
theorem sum_expectedQueryCount_eq_expectedTotalQueries [Fintype Q] [DecidableEq Q]
    (T : QueryTree Q α) (ν : Q → ℝ) :
    ∑ q : Q, T.expectedQueryCount ν q = T.expectedTotalQueries ν := by
  unfold expectedQueryCount expectedTotalQueries
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [← Finset.mul_sum, ← Nat.cast_sum, sum_queryCount_eq_totalQueries]

/-- Output probability $\mathbb{P}_\nu(\hat{\mu} = a)$ that `T` terminates with output
$a \in \alpha$. -/
def outputProb [DecidableEq α] (T : QueryTree Q α) (ν : Q → ℝ) (a : α) : ℝ :=
  ∑ ω : T.Transcript, if T.output ω = a then T.prob ν ω else 0

/-- Definitional unfolding of `QueryTree.outputProb`. -/
theorem outputProb_def [DecidableEq α] (T : QueryTree Q α) (ν : Q → ℝ) (a : α) :
    T.outputProb ν a = ∑ ω : T.Transcript, if T.output ω = a then T.prob ν ω else 0 := (rfl)

/-- Evaluation of `QueryTree.outputProb` at a leaf. -/
@[simp, grind =]
theorem outputProb_leaf [DecidableEq α] (out : α) (ν : Q → ℝ) (a : α) :
    (leaf out : QueryTree Q α).outputProb ν a = if out = a then 1 else 0 := by
  unfold outputProb; rw [sum_transcript_leaf]; by_cases h : out = a <;> simp [output, prob, h]

/-- Recursive decomposition of `QueryTree.outputProb` at an internal query node. -/
theorem outputProb_node [DecidableEq α] (q₀ : Q) (onFalse onTrue : QueryTree Q α)
    (ν : Q → ℝ) (a : α) :
    (node q₀ onFalse onTrue).outputProb ν a =
      (1 - ν q₀) * onFalse.outputProb ν a + ν q₀ * onTrue.outputProb ν a := by
  unfold outputProb; rw [sum_transcript_node]
  simp only [output, prob, mul_ite, mul_zero, Finset.mul_sum]; rfl

/-- Nonnegativity of `QueryTree.outputProb` whenever $\nu(q) \in [0, 1]$ for all $q$. -/
theorem outputProb_nonneg [DecidableEq α] (T : QueryTree Q α) {ν : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) (a : α) : 0 ≤ T.outputProb ν a := by
  refine Finset.sum_nonneg fun ω _ ↦ ?_
  split_ifs
  · exact T.prob_nonneg hν ω
  · exact le_rfl

/-- Upper bound `T.outputProb ν a ≤ 1` whenever $\nu(q) \in [0, 1]$ for all $q$. -/
theorem outputProb_le_one [DecidableEq α] (T : QueryTree Q α) {ν : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) (a : α) : T.outputProb ν a ≤ 1 := by
  rw [outputProb_def, ← T.sum_prob_eq_one ν]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact T.prob_nonneg hν ω

/-- Partition of unity $\sum_{a \in \alpha} T.\mathrm{outputProb}\ \nu\ a = 1$ for finite `α`. -/
theorem sum_outputProb_eq_one [Fintype α] [DecidableEq α] (T : QueryTree Q α) (ν : Q → ℝ) :
    ∑ a : α, T.outputProb ν a = 1 := by
  unfold outputProb
  rw [Finset.sum_comm]
  simp [T.sum_prob_eq_one ν]

/-- Kullback–Leibler divergence $D_{\mathsf{KL}}(\mathbb{P}_\nu^T \| \mathbb{P}_\mu^T)$ between
the transcript distributions of `T` under query environments $\nu$ and $\mu$. -/
noncomputable def transcriptKL (T : QueryTree Q α) (ν μ : Q → ℝ) : ℝ :=
  ∑ ω : T.Transcript, T.prob ν ω * Real.log (T.prob ν ω / T.prob μ ω)

/-- Total variation distance $\mathsf{TV}(\mathbb{P}_\nu^T, \mathbb{P}_\mu^T) =
\frac{1}{2}\sum_\omega |\mathbb{P}_\nu^T(\omega) - \mathbb{P}_\mu^T(\omega)|$ between the transcript
distributions of `T` under query environments $\nu$ and $\mu$. -/
noncomputable def transcriptTV (T : QueryTree Q α) (ν μ : Q → ℝ) : ℝ :=
  (1 / 2) * ∑ ω : T.Transcript, |T.prob ν ω - T.prob μ ω|

/-- Error probability $\mathbb{P}_\nu(\hat{\mu} \neq y)$ of `T` under environment $\nu$ against
target value $y \in \alpha$. -/
def errorProb [DecidableEq α] (T : QueryTree Q α) (ν : Q → ℝ) (target : α) : ℝ :=
  ∑ ω : T.Transcript, if T.output ω ≠ target then T.prob ν ω else 0

/-- Complementary relation `T.errorProb ν target = 1 - T.outputProb ν target`. -/
theorem errorProb_eq_one_sub_outputProb [DecidableEq α] (T : QueryTree Q α) (ν : Q → ℝ)
    (target : α) :
    T.errorProb ν target = 1 - T.outputProb ν target := by
  unfold errorProb outputProb
  have hsum :
      (∑ ω : T.Transcript, if T.output ω ≠ target then T.prob ν ω else 0) +
        (∑ ω : T.Transcript, if T.output ω = target then T.prob ν ω else 0) =
      ∑ ω : T.Transcript, T.prob ν ω := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases h : T.output ω = target <;> simp [h]
  linarith [T.sum_prob_eq_one ν]

/-- Evaluation of `QueryTree.errorProb` at a leaf. -/
@[simp, grind =]
theorem errorProb_leaf [DecidableEq α] (out : α) (ν : Q → ℝ) (target : α) :
    (leaf out : QueryTree Q α).errorProb ν target = if out ≠ target then 1 else 0 := by
  unfold errorProb; rw [sum_transcript_leaf]; by_cases h : out = target <;> simp [output, prob, h]

/-- Recursive decomposition of `QueryTree.errorProb` at an internal query node. -/
theorem errorProb_node [DecidableEq α] (q₀ : Q) (onFalse onTrue : QueryTree Q α)
    (ν : Q → ℝ) (target : α) :
    (node q₀ onFalse onTrue).errorProb ν target =
      (1 - ν q₀) * onFalse.errorProb ν target + ν q₀ * onTrue.errorProb ν target := by
  unfold errorProb
  rw [sum_transcript_node]
  simp only [output, prob, mul_ite, mul_zero, Finset.mul_sum]
  rfl

/-- Expected loss $\mathbb{E}_\nu[L(\theta, \hat{\mu})]$ of `T` under environment $\nu$. -/
def lossExpectation (T : QueryTree Q α) (ν : Q → ℝ) (loss : α → ℝ) : ℝ :=
  ∑ ω : T.Transcript, T.prob ν ω * loss (T.output ω)

/-- `errorProb` is the special case of `lossExpectation` for the $0$-$1$ indicator loss
$\mathbbm{1}_{\{\hat{y} \neq y\}}$. -/
theorem errorProb_eq_lossExpectation [DecidableEq α] (T : QueryTree Q α) (ν : Q → ℝ)
    (target : α) :
    T.errorProb ν target = T.lossExpectation ν (fun a ↦ if a ≠ target then 1 else 0) := by
  unfold errorProb lossExpectation
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases h : T.output ω ≠ target <;> simp [h]

/-- Nonnegativity of `errorProb` whenever $\nu(q) \in [0, 1]$ for all $q$. -/
theorem errorProb_nonneg [DecidableEq α] (T : QueryTree Q α) {ν : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) (target : α) : 0 ≤ T.errorProb ν target := by
  refine Finset.sum_nonneg fun ω _ ↦ ?_
  split_ifs
  · exact T.prob_nonneg hν ω
  · exact le_rfl

/-- Upper bound `T.errorProb ν target ≤ 1` whenever $\nu(q) \in [0, 1]$ for all $q$. -/
theorem errorProb_le_one [DecidableEq α] (T : QueryTree Q α) {ν : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) (target : α) : T.errorProb ν target ≤ 1 := by
  rw [T.errorProb_eq_one_sub_outputProb ν target]
  linarith [T.outputProb_nonneg hν target]

/-- Recursive decomposition of `transcriptKL` at an internal query node. -/
theorem transcriptKL_node (q₀ : Q) (onFalse onTrue : QueryTree Q α) {ν μ : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Ioo 0 1) (hμ : ∀ q, μ q ∈ Set.Ioo 0 1) :
    (node q₀ onFalse onTrue).transcriptKL ν μ =
      InformationTheory.binaryKLDiv (ν q₀) (μ q₀) +
        (1 - ν q₀) * onFalse.transcriptKL ν μ + ν q₀ * onTrue.transcriptKL ν μ := by
  unfold transcriptKL
  rw [sum_transcript_node]
  have h1ν : 0 < 1 - ν q₀ := sub_pos.mpr (hν q₀).2
  have h1μ : 0 < 1 - μ q₀ := sub_pos.mpr (hμ q₀).2
  have hν0 : 0 < ν q₀ := (hν q₀).1
  have hμ0 : 0 < μ q₀ := (hμ q₀).1
  have hL :
      ∑ ω : onFalse.Transcript,
          (node q₀ onFalse onTrue).prob ν (Sum.inl ω) *
            Real.log ((node q₀ onFalse onTrue).prob ν (Sum.inl ω) /
              (node q₀ onFalse onTrue).prob μ (Sum.inl ω)) =
        (1 - ν q₀) * Real.log ((1 - ν q₀) / (1 - μ q₀)) +
          (1 - ν q₀) * ∑ ω : onFalse.Transcript,
            onFalse.prob ν ω * Real.log (onFalse.prob ν ω / onFalse.prob μ ω) := by
    have hterm : ∀ ω : onFalse.Transcript,
        (node q₀ onFalse onTrue).prob ν (Sum.inl ω) *
            Real.log ((node q₀ onFalse onTrue).prob ν (Sum.inl ω) /
              (node q₀ onFalse onTrue).prob μ (Sum.inl ω)) =
          (1 - ν q₀) * Real.log ((1 - ν q₀) / (1 - μ q₀)) * onFalse.prob ν ω +
            (1 - ν q₀) * (onFalse.prob ν ω * Real.log (onFalse.prob ν ω / onFalse.prob μ ω)) := by
      intro ω; simp only [prob]
      have hpν : 0 < onFalse.prob ν ω := onFalse.prob_pos hν ω
      have hpμ : 0 < onFalse.prob μ ω := onFalse.prob_pos hμ ω
      rw [mul_div_mul_comm, Real.log_mul (div_pos h1ν h1μ).ne' (div_pos hpν hpμ).ne']; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, sum_prob_eq_one, mul_one]
  have hR :
      ∑ ω : onTrue.Transcript,
          (node q₀ onFalse onTrue).prob ν (Sum.inr ω) *
            Real.log ((node q₀ onFalse onTrue).prob ν (Sum.inr ω) /
              (node q₀ onFalse onTrue).prob μ (Sum.inr ω)) =
        ν q₀ * Real.log (ν q₀ / μ q₀) +
          ν q₀ * ∑ ω : onTrue.Transcript,
            onTrue.prob ν ω * Real.log (onTrue.prob ν ω / onTrue.prob μ ω) := by
    have hterm : ∀ ω : onTrue.Transcript,
        (node q₀ onFalse onTrue).prob ν (Sum.inr ω) *
            Real.log ((node q₀ onFalse onTrue).prob ν (Sum.inr ω) /
              (node q₀ onFalse onTrue).prob μ (Sum.inr ω)) =
          ν q₀ * Real.log (ν q₀ / μ q₀) * onTrue.prob ν ω +
            ν q₀ * (onTrue.prob ν ω * Real.log (onTrue.prob ν ω / onTrue.prob μ ω)) := by
      intro ω; simp only [prob]
      have hpν : 0 < onTrue.prob ν ω := onTrue.prob_pos hν ω
      have hpμ : 0 < onTrue.prob μ ω := onTrue.prob_pos hμ ω
      rw [mul_div_mul_comm, Real.log_mul (div_pos hν0 hμ0).ne' (div_pos hpν hpμ).ne']; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, sum_prob_eq_one, mul_one]
  rw [hL, hR, InformationTheory.binaryKLDiv_def]; ring

/-- **Lemma A.3 (Divergence Decomposition, `\label{lem:div}`)**: for any adaptive binary query tree
`T` over a finite query alphabet `Q` and any query environments $\nu, \mu : Q \to (0, 1)$,
$$D_{\mathsf{KL}}(\mathbb{P}_\nu^T \| \mathbb{P}_\mu^T) =
  \sum_{q \in Q} \mathbb{E}_\nu[M_q] \, D_{\mathsf{KL}}(\nu(q) \| \mu(q)).$$ -/
theorem transcriptKL_eq_sum_expectedQueryCount_mul [Fintype Q] [DecidableEq Q]
    (T : QueryTree Q α) {ν μ : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Ioo 0 1) (hμ : ∀ q, μ q ∈ Set.Ioo 0 1) :
    T.transcriptKL ν μ =
      ∑ q : Q, T.expectedQueryCount ν q * InformationTheory.binaryKLDiv (ν q) (μ q) := by
  induction T with
  | leaf out =>
    unfold transcriptKL; rw [sum_transcript_leaf]; simp [prob, expectedQueryCount_leaf]
  | node q₀ onFalse onTrue ihF ihT =>
    rw [transcriptKL_node q₀ onFalse onTrue hν hμ, ihF, ihT]
    simp_rw [expectedQueryCount_node]
    have hsplit :
        ∑ q : Q,
            ((if q₀ = q then (1 : ℝ) else 0) + (1 - ν q₀) * onFalse.expectedQueryCount ν q +
              ν q₀ * onTrue.expectedQueryCount ν q) *
              InformationTheory.binaryKLDiv (ν q) (μ q) =
          (∑ q : Q, (if q₀ = q then (1 : ℝ) else 0) * InformationTheory.binaryKLDiv (ν q) (μ q)) +
            (1 - ν q₀) *
              (∑ q : Q, onFalse.expectedQueryCount ν q *
                InformationTheory.binaryKLDiv (ν q) (μ q)) +
            ν q₀ *
              (∑ q : Q, onTrue.expectedQueryCount ν q *
                InformationTheory.binaryKLDiv (ν q) (μ q)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hsplit]; simp

end QueryTree

/-- **Lemma A.1 (Le Cam's Two-Point Lemma for finite distributions, `\label{lem:lecam}`)**:
if $\theta_0, \theta_1 \in \Theta$ satisfy $\forall \hat{\theta} \in \hat{\Theta},
L(\theta_0, \hat{\theta}) + L(\theta_1, \hat{\theta}) \ge \Delta$ with nonnegative losses under
sample distributions $P_0, P_1 \ge 0$ summing to $1$ on a finite sample space $\Omega$, then for
every estimator $\hat{\theta} : \Omega \to \hat{\Theta}$,
$$\max\left(\mathbb{E}_{P_0}[L(\theta_0, \hat{\theta})],
    \mathbb{E}_{P_1}[L(\theta_1, \hat{\theta})]\right)
  \ge \frac{1}{2}\left(\mathbb{E}_{P_0}[L(\theta_0, \hat{\theta})] +
    \mathbb{E}_{P_1}[L(\theta_1, \hat{\theta})]\right)
  \ge \frac{\Delta}{2}\left(1 - \mathsf{TV}(P_0, P_1)\right).$$ -/
theorem leCam_two_point_pmf {Ω Θ Θ_hat : Type*} [Fintype Ω]
    (L : Θ → Θ_hat → ℝ) (θ₀ θ₁ : Θ) (P₀ P₁ : Ω → ℝ) (est : Ω → Θ_hat) (Δ : ℝ)
    (hP₀_nn : ∀ ω, 0 ≤ P₀ ω) (hP₁_nn : ∀ ω, 0 ≤ P₁ ω)
    (hP₀_sum : ∑ ω : Ω, P₀ ω = 1) (hP₁_sum : ∑ ω : Ω, P₁ ω = 1)
    (hL₀_nn : ∀ ω, 0 ≤ L θ₀ (est ω)) (hL₁_nn : ∀ ω, 0 ≤ L θ₁ (est ω))
    (hsep : ∀ y : Θ_hat, Δ ≤ L θ₀ y + L θ₁ y) :
    (Δ / 2) * (1 - (1 / 2) * ∑ ω : Ω, |P₀ ω - P₁ ω|) ≤
      (1 / 2) * ((∑ ω : Ω, P₀ ω * L θ₀ (est ω)) + (∑ ω : Ω, P₁ ω * L θ₁ (est ω))) ∧
    (1 / 2) * ((∑ ω : Ω, P₀ ω * L θ₀ (est ω)) + (∑ ω : Ω, P₁ ω * L θ₁ (est ω))) ≤
      max (∑ ω : Ω, P₀ ω * L θ₀ (est ω)) (∑ ω : Ω, P₁ ω * L θ₁ (est ω)) := by
  refine ⟨?_, ?_⟩
  · have hmin_eq : ∀ a b : ℝ, min a b = (a + b - |a - b|) / 2 := fun a b ↦ by
      rcases le_total a b with hab | hba
      · rw [min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab)]; ring
      · rw [min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr hba)]; ring
    have hpt : ∀ ω : Ω,
        Δ * ((P₀ ω + P₁ ω - |P₀ ω - P₁ ω|) / 2) ≤
          P₀ ω * L θ₀ (est ω) + P₁ ω * L θ₁ (est ω) := fun ω ↦ by
      rw [← hmin_eq (P₀ ω) (P₁ ω)]
      have hmin_nn : 0 ≤ min (P₀ ω) (P₁ ω) := le_min (hP₀_nn ω) (hP₁_nn ω)
      have h1 : min (P₀ ω) (P₁ ω) * L θ₀ (est ω) ≤ P₀ ω * L θ₀ (est ω) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (hL₀_nn ω)
      have h2 : min (P₀ ω) (P₁ ω) * L θ₁ (est ω) ≤ P₁ ω * L θ₁ (est ω) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (hL₁_nn ω)
      have h3 : Δ * min (P₀ ω) (P₁ ω) ≤ (L θ₀ (est ω) + L θ₁ (est ω)) * min (P₀ ω) (P₁ ω) :=
        mul_le_mul_of_nonneg_right (hsep (est ω)) hmin_nn
      linarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun ω _ ↦ hpt ω
    have hlhs :
        (∑ ω : Ω, Δ * ((P₀ ω + P₁ ω - |P₀ ω - P₁ ω|) / 2)) =
          Δ * (1 - (1 / 2) * ∑ ω : Ω, |P₀ ω - P₁ ω|) := by
      rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        hP₀_sum, hP₁_sum]; ring
    rw [hlhs, Finset.sum_add_distrib] at hsum; linarith
  · linarith [le_max_left (∑ ω : Ω, P₀ ω * L θ₀ (est ω)) (∑ ω : Ω, P₁ ω * L θ₁ (est ω)),
      le_max_right (∑ ω : Ω, P₀ ω * L θ₀ (est ω)) (∑ ω : Ω, P₁ ω * L θ₁ (est ω))]

/-- **Lemma A.2 (Bretagnolle–Huber Inequality for finite distributions, `\label{lem:bh}`)**:
for any two positive probability mass functions $P, Q > 0$ summing to $1$ on a finite sample space
$\Omega$,
$$\mathsf{TV}(P, Q) = \frac{1}{2} \sum_{\omega \in \Omega} |P(\omega) - Q(\omega)|
  \le 1 - \frac{1}{2} \exp\left(-D_{\mathsf{KL}}(P \| Q)\right).$$ -/
theorem bretagnolle_huber_pmf {Ω : Type*} [Fintype Ω] (P Q : Ω → ℝ)
    (hP_pos : ∀ ω, 0 < P ω) (hQ_pos : ∀ ω, 0 < Q ω)
    (hP_sum : ∑ ω : Ω, P ω = 1) (hQ_sum : ∑ ω : Ω, Q ω = 1) :
    (1 / 2) * (∑ ω : Ω, |P ω - Q ω|) ≤
      1 - (1 / 2) * Real.exp (-(∑ ω : Ω, P ω * Real.log (P ω / Q ω))) := by
  set KL : ℝ := ∑ ω : Ω, P ω * Real.log (P ω / Q ω)
  set A : ℝ := ∑ ω : Ω, √(P ω * Q ω)
  set m : ℝ := -(1 / 2) * KL
  have hA_term : ∀ ω : Ω,
      P ω * (Real.exp m * (1 + (-(1 / 2) * Real.log (P ω / Q ω)) - m)) ≤ √(P ω * Q ω) := by
    intro ω
    have hp := hP_pos ω
    have hq := hQ_pos ω
    have hexp_le :
        Real.exp m * (1 + (-(1 / 2) * Real.log (P ω / Q ω)) - m) ≤
          Real.exp (-(1 / 2) * Real.log (P ω / Q ω)) := by
      have h1 := Real.add_one_le_exp (-(1 / 2) * Real.log (P ω / Q ω) - m)
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos m).le
      calc Real.exp m * (1 + (-(1 / 2) * Real.log (P ω / Q ω)) - m)
        _ = Real.exp m * (-(1 / 2) * Real.log (P ω / Q ω) - m + 1) := by ring
        _ ≤ Real.exp m * Real.exp (-(1 / 2) * Real.log (P ω / Q ω) - m) := hmul
        _ = Real.exp (-(1 / 2) * Real.log (P ω / Q ω)) := by rw [← Real.exp_add]; congr 1; ring
    have hsqrt_id : P ω * Real.exp (-(1 / 2) * Real.log (P ω / Q ω)) = √(P ω * Q ω) := by
      have hsq_pos : 0 < √(P ω * Q ω) := Real.sqrt_pos.mpr (mul_pos hp hq)
      have hlog_pq : Real.log (P ω / Q ω) = 2 * Real.log (P ω / √(P ω * Q ω)) := by
        have hsq_div : (P ω / √(P ω * Q ω)) ^ (2 : ℕ) = P ω / Q ω := by
          rw [div_pow, Real.sq_sqrt (mul_pos hp hq).le]; field_simp [hp.ne', hq.ne']
        rw [← hsq_div, Real.log_pow]; ring
      calc P ω * Real.exp (-(1 / 2) * Real.log (P ω / Q ω))
        _ = Real.exp (Real.log (P ω)) * Real.exp (-Real.log (P ω / √(P ω * Q ω))) := by
            rw [Real.exp_log hp, hlog_pq]; congr 2; ring
        _ = Real.exp (Real.log (P ω) - Real.log (P ω / √(P ω * Q ω))) := by
            rw [← Real.exp_add, sub_eq_add_neg]
        _ = Real.exp (Real.log (√(P ω * Q ω))) := by
            congr 1; rw [Real.log_div hp.ne' hsq_pos.ne']; ring
        _ = √(P ω * Q ω) := Real.exp_log hsq_pos
    exact (mul_le_mul_of_nonneg_left hexp_le hp.le).trans_eq hsqrt_id
  have hexp_le_A : Real.exp m ≤ A := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun ω _ ↦ hA_term ω
    have hpt_eq : ∀ ω : Ω,
        P ω * (Real.exp m * (1 + (-(1 / 2) * Real.log (P ω / Q ω)) - m)) =
          Real.exp m * (1 - m) * P ω -
            Real.exp m * (1 / 2) * (P ω * Real.log (P ω / Q ω)) := fun ω ↦ by ring
    simp_rw [hpt_eq, Finset.sum_sub_distrib, ← Finset.mul_sum, hP_sum] at hsum
    have hm_simp : Real.exp m * (1 - m) * 1 - Real.exp m * (1 / 2) * KL = Real.exp m := by
      dsimp only [m]; ring
    linarith
  have hexp_KL_le_Asq : Real.exp (-KL) ≤ A ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.exp_pos m).le hexp_le_A 2
    have hexp_sq : Real.exp m ^ 2 = Real.exp (-KL) := by
      dsimp only [m]; rw [sq, ← Real.exp_add]; congr 1; ring
    rwa [hexp_sq] at hsq
  let u : Ω → ℝ := fun ω ↦ |√(P ω) - √(Q ω)|
  let v : Ω → ℝ := fun ω ↦ √(P ω) + √(Q ω)
  have huv : ∀ ω : Ω, |P ω - Q ω| = u ω * v ω := fun ω ↦ by
    have hp := (hP_pos ω).le
    have hq := (hQ_pos ω).le
    have hv_pos : 0 ≤ v ω := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    calc |P ω - Q ω|
      _ = |(√(P ω)) ^ 2 - (√(Q ω)) ^ 2| := by rw [Real.sq_sqrt hp, Real.sq_sqrt hq]
      _ = |(√(P ω) - √(Q ω)) * (√(P ω) + √(Q ω))| := by congr 1; ring
      _ = |√(P ω) - √(Q ω)| * |√(P ω) + √(Q ω)| := abs_mul _ _
      _ = u ω * v ω := by rw [abs_of_nonneg hv_pos]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Ω) u v
  have hu2 : (∑ ω : Ω, u ω ^ 2) = 2 - 2 * A := by
    have hterm : ∀ ω : Ω, u ω ^ 2 = P ω + Q ω - 2 * √(P ω * Q ω) := fun ω ↦ by
      have hp := (hP_pos ω).le
      have hq := (hQ_pos ω).le
      dsimp only [u]
      rw [sq_abs, sub_sq, Real.sq_sqrt hp, Real.sq_sqrt hq, mul_assoc 2, ← Real.sqrt_mul hp]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hP_sum, hQ_sum]; ring
  have hv2 : (∑ ω : Ω, v ω ^ 2) = 2 + 2 * A := by
    have hterm : ∀ ω : Ω, v ω ^ 2 = P ω + Q ω + 2 * √(P ω * Q ω) := fun ω ↦ by
      have hp := (hP_pos ω).le
      have hq := (hQ_pos ω).le
      dsimp only [v]
      rw [add_sq, Real.sq_sqrt hp, Real.sq_sqrt hq, mul_assoc 2, ← Real.sqrt_mul hp]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hP_sum, hQ_sum]; ring
  have hA_le1 : A ≤ 1 := by
    have hnn : 0 ≤ ∑ ω : Ω, u ω ^ 2 := Finset.sum_nonneg fun ω _ ↦ sq_nonneg _
    linarith
  have htv_sq : ((1 / 2) * ∑ ω : Ω, |P ω - Q ω|) ^ 2 ≤ (1 - (1 / 2) * Real.exp (-KL)) ^ 2 := by
    simp_rw [← huv] at hcs
    rw [hu2, hv2] at hcs
    calc ((1 / 2) * ∑ ω : Ω, |P ω - Q ω|) ^ 2
      _ = (1 / 4) * (∑ ω : Ω, |P ω - Q ω|) ^ 2 := by ring
      _ ≤ (1 / 4) * ((2 - 2 * A) * (2 + 2 * A)) := by linarith
      _ = 1 - A ^ 2 := by ring
      _ ≤ 1 - Real.exp (-KL) := by linarith
      _ ≤ 1 - Real.exp (-KL) + (1 / 4) * Real.exp (-KL) ^ 2 := by
          linarith [sq_nonneg (Real.exp (-KL))]
      _ = (1 - (1 / 2) * Real.exp (-KL)) ^ 2 := by ring
  have hrhs_nn : 0 ≤ 1 - (1 / 2) * Real.exp (-KL) := by
    have hexp_le1 : Real.exp (-KL) ≤ 1 := by
      nlinarith [hexp_KL_le_Asq, hA_le1, (Real.exp_pos m).le, hexp_le_A]
    linarith
  exact le_of_sq_le_sq htv_sq hrhs_nn

namespace QueryTree

variable {Q α : Type*}

/-- **Lemma A.1 (Le Cam's Two-Point Lemma for `QueryTree`, `\label{lem:lecam}`)**:
for any adaptive binary query tree `T : QueryTree Q α`, parameters $\theta_0, \theta_1 \in \Theta$
with query environments $\nu_0, \nu_1 : Q \to [0, 1]$, and loss
$L : \Theta \to \alpha \to \mathbb{R}$ satisfying $L(\theta_0, y) \ge 0$, $L(\theta_1, y) \ge 0$,
and $L(\theta_0, y) + L(\theta_1, y) \ge \Delta$ for all $y \in \alpha$,
$$\max\left(T.\mathrm{lossExpectation}\ \nu_0\ (L\ \theta_0),
    T.\mathrm{lossExpectation}\ \nu_1\ (L\ \theta_1)\right)
  \ge \frac{\Delta}{2}\left(1 - T.\mathrm{transcriptTV}\ \nu_0\ \nu_1\right).$$ -/
theorem leCam_two_point (T : QueryTree Q α) {Θ : Type*} (L : Θ → α → ℝ)
    (θ₀ θ₁ : Θ) {ν₀ ν₁ : Q → ℝ} (Δ : ℝ)
    (hν₀ : ∀ q, ν₀ q ∈ Set.Icc 0 1) (hν₁ : ∀ q, ν₁ q ∈ Set.Icc 0 1)
    (hL₀ : ∀ y, 0 ≤ L θ₀ y) (hL₁ : ∀ y, 0 ≤ L θ₁ y)
    (hsep : ∀ y, Δ ≤ L θ₀ y + L θ₁ y) :
    (Δ / 2) * (1 - T.transcriptTV ν₀ ν₁) ≤
      (1 / 2) * (T.lossExpectation ν₀ (L θ₀) + T.lossExpectation ν₁ (L θ₁)) ∧
    (1 / 2) * (T.lossExpectation ν₀ (L θ₀) + T.lossExpectation ν₁ (L θ₁)) ≤
      max (T.lossExpectation ν₀ (L θ₀)) (T.lossExpectation ν₁ (L θ₁)) :=
  leCam_two_point_pmf L θ₀ θ₁ (T.prob ν₀) (T.prob ν₁) T.output Δ
    (T.prob_nonneg hν₀) (T.prob_nonneg hν₁) (T.sum_prob_eq_one ν₀) (T.sum_prob_eq_one ν₁)
    (fun ω ↦ hL₀ (T.output ω)) (fun ω ↦ hL₁ (T.output ω)) hsep

/-- Specialization of Le Cam's two-point lemma (`\label{lem:lecam}`) to $0$-$1$ estimation error
probability (`QueryTree.errorProb`) when two instances have distinct target values
$y_0 \neq y_1$. -/
theorem leCam_two_point_errorProb [DecidableEq α] (T : QueryTree Q α)
    {ν₀ ν₁ : Q → ℝ} {y₀ y₁ : α}
    (hν₀ : ∀ q, ν₀ q ∈ Set.Icc 0 1) (hν₁ : ∀ q, ν₁ q ∈ Set.Icc 0 1) (hne : y₀ ≠ y₁) :
    (1 / 2) * (1 - T.transcriptTV ν₀ ν₁) ≤
      (1 / 2) * (T.errorProb ν₀ y₀ + T.errorProb ν₁ y₁) ∧
    (1 / 2) * (T.errorProb ν₀ y₀ + T.errorProb ν₁ y₁) ≤
      max (T.errorProb ν₀ y₀) (T.errorProb ν₁ y₁) := by
  rw [T.errorProb_eq_lossExpectation ν₀ y₀, T.errorProb_eq_lossExpectation ν₁ y₁]
  let L : Bool → α → ℝ := fun b y ↦ if y ≠ (if b then y₁ else y₀) then 1 else 0
  have hsep : ∀ y : α, (1 : ℝ) ≤ L false y + L true y := fun y ↦ by
    dsimp only [L]
    by_cases hy0 : y = y₀
    · subst hy0; simp [hne]
    · simp [hy0]; split_ifs <;> norm_num
  have h := T.leCam_two_point L false true 1 hν₀ hν₁
    (fun y ↦ by dsimp only [L]; split_ifs <;> norm_num)
    (fun y ↦ by dsimp only [L]; split_ifs <;> norm_num) hsep
  simpa [L] using h

/-- **Lemma A.2 (Bretagnolle–Huber Inequality for `QueryTree`, `\label{lem:bh}`)**:
for any adaptive binary query tree `T : QueryTree Q α` and query environments
$\nu, \mu : Q \to (0, 1)$,
$$T.\mathrm{transcriptTV}\ \nu\ \mu \le
  1 - \frac{1}{2} \exp\left(-T.\mathrm{transcriptKL}\ \nu\ \mu\right).$$ -/
theorem transcriptTV_le_one_sub_half_exp_neg_transcriptKL (T : QueryTree Q α)
    {ν μ : Q → ℝ} (hν : ∀ q, ν q ∈ Set.Ioo 0 1) (hμ : ∀ q, μ q ∈ Set.Ioo 0 1) :
    T.transcriptTV ν μ ≤ 1 - (1 / 2) * Real.exp (-T.transcriptKL ν μ) :=
  bretagnolle_huber_pmf (T.prob ν) (T.prob μ)
    (T.prob_pos hν) (T.prob_pos hμ) (T.sum_prob_eq_one ν) (T.sum_prob_eq_one μ)

/-- Combined Le Cam + Bretagnolle–Huber two-point error lower bound for `QueryTree`. -/
theorem leCam_bretagnolle_huber_errorProb [DecidableEq α] (T : QueryTree Q α)
    {ν₀ ν₁ : Q → ℝ} {y₀ y₁ : α}
    (hν₀ : ∀ q, ν₀ q ∈ Set.Ioo 0 1) (hν₁ : ∀ q, ν₁ q ∈ Set.Ioo 0 1) (hne : y₀ ≠ y₁) :
    (1 / 4) * Real.exp (-T.transcriptKL ν₀ ν₁) ≤
      (1 / 2) * (T.errorProb ν₀ y₀ + T.errorProb ν₁ y₁) ∧
    (1 / 2) * (T.errorProb ν₀ y₀ + T.errorProb ν₁ y₁) ≤
      max (T.errorProb ν₀ y₀) (T.errorProb ν₁ y₁) := by
  have hν₀_icc : ∀ q, ν₀ q ∈ Set.Icc 0 1 := fun q ↦ ⟨(hν₀ q).1.le, (hν₀ q).2.le⟩
  have hν₁_icc : ∀ q, ν₁ q ∈ Set.Icc 0 1 := fun q ↦ ⟨(hν₁ q).1.le, (hν₁ q).2.le⟩
  have hlecam := T.leCam_two_point_errorProb hν₀_icc hν₁_icc hne
  have hbh := T.transcriptTV_le_one_sub_half_exp_neg_transcriptKL hν₀ hν₁
  exact ⟨by linarith [hlecam.1], hlecam.2⟩

/-- If two query environments $\nu, \mu : Q \to \mathbb{R}$ agree on all queries $q' \neq q$, then
on any transcript $\omega$ of `T : QueryTree Q α` that queries $q$ zero times
(`T.queryCount q ω = 0`), the transcript probabilities under $\nu$ and $\mu$ are identical. -/
theorem prob_eq_of_queryCount_eq_zero [DecidableEq Q]
    (T : QueryTree Q α) {ν μ : Q → ℝ} {q : Q}
    (h_other : ∀ q' : Q, q' ≠ q → ν q' = μ q') {ω : T.Transcript}
    (hzero : T.queryCount q ω = 0) :
    T.prob ν ω = T.prob μ ω := by
  induction T with
  | leaf _ => rfl
  | node q₀ onFalse onTrue ihF ihT =>
    rcases ω with ωF | ωT
    · simp only [queryCount, Nat.add_eq_zero_iff, ite_eq_right_iff, one_ne_zero,
        imp_false] at hzero
      simp only [prob, h_other q₀ hzero.1, ihF hzero.2]
    · simp only [queryCount, Nat.add_eq_zero_iff, ite_eq_right_iff, one_ne_zero,
        imp_false] at hzero
      simp only [prob, h_other q₀ hzero.1, ihT hzero.2]

private lemma transcriptTV_le_one (T : QueryTree Q α)
    {ν μ : Q → ℝ} (hν : ∀ q, ν q ∈ Set.Icc 0 1) (hμ : ∀ q, μ q ∈ Set.Icc 0 1) :
    T.transcriptTV ν μ ≤ 1 := by
  unfold transcriptTV
  have hpt : ∀ ω : T.Transcript, |T.prob ν ω - T.prob μ ω| ≤ T.prob ν ω + T.prob μ ω := fun ω ↦ by
    have h1 := T.prob_nonneg hν ω
    have h2 := T.prob_nonneg hμ ω
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg h1, abs_of_nonneg h2])
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun ω _ ↦ hpt ω
  rw [Finset.sum_add_distrib, T.sum_prob_eq_one ν, T.sum_prob_eq_one μ] at hsum
  linarith

/-- If two query environments $\nu, \mu : Q \to [0, 1]$ agree on all queries $q' \neq q$, then the
total variation distance between their transcript distributions is bounded above by the expected
number of times $q$ is queried under $\nu$:
$$\mathsf{TV}(\mathbb{P}_\nu^T, \mathbb{P}_\mu^T) \le \mathbb{E}_\nu^T[M_q].$$ -/
theorem transcriptTV_le_expectedQueryCount [DecidableEq Q]
    (T : QueryTree Q α) {ν μ : Q → ℝ} {q : Q}
    (hν : ∀ q', ν q' ∈ Set.Icc 0 1) (hμ : ∀ q', μ q' ∈ Set.Icc 0 1)
    (h_other : ∀ q' : Q, q' ≠ q → ν q' = μ q') :
    T.transcriptTV ν μ ≤ T.expectedQueryCount ν q := by
  induction T with
  | leaf out =>
    unfold transcriptTV
    rw [QueryTree.sum_transcript_leaf]; simp [prob, expectedQueryCount_leaf]
  | node q₀ onFalse onTrue ihF ihT =>
    rw [expectedQueryCount_node]
    by_cases hq : q₀ = q
    · subst hq
      simp only [↓reduceIte]
      have htv1 := (node q₀ onFalse onTrue).transcriptTV_le_one hν hμ
      have hF_nn : 0 ≤ (1 - ν q₀) * onFalse.expectedQueryCount ν q₀ :=
        mul_nonneg (sub_nonneg.mpr (hν q₀).2) (onFalse.expectedQueryCount_nonneg hν q₀)
      have hT_nn : 0 ≤ ν q₀ * onTrue.expectedQueryCount ν q₀ :=
        mul_nonneg (hν q₀).1 (onTrue.expectedQueryCount_nonneg hν q₀)
      linarith
    · simp only [hq, ↓reduceIte, zero_add]
      have hq₀_eq : ν q₀ = μ q₀ := h_other q₀ hq
      have h1_nn : 0 ≤ 1 - ν q₀ := sub_nonneg.mpr (hν q₀).2
      have h0_nn : 0 ≤ ν q₀ := (hν q₀).1
      have htv_eq :
          (node q₀ onFalse onTrue).transcriptTV ν μ =
            (1 - ν q₀) * onFalse.transcriptTV ν μ + ν q₀ * onTrue.transcriptTV ν μ := by
        unfold transcriptTV
        rw [QueryTree.sum_transcript_node]
        have hL :
            ∑ ω : onFalse.Transcript,
                |(node q₀ onFalse onTrue).prob ν (Sum.inl ω) -
                  (node q₀ onFalse onTrue).prob μ (Sum.inl ω)| =
              (1 - ν q₀) * ∑ ω : onFalse.Transcript,
                |onFalse.prob ν ω - onFalse.prob μ ω| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          simp only [prob, ← hq₀_eq, ← mul_sub, abs_mul, abs_of_nonneg h1_nn]
        have hR :
            ∑ ω : onTrue.Transcript,
                |(node q₀ onFalse onTrue).prob ν (Sum.inr ω) -
                  (node q₀ onFalse onTrue).prob μ (Sum.inr ω)| =
              ν q₀ * ∑ ω : onTrue.Transcript,
                |onTrue.prob ν ω - onTrue.prob μ ω| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          simp only [prob, ← hq₀_eq, ← mul_sub, abs_mul, abs_of_nonneg h0_nn]
        rw [hL, hR]; ring
      rw [htv_eq]
      exact add_le_add (mul_le_mul_of_nonneg_left ihF h1_nn)
        (mul_le_mul_of_nonneg_left ihT h0_nn)

end QueryTree

/-- Measure-theoretic Bretagnolle–Huber inequality (`\label{lem:bh}`), connecting total variation
distance `MeasureTheory.tvDist μ ν` to `InformationTheory.klDiv μ ν` for general probability
measures. -/
theorem bretagnolle_huber_measure {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfin : InformationTheory.klDiv μ ν ≠ ∞) :
    tvDist μ ν / 2 ≤
      1 - (1 / 2) * Real.exp (-(InformationTheory.klDiv μ ν).toReal) := by
  set z : ℝ := Real.exp (-(InformationTheory.klDiv μ ν).toReal)
  have hz_le : z ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)
  have hsq : (tvDist μ ν / 2) ^ 2 ≤ (1 - (1 / 2) * z) ^ 2 := by
    have hbh := InformationTheory.tvDist_sq_le_four_mul_one_sub_exp_neg_toReal_klDiv hfin
    calc (tvDist μ ν / 2) ^ 2
      _ = tvDist μ ν ^ 2 / 4 := by ring
      _ ≤ 1 - z := by linarith
      _ ≤ 1 - z + (1 / 4) * z ^ 2 := by linarith [sq_nonneg z]
      _ = (1 - (1 / 2) * z) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (by linarith)

/-- **Poissonian lower bound on `InformationTheory.binaryKLDiv`**: for all $p \in [0, 1]$ and
$q \in (0, 1)$,
$$p \log\left(\frac{p}{q}\right) + (q - p) \le D_{\mathsf{KL}}(p \| q).$$ -/
theorem binaryKLDiv_ge_mul_log_div_add_sub {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    p * Real.log (p / q) + (q - p) ≤ InformationTheory.binaryKLDiv p q := by
  rcases hp0.eq_or_lt with rfl | _
  · rw [InformationTheory.binaryKLDiv_zero_left]
    have hlog := Real.log_le_sub_one_of_pos (sub_pos.mpr hq1)
    simp only [zero_div, Real.log_zero, mul_zero, zero_add, sub_zero]
    linarith
  · rcases hp1.eq_or_lt with rfl | hp_lt1
    · rw [InformationTheory.binaryKLDiv_one_left, one_mul, one_div, Real.log_inv]
      linarith
    · rw [InformationTheory.binaryKLDiv_eq_add_mul_klFun p ⟨hq0, hq1⟩]
      have hq_kl : q * InformationTheory.klFun (p / q) = p * Real.log (p / q) + (q - p) := by
        rw [InformationTheory.klFun_apply, mul_sub, mul_add, mul_one, ← mul_assoc,
          mul_div_cancel₀ p hq0.ne']
        ring
      have hrem : 0 ≤ (1 - q) * InformationTheory.klFun ((1 - p) / (1 - q)) :=
        mul_nonneg (sub_pos.mpr hq1).le
          (InformationTheory.klFun_nonneg
            (div_nonneg (sub_nonneg.mpr hp_lt1.le) (sub_pos.mpr hq1).le))
      linarith

private lemma binomial_real_ge_le_exp_mul_pow (n : ℕ) (p : unitInterval) (c t : ℝ) (ht : 0 ≤ t) :
    Bin(n, p).real {k : ℕ | c ≤ (k : ℝ)} ≤
      Real.exp (-t * c) * (1 + (p : ℝ) * (Real.exp t - 1)) ^ n := by
  let S : Set ℕ := {k : ℕ | c ≤ (k : ℝ)}
  rw [show Bin(n, p).real S = ∫ k : ℕ, S.indicator (fun _ ↦ (1 : ℝ)) k ∂Bin(n, p) from
    (MeasureTheory.integral_indicator_one (MeasurableSet.of_discrete)).symm]
  rw [ProbabilityTheory.integral_binomial]
  simp only [smul_eq_mul]
  have hpt : ∀ k ∈ Finset.Iic n,
      ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) *
          S.indicator (fun _ ↦ (1 : ℝ)) k ≤
        Real.exp (-t * c) *
          (((p : ℝ) * Real.exp t) ^ k * (1 - (p : ℝ)) ^ (n - k) * (n.choose k : ℝ)) := by
    intro k _
    have hw : 0 ≤ (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) :=
      ProbabilityTheory.binomial_nonneg
    have hind : S.indicator (fun _ ↦ (1 : ℝ)) k ≤ Real.exp (-t * c) * (Real.exp t) ^ k := by
      have hexp_eq : Real.exp (-t * c) * (Real.exp t) ^ k = Real.exp (t * ((k : ℝ) - c)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; ring
      rw [hexp_eq]
      by_cases hk : k ∈ S
      · simp only [Set.indicator_of_mem hk]
        exact Real.one_le_exp (mul_nonneg ht (sub_nonneg.mpr hk))
      · simp only [Set.indicator_of_notMem hk]
        exact (Real.exp_pos _).le
    calc ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) *
          S.indicator (fun _ ↦ (1 : ℝ)) k
      _ ≤ ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) *
            (Real.exp (-t * c) * (Real.exp t) ^ k) := mul_le_mul_of_nonneg_left hind hw
      _ = Real.exp (-t * c) *
            (((p : ℝ) * Real.exp t) ^ k * (1 - (p : ℝ)) ^ (n - k) * (n.choose k : ℝ)) := by
          rw [mul_pow]; ring
  calc ∑ k ∈ Finset.Iic n,
        ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) *
          S.indicator (fun _ ↦ (1 : ℝ)) k
    _ ≤ ∑ k ∈ Finset.Iic n,
          Real.exp (-t * c) *
            (((p : ℝ) * Real.exp t) ^ k * (1 - (p : ℝ)) ^ (n - k) * (n.choose k : ℝ)) :=
        Finset.sum_le_sum hpt
    _ = Real.exp (-t * c) *
          ∑ k ∈ Finset.range (n + 1),
            ((p : ℝ) * Real.exp t) ^ k * (1 - (p : ℝ)) ^ (n - k) * (n.choose k : ℝ) := by
        rw [← Finset.mul_sum, Nat.range_succ_eq_Iic]
    _ = Real.exp (-t * c) * (1 + (p : ℝ) * (Real.exp t - 1)) ^ n := by
        rw [← add_pow ((p : ℝ) * Real.exp t) (1 - (p : ℝ)) n]
        congr 2; ring

private lemma two_mul_div_add_le_log_one_add {x : ℝ} (hx : 0 ≤ x) :
    2 * x / (2 + x) ≤ Real.log (1 + x) := by
  let h : ℝ → ℝ := fun y ↦ Real.log (1 + y) - 2 * y / (2 + y)
  have hcont : ContinuousOn h (Set.Ici 0) := fun y hy ↦ by
    have hy0 : (0 : ℝ) ≤ y := hy
    have h1y : (1 + y : ℝ) ≠ 0 := by linarith
    have h2y : (2 + y : ℝ) ≠ 0 := by linarith
    exact (((continuousAt_const.add continuousAt_id).log h1y).sub
      ((continuousAt_const.mul continuousAt_id).div
        (continuousAt_const.add continuousAt_id) h2y)).continuousWithinAt
  have hderiv : ∀ y : ℝ, 0 < y →
      HasDerivAt h (y ^ 2 / ((1 + y) * (2 + y) ^ 2)) y := by
    intro y hy
    have h1y : 0 < 1 + y := by linarith
    have h2y : 0 < 2 + y := by linarith
    have hd1 : HasDerivAt (fun z : ℝ ↦ Real.log (1 + z)) (1 / (1 + y)) y := by
      have h1 := ((hasDerivAt_id y).const_add 1).log h1y.ne'
      simpa [one_div] using h1
    have hd2 : HasDerivAt (fun z : ℝ ↦ 2 * z / (2 + z)) (4 / (2 + y) ^ 2) y := by
      have hnum : HasDerivAt (fun z : ℝ ↦ 2 * z) 2 y := by
        simpa using (hasDerivAt_id y).const_mul 2
      have hden : HasDerivAt (fun z : ℝ ↦ 2 + z) 1 y := (hasDerivAt_id y).const_add 2
      have hq := hnum.div hden h2y.ne'
      have hval : (2 * (2 + y) - 2 * y * 1) / (2 + y) ^ 2 = 4 / (2 + y) ^ 2 := by ring
      rwa [hval] at hq
    have hsub := hd1.sub hd2
    have hval : 1 / (1 + y) - 4 / (2 + y) ^ 2 = y ^ 2 / ((1 + y) * (2 + y) ^ 2) := by
      field_simp [h1y.ne', h2y.ne']
      ring
    rwa [hval] at hsub
  have hmono : MonotoneOn h (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont ?_ ?_
    · intro y hy
      rw [interior_Ici] at hy
      exact (hderiv y hy).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have hy_pos : 0 < y := hy
      rw [(hderiv y hy_pos).deriv]
      positivity
  have h0 : h 0 = 0 := by simp [h]
  have hge := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  rw [h0] at hge
  dsimp only [h] at hge
  linarith

private lemma sq_div_three_le_bennett_one_add {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    δ ^ 2 / 3 ≤ (1 + δ) * Real.log (1 + δ) - δ := by
  let f : ℝ → ℝ := fun y ↦ (1 + y) * Real.log (1 + y) - y - y ^ 2 / 3
  have hcont : ContinuousOn f (Set.Icc 0 1) := fun y hy ↦ by
    have h1y : (1 + y : ℝ) ≠ 0 := by linarith [hy.1]
    exact ((((continuousAt_const.add continuousAt_id).mul
      ((continuousAt_const.add continuousAt_id).log h1y)).sub continuousAt_id).sub
        ((continuousAt_id.pow 2).div_const 3)).continuousWithinAt
  have hderiv : ∀ y ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (Real.log (1 + y) - 2 * y / 3) y := by
    intro y hy
    have h1y : 0 < 1 + y := by linarith [hy.1]
    have hd1 : HasDerivAt (fun z : ℝ ↦ 1 + z) 1 y := (hasDerivAt_id y).const_add 1
    have hdlog : HasDerivAt (fun z : ℝ ↦ Real.log (1 + z)) (1 / (1 + y)) y := by
      simpa [one_div] using hd1.log h1y.ne'
    have hdmul : HasDerivAt (fun z : ℝ ↦ (1 + z) * Real.log (1 + z)) (Real.log (1 + y) + 1) y := by
      have hm := hd1.mul hdlog
      have hval : 1 * Real.log (1 + y) + (1 + y) * (1 / (1 + y)) = Real.log (1 + y) + 1 := by
        field_simp [h1y.ne']
      rwa [hval] at hm
    have hdsq : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 3) (2 * y / 3) y := by
      have hs := ((hasDerivAt_id y).pow 2).div_const 3
      simpa [mul_comm] using hs
    have hall := (hdmul.sub (hasDerivAt_id y)).sub hdsq
    have hval : Real.log (1 + y) + 1 - 1 - 2 * y / 3 = Real.log (1 + y) - 2 * y / 3 := by ring
    rwa [hval] at hall
  have hmono : MonotoneOn f (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont ?_ ?_
    · rw [interior_Icc]
      intro y hy
      exact (hderiv y hy).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro y hy
      rw [(hderiv y hy).deriv]
      have hlog := two_mul_div_add_le_log_one_add hy.1.le
      have hdiv : 2 * y / 3 ≤ 2 * y / (2 + y) :=
        div_le_div_of_nonneg_left (by linarith [hy.1]) (by linarith [hy.1]) (by linarith [hy.2])
      linarith
  have h0 : f 0 = 0 := by simp [f]
  have hge := hmono ⟨le_rfl, zero_le_one⟩ ⟨hδ0, hδ1⟩ hδ0
  rw [h0] at hge
  dsimp only [f] at hge
  linarith

/-- **Lemma A.4, Clause 1 (Multiplicative Chernoff Bound for $\mathrm{Binom}(n, p)$,
`\label{lemma:chernoff}`)**: for $Z \sim \mathrm{Binom}(n, p)$ and $\delta \in [0, 1]$,
$$\mathbb{P}\left(Z \ge (1 + \delta) n p\right) \le \exp\left(-\frac{\delta^2 n p}{3}\right).$$ -/
theorem chernoff_binom_multiplicative (n : ℕ) (p : unitInterval) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Bin(n, p).real {k : ℕ | (1 + δ) * ((n : ℝ) * (p : ℝ)) ≤ (k : ℝ)} ≤
      Real.exp (-(δ ^ 2 * (n : ℝ) * (p : ℝ) / 3)) := by
  set t : ℝ := Real.log (1 + δ)
  have ht_nn : 0 ≤ t := Real.log_nonneg (by linarith)
  have h1d_pos : 0 < 1 + δ := by linarith
  have hexp_t : Real.exp t = 1 + δ := Real.exp_log h1d_pos
  have hmarkov := binomial_real_ge_le_exp_mul_pow n p ((1 + δ) * ((n : ℝ) * (p : ℝ))) t ht_nn
  have hbase_le : 1 + (p : ℝ) * (Real.exp t - 1) ≤ Real.exp ((p : ℝ) * δ) := by
    rw [hexp_t]
    linarith [Real.add_one_le_exp ((p : ℝ) * δ)]
  have hbase_nn : 0 ≤ 1 + (p : ℝ) * (Real.exp t - 1) := by
    rw [hexp_t]
    have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
    nlinarith
  have hpow_le : (1 + (p : ℝ) * (Real.exp t - 1)) ^ n ≤ Real.exp ((n : ℝ) * (p : ℝ) * δ) := by
    calc (1 + (p : ℝ) * (Real.exp t - 1)) ^ n
      _ ≤ (Real.exp ((p : ℝ) * δ)) ^ n := pow_le_pow_left₀ hbase_nn hbase_le n
      _ = Real.exp ((n : ℝ) * (p : ℝ) * δ) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have hrhs_le :
      Real.exp (-t * ((1 + δ) * ((n : ℝ) * (p : ℝ)))) * (1 + (p : ℝ) * (Real.exp t - 1)) ^ n ≤
        Real.exp (-(δ ^ 2 * (n : ℝ) * (p : ℝ) / 3)) := by
    calc Real.exp (-t * ((1 + δ) * ((n : ℝ) * (p : ℝ)))) * (1 + (p : ℝ) * (Real.exp t - 1)) ^ n
      _ ≤ Real.exp (-t * ((1 + δ) * ((n : ℝ) * (p : ℝ)))) * Real.exp ((n : ℝ) * (p : ℝ) * δ) :=
          mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le
      _ = Real.exp (-((n : ℝ) * (p : ℝ)) * ((1 + δ) * Real.log (1 + δ) - δ)) := by
          rw [← Real.exp_add]; congr 1; dsimp only [t]; ring
      _ ≤ Real.exp (-(δ ^ 2 * (n : ℝ) * (p : ℝ) / 3)) := by
          refine Real.exp_le_exp.mpr ?_
          have hnp : 0 ≤ (n : ℝ) * (p : ℝ) := mul_nonneg (Nat.cast_nonneg n) (unitInterval.nonneg p)
          have hmul := mul_le_mul_of_nonneg_left (sq_div_three_le_bennett_one_add hδ0 hδ1) hnp
          linarith
  exact hmarkov.trans hrhs_le

/-- **General threshold binary-KL Chernoff bound for $\mathrm{Binom}(n, p)$**: for
$p \in (0, 1)$ and $q \in [p, 1]$,
$$\mathbb{P}\left(\mathrm{Binom}(n, p) \ge n q\right) \le
  \exp\left(-n D_{\mathsf{KL}}(q \| p)\right).$$ -/
theorem chernoff_binom_kl_threshold (n : ℕ) (p : unitInterval) {q : ℝ}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hpq : (p : ℝ) ≤ q) (hq1 : q ≤ 1) :
    Bin(n, p).real {k : ℕ | (n : ℝ) * q ≤ (k : ℝ)} ≤
      Real.exp (-(n : ℝ) * InformationTheory.binaryKLDiv q (p : ℝ)) := by
  rcases hpq.eq_or_lt with rfl | hpq_lt
  · rw [InformationTheory.binaryKLDiv_self, mul_zero, Real.exp_zero]
    exact measureReal_le_one
  · rcases hq1.eq_or_lt with rfl | hq_lt1
    · rw [InformationTheory.binaryKLDiv_one_left]
      have hexp : Real.exp (-(n : ℝ) * -Real.log (p : ℝ)) = (p : ℝ) ^ n := by
        conv_rhs => rw [← Real.exp_log hp0]
        rw [← Real.exp_nat_mul]
        congr 1; ring
      rw [hexp]
      let S : Set ℕ := {k : ℕ | (n : ℝ) * 1 ≤ (k : ℝ)}
      change Bin(n, p).real S ≤ (p : ℝ) ^ n
      rw [show Bin(n, p).real S = ∫ k : ℕ, S.indicator (fun _ ↦ (1 : ℝ)) k ∂Bin(n, p) from
        (MeasureTheory.integral_indicator_one (MeasurableSet.of_discrete)).symm]
      rw [ProbabilityTheory.integral_binomial]
      simp only [smul_eq_mul]
      have hsum_single :
          ∑ k ∈ Finset.Iic n,
              ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) *
                S.indicator (fun _ ↦ (1 : ℝ)) k =
            ((n.choose n : ℝ) * (p : ℝ) ^ n * (1 - (p : ℝ)) ^ (n - n)) *
              S.indicator (fun _ ↦ (1 : ℝ)) n := by
        refine Finset.sum_eq_single n (fun k hk hkne ↦ ?_) (fun hn_mem ↦ ?_)
        · have hk_lt : k < n := lt_of_le_of_ne (Finset.mem_Iic.mp hk) hkne
          have hnot : k ∉ S := by
            simp only [S, Set.mem_ofPred_eq, mul_one, not_le]
            exact_mod_cast hk_lt
          simp [hnot]
        · exact absurd (Finset.mem_Iic.mpr le_rfl) hn_mem
      rw [hsum_single]
      have hn_mem : n ∈ S := by simp [S]
      simp [hn_mem]
    · have hq_pos : 0 < q := hp0.trans hpq_lt
      have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
      have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
      have hratio_gt1 : 1 < (q * (1 - (p : ℝ))) / ((p : ℝ) * (1 - q)) := by
        rw [one_lt_div (mul_pos hp0 h1q_pos)]
        nlinarith
      set t : ℝ := Real.log ((q * (1 - (p : ℝ))) / ((p : ℝ) * (1 - q)))
      have ht_nn : 0 ≤ t := (Real.log_pos hratio_gt1).le
      have hexp_t : Real.exp t = (q * (1 - (p : ℝ))) / ((p : ℝ) * (1 - q)) :=
        Real.exp_log (zero_lt_one.trans hratio_gt1)
      have hbase_eq : 1 + (p : ℝ) * (Real.exp t - 1) = (1 - (p : ℝ)) / (1 - q) := by
        rw [hexp_t]
        field_simp [hp0.ne', h1q_pos.ne']
        ring
      have hratio_pos : 0 < (1 - (p : ℝ)) / (1 - q) := div_pos h1p_pos h1q_pos
      calc Bin(n, p).real {k : ℕ | (n : ℝ) * q ≤ (k : ℝ)}
        _ ≤ Real.exp (-t * ((n : ℝ) * q)) * (1 + (p : ℝ) * (Real.exp t - 1)) ^ n :=
            binomial_real_ge_le_exp_mul_pow n p ((n : ℝ) * q) t ht_nn
        _ = Real.exp (-t * ((n : ℝ) * q)) *
              Real.exp ((n : ℝ) * Real.log ((1 - (p : ℝ)) / (1 - q))) := by
            rw [hbase_eq]
            congr 1
            conv_lhs => rw [← Real.exp_log hratio_pos]
            rw [← Real.exp_nat_mul]
        _ = Real.exp (-(n : ℝ) * InformationTheory.binaryKLDiv q (p : ℝ)) := by
            rw [← Real.exp_add]
            congr 1
            have hfrac :
                (q * (1 - (p : ℝ))) / ((p : ℝ) * (1 - q)) =
                  (q / (p : ℝ)) / ((1 - q) / (1 - (p : ℝ))) := by
              field_simp [hp0.ne', h1p_pos.ne', h1q_pos.ne']
            have ht_eq : t = Real.log (q / (p : ℝ)) - Real.log ((1 - q) / (1 - (p : ℝ))) := by
              dsimp only [t]
              rw [hfrac, Real.log_div (div_pos hq_pos hp0).ne' (div_pos h1q_pos h1p_pos).ne']
            have hinv_log :
                Real.log ((1 - (p : ℝ)) / (1 - q)) = -Real.log ((1 - q) / (1 - (p : ℝ))) := by
              rw [← Real.log_inv, inv_div]
            rw [ht_eq, hinv_log, InformationTheory.binaryKLDiv_def]
            ring

/-- **Lemma A.4, Clause 2 (Additive KL Chernoff Bound for $\mathrm{Binom}(n, p)$,
`\label{lemma:chernoff}`)**: for $Z \sim \mathrm{Binom}(n, p)$ with $p \in (0, 1)$ and
$\epsilon \ge 0$ such that $p + \epsilon \le 1$,
$$\mathbb{P}\left(Z \ge n (p + \epsilon)\right) \le
  \exp\left(-n D_{\mathsf{KL}}(p + \epsilon \| p)\right).$$ -/
theorem chernoff_binom_additive_kl (n : ℕ) (p : unitInterval) {ε : ℝ}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hε0 : 0 ≤ ε) (hpε1 : (p : ℝ) + ε ≤ 1) :
    Bin(n, p).real {k : ℕ | (n : ℝ) * ((p : ℝ) + ε) ≤ (k : ℝ)} ≤
      Real.exp (-(n : ℝ) * InformationTheory.binaryKLDiv ((p : ℝ) + ε) (p : ℝ)) :=
  chernoff_binom_kl_threshold n p hp0 hp1 (by linarith) hpε1

end Papers.arxiv_2309_03986
