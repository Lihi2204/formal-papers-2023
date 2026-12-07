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

public import Papers.arxiv_2309_03986.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Randomized Query Trees and Deterministic Unbounded Sequential Strategies

This module defines:
1. Finite-seed randomized query policies `RandQueryPolicy` (`QueryTree` mixtures) together with
   their divergence decomposition and Le Cam + Bretagnolle–Huber lower bounds.
2. Deterministic unbounded-horizon adaptive sequential strategies `SeqStrategy` (`List (Q × Bool)
   → Q ⊕ α`), their finite-horizon truncations `evalTree`, monotonicity, and limiting output
   probabilities and expected query counts.

## Main declarations

- **Finite-Seed Randomized Query Policies**:
  - `RandQueryPolicy`, `RandQueryPolicy.expectedQueryCount`, `RandQueryPolicy.expectedTotalQueries`,
    `RandQueryPolicy.errorProb`, `RandQueryPolicy.transcriptKL`,
    `RandQueryPolicy.sum_expectedQueryCount_eq_expectedTotalQueries`,
    `RandQueryPolicy.transcriptKL_eq_sum_expectedQueryCount_mul`,
    `RandQueryPolicy.leCam_two_point_errorProb`.
- **Deterministic Unbounded Sequential Strategies (`SeqStrategy`)**:
  - `SeqStrategy`, `SeqStrategy.evalTreeAux`, `SeqStrategy.evalTree`,
    `SeqStrategy.ennrealOutputProb`, `SeqStrategy.outputProb`, `SeqStrategy.errorProb`,
    `SeqStrategy.ennrealExpectedQueryCount`, `SeqStrategy.expectedQueryCount`,
    `SeqStrategy.ennrealExpectedTotalQueries`, `SeqStrategy.expectedTotalQueries`,
    `SeqStrategy.sum_ennrealExpectedQueryCount_eq_ennrealExpectedTotalQueries`.

## Source correspondence

- `journal_paper.tex`:
  - Sections 2.1–2.2 (adaptive variable-stopping-time policies, lines 201–221).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2309_03986

/-! ### Finite-Seed Randomized Adaptive Query Policies -/

/-- A randomized adaptive query policy over a finite seed space `ι`, represented as a probability
mixture of adaptive binary query trees `tree s : QueryTree Q α` with weights `weight s ≥ 0`
summing to $1$. -/
structure RandQueryPolicy (ι Q α : Type*) [Fintype ι] where
  /-- Probability mass assigned to seed $s \in \iota$. -/
  weight : ι → ℝ
  /-- Deterministic adaptive query tree executed under seed $s \in \iota$. -/
  tree : ι → QueryTree Q α
  /-- Nonnegativity of seed weights. -/
  weight_nonneg : ∀ s, 0 ≤ weight s
  /-- Seed weights sum to $1$. -/
  sum_weight : ∑ s : ι, weight s = 1

namespace RandQueryPolicy

variable {ι Q α : Type*} [Fintype ι]

/-- Expected number of queries to $q \in Q$ under a randomized policy `pol` and environment
$\nu$. -/
def expectedQueryCount [DecidableEq Q] (pol : RandQueryPolicy ι Q α) (ν : Q → ℝ) (q : Q) : ℝ :=
  ∑ s : ι, pol.weight s * (pol.tree s).expectedQueryCount ν q

/-- Expected total number of queries under a randomized policy `pol` and environment $\nu$. -/
def expectedTotalQueries (pol : RandQueryPolicy ι Q α) (ν : Q → ℝ) : ℝ :=
  ∑ s : ι, pol.weight s * (pol.tree s).expectedTotalQueries ν

/-- Error probability $\mathbb{P}_\nu^{\mathrm{pol}}(\hat{\mu} \neq y)$ under a randomized
policy `pol`. -/
def errorProb [DecidableEq α] (pol : RandQueryPolicy ι Q α) (ν : Q → ℝ) (target : α) : ℝ :=
  ∑ s : ι, pol.weight s * (pol.tree s).errorProb ν target

/-- Joint seed-and-transcript KL divergence of a randomized policy `pol` between environments
$\nu$ and $\mu$. -/
noncomputable def transcriptKL (pol : RandQueryPolicy ι Q α) (ν μ : Q → ℝ) : ℝ :=
  ∑ s : ι, pol.weight s * (pol.tree s).transcriptKL ν μ

/-- Linearity of expectation $\sum_{q \in Q} \mathbb{E}_\nu^{\mathrm{pol}}[M_q] =
\mathbb{E}_\nu^{\mathrm{pol}}[M]$ for a randomized adaptive query policy `pol`. -/
theorem sum_expectedQueryCount_eq_expectedTotalQueries [Fintype Q] [DecidableEq Q]
    (pol : RandQueryPolicy ι Q α) (ν : Q → ℝ) :
    ∑ q : Q, pol.expectedQueryCount ν q = pol.expectedTotalQueries ν := by
  change ∑ q : Q, (∑ s : ι, pol.weight s * (pol.tree s).expectedQueryCount ν q) =
    ∑ s : ι, pol.weight s * (pol.tree s).expectedTotalQueries ν
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.mul_sum, QueryTree.sum_expectedQueryCount_eq_expectedTotalQueries]

/-- Nonnegativity of `expectedQueryCount` for a randomized policy `pol`. -/
theorem expectedQueryCount_nonneg [DecidableEq Q] (pol : RandQueryPolicy ι Q α)
    {ν : Q → ℝ} (hν : ∀ q, ν q ∈ Set.Icc 0 1) (q : Q) :
    0 ≤ pol.expectedQueryCount ν q :=
  Finset.sum_nonneg fun s _ ↦
    mul_nonneg (pol.weight_nonneg s) ((pol.tree s).expectedQueryCount_nonneg hν q)

/-- **Lemma A.3 for Randomized Policies (Divergence Decomposition)**:
for any randomized adaptive query policy `pol` and query environments $\nu, \mu : Q \to (0, 1)$,
$$\mathrm{pol}.\mathrm{transcriptKL}\ \nu\ \mu =
  \sum_{q \in Q} \mathrm{pol}.\mathrm{expectedQueryCount}\ \nu\ q \cdot
    D_{\mathsf{KL}}(\nu(q) \| \mu(q)).$$ -/
theorem transcriptKL_eq_sum_expectedQueryCount_mul [Fintype Q] [DecidableEq Q]
    (pol : RandQueryPolicy ι Q α) {ν μ : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Ioo 0 1) (hμ : ∀ q, μ q ∈ Set.Ioo 0 1) :
    pol.transcriptKL ν μ =
      ∑ q : Q, pol.expectedQueryCount ν q * InformationTheory.binaryKLDiv (ν q) (μ q) := by
  unfold transcriptKL expectedQueryCount
  simp_rw [(pol.tree _).transcriptKL_eq_sum_expectedQueryCount_mul hν hμ, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

/-- **Le Cam + Bretagnolle–Huber Two-Point Bound for Randomized Policies**:
for any randomized adaptive query policy `pol`, environments $\nu_0, \nu_1 : Q \to (0, 1)$,
and distinct targets $y_0 \neq y_1$,
$$\frac{1}{4} \exp\left(-\mathrm{pol}.\mathrm{transcriptKL}\ \nu_0\ \nu_1\right)
  \le \frac{1}{2}\left(\mathrm{pol}.\mathrm{errorProb}\ \nu_0\ y_0 +
    \mathrm{pol}.\mathrm{errorProb}\ \nu_1\ y_1\right)
  \le \max\left(\mathrm{pol}.\mathrm{errorProb}\ \nu_0\ y_0,
    \mathrm{pol}.\mathrm{errorProb}\ \nu_1\ y_1\right).$$ -/
theorem leCam_two_point_errorProb [DecidableEq α] (pol : RandQueryPolicy ι Q α)
    {ν₀ ν₁ : Q → ℝ} {y₀ y₁ : α}
    (hν₀ : ∀ q, ν₀ q ∈ Set.Ioo 0 1) (hν₁ : ∀ q, ν₁ q ∈ Set.Ioo 0 1) (hne : y₀ ≠ y₁) :
    (1 / 4) * Real.exp (-pol.transcriptKL ν₀ ν₁) ≤
      (1 / 2) * (pol.errorProb ν₀ y₀ + pol.errorProb ν₁ y₁) ∧
    (1 / 2) * (pol.errorProb ν₀ y₀ + pol.errorProb ν₁ y₁) ≤
      max (pol.errorProb ν₀ y₀) (pol.errorProb ν₁ y₁) := by
  refine ⟨?_, ?_⟩
  · set m : ℝ := -pol.transcriptKL ν₀ ν₁
    have hpt : ∀ s : ι,
        (1 / 4) * Real.exp m * (1 - m) * pol.weight s -
          (1 / 4) * Real.exp m * (pol.weight s * (pol.tree s).transcriptKL ν₀ ν₁) ≤
          (1 / 2) * (pol.weight s * (pol.tree s).errorProb ν₀ y₀) +
            (1 / 2) * (pol.weight s * (pol.tree s).errorProb ν₁ y₁) := by
      intro s
      have hs := ((pol.tree s).leCam_bretagnolle_huber_errorProb hν₀ hν₁ hne).left
      have htan :
          Real.exp m * (1 + (-(pol.tree s).transcriptKL ν₀ ν₁) - m) ≤
            Real.exp (-(pol.tree s).transcriptKL ν₀ ν₁) := by
        have h1 := Real.add_one_le_exp (-(pol.tree s).transcriptKL ν₀ ν₁ - m)
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos m).le
        calc Real.exp m * (1 + (-(pol.tree s).transcriptKL ν₀ ν₁) - m)
          _ = Real.exp m * (-(pol.tree s).transcriptKL ν₀ ν₁ - m + 1) := by ring
          _ ≤ Real.exp m * Real.exp (-(pol.tree s).transcriptKL ν₀ ν₁ - m) := hmul
          _ = Real.exp (-(pol.tree s).transcriptKL ν₀ ν₁) := by
            rw [← Real.exp_add]; congr 1; ring
      have hw := pol.weight_nonneg s
      nlinarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun s _ ↦ hpt s
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, pol.sum_weight] at hsum
    have hkl_def : (∑ i : ι, pol.weight i * (pol.tree i).transcriptKL ν₀ ν₁) = -m := by
      dsimp only [m, transcriptKL]; ring
    have herr₀_def : (∑ i : ι, pol.weight i * (pol.tree i).errorProb ν₀ y₀) =
        pol.errorProb ν₀ y₀ := (rfl)
    have herr₁_def : (∑ i : ι, pol.weight i * (pol.tree i).errorProb ν₁ y₁) =
        pol.errorProb ν₁ y₁ := (rfl)
    rw [hkl_def, herr₀_def, herr₁_def] at hsum
    linarith
  · linarith [le_max_left (pol.errorProb ν₀ y₀) (pol.errorProb ν₁ y₁),
      le_max_right (pol.errorProb ν₀ y₀) (pol.errorProb ν₁ y₁)]

end RandQueryPolicy

/-! ### Unbounded Stopping-Time Adaptive Sequential Strategies -/

/-- A deterministic adaptive sequential strategy with unbounded stopping time: given the
chronological query-response history `hist : List (Q × Bool)`, `step hist` either submits the next
query `Sum.inl q` or terminates and outputs `Sum.inr a`. -/
structure SeqStrategy (Q α : Type*) where
  /-- Next action (query `Sum.inl q` or terminal output `Sum.inr a`) after history `hist`. -/
  step : List (Q × Bool) → Q ⊕ α

namespace SeqStrategy

variable {Q α : Type*}

/-- Finite-horizon truncation of `s` starting from history `hist` with remaining query budget
`n`, returning `none` if `s` has not terminated within `n` steps. -/
def evalTreeAux (s : SeqStrategy Q α) : List (Q × Bool) → ℕ → QueryTree Q (Option α)
  | _, 0 => QueryTree.leaf none
  | hist, n + 1 =>
    match s.step hist with
    | Sum.inr a => QueryTree.leaf (some a)
    | Sum.inl q =>
      QueryTree.node q
        (s.evalTreeAux (hist ++ [(q, false)]) n)
        (s.evalTreeAux (hist ++ [(q, true)]) n)

/-- Depth-`n` adaptive query tree truncation of `s` starting from the empty history `[]`. -/
def evalTree (s : SeqStrategy Q α) (n : ℕ) : QueryTree Q (Option α) :=
  s.evalTreeAux [] n

@[simp]
theorem evalTreeAux_zero (s : SeqStrategy Q α) (hist : List (Q × Bool)) :
    s.evalTreeAux hist 0 = QueryTree.leaf none := (rfl)

theorem evalTreeAux_succ (s : SeqStrategy Q α) (hist : List (Q × Bool)) (n : ℕ) :
    s.evalTreeAux hist (n + 1) =
      match s.step hist with
      | Sum.inr a => QueryTree.leaf (some a)
      | Sum.inl q =>
        QueryTree.node q
          (s.evalTreeAux (hist ++ [(q, false)]) n)
          (s.evalTreeAux (hist ++ [(q, true)]) n) := (rfl)

theorem evalTree_def (s : SeqStrategy Q α) (n : ℕ) :
    s.evalTree n = s.evalTreeAux [] n := (rfl)

/-- Pointwise bound: in `s.evalTreeAux hist n`, every transcript makes at most `n` queries. -/
theorem evalTreeAux_totalQueries_le (s : SeqStrategy Q α) :
    ∀ (n : ℕ) (hist : List (Q × Bool)) (ω : (s.evalTreeAux hist n).Transcript),
      (s.evalTreeAux hist n).totalQueries ω ≤ n
  | 0, _, ω => by
    dsimp only [evalTreeAux] at ω ⊢
    exact (QueryTree.totalQueries_leaf none ω).le
  | n + 1, hist, ω => by
    dsimp only [evalTreeAux] at ω ⊢
    generalize s.step hist = r at ω ⊢
    rcases r with q | a
    · rcases ω with ωF | ωT
      · simp only [QueryTree.totalQueries_node_inl]
        have hrec := evalTreeAux_totalQueries_le s n (hist ++ [(q, false)]) ωF
        omega
      · simp only [QueryTree.totalQueries_node_inr]
        have hrec := evalTreeAux_totalQueries_le s n (hist ++ [(q, true)]) ωT
        omega
    · simp

/-- In `s.evalTreeAux hist n`, every query $q$ occurs at most `n` times along any transcript. -/
theorem evalTreeAux_queryCount_le [DecidableEq Q] (s : SeqStrategy Q α) (q : Q) :
    ∀ (n : ℕ) (hist : List (Q × Bool)) (ω : (s.evalTreeAux hist n).Transcript),
      (s.evalTreeAux hist n).queryCount q ω ≤ n
  | 0, _, ω => by
    dsimp only [evalTreeAux] at ω ⊢
    exact (QueryTree.queryCount_leaf none q ω).le
  | n + 1, hist, ω => by
    dsimp only [evalTreeAux] at ω ⊢
    generalize s.step hist = r at ω ⊢
    rcases r with q₀ | a
    · rcases ω with ωF | ωT
      · simp only [QueryTree.queryCount_node_inl]
        have hrec := evalTreeAux_queryCount_le s q n (hist ++ [(q₀, false)]) ωF
        split_ifs <;> omega
      · simp only [QueryTree.queryCount_node_inr]
        have hrec := evalTreeAux_queryCount_le s q n (hist ++ [(q₀, true)]) ωT
        split_ifs <;> omega
    · simp

/-- In `s.evalTreeAux hist n`, any transcript failing to halt (`output = none`) uses all `n`
queries. -/
theorem evalTreeAux_totalQueries_of_output_eq_none (s : SeqStrategy Q α) :
    ∀ (n : ℕ) (hist : List (Q × Bool)) (ω : (s.evalTreeAux hist n).Transcript),
      (s.evalTreeAux hist n).output ω = none →
        (s.evalTreeAux hist n).totalQueries ω = n
  | 0, _, ω, _ => by
    dsimp only [evalTreeAux] at ω ⊢
    exact QueryTree.totalQueries_leaf none ω
  | n + 1, hist, ω, hnone => by
    dsimp only [evalTreeAux] at ω hnone ⊢
    generalize s.step hist = r at ω hnone ⊢
    rcases r with q | a
    · rcases ω with ωF | ωT
      · simp only [QueryTree.output_node_inl] at hnone
        simp only [QueryTree.totalQueries_node_inl]
        rw [evalTreeAux_totalQueries_of_output_eq_none s n _ ωF hnone]; omega
      · simp only [QueryTree.output_node_inr] at hnone
        simp only [QueryTree.totalQueries_node_inr]
        rw [evalTreeAux_totalQueries_of_output_eq_none s n _ ωT hnone]; omega
    · simp at hnone

/-- Upper bound `T.expectedTotalQueries ν ≤ n` for depth-`n` truncation. -/
theorem evalTreeAux_expectedTotalQueries_le_nat (s : SeqStrategy Q α) {ν : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) (n : ℕ) (hist : List (Q × Bool)) :
    (s.evalTreeAux hist n).expectedTotalQueries ν ≤ (n : ℝ) := by
  rw [QueryTree.expectedTotalQueries_def]
  calc ∑ ω : (s.evalTreeAux hist n).Transcript,
        (s.evalTreeAux hist n).prob ν ω * ((s.evalTreeAux hist n).totalQueries ω : ℝ)
    _ ≤ ∑ ω : (s.evalTreeAux hist n).Transcript,
          (s.evalTreeAux hist n).prob ν ω * (n : ℝ) := by
        refine Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left ?_
          ((s.evalTreeAux hist n).prob_nonneg hν ω)
        exact_mod_cast s.evalTreeAux_totalQueries_le n hist ω
    _ = (n : ℝ) := by rw [← Finset.sum_mul, QueryTree.sum_prob_eq_one, one_mul]

/-- Upper bound `T.expectedQueryCount ν q ≤ n` for depth-`n` truncation. -/
theorem evalTreeAux_expectedQueryCount_le_nat [DecidableEq Q] (s : SeqStrategy Q α) {ν : Q → ℝ}
    (hν : ∀ q', ν q' ∈ Set.Icc 0 1) (n : ℕ) (hist : List (Q × Bool)) (q : Q) :
    (s.evalTreeAux hist n).expectedQueryCount ν q ≤ (n : ℝ) := by
  rw [QueryTree.expectedQueryCount_def]
  calc ∑ ω : (s.evalTreeAux hist n).Transcript,
        (s.evalTreeAux hist n).prob ν ω * ((s.evalTreeAux hist n).queryCount q ω : ℝ)
    _ ≤ ∑ ω : (s.evalTreeAux hist n).Transcript,
          (s.evalTreeAux hist n).prob ν ω * (n : ℝ) := by
        refine Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left ?_
          ((s.evalTreeAux hist n).prob_nonneg hν ω)
        exact_mod_cast s.evalTreeAux_queryCount_le q n hist ω
    _ = (n : ℝ) := by rw [← Finset.sum_mul, QueryTree.sum_prob_eq_one, one_mul]

/-- Markov bound on non-termination probability within `n` steps:
`(n : ℝ) * (s.evalTreeAux hist n).outputProb ν none ≤
  (s.evalTreeAux hist n).expectedTotalQueries ν`. -/
theorem nat_mul_outputProb_none_le_expectedTotalQueries [DecidableEq α]
    (s : SeqStrategy Q α) {ν : Q → ℝ} (hν : ∀ q, ν q ∈ Set.Icc 0 1)
    (n : ℕ) (hist : List (Q × Bool)) :
    (n : ℝ) * (s.evalTreeAux hist n).outputProb ν none ≤
      (s.evalTreeAux hist n).expectedTotalQueries ν := by
  rw [QueryTree.outputProb_def, Finset.mul_sum, QueryTree.expectedTotalQueries_def]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  split_ifs with h
  · have hq := evalTreeAux_totalQueries_of_output_eq_none s n hist ω h
    rw [hq, mul_comm]
  · rw [mul_zero]
    exact mul_nonneg ((s.evalTreeAux hist n).prob_nonneg hν ω) (Nat.cast_nonneg _)

/-- Monotonicity of `outputProb _ (some a)` in the truncation horizon `n`. -/
theorem evalTreeAux_outputProb_mono [DecidableEq α] (s : SeqStrategy Q α) {ν : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) (a : α) :
    ∀ {n m : ℕ}, n ≤ m → ∀ hist : List (Q × Bool),
      (s.evalTreeAux hist n).outputProb ν (some a) ≤
        (s.evalTreeAux hist m).outputProb ν (some a)
  | 0, m, _, hist => by
    rw [evalTreeAux_zero, QueryTree.outputProb_leaf]
    simp only [reduceCtorEq, ↓reduceIte]
    exact (s.evalTreeAux hist m).outputProb_nonneg hν (some a)
  | n + 1, 0, hnm, _ => by omega
  | n + 1, m + 1, hnm, hist => by
    have hnm' : n ≤ m := Nat.le_of_succ_le_succ hnm
    rw [evalTreeAux_succ, evalTreeAux_succ]
    cases hst : s.step hist with
    | inr a' => rfl
    | inl q =>
      simp only [QueryTree.outputProb_node]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (evalTreeAux_outputProb_mono s hν a hnm' _)
          (sub_nonneg.mpr (hν q).right))
        (mul_le_mul_of_nonneg_left (evalTreeAux_outputProb_mono s hν a hnm' _) (hν q).left)

/-- Antitonicity of non-termination probability `outputProb _ none` in the truncation horizon
`n`. -/
theorem evalTreeAux_outputProb_none_anti [DecidableEq α] (s : SeqStrategy Q α) {ν : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) :
    ∀ {n m : ℕ}, n ≤ m → ∀ hist : List (Q × Bool),
      (s.evalTreeAux hist m).outputProb ν none ≤
        (s.evalTreeAux hist n).outputProb ν none
  | 0, m, _, hist => by
    rw [evalTreeAux_zero, QueryTree.outputProb_leaf]
    simp only [↓reduceIte]
    exact (s.evalTreeAux hist m).outputProb_le_one hν none
  | n + 1, 0, hnm, _ => by omega
  | n + 1, m + 1, hnm, hist => by
    have hnm' : n ≤ m := Nat.le_of_succ_le_succ hnm
    rw [evalTreeAux_succ, evalTreeAux_succ]
    cases hst : s.step hist with
    | inr a' => rfl
    | inl q =>
      simp only [QueryTree.outputProb_node]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (evalTreeAux_outputProb_none_anti s hν hnm' _)
          (sub_nonneg.mpr (hν q).right))
        (mul_le_mul_of_nonneg_left (evalTreeAux_outputProb_none_anti s hν hnm' _) (hν q).left)

/-- Monotonicity of `expectedQueryCount _ q` in the truncation horizon `n`. -/
theorem evalTreeAux_expectedQueryCount_mono [DecidableEq Q] (s : SeqStrategy Q α) {ν : Q → ℝ}
    (hν : ∀ q', ν q' ∈ Set.Icc 0 1) (q : Q) :
    ∀ {n m : ℕ}, n ≤ m → ∀ hist : List (Q × Bool),
      (s.evalTreeAux hist n).expectedQueryCount ν q ≤
        (s.evalTreeAux hist m).expectedQueryCount ν q
  | 0, m, _, hist => by
    rw [evalTreeAux_zero, QueryTree.expectedQueryCount_leaf]
    exact (s.evalTreeAux hist m).expectedQueryCount_nonneg hν q
  | n + 1, 0, hnm, _ => by omega
  | n + 1, m + 1, hnm, hist => by
    have hnm' : n ≤ m := Nat.le_of_succ_le_succ hnm
    rw [evalTreeAux_succ, evalTreeAux_succ]
    cases hst : s.step hist with
    | inr a' => rfl
    | inl q₀ =>
      simp only [QueryTree.expectedQueryCount_node]
      exact add_le_add
        (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (evalTreeAux_expectedQueryCount_mono s hν q hnm' _)
            (sub_nonneg.mpr (hν q₀).right)))
        (mul_le_mul_of_nonneg_left
          (evalTreeAux_expectedQueryCount_mono s hν q hnm' _) (hν q₀).left)

/-- Monotonicity of `expectedTotalQueries` in the truncation horizon `n`. -/
theorem evalTreeAux_expectedTotalQueries_mono (s : SeqStrategy Q α) {ν : Q → ℝ}
    (hν : ∀ q', ν q' ∈ Set.Icc 0 1) :
    ∀ {n m : ℕ}, n ≤ m → ∀ hist : List (Q × Bool),
      (s.evalTreeAux hist n).expectedTotalQueries ν ≤
        (s.evalTreeAux hist m).expectedTotalQueries ν
  | 0, m, _, hist => by
    rw [evalTreeAux_zero, QueryTree.expectedTotalQueries_leaf]
    exact (s.evalTreeAux hist m).expectedTotalQueries_nonneg hν
  | n + 1, 0, hnm, _ => by omega
  | n + 1, m + 1, hnm, hist => by
    have hnm' : n ≤ m := Nat.le_of_succ_le_succ hnm
    rw [evalTreeAux_succ, evalTreeAux_succ]
    cases hst : s.step hist with
    | inr a' => rfl
    | inl q₀ =>
      simp only [QueryTree.expectedTotalQueries_node]
      exact add_le_add
        (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (evalTreeAux_expectedTotalQueries_mono s hν hnm' _)
            (sub_nonneg.mpr (hν q₀).right)))
        (mul_le_mul_of_nonneg_left
          (evalTreeAux_expectedTotalQueries_mono s hν hnm' _) (hν q₀).left)

theorem evalTree_outputProb_mono [DecidableEq α] (s : SeqStrategy Q α) {ν : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) (a : α) :
    Monotone (fun n : ℕ ↦ (s.evalTree n).outputProb ν (some a)) := fun _ _ h ↦
  s.evalTreeAux_outputProb_mono hν a h []

theorem evalTree_expectedQueryCount_mono [DecidableEq Q] (s : SeqStrategy Q α) {ν : Q → ℝ}
    (hν : ∀ q', ν q' ∈ Set.Icc 0 1) (q : Q) :
    Monotone (fun n : ℕ ↦ (s.evalTree n).expectedQueryCount ν q) := fun _ _ h ↦
  s.evalTreeAux_expectedQueryCount_mono hν q h []

theorem evalTree_expectedTotalQueries_mono (s : SeqStrategy Q α) {ν : Q → ℝ}
    (hν : ∀ q', ν q' ∈ Set.Icc 0 1) :
    Monotone (fun n : ℕ ↦ (s.evalTree n).expectedTotalQueries ν) := fun _ _ h ↦
  s.evalTreeAux_expectedTotalQueries_mono hν h []

/-- Output probability $\mathbb{P}_\nu^s(\hat{\mu} = a) \in [0, 1]$ of an unbounded sequential
strategy `s` in `ℝ≥0∞`, defined as the monotone horizon limit
$\sup_{n \in \mathbb{N}} \mathbb{P}_\nu^{s|_n}(\hat{\mu} = a)$. -/
noncomputable def ennrealOutputProb [DecidableEq α] (s : SeqStrategy Q α) (ν : Q → ℝ)
    (a : α) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal ((s.evalTree n).outputProb ν (some a))

theorem ennrealOutputProb_def [DecidableEq α] (s : SeqStrategy Q α) (ν : Q → ℝ) (a : α) :
    s.ennrealOutputProb ν a = ⨆ n : ℕ, ENNReal.ofReal ((s.evalTree n).outputProb ν (some a)) :=
  (rfl)

/-- Real-valued output probability $\mathbb{P}_\nu^s(\hat{\mu} = a)$ of `s`. -/
noncomputable def outputProb [DecidableEq α] (s : SeqStrategy Q α) (ν : Q → ℝ) (a : α) : ℝ :=
  (s.ennrealOutputProb ν a).toReal

theorem outputProb_def [DecidableEq α] (s : SeqStrategy Q α) (ν : Q → ℝ) (a : α) :
    s.outputProb ν a = (s.ennrealOutputProb ν a).toReal := (rfl)

/-- Error probability $\mathbb{P}_\nu^s(\hat{\mu} \neq y) = 1 - \mathbb{P}_\nu^s(\hat{\mu} = y)$
(counting both wrong outputs and non-termination as errors). -/
noncomputable def errorProb [DecidableEq α] (s : SeqStrategy Q α) (ν : Q → ℝ)
    (target : α) : ℝ :=
  1 - s.outputProb ν target

theorem errorProb_def [DecidableEq α] (s : SeqStrategy Q α) (ν : Q → ℝ) (target : α) :
    s.errorProb ν target = 1 - s.outputProb ν target := (rfl)

/-- Extended nonnegative expected number of queries to $q \in Q$ submitted by `s` under $\nu$. -/
noncomputable def ennrealExpectedQueryCount [DecidableEq Q] (s : SeqStrategy Q α)
    (ν : Q → ℝ) (q : Q) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal ((s.evalTree n).expectedQueryCount ν q)

theorem ennrealExpectedQueryCount_def [DecidableEq Q] (s : SeqStrategy Q α) (ν : Q → ℝ) (q : Q) :
    s.ennrealExpectedQueryCount ν q =
      ⨆ n : ℕ, ENNReal.ofReal ((s.evalTree n).expectedQueryCount ν q) := (rfl)

/-- Real-valued expected number of times $q \in Q$ is queried by `s` under $\nu$. -/
noncomputable def expectedQueryCount [DecidableEq Q] (s : SeqStrategy Q α)
    (ν : Q → ℝ) (q : Q) : ℝ :=
  (s.ennrealExpectedQueryCount ν q).toReal

theorem expectedQueryCount_def [DecidableEq Q] (s : SeqStrategy Q α) (ν : Q → ℝ) (q : Q) :
    s.expectedQueryCount ν q = (s.ennrealExpectedQueryCount ν q).toReal := (rfl)

/-- Extended nonnegative expected total number of queries submitted by `s` under $\nu$. -/
noncomputable def ennrealExpectedTotalQueries (s : SeqStrategy Q α) (ν : Q → ℝ) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal ((s.evalTree n).expectedTotalQueries ν)

theorem ennrealExpectedTotalQueries_def (s : SeqStrategy Q α) (ν : Q → ℝ) :
    s.ennrealExpectedTotalQueries ν =
      ⨆ n : ℕ, ENNReal.ofReal ((s.evalTree n).expectedTotalQueries ν) := (rfl)

/-- Real-valued expected total number of queries submitted by `s` under $\nu$. -/
noncomputable def expectedTotalQueries (s : SeqStrategy Q α) (ν : Q → ℝ) : ℝ :=
  (s.ennrealExpectedTotalQueries ν).toReal

theorem expectedTotalQueries_def (s : SeqStrategy Q α) (ν : Q → ℝ) :
    s.expectedTotalQueries ν = (s.ennrealExpectedTotalQueries ν).toReal := (rfl)

theorem ennrealOutputProb_le_one [DecidableEq α] (s : SeqStrategy Q α) {ν : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) (a : α) :
    s.ennrealOutputProb ν a ≤ 1 := by
  refine iSup_le fun n ↦ ?_
  simpa using ENNReal.ofReal_le_ofReal ((s.evalTree n).outputProb_le_one hν (some a))

theorem ennrealOutputProb_ne_top [DecidableEq α] (s : SeqStrategy Q α) {ν : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) (a : α) :
    s.ennrealOutputProb ν a ≠ ⊤ :=
  ((s.ennrealOutputProb_le_one hν a).trans_lt ENNReal.one_lt_top).ne

theorem outputProb_nonneg [DecidableEq α] (s : SeqStrategy Q α) (ν : Q → ℝ) (a : α) :
    0 ≤ s.outputProb ν a :=
  ENNReal.toReal_nonneg

theorem outputProb_le_one [DecidableEq α] (s : SeqStrategy Q α) {ν : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) (a : α) :
    s.outputProb ν a ≤ 1 := by
  unfold outputProb
  have h := ENNReal.toReal_mono ENNReal.one_ne_top (s.ennrealOutputProb_le_one hν a)
  simpa using h

theorem ofReal_outputProb [DecidableEq α] (s : SeqStrategy Q α) {ν : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) (a : α) :
    ENNReal.ofReal (s.outputProb ν a) = s.ennrealOutputProb ν a :=
  ENNReal.ofReal_toReal (s.ennrealOutputProb_ne_top hν a)

theorem tendsto_evalTree_outputProb [DecidableEq α] (s : SeqStrategy Q α) {ν : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) (a : α) :
    Tendsto (fun n : ℕ ↦ (s.evalTree n).outputProb ν (some a))
      atTop (nhds (s.outputProb ν a)) := by
  have hbdd : BddAbove (Set.range fun n : ℕ ↦ (s.evalTree n).outputProb ν (some a)) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (s.evalTree n).outputProb_le_one hν (some a)⟩
  have ht := tendsto_atTop_ciSup (s.evalTree_outputProb_mono hν a) hbdd
  have heq : ⨆ n : ℕ, (s.evalTree n).outputProb ν (some a) = s.outputProb ν a := by
    have h_sup_nn : 0 ≤ ⨆ n : ℕ, (s.evalTree n).outputProb ν (some a) :=
      le_ciSup_of_le hbdd 0 ((s.evalTree 0).outputProb_nonneg hν (some a))
    have hof : ENNReal.ofReal (⨆ n : ℕ, (s.evalTree n).outputProb ν (some a)) =
        s.ennrealOutputProb ν a := by
      refine le_antisymm ?_ ?_
      · rw [ENNReal.ofReal_le_iff_le_toReal (s.ennrealOutputProb_ne_top hν a)]
        refine ciSup_le fun n ↦ ?_
        rw [← ENNReal.ofReal_le_iff_le_toReal (s.ennrealOutputProb_ne_top hν a)]
        exact le_iSup (fun k ↦ ENNReal.ofReal ((s.evalTree k).outputProb ν (some a))) n
      · refine iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (le_ciSup hbdd n)
    rw [← ENNReal.toReal_ofReal h_sup_nn, hof]; rfl
  rwa [← heq]

theorem tendsto_evalTree_errorProb [DecidableEq α] (s : SeqStrategy Q α) {ν : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) (target : α) :
    Tendsto (fun n : ℕ ↦ (s.evalTree n).errorProb ν (some target))
      atTop (nhds (s.errorProb ν target)) := by
  simp_rw [QueryTree.errorProb_eq_one_sub_outputProb]
  exact tendsto_const_nhds.sub (s.tendsto_evalTree_outputProb hν target)

theorem evalTree_expectedQueryCount_le [DecidableEq Q] (s : SeqStrategy Q α) (ν : Q → ℝ)
    (q : Q) (n : ℕ) (hfin : s.ennrealExpectedQueryCount ν q ≠ ⊤) :
    (s.evalTree n).expectedQueryCount ν q ≤ s.expectedQueryCount ν q := by
  have h1 : ENNReal.ofReal ((s.evalTree n).expectedQueryCount ν q) ≤
      s.ennrealExpectedQueryCount ν q :=
    le_iSup (fun k ↦ ENNReal.ofReal ((s.evalTree k).expectedQueryCount ν q)) n
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp h1

theorem evalTree_expectedTotalQueries_le (s : SeqStrategy Q α) (ν : Q → ℝ) (n : ℕ)
    (hfin : s.ennrealExpectedTotalQueries ν ≠ ⊤) :
    (s.evalTree n).expectedTotalQueries ν ≤ s.expectedTotalQueries ν := by
  have h1 : ENNReal.ofReal ((s.evalTree n).expectedTotalQueries ν) ≤
      s.ennrealExpectedTotalQueries ν :=
    le_iSup (fun k ↦ ENNReal.ofReal ((s.evalTree k).expectedTotalQueries ν)) n
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp h1

private lemma iSup_add_of_monotone_ennreal {f g : ℕ → ℝ≥0∞}
    (hf : Monotone f) (hg : Monotone g) :
    (⨆ n : ℕ, f n + g n) = (⨆ n : ℕ, f n) + ⨆ n : ℕ, g n := by
  refine le_antisymm (iSup_le fun n ↦ add_le_add (le_iSup f n) (le_iSup g n)) ?_
  rw [ENNReal.iSup_add]
  refine iSup_le fun n ↦ ?_
  rw [ENNReal.add_iSup]
  refine iSup_le fun m ↦ ?_
  exact le_trans (add_le_add (hf (le_max_left n m)) (hg (le_max_right n m)))
    (le_iSup (fun k ↦ f k + g k) (max n m))

private lemma iSup_finset_sum_of_monotone {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℝ≥0∞) (hf : ∀ i ∈ s, Monotone (f i)) :
    (⨆ n : ℕ, ∑ i ∈ s, f i n) = ∑ i ∈ s, ⨆ n : ℕ, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hft : ∀ i ∈ t, Monotone (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hmono_t : Monotone (fun n ↦ ∑ i ∈ t, f i n) := fun _ _ h ↦
      Finset.sum_le_sum fun i hi ↦ hft i hi h
    simp only [Finset.sum_insert ha]
    rw [iSup_add_of_monotone_ennreal (hf a (Finset.mem_insert_self a t)) hmono_t, ih hft]

/-- Linearity of expected queries for unbounded sequential strategies in `ℝ≥0∞`:
$\mathbb{E}_\nu^s[M] = \sum_{q \in Q} \mathbb{E}_\nu^s[M_q]$. -/
theorem sum_ennrealExpectedQueryCount_eq_ennrealExpectedTotalQueries [Fintype Q] [DecidableEq Q]
    (s : SeqStrategy Q α) {ν : Q → ℝ} (hν : ∀ q, ν q ∈ Set.Icc 0 1) :
    ∑ q : Q, s.ennrealExpectedQueryCount ν q = s.ennrealExpectedTotalQueries ν := by
  unfold ennrealExpectedQueryCount ennrealExpectedTotalQueries
  have heq : ∀ n : ℕ,
      (∑ q : Q, ENNReal.ofReal ((s.evalTree n).expectedQueryCount ν q)) =
        ENNReal.ofReal ((s.evalTree n).expectedTotalQueries ν) := fun n ↦ by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ ↦ (s.evalTree n).expectedQueryCount_nonneg hν q),
      QueryTree.sum_expectedQueryCount_eq_expectedTotalQueries]
  simp_rw [← heq]
  exact (iSup_finset_sum_of_monotone Finset.univ
    (fun q n ↦ ENNReal.ofReal ((s.evalTree n).expectedQueryCount ν q))
    fun q _ _ _ h ↦ ENNReal.ofReal_le_ofReal (s.evalTree_expectedQueryCount_mono hν q h)).symm

theorem ennrealExpectedQueryCount_le_ennrealExpectedTotalQueries [Finite Q] [DecidableEq Q]
    (s : SeqStrategy Q α) {ν : Q → ℝ} (hν : ∀ q', ν q' ∈ Set.Icc 0 1) (q : Q) :
    s.ennrealExpectedQueryCount ν q ≤ s.ennrealExpectedTotalQueries ν := by
  let _ : Fintype Q := Fintype.ofFinite Q
  rw [← s.sum_ennrealExpectedQueryCount_eq_ennrealExpectedTotalQueries hν]
  exact Finset.single_le_sum (f := fun x ↦ s.ennrealExpectedQueryCount ν x)
    (fun _ _ ↦ bot_le) (Finset.mem_univ q)

/-- Exact evaluation formula: if `((s.evalTree n).outputProb ν (some a))` converges to `L`,
then `s.outputProb ν a = L`. -/
theorem outputProb_eq_of_tendsto [DecidableEq α] (s : SeqStrategy Q α) {ν : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) (a : α) {L : ℝ}
    (htend : Tendsto (fun n : ℕ ↦ (s.evalTree n).outputProb ν (some a)) atTop (nhds L)) :
    s.outputProb ν a = L :=
  tendsto_nhds_unique (s.tendsto_evalTree_outputProb hν a) htend

/-- Exact `ennrealExpectedTotalQueries` evaluation when depth-`n` expectations converge from below
to `L`. -/
theorem ennrealExpectedTotalQueries_eq_of_tendsto (s : SeqStrategy Q α) {ν : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) {L : ℝ}
    (htend : Tendsto (fun n : ℕ ↦ (s.evalTree n).expectedTotalQueries ν) atTop (nhds L)) :
    s.ennrealExpectedTotalQueries ν = ENNReal.ofReal L := by
  unfold ennrealExpectedTotalQueries
  refine le_antisymm ?_ ?_
  · refine iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ?_
    exact ge_of_tendsto htend
      ((eventually_ge_atTop n).mono fun k hk ↦ s.evalTree_expectedTotalQueries_mono hν hk)
  · refine le_of_tendsto (ENNReal.tendsto_ofReal htend) ?_
    exact Eventually.of_forall fun n ↦
      le_iSup (fun k ↦ ENNReal.ofReal ((s.evalTree k).expectedTotalQueries ν)) n

/-- Exact `expectedTotalQueries` evaluation when depth-`n` expectations converge from below
to `L ≥ 0`. -/
theorem expectedTotalQueries_eq_of_tendsto (s : SeqStrategy Q α) {ν : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) {L : ℝ} (hL : 0 ≤ L)
    (htend : Tendsto (fun n : ℕ ↦ (s.evalTree n).expectedTotalQueries ν) atTop (nhds L)) :
    s.expectedTotalQueries ν = L := by
  rw [expectedTotalQueries_def, s.ennrealExpectedTotalQueries_eq_of_tendsto hν htend,
    ENNReal.toReal_ofReal hL]

/-- Upper bound `s.ennrealExpectedTotalQueries ν ≤ ENNReal.ofReal B` from uniform finite-horizon
bounds. -/
theorem ennrealExpectedTotalQueries_le_of_forall (s : SeqStrategy Q α) (ν : Q → ℝ) {B : ℝ}
    (hB : ∀ n : ℕ, (s.evalTree n).expectedTotalQueries ν ≤ B) :
    s.ennrealExpectedTotalQueries ν ≤ ENNReal.ofReal B :=
  iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (hB n)

end SeqStrategy

end Papers.arxiv_2309_03986
