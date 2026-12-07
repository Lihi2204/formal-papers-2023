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
public import Papers.arxiv_2309_03986.NoisyMaxLower
public import Papers.arxiv_2309_03986.NoisyMaxTail
public import Papers.arxiv_2309_03986.Subroutines

/-!
# Upper Bound, Error Analysis, and Query Complexity for `NoisyMax`

This module formalizes the analytical bounds for Section 4.2 (Remark 4.1, Algorithm 6
`\textsc{NoisyMax}`, Lemma 4.3 error bounds, Lemma 4.4 conditional expected-query bounds, and
Theorem 2.4 query-bound asymptotics) from Banghua Zhu, Ziao Wang, Nadim Ghaddar, Jiantao Jiao,
and Lele Wang, *"Noisy Computing of the $\mathsf{OR}$ and $\mathsf{MAX}$ Functions"*
(`arXiv:2309.03986v1`), under standard Lean axioms. The explicit `RandSeqPolicy` realizations
(`noisyMaxPolicy`, `noisyMaxRescaledPolicy`, `noisyMaxNaiveEmptyPolicy`), finite-sample guarantees,
empty-`S` counterexample, and Theorem 2.4 summary live in `NoisyMaxAlgo.lean`.

## Main declarations

- **Maximizing-Index Finset (`maxIndices`) API**:
  - `maxIndices`, `mem_maxIndices_iff`, `mem_maxIndices_iff_isMaxIndex`,
    `maxIndices_eq_filter_isMaxIndex`, `maxIndices_eq_filter`, `apply_le_of_mem_maxIndices`,
    `mem_maxIndices_of_le`, `apply_eq_of_mem_maxIndices`, `maxIndex_mem_maxIndices`,
    `mem_maxIndices_iff_apply_eq_maxIndex`, `maxIndices_nonempty`, `exists_mem_maxIndices`,
    `maxIndices_zero`, `StrictMaxIndex.mem_maxIndices`,
    `eq_of_strictMaxIndex_of_mem_maxIndices`, `maxIndices_eq_singleton_of_strictMaxIndex`,
    `maxIndices_eq_singleton_of_injective`, `sum_maxIndices_eq_of_strictMaxIndex`,
    `sum_maxIndices_eq_of_injective`,
    `RandSeqPolicy.errorProb_le_of_strictMaxIndex_of_sum_maxIndices_ge`.
- **Theorem 2.3 `maxIndices` & Asymptotic `RandSeqPolicy` Lower Bounds**:
  - `RandSeqPolicy.thm_max_lower_ennrealQueries_of_maxIndices`,
    `RandSeqPolicy.thm_max_lower_ennrealQueries_iSup_of_maxIndices`,
    `noisyMax_minimax_lower_bound_seq_maxIndices`,
    `thm_max_lower_policy_uniform`, `thm_max_lower_policy_uniform_maxIndices`.
- **Remark 4.1 (line 546)**:
  - `naiveKnockoutErrorBound`, `naiveKnockoutExpectedQueries`,
    `naiveKnockout_error_and_queries_bounds`.
- **Algorithm 6 & Lemma 4.3**:
  - `noisyMaxErrorBound`, `noisyMaxCaseErrorBound`, `noisyMaxErrorBound_le_three_mul_delta`,
    `noisyMaxCaseErrorBound_le_three_mul_delta`, `noisyMax_event_error_union_bound`.
- **Section 4.2.2 Query Analysis, Lemma 4.4, & Theorem 2.4**:
  - `noisyMaxConditionalQueries`, `noisyMaxGoodEventBound`, `noisyMaxBadEventBound`,
    `noisyMaxBadEventProbBound`, `noisyMaxTotalExpectedQueriesBound`.
  - `noisyMaxConditionalQueries_nonneg`, `noisyMaxConditionalQueries_le`,
    `noisyMaxConditionalQueries_le_on_good_event`, `noisyMaxConditionalQueries_le_on_bad_event`.
  - `tendsto_noisyMaxBadEventProbBound_zero`, `tendsto_noisyMaxGoodEventBound_ratio_one`,
    `thm_max_upper_asymptotic_queries`.

## Source correspondence

- `journal_paper.tex`:
  - Section 2.3 (lines 252–258; lines 260–266).
  - Section 4.1 (lines 486–511).
  - Section 4.2 (lines 515–694): Remark 4.1, Algorithm 6, Lemma 4.3,
    and Lemma 4.4.

## Formalization Notes

See `Papers/arxiv_2309_03986/NoisyMaxAlgo.lean` for the empty-$\mathcal{S}$ fallback witness
(`noisyMaxNaiveEmptyPolicy_empty_counterexample`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2309_03986

/-! ### Maximizing-Index Finset (`maxIndices`) API -/

/-- Finset of all maximizing indices $\{i \in \mathrm{Fin}\ n \mid \forall j, x_j \le x_i\}$ of
a vector $x : \mathrm{Fin}\ n \to \mathbb{R}$, encapsulating classical decidability internally so
downstream theorem signatures stay `DecidablePred`-free. -/
noncomputable def maxIndices {n : ℕ} (x : Fin n → ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i : Fin n ↦ ∀ j : Fin n, x j ≤ x i

/-- Membership in `maxIndices x`: $i \in \mathrm{maxIndices}\ x$ iff $x_j \le x_i$ for all
$j \in \mathrm{Fin}\ n$. -/
@[grind =]
theorem mem_maxIndices_iff {n : ℕ} {x : Fin n → ℝ} {i : Fin n} :
    i ∈ maxIndices x ↔ ∀ j : Fin n, x j ≤ x i := by
  unfold maxIndices
  classical
  simp

/-- Equivalence between membership in `maxIndices x` and `IsMaxIndex x i`. -/
theorem mem_maxIndices_iff_isMaxIndex {n : ℕ} {x : Fin n → ℝ} {i : Fin n} :
    i ∈ maxIndices x ↔ IsMaxIndex x i := by
  rw [mem_maxIndices_iff, isMaxIndex_def]

/-- Rewriting `maxIndices x` as `Finset.univ.filter (IsMaxIndex x)` for any decidable predicate
instance. -/
theorem maxIndices_eq_filter_isMaxIndex {n : ℕ} (x : Fin n → ℝ) [DecidablePred (IsMaxIndex x)] :
    maxIndices x = Finset.univ.filter (IsMaxIndex x) := by
  ext i
  simp [mem_maxIndices_iff, isMaxIndex_def]

/-- Rewriting `maxIndices x` as `Finset.univ.filter` of `∀ j, x j ≤ x i` for any decidable
predicate instance. -/
theorem maxIndices_eq_filter {n : ℕ} (x : Fin n → ℝ)
    [DecidablePred fun i : Fin n ↦ ∀ j : Fin n, x j ≤ x i] :
    maxIndices x = Finset.univ.filter fun i : Fin n ↦ ∀ j : Fin n, x j ≤ x i := by
  ext i
  simp [mem_maxIndices_iff]

/-- Any member `i ∈ maxIndices x` bounds all coordinates `x j ≤ x i`. -/
theorem apply_le_of_mem_maxIndices {n : ℕ} {x : Fin n → ℝ} {i : Fin n}
    (hi : i ∈ maxIndices x) (j : Fin n) : x j ≤ x i :=
  mem_maxIndices_iff.mp hi j

/-- Any coordinate `k` with `x i ≤ x k` for some `i ∈ maxIndices x` also lies in `maxIndices x`. -/
theorem mem_maxIndices_of_le {n : ℕ} {x : Fin n → ℝ} {i k : Fin n}
    (hi : i ∈ maxIndices x) (hik : x i ≤ x k) : k ∈ maxIndices x :=
  mem_maxIndices_iff.mpr fun j ↦ (mem_maxIndices_iff.mp hi j).trans hik

/-- All members of `maxIndices x` attain the same value. -/
theorem apply_eq_of_mem_maxIndices {n : ℕ} {x : Fin n → ℝ} {i k : Fin n}
    (hi : i ∈ maxIndices x) (hk : k ∈ maxIndices x) : x i = x k :=
  le_antisymm (mem_maxIndices_iff.mp hk i) (mem_maxIndices_iff.mp hi k)

/-- The canonical argmax `maxIndex x` belongs to `maxIndices x`. -/
theorem maxIndex_mem_maxIndices {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    maxIndex x ∈ maxIndices x :=
  mem_maxIndices_iff_isMaxIndex.mpr (isMaxIndex_maxIndex x)

/-- For $n \ge 1$, `i ∈ maxIndices x` if and only if `x i = x (maxIndex x)`. -/
theorem mem_maxIndices_iff_apply_eq_maxIndex {n : ℕ} [NeZero n] {x : Fin n → ℝ} {i : Fin n} :
    i ∈ maxIndices x ↔ x i = x (maxIndex x) :=
  ⟨fun hi ↦ apply_eq_of_mem_maxIndices hi (maxIndex_mem_maxIndices x),
    fun heq ↦ mem_maxIndices_of_le (maxIndex_mem_maxIndices x) heq.ge⟩

/-- For $n \ge 1$, `maxIndices x` is nonempty. -/
theorem maxIndices_nonempty {n : ℕ} [NeZero n] (x : Fin n → ℝ) : (maxIndices x).Nonempty :=
  ⟨maxIndex x, maxIndex_mem_maxIndices x⟩

/-- Whenever `0 < n`, there exists at least one index in `maxIndices x`. -/
theorem exists_mem_maxIndices {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∃ i : Fin n, i ∈ maxIndices x := by
  let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
  exact maxIndices_nonempty x

/-- On the empty domain `Fin 0`, `maxIndices x = ∅`. -/
@[simp, grind =]
theorem maxIndices_zero (x : Fin 0 → ℝ) : maxIndices x = ∅ := by
  ext i
  exact Fin.elim0 i

/-- A strict maximum index belongs to `maxIndices x`. -/
theorem StrictMaxIndex.mem_maxIndices {n : ℕ} {x : Fin n → ℝ} {i : Fin n}
    (hi : StrictMaxIndex x i) : i ∈ maxIndices x :=
  mem_maxIndices_iff_isMaxIndex.mpr hi.isMaxIndex

/-- Any member of `maxIndices x` equals the strict maximum index `i`. -/
theorem eq_of_strictMaxIndex_of_mem_maxIndices {n : ℕ} {x : Fin n → ℝ} {i a : Fin n}
    (hi : StrictMaxIndex x i) (ha : a ∈ maxIndices x) : a = i := by
  by_contra hne
  linarith [(strictMaxIndex_def x i).mp hi a hne, mem_maxIndices_iff.mp ha i]

/-- When `i` is a strict maximum index of `x`, `maxIndices x = {i}`. -/
theorem maxIndices_eq_singleton_of_strictMaxIndex {n : ℕ} {x : Fin n → ℝ} {i : Fin n}
    (hi : StrictMaxIndex x i) : maxIndices x = {i} := by
  ext a
  rw [Finset.mem_singleton]
  exact ⟨eq_of_strictMaxIndex_of_mem_maxIndices hi, fun h ↦ h ▸ hi.mem_maxIndices⟩

/-- When `x : Fin n → ℝ` ($n \ge 1$) is injective, `maxIndices x = {maxIndex x}`. -/
theorem maxIndices_eq_singleton_of_injective {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : Function.Injective x) : maxIndices x = {maxIndex x} :=
  maxIndices_eq_singleton_of_strictMaxIndex (strictMaxIndex_maxIndex_of_injective hx)

/-- Summing `f` over `maxIndices x` evaluates to `f i` when `StrictMaxIndex x i`. -/
theorem sum_maxIndices_eq_of_strictMaxIndex {n : ℕ} {β : Type*} [AddCommMonoid β]
    {x : Fin n → ℝ} {i : Fin n} (hi : StrictMaxIndex x i) (f : Fin n → β) :
    ∑ a ∈ maxIndices x, f a = f i := by
  rw [maxIndices_eq_singleton_of_strictMaxIndex hi, Finset.sum_singleton]

/-- Summing `f` over `maxIndices x` evaluates to `f (maxIndex x)` when `x` is injective. -/
theorem sum_maxIndices_eq_of_injective {n : ℕ} [NeZero n] {β : Type*} [AddCommMonoid β]
    {x : Fin n → ℝ} (hx : Function.Injective x) (f : Fin n → β) :
    ∑ a ∈ maxIndices x, f a = f (maxIndex x) :=
  sum_maxIndices_eq_of_strictMaxIndex (strictMaxIndex_maxIndex_of_injective hx) f

/-- Bounding a `RandSeqPolicy`'s `errorProb` against a strict maximizer `i` from a lower bound on
its total probability mass over `maxIndices x`. -/
theorem RandSeqPolicy.errorProb_le_of_strictMaxIndex_of_sum_maxIndices_ge
    {Ω Q : Type*} [MeasurableSpace Ω] {n : ℕ}
    (pol : RandSeqPolicy Ω Q (Fin n)) {ν : Q → ℝ} {x : Fin n → ℝ} {i : Fin n}
    (hi : StrictMaxIndex x i) {ε : ℝ}
    (hge : 1 - ε ≤ ∑ a ∈ maxIndices x, pol.outputProb ν a) :
    pol.errorProb ν i ≤ ε := by
  rw [sum_maxIndices_eq_of_strictMaxIndex hi] at hge
  rw [pol.errorProb_def]
  linarith

private lemma randSeqPolicy_tendsto_evalTree_outputProb {Ω Q α : Type*} [MeasurableSpace Ω]
    [Countable Q] [Countable α] [DecidableEq α] (pol : RandSeqPolicy Ω Q α)
    {ν : Q → ℝ} (hν : ∀ q, ν q ∈ Set.Icc 0 1) (a : α) :
    Tendsto (fun n : ℕ ↦ ∫ ω, ((pol.strategy ω).evalTree n).outputProb ν (some a) ∂pol.μ)
      atTop (nhds (pol.outputProb ν a)) := by
  have hmeas : ∀ n : ℕ,
      Measurable (fun ω ↦ ((pol.strategy ω).evalTree n).outputProb ν (some a)) := fun n ↦ by
    simp_rw [SeqStrategy.evalTree_def]
    exact pol.measurable_evalTreeAux_outputProb ν (some a) n []
  have hconv : Tendsto
      (fun n : ℕ ↦ ∫ ω, ((pol.strategy ω).evalTree n).outputProb ν (some a) ∂pol.μ)
      atTop (nhds (∫ ω, (pol.strategy ω).outputProb ν a ∂pol.μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (hmeas n).aestronglyMeasurable) (integrable_const (1 : ℝ))
      (fun n ↦ Eventually.of_forall fun ω ↦ ?_)
      (Eventually.of_forall fun ω ↦ (pol.strategy ω).tendsto_evalTree_outputProb hν a)
    rw [Real.norm_of_nonneg (((pol.strategy ω).evalTree n).outputProb_nonneg hν (some a))]
    exact ((pol.strategy ω).evalTree n).outputProb_le_one hν (some a)
  have hint_eq : ∫ ω, (pol.strategy ω).outputProb ν a ∂pol.μ = pol.outputProb ν a := by
    have hmeas_out : Measurable (fun ω ↦ (pol.strategy ω).outputProb ν a) := by
      simp_rw [SeqStrategy.outputProb_def]
      exact (pol.measurable_strategy_ennrealOutputProb ν a).ennreal_toReal
    have hint_out : Integrable (fun ω ↦ (pol.strategy ω).outputProb ν a) pol.μ := by
      refine Integrable.of_bound hmeas_out.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg ((pol.strategy ω).outputProb_nonneg ν a)]
      exact (pol.strategy ω).outputProb_le_one hν a
    have hofReal :
        ENNReal.ofReal (∫ ω, (pol.strategy ω).outputProb ν a ∂pol.μ) =
          pol.ennrealOutputProb ν a := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_out
        (Eventually.of_forall fun ω ↦ (pol.strategy ω).outputProb_nonneg ν a),
        RandSeqPolicy.ennrealOutputProb_def]
      refine lintegral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      exact (pol.strategy ω).ofReal_outputProb hν a
    have h_nn : 0 ≤ ∫ ω, (pol.strategy ω).outputProb ν a ∂pol.μ :=
      integral_nonneg fun ω ↦ (pol.strategy ω).outputProb_nonneg ν a
    rw [← ENNReal.toReal_ofReal h_nn, hofReal, RandSeqPolicy.outputProb_def]
  exact hint_eq ▸ hconv

/-- For any randomized sequential policy `pol` and any query environment $\nu : Q \to [0, 1]$,
the output probabilities summed over any finite subset $s \subseteq \alpha$ are at most $1$. -/
theorem RandSeqPolicy.sum_finset_outputProb_le_one {Ω Q α : Type*} [MeasurableSpace Ω]
    [Countable Q] [Countable α] [DecidableEq α] (pol : RandSeqPolicy Ω Q α)
    {ν : Q → ℝ} (hν : ∀ q, ν q ∈ Set.Icc 0 1) (s : Finset α) :
    ∑ a ∈ s, pol.outputProb ν a ≤ 1 := by
  have htend :
      Tendsto
        (fun n : ℕ ↦ ∑ a ∈ s, ∫ ω, ((pol.strategy ω).evalTree n).outputProb ν (some a) ∂pol.μ)
        atTop (nhds (∑ a ∈ s, pol.outputProb ν a)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (randSeqPolicy_tendsto_evalTree_outputProb pol hν a).add ih
  have htrunc : ∀ n : ℕ,
      (∑ a ∈ s, ∫ ω, ((pol.strategy ω).evalTree n).outputProb ν (some a) ∂pol.μ) ≤ 1 :=
    fun n ↦ by
      have hint : ∀ a ∈ s,
          Integrable (fun ω ↦ ((pol.strategy ω).evalTree n).outputProb ν (some a)) pol.μ :=
        fun a _ ↦ by
          have hmeas :
              Measurable (fun ω ↦ ((pol.strategy ω).evalTree n).outputProb ν (some a)) := by
            simp_rw [SeqStrategy.evalTree_def]
            exact pol.measurable_evalTreeAux_outputProb ν (some a) n []
          refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ ?_)
          rw [Real.norm_of_nonneg (((pol.strategy ω).evalTree n).outputProb_nonneg hν (some a))]
          exact ((pol.strategy ω).evalTree n).outputProb_le_one hν (some a)
      have hpt : ∀ ω : Ω,
          (∑ a ∈ s, ((pol.strategy ω).evalTree n).outputProb ν (some a)) ≤ 1 := fun ω ↦ by
        let T : QueryTree Q (Option α) := (pol.strategy ω).evalTree n
        change (∑ a ∈ s, T.outputProb ν (some a)) ≤ 1
        simp_rw [QueryTree.outputProb_def]
        rw [Finset.sum_comm, ← T.sum_prob_eq_one ν]
        refine Finset.sum_le_sum fun ω' _ ↦ ?_
        have hprob_nn : 0 ≤ T.prob ν ω' := T.prob_nonneg hν ω'
        cases h_out : T.output ω' with
        | none => simp [hprob_nn]
        | some b =>
          have hite : ∀ a ∈ s,
              (if (some b : Option α) = some a then T.prob ν ω' else 0) =
                if b = a then T.prob ν ω' else 0 := fun a _ ↦ by
            simp only [Option.some.injEq]
          rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq s b (fun _ ↦ T.prob ν ω')]
          split_ifs <;> linarith
      rw [← integral_finsetSum s hint]
      refine (integral_mono (integrable_finsetSum s hint) (integrable_const (1 : ℝ)) hpt).trans_eq
        ?_
      simp
  exact le_of_tendsto htend (Eventually.of_forall htrunc)

/-- Sample complexity lower bound in `ℝ≥0∞` at any injective input `x` when `pol` achieves total
mass at least `1 - δ` over `maxIndices y` on every input `y : Fin n → ℝ`. -/
theorem RandSeqPolicy.thm_max_lower_ennrealQueries_of_maxIndices {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (hn : 2 ≤ n) (pol : RandSeqPolicy Ω (Fin n × Fin n) (Fin n))
    {p δ : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2) (hδ0 : 0 < δ)
    (herr : ∀ y : Fin n → ℝ, 1 - δ ≤ ∑ a ∈ maxIndices y, pol.outputProb (maxQueryEnv p y) a)
    {x : Fin n → ℝ} (hx : Function.Injective x) :
    ENNReal.ofReal (((n : ℝ) - 1) * Real.log (1 / (4 * δ)) / bscKL p) ≤
      pol.ennrealExpectedTotalQueries (maxQueryEnv p x) := by
  let _ : NeZero n := ⟨by omega⟩
  refine pol.thm_max_lower_ennrealQueries_of_injective hn hp0 hp12 hδ0 ?_ hx
  intro y hy
  exact pol.errorProb_le_of_strictMaxIndex_of_sum_maxIndices_ge
    (strictMaxIndex_maxIndex_of_injective hy) (herr y)

/-- Worst-case sample complexity lower bound in `ℝ≥0∞` over all inputs `x : Fin n → ℝ` when
`pol` achieves total mass at least `1 - δ` over `maxIndices y` on every input `y : Fin n → ℝ`. -/
theorem RandSeqPolicy.thm_max_lower_ennrealQueries_iSup_of_maxIndices {Ω : Type*}
    [MeasurableSpace Ω]
    {n : ℕ} (hn : 2 ≤ n) (pol : RandSeqPolicy Ω (Fin n × Fin n) (Fin n))
    {p δ : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2) (hδ0 : 0 < δ)
    (herr : ∀ y : Fin n → ℝ, 1 - δ ≤ ∑ a ∈ maxIndices y, pol.outputProb (maxQueryEnv p y) a) :
    ENNReal.ofReal (((n : ℝ) - 1) * Real.log (1 / (4 * δ)) / bscKL p) ≤
      ⨆ x : Fin n → ℝ, pol.ennrealExpectedTotalQueries (maxQueryEnv p x) := by
  let _ : NeZero n := ⟨by omega⟩
  exact le_iSup_of_le (maxBaseSeq n)
    (pol.thm_max_lower_ennrealQueries_of_maxIndices hn hp0 hp12 hδ0 herr
      (strictMono_maxBaseSeq n).injective)

/-- Explicit minimax lower bound for `RandSeqPolicy` where correctness on tied inputs is measured
via the total output probability mass over `maxIndices x`: for $n \ge 2$, $p \in (0, 1/2)$, and
worst-case expected query budget $m \ge 0$, the minimax worst-case failure probability
$\inf_{\mathrm{pol}} \sup_{\mathbf{x} \in \mathbb{R}^n}
(1 - \sum_{a \in \mathrm{maxIndices}(\mathbf{x})}
\mathbb{P}_{\mathbf{x}}^{\mathrm{pol}}(\hat{\mu} = a))$ is at least
$\frac{1}{4}\exp(-\frac{m \cdot D_{\mathsf{KL}}(p \| 1-p)}{n - 1})$. -/
theorem noisyMax_minimax_lower_bound_seq_maxIndices {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {p m : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2) (hm0 : 0 ≤ m) :
    let S : Set ℝ :=
      {r : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω)
        (pol : RandSeqPolicy Ω (Fin n × Fin n) (Fin n)),
        (∀ x : Fin n → ℝ,
          pol.ennrealExpectedTotalQueries (maxQueryEnv p x) ≠ ⊤ ∧
          pol.expectedTotalQueries (maxQueryEnv p x) ≤ m) ∧
          r = ⨆ x : Fin n → ℝ, (1 - ∑ a ∈ maxIndices x, pol.outputProb (maxQueryEnv p x) a)}
    S.Nonempty ∧ BddBelow S ∧
      (1 / 4) * Real.exp (-(m * bscKL p / ((n : ℝ) - 1))) ≤ sInf S := by
  intro S
  have hp1 : p < 1 := by linarith
  have hν : ∀ (x : Fin n → ℝ) (q : Fin n × Fin n), maxQueryEnv p x q ∈ Set.Icc 0 1 :=
    fun x _ ↦ by rw [maxQueryEnv_def]; exact bscBitParam_mem_Icc hp0.le hp1.le _
  have hS_ne : S.Nonempty := by
    let s0 : SeqStrategy (Fin n × Fin n) (Fin n) := ⟨fun _ ↦ Sum.inr (0 : Fin n)⟩
    let pol0 : RandSeqPolicy (Fin 2) (Fin n × Fin n) (Fin n) :=
      { μ := (PMF.ofFintype (fun _ : Fin 2 ↦ (2⁻¹ : ℝ≥0∞))
          (by simp [ENNReal.mul_inv_cancel])).toMeasure
        isProb := PMF.toMeasure.isProbabilityMeasure _
        strategy := fun _ ↦ s0
        measurable_step := fun _ _ ↦ MeasurableSet.of_discrete }
    refine ⟨⨆ x : Fin n → ℝ, (1 - ∑ a ∈ maxIndices x, pol0.outputProb (maxQueryEnv p x) a),
      Fin 2, inferInstance, pol0, fun x ↦ ?_, rfl⟩
    have htend :
        Tendsto (fun k : ℕ ↦ (s0.evalTree k).expectedTotalQueries (maxQueryEnv p x))
          atTop (nhds 0) := by
      have heq :
          (fun k : ℕ ↦ (s0.evalTree k).expectedTotalQueries (maxQueryEnv p x)) = fun _ ↦ 0 := by
        ext k
        cases k with
        | zero => simp [SeqStrategy.evalTree_def]
        | succ k => rw [SeqStrategy.evalTree_def, SeqStrategy.evalTreeAux_succ]; simp [s0]
      rw [heq]
      exact tendsto_const_nhds
    have hfin0 : pol0.ennrealExpectedTotalQueries (maxQueryEnv p x) = 0 := by
      rw [RandSeqPolicy.ennrealExpectedTotalQueries_def]
      dsimp only [pol0]
      rw [lintegral_const, measure_univ, mul_one,
        s0.ennrealExpectedTotalQueries_eq_of_tendsto (hν x) htend, ENNReal.ofReal_zero]
    have hq0 : pol0.expectedTotalQueries (maxQueryEnv p x) = 0 := by
      rw [RandSeqPolicy.expectedTotalQueries_def, hfin0, ENNReal.toReal_zero]
    exact ⟨by rw [hfin0]; exact ENNReal.zero_ne_top, by rw [hq0]; exact hm0⟩
  have hS_bdd : BddBelow S := by
    refine ⟨0, fun r hr ↦ ?_⟩
    rcases hr with ⟨Ω, _, pol, _, rfl⟩
    let f : (Fin n → ℝ) → ℝ :=
      fun x ↦ 1 - ∑ a ∈ maxIndices x, pol.outputProb (maxQueryEnv p x) a
    have hbdd : BddAbove (Set.range f) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨x, rfl⟩
      have hnn : 0 ≤ ∑ a ∈ maxIndices x, pol.outputProb (maxQueryEnv p x) a :=
        Finset.sum_nonneg fun a _ ↦ pol.outputProb_nonneg _ a
      dsimp only [f]
      linarith
    have hf0 : 0 ≤ f (maxBaseSeq n) := by
      have hle := pol.sum_finset_outputProb_le_one (hν (maxBaseSeq n)) (maxIndices (maxBaseSeq n))
      dsimp only [f]
      linarith
    exact hf0.trans (le_ciSup hbdd (maxBaseSeq n))
  refine ⟨hS_ne, hS_bdd, le_csInf hS_ne fun r hr ↦ ?_⟩
  rcases hr with ⟨Ω, _, pol, hpol, rfl⟩
  let f : (Fin n → ℝ) → ℝ :=
    fun x ↦ 1 - ∑ a ∈ maxIndices x, pol.outputProb (maxQueryEnv p x) a
  have hbdd : BddAbove (Set.range f) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hnn : 0 ≤ ∑ a ∈ maxIndices x, pol.outputProb (maxQueryEnv p x) a :=
      Finset.sum_nonneg fun a _ ↦ pol.outputProb_nonneg _ a
    dsimp only [f]
    linarith
  obtain ⟨x, hx_inj, hx_lb⟩ := pol.thm_max_lower_errorProb hn hp0 hp12
    (hpol (maxBaseSeq n)).left (hpol (maxBaseSeq n)).right
  rw [RandSeqPolicy.errorProb_def,
    ← sum_maxIndices_eq_of_injective hx_inj (fun a ↦ pol.outputProb (maxQueryEnv p x) a)]
    at hx_lb
  exact hx_lb.trans (le_ciSup hbdd x)

/-- **Uniform $(1 - \varepsilon)$ Theorem 2.3 Lower Bound for Arbitrary `RandSeqPolicy`**:
for any $p \in (0, 1/2)$, $n_k \to \infty$, $\delta_k \to 0^+$ (eventually positive), and
$\varepsilon > 0$, eventually every unbounded randomized adaptive sequential policy `pol` achieving
error probability at most $\delta_k$ on every injective input $y : \mathrm{Fin}\ (n_k) \to
\mathbb{R}$ requires expected total queries at least
$(1 - \varepsilon) \frac{n_k \log(1 / \delta_k)}{D_{\mathsf{KL}}(p \| 1-p)}$
both on every injective input $x$ (in `ℝ≥0∞` and, when finite, in `ℝ`) and in worst-case
supremum over all inputs $x : \mathrm{Fin}\ (n_k) \to \mathbb{R}$. -/
theorem thm_max_lower_policy_uniform {Ω : Type*} {p : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2)
    {n : ℕ → ℕ} (hn_tendsto : Tendsto n atTop atTop)
    {δ : ℕ → ℝ} (hδ0 : ∀ᶠ k in atTop, 0 < δ k) (hδ_lim : Tendsto δ atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ [NeZero (n k)] [MeasurableSpace Ω]
      (pol : RandSeqPolicy Ω (Fin (n k) × Fin (n k)) (Fin (n k))),
      (∀ y : Fin (n k) → ℝ, Function.Injective y →
        pol.errorProb (maxQueryEnv p y) (maxIndex y) ≤ δ k) →
      (∀ x : Fin (n k) → ℝ, Function.Injective x →
        ENNReal.ofReal ((1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / bscKL p)) ≤
          pol.ennrealExpectedTotalQueries (maxQueryEnv p x) ∧
        (pol.ennrealExpectedTotalQueries (maxQueryEnv p x) ≠ ⊤ →
          (1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / bscKL p) ≤
            pol.expectedTotalQueries (maxQueryEnv p x))) ∧
      ENNReal.ofReal ((1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / bscKL p)) ≤
        ⨆ x : Fin (n k) → ℝ, pol.ennrealExpectedTotalQueries (maxQueryEnv p x) := by
  have hn_inv : Tendsto (fun k : ℕ ↦ 1 - ((n k : ℝ))⁻¹) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn_tendsto))
  have hlog_inv_zero := tendsto_inv_log_one_div_zero hδ0 hδ_lim
  have hlog4 :
      Tendsto (fun k : ℕ ↦ Real.log (1 / (4 * δ k)) / Real.log (1 / δ k)) atTop (nhds 1) := by
    have h1 :
        Tendsto (fun k : ℕ ↦ 1 - Real.log 4 * (Real.log (1 / δ k))⁻¹) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hlog_inv_zero.const_mul (Real.log 4))
    refine h1.congr' ?_
    filter_upwards [hδ0, hδ_lim.eventually (gt_mem_nhds zero_lt_one)] with k hk0 hk1
    have hlog_ne : Real.log (1 / δ k) ≠ 0 := (Real.log_pos ((one_lt_div hk0).mpr hk1)).ne'
    have hlog_4δ : Real.log (1 / (4 * δ k)) = Real.log (1 / δ k) - Real.log 4 := by
      rw [show 1 / (4 * δ k) = (1 / δ k) / 4 by ring,
        Real.log_div (one_div_pos.mpr hk0).ne' (by norm_num)]
    rw [hlog_4δ]; field_simp [hlog_ne]
  have hrat :
      Tendsto
        (fun k : ℕ ↦ (1 - ((n k : ℝ))⁻¹) * (Real.log (1 / (4 * δ k)) / Real.log (1 / δ k)))
        atTop (nhds 1) := by
    simpa using hn_inv.mul hlog4
  filter_upwards [hn_tendsto.eventually_ge_atTop 2, hδ0,
    hδ_lim.eventually (gt_mem_nhds zero_lt_one),
    hrat.eventually (lt_mem_nhds (by linarith : 1 - ε < (1 : ℝ)))] with
    k hnk hk0 hk1 hlt _ _ pol herr
  have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkl_pos : 0 < bscKL p := bscKL_pos hp0 hp12
  have hlog_pos : 0 < Real.log (1 / δ k) := Real.log_pos ((one_lt_div hk0).mpr hk1)
  have hmul : (1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / bscKL p) ≤
      ((n k : ℝ) - 1) * Real.log (1 / (4 * δ k)) / bscKL p := by
    have hm := mul_le_mul_of_nonneg_right hlt.le
      (div_nonneg (mul_nonneg hn_pos.le hlog_pos.le) hkl_pos.le)
    refine hm.trans_eq ?_
    field_simp [hn_pos.ne', hlog_pos.ne', hkl_pos.ne']
  have hof : ENNReal.ofReal ((1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / bscKL p)) ≤
      ENNReal.ofReal (((n k : ℝ) - 1) * Real.log (1 / (4 * δ k)) / bscKL p) :=
    ENNReal.ofReal_le_ofReal hmul
  refine ⟨fun x hx ↦ ?_,
    hof.trans (pol.thm_max_lower_ennrealQueries_iSup_all hnk hp0 hp12 hk0 herr)⟩
  have he : ENNReal.ofReal ((1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / bscKL p)) ≤
      pol.ennrealExpectedTotalQueries (maxQueryEnv p x) :=
    hof.trans (pol.thm_max_lower_ennrealQueries_of_injective hnk hp0 hp12 hk0 herr hx)
  refine ⟨he, fun hfin ↦ ?_⟩
  rw [RandSeqPolicy.expectedTotalQueries_def]
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp he

/-- **Uniform $(1 - \varepsilon)$ Theorem 2.3 Lower Bound under Tied-Input `maxIndices` Mass**:
same uniform $(1 - \varepsilon)$ expected-query lower bound as `thm_max_lower_policy_uniform`,
requiring only that the total output probability mass over `maxIndices y` is at least $1 - \delta_k$
on every input $y : \mathrm{Fin}\ (n_k) \to \mathbb{R}$. -/
theorem thm_max_lower_policy_uniform_maxIndices {Ω : Type*} {p : ℝ}
    (hp0 : 0 < p) (hp12 : p < 1 / 2)
    {n : ℕ → ℕ} (hn_tendsto : Tendsto n atTop atTop)
    {δ : ℕ → ℝ} (hδ0 : ∀ᶠ k in atTop, 0 < δ k) (hδ_lim : Tendsto δ atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ [MeasurableSpace Ω]
      (pol : RandSeqPolicy Ω (Fin (n k) × Fin (n k)) (Fin (n k))),
      (∀ y : Fin (n k) → ℝ,
        1 - δ k ≤ ∑ a ∈ maxIndices y, pol.outputProb (maxQueryEnv p y) a) →
      (∀ x : Fin (n k) → ℝ, Function.Injective x →
        ENNReal.ofReal ((1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / bscKL p)) ≤
          pol.ennrealExpectedTotalQueries (maxQueryEnv p x) ∧
        (pol.ennrealExpectedTotalQueries (maxQueryEnv p x) ≠ ⊤ →
          (1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / bscKL p) ≤
            pol.expectedTotalQueries (maxQueryEnv p x))) ∧
      ENNReal.ofReal ((1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / bscKL p)) ≤
        ⨆ x : Fin (n k) → ℝ, pol.ennrealExpectedTotalQueries (maxQueryEnv p x) := by
  filter_upwards [thm_max_lower_policy_uniform hp0 hp12 hn_tendsto hδ0 hδ_lim hε,
    hn_tendsto.eventually_ge_atTop 1] with k hk hk1 _ pol herr
  let _ : NeZero (n k) := ⟨by omega⟩
  exact hk pol fun y hy ↦ pol.errorProb_le_of_strictMaxIndex_of_sum_maxIndices_ge
    (strictMaxIndex_maxIndex_of_injective hy) (herr y)

/-! ### Section 4.2: Remark 4.1, Algorithm 6 (`NoisyMax`), and Lemma 4.3 (Error Analysis) -/

/-- Union-bound error probability of the naive $(n - 1)$-comparison knockout procedure using
`\textsc{NoisyCompare}` with per-comparison tolerance $\frac{\delta}{n - 1}$
(Remark 4.1, Section 4.2, line 546). -/
noncomputable def naiveKnockoutErrorBound (n : ℕ) (δ p : ℝ) : ℝ :=
  ((n - 1 : ℕ) : ℝ) * checkBitErrorProb (δ / ((n - 1 : ℕ) : ℝ)) p

/-- Definitional unfolding of `naiveKnockoutErrorBound`. -/
theorem naiveKnockoutErrorBound_def (n : ℕ) (δ p : ℝ) :
    naiveKnockoutErrorBound n δ p =
      ((n - 1 : ℕ) : ℝ) * checkBitErrorProb (δ / ((n - 1 : ℕ) : ℝ)) p := (rfl)

/-- Expected total number of queries made by the naive $(n - 1)$-comparison knockout procedure
using `\textsc{NoisyCompare}` with per-comparison tolerance $\frac{\delta}{n - 1}$
(Remark 4.1, Section 4.2, line 546). -/
noncomputable def naiveKnockoutExpectedQueries (n : ℕ) (δ p : ℝ) : ℝ :=
  ((n - 1 : ℕ) : ℝ) * checkBitExpectedQueries (δ / ((n - 1 : ℕ) : ℝ)) p

/-- Definitional unfolding of `naiveKnockoutExpectedQueries`. -/
theorem naiveKnockoutExpectedQueries_def (n : ℕ) (δ p : ℝ) :
    naiveKnockoutExpectedQueries n δ p =
      ((n - 1 : ℕ) : ℝ) * checkBitExpectedQueries (δ / ((n - 1 : ℕ) : ℝ)) p := (rfl)

/-- **Remark 4.1 (Naive $(n - 1)$-Comparison Knockout Baseline, Section 4.2, line 546)**:
for $n \ge 2$, $\delta \in (0, 1/2)$, and $p \in (0, 1/2)$, applying `\textsc{NoisyCompare}`
$n - 1$ times with tolerance $\frac{\delta}{n - 1}$ guarantees overall error probability at most
$\delta$, with expected number of queries at most
$$\frac{(n - 1)\log((n - 1)/\delta)}{D_{\mathsf{KL}}(p \| 1-p)} + \frac{n - 1}{1 - 2p}
  \le \frac{n\log(n/\delta)}{D_{\mathsf{KL}}(p \| 1-p)} + \frac{n}{1 - 2p}.$$ -/
theorem naiveKnockout_error_and_queries_bounds {n : ℕ} (hn : 2 ≤ n) {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2) :
    0 ≤ naiveKnockoutErrorBound n δ p ∧
    naiveKnockoutErrorBound n δ p ≤ δ ∧
    0 ≤ naiveKnockoutExpectedQueries n δ p ∧
    naiveKnockoutExpectedQueries n δ p ≤
      ((n - 1 : ℕ) : ℝ) * Real.log (((n - 1 : ℕ) : ℝ) / δ) / bscKL p +
        ((n - 1 : ℕ) : ℝ) / (1 - 2 * p) ∧
    naiveKnockoutExpectedQueries n δ p ≤
      (n : ℝ) * Real.log ((n : ℝ) / δ) / bscKL p + (n : ℝ) / (1 - 2 * p) := by
  have hn1_nat : 1 ≤ n - 1 := by omega
  have hn1_ge1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hn1_nat
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := zero_lt_one.trans_le hn1_ge1
  have hn1_le_n : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  have htol_pos : 0 < δ / ((n - 1 : ℕ) : ℝ) := div_pos hδ0 hn1_pos
  have htol_lt12 : δ / ((n - 1 : ℕ) : ℝ) < 1 / 2 :=
    (div_le_self hδ0.le hn1_ge1).trans_lt hδ12
  obtain ⟨hcb_nn, hcb_err, hcb_qnn, hcb_q1, hcb_q2, _⟩ :=
    checkBit_error_and_queries_bounds htol_pos htol_lt12 hp0 hp12
  have herr_nn : 0 ≤ naiveKnockoutErrorBound n δ p := mul_nonneg hn1_pos.le hcb_nn
  have herr_le : naiveKnockoutErrorBound n δ p ≤ δ := by
    calc naiveKnockoutErrorBound n δ p
      _ ≤ ((n - 1 : ℕ) : ℝ) * (δ / ((n - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hcb_err hn1_pos.le
      _ = δ := mul_div_cancel₀ δ hn1_pos.ne'
  have hq_nn : 0 ≤ naiveKnockoutExpectedQueries n δ p := mul_nonneg hn1_pos.le hcb_qnn
  have hq_le1 :
      naiveKnockoutExpectedQueries n δ p ≤
        ((n - 1 : ℕ) : ℝ) * Real.log (((n - 1 : ℕ) : ℝ) / δ) / bscKL p +
          ((n - 1 : ℕ) : ℝ) / (1 - 2 * p) := by
    have hstep := mul_le_mul_of_nonneg_left (hcb_q1.trans hcb_q2) hn1_pos.le
    rw [one_div_div] at hstep
    calc naiveKnockoutExpectedQueries n δ p
      _ ≤ ((n - 1 : ℕ) : ℝ) *
            (Real.log (((n - 1 : ℕ) : ℝ) / δ) / bscKL p + 1 / (1 - 2 * p)) := hstep
      _ = ((n - 1 : ℕ) : ℝ) * Real.log (((n - 1 : ℕ) : ℝ) / δ) / bscKL p +
            ((n - 1 : ℕ) : ℝ) / (1 - 2 * p) := by ring
  have hq_le2 :
      naiveKnockoutExpectedQueries n δ p ≤
        (n : ℝ) * Real.log ((n : ℝ) / δ) / bscKL p + (n : ℝ) / (1 - 2 * p) := by
    have hkl_pos : 0 < bscKL p := bscKL_pos hp0 hp12
    have h12_pos : 0 < 1 - 2 * p := by linarith
    have hlog_nn : 0 ≤ Real.log (((n - 1 : ℕ) : ℝ) / δ) :=
      Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
    have hlog_le : Real.log (((n - 1 : ℕ) : ℝ) / δ) ≤ Real.log ((n : ℝ) / δ) :=
      Real.log_le_log (div_pos hn1_pos hδ0) (div_le_div_of_nonneg_right hn1_le_n hδ0.le)
    refine hq_le1.trans (add_le_add ?_ ?_)
    · exact div_le_div_of_nonneg_right
        (mul_le_mul hn1_le_n hlog_le hlog_nn (Nat.cast_nonneg n)) hkl_pos.le
    · exact div_le_div_of_nonneg_right hn1_le_n h12_pos.le
  exact ⟨herr_nn, herr_le, hq_nn, hq_le1, hq_le2⟩

/-- Three-stage error probability bound for Algorithm 6 (`\textsc{NoisyMax}`, Lemma 4.3, lines
620–626):
where $s = |\mathcal{S}|$ is the size of the sampled subset $\mathbf{y}$ in Line 5 and
$t = |\mathcal{T}|$ is the size of the filtered candidate set $\mathbf{z}$ in Line 10. -/
noncomputable def noisyMaxErrorBound (s t : ℕ) (δ p : ℝ) : ℝ :=
  tournamentMaxErrorBound s δ p + checkBitErrorProb δ p + tournamentMaxErrorBound t δ p

/-- Definitional unfolding of `noisyMaxErrorBound`. -/
theorem noisyMaxErrorBound_def (s t : ℕ) (δ p : ℝ) :
    noisyMaxErrorBound s t δ p =
      tournamentMaxErrorBound s δ p + checkBitErrorProb δ p + tournamentMaxErrorBound t δ p :=
  (rfl)

/-- Case-split conditional error bound in the proof of Lemma 4.3 (Section 4.2.1, lines 625–627):
when $x^* \in \mathcal{S}$ (`xStarInS = true`),
$\mathbb{P}(\mathcal{E}_2 \mid \mathcal{E}_1^c) = 0$;
when $x^* \in \mathcal{S}^c$ (`xStarInS = false`),
$\mathbb{P}(\mathcal{E}_2 \mid \mathcal{E}_1^c) \le \mathrm{checkBitErrorProb}\ \delta\ p$. -/
noncomputable def noisyMaxCaseErrorBound (xStarInS : Bool) (s t : ℕ) (δ p : ℝ) : ℝ :=
  tournamentMaxErrorBound s δ p +
    (if xStarInS then 0 else checkBitErrorProb δ p) +
    tournamentMaxErrorBound t δ p

/-- Definitional unfolding of `noisyMaxCaseErrorBound`. -/
theorem noisyMaxCaseErrorBound_def (xStarInS : Bool) (s t : ℕ) (δ p : ℝ) :
    noisyMaxCaseErrorBound xStarInS s t δ p =
      tournamentMaxErrorBound s δ p +
        (if xStarInS then 0 else checkBitErrorProb δ p) +
        tournamentMaxErrorBound t δ p := (rfl)

/-- **Lemma 4.3 (Error probability of `\textsc{NoisyMax}`)**:
for all candidate subset sizes $s, t \in \mathbb{N}$, $\delta \in (0, 1/2)$, and $p \in (0, 1/2)$,
$$0 \le \mathrm{noisyMaxErrorBound}\ s\ t\ \delta\ p \le 3\delta.$$ -/
theorem noisyMaxErrorBound_le_three_mul_delta (s t : ℕ) {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2) :
    0 ≤ noisyMaxErrorBound s t δ p ∧
    noisyMaxErrorBound s t δ p ≤ 3 * δ := by
  obtain ⟨hs_nn, hs_err, _⟩ := tournamentMax_error_and_queries_bounds s hδ0 hδ12 hp0 hp12
  obtain ⟨hcb_nn, hcb_err, _⟩ := checkBit_error_and_queries_bounds hδ0 hδ12 hp0 hp12
  obtain ⟨ht_nn, ht_err, _⟩ := tournamentMax_error_and_queries_bounds t hδ0 hδ12 hp0 hp12
  rw [noisyMaxErrorBound_def]
  exact ⟨by linarith, by linarith⟩

/-- Both cases $x^* \in \mathcal{S}$ and $x^* \in \mathcal{S}^c$ in the proof of Lemma 4.3
(Section 4.2.1, lines 625–627) are bounded above by `noisyMaxErrorBound s t δ p ≤ 3 * δ`, with
the $x^* \in \mathcal{S}$ case satisfying the tighter bound $2\delta$. -/
theorem noisyMaxCaseErrorBound_le_three_mul_delta (xStarInS : Bool) (s t : ℕ) {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2) :
    0 ≤ noisyMaxCaseErrorBound xStarInS s t δ p ∧
    noisyMaxCaseErrorBound xStarInS s t δ p ≤ noisyMaxErrorBound s t δ p ∧
    noisyMaxCaseErrorBound xStarInS s t δ p ≤ 3 * δ ∧
    noisyMaxCaseErrorBound true s t δ p ≤ 2 * δ := by
  obtain ⟨hs_nn, hs_err, _⟩ := tournamentMax_error_and_queries_bounds s hδ0 hδ12 hp0 hp12
  obtain ⟨hcb_nn, hcb_err, _⟩ := checkBit_error_and_queries_bounds hδ0 hδ12 hp0 hp12
  obtain ⟨ht_nn, ht_err, _⟩ := tournamentMax_error_and_queries_bounds t hδ0 hδ12 hp0 hp12
  have htot := noisyMaxErrorBound_le_three_mul_delta s t hδ0 hδ12 hp0 hp12
  have hle : noisyMaxCaseErrorBound xStarInS s t δ p ≤ noisyMaxErrorBound s t δ p := by
    rw [noisyMaxCaseErrorBound_def, noisyMaxErrorBound_def]
    cases xStarInS <;> simp [hcb_nn]
  have hnn : 0 ≤ noisyMaxCaseErrorBound xStarInS s t δ p := by
    rw [noisyMaxCaseErrorBound_def]
    cases xStarInS
    · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
    · simp only [↓reduceIte]; linarith
  refine ⟨hnn, hle, hle.trans htot.right, ?_⟩
  rw [noisyMaxCaseErrorBound_def]
  simp only [↓reduceIte, add_zero]
  linarith

/-- Measure-theoretic 3-event decomposition in the proof of Lemma 4.3 (Section 4.2.1, line 624):
if the overall error event $\mathcal{E}$ is contained in
$\mathcal{E}_1 \cup (\mathcal{E}_1^c \cap \mathcal{E}_2) \cup \mathcal{E}_3$, then
$\mathbb{P}(\mathcal{E}) \le \mathbb{P}(\mathcal{E}_1) +
  \mathbb{P}(\mathcal{E}_1^c \cap \mathcal{E}_2) + \mathbb{P}(\mathcal{E}_3)$. -/
theorem noisyMax_event_error_union_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {E E₁ E₂ E₃ : Set Ω}
    (hsub : E ⊆ E₁ ∪ (E₁ᶜ ∩ E₂) ∪ E₃) :
    μ.real E ≤ μ.real E₁ + μ.real (E₁ᶜ ∩ E₂) + μ.real E₃ := by
  have h1 := measureReal_mono (μ := μ) hsub
  have h2 := measureReal_union_le (μ := μ) (E₁ ∪ (E₁ᶜ ∩ E₂)) E₃
  have h3 := measureReal_union_le (μ := μ) E₁ (E₁ᶜ ∩ E₂)
  linarith

/-! ### Section 4.2.2: Query Analysis of `NoisyMax`, Lemma 4.4, and Theorem 2.4 -/

/-- Conditional expected number of queries made by Algorithm 6 (`\textsc{NoisyMax}`) given subset
sizes $s = |\mathcal{S}|$ and $t = |\mathcal{T}|$
(Section 4.2.2, lines 651–654):
the sum of `tournamentMaxExpectedQueries s δ p` (Line 5), $(n - s)$ calls to
`\textsc{NoisyCompare}` (Line 8), and `tournamentMaxExpectedQueries t δ p` (Line 10). -/
noncomputable def noisyMaxConditionalQueries (n s t : ℕ) (δ p : ℝ) : ℝ :=
  tournamentMaxExpectedQueries s δ p +
    ((n - s : ℕ) : ℝ) * checkBitExpectedQueries δ p +
    tournamentMaxExpectedQueries t δ p

/-- Definitional unfolding of `noisyMaxConditionalQueries`. -/
theorem noisyMaxConditionalQueries_def (n s t : ℕ) (δ p : ℝ) :
    noisyMaxConditionalQueries n s t δ p =
      tournamentMaxExpectedQueries s δ p +
        ((n - s : ℕ) : ℝ) * checkBitExpectedQueries δ p +
        tournamentMaxExpectedQueries t δ p := (rfl)

/-- Upper bound on the conditional expected number of queries $\mathbb{E}[M \mid \mathcal{A} \cap
\mathcal{B}]$ of `\textsc{NoisyMax}` on the good event $\mathcal{A} \cap \mathcal{B}$
(Section 4.2.2, lines 657–660). -/
noncomputable def noisyMaxGoodEventBound (n : ℕ) (δ p : ℝ) : ℝ :=
  (n : ℝ) * Real.log (1 / δ) / bscKL p + (n : ℝ) / (1 - 2 * p) +
    tournamentConst *
      ((noisyMaxEventACutoff n + noisyMaxEventBCutoff n δ) / (1 - Real.binEntropy p) +
        (noisyMaxEventACutoff n + noisyMaxEventBCutoff n δ) * Real.log (1 / δ) / bscKL p)

/-- Definitional unfolding of `noisyMaxGoodEventBound`. -/
theorem noisyMaxGoodEventBound_def (n : ℕ) (δ p : ℝ) :
    noisyMaxGoodEventBound n δ p =
      (n : ℝ) * Real.log (1 / δ) / bscKL p + (n : ℝ) / (1 - 2 * p) +
        tournamentConst *
          ((noisyMaxEventACutoff n + noisyMaxEventBCutoff n δ) / (1 - Real.binEntropy p) +
            (noisyMaxEventACutoff n + noisyMaxEventBCutoff n δ) * Real.log (1 / δ) / bscKL p) :=
  (rfl)

/-- Upper bound on the conditional expected number of queries
$\mathbb{E}[M \mid \mathcal{A}^c \cup \mathcal{B}^c]$ of `\textsc{NoisyMax}` on the complement
event $\mathcal{A}^c \cup \mathcal{B}^c$ where $|\mathcal{S}| \le n$ and $|\mathcal{T}| \le n$
(Section 4.2.2, lines 661–664). -/
noncomputable def noisyMaxBadEventBound (n : ℕ) (δ p : ℝ) : ℝ :=
  (n : ℝ) * Real.log (1 / δ) / bscKL p + (n : ℝ) / (1 - 2 * p) +
    2 * tournamentConst *
      ((n : ℝ) / (1 - Real.binEntropy p) + (n : ℝ) * Real.log (1 / δ) / bscKL p)

/-- Definitional unfolding of `noisyMaxBadEventBound`. -/
theorem noisyMaxBadEventBound_def (n : ℕ) (δ p : ℝ) :
    noisyMaxBadEventBound n δ p =
      (n : ℝ) * Real.log (1 / δ) / bscKL p + (n : ℝ) / (1 - 2 * p) +
        2 * tournamentConst *
          ((n : ℝ) / (1 - Real.binEntropy p) + (n : ℝ) * Real.log (1 / δ) / bscKL p) := (rfl)

/-- Upper bound on the bad-event probability $\mathbb{P}(\mathcal{A}^c \cup \mathcal{B}^c) \le
\mathbb{P}(\mathcal{A}^c) + \mathbb{P}(\mathcal{B}^c \mid \mathcal{E}_1^c) +
\mathbb{P}(\mathcal{E}_1)$ combining Lemma 4.2, Lemma 4.5, and Lemma 4.6
(Section 4.2.2, line 690). -/
noncomputable def noisyMaxBadEventProbBound (n : ℕ) (δ : ℝ) : ℝ :=
  Real.exp (-((n : ℝ) ^ (1 / 2 : ℝ) * Real.log n / 3)) +
    Real.exp (-Real.sqrt n / Real.log n) +
    Real.exp (-Real.sqrt n / 3) + δ

/-- Definitional unfolding of `noisyMaxBadEventProbBound`. -/
theorem noisyMaxBadEventProbBound_def (n : ℕ) (δ : ℝ) :
    noisyMaxBadEventProbBound n δ =
      Real.exp (-((n : ℝ) ^ (1 / 2 : ℝ) * Real.log n / 3)) +
        Real.exp (-Real.sqrt n / Real.log n) +
        Real.exp (-Real.sqrt n / 3) + δ := (rfl)

/-- Overall law-of-total-expectation upper bound on $\mathbb{E}[M]$ for `\textsc{NoisyMax}`
(Section 4.2.2, lines 667–691). -/
noncomputable def noisyMaxTotalExpectedQueriesBound (n : ℕ) (δ p : ℝ) : ℝ :=
  noisyMaxGoodEventBound n δ p +
    noisyMaxBadEventBound n δ p * noisyMaxBadEventProbBound n δ

/-- Definitional unfolding of `noisyMaxTotalExpectedQueriesBound`. -/
theorem noisyMaxTotalExpectedQueriesBound_def (n : ℕ) (δ p : ℝ) :
    noisyMaxTotalExpectedQueriesBound n δ p =
      noisyMaxGoodEventBound n δ p +
        noisyMaxBadEventBound n δ p * noisyMaxBadEventProbBound n δ := (rfl)

/-- Nonnegativity of `noisyMaxConditionalQueries` for $\delta \in (0, 1/2)$ and
$p \in (0, 1/2)$. -/
theorem noisyMaxConditionalQueries_nonneg (n s t : ℕ) {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2) :
    0 ≤ noisyMaxConditionalQueries n s t δ p := by
  obtain ⟨_, _, hs_qnn, _⟩ := tournamentMax_error_and_queries_bounds s hδ0 hδ12 hp0 hp12
  obtain ⟨_, _, hcb_qnn, _⟩ := checkBit_error_and_queries_bounds hδ0 hδ12 hp0 hp12
  obtain ⟨_, _, ht_qnn, _⟩ := tournamentMax_error_and_queries_bounds t hδ0 hδ12 hp0 hp12
  have hns : 0 ≤ ((n - s : ℕ) : ℝ) * checkBitExpectedQueries δ p :=
    mul_nonneg (Nat.cast_nonneg _) hcb_qnn
  rw [noisyMaxConditionalQueries_def]
  linarith

/-- General upper bound on `noisyMaxConditionalQueries n s t δ p` for arbitrary subset sizes
$s, t \in \mathbb{N}$ (Section 4.2.2, line 654). -/
theorem noisyMaxConditionalQueries_le (n s t : ℕ) {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2) :
    noisyMaxConditionalQueries n s t δ p ≤
      (n : ℝ) * Real.log (1 / δ) / bscKL p + (n : ℝ) / (1 - 2 * p) +
        tournamentConst *
          (((s : ℝ) + (t : ℝ)) / (1 - Real.binEntropy p) +
            ((s : ℝ) + (t : ℝ)) * Real.log (1 / δ) / bscKL p) := by
  obtain ⟨_, _, _, hs⟩ := tournamentMax_error_and_queries_bounds s hδ0 hδ12 hp0 hp12
  obtain ⟨_, _, _, ht⟩ := tournamentMax_error_and_queries_bounds t hδ0 hδ12 hp0 hp12
  obtain ⟨_, _, hcb_qnn, hcb_q1, hcb_q2, _⟩ :=
    checkBit_error_and_queries_bounds hδ0 hδ12 hp0 hp12
  have hns_le : ((n - s : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n s
  have hcb_kl := hcb_q1.trans hcb_q2
  have hmid :
      ((n - s : ℕ) : ℝ) * checkBitExpectedQueries δ p ≤
        (n : ℝ) * Real.log (1 / δ) / bscKL p + (n : ℝ) / (1 - 2 * p) := by
    calc ((n - s : ℕ) : ℝ) * checkBitExpectedQueries δ p
      _ ≤ (n : ℝ) * (Real.log (1 / δ) / bscKL p + 1 / (1 - 2 * p)) :=
          mul_le_mul hns_le hcb_kl hcb_qnn (Nat.cast_nonneg n)
      _ = (n : ℝ) * Real.log (1 / δ) / bscKL p + (n : ℝ) / (1 - 2 * p) := by ring
  have hst_eq :
      tournamentConst *
          ((s : ℝ) / (1 - Real.binEntropy p) + (s : ℝ) * Real.log (1 / δ) / bscKL p) +
        tournamentConst *
          ((t : ℝ) / (1 - Real.binEntropy p) + (t : ℝ) * Real.log (1 / δ) / bscKL p) =
      tournamentConst *
        (((s : ℝ) + (t : ℝ)) / (1 - Real.binEntropy p) +
          ((s : ℝ) + (t : ℝ)) * Real.log (1 / δ) / bscKL p) := by ring
  rw [noisyMaxConditionalQueries_def]
  linarith

/-- **Conditional query bound on the good event $\mathcal{A} \cap \mathcal{B}$
(Section 4.2.2, line 659)**:
whenever $(s : \mathbb{R}) \le \mathrm{noisyMaxEventACutoff}\ n$ and
$(t : \mathbb{R}) \le \mathrm{noisyMaxEventBCutoff}\ n\ \delta$,
`noisyMaxConditionalQueries n s t δ p ≤ noisyMaxGoodEventBound n δ p`. -/
theorem noisyMaxConditionalQueries_le_on_good_event (n s t : ℕ) {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (hs : (s : ℝ) ≤ noisyMaxEventACutoff n) (ht : (t : ℝ) ≤ noisyMaxEventBCutoff n δ) :
    noisyMaxConditionalQueries n s t δ p ≤ noisyMaxGoodEventBound n δ p := by
  have hgen := noisyMaxConditionalQueries_le n s t hδ0 hδ12 hp0 hp12
  refine hgen.trans ?_
  rw [noisyMaxGoodEventBound_def]
  have hent_pos : 0 < 1 - Real.binEntropy p := one_sub_binEntropy_pos p
  have hkl_pos : 0 < bscKL p := bscKL_pos hp0 hp12
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  have hC_pos : 0 < tournamentConst := tournamentConst_pos
  have hst : (s : ℝ) + (t : ℝ) ≤ noisyMaxEventACutoff n + noisyMaxEventBCutoff n δ :=
    add_le_add hs ht
  have h1 :
      ((s : ℝ) + (t : ℝ)) / (1 - Real.binEntropy p) ≤
        (noisyMaxEventACutoff n + noisyMaxEventBCutoff n δ) / (1 - Real.binEntropy p) :=
    div_le_div_of_nonneg_right hst hent_pos.le
  have h2 :
      ((s : ℝ) + (t : ℝ)) * Real.log (1 / δ) / bscKL p ≤
        (noisyMaxEventACutoff n + noisyMaxEventBCutoff n δ) * Real.log (1 / δ) / bscKL p :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hst hlog_pos.le) hkl_pos.le
  have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC_pos.le
  linarith

/-- **Conditional query bound on the complement event $\mathcal{A}^c \cup \mathcal{B}^c$
(Section 4.2.2, line 663)**:
for any subset sizes $s \le n$ and $t \le n$,
`noisyMaxConditionalQueries n s t δ p ≤ noisyMaxBadEventBound n δ p`. -/
theorem noisyMaxConditionalQueries_le_on_bad_event (n s t : ℕ) {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (hs : s ≤ n) (ht : t ≤ n) :
    noisyMaxConditionalQueries n s t δ p ≤ noisyMaxBadEventBound n δ p := by
  have hgen := noisyMaxConditionalQueries_le n s t hδ0 hδ12 hp0 hp12
  refine hgen.trans ?_
  rw [noisyMaxBadEventBound_def]
  have hent_pos : 0 < 1 - Real.binEntropy p := one_sub_binEntropy_pos p
  have hkl_pos : 0 < bscKL p := bscKL_pos hp0 hp12
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  have hC_pos : 0 < tournamentConst := tournamentConst_pos
  have hs_cast : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs
  have ht_cast : (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast ht
  have hst : (s : ℝ) + (t : ℝ) ≤ 2 * (n : ℝ) := by linarith
  have h1 :
      ((s : ℝ) + (t : ℝ)) / (1 - Real.binEntropy p) ≤
        (2 * (n : ℝ)) / (1 - Real.binEntropy p) :=
    div_le_div_of_nonneg_right hst hent_pos.le
  have h2 :
      ((s : ℝ) + (t : ℝ)) * Real.log (1 / δ) / bscKL p ≤
        (2 * (n : ℝ)) * Real.log (1 / δ) / bscKL p :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hst hlog_pos.le) hkl_pos.le
  have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC_pos.le
  have h2C :
      tournamentConst *
        (2 * (n : ℝ) / (1 - Real.binEntropy p) + 2 * (n : ℝ) * Real.log (1 / δ) / bscKL p) =
      2 * tournamentConst *
        ((n : ℝ) / (1 - Real.binEntropy p) + (n : ℝ) * Real.log (1 / δ) / bscKL p) := by ring
  linarith

/-! ### Asymptotic Analysis for Lemma 4.4 and Theorem 2.4 -/

private lemma rpow_one_fourth_le_sqrt_div_log {x : ℝ} (hx : 1 < x) :
    x ^ (1 / 4 : ℝ) / 4 ≤ Real.sqrt x / Real.log x := by
  have hx_pos : 0 < x := zero_lt_one.trans hx
  have hlog_pos : 0 < Real.log x := Real.log_pos hx
  have hrpow_pos : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx_pos _
  have hlog_rpow : Real.log (x ^ (1 / 4 : ℝ)) ≤ x ^ (1 / 4 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hrpow_pos; linarith
  rw [Real.log_rpow hx_pos] at hlog_rpow
  have hlog_le : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by linarith
  have hsqrt_eq : Real.sqrt x = x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]; norm_num
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hlog_pos, hsqrt_eq]
  nlinarith

/-- **Section 4.2.2 Bad-Event Probability Vanishing (line 690)**:
as $n \to \infty$ with $\delta_n \to 0$,
$\mathrm{noisyMaxBadEventProbBound}\ n\ (\delta_n) \to 0$. -/
theorem tendsto_noisyMaxBadEventProbBound_zero {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ noisyMaxBadEventProbBound n (δ n)) atTop (nhds 0) := by
  simp_rw [noisyMaxBadEventProbBound_def]
  have hrpow12_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  have hrpow14_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  have hterm3 : Tendsto (fun n : ℕ ↦ Real.exp (-Real.sqrt n / 3)) atTop (nhds 0) := by
    have hlin : Tendsto (fun n : ℕ ↦ -((n : ℝ) ^ (1 / 2 : ℝ)) / 3) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp hrpow12_atTop).atBot_div_const (by norm_num)
    exact (Real.tendsto_exp_atBot.comp hlin).congr fun n ↦ by simp [Real.sqrt_eq_rpow]
  have hterm1 :
      Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) ^ (1 / 2 : ℝ) * Real.log n / 3)))
        atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) ?_ hterm3
    have hlog1 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.log (n : ℝ) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
    filter_upwards [hlog1] with n hn_log1
    apply Real.exp_le_exp.mpr
    rw [Real.sqrt_eq_rpow, neg_div]
    have hrpow_nn : 0 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    nlinarith
  have hterm2 :
      Tendsto (fun n : ℕ ↦ Real.exp (-Real.sqrt n / Real.log n)) atTop (nhds 0) := by
    have hlin14 : Tendsto (fun n : ℕ ↦ -((n : ℝ) ^ (1 / 4 : ℝ)) / 4) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp hrpow14_atTop).atBot_div_const (by norm_num)
    have hupper : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) ^ (1 / 4 : ℝ)) / 4)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hlin14
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) ?_ hupper
    filter_upwards [eventually_ge_atTop 2] with n hn2
    apply Real.exp_le_exp.mpr
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn2
    have hle := rpow_one_fourth_le_sqrt_div_log hn_gt1
    rw [neg_div, neg_div]; linarith
  simpa using ((hterm1.add hterm2).add hterm3).add hδ

private lemma tendsto_noisyMaxEventACutoff_div_n_zero :
    Tendsto (fun n : ℕ ↦ noisyMaxEventACutoff n / (n : ℝ)) atTop (nhds 0) := by
  have hlog_inv : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  have hsum :
      Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹ + (n : ℝ) ^ (-(1 / 4 : ℝ)))
        atTop (nhds 0) := by
    simpa using hlog_inv.add hrpow
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hexp14 : -(1 / 4 : ℝ) = 3 / 4 - 1 := by norm_num
  rw [noisyMaxEventACutoff_def, add_div, div_right_comm, div_self hn_pos.ne',
    one_div (Real.log (n : ℝ)), hexp14, Real.rpow_sub hn_pos, Real.rpow_one]

private lemma tendsto_noisyMaxEventBCutoff_div_n_zero {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ noisyMaxEventBCutoff n (δ n) / (n : ℝ)) atTop (nhds 0) := by
  have hrpow12 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  have hrpow14 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  have hsum :
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) + δ n + (n : ℝ) ^ (-(1 / 4 : ℝ)))
        atTop (nhds 0) := by
    simpa using (hrpow12.add hδ).add hrpow14
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hexp12 : -(1 / 2 : ℝ) = 1 / 2 - 1 := by norm_num
  have hexp14 : -(1 / 4 : ℝ) = 3 / 4 - 1 := by norm_num
  rw [noisyMaxEventBCutoff_def, add_div, add_div, mul_div_cancel_right₀ _ hn_pos.ne',
    Real.sqrt_eq_rpow, hexp12, hexp14,
    Real.rpow_sub hn_pos, Real.rpow_sub hn_pos, Real.rpow_one]

/-- **Section 4.2.2 Good-Event Asymptotic Ratio (line 659)**:
for $p \in (0, 1/2)$ and $\delta_n \to 0^+$,
$$\lim_{n \to \infty}
  \frac{\mathrm{noisyMaxGoodEventBound}\ n\ \delta_n\ p}
    {(n \log(1 / \delta_n)) / D_{\mathsf{KL}}(p \| 1-p)} = 1.$$ -/
theorem tendsto_noisyMaxGoodEventBound_ratio_one {p : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2)
    {δ : ℕ → ℝ} (hδ_pos : ∀ᶠ n in atTop, 0 < δ n) (hδ_tendsto : Tendsto δ atTop (nhds 0)) :
    Tendsto
      (fun n : ℕ ↦
        noisyMaxGoodEventBound n (δ n) p /
          ((n : ℝ) * Real.log (1 / δ n) / bscKL p))
      atTop (nhds 1) := by
  have hkl_ne : bscKL p ≠ 0 := (bscKL_pos hp0 hp12).ne'
  have h12_ne : 1 - 2 * p ≠ 0 := by linarith
  have hent_ne : 1 - Real.binEntropy p ≠ 0 := (one_sub_binEntropy_pos p).ne'
  have hlog_inv_zero := tendsto_inv_log_one_div_zero hδ_pos hδ_tendsto
  have hAB_zero :
      Tendsto
        (fun n : ℕ ↦
          noisyMaxEventACutoff n / (n : ℝ) + noisyMaxEventBCutoff n (δ n) / (n : ℝ))
        atTop (nhds 0) := by
    simpa using tendsto_noisyMaxEventACutoff_div_n_zero.add
      (tendsto_noisyMaxEventBCutoff_div_n_zero hδ_tendsto)
  have htarget :
      Tendsto
        (fun n : ℕ ↦
          1 + (bscKL p / (1 - 2 * p)) * (Real.log (1 / δ n))⁻¹ +
            tournamentConst *
              (noisyMaxEventACutoff n / (n : ℝ) + noisyMaxEventBCutoff n (δ n) / (n : ℝ)) *
              ((bscKL p / (1 - Real.binEntropy p)) * (Real.log (1 / δ n))⁻¹ + 1))
        atTop (nhds 1) := by
    have h1 :
        Tendsto (fun n : ℕ ↦ 1 + (bscKL p / (1 - 2 * p)) * (Real.log (1 / δ n))⁻¹)
          atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (hlog_inv_zero.const_mul (bscKL p / (1 - 2 * p)))
    have h2 :
        Tendsto
          (fun n : ℕ ↦ (bscKL p / (1 - Real.binEntropy p)) * (Real.log (1 / δ n))⁻¹ + 1)
          atTop (nhds 1) := by
      simpa using (hlog_inv_zero.const_mul (bscKL p / (1 - Real.binEntropy p))).add
        (tendsto_const_nhds (x := (1 : ℝ)))
    have h3 :
        Tendsto
          (fun n : ℕ ↦
            tournamentConst *
              (noisyMaxEventACutoff n / (n : ℝ) + noisyMaxEventBCutoff n (δ n) / (n : ℝ)) *
              ((bscKL p / (1 - Real.binEntropy p)) * (Real.log (1 / δ n))⁻¹ + 1))
          atTop (nhds 0) := by
      simpa using (hAB_zero.const_mul tournamentConst).mul h2
    simpa using h1.add h3
  refine htarget.congr' ?_
  have hδ_lt1 : ∀ᶠ n in atTop, δ n < 1 := hδ_tendsto.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [eventually_ge_atTop 1, hδ_pos, hδ_lt1] with n hn1 hδn0 hδn1
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog_ne : Real.log (1 / δ n) ≠ 0 := (Real.log_pos ((one_lt_div hδn0).mpr hδn1)).ne'
  rw [noisyMaxGoodEventBound_def]
  field_simp [hn_ne, hlog_ne, hkl_ne, h12_ne, hent_ne]

/-- **Lemma 4.4 and Theorem 2.4 (lines 263, 637, 690–692)**:
for any $p \in (0, 1/2)$ and vanishing error tolerance $\delta_n \to 0^+$ as $n \to \infty$,
the total expected query bound `noisyMaxTotalExpectedQueriesBound n (δ n) p` of Algorithm 6
(`\textsc{NoisyMax}`) satisfies
$$\lim_{n \to \infty}
  \frac{\mathrm{noisyMaxTotalExpectedQueriesBound}\ n\ \delta_n\ p}
    {(n \log(1 / \delta_n)) / D_{\mathsf{KL}}(p \| 1-p)} = 1.$$ -/
theorem thm_max_upper_asymptotic_queries {p : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2)
    {δ : ℕ → ℝ} (hδ_pos : ∀ᶠ n in atTop, 0 < δ n) (hδ_tendsto : Tendsto δ atTop (nhds 0)) :
    Tendsto
      (fun n : ℕ ↦
        noisyMaxTotalExpectedQueriesBound n (δ n) p /
          ((n : ℝ) * Real.log (1 / δ n) / bscKL p))
      atTop (nhds 1) := by
  have hkl_ne : bscKL p ≠ 0 := (bscKL_pos hp0 hp12).ne'
  have h12_ne : 1 - 2 * p ≠ 0 := by linarith
  have hent_ne : 1 - Real.binEntropy p ≠ 0 := (one_sub_binEntropy_pos p).ne'
  have hlog_inv_zero := tendsto_inv_log_one_div_zero hδ_pos hδ_tendsto
  have hgood := tendsto_noisyMaxGoodEventBound_ratio_one hp0 hp12 hδ_pos hδ_tendsto
  have hbad_ratio :
      Tendsto
        (fun n : ℕ ↦
          1 + (bscKL p / (1 - 2 * p)) * (Real.log (1 / δ n))⁻¹ +
            2 * tournamentConst *
              ((bscKL p / (1 - Real.binEntropy p)) * (Real.log (1 / δ n))⁻¹ + 1))
        atTop (nhds (1 + 2 * tournamentConst)) := by
    have h1 :
        Tendsto (fun n : ℕ ↦ 1 + (bscKL p / (1 - 2 * p)) * (Real.log (1 / δ n))⁻¹)
          atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (hlog_inv_zero.const_mul (bscKL p / (1 - 2 * p)))
    have h2 :
        Tendsto
          (fun n : ℕ ↦
            2 * tournamentConst *
              ((bscKL p / (1 - Real.binEntropy p)) * (Real.log (1 / δ n))⁻¹ + 1))
          atTop (nhds (2 * tournamentConst)) := by
      simpa using
        ((hlog_inv_zero.const_mul (bscKL p / (1 - Real.binEntropy p))).add
          (tendsto_const_nhds (x := (1 : ℝ)))).const_mul (2 * tournamentConst)
    exact h1.add h2
  have hbad_prob := tendsto_noisyMaxBadEventProbBound_zero hδ_tendsto
  have hcomb :
      Tendsto
        (fun n : ℕ ↦
          noisyMaxGoodEventBound n (δ n) p / ((n : ℝ) * Real.log (1 / δ n) / bscKL p) +
            (1 + (bscKL p / (1 - 2 * p)) * (Real.log (1 / δ n))⁻¹ +
              2 * tournamentConst *
                ((bscKL p / (1 - Real.binEntropy p)) * (Real.log (1 / δ n))⁻¹ + 1)) *
              noisyMaxBadEventProbBound n (δ n))
        atTop (nhds 1) := by
    simpa using hgood.add (hbad_ratio.mul hbad_prob)
  refine hcomb.congr' ?_
  have hδ_lt1 : ∀ᶠ n in atTop, δ n < 1 := hδ_tendsto.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [eventually_ge_atTop 1, hδ_pos, hδ_lt1] with n hn1 hδn0 hδn1
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog_ne : Real.log (1 / δ n) ≠ 0 := (Real.log_pos ((one_lt_div hδn0).mpr hδn1)).ne'
  rw [noisyMaxTotalExpectedQueriesBound_def, noisyMaxBadEventBound_def]
  field_simp [hn_ne, hlog_ne, hkl_ne, h12_ne, hent_ne]

end Papers.arxiv_2309_03986
