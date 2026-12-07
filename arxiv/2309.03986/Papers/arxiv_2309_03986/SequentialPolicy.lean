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

public import Papers.arxiv_2309_03986.RandPolicy

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Unbounded Randomized Adaptive Sequential Policies and General Lower Bounds

This module defines `RandSeqPolicy`, representing arbitrary measure-space randomized adaptive
sequential algorithms with unbounded stopping times, together with:
- deterministic embedding `RandSeqPolicy.deterministic`;
- linearity of expected query counts across coordinates;
- the unbounded Le Cam + Bretagnolle–Huber two-point error probability lower bound;
- the unbounded per-coordinate total-variation lower bound (`1 - (err₀ + err₁) ≤ E[M_q]`).

## Main declarations

- `RandSeqPolicy`, `RandSeqPolicy.deterministic`,
  `RandSeqPolicy.ennrealOutputProb`, `RandSeqPolicy.outputProb`, `RandSeqPolicy.errorProb`,
  `RandSeqPolicy.ennrealExpectedQueryCount`, `RandSeqPolicy.expectedQueryCount`,
  `RandSeqPolicy.ennrealExpectedTotalQueries`, `RandSeqPolicy.expectedTotalQueries`,
  `RandSeqPolicy.sum_ennrealExpectedQueryCount_eq_ennrealExpectedTotalQueries`,
  `RandSeqPolicy.sum_expectedQueryCount_eq_expectedTotalQueries`,
  `RandSeqPolicy.leCam_bretagnolle_huber_errorProb`,
  `RandSeqPolicy.one_sub_errorProb_le_ennrealExpectedQueryCount`.

## Source correspondence

- `journal_paper.tex`:
  - Sections 2.1–2.2 (variable stopping-time stochastic query strategies, lines 201–221).
  - Sections 3.1, 4.1, and 5 (information-theoretic lower bounds for arbitrary randomized
    policies).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2309_03986

/-- A general randomized adaptive sequential policy over an arbitrary probability space `(Ω, μ)`,
allowing unbounded stopping times: each sample `ω : Ω` selects a deterministic sequential
strategy `strategy ω : SeqStrategy Q α` whose per-history action map is measurable. -/
structure RandSeqPolicy (Ω Q α : Type*) [MeasurableSpace Ω] where
  /-- Probability measure over the policy's internal randomness `Ω`. -/
  μ : Measure Ω
  /-- `μ` is a probability measure. -/
  [isProb : IsProbabilityMeasure μ]
  /-- Deterministic adaptive sequential strategy executed under seed `ω : Ω`. -/
  strategy : Ω → SeqStrategy Q α
  /-- Each finite history maps measurably to the next query or terminal output. -/
  measurable_step : ∀ hist : List (Q × Bool), ∀ r : Q ⊕ α,
    MeasurableSet {ω : Ω | (strategy ω).step hist = r}

namespace RandSeqPolicy

variable {Ω Q α : Type*} [MeasurableSpace Ω]

/-- Every `RandSeqPolicy` carries a probability measure `pol.μ` on its seed space `Ω`. -/
instance instIsProbabilityMeasure (pol : RandSeqPolicy Ω Q α) : IsProbabilityMeasure pol.μ :=
  pol.isProb

/-- Embed a deterministic sequential strategy `s : SeqStrategy Q α` as a `RandSeqPolicy` over
`Unit` with Dirac measure. -/
noncomputable def deterministic (s : SeqStrategy Q α) : RandSeqPolicy Unit Q α where
  μ := Measure.dirac ()
  strategy := fun _ ↦ s
  measurable_step := fun _ _ ↦ MeasurableSet.of_discrete

private lemma measurable_countable_match {β : Type*} [Countable β]
    {g : Ω → β} (hg : ∀ r : β, MeasurableSet {ω : Ω | g ω = r})
    {piece : β → Ω → ℝ} (hp : ∀ r : β, Measurable (piece r)) :
    Measurable (fun ω ↦ piece (g ω) ω) := by
  intro s hs
  have heq :
      {ω : Ω | piece (g ω) ω ∈ s} = ⋃ r : β, ({ω : Ω | g ω = r} ∩ {ω : Ω | piece r ω ∈ s}) := by
    ext ω
    simp [Set.mem_iUnion, Set.mem_inter_iff]
  change MeasurableSet {ω : Ω | piece (g ω) ω ∈ s}
  rw [heq]
  exact MeasurableSet.iUnion fun r ↦ (hg r).inter (hp r hs)

private lemma measurable_evalTreeAux_step [Countable Q] [Countable α]
    (pol : RandSeqPolicy Ω Q α) (hist : List (Q × Bool))
    (piece : Q ⊕ α → Ω → ℝ) (hp : ∀ r : Q ⊕ α, Measurable (piece r))
    {f : Ω → ℝ} (hf : ∀ ω, f ω = piece ((pol.strategy ω).step hist) ω) :
    Measurable f := by
  rw [show f = fun ω ↦ piece ((pol.strategy ω).step hist) ω from funext hf]
  exact measurable_countable_match (pol.measurable_step hist) hp

theorem measurable_evalTreeAux_outputProb [Countable Q] [Countable α] [DecidableEq α]
    (pol : RandSeqPolicy Ω Q α) (ν : Q → ℝ) (a : Option α) :
    ∀ (n : ℕ) (hist : List (Q × Bool)),
      Measurable (fun ω ↦ ((pol.strategy ω).evalTreeAux hist n).outputProb ν a) :=
  fun n hist ↦ match n, hist with
  | 0, hist => by
    simp only [SeqStrategy.evalTreeAux_zero, QueryTree.outputProb_leaf]
    exact measurable_const
  | n + 1, hist => by
    refine measurable_evalTreeAux_step pol hist
      (Sum.elim
        (fun q ω ↦
          (1 - ν q) * ((pol.strategy ω).evalTreeAux (hist ++ [(q, false)]) n).outputProb ν a +
            ν q * ((pol.strategy ω).evalTreeAux (hist ++ [(q, true)]) n).outputProb ν a)
        (fun a' _ ↦ if some a' = a then (1 : ℝ) else 0)) ?_ fun ω ↦ ?_
    · rintro (q | a')
      · exact (measurable_const.mul (measurable_evalTreeAux_outputProb pol ν a n _)).add
          (measurable_const.mul (measurable_evalTreeAux_outputProb pol ν a n _))
      · exact measurable_const
    · rw [SeqStrategy.evalTreeAux_succ]
      cases (pol.strategy ω).step hist <;> simp [QueryTree.outputProb_node]

theorem measurable_evalTreeAux_expectedQueryCount [Countable Q] [Countable α] [DecidableEq Q]
    (pol : RandSeqPolicy Ω Q α) (ν : Q → ℝ) (q : Q) :
    ∀ (n : ℕ) (hist : List (Q × Bool)),
      Measurable (fun ω ↦ ((pol.strategy ω).evalTreeAux hist n).expectedQueryCount ν q) :=
  fun n hist ↦ match n, hist with
  | 0, hist => by
    simp only [SeqStrategy.evalTreeAux_zero, QueryTree.expectedQueryCount_leaf]
    exact measurable_const
  | n + 1, hist => by
    refine measurable_evalTreeAux_step pol hist
      (Sum.elim
        (fun q₀ ω ↦
          (if q₀ = q then (1 : ℝ) else 0) +
            (1 - ν q₀) *
              ((pol.strategy ω).evalTreeAux (hist ++ [(q₀, false)]) n).expectedQueryCount ν q +
            ν q₀ *
              ((pol.strategy ω).evalTreeAux (hist ++ [(q₀, true)]) n).expectedQueryCount ν q)
        (fun _ _ ↦ (0 : ℝ))) ?_ fun ω ↦ ?_
    · rintro (q₀ | _)
      · exact (measurable_const.add
          (measurable_const.mul (measurable_evalTreeAux_expectedQueryCount pol ν q n _))).add
          (measurable_const.mul (measurable_evalTreeAux_expectedQueryCount pol ν q n _))
      · exact measurable_const
    · rw [SeqStrategy.evalTreeAux_succ]
      cases (pol.strategy ω).step hist <;> simp [QueryTree.expectedQueryCount_node]

theorem measurable_evalTreeAux_expectedTotalQueries [Countable Q] [Countable α]
    (pol : RandSeqPolicy Ω Q α) (ν : Q → ℝ) :
    ∀ (n : ℕ) (hist : List (Q × Bool)),
      Measurable (fun ω ↦ ((pol.strategy ω).evalTreeAux hist n).expectedTotalQueries ν) :=
  fun n hist ↦ match n, hist with
  | 0, hist => by
    simp only [SeqStrategy.evalTreeAux_zero, QueryTree.expectedTotalQueries_leaf]
    exact measurable_const
  | n + 1, hist => by
    refine measurable_evalTreeAux_step pol hist
      (Sum.elim
        (fun q₀ ω ↦
          1 + (1 - ν q₀) *
              ((pol.strategy ω).evalTreeAux (hist ++ [(q₀, false)]) n).expectedTotalQueries ν +
            ν q₀ *
              ((pol.strategy ω).evalTreeAux (hist ++ [(q₀, true)]) n).expectedTotalQueries ν)
        (fun _ _ ↦ (0 : ℝ))) ?_ fun ω ↦ ?_
    · rintro (q₀ | _)
      · exact (measurable_const.add
          (measurable_const.mul (measurable_evalTreeAux_expectedTotalQueries pol ν n _))).add
          (measurable_const.mul (measurable_evalTreeAux_expectedTotalQueries pol ν n _))
      · exact measurable_const
    · rw [SeqStrategy.evalTreeAux_succ]
      cases (pol.strategy ω).step hist <;> simp [QueryTree.expectedTotalQueries_node]

theorem measurable_strategy_ennrealOutputProb [Countable Q] [Countable α] [DecidableEq α]
    (pol : RandSeqPolicy Ω Q α) (ν : Q → ℝ) (a : α) :
    Measurable (fun ω ↦ (pol.strategy ω).ennrealOutputProb ν a) := by
  simp_rw [SeqStrategy.ennrealOutputProb_def, SeqStrategy.evalTree_def]
  exact Measurable.iSup fun n ↦
    ENNReal.measurable_ofReal.comp (pol.measurable_evalTreeAux_outputProb ν (some a) n [])

theorem measurable_strategy_ennrealExpectedQueryCount [Countable Q] [Countable α] [DecidableEq Q]
    (pol : RandSeqPolicy Ω Q α) (ν : Q → ℝ) (q : Q) :
    Measurable (fun ω ↦ (pol.strategy ω).ennrealExpectedQueryCount ν q) := by
  simp_rw [SeqStrategy.ennrealExpectedQueryCount_def, SeqStrategy.evalTree_def]
  exact Measurable.iSup fun n ↦
    ENNReal.measurable_ofReal.comp (pol.measurable_evalTreeAux_expectedQueryCount ν q n [])

theorem measurable_strategy_ennrealExpectedTotalQueries [Countable Q] [Countable α]
    (pol : RandSeqPolicy Ω Q α) (ν : Q → ℝ) :
    Measurable (fun ω ↦ (pol.strategy ω).ennrealExpectedTotalQueries ν) := by
  simp_rw [SeqStrategy.ennrealExpectedTotalQueries_def, SeqStrategy.evalTree_def]
  exact Measurable.iSup fun n ↦
    ENNReal.measurable_ofReal.comp (pol.measurable_evalTreeAux_expectedTotalQueries ν n [])

/-- Output probability $\mathbb{P}_\nu^{\mathrm{pol}}(\hat{\mu} = a)$ in `ℝ≥0∞` under a
randomized sequential policy `pol`. -/
noncomputable def ennrealOutputProb [DecidableEq α] (pol : RandSeqPolicy Ω Q α) (ν : Q → ℝ)
    (a : α) : ℝ≥0∞ :=
  ∫⁻ ω, (pol.strategy ω).ennrealOutputProb ν a ∂pol.μ

theorem ennrealOutputProb_def [DecidableEq α] (pol : RandSeqPolicy Ω Q α) (ν : Q → ℝ) (a : α) :
    pol.ennrealOutputProb ν a = ∫⁻ ω, (pol.strategy ω).ennrealOutputProb ν a ∂pol.μ := by rfl

/-- Real-valued output probability $\mathbb{P}_\nu^{\mathrm{pol}}(\hat{\mu} = a)$. -/
noncomputable def outputProb [DecidableEq α] (pol : RandSeqPolicy Ω Q α) (ν : Q → ℝ)
    (a : α) : ℝ :=
  (pol.ennrealOutputProb ν a).toReal

theorem outputProb_def [DecidableEq α] (pol : RandSeqPolicy Ω Q α) (ν : Q → ℝ) (a : α) :
    pol.outputProb ν a = (pol.ennrealOutputProb ν a).toReal := by rfl

/-- Error probability $\mathbb{P}_\nu^{\mathrm{pol}}(\hat{\mu} \neq y) =
1 - \mathbb{P}_\nu^{\mathrm{pol}}(\hat{\mu} = y)$ (including any non-termination mass). -/
noncomputable def errorProb [DecidableEq α] (pol : RandSeqPolicy Ω Q α) (ν : Q → ℝ)
    (target : α) : ℝ :=
  1 - pol.outputProb ν target

theorem errorProb_def [DecidableEq α] (pol : RandSeqPolicy Ω Q α) (ν : Q → ℝ) (target : α) :
    pol.errorProb ν target = 1 - pol.outputProb ν target := by rfl

/-- Extended nonnegative expected number of times query $q \in Q$ is submitted under `pol`. -/
noncomputable def ennrealExpectedQueryCount [DecidableEq Q] (pol : RandSeqPolicy Ω Q α)
    (ν : Q → ℝ) (q : Q) : ℝ≥0∞ :=
  ∫⁻ ω, (pol.strategy ω).ennrealExpectedQueryCount ν q ∂pol.μ

theorem ennrealExpectedQueryCount_def [DecidableEq Q] (pol : RandSeqPolicy Ω Q α)
    (ν : Q → ℝ) (q : Q) :
    pol.ennrealExpectedQueryCount ν q =
      ∫⁻ ω, (pol.strategy ω).ennrealExpectedQueryCount ν q ∂pol.μ := by rfl

/-- Real-valued expected number of times query $q \in Q$ is submitted under `pol`. -/
noncomputable def expectedQueryCount [DecidableEq Q] (pol : RandSeqPolicy Ω Q α)
    (ν : Q → ℝ) (q : Q) : ℝ :=
  (pol.ennrealExpectedQueryCount ν q).toReal

theorem expectedQueryCount_def [DecidableEq Q] (pol : RandSeqPolicy Ω Q α) (ν : Q → ℝ) (q : Q) :
    pol.expectedQueryCount ν q = (pol.ennrealExpectedQueryCount ν q).toReal := by rfl

/-- Extended nonnegative expected total number of queries submitted under `pol`. -/
noncomputable def ennrealExpectedTotalQueries (pol : RandSeqPolicy Ω Q α) (ν : Q → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, (pol.strategy ω).ennrealExpectedTotalQueries ν ∂pol.μ

theorem ennrealExpectedTotalQueries_def (pol : RandSeqPolicy Ω Q α) (ν : Q → ℝ) :
    pol.ennrealExpectedTotalQueries ν =
      ∫⁻ ω, (pol.strategy ω).ennrealExpectedTotalQueries ν ∂pol.μ := by rfl

/-- Real-valued expected total number of queries submitted under `pol`. -/
noncomputable def expectedTotalQueries (pol : RandSeqPolicy Ω Q α) (ν : Q → ℝ) : ℝ :=
  (pol.ennrealExpectedTotalQueries ν).toReal

theorem expectedTotalQueries_def (pol : RandSeqPolicy Ω Q α) (ν : Q → ℝ) :
    pol.expectedTotalQueries ν = (pol.ennrealExpectedTotalQueries ν).toReal := by rfl

@[simp]
theorem deterministic_ennrealOutputProb [DecidableEq α] (s : SeqStrategy Q α) (ν : Q → ℝ)
    (a : α) :
    (deterministic s).ennrealOutputProb ν a = s.ennrealOutputProb ν a := by
  simp [deterministic, ennrealOutputProb]

@[simp]
theorem deterministic_outputProb [DecidableEq α] (s : SeqStrategy Q α) (ν : Q → ℝ) (a : α) :
    (deterministic s).outputProb ν a = s.outputProb ν a := by
  rw [outputProb_def, SeqStrategy.outputProb_def, deterministic_ennrealOutputProb]

@[simp]
theorem deterministic_errorProb [DecidableEq α] (s : SeqStrategy Q α) (ν : Q → ℝ)
    (target : α) :
    (deterministic s).errorProb ν target = s.errorProb ν target := by
  rw [errorProb_def, SeqStrategy.errorProb_def, deterministic_outputProb]

@[simp]
theorem deterministic_ennrealExpectedQueryCount [DecidableEq Q] (s : SeqStrategy Q α)
    (ν : Q → ℝ) (q : Q) :
    (deterministic s).ennrealExpectedQueryCount ν q = s.ennrealExpectedQueryCount ν q := by
  simp [deterministic, ennrealExpectedQueryCount]

@[simp]
theorem deterministic_expectedQueryCount [DecidableEq Q] (s : SeqStrategy Q α)
    (ν : Q → ℝ) (q : Q) :
    (deterministic s).expectedQueryCount ν q = s.expectedQueryCount ν q := by
  rw [expectedQueryCount_def, SeqStrategy.expectedQueryCount_def,
    deterministic_ennrealExpectedQueryCount]

@[simp]
theorem deterministic_ennrealExpectedTotalQueries (s : SeqStrategy Q α) (ν : Q → ℝ) :
    (deterministic s).ennrealExpectedTotalQueries ν = s.ennrealExpectedTotalQueries ν := by
  simp [deterministic, ennrealExpectedTotalQueries]

@[simp]
theorem deterministic_expectedTotalQueries (s : SeqStrategy Q α) (ν : Q → ℝ) :
    (deterministic s).expectedTotalQueries ν = s.expectedTotalQueries ν := by
  rw [expectedTotalQueries_def, SeqStrategy.expectedTotalQueries_def,
    deterministic_ennrealExpectedTotalQueries]

theorem ennrealOutputProb_le_one [DecidableEq α] (pol : RandSeqPolicy Ω Q α) {ν : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) (a : α) :
    pol.ennrealOutputProb ν a ≤ 1 := by
  unfold ennrealOutputProb
  calc ∫⁻ ω, (pol.strategy ω).ennrealOutputProb ν a ∂pol.μ
    _ ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂pol.μ :=
        lintegral_mono fun ω ↦ (pol.strategy ω).ennrealOutputProb_le_one hν a
    _ = 1 := by simp

theorem ennrealOutputProb_ne_top [DecidableEq α] (pol : RandSeqPolicy Ω Q α) {ν : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) (a : α) :
    pol.ennrealOutputProb ν a ≠ ⊤ :=
  ((pol.ennrealOutputProb_le_one hν a).trans_lt ENNReal.one_lt_top).ne

theorem outputProb_nonneg [DecidableEq α] (pol : RandSeqPolicy Ω Q α) (ν : Q → ℝ) (a : α) :
    0 ≤ pol.outputProb ν a := by
  rw [pol.outputProb_def]
  exact ENNReal.toReal_nonneg

theorem outputProb_le_one [DecidableEq α] (pol : RandSeqPolicy Ω Q α) {ν : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) (a : α) :
    pol.outputProb ν a ≤ 1 := by
  rw [outputProb_def]
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (pol.ennrealOutputProb_le_one hν a)

theorem errorProb_nonneg [DecidableEq α] (pol : RandSeqPolicy Ω Q α) {ν : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) (target : α) :
    0 ≤ pol.errorProb ν target := by
  unfold errorProb; linarith [pol.outputProb_le_one hν target]

theorem errorProb_le_one [DecidableEq α] (pol : RandSeqPolicy Ω Q α) (ν : Q → ℝ) (target : α) :
    pol.errorProb ν target ≤ 1 := by
  unfold errorProb; linarith [pol.outputProb_nonneg ν target]

/-- Linearity of expectation $\sum_{q \in Q} \mathbb{E}_\nu^{\mathrm{pol}}[M_q] =
\mathbb{E}_\nu^{\mathrm{pol}}[M]$ in `ℝ≥0∞` for arbitrary unbounded `RandSeqPolicy`. -/
theorem sum_ennrealExpectedQueryCount_eq_ennrealExpectedTotalQueries [Countable Q] [Countable α]
    [Fintype Q] [DecidableEq Q] (pol : RandSeqPolicy Ω Q α) {ν : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) :
    ∑ q : Q, pol.ennrealExpectedQueryCount ν q = pol.ennrealExpectedTotalQueries ν := by
  unfold ennrealExpectedQueryCount ennrealExpectedTotalQueries
  rw [← lintegral_finsetSum _ fun q _ ↦
    pol.measurable_strategy_ennrealExpectedQueryCount ν q]
  congr 1; ext ω
  exact (pol.strategy ω).sum_ennrealExpectedQueryCount_eq_ennrealExpectedTotalQueries hν

/-- Linearity of expectation in `ℝ` when total expected queries are finite. -/
theorem sum_expectedQueryCount_eq_expectedTotalQueries [Countable Q] [Countable α]
    [Fintype Q] [DecidableEq Q] (pol : RandSeqPolicy Ω Q α) {ν : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) (hfin : pol.ennrealExpectedTotalQueries ν ≠ ⊤) :
    ∑ q : Q, pol.expectedQueryCount ν q = pol.expectedTotalQueries ν := by
  have hq_fin : ∀ q ∈ (Finset.univ : Finset Q), pol.ennrealExpectedQueryCount ν q ≠ ⊤ := by
    intro q _ htop
    have hle : pol.ennrealExpectedQueryCount ν q ≤ pol.ennrealExpectedTotalQueries ν := by
      rw [← pol.sum_ennrealExpectedQueryCount_eq_ennrealExpectedTotalQueries hν]
      exact Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ q)
    rw [htop, top_le_iff] at hle
    exact hfin hle
  unfold expectedQueryCount expectedTotalQueries
  rw [← ENNReal.toReal_sum hq_fin,
    pol.sum_ennrealExpectedQueryCount_eq_ennrealExpectedTotalQueries hν]

/-- Truncated horizon-`n` output probability of `pol`. -/
noncomputable def truncOutputProb [DecidableEq α] (pol : RandSeqPolicy Ω Q α) (n : ℕ)
    (ν : Q → ℝ) (a : α) : ℝ :=
  ∫ ω, ((pol.strategy ω).evalTree n).outputProb ν (some a) ∂pol.μ

/-- Truncated horizon-`n` error probability of `pol`. -/
noncomputable def truncErrorProb [DecidableEq α] (pol : RandSeqPolicy Ω Q α) (n : ℕ)
    (ν : Q → ℝ) (target : α) : ℝ :=
  ∫ ω, ((pol.strategy ω).evalTree n).errorProb ν (some target) ∂pol.μ

private lemma measurable_evalTree_outputProb [Countable Q] [Countable α] [DecidableEq α]
    (pol : RandSeqPolicy Ω Q α) (ν : Q → ℝ) (a : Option α) (n : ℕ) :
    Measurable (fun ω ↦ ((pol.strategy ω).evalTree n).outputProb ν a) := by
  simp_rw [SeqStrategy.evalTree_def]
  exact pol.measurable_evalTreeAux_outputProb ν a n []

private lemma measurable_evalTree_expectedQueryCount [Countable Q] [Countable α] [DecidableEq Q]
    (pol : RandSeqPolicy Ω Q α) (ν : Q → ℝ) (q : Q) (n : ℕ) :
    Measurable (fun ω ↦ ((pol.strategy ω).evalTree n).expectedQueryCount ν q) := by
  simp_rw [SeqStrategy.evalTree_def]
  exact pol.measurable_evalTreeAux_expectedQueryCount ν q n []

private lemma integrable_evalTree_errorProb [Countable Q] [Countable α] [DecidableEq α]
    (pol : RandSeqPolicy Ω Q α) (n : ℕ) {ν : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) (y : α) :
    Integrable (fun ω ↦ ((pol.strategy ω).evalTree n).errorProb ν (some y)) pol.μ := by
  refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω ↦ ?_)
  · simp_rw [QueryTree.errorProb_eq_one_sub_outputProb]
    exact (measurable_const.sub
      (pol.measurable_evalTree_outputProb ν (some y) n)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (((pol.strategy ω).evalTree n).errorProb_nonneg hν (some y))]
    exact ((pol.strategy ω).evalTree n).errorProb_le_one hν (some y)

private lemma integrable_evalTree_expectedQueryCount [Countable Q] [Countable α] [DecidableEq Q]
    (pol : RandSeqPolicy Ω Q α) (n : ℕ) {ν : Q → ℝ}
    (hν : ∀ q', ν q' ∈ Set.Icc 0 1) (q : Q) :
    Integrable (fun ω ↦ ((pol.strategy ω).evalTree n).expectedQueryCount ν q) pol.μ := by
  refine Integrable.of_bound (pol.measurable_evalTree_expectedQueryCount ν q n).aestronglyMeasurable
    (n : ℝ) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (((pol.strategy ω).evalTree n).expectedQueryCount_nonneg hν q),
    SeqStrategy.evalTree_def]
  exact (pol.strategy ω).evalTreeAux_expectedQueryCount_le_nat hν n [] q

theorem truncErrorProb_eq_one_sub_truncOutputProb [Countable Q] [Countable α] [DecidableEq α]
    (pol : RandSeqPolicy Ω Q α) (n : ℕ) {ν : Q → ℝ} (hν : ∀ q, ν q ∈ Set.Icc 0 1) (target : α) :
    pol.truncErrorProb n ν target = 1 - pol.truncOutputProb n ν target := by
  unfold truncErrorProb truncOutputProb
  simp_rw [QueryTree.errorProb_eq_one_sub_outputProb]
  have hint : Integrable (fun ω ↦ ((pol.strategy ω).evalTree n).outputProb ν (some target))
      pol.μ := by
    refine Integrable.of_bound
      (pol.measurable_evalTree_outputProb ν (some target) n).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (((pol.strategy ω).evalTree n).outputProb_nonneg hν (some target))]
    exact ((pol.strategy ω).evalTree n).outputProb_le_one hν (some target)
  rw [integral_sub (integrable_const _) hint]
  simp

theorem tendsto_truncOutputProb [Countable Q] [Countable α] [DecidableEq α]
    (pol : RandSeqPolicy Ω Q α) {ν : Q → ℝ} (hν : ∀ q, ν q ∈ Set.Icc 0 1) (a : α) :
    Tendsto (fun n : ℕ ↦ pol.truncOutputProb n ν a) atTop (nhds (pol.outputProb ν a)) := by
  have hconv : Tendsto
      (fun n : ℕ ↦ ∫ ω, ((pol.strategy ω).evalTree n).outputProb ν (some a) ∂pol.μ)
      atTop (nhds (∫ ω, (pol.strategy ω).outputProb ν a ∂pol.μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (pol.measurable_evalTree_outputProb ν (some a) n).aestronglyMeasurable)
      (integrable_const (1 : ℝ)) (fun n ↦ Eventually.of_forall fun ω ↦ ?_)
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
        (Eventually.of_forall fun ω ↦ (pol.strategy ω).outputProb_nonneg ν a)]
      unfold ennrealOutputProb
      refine lintegral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      exact (pol.strategy ω).ofReal_outputProb hν a
    have h_nn : 0 ≤ ∫ ω, (pol.strategy ω).outputProb ν a ∂pol.μ :=
      integral_nonneg fun ω ↦ (pol.strategy ω).outputProb_nonneg ν a
    rw [← ENNReal.toReal_ofReal h_nn, hofReal]; rfl
  simpa [truncOutputProb, hint_eq] using hconv

theorem tendsto_truncErrorProb [Countable Q] [Countable α] [DecidableEq α]
    (pol : RandSeqPolicy Ω Q α) {ν : Q → ℝ} (hν : ∀ q, ν q ∈ Set.Icc 0 1) (target : α) :
    Tendsto (fun n : ℕ ↦ pol.truncErrorProb n ν target) atTop (nhds (pol.errorProb ν target)) := by
  have heq : (fun n : ℕ ↦ pol.truncErrorProb n ν target) =
      fun n ↦ 1 - pol.truncOutputProb n ν target := funext fun n ↦
    pol.truncErrorProb_eq_one_sub_truncOutputProb n hν target
  rw [heq]; exact tendsto_const_nhds.sub (pol.tendsto_truncOutputProb hν target)

/-- **Unbounded Le Cam + Bretagnolle–Huber Two-Point Bound for `RandSeqPolicy`**:
for any unbounded randomized adaptive sequential policy `pol` over an arbitrary probability space
`(Ω, pol.μ)` (`[Countable Q] [Fintype Q] [Countable α]`), any environments $\nu_0, \nu_1 : Q \to
(0, 1)$, and any distinct target outputs $y_0 \neq y_1$, if `pol.ennrealExpectedTotalQueries ν₀ ≠ ⊤`
then
$$\frac{1}{4}\exp\left(-\sum_{q \in Q} \mathrm{pol}.\mathrm{expectedQueryCount}\ \nu_0\ q \cdot
    D_{\mathsf{KL}}(\nu_0(q) \| \nu_1(q))\right)
  \le \frac{1}{2}\left(\mathrm{pol}.\mathrm{errorProb}\ \nu_0\ y_0 +
      \mathrm{pol}.\mathrm{errorProb}\ \nu_1\ y_1\right)
  \le \max\left(\mathrm{pol}.\mathrm{errorProb}\ \nu_0\ y_0,
      \mathrm{pol}.\mathrm{errorProb}\ \nu_1\ y_1\right).$$ -/
theorem leCam_bretagnolle_huber_errorProb [Countable Q] [Fintype Q] [DecidableEq Q]
    [Countable α] [DecidableEq α] (pol : RandSeqPolicy Ω Q α)
    {ν₀ ν₁ : Q → ℝ} {y₀ y₁ : α}
    (hν₀ : ∀ q, ν₀ q ∈ Set.Ioo 0 1) (hν₁ : ∀ q, ν₁ q ∈ Set.Ioo 0 1) (hne : y₀ ≠ y₁)
    (hfin : pol.ennrealExpectedTotalQueries ν₀ ≠ ⊤) :
    (1 / 4) * Real.exp
        (-(∑ q : Q, pol.expectedQueryCount ν₀ q * InformationTheory.binaryKLDiv (ν₀ q) (ν₁ q))) ≤
      (1 / 2) * (pol.errorProb ν₀ y₀ + pol.errorProb ν₁ y₁) ∧
    (1 / 2) * (pol.errorProb ν₀ y₀ + pol.errorProb ν₁ y₁) ≤
      max (pol.errorProb ν₀ y₀) (pol.errorProb ν₁ y₁) := by
  have hν₀_icc : ∀ q, ν₀ q ∈ Set.Icc 0 1 := fun q ↦ ⟨(hν₀ q).left.le, (hν₀ q).right.le⟩
  have hν₁_icc : ∀ q, ν₁ q ∈ Set.Icc 0 1 := fun q ↦ ⟨(hν₁ q).left.le, (hν₁ q).right.le⟩
  have hkl_nn : ∀ q : Q, 0 ≤ InformationTheory.binaryKLDiv (ν₀ q) (ν₁ q) := fun q ↦
    InformationTheory.binaryKLDiv_nonneg (hν₀_icc q) (hν₁ q)
  have hq_fin : ∀ q : Q, pol.ennrealExpectedQueryCount ν₀ q ≠ ⊤ := fun q htop ↦ by
    have hle : pol.ennrealExpectedQueryCount ν₀ q ≤ pol.ennrealExpectedTotalQueries ν₀ := by
      rw [← pol.sum_ennrealExpectedQueryCount_eq_ennrealExpectedTotalQueries hν₀_icc]
      exact Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ q)
    rw [htop, top_le_iff] at hle; exact hfin hle
  set Ktot : ℝ := ∑ q : Q, pol.expectedQueryCount ν₀ q * InformationTheory.binaryKLDiv (ν₀ q) (ν₁ q)
  have htrunc : ∀ n : ℕ,
      (1 / 4) * Real.exp (-Ktot) ≤
        (1 / 2) * (pol.truncErrorProb n ν₀ y₀ + pol.truncErrorProb n ν₁ y₁) := by
    intro n
    let T_n : Ω → QueryTree Q (Option α) := fun ω ↦ (pol.strategy ω).evalTree n
    let q_n : Q → Ω → ℝ := fun q ω ↦ (T_n ω).expectedQueryCount ν₀ q
    have hq_int : ∀ q : Q, Integrable (q_n q) pol.μ := fun q ↦
      pol.integrable_evalTree_expectedQueryCount n hν₀_icc q
    have hq_le : ∀ q : Q, ∫ ω, q_n q ω ∂pol.μ ≤ pol.expectedQueryCount ν₀ q := fun q ↦ by
      have h_nn : ∀ ω, 0 ≤ q_n q ω := fun ω ↦ (T_n ω).expectedQueryCount_nonneg hν₀_icc q
      have hof : ENNReal.ofReal (∫ ω, q_n q ω ∂pol.μ) ≤ pol.ennrealExpectedQueryCount ν₀ q := by
        rw [ofReal_integral_eq_lintegral_ofReal (hq_int q) (Eventually.of_forall h_nn)]
        refine lintegral_mono fun ω ↦ ?_
        rw [SeqStrategy.ennrealExpectedQueryCount_def]
        exact le_iSup
          (fun k ↦ ENNReal.ofReal (((pol.strategy ω).evalTree k).expectedQueryCount ν₀ q)) n
      exact (ENNReal.ofReal_le_iff_le_toReal (hq_fin q)).mp hof
    let kl_n : Ω → ℝ := fun ω ↦ (T_n ω).transcriptKL ν₀ ν₁
    have hkl_eq : ∀ ω, kl_n ω =
        ∑ q : Q, q_n q ω * InformationTheory.binaryKLDiv (ν₀ q) (ν₁ q) := fun ω ↦
      (T_n ω).transcriptKL_eq_sum_expectedQueryCount_mul hν₀ hν₁
    have hkl_int : Integrable kl_n pol.μ := by
      simp_rw [show kl_n = fun ω ↦ ∑ q : Q, q_n q ω * InformationTheory.binaryKLDiv (ν₀ q) (ν₁ q)
        from funext hkl_eq]
      exact integrable_finsetSum Finset.univ fun q _ ↦ (hq_int q).mul_const _
    have hkl_int_le : ∫ ω, kl_n ω ∂pol.μ ≤ Ktot := by
      simp_rw [hkl_eq]
      rw [integral_finsetSum _ fun q _ ↦ (hq_int q).mul_const _]
      refine Finset.sum_le_sum fun q _ ↦ ?_
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (hq_le q) (hkl_nn q)
    let m : ℝ := -Ktot
    have hm_le : (1 / 4) * Real.exp m ≤ (1 / 4) * Real.exp (-∫ ω, kl_n ω ∂pol.μ) := by
      gcongr; linarith
    have herr₀_int := pol.integrable_evalTree_errorProb n hν₀_icc y₀
    have herr₁_int := pol.integrable_evalTree_errorProb n hν₁_icc y₁
    set μkl : ℝ := -∫ ω, kl_n ω ∂pol.μ
    have hpt : ∀ ω : Ω,
        (1 / 4) * Real.exp μkl * (1 - μkl) - (1 / 4) * Real.exp μkl * kl_n ω ≤
          (1 / 2) * ((T_n ω).errorProb ν₀ (some y₀) + (T_n ω).errorProb ν₁ (some y₁)) := by
      intro ω
      have hs := ((T_n ω).leCam_bretagnolle_huber_errorProb hν₀ hν₁
        (fun h ↦ hne (Option.some.inj h))).left
      have htan : Real.exp μkl * (1 + (-kl_n ω) - μkl) ≤ Real.exp (-kl_n ω) := by
        have h1 := Real.add_one_le_exp (-kl_n ω - μkl)
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos μkl).le
        calc Real.exp μkl * (1 + (-kl_n ω) - μkl)
          _ = Real.exp μkl * (-kl_n ω - μkl + 1) := by ring
          _ ≤ Real.exp μkl * Real.exp (-kl_n ω - μkl) := hmul
          _ = Real.exp (-kl_n ω) := by rw [← Real.exp_add]; congr 1; ring
      nlinarith
    have hint_lhs : Integrable (fun ω ↦
        (1 / 4) * Real.exp μkl * (1 - μkl) - (1 / 4) * Real.exp μkl * kl_n ω) pol.μ :=
      (integrable_const _).sub (hkl_int.const_mul _)
    have hint_rhs : Integrable (fun ω ↦
        (1 / 2) * ((T_n ω).errorProb ν₀ (some y₀) + (T_n ω).errorProb ν₁ (some y₁))) pol.μ :=
      (herr₀_int.add herr₁_int).const_mul _
    have hint_le := integral_mono hint_lhs hint_rhs hpt
    have hlhs_val :
        ∫ ω, ((1 / 4) * Real.exp μkl * (1 - μkl) - (1 / 4) * Real.exp μkl * kl_n ω) ∂pol.μ =
          (1 / 4) * Real.exp μkl := by
      rw [integral_sub (integrable_const _) (hkl_int.const_mul _), integral_const,
        integral_const_mul]
      simp only [smul_eq_mul, probReal_univ, one_mul]
      have hkl_val : ∫ ω, kl_n ω ∂pol.μ = -μkl := by dsimp only [μkl]; ring
      rw [hkl_val]; ring
    have hrhs_val :
        ∫ ω, (1 / 2) * ((T_n ω).errorProb ν₀ (some y₀) + (T_n ω).errorProb ν₁ (some y₁)) ∂pol.μ =
          (1 / 2) * (pol.truncErrorProb n ν₀ y₀ + pol.truncErrorProb n ν₁ y₁) := by
      rw [integral_const_mul, integral_add herr₀_int herr₁_int]; rfl
    rw [hlhs_val, hrhs_val] at hint_le
    exact hm_le.trans hint_le
  refine ⟨?_, ?_⟩
  · have ht : Tendsto
        (fun n : ℕ ↦ (1 / 2) * (pol.truncErrorProb n ν₀ y₀ + pol.truncErrorProb n ν₁ y₁))
        atTop (nhds ((1 / 2) * (pol.errorProb ν₀ y₀ + pol.errorProb ν₁ y₁))) :=
      tendsto_const_nhds.mul
        ((pol.tendsto_truncErrorProb hν₀_icc y₀).add (pol.tendsto_truncErrorProb hν₁_icc y₁))
    exact ge_of_tendsto ht (Eventually.of_forall htrunc)
  · linarith [le_max_left (pol.errorProb ν₀ y₀) (pol.errorProb ν₁ y₁),
      le_max_right (pol.errorProb ν₀ y₀) (pol.errorProb ν₁ y₁)]

/-- **Unbounded Per-Coordinate Total-Variation Lower Bound for `RandSeqPolicy`** (Section 5,
line 707): if query environments $\nu_0, \nu_1 : Q \to [0, 1]$ agree on all queries $q' \neq q$ and
$y_0 \neq y_1$, then for any unbounded randomized policy `pol`,
$$\mathrm{ENNReal.ofReal}\left(1 - (\mathrm{pol}.\mathrm{errorProb}\ \nu_0\ y_0 +
    \mathrm{pol}.\mathrm{errorProb}\ \nu_1\ y_1)\right)
  \le \mathrm{pol}.\mathrm{ennrealExpectedQueryCount}\ \nu_0\ q.$$ -/
theorem one_sub_errorProb_le_ennrealExpectedQueryCount [Countable Q] [DecidableEq Q]
    [Countable α] [DecidableEq α] (pol : RandSeqPolicy Ω Q α)
    {ν₀ ν₁ : Q → ℝ} {q : Q} {y₀ y₁ : α}
    (hν₀ : ∀ q', ν₀ q' ∈ Set.Icc 0 1) (hν₁ : ∀ q', ν₁ q' ∈ Set.Icc 0 1)
    (h_other : ∀ q' : Q, q' ≠ q → ν₀ q' = ν₁ q') (hne : y₀ ≠ y₁) :
    ENNReal.ofReal (1 - (pol.errorProb ν₀ y₀ + pol.errorProb ν₁ y₁)) ≤
      pol.ennrealExpectedQueryCount ν₀ q := by
  have htrunc : ∀ n : ℕ,
      ENNReal.ofReal (1 - (pol.truncErrorProb n ν₀ y₀ + pol.truncErrorProb n ν₁ y₁)) ≤
        pol.ennrealExpectedQueryCount ν₀ q := by
    intro n
    let T_n : Ω → QueryTree Q (Option α) := fun ω ↦ (pol.strategy ω).evalTree n
    let g : Ω → ℝ := fun ω ↦ (T_n ω).expectedQueryCount ν₀ q
    have hg_int : Integrable g pol.μ := pol.integrable_evalTree_expectedQueryCount n hν₀ q
    have herr₀_int := pol.integrable_evalTree_errorProb n hν₀ y₀
    have herr₁_int := pol.integrable_evalTree_errorProb n hν₁ y₁
    have hpt : ∀ ω : Ω,
        1 - ((T_n ω).errorProb ν₀ (some y₀) + (T_n ω).errorProb ν₁ (some y₁)) ≤ g ω := fun ω ↦ by
      have hlecam := ((T_n ω).leCam_two_point_errorProb hν₀ hν₁
        (fun h ↦ hne (Option.some.inj h))).left
      have htv := QueryTree.transcriptTV_le_expectedQueryCount (T_n ω) hν₀ hν₁ h_other
      linarith
    have hadd : Integrable
        (fun ω ↦ (T_n ω).errorProb ν₀ (some y₀) + (T_n ω).errorProb ν₁ (some y₁)) pol.μ :=
      herr₀_int.add herr₁_int
    have hint_le :
        (∫ ω, (1 - ((T_n ω).errorProb ν₀ (some y₀) + (T_n ω).errorProb ν₁ (some y₁))) ∂pol.μ) ≤
          ∫ ω, g ω ∂pol.μ :=
      integral_mono ((integrable_const (1 : ℝ)).sub hadd) hg_int hpt
    have hlhs :
        (∫ ω, (1 - ((T_n ω).errorProb ν₀ (some y₀) + (T_n ω).errorProb ν₁ (some y₁))) ∂pol.μ) =
          1 - (pol.truncErrorProb n ν₀ y₀ + pol.truncErrorProb n ν₁ y₁) := by
      rw [integral_sub (integrable_const (1 : ℝ)) hadd,
        integral_add herr₀_int herr₁_int, integral_const, smul_eq_mul, probReal_univ, one_mul]
      rfl
    rw [hlhs] at hint_le
    refine (ENNReal.ofReal_le_ofReal hint_le).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hg_int
      (Eventually.of_forall fun ω ↦ (T_n ω).expectedQueryCount_nonneg hν₀ q)]
    refine lintegral_mono fun ω ↦ ?_
    rw [SeqStrategy.ennrealExpectedQueryCount_def]
    exact le_iSup (fun k ↦ ENNReal.ofReal (((pol.strategy ω).evalTree k).expectedQueryCount ν₀ q)) n
  have ht : Tendsto
      (fun n : ℕ ↦
        ENNReal.ofReal (1 - (pol.truncErrorProb n ν₀ y₀ + pol.truncErrorProb n ν₁ y₁)))
      atTop (nhds (ENNReal.ofReal (1 - (pol.errorProb ν₀ y₀ + pol.errorProb ν₁ y₁)))) :=
    ENNReal.tendsto_ofReal
      (tendsto_const_nhds.sub
        ((pol.tendsto_truncErrorProb hν₀ y₀).add (pol.tendsto_truncErrorProb hν₁ y₁)))
  exact le_of_tendsto ht (Eventually.of_forall htrunc)

end RandSeqPolicy

end Papers.arxiv_2309_03986
