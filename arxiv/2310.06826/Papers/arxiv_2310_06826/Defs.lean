module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Endre Csóka, András Pongrácz, "Finding
   cliques and dense subgraphs using edge queries", arXiv:2310.06826,
   https://arxiv.org/abs/2310.06826, DOI: https://doi.org/10.1016/j.disc.2026.115226. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs

import Mathlib.Data.Set.Card

/-!
# Core Definitions for Adaptive Clique and Dense Subgraph Edge Queries (`arXiv:2310.06826`)

Shared definitions and foundational API under standard Lean axioms for Endre Csóka and András
Pongrácz, *Finding cliques and dense subgraphs using edge queries*
(`ECs_AP_cliques.tex`, `arXiv:2310.06826`, DOI:
`10.1016/j.disc.2026.115226`), stated on canonical `Mathlib` carriers (`SimpleGraph`,
`SimpleGraph.binomialRandom`, `SimpleGraph.Subgraph.IsMatching`,
`SimpleGraph.Subgraph.IsPerfectMatching`, `SimpleGraph.IsClique`, `Real.binEntropy`,
`Real.logb`, and `Filter.limsup`).

## Main declarations

- `Papers.arxiv_2310_06826.halfProb`, `Papers.arxiv_2310_06826.erdosRenyiHalf`:
  the binomial random graph law `G(Fin n, 1 / 2)`.
- `Papers.arxiv_2310_06826.binEntropyTwo`: base-2 binary Shannon entropy
  `H(p) = -p log₂ p - (1 - p) log₂ (1 - p)`.
- `Papers.arxiv_2310_06826.inducedEdgeDensity`: edge density of an induced subgraph `G[S]`.
- `Papers.arxiv_2310_06826.VertexPair`, `Papers.arxiv_2310_06826.RoundQueryAlg`,
  `Papers.arxiv_2310_06826.AchievesClique`, `Papers.arxiv_2310_06826.alphaStarClique`,
  `Papers.arxiv_2310_06826.AchievesDense`, `Papers.arxiv_2310_06826.alphaStarDense`:
  the `ℓ`-adaptive edge-query model and asymptotic size thresholds `α_⋆(δ, ℓ)` and
  `α_⋆(δ, ℓ, η)`.
- `Papers.arxiv_2310_06826.IsCriticalEdge`, `Papers.arxiv_2310_06826.IsOutwardCriticalEdge`,
  `Papers.arxiv_2310_06826.gamma`, `Papers.arxiv_2310_06826.gammaPrime`:
  critical edges of edge-labeled complete graphs and asymptotic minimax ratios `γ(ℓ)` and
  `γ'(ℓ)` (Questions 4 and 5).
- `Papers.arxiv_2310_06826.AltColor`, `Papers.arxiv_2310_06826.IsAltVertexSeq`,
  `Papers.arxiv_2310_06826.HasAltCycle`, `Papers.arxiv_2310_06826.HasAltPathBlueGe`,
  `Papers.arxiv_2310_06826.betaAlt`: alternating paths and cycles in two-colored graphs and
  extremal blue-edge count `β_k(x)` (Lemma 9).
- `Papers.arxiv_2310_06826.denseRatio`, `Papers.arxiv_2310_06826.denseObj`,
  `Papers.arxiv_2310_06826.denseStationarySet`, `Papers.arxiv_2310_06826.denseMOne`,
  `Papers.arxiv_2310_06826.denseAlphaOne`, `Papers.arxiv_2310_06826.denseAlphaTwo`,
  `Papers.arxiv_2310_06826.denseAlphaZero`: implicit upper-bound quantities for dense
  subgraphs (Theorem 3, Proposition 12).

## Source correspondence

- Section 1, lines 199–335: `erdosRenyiHalf`, `binEntropyTwo`,
  `RoundQueryAlg`, `alphaStarClique`, `alphaStarDense`, `denseMOne`, `denseAlphaOne`,
  `denseAlphaTwo`, `denseAlphaZero`.
- Section 2, Questions 4 and 5 and Lemma 9, lines 347–407, 468–478: `IsCriticalEdge`,
  `IsOutwardCriticalEdge`, `criticalRatio`, `gamma`, `criticalRatioPrime`, `gammaPrime`,
  `HasAltCycle`, `HasAltPathBlueGe`, `betaAlt`.
-/

public section

namespace Papers.arxiv_2310_06826

open MeasureTheory ProbabilityTheory SimpleGraph Filter

/-! ### Erdős–Rényi Law `G(n, 1 / 2)`, Base-2 Entropy, and Induced Edge Density -/

/-- Edge probability `1 / 2` in the unit interval `[0, 1]`. -/
noncomputable def halfProb : unitInterval :=
  ⟨1 / 2, by norm_num, by norm_num⟩

@[simp]
theorem coe_halfProb : (halfProb : ℝ) = 1 / 2 := by rfl

/-- The Erdős–Rényi binomial random graph distribution `G(n, 1 / 2)` on `Fin n`. -/
noncomputable abbrev erdosRenyiHalf (n : ℕ) : Measure (SimpleGraph (Fin n)) :=
  SimpleGraph.binomialRandom (Fin n) halfProb

/-- Base-2 binary Shannon entropy `H(p) = -p log₂ p - (1 - p) log₂ (1 - p)`, defined via
`Real.binEntropy p / Real.log 2`. -/
noncomputable def binEntropyTwo (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

theorem binEntropyTwo_def : binEntropyTwo = fun p ↦ Real.binEntropy p / Real.log 2 := by rfl

theorem binEntropyTwo_apply (p : ℝ) : binEntropyTwo p = Real.binEntropy p / Real.log 2 := by rfl

/-- Explicit base-2 logarithm expansion of `binEntropyTwo`. -/
theorem binEntropyTwo_eq_logb (p : ℝ) :
    binEntropyTwo p = -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p) := by
  rw [binEntropyTwo_apply, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog, Real.logb]
  ring

@[simp]
theorem binEntropyTwo_zero : binEntropyTwo 0 = 0 := by
  simp [binEntropyTwo_apply]

@[simp]
theorem binEntropyTwo_one : binEntropyTwo 1 = 0 := by
  simp [binEntropyTwo_apply]

@[simp]
theorem binEntropyTwo_two_inv : binEntropyTwo 2⁻¹ = 1 := by
  have hlog : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  rw [binEntropyTwo_apply, Real.binEntropy_two_inv, div_self hlog]

theorem binEntropyTwo_half : binEntropyTwo (1 / 2) = 1 := by
  simpa only [one_div] using binEntropyTwo_two_inv

theorem binEntropyTwo_one_sub (p : ℝ) : binEntropyTwo (1 - p) = binEntropyTwo p := by
  rw [binEntropyTwo_apply, binEntropyTwo_apply, Real.binEntropy_one_sub]

/-- Edge density of the induced subgraph `G[S]`, equal to the number of edges of `G` with both
endpoints in `S` divided by `(S.card).choose 2`. -/
noncomputable def inducedEdgeDensity {V : Type*} (G : SimpleGraph V) (S : Finset V) : ℝ :=
  ((G.induce (S : Set V)).edgeSet.ncard : ℝ) / ((S.card.choose 2 : ℕ) : ℝ)

theorem inducedEdgeDensity_def {V : Type*} (G : SimpleGraph V) :
    inducedEdgeDensity G = fun S : Finset V ↦
      ((G.induce (S : Set V)).edgeSet.ncard : ℝ) / ((S.card.choose 2 : ℕ) : ℝ) := by rfl

@[simp]
theorem inducedEdgeDensity_apply {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    inducedEdgeDensity G S =
      ((G.induce (S : Set V)).edgeSet.ncard : ℝ) / ((S.card.choose 2 : ℕ) : ℝ) := by rfl

/-! ### Unordered Distinct Vertex Pairs and `ℓ`-Adaptive Edge-Query Algorithms -/

/-- An unordered pair of distinct vertices in `Fin n`, i.e., an edge of the complete graph
`K_n`. -/
abbrev VertexPair (n : ℕ) : Type :=
  {e : Sym2 (Fin n) // ¬ e.IsDiag}

/-- Constructor for an unordered pair of distinct vertices in `Fin n`. -/
def mkVertexPair {n : ℕ} (u v : Fin n) (h : u ≠ v) : VertexPair n :=
  ⟨s(u, v), by simpa using h⟩

@[simp]
theorem coe_mkVertexPair {n : ℕ} (u v : Fin n) (h : u ≠ v) :
    (mkVertexPair u v h : Sym2 (Fin n)) = s(u, v) := by rfl

theorem mkVertexPair_symm {n : ℕ} (u v : Fin n) (h : u ≠ v) :
    mkVertexPair u v h = mkVertexPair v u h.symm :=
  Subtype.ext Sym2.eq_swap

/-- Whether a vertex pair `e` is present as an edge in `G : SimpleGraph (Fin n)`. -/
noncomputable def queryEdge {n : ℕ} (G : SimpleGraph (Fin n)) (e : VertexPair n) : Bool := by
  classical exact decide ((e : Sym2 (Fin n)) ∈ G.edgeSet)

@[simp]
theorem queryEdge_eq_true_iff {n : ℕ} (G : SimpleGraph (Fin n)) (e : VertexPair n) :
    queryEdge G e = true ↔ (e : Sym2 (Fin n)) ∈ G.edgeSet := by
  classical simp [queryEdge]

@[simp]
theorem queryEdge_eq_false_iff {n : ℕ} (G : SimpleGraph (Fin n)) (e : VertexPair n) :
    queryEdge G e = false ↔ (e : Sym2 (Fin n)) ∉ G.edgeSet := by
  classical simp [queryEdge]

/-- Deterministic `r`-round adaptive edge-query algorithm on `Fin n` outputting a vertex set
`Finset (Fin n)`. In each round, a batch list of vertex pairs is queried simultaneously, and
subsequent rounds depend solely on the Boolean edge-membership answers from earlier rounds. -/
inductive RoundQueryAlg (n : ℕ) : ℕ → Type
  | done (out : Finset (Fin n)) : RoundQueryAlg n 0
  | step {r : ℕ} (queries : List (VertexPair n))
      (next : (Fin queries.length → Bool) → RoundQueryAlg n r) :
      RoundQueryAlg n (r + 1)

/-- Output vertex subset produced by `alg` when executed on `G`. -/
noncomputable def RoundQueryAlg.output {n r : ℕ} :
    RoundQueryAlg n r → SimpleGraph (Fin n) → Finset (Fin n)
  | .done out, _ => out
  | .step queries next, G => (next fun i ↦ queryEdge G (queries.get i)).output G

@[simp]
theorem RoundQueryAlg.output_done {n : ℕ} (out : Finset (Fin n)) (G : SimpleGraph (Fin n)) :
    (RoundQueryAlg.done out).output G = out := by rfl

@[simp]
theorem RoundQueryAlg.output_step {n r : ℕ} (queries : List (VertexPair n))
    (next : (Fin queries.length → Bool) → RoundQueryAlg n r) (G : SimpleGraph (Fin n)) :
    (RoundQueryAlg.step queries next).output G =
      (next fun i ↦ queryEdge G (queries.get i)).output G := by rfl

/-- Complete chronological trace of `(pair, roundIndex)` queries issued by `alg` on `G`, with
0-indexed round numbers in `Fin r`. -/
noncomputable def RoundQueryAlg.trace {n : ℕ} :
    {r : ℕ} → RoundQueryAlg n r → SimpleGraph (Fin n) → List (VertexPair n × Fin r)
  | 0, .done _, _ => []
  | _ + 1, .step queries next, G =>
      (queries.map fun e ↦ (e, (0 : Fin (_ + 1)))) ++
        ((next fun i ↦ queryEdge G (queries.get i)).trace G).map fun p ↦ (p.1, p.2.succ)

@[simp]
theorem RoundQueryAlg.trace_done {n : ℕ} (out : Finset (Fin n)) (G : SimpleGraph (Fin n)) :
    (RoundQueryAlg.done out).trace G = [] := by rfl

@[simp]
theorem RoundQueryAlg.trace_step {n r : ℕ} (queries : List (VertexPair n))
    (next : (Fin queries.length → Bool) → RoundQueryAlg n r) (G : SimpleGraph (Fin n)) :
    (RoundQueryAlg.step queries next).trace G =
      (queries.map fun e ↦ (e, (0 : Fin (r + 1)))) ++
        ((next fun i ↦ queryEdge G (queries.get i)).trace G).map fun p ↦ (p.1, p.2.succ) := by
  rfl

/-- Total number of edge queries issued by `alg` on `G`. -/
noncomputable def RoundQueryAlg.totalQueries {n r : ℕ} (alg : RoundQueryAlg n r)
    (G : SimpleGraph (Fin n)) : ℕ :=
  (alg.trace G).length

@[simp]
theorem RoundQueryAlg.totalQueries_done {n : ℕ} (out : Finset (Fin n))
    (G : SimpleGraph (Fin n)) :
    (RoundQueryAlg.done out).totalQueries G = 0 := by rfl

@[simp]
theorem RoundQueryAlg.totalQueries_step {n r : ℕ} (queries : List (VertexPair n))
    (next : (Fin queries.length → Bool) → RoundQueryAlg n r) (G : SimpleGraph (Fin n)) :
    (RoundQueryAlg.step queries next).totalQueries G =
      queries.length + (next fun i ↦ queryEdge G (queries.get i)).totalQueries G := by
  simp [RoundQueryAlg.totalQueries]

/-- Finite set of distinct vertex pairs queried at least once by `alg` on `G`. -/
noncomputable def RoundQueryAlg.queriedPairs {n r : ℕ} (alg : RoundQueryAlg n r)
    (G : SimpleGraph (Fin n)) : Finset (VertexPair n) :=
  ((alg.trace G).map Prod.fst).toFinset

@[simp]
theorem RoundQueryAlg.mem_queriedPairs {n r : ℕ} (alg : RoundQueryAlg n r)
    (G : SimpleGraph (Fin n)) (e : VertexPair n) :
    e ∈ alg.queriedPairs G ↔ ∃ t : Fin r, (e, t) ∈ alg.trace G := by
  simp [RoundQueryAlg.queriedPairs]

/-- An execution uncovers the induced subgraph on `S` if every pair of distinct vertices in `S`
was queried at some point during the execution. -/
def RoundQueryAlg.Uncovers {n r : ℕ} (alg : RoundQueryAlg n r) (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, (h : u ≠ v) → mkVertexPair u v h ∈ alg.queriedPairs G

@[simp]
theorem RoundQueryAlg.uncovers_iff {n r : ℕ} (alg : RoundQueryAlg n r) (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) :
    alg.Uncovers G S ↔
      ∀ u ∈ S, ∀ v ∈ S, (h : u ≠ v) → mkVertexPair u v h ∈ alg.queriedPairs G := by
  rfl

/-- Asymptotic achievability of cliques of size `α log₂ n` in `G(n, 1 / 2)` with high
probability using at most `ℓ` adaptive rounds (`ℓ = ⊤` for unboundedly many sequential rounds)
and at most `n ^ δ` edge queries. -/
def AchievesClique (δ : ℝ) (ℓ : ℕ∞) (α : ℝ) : Prop :=
  ∃ alg : (n : ℕ) → Σ r : ℕ, RoundQueryAlg n r,
    (∀ᶠ n in atTop, (((alg n).1 : ℕ∞) ≤ ℓ) ∧
      ∀ G : SimpleGraph (Fin n), (((alg n).2.totalQueries G : ℕ) : ℝ) ≤ (n : ℝ) ^ δ) ∧
    Tendsto (fun n ↦ (erdosRenyiHalf n).real
      {G : SimpleGraph (Fin n) |
        (alg n).2.Uncovers G ((alg n).2.output G) ∧
        G.IsClique (((alg n).2.output G : Finset (Fin n)) : Set (Fin n)) ∧
        α * Real.logb 2 n ≤ (((alg n).2.output G).card : ℝ)}) atTop (nhds 1)

theorem achievesClique_iff (δ : ℝ) (ℓ : ℕ∞) (α : ℝ) :
    AchievesClique δ ℓ α ↔
      ∃ alg : (n : ℕ) → Σ r : ℕ, RoundQueryAlg n r,
        (∀ᶠ n in atTop, (((alg n).1 : ℕ∞) ≤ ℓ) ∧
          ∀ G : SimpleGraph (Fin n), (((alg n).2.totalQueries G : ℕ) : ℝ) ≤ (n : ℝ) ^ δ) ∧
        Tendsto (fun n ↦ (erdosRenyiHalf n).real
          {G : SimpleGraph (Fin n) |
            (alg n).2.Uncovers G ((alg n).2.output G) ∧
            G.IsClique (((alg n).2.output G : Finset (Fin n)) : Set (Fin n)) ∧
            α * Real.logb 2 n ≤ (((alg n).2.output G).card : ℝ)}) atTop (nhds 1) := by
  rfl

/-- Supremum `α_⋆(δ, ℓ)` of `α` for which an `ℓ`-adaptive algorithm making at most `n ^ δ`
edge queries finds an uncovered clique of size at least `α log₂ n` in `G(n, 1 / 2)` with high
probability. -/
noncomputable def alphaStarClique (δ : ℝ) (ℓ : ℕ∞) : ℝ :=
  sSup {α : ℝ | AchievesClique δ ℓ α}

theorem alphaStarClique_def (δ : ℝ) (ℓ : ℕ∞) :
    alphaStarClique δ ℓ = sSup {α : ℝ | AchievesClique δ ℓ α} := by rfl

/-- Asymptotic achievability of induced subgraphs of size at least `α log₂ n` and edge density
at least `η` in `G(n, 1 / 2)` with high probability using at most `ℓ` adaptive rounds and at
most `n ^ δ` edge queries. -/
def AchievesDense (δ : ℝ) (ℓ : ℕ∞) (η α : ℝ) : Prop :=
  ∃ alg : (n : ℕ) → Σ r : ℕ, RoundQueryAlg n r,
    (∀ᶠ n in atTop, (((alg n).1 : ℕ∞) ≤ ℓ) ∧
      ∀ G : SimpleGraph (Fin n), (((alg n).2.totalQueries G : ℕ) : ℝ) ≤ (n : ℝ) ^ δ) ∧
    Tendsto (fun n ↦ (erdosRenyiHalf n).real
      {G : SimpleGraph (Fin n) |
        (alg n).2.Uncovers G ((alg n).2.output G) ∧
        2 ≤ ((alg n).2.output G).card ∧
        η ≤ inducedEdgeDensity G ((alg n).2.output G) ∧
        α * Real.logb 2 n ≤ (((alg n).2.output G).card : ℝ)}) atTop (nhds 1)

theorem achievesDense_iff (δ : ℝ) (ℓ : ℕ∞) (η α : ℝ) :
    AchievesDense δ ℓ η α ↔
      ∃ alg : (n : ℕ) → Σ r : ℕ, RoundQueryAlg n r,
        (∀ᶠ n in atTop, (((alg n).1 : ℕ∞) ≤ ℓ) ∧
          ∀ G : SimpleGraph (Fin n), (((alg n).2.totalQueries G : ℕ) : ℝ) ≤ (n : ℝ) ^ δ) ∧
        Tendsto (fun n ↦ (erdosRenyiHalf n).real
          {G : SimpleGraph (Fin n) |
            (alg n).2.Uncovers G ((alg n).2.output G) ∧
            2 ≤ ((alg n).2.output G).card ∧
            η ≤ inducedEdgeDensity G ((alg n).2.output G) ∧
            α * Real.logb 2 n ≤ (((alg n).2.output G).card : ℝ)}) atTop (nhds 1) := by
  rfl

/-- Supremum `α_⋆(δ, ℓ, η)` of `α` for which an `ℓ`-adaptive algorithm making at most `n ^ δ`
edge queries finds an uncovered induced subgraph of size at least `α log₂ n` and edge density
at least `η` in `G(n, 1 / 2)` with high probability. -/
noncomputable def alphaStarDense (δ : ℝ) (ℓ : ℕ∞) (η : ℝ) : ℝ :=
  sSup {α : ℝ | AchievesDense δ ℓ η α}

theorem alphaStarDense_def (δ : ℝ) (ℓ : ℕ∞) (η : ℝ) :
    alphaStarDense δ ℓ η = sSup {α : ℝ | AchievesDense δ ℓ η α} := by rfl

/-! ### Critical Edges in Edge-Labeled Complete Graphs and `γ(ℓ)`, `γ'(ℓ)` -/

/-- An edge `e` of `K_N` is critical relative to edge labeling `lam` and subgraph `μ` if there
exists an edge `m` of `μ` sharing an endpoint with `e` such that `lam e < lam m`. -/
def IsCriticalEdge {N : ℕ} (lam : VertexPair N → ℕ)
    (μ : (⊤ : SimpleGraph (Fin N)).Subgraph) (e : VertexPair N) : Prop :=
  ∃ m : VertexPair N, (m : Sym2 (Fin N)) ∈ μ.edgeSet ∧
    (∃ v : Fin N, v ∈ (e : Sym2 (Fin N)) ∧ v ∈ (m : Sym2 (Fin N))) ∧
    lam e < lam m

@[simp]
theorem isCriticalEdge_iff {N : ℕ} (lam : VertexPair N → ℕ)
    (μ : (⊤ : SimpleGraph (Fin N)).Subgraph) (e : VertexPair N) :
    IsCriticalEdge lam μ e ↔
      ∃ m : VertexPair N, (m : Sym2 (Fin N)) ∈ μ.edgeSet ∧
        (∃ v : Fin N, v ∈ (e : Sym2 (Fin N)) ∧ v ∈ (m : Sym2 (Fin N))) ∧
        lam e < lam m := by
  rfl

/-- An outward critical edge is a critical edge `e` not having both endpoints in `μ.verts`
(hence, when `μ` is a matching, having exactly one endpoint covered by `μ`). -/
def IsOutwardCriticalEdge {N : ℕ} (lam : VertexPair N → ℕ)
    (μ : (⊤ : SimpleGraph (Fin N)).Subgraph) (e : VertexPair N) : Prop :=
  IsCriticalEdge lam μ e ∧ ¬ ∀ v ∈ (e : Sym2 (Fin N)), v ∈ μ.verts

@[simp]
theorem isOutwardCriticalEdge_iff {N : ℕ} (lam : VertexPair N → ℕ)
    (μ : (⊤ : SimpleGraph (Fin N)).Subgraph) (e : VertexPair N) :
    IsOutwardCriticalEdge lam μ e ↔
      IsCriticalEdge lam μ e ∧ ¬ ∀ v ∈ (e : Sym2 (Fin N)), v ∈ μ.verts := by
  rfl

/-- Number of critical edges of `K_N` divided by `(2M).choose 2`. -/
noncomputable def criticalRatio (M N : ℕ) (lam : VertexPair N → ℕ)
    (μ : (⊤ : SimpleGraph (Fin N)).Subgraph) : ℝ :=
  ({e : VertexPair N | IsCriticalEdge lam μ e}.ncard : ℝ) / (((2 * M).choose 2 : ℕ) : ℝ)

@[simp]
theorem criticalRatio_apply (M N : ℕ) (lam : VertexPair N → ℕ)
    (μ : (⊤ : SimpleGraph (Fin N)).Subgraph) :
    criticalRatio M N lam μ =
      ({e : VertexPair N | IsCriticalEdge lam μ e}.ncard : ℝ) /
        (((2 * M).choose 2 : ℕ) : ℝ) := by
  rfl

/-- Minimum of `criticalRatio M N lam μ` over all matchings `μ` of size `M` in `K_N`. -/
noncomputable def minCriticalRatio (M N : ℕ) (lam : VertexPair N → ℕ) : ℝ :=
  sInf (criticalRatio M N lam ''
    {μ : (⊤ : SimpleGraph (Fin N)).Subgraph | μ.IsMatching ∧ μ.edgeSet.ncard = M})

theorem minCriticalRatio_def (M N : ℕ) (lam : VertexPair N → ℕ) :
    minCriticalRatio M N lam =
      sInf (criticalRatio M N lam ''
        {μ : (⊤ : SimpleGraph (Fin N)).Subgraph | μ.IsMatching ∧ μ.edgeSet.ncard = M}) := by
  rfl

/-- Maximum over `ℓ`-labelings `lam` of `minCriticalRatio M N lam`. -/
noncomputable def maxMinCriticalRatio (ℓ : ℕ∞) (M N : ℕ) : ℝ :=
  sSup (minCriticalRatio M N '' {lam : VertexPair N → ℕ | ∀ e, (lam e : ℕ∞) < ℓ})

theorem maxMinCriticalRatio_def (ℓ : ℕ∞) (M N : ℕ) :
    maxMinCriticalRatio ℓ M N =
      sSup (minCriticalRatio M N '' {lam : VertexPair N → ℕ | ∀ e, (lam e : ℕ∞) < ℓ}) := by
  rfl

/-- Supremum over `N ≥ 2M` of `maxMinCriticalRatio ℓ M N`. -/
noncomputable def gammaAt (ℓ : ℕ∞) (M : ℕ) : ℝ :=
  sSup (maxMinCriticalRatio ℓ M '' {N : ℕ | 2 * M ≤ N})

theorem gammaAt_def (ℓ : ℕ∞) (M : ℕ) :
    gammaAt ℓ M = sSup (maxMinCriticalRatio ℓ M '' {N : ℕ | 2 * M ≤ N}) := by rfl

/-- Asymptotic minimax critical-edge ratio `γ(ℓ)` over matchings of size `M` in `K_N`
(`N ≥ 2M`) as `M → ∞`. -/
noncomputable def gamma (ℓ : ℕ∞) : ℝ :=
  if 1 ≤ ℓ then limsup (gammaAt ℓ) atTop else 0

theorem gamma_def (ℓ : ℕ∞) :
    gamma ℓ = if 1 ≤ ℓ then limsup (gammaAt ℓ) atTop else 0 := by rfl

@[simp]
theorem gamma_of_one_le {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) :
    gamma ℓ = limsup (gammaAt ℓ) atTop := by
  simp [gamma, hℓ]

/-- Number of critical edges of `K_N` divided by `N.choose 2`. -/
noncomputable def criticalRatioPrime (N : ℕ) (lam : VertexPair N → ℕ)
    (μ : (⊤ : SimpleGraph (Fin N)).Subgraph) : ℝ :=
  ({e : VertexPair N | IsCriticalEdge lam μ e}.ncard : ℝ) / ((N.choose 2 : ℕ) : ℝ)

@[simp]
theorem criticalRatioPrime_apply (N : ℕ) (lam : VertexPair N → ℕ)
    (μ : (⊤ : SimpleGraph (Fin N)).Subgraph) :
    criticalRatioPrime N lam μ =
      ({e : VertexPair N | IsCriticalEdge lam μ e}.ncard : ℝ) / ((N.choose 2 : ℕ) : ℝ) := by
  rfl

/-- Minimum of `criticalRatioPrime N lam μ` over all perfect matchings `μ` of `K_N`. -/
noncomputable def minCriticalRatioPrime (N : ℕ) (lam : VertexPair N → ℕ) : ℝ :=
  sInf (criticalRatioPrime N lam ''
    {μ : (⊤ : SimpleGraph (Fin N)).Subgraph | μ.IsPerfectMatching})

theorem minCriticalRatioPrime_def (N : ℕ) (lam : VertexPair N → ℕ) :
    minCriticalRatioPrime N lam =
      sInf (criticalRatioPrime N lam ''
        {μ : (⊤ : SimpleGraph (Fin N)).Subgraph | μ.IsPerfectMatching}) := by
  rfl

/-- Maximum over `ℓ`-labelings `lam` of `K_{2M}` of `minCriticalRatioPrime (2M) lam`. -/
noncomputable def gammaPrimeAt (ℓ : ℕ∞) (M : ℕ) : ℝ :=
  sSup (minCriticalRatioPrime (2 * M) ''
    {lam : VertexPair (2 * M) → ℕ | ∀ e, (lam e : ℕ∞) < ℓ})

theorem gammaPrimeAt_def (ℓ : ℕ∞) (M : ℕ) :
    gammaPrimeAt ℓ M =
      sSup (minCriticalRatioPrime (2 * M) ''
        {lam : VertexPair (2 * M) → ℕ | ∀ e, (lam e : ℕ∞) < ℓ}) := by
  rfl

/-- Asymptotic minimax critical-edge ratio `γ'(ℓ)` for perfect matchings in `K_{2M}` as
`M → ∞`. -/
noncomputable def gammaPrime (ℓ : ℕ∞) : ℝ :=
  if 1 ≤ ℓ then limsup (gammaPrimeAt ℓ) atTop else 0

theorem gammaPrime_def (ℓ : ℕ∞) :
    gammaPrime ℓ = if 1 ≤ ℓ then limsup (gammaPrimeAt ℓ) atTop else 0 := by rfl

@[simp]
theorem gammaPrime_of_one_le {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) :
    gammaPrime ℓ = limsup (gammaPrimeAt ℓ) atTop := by
  simp [gammaPrime, hℓ]

/-! ### Two-Colored Alternating Paths, Alternating Cycles, and `β_k(x)` -/

/-- Edge color in a red-blue two-colored graph. -/
inductive AltColor : Type
  | red : AltColor
  | blue : AltColor
  deriving DecidableEq, Repr

/-- Complementary color (`red ↔ blue`). -/
def AltColor.flip : AltColor → AltColor
  | .red => .blue
  | .blue => .red

@[simp]
theorem AltColor.flip_red : AltColor.red.flip = .blue := by rfl

@[simp]
theorem AltColor.flip_blue : AltColor.blue.flip = .red := by rfl

@[simp]
theorem AltColor.flip_flip (c : AltColor) : c.flip.flip = c := by
  cases c <;> rfl

/-- Color-selected adjacency (`R.Adj` for `red`, `B.Adj` for `blue`). -/
def colorAdj {V : Type*} (R B : SimpleGraph V) : AltColor → V → V → Prop
  | .red => R.Adj
  | .blue => B.Adj

@[simp]
theorem colorAdj_red {V : Type*} (R B : SimpleGraph V) (u v : V) :
    colorAdj R B .red u v ↔ R.Adj u v := by rfl

@[simp]
theorem colorAdj_blue {V : Type*} (R B : SimpleGraph V) (u v : V) :
    colorAdj R B .blue u v ↔ B.Adj u v := by rfl

/-- Predicate that a vertex list `vs` traces a walk starting with color `c` and alternating
between `R` and `B` along consecutive vertices. -/
def IsAltVertexSeq {V : Type*} (R B : SimpleGraph V) : AltColor → List V → Prop
  | _, [] => False
  | _, [_] => True
  | c, u :: v :: rest => colorAdj R B c u v ∧ IsAltVertexSeq R B c.flip (v :: rest)

@[simp]
theorem isAltVertexSeq_nil {V : Type*} (R B : SimpleGraph V) (c : AltColor) :
    ¬ IsAltVertexSeq R B c [] := by
  intro h
  exact h

@[simp]
theorem isAltVertexSeq_singleton {V : Type*} (R B : SimpleGraph V) (c : AltColor) (u : V) :
    IsAltVertexSeq R B c [u] := by
  trivial

@[simp]
theorem isAltVertexSeq_cons_cons {V : Type*} (R B : SimpleGraph V) (c : AltColor) (u v : V)
    (rest : List V) :
    IsAltVertexSeq R B c (u :: v :: rest) ↔
      colorAdj R B c u v ∧ IsAltVertexSeq R B c.flip (v :: rest) := by
  rfl

/-- Number of blue steps in an alternating vertex sequence of length `n` starting with `c`. -/
def blueEdgeCount : AltColor → ℕ → ℕ
  | _, 0 => 0
  | _, 1 => 0
  | .red, n + 2 => blueEdgeCount .blue (n + 1)
  | .blue, n + 2 => 1 + blueEdgeCount .red (n + 1)

@[simp]
theorem blueEdgeCount_zero (c : AltColor) : blueEdgeCount c 0 = 0 := by
  cases c <;> rfl

@[simp]
theorem blueEdgeCount_one (c : AltColor) : blueEdgeCount c 1 = 0 := by
  cases c <;> rfl

@[simp]
theorem blueEdgeCount_red_succ_succ (n : ℕ) :
    blueEdgeCount .red (n + 2) = blueEdgeCount .blue (n + 1) := by rfl

@[simp]
theorem blueEdgeCount_blue_succ_succ (n : ℕ) :
    blueEdgeCount .blue (n + 2) = 1 + blueEdgeCount .red (n + 1) := by rfl

/-- Existence of an alternating cycle between `R` and `B`: a cyclic sequence of `2m` (`m ≥ 1`)
pairwise distinct vertices `(u₀, v₀, ..., u_{m-1}, v_{m-1})` with `R.Adj u_i v_i` and
`B.Adj v_i u_{i+1}`. When `Disjoint R B`, `m ≥ 2` automatically and this coincides with a
simple cycle in `R ⊔ B` whose edges alternate between `R` and `B`. -/
def HasAltCycle {V : Type*} (R B : SimpleGraph V) : Prop :=
  ∃ (m : ℕ) (_ : 1 ≤ m) (u v : Fin m → V),
    Function.Injective (Sum.elim u v) ∧
    (∀ i : Fin m, R.Adj (u i) (v i)) ∧
    (∀ i : Fin m, B.Adj (v i) (u ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))

theorem hasAltCycle_iff {V : Type*} (R B : SimpleGraph V) :
    HasAltCycle R B ↔
      ∃ (m : ℕ) (_ : 1 ≤ m) (u v : Fin m → V),
        Function.Injective (Sum.elim u v) ∧
        (∀ i : Fin m, R.Adj (u i) (v i)) ∧
        (∀ i : Fin m, B.Adj (v i) (u ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) := by
  rfl

/-- Existence of a simple alternating path (`vs.Nodup`) between `R` and `B` containing at
least `k` blue edges. -/
def HasAltPathBlueGe {V : Type*} (R B : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (c : AltColor) (vs : List V),
    vs.Nodup ∧ IsAltVertexSeq R B c vs ∧ k ≤ blueEdgeCount c vs.length

theorem hasAltPathBlueGe_iff {V : Type*} (R B : SimpleGraph V) (k : ℕ) :
    HasAltPathBlueGe R B k ↔
      ∃ (c : AltColor) (vs : List V),
        vs.Nodup ∧ IsAltVertexSeq R B c vs ∧ k ≤ blueEdgeCount c vs.length := by
  rfl

/-- Canonical red perfect matching on `Fin (2 * x)` pairing `2 * i` with `2 * i + 1`. -/
def canonRedMatching (x : ℕ) : SimpleGraph (Fin (2 * x)) where
  Adj u v := u.val / 2 = v.val / 2 ∧ u ≠ v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

@[simp]
theorem canonRedMatching_adj {x : ℕ} (u v : Fin (2 * x)) :
    (canonRedMatching x).Adj u v ↔ u.val / 2 = v.val / 2 ∧ u ≠ v := by rfl

/-- Extremal blue-edge count `β_k(x)`: the maximum number of blue edges disjoint from the red
perfect matching on `2x` vertices with no alternating cycles and no alternating paths of at
least `k` blue edges. -/
noncomputable def betaAlt (k x : ℕ) : ℕ :=
  sSup ((fun B : SimpleGraph (Fin (2 * x)) ↦ B.edgeSet.ncard) ''
    {B : SimpleGraph (Fin (2 * x)) |
      Disjoint (canonRedMatching x) B ∧
      ¬ HasAltCycle (canonRedMatching x) B ∧
      ¬ HasAltPathBlueGe (canonRedMatching x) B k})

theorem betaAlt_def (k x : ℕ) :
    betaAlt k x =
      sSup ((fun B : SimpleGraph (Fin (2 * x)) ↦ B.edgeSet.ncard) ''
        {B : SimpleGraph (Fin (2 * x)) |
          Disjoint (canonRedMatching x) B ∧
          ¬ HasAltCycle (canonRedMatching x) B ∧
          ¬ HasAltPathBlueGe (canonRedMatching x) B k}) := by
  rfl

/-! ### Implicit Dense-Subgraph Bound Quantities (`m₁`, `α₁`, `α₂`, `α₀`) -/

/-- Non-critical edge density ratio
`p(γ₀, η, α, m) = (η α² / 2 - 2 γ₀ m²) / (α² / 2 - 2 γ₀ m²)`. -/
noncomputable def denseRatio (γ₀ η α m : ℝ) : ℝ :=
  (η * α ^ 2 / 2 - 2 * γ₀ * m ^ 2) / (α ^ 2 / 2 - 2 * γ₀ * m ^ 2)

theorem denseRatio_def (γ₀ η α m : ℝ) :
    denseRatio γ₀ η α m =
      (η * α ^ 2 / 2 - 2 * γ₀ * m ^ 2) / (α ^ 2 / 2 - 2 * γ₀ * m ^ 2) := by
  rfl

/-- Dense-subgraph exponent objective
`(α² / 2 - 2 γ(ℓ) m²) (1 - H(p)) - α + (2 - δ) m`. -/
noncomputable def denseObj (δ : ℝ) (ℓ : ℕ∞) (η α m : ℝ) : ℝ :=
  (α ^ 2 / 2 - 2 * gamma ℓ * m ^ 2) *
    (1 - binEntropyTwo (denseRatio (gamma ℓ) η α m)) - α + (2 - δ) * m

theorem denseObj_def (δ : ℝ) (ℓ : ℕ∞) (η α m : ℝ) :
    denseObj δ ℓ η α m =
      (α ^ 2 / 2 - 2 * gamma ℓ * m ^ 2) *
        (1 - binEntropyTwo (denseRatio (gamma ℓ) η α m)) - α + (2 - δ) * m := by
  rfl

/-- Set of solutions `m ∈ [0, α / 2]` to the stationary-point equation
`4 γ(ℓ) m (1 + log₂ p) = 2 - δ`. -/
def denseStationarySet (δ : ℝ) (ℓ : ℕ∞) (η α : ℝ) : Set ℝ :=
  {m ∈ Set.Icc 0 (α / 2) |
    4 * gamma ℓ * m * (1 + Real.logb 2 (denseRatio (gamma ℓ) η α m)) = 2 - δ}

theorem mem_denseStationarySet_iff (δ : ℝ) (ℓ : ℕ∞) (η α m : ℝ) :
    m ∈ denseStationarySet δ ℓ η α ↔
      m ∈ Set.Icc 0 (α / 2) ∧
      4 * gamma ℓ * m * (1 + Real.logb 2 (denseRatio (gamma ℓ) η α m)) = 2 - δ := by
  rfl

/-- Smallest solution `m₁(α)` on `[0, α / 2]` of the stationary-point equation, or `⊤` (`∞`)
when no such solution exists. -/
noncomputable def denseMOne (δ : ℝ) (ℓ : ℕ∞) (η α : ℝ) : WithTop ℝ := by
  classical exact
    if (denseStationarySet δ ℓ η α).Nonempty then
      ↑(sInf (denseStationarySet δ ℓ η α))
    else ⊤

theorem denseMOne_of_nonempty {δ : ℝ} {ℓ : ℕ∞} {η α : ℝ}
    (h : (denseStationarySet δ ℓ η α).Nonempty) :
    denseMOne δ ℓ η α = ↑(sInf (denseStationarySet δ ℓ η α)) := by
  classical simp [denseMOne, h]

theorem denseMOne_of_not_nonempty {δ : ℝ} {ℓ : ℕ∞} {η α : ℝ}
    (h : ¬ (denseStationarySet δ ℓ η α).Nonempty) :
    denseMOne δ ℓ η α = ⊤ := by
  classical simp [denseMOne, h]

/-- Positive values of `α` for which `m₁(α)` is finite and `denseObj δ ℓ η α m₁(α) = 0`. -/
def denseAlphaOneSet (δ : ℝ) (ℓ : ℕ∞) (η : ℝ) : Set ℝ :=
  {α : ℝ | 0 < α ∧ (denseStationarySet δ ℓ η α).Nonempty ∧
    denseObj δ ℓ η α (sInf (denseStationarySet δ ℓ η α)) = 0}

theorem mem_denseAlphaOneSet_iff (δ : ℝ) (ℓ : ℕ∞) (η α : ℝ) :
    α ∈ denseAlphaOneSet δ ℓ η ↔
      0 < α ∧ (denseStationarySet δ ℓ η α).Nonempty ∧
      denseObj δ ℓ η α (sInf (denseStationarySet δ ℓ η α)) = 0 := by
  rfl

/-- Largest solution `α₁` associated with `m₁`, or `⊤` (`∞`) when no solution exists. -/
noncomputable def denseAlphaOne (δ : ℝ) (ℓ : ℕ∞) (η : ℝ) : WithTop ℝ := by
  classical exact
    if (denseAlphaOneSet δ ℓ η).Nonempty then
      ↑(sSup (denseAlphaOneSet δ ℓ η))
    else ⊤

theorem denseAlphaOne_of_nonempty {δ : ℝ} {ℓ : ℕ∞} {η : ℝ}
    (h : (denseAlphaOneSet δ ℓ η).Nonempty) :
    denseAlphaOne δ ℓ η = ↑(sSup (denseAlphaOneSet δ ℓ η)) := by
  classical simp [denseAlphaOne, h]

theorem denseAlphaOne_of_not_nonempty {δ : ℝ} {ℓ : ℕ∞} {η : ℝ}
    (h : ¬ (denseAlphaOneSet δ ℓ η).Nonempty) :
    denseAlphaOne δ ℓ η = ⊤ := by
  classical simp [denseAlphaOne, h]

/-- Positive solutions `α` of `denseObj δ ℓ η α (α / 2) = 0` associated with `m₂ = α / 2`. -/
def denseAlphaTwoSet (δ : ℝ) (ℓ : ℕ∞) (η : ℝ) : Set ℝ :=
  {α : ℝ | 0 < α ∧ denseObj δ ℓ η α (α / 2) = 0}

theorem mem_denseAlphaTwoSet_iff (δ : ℝ) (ℓ : ℕ∞) (η α : ℝ) :
    α ∈ denseAlphaTwoSet δ ℓ η ↔ 0 < α ∧ denseObj δ ℓ η α (α / 2) = 0 := by
  rfl

/-- Largest solution `α₂` associated with `m₂ = α / 2`. -/
noncomputable def denseAlphaTwo (δ : ℝ) (ℓ : ℕ∞) (η : ℝ) : ℝ :=
  sSup (denseAlphaTwoSet δ ℓ η)

theorem denseAlphaTwo_def (δ : ℝ) (ℓ : ℕ∞) (η : ℝ) :
    denseAlphaTwo δ ℓ η = sSup (denseAlphaTwoSet δ ℓ η) := by rfl

/-- Combined implicit upper bound `α₀ = min(α₁, α₂)` in `WithTop ℝ`. -/
noncomputable def denseAlphaZero (δ : ℝ) (ℓ : ℕ∞) (η : ℝ) : WithTop ℝ :=
  min (denseAlphaOne δ ℓ η) (denseAlphaTwo δ ℓ η : WithTop ℝ)

theorem denseAlphaZero_def (δ : ℝ) (ℓ : ℕ∞) (η : ℝ) :
    denseAlphaZero δ ℓ η = min (denseAlphaOne δ ℓ η) (denseAlphaTwo δ ℓ η : WithTop ℝ) := by
  rfl

end Papers.arxiv_2310_06826
