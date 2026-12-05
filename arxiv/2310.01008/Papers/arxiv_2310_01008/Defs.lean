module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Dell'Erba, Arthur Dumas, Sven
   Schewe, "An Objective Improvement Approach to Solving Discounted Payoff Games",
   arXiv:2310.01008, https://arxiv.org/abs/2310.01008, DOI:
   https://doi.org/10.4204/EPTCS.390.13. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Order.CompleteLattice.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Discounted Payoff Games: Core Definitions and Positional Determinacy

This module formalizes Section 2 (`Preliminaries`, `sec:prelims`) and the core objective-function
definitions of Section 4 (`sec:general`) of Dell'Erba, Dumas, and Schewe,
*An Objective Improvement Approach to Solving Discounted Payoff Games* (`arXiv:2310.01008`).

## Main definitions

- `Player`: The two players (`min` and `max`).
- `DiscountedPayoffGame`: A finite sink-free directed graph partitioned into `min` and `max`
  vertices with edge weights `w : V × V → ℝ` and edge discount factors `λ : V × V → [0, 1)`.
- `DiscountedPayoffGame.Play`, `Play.outcome`: Infinite plays and their discounted payoff
  $\mathrm{out}(\rho) = \sum_{i=0}^\infty w_{e_i} \prod_{j=0}^{i-1} \lambda_{e_j}$.
- `DiscountedPayoffGame.MinStrategy`, `MaxStrategy`, `JointStrategy`: Positional strategies and
  their induced plays and valuations $\mathrm{val}(\sigma)$.
- `DiscountedPayoffGame.gameVal`: The minimax game value $\mathrm{val}(\mathcal{G})$.
- `DiscountedPayoffGame.offset`, `weightedOffset`, `SatisfiesH`, `objFun`, `weightedObjFun`,
  `sharpEdges`, `DefinesStrategy`, `DefinesStrategies`: The linear constraint system $H$ and
  objective function $f_\sigma$ (and biased $f'_\sigma$).

## Main results

- `DiscountedPayoffGame.positional_determinacy`: Positional determinacy of discounted payoff games
  (Section 2, citing Zwick & Paterson 1996), proved unconditionally under standard Lean axioms via
  the Banach fixed-point theorem on the Bellman operator.
- `DiscountedPayoffGame.eq_gameVal_of_satisfiesH_of_definesStrategies`: Uniqueness of the game
  valuation among solutions of $H$ defining strategies for both players.
- `DiscountedPayoffGame.isCoOptimal_iff_val_eq_gameVal` and
  `DiscountedPayoffGame.isCoOptimal_iff_offset_eq_zero`: Characterizations of co-optimal
  positional strategies.
-/

public section

namespace Papers.arxiv_2310_01008

/-- The two players in a discounted payoff game: minimizer (`min`) and maximizer (`max`). -/
inductive Player : Type
  | min
  | max
  deriving DecidableEq, Repr

instance : Fintype Player where
  elems := {.min, .max}
  complete p := by cases p <;> simp

/-- A discounted payoff game (DPG) $\mathcal{G} = (V_{\min}, V_{\max}, E, w, \lambda)$ on a finite
vertex type `V`, where `(V, edges)` is a directed graph without sinks, `owner` partitions `V` into
minimizer and maximizer vertices, `weight` assigns a real weight to every edge, and `discount`
assigns a discount factor in `[0, 1)` to every edge. -/
@[ext]
structure DiscountedPayoffGame (V : Type*) [Fintype V] where
  /-- Owner of each vertex (`min` or `max`). -/
  owner : V → Player
  /-- Finite directed edge relation $E \subseteq V \times V$. -/
  edges : Finset (V × V)
  /-- Every vertex has at least one outgoing edge (sink-free graph). -/
  no_sinks : ∀ v : V, ∃ v' : V, (v, v') ∈ edges
  /-- Edge weight function $w : E \to \mathbb{R}$ (extended to `V × V`). -/
  weight : V × V → ℝ
  /-- Edge discount factor $\lambda : E \to [0, 1)$ (extended to `V × V`). -/
  discount : V × V → ℝ
  /-- Discount factors on edges are non-negative. -/
  discount_nonneg : ∀ e ∈ edges, 0 ≤ discount e
  /-- Discount factors on edges are strictly less than `1`. -/
  discount_lt_one : ∀ e ∈ edges, discount e < 1

namespace DiscountedPayoffGame

variable {V : Type*} [Fintype V]

/-- The subtype of edges belonging to the game `G`. -/
abbrev Edge (G : DiscountedPayoffGame V) : Type _ := { e : V × V // e ∈ G.edges }

/-- The subtype of maximizer vertices $V_{\max}$. -/
abbrev VMax (G : DiscountedPayoffGame V) : Type _ := { v : V // G.owner v = .max }

/-- The subtype of minimizer vertices $V_{\min}$. -/
abbrev VMin (G : DiscountedPayoffGame V) : Type _ := { v : V // G.owner v = .min }

/-- The finite set of outgoing neighbors of a vertex `v` in `G`. -/
noncomputable def outNeighbors (G : DiscountedPayoffGame V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun v' ↦ (v, v') ∈ G.edges

theorem mem_outNeighbors {G : DiscountedPayoffGame V} {v v' : V} :
    v' ∈ G.outNeighbors v ↔ (v, v') ∈ G.edges := by
  classical
  simp [outNeighbors]

theorem outNeighbors_nonempty (G : DiscountedPayoffGame V) (v : V) :
    (G.outNeighbors v).Nonempty := by
  obtain ⟨v', hv'⟩ := G.no_sinks v
  exact ⟨v', mem_outNeighbors.mpr hv'⟩

/-- The contraction factor $\lambda^* = \max \{ \lambda_e \mid e \in E \}$ of a DPG
(taking the default `0` when $E = \emptyset$). -/
noncomputable def contraction (G : DiscountedPayoffGame V) : ℝ :=
  if h : G.edges.Nonempty then G.edges.sup' h G.discount else 0

theorem contraction_nonneg (G : DiscountedPayoffGame V) : 0 ≤ G.contraction := by
  unfold contraction
  split_ifs with h
  · obtain ⟨e, he⟩ := h
    exact le_trans (G.discount_nonneg e he) (Finset.le_sup' G.discount he)
  · exact le_rfl

theorem contraction_lt_one (G : DiscountedPayoffGame V) : G.contraction < 1 := by
  unfold contraction
  split_ifs with h
  · rw [Finset.sup'_lt_iff]
    exact fun e he ↦ G.discount_lt_one e he
  · norm_num

theorem discount_le_contraction (G : DiscountedPayoffGame V) {e : V × V} (he : e ∈ G.edges) :
    G.discount e ≤ G.contraction := by
  unfold contraction
  split_ifs with h
  · exact Finset.le_sup' G.discount he
  · exact absurd ⟨e, he⟩ h

theorem exists_discount_eq_contraction (G : DiscountedPayoffGame V) (hE : G.edges.Nonempty) :
    ∃ e ∈ G.edges, G.discount e = G.contraction := by
  unfold contraction
  simp only [hE, ↓reduceDIte]
  obtain ⟨e, he, hmax⟩ := Finset.exists_mem_eq_sup' hE G.discount
  exact ⟨e, he, hmax.symm⟩

/-- An upper bound on `|G.weight e|` over all edges `e ∈ G.edges`. -/
noncomputable def maxAbsWeight (G : DiscountedPayoffGame V) : ℝ :=
  if h : G.edges.Nonempty then G.edges.sup' h (fun e ↦ |G.weight e|) else 0

theorem maxAbsWeight_nonneg (G : DiscountedPayoffGame V) : 0 ≤ G.maxAbsWeight := by
  unfold maxAbsWeight
  split_ifs with h
  · obtain ⟨e, he⟩ := h
    exact le_trans (abs_nonneg _) (Finset.le_sup' (fun e ↦ |G.weight e|) he)
  · exact le_rfl

theorem abs_weight_le_maxAbsWeight (G : DiscountedPayoffGame V) {e : V × V} (he : e ∈ G.edges) :
    |G.weight e| ≤ G.maxAbsWeight := by
  unfold maxAbsWeight
  split_ifs with h
  · exact Finset.le_sup' (fun e ↦ |G.weight e|) he
  · exact absurd ⟨e, he⟩ h

/-! ### Plays and Outcomes -/

/-- A play $\rho = e_0 e_1 e_2 \dots$ on `G` starting from vertex `v`. -/
@[ext]
structure Play (G : DiscountedPayoffGame V) (v : V) where
  /-- The `i`-th edge of the play. -/
  edge : ℕ → V × V
  /-- Every edge belongs to `G.edges`. -/
  mem_edges : ∀ i, edge i ∈ G.edges
  /-- The play begins at `v`. -/
  start : (edge 0).1 = v
  /-- Consecutive edges connect end-to-start. -/
  chain : ∀ i, (edge (i + 1)).1 = (edge i).2

/-- The cumulative discount factor $\prod_{j=0}^{i-1} \lambda_{e_j}$ at step `i` of a play. -/
def Play.cumDiscount {G : DiscountedPayoffGame V} {v : V} (ρ : G.Play v) (i : ℕ) : ℝ :=
  ∏ j ∈ Finset.range i, G.discount (ρ.edge j)

theorem Play.cumDiscount_eq_prod {G : DiscountedPayoffGame V} {v : V} (ρ : G.Play v) (i : ℕ) :
    ρ.cumDiscount i = ∏ j ∈ Finset.range i, G.discount (ρ.edge j) := by
  rfl

theorem Play.cumDiscount_zero {G : DiscountedPayoffGame V} {v : V} (ρ : G.Play v) :
    ρ.cumDiscount 0 = 1 := by
  simp [cumDiscount]

theorem Play.cumDiscount_succ {G : DiscountedPayoffGame V} {v : V} (ρ : G.Play v) (i : ℕ) :
    ρ.cumDiscount (i + 1) = ρ.cumDiscount i * G.discount (ρ.edge i) := by
  simp [cumDiscount, Finset.prod_range_succ]

theorem Play.cumDiscount_nonneg {G : DiscountedPayoffGame V} {v : V} (ρ : G.Play v) (i : ℕ) :
    0 ≤ ρ.cumDiscount i :=
  Finset.prod_nonneg fun j _ ↦ G.discount_nonneg _ (ρ.mem_edges j)

theorem Play.cumDiscount_le_pow {G : DiscountedPayoffGame V} {v : V} (ρ : G.Play v) (i : ℕ) :
    ρ.cumDiscount i ≤ G.contraction ^ i := by
  induction i with
  | zero => simp [cumDiscount]
  | succ i ih =>
    rw [cumDiscount_succ, pow_succ]
    exact mul_le_mul ih (G.discount_le_contraction (ρ.mem_edges i))
      (G.discount_nonneg _ (ρ.mem_edges i)) (pow_nonneg G.contraction_nonneg i)

/-- The discounted payoff outcome $\mathrm{out}(\rho) = \sum_{i=0}^\infty w_{e_i}
\prod_{j=0}^{i-1} \lambda_{e_j}$ of a play `ρ`. -/
noncomputable def Play.outcome {G : DiscountedPayoffGame V} {v : V} (ρ : G.Play v) : ℝ :=
  ∑' i : ℕ, G.weight (ρ.edge i) * ρ.cumDiscount i

theorem Play.outcome_eq_tsum {G : DiscountedPayoffGame V} {v : V} (ρ : G.Play v) :
    ρ.outcome = ∑' i : ℕ, G.weight (ρ.edge i) * ρ.cumDiscount i := by
  rfl

theorem Play.summable_term {G : DiscountedPayoffGame V} {v : V} (ρ : G.Play v) :
    Summable fun i : ℕ ↦ G.weight (ρ.edge i) * ρ.cumDiscount i := by
  refine Summable.of_norm_bounded (g := fun i : ℕ ↦ G.maxAbsWeight * G.contraction ^ i) ?_ ?_
  · exact (summable_geometric_of_lt_one G.contraction_nonneg G.contraction_lt_one).mul_left _
  · intro i
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ρ.cumDiscount_nonneg i)]
    exact mul_le_mul (G.abs_weight_le_maxAbsWeight (ρ.mem_edges i)) (ρ.cumDiscount_le_pow i)
      (ρ.cumDiscount_nonneg i) G.maxAbsWeight_nonneg

/-- Shifting a play forward by one edge yields a play from `(ρ.edge 0).2`. -/
def Play.tail {G : DiscountedPayoffGame V} {v : V} (ρ : G.Play v) : G.Play (ρ.edge 0).2 where
  edge i := ρ.edge (i + 1)
  mem_edges i := ρ.mem_edges (i + 1)
  start := ρ.chain 0
  chain i := ρ.chain (i + 1)

theorem Play.cumDiscount_succ_eq_mul_tail {G : DiscountedPayoffGame V} {v : V} (ρ : G.Play v)
    (i : ℕ) : ρ.cumDiscount (i + 1) = G.discount (ρ.edge 0) * ρ.tail.cumDiscount i := by
  simp only [cumDiscount, tail]
  rw [Finset.prod_range_succ']
  ring

theorem Play.outcome_eq_add_mul_tail {G : DiscountedPayoffGame V} {v : V} (ρ : G.Play v) :
    ρ.outcome = G.weight (ρ.edge 0) + G.discount (ρ.edge 0) * ρ.tail.outcome := by
  unfold Play.outcome
  rw [ρ.summable_term.tsum_eq_zero_add]
  simp only [cumDiscount_zero, mul_one]
  congr 1
  have hterm :
      (fun i : ℕ ↦ G.weight (ρ.edge (i + 1)) * ρ.cumDiscount (i + 1)) =
      (fun i : ℕ ↦ G.discount (ρ.edge 0) * (G.weight (ρ.tail.edge i) * ρ.tail.cumDiscount i)) := by
    ext i
    rw [ρ.cumDiscount_succ_eq_mul_tail i]
    simp only [tail]
    ring
  rw [hterm, tsum_mul_left]

/-! ### Positional Strategies -/

/-- A positional strategy $\sigma_{\max} : V_{\max} \to V$ for Player Max. -/
@[ext]
structure MaxStrategy (G : DiscountedPayoffGame V) where
  /-- Target vertex chosen at each maximizer vertex. -/
  toFun : G.VMax → V
  /-- Every chosen transition is an edge of `G`. -/
  mem_edges : ∀ v : G.VMax, (v.1, toFun v) ∈ G.edges

/-- A positional strategy $\sigma_{\min} : V_{\min} \to V$ for Player Min. -/
@[ext]
structure MinStrategy (G : DiscountedPayoffGame V) where
  /-- Target vertex chosen at each minimizer vertex. -/
  toFun : G.VMin → V
  /-- Every chosen transition is an edge of `G`. -/
  mem_edges : ∀ v : G.VMin, (v.1, toFun v) ∈ G.edges

/-- A joint positional strategy $\sigma : V \to V$ combining a minimizer strategy and a maximizer
strategy. -/
@[ext]
structure JointStrategy (G : DiscountedPayoffGame V) where
  /-- Target vertex chosen at every vertex `v ∈ V`. -/
  toFun : V → V
  /-- Every chosen transition `(v, toFun v)` belongs to `G.edges`. -/
  mem_edges : ∀ v : V, (v, toFun v) ∈ G.edges

/-- Extract the minimizer component $\sigma_{\min}$ of a joint strategy. -/
def JointStrategy.toMin {G : DiscountedPayoffGame V} (σ : G.JointStrategy) : G.MinStrategy where
  toFun v := σ.toFun v.1
  mem_edges v := σ.mem_edges v.1

/-- Extract the maximizer component $\sigma_{\max}$ of a joint strategy. -/
def JointStrategy.toMax {G : DiscountedPayoffGame V} (σ : G.JointStrategy) : G.MaxStrategy where
  toFun v := σ.toFun v.1
  mem_edges v := σ.mem_edges v.1

/-- Combine a minimizer strategy and a maximizer strategy into a joint strategy. -/
def JointStrategy.pair {G : DiscountedPayoffGame V} (σmin : G.MinStrategy)
    (σmax : G.MaxStrategy) : G.JointStrategy where
  toFun v :=
    if h : G.owner v = .min then σmin.toFun ⟨v, h⟩
    else σmax.toFun ⟨v, by cases h' : G.owner v <;> simp_all⟩
  mem_edges v := by
    split_ifs with h
    · exact σmin.mem_edges ⟨v, h⟩
    · exact σmax.mem_edges ⟨v, by cases h' : G.owner v <;> simp_all⟩

@[simp]
theorem JointStrategy.pair_toMin_toMax {G : DiscountedPayoffGame V} (σ : G.JointStrategy) :
    JointStrategy.pair σ.toMin σ.toMax = σ := by
  ext v
  simp only [pair, toMin, toMax]
  split_ifs <;> rfl

@[simp]
theorem JointStrategy.toMin_pair {G : DiscountedPayoffGame V} (σmin : G.MinStrategy)
    (σmax : G.MaxStrategy) : (JointStrategy.pair σmin σmax).toMin = σmin := by
  ext ⟨v, hv⟩
  simp [pair, toMin, hv]

@[simp]
theorem JointStrategy.toMax_pair {G : DiscountedPayoffGame V} (σmin : G.MinStrategy)
    (σmax : G.MaxStrategy) : (JointStrategy.pair σmin σmax).toMax = σmax := by
  ext ⟨v, hv⟩
  have hne : G.owner v ≠ .min := by rw [hv]; decide
  simp [pair, toMax, hne]

theorem JointStrategy.pair_apply_min {G : DiscountedPayoffGame V} (σmin : G.MinStrategy)
    (σmax : G.MaxStrategy) {v : V} (hv : G.owner v = .min) :
    (JointStrategy.pair σmin σmax).toFun v = σmin.toFun ⟨v, hv⟩ := by
  simp [pair, hv]

theorem JointStrategy.pair_apply_max {G : DiscountedPayoffGame V} (σmin : G.MinStrategy)
    (σmax : G.MaxStrategy) {v : V} (hv : G.owner v = .max) :
    (JointStrategy.pair σmin σmax).toFun v = σmax.toFun ⟨v, hv⟩ := by
  have hne : G.owner v ≠ .min := by rw [hv]; decide
  simp [pair, hne]

instance instNonemptyJointStrategy (G : DiscountedPayoffGame V) : Nonempty G.JointStrategy :=
  ⟨⟨fun v ↦ (G.no_sinks v).choose, fun v ↦ (G.no_sinks v).choose_spec⟩⟩

instance instNonemptyMinStrategy (G : DiscountedPayoffGame V) : Nonempty G.MinStrategy :=
  ⟨(Classical.arbitrary G.JointStrategy).toMin⟩

instance instNonemptyMaxStrategy (G : DiscountedPayoffGame V) : Nonempty G.MaxStrategy :=
  ⟨(Classical.arbitrary G.JointStrategy).toMax⟩

/-- Equivalence between `JointStrategy G` and the subtype of valid successor maps. -/
def JointStrategy.equivPiSubtype (G : DiscountedPayoffGame V) :
    G.JointStrategy ≃ ∀ v : V, { v' : V // (v, v') ∈ G.edges } where
  toFun σ v := ⟨σ.toFun v, σ.mem_edges v⟩
  invFun f := ⟨fun v ↦ (f v).1, fun v ↦ (f v).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFintypeJointStrategy (G : DiscountedPayoffGame V) :
    Fintype G.JointStrategy := by
  classical
  exact Fintype.ofEquiv _ (JointStrategy.equivPiSubtype G).symm

/-- Equivalence between `MinStrategy G` and the subtype of valid minimizer successor maps. -/
def MinStrategy.equivPiSubtype (G : DiscountedPayoffGame V) :
    G.MinStrategy ≃ ∀ v : G.VMin, { v' : V // (v.1, v') ∈ G.edges } where
  toFun σ v := ⟨σ.toFun v, σ.mem_edges v⟩
  invFun f := ⟨fun v ↦ (f v).1, fun v ↦ (f v).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFintypeMinStrategy (G : DiscountedPayoffGame V) :
    Fintype G.MinStrategy := by
  classical
  exact Fintype.ofEquiv _ (MinStrategy.equivPiSubtype G).symm

/-- Equivalence between `MaxStrategy G` and the subtype of valid maximizer successor maps. -/
def MaxStrategy.equivPiSubtype (G : DiscountedPayoffGame V) :
    G.MaxStrategy ≃ ∀ v : G.VMax, { v' : V // (v.1, v') ∈ G.edges } where
  toFun σ v := ⟨σ.toFun v, σ.mem_edges v⟩
  invFun f := ⟨fun v ↦ (f v).1, fun v ↦ (f v).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFintypeMaxStrategy (G : DiscountedPayoffGame V) :
    Fintype G.MaxStrategy := by
  classical
  exact Fintype.ofEquiv _ (MaxStrategy.equivPiSubtype G).symm

/-- The unique play $\rho(v, \sigma)$ induced by a joint strategy `σ` from vertex `v`. -/
def JointStrategy.play {G : DiscountedPayoffGame V} (σ : G.JointStrategy) (v : V) : G.Play v where
  edge i := (σ.toFun^[i] v, σ.toFun^[i + 1] v)
  mem_edges i := by
    rw [Function.iterate_succ_apply']
    exact σ.mem_edges _
  start := rfl
  chain _ := rfl

theorem JointStrategy.play_edge {G : DiscountedPayoffGame V} (σ : G.JointStrategy) (v : V) (i : ℕ) :
    (σ.play v).edge i = (σ.toFun^[i] v, σ.toFun^[i + 1] v) := by
  rfl

theorem JointStrategy.play_tail_edge {G : DiscountedPayoffGame V} (σ : G.JointStrategy) (v : V)
    (i : ℕ) : (σ.play v).tail.edge i = (σ.play (σ.toFun v)).edge i := by
  simp [Play.tail, play, Function.iterate_succ_apply]

theorem Play.outcome_congr {G : DiscountedPayoffGame V} {v₁ v₂ : V} {ρ₁ : G.Play v₁}
    {ρ₂ : G.Play v₂} (h : ∀ i, ρ₁.edge i = ρ₂.edge i) : ρ₁.outcome = ρ₂.outcome := by
  unfold Play.outcome Play.cumDiscount
  congr 1
  ext i
  rw [h i]
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦ by rw [h j]

/-- The valuation $\mathrm{val}(\sigma)(v) = \mathrm{out}(\rho(v, \sigma))$ of a joint strategy. -/
noncomputable def JointStrategy.val {G : DiscountedPayoffGame V} (σ : G.JointStrategy) (v : V) :
    ℝ :=
  (σ.play v).outcome

theorem JointStrategy.val_eq_outcome {G : DiscountedPayoffGame V} (σ : G.JointStrategy) (v : V) :
    σ.val v = (σ.play v).outcome := by
  rfl

/-- Bellman fixed-point equation satisfied by the valuation of a joint strategy `σ`. -/
theorem JointStrategy.val_eq {G : DiscountedPayoffGame V} (σ : G.JointStrategy) (v : V) :
    σ.val v = G.weight (v, σ.toFun v) + G.discount (v, σ.toFun v) * σ.val (σ.toFun v) := by
  unfold JointStrategy.val
  rw [(σ.play v).outcome_eq_add_mul_tail, Play.outcome_congr (σ.play_tail_edge v)]
  rfl

/-- The one-step operator $T_\sigma(x)(v) = w_{(v,\sigma(v))} + \lambda_{(v,\sigma(v))}
x(\sigma(v))$ associated to a joint strategy `σ`. -/
def strategyOp (G : DiscountedPayoffGame V) (σ : G.JointStrategy) (x : V → ℝ) (v : V) : ℝ :=
  G.weight (v, σ.toFun v) + G.discount (v, σ.toFun v) * x (σ.toFun v)

theorem strategyOp_mono (G : DiscountedPayoffGame V) (σ : G.JointStrategy) {x y : V → ℝ}
    (hxy : x ≤ y) : G.strategyOp σ x ≤ G.strategyOp σ y := by
  intro v
  unfold strategyOp
  gcongr
  · exact G.discount_nonneg _ (σ.mem_edges v)
  · exact hxy (σ.toFun v)

theorem contractingWith_strategyOp (G : DiscountedPayoffGame V) (σ : G.JointStrategy) :
    ContractingWith (⟨G.contraction, G.contraction_nonneg⟩ : NNReal) (G.strategyOp σ) := by
  refine ⟨G.contraction_lt_one, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  change dist (G.strategyOp σ x) (G.strategyOp σ y) ≤ G.contraction * dist x y
  rw [dist_pi_le_iff (mul_nonneg G.contraction_nonneg dist_nonneg)]
  intro v
  simp only [strategyOp, Real.dist_eq]
  have hsub :
      (G.weight (v, σ.toFun v) + G.discount (v, σ.toFun v) * x (σ.toFun v)) -
      (G.weight (v, σ.toFun v) + G.discount (v, σ.toFun v) * y (σ.toFun v)) =
      G.discount (v, σ.toFun v) * (x (σ.toFun v) - y (σ.toFun v)) := by ring
  rw [hsub, abs_mul, abs_of_nonneg (G.discount_nonneg _ (σ.mem_edges v))]
  exact mul_le_mul (G.discount_le_contraction (σ.mem_edges v))
    (dist_le_pi_dist x y (σ.toFun v)) (abs_nonneg _) G.contraction_nonneg

theorem JointStrategy.eq_val_of_strategyOp {G : DiscountedPayoffGame V} (σ : G.JointStrategy)
    {x : V → ℝ} (hx : G.strategyOp σ x = x) : x = σ.val := by
  have hval : G.strategyOp σ σ.val = σ.val := funext fun v ↦ (σ.val_eq v).symm
  exact ((G.contractingWith_strategyOp σ).fixedPoint_unique hx).trans
    ((G.contractingWith_strategyOp σ).fixedPoint_unique hval).symm

theorem JointStrategy.le_val_of_le_strategyOp {G : DiscountedPayoffGame V} (σ : G.JointStrategy)
    {x : V → ℝ} (hx : x ≤ G.strategyOp σ x) : x ≤ σ.val := by
  have hiter : ∀ n, x ≤ (G.strategyOp σ)^[n] x := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact le_trans hx (G.strategyOp_mono σ ih)
  have hlim : Filter.Tendsto (fun n ↦ (G.strategyOp σ)^[n] x) Filter.atTop (nhds σ.val) := by
    have hfp : (G.contractingWith_strategyOp σ).fixedPoint (G.strategyOp σ) = σ.val :=
      σ.eq_val_of_strategyOp (G.contractingWith_strategyOp σ).fixedPoint_isFixedPt
    rw [← hfp]
    exact (G.contractingWith_strategyOp σ).tendsto_iterate_fixedPoint x
  intro v
  have hlim_v := (tendsto_pi_nhds.mp hlim) v
  exact ge_of_tendsto hlim_v (Filter.Eventually.of_forall fun n ↦ hiter n v)

theorem JointStrategy.val_le_of_strategyOp_le {G : DiscountedPayoffGame V} (σ : G.JointStrategy)
    {x : V → ℝ} (hx : G.strategyOp σ x ≤ x) : σ.val ≤ x := by
  have hiter : ∀ n, (G.strategyOp σ)^[n] x ≤ x := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact le_trans (G.strategyOp_mono σ ih) hx
  have hlim : Filter.Tendsto (fun n ↦ (G.strategyOp σ)^[n] x) Filter.atTop (nhds σ.val) := by
    have hfp : (G.contractingWith_strategyOp σ).fixedPoint (G.strategyOp σ) = σ.val :=
      σ.eq_val_of_strategyOp (G.contractingWith_strategyOp σ).fixedPoint_isFixedPt
    rw [← hfp]
    exact (G.contractingWith_strategyOp σ).tendsto_iterate_fixedPoint x
  intro v
  have hlim_v := (tendsto_pi_nhds.mp hlim) v
  exact le_of_tendsto hlim_v (Filter.Eventually.of_forall fun n ↦ hiter n v)

/-! ### Bellman Operator, Game Value, and Positional Determinacy -/

/-- The minimax Bellman operator on valuations `V → ℝ`. -/
noncomputable def bellmanOp (G : DiscountedPayoffGame V) (x : V → ℝ) (v : V) : ℝ :=
  match G.owner v with
  | .max => (G.outNeighbors v).sup' (G.outNeighbors_nonempty v)
      fun v' ↦ G.weight (v, v') + G.discount (v, v') * x v'
  | .min => (G.outNeighbors v).inf' (G.outNeighbors_nonempty v)
      fun v' ↦ G.weight (v, v') + G.discount (v, v') * x v'

private lemma abs_sup'_sub_sup'_le {α : Type*} (s : Finset α) (hs : s.Nonempty) (f g : α → ℝ)
    {B : ℝ} (hB : ∀ a ∈ s, |f a - g a| ≤ B) :
    |s.sup' hs f - s.sup' hs g| ≤ B := by
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add, Finset.sup'_le_iff]
    intro a ha
    have h1 := (abs_sub_le_iff.mp (hB a ha)).1
    have h2 : g a ≤ s.sup' hs g := Finset.le_sup' g ha
    linarith
  · rw [sub_le_iff_le_add, Finset.sup'_le_iff]
    intro a ha
    have h1 := (abs_sub_le_iff.mp (hB a ha)).2
    have h2 : f a ≤ s.sup' hs f := Finset.le_sup' f ha
    linarith

private lemma abs_inf'_sub_inf'_le {α : Type*} (s : Finset α) (hs : s.Nonempty) (f g : α → ℝ)
    {B : ℝ} (hB : ∀ a ∈ s, |f a - g a| ≤ B) :
    |s.inf' hs f - s.inf' hs g| ≤ B := by
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', Finset.le_inf'_iff]
    intro a ha
    have h1 := (abs_sub_le_iff.mp (hB a ha)).1
    have h2 : s.inf' hs f ≤ f a := Finset.inf'_le f ha
    linarith
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', Finset.le_inf'_iff]
    intro a ha
    have h1 := (abs_sub_le_iff.mp (hB a ha)).2
    have h2 : s.inf' hs g ≤ g a := Finset.inf'_le g ha
    linarith

theorem contractingWith_bellmanOp (G : DiscountedPayoffGame V) :
    ContractingWith (⟨G.contraction, G.contraction_nonneg⟩ : NNReal) G.bellmanOp := by
  refine ⟨G.contraction_lt_one, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  change dist (G.bellmanOp x) (G.bellmanOp y) ≤ G.contraction * dist x y
  rw [dist_pi_le_iff (mul_nonneg G.contraction_nonneg dist_nonneg)]
  intro v
  have hbound : ∀ v' ∈ G.outNeighbors v,
      |(G.weight (v, v') + G.discount (v, v') * x v') -
       (G.weight (v, v') + G.discount (v, v') * y v')| ≤ G.contraction * dist x y := by
    intro v' hv'
    have he : (v, v') ∈ G.edges := mem_outNeighbors.mp hv'
    have hsub :
        (G.weight (v, v') + G.discount (v, v') * x v') -
        (G.weight (v, v') + G.discount (v, v') * y v') =
        G.discount (v, v') * (x v' - y v') := by ring
    rw [hsub, abs_mul, abs_of_nonneg (G.discount_nonneg _ he)]
    exact mul_le_mul (G.discount_le_contraction he) (dist_le_pi_dist x y v')
      (abs_nonneg _) G.contraction_nonneg
  rw [Real.dist_eq]
  unfold bellmanOp
  cases G.owner v
  · exact abs_inf'_sub_inf'_le _ _ _ _ hbound
  · exact abs_sup'_sub_sup'_le _ _ _ _ hbound

/-- The unique fixed point of the Bellman operator on `G`. -/
noncomputable def bellmanFixedPoint (G : DiscountedPayoffGame V) : V → ℝ :=
  (G.contractingWith_bellmanOp).fixedPoint G.bellmanOp

theorem bellmanOp_bellmanFixedPoint (G : DiscountedPayoffGame V) :
    G.bellmanOp G.bellmanFixedPoint = G.bellmanFixedPoint :=
  (G.contractingWith_bellmanOp).fixedPoint_isFixedPt

theorem eq_bellmanFixedPoint_of_bellmanOp {G : DiscountedPayoffGame V} {x : V → ℝ}
    (hx : G.bellmanOp x = x) : x = G.bellmanFixedPoint :=
  (G.contractingWith_bellmanOp).fixedPoint_unique hx

/-- The minimax value $\mathrm{val}(\mathcal{G})(v) = \sup_{\sigma_{\max}} \inf_{\sigma_{\min}}
\mathrm{out}(\rho(v, \sigma_{\min}, \sigma_{\max}))$ of a discounted payoff game (Section 2). -/
noncomputable def gameVal (G : DiscountedPayoffGame V) (v : V) : ℝ :=
  ⨆ σmax : G.MaxStrategy, ⨅ σmin : G.MinStrategy, (JointStrategy.pair σmin σmax).val v

private lemma exists_bellman_strategies (G : DiscountedPayoffGame V) :
    ∃ (σmin : G.MinStrategy) (σmax : G.MaxStrategy),
      (∀ v : G.VMin,
        G.bellmanFixedPoint v.1 =
          G.weight (v.1, σmin.toFun v) +
            G.discount (v.1, σmin.toFun v) * G.bellmanFixedPoint (σmin.toFun v)) ∧
      (∀ v : G.VMax,
        G.bellmanFixedPoint v.1 =
          G.weight (v.1, σmax.toFun v) +
            G.discount (v.1, σmax.toFun v) * G.bellmanFixedPoint (σmax.toFun v)) := by
  have hmin : ∀ v : G.VMin, ∃ v' ∈ G.outNeighbors v.1,
      G.bellmanFixedPoint v.1 =
        G.weight (v.1, v') + G.discount (v.1, v') * G.bellmanFixedPoint v' := by
    intro v
    obtain ⟨v', hv', hval⟩ := Finset.exists_mem_eq_inf' (G.outNeighbors_nonempty v.1)
      (fun v' ↦ G.weight (v.1, v') + G.discount (v.1, v') * G.bellmanFixedPoint v')
    refine ⟨v', hv', ?_⟩
    have hfp := congr_fun G.bellmanOp_bellmanFixedPoint v.1
    simp only [bellmanOp, v.2] at hfp
    rw [← hfp, hval]
  have hmax : ∀ v : G.VMax, ∃ v' ∈ G.outNeighbors v.1,
      G.bellmanFixedPoint v.1 =
        G.weight (v.1, v') + G.discount (v.1, v') * G.bellmanFixedPoint v' := by
    intro v
    obtain ⟨v', hv', hval⟩ := Finset.exists_mem_eq_sup' (G.outNeighbors_nonempty v.1)
      (fun v' ↦ G.weight (v.1, v') + G.discount (v.1, v') * G.bellmanFixedPoint v')
    refine ⟨v', hv', ?_⟩
    have hfp := congr_fun G.bellmanOp_bellmanFixedPoint v.1
    simp only [bellmanOp, v.2] at hfp
    rw [← hfp, hval]
  refine ⟨⟨fun v ↦ (hmin v).choose, fun v ↦ mem_outNeighbors.mp (hmin v).choose_spec.1⟩,
          ⟨fun v ↦ (hmax v).choose, fun v ↦ mem_outNeighbors.mp (hmax v).choose_spec.1⟩,
          fun v ↦ (hmin v).choose_spec.2, fun v ↦ (hmax v).choose_spec.2⟩

private lemma bellmanFixedPoint_le_pair_val {G : DiscountedPayoffGame V} (σmax : G.MaxStrategy)
    (hmax : ∀ v : G.VMax,
      G.bellmanFixedPoint v.1 =
        G.weight (v.1, σmax.toFun v) +
          G.discount (v.1, σmax.toFun v) * G.bellmanFixedPoint (σmax.toFun v))
    (σmin : G.MinStrategy) :
    G.bellmanFixedPoint ≤ (JointStrategy.pair σmin σmax).val := by
  apply JointStrategy.le_val_of_le_strategyOp
  intro v
  unfold strategyOp
  cases hv : G.owner v
  · rw [JointStrategy.pair_apply_min σmin σmax hv]
    have hfp := congr_fun G.bellmanOp_bellmanFixedPoint v
    simp only [bellmanOp, hv] at hfp
    rw [← hfp]
    exact Finset.inf'_le _ (mem_outNeighbors.mpr (σmin.mem_edges ⟨v, hv⟩))
  · rw [JointStrategy.pair_apply_max σmin σmax hv]
    exact le_of_eq (hmax ⟨v, hv⟩)

private lemma pair_val_le_bellmanFixedPoint {G : DiscountedPayoffGame V} (σmin : G.MinStrategy)
    (hmin : ∀ v : G.VMin,
      G.bellmanFixedPoint v.1 =
        G.weight (v.1, σmin.toFun v) +
          G.discount (v.1, σmin.toFun v) * G.bellmanFixedPoint (σmin.toFun v))
    (σmax : G.MaxStrategy) :
    (JointStrategy.pair σmin σmax).val ≤ G.bellmanFixedPoint := by
  apply JointStrategy.val_le_of_strategyOp_le
  intro v
  unfold strategyOp
  cases hv : G.owner v
  · rw [JointStrategy.pair_apply_min σmin σmax hv]
    exact le_of_eq (hmin ⟨v, hv⟩).symm
  · rw [JointStrategy.pair_apply_max σmin σmax hv]
    have hfp := congr_fun G.bellmanOp_bellmanFixedPoint v
    simp only [bellmanOp, hv] at hfp
    rw [← hfp]
    exact Finset.le_sup'
      (fun v' ↦ G.weight (v, v') + G.discount (v, v') * G.bellmanFixedPoint v')
      (mem_outNeighbors.mpr (σmax.mem_edges ⟨v, hv⟩))

theorem gameVal_eq_bellmanFixedPoint (G : DiscountedPayoffGame V) :
    G.gameVal = G.bellmanFixedPoint := by
  obtain ⟨σminStar, σmaxStar, hmin, hmax⟩ := G.exists_bellman_strategies
  ext v
  unfold gameVal
  apply le_antisymm
  · refine ciSup_le fun σmax ↦ ?_
    have hbdd : BddBelow (Set.range fun σmin : G.MinStrategy ↦
        (JointStrategy.pair σmin σmax).val v) := (Set.finite_range _).bddBelow
    exact le_trans (ciInf_le hbdd σminStar) (pair_val_le_bellmanFixedPoint σminStar hmin σmax v)
  · have hbdd : BddAbove (Set.range fun σmax : G.MaxStrategy ↦
        ⨅ σmin : G.MinStrategy, (JointStrategy.pair σmin σmax).val v) :=
      (Set.finite_range _).bddAbove
    refine le_trans ?_ (le_ciSup hbdd σmaxStar)
    exact le_ciInf fun σmin ↦ bellmanFixedPoint_le_pair_val σmaxStar hmax σmin v

/-- **Positional Determinacy** (Section 2, citing Zwick & Paterson 1996):
for every vertex `v`, the max-min and min-max values over positional strategies coincide. -/
theorem positional_determinacy (G : DiscountedPayoffGame V) (v : V) :
    (⨆ σmax : G.MaxStrategy, ⨅ σmin : G.MinStrategy, (JointStrategy.pair σmin σmax).val v) =
    (⨅ σmin : G.MinStrategy, ⨆ σmax : G.MaxStrategy, (JointStrategy.pair σmin σmax).val v) := by
  obtain ⟨σminStar, σmaxStar, hmin, hmax⟩ := G.exists_bellman_strategies
  have h1 : (⨆ σmax : G.MaxStrategy, ⨅ σmin : G.MinStrategy,
      (JointStrategy.pair σmin σmax).val v) = G.bellmanFixedPoint v :=
    congr_fun G.gameVal_eq_bellmanFixedPoint v
  rw [h1]
  apply le_antisymm
  · refine le_ciInf fun σmin ↦ ?_
    have hbdd : BddAbove (Set.range fun σmax : G.MaxStrategy ↦
        (JointStrategy.pair σmin σmax).val v) := (Set.finite_range _).bddAbove
    exact le_trans (bellmanFixedPoint_le_pair_val σmaxStar hmax σmin v) (le_ciSup hbdd σmaxStar)
  · have hbdd : BddBelow (Set.range fun σmin : G.MinStrategy ↦
        ⨆ σmax : G.MaxStrategy, (JointStrategy.pair σmin σmax).val v) :=
      (Set.finite_range _).bddBelow
    refine le_trans (ciInf_le hbdd σminStar) ?_
    exact ciSup_le fun σmax ↦ pair_val_le_bellmanFixedPoint σminStar hmin σmax v

/-! ### Offsets, Constraints $H$, and Objective Functions -/

/-- The offset $\mathrm{offset}(\mathrm{val}, (v, v'))$ of an edge $(v, v')$ for a valuation
`val : V → ℝ` (Section 4). -/
def offset (G : DiscountedPayoffGame V) (val : V → ℝ) (e : V × V) : ℝ :=
  match G.owner e.1 with
  | .max => val e.1 - (G.weight e + G.discount e * val e.2)
  | .min => (G.weight e + G.discount e * val e.2) - val e.1

theorem offset_of_max {G : DiscountedPayoffGame V} {val : V → ℝ} {e : V × V}
    (h : G.owner e.1 = .max) :
    G.offset val e = val e.1 - (G.weight e + G.discount e * val e.2) := by
  simp [offset, h]

theorem offset_of_min {G : DiscountedPayoffGame V} {val : V → ℝ} {e : V × V}
    (h : G.owner e.1 = .min) :
    G.offset val e = (G.weight e + G.discount e * val e.2) - val e.1 := by
  simp [offset, h]

/-- The biased offset $\mathrm{offset}'(\mathrm{val}, e) = \alpha_e \cdot
\mathrm{offset}(\mathrm{val}, e)$ for offset weights `α : V × V → ℝ` (Section 5.4). -/
def weightedOffset (G : DiscountedPayoffGame V) (α : V × V → ℝ) (val : V → ℝ) (e : V × V) : ℝ :=
  α e * G.offset val e

theorem weightedOffset_eq (G : DiscountedPayoffGame V) (α : V × V → ℝ) (val : V → ℝ) (e : V × V) :
    G.weightedOffset α val e = α e * G.offset val e := by
  rfl

@[simp]
theorem weightedOffset_one (G : DiscountedPayoffGame V) (val : V → ℝ) (e : V × V) :
    G.weightedOffset (fun _ ↦ 1) val e = G.offset val e := by
  simp [weightedOffset]

theorem offset_eq_zero_iff (G : DiscountedPayoffGame V) (val : V → ℝ) (e : V × V) :
    G.offset val e = 0 ↔ val e.1 = G.weight e + G.discount e * val e.2 := by
  unfold offset
  cases G.owner e.1
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

theorem weightedOffset_eq_zero_iff {G : DiscountedPayoffGame V} {α : V × V → ℝ}
    {val : V → ℝ} {e : V × V} (hα : 0 < α e) :
    G.weightedOffset α val e = 0 ↔ G.offset val e = 0 := by
  unfold weightedOffset
  simp [ne_of_gt hα]

theorem offset_convexComb (G : DiscountedPayoffGame V) (val₁ val₂ : V → ℝ) (t : ℝ) (e : V × V) :
    G.offset (fun v ↦ t * val₁ v + (1 - t) * val₂ v) e =
      t * G.offset val₁ e + (1 - t) * G.offset val₂ e := by
  unfold offset
  cases G.owner e.1 <;> ring

theorem weightedOffset_convexComb (G : DiscountedPayoffGame V) (α : V × V → ℝ)
    (val₁ val₂ : V → ℝ) (t : ℝ) (e : V × V) :
    G.weightedOffset α (fun v ↦ t * val₁ v + (1 - t) * val₂ v) e =
      t * G.weightedOffset α val₁ e + (1 - t) * G.weightedOffset α val₂ e := by
  unfold weightedOffset
  rw [offset_convexComb]
  ring

/-- A valuation `val` satisfies the system of inequations $H$ iff every edge in $E$ has
non-negative offset (equivalently $\mathrm{val}(v) \ge w_e + \lambda_e \mathrm{val}(v')$ for
$v \in V_{\max}$ and $\mathrm{val}(v) \le w_e + \lambda_e \mathrm{val}(v')$ for $v \in V_{\min}$).
-/
def SatisfiesH (G : DiscountedPayoffGame V) (val : V → ℝ) : Prop :=
  ∀ e ∈ G.edges, 0 ≤ G.offset val e

theorem satisfiesH_iff (G : DiscountedPayoffGame V) (val : V → ℝ) :
    G.SatisfiesH val ↔ ∀ e ∈ G.edges, 0 ≤ G.offset val e := by
  rfl

theorem satisfiesH_iff_max_min (G : DiscountedPayoffGame V) (val : V → ℝ) :
    G.SatisfiesH val ↔
      (∀ e ∈ G.edges, G.owner e.1 = .max → G.weight e + G.discount e * val e.2 ≤ val e.1) ∧
      (∀ e ∈ G.edges, G.owner e.1 = .min → val e.1 ≤ G.weight e + G.discount e * val e.2) := by
  constructor
  · intro h
    refine ⟨fun e he hmax ↦ ?_, fun e he hmin ↦ ?_⟩
    · have h0 := h e he
      simp only [offset, hmax] at h0
      linarith
    · have h0 := h e he
      simp only [offset, hmin] at h0
      linarith
  · rintro ⟨hmax, hmin⟩ e he
    unfold offset
    cases hv : G.owner e.1
    · linarith [hmin e he hv]
    · linarith [hmax e he hv]

theorem SatisfiesH.convexComb {G : DiscountedPayoffGame V} {val₁ val₂ : V → ℝ}
    (h₁ : G.SatisfiesH val₁) (h₂ : G.SatisfiesH val₂) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    G.SatisfiesH (fun v ↦ t * val₁ v + (1 - t) * val₂ v) := by
  intro e he
  rw [offset_convexComb]
  exact add_nonneg (mul_nonneg ht0 (h₁ e he)) (mul_nonneg (sub_nonneg.mpr ht1) (h₂ e he))

/-- The objective function $f_\sigma(\mathrm{val}) = \sum_{v \in V}
\mathrm{offset}(\mathrm{val}, (v, \sigma(v)))$ (Section 4). -/
def objFun (G : DiscountedPayoffGame V) (σ : G.JointStrategy) (val : V → ℝ) : ℝ :=
  ∑ v : V, G.offset val (v, σ.toFun v)

theorem objFun_eq_sum (G : DiscountedPayoffGame V) (σ : G.JointStrategy) (val : V → ℝ) :
    G.objFun σ val = ∑ v : V, G.offset val (v, σ.toFun v) := by
  rfl

/-- The biased objective function $f'_\sigma(\mathrm{val}) = \sum_{v \in V}
\alpha_{(v, \sigma(v))} \cdot \mathrm{offset}(\mathrm{val}, (v, \sigma(v)))$ (Section 5.4). -/
def weightedObjFun (G : DiscountedPayoffGame V) (α : V × V → ℝ) (σ : G.JointStrategy)
    (val : V → ℝ) : ℝ :=
  ∑ v : V, G.weightedOffset α val (v, σ.toFun v)

theorem weightedObjFun_eq_sum (G : DiscountedPayoffGame V) (α : V × V → ℝ)
    (σ : G.JointStrategy) (val : V → ℝ) :
    G.weightedObjFun α σ val = ∑ v : V, G.weightedOffset α val (v, σ.toFun v) := by
  rfl

theorem weightedObjFun_nonneg {G : DiscountedPayoffGame V} {α : V × V → ℝ}
    (hα : ∀ e ∈ G.edges, 0 ≤ α e) (σ : G.JointStrategy) {val : V → ℝ} (hH : G.SatisfiesH val) :
    0 ≤ G.weightedObjFun α σ val :=
  Finset.sum_nonneg fun v _ ↦ mul_nonneg (hα _ (σ.mem_edges v)) (hH _ (σ.mem_edges v))

@[simp]
theorem weightedObjFun_one (G : DiscountedPayoffGame V) (σ : G.JointStrategy) (val : V → ℝ) :
    G.weightedObjFun (fun _ ↦ 1) σ val = G.objFun σ val := by
  simp [weightedObjFun, objFun]

theorem weightedObjFun_convexComb (G : DiscountedPayoffGame V) (α : V × V → ℝ)
    (σ : G.JointStrategy) (val₁ val₂ : V → ℝ) (t : ℝ) :
    G.weightedObjFun α σ (fun v ↦ t * val₁ v + (1 - t) * val₂ v) =
      t * G.weightedObjFun α σ val₁ + (1 - t) * G.weightedObjFun α σ val₂ := by
  unfold weightedObjFun
  simp only [weightedOffset_convexComb, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- The set $E_{\mathrm{val}} = \{ e \in E \mid \mathrm{offset}(\mathrm{val}, e) = 0 \}$ of sharp
edges for `val` (Section 5.2). -/
noncomputable def sharpEdges (G : DiscountedPayoffGame V) (val : V → ℝ) : Finset (V × V) := by
  classical
  exact G.edges.filter fun e ↦ G.offset val e = 0

theorem mem_sharpEdges {G : DiscountedPayoffGame V} {val : V → ℝ} {e : V × V} :
    e ∈ G.sharpEdges val ↔ e ∈ G.edges ∧ G.offset val e = 0 := by
  classical
  simp [sharpEdges]

theorem sharpEdges_subset (G : DiscountedPayoffGame V) (val : V → ℝ) :
    G.sharpEdges val ⊆ G.edges := by
  intro e he
  exact (mem_sharpEdges.mp he).1

/-- A valuation `val` defines a specific joint strategy `σ` if every edge `(v, σ v)` is sharp
for `val`. -/
def DefinesStrategy (G : DiscountedPayoffGame V) (val : V → ℝ) (σ : G.JointStrategy) : Prop :=
  ∀ v : V, G.offset val (v, σ.toFun v) = 0

theorem definesStrategy_iff (G : DiscountedPayoffGame V) (val : V → ℝ) (σ : G.JointStrategy) :
    G.DefinesStrategy val σ ↔ ∀ v : V, G.offset val (v, σ.toFun v) = 0 := by
  rfl

/-- A valuation `val` defines strategies for both players if every vertex `v ∈ V` has at least one
sharp outgoing edge (Section 4). -/
def DefinesStrategies (G : DiscountedPayoffGame V) (val : V → ℝ) : Prop :=
  ∀ v : V, ∃ v' : V, (v, v') ∈ G.edges ∧ G.offset val (v, v') = 0

theorem definesStrategies_iff (G : DiscountedPayoffGame V) (val : V → ℝ) :
    G.DefinesStrategies val ↔ ∀ v : V, ∃ v' : V, (v, v') ∈ G.edges ∧ G.offset val (v, v') = 0 := by
  rfl

theorem definesStrategies_iff_exists_definesStrategy (G : DiscountedPayoffGame V) (val : V → ℝ) :
    G.DefinesStrategies val ↔ ∃ σ : G.JointStrategy, G.DefinesStrategy val σ := by
  constructor
  · intro h
    exact ⟨⟨fun v ↦ (h v).choose, fun v ↦ (h v).choose_spec.1⟩, fun v ↦ (h v).choose_spec.2⟩
  · rintro ⟨σ, hσ⟩ v
    exact ⟨σ.toFun v, σ.mem_edges v, hσ v⟩

/-! ### Optimality and Co-Optimality Characterizations -/

/-- A positional maximizer strategy is optimal iff it achieves the game value against every
minimizer strategy. -/
def MaxStrategy.IsOptimal {G : DiscountedPayoffGame V} (σmax : G.MaxStrategy) : Prop :=
  ∀ v : V, (⨅ σmin : G.MinStrategy, (JointStrategy.pair σmin σmax).val v) = G.gameVal v

/-- A positional minimizer strategy is optimal iff it holds the payoff to at most the game value
against every maximizer strategy. -/
def MinStrategy.IsOptimal {G : DiscountedPayoffGame V} (σmin : G.MinStrategy) : Prop :=
  ∀ v : V, (⨆ σmax : G.MaxStrategy, (JointStrategy.pair σmin σmax).val v) = G.gameVal v

/-- A joint strategy is co-optimal iff both its minimizer and maximizer components are optimal. -/
def JointStrategy.IsCoOptimal {G : DiscountedPayoffGame V} (σ : G.JointStrategy) : Prop :=
  σ.toMin.IsOptimal ∧ σ.toMax.IsOptimal

theorem gameVal_satisfiesH (G : DiscountedPayoffGame V) : G.SatisfiesH G.gameVal := by
  rw [G.gameVal_eq_bellmanFixedPoint, satisfiesH_iff_max_min]
  constructor
  · intro e he hmax
    have hfp := congr_fun G.bellmanOp_bellmanFixedPoint e.1
    simp only [bellmanOp, hmax] at hfp
    rw [← hfp]
    exact Finset.le_sup'
      (fun v' ↦ G.weight (e.1, v') + G.discount (e.1, v') * G.bellmanFixedPoint v')
      (mem_outNeighbors.mpr he)
  · intro e he hmin
    have hfp := congr_fun G.bellmanOp_bellmanFixedPoint e.1
    simp only [bellmanOp, hmin] at hfp
    rw [← hfp]
    exact Finset.inf'_le
      (fun v' ↦ G.weight (e.1, v') + G.discount (e.1, v') * G.bellmanFixedPoint v')
      (mem_outNeighbors.mpr he)

theorem gameVal_definesStrategies (G : DiscountedPayoffGame V) :
    G.DefinesStrategies G.gameVal := by
  obtain ⟨σmin, σmax, hmin, hmax⟩ := G.exists_bellman_strategies
  rw [definesStrategies_iff_exists_definesStrategy]
  refine ⟨JointStrategy.pair σmin σmax, fun v ↦ ?_⟩
  rw [G.gameVal_eq_bellmanFixedPoint, offset_eq_zero_iff]
  cases hv : G.owner v
  · rw [JointStrategy.pair_apply_min σmin σmax hv]
    exact hmin ⟨v, hv⟩
  · rw [JointStrategy.pair_apply_max σmin σmax hv]
    exact hmax ⟨v, hv⟩

/-- Uniqueness of the game valuation among solutions of $H$ that define strategies for both
players (Section 2 & Section 4, Theorem 1 proof). -/
theorem eq_gameVal_of_satisfiesH_of_definesStrategies {G : DiscountedPayoffGame V} {val : V → ℝ}
    (hH : G.SatisfiesH val) (hdef : G.DefinesStrategies val) : val = G.gameVal := by
  rw [G.gameVal_eq_bellmanFixedPoint]
  apply G.eq_bellmanFixedPoint_of_bellmanOp
  ext v
  obtain ⟨v₀, hv₀E, hv₀0⟩ := hdef v
  have hv₀eq := (G.offset_eq_zero_iff val (v, v₀)).mp hv₀0
  rw [satisfiesH_iff_max_min] at hH
  unfold bellmanOp
  cases hv : G.owner v
  · apply le_antisymm
    · rw [hv₀eq]
      exact Finset.inf'_le
        (fun v' ↦ G.weight (v, v') + G.discount (v, v') * val v')
        (mem_outNeighbors.mpr hv₀E)
    · rw [Finset.le_inf'_iff]
      intro v' hv'
      exact hH.2 (v, v') (mem_outNeighbors.mp hv') hv
  · apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro v' hv'
      exact hH.1 (v, v') (mem_outNeighbors.mp hv') hv
    · rw [hv₀eq]
      exact Finset.le_sup'
        (fun v' ↦ G.weight (v, v') + G.discount (v, v') * val v')
        (mem_outNeighbors.mpr hv₀E)

theorem isOptimal_max_iff {G : DiscountedPayoffGame V} (σmax : G.MaxStrategy) :
    σmax.IsOptimal ↔ ∀ v : G.VMax,
      G.gameVal v.1 =
        G.weight (v.1, σmax.toFun v) +
          G.discount (v.1, σmax.toFun v) * G.gameVal (σmax.toFun v) := by
  obtain ⟨σminStar, σmaxStar, hminStar, hmaxStar⟩ := G.exists_bellman_strategies
  unfold MaxStrategy.IsOptimal
  rw [G.gameVal_eq_bellmanFixedPoint]
  constructor
  · intro hopt
    have hval_eq : (JointStrategy.pair σminStar σmax).val = G.bellmanFixedPoint := by
      ext v
      apply le_antisymm
      · exact pair_val_le_bellmanFixedPoint σminStar hminStar σmax v
      · have hbdd : BddBelow (Set.range fun σmin : G.MinStrategy ↦
            (JointStrategy.pair σmin σmax).val v) := (Set.finite_range _).bddBelow
        rw [← hopt v]
        exact ciInf_le hbdd σminStar
    intro v
    have hstep := (JointStrategy.pair σminStar σmax).val_eq v.1
    rw [JointStrategy.pair_apply_max σminStar σmax v.2, hval_eq] at hstep
    exact hstep
  · intro hsharp v
    apply le_antisymm
    · have hbdd : BddBelow (Set.range fun σmin : G.MinStrategy ↦
          (JointStrategy.pair σmin σmax).val v) := (Set.finite_range _).bddBelow
      exact le_trans (ciInf_le hbdd σminStar)
        (pair_val_le_bellmanFixedPoint σminStar hminStar σmax v)
    · exact le_ciInf fun σmin ↦ bellmanFixedPoint_le_pair_val σmax hsharp σmin v

theorem isOptimal_min_iff {G : DiscountedPayoffGame V} (σmin : G.MinStrategy) :
    σmin.IsOptimal ↔ ∀ v : G.VMin,
      G.gameVal v.1 =
        G.weight (v.1, σmin.toFun v) +
          G.discount (v.1, σmin.toFun v) * G.gameVal (σmin.toFun v) := by
  obtain ⟨σminStar, σmaxStar, hminStar, hmaxStar⟩ := G.exists_bellman_strategies
  unfold MinStrategy.IsOptimal
  rw [G.gameVal_eq_bellmanFixedPoint]
  constructor
  · intro hopt
    have hval_eq : (JointStrategy.pair σmin σmaxStar).val = G.bellmanFixedPoint := by
      ext v
      apply le_antisymm
      · have hbdd : BddAbove (Set.range fun σmax : G.MaxStrategy ↦
            (JointStrategy.pair σmin σmax).val v) := (Set.finite_range _).bddAbove
        rw [← hopt v]
        exact le_ciSup hbdd σmaxStar
      · exact bellmanFixedPoint_le_pair_val σmaxStar hmaxStar σmin v
    intro v
    have hstep := (JointStrategy.pair σmin σmaxStar).val_eq v.1
    rw [JointStrategy.pair_apply_min σmin σmaxStar v.2, hval_eq] at hstep
    exact hstep
  · intro hsharp v
    apply le_antisymm
    · exact ciSup_le fun σmax ↦ pair_val_le_bellmanFixedPoint σmin hsharp σmax v
    · have hbdd : BddAbove (Set.range fun σmax : G.MaxStrategy ↦
          (JointStrategy.pair σmin σmax).val v) := (Set.finite_range _).bddAbove
      exact le_trans (bellmanFixedPoint_le_pair_val σmaxStar hmaxStar σmin v)
        (le_ciSup hbdd σmaxStar)

/-- Co-optimality of a joint strategy `σ` is equivalent to every edge `(v, σ v)` being sharp at
the game valuation `G.gameVal`. -/
theorem isCoOptimal_iff_offset_eq_zero {G : DiscountedPayoffGame V} (σ : G.JointStrategy) :
    σ.IsCoOptimal ↔ ∀ v : V, G.offset G.gameVal (v, σ.toFun v) = 0 := by
  unfold JointStrategy.IsCoOptimal
  rw [isOptimal_min_iff, isOptimal_max_iff]
  constructor
  · rintro ⟨hmin, hmax⟩ v
    rw [offset_eq_zero_iff]
    cases hv : G.owner v
    · exact hmin ⟨v, hv⟩
    · exact hmax ⟨v, hv⟩
  · intro h
    refine ⟨fun v ↦ (offset_eq_zero_iff G G.gameVal _).mp (h v.1),
            fun v ↦ (offset_eq_zero_iff G G.gameVal _).mp (h v.1)⟩

/-- Co-optimality of a joint strategy `σ` is equivalent to $\mathrm{val}(\sigma) =
\mathrm{val}(\mathcal{G})$ (Section 2). -/
theorem isCoOptimal_iff_val_eq_gameVal {G : DiscountedPayoffGame V} (σ : G.JointStrategy) :
    σ.IsCoOptimal ↔ σ.val = G.gameVal := by
  rw [isCoOptimal_iff_offset_eq_zero]
  constructor
  · intro h
    symm
    apply σ.eq_val_of_strategyOp
    ext v
    exact ((offset_eq_zero_iff G G.gameVal _).mp (h v)).symm
  · intro h v
    rw [offset_eq_zero_iff, ← h]
    exact σ.val_eq v

/-- Co-optimality of `σ` is equivalent to `σ.val` satisfying the constraint system $H$. -/
theorem isCoOptimal_iff_satisfiesH_val {G : DiscountedPayoffGame V} (σ : G.JointStrategy) :
    σ.IsCoOptimal ↔ G.SatisfiesH σ.val := by
  constructor
  · intro h
    rw [(isCoOptimal_iff_val_eq_gameVal σ).mp h]
    exact G.gameVal_satisfiesH
  · intro hH
    rw [isCoOptimal_iff_val_eq_gameVal]
    apply G.eq_gameVal_of_satisfiesH_of_definesStrategies hH
    rw [definesStrategies_iff_exists_definesStrategy]
    refine ⟨σ, fun v ↦ ?_⟩
    rw [offset_eq_zero_iff]
    exact σ.val_eq v

/-- Every discounted payoff game possesses at least one co-optimal joint strategy. -/
theorem exists_isCoOptimal (G : DiscountedPayoffGame V) :
    ∃ σ : G.JointStrategy, σ.IsCoOptimal := by
  obtain ⟨σ, hσ⟩ := (definesStrategies_iff_exists_definesStrategy G G.gameVal).mp
    G.gameVal_definesStrategies
  exact ⟨σ, (isCoOptimal_iff_offset_eq_zero σ).mpr hσ⟩

end DiscountedPayoffGame

end Papers.arxiv_2310_01008
