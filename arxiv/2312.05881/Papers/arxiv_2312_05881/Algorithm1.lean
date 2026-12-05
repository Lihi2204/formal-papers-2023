module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Marius Deaconu, Javad Tayyebi,
   Mihai-Lucian Rîtan, "Maximum capacity path problem with loss factors", arXiv:2312.05881,
   https://arxiv.org/abs/2312.05881. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Fintype.Defs
public import Papers.arxiv_2312_05881.Algorithm2

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algorithm 1 (Iterated Shortest-Path Reduction) and Theorem 1

This module formalizes Algorithm 1, Theorem 1 (`O(m S(n, m))` complexity), the shifted
nonnegative logarithmic shortest-path correspondence, an abstract shortest-path oracle with a
canonical inhabitant on standard Lean axioms, and a 4-vertex counterexample to simple-graph
overwriting of existing source arcs from Section 3 (lines 81–104) of Adrian Marius Deaconu,
Javad Tayyebi, and Mihai-Lucian Rîtan, *"Maximum capacity path problem with loss factors"*
(`arXiv:2312.05881`).

## Main definitions

* `Papers.arxiv_2312_05881.GMCPNetwork.nonSourceArcs`: directed arcs `(i, j) ∈ A` with
  `i ≠ s` and `j ≠ s`.
* `Papers.arxiv_2312_05881.GMCPNetwork.Alg1State`: removed non-source arc set `removed`,
  best effective source-arc capacities `artCap`, and saved original-network prefixes `artPath`.
* `Papers.arxiv_2312_05881.GMCPNetwork.Alg1State.auxGraph`, `auxLogLen`, and `auxShiftedLen`:
  auxiliary graph at each iteration with paper log-lengths and shifted nonnegative lengths.
* `Papers.arxiv_2312_05881.GMCPNetwork.ShortestPathOracle`: abstract shortest-path subroutine
  with canonical inhabitant `ShortestPathOracle.canonical`.
* `Papers.arxiv_2312_05881.GMCPNetwork.runAlg1`: repaired Algorithm 1 tracking shortest-path
  oracle calls.

## Main results

* `GMCPNetwork.Alg1State.auxShiftedLen_nonneg` and `auxWalkShiftedLen_le_iff`: shifted edge
  lengths are nonnegative and order-equivalent to the paper's `-log` objective and to maximizing
  the auxiliary path product.
* `GMCPNetwork.alg1_correct`: for every shortest-path oracle, repaired Algorithm 1 finds an
  optimal simple `s`-`t` path whenever `0 < N.optFlow N.sink` and certifies `N.optFlow N.sink = 0`
  otherwise.
* `GMCPNetwork.alg1_spCalls_le`, `GMCPNetwork.theorem1_cost_le`, and `theorem1_isBigO`:
  Theorem 1 — Algorithm 1 invokes the shortest-path oracle at most `m + 1` times on graphs with
  at most `m` arcs, yielding total complexity `O(m S(n, m))`.
* `counterexample_alg1_overwrite_suboptimal`: 4-vertex counterexample showing that overwriting an
  existing arc `(s, j_P)` in a simple graph (literal lines 102–103) yields suboptimal flow `1`
  instead of optimal flow `10`.
-/

public section

open TauCeti BigOperators Filter
open scoped NNReal ENNReal

namespace Papers.arxiv_2312_05881

namespace GMCPNetwork

/-! ### Auxiliary state and graph (universe-polymorphic, no `Fintype` needed) -/

section BasicState

variable {V : Type*} (N : GMCPNetwork V)

/-- Iteration state of repaired Algorithm 1 (Section 3, lines 85–104):
`removed` tracks removed non-source arcs, `artCap j` keeps the maximum effective capacity
`u_{ij} * p_{ij}` among original `(s, j)` and artificial `(s, j)` arcs (avoiding simple-graph
overwriting), and `artPath j` records the corresponding prefix walk in `N`. -/
@[ext]
structure Alg1State (N : GMCPNetwork V) where
  /-- Non-source arcs permanently removed so far. -/
  removed : Finset (V × V)
  /-- Best effective capacity `u * p` of an original or artificial arc `(s, j)` (`0` if none). -/
  artCap : V → ℝ≥0
  /-- Saved original-network `s`-`j` walk realizing at least `artCap j`. -/
  artPath : (j : V) → Option (ArrowWalk N.graph.AdjHom N.source j)

namespace Alg1State

variable {N}

/-- Initial state of Algorithm 1 (lines 89–93): no arcs removed, original outgoing arcs from `s`
initialized with effective capacity `u_{sj} * p_{sj}` and 1-arc prefix `(s, j)`. -/
noncomputable def init (N : GMCPNetwork V) : Alg1State N := by
  classical
  exact
    { removed := ∅
      artCap := fun j ↦
        if N.graph.Adj N.source j ∧ j ≠ N.source then N.cap N.source j * N.loss N.source j else 0
      artPath := fun j ↦
        if h : N.graph.Adj N.source j ∧ j ≠ N.source then
          some ((ArrowWalk.nil (Q := N.graph.AdjHom) N.source).cons ⟨h.1⟩)
        else none }

/-- Auxiliary digraph at state `st`: positive-capacity source/artificial arcs `(s, j)` (`j ≠ s`)
together with surviving non-source arcs `(i, j) ∈ A \ removed` (`i ≠ s, j ≠ s`). -/
def auxGraph (st : Alg1State N) : Digraph V where
  Adj i j :=
    (i = N.source ∧ j ≠ N.source ∧ 0 < st.artCap j) ∨
    (i ≠ N.source ∧ j ≠ N.source ∧ N.graph.Adj i j ∧ (i, j) ∉ st.removed)

/-- Paper's raw logarithmic arc length `\bar{l}_{ij}` (lines 91, 93, 103). -/
noncomputable def auxLogLen (st : Alg1State N) (i j : V) : ℝ := by
  classical
  exact if i = N.source then -Real.log (st.artCap j : ℝ) else -Real.log (N.loss i j : ℝ)

/-- Additive raw log-length of an auxiliary walk. -/
noncomputable def auxWalkLogLen (st : Alg1State N) {u : V} :
    ∀ {v : V}, ArrowWalk st.auxGraph.AdjHom u v → ℝ
  | _, @Quiver.Path.nil _ .(_) .(u) => 0
  | _, @Quiver.Path.cons _ .(_) .(u) i j p _ => auxWalkLogLen st p + st.auxLogLen i j

@[simp]
theorem auxWalkLogLen_nil (st : Alg1State N) (u : V) :
    st.auxWalkLogLen (ArrowWalk.nil (Q := st.auxGraph.AdjHom) u) = 0 := by
  rfl

@[simp]
theorem auxWalkLogLen_cons (st : Alg1State N) {u i j : V}
    (p : ArrowWalk st.auxGraph.AdjHom u i) (e : st.auxGraph.AdjHom i j) :
    st.auxWalkLogLen (p.cons e) = st.auxWalkLogLen p + st.auxLogLen i j := by
  rfl

/-- Multiplicative effective-capacity product of an auxiliary walk (factor `artCap j` on source
arcs and `loss i j` on non-source arcs). -/
noncomputable def auxWalkProd (st : Alg1State N) {u : V} :
    ∀ {v : V}, ArrowWalk st.auxGraph.AdjHom u v → ℝ≥0
  | _, @Quiver.Path.nil _ .(_) .(u) => 1
  | _, @Quiver.Path.cons _ .(_) .(u) i j p _ =>
      auxWalkProd st p * (by classical exact if i = N.source then st.artCap j else N.loss i j)

@[simp]
theorem auxWalkProd_nil (st : Alg1State N) (u : V) :
    st.auxWalkProd (ArrowWalk.nil (Q := st.auxGraph.AdjHom) u) = 1 := by
  rfl

@[simp]
theorem auxWalkProd_cons (st : Alg1State N) {u i j : V}
    (p : ArrowWalk st.auxGraph.AdjHom u i) (e : st.auxGraph.AdjHom i j) :
    st.auxWalkProd (p.cons e) =
      st.auxWalkProd p * (by classical exact if i = N.source then st.artCap j else N.loss i j) := by
  rfl

/-- Every walk in `st.auxGraph` has strictly positive `auxWalkProd`. -/
theorem auxWalkProd_pos (st : Alg1State N) {u v : V}
    (p : ArrowWalk st.auxGraph.AdjHom u v) :
    0 < st.auxWalkProd p := by
  classical
  induction p with
  | nil => exact zero_lt_one
  | cons p e ih =>
      rw [auxWalkProd_cons]
      refine mul_pos ih ?_
      rcases e.down with ⟨rfl, _, hpos⟩ | ⟨hi, _, hadjN, _⟩
      · simp [hpos]
      · simp [hi, N.loss_pos hadjN]

/-- Raw log-length equals `-log (auxWalkProd p)` on every auxiliary walk. -/
theorem auxWalkLogLen_eq_neg_log_prod (st : Alg1State N) {u v : V}
    (p : ArrowWalk st.auxGraph.AdjHom u v) :
    st.auxWalkLogLen p = -Real.log (st.auxWalkProd p : ℝ) := by
  classical
  induction p with
  | nil => simp
  | cons p e ih =>
      have hp : (st.auxWalkProd p : ℝ) ≠ 0 :=
        ne_of_gt (NNReal.coe_pos.mpr (st.auxWalkProd_pos p))
      rcases e.down with ⟨rfl, _, hpos⟩ | ⟨hi, _, hadjN, _⟩
      · have he : (st.artCap _ : ℝ) ≠ 0 := ne_of_gt (NNReal.coe_pos.mpr hpos)
        rw [auxWalkLogLen_cons, auxWalkProd_cons]
        simp only [auxLogLen, ↓reduceIte, NNReal.coe_mul, Real.log_mul hp he, ih]
        ring
      · have he : (N.loss _ _ : ℝ) ≠ 0 := ne_of_gt (NNReal.coe_pos.mpr (N.loss_pos hadjN))
        rw [auxWalkLogLen_cons, auxWalkProd_cons]
        simp only [auxLogLen, hi, ↓reduceIte, NNReal.coe_mul, Real.log_mul hp he, ih]
        ring

/-- No arc of `st.auxGraph` enters `N.source`. -/
theorem not_auxGraph_adj_source (st : Alg1State N) (i : V) :
    ¬st.auxGraph.Adj i N.source := by
  rintro (⟨_, h, _⟩ | ⟨_, h, _, _⟩) <;> exact h rfl

/-- Any walk in `st.auxGraph` starting at `u ≠ N.source` ends at `v ≠ N.source`. -/
theorem ne_source_of_walk_ne_source (st : Alg1State N) {u v : V}
    (hu : u ≠ N.source) (p : ArrowWalk st.auxGraph.AdjHom u v) :
    v ≠ N.source := by
  cases p with
  | nil => exact hu
  | cons _ e => exact fun h ↦ st.not_auxGraph_adj_source _ (h ▸ e.down)

/-- Lift any auxiliary walk starting at `u ≠ N.source` into a walk in the original network `N`
avoiding `st.removed` and `N.source`, preserving the multiplicative weight. -/
noncomputable def liftSuffix (st : Alg1State N) {u : V} (hu : u ≠ N.source) :
    ∀ {v : V} (p : ArrowWalk st.auxGraph.AdjHom u v),
      { q : ArrowWalk N.graph.AdjHom u v //
        (∀ a ∈ q.arrows, a.1 ≠ N.source ∧ a.2.1 ≠ N.source ∧ (a.1, a.2.1) ∉ st.removed) ∧
        N.walkReliability q = st.auxWalkProd p }
  | _, @Quiver.Path.nil _ .(_) .(u) =>
      ⟨ArrowWalk.nil (Q := N.graph.AdjHom) u, by simp,
        by rw [walkReliability_nil, auxWalkProd_nil]⟩
  | _, @Quiver.Path.cons _ .(_) .(u) i j p e =>
      let prev := liftSuffix st hu p
      have hi : i ≠ N.source := st.ne_source_of_walk_ne_source hu p
      have hedge : i ≠ N.source ∧ j ≠ N.source ∧ N.graph.Adj i j ∧ (i, j) ∉ st.removed := by
        rcases e.down with ⟨his, _, _⟩ | h
        · exact (hi his).elim
        · exact h
      ⟨prev.1.cons ⟨hedge.2.2.1⟩,
        by
          intro a ha
          simp only [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
          rcases ha with ha | rfl
          · exact prev.2.1 a ha
          · exact ⟨hedge.1, hedge.2.1, hedge.2.2.2⟩,
        by
          classical
          rw [walkReliability_cons, prev.2.2, auxWalkProd_cons]
          simp [hi]⟩

/-- Embed any walk in `N` avoiding `N.source` and `st.removed` into `st.auxGraph`. -/
def embedSuffix (st : Alg1State N) {u : V} :
    ∀ {v : V} (q : ArrowWalk N.graph.AdjHom u v),
      (∀ a ∈ q.arrows, a.1 ≠ N.source ∧ a.2.1 ≠ N.source ∧ (a.1, a.2.1) ∉ st.removed) →
      ArrowWalk st.auxGraph.AdjHom u v
  | _, @Quiver.Path.nil _ .(_) .(u), _ => ArrowWalk.nil (Q := st.auxGraph.AdjHom) u
  | _, @Quiver.Path.cons _ .(_) .(u) i j p e, hq =>
      have hp : ∀ a ∈ ArrowWalk.arrows p,
          a.1 ≠ N.source ∧ a.2.1 ≠ N.source ∧ (a.1, a.2.1) ∉ st.removed :=
        fun a ha ↦ hq a (by
          change a ∈ ArrowWalk.arrows (ArrowWalk.cons p e)
          simp [ArrowWalk.arrows_cons, ha])
      have he : i ≠ N.source ∧ j ≠ N.source ∧ (i, j) ∉ st.removed :=
        hq ⟨i, j, e⟩ (by
          change ⟨i, j, e⟩ ∈ ArrowWalk.arrows (ArrowWalk.cons p e)
          simp [ArrowWalk.arrows_cons])
      (embedSuffix st p hp).cons ⟨Or.inr ⟨he.1, he.2.1, e.down, he.2.2⟩⟩

theorem auxWalkProd_embedSuffix (st : Alg1State N) {u v : V}
    (q : ArrowWalk N.graph.AdjHom u v)
    (hq : ∀ a ∈ q.arrows, a.1 ≠ N.source ∧ a.2.1 ≠ N.source ∧ (a.1, a.2.1) ∉ st.removed) :
    st.auxWalkProd (st.embedSuffix q hq) = N.walkReliability q := by
  classical
  let _ : Quiver V := ⟨N.graph.AdjHom⟩
  induction q with
  | nil => simp [embedSuffix, walkReliability_nil, auxWalkProd_nil]
  | @cons i j p e ih =>
      have hp : ∀ a ∈ ArrowWalk.arrows p,
          a.1 ≠ N.source ∧ a.2.1 ≠ N.source ∧ (a.1, a.2.1) ∉ st.removed :=
        fun a ha ↦ hq a (by
          change a ∈ ArrowWalk.arrows (ArrowWalk.cons p e)
          simp [ArrowWalk.arrows_cons, ha])
      have he : i ≠ N.source ∧ j ≠ N.source ∧ (i, j) ∉ st.removed :=
        hq ⟨i, j, e⟩ (by
          change ⟨i, j, e⟩ ∈ ArrowWalk.arrows (ArrowWalk.cons p e)
          simp [ArrowWalk.arrows_cons])
      change st.auxWalkProd (ArrowWalk.cons (st.embedSuffix p hp) _) =
        N.walkReliability (ArrowWalk.cons p e)
      rw [auxWalkProd_cons, ih hp, walkReliability_cons]
      simp [he.1]

end Alg1State

/-- Helper: if `N.walkFlowFrom (x₀ : ℝ≥0∞) q < ((x₀ * N.walkReliability q : ℝ≥0) : ℝ≥0∞)`, then
some arc of `q` is strictly bottlenecking, and its **last saturated arc** `(a, b)` satisfies
`q = q₁.comp (((nil a).cons e).comp q₂)` with `(N.cap a b : ℝ≥0∞) ≤ N.walkFlowFrom x₀ q₁`. -/
private lemma exists_last_saturated_in_suffix {u v : V} (x₀ : ℝ≥0)
    (q : ArrowWalk N.graph.AdjHom u v)
    (hlt : N.walkFlowFrom (x₀ : ℝ≥0∞) q < ((x₀ * N.walkReliability q : ℝ≥0) : ℝ≥0∞)) :
    ∃ (a b : V) (q₁ : ArrowWalk N.graph.AdjHom u a) (e : N.graph.AdjHom a b)
      (q₂ : ArrowWalk N.graph.AdjHom b v),
      q = q₁.comp (((ArrowWalk.nil (Q := N.graph.AdjHom) a).cons e).comp q₂) ∧
      (N.cap a b : ℝ≥0∞) ≤ N.walkFlowFrom (x₀ : ℝ≥0∞) q₁ := by
  let _ : Quiver V := ⟨N.graph.AdjHom⟩
  induction q with
  | nil =>
      simp only [walkFlowFrom_nil, walkReliability_nil, mul_one] at hlt
      exact (lt_irrefl _ hlt).elim
  | @cons a b q' e ih =>
      by_cases hsat : (N.cap a b : ℝ≥0∞) ≤ N.walkFlowFrom (x₀ : ℝ≥0∞) q'
      · exact ⟨a, b, q', e, ArrowWalk.nil (Q := N.graph.AdjHom) b,
          by simp [Quiver.Path.comp_nil], hsat⟩
      · have hq'lt_cap : N.walkFlowFrom (x₀ : ℝ≥0∞) q' < (N.cap a b : ℝ≥0∞) :=
          lt_of_not_ge hsat
        have hq'lt :
            N.walkFlowFrom (x₀ : ℝ≥0∞) q' < ((x₀ * N.walkReliability q' : ℝ≥0) : ℝ≥0∞) := by
          rw [walkFlowFrom_cons, min_eq_right hq'lt_cap.le, walkReliability_cons] at hlt
          by_contra hge
          push Not at hge
          have hmul :
              ((x₀ * (N.walkReliability q' * N.loss a b) : ℝ≥0) : ℝ≥0∞) ≤
                (N.loss a b : ℝ≥0∞) * N.walkFlowFrom (x₀ : ℝ≥0∞) q' := by
            have hcomm :
                ((x₀ * (N.walkReliability q' * N.loss a b) : ℝ≥0) : ℝ≥0∞) =
                  (N.loss a b : ℝ≥0∞) * ((x₀ * N.walkReliability q' : ℝ≥0) : ℝ≥0∞) := by
              simp only [ENNReal.coe_mul]; ring
            rw [hcomm]
            exact mul_le_mul_right hge _
          exact not_lt_of_ge hmul hlt
        obtain ⟨c, d, q₁, e', q₂, hq'eq, hpre⟩ := ih hq'lt
        refine ⟨c, d, q₁, e', q₂.cons e, ?_, hpre⟩
        rw [hq'eq]
        simp [Quiver.Path.comp_cons]

end BasicState

/-! ### Finite networks: shifted nonnegative lengths, oracle, Algorithm 1 & Theorem 1 -/

section FiniteAlg1

variable {V : Type*} [Fintype V] (N : GMCPNetwork V)

/-- Non-source directed arcs `(i, j) ∈ A` with `i ≠ s` and `j ≠ s` (the candidate arcs removed
during Algorithm 1 iterations). -/
noncomputable def nonSourceArcs : Finset (V × V) := by
  classical
  exact Finset.univ.filter (fun p : V × V ↦ N.graph.Adj p.1 p.2 ∧ p.1 ≠ N.source ∧ p.2 ≠ N.source)

/-- The number of non-source arcs is at most the total arc count `m = |A|`. -/
theorem card_nonSourceArcs_le_arcCount : N.nonSourceArcs.card ≤ N.arcCount := by
  classical
  rw [N.arcCount_eq_card_filter]
  refine Finset.card_le_card fun p hp ↦ ?_
  simp only [nonSourceArcs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact hp.1

/-- Uniform upper bound `M = max 1 (max_{i, j} u_{ij})` used to shift outgoing source arc lengths
`-\log(u p)` into nonnegative lengths `\log M - \log(u p) ≥ 0`. -/
noncomputable def capBound : ℝ≥0 :=
  max 1 (Finset.univ.sup (fun p : V × V ↦ N.cap p.1 p.2))

/-- `1 ≤ N.capBound` (hence `0 < N.capBound`). -/
theorem one_le_capBound : (1 : ℝ≥0) ≤ N.capBound :=
  le_max_left _ _

/-- Every arc's capacity is at most `N.capBound`. -/
theorem cap_le_capBound (i j : V) : N.cap i j ≤ N.capBound :=
  le_trans (Finset.le_sup (f := fun p : V × V ↦ N.cap p.1 p.2) (Finset.mem_univ (i, j)))
    (le_max_right _ _)

/-- Every arc's effective capacity `u_{ij} * p_{ij}` is at most `N.capBound`. -/
theorem cap_mul_loss_le_capBound {i j : V} (hadj : N.graph.Adj i j) :
    N.cap i j * N.loss i j ≤ N.capBound := by
  calc
    N.cap i j * N.loss i j ≤ N.cap i j * 1 := mul_le_mul_right (N.loss_le_one hadj) (N.cap i j)
    _ = N.cap i j := mul_one _
    _ ≤ N.capBound := N.cap_le_capBound i j

namespace Alg1State

variable {N}

/-- Shifted nonnegative arc length `\bar{l}'_{ij}` obtained by adding `\log M` to every arc
leaving `s`, guaranteeing `\bar{l}'_{ij} ≥ 0` on all auxiliary arcs so Dijkstra applies directly
even when `u_{ij} * p_{ij} > 1`. -/
noncomputable def auxShiftedLen (st : Alg1State N) (i j : V) : ℝ := by
  classical
  exact if i = N.source then Real.log (N.capBound : ℝ) - Real.log (st.artCap j : ℝ)
    else -Real.log (N.loss i j : ℝ)

/-- Additive shifted nonnegative length of an auxiliary walk. -/
noncomputable def auxWalkShiftedLen (st : Alg1State N) {u : V} :
    ∀ {v : V}, ArrowWalk st.auxGraph.AdjHom u v → ℝ
  | _, @Quiver.Path.nil _ .(_) .(u) => 0
  | _, @Quiver.Path.cons _ .(_) .(u) i j p _ => auxWalkShiftedLen st p + st.auxShiftedLen i j

@[simp]
theorem auxWalkShiftedLen_nil (st : Alg1State N) (u : V) :
    st.auxWalkShiftedLen (ArrowWalk.nil (Q := st.auxGraph.AdjHom) u) = 0 := by
  rfl

@[simp]
theorem auxWalkShiftedLen_cons (st : Alg1State N) {u i j : V}
    (p : ArrowWalk st.auxGraph.AdjHom u i) (e : st.auxGraph.AdjHom i j) :
    st.auxWalkShiftedLen (p.cons e) = st.auxWalkShiftedLen p + st.auxShiftedLen i j := by
  rfl

@[simp]
theorem auxWalkShiftedLen_comp (st : Alg1State N) {u v w : V}
    (p : ArrowWalk st.auxGraph.AdjHom u v) (q : ArrowWalk st.auxGraph.AdjHom v w) :
    st.auxWalkShiftedLen (p.comp q) = st.auxWalkShiftedLen p + st.auxWalkShiftedLen q := by
  induction q with
  | nil => simp
  | cons q e ih =>
      simp only [Quiver.Path.comp_cons, auxWalkShiftedLen_cons, ih, add_assoc]

/-- Every arc of `st.auxGraph` has nonnegative shifted length whenever `artCap ≤ capBound`. -/
theorem auxShiftedLen_nonneg (st : Alg1State N) (hcap : ∀ j : V, st.artCap j ≤ N.capBound)
    {i j : V} (hadj : st.auxGraph.Adj i j) :
    0 ≤ st.auxShiftedLen i j := by
  classical
  rcases hadj with ⟨rfl, _, hpos⟩ | ⟨hi, _, hadjN, _⟩
  · simp only [auxShiftedLen, ↓reduceIte]
    have h1 : 0 < (st.artCap j : ℝ) := NNReal.coe_pos.mpr hpos
    have h2 : (st.artCap j : ℝ) ≤ (N.capBound : ℝ) := NNReal.coe_le_coe.mpr (hcap j)
    have hlog := (Real.log_le_log_iff h1 (lt_of_lt_of_le h1 h2)).mpr h2
    linarith
  · simp only [auxShiftedLen, hi, ↓reduceIte]
    have hpos : 0 < (N.loss i j : ℝ) := NNReal.coe_pos.mpr (N.loss_pos hadjN)
    have hle : (N.loss i j : ℝ) ≤ 1 := by exact_mod_cast N.loss_le_one hadjN
    have hlog := Real.log_nonpos hpos.le hle
    linarith

/-- Every walk in `st.auxGraph` has nonnegative shifted length when `artCap ≤ capBound`. -/
theorem auxWalkShiftedLen_nonneg (st : Alg1State N) (hcap : ∀ j : V, st.artCap j ≤ N.capBound)
    {u v : V} (p : ArrowWalk st.auxGraph.AdjHom u v) :
    0 ≤ st.auxWalkShiftedLen p := by
  induction p with
  | nil => simp
  | cons p e ih =>
      rw [auxWalkShiftedLen_cons]
      exact add_nonneg ih (st.auxShiftedLen_nonneg hcap e.down)

/-- Any walk in `st.auxGraph` starting at `u ≠ N.source` has shifted length equal to its raw
log-length. -/
theorem auxWalkShiftedLen_eq_logLen_of_ne_source (st : Alg1State N) {u v : V}
    (hu : u ≠ N.source) (p : ArrowWalk st.auxGraph.AdjHom u v) :
    st.auxWalkShiftedLen p = st.auxWalkLogLen p := by
  classical
  induction p with
  | nil => rfl
  | @cons i j q e ih =>
      have hi : i ≠ N.source := st.ne_source_of_walk_ne_source hu q
      rw [auxWalkShiftedLen_cons, auxWalkLogLen_cons, ih]
      simp [auxShiftedLen, auxLogLen, hi]

/-- For every auxiliary walk `p` from `N.source` to `v ≠ N.source`, the shifted length equals
`log M + auxWalkLogLen p = log M - log (auxWalkProd p)`. -/
theorem auxWalkShiftedLen_eq_log_sub_log_prod (st : Alg1State N) {v : V}
    (hv : v ≠ N.source) (p : ArrowWalk st.auxGraph.AdjHom N.source v) :
    st.auxWalkShiftedLen p = Real.log (N.capBound : ℝ) + st.auxWalkLogLen p ∧
    st.auxWalkShiftedLen p = Real.log (N.capBound : ℝ) - Real.log (st.auxWalkProd p : ℝ) := by
  classical
  let _ : Quiver V := ⟨st.auxGraph.AdjHom⟩
  have hpos : p.length ≠ 0 := fun h0 ↦ hv (Quiver.Path.eq_of_length_zero p h0).symm
  cases hlen : p.length with
  | zero => exact (hpos hlen).elim
  | succ k =>
      obtain ⟨w, e₁, q, _, hpeq⟩ := Quiver.Path.eq_toPath_comp_of_length_eq_succ p hlen
      have hw : w ≠ N.source := fun h ↦ st.not_auxGraph_adj_source N.source (h ▸ e₁.down)
      have hq_eq := st.auxWalkShiftedLen_eq_logLen_of_ne_source hw q
      have h1 : st.auxWalkShiftedLen p = Real.log (N.capBound : ℝ) + st.auxWalkLogLen p := by
        have hcomp_log : ∀ {a b c : V} (r₁ : ArrowWalk st.auxGraph.AdjHom a b)
            (r₂ : ArrowWalk st.auxGraph.AdjHom b c),
            st.auxWalkLogLen (r₁.comp r₂) = st.auxWalkLogLen r₁ + st.auxWalkLogLen r₂ := by
          intro a b c r₁ r₂
          induction r₂ with
          | nil => simp
          | cons r₂ e ih => simp only [Quiver.Path.comp_cons, auxWalkLogLen_cons, ih, add_assoc]
        rw [hpeq]
        change st.auxWalkShiftedLen (((ArrowWalk.nil (Q := st.auxGraph.AdjHom) N.source).cons
            e₁).comp q) =
          Real.log (N.capBound : ℝ) +
            st.auxWalkLogLen (((ArrowWalk.nil (Q := st.auxGraph.AdjHom) N.source).cons e₁).comp q)
        rw [auxWalkShiftedLen_comp, hcomp_log, hq_eq]
        simp only [auxWalkShiftedLen_cons, auxWalkShiftedLen_nil, zero_add, auxWalkLogLen_cons,
          auxWalkLogLen_nil, auxShiftedLen, auxLogLen, ↓reduceIte]
        ring
      refine ⟨h1, ?_⟩
      rw [h1, st.auxWalkLogLen_eq_neg_log_prod p]
      ring

/-- Order equivalence: minimizing shifted nonnegative length on `s`-`t` auxiliary walks (`s ≠ t`)
is equivalent to minimizing the paper's raw `-log` length and to maximizing `auxWalkProd`. -/
theorem auxWalkShiftedLen_le_iff (st : Alg1State N) {v : V} (hv : v ≠ N.source)
    (p q : ArrowWalk st.auxGraph.AdjHom N.source v) :
    st.auxWalkShiftedLen p ≤ st.auxWalkShiftedLen q ↔
      st.auxWalkProd q ≤ st.auxWalkProd p := by
  rw [(st.auxWalkShiftedLen_eq_log_sub_log_prod hv p).2,
    (st.auxWalkShiftedLen_eq_log_sub_log_prod hv q).2]
  have hp : 0 < (st.auxWalkProd p : ℝ) := NNReal.coe_pos.mpr (st.auxWalkProd_pos p)
  have hq : 0 < (st.auxWalkProd q : ℝ) := NNReal.coe_pos.mpr (st.auxWalkProd_pos q)
  constructor
  · intro h
    have hlog : Real.log (st.auxWalkProd q : ℝ) ≤ Real.log (st.auxWalkProd p : ℝ) := by linarith
    exact NNReal.coe_le_coe.mp ((Real.log_le_log_iff hq hp).mp hlog)
  · intro h
    have hlog : Real.log (st.auxWalkProd q : ℝ) ≤ Real.log (st.auxWalkProd p : ℝ) :=
      (Real.log_le_log_iff hq hp).mpr (NNReal.coe_le_coe.mpr h)
    linarith

/-- Number of arcs in `st.auxGraph`. -/
noncomputable def auxArcCount (st : Alg1State N) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : V × V ↦ st.auxGraph.Adj p.1 p.2)).card

end Alg1State

/-! ### Abstract Shortest-Path Oracle and Canonical Inhabitant -/

/-- Abstract shortest-path subroutine for Algorithm 1 (matching Theorem 1's parameter `S(n, m)`):
on any valid `Alg1State st` with `artCap ≤ capBound`, returns either `none` (when no `s`-`t` walk
exists in `st.auxGraph`) or a shortest `s`-`t` walk minimizing `auxWalkShiftedLen` (equivalently
minimizing raw `-log` length and maximizing `auxWalkProd`). -/
structure ShortestPathOracle (N : GMCPNetwork V) where
  /-- Shortest `s`-`t` path query on `st.auxGraph` with nonnegative shifted arc lengths. -/
  solve : (st : Alg1State N) → Option (ArrowWalk st.auxGraph.AdjHom N.source N.sink)
  /-- Soundness of `none`: no `s`-`t` walk exists in `st.auxGraph`. -/
  none_spec : ∀ st : Alg1State N, (∀ j, st.artCap j ≤ N.capBound) →
    solve st = none → IsEmpty (ArrowWalk st.auxGraph.AdjHom N.source N.sink)
  /-- Optimality of `some p`: `p` achieves minimum shifted length among all `s`-`t` walks. -/
  some_spec : ∀ (st : Alg1State N), (∀ j, st.artCap j ≤ N.capBound) →
    ∀ p : ArrowWalk st.auxGraph.AdjHom N.source N.sink, solve st = some p →
      ∀ q : ArrowWalk st.auxGraph.AdjHom N.source N.sink,
        st.auxWalkShiftedLen p ≤ st.auxWalkShiftedLen q

/-- Loop erasure for `st.auxGraph` preserves or decreases nonnegative shifted length. -/
private lemma exists_isPath_auxWalkShiftedLen_le {st : Alg1State N}
    (hcap : ∀ j : V, st.artCap j ≤ N.capBound)
    {u v : V} (p : ArrowWalk st.auxGraph.AdjHom u v) :
    ∃ p' : ArrowWalk st.auxGraph.AdjHom u v,
      p'.IsPath ∧ st.auxWalkShiftedLen p' ≤ st.auxWalkShiftedLen p := by
  let _ : Quiver V := ⟨st.auxGraph.AdjHom⟩
  induction hn : p.length using Nat.strong_induction_on generalizing u v p with
  | _ n ih =>
      by_cases hpath : p.IsPath
      · exact ⟨p, hpath, le_rfl⟩
      · rw [ArrowWalk.isPath_def] at hpath
        have hnot : ¬Function.Injective (fun i : Fin p.vertices.length ↦ p.vertices[i]) :=
          mt List.nodup_iff_injective_getElem.mpr hpath
        simp only [Function.Injective] at hnot
        push Not at hnot
        obtain ⟨i, j, hij, hne⟩ := hnot
        wlog hlt : i.val < j.val generalizing i j
        · exact this j i hij.symm hne.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt)
            (fun h ↦ hne (Fin.ext h.symm)))
        have hi_lt : i.val < p.vertices.length := i.isLt
        have hj_lt : j.val < p.vertices.length := j.isLt
        obtain ⟨w₁, p₁, q₁, hp₁, hlen₁, hw₁⟩ :=
          Quiver.Path.exists_eq_comp_and_length_eq_of_lt_length p i.val hi_lt
        have hq₁_len : j.val - i.val < q₁.vertices.length := by
          have h1 : p.length = p₁.length + q₁.length := by
            rw [hp₁]; exact Quiver.Path.length_comp p₁ q₁
          have h2 : q₁.vertices.length = q₁.length + 1 := Quiver.Path.vertices_length q₁
          have h3 : p.vertices.length = p.length + 1 := Quiver.Path.vertices_length p
          omega
        obtain ⟨w₂, c, p₂, hq₁, hlen_c, hw₂⟩ :=
          Quiver.Path.exists_eq_comp_and_length_eq_of_lt_length q₁ (j.val - i.val) hq₁_len
        have hw_eq : w₁ = w₂ := by
          have hvcomp : p.vertices = p₁.vertices.dropLast ++ q₁.vertices := by
            rw [hp₁]; exact Quiver.Path.vertices_comp p₁ q₁
          have hdrop_len : p₁.vertices.dropLast.length = i.val := by
            rw [List.length_dropLast, Quiver.Path.vertices_length p₁, hlen₁]
            omega
          have hj_eq : p.vertices[j.val]'hj_lt = q₁.vertices[j.val - i.val]'hq₁_len := by
            have hj_ge : p₁.vertices.dropLast.length ≤ j.val := by omega
            have hget := List.getElem_append_right (as := p₁.vertices.dropLast) (bs := q₁.vertices)
              (i := j.val) hj_ge (h₂ := by rw [← hvcomp]; exact hj_lt)
            simpa [hvcomp, hdrop_len] using hget
          rw [hw₁, hw₂, ← hj_eq]
          exact hij
        subst hw_eq
        have hshort_len : (p₁.comp p₂).length < n := by
          have h1 : p.length = p₁.length + (c.length + p₂.length) := by
            rw [hp₁, hq₁]
            exact (Quiver.Path.length_comp p₁ (c.comp p₂)).trans
              (congrArg (p₁.length + ·) (Quiver.Path.length_comp c p₂))
          rw [Quiver.Path.length_comp]
          omega
        obtain ⟨p', hp'path, hp'len⟩ := ih (p₁.comp p₂).length hshort_len (p₁.comp p₂) rfl
        refine ⟨p', hp'path, le_trans hp'len ?_⟩
        rw [hp₁, hq₁]
        change st.auxWalkShiftedLen (ArrowWalk.comp p₁ p₂) ≤
          st.auxWalkShiftedLen (ArrowWalk.comp p₁ (ArrowWalk.comp c p₂))
        rw [st.auxWalkShiftedLen_comp, st.auxWalkShiftedLen_comp, st.auxWalkShiftedLen_comp]
        have hc := st.auxWalkShiftedLen_nonneg hcap c
        linarith

/-- Existence of a minimum-shifted-length `s`-`t` walk in `st.auxGraph` whenever any `s`-`t` walk
exists and `artCap ≤ capBound`. -/
private lemma exists_min_auxWalk {st : Alg1State N}
    (hcap : ∀ j : V, st.artCap j ≤ N.capBound)
    (hne : Nonempty (ArrowWalk st.auxGraph.AdjHom N.source N.sink)) :
    ∃ p : ArrowWalk st.auxGraph.AdjHom N.source N.sink,
      ∀ q : ArrowWalk st.auxGraph.AdjHom N.source N.sink,
        st.auxWalkShiftedLen p ≤ st.auxWalkShiftedLen q := by
  classical
  obtain ⟨p₀⟩ := hne
  obtain ⟨p₀', hp₀', _⟩ := N.exists_isPath_auxWalkShiftedLen_le hcap p₀
  have hfin : Finite {p : ArrowWalk st.auxGraph.AdjHom N.source N.sink // p.IsPath} := by
    let f : {p : ArrowWalk st.auxGraph.AdjHom N.source N.sink // p.IsPath} →
        {l : List V // l.Nodup} :=
      fun p ↦ ⟨p.1.vertices, (ArrowWalk.isPath_def p.1).mp p.2⟩
    exact Finite.of_injective f fun p q hpq ↦
      Subtype.ext (ArrowWalk.vertices_injective (congrArg Subtype.val hpq))
  have : Fintype {p : ArrowWalk st.auxGraph.AdjHom N.source N.sink // p.IsPath} :=
    Fintype.ofFinite _
  have : Nonempty {p : ArrowWalk st.auxGraph.AdjHom N.source N.sink // p.IsPath} := ⟨⟨p₀', hp₀'⟩⟩
  obtain ⟨pmin, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun p : {p : ArrowWalk st.auxGraph.AdjHom N.source N.sink // p.IsPath} ↦
      st.auxWalkShiftedLen p.1) Finset.univ_nonempty
  refine ⟨pmin.1, fun q ↦ ?_⟩
  obtain ⟨q', hq', hq'le⟩ := N.exists_isPath_auxWalkShiftedLen_le hcap q
  exact le_trans (hmin ⟨q', hq'⟩ (Finset.mem_univ _)) hq'le

/-- Canonical inhabitant of `ShortestPathOracle N` on any finite network, proving that the
shortest-path oracle hypothesis of Theorem 1 is unconditionally inhabited under standard Lean
axioms. -/
noncomputable def ShortestPathOracle.canonical : ShortestPathOracle N := by
  classical
  exact
    { solve := fun st ↦
        if h : ∃ p : ArrowWalk st.auxGraph.AdjHom N.source N.sink,
            ∀ q : ArrowWalk st.auxGraph.AdjHom N.source N.sink,
              st.auxWalkShiftedLen p ≤ st.auxWalkShiftedLen q
        then some (Classical.choose h) else none
      none_spec := fun st hcap hnone ↦ by
        refine not_nonempty_iff.mp fun hne ↦ ?_
        have hex := N.exists_min_auxWalk hcap hne
        simp [hex] at hnone
      some_spec := fun st _ p hp q ↦ by
        split_ifs at hp with h
        injection hp with hpeq
        rw [← hpeq]
        exact Classical.choose_spec h q }

/-! ### Algorithm 1 execution, invariant, correctness, and Theorem 1 -/

/-- Loop invariant of Algorithm 1 across all iterations. -/
private structure Alg1Inv (st : Alg1State N) : Prop where
  removed_sub : st.removed ⊆ N.nonSourceArcs
  artCap_le_bound : ∀ j : V, st.artCap j ≤ N.capBound
  artPath_spec : ∀ j : V, 0 < st.artCap j →
    ∃ w : ArrowWalk N.graph.AdjHom N.source j,
      st.artPath j = some w ∧ (st.artCap j : ℝ≥0∞) ≤ N.walkFlow w
  source_covered : ∀ j : V, N.graph.Adj N.source j → j ≠ N.source →
    N.cap N.source j * N.loss N.source j ≤ st.artCap j
  removed_covered : ∀ p ∈ st.removed, N.cap p.1 p.2 * N.loss p.1 p.2 ≤ st.artCap p.2
  aux_arc_bound : st.auxArcCount ≤ N.arcCount

private lemma alg1Inv_init : N.Alg1Inv (Alg1State.init N) := by
  classical
  refine
    { removed_sub := Finset.empty_subset _
      artCap_le_bound := fun j ↦ by
        simp only [Alg1State.init]
        split_ifs with h
        · exact N.cap_mul_loss_le_capBound h.1
        · exact bot_le
      artPath_spec := fun j hpos ↦ by
        simp only [Alg1State.init] at hpos ⊢
        split_ifs at hpos with h
        · simp only [h.1, h.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte, ↓reduceDIte]
          refine ⟨(ArrowWalk.nil (Q := N.graph.AdjHom) N.source).cons ⟨h.1⟩, rfl, ?_⟩
          rw [N.walkFlow_single]
        · simp at hpos
      source_covered := fun j hadj hj ↦ by
        simp [Alg1State.init, hadj, hj]
      removed_covered := fun p hp ↦ by simp [Alg1State.init] at hp
      aux_arc_bound := by
        rw [Alg1State.auxArcCount, N.arcCount_eq_card_filter]
        refine Finset.card_le_card fun ⟨i, j⟩ h ↦ ?_
        rw [Finset.mem_filter] at h ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases h.2 with ⟨rfl, hj, hpos⟩ | ⟨_, _, hadj, _⟩
        · by_contra hna
          simp [Alg1State.init, hna] at hpos
        · exact hadj }

/-- Key invariant consequence: whenever `Alg1Inv st` holds and `Q` is a simple `s`-`t` path in
`N` (`s ≠ t`) with positive flow `N.walkFlow Q > 0`, there exists an auxiliary `s`-`t` walk
`Q_aux` in `st.auxGraph` with `N.walkFlow Q ≤ (st.auxWalkProd Q_aux : ℝ≥0∞)`. -/
private lemma exists_auxWalk_ge_of_isPath {st : Alg1State N} (hinv : N.Alg1Inv st)
    (hst : N.source ≠ N.sink) (Q : ArrowWalk N.graph.AdjHom N.source N.sink)
    (hQpath : Q.IsPath) (hQpos : 0 < N.walkFlow Q) :
    ∃ Q_aux : ArrowWalk st.auxGraph.AdjHom N.source N.sink,
      N.walkFlow Q ≤ (st.auxWalkProd Q_aux : ℝ≥0∞) := by
  classical
  let _ : Quiver V := ⟨N.graph.AdjHom⟩
  have hsplit : ∀ {v : V} (P : ArrowWalk N.graph.AdjHom N.source v),
      P.IsPath → v ≠ N.source →
      ∃ (a b : V) (P₁ : ArrowWalk N.graph.AdjHom N.source a) (e : N.graph.AdjHom a b)
        (P₂ : ArrowWalk N.graph.AdjHom b v),
        P = P₁.comp (((ArrowWalk.nil (Q := N.graph.AdjHom) a).cons e).comp P₂) ∧
        (a = N.source ∨ (a, b) ∈ st.removed) ∧ b ≠ N.source ∧
        ∀ x ∈ P₂.arrows, x.1 ≠ N.source ∧ x.2.1 ≠ N.source ∧ (x.1, x.2.1) ∉ st.removed := by
    intro v P
    induction P with
    | nil => intro _ hne; exact (hne rfl).elim
    | @cons i j q e ih =>
        intro hPpath hjne
        have hqpath : ArrowWalk.IsPath q := ArrowWalk.IsPath.of_cons hPpath
        by_cases hcut : i = N.source ∨ (i, j) ∈ st.removed
        · exact ⟨i, j, q, e, ArrowWalk.nil (Q := N.graph.AdjHom) j,
            by simp [Quiver.Path.comp_nil], hcut, hjne, by simp⟩
        · push Not at hcut
          obtain ⟨a, b, P₁, e', P₂, hqeq, hcut', hbne, hP₂clean⟩ := ih hqpath hcut.1
          refine ⟨a, b, P₁, e', P₂.cons e, ?_, hcut', hbne, ?_⟩
          · rw [hqeq]; simp [Quiver.Path.comp_cons]
          · intro x hx
            simp only [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact hP₂clean x hx
            · exact ⟨hcut.1, hjne, hcut.2⟩
  obtain ⟨a, b, P₁, e, P₂, hQeq, hcut, hbne, hP₂clean⟩ := hsplit Q hQpath hst.symm
  have hcov : N.cap a b * N.loss a b ≤ st.artCap b := by
    rcases hcut with rfl | hrem
    · exact hinv.source_covered b e.down hbne
    · exact hinv.removed_covered (a, b) hrem
  have hflow_le : N.walkFlow Q ≤ ((st.artCap b * N.walkReliability P₂ : ℝ≥0) : ℝ≥0∞) := by
    calc
      N.walkFlow Q ≤ ((N.cap a b * N.loss a b * N.walkReliability P₂ : ℝ≥0) : ℝ≥0∞) :=
        N.walkFlow_le_of_decomp P₁ e P₂ hQeq
      _ ≤ ((st.artCap b * N.walkReliability P₂ : ℝ≥0) : ℝ≥0∞) := by gcongr
  have hart_pos : 0 < st.artCap b := by
    by_contra h0
    have hb0 : st.artCap b = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt h0)
    rw [hb0, zero_mul, ENNReal.coe_zero] at hflow_le
    exact not_lt_of_ge hflow_le hQpos
  let e_art : st.auxGraph.AdjHom N.source b := ⟨Or.inl ⟨rfl, hbne, hart_pos⟩⟩
  let q_aux : ArrowWalk st.auxGraph.AdjHom b N.sink := st.embedSuffix P₂ hP₂clean
  let Q_aux : ArrowWalk st.auxGraph.AdjHom N.source N.sink :=
    ((ArrowWalk.nil (Q := st.auxGraph.AdjHom) N.source).cons e_art).comp q_aux
  refine ⟨Q_aux, ?_⟩
  have hprod : st.auxWalkProd Q_aux = st.artCap b * N.walkReliability P₂ := by
    have hcomp_prod : ∀ {u w z : V} (r₁ : ArrowWalk st.auxGraph.AdjHom u w)
        (r₂ : ArrowWalk st.auxGraph.AdjHom w z),
        st.auxWalkProd (r₁.comp r₂) = st.auxWalkProd r₁ * st.auxWalkProd r₂ := by
      intro u w z r₁ r₂
      induction r₂ with
      | nil => simp
      | cons r₂ e' ih =>
          simp only [Quiver.Path.comp_cons, Alg1State.auxWalkProd_cons, ih, mul_assoc]
    rw [hcomp_prod, st.auxWalkProd_embedSuffix P₂ hP₂clean]
    simp [Alg1State.auxWalkProd_cons, Alg1State.auxWalkProd_nil]
  rwa [hprod]

/-- First-arc decomposition of a nonempty auxiliary `s`-`t` walk (`s ≠ t`). -/
private structure Alg1Decomp (st : Alg1State N)
    (P : ArrowWalk st.auxGraph.AdjHom N.source N.sink) where
  v₁ : V
  e₁ : st.auxGraph.AdjHom N.source v₁
  q_aux : ArrowWalk st.auxGraph.AdjHom v₁ N.sink
  hPeq : P = ((ArrowWalk.nil (Q := st.auxGraph.AdjHom) N.source).cons e₁).comp q_aux

private noncomputable def alg1Decomp (hst : N.source ≠ N.sink) (st : Alg1State N)
    (P : ArrowWalk st.auxGraph.AdjHom N.source N.sink) : Alg1Decomp N st P := by
  let _ : Quiver V := ⟨st.auxGraph.AdjHom⟩
  have hhex : ∃ (v₁ : V) (e₁ : st.auxGraph.AdjHom N.source v₁)
      (q_aux : ArrowWalk st.auxGraph.AdjHom v₁ N.sink),
      P = ((ArrowWalk.nil (Q := st.auxGraph.AdjHom) N.source).cons e₁).comp q_aux := by
    cases hlen : P.length with
    | zero => exact (hst (Quiver.Path.eq_of_length_zero P hlen)).elim
    | succ k =>
        obtain ⟨v₁, e₁, q_aux, _, hPeq⟩ := Quiver.Path.eq_toPath_comp_of_length_eq_succ P hlen
        exact ⟨v₁, e₁, q_aux, hPeq⟩
  let v₁ := Classical.choose hhex
  let e₁ := Classical.choose (Classical.choose_spec hhex)
  let q_aux := Classical.choose (Classical.choose_spec (Classical.choose_spec hhex))
  have hPeq := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hhex))
  exact ⟨v₁, e₁, q_aux, hPeq⟩

/-- Last-saturated-arc decomposition of a strictly bottlenecked suffix `q`. -/
private structure Alg1LastSat {u v : V} (x₀ : ℝ≥0) (q : ArrowWalk N.graph.AdjHom u v) where
  a : V
  b : V
  q₁ : ArrowWalk N.graph.AdjHom u a
  e : N.graph.AdjHom a b
  q₂ : ArrowWalk N.graph.AdjHom b v
  hqeq : q = q₁.comp (((ArrowWalk.nil (Q := N.graph.AdjHom) a).cons e).comp q₂)
  hpre : (N.cap a b : ℝ≥0∞) ≤ N.walkFlowFrom (x₀ : ℝ≥0∞) q₁

private noncomputable def alg1LastSat {u v : V} (x₀ : ℝ≥0) (q : ArrowWalk N.graph.AdjHom u v)
    (hlt : N.walkFlowFrom (x₀ : ℝ≥0∞) q < ((x₀ * N.walkReliability q : ℝ≥0) : ℝ≥0∞)) :
    Alg1LastSat N x₀ q := by
  have hlast := N.exists_last_saturated_in_suffix x₀ q hlt
  let a := Classical.choose hlast
  let b := Classical.choose (Classical.choose_spec hlast)
  let q₁ := Classical.choose (Classical.choose_spec (Classical.choose_spec hlast))
  let e := Classical.choose
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hlast)))
  let q₂ := Classical.choose (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec hlast))))
  have hspec := Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hlast))))
  exact ⟨a, b, q₁, e, q₂, hspec.1, hspec.2⟩

/-- One iteration of repaired Algorithm 1 (Section 3, lines 94–103): invokes `oracle` on `st`,
returning `Sum.inl res` upon termination (an optimal simple `s`-`t` path or `none` if flow is `0`)
or `Sum.inr st'` with the last saturated non-source arc removed and `(s, b)` updated via `max`. -/
noncomputable def alg1Step (hst : N.source ≠ N.sink) (oracle : ShortestPathOracle N)
    (st : Alg1State N) :
    Option (ArrowWalk N.graph.AdjHom N.source N.sink) ⊕ Alg1State N := by
  classical
  exact match oracle.solve st with
  | none => Sum.inl none
  | some P =>
      let d := N.alg1Decomp hst st P
      have hv₁ : d.v₁ ≠ N.source := fun h ↦ st.not_auxGraph_adj_source N.source (h ▸ d.e₁.down)
      let lifted := st.liftSuffix hv₁ d.q_aux
      let q : ArrowWalk N.graph.AdjHom d.v₁ N.sink := lifted.1
      let x₀ : ℝ≥0 := st.artCap d.v₁
      if hsat :
          ((x₀ * N.walkReliability q : ℝ≥0) : ℝ≥0∞) ≤ N.walkFlowFrom (x₀ : ℝ≥0∞) q then
        match st.artPath d.v₁ with
        | none => Sum.inl none
        | some W₁ =>
            let W := W₁.comp q
            Sum.inl (some (Classical.choose (N.exists_isPath_walkFlow_ge W)))
      else
        let s := N.alg1LastSat x₀ q (lt_of_not_ge hsat)
        let newCap : ℝ≥0 := N.cap s.a s.b * N.loss s.a s.b
        let newPath : Option (ArrowWalk N.graph.AdjHom N.source s.b) :=
          match st.artPath d.v₁ with
          | none => none
          | some W₁ => some (W₁.comp (s.q₁.cons s.e))
        Sum.inr
          { removed := insert (s.a, s.b) st.removed
            artCap := fun j ↦ if j = s.b ∧ st.artCap s.b < newCap then newCap else st.artCap j
            artPath := fun j ↦
              if hj : j = s.b ∧ st.artCap s.b < newCap then hj.1 ▸ newPath else st.artPath j }

/-- Repaired Algorithm 1 loop (Section 3, lines 85–104): iterates `alg1Step` while counting
shortest-path oracle invocations. -/
noncomputable def alg1Loop (hst : N.source ≠ N.sink) (oracle : ShortestPathOracle N) :
    ℕ → Alg1State N → ℕ → Option (ArrowWalk N.graph.AdjHom N.source N.sink) × ℕ
  | 0, _, calls => (none, calls)
  | fuel + 1, st, calls =>
      match N.alg1Step hst oracle st with
      | Sum.inl res => (res, calls + 1)
      | Sum.inr st' => alg1Loop hst oracle fuel st' (calls + 1)

/-- Run repaired Algorithm 1 with budget `|nonSourceArcs| + 1` shortest-path calls. -/
noncomputable def runAlg1 (hst : N.source ≠ N.sink) (oracle : ShortestPathOracle N) :
    Option (ArrowWalk N.graph.AdjHom N.source N.sink) × ℕ :=
  N.alg1Loop hst oracle (N.nonSourceArcs.card + 1) (Alg1State.init N) 0

/-- Specification of one `alg1Step` from a state satisfying `Alg1Inv`. -/
private lemma alg1Step_spec (hst : N.source ≠ N.sink) (oracle : ShortestPathOracle N)
    {st : Alg1State N} (hinv : N.Alg1Inv st) :
    (∀ P, N.alg1Step hst oracle st = Sum.inl (some P) →
      P.IsPath ∧ N.walkFlow P = N.optFlow N.sink) ∧
    (N.alg1Step hst oracle st = Sum.inl none → N.optFlow N.sink = 0) ∧
    (∀ st', N.alg1Step hst oracle st = Sum.inr st' →
      N.Alg1Inv st' ∧ st'.removed.card = st.removed.card + 1) := by
  classical
  cases hres : oracle.solve st with
  | none =>
      have hstep : N.alg1Step hst oracle st = Sum.inl none := by
        unfold alg1Step; simp [hres]
      rw [hstep]
      refine ⟨fun _ h ↦ by simp at h, fun _ ↦ ?_, fun _ h ↦ by simp at h⟩
      by_contra hne0
      have hpos : 0 < N.optFlow N.sink := pos_iff_ne_zero.mpr hne0
      have hreach : Nonempty (ArrowWalk N.graph.AdjHom N.source N.sink) := by
        by_contra hno
        exact hne0 (N.optFlow_eq_zero_of_isEmpty (not_nonempty_iff.mp hno))
      obtain ⟨Q, hQpath, hQopt⟩ := N.exists_isPath_walkFlow_eq_optFlow hreach
      obtain ⟨Q_aux, _⟩ := N.exists_auxWalk_ge_of_isPath hinv hst Q hQpath (hQopt.symm ▸ hpos)
      exact (oracle.none_spec st hinv.artCap_le_bound hres).false Q_aux
  | some P =>
      set d := N.alg1Decomp hst st P
      have hv₁ : d.v₁ ≠ N.source := fun h ↦ st.not_auxGraph_adj_source N.source (h ▸ d.e₁.down)
      have hart_pos : 0 < st.artCap d.v₁ := by
        rcases d.e₁.down with ⟨_, _, hpos⟩ | ⟨hns, _, _, _⟩
        · exact hpos
        · exact (hns rfl).elim
      set lifted := st.liftSuffix hv₁ d.q_aux
      set q : ArrowWalk N.graph.AdjHom d.v₁ N.sink := lifted.1
      set x₀ : ℝ≥0 := st.artCap d.v₁
      have hPprod : st.auxWalkProd P = x₀ * N.walkReliability q := by
        have hcomp_prod : ∀ {u w z : V} (r₁ : ArrowWalk st.auxGraph.AdjHom u w)
            (r₂ : ArrowWalk st.auxGraph.AdjHom w z),
            st.auxWalkProd (r₁.comp r₂) = st.auxWalkProd r₁ * st.auxWalkProd r₂ := by
          intro u w z r₁ r₂
          induction r₂ with
          | nil => simp
          | cons r₂ e' ih =>
              simp only [Quiver.Path.comp_cons, Alg1State.auxWalkProd_cons, ih, mul_assoc]
        calc
          st.auxWalkProd P
              = st.auxWalkProd (((ArrowWalk.nil (Q := st.auxGraph.AdjHom) N.source).cons
                  d.e₁).comp d.q_aux) := congrArg st.auxWalkProd d.hPeq
          _ = st.auxWalkProd ((ArrowWalk.nil (Q := st.auxGraph.AdjHom) N.source).cons d.e₁) *
                st.auxWalkProd d.q_aux := hcomp_prod _ _
          _ = x₀ * N.walkReliability q := by
              rw [← lifted.2.2]
              simp [Alg1State.auxWalkProd_cons, Alg1State.auxWalkProd_nil, x₀, q]
      have hopt_le_P : N.optFlow N.sink ≤ ((x₀ * N.walkReliability q : ℝ≥0) : ℝ≥0∞) := by
        by_cases h0 : N.optFlow N.sink = 0
        · rw [h0]; exact bot_le
        · have hpos : 0 < N.optFlow N.sink := pos_iff_ne_zero.mpr h0
          have hreach : Nonempty (ArrowWalk N.graph.AdjHom N.source N.sink) := by
            by_contra hno
            exact h0 (N.optFlow_eq_zero_of_isEmpty (not_nonempty_iff.mp hno))
          obtain ⟨Q, hQpath, hQopt⟩ := N.exists_isPath_walkFlow_eq_optFlow hreach
          obtain ⟨Q_aux, hQaux⟩ :=
            N.exists_auxWalk_ge_of_isPath hinv hst Q hQpath (hQopt.symm ▸ hpos)
          have hsp := oracle.some_spec st hinv.artCap_le_bound P hres Q_aux
          have hprod_le : st.auxWalkProd Q_aux ≤ st.auxWalkProd P :=
            (st.auxWalkShiftedLen_le_iff hst.symm P Q_aux).mp hsp
          rw [← hQopt]
          calc
            N.walkFlow Q ≤ (st.auxWalkProd Q_aux : ℝ≥0∞) := hQaux
            _ ≤ (st.auxWalkProd P : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hprod_le
            _ = ((x₀ * N.walkReliability q : ℝ≥0) : ℝ≥0∞) := by rw [hPprod]
      obtain ⟨W₁, hW₁eq, hW₁flow⟩ := hinv.artPath_spec d.v₁ hart_pos
      by_cases hsat :
          ((x₀ * N.walkReliability q : ℝ≥0) : ℝ≥0∞) ≤ N.walkFlowFrom (x₀ : ℝ≥0∞) q
      · have hstep : N.alg1Step hst oracle st =
            Sum.inl (some (Classical.choose (N.exists_isPath_walkFlow_ge (W₁.comp q)))) := by
          unfold alg1Step
          simp only [hres, d, lifted, q, x₀, hsat, ↓reduceDIte, hW₁eq]
        rw [hstep]
        refine ⟨?_, fun h ↦ by simp at h, fun _ h ↦ by simp at h⟩
        intro Pstar hPstar
        injection hPstar with hPopt
        injection hPopt with hPeq'
        subst hPeq'
        have hspec := Classical.choose_spec (N.exists_isPath_walkFlow_ge (W₁.comp q))
        refine ⟨hspec.1, le_antisymm (N.walkFlow_le_optFlow _) ?_⟩
        have hWflow : N.walkFlowFrom (x₀ : ℝ≥0∞) q ≤ N.walkFlow (W₁.comp q) := by
          rw [N.walkFlow_comp, N.walkFlowFrom_eq_min]
          exact min_le_min_right _ (mul_le_mul_right hW₁flow _)
        exact le_trans hopt_le_P (le_trans hsat (le_trans hWflow hspec.2.1))
      · set s := N.alg1LastSat x₀ q (lt_of_not_ge hsat)
        set newCap : ℝ≥0 := N.cap s.a s.b * N.loss s.a s.b
        have hstep : N.alg1Step hst oracle st =
            Sum.inr
              { removed := insert (s.a, s.b) st.removed
                artCap := fun j ↦
                  if j = s.b ∧ st.artCap s.b < newCap then newCap else st.artCap j
                artPath := fun j ↦
                  if hj : j = s.b ∧ st.artCap s.b < newCap then
                    hj.1 ▸ some (W₁.comp (s.q₁.cons s.e))
                  else st.artPath j } := by
          unfold alg1Step
          simp only [hres, d, lifted, q, x₀, hsat, ↓reduceDIte, hW₁eq, s, newCap]
        rw [hstep]
        refine ⟨fun _ h ↦ by simp at h, fun h ↦ by simp at h, ?_⟩
        intro st' hst'
        injection hst' with hst'_eq
        subst hst'_eq
        have hab_mem_q : (⟨s.a, s.b, s.e⟩ : Σ x y, N.graph.AdjHom x y) ∈ q.arrows := by
          rw [congrArg ArrowWalk.arrows s.hqeq]
          simp [ArrowWalk.arrows_comp, ArrowWalk.arrows_cons]
        have hab_clean := lifted.2.1 ⟨s.a, s.b, s.e⟩ hab_mem_q
        have hab_not_rem : (s.a, s.b) ∉ st.removed := hab_clean.2.2
        have hab_ns : (s.a, s.b) ∈ N.nonSourceArcs := by
          simp only [nonSourceArcs, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨s.e.down, hab_clean.1, hab_clean.2.1⟩
        have hWnew_flow : (newCap : ℝ≥0∞) ≤ N.walkFlow (W₁.comp (s.q₁.cons s.e)) := by
          have h1 : (N.cap s.a s.b : ℝ≥0∞) ≤ N.walkFlow (W₁.comp s.q₁) := by
            calc
              (N.cap s.a s.b : ℝ≥0∞) ≤ N.walkFlowFrom (x₀ : ℝ≥0∞) s.q₁ := s.hpre
              _ ≤ N.walkFlow (W₁.comp s.q₁) := by
                  rw [N.walkFlow_comp, N.walkFlowFrom_eq_min]
                  exact min_le_min_right _ (mul_le_mul_right hW₁flow _)
          have hcomp : W₁.comp (s.q₁.cons s.e) = (W₁.comp s.q₁).cons s.e := by
            let _ : Quiver V := ⟨N.graph.AdjHom⟩
            exact Quiver.Path.comp_cons W₁ s.q₁ s.e
          rw [hcomp, N.walkFlow_cons, min_eq_left h1]
          simp only [newCap, ENNReal.coe_mul, mul_comm]
          exact le_rfl
        refine ⟨?_, Finset.card_insert_of_notMem hab_not_rem⟩
        refine
          { removed_sub := Finset.insert_subset hab_ns hinv.removed_sub
            artCap_le_bound := fun j ↦ by
              dsimp only
              split_ifs with h
              · exact N.cap_mul_loss_le_capBound s.e.down
              · exact hinv.artCap_le_bound j
            artPath_spec := fun j hpos ↦ by
              dsimp only at hpos ⊢
              by_cases h : j = s.b ∧ st.artCap s.b < newCap
              · rcases h with ⟨rfl, hlt'⟩
                simp only [hlt', and_self, ↓reduceIte, ↓reduceDIte]
                exact ⟨W₁.comp (s.q₁.cons s.e), rfl, hWnew_flow⟩
              · simp only [h, ↓reduceIte, ↓reduceDIte] at hpos ⊢
                exact hinv.artPath_spec j hpos
            source_covered := fun j hadj hj ↦ by
              dsimp only
              split_ifs with h
              · exact le_trans (hinv.source_covered j hadj hj) (h.1 ▸ h.2.le)
              · exact hinv.source_covered j hadj hj
            removed_covered := fun p hp ↦ by
              dsimp only at hp ⊢
              rcases Finset.mem_insert.mp hp with rfl | hp'
              · split_ifs with h
                · exact le_rfl
                · by_contra hgt
                  exact h ⟨rfl, lt_of_not_ge hgt⟩
              · split_ifs with h
                · exact le_trans (hinv.removed_covered p hp') (h.1 ▸ h.2.le)
                · exact hinv.removed_covered p hp'
            aux_arc_bound := by
              let stNext : Alg1State N :=
                { removed := insert (s.a, s.b) st.removed
                  artCap := fun j ↦ if j = s.b ∧ st.artCap s.b < newCap then newCap else st.artCap j
                  artPath := fun j ↦
                    if hj : j = s.b ∧ st.artCap s.b < newCap then
                      hj.1 ▸ some (W₁.comp (s.q₁.cons s.e))
                    else st.artPath j }
              let E : Finset (V × V) :=
                Finset.univ.filter (fun p : V × V ↦ st.auxGraph.Adj p.1 p.2)
              let E' : Finset (V × V) :=
                Finset.univ.filter (fun p : V × V ↦ stNext.auxGraph.Adj p.1 p.2)
              have hab_in_E : (s.a, s.b) ∈ E := by
                rw [Finset.mem_filter]
                exact ⟨Finset.mem_univ _, Or.inr ⟨hab_clean.1, hab_clean.2.1, s.e.down,
                  hab_not_rem⟩⟩
              have hsub : E' ⊆ insert (N.source, s.b) (E.erase (s.a, s.b)) := by
                intro ⟨i, j⟩ hmem
                rw [Finset.mem_filter] at hmem
                rcases hmem.2 with ⟨rfl, hj, hpos⟩ | ⟨hi, hj, hadj, hnotrem⟩
                · by_cases hjb : j = s.b
                  · subst hjb; exact Finset.mem_insert_self _ _
                  · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, ?_⟩)
                    · intro heq
                      exact hab_clean.1 (Prod.mk.inj heq).1.symm
                    · rw [Finset.mem_filter]
                      refine ⟨Finset.mem_univ _, Or.inl ⟨rfl, hj, ?_⟩⟩
                      simpa [stNext, hjb] using hpos
                · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, ?_⟩)
                  · intro heq
                    exact hnotrem (heq ▸ Finset.mem_insert_self _ _)
                  · rw [Finset.mem_filter]
                    exact ⟨Finset.mem_univ _, Or.inr ⟨hi, hj, hadj,
                      fun hrem ↦ hnotrem (Finset.mem_insert_of_mem hrem)⟩⟩
              have hcard_le : E'.card ≤ E.card := by
                calc
                  E'.card ≤ (insert (N.source, s.b) (E.erase (s.a, s.b))).card :=
                    Finset.card_le_card hsub
                  _ ≤ (E.erase (s.a, s.b)).card + 1 := Finset.card_insert_le _ _
                  _ = E.card := Finset.card_erase_add_one hab_in_E
              exact le_trans hcard_le hinv.aux_arc_bound }

/-- Helper: invariant and exact correctness proof for `alg1Loop` whenever
`N.nonSourceArcs.card - st.removed.card < fuel`. -/
private lemma alg1Loop_spec (hst : N.source ≠ N.sink) (oracle : ShortestPathOracle N) :
    ∀ (fuel : ℕ) (st : Alg1State N) (calls : ℕ),
      N.Alg1Inv st →
      N.nonSourceArcs.card - st.removed.card < fuel →
      let res := N.alg1Loop hst oracle fuel st calls
      res.2 ≤ calls + (N.nonSourceArcs.card - st.removed.card) + 1 ∧
      (∀ P, res.1 = some P → P.IsPath ∧ N.walkFlow P = N.optFlow N.sink) ∧
      (res.1 = none → N.optFlow N.sink = 0)
  | 0, _, _, _, hfuel => False.elim (Nat.not_lt_zero _ hfuel)
  | fuel + 1, st, calls, hinv, hfuel => by
      obtain ⟨hsome, hnone, hcont⟩ := N.alg1Step_spec hst oracle hinv
      simp only [alg1Loop]
      cases hstep : N.alg1Step hst oracle st with
      | inl res =>
          dsimp only
          refine ⟨by omega, ?_, ?_⟩
          · intro P hP
            exact hsome P (hP ▸ hstep)
          · intro hn
            exact hnone (hn ▸ hstep)
      | inr st' =>
          dsimp only
          obtain ⟨hinv', hcard⟩ := hcont st' hstep
          have hcard_le : st'.removed.card ≤ N.nonSourceArcs.card :=
            Finset.card_le_card hinv'.removed_sub
          have hfuel' : N.nonSourceArcs.card - st'.removed.card < fuel := by omega
          obtain ⟨hcalls, hs, hn⟩ := alg1Loop_spec hst oracle fuel st' (calls + 1) hinv' hfuel'
          exact ⟨by omega, hs, hn⟩

/-- **Correctness of repaired Algorithm 1 (Section 3, lines 81–104)**: for any shortest-path
oracle `oracle` and `s ≠ t`:
1. Whenever `runAlg1` outputs `some P`, `P` is a simple `s`-`t` path achieving `N.optFlow N.sink`.
2. Whenever `runAlg1` outputs `none`, `N.optFlow N.sink = 0`.
3. In particular, whenever `0 < N.optFlow N.sink`, `runAlg1` outputs an optimal simple `s`-`t`
   path. -/
theorem alg1_correct (hst : N.source ≠ N.sink) (oracle : ShortestPathOracle N) :
    (∀ P, (N.runAlg1 hst oracle).1 = some P → P.IsPath ∧ N.walkFlow P = N.optFlow N.sink) ∧
    ((N.runAlg1 hst oracle).1 = none → N.optFlow N.sink = 0) ∧
    (0 < N.optFlow N.sink →
      ∃ P, (N.runAlg1 hst oracle).1 = some P ∧ P.IsPath ∧ N.walkFlow P = N.optFlow N.sink) := by
  have hspec := N.alg1Loop_spec hst oracle (N.nonSourceArcs.card + 1) (Alg1State.init N) 0
    N.alg1Inv_init (by simp [Alg1State.init])
  refine ⟨hspec.2.1, hspec.2.2, ?_⟩
  intro hpos
  cases hres : (N.runAlg1 hst oracle).1 with
  | none =>
      exfalso
      exact ne_of_gt hpos (hspec.2.2 hres)
  | some P =>
      exact ⟨P, rfl, hspec.2.1 P hres⟩

/-- **Theorem 1 (exact iteration bound, Section 3, line 83)**: Algorithm 1 invokes the
shortest-path subroutine at most `|nonSourceArcs| + 1 ≤ m + 1` times. -/
theorem alg1_spCalls_le (hst : N.source ≠ N.sink) (oracle : ShortestPathOracle N) :
    (N.runAlg1 hst oracle).2 ≤ N.nonSourceArcs.card + 1 ∧
    (N.runAlg1 hst oracle).2 ≤ N.arcCount + 1 := by
  have hspec := N.alg1Loop_spec hst oracle (N.nonSourceArcs.card + 1) (Alg1State.init N) 0
    N.alg1Inv_init (by simp [Alg1State.init])
  have h1 : (N.runAlg1 hst oracle).2 ≤ N.nonSourceArcs.card + 1 := by
    simpa [runAlg1, Alg1State.init] using hspec.1
  exact ⟨h1, le_trans h1 (Nat.add_le_add_right N.card_nonSourceArcs_le_arcCount 1)⟩

/-- **Theorem 1 (cost bound)**: for any shortest-path complexity `S(n, m)` and any network with
at least one arc (`1 ≤ m`), the total shortest-path work of Algorithm 1 is at most
`2 * m * S(n, m)`. -/
theorem theorem1_cost_le (hst : N.source ≠ N.sink) (oracle : ShortestPathOracle N)
    (S : ℕ → ℕ → ℕ) (hm : 1 ≤ N.arcCount) :
    (N.runAlg1 hst oracle).2 * S (Fintype.card V) N.arcCount ≤
      2 * N.arcCount * S (Fintype.card V) N.arcCount := by
  have hle : (N.runAlg1 hst oracle).2 ≤ 2 * N.arcCount := by
    have h := (N.alg1_spCalls_le hst oracle).2
    omega
  exact Nat.mul_le_mul_right _ hle

/-- **Theorem 1 (asymptotic `O(m S(n, m))` statement, Section 3, line 83)**: for any cost function
`T(n, m) ≤ (m + 1) * S(n, m)` over instances with `1 ≤ m`, `T = O(m * S(n, m))`. -/
theorem theorem1_isBigO {ι : Type*} {l : Filter ι}
    (n m : ι → ℕ) (S : ℕ → ℕ → ℕ) (T : ι → ℕ)
    (hm : ∀ᶠ x in l, 1 ≤ m x)
    (hT : ∀ᶠ x in l, T x ≤ (m x + 1) * S (n x) (m x)) :
    (fun x ↦ (T x : ℝ)) =O[l] (fun x ↦ (m x : ℝ) * (S (n x) (m x) : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, ?_⟩
  filter_upwards [hm, hT] with x hmx hTx
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  have h2 : T x ≤ 2 * (m x * S (n x) (m x)) := by
    calc
      T x ≤ (m x + 1) * S (n x) (m x) := hTx
      _ ≤ (2 * m x) * S (n x) (m x) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * (m x * S (n x) (m x)) := by ring
  exact_mod_cast h2

end FiniteAlg1

end GMCPNetwork

/-! ### Counterexample to simple-graph overwriting of `(s, j_P)` in Algorithm 1 -/

/-- 4-vertex network (`0 = s`, `1 = a`, `2 = b`, `3 = t`) with arcs `(0, 1)` (cap 100),
`(1, 2)` (cap 1), `(0, 2)` (cap 10), `(2, 3)` (cap 10), all with loss factor `1`. -/
def overwriteCounterexampleNet : GMCPNetwork (Fin 4) where
  graph :=
    { Adj := fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 3) }
  cap := fun i j ↦
    if i = 0 ∧ j = 1 then 100
    else if i = 1 ∧ j = 2 then 1
    else if i = 0 ∧ j = 2 then 10
    else if i = 2 ∧ j = 3 then 10
    else 0
  loss _ _ := 1
  loss_pos _ := zero_lt_one
  loss_le_one _ := le_rfl
  source := 0
  sink := 3

/-- **Counterexample to simple-graph overwriting in Algorithm 1 (Section 3, lines 102–103,
`arXiv:2312.05881`)**: in `overwriteCounterexampleNet`, the optimal GMCP flow is `10` (via
`0 → 2 → 3`). In Iteration 1, the path `P₁ = 0 → 1 → 2 → 3` strictly beats `P₂ = 0 → 2 → 3`
under the initial log-lengths (`-log 100 < -log 10`), and its last saturated arc is `(1, 2)` with
`u_{12} p_{12} = 1`. Removing `(1, 2)` and unconditionally overwriting `artCap 2` with `1`
(instead of retaining parallel arcs or taking `max`) reduces the maximum auxiliary value to
`1 < 10 = N.optFlow N.sink`. -/
theorem counterexample_alg1_overwrite_suboptimal :
    let N := overwriteCounterexampleNet
    let st₀ := GMCPNetwork.Alg1State.init N
    N.optFlow N.sink = 10 ∧
    (∃ (P₁ P₂ : ArrowWalk st₀.auxGraph.AdjHom N.source N.sink),
      st₀.auxWalkLogLen P₁ < st₀.auxWalkLogLen P₂ ∧
      st₀.auxWalkProd P₁ = 100 ∧
      st₀.auxWalkProd P₂ = 10) ∧
    (let st_bad : GMCPNetwork.Alg1State N :=
      { removed := {(1, 2)}
        artCap := fun j ↦ if j = 2 then 1 else st₀.artCap j
        artPath := st₀.artPath }
      ∀ Q : ArrowWalk st_bad.auxGraph.AdjHom N.source N.sink,
        (st_bad.auxWalkProd Q : ℝ≥0∞) ≤ 1 ∧ (st_bad.auxWalkProd Q : ℝ≥0∞) < N.optFlow N.sink) := by
  intro N st₀
  have h12 : N.graph.Adj 1 2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h02 : N.graph.Adj 0 2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h23 : N.graph.Adj 2 3 := Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  -- 1. Prove `N.optFlow 3 = 10`.
  have hopt : N.optFlow N.sink = 10 := by
    let q023 : ArrowWalk N.graph.AdjHom N.source N.sink :=
      ((ArrowWalk.nil (Q := N.graph.AdjHom) (0 : Fin 4)).cons ⟨h02⟩).cons ⟨h23⟩
    have hq023 : N.walkFlow q023 = 10 := by
      simp [q023, N, overwriteCounterexampleNet]
    let d : Fin 4 → ℝ≥0∞ := fun v ↦
      match v with
      | ⟨0, _⟩ => ⊤
      | ⟨1, _⟩ => 100
      | ⟨2, _⟩ => 10
      | ⟨3, _⟩ => 10
    have hcond : N.SatisfiesOptCond d := N.satisfiesOptCond_iff.mpr fun {i j} hij ↦ by
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        · simp only [d, N, overwriteCounterexampleNet, ENNReal.coe_one, one_mul]
          norm_num
    exact le_antisymm (N.optFlow_le_of_satisfiesOptCond rfl hcond N.sink)
      (hq023 ▸ N.walkFlow_le_optFlow q023)
  refine ⟨hopt, ?_, ?_⟩
  · -- 2. Exhibit `P₁ = 0 → 1 → 2 → 3` (prod 100) and `P₂ = 0 → 2 → 3` (prod 10) in `st₀.auxGraph`.
    have ha01 : st₀.auxGraph.Adj 0 1 := by
      left
      refine ⟨rfl, by decide, ?_⟩
      simp [st₀, GMCPNetwork.Alg1State.init, N, overwriteCounterexampleNet]
    have ha12 : st₀.auxGraph.Adj 1 2 :=
      Or.inr ⟨by decide, by decide, h12, by simp [st₀, GMCPNetwork.Alg1State.init]⟩
    have ha02 : st₀.auxGraph.Adj 0 2 := by
      left
      refine ⟨rfl, by decide, ?_⟩
      simp [st₀, GMCPNetwork.Alg1State.init, N, overwriteCounterexampleNet]
    have ha23 : st₀.auxGraph.Adj 2 3 :=
      Or.inr ⟨by decide, by decide, h23, by simp [st₀, GMCPNetwork.Alg1State.init]⟩
    let P₁ : ArrowWalk st₀.auxGraph.AdjHom N.source N.sink :=
      (((ArrowWalk.nil (Q := st₀.auxGraph.AdjHom) (0 : Fin 4)).cons ⟨ha01⟩).cons ⟨ha12⟩).cons
        ⟨ha23⟩
    let P₂ : ArrowWalk st₀.auxGraph.AdjHom N.source N.sink :=
      ((ArrowWalk.nil (Q := st₀.auxGraph.AdjHom) (0 : Fin 4)).cons ⟨ha02⟩).cons ⟨ha23⟩
    have hprod1 : st₀.auxWalkProd P₁ = 100 := by
      simp [P₁, st₀, GMCPNetwork.Alg1State.init, N, overwriteCounterexampleNet]
    have hprod2 : st₀.auxWalkProd P₂ = 10 := by
      simp [P₂, st₀, GMCPNetwork.Alg1State.init, N, overwriteCounterexampleNet]
    refine ⟨P₁, P₂, ?_, hprod1, hprod2⟩
    rw [st₀.auxWalkLogLen_eq_neg_log_prod P₁, st₀.auxWalkLogLen_eq_neg_log_prod P₂,
      hprod1, hprod2]
    have hlt : Real.log (10 : ℝ) < Real.log (100 : ℝ) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    simp only [NNReal.coe_ofNat]
    linarith
  · -- 3. After removing `(1, 2)` and overwriting `artCap 2 := 1`, every `0`-`3` walk has prod ≤ 1.
    intro st_bad Q
    have hQle : st_bad.auxWalkProd Q ≤ 1 := by
      cases Q with
      | cons Q₁ e₁ =>
          rename_i i
          have hi2 : i = 2 := by
            rcases e₁.down with ⟨rfl, _, hpos⟩ | ⟨_, _, hadj, _⟩
            · simp [st_bad, st₀, GMCPNetwork.Alg1State.init, N, overwriteCounterexampleNet] at hpos
            · rcases hadj with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩
              · simp [N, overwriteCounterexampleNet] at h
              · simp [N, overwriteCounterexampleNet] at h
              · simp [N, overwriteCounterexampleNet] at h
              · rfl
          subst hi2
          cases Q₁ with
          | cons Q₂ e₂ =>
              rename_i j
              have hj0 : j = 0 := by
                rcases e₂.down with ⟨rfl, _, _⟩ | ⟨_, _, hadj, hnotrem⟩
                · rfl
                · rcases hadj with ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, h⟩
                  · simp at h
                  · exact (hnotrem (by simp [st_bad])).elim
                  · rfl
                  · simp at h
              subst hj0
              cases Q₂ with
              | nil =>
                  have he₂' : st_bad.auxGraph.AdjHom N.source 2 := e₂
                  change st_bad.auxWalkProd
                    (((ArrowWalk.nil (Q := st_bad.auxGraph.AdjHom) N.source).cons he₂').cons e₁) ≤ 1
                  rw [GMCPNetwork.Alg1State.auxWalkProd_cons,
                    GMCPNetwork.Alg1State.auxWalkProd_cons,
                    GMCPNetwork.Alg1State.auxWalkProd_nil]
                  simp [st_bad, N, overwriteCounterexampleNet]
              | cons Q₃ e₃ =>
                  rename_i k
                  exact (st_bad.not_auxGraph_adj_source k e₃.down).elim
    have hle_enn : (st_bad.auxWalkProd Q : ℝ≥0∞) ≤ 1 := by exact_mod_cast hQle
    refine ⟨hle_enn, ?_⟩
    rw [hopt]
    exact lt_of_le_of_lt hle_enn (by norm_num)

end Papers.arxiv_2312_05881
