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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Combinatorics.Digraph.Basic
public import TauCeti.Combinatorics.Digraph.ArrowWalk

import Mathlib.Data.Fintype.List
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Maximum Capacity Path Networks and Core Path-Flow Theory

This module defines the directed network model `GMCPNetwork` with nonnegative arc capacities and
loss factors in `(0, 1]` from Sections 1–3 of Adrian Marius Deaconu, Javad Tayyebi, and
Mihai-Lucian Rîtan, *"Maximum capacity path problem with loss factors"* (`arXiv:2312.05881`),
built on Mathlib's `Digraph` and TauCeti's `ArrowWalk` / `Digraph.AdjHom` carriers.

## Main definitions

* `Papers.arxiv_2312_05881.GMCPNetwork`: directed network `(V, A, u, p, s, t)` with `u ≥ 0` and
  `p ∈ (0, 1]` on arcs.
* `Papers.arxiv_2312_05881.GMCPNetwork.walkFlowFrom` and `GMCPNetwork.walkFlow`: maximum flow
  delivered to the endpoint of a directed walk in `ℝ≥0∞`.
* `Papers.arxiv_2312_05881.GMCPNetwork.walkReliability`: product of loss factors along a walk
  (MRP objective).
* `Papers.arxiv_2312_05881.GMCPNetwork.walkMCPCap`: bottleneck capacity along a walk (MCP
  objective), bridged to `TauCeti.ArrowWalk.bottleneck`.
* `Papers.arxiv_2312_05881.GMCPNetwork.walkLogLength`: additive `-log p` length for the MRP-to-SP
  reduction.
* `Papers.arxiv_2312_05881.GMCPNetwork.optFlow`: supremum of `walkFlow` over all directed walks
  from `source` to a vertex `v`.

## Main results

* `GMCPNetwork.walkFlow_comp`: exact composition law for flow along concatenated walks.
* `GMCPNetwork.exists_last_saturated_arc`: every nonempty walk has a last saturated arc whose
  capacity times trailing loss-factor product equals `walkFlow`, together with the arc-replacement
  invariance underlying Section 3 (Algorithm 1).
* `GMCPNetwork.exists_isPath_walkFlow_ge`: loop erasure preserves or increases `walkFlow` when
  loss factors lie in `(0, 1]`, yielding `GMCPNetwork.optFlow_eq_iSup_isPath` and attainment by a
  simple path on finite networks (`GMCPNetwork.exists_isPath_walkFlow_eq_optFlow`).
* `GMCPNetwork.optFlow_eq_mcp_of_loss_eq_one` and `GMCPNetwork.optFlow_eq_mrp_of_cap_const`:
  exact reductions of GMCP to MCP (when `p = 1`) and MRP (when capacities are uniform), plus the
  logarithmic shortest-path equivalence for MRP (`walkLogLength_le_iff_walkReliability`).
-/

public section

open TauCeti
open scoped NNReal ENNReal

namespace Papers.arxiv_2312_05881

/-- A directed network `G = (V, A, u, p)` with distinguished source `s` and sink `t`,
nonnegative arc capacities `u : V → V → ℝ≥0`, and arc loss factors `p ∈ (0, 1]` on arcs of
`graph` (Section 3 of `arXiv:2312.05881`). -/
@[ext]
structure GMCPNetwork (V : Type*) where
  /-- Underlying directed graph `G = (V, A)`. -/
  graph : Digraph V
  /-- Arc capacity function `u_{ij} ≥ 0`. -/
  cap : V → V → ℝ≥0
  /-- Arc loss factor function `p_{ij} ∈ (0, 1]` on arcs. -/
  loss : V → V → ℝ≥0
  /-- Positivity of loss factors on arcs: `0 < p_{ij}`. -/
  loss_pos : ∀ {i j : V}, graph.Adj i j → 0 < loss i j
  /-- Loss factors do not exceed `1` on arcs: `p_{ij} ≤ 1`. -/
  loss_le_one : ∀ {i j : V}, graph.Adj i j → loss i j ≤ 1
  /-- Distinguished source node `s`. -/
  source : V
  /-- Distinguished sink node `t`. -/
  sink : V

namespace GMCPNetwork

variable {V : Type*} (N : GMCPNetwork V)

/-- Capacities viewed as a `TauCeti.Assignment` on `N.graph.AdjHom`. -/
def capAssignment : TauCeti.Assignment N.graph.AdjHom ℝ≥0 :=
  fun {i j} _ ↦ N.cap i j

@[simp]
theorem capAssignment_apply {i j : V} (e : N.graph.AdjHom i j) :
    N.capAssignment e = N.cap i j := by
  rfl

/-- Loss factors viewed as a `TauCeti.Assignment` on `N.graph.AdjHom`. -/
def lossAssignment : TauCeti.Assignment N.graph.AdjHom ℝ≥0 :=
  fun {i j} _ ↦ N.loss i j

@[simp]
theorem lossAssignment_apply {i j : V} (e : N.graph.AdjHom i j) :
    N.lossAssignment e = N.loss i j := by
  rfl

/-! ### Path flow, reliability, bottleneck capacity, and log-length -/

/-- Maximum flow arriving at the endpoint of a directed walk `p` when `x` units of flow are
available at the start vertex of `p`. -/
noncomputable def walkFlowFrom (x : ℝ≥0∞) {u : V} : ∀ {v : V}, ArrowWalk N.graph.AdjHom u v → ℝ≥0∞
  | _, @Quiver.Path.nil _ .(_) .(u) => x
  | _, @Quiver.Path.cons _ .(_) .(u) i j p _ =>
      (N.loss i j : ℝ≥0∞) * min (N.cap i j : ℝ≥0∞) (walkFlowFrom x p)

@[simp]
theorem walkFlowFrom_nil (x : ℝ≥0∞) (u : V) :
    N.walkFlowFrom x (ArrowWalk.nil (Q := N.graph.AdjHom) u) = x := by
  rfl

@[simp]
theorem walkFlowFrom_cons (x : ℝ≥0∞) {u i j : V}
    (p : ArrowWalk N.graph.AdjHom u i) (e : N.graph.AdjHom i j) :
    N.walkFlowFrom x (p.cons e) =
      (N.loss i j : ℝ≥0∞) * min (N.cap i j : ℝ≥0∞) (N.walkFlowFrom x p) := by
  rfl

/-- Maximum flow arriving at the endpoint of a directed walk `p` with unlimited supply `⊤` at its
starting vertex. -/
noncomputable def walkFlow {u v : V} (p : ArrowWalk N.graph.AdjHom u v) : ℝ≥0∞ :=
  N.walkFlowFrom ⊤ p

@[simp]
theorem walkFlow_nil (u : V) :
    N.walkFlow (ArrowWalk.nil (Q := N.graph.AdjHom) u) = ⊤ := by
  rfl

@[simp]
theorem walkFlow_cons {u i j : V}
    (p : ArrowWalk N.graph.AdjHom u i) (e : N.graph.AdjHom i j) :
    N.walkFlow (p.cons e) =
      (N.loss i j : ℝ≥0∞) * min (N.cap i j : ℝ≥0∞) (N.walkFlow p) := by
  rfl

/-- Product of arc loss factors along a directed walk (the MRP objective in Section 1). -/
noncomputable def walkReliability {u : V} : ∀ {v : V}, ArrowWalk N.graph.AdjHom u v → ℝ≥0
  | _, @Quiver.Path.nil _ .(_) .(u) => 1
  | _, @Quiver.Path.cons _ .(_) .(u) i j p _ => walkReliability p * N.loss i j

@[simp]
theorem walkReliability_nil (u : V) :
    N.walkReliability (ArrowWalk.nil (Q := N.graph.AdjHom) u) = 1 := by
  rfl

@[simp]
theorem walkReliability_cons {u i j : V}
    (p : ArrowWalk N.graph.AdjHom u i) (e : N.graph.AdjHom i j) :
    N.walkReliability (p.cons e) = N.walkReliability p * N.loss i j := by
  rfl

/-- Bottleneck capacity `min { u(a) | a ∈ P }` of a directed walk (Section 2, MCP objective),
with value `⊤` on the empty walk. -/
noncomputable def walkMCPCap {u : V} : ∀ {v : V}, ArrowWalk N.graph.AdjHom u v → ℝ≥0∞
  | _, @Quiver.Path.nil _ .(_) .(u) => ⊤
  | _, @Quiver.Path.cons _ .(_) .(u) i j p _ => min (N.cap i j : ℝ≥0∞) (walkMCPCap p)

@[simp]
theorem walkMCPCap_nil (u : V) :
    N.walkMCPCap (ArrowWalk.nil (Q := N.graph.AdjHom) u) = ⊤ := by
  rfl

@[simp]
theorem walkMCPCap_cons {u i j : V}
    (p : ArrowWalk N.graph.AdjHom u i) (e : N.graph.AdjHom i j) :
    N.walkMCPCap (p.cons e) = min (N.cap i j : ℝ≥0∞) (N.walkMCPCap p) := by
  rfl

/-- Additive arc length `∑_{(i,j) ∈ P} (-log p_{ij})` used to reduce MRP to the shortest path
problem (Section 1). -/
noncomputable def walkLogLength {u : V} : ∀ {v : V}, ArrowWalk N.graph.AdjHom u v → ℝ
  | _, @Quiver.Path.nil _ .(_) .(u) => 0
  | _, @Quiver.Path.cons _ .(_) .(u) i j p _ =>
      walkLogLength p + (-Real.log (N.loss i j : ℝ))

@[simp]
theorem walkLogLength_nil (u : V) :
    N.walkLogLength (ArrowWalk.nil (Q := N.graph.AdjHom) u) = 0 := by
  rfl

@[simp]
theorem walkLogLength_cons {u i j : V}
    (p : ArrowWalk N.graph.AdjHom u i) (e : N.graph.AdjHom i j) :
    N.walkLogLength (p.cons e) = N.walkLogLength p + (-Real.log (N.loss i j : ℝ)) := by
  rfl

/-! ### Basic properties of `walkReliability` and `walkFlowFrom` -/

/-- Every walk has strictly positive reliability. -/
theorem walkReliability_pos {u v : V} (p : ArrowWalk N.graph.AdjHom u v) :
    0 < N.walkReliability p := by
  induction p with
  | nil => exact zero_lt_one
  | cons p e ih =>
      exact mul_pos ih (N.loss_pos e.down)

/-- Every walk has reliability at most `1`. -/
theorem walkReliability_le_one {u v : V} (p : ArrowWalk N.graph.AdjHom u v) :
    N.walkReliability p ≤ 1 := by
  induction p with
  | nil => exact le_rfl
  | cons p e ih =>
      calc
        N.walkReliability p * N.loss _ _ ≤ 1 * 1 :=
          mul_le_mul' ih (N.loss_le_one e.down)
        _ = 1 := one_mul 1

/-- Reliability is multiplicative under walk concatenation. -/
@[simp]
theorem walkReliability_comp {u v w : V}
    (p : ArrowWalk N.graph.AdjHom u v) (q : ArrowWalk N.graph.AdjHom v w) :
    N.walkReliability (p.comp q) = N.walkReliability p * N.walkReliability q := by
  induction q with
  | nil => simp
  | cons q e ih =>
      simp only [Quiver.Path.comp_cons, walkReliability_cons, ih, mul_assoc]

/-- Log-length is additive under walk concatenation. -/
@[simp]
theorem walkLogLength_comp {u v w : V}
    (p : ArrowWalk N.graph.AdjHom u v) (q : ArrowWalk N.graph.AdjHom v w) :
    N.walkLogLength (p.comp q) = N.walkLogLength p + N.walkLogLength q := by
  induction q with
  | nil => simp
  | cons q e ih =>
      simp only [Quiver.Path.comp_cons, walkLogLength_cons, ih, add_assoc]

/-- Log-length equals `-log (walkReliability p)`. -/
theorem walkLogLength_eq_neg_log_walkReliability {u v : V}
    (p : ArrowWalk N.graph.AdjHom u v) :
    N.walkLogLength p = -Real.log (N.walkReliability p : ℝ) := by
  induction p with
  | nil => simp
  | cons p e ih =>
      have hp : (N.walkReliability p : ℝ) ≠ 0 :=
        ne_of_gt (NNReal.coe_pos.mpr (N.walkReliability_pos p))
      have he : (N.loss _ _ : ℝ) ≠ 0 :=
        ne_of_gt (NNReal.coe_pos.mpr (N.loss_pos e.down))
      rw [walkLogLength_cons, walkReliability_cons, NNReal.coe_mul, Real.log_mul hp he, ih]
      ring

/-- Log-length is always nonnegative since loss factors lie in `(0, 1]`. -/
theorem walkLogLength_nonneg {u v : V} (p : ArrowWalk N.graph.AdjHom u v) :
    0 ≤ N.walkLogLength p := by
  rw [walkLogLength_eq_neg_log_walkReliability]
  have hle : (N.walkReliability p : ℝ) ≤ 1 := by exact_mod_cast N.walkReliability_le_one p
  have hpos : 0 < (N.walkReliability p : ℝ) := NNReal.coe_pos.mpr (N.walkReliability_pos p)
  have hlog : Real.log (N.walkReliability p : ℝ) ≤ 0 := Real.log_nonpos hpos.le hle
  linarith

/-- Minimizing `-log p` length is equivalent to maximizing walk reliability (Section 1). -/
theorem walkLogLength_le_iff_walkReliability {u v : V}
    (p q : ArrowWalk N.graph.AdjHom u v) :
    N.walkLogLength p ≤ N.walkLogLength q ↔ N.walkReliability q ≤ N.walkReliability p := by
  rw [walkLogLength_eq_neg_log_walkReliability, walkLogLength_eq_neg_log_walkReliability]
  have hp : 0 < (N.walkReliability p : ℝ) := NNReal.coe_pos.mpr (N.walkReliability_pos p)
  have hq : 0 < (N.walkReliability q : ℝ) := NNReal.coe_pos.mpr (N.walkReliability_pos q)
  constructor
  · intro h
    have hlog : Real.log (N.walkReliability q : ℝ) ≤ Real.log (N.walkReliability p : ℝ) := by
      linarith
    exact NNReal.coe_le_coe.mp ((Real.log_le_log_iff hq hp).mp hlog)
  · intro h
    have hlog : Real.log (N.walkReliability q : ℝ) ≤ Real.log (N.walkReliability p : ℝ) :=
      (Real.log_le_log_iff hq hp).mpr (NNReal.coe_le_coe.mpr h)
    linarith

/-- `walkFlowFrom` is monotone in the incoming supply `x`. -/
@[gcongr]
theorem walkFlowFrom_mono {u v : V} {x y : ℝ≥0∞} (hxy : x ≤ y)
    (p : ArrowWalk N.graph.AdjHom u v) :
    N.walkFlowFrom x p ≤ N.walkFlowFrom y p := by
  induction p with
  | nil => exact hxy
  | cons p e ih =>
      simp only [walkFlowFrom_cons]
      gcongr

/-- Flow along a walk cannot exceed the incoming supply `x` because all loss factors are `≤ 1`. -/
theorem walkFlowFrom_le_self (x : ℝ≥0∞) {u v : V} (p : ArrowWalk N.graph.AdjHom u v) :
    N.walkFlowFrom x p ≤ x := by
  induction p with
  | nil => exact le_rfl
  | @cons i j p e ih =>
      simp only [walkFlowFrom_cons]
      have hloss : (N.loss i j : ℝ≥0∞) ≤ 1 := by exact_mod_cast N.loss_le_one e.down
      calc
        (N.loss i j : ℝ≥0∞) * min (N.cap i j : ℝ≥0∞) (N.walkFlowFrom x p)
            ≤ 1 * N.walkFlowFrom x p := mul_le_mul' hloss (min_le_right _ _)
        _ = N.walkFlowFrom x p := one_mul _
        _ ≤ x := ih

/-- `walkFlowFrom` composes sequentially along concatenated walks. -/
theorem walkFlowFrom_comp (x : ℝ≥0∞) {u v w : V}
    (p : ArrowWalk N.graph.AdjHom u v) (q : ArrowWalk N.graph.AdjHom v w) :
    N.walkFlowFrom x (p.comp q) = N.walkFlowFrom (N.walkFlowFrom x p) q := by
  induction q with
  | nil => simp
  | cons q e ih =>
      simp only [Quiver.Path.comp_cons, walkFlowFrom_cons, ih]

/-- Distributing multiplication in `ℝ≥0∞` over `min`. -/
private lemma ennreal_mul_min (a b c : ℝ≥0∞) : a * min b c = min (a * b) (a * c) := by
  rcases le_total b c with h | h
  · rw [min_eq_left h, min_eq_left (mul_le_mul_right h a)]
  · rw [min_eq_right h, min_eq_right (mul_le_mul_right h a)]

/-- Exact composition formula: the flow through `p.comp q` is the minimum of the flow from `p`
scaled by the reliability of `q` and the standalone capacity flow of `q`. -/
theorem walkFlowFrom_eq_min (x : ℝ≥0∞) {u v : V} (q : ArrowWalk N.graph.AdjHom u v) :
    N.walkFlowFrom x q = min ((N.walkReliability q : ℝ≥0∞) * x) (N.walkFlow q) := by
  induction q with
  | nil => simp [walkFlow]
  | cons q e ih =>
      simp only [walkFlowFrom_cons, walkFlow_cons, walkReliability_cons, ENNReal.coe_mul, ih]
      rw [min_left_comm, ennreal_mul_min, ennreal_mul_min, ← ennreal_mul_min]
      congr 1
      ring

/-- Exact composition formula for `walkFlow (p.comp q)`. -/
theorem walkFlow_comp {u v w : V}
    (p : ArrowWalk N.graph.AdjHom u v) (q : ArrowWalk N.graph.AdjHom v w) :
    N.walkFlow (p.comp q) =
      min ((N.walkReliability q : ℝ≥0∞) * N.walkFlow p) (N.walkFlow q) := by
  simpa [walkFlow] using
    (N.walkFlowFrom_comp ⊤ p q).trans (N.walkFlowFrom_eq_min (N.walkFlow p) q)

/-- Every nonempty walk has finite `walkFlow`. -/
theorem walkFlow_ne_top_of_length_pos {u v : V}
    (p : ArrowWalk N.graph.AdjHom u v) (hp : 0 < p.length) :
    N.walkFlow p ≠ ⊤ := by
  cases p with
  | nil => simp at hp
  | cons q e =>
      rw [walkFlow_cons]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))

/-- Flow along a walk from `u` to `v ≠ u` is always finite. -/
theorem walkFlow_ne_top_of_ne {u v : V} (huv : u ≠ v) (p : ArrowWalk N.graph.AdjHom u v) :
    N.walkFlow p ≠ ⊤ := by
  apply N.walkFlow_ne_top_of_length_pos p
  by_contra h
  have h0 : p.length = 0 := Nat.eq_zero_of_not_pos h
  exact huv (@Quiver.Path.eq_of_length_zero V ⟨N.graph.AdjHom⟩ u v p h0)

/-- Flow through a single arc `(i, j)` equals `u_{ij} * p_{ij}`. -/
theorem walkFlow_single {i j : V} (e : N.graph.AdjHom i j) :
    N.walkFlow ((ArrowWalk.nil (Q := N.graph.AdjHom) i).cons e) =
      ((N.cap i j * N.loss i j : ℝ≥0) : ℝ≥0∞) := by
  simp [mul_comm]

/-- For every arc decomposition `p = p₁.comp (((nil i).cons e).comp p₂)`, the walk flow is at
most `u_{ij} * p_{ij} * walkReliability p₂`. -/
theorem walkFlow_le_of_decomp {u v i j : V}
    {p : ArrowWalk N.graph.AdjHom u v}
    (p₁ : ArrowWalk N.graph.AdjHom u i) (e : N.graph.AdjHom i j)
    (p₂ : ArrowWalk N.graph.AdjHom j v)
    (hp : p = p₁.comp (((ArrowWalk.nil (Q := N.graph.AdjHom) i).cons e).comp p₂)) :
    N.walkFlow p ≤
      ((N.cap i j * N.loss i j * N.walkReliability p₂ : ℝ≥0) : ℝ≥0∞) := by
  subst hp
  rw [walkFlow_comp, walkFlow_comp, walkFlow_single]
  refine le_trans (min_le_right _ _) (le_trans (min_le_left _ _) ?_)
  simp only [ENNReal.coe_mul]
  rw [mul_comm (N.walkReliability p₂ : ℝ≥0∞)]

/-- **Last saturated arc characterization (Section 3, Algorithm 1 observation)**:
every nonempty walk `p` admits a decomposition `p = p₁.comp (((nil i).cons e).comp p₂)` at its
last saturated arc `e = (i, j)` such that:
1. `N.walkFlow p = u_{ij} * p_{ij} * walkReliability p₂`,
2. the prefix supply satisfies `u_{ij} ≤ N.walkFlow p₁` (so `e` is saturated), and
3. `N.walkFlow p < N.walkFlow p₂` (no arc strictly after `e` is saturated). -/
theorem exists_last_saturated_arc {u v : V}
    (p : ArrowWalk N.graph.AdjHom u v) (hp : 0 < p.length) :
    ∃ (i j : V) (p₁ : ArrowWalk N.graph.AdjHom u i) (e : N.graph.AdjHom i j)
      (p₂ : ArrowWalk N.graph.AdjHom j v),
      p = p₁.comp (((ArrowWalk.nil (Q := N.graph.AdjHom) i).cons e).comp p₂) ∧
      N.walkFlow p = ((N.cap i j * N.loss i j * N.walkReliability p₂ : ℝ≥0) : ℝ≥0∞) ∧
      (N.cap i j : ℝ≥0∞) ≤ N.walkFlow p₁ ∧
      N.walkFlow p < N.walkFlow p₂ := by
  let _ : Quiver V := ⟨N.graph.AdjHom⟩
  induction p with
  | nil => simp at hp
  | @cons i j q e ih =>
      by_cases hsat : (N.cap i j : ℝ≥0∞) ≤ N.walkFlow q
      · refine ⟨i, j, q, e, ArrowWalk.nil (Q := N.graph.AdjHom) j, ?_, ?_, hsat, ?_⟩
        · simp [Quiver.Path.comp_nil]
        · rw [walkFlow_cons, min_eq_left hsat, walkReliability_nil, mul_one, ENNReal.coe_mul,
            mul_comm]
        · rw [walkFlow_nil]
          exact lt_top_iff_ne_top.mpr (N.walkFlow_ne_top_of_length_pos (q.cons e) (by
            rw [ArrowWalk.length, Quiver.Path.length_cons]
            exact Nat.succ_pos _))
      · have hlt : N.walkFlow q < (N.cap i j : ℝ≥0∞) := lt_of_not_ge hsat
        have hqpos : 0 < ArrowWalk.length q := by
          cases q with
          | nil => simp at hlt
          | cons q' e' =>
              rw [ArrowWalk.length, Quiver.Path.length_cons]
              exact Nat.succ_pos _
        obtain ⟨a, b, p₁, e', p₂, hqeq, hflow, hpre, hstrict⟩ := ih hqpos
        refine ⟨a, b, p₁, e', p₂.cons e, ?_, ?_, hpre, ?_⟩
        · rw [hqeq]
          simp [Quiver.Path.comp_cons]
        · rw [walkFlow_cons, min_eq_right hlt.le, hflow, walkReliability_cons]
          simp only [ENNReal.coe_mul]
          ring
        · rw [walkFlow_cons, walkFlow_cons, min_eq_right hlt.le]
          have hloss_pos : (N.loss i j : ℝ≥0∞) ≠ 0 := by
            exact_mod_cast (ne_of_gt (N.loss_pos e.down))
          have hloss_ne_top : (N.loss i j : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
          have hmin_lt : N.walkFlow q < min (N.cap i j : ℝ≥0∞) (N.walkFlow p₂) :=
            lt_min hlt hstrict
          rw [mul_comm (N.loss i j : ℝ≥0∞), mul_comm (N.loss i j : ℝ≥0∞)]
          exact ENNReal.mul_lt_mul_left hloss_pos hloss_ne_top hmin_lt

/-- **Arc-replacement invariance (Section 3, line 81)**: if `e = (i, j)` is a saturated arc of
`p = p₁.comp (((nil i).cons e).comp p₂)` (i.e. `N.walkFlow p = u_{ij} * p_{ij} * R(p₂)`), then
replacing the prefix through `e` by an arc `(s, j)` with capacity `u_{ij}` and loss factor
`p_{ij}` delivers the exact same flow along the shortened walk `s - j - ... - v`. -/
theorem walkFlow_arc_replacement {u v i j : V}
    (p : ArrowWalk N.graph.AdjHom u v)
    (p₁ : ArrowWalk N.graph.AdjHom u i) (e : N.graph.AdjHom i j)
    (p₂ : ArrowWalk N.graph.AdjHom j v)
    (hp : p = p₁.comp (((ArrowWalk.nil (Q := N.graph.AdjHom) i).cons e).comp p₂))
    (hsat : N.walkFlow p = ((N.cap i j * N.loss i j * N.walkReliability p₂ : ℝ≥0) : ℝ≥0∞)) :
    N.walkFlowFrom ((N.cap i j * N.loss i j : ℝ≥0) : ℝ≥0∞) p₂ = N.walkFlow p := by
  rw [walkFlowFrom_eq_min, hsat]
  have hle : ((N.cap i j * N.loss i j * N.walkReliability p₂ : ℝ≥0) : ℝ≥0∞) ≤ N.walkFlow p₂ := by
    rw [← hsat, hp, walkFlow_comp, walkFlow_comp]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hcomm : (N.walkReliability p₂ : ℝ≥0∞) * ((N.cap i j * N.loss i j : ℝ≥0) : ℝ≥0∞) =
      ((N.cap i j * N.loss i j * N.walkReliability p₂ : ℝ≥0) : ℝ≥0∞) := by
    simp only [ENNReal.coe_mul]
    ring
  rw [hcomm, min_eq_left hle]

/-! ### Cycle removal and simple path sufficiency -/

/-- Removing a closed subwalk `c` never decreases `walkFlow`. -/
theorem walkFlow_comp_le_of_cycle {u v w : V}
    (p₁ : ArrowWalk N.graph.AdjHom u w) (c : ArrowWalk N.graph.AdjHom w w)
    (p₂ : ArrowWalk N.graph.AdjHom w v) :
    N.walkFlow (p₁.comp (c.comp p₂)) ≤ N.walkFlow (p₁.comp p₂) := by
  simp only [walkFlow]
  rw [walkFlowFrom_comp, walkFlowFrom_comp, walkFlowFrom_comp]
  exact N.walkFlowFrom_mono (N.walkFlowFrom_le_self _ c) p₂

/-- Every directed walk can be shortened to a simple path (`ArrowWalk.IsPath`) with at least as
much flow (and subset of arrows). -/
theorem exists_isPath_walkFlow_ge {u v : V} (p : ArrowWalk N.graph.AdjHom u v) :
    ∃ p' : ArrowWalk N.graph.AdjHom u v,
      p'.IsPath ∧ N.walkFlow p ≤ N.walkFlow p' ∧ p'.arrows ⊆ p.arrows := by
  let _ : Quiver V := ⟨N.graph.AdjHom⟩
  induction hn : p.length using Nat.strong_induction_on generalizing u v p with
  | _ n ih =>
      by_cases hpath : p.IsPath
      · exact ⟨p, hpath, le_rfl, List.Subset.refl _⟩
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
            rw [hp₁]
            exact Quiver.Path.length_comp p₁ q₁
          have h2 : q₁.vertices.length = q₁.length + 1 := Quiver.Path.vertices_length q₁
          have h3 : p.vertices.length = p.length + 1 := Quiver.Path.vertices_length p
          omega
        obtain ⟨w₂, c, p₂, hq₁, hlen_c, hw₂⟩ :=
          Quiver.Path.exists_eq_comp_and_length_eq_of_lt_length q₁ (j.val - i.val) hq₁_len
        have hw_eq : w₁ = w₂ := by
          have hvcomp : p.vertices = p₁.vertices.dropLast ++ q₁.vertices := by
            rw [hp₁]
            exact Quiver.Path.vertices_comp p₁ q₁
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
        obtain ⟨p', hp'path, hp'flow, hp'sub⟩ := ih (p₁.comp p₂).length hshort_len (p₁.comp p₂) rfl
        refine ⟨p', hp'path, ?_, ?_⟩
        · have hle := N.walkFlow_comp_le_of_cycle p₁ c p₂
          rw [hp₁, hq₁]
          exact le_trans hle hp'flow
        · refine List.Subset.trans hp'sub ?_
          rw [hp₁, hq₁]
          change ArrowWalk.arrows (ArrowWalk.comp p₁ p₂) ⊆
            ArrowWalk.arrows (ArrowWalk.comp p₁ (ArrowWalk.comp c p₂))
          rw [ArrowWalk.arrows_comp, ArrowWalk.arrows_comp, ArrowWalk.arrows_comp]
          intro a ha
          rcases List.mem_append.mp ha with ha | ha
          · exact List.mem_append_left _ ha
          · exact List.mem_append_right _ (List.mem_append_right _ ha)

/-! ### Optimal flow and finite attainment -/

/-- Optimal GMCP flow deliverable from `N.source` to `v` across all directed walks. -/
noncomputable def optFlow (v : V) : ℝ≥0∞ :=
  ⨆ p : ArrowWalk N.graph.AdjHom N.source v, N.walkFlow p

/-- Characterization of `N.optFlow v` as the supremum of `N.walkFlow` over all `s`-`v` walks. -/
theorem optFlow_eq_iSup (v : V) :
    N.optFlow v = ⨆ p : ArrowWalk N.graph.AdjHom N.source v, N.walkFlow p := by
  rfl

/-- `N.optFlow v ≤ x` iff every `s`-`v` walk has flow at most `x`. -/
theorem optFlow_le_iff {v : V} {x : ℝ≥0∞} :
    N.optFlow v ≤ x ↔ ∀ p : ArrowWalk N.graph.AdjHom N.source v, N.walkFlow p ≤ x :=
  iSup_le_iff

/-- `x < N.optFlow v` iff some `s`-`v` walk has flow strictly exceeding `x`. -/
theorem lt_optFlow_iff {v : V} {x : ℝ≥0∞} :
    x < N.optFlow v ↔ ∃ p : ArrowWalk N.graph.AdjHom N.source v, x < N.walkFlow p :=
  lt_iSup_iff

/-- The optimal flow at the source is `⊤` (unlimited supply). -/
@[simp]
theorem optFlow_source : N.optFlow N.source = ⊤ := by
  refine eq_top_iff.mpr ?_
  have h := le_iSup (fun p : ArrowWalk N.graph.AdjHom N.source N.source ↦ N.walkFlow p)
    (ArrowWalk.nil (Q := N.graph.AdjHom) N.source)
  simpa [optFlow] using h

/-- Every walk from `N.source` to `v` has flow at most `N.optFlow v`. -/
theorem walkFlow_le_optFlow {v : V} (p : ArrowWalk N.graph.AdjHom N.source v) :
    N.walkFlow p ≤ N.optFlow v :=
  le_iSup (fun q : ArrowWalk N.graph.AdjHom N.source v ↦ N.walkFlow q) p

/-- If `v` is unreachable from `N.source`, then `N.optFlow v = 0`. -/
theorem optFlow_eq_zero_of_isEmpty {v : V}
    (h : IsEmpty (ArrowWalk N.graph.AdjHom N.source v)) :
    N.optFlow v = 0 := by
  simp [optFlow]

/-- The optimal flow over all walks equals the supremum over simple paths (`IsPath`). -/
theorem optFlow_eq_iSup_isPath (v : V) :
    N.optFlow v =
      ⨆ p : {p : ArrowWalk N.graph.AdjHom N.source v // p.IsPath}, N.walkFlow p.1 := by
  apply le_antisymm
  · refine iSup_le fun p ↦ ?_
    obtain ⟨p', hp', hle, _⟩ := N.exists_isPath_walkFlow_ge p
    exact le_trans hle (le_iSup (fun q : {q : ArrowWalk N.graph.AdjHom N.source v // q.IsPath} ↦
      N.walkFlow q.1) ⟨p', hp'⟩)
  · refine iSup_le fun p ↦ N.walkFlow_le_optFlow p.1

/-- On a finite vertex set, there are only finitely many simple paths from `u` to `v`. -/
theorem finite_isPath [Finite V] (u v : V) :
    Finite {p : ArrowWalk N.graph.AdjHom u v // p.IsPath} := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let f : {p : ArrowWalk N.graph.AdjHom u v // p.IsPath} → {l : List V // l.Nodup} :=
    fun p ↦ ⟨p.1.vertices, (ArrowWalk.isPath_def p.1).mp p.2⟩
  have hf : Function.Injective f := by
    intro p q h
    have hverts : p.1.vertices = q.1.vertices := congrArg Subtype.val h
    exact Subtype.ext (ArrowWalk.vertices_injective hverts)
  exact Finite.of_injective f hf

/-- On a finite network, whenever `v` is reachable from `N.source`, the optimal flow `N.optFlow v`
is attained by a simple path `p` with `p.IsPath`. -/
theorem exists_isPath_walkFlow_eq_optFlow [Finite V] {v : V}
    (hreach : Nonempty (ArrowWalk N.graph.AdjHom N.source v)) :
    ∃ p : ArrowWalk N.graph.AdjHom N.source v, p.IsPath ∧ N.walkFlow p = N.optFlow v := by
  classical
  obtain ⟨p₀⟩ := hreach
  obtain ⟨p₀', hp₀', _, _⟩ := N.exists_isPath_walkFlow_ge p₀
  have : Finite {p : ArrowWalk N.graph.AdjHom N.source v // p.IsPath} :=
    N.finite_isPath N.source v
  have : Fintype {p : ArrowWalk N.graph.AdjHom N.source v // p.IsPath} := Fintype.ofFinite _
  have : Nonempty {p : ArrowWalk N.graph.AdjHom N.source v // p.IsPath} := ⟨⟨p₀', hp₀'⟩⟩
  obtain ⟨q, _, hqmax⟩ := Finset.exists_max_image Finset.univ
    (fun p : {p : ArrowWalk N.graph.AdjHom N.source v // p.IsPath} ↦ N.walkFlow p.1)
    Finset.univ_nonempty
  refine ⟨q.1, q.2, le_antisymm (N.walkFlow_le_optFlow q.1) ?_⟩
  rw [optFlow_eq_iSup_isPath]
  exact iSup_le fun r ↦ hqmax r (Finset.mem_univ r)

/-- On a finite network, `N.optFlow v` is finite for every vertex `v ≠ N.source`. -/
theorem optFlow_ne_top [Finite V] {v : V} (hv : v ≠ N.source) :
    N.optFlow v ≠ ⊤ := by
  by_cases hreach : Nonempty (ArrowWalk N.graph.AdjHom N.source v)
  · obtain ⟨p, _, hp⟩ := N.exists_isPath_walkFlow_eq_optFlow hreach
    rw [← hp]
    exact N.walkFlow_ne_top_of_ne hv.symm p
  · rw [N.optFlow_eq_zero_of_isEmpty (not_nonempty_iff.mp hreach)]
    exact ENNReal.zero_ne_top

/-! ### Reductions to MCP (Section 2) and MRP (Section 1) -/

/-- For every nonempty walk `p`, `N.walkMCPCap p` equals `TauCeti.ArrowWalk.bottleneck` cast to
`ℝ≥0∞`. -/
theorem walkMCPCap_eq_bottleneck {u v : V} (p : ArrowWalk N.graph.AdjHom u v)
    (hne : p.arrows ≠ []) :
    N.walkMCPCap p = ((p.bottleneck N.capAssignment hne : ℝ≥0) : ℝ≥0∞) := by
  let _ : Quiver V := ⟨N.graph.AdjHom⟩
  induction p with
  | nil => simp at hne
  | @cons i j q e ih =>
      by_cases hq : ArrowWalk.arrows q = []
      · have hq0 : ArrowWalk.length q = 0 := ArrowWalk.arrows_eq_nil_iff.mp hq
        cases q with
        | nil =>
            rw [walkMCPCap_cons, walkMCPCap_nil, min_top_right]
            apply le_antisymm
            · rw [ENNReal.coe_le_coe]
              refine (ArrowWalk.le_bottleneck_iff (c := N.capAssignment)
                (p := (ArrowWalk.nil (Q := N.graph.AdjHom) u).cons e) (hne := hne)).mpr ?_
              intro a ha
              simp only [ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append,
                List.mem_singleton] at ha
              subst ha
              exact le_rfl
            · exact ENNReal.coe_le_coe.mpr
                (ArrowWalk.bottleneck_le (c := N.capAssignment)
                  (p := (ArrowWalk.nil (Q := N.graph.AdjHom) u).cons e) (hne := hne)
                  (a := ⟨u, j, e⟩) (by simp))
        | cons _ _ => simp [ArrowWalk.length] at hq0
      · rw [walkMCPCap_cons, ih hq, ← ENNReal.coe_min]
        congr 1
        apply le_antisymm
        · refine (ArrowWalk.le_bottleneck_iff (c := N.capAssignment)
            (p := q.cons e) (hne := hne)).mpr ?_
          intro a ha
          simp only [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
          rcases ha with ha | rfl
          · exact le_trans (min_le_right _ _) (ArrowWalk.bottleneck_le ha)
          · exact min_le_left _ _
        · refine le_min ?_ ?_
          · exact ArrowWalk.bottleneck_le (a := ⟨i, j, e⟩) (by simp)
          · refine (ArrowWalk.le_bottleneck_iff (c := N.capAssignment) (p := q) (hne := hq)).mpr ?_
            intro a ha
            exact ArrowWalk.bottleneck_le (by simp [ha])

/-- **GMCP reduces to MCP (Section 1, line 31)**: when all arc loss factors equal `1`, the flow
along every walk equals its bottleneck capacity `walkMCPCap`. -/
theorem walkFlow_eq_walkMCPCap_of_loss_eq_one
    (hloss : ∀ {i j : V}, N.graph.Adj i j → N.loss i j = 1)
    {u v : V} (p : ArrowWalk N.graph.AdjHom u v) :
    N.walkFlow p = N.walkMCPCap p := by
  induction p with
  | nil => simp
  | cons p e ih =>
      rw [walkFlow_cons, walkMCPCap_cons, hloss e.down, ENNReal.coe_one, one_mul, ih]

/-- **GMCP optimal value reduces to MCP optimal value** when all arc loss factors equal `1`. -/
theorem optFlow_eq_mcp_of_loss_eq_one
    (hloss : ∀ {i j : V}, N.graph.Adj i j → N.loss i j = 1) (v : V) :
    N.optFlow v = ⨆ p : ArrowWalk N.graph.AdjHom N.source v, N.walkMCPCap p := by
  simp only [optFlow, N.walkFlow_eq_walkMCPCap_of_loss_eq_one hloss]

/-- **GMCP reduces to MRP (Section 1, line 31)**: when all arc capacities equal a uniform
constant `U` (modeling uniform/infinite capacity bounds), every nonempty walk has flow
`U * walkReliability p`. -/
theorem walkFlow_eq_mul_walkReliability_of_cap_const (U : ℝ≥0)
    (hcap : ∀ {i j : V}, N.graph.Adj i j → N.cap i j = U)
    {u v : V} (p : ArrowWalk N.graph.AdjHom u v) (hp : 0 < p.length) :
    N.walkFlow p = (U : ℝ≥0∞) * (N.walkReliability p : ℝ≥0∞) := by
  let _ : Quiver V := ⟨N.graph.AdjHom⟩
  induction p with
  | nil => simp at hp
  | @cons i j q e ih =>
      cases q with
      | nil =>
          rw [walkFlow_cons, walkFlow_nil, min_top_right, hcap e.down, walkReliability_cons,
            walkReliability_nil, one_mul, mul_comm]
      | @cons a b q' e' =>
          have hqpos : 0 < ArrowWalk.length (q'.cons e') := by
            rw [ArrowWalk.length, Quiver.Path.length_cons]
            exact Nat.succ_pos _
          rw [walkFlow_cons, ih hqpos, hcap e.down]
          have hle : (U : ℝ≥0∞) * (N.walkReliability (q'.cons e') : ℝ≥0∞) ≤ (U : ℝ≥0∞) := by
            have hr : (N.walkReliability (q'.cons e') : ℝ≥0∞) ≤ 1 := by
              exact_mod_cast N.walkReliability_le_one (q'.cons e')
            calc
              (U : ℝ≥0∞) * (N.walkReliability (q'.cons e') : ℝ≥0∞) ≤ (U : ℝ≥0∞) * 1 :=
                mul_le_mul_right hr _
              _ = (U : ℝ≥0∞) := mul_one _
          rw [min_eq_right hle, N.walkReliability_cons (p := q'.cons e') e, ENNReal.coe_mul]
          ring

/-- **GMCP optimal value reduces to MRP optimal value** scaled by `U` when all arc capacities
equal `U` and `v ≠ N.source`. -/
theorem optFlow_eq_mrp_of_cap_const (U : ℝ≥0)
    (hcap : ∀ {i j : V}, N.graph.Adj i j → N.cap i j = U)
    {v : V} (hv : v ≠ N.source) :
    N.optFlow v =
      ⨆ p : ArrowWalk N.graph.AdjHom N.source v, (U : ℝ≥0∞) * (N.walkReliability p : ℝ≥0∞) := by
  refine iSup_congr fun p ↦ ?_
  have hp : 0 < p.length := by
    by_contra h
    exact hv.symm (@Quiver.Path.eq_of_length_zero V ⟨N.graph.AdjHom⟩ N.source v p
      (Nat.eq_zero_of_not_pos h))
  exact N.walkFlow_eq_mul_walkReliability_of_cap_const U hcap p hp

end GMCPNetwork

end Papers.arxiv_2312_05881
