module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zirou Qiu, Chen Chen, Madhav V. Marathe, S.
   S. Ravi, Daniel J. Rosenkrantz, Richard E. Stearns, Anil Vullikanti, "Finding Nontrivial
   Minimum Fixed Points in Discrete Dynamical Systems", arXiv:2301.04090,
   https://arxiv.org/abs/2301.04090. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.Graph.DirectedCycle
public import CslibFrontier.Computability.Complexity.Problems.Graph.VertexColors
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Core Definitions for `(Bool, Thresh)`-SyDS and `NMIN-FPE`

This module defines Boolean threshold synchronous dynamical systems (`ThreshSyDS` for undirected
graphs and `DirThreshSyDS` for directed graphs), the progressive threshold transition rule,
configurations, Hamming weight, nontrivial minimum fixed points, Observation 5.1 (monotonicity of
threshold update rules), monotone convergence to fixed points on finite graphs, and the encoded
complexity carriers (`SyDSInstance`, `NMinFPEInstance`, `NMinFPE`, `BipartiteNMinFPE`,
`ProgNMinFPE`, `DirNMinFPE`) together with polynomial-time simulation routines.

All definitions correspond to Section 3 and Section 5.1–5.2 of arXiv:2301.04090
(`main.tex`, lines 272–328, 476–480, 648).
-/

public section

namespace Papers.arxiv_2301_04090

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Abstract Undirected `(Bool, Thresh)`-SyDS -/

/-- An undirected Boolean threshold synchronous dynamical system `(G, τ)` on vertex type `V`
(`main.tex:274-281`). -/
@[ext]
structure ThreshSyDS (V : Type*) where
  /-- The underlying undirected simple graph `G_S`. -/
  graph : SimpleGraph V
  /-- Integer threshold `τ_v ≥ 0` assigned to each vertex `v`. -/
  threshold : V → ℕ

/-- The Hamming weight `H(C)` of a Boolean configuration `C : V → Bool`, i.e. the number of
vertices in state `1` (`main.tex:301`). -/
@[expose]
def hammingWeight {V : Type*} [Fintype V] (C : V → Bool) : ℕ :=
  (Finset.univ.filter fun v => C v = true).card

/-- A configuration is nontrivial if it differs from the all-zeros configuration, equivalently
its Hamming weight is at least `1` (`main.tex:303`). -/
@[expose]
def IsNontrivial {V : Type*} [Fintype V] (C : V → Bool) : Prop :=
  1 ≤ hammingWeight C

section HammingWeight

variable {V : Type*} [Fintype V]

/-- `hammingWeight C` counts the vertices in state `1`. -/
theorem hammingWeight_eq_card_filter (C : V → Bool) :
    hammingWeight C = (Finset.univ.filter fun v => C v = true).card := rfl

/-- `IsNontrivial C` means `1 ≤ hammingWeight C`. -/
theorem isNontrivial_iff_one_le (C : V → Bool) :
    IsNontrivial C ↔ 1 ≤ hammingWeight C := Iff.rfl

/-- A configuration has positive Hamming weight iff some vertex is in state `1`. -/
theorem isNontrivial_iff_exists (C : V → Bool) :
    IsNontrivial C ↔ ∃ v : V, C v = true := by
  simp [IsNontrivial, hammingWeight, Nat.succ_le_iff, Finset.card_pos,
    Finset.filter_nonempty_iff]

/-- `hammingWeight C` is at most the total number of vertices. -/
theorem hammingWeight_le_card (C : V → Bool) : hammingWeight C ≤ Fintype.card V :=
  (Finset.card_filter_le _ _).trans (by simp)

/-- The all-zeros configuration has Hamming weight `0`. -/
@[simp]
theorem hammingWeight_zero : hammingWeight (fun _ : V => false) = 0 := by
  simp [hammingWeight]

/-- The all-ones configuration has Hamming weight `Fintype.card V`. -/
@[simp]
theorem hammingWeight_one : hammingWeight (fun _ : V => true) = Fintype.card V := by
  simp [hammingWeight]

/-- Pointwise order `C₁ ≤ C₂` implies `H(C₁) ≤ H(C₂)`. -/
@[gcongr]
theorem hammingWeight_mono {C₁ C₂ : V → Bool} (h : C₁ ≤ C₂) :
    hammingWeight C₁ ≤ hammingWeight C₂ := by
  apply Finset.card_le_card
  intro v hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  have hv' := h v
  rw [hv] at hv'
  exact Bool.eq_true_of_true_le hv'

/-- Strict pointwise inequality `C₁ < C₂` implies `H(C₁) < H(C₂)`. -/
theorem hammingWeight_lt_of_lt {C₁ C₂ : V → Bool} (h : C₁ < C₂) :
    hammingWeight C₁ < hammingWeight C₂ := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun v hv => ?_, fun heq => h.ne (funext fun v => ?_)⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    have hv' := h.le v
    rw [hv] at hv'
    exact Bool.eq_true_of_true_le hv'
  · have hmem : v ∈ Finset.univ.filter (fun u => C₁ u = true) ↔
        v ∈ Finset.univ.filter (fun u => C₂ u = true) := by rw [heq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    cases h1 : C₁ v <;> cases h2 : C₂ v <;> simp_all

/-- Equal Hamming weights under pointwise order force equal configurations. -/
theorem eq_of_le_of_hammingWeight_eq {C₁ C₂ : V → Bool} (hle : C₁ ≤ C₂)
    (heq : hammingWeight C₁ = hammingWeight C₂) : C₁ = C₂ := by
  by_contra hne
  exact absurd heq (ne_of_lt (hammingWeight_lt_of_lt (lt_of_le_of_ne hle hne)))

/-- Reindexing along an equivalence preserves Hamming weight. -/
theorem hammingWeight_comp_equiv {W : Type*} [Fintype W] (e : V ≃ W) (C : W → Bool) :
    hammingWeight (C ∘ e) = hammingWeight C := by
  unfold hammingWeight
  refine Finset.card_bij (fun v _ => e v) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, Function.comp_apply, true_and] at hv ⊢
    exact hv
  · intro _ _ _ _ h
    exact e.injective h
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact ⟨e.symm w, by simp [hw], e.apply_symm_apply w⟩

end HammingWeight

namespace ThreshSyDS

section Undirected

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The closed neighborhood `N(v) = {v} ∪ {u : Adj u v}` of `v` in `S` (`main.tex:278`). -/
@[expose]
def closedNbhd (S : ThreshSyDS V) [DecidableRel S.graph.Adj] (v : V) : Finset V :=
  Finset.univ.filter fun u => u = v ∨ S.graph.Adj u v

/-- Membership in `closedNbhd`. -/
theorem mem_closedNbhd (S : ThreshSyDS V) [DecidableRel S.graph.Adj] {u v : V} :
    u ∈ S.closedNbhd v ↔ u = v ∨ S.graph.Adj u v := by
  simp [closedNbhd]

/-- The closed neighborhood of `v` has cardinality `deg(v) + 1`. -/
theorem card_closedNbhd (S : ThreshSyDS V) [DecidableRel S.graph.Adj] (v : V) :
    (S.closedNbhd v).card = S.graph.degree v + 1 := by
  have hdisj : v ∉ S.graph.neighborFinset v := S.graph.notMem_neighborFinset_self v
  have heq : S.closedNbhd v = insert v (S.graph.neighborFinset v) := by
    ext u
    simp only [mem_closedNbhd, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
    exact or_congr_right (S.graph.adj_comm u v)
  rw [heq, Finset.card_insert_of_notMem hdisj, SimpleGraph.card_neighborFinset_eq_degree]

/-- Number of state-`1` vertices in the closed neighborhood of `v` under `C`. -/
@[expose]
def activeCount (S : ThreshSyDS V) [DecidableRel S.graph.Adj] (C : V → Bool) (v : V) : ℕ :=
  ((S.closedNbhd v).filter fun u => C u = true).card

/-- One synchronous step of a `(Bool, Thresh)`-SyDS (`main.tex:278-285`). -/
@[expose]
def successor (S : ThreshSyDS V) [DecidableRel S.graph.Adj] (C : V → Bool) : V → Bool :=
  fun v => decide (S.threshold v ≤ S.activeCount C v)

/-- One synchronous step under the progressive threshold model (`main.tex:474`): state-`1`
vertices remain in state `1` forever. -/
@[expose]
def progressiveSuccessor (S : ThreshSyDS V) [DecidableRel S.graph.Adj] (C : V → Bool) :
    V → Bool :=
  fun v => C v || decide (S.threshold v ≤ S.activeCount C v)

/-- `C` is a fixed point of `S` (`main.tex:284`). -/
@[expose]
def IsFixedPoint (S : ThreshSyDS V) [DecidableRel S.graph.Adj] (C : V → Bool) : Prop :=
  S.successor C = C

/-- `C` is a fixed point of `S` under the progressive threshold model. -/
@[expose]
def IsProgressiveFixedPoint (S : ThreshSyDS V) [DecidableRel S.graph.Adj] (C : V → Bool) : Prop :=
  S.progressiveSuccessor C = C

/-- `C` is a nontrivial fixed point of `S` (`main.tex:303`). -/
@[expose]
def IsNontrivialFixedPoint (S : ThreshSyDS V) [DecidableRel S.graph.Adj] (C : V → Bool) : Prop :=
  S.IsFixedPoint C ∧ IsNontrivial C

/-- `C` is a nontrivial minimum fixed point of `S` (Definition at `main.tex:307-309`). -/
@[expose]
def IsNontrivialMinFixedPoint (S : ThreshSyDS V) [DecidableRel S.graph.Adj] (C : V → Bool) :
    Prop :=
  S.IsNontrivialFixedPoint C ∧ ∀ C', S.IsNontrivialFixedPoint C' →
    hammingWeight C ≤ hammingWeight C'

/-- `C` is a nontrivial progressive fixed point of `S`. -/
@[expose]
def IsProgressiveNontrivialFixedPoint (S : ThreshSyDS V) [DecidableRel S.graph.Adj]
    (C : V → Bool) : Prop :=
  S.IsProgressiveFixedPoint C ∧ IsNontrivial C

/-- `C` is a nontrivial minimum progressive fixed point of `S`. -/
@[expose]
def IsProgressiveNontrivialMinFixedPoint (S : ThreshSyDS V) [DecidableRel S.graph.Adj]
    (C : V → Bool) : Prop :=
  S.IsProgressiveNontrivialFixedPoint C ∧ ∀ C', S.IsProgressiveNontrivialFixedPoint C' →
    hammingWeight C ≤ hammingWeight C'

/-- Vertex `v` is a constant-`1` vertex (`τ_v = 0`, `main.tex:297`). -/
@[expose]
def IsConstantOne (S : ThreshSyDS V) (v : V) : Prop :=
  S.threshold v = 0

/-- Vertex `v` is a constant-`0` vertex (`τ_v = deg(v) + 2`, `main.tex:297`). -/
@[expose]
def IsConstantZero (S : ThreshSyDS V) [DecidableRel S.graph.Adj] (v : V) : Prop :=
  S.threshold v = S.graph.degree v + 2

/-- `S` has at least one constant-`1` (threshold-`0`) vertex. -/
@[expose]
def HasZeroThreshold (S : ThreshSyDS V) : Prop :=
  ∃ v : V, S.threshold v = 0

/-- Active count equals the cardinality of the filtered closed neighborhood. -/
theorem activeCount_eq_card_filter (S : ThreshSyDS V) [DecidableRel S.graph.Adj]
    (C : V → Bool) (v : V) :
    S.activeCount C v = ((S.closedNbhd v).filter fun u => C u = true).card := rfl

/-- Evaluation of `S.successor C` at a vertex `v`. -/
theorem successor_apply (S : ThreshSyDS V) [DecidableRel S.graph.Adj] (C : V → Bool) (v : V) :
    S.successor C v = decide (S.threshold v ≤ S.activeCount C v) := rfl

/-- Characterization of `IsFixedPoint` as `S.successor C = C`. -/
theorem isFixedPoint_iff_successor (S : ThreshSyDS V) [DecidableRel S.graph.Adj] (C : V → Bool) :
    S.IsFixedPoint C ↔ S.successor C = C := Iff.rfl

/-- Characterization of `IsNontrivialFixedPoint`. -/
theorem isNontrivialFixedPoint_iff (S : ThreshSyDS V) [DecidableRel S.graph.Adj] (C : V → Bool) :
    S.IsNontrivialFixedPoint C ↔ S.IsFixedPoint C ∧ IsNontrivial C := Iff.rfl

omit [Fintype V] [DecidableEq V] in
/-- Characterization of `HasZeroThreshold`. -/
theorem hasZeroThreshold_iff (S : ThreshSyDS V) :
    S.HasZeroThreshold ↔ ∃ v : V, S.threshold v = 0 := Iff.rfl

/-- Pointwise characterization of `successor C v = true`. -/
theorem successor_eq_true_iff (S : ThreshSyDS V) [DecidableRel S.graph.Adj] (C : V → Bool)
    (v : V) : S.successor C v = true ↔ S.threshold v ≤ S.activeCount C v := by
  simp [successor]

/-- Pointwise characterization of `IsFixedPoint`. -/
theorem isFixedPoint_iff (S : ThreshSyDS V) [DecidableRel S.graph.Adj] (C : V → Bool) :
    S.IsFixedPoint C ↔ ∀ v : V, C v = true ↔ S.threshold v ≤ S.activeCount C v := by
  constructor
  · intro h v
    have hv : S.successor C v = C v := congrFun h v
    rw [← hv, successor_eq_true_iff]
  · intro h
    funext v
    cases hc : C v
    · simp only [successor, decide_eq_false_iff_not]
      intro hle
      have := (h v).2 hle
      simp [hc] at this
    · simp only [successor, decide_eq_true_eq]
      exact (h v).1 hc

/-- Pointwise characterization of `IsProgressiveFixedPoint`. -/
theorem isProgressiveFixedPoint_iff (S : ThreshSyDS V) [DecidableRel S.graph.Adj] (C : V → Bool) :
    S.IsProgressiveFixedPoint C ↔
      ∀ v : V, S.threshold v ≤ S.activeCount C v → C v = true := by
  constructor
  · intro h v hv
    have h' := congrFun h v
    simp only [progressiveSuccessor, decide_eq_true hv, Bool.or_true] at h'
    exact h'.symm
  · intro h
    funext v
    simp only [progressiveSuccessor]
    by_cases hle : S.threshold v ≤ S.activeCount C v
    · simp [hle, h v hle]
    · simp [hle]

/-- `activeCount` is monotone in the configuration. -/
@[gcongr]
theorem activeCount_mono (S : ThreshSyDS V) [DecidableRel S.graph.Adj] {C₁ C₂ : V → Bool}
    (h : C₁ ≤ C₂) (v : V) : S.activeCount C₁ v ≤ S.activeCount C₂ v := by
  apply Finset.card_le_card
  intro u hu
  simp only [Finset.mem_filter] at hu ⊢
  refine ⟨hu.1, ?_⟩
  have hu' := h u
  rw [hu.2] at hu'
  exact Bool.eq_true_of_true_le hu'

/-- **Observation 5.1 (`obs:monotone`, `main.tex:477-479`)**: the synchronous update map of a
`(Bool, Thresh)`-SyDS is monotone with respect to pointwise order `C₁ ≤ C₂`. -/
theorem successor_monotone (S : ThreshSyDS V) [DecidableRel S.graph.Adj] :
    Monotone S.successor := by
  intro C₁ C₂ h v
  simp only [successor]
  by_cases h1 : S.threshold v ≤ S.activeCount C₁ v
  · have h2 : S.threshold v ≤ S.activeCount C₂ v := h1.trans (S.activeCount_mono h v)
    simp [h1, h2]
  · simp [h1]

/-- Monotonicity of the progressive threshold update map. -/
theorem progressiveSuccessor_monotone (S : ThreshSyDS V) [DecidableRel S.graph.Adj] :
    Monotone S.progressiveSuccessor := by
  intro C₁ C₂ h v
  simp only [progressiveSuccessor]
  cases hc1 : C₁ v
  · simp only [Bool.false_or]
    by_cases h1 : S.threshold v ≤ S.activeCount C₁ v
    · have h2 : S.threshold v ≤ S.activeCount C₂ v := h1.trans (S.activeCount_mono h v)
      simp [h1, h2]
    · simp [h1]
  · have hc2 : C₂ v = true := Bool.eq_true_of_true_le (hc1 ▸ h v)
    simp [hc2]

/-- The progressive update map is inflationary: `C ≤ progressiveSuccessor C`. -/
theorem le_progressiveSuccessor (S : ThreshSyDS V) [DecidableRel S.graph.Adj] (C : V → Bool) :
    C ≤ S.progressiveSuccessor C := by
  intro v
  simp only [progressiveSuccessor]
  cases C v <;> simp

/-- A constant-`1` vertex always updates to state `1` (`main.tex:297`). -/
theorem successor_of_isConstantOne (S : ThreshSyDS V) [DecidableRel S.graph.Adj] {v : V}
    (hv : S.IsConstantOne v) (C : V → Bool) : S.successor C v = true := by
  rw [IsConstantOne] at hv
  simp [successor, hv]

/-- A vertex with threshold exceeding `deg(v) + 1` (in particular a constant-`0` vertex) always
updates to state `0` (`main.tex:297`). -/
theorem successor_of_gt_deg_add_one (S : ThreshSyDS V) [DecidableRel S.graph.Adj] {v : V}
    (hv : S.graph.degree v + 1 < S.threshold v) (C : V → Bool) : S.successor C v = false := by
  simp only [successor, decide_eq_false_iff_not, not_le]
  calc S.activeCount C v ≤ (S.closedNbhd v).card := Finset.card_filter_le _ _
    _ = S.graph.degree v + 1 := S.card_closedNbhd v
    _ < S.threshold v := hv

/-- A constant-`0` vertex always updates to state `0` (`main.tex:297`). -/
theorem successor_of_isConstantZero (S : ThreshSyDS V) [DecidableRel S.graph.Adj] {v : V}
    (hv : S.IsConstantZero v) (C : V → Bool) : S.successor C v = false :=
  S.successor_of_gt_deg_add_one (by rw [hv]; omega) C

/-- When `S` has no constant-`1` vertices, the all-zeros configuration is a fixed point
(`main.tex:302`). -/
theorem zero_isFixedPoint_of_pos_thresholds (S : ThreshSyDS V) [DecidableRel S.graph.Adj]
    (hpos : ∀ v : V, 0 < S.threshold v) : S.IsFixedPoint (fun _ => false) := by
  rw [isFixedPoint_iff]
  intro v
  have hcnt : S.activeCount (fun _ => false) v = 0 := by simp [activeCount]
  rw [hcnt]
  have := hpos v
  simp only [Bool.false_eq_true, false_iff, not_le]
  exact this

end Undirected

end ThreshSyDS

/-! ### Abstract Directed `(Bool, Thresh)`-SyDS -/

/-- A directed Boolean threshold synchronous dynamical system `(G, τ)` on vertex type `V`
(`main.tex:278-281`). -/
@[ext]
structure DirThreshSyDS (V : Type*) where
  /-- The underlying directed graph `G_S`. -/
  digraph : Digraph V
  /-- Integer threshold `τ_v ≥ 0` assigned to each vertex `v`. -/
  threshold : V → ℕ

namespace DirThreshSyDS

section Directed

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The closed in-neighborhood `N⁻(v) = {v} ∪ {u : Adj u v}` of `v` (`main.tex:278-280`). -/
@[expose]
def closedInNbhd (S : DirThreshSyDS V) [DecidableRel S.digraph.Adj] (v : V) : Finset V :=
  Finset.univ.filter fun u => u = v ∨ S.digraph.Adj u v

/-- Membership in `closedInNbhd`. -/
theorem mem_closedInNbhd (S : DirThreshSyDS V) [DecidableRel S.digraph.Adj] {u v : V} :
    u ∈ S.closedInNbhd v ↔ u = v ∨ S.digraph.Adj u v := by
  simp [closedInNbhd]

/-- Number of state-`1` vertices in the closed in-neighborhood of `v` under `C`. -/
@[expose]
def activeInCount (S : DirThreshSyDS V) [DecidableRel S.digraph.Adj] (C : V → Bool) (v : V) : ℕ :=
  ((S.closedInNbhd v).filter fun u => C u = true).card

/-- One synchronous step of a directed `(Bool, Thresh)`-SyDS (`main.tex:278-280`). -/
@[expose]
def successor (S : DirThreshSyDS V) [DecidableRel S.digraph.Adj] (C : V → Bool) : V → Bool :=
  fun v => decide (S.threshold v ≤ S.activeInCount C v)

/-- Active in-neighbor count equals the cardinality of the filtered closed in-neighborhood. -/
theorem activeInCount_eq_card_filter (S : DirThreshSyDS V) [DecidableRel S.digraph.Adj]
    (C : V → Bool) (v : V) :
    S.activeInCount C v = ((S.closedInNbhd v).filter fun u => C u = true).card := rfl

/-- Evaluation of directed `S.successor C` at a vertex `v`. -/
theorem successor_apply (S : DirThreshSyDS V) [DecidableRel S.digraph.Adj] (C : V → Bool) (v : V) :
    S.successor C v = decide (S.threshold v ≤ S.activeInCount C v) := rfl

/-- `C` is a fixed point of directed SyDS `S`. -/
@[expose]
def IsFixedPoint (S : DirThreshSyDS V) [DecidableRel S.digraph.Adj] (C : V → Bool) : Prop :=
  S.successor C = C

/-- `C` is a nontrivial fixed point of directed SyDS `S`. -/
@[expose]
def IsNontrivialFixedPoint (S : DirThreshSyDS V) [DecidableRel S.digraph.Adj] (C : V → Bool) :
    Prop :=
  S.IsFixedPoint C ∧ IsNontrivial C

/-- `C` is a nontrivial minimum fixed point of directed SyDS `S`. -/
@[expose]
def IsNontrivialMinFixedPoint (S : DirThreshSyDS V) [DecidableRel S.digraph.Adj] (C : V → Bool) :
    Prop :=
  S.IsNontrivialFixedPoint C ∧ ∀ C', S.IsNontrivialFixedPoint C' →
    hammingWeight C ≤ hammingWeight C'

/-- `S` has at least one threshold-`0` vertex. -/
@[expose]
def HasZeroThreshold (S : DirThreshSyDS V) : Prop :=
  ∃ v : V, S.threshold v = 0

/-- Pointwise characterization of directed `IsFixedPoint`. -/
theorem isFixedPoint_iff (S : DirThreshSyDS V) [DecidableRel S.digraph.Adj] (C : V → Bool) :
    S.IsFixedPoint C ↔ ∀ v : V, C v = true ↔ S.threshold v ≤ S.activeInCount C v := by
  constructor
  · intro h v
    have hv : S.successor C v = C v := congrFun h v
    rw [← hv]
    simp [successor]
  · intro h
    funext v
    cases hc : C v
    · simp only [successor, decide_eq_false_iff_not]
      intro hle
      have := (h v).2 hle
      simp [hc] at this
    · simp only [successor, decide_eq_true_eq]
      exact (h v).1 hc

/-- `activeInCount` is monotone in the configuration. -/
@[gcongr]
theorem activeInCount_mono (S : DirThreshSyDS V) [DecidableRel S.digraph.Adj] {C₁ C₂ : V → Bool}
    (h : C₁ ≤ C₂) (v : V) : S.activeInCount C₁ v ≤ S.activeInCount C₂ v := by
  apply Finset.card_le_card
  intro u hu
  simp only [Finset.mem_filter] at hu ⊢
  refine ⟨hu.1, ?_⟩
  have hu' := h u
  rw [hu.2] at hu'
  exact Bool.eq_true_of_true_le hu'

/-- Directed monotonicity (**Observation 5.1**, `main.tex:477-479`). -/
theorem successor_monotone (S : DirThreshSyDS V) [DecidableRel S.digraph.Adj] :
    Monotone S.successor := by
  intro C₁ C₂ h v
  simp only [successor]
  by_cases h1 : S.threshold v ≤ S.activeInCount C₁ v
  · have h2 : S.threshold v ≤ S.activeInCount C₂ v := h1.trans (S.activeInCount_mono h v)
    simp [h1, h2]
  · simp [h1]

end Directed

end DirThreshSyDS

/-! ### Monotone Fixed-Point Iteration on Finite Boolean Lattices -/

section MonotoneIteration

variable {V : Type*}

/-- Iterating a monotone operator preserves pointwise order. -/
theorem monotone_iterate {F : (V → Bool) → (V → Bool)} (hF : Monotone F) (k : ℕ) :
    Monotone (F^[k]) := by
  induction k with
  | zero => exact monotone_id
  | succ k ih =>
    intro C₁ C₂ h
    simpa only [Function.iterate_succ_apply'] using hF (ih h)

/-- If `C ≤ F C` and `F` is monotone, the iterates `F^[k] C` are nondecreasing. -/
private theorem iterate_le_iterate_succ {F : (V → Bool) → (V → Bool)} (hF : Monotone F)
    {C : V → Bool} (hC : C ≤ F C) (k : ℕ) : F^[k] C ≤ F^[k + 1] C := by
  simpa only [Function.iterate_succ_apply] using monotone_iterate hF k hC

/-- If `C ≤ F C` and `F` is monotone, `C ≤ F^[k] C` for every `k`. -/
theorem le_iterate_of_le {F : (V → Bool) → (V → Bool)} (hF : Monotone F) {C : V → Bool}
    (hC : C ≤ F C) (k : ℕ) : C ≤ F^[k] C := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (iterate_le_iterate_succ hF hC k)

/-- Once an iterate repeats, all subsequent iterates stay equal. -/
theorem iterate_eq_of_fixed_at {F : (V → Bool) → (V → Bool)} {C : V → Bool} {i : ℕ}
    (hi : F^[i + 1] C = F^[i] C) (k : ℕ) (hk : i ≤ k) : F^[k] C = F^[i] C := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', ih (by omega),
      ← Function.iterate_succ_apply' F, hi]

/-- Every fixed point `D ≥ C` dominates every iterate `F^[k] C`. -/
theorem iterate_le_of_isFixedPoint {F : (V → Bool) → (V → Bool)} (hF : Monotone F) {C D : V → Bool}
    (hCD : C ≤ D) (hD : F D = D) (k : ℕ) : F^[k] C ≤ D := by
  have hfix : F^[k] D = D := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hD]
  exact hfix ▸ monotone_iterate hF k hCD

/-- Dual: if `F C ≤ C` and `F` is monotone, the iterates are nonincreasing. -/
private theorem iterate_succ_le_iterate {F : (V → Bool) → (V → Bool)} (hF : Monotone F)
    {C : V → Bool} (hC : F C ≤ C) (k : ℕ) : F^[k + 1] C ≤ F^[k] C := by
  simpa only [Function.iterate_succ_apply] using monotone_iterate hF k hC

/-- Dual: every fixed point `D ≤ C` is dominated by every iterate `F^[k] C`. -/
theorem le_iterate_of_isFixedPoint {F : (V → Bool) → (V → Bool)} (hF : Monotone F) {C D : V → Bool}
    (hDC : D ≤ C) (hD : F D = D) (k : ℕ) : D ≤ F^[k] C := by
  have hfix : F^[k] D = D := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hD]
  exact hfix ▸ monotone_iterate hF k hDC

section Finite

variable [Fintype V]

/-- If `C ≤ F C` and `F` is monotone on `V → Bool`, then `F^[Fintype.card V] C` is a fixed point
of `F`. -/
theorem iterate_isFixedPoint_of_le {F : (V → Bool) → (V → Bool)} (hF : Monotone F) {C : V → Bool}
    (hC : C ≤ F C) : F (F^[Fintype.card V] C) = F^[Fintype.card V] C := by
  by_contra hne
  have hstrict : ∀ i ≤ Fintype.card V, F^[i] C < F^[i + 1] C := by
    intro i hi
    refine lt_of_le_of_ne (iterate_le_iterate_succ hF hC i) ?_
    intro heq
    have h1 := iterate_eq_of_fixed_at heq.symm (Fintype.card V) hi
    have h2 := iterate_eq_of_fixed_at heq.symm (Fintype.card V + 1) (by omega)
    rw [Function.iterate_succ_apply'] at h2
    exact hne (h2.trans h1.symm)
  have hhw : ∀ i ≤ Fintype.card V + 1, hammingWeight C + i ≤ hammingWeight (F^[i] C) := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have hlt := hammingWeight_lt_of_lt (hstrict i (by omega))
      have := ih (by omega)
      omega
  have htop := hhw (Fintype.card V + 1) le_rfl
  have hle := hammingWeight_le_card (F^[Fintype.card V + 1] C)
  omega

/-- Dual: if `F C ≤ C` and `F` is monotone, `F^[Fintype.card V] C` is a fixed point of `F`. -/
theorem iterate_isFixedPoint_of_ge {F : (V → Bool) → (V → Bool)} (hF : Monotone F) {C : V → Bool}
    (hC : F C ≤ C) : F (F^[Fintype.card V] C) = F^[Fintype.card V] C := by
  by_contra hne
  have hstrict : ∀ i ≤ Fintype.card V, F^[i + 1] C < F^[i] C := by
    intro i hi
    refine lt_of_le_of_ne (iterate_succ_le_iterate hF hC i) ?_
    intro heq
    have h1 := iterate_eq_of_fixed_at heq (Fintype.card V) hi
    have h2 := iterate_eq_of_fixed_at heq (Fintype.card V + 1) (by omega)
    rw [Function.iterate_succ_apply'] at h2
    exact hne (h2.trans h1.symm)
  have hhw : ∀ i ≤ Fintype.card V + 1, hammingWeight (F^[i] C) + i ≤ hammingWeight C := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have hlt := hammingWeight_lt_of_lt (hstrict i (by omega))
      have := ih (by omega)
      omega
  have hbot := hhw (Fintype.card V + 1) le_rfl
  have hle := hammingWeight_le_card C
  omega

/-- **Greatest fixed point characterization (`main.tex:648`)**: starting from the all-ones
configuration `1^n` reaches the greatest fixed point in at most `|V|` steps, so a nontrivial fixed
point exists iff this greatest fixed point is nontrivial. -/
theorem exists_nontrivialFixedPoint_iff_greatest [DecidableEq V] (S : ThreshSyDS V)
    [DecidableRel S.graph.Adj] :
    (∃ C, S.IsNontrivialFixedPoint C) ↔
      IsNontrivial (S.successor^[Fintype.card V] (fun _ => true)) := by
  have hle : S.successor (fun _ => true) ≤ (fun _ => true) := fun _ => Bool.le_true _
  have hfp : S.IsFixedPoint (S.successor^[Fintype.card V] (fun _ => true)) :=
    iterate_isFixedPoint_of_ge S.successor_monotone hle
  constructor
  · rintro ⟨C, hCfp, hCnt⟩
    have hCle : C ≤ S.successor^[Fintype.card V] (fun _ => true) :=
      le_iterate_of_isFixedPoint S.successor_monotone (fun _ => Bool.le_true _) hCfp _
    exact hCnt.trans (hammingWeight_mono hCle)
  · intro hnt
    exact ⟨S.successor^[Fintype.card V] (fun _ => true), hfp, hnt⟩

end Finite

end MonotoneIteration

/-! ### Encoded Complexity Carriers (`SyDSInstance`, `NMinFPEInstance`) -/

/-- An encoded `(Bool, Thresh)`-SyDS instance: a `Cslib.Complexity.Graph` paired with a list of
vertex thresholds aligned with `graph.vertices` via `Cslib.Complexity.colorOf`. -/
@[ext]
structure SyDSInstance where
  /-- The underlying graph (vertex list and edge list). -/
  graph : Cslib.Complexity.Graph
  /-- Threshold values parallel to `graph.vertices`. -/
  thresholds : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- An instance `(syds, q)` of the decision problem `NMIN-FPE` (`main.tex:317-324`). -/
@[ext]
structure NMinFPEInstance where
  /-- The threshold synchronous dynamical system `S`. -/
  syds : SyDSInstance
  /-- Upper bound `q` on the Hamming weight of a nontrivial fixed point. -/
  q : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `SyDSInstance`, matching `Cslib.Complexity.encColoredGraph`. -/
@[expose]
def encSyDS : SyDSInstance ↪ List Bool :=
  ⟨fun S => encPair encGraph (encList encNat) (S.graph, S.thresholds), fun S₁ S₂ h => by
    have h' := (encPair encGraph (encList encNat)).injective h
    cases S₁; cases S₂; simp_all⟩

/-- Binary encoding of `NMinFPEInstance` as `(syds, q)`. -/
@[expose]
def encNMinFPE : NMinFPEInstance ↪ List Bool :=
  ⟨fun x => encPair encSyDS encNat (x.syds, x.q), fun x₁ x₂ h => by
    have h' := (encPair encSyDS encNat).injective h
    cases x₁; cases x₂; simp_all⟩

theorem encSyDS_apply (S : SyDSInstance) :
    encSyDS S = encPair encGraph (encList encNat) (S.graph, S.thresholds) :=
  rfl

theorem encNMinFPE_apply (x : NMinFPEInstance) :
    encNMinFPE x = encPair encSyDS encNat (x.syds, x.q) :=
  rfl

private theorem computableInDegree_sydsFields :
    ComputableInDegree (fun S : SyDSInstance => (S.graph, S.thresholds))
      encSyDS (encPair encGraph (encList encNat)) 1 1 :=
  ComputableInDegree.of_eq fun _ => rfl

private theorem computableInDegree_nminfpeFields :
    ComputableInDegree (fun x : NMinFPEInstance => (x.syds, x.q))
      encNMinFPE (encPair encSyDS encNat) 1 1 :=
  ComputableInDegree.of_eq fun _ => rfl

/-- Projecting `SyDSInstance.graph` is polynomial-time. -/
@[fun_prop]
theorem encSyDS_graph_polyTime {γ : Type} {encIn : γ ↪ List Bool} {g : γ → SyDSInstance}
    (h : ComputableInPolyTime g encIn encSyDS) :
    ComputableInPolyTime (fun a => (g a).graph) encIn encGraph :=
  (ComputableInDegree.fst' computableInDegree_sydsFields).computableInPolyTime.comp h

/-- Projecting `SyDSInstance.thresholds` is polynomial-time. -/
@[fun_prop]
theorem encSyDS_thresholds_polyTime {γ : Type} {encIn : γ ↪ List Bool} {g : γ → SyDSInstance}
    (h : ComputableInPolyTime g encIn encSyDS) :
    ComputableInPolyTime (fun a => (g a).thresholds) encIn (encList encNat) :=
  (ComputableInDegree.snd' computableInDegree_sydsFields).computableInPolyTime.comp h

/-- Constructing a `SyDSInstance` is polynomial-time. -/
@[fun_prop]
theorem encSyDS_mk_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {graph : γ → Cslib.Complexity.Graph} {thresholds : γ → List ℕ}
    (hg : ComputableInPolyTime graph encIn encGraph)
    (ht : ComputableInPolyTime thresholds encIn (encList encNat)) :
    ComputableInPolyTime (fun a => (⟨graph a, thresholds a⟩ : SyDSInstance)) encIn encSyDS :=
  (hg.prod ht).of_enc_eq fun _ => rfl

/-- Projecting `NMinFPEInstance.syds` is polynomial-time. -/
@[fun_prop]
theorem encNMinFPE_syds_polyTime {γ : Type} {encIn : γ ↪ List Bool} {g : γ → NMinFPEInstance}
    (h : ComputableInPolyTime g encIn encNMinFPE) :
    ComputableInPolyTime (fun a => (g a).syds) encIn encSyDS :=
  (ComputableInDegree.fst' computableInDegree_nminfpeFields).computableInPolyTime.comp h

/-- Projecting `NMinFPEInstance.q` is polynomial-time. -/
@[fun_prop]
theorem encNMinFPE_q_polyTime {γ : Type} {encIn : γ ↪ List Bool} {g : γ → NMinFPEInstance}
    (h : ComputableInPolyTime g encIn encNMinFPE) :
    ComputableInPolyTime (fun a => (g a).q) encIn encNat :=
  (ComputableInDegree.snd' computableInDegree_nminfpeFields).computableInPolyTime.comp h

/-- Constructing an `NMinFPEInstance` is polynomial-time. -/
@[fun_prop]
theorem encNMinFPE_mk_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {syds : γ → SyDSInstance} {q : γ → ℕ}
    (hs : ComputableInPolyTime syds encIn encSyDS)
    (hq : ComputableInPolyTime q encIn encNat) :
    ComputableInPolyTime (fun a => (⟨syds a, q a⟩ : NMinFPEInstance)) encIn encNMinFPE :=
  (hs.prod hq).of_enc_eq fun _ => rfl

namespace SyDSInstance

/-- The threshold assigned to vertex `v` in `S`. -/
@[expose]
def threshOf (S : SyDSInstance) (v : ℕ) : ℕ :=
  colorOf S.graph S.thresholds v

/-- `threshOf` delegates to `colorOf` on the vertex list and threshold table. -/
theorem threshOf_eq_colorOf (S : SyDSInstance) (v : ℕ) :
    S.threshOf v = colorOf S.graph S.thresholds v := rfl

/-- The number of distinct declared vertices `n = |V(G_S)|`. -/
@[expose]
def numVertices (S : SyDSInstance) : ℕ :=
  S.graph.distinctVertices.length

/-- `numVertices` equals `S.graph.distinctVertices.length`. -/
theorem numVertices_eq (S : SyDSInstance) :
    S.numVertices = S.graph.distinctVertices.length := rfl

/-- The undirected `ThreshSyDS` represented by `S` on its declared vertices. -/
@[expose]
def toThreshSyDS (S : SyDSInstance) : ThreshSyDS {v // v ∈ S.graph.vertices} where
  graph := S.graph.induced
  threshold v := S.threshOf v.1

/-- Underlying graph of `S.toThreshSyDS` is `S.graph.induced`. -/
theorem toThreshSyDS_graph (S : SyDSInstance) :
    S.toThreshSyDS.graph = S.graph.induced := rfl

/-- Threshold of `v` in `S.toThreshSyDS` is `S.threshOf v.1`. -/
theorem toThreshSyDS_threshold (S : SyDSInstance) (v : {v // v ∈ S.graph.vertices}) :
    S.toThreshSyDS.threshold v = S.threshOf v.1 := rfl

/-- Decidability of undirected adjacency on declared vertices of `S.toThreshSyDS`. -/
instance instDecidableRelToThreshAdj (S : SyDSInstance) :
    DecidableRel S.toThreshSyDS.graph.Adj :=
  S.graph.instDecidableRelInducedAdj

/-- Executable directed adjacency test on `S.graph`. -/
@[expose]
def dirAdjBool (G : Cslib.Complexity.Graph) (u v : ℕ) : Bool :=
  decide (u ∈ G.vertices) && decide (v ∈ G.vertices) &&
    G.edges.any fun e => decide (e = (u, v))

/-- `dirAdjBool` decides `Graph.DirAdj`. -/
theorem dirAdjBool_eq_true_iff (G : Cslib.Complexity.Graph) (u v : ℕ) :
    dirAdjBool G u v = true ↔ G.DirAdj u v := by
  simp [dirAdjBool, Cslib.Complexity.Graph.DirAdj, and_assoc]

/-- The directed `DirThreshSyDS` represented by `S` on its declared vertices. -/
@[expose]
def toDirThreshSyDS (S : SyDSInstance) : DirThreshSyDS {v // v ∈ S.graph.vertices} where
  digraph := ⟨fun u v => S.graph.DirAdj u.1 v.1⟩
  threshold v := S.threshOf v.1

/-- Decidability of directed adjacency on declared vertices. -/
instance instDecidableRelToDirAdj (S : SyDSInstance) :
    DecidableRel S.toDirThreshSyDS.digraph.Adj := fun u v =>
  decidable_of_iff (dirAdjBool S.graph u.1 v.1 = true) (dirAdjBool_eq_true_iff S.graph u.1 v.1)

/-- Convert a list of active vertex identifiers into a configuration on `S`. -/
@[expose]
def configOfList (S : SyDSInstance) (active : List ℕ) : {v // v ∈ S.graph.vertices} → Bool :=
  fun v => decide (v.1 ∈ active)

/-- Convert a bit mask aligned with `S.graph.distinctVertices` into a configuration on `S`. -/
@[expose]
def configOfBits (S : SyDSInstance) (bits : List Bool) : {v // v ∈ S.graph.vertices} → Bool :=
  fun v => bits.getD (S.graph.distinctVertices.idxOf v.1) false

/-- Convert a configuration on `S` into a bit mask aligned with `S.graph.distinctVertices`. -/
@[expose]
def bitsOfConfig (S : SyDSInstance) (C : {v // v ∈ S.graph.vertices} → Bool) : List Bool :=
  (List.finRange S.graph.distinctVertices.length).map fun i => C (S.graph.vertexEquiv i)

/-- `configOfBits` at position `i` of `distinctVertices` reads `bits.getD i false`. -/
theorem configOfBits_vertexEquiv (S : SyDSInstance) (bits : List Bool)
    (i : Fin S.graph.distinctVertices.length) :
    S.configOfBits bits (S.graph.vertexEquiv i) = bits.getD i.1 false := by
  simp only [configOfBits, Cslib.Complexity.Graph.vertexEquiv_apply]
  have hlt : i.1 < S.graph.distinctVertices.length := i.2
  rw [List.getD_eq_getElem _ _ hlt, S.graph.nodup_distinctVertices.idxOf_getElem]

/-- `configOfBits` is a left inverse to `bitsOfConfig`. -/
theorem configOfBits_bitsOfConfig (S : SyDSInstance)
    (C : {v // v ∈ S.graph.vertices} → Bool) :
    S.configOfBits (S.bitsOfConfig C) = C := by
  funext v
  obtain ⟨i, rfl⟩ := S.graph.vertexEquiv.surjective v
  rw [configOfBits_vertexEquiv]
  simp [bitsOfConfig, List.getD_eq_getElem?_getD, i.2]

/-- Length of `bitsOfConfig` equals `numVertices`. -/
theorem length_bitsOfConfig (S : SyDSInstance) (C : {v // v ∈ S.graph.vertices} → Bool) :
    (S.bitsOfConfig C).length = S.numVertices := by
  simp [bitsOfConfig, numVertices]

/-- Entry `i` of `S.bitsOfConfig C` is `C (S.graph.vertexEquiv ⟨i, _⟩)`. -/
theorem getElem_bitsOfConfig (S : SyDSInstance) (C : {v // v ∈ S.graph.vertices} → Bool)
    (i : ℕ) (hi : i < (S.bitsOfConfig C).length) :
    (S.bitsOfConfig C)[i] =
      C (S.graph.vertexEquiv ⟨i, by simpa [length_bitsOfConfig, numVertices] using hi⟩) := by
  simp [bitsOfConfig]

/-- Hamming weight of `configOfBits` equals `bits.count true` when `bits.length = numVertices`. -/
theorem hammingWeight_configOfBits (S : SyDSInstance) {bits : List Bool}
    (hlen : bits.length = S.numVertices) :
    hammingWeight (S.configOfBits bits) = bits.count true := by
  have h1 := hammingWeight_comp_equiv S.graph.vertexEquiv (S.configOfBits bits)
  rw [← h1]
  unfold hammingWeight
  have hfilt : (Finset.univ.filter fun i : Fin S.graph.distinctVertices.length =>
      (S.configOfBits bits ∘ S.graph.vertexEquiv) i = true) =
      (Finset.univ.filter fun i : Fin S.graph.distinctVertices.length =>
        bits.getD i.1 false = true) := by
    ext i
    simp [Function.comp_apply, configOfBits_vertexEquiv]
  rw [hfilt]
  have hlen' : bits.length = S.graph.distinctVertices.length := hlen
  have hcard : (Finset.univ.filter fun i : Fin S.graph.distinctVertices.length =>
      bits.getD i.1 false = true).card =
      (List.finRange S.graph.distinctVertices.length).countP (fun i => bits.getD i.1 false) := by
    rw [List.countP_eq_length_filter]
    have hnd : ((List.finRange S.graph.distinctVertices.length).filter
        fun i => bits.getD i.1 false).Nodup := (List.nodup_finRange _).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext i
    simp
  rw [hcard, List.count_eq_countP]
  have hmap : (List.finRange S.graph.distinctVertices.length).map
      (fun i => bits.getD i.1 false) = bits := by
    refine List.ext_getElem (by simp [hlen']) fun i hi₁ hi₂ => ?_
    simp [List.getD_eq_getElem?_getD, hi₂]
  conv_rhs => rw [← hmap]
  rw [List.countP_map]
  refine List.countP_congr fun i _ => ?_
  simp

/-- Hamming weight of `configOfList` equals counting active entries in `distinctVertices`. -/
theorem hammingWeight_configOfList (S : SyDSInstance) (active : List ℕ) :
    hammingWeight (S.configOfList active) =
      S.graph.distinctVertices.countP fun v => decide (v ∈ active) := by
  have h1 := hammingWeight_comp_equiv S.graph.vertexEquiv (S.configOfList active)
  rw [← h1]
  unfold hammingWeight
  rw [List.countP_eq_length_filter]
  have hnd : (S.graph.distinctVertices.filter fun v => decide (v ∈ active)).Nodup :=
    S.graph.nodup_distinctVertices.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun i _ => (S.graph.vertexEquiv i : ℕ)) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, Function.comp_apply, configOfList,
      decide_eq_true_eq, true_and] at hi
    simp only [List.mem_toFinset, List.mem_filter, Cslib.Complexity.Graph.mem_distinctVertices,
      decide_eq_true_eq]
    exact ⟨(S.graph.vertexEquiv i).2, hi⟩
  · intro i _ j _ hij
    exact S.graph.vertexEquiv.injective (Subtype.ext hij)
  · intro v hv
    simp only [List.mem_toFinset, List.mem_filter, Cslib.Complexity.Graph.mem_distinctVertices,
      decide_eq_true_eq] at hv
    refine ⟨S.graph.vertexEquiv.symm ⟨v, hv.1⟩, ?_, ?_⟩
    · simp [configOfList, hv.2]
    · simp

/-- `S` has at least one nontrivial undirected fixed point. -/
@[expose]
def HasNontrivialFixedPoint (S : SyDSInstance) : Prop :=
  ∃ C, S.toThreshSyDS.IsNontrivialFixedPoint C

/-- Characterization of `SyDSInstance.HasNontrivialFixedPoint`. -/
theorem hasNontrivialFixedPoint_iff (S : SyDSInstance) :
    S.HasNontrivialFixedPoint ↔ ∃ C, S.toThreshSyDS.IsNontrivialFixedPoint C := Iff.rfl

/-- `S` has a zero-threshold vertex among its declared vertices. -/
@[expose]
def HasZeroThreshold (S : SyDSInstance) : Prop :=
  S.toThreshSyDS.HasZeroThreshold

/-- Number of distinct declared vertices of `S` with threshold strictly greater than `1`. -/
@[expose]
def numHighThresh (S : SyDSInstance) : ℕ :=
  (S.graph.distinctVertices.filter fun v => decide (1 < S.threshOf v)).length

/-- Characterization of `SyDSInstance.numHighThresh`. -/
theorem numHighThresh_eq (S : SyDSInstance) :
    S.numHighThresh =
      (S.graph.distinctVertices.filter fun v => decide (1 < S.threshOf v)).length := rfl

/-- Length bound: `distinctVertices.length ≤ (encSyDS S).length`. -/
theorem length_distinctVertices_le_encSyDS (S : SyDSInstance) :
    S.graph.distinctVertices.length ≤ (encSyDS S).length := by
  have h := S.graph.length_distinctVertices_le
  enc_len [encSyDS_apply]

/-! ### Executable Polynomial-Time SyDS Transition and Evolution -/

/-- Executable active-neighbor count in an undirected `SyDSInstance` for a bit mask `cfg`. -/
@[expose]
def activeCountBits (S : SyDSInstance) (cfg : List Bool) (v : ℕ) : ℕ :=
  (List.range S.graph.distinctVertices.length).countP fun j =>
    let u := S.graph.distinctVertices.getD j 0
    cfg.getD j false && (decide (u = v) || S.graph.adjBool u v)

/-- Executable active in-neighbor count in a directed `SyDSInstance` for a bit mask `cfg`. -/
@[expose]
def activeInCountBits (S : SyDSInstance) (cfg : List Bool) (v : ℕ) : ℕ :=
  (List.range S.graph.distinctVertices.length).countP fun j =>
    let u := S.graph.distinctVertices.getD j 0
    cfg.getD j false && (decide (u = v) || dirAdjBool S.graph u v)

/-- Executable one-step undirected transition on bit masks. -/
@[expose]
def stepUndir (S : SyDSInstance) (cfg : List Bool) : List Bool :=
  S.graph.distinctVertices.map fun v =>
    decide (S.threshOf v ≤ S.activeCountBits cfg v)

/-- Executable one-step progressive transition on bit masks. -/
@[expose]
def stepProg (S : SyDSInstance) (cfg : List Bool) : List Bool :=
  (List.range S.graph.distinctVertices.length).map fun i =>
    let v := S.graph.distinctVertices.getD i 0
    cfg.getD i false || decide (S.threshOf v ≤ S.activeCountBits cfg v)

/-- Executable one-step directed transition on bit masks. -/
@[expose]
def stepDir (S : SyDSInstance) (cfg : List Bool) : List Bool :=
  S.graph.distinctVertices.map fun v =>
    decide (S.threshOf v ≤ S.activeInCountBits cfg v)

/-- Evolve an undirected `SyDSInstance` for `n = numVertices` synchronous steps. -/
@[expose]
def evolveUndir (S : SyDSInstance) (init : List Bool) : List Bool :=
  (S.stepUndir)^[S.graph.distinctVertices.length] init

/-- Evolve a progressive `SyDSInstance` for `n = numVertices` synchronous steps. -/
@[expose]
def evolveProg (S : SyDSInstance) (init : List Bool) : List Bool :=
  (S.stepProg)^[S.graph.distinctVertices.length] init

/-- Evolve a directed `SyDSInstance` for `n = numVertices` synchronous steps. -/
@[expose]
def evolveDir (S : SyDSInstance) (init : List Bool) : List Bool :=
  (S.stepDir)^[S.graph.distinctVertices.length] init

/-- Singleton bit mask with only position `i` set to `true`. -/
@[expose]
def singletonBits (n i : ℕ) : List Bool :=
  (List.range n).map fun j => decide (j = i)

theorem length_stepUndir (S : SyDSInstance) (cfg : List Bool) :
    (S.stepUndir cfg).length = S.numVertices := by
  simp [stepUndir, numVertices]

theorem length_stepProg (S : SyDSInstance) (cfg : List Bool) :
    (S.stepProg cfg).length = S.numVertices := by
  simp [stepProg, numVertices]

theorem length_stepDir (S : SyDSInstance) (cfg : List Bool) :
    (S.stepDir cfg).length = S.numVertices := by
  simp [stepDir, numVertices]

theorem length_singletonBits (n i : ℕ) : (singletonBits n i).length = n := by
  simp [singletonBits]

theorem getD_singletonBits (n i j : ℕ) (hj : j < n) :
    (singletonBits n i).getD j false = decide (j = i) := by
  simp [singletonBits, List.getD_eq_getElem?_getD, hj]

/-- Decoding `singletonBits n i` produces the singleton indicator configuration at vertex `i`. -/
theorem configOfBits_singletonBits (S : SyDSInstance) {i : ℕ}
    (hi : i < S.graph.distinctVertices.length) :
    S.configOfBits (singletonBits S.graph.distinctVertices.length i) =
      fun u => decide (u = S.graph.vertexEquiv ⟨i, hi⟩) := by
  funext u
  let j := S.graph.vertexEquiv.symm u
  have hu : S.graph.vertexEquiv j = u := S.graph.vertexEquiv.apply_symm_apply u
  rw [← hu, S.configOfBits_vertexEquiv, getD_singletonBits _ _ _ j.2]
  by_cases hji : j.1 = i
  · have hj_eq : j = ⟨i, hi⟩ := Fin.ext hji
    simp [hj_eq]
  · have hj_ne : j ≠ ⟨i, hi⟩ := fun h => hji (congrArg Fin.val h)
    simp [hji, S.graph.vertexEquiv.injective.ne hj_ne]

theorem length_evolveUndir (S : SyDSInstance) {init : List Bool}
    (hinit : init.length = S.numVertices) : (S.evolveUndir init).length = S.numVertices := by
  unfold evolveUndir
  generalize S.graph.distinctVertices.length = k
  induction k with
  | zero => exact hinit
  | succ k _ => rw [Function.iterate_succ_apply']; exact S.length_stepUndir _

theorem length_evolveProg (S : SyDSInstance) {init : List Bool}
    (hinit : init.length = S.numVertices) : (S.evolveProg init).length = S.numVertices := by
  unfold evolveProg
  generalize S.graph.distinctVertices.length = k
  induction k with
  | zero => exact hinit
  | succ k _ => rw [Function.iterate_succ_apply']; exact S.length_stepProg _

theorem length_evolveDir (S : SyDSInstance) {init : List Bool}
    (hinit : init.length = S.numVertices) : (S.evolveDir init).length = S.numVertices := by
  unfold evolveDir
  generalize S.graph.distinctVertices.length = k
  induction k with
  | zero => exact hinit
  | succ k _ => rw [Function.iterate_succ_apply']; exact S.length_stepDir _

/-- `activeCountBits` matches `toThreshSyDS.activeCount` on `configOfBits`. -/
theorem activeCountBits_eq (S : SyDSInstance) (cfg : List Bool)
    (v : {v // v ∈ S.graph.vertices}) :
    S.activeCountBits cfg v.1 = S.toThreshSyDS.activeCount (S.configOfBits cfg) v := by
  unfold activeCountBits ThreshSyDS.activeCount
  rw [List.countP_eq_length_filter]
  have hnd : ((List.range S.graph.distinctVertices.length).filter fun j =>
      let u := S.graph.distinctVertices.getD j 0
      cfg.getD j false && (decide (u = v.1) || S.graph.adjBool u v.1)).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun j hj => S.graph.vertexEquiv ⟨j, by
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hj
      exact hj.1⟩) ?_ ?_ ?_
  · intro j hj
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, Cslib.Complexity.Graph.adjBool_eq_true_iff] at hj
    simp only [Finset.mem_filter, ThreshSyDS.mem_closedNbhd, toThreshSyDS,
      Cslib.Complexity.Graph.induced_adj]
    refine ⟨?_, ?_⟩
    · rcases hj.2.2 with heq | hadj
      · left
        exact Subtype.ext (by rw [Cslib.Complexity.Graph.vertexEquiv_apply]; exact heq)
      · right
        rw [Cslib.Complexity.Graph.vertexEquiv_apply]
        exact hadj
    · rw [configOfBits_vertexEquiv]
      exact hj.2.1
  · intro j₁ hj₁ j₂ hj₂ h
    have hinj := S.graph.vertexEquiv.injective h
    exact congrArg Fin.val hinj
  · intro u hu
    simp only [Finset.mem_filter, ThreshSyDS.mem_closedNbhd, toThreshSyDS,
      Cslib.Complexity.Graph.induced_adj] at hu
    let i := S.graph.vertexEquiv.symm u
    have hi_eq : S.graph.vertexEquiv i = u := S.graph.vertexEquiv.apply_symm_apply u
    have hval : S.graph.distinctVertices.getD i.1 0 = u.1 := by
      rw [← Cslib.Complexity.Graph.vertexEquiv_apply, hi_eq]
    refine ⟨i.1, ?_, ?_⟩
    · simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
        Bool.or_eq_true, decide_eq_true_eq, Cslib.Complexity.Graph.adjBool_eq_true_iff, i.2,
        true_and]
      refine ⟨?_, ?_⟩
      · have := hu.2
        rw [← hi_eq, configOfBits_vertexEquiv] at this
        exact this
      · rcases hu.1 with rfl | hadj
        · left; exact hval
        · right; rw [hval]; exact hadj
    · exact hi_eq

/-- `activeInCountBits` matches `toDirThreshSyDS.activeInCount` on `configOfBits`. -/
theorem activeInCountBits_eq (S : SyDSInstance) (cfg : List Bool)
    (v : {v // v ∈ S.graph.vertices}) :
    S.activeInCountBits cfg v.1 = S.toDirThreshSyDS.activeInCount (S.configOfBits cfg) v := by
  unfold activeInCountBits DirThreshSyDS.activeInCount
  rw [List.countP_eq_length_filter]
  have hnd : ((List.range S.graph.distinctVertices.length).filter fun j =>
      let u := S.graph.distinctVertices.getD j 0
      cfg.getD j false && (decide (u = v.1) || dirAdjBool S.graph u v.1)).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun j hj => S.graph.vertexEquiv ⟨j, by
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hj
      exact hj.1⟩) ?_ ?_ ?_
  · intro j hj
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, dirAdjBool_eq_true_iff] at hj
    simp only [Finset.mem_filter, DirThreshSyDS.mem_closedInNbhd]
    refine ⟨?_, ?_⟩
    · rcases hj.2.2 with heq | hadj
      · left
        exact Subtype.ext (by rw [Cslib.Complexity.Graph.vertexEquiv_apply]; exact heq)
      · right
        change S.graph.DirAdj (S.graph.vertexEquiv _ : ℕ) v.1
        rw [Cslib.Complexity.Graph.vertexEquiv_apply]
        exact hadj
    · rw [configOfBits_vertexEquiv]
      exact hj.2.1
  · intro j₁ hj₁ j₂ hj₂ h
    exact congrArg Fin.val (S.graph.vertexEquiv.injective h)
  · intro u hu
    simp only [Finset.mem_filter, DirThreshSyDS.mem_closedInNbhd] at hu
    let i := S.graph.vertexEquiv.symm u
    have hi_eq : S.graph.vertexEquiv i = u := S.graph.vertexEquiv.apply_symm_apply u
    have hval : S.graph.distinctVertices.getD i.1 0 = u.1 := by
      rw [← Cslib.Complexity.Graph.vertexEquiv_apply, hi_eq]
    refine ⟨i.1, ?_, ?_⟩
    · simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
        Bool.or_eq_true, decide_eq_true_eq, dirAdjBool_eq_true_iff, i.2, true_and]
      refine ⟨?_, ?_⟩
      · have := hu.2
        rw [← hi_eq, configOfBits_vertexEquiv] at this
        exact this
      · rcases hu.1 with rfl | hadj
        · left; exact hval
        · right; rw [hval]; exact hadj
    · exact hi_eq

/-- `stepUndir` commutes with `configOfBits` and `toThreshSyDS.successor`. -/
theorem configOfBits_stepUndir (S : SyDSInstance) (cfg : List Bool) :
    S.configOfBits (S.stepUndir cfg) = S.toThreshSyDS.successor (S.configOfBits cfg) := by
  funext v
  obtain ⟨i, rfl⟩ := S.graph.vertexEquiv.surjective v
  rw [configOfBits_vertexEquiv]
  simp only [stepUndir, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem i.2, Option.map_some, Option.getD_some, ThreshSyDS.successor]
  have hval : S.graph.distinctVertices[i.1] = (S.graph.vertexEquiv i : ℕ) := by
    rw [Cslib.Complexity.Graph.vertexEquiv_apply, List.getD_eq_getElem _ _ i.2]
  rw [hval, activeCountBits_eq]
  rfl

/-- `stepProg` commutes with `configOfBits` and `toThreshSyDS.progressiveSuccessor`. -/
theorem configOfBits_stepProg (S : SyDSInstance) (cfg : List Bool) :
    S.configOfBits (S.stepProg cfg) = S.toThreshSyDS.progressiveSuccessor (S.configOfBits cfg) := by
  funext v
  obtain ⟨i, rfl⟩ := S.graph.vertexEquiv.surjective v
  rw [configOfBits_vertexEquiv]
  simp only [stepProg, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.2,
    Option.map_some, Option.getD_some, ThreshSyDS.progressiveSuccessor]
  rw [configOfBits_vertexEquiv]
  have hval : S.graph.distinctVertices[i.1]?.getD 0 = (S.graph.vertexEquiv i : ℕ) := by
    rw [Cslib.Complexity.Graph.vertexEquiv_apply, List.getD_eq_getElem?_getD]
  rw [hval, activeCountBits_eq, List.getD_eq_getElem?_getD]
  rfl

/-- `stepDir` commutes with `configOfBits` and `toDirThreshSyDS.successor`. -/
theorem configOfBits_stepDir (S : SyDSInstance) (cfg : List Bool) :
    S.configOfBits (S.stepDir cfg) = S.toDirThreshSyDS.successor (S.configOfBits cfg) := by
  funext v
  obtain ⟨i, rfl⟩ := S.graph.vertexEquiv.surjective v
  rw [configOfBits_vertexEquiv]
  simp only [stepDir, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem i.2, Option.map_some, Option.getD_some, DirThreshSyDS.successor]
  have hval : S.graph.distinctVertices[i.1] = (S.graph.vertexEquiv i : ℕ) := by
    rw [Cslib.Complexity.Graph.vertexEquiv_apply, List.getD_eq_getElem _ _ i.2]
  rw [hval, activeInCountBits_eq]
  rfl

/-- `evolveUndir` matches `Fintype.card`-fold iteration of `toThreshSyDS.successor`. -/
theorem configOfBits_evolveUndir (S : SyDSInstance) (init : List Bool) :
    S.configOfBits (S.evolveUndir init) =
      (S.toThreshSyDS.successor)^[Fintype.card {v // v ∈ S.graph.vertices}]
        (S.configOfBits init) := by
  have hcard : Fintype.card {v // v ∈ S.graph.vertices} = S.graph.distinctVertices.length := by
    rw [S.graph.card_vertexSubtype, S.graph.length_distinctVertices]
  rw [hcard, evolveUndir]
  generalize S.graph.distinctVertices.length = k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', configOfBits_stepUndir, ih]

/-- `evolveProg` matches `Fintype.card`-fold iteration of `toThreshSyDS.progressiveSuccessor`. -/
theorem configOfBits_evolveProg (S : SyDSInstance) (init : List Bool) :
    S.configOfBits (S.evolveProg init) =
      (S.toThreshSyDS.progressiveSuccessor)^[Fintype.card {v // v ∈ S.graph.vertices}]
        (S.configOfBits init) := by
  have hcard : Fintype.card {v // v ∈ S.graph.vertices} = S.graph.distinctVertices.length := by
    rw [S.graph.card_vertexSubtype, S.graph.length_distinctVertices]
  rw [hcard, evolveProg]
  generalize S.graph.distinctVertices.length = k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', configOfBits_stepProg, ih]

/-- `evolveDir` matches `Fintype.card`-fold iteration of `toDirThreshSyDS.successor`. -/
theorem configOfBits_evolveDir (S : SyDSInstance) (init : List Bool) :
    S.configOfBits (S.evolveDir init) =
      (S.toDirThreshSyDS.successor)^[Fintype.card {v // v ∈ S.graph.vertices}]
        (S.configOfBits init) := by
  have hcard : Fintype.card {v // v ∈ S.graph.vertices} = S.graph.distinctVertices.length := by
    rw [S.graph.card_vertexSubtype, S.graph.length_distinctVertices]
  rw [hcard, evolveDir]
  generalize S.graph.distinctVertices.length = k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', configOfBits_stepDir, ih]

/-! ### Polynomial-Time Certificates for Executable Transitions -/

/-- `threshOf` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_threshOf {γ : Type} {encIn : γ ↪ List Bool}
    {S : γ → SyDSInstance} {v : γ → ℕ}
    (hS : ComputableInPolyTime S encIn encSyDS) (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x => (S x).threshOf (v x)) encIn encNat := by
  unfold threshOf
  fun_prop

/-- `dirAdjBool` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_dirAdjBool :
    ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => dirAdjBool p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encNat) encNat) encBool := by
  unfold dirAdjBool
  fun_prop

/-- Compositional polynomial-time certificate for `dirAdjBool`. -/
@[fun_prop]
theorem computableInPolyTime_dirAdjBool_comp {γ : Type} {encIn : γ ↪ List Bool}
    {G : γ → Cslib.Complexity.Graph} {u v : γ → ℕ}
    (hG : ComputableInPolyTime G encIn encGraph) (hu : ComputableInPolyTime u encIn encNat)
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x => dirAdjBool (G x) (u x) (v x)) encIn encBool :=
  computableInPolyTime_dirAdjBool.comp ((hG.prod hu).prod hv)

/-- `activeCountBits` is computable in polynomial time (output in unary). -/
@[fun_prop]
theorem computableInPolyTime_activeCountBits :
    ComputableInPolyTime (fun p : (SyDSInstance × List Bool) × ℕ =>
        p.1.1.activeCountBits p.1.2 p.2)
      (encPair (encPair encSyDS encBits) encNat) encUnary := by
  unfold activeCountBits
  refine ComputableInPolyTime.countPWithInput (encA := encUnary) (by fun_prop) ?_
  have hu : ComputableInPolyTime
      (fun q : ((SyDSInstance × List Bool) × ℕ) × ℕ =>
        q.1.1.1.graph.distinctVertices.getD q.2 0)
      (encPair (encPair (encPair encSyDS encBits) encNat) encUnary) encNat := by
    fun_prop
  have hb : ComputableInPolyTime
      (fun q : ((SyDSInstance × List Bool) × ℕ) × ℕ => q.1.1.2.getD q.2 false)
      (encPair (encPair (encPair encSyDS encBits) encNat) encUnary) encBool := by
    exact ComputableInPolyTime.bitsGetDWithInput (by fun_prop) (by fun_prop) false
  exact ComputableInPolyTime.bool_and' hb
    (ComputableInPolyTime.bool_or' (hu.decide_eq' (by fun_prop))
      (Cslib.Complexity.Graph.computableInPolyTime_adjBool_comp (by fun_prop) hu (by fun_prop)))

/-- `activeInCountBits` is computable in polynomial time (output in unary). -/
@[fun_prop]
theorem computableInPolyTime_activeInCountBits :
    ComputableInPolyTime (fun p : (SyDSInstance × List Bool) × ℕ =>
        p.1.1.activeInCountBits p.1.2 p.2)
      (encPair (encPair encSyDS encBits) encNat) encUnary := by
  unfold activeInCountBits
  refine ComputableInPolyTime.countPWithInput (encA := encUnary) (by fun_prop) ?_
  have hu : ComputableInPolyTime
      (fun q : ((SyDSInstance × List Bool) × ℕ) × ℕ =>
        q.1.1.1.graph.distinctVertices.getD q.2 0)
      (encPair (encPair (encPair encSyDS encBits) encNat) encUnary) encNat := by
    fun_prop
  have hb : ComputableInPolyTime
      (fun q : ((SyDSInstance × List Bool) × ℕ) × ℕ => q.1.1.2.getD q.2 false)
      (encPair (encPair (encPair encSyDS encBits) encNat) encUnary) encBool := by
    exact ComputableInPolyTime.bitsGetDWithInput (by fun_prop) (by fun_prop) false
  exact ComputableInPolyTime.bool_and' hb
    (ComputableInPolyTime.bool_or' (hu.decide_eq' (by fun_prop))
      (computableInPolyTime_dirAdjBool_comp (by fun_prop) hu (by fun_prop)))

/-- `stepUndir` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_stepUndir :
    ComputableInPolyTime (fun p : SyDSInstance × List Bool => p.1.stepUndir p.2)
      (encPair encSyDS encBits) encBits := by
  unfold stepUndir
  refine ComputableInPolyTime.mapToBitsWithInput (enc := encNat) (by fun_prop) ?_
  exact ComputableInPolyTime.binary_le' (by fun_prop)
    (ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_activeCountBits)

/-- `stepProg` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_stepProg :
    ComputableInPolyTime (fun p : SyDSInstance × List Bool => p.1.stepProg p.2)
      (encPair encSyDS encBits) encBits := by
  unfold stepProg
  refine ComputableInPolyTime.mapToBitsWithInput (enc := encUnary) (by fun_prop) ?_
  have hv : ComputableInPolyTime
      (fun q : (SyDSInstance × List Bool) × ℕ => q.1.1.graph.distinctVertices.getD q.2 0)
      (encPair (encPair encSyDS encBits) encUnary) encNat := by
    fun_prop
  have hb : ComputableInPolyTime
      (fun q : (SyDSInstance × List Bool) × ℕ => q.1.2.getD q.2 false)
      (encPair (encPair encSyDS encBits) encUnary) encBool :=
    ComputableInPolyTime.bitsGetDWithInput (by fun_prop) (by fun_prop) false
  have hcnt : ComputableInPolyTime
      (fun q : (SyDSInstance × List Bool) × ℕ =>
        q.1.1.activeCountBits q.1.2 (q.1.1.graph.distinctVertices.getD q.2 0))
      (encPair (encPair encSyDS encBits) encUnary) encUnary :=
    computableInPolyTime_activeCountBits.comp ((by fun_prop : ComputableInPolyTime _ _ _).prod hv)
  exact ComputableInPolyTime.bool_or' hb
    (ComputableInPolyTime.binary_le' (computableInPolyTime_threshOf (by fun_prop) hv)
      (ComputableInPolyTime.unary_to_binary.comp hcnt))

/-- `stepDir` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_stepDir :
    ComputableInPolyTime (fun p : SyDSInstance × List Bool => p.1.stepDir p.2)
      (encPair encSyDS encBits) encBits := by
  unfold stepDir
  refine ComputableInPolyTime.mapToBitsWithInput (enc := encNat) (by fun_prop) ?_
  exact ComputableInPolyTime.binary_le' (by fun_prop)
    (ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_activeInCountBits)

/-- `evolveUndir` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_evolveUndir :
    ComputableInPolyTime (fun p : SyDSInstance × List Bool => p.1.evolveUndir p.2)
      (encPair encSyDS encBits) encBits := by
  unfold evolveUndir
  refine ComputableInPolyTime.iterateWith_of_bounded_growth
    (par := Prod.fst)
    (count := fun p : SyDSInstance × List Bool => p.1.graph.distinctVertices.length)
    (init := Prod.snd) (step := fun S cfg => S.stepUndir cfg)
    (by fun_prop) (by fun_prop) (by fun_prop) computableInPolyTime_stepUndir
    (growth := fun p => p.1.graph.distinctVertices.length) ?_ ?_
  · exact ((by fun_prop : ComputableInPolyTime
      (fun p : SyDSInstance × List Bool => p.1.graph.distinctVertices.length)
      (encPair encSyDS encBits) encUnary).polyBounded)
  · intro p state
    simp only [encBits_apply, length_stepUndir, numVertices]
    omega

/-- `evolveProg` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_evolveProg :
    ComputableInPolyTime (fun p : SyDSInstance × List Bool => p.1.evolveProg p.2)
      (encPair encSyDS encBits) encBits := by
  unfold evolveProg
  refine ComputableInPolyTime.iterateWith_of_bounded_growth
    (par := Prod.fst)
    (count := fun p : SyDSInstance × List Bool => p.1.graph.distinctVertices.length)
    (init := Prod.snd) (step := fun S cfg => S.stepProg cfg)
    (by fun_prop) (by fun_prop) (by fun_prop) computableInPolyTime_stepProg
    (growth := fun p => p.1.graph.distinctVertices.length) ?_ ?_
  · exact ((by fun_prop : ComputableInPolyTime
      (fun p : SyDSInstance × List Bool => p.1.graph.distinctVertices.length)
      (encPair encSyDS encBits) encUnary).polyBounded)
  · intro p state
    simp only [encBits_apply, length_stepProg, numVertices]
    omega

/-- `evolveDir` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_evolveDir :
    ComputableInPolyTime (fun p : SyDSInstance × List Bool => p.1.evolveDir p.2)
      (encPair encSyDS encBits) encBits := by
  unfold evolveDir
  refine ComputableInPolyTime.iterateWith_of_bounded_growth
    (par := Prod.fst)
    (count := fun p : SyDSInstance × List Bool => p.1.graph.distinctVertices.length)
    (init := Prod.snd) (step := fun S cfg => S.stepDir cfg)
    (by fun_prop) (by fun_prop) (by fun_prop) computableInPolyTime_stepDir
    (growth := fun p => p.1.graph.distinctVertices.length) ?_ ?_
  · exact ((by fun_prop : ComputableInPolyTime
      (fun p : SyDSInstance × List Bool => p.1.graph.distinctVertices.length)
      (encPair encSyDS encBits) encUnary).polyBounded)
  · intro p state
    simp only [encBits_apply, length_stepDir, numVertices]
    omega

/-- `singletonBits` is computable in polynomial time (unary dimensions). -/
@[fun_prop]
theorem computableInPolyTime_singletonBits :
    ComputableInPolyTime (fun p : ℕ × ℕ => singletonBits p.1 p.2)
      (encPair encUnary encUnary) encBits := by
  unfold singletonBits
  refine ComputableInPolyTime.mapToBitsWithInput (enc := encUnary) (by fun_prop) ?_
  exact (ComputableInPolyTime.snd _ _).decide_eq' (by fun_prop)

end SyDSInstance

/-! ### Decision Problems -/

/-- **Nontrivial Minimum Fixed Point Existence (`NMIN-FPE`)** (`main.tex:317-324`):
does `x.syds` admit a fixed point `C` with `1 ≤ H(C) ≤ x.q`? -/
@[expose]
def NMinFPE : Set NMinFPEInstance :=
  {x | ∃ C, x.syds.toThreshSyDS.IsNontrivialFixedPoint C ∧ hammingWeight C ≤ x.q}

/-- Membership characterization for `NMinFPE`. -/
theorem mem_NMinFPE_iff (x : NMinFPEInstance) :
    x ∈ NMinFPE ↔ ∃ C, x.syds.toThreshSyDS.IsNontrivialFixedPoint C ∧ hammingWeight C ≤ x.q :=
  Iff.rfl

/-- `NMIN-FPE` restricted to bipartite underlying graphs (`main.tex:339`). -/
@[expose]
def BipartiteNMinFPE : Set NMinFPEInstance :=
  {x | x.syds.graph.induced.IsBipartite ∧ x ∈ NMinFPE}

/-- Membership characterization for `BipartiteNMinFPE`. -/
theorem mem_BipartiteNMinFPE_iff (x : NMinFPEInstance) :
    x ∈ BipartiteNMinFPE ↔ x.syds.graph.induced.IsBipartite ∧ x ∈ NMinFPE := Iff.rfl

/-- `NMIN-FPE` under the progressive threshold model (`main.tex:488`). -/
@[expose]
def ProgNMinFPE : Set NMinFPEInstance :=
  {x | ∃ C, x.syds.toThreshSyDS.IsProgressiveNontrivialFixedPoint C ∧ hammingWeight C ≤ x.q}

/-- Membership characterization for `ProgNMinFPE`. -/
theorem mem_ProgNMinFPE_iff (x : NMinFPEInstance) :
    x ∈ ProgNMinFPE ↔
      ∃ C, x.syds.toThreshSyDS.IsProgressiveNontrivialFixedPoint C ∧ hammingWeight C ≤ x.q :=
  Iff.rfl

/-- `NMIN-FPE` on directed graphs (`main.tex:278-280, 490`). -/
@[expose]
def DirNMinFPE : Set NMinFPEInstance :=
  {x | ∃ C, x.syds.toDirThreshSyDS.IsNontrivialFixedPoint C ∧ hammingWeight C ≤ x.q}

/-- Membership characterization for `DirNMinFPE`. -/
theorem mem_DirNMinFPE_iff (x : NMinFPEInstance) :
    x ∈ DirNMinFPE ↔
      ∃ C, x.syds.toDirThreshSyDS.IsNontrivialFixedPoint C ∧ hammingWeight C ≤ x.q :=
  Iff.rfl

/-- Parameter `k` for Theorem 5.2 (`thm:fpt`): number of vertices with threshold `> 1`. -/
@[expose]
def NMinFPEInstance.numHighThresh (x : NMinFPEInstance) : ℕ :=
  x.syds.numHighThresh

/-- `NMinFPEInstance.numHighThresh` delegates to `SyDSInstance.numHighThresh`. -/
theorem NMinFPEInstance.numHighThresh_eq (x : NMinFPEInstance) :
    x.numHighThresh = x.syds.numHighThresh := rfl

end Papers.arxiv_2301_04090
