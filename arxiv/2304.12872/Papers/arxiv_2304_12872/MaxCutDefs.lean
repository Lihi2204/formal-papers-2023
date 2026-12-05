module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Braida, Simon Martiel, Ioan Todinca,
   "Anti-crossings occurrence as exponentially closing gaps in Quantum Annealing",
   arXiv:2304.12872, https://arxiv.org/abs/2304.12872, DOI:
   https://doi.org/10.1103/PhysRevA.109.022415. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2304_12872.PerturbativeQA

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# MaxCut Configurations, Symmetry Breaking, and Local-Minima Graphs

This module defines the MaxCut target Hamiltonian, symmetry-broken bitstring configurations,
single-vertex flip identities, side-specific double counting, and the local-minima subgraph
`G_loc` used throughout Section 4 and Appendices A–B of arXiv:2304.12872.

## Main definitions

- `Papers.arxiv_2304_12872.isCutEdge`, `cutEdges`, `uncutEdges`, `cutCard`, `uncutCard`:
  cut and uncut edges of a bitstring bipartition `x : V → Bool` on a simple graph `G`.
- `Papers.arxiv_2304_12872.maxCutEnergy`, `FixedConfig`, `extendFixed`, `maxCutFixedEnergy`:
  the MaxCut target Hamiltonian energy `E_x = -cut(G, x)` and its symmetry-broken restriction
  pinning a vertex `v₀` to `false`.
- `Papers.arxiv_2304_12872.uncutNeighbors`, `cutNeighbors`, `uncutDeg`, `cutDeg`,
  `flippableVerts`, `uncutSideEdges`, `uncutSideCard`:
  local cut/uncut neighbor degrees, flippable vertices, and side-specific uncut edge counts.
- `Papers.arxiv_2304_12872.firstExcitedGap`, `maxCutFirstExcitedEnergy`, `maxCutLocGraph`:
  the minimum positive uncut-edge count `l = ΔH₁`, first excited energy `E_fs = -|E| + l`,
  and local-minima graph `G_loc`.

## Main results

- `Papers.arxiv_2304_12872.maxCutEnergy_eq_ising_sum`,
  `meanEnergy_maxCutEnergy`, `meanEnergy_maxCutFixedEnergy`:
  Ising-form identity and exact mean energy `⟨H₁⟩₀ = -|E(G)| / 2`.
- `Papers.arxiv_2304_12872.uncutCard_update_not`, `uncutCard_update_not_eq_iff`:
  exact change in uncut-edge count under a single-vertex bit flip.
- `Papers.arxiv_2304_12872.existsUnique_fixed_groundState`:
  uniqueness of the symmetry-broken ground state for connected bipartite graphs.
- `Papers.arxiv_2304_12872.degree_maxCutLocGraph_eq_card_flippable`:
  degree of any vertex in `G_loc` equals the number of non-pinned flippable vertices.
-/

public section

namespace Papers.arxiv_2304_12872

open scoped BigOperators
open SimpleGraph

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun a ↦ ¬ p a).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ a ∈ s, (if p a then 1 else 0) + (if ¬ p a then 1 else 0) = 1 := fun a _ ↦ by
    by_cases h : p a <;> simp [h]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]

section BasicCutDefs

variable {V : Type*}

/-- Boolean indicator of whether an unordered pair `s(u, v)` is cut by the assignment
`x : V → Bool` (i.e. `x u ≠ x v`). -/
def isCutEdge (x : V → Bool) : Sym2 V → Bool :=
  Sym2.lift ⟨fun u v ↦ x u != x v, fun u v ↦ by simp [bne_comm]⟩

/-- Evaluation of `isCutEdge` on an unordered pair `s(u, v)`. -/
@[simp] theorem isCutEdge_mk (x : V → Bool) (u v : V) :
    isCutEdge x s(u, v) = (x u != x v) := by
  exact Sym2.lift_mk _ _ _

/-- `isCutEdge x s(u, v) = true` iff `x u ≠ x v`. -/
theorem isCutEdge_eq_true_iff (x : V → Bool) (u v : V) :
    isCutEdge x s(u, v) = true ↔ x u ≠ x v := by
  simp [isCutEdge_mk, bne_iff_ne]

/-- `isCutEdge x s(u, v) = false` iff `x u = x v`. -/
theorem isCutEdge_eq_false_iff (x : V → Bool) (u v : V) :
    isCutEdge x s(u, v) = false ↔ x u = x v := by
  simp [isCutEdge_mk]

/-- Symmetry-broken configuration space fixing vertex `v₀` to `false`. -/
abbrev FixedConfig (v₀ : V) := {v : V // v ≠ v₀} → Bool

/-- Canonical extension of a symmetry-broken configuration `y : FixedConfig v₀` to `V → Bool`
setting `v₀ ↦ false`. -/
def extendFixed (v₀ : V) [DecidableEq V] (y : FixedConfig v₀) : V → Bool :=
  fun v ↦ if hv : v = v₀ then false else y ⟨v, hv⟩

/-- `extendFixed v₀ y` evaluates to `false` at the pinned vertex `v₀`. -/
@[simp] theorem extendFixed_self (v₀ : V) [DecidableEq V] (y : FixedConfig v₀) :
    extendFixed v₀ y v₀ = false := by
  simp [extendFixed]

/-- `extendFixed v₀ y` evaluates to `y ⟨v, hv⟩` at every `v ≠ v₀`. -/
@[simp] theorem extendFixed_of_ne (v₀ : V) [DecidableEq V] (y : FixedConfig v₀) {v : V}
    (hv : v ≠ v₀) : extendFixed v₀ y v = y ⟨v, hv⟩ := by
  simp [extendFixed, hv]

/-- Injectivity of `extendFixed v₀`. -/
theorem extendFixed_injective (v₀ : V) [DecidableEq V] :
    Function.Injective (extendFixed v₀) := by
  intro y₁ y₂ h
  funext w
  have := congrFun h w.1
  simpa [extendFixed, w.2] using this

/-- Flipping coordinate `w : {v // v ≠ v₀}` in `y : FixedConfig v₀` corresponds to flipping
vertex `w.1` in `extendFixed v₀ y`. -/
theorem extendFixed_update_not (v₀ : V) [DecidableEq V] (y : FixedConfig v₀)
    (w : {v : V // v ≠ v₀}) :
    extendFixed v₀ (Function.update y w (!y w)) =
      Function.update (extendFixed v₀ y) w.1 (!(extendFixed v₀ y w.1)) := by
  funext v
  by_cases hv0 : v = v₀
  · subst hv0
    simp [extendFixed, Function.update_of_ne w.2.symm]
  · by_cases hvw : v = w.1
    · subst hvw
      simp [extendFixed, hv0]
    · have hne : (⟨v, hv0⟩ : {u // u ≠ v₀}) ≠ w := fun h ↦ hvw (congrArg Subtype.val h)
      simp [extendFixed, hv0, Function.update_of_ne hne, Function.update_of_ne hvw]

end BasicCutDefs

section FintypeCutApi

variable {V : Type*} [Fintype V]

/-- The finset of edges of `G` cut by `x : V → Bool`. -/
def cutEdges (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e ↦ isCutEdge x e = true)

/-- The finset of edges of `G` left uncut by `x : V → Bool`. -/
def uncutEdges (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e ↦ isCutEdge x e = false)

/-- Number of edges of `G` cut by `x`. -/
def cutCard (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) : ℕ :=
  (cutEdges G x).card

/-- Number of edges of `G` left uncut by `x`. -/
def uncutCard (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) : ℕ :=
  (uncutEdges G x).card

/-- Membership characterization of `cutEdges`. -/
theorem mem_cutEdges_iff (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) (e : Sym2 V) :
    e ∈ cutEdges G x ↔ e ∈ G.edgeFinset ∧ isCutEdge x e = true := by
  simp [cutEdges]

/-- Membership characterization of `uncutEdges`. -/
theorem mem_uncutEdges_iff (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) (e : Sym2 V) :
    e ∈ uncutEdges G x ↔ e ∈ G.edgeFinset ∧ isCutEdge x e = false := by
  simp [uncutEdges]

/-- Semantic expansion of `uncutCard`. -/
theorem uncutCard_eq (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) :
    uncutCard G x = (uncutEdges G x).card := by rfl

/-- Partition identity: `cutCard G x + uncutCard G x = |E(G)|`. -/
theorem cutCard_add_uncutCard (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) :
    cutCard G x + uncutCard G x = G.edgeFinset.card := by
  unfold cutCard uncutCard cutEdges uncutEdges
  have heq : (G.edgeFinset.filter fun e ↦ isCutEdge x e = false) =
      (G.edgeFinset.filter fun e ↦ ¬ isCutEdge x e = true) := by
    ext e; simp only [Finset.mem_filter]; cases isCutEdge x e <;> simp
  rw [heq]
  exact card_filter_add_not G.edgeFinset (fun e ↦ isCutEdge x e = true)

/-- Global bit-flip invariance of `cutCard`. -/
theorem cutCard_not (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) :
    cutCard G (fun v ↦ !x v) = cutCard G x := by
  unfold cutCard cutEdges
  congr 1
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Finset.mem_filter, isCutEdge_mk, bne_iff_ne, ne_eq, Bool.not_inj_iff]

/-- Global bit-flip invariance of `uncutCard`. -/
theorem uncutCard_not (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) :
    uncutCard G (fun v ↦ !x v) = uncutCard G x := by
  have h1 := cutCard_add_uncutCard G (fun v ↦ !x v)
  have h2 := cutCard_add_uncutCard G x
  rw [cutCard_not] at h1
  omega

/-- The MaxCut target energy `E_x = -cut(G, x)` (Section 4). -/
def maxCutEnergy (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) : ℝ :=
  -(cutCard G x : ℝ)

/-- Semantic expansion of `maxCutEnergy`. -/
theorem maxCutEnergy_eq (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) :
    maxCutEnergy G x = -(cutCard G x : ℝ) := by rfl

/-- Relation between MaxCut energy and uncut edge count: `E_x = -|E(G)| + uncut(G, x)`. -/
theorem maxCutEnergy_eq_uncut (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) :
    maxCutEnergy G x = -(G.edgeFinset.card : ℝ) + (uncutCard G x : ℝ) := by
  have h := cutCard_add_uncutCard G x
  have hR : (cutCard G x : ℝ) + (uncutCard G x : ℝ) = (G.edgeFinset.card : ℝ) := by
    exact_mod_cast h
  simp only [maxCutEnergy]
  linarith

/-- Ising-Hamiltonian form of MaxCut (Section 4, L249):
`E_x = -∑_{e = {u, v} ∈ E(G)} (1 - (-1)^{x_u} (-1)^{x_v}) / 2`. -/
theorem maxCutEnergy_eq_ising_sum (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) :
    maxCutEnergy G x =
      -∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦
          ((1 : ℝ) - (if x u then (-1 : ℝ) else 1) * (if x v then (-1 : ℝ) else 1)) / 2,
          fun u v ↦ by ring⟩ e := by
  simp only [maxCutEnergy, cutCard, cutEdges, neg_inj]
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    simp only [isCutEdge_mk, Sym2.lift_mk]
    cases x u <;> cases x v <;> norm_num

/-- Uncut neighbors of `v` under assignment `x`: `{w ∈ N_G(v) | x w = x v}`. -/
def uncutNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) (v : V) : Finset V :=
  (G.neighborFinset v).filter (fun w ↦ x w = x v)

/-- Cut neighbors of `v` under assignment `x`: `{w ∈ N_G(v) | x w ≠ x v}`. -/
def cutNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) (v : V) : Finset V :=
  (G.neighborFinset v).filter (fun w ↦ x w ≠ x v)

/-- Number of uncut edges incident to `v` under `x`. -/
def uncutDeg (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) (v : V) : ℕ :=
  (uncutNeighbors G x v).card

/-- Number of cut edges incident to `v` under `x`. -/
def cutDeg (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) (v : V) : ℕ :=
  (cutNeighbors G x v).card

/-- Membership characterization of `uncutNeighbors`. -/
theorem mem_uncutNeighbors_iff (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) (v w : V) :
    w ∈ uncutNeighbors G x v ↔ G.Adj v w ∧ x w = x v := by
  simp [uncutNeighbors, mem_neighborFinset]

/-- Membership characterization of `cutNeighbors`. -/
theorem mem_cutNeighbors_iff (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) (v w : V) :
    w ∈ cutNeighbors G x v ↔ G.Adj v w ∧ x w ≠ x v := by
  simp [cutNeighbors, mem_neighborFinset]

/-- Semantic expansion of `uncutDeg`. -/
theorem uncutDeg_eq (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) (v : V) :
    uncutDeg G x v = (uncutNeighbors G x v).card := by rfl

/-- Semantic expansion of `cutDeg`. -/
theorem cutDeg_eq (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) (v : V) :
    cutDeg G x v = (cutNeighbors G x v).card := by rfl

/-- At every vertex `v`, `uncutDeg G x v + cutDeg G x v = G.degree v`. -/
theorem uncutDeg_add_cutDeg (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) (v : V) :
    uncutDeg G x v + cutDeg G x v = G.degree v := by
  unfold uncutDeg cutDeg uncutNeighbors cutNeighbors
  rw [card_filter_add_not, card_neighborFinset_eq_degree]

/-- The set of vertices whose flip preserves `uncutCard G x`. -/
def flippableVerts (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) : Finset V :=
  Finset.univ.filter (fun v ↦ 2 * uncutDeg G x v = G.degree v)

/-- Membership characterization of `flippableVerts`. -/
theorem mem_flippableVerts_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Bool) (v : V) :
    v ∈ flippableVerts G x ↔ 2 * uncutDeg G x v = G.degree v := by
  simp [flippableVerts]

/-- `uncutCard G x = 0` iff `x` is a proper 2-coloring of `G`. -/
theorem uncutCard_eq_zero_iff (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) :
    uncutCard G x = 0 ↔ ∀ u v : V, G.Adj u v → x u ≠ x v := by
  unfold uncutCard uncutEdges
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h u v hadj heq
    exact h (mem_edgeFinset.mpr hadj) ((isCutEdge_eq_false_iff x u v).mpr heq)
  · intro h e he hfalse
    induction e using Sym2.ind with
    | _ u v =>
      exact h u v (mem_edgeFinset.mp he) ((isCutEdge_eq_false_iff x u v).mp hfalse)

/-- Boolean indicator of whether both endpoints of `e` lie on side `b`. -/
def isSideEdge (x : V → Bool) (b : Bool) : Sym2 V → Bool :=
  Sym2.lift ⟨fun u v ↦ (x u == b) && (x v == b), fun u v ↦ by simp [Bool.and_comm]⟩

omit [Fintype V] in
/-- Evaluation of `isSideEdge` on `s(u, v)`. -/
@[simp] theorem isSideEdge_mk (x : V → Bool) (b : Bool) (u v : V) :
    isSideEdge x b s(u, v) = ((x u == b) && (x v == b)) := by
  exact Sym2.lift_mk _ _ _

/-- Side-specific uncut edges on side `b ∈ {false, true}`: edges `{u, v} ∈ E(G)` with
`x u = b ∧ x v = b`. -/
def uncutSideEdges (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) (b : Bool) :
    Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e ↦ isSideEdge x b e = true)

/-- Number of uncut edges with both endpoints on side `b`. -/
def uncutSideCard (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) (b : Bool) : ℕ :=
  (uncutSideEdges G x b).card

/-- Membership characterization of `uncutSideEdges` on `s(u, v)`. -/
theorem mk_mem_uncutSideEdges_iff (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool)
    (b : Bool) (u v : V) :
    s(u, v) ∈ uncutSideEdges G x b ↔ G.Adj u v ∧ x u = b ∧ x v = b := by
  simp [uncutSideEdges, mem_edgeFinset, isSideEdge_mk]

/-- Semantic expansion of `uncutSideCard`. -/
theorem uncutSideCard_eq (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) (b : Bool) :
    uncutSideCard G x b = (uncutSideEdges G x b).card := by rfl

/-- Partition of uncut edges into left (`false`) and right (`true`) uncut edges:
`r_L + r_R = uncutCard G x`. -/
theorem uncutSideCard_false_add_true (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) :
    uncutSideCard G x false + uncutSideCard G x true = uncutCard G x := by
  classical
  unfold uncutSideCard uncutSideEdges uncutCard uncutEdges
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_union, Finset.mem_filter, isSideEdge_mk, isCutEdge_mk]
      cases x u <;> cases x v <;> simp
  · rw [Finset.disjoint_left]
    intro e h1 h2
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_filter, isSideEdge_mk] at h1 h2
      cases hx : x u <;> simp_all

/-- Degree-sum identity on side `b`:
`∑_{v : x v = b} deg_G(v) = 2 * uncutSideCard G x b + cutCard G x`. -/
theorem sum_degree_side_eq (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) (b : Bool) :
    ∑ v ∈ Finset.univ.filter (fun v ↦ x v = b), G.degree v =
      2 * uncutSideCard G x b + cutCard G x := by
  classical
  have hlhs : ∑ v ∈ Finset.univ.filter (fun v ↦ x v = b), G.degree v =
      ∑ v ∈ Finset.univ.filter (fun v ↦ x v = b),
        ∑ e ∈ G.edgeFinset, (if v ∈ e then 1 else 0) := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← card_neighborFinset_eq_degree, Finset.sum_boole, Nat.cast_id]
    refine Finset.card_bij (fun w _ ↦ s(v, w)) ?_ ?_ ?_
    · intro w hw
      rw [mem_neighborFinset] at hw
      rw [Finset.mem_filter, mem_edgeFinset]
      exact ⟨hw, Sym2.mem_mk_left v w⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      rw [mem_neighborFinset] at hw₁ hw₂
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, _⟩
      · exact h
      · exact ((G.ne_of_adj hw₂) h1).elim
    · intro e he
      rw [Finset.mem_filter, mem_edgeFinset] at he
      refine ⟨Sym2.Mem.other he.2, ?_, Sym2.other_spec he.2⟩
      rw [mem_neighborFinset, ← mem_edgeSet, Sym2.other_spec he.2]
      exact he.1
  rw [hlhs, Finset.sum_comm]
  have hedge_val : ∀ e ∈ G.edgeFinset,
      ∑ v ∈ Finset.univ.filter (fun v ↦ x v = b), (if v ∈ e then 1 else 0) =
        (if e ∈ uncutSideEdges G x b then 2 else 0) + (if e ∈ cutEdges G x then 1 else 0) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := G.ne_of_adj (mem_edgeFinset.mp he)
      have hcard :
          ∑ w ∈ Finset.univ.filter (fun w ↦ x w = b), (if w ∈ s(u, v) then 1 else 0) =
            (if x u = b then 1 else 0) + (if x v = b then 1 else 0) := by
        rw [Finset.sum_boole, Nat.cast_id]
        have hsub : (Finset.univ.filter (fun w ↦ x w = b)).filter (fun w ↦ w ∈ s(u, v)) =
            ({u, v} : Finset V).filter (fun w ↦ x w = b) := by
          ext w; simp [Sym2.mem_iff, and_comm]
        rw [hsub, Finset.filter_insert, Finset.filter_singleton]
        by_cases hu : x u = b <;> by_cases hv : x v = b <;> simp [hu, hv, huv]
      rw [hcard]
      have he_adj : G.Adj u v := mem_edgeFinset.mp he
      simp only [mk_mem_uncutSideEdges_iff, mem_cutEdges_iff, mem_edgeFinset,
        isCutEdge_eq_true_iff, he_adj, true_and]
      cases x u <;> cases x v <;> cases b <;> simp [he_adj]
  rw [Finset.sum_congr rfl hedge_val, Finset.sum_add_distrib]
  have h1 : ∑ e ∈ G.edgeFinset, (if e ∈ uncutSideEdges G x b then 2 else 0) =
      2 * uncutSideCard G x b := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 2
    ext e
    simp only [Finset.mem_filter, uncutSideEdges, and_iff_right_iff_imp]
    exact fun h ↦ h.1
  have h2 : ∑ e ∈ G.edgeFinset, (if e ∈ cutEdges G x then 1 else 0) = cutCard G x := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext e
    simp only [Finset.mem_filter, cutEdges, and_iff_right_iff_imp]
    exact fun h ↦ h.1
  rw [h1, h2]

/-- Exact mean energy of MaxCut over all `2^n` bitstrings: `⟨H₁⟩₀ = -|E(G)| / 2`. -/
theorem meanEnergy_maxCutEnergy (G : SimpleGraph V) [DecidableRel G.Adj] :
    meanEnergy (maxCutEnergy G) = -(G.edgeFinset.card : ℝ) / 2 := by
  classical
  rw [meanEnergy_eq_sum_div]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card V := by positivity
  have hsum : ∑ x : V → Bool, maxCutEnergy G x =
      -((G.edgeFinset.card : ℝ) * ((2 : ℝ) ^ Fintype.card V / 2)) := by
    simp only [maxCutEnergy, Finset.sum_neg_distrib, neg_inj]
    have hcard_sum : ∑ x : V → Bool, (cutCard G x : ℝ) =
        ∑ e ∈ G.edgeFinset, ∑ x : V → Bool, (if isCutEdge x e = true then (1 : ℝ) else 0) := by
      simp only [cutCard, cutEdges, Finset.card_filter, Nat.cast_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> simp
    rw [hcard_sum]
    have hedge : ∀ e ∈ G.edgeFinset,
        ∑ x : V → Bool, (if isCutEdge x e = true then (1 : ℝ) else 0) =
          (2 : ℝ) ^ Fintype.card V / 2 := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := G.ne_of_adj (mem_edgeFinset.mp he)
        let f : (V → Bool) → (V → Bool) := fun x ↦ Function.update x u (!x u)
        have hf_inv : Function.Involutive f := by
          intro x; funext w
          by_cases hw : w = u
          · subst hw; simp [f]
          · simp [f, Function.update_of_ne hw]
        have hpair : ∑ x : V → Bool, (if isCutEdge x s(u, v) = true then (1 : ℝ) else 0) =
            ∑ x : V → Bool, (if isCutEdge (f x) s(u, v) = true then (1 : ℝ) else 0) :=
          Fintype.sum_equiv hf_inv.toPerm _ _ fun x ↦ by
            simp only [Function.Involutive.coe_toPerm, hf_inv x]
        have hadd :
            (∑ x : V → Bool, (if isCutEdge x s(u, v) = true then (1 : ℝ) else 0)) +
            (∑ x : V → Bool, (if isCutEdge (f x) s(u, v) = true then (1 : ℝ) else 0)) =
              (2 : ℝ) ^ Fintype.card V := by
          rw [← Finset.sum_add_distrib]
          have h1 : ∀ x : V → Bool,
              (if isCutEdge x s(u, v) = true then (1 : ℝ) else 0) +
              (if isCutEdge (f x) s(u, v) = true then (1 : ℝ) else 0) = 1 := by
            intro x
            simp only [isCutEdge_mk, f, Function.update_self, Function.update_of_ne huv.symm]
            cases x u <;> cases x v <;> norm_num
          rw [Finset.sum_congr rfl fun x _ ↦ h1 x, Finset.sum_const, Finset.card_univ,
            Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, mul_one, Nat.cast_pow,
            Nat.cast_ofNat]
        linarith
    rw [Finset.sum_congr rfl hedge, Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  field_simp [hpow_pos.ne']

/-- Every proper 2-coloring of a connected graph is uniquely determined by its value at `v₀`. -/
theorem eq_of_connected_of_uncutCard_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {x₁ x₂ : V → Bool}
    (h1 : uncutCard G x₁ = 0) (h2 : uncutCard G x₂ = 0)
    {v₀ : V} (hv₀ : x₁ v₀ = x₂ v₀) : x₁ = x₂ := by
  have hc1 := (uncutCard_eq_zero_iff G x₁).mp h1
  have hc2 := (uncutCard_eq_zero_iff G x₂).mp h2
  funext v
  obtain ⟨p⟩ := hconn v₀ v
  induction p with
  | nil => exact hv₀
  | @cons a b c hadj _ ih =>
    have hb : x₁ b = x₂ b := by
      have ha1 := hc1 a b hadj
      have ha2 := hc2 a b hadj
      cases h1a : x₁ a <;> cases h2a : x₂ a <;> cases h1b : x₁ b <;> cases h2b : x₂ b <;>
        simp_all
    exact ih hb

/-- The minimum positive uncut-edge count `l = ΔH₁` of MaxCut on `G` (or `0` if every
configuration has `0` uncut edges). -/
noncomputable def firstExcitedGap (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ := by
  classical
  let S := (Finset.univ.image (uncutCard G)).filter (0 < ·)
  exact if h : S.Nonempty then S.min' h else 0

/-- If `G` has at least one edge, then `0 < firstExcitedGap G`. -/
theorem firstExcitedGap_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    (hE : 0 < G.edgeFinset.card) : 0 < firstExcitedGap G := by
  classical
  unfold firstExcitedGap
  have hmem : G.edgeFinset.card ∈ (Finset.univ.image (uncutCard G)).filter (0 < ·) := by
    rw [Finset.mem_filter, Finset.mem_image]
    refine ⟨⟨fun _ ↦ false, Finset.mem_univ _, ?_⟩, hE⟩
    have hcut : cutCard G (fun _ ↦ false) = 0 := by
      unfold cutCard cutEdges
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e _
      induction e using Sym2.ind with
      | _ u v => simp [isCutEdge_mk]
    have := cutCard_add_uncutCard G (fun _ ↦ false)
    omega
  have hne : ((Finset.univ.image (uncutCard G)).filter (0 < ·)).Nonempty := ⟨_, hmem⟩
  simp only [hne, ↓reduceDIte]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2

/-- Every configuration with positive uncut count has `firstExcitedGap G ≤ uncutCard G x`. -/
theorem firstExcitedGap_le_of_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : V → Bool} (hx : 0 < uncutCard G x) :
    firstExcitedGap G ≤ uncutCard G x := by
  classical
  unfold firstExcitedGap
  have hmem : uncutCard G x ∈ (Finset.univ.image (uncutCard G)).filter (0 < ·) :=
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x), hx⟩
  have hne : ((Finset.univ.image (uncutCard G)).filter (0 < ·)).Nonempty := ⟨_, hmem⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.min'_le _ _ hmem

/-- When `G` has an edge, `firstExcitedGap G` is achieved by some configuration `x : V → Bool`. -/
theorem exists_uncutCard_eq_firstExcitedGap {G : SimpleGraph V} [DecidableRel G.Adj]
    (hE : 0 < G.edgeFinset.card) :
    ∃ x : V → Bool, uncutCard G x = firstExcitedGap G := by
  classical
  have hmem : G.edgeFinset.card ∈ (Finset.univ.image (uncutCard G)).filter (0 < ·) := by
    rw [Finset.mem_filter, Finset.mem_image]
    refine ⟨⟨fun _ ↦ false, Finset.mem_univ _, ?_⟩, hE⟩
    have hcut : cutCard G (fun _ ↦ false) = 0 := by
      unfold cutCard cutEdges
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e _
      induction e using Sym2.ind with
      | _ u v => simp [isCutEdge_mk]
    have := cutCard_add_uncutCard G (fun _ ↦ false)
    omega
  have hne : ((Finset.univ.image (uncutCard G)).filter (0 < ·)).Nonempty := ⟨_, hmem⟩
  have hgap : firstExcitedGap G = ((Finset.univ.image (uncutCard G)).filter (0 < ·)).min' hne := by
    unfold firstExcitedGap
    simp only [hne, ↓reduceDIte]
  have hmin_mem := Finset.min'_mem ((Finset.univ.image (uncutCard G)).filter (0 < ·)) hne
  rw [Finset.mem_filter, Finset.mem_image] at hmin_mem
  obtain ⟨⟨x, _, hx_eq⟩, _⟩ := hmin_mem
  exact ⟨x, hx_eq.trans hgap.symm⟩

/-- The first excited energy `E_fs = -|E(G)| + l` of MaxCut on `G`. -/
noncomputable def maxCutFirstExcitedEnergy (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  -(G.edgeFinset.card : ℝ) + (firstExcitedGap G : ℝ)

/-- Semantic expansion of `maxCutFirstExcitedEnergy`. -/
theorem maxCutFirstExcitedEnergy_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    maxCutFirstExcitedEnergy G = -(G.edgeFinset.card : ℝ) + (firstExcitedGap G : ℝ) := by rfl

end FintypeCutApi

section DecidableCutApi

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Single-vertex flip identity: flipping `v` replaces its `uncutDeg` incident uncut edges by
its `cutDeg` incident cut edges. -/
theorem uncutCard_update_not (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) (v : V) :
    uncutCard G (Function.update x v (!x v)) + uncutDeg G x v =
      uncutCard G x + cutDeg G x v := by
  let x' := Function.update x v (!x v)
  let inc : Finset (Sym2 V) := G.edgeFinset.filter (fun e ↦ v ∈ e)
  let nonInc : Finset (Sym2 V) := G.edgeFinset.filter (fun e ↦ v ∉ e)
  have hsplit : ∀ z : V → Bool,
      uncutCard G z =
        (inc.filter (fun e ↦ isCutEdge z e = false)).card +
        (nonInc.filter (fun e ↦ isCutEdge z e = false)).card := by
    intro z
    unfold uncutCard uncutEdges
    rw [← card_filter_add_not (G.edgeFinset.filter fun e ↦ isCutEdge z e = false) (fun e ↦ v ∈ e)]
    simp only [inc, nonInc, Finset.filter_filter]
    congr 2 <;> (ext e; simp [and_comm])
  have hnonInc_eq :
      nonInc.filter (fun e ↦ isCutEdge x' e = false) =
      nonInc.filter (fun e ↦ isCutEdge x e = false) := by
    ext e
    simp only [Finset.mem_filter, nonInc, and_congr_right_iff]
    intro hmem
    induction e using Sym2.ind with
    | _ a b =>
      have ha : a ≠ v := fun h ↦ hmem.2 (h ▸ Sym2.mem_mk_left a b)
      have hb : b ≠ v := fun h ↦ hmem.2 (h ▸ Sym2.mem_mk_right a b)
      simp [isCutEdge_mk, x', Function.update_of_ne ha, Function.update_of_ne hb]
  have hv_mem_of_inc : ∀ {z : V → Bool} {e : Sym2 V},
      e ∈ inc.filter (fun e ↦ isCutEdge z e = false) → v ∈ e :=
    fun he ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
  have hinc_x : (inc.filter (fun e ↦ isCutEdge x e = false)).card = uncutDeg G x v := by
    unfold uncutDeg uncutNeighbors
    refine Finset.card_bij (fun e he ↦ Sym2.Mem.other (hv_mem_of_inc he)) ?_ ?_ ?_
    · intro e he
      have hmem : v ∈ e := hv_mem_of_inc he
      have hedge : e ∈ G.edgeFinset := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
      have hcutf : isCutEdge x e = false := (Finset.mem_filter.mp he).2
      let w := Sym2.Mem.other hmem
      have hspec : s(v, w) = e := Sym2.other_spec hmem
      rw [Finset.mem_filter, mem_neighborFinset]
      have hadj : G.Adj v w := by rwa [← mem_edgeSet, hspec, ← mem_edgeFinset]
      have heq : x v = x w := (isCutEdge_eq_false_iff x v w).mp (by rwa [hspec])
      exact ⟨hadj, heq.symm⟩
    · intro e₁ he₁ e₂ he₂ heq
      have h1 := Sym2.other_spec (hv_mem_of_inc he₁)
      have h2 := Sym2.other_spec (hv_mem_of_inc he₂)
      rw [← h1, ← h2, heq]
    · intro w hw
      rw [Finset.mem_filter, mem_neighborFinset] at hw
      refine ⟨s(v, w), ?_, ?_⟩
      · simp only [Finset.mem_filter, inc, mem_edgeFinset]
        exact ⟨⟨hw.1, Sym2.mem_mk_left v w⟩, (isCutEdge_eq_false_iff x v w).mpr hw.2.symm⟩
      · have hsp := Sym2.other_spec (Sym2.mem_mk_left v w)
        rcases Sym2.eq_iff.mp hsp with ⟨_, h⟩ | ⟨h1, _⟩
        · exact h
        · exact ((G.ne_of_adj hw.1) h1).elim
  have hinc_x' : (inc.filter (fun e ↦ isCutEdge x' e = false)).card = cutDeg G x v := by
    unfold cutDeg cutNeighbors
    refine Finset.card_bij (fun e he ↦ Sym2.Mem.other (hv_mem_of_inc he)) ?_ ?_ ?_
    · intro e he
      have hmem : v ∈ e := hv_mem_of_inc he
      have hedge : e ∈ G.edgeFinset := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
      have hcutf : isCutEdge x' e = false := (Finset.mem_filter.mp he).2
      let w := Sym2.Mem.other hmem
      have hspec : s(v, w) = e := Sym2.other_spec hmem
      rw [Finset.mem_filter, mem_neighborFinset]
      have hadj : G.Adj v w := by rwa [← mem_edgeSet, hspec, ← mem_edgeFinset]
      have hne : w ≠ v := (G.ne_of_adj hadj).symm
      have heq : x' v = x' w := (isCutEdge_eq_false_iff x' v w).mp (by rwa [hspec])
      simp only [x', Function.update_self, Function.update_of_ne hne] at heq
      refine ⟨hadj, fun hxw ↦ ?_⟩
      rw [hxw] at heq
      exact Bool.not_ne_self (x v) heq
    · intro e₁ he₁ e₂ he₂ heq
      have h1 := Sym2.other_spec (hv_mem_of_inc he₁)
      have h2 := Sym2.other_spec (hv_mem_of_inc he₂)
      rw [← h1, ← h2, heq]
    · intro w hw
      rw [Finset.mem_filter, mem_neighborFinset] at hw
      have hne : w ≠ v := (G.ne_of_adj hw.1).symm
      refine ⟨s(v, w), ?_, ?_⟩
      · simp only [Finset.mem_filter, inc, mem_edgeFinset]
        refine ⟨⟨hw.1, Sym2.mem_mk_left v w⟩, (isCutEdge_eq_false_iff x' v w).mpr ?_⟩
        simp only [x', Function.update_self, Function.update_of_ne hne]
        cases hxv : x v <;> cases hxw : x w <;> simp_all
      · have hsp := Sym2.other_spec (Sym2.mem_mk_left v w)
        rcases Sym2.eq_iff.mp hsp with ⟨_, h⟩ | ⟨h1, _⟩
        · exact h
        · exact ((G.ne_of_adj hw.1) h1).elim
  rw [hsplit x', hsplit x, hnonInc_eq, hinc_x', hinc_x]
  omega

/-- Flipping vertex `v` preserves `uncutCard G x` iff `2 * uncutDeg G x v = G.degree v`
(i.e. half of `v`'s incident edges are uncut and half are cut). -/
theorem uncutCard_update_not_eq_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → Bool) (v : V) :
    uncutCard G (Function.update x v (!x v)) = uncutCard G x ↔
      2 * uncutDeg G x v = G.degree v := by
  have h1 := uncutCard_update_not G x v
  have h2 := uncutDeg_add_cutDeg G x v
  omega

/-- Symmetry-broken MaxCut energy `E_x` on `FixedConfig v₀` (pinning `v₀ ↦ false`). -/
def maxCutFixedEnergy (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V)
    (y : FixedConfig v₀) : ℝ :=
  maxCutEnergy G (extendFixed v₀ y)

/-- Semantic expansion of `maxCutFixedEnergy`. -/
theorem maxCutFixedEnergy_eq (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V)
    (y : FixedConfig v₀) :
    maxCutFixedEnergy G v₀ y = maxCutEnergy G (extendFixed v₀ y) := by rfl

/-- Exact mean energy of symmetry-broken MaxCut (pinning `v₀ ↦ false`):
`⟨H₁⟩₀ = -|E(G)| / 2` (Section 4.1, Claim 1). -/
theorem meanEnergy_maxCutFixedEnergy (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) :
    meanEnergy (maxCutFixedEnergy G v₀) = -(G.edgeFinset.card : ℝ) / 2 := by
  rw [meanEnergy_eq_sum_div]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card {v : V // v ≠ v₀} := by positivity
  have hsum : ∑ y : FixedConfig v₀, maxCutFixedEnergy G v₀ y =
      -((G.edgeFinset.card : ℝ) * ((2 : ℝ) ^ Fintype.card {v : V // v ≠ v₀} / 2)) := by
    simp only [maxCutFixedEnergy, maxCutEnergy, Finset.sum_neg_distrib, neg_inj]
    have hcard_sum : ∑ y : FixedConfig v₀, (cutCard G (extendFixed v₀ y) : ℝ) =
        ∑ e ∈ G.edgeFinset, ∑ y : FixedConfig v₀,
          (if isCutEdge (extendFixed v₀ y) e = true then (1 : ℝ) else 0) := by
      simp only [cutCard, cutEdges, Finset.card_filter, Nat.cast_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs <;> simp
    rw [hcard_sum]
    have hedge : ∀ e ∈ G.edgeFinset,
        ∑ y : FixedConfig v₀, (if isCutEdge (extendFixed v₀ y) e = true then (1 : ℝ) else 0) =
          (2 : ℝ) ^ Fintype.card {v : V // v ≠ v₀} / 2 := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := G.ne_of_adj (mem_edgeFinset.mp he)
        have hex : ∃ w : {z : V // z ≠ v₀}, (w.1 = u ∧ v ≠ w.1) ∨ (w.1 = v ∧ u ≠ w.1) := by
          by_cases hu : u = v₀
          · exact ⟨⟨v, fun hv ↦ huv (hu.trans hv.symm)⟩, Or.inr ⟨rfl, huv⟩⟩
          · exact ⟨⟨u, hu⟩, Or.inl ⟨rfl, huv.symm⟩⟩
        obtain ⟨w, hw⟩ := hex
        let f : FixedConfig v₀ → FixedConfig v₀ := fun y ↦ Function.update y w (!y w)
        have hf_inv : Function.Involutive f := by
          intro y; funext z
          by_cases hz : z = w
          · subst hz; simp [f]
          · simp [f, Function.update_of_ne hz]
        have hpair :
            ∑ y : FixedConfig v₀,
              (if isCutEdge (extendFixed v₀ y) s(u, v) = true then (1 : ℝ) else 0) =
            ∑ y : FixedConfig v₀,
              (if isCutEdge (extendFixed v₀ (f y)) s(u, v) = true then (1 : ℝ) else 0) :=
          Fintype.sum_equiv hf_inv.toPerm _ _ fun y ↦ by
            simp only [Function.Involutive.coe_toPerm, hf_inv y]
        have hadd :
            (∑ y : FixedConfig v₀,
              (if isCutEdge (extendFixed v₀ y) s(u, v) = true then (1 : ℝ) else 0)) +
            (∑ y : FixedConfig v₀,
              (if isCutEdge (extendFixed v₀ (f y)) s(u, v) = true then (1 : ℝ) else 0)) =
              (2 : ℝ) ^ Fintype.card {v : V // v ≠ v₀} := by
          rw [← Finset.sum_add_distrib]
          have h1 : ∀ y : FixedConfig v₀,
              (if isCutEdge (extendFixed v₀ y) s(u, v) = true then (1 : ℝ) else 0) +
              (if isCutEdge (extendFixed v₀ (f y)) s(u, v) = true then (1 : ℝ) else 0) = 1 := by
            intro y
            have hfext : extendFixed v₀ (f y) =
                Function.update (extendFixed v₀ y) w.1 (!(extendFixed v₀ y w.1)) :=
              extendFixed_update_not v₀ y w
            rw [hfext]
            rcases hw with ⟨hwu, hvw⟩ | ⟨hwv, huw⟩
            · simp only [isCutEdge_mk, ← hwu, Function.update_self, Function.update_of_ne hvw]
              cases extendFixed v₀ y w.1 <;> cases extendFixed v₀ y v <;> norm_num
            · simp only [isCutEdge_mk, ← hwv, Function.update_self, Function.update_of_ne huw]
              cases extendFixed v₀ y u <;> cases extendFixed v₀ y w.1 <;> norm_num
          rw [Finset.sum_congr rfl fun x _ ↦ h1 x, Finset.sum_const, Finset.card_univ,
            Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, mul_one, Nat.cast_pow,
            Nat.cast_ofNat]
        linarith
    rw [Finset.sum_congr rfl hedge, Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  field_simp [hpow_pos.ne']

/-- Existence and uniqueness of the symmetry-broken ground state for a connected bipartite graph
(Section 4, L251). -/
theorem existsUnique_fixed_groundState {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hbip : G.IsBipartite) (v₀ : V) :
    ∃! y_gs : FixedConfig v₀, uncutCard G (extendFixed v₀ y_gs) = 0 := by
  obtain ⟨s, t, hst⟩ := hbip.exists_isBipartiteWith
  classical
  let x₀ : V → Bool :=
    if v₀ ∈ s then (fun v ↦ decide (v ∉ s)) else (fun v ↦ decide (v ∈ s))
  have hx₀_v₀ : x₀ v₀ = false := by
    by_cases hv : v₀ ∈ s <;> simp [x₀, hv]
  have hx₀_zero : uncutCard G x₀ = 0 := by
    rw [uncutCard_eq_zero_iff]
    intro u v hadj
    rcases hst.mem_of_adj hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hv_ns : v ∉ s := Set.disjoint_right.mp hst.disjoint hv
      by_cases h0 : v₀ ∈ s <;> simp [x₀, h0, hu, hv_ns]
    · have hu_ns : u ∉ s := Set.disjoint_right.mp hst.disjoint hu
      by_cases h0 : v₀ ∈ s <;> simp [x₀, h0, hv, hu_ns]
  let y₀ : FixedConfig v₀ := fun w ↦ x₀ w.1
  have hy₀_ext : extendFixed v₀ y₀ = x₀ := by
    funext v
    by_cases hv : v = v₀
    · subst hv; simp [extendFixed, hx₀_v₀]
    · simp [extendFixed, hv, y₀]
  have hy₀_zero : uncutCard G (extendFixed v₀ y₀) = 0 := by rw [hy₀_ext]; exact hx₀_zero
  refine ⟨y₀, hy₀_zero, fun y hy ↦ ?_⟩
  apply extendFixed_injective v₀
  exact eq_of_connected_of_uncutCard_zero hconn hy hy₀_zero
    (by rw [extendFixed_self, extendFixed_self])

/-- When `G` has an edge, `firstExcitedGap G` is achieved by some symmetry-broken configuration
`extendFixed v₀ y` (`y : FixedConfig v₀`). -/
theorem exists_fixed_uncutCard_eq_firstExcitedGap {G : SimpleGraph V} [DecidableRel G.Adj]
    (hE : 0 < G.edgeFinset.card) (v₀ : V) :
    ∃ y : FixedConfig v₀, uncutCard G (extendFixed v₀ y) = firstExcitedGap G := by
  obtain ⟨x, hx_eq⟩ := exists_uncutCard_eq_firstExcitedGap hE
  let x' : V → Bool := if x v₀ = false then x else (fun v ↦ !x v)
  have hx'_v₀ : x' v₀ = false := by
    cases h : x v₀ <;> simp [x', h]
  have hx'_uncut : uncutCard G x' = uncutCard G x := by
    cases h : x v₀
    · simp [x', h]
    · simp [x', h, uncutCard_not]
  let y : FixedConfig v₀ := fun w ↦ x' w.1
  refine ⟨y, ?_⟩
  have hext : extendFixed v₀ y = x' := by
    funext v
    by_cases hv : v = v₀
    · subst hv; simp [extendFixed, hx'_v₀]
    · simp [extendFixed, hv, y]
  rw [hext, hx'_uncut, hx_eq]

omit [DecidableEq V] in
/-- For any bipartite graph `G` with a vertex `v` of positive degree,
`firstExcitedGap G ≤ G.degree v` (obtained by flipping `v` from a bipartition). -/
theorem firstExcitedGap_le_degree_of_bipartite {G : SimpleGraph V} [DecidableRel G.Adj]
    (hbip : G.IsBipartite) {v : V} (hv : 0 < G.degree v) :
    firstExcitedGap G ≤ G.degree v := by
  classical
  obtain ⟨s, t, hst⟩ := hbip.exists_isBipartiteWith
  let x₀ : V → Bool := fun u ↦ decide (u ∈ s)
  have hx₀ : uncutCard G x₀ = 0 := by
    rw [uncutCard_eq_zero_iff]
    intro a b hadj
    rcases hst.mem_of_adj hadj with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hb' : b ∉ s := Set.disjoint_right.mp hst.disjoint hb
      simp [x₀, ha, hb']
    · have ha' : a ∉ s := Set.disjoint_right.mp hst.disjoint ha
      simp [x₀, hb, ha']
  have huncut_v : uncutDeg G x₀ v = 0 := by
    unfold uncutDeg uncutNeighbors
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw
    exact ((uncutCard_eq_zero_iff G x₀).mp hx₀ v w ((mem_neighborFinset G v w).mp hw)).symm
  have hcut_v : cutDeg G x₀ v = G.degree v := by
    have := uncutDeg_add_cutDeg G x₀ v; omega
  have hflip : uncutCard G (Function.update x₀ v (!x₀ v)) = G.degree v := by
    have := uncutCard_update_not G x₀ v; omega
  rw [← hflip]
  exact firstExcitedGap_le_of_pos (by omega)

/-- The local-minima graph `G_loc` of symmetry-broken MaxCut on `G` (pinning `v₀ ↦ false`). -/
noncomputable abbrev maxCutLocGraph (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) :
    SimpleGraph (locSet (maxCutFixedEnergy G v₀) (maxCutFirstExcitedEnergy G)) :=
  locGraph (maxCutFixedEnergy G v₀) (maxCutFirstExcitedEnergy G)

/-- Adjacency characterization of `maxCutLocGraph`: two symmetry-broken first excited
configurations are adjacent iff they differ in a single non-pinned coordinate. -/
theorem maxCutLocGraph_adj (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V)
    (a b : locSet (maxCutFixedEnergy G v₀) (maxCutFirstExcitedEnergy G)) :
    (maxCutLocGraph G v₀).Adj a b ↔
      (indexedHypercubeGraph {v : V // v ≠ v₀}).Adj a.1 b.1 :=
  locGraph_adj _ _ a b

/-- Membership in `locSet` for symmetry-broken MaxCut is equivalent to having `firstExcitedGap G`
uncut edges. -/
theorem mem_maxCutLocSet_iff (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V)
    (y : FixedConfig v₀) :
    y ∈ locSet (maxCutFixedEnergy G v₀) (maxCutFirstExcitedEnergy G) ↔
      uncutCard G (extendFixed v₀ y) = firstExcitedGap G := by
  rw [mem_locSet_iff, maxCutFixedEnergy_eq, maxCutEnergy_eq_uncut, maxCutFirstExcitedEnergy_eq]
  simp only [add_right_inj, Nat.cast_inj]

/-- Degree of a vertex `y` in `maxCutLocGraph G v₀` equals the number of flippable vertices
distinct from `v₀`. -/
theorem degree_maxCutLocGraph_eq_card_flippable (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V)
    [Fintype (locSet (maxCutFixedEnergy G v₀) (maxCutFirstExcitedEnergy G))]
    [DecidableRel (maxCutLocGraph G v₀).Adj]
    (y : locSet (maxCutFixedEnergy G v₀) (maxCutFirstExcitedEnergy G)) :
    (maxCutLocGraph G v₀).degree y =
      ((flippableVerts G (extendFixed v₀ y.1)).erase v₀).card := by
  classical
  have hy_uncut : uncutCard G (extendFixed v₀ y.1) = firstExcitedGap G :=
    (mem_maxCutLocSet_iff G v₀ y.1).mp y.2
  have hadj_iff : ∀ z : locSet (maxCutFixedEnergy G v₀) (maxCutFirstExcitedEnergy G),
      (maxCutLocGraph G v₀).Adj y z ↔
        ∃ w : {v : V // v ≠ v₀}, z.1 = Function.update y.1 w (!y.1 w) := fun z ↦ by
    rw [maxCutLocGraph, locGraph_adj, indexedHypercubeGraph_adj_iff_exists_update_not]
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij
    (fun z hz ↦ (Classical.choose ((hadj_iff z).mp
      ((mem_neighborFinset (maxCutLocGraph G v₀) y z).mp hz))).1) ?_ ?_ ?_
  · intro z hz
    let w := Classical.choose ((hadj_iff z).mp
      ((mem_neighborFinset (maxCutLocGraph G v₀) y z).mp hz))
    have hw_eq : z.1 = Function.update y.1 w (!y.1 w) :=
      Classical.choose_spec ((hadj_iff z).mp
        ((mem_neighborFinset (maxCutLocGraph G v₀) y z).mp hz))
    have hz_uncut : uncutCard G (extendFixed v₀ z.1) = firstExcitedGap G :=
      (mem_maxCutLocSet_iff G v₀ z.1).mp z.2
    rw [hw_eq, extendFixed_update_not, ← hy_uncut, uncutCard_update_not_eq_iff] at hz_uncut
    rw [Finset.mem_erase, mem_flippableVerts_iff]
    exact ⟨w.2, hz_uncut⟩
  · intro z₁ hz₁ z₂ hz₂ heq
    have h1 := Classical.choose_spec ((hadj_iff z₁).mp
      ((mem_neighborFinset (maxCutLocGraph G v₀) y z₁).mp hz₁))
    have h2 := Classical.choose_spec ((hadj_iff z₂).mp
      ((mem_neighborFinset (maxCutLocGraph G v₀) y z₂).mp hz₂))
    have hw_eq : Classical.choose ((hadj_iff z₁).mp
        ((mem_neighborFinset (maxCutLocGraph G v₀) y z₁).mp hz₁)) =
      Classical.choose ((hadj_iff z₂).mp
        ((mem_neighborFinset (maxCutLocGraph G v₀) y z₂).mp hz₂)) := Subtype.ext heq
    exact Subtype.ext (h1.trans (by rw [hw_eq]; exact h2.symm))
  · intro v hv
    rw [Finset.mem_erase, mem_flippableVerts_iff] at hv
    let w : {u : V // u ≠ v₀} := ⟨v, hv.1⟩
    let z_val : FixedConfig v₀ := Function.update y.1 w (!y.1 w)
    have hz_mem : z_val ∈ locSet (maxCutFixedEnergy G v₀) (maxCutFirstExcitedEnergy G) := by
      rw [mem_maxCutLocSet_iff, extendFixed_update_not, ← hy_uncut, uncutCard_update_not_eq_iff]
      exact hv.2
    let z : locSet (maxCutFixedEnergy G v₀) (maxCutFirstExcitedEnergy G) := ⟨z_val, hz_mem⟩
    have hadj : (maxCutLocGraph G v₀).Adj y z := (hadj_iff z).mpr ⟨w, rfl⟩
    refine ⟨z, (mem_neighborFinset _ _ _).mpr hadj, ?_⟩
    have hsp : z_val = Function.update y.1
        (Classical.choose ((hadj_iff z).mp hadj))
        (!y.1 (Classical.choose ((hadj_iff z).mp hadj))) :=
      Classical.choose_spec ((hadj_iff z).mp hadj)
    set w' := Classical.choose ((hadj_iff z).mp hadj)
    suffices w' = w from congrArg Subtype.val this
    by_contra hne
    have hc := congrFun hsp w'
    simp only [z_val, Function.update_self, Function.update_of_ne hne] at hc
    exact Bool.not_ne_self _ hc.symm

/-- The degree of any `y` in `maxCutLocGraph G v₀` is bounded above by
`(flippableVerts G (extendFixed v₀ y.1)).card`. -/
theorem degree_maxCutLocGraph_le_card_flippable (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V)
    [Fintype (locSet (maxCutFixedEnergy G v₀) (maxCutFirstExcitedEnergy G))]
    [DecidableRel (maxCutLocGraph G v₀).Adj]
    (y : locSet (maxCutFixedEnergy G v₀) (maxCutFirstExcitedEnergy G)) :
    (maxCutLocGraph G v₀).degree y ≤ (flippableVerts G (extendFixed v₀ y.1)).card := by
  rw [degree_maxCutLocGraph_eq_card_flippable]
  exact Finset.card_erase_le

end DecidableCutApi

end Papers.arxiv_2304_12872
