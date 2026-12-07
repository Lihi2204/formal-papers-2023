module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chamalee Wickrama Arachchi, Nikolaj Tatti,
   "Jaccard-constrained dense subgraph discovery", arXiv:2308.15936,
   https://arxiv.org/abs/2308.15936. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Probability.LocalitySensitiveHash.MinHash
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jaccard-Weighted Densest Subgraphs: Core Definitions and Extreme Cases

This module formalizes Section 2 (`sec:prel`, Problem 1) of Chamalee Wickrama Arachchi and
Nikolaj Tatti, *"Jaccard-constrained dense subgraph discovery"* (`arXiv:2308.15936`):

- Induced edge sets `inducedEdges` ($E(S)$) and induced degrees `inducedDeg` ($\deg_{G[S]}(v)$) on
  a finite `SimpleGraph`.
- Single-snapshot density `subgraphDensityRat` / `subgraphDensity` ($d(S_i) = |E_i(S_i)|/|S_i|$),
  sum of densities `totalDensityRat` ($d(\mathcal{S}) = \sum_i d(S_i)$), pairwise Jaccard sum
  `jaccardSumRat` ($\sum_{i < j} J(S_i, S_j)$, reusing `Cslib.Probability.jaccard`), and the
  JWDS objective `jwdsScoreRat` / `jwdsScore` ($q(\mathcal{S}; \lambda)$).
- The extreme cases discussed in Section 2: `λ = 0` (independent densest subgraphs) and large `λ`
  (densest common subgraph / DCS, reducing to a flattened weighted graph).
- The decision problem `JWDS` (`JWDSInstance`, `encJWDSInstance`) for `Cslib.Complexity.NPHard`.
-/

public section

namespace Papers.arxiv_2308_15936

open Cslib.Probability
open Turing.MultiTapeTM

section InducedDeg

variable {V : Type*}

/-- The induced degree of `v` inside `S`: number of neighbors of `v` in `G` that belong to `S`. -/
def inducedDeg (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) : ℕ :=
  (S.filter (G.Adj v)).card

/-- Explicit cardinality expression for `inducedDeg`. -/
theorem inducedDeg_eq_card_filter (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) :
    inducedDeg G S v = (S.filter (G.Adj v)).card := by
  rfl

/-- Induced degree is strictly less than `S.card` for `v ∈ S`. -/
theorem inducedDeg_lt_card (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {v : V}
    (hv : v ∈ S) : inducedDeg G S v < S.card := by
  classical
  have hsub : S.filter (G.Adj v) ⊆ S.erase v := by
    intro u hu
    simp only [Finset.mem_filter] at hu
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hu.2).symm, hu.1⟩
  have hle : inducedDeg G S v ≤ (S.erase v).card := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hv] at hle
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨v, hv⟩
  omega

/-- Induced degree after erasing a vertex `u ∈ S` drops by `1` iff `u` and `v` are adjacent. -/
theorem inducedDeg_erase [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    {u v : V} (hu : u ∈ S) :
    inducedDeg G (S.erase u) v =
      if G.Adj v u then inducedDeg G S v - 1 else inducedDeg G S v := by
  unfold inducedDeg
  have hfilt : (S.erase u).filter (G.Adj v) = (S.filter (G.Adj v)).erase u := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  rw [hfilt]
  split_ifs with hadj
  · exact Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hu, hadj⟩)
  · rw [Finset.erase_eq_of_notMem]
    simp [Finset.mem_filter, hadj]

end InducedDeg

section JaccardSum

variable {V : Type*} [DecidableEq V]

/-- Sum of pairwise Jaccard similarities `∑_{i < j} J(S_i, S_j)` over `ℚ`, using
`Cslib.Probability.jaccard`. -/
def jaccardSumRat {k : ℕ} (S : Fin k → Finset V) : ℚ :=
  ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (i < ·), jaccard (S i) (S j)

/-- Explicit double-sum formula for `jaccardSumRat`. -/
theorem jaccardSumRat_eq_sum {k : ℕ} (S : Fin k → Finset V) :
    jaccardSumRat S = ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (i < ·), jaccard (S i) (S j) := by
  rfl

/-- Pairwise Jaccard sum of a constant sequence `(T, …, T)` equals `k.choose 2`. -/
theorem jaccardSumRat_const {k : ℕ} (T : Finset V) :
    jaccardSumRat (fun _ : Fin k => T) = (k.choose 2 : ℚ) := by
  unfold jaccardSumRat
  have h1 : ∀ i : Fin k,
      ∑ j ∈ Finset.univ.filter (i < ·), jaccard T T =
        ((Finset.univ.filter (i < · : Fin k → Prop)).card : ℚ) := by
    intro i
    simp [jaccard_self]
  simp_rw [h1]
  have hcard : ∀ i : Fin k, (Finset.univ.filter (i < · : Fin k → Prop)).card = k - 1 - i.val := by
    intro i
    have hbij : (Finset.univ.filter (i < · : Fin k → Prop)).card =
        (Finset.Ioo i.val k).card := by
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj
        exact Finset.mem_Ioo.mpr ⟨hj, j.isLt⟩
      · intro a _ b _ hab
        exact Fin.ext hab
      · intro m hm
        rw [Finset.mem_Ioo] at hm
        exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
    rw [hbij, Nat.card_Ioo]
    omega
  simp_rw [hcard]
  norm_cast
  have hsum : ∑ i : Fin k, (k - 1 - i.val) = ∑ i ∈ Finset.range k, i := by
    rw [Fin.sum_univ_eq_sum_range (fun x => k - 1 - x) k]
    rw [← Finset.sum_range_reflect (fun x => x) k]
  rw [hsum, Finset.sum_range_id, Nat.choose_two_right]

/-- Upper bound on the pairwise Jaccard sum: `∑_{i < j} J(S_i, S_j) ≤ k.choose 2`. -/
theorem jaccardSumRat_le_choose_two {k : ℕ} (S : Fin k → Finset V) :
    jaccardSumRat S ≤ (k.choose 2 : ℚ) := by
  rw [← jaccardSumRat_const (V := V) (k := k) ∅]
  unfold jaccardSumRat
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [jaccard_self]
  exact jaccard_le_one (S i) (S j)

/-- Nonnegativity of `jaccardSumRat`. -/
theorem jaccardSumRat_nonneg {k : ℕ} (S : Fin k → Finset V) : 0 ≤ jaccardSumRat S := by
  unfold jaccardSumRat
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => jaccard_nonneg (S i) (S j)

end JaccardSum

section CoreDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The set `E(S) ⊆ E(G)` of undirected edges of `G` with both endpoints in `S`. -/
def inducedEdges (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S

/-- Number of edges of `G` induced by the vertex subset `S`. -/
abbrev inducedEdgeCount (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  (inducedEdges G S).card

/-- Membership characterization for `inducedEdges`. -/
theorem mem_inducedEdges {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {e : Sym2 V} :
    e ∈ inducedEdges G S ↔ e ∈ G.edgeFinset ∧ ∀ v ∈ e, v ∈ S := by
  simp [inducedEdges]

/-- An undirected pair `s(u, v)` belongs to `inducedEdges G S` iff `u, v ∈ S` and `G.Adj u v`. -/
theorem sym2_mem_inducedEdges {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {u v : V} :
    s(u, v) ∈ inducedEdges G S ↔ G.Adj u v ∧ u ∈ S ∧ v ∈ S := by
  simp only [mem_inducedEdges, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
    Sym2.mem_iff]
  constructor
  · rintro ⟨hadj, hmem⟩
    exact ⟨hadj, hmem u (Or.inl rfl), hmem v (Or.inr rfl)⟩
  · rintro ⟨hadj, hu, hv⟩
    refine ⟨hadj, fun w hw => ?_⟩
    rcases hw with rfl | rfl <;> assumption

/-- The empty vertex set induces no edges. -/
@[simp]
theorem inducedEdges_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    inducedEdges G ∅ = ∅ := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp [sym2_mem_inducedEdges]

/-- The whole vertex set induces `G.edgeFinset`. -/
@[simp]
theorem inducedEdges_univ (G : SimpleGraph V) [DecidableRel G.Adj] :
    inducedEdges G Finset.univ = G.edgeFinset := by
  ext e
  simp [mem_inducedEdges]

/-- Every induced edge set is a subset of `G.edgeFinset`. -/
theorem inducedEdges_subset_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    inducedEdges G S ⊆ G.edgeFinset :=
  Finset.filter_subset _ _

/-- Induced edges are monotone with respect to vertex-set inclusion. -/
theorem inducedEdges_mono {G : SimpleGraph V} [DecidableRel G.Adj] {S T : Finset V}
    (hST : S ⊆ T) : inducedEdges G S ⊆ inducedEdges G T := fun _ he =>
  mem_inducedEdges.mpr
    ⟨(mem_inducedEdges.mp he).1, fun v hv => hST ((mem_inducedEdges.mp he).2 v hv)⟩

/-- Induced edge count is bounded by `G.edgeFinset.card`. -/
theorem inducedEdgeCount_le_edgeFinset_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : inducedEdgeCount G S ≤ G.edgeFinset.card :=
  Finset.card_le_card (inducedEdges_subset_edgeFinset G S)

/-- Induced edges on a singleton vertex set are empty (simple graphs have no self-loops). -/
@[simp]
theorem inducedEdges_singleton (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    inducedEdges G {v} = ∅ := by
  ext e
  simp only [mem_inducedEdges, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
  intro he hall
  induction e using Sym2.ind with
  | _ x y =>
    have hx : x = v := hall x (Sym2.mem_mk_left x y)
    have hy : y = v := hall y (Sym2.mem_mk_right x y)
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, hx, hy] at he
    exact G.loopless.irrefl v he

/-- Cardinality characterization for `inducedEdgeCount`. -/
theorem inducedEdgeCount_eq_card (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    inducedEdgeCount G S = (inducedEdges G S).card :=
  rfl

/-- Empty vertex sets induce zero edges. -/
@[simp]
theorem inducedEdgeCount_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    inducedEdgeCount G ∅ = 0 := by
  rw [inducedEdgeCount_eq_card, inducedEdges_empty, Finset.card_empty]

/-- Singleton vertex sets induce zero edges. -/
@[simp]
theorem inducedEdgeCount_singleton (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    inducedEdgeCount G {v} = 0 := by
  rw [inducedEdgeCount_eq_card, inducedEdges_singleton, Finset.card_empty]

/-- The full vertex set induces all edges of `G`. -/
@[simp]
theorem inducedEdgeCount_univ (G : SimpleGraph V) [DecidableRel G.Adj] :
    inducedEdgeCount G Finset.univ = G.edgeFinset.card := by
  rw [inducedEdgeCount_eq_card, inducedEdges_univ]

/-- Erasing a vertex `v ∈ S` removes exactly `inducedDeg G S v` edges from `inducedEdges G S`. -/
theorem inducedEdgeCount_erase_add_deg (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    {v : V} (hv : v ∈ S) :
    inducedEdgeCount G (S.erase v) + inducedDeg G S v = inducedEdgeCount G S := by
  have hsub : inducedEdges G (S.erase v) ⊆ inducedEdges G S :=
    inducedEdges_mono (Finset.erase_subset v S)
  have hdiff : inducedEdges G S \ inducedEdges G (S.erase v) =
      (S.filter (G.Adj v)).image (fun u => s(v, u)) := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Finset.mem_sdiff, sym2_mem_inducedEdges, Finset.mem_erase, Finset.mem_image,
        Finset.mem_filter]
      constructor
      · rintro ⟨⟨hxy, hx, hy⟩, hnot⟩
        by_cases hxv : x = v
        · subst hxv
          exact ⟨y, ⟨hy, hxy⟩, rfl⟩
        · by_cases hyv : y = v
          · subst hyv
            exact ⟨x, ⟨hx, hxy.symm⟩, Sym2.eq_swap⟩
          · exact False.elim (hnot ⟨hxy, ⟨hxv, hx⟩, ⟨hyv, hy⟩⟩)
      · rintro ⟨u, ⟨huS, hvu⟩, heq⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨⟨hvu, hv, huS⟩, fun h => h.2.1.1 rfl⟩
        · refine ⟨⟨hvu.symm, huS, hv⟩, fun h => h.2.2.1 rfl⟩
  have hinj : Set.InjOn (fun u => s(v, u)) (S.filter (G.Adj v) : Set V) := by
    intro u₁ _ u₂ _ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hcard : (inducedEdges G S \ inducedEdges G (S.erase v)).card = inducedDeg G S v := by
    rw [hdiff, Finset.card_image_of_injOn hinj, inducedDeg]
  rw [← hcard, Nat.add_comm, Finset.card_sdiff_add_card_eq_card hsub]

/-- Deleting `v ∈ S` reduces the induced edge count by `inducedDeg G S v`. -/
theorem inducedEdgeCount_erase (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {v : V}
    (hv : v ∈ S) :
    inducedEdgeCount G (S.erase v) = inducedEdgeCount G S - inducedDeg G S v := by
  have h := inducedEdgeCount_erase_add_deg G hv
  omega

/-- Induced degree is at most the number of induced edges. -/
theorem inducedDeg_le_inducedEdgeCount (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    {v : V} (hv : v ∈ S) : inducedDeg G S v ≤ inducedEdgeCount G S := by
  have h := inducedEdgeCount_erase_add_deg G hv
  omega

/-- Handshaking identity on an induced subgraph: `2 |E(S)| = ∑ v ∈ S, deg_{G[S]}(v)`. -/
theorem two_mul_inducedEdgeCount (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * inducedEdgeCount G S = ∑ v ∈ S, inducedDeg G S v := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert u s hu ih =>
    have hmem : u ∈ insert u s := Finset.mem_insert_self u s
    have herase : (insert u s).erase u = s := Finset.erase_insert hu
    have hstep := inducedEdgeCount_erase_add_deg G hmem
    rw [herase] at hstep
    rw [Finset.sum_insert hu]
    have hsum : ∑ v ∈ s, inducedDeg G (insert u s) v =
        (∑ v ∈ s, inducedDeg G s v) + inducedDeg G (insert u s) u := by
      have hpoint : ∀ v ∈ s,
          inducedDeg G (insert u s) v = inducedDeg G s v + if G.Adj u v then 1 else 0 := by
        intro v hv
        have hde := inducedDeg_erase G (S := insert u s) (u := u) (v := v) hmem
        rw [herase] at hde
        split_ifs at hde with hvu
        · have huv : G.Adj u v := hvu.symm
          have hpos : 0 < inducedDeg G (insert u s) v :=
            Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hmem, hvu⟩⟩
          simp [huv]
          omega
        · have huv : ¬G.Adj u v := fun h => hvu h.symm
          simp [huv, hde]
      rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib]
      congr 1
      have hdeg : inducedDeg G (insert u s) u = (s.filter (G.Adj u)).card := by
        unfold inducedDeg
        congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hux⟩
          · exact False.elim (G.loopless.irrefl x hux)
          · exact ⟨hx, hux⟩
        · rintro ⟨hx, hux⟩
          exact ⟨Or.inr hx, hux⟩
      rw [hdeg, Finset.card_filter]
    omega

/-- Density of a subgraph `S` in `G` over `ℚ`: `d(S) = |E(S)| / |S|` (with `d(∅) = 0`). -/
def subgraphDensityRat (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℚ :=
  (inducedEdgeCount G S : ℚ) / (S.card : ℚ)

/-- Density of the empty subgraph is `0`. -/
@[simp]
theorem subgraphDensityRat_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    subgraphDensityRat G ∅ = 0 := by
  simp [subgraphDensityRat]

/-- Density of a singleton subgraph is `0`. -/
@[simp]
theorem subgraphDensityRat_singleton (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    subgraphDensityRat G {v} = 0 := by
  simp [subgraphDensityRat]

/-- Explicit ratio formula for `subgraphDensityRat`. -/
theorem subgraphDensityRat_eq_div (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    subgraphDensityRat G S = (inducedEdgeCount G S : ℚ) / (S.card : ℚ) := by
  rfl

/-- Subgraph density is always nonnegative. -/
theorem subgraphDensityRat_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    0 ≤ subgraphDensityRat G S := by
  unfold subgraphDensityRat
  positivity

/-- Subgraph density is bounded above by the total edge count `|E(G)|`. -/
theorem subgraphDensityRat_le_edgeFinset_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : subgraphDensityRat G S ≤ (G.edgeFinset.card : ℚ) := by
  unfold subgraphDensityRat
  by_cases hS : S.card = 0
  · simp [hS]
  · have h1 : (1 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hS
    have h2 : (inducedEdgeCount G S : ℚ) ≤ (G.edgeFinset.card : ℚ) := by
      exact_mod_cast inducedEdgeCount_le_edgeFinset_card G S
    calc (inducedEdgeCount G S : ℚ) / (S.card : ℚ)
        ≤ (inducedEdgeCount G S : ℚ) / 1 := div_le_div_of_nonneg_left (Nat.cast_nonneg _)
          zero_lt_one h1
      _ = (inducedEdgeCount G S : ℚ) := div_one _
      _ ≤ (G.edgeFinset.card : ℚ) := h2

/-- Sum of subgraph densities `d(S) = ∑_{i=1}^k d(S_i)` over `ℚ`. -/
def totalDensityRat {k : ℕ} (G : Fin k → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (S : Fin k → Finset V) : ℚ :=
  ∑ i : Fin k, subgraphDensityRat (G i) (S i)

/-- Explicit sum formula for `totalDensityRat`. -/
theorem totalDensityRat_eq_sum {k : ℕ} (G : Fin k → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (S : Fin k → Finset V) :
    totalDensityRat G S = ∑ i : Fin k, subgraphDensityRat (G i) (S i) := by
  rfl

/-- The JWDS objective `q(S; λ) = d(S) + λ ∑_{i < j} J(S_i, S_j)` over `ℚ`. -/
def jwdsScoreRat {k : ℕ} (G : Fin k → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (S : Fin k → Finset V) (lam : ℚ) : ℚ :=
  totalDensityRat G S + lam * jaccardSumRat S

/-- Explicit formula for `jwdsScoreRat`. -/
theorem jwdsScoreRat_eq {k : ℕ} (G : Fin k → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (S : Fin k → Finset V) (lam : ℚ) :
    jwdsScoreRat G S lam = totalDensityRat G S + lam * jaccardSumRat S := by
  rfl

/-- Single-snapshot density `d(S)` as a real number. -/
def subgraphDensity (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℝ :=
  (subgraphDensityRat G S : ℝ)

/-- Explicit rational-cast formula for `subgraphDensity`. -/
theorem subgraphDensity_eq (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    subgraphDensity G S = (subgraphDensityRat G S : ℝ) := by
  rfl

/-- The JWDS objective `q(S; λ) = d(S) + λ ∑_{i < j} J(S_i, S_j)` for a real weight `λ : ℝ`
(Problem 1, `main.tex:694-702`). -/
def jwdsScore {k : ℕ} (G : Fin k → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (S : Fin k → Finset V) (lam : ℝ) : ℝ :=
  (totalDensityRat G S : ℝ) + lam * (jaccardSumRat S : ℝ)

/-- Explicit formula for `jwdsScore`. -/
theorem jwdsScore_eq {k : ℕ} (G : Fin k → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (S : Fin k → Finset V) (lam : ℝ) :
    jwdsScore G S lam = (totalDensityRat G S : ℝ) + lam * (jaccardSumRat S : ℝ) := by
  rfl

/-- Casting the rational JWDS score to `ℝ` agrees with `jwdsScore`. -/
@[norm_cast]
theorem jwdsScoreRat_cast {k : ℕ} (G : Fin k → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (S : Fin k → Finset V) (lam : ℚ) :
    (jwdsScoreRat G S lam : ℝ) = jwdsScore G S (lam : ℝ) := by
  simp [jwdsScoreRat, jwdsScore]

/-- For distinct vertex subsets `S ≠ T` of a finite ground set `V`, `1 - J(S, T) ≥ 1 / |V|`. -/
theorem one_sub_jaccard_ge_inv_card {S T : Finset V} (hne : S ≠ T) :
    (1 : ℚ) / (Fintype.card V : ℚ) ≤ 1 - jaccard S T := by
  have hunion_ne : (S ∪ T).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hemp
    exact hne (hemp.1.trans hemp.2.symm)
  have hcard_pos : 0 < (S ∪ T).card := Finset.card_pos.mpr hunion_ne
  have hcard_le : (S ∪ T).card ≤ Fintype.card V := Finset.card_le_univ _
  have hlt : (S ∩ T).card < (S ∪ T).card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_union, ?_⟩)
    intro heq
    apply hne
    exact Finset.Subset.antisymm
      (Finset.subset_union_left.trans (heq.symm.subset.trans Finset.inter_subset_right))
      (Finset.subset_union_right.trans (heq.symm.subset.trans Finset.inter_subset_left))
  rw [jaccard_eq_div hunion_ne]
  have hpos_u : (0 : ℚ) < ((S ∪ T).card : ℚ) := by exact_mod_cast hcard_pos
  have h1 : (1 : ℚ) ≤ ((S ∪ T).card : ℚ) - ((S ∩ T).card : ℚ) := by
    have : (S ∩ T).card + 1 ≤ (S ∪ T).card := hlt
    have : ((S ∩ T).card : ℚ) + 1 ≤ ((S ∪ T).card : ℚ) := by exact_mod_cast this
    linarith
  have h2 : (1 : ℚ) / ((S ∪ T).card : ℚ) ≤ 1 - ((S ∩ T).card : ℚ) / ((S ∪ T).card : ℚ) := by
    rw [one_sub_div hpos_u.ne']
    exact div_le_div_of_nonneg_right h1 hpos_u.le
  have h3 : (1 : ℚ) / (Fintype.card V : ℚ) ≤ (1 : ℚ) / ((S ∪ T).card : ℚ) :=
    one_div_le_one_div_of_le hpos_u (by exact_mod_cast hcard_le)
  exact h3.trans h2

/-! ### Extreme cases (Section 2, `main.tex:705-711`) -/

/-- When `λ = 0`, the JWDS objective is simply the sum of individual subgraph densities. -/
@[simp]
theorem jwdsScore_zero {k : ℕ} (G : Fin k → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (S : Fin k → Finset V) :
    jwdsScore G S 0 = ∑ i : Fin k, subgraphDensity (G i) (S i) := by
  simp [jwdsScore, totalDensityRat, subgraphDensity]

/-- At `λ = 0`, a sequence maximizes `jwdsScore` iff each `S i` independently maximizes
`subgraphDensity (G i)`. -/
theorem isMax_jwdsScore_zero_iff {k : ℕ} (G : Fin k → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (S : Fin k → Finset V) :
    (∀ T : Fin k → Finset V, jwdsScore G T 0 ≤ jwdsScore G S 0) ↔
      ∀ i : Fin k, ∀ A : Finset V, subgraphDensity (G i) A ≤ subgraphDensity (G i) (S i) := by
  simp only [jwdsScore_zero]
  constructor
  · intro hmax i A
    have h := hmax (Function.update S i A)
    have hdiff : ∑ j : Fin k, subgraphDensity (G j) (Function.update S i A j) -
        ∑ j : Fin k, subgraphDensity (G j) (S j) =
        subgraphDensity (G i) A - subgraphDensity (G i) (S i) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Function.update_of_ne hji]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    linarith
  · intro hind T
    exact Finset.sum_le_sum fun i _ => hind i (T i)

/-- For a common subgraph `S_i = T` across all snapshots (DCS), the score reduces to the density
of `T` in the flattened edge-multiplicity graph plus `λ * k.choose 2`. -/
theorem jwdsScore_const {k : ℕ} (G : Fin k → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (T : Finset V) (lam : ℝ) :
    jwdsScore G (fun _ => T) lam =
      (∑ i : Fin k, (inducedEdgeCount (G i) T : ℝ)) / (T.card : ℝ) +
        lam * (k.choose 2 : ℝ) := by
  unfold jwdsScore totalDensityRat subgraphDensityRat
  rw [jaccardSumRat_const, Finset.sum_div]
  push_cast
  rfl

/-- The sum of induced edge counts `∑_i |E_i(T)|` equals the total multiplicity of edges
with both endpoints in `T` in the flattened graph sequence (`main.tex:706-708`). -/
theorem sum_inducedEdgeCount_eq_weighted {k : ℕ} (G : Fin k → SimpleGraph V)
    [∀ i, DecidableRel (G i).Adj] (T : Finset V) :
    ∑ i : Fin k, inducedEdgeCount (G i) T =
      ∑ e ∈ Finset.univ.filter (fun e : Sym2 V => ∀ v ∈ e, v ∈ T),
        (Finset.univ.filter fun i : Fin k => e ∈ (G i).edgeFinset).card := by
  have hlhs : ∑ i : Fin k, inducedEdgeCount (G i) T =
      ∑ i : Fin k, ∑ e : Sym2 V,
        if ∀ v ∈ e, v ∈ T then (if e ∈ (G i).edgeFinset then 1 else 0) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inducedEdgeCount, inducedEdges, Finset.card_filter,
      ← Finset.univ_inter (G i).edgeFinset, ← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h1 : e ∈ (G i).edgeFinset <;> by_cases h2 : ∀ v ∈ e, v ∈ T <;> simp [h1, h2]
  rw [hlhs, Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : ∀ v ∈ e, v ∈ T
  · rw [Finset.card_filter]
    simp
  · simp [he]

/-- For sufficiently large `λ` (specifically `λ > (∑_i |E_i|) / 2`, which holds in particular
for `λ = ∑_i |E_i|` when `∑_i |E_i| > 0`), every maximizer of `jwdsScore G · λ` must select the
exact same vertex subset across all snapshots (DCS, `main.tex:705-709`). -/
theorem eq_of_isMax_jwdsScore_large_lam {k : ℕ} (G : Fin k → SimpleGraph V)
    [∀ i, DecidableRel (G i).Adj] {lam : ℝ}
    (hlam : (∑ i : Fin k, ((G i).edgeFinset.card : ℝ)) / 2 < lam)
    {S : Fin k → Finset V}
    (hmax : ∀ T : Fin k → Finset V, jwdsScore G T lam ≤ jwdsScore G S lam) :
    ∀ i j : Fin k, S i = S j := by
  intro i j
  by_contra hne
  wlog hij : i < j generalizing i j
  · have hji : j < i := lt_of_le_of_ne (le_of_not_gt hij) (fun h => hne (by rw [h]))
    exact this j i (Ne.symm hne) hji
  let T : Finset V := Finset.univ.biUnion S
  have hT_nonempty : T.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hSi : S i = ∅ := Finset.subset_empty.mp
      (hemp ▸ Finset.subset_biUnion_of_mem S (Finset.mem_univ i))
    have hSj : S j = ∅ := Finset.subset_empty.mp
      (hemp ▸ Finset.subset_biUnion_of_mem S (Finset.mem_univ j))
    exact hne (hSi.trans hSj.symm)
  have hT_pos : (0 : ℚ) < (T.card : ℚ) := by exact_mod_cast Finset.card_pos.mpr hT_nonempty
  let gapQ : ℚ := ∑ a : Fin k, ∑ b ∈ Finset.univ.filter (a < ·), (1 - jaccard (S a) (S b))
  have hgap_eq : (k.choose 2 : ℚ) - jaccardSumRat S = gapQ := by
    have hconst : (k.choose 2 : ℚ) = jaccardSumRat (fun _ : Fin k => (∅ : Finset V)) :=
      (jaccardSumRat_const (V := V) (k := k) ∅).symm
    rw [hconst]
    unfold jaccardSumRat
    simp only [jaccard_self, ← Finset.sum_sub_distrib]
    rfl
  have hgap_pos_q : 0 < gapQ := by
    have h1 : 0 < 1 - jaccard (S i) (S j) := by
      have hV_pos : (0 : ℚ) < (Fintype.card V : ℚ) := by
        have : Nonempty V := ⟨hT_nonempty.choose⟩
        exact_mod_cast Fintype.card_pos
      have hdiv : (0 : ℚ) < 1 / (Fintype.card V : ℚ) := one_div_pos.mpr hV_pos
      exact lt_of_lt_of_le hdiv (one_sub_jaccard_ge_inv_card hne)
    have hterm : ∀ a : Fin k, 0 ≤
        ∑ b ∈ Finset.univ.filter (a < ·), (1 - jaccard (S a) (S b)) := fun a =>
      Finset.sum_nonneg fun b _ => sub_nonneg.mpr (jaccard_le_one (S a) (S b))
    have hle : 1 - jaccard (S i) (S j) ≤ gapQ :=
      calc 1 - jaccard (S i) (S j)
          ≤ ∑ b ∈ Finset.univ.filter (i < ·), (1 - jaccard (S i) (S b)) :=
            Finset.single_le_sum
              (fun b _ => sub_nonneg.mpr (jaccard_le_one (S i) (S b)))
              (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)
        _ ≤ gapQ := Finset.single_le_sum (fun a _ => hterm a) (Finset.mem_univ i)
    exact lt_of_lt_of_le h1 hle
  have hrow_le_gap : ∀ a : Fin k,
      ∑ b ∈ Finset.univ.erase a, (1 - jaccard (S a) (S b)) ≤ gapQ := by
    intro a
    let f : Fin k → Fin k → ℚ := fun c d => 1 - jaccard (S c) (S d)
    have hf_nn : ∀ c d, 0 ≤ f c d := fun c d => sub_nonneg.mpr (jaccard_le_one (S c) (S d))
    have hf_comm : ∀ c d, f c d = f d c := fun c d => by simp [f, jaccard_comm]
    have hpart : Finset.univ.erase a =
        Finset.univ.filter (a < ·) ∪ Finset.univ.filter (· < a) := by
      ext b
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]
      rw [ne_comm]
      exact ne_iff_lt_or_gt
    have hdisj : Disjoint (Finset.univ.filter (a < ·)) (Finset.univ.filter (· < a)) := by
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb1 hb2
      exact lt_asymm hb1 hb2
    rw [hpart, Finset.sum_union hdisj]
    have hlt_le : ∑ b ∈ Finset.univ.filter (· < a), f a b ≤
        ∑ b ∈ Finset.univ.erase a, ∑ d ∈ Finset.univ.filter (b < ·), f b d := by
      calc ∑ b ∈ Finset.univ.filter (· < a), f a b
          = ∑ b ∈ Finset.univ.filter (· < a), f b a :=
            Finset.sum_congr rfl fun b _ => hf_comm a b
        _ ≤ ∑ b ∈ Finset.univ.filter (· < a),
              ∑ d ∈ Finset.univ.filter (b < ·), f b d :=
            Finset.sum_le_sum fun b hb =>
              Finset.single_le_sum (fun d _ => hf_nn b d)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ a,
                  (Finset.mem_filter.mp hb).2⟩)
        _ ≤ ∑ b ∈ Finset.univ.erase a, ∑ d ∈ Finset.univ.filter (b < ·), f b d :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun b hb => Finset.mem_erase.mpr
                ⟨ne_of_lt (Finset.mem_filter.mp hb).2, Finset.mem_univ b⟩)
              (fun b _ _ => Finset.sum_nonneg fun d _ => hf_nn b d)
    have hsplit_gap : gapQ =
        (∑ b ∈ Finset.univ.filter (a < ·), f a b) +
          ∑ b ∈ Finset.univ.erase a, ∑ d ∈ Finset.univ.filter (b < ·), f b d := by
      dsimp only [gapQ, f]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    linarith
  have hfrac_le_gap : ∀ a : Fin k,
      ((T.card : ℚ) - ((S a).card : ℚ)) / (T.card : ℚ) ≤ gapQ := by
    intro a
    have hSa_sub : S a ⊆ T := Finset.subset_biUnion_of_mem S (Finset.mem_univ a)
    have hsub_eq : (T.card : ℚ) - ((S a).card : ℚ) = ((T \ S a).card : ℚ) := by
      rw [Finset.card_sdiff_of_subset hSa_sub, Nat.cast_sub (Finset.card_le_card hSa_sub)]
    have hcover : T \ S a ⊆ (Finset.univ.erase a).biUnion (fun b => S b \ S a) := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      obtain ⟨b, _, hxb⟩ := Finset.mem_biUnion.mp hx.1
      have hba : b ≠ a := fun h => hx.2 (h ▸ hxb)
      exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩,
        Finset.mem_sdiff.mpr ⟨hxb, hx.2⟩⟩
    have hcard_cover : (T \ S a).card ≤ ∑ b ∈ Finset.univ.erase a, (S b \ S a).card :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    have hdiv_le : ((T.card : ℚ) - ((S a).card : ℚ)) / (T.card : ℚ) ≤
        ∑ b ∈ Finset.univ.erase a, ((S b \ S a).card : ℚ) / (T.card : ℚ) := by
      rw [hsub_eq, ← Finset.sum_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_cover) hT_pos.le
    have hterm_le : ∀ b ∈ Finset.univ.erase a,
        ((S b \ S a).card : ℚ) / (T.card : ℚ) ≤ 1 - jaccard (S a) (S b) := by
      intro b _
      by_cases hU : (S a ∪ S b).Nonempty
      · have hU_pos : (0 : ℚ) < ((S a ∪ S b).card : ℚ) := by
          exact_mod_cast Finset.card_pos.mpr hU
        have hU_le_T : ((S a ∪ S b).card : ℚ) ≤ (T.card : ℚ) := by
          exact_mod_cast Finset.card_le_card (Finset.union_subset hSa_sub
            (Finset.subset_biUnion_of_mem S (Finset.mem_univ b)))
        have hsdiff_sub : S b \ S a ⊆ (S a ∪ S b) \ (S a ∩ S b) := by
          intro x hx
          rw [Finset.mem_sdiff] at hx
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hx.1, fun h =>
            hx.2 (Finset.mem_inter.mp h).1⟩
        have h1 : ((S b \ S a).card : ℚ) / (T.card : ℚ) ≤
            ((S b \ S a).card : ℚ) / ((S a ∪ S b).card : ℚ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hU_pos hU_le_T
        have h2 : ((S b \ S a).card : ℚ) / ((S a ∪ S b).card : ℚ) ≤
            (((S a ∪ S b) \ (S a ∩ S b)).card : ℚ) / ((S a ∪ S b).card : ℚ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsdiff_sub) hU_pos.le
        have h3 : (((S a ∪ S b) \ (S a ∩ S b)).card : ℚ) / ((S a ∪ S b).card : ℚ) =
            1 - jaccard (S a) (S b) := by
          rw [jaccard_eq_div hU, one_sub_div hU_pos.ne',
            ← Nat.cast_sub (Finset.card_le_card Finset.inter_subset_union),
            ← Finset.card_sdiff_of_subset Finset.inter_subset_union]
        exact h1.trans (h2.trans_eq h3)
      · rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hU
        simp only [hU.2, Finset.empty_sdiff, Finset.card_empty, Nat.cast_zero, zero_div,
          sub_nonneg]
        exact jaccard_le_one (S a) ∅
    exact (hdiv_le.trans (Finset.sum_le_sum hterm_le)).trans (hrow_le_gap a)
  have hdens_sub : ∀ a : Fin k,
      subgraphDensityRat (G a) (S a) - subgraphDensityRat (G a) T ≤
        ((G a).edgeFinset.card : ℚ) / 2 * gapQ := by
    intro a
    by_cases he : inducedEdgeCount (G a) (S a) = 0
    · have hd0 : subgraphDensityRat (G a) (S a) = 0 := by simp [subgraphDensityRat, he]
      rw [hd0, zero_sub]
      have h1 : -subgraphDensityRat (G a) T ≤ 0 :=
        neg_nonpos.mpr (subgraphDensityRat_nonneg (G a) T)
      have h2 : 0 ≤ ((G a).edgeFinset.card : ℚ) / 2 * gapQ :=
        mul_nonneg (by positivity) hgap_pos_q.le
      exact h1.trans h2
    · have hSa_sub : S a ⊆ T := Finset.subset_biUnion_of_mem S (Finset.mem_univ a)
      have hSa_two : 2 ≤ (S a).card := by
        obtain ⟨e, he_mem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero he)
        rw [mem_inducedEdges] at he_mem
        obtain ⟨u, v⟩ := e
        have huv : (G a).Adj u v := (G a).mem_edgeFinset.mp he_mem.1
        have hne_uv : u ≠ v := huv.ne
        have hu : u ∈ S a := he_mem.2 u (Sym2.mem_mk_left u v)
        have hv : v ∈ S a := he_mem.2 v (Sym2.mem_mk_right u v)
        exact Finset.one_lt_card.mpr ⟨u, hu, v, hv, hne_uv⟩
      have hSa_pos : (0 : ℚ) < ((S a).card : ℚ) := by
        exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2) hSa_two)
      have hSa_ge2 : (2 : ℚ) ≤ ((S a).card : ℚ) := by exact_mod_cast hSa_two
      have he_mono : (inducedEdgeCount (G a) (S a) : ℚ) ≤ (inducedEdgeCount (G a) T : ℚ) := by
        exact_mod_cast Finset.card_le_card (inducedEdges_mono hSa_sub)
      have he_le_m : (inducedEdgeCount (G a) (S a) : ℚ) ≤ ((G a).edgeFinset.card : ℚ) := by
        exact_mod_cast inducedEdgeCount_le_edgeFinset_card (G a) (S a)
      have hdiff_le : subgraphDensityRat (G a) (S a) - subgraphDensityRat (G a) T ≤
          (inducedEdgeCount (G a) (S a) : ℚ) *
            (((T.card : ℚ) - ((S a).card : ℚ)) / (((S a).card : ℚ) * (T.card : ℚ))) := by
        unfold subgraphDensityRat
        have hdiv : (inducedEdgeCount (G a) (S a) : ℚ) / (T.card : ℚ) ≤
            (inducedEdgeCount (G a) T : ℚ) / (T.card : ℚ) :=
          div_le_div_of_nonneg_right he_mono hT_pos.le
        have hid : (inducedEdgeCount (G a) (S a) : ℚ) / ((S a).card : ℚ) -
            (inducedEdgeCount (G a) (S a) : ℚ) / (T.card : ℚ) =
            (inducedEdgeCount (G a) (S a) : ℚ) *
              (((T.card : ℚ) - ((S a).card : ℚ)) / (((S a).card : ℚ) * (T.card : ℚ))) := by
          field_simp [hSa_pos.ne', hT_pos.ne']
        linarith
      have hnum_nn : 0 ≤ (T.card : ℚ) - ((S a).card : ℚ) := by
        have : (S a).card ≤ T.card := Finset.card_le_card hSa_sub
        have : ((S a).card : ℚ) ≤ (T.card : ℚ) := by exact_mod_cast this
        linarith
      have hprod_le : (inducedEdgeCount (G a) (S a) : ℚ) *
            (((T.card : ℚ) - ((S a).card : ℚ)) / (((S a).card : ℚ) * (T.card : ℚ))) ≤
          ((G a).edgeFinset.card : ℚ) / 2 *
            (((T.card : ℚ) - ((S a).card : ℚ)) / (T.card : ℚ)) := by
        have hstep1 : (inducedEdgeCount (G a) (S a) : ℚ) / ((S a).card : ℚ) ≤
            ((G a).edgeFinset.card : ℚ) / 2 :=
          div_le_div₀ (Nat.cast_nonneg _) he_le_m (by norm_num) hSa_ge2
        have hrew1 : (inducedEdgeCount (G a) (S a) : ℚ) *
            (((T.card : ℚ) - ((S a).card : ℚ)) / (((S a).card : ℚ) * (T.card : ℚ))) =
            ((inducedEdgeCount (G a) (S a) : ℚ) / ((S a).card : ℚ)) *
              (((T.card : ℚ) - ((S a).card : ℚ)) / (T.card : ℚ)) := by
          field_simp [hSa_pos.ne', hT_pos.ne']
        rw [hrew1]
        exact mul_le_mul_of_nonneg_right hstep1 (div_nonneg hnum_nn hT_pos.le)
      have hstep2 : ((G a).edgeFinset.card : ℚ) / 2 *
            (((T.card : ℚ) - ((S a).card : ℚ)) / (T.card : ℚ)) ≤
          ((G a).edgeFinset.card : ℚ) / 2 * gapQ :=
        mul_le_mul_of_nonneg_left (hfrac_le_gap a) (by positivity)
      exact hdiff_le.trans (hprod_le.trans hstep2)
  have htotal_dens_q : totalDensityRat G S - totalDensityRat G (fun _ => T) ≤
      (∑ a : Fin k, ((G a).edgeFinset.card : ℚ)) / 2 * gapQ := by
    unfold totalDensityRat
    rw [← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_le_sum fun a _ => hdens_sub a
  have htotal_dens : (totalDensityRat G S : ℝ) - (totalDensityRat G (fun _ => T) : ℝ) ≤
      (∑ a : Fin k, ((G a).edgeFinset.card : ℝ)) / 2 * (gapQ : ℝ) := by
    have hcast : ((totalDensityRat G S - totalDensityRat G (fun _ => T) : ℚ) : ℝ) ≤
        (((∑ a : Fin k, ((G a).edgeFinset.card : ℚ)) / 2 * gapQ : ℚ) : ℝ) :=
      Rat.cast_le.mpr htotal_dens_q
    push_cast at hcast
    exact hcast
  have hgap_eq_r : (k.choose 2 : ℝ) - (jaccardSumRat S : ℝ) = (gapQ : ℝ) := by
    have hcast : (((k.choose 2 : ℚ) - jaccardSumRat S : ℚ) : ℝ) = (gapQ : ℝ) := by
      rw [hgap_eq]
    push_cast at hcast
    exact hcast
  have hgap_pos : (0 : ℝ) < (gapQ : ℝ) := by exact_mod_cast hgap_pos_q
  have hcmp := hmax (fun _ => T)
  rw [jwdsScore_eq, jwdsScore_eq, jaccardSumRat_const] at hcmp
  push_cast at hcmp
  have hmul : (∑ a : Fin k, ((G a).edgeFinset.card : ℝ)) / 2 * (gapQ : ℝ) <
      lam * (gapQ : ℝ) :=
    mul_lt_mul_of_pos_right hlam hgap_pos
  have hlam_eq : lam * (k.choose 2 : ℝ) - lam * (jaccardSumRat S : ℝ) = lam * (gapQ : ℝ) := by
    rw [← mul_sub, hgap_eq_r]
  linarith

/-- For a non-empty graph sequence (`∑_i |E_i| > 0`), choosing `λ = ∑_i |E_i|` literally as in
Section 2 (`main.tex:705`) forces every maximizer of `jwdsScore` to be constant across snapshots. -/
theorem eq_of_isMax_jwdsScore_sum_edges {k : ℕ} (G : Fin k → SimpleGraph V)
    [∀ i, DecidableRel (G i).Adj]
    (hm : 0 < ∑ i : Fin k, (G i).edgeFinset.card)
    {S : Fin k → Finset V}
    (hmax : ∀ T : Fin k → Finset V,
      jwdsScore G T (∑ i : Fin k, ((G i).edgeFinset.card : ℝ)) ≤
        jwdsScore G S (∑ i : Fin k, ((G i).edgeFinset.card : ℝ))) :
    ∀ i j : Fin k, S i = S j :=
  eq_of_isMax_jwdsScore_large_lam G
    (half_lt_self (show (0 : ℝ) < ∑ i : Fin k, ((G i).edgeFinset.card : ℝ) by
      exact_mod_cast hm))
    hmax

end CoreDefs

/-! ### Decision Problem `JWDS` for `Cslib.Complexity.NPHard` -/

/-- A decision instance of **Jaccard Weighted Densest Subgraphs** (`JWDS`, Problem 1 &
Proposition 1, `main.tex:697-755`): `numVertices` nodes `0, …, n - 1`, a list of snapshot edge
lists, a rational Jaccard weight `lam`, and a rational score threshold `threshold`. -/
@[ext]
structure JWDSInstance where
  /-- Number of vertices `n = |V|` (ground set `Fin numVertices`). -/
  numVertices : ℕ
  /-- Edge lists `E_1, …, E_k` of the `k` graph snapshots. -/
  snapshots : List (List (ℕ × ℕ))
  /-- Jaccard weight parameter `λ`. -/
  lam : ℚ
  /-- Decision threshold on the JWDS objective `q(S; λ)`. -/
  threshold : ℚ
  deriving DecidableEq, Repr, Inhabited

/-- The `i`-th snapshot graph `G_i` of a `JWDSInstance` as a `SimpleGraph (Fin inst.numVertices)`.
Self-loops and out-of-range pairs are ignored, and edges are undirected. -/
def JWDSInstance.snapshotGraph (inst : JWDSInstance) (i : Fin inst.snapshots.length) :
    SimpleGraph (Fin inst.numVertices) :=
  SimpleGraph.fromRel fun u v : Fin inst.numVertices =>
    (u.val, v.val) ∈ inst.snapshots[i.val]

/-- Adjacency characterization for `JWDSInstance.snapshotGraph`. -/
theorem JWDSInstance.snapshotGraph_adj (inst : JWDSInstance) (i : Fin inst.snapshots.length)
    {u v : Fin inst.numVertices} :
    (inst.snapshotGraph i).Adj u v ↔
      u ≠ v ∧ ((u.val, v.val) ∈ inst.snapshots[i.val] ∨
        (v.val, u.val) ∈ inst.snapshots[i.val]) :=
  SimpleGraph.fromRel_adj
    (fun a b : Fin inst.numVertices => (a.val, b.val) ∈ inst.snapshots[i.val]) u v

/-- Computable decidability of adjacency in `JWDSInstance.snapshotGraph`. -/
instance JWDSInstance.instDecidableRelSnapshotGraph (inst : JWDSInstance)
    (i : Fin inst.snapshots.length) : DecidableRel (inst.snapshotGraph i).Adj := fun _ _ =>
  decidable_of_iff _ (inst.snapshotGraph_adj i).symm

/-- Canonical binary/unary encoding of `JWDSInstance`: unary `numVertices`, framed snapshot edge
lists with binary vertex labels, and canonical rational encodings `encRat` for `lam` and
`threshold`. -/
@[expose] def encJWDSInstance : JWDSInstance ↪ List Bool :=
  ⟨fun x =>
    encPair (encPair encUnary (encList (encList (encPair encNat encNat))))
      (encPair encRat encRat)
      ((x.numVertices, x.snapshots), (x.lam, x.threshold)),
   fun a b h => by
    have h' := (encPair _ _).injective h
    cases a
    cases b
    simp_all⟩

/-- The decision language `JWDS`: instances admitting a sequence of vertex subsets
`S : Fin k → Finset (Fin n)` with `jwdsScoreRat ≥ threshold` (equivalently `jwdsScore ≥ threshold`
over `ℝ`). -/
def JWDS : Set JWDSInstance :=
  {x | ∃ S : Fin x.snapshots.length → Finset (Fin x.numVertices),
    x.threshold ≤ jwdsScoreRat x.snapshotGraph S x.lam}

/-- Membership characterization for `JWDS` over `ℚ`. -/
theorem mem_JWDS_iff {x : JWDSInstance} :
    x ∈ JWDS ↔ ∃ S : Fin x.snapshots.length → Finset (Fin x.numVertices),
      x.threshold ≤ jwdsScoreRat x.snapshotGraph S x.lam := by
  rfl

/-- Membership in `JWDS` expressed equivalently over `ℝ`. -/
theorem mem_JWDS_iff_real {x : JWDSInstance} :
    x ∈ JWDS ↔ ∃ S : Fin x.snapshots.length → Finset (Fin x.numVertices),
      (x.threshold : ℝ) ≤ jwdsScore x.snapshotGraph S (x.lam : ℝ) := by
  simp only [JWDS, Set.mem_ofPred_eq, ← jwdsScoreRat_cast, Rat.cast_le]

/-- Constructing a `JWDSInstance` from polynomial-time components is polynomial-time. -/
theorem computableInPolyTime_mk_JWDSInstance {α : Type} {encIn : α ↪ List Bool}
    {nv : α → ℕ} {snaps : α → List (List (ℕ × ℕ))} {lam thresh : α → ℚ}
    (hnv : ComputableInPolyTime nv encIn encUnary)
    (hsnaps : ComputableInPolyTime snaps encIn (encList (encList (encPair encNat encNat))))
    (hlam : ComputableInPolyTime lam encIn encRat)
    (hthresh : ComputableInPolyTime thresh encIn encRat) :
    ComputableInPolyTime (fun a => JWDSInstance.mk (nv a) (snaps a) (lam a) (thresh a))
      encIn encJWDSInstance := by
  have hpair :
      ComputableInPolyTime (fun a => ((nv a, snaps a), (lam a, thresh a))) encIn
        (encPair (encPair encUnary (encList (encList (encPair encNat encNat))))
          (encPair encRat encRat)) :=
    (hnv.prod hsnaps).prod (hlam.prod hthresh)
  exact hpair.of_enc_eq fun _ => rfl

end Papers.arxiv_2308_15936
