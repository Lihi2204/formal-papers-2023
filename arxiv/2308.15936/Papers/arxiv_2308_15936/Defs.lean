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

/-- For sufficiently large `λ` (specifically `λ > |V| * ∑_i |E_i|`), every maximizer of
`jwdsScore G · λ` must select the exact same vertex subset across all snapshots (DCS). -/
theorem eq_of_isMax_jwdsScore_large_lam {k : ℕ} (G : Fin k → SimpleGraph V)
    [∀ i, DecidableRel (G i).Adj] {lam : ℝ}
    (hlam : (Fintype.card V : ℝ) * (∑ i : Fin k, ((G i).edgeFinset.card : ℝ)) < lam)
    {S : Fin k → Finset V}
    (hmax : ∀ T : Fin k → Finset V, jwdsScore G T lam ≤ jwdsScore G S lam) :
    ∀ i j : Fin k, S i = S j := by
  intro i j
  by_contra hne
  wlog hij : i < j generalizing i j
  · have hji : j < i := lt_of_le_of_ne (le_of_not_gt hij) (fun h => hne (by rw [h]))
    exact this j i (Ne.symm hne) hji
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have : Nonempty V := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      exact hne (Subsingleton.elim _ _)
    exact_mod_cast Fintype.card_pos
  have hjac_gap_q : (1 : ℚ) / (Fintype.card V : ℚ) ≤ 1 - jaccard (S i) (S j) :=
    one_sub_jaccard_ge_inv_card hne
  have hjac_sum_gap_q : jaccardSumRat S + 1 / (Fintype.card V : ℚ) ≤ (k.choose 2 : ℚ) := by
    have hconst : (k.choose 2 : ℚ) = jaccardSumRat (fun _ : Fin k => (∅ : Finset V)) :=
      (jaccardSumRat_const (V := V) (k := k) ∅).symm
    rw [hconst]
    unfold jaccardSumRat
    have hsub : (∑ a : Fin k, ∑ b ∈ Finset.univ.filter (a < ·),
          jaccard (∅ : Finset V) ∅) -
        (∑ a : Fin k, ∑ b ∈ Finset.univ.filter (a < ·), jaccard (S a) (S b)) =
        ∑ a : Fin k, ∑ b ∈ Finset.univ.filter (a < ·), (1 - jaccard (S a) (S b)) := by
      simp only [jaccard_self, ← Finset.sum_sub_distrib]
    have hge : 1 - jaccard (S i) (S j) ≤
        ∑ a : Fin k, ∑ b ∈ Finset.univ.filter (a < ·), (1 - jaccard (S a) (S b)) := by
      have hterm : ∀ a : Fin k, 0 ≤
          ∑ b ∈ Finset.univ.filter (a < ·), (1 - jaccard (S a) (S b)) := fun a =>
        Finset.sum_nonneg fun b _ => sub_nonneg.mpr (jaccard_le_one (S a) (S b))
      calc 1 - jaccard (S i) (S j)
          ≤ ∑ b ∈ Finset.univ.filter (i < ·), (1 - jaccard (S i) (S b)) :=
            Finset.single_le_sum
              (fun b _ => sub_nonneg.mpr (jaccard_le_one (S i) (S b)))
              (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)
        _ ≤ ∑ a : Fin k, ∑ b ∈ Finset.univ.filter (a < ·), (1 - jaccard (S a) (S b)) :=
            Finset.single_le_sum (fun a _ => hterm a) (Finset.mem_univ i)
    linarith
  have hjac_sum_gap : (jaccardSumRat S : ℝ) + 1 / (Fintype.card V : ℝ) ≤ (k.choose 2 : ℝ) := by
    have hcast : ((jaccardSumRat S + 1 / (Fintype.card V : ℚ) : ℚ) : ℝ) ≤
        ((k.choose 2 : ℚ) : ℝ) := Rat.cast_le.mpr hjac_sum_gap_q
    push_cast at hcast
    exact hcast
  have hdens_le : (totalDensityRat G S : ℝ) ≤ ∑ a : Fin k, ((G a).edgeFinset.card : ℝ) := by
    unfold totalDensityRat
    push_cast
    exact Finset.sum_le_sum fun a _ =>
      by exact_mod_cast subgraphDensityRat_le_edgeFinset_card (G a) (S a)
  have hlam_pos : 0 < lam := by
    have hnn : 0 ≤ (Fintype.card V : ℝ) * (∑ a : Fin k, ((G a).edgeFinset.card : ℝ)) := by
      positivity
    linarith
  have hcmp := hmax (fun _ => ∅)
  have hempty_score : jwdsScore G (fun _ => ∅) lam = lam * (k.choose 2 : ℝ) := by
    rw [jwdsScore_const]
    simp
  rw [hempty_score] at hcmp
  unfold jwdsScore at hcmp
  have hmul : (∑ a : Fin k, ((G a).edgeFinset.card : ℝ)) < lam * (1 / (Fintype.card V : ℝ)) := by
    rw [mul_one_div, lt_div_iff₀ hV_pos, mul_comm]
    exact hlam
  have hstep : lam * ((jaccardSumRat S : ℝ) + 1 / (Fintype.card V : ℝ)) ≤
      lam * (k.choose 2 : ℝ) :=
    mul_le_mul_of_nonneg_left hjac_sum_gap hlam_pos.le
  linarith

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
  SimpleGraph.fromRel_adj _ _ _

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
