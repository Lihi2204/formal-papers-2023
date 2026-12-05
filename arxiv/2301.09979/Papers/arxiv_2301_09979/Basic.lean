module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: János Barát, Zoltán L. Blázsik, "General
   sharp upper bounds on the total coalition number", arXiv:2301.09979,
   https://arxiv.org/abs/2301.09979. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph
public import PaperLib.Combinatorics.TotalDomination.Basic
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.Order.Partition.Finpartition

/-!
# Total Coalitions, Total Coalition Partitions, and Basic Properties

Core definitions and Section 2 results for total coalitions, total coalition partitions, the total
coalition number $TC(G)$, and the total coalition graph $TCG(G, \Psi)$ of finite simple
isolate-free graphs, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2301_09979.IsTotalCoalition`: two disjoint vertex subsets forming a total
  coalition.
- `Papers.arxiv_2301_09979.IsTotalCoalitionPartition`: vertex partition into non-empty non-total
  dominating classes each paired in at least one total coalition.
- `Papers.arxiv_2301_09979.totalCoalitionGraph`: the total coalition graph $TCG(G, \Psi)$.
- `Papers.arxiv_2301_09979.totalCoalitionNumber`: the total coalition number $TC(G)$.
- `Papers.arxiv_2301_09979.IsOptimalTotalCoalitionPartition`: optimality of a total coalition
  partition.
- `Papers.arxiv_2301_09979.finpartitionOfIndexed`: partition of `Finset.univ` from an indexed
  family.
- `Papers.arxiv_2301_09979.starCliqueGraph`: the disjoint union of $s$ stars $K_{1,\ell}$
  with a clique $K_s$ on their centers.
- `Papers.arxiv_2301_09979.totalCoalitionGraph_maxDegree_le`:
  $\Delta(TCG(G, \Psi)) \le \Delta(G)$.
- `Papers.arxiv_2301_09979.totalCoalitionGraph_maxMatchingSize_le`:
  $\nu(TCG(G, \Psi)) \le \Delta(G)$.
- `Papers.arxiv_2301_09979.forall_of_totalCoalitionGraph_maxMatchingSize_eq` and
  `Papers.arxiv_2301_09979.eq_of_totalCoalitionGraph_maxMatchingSize_eq`: structure of
  $TCG(G, \Psi)$ when $\nu(TCG(G, \Psi)) = \Delta(G)$.
- `Papers.arxiv_2301_09979.isVertexCover_neighborSet_of_degree_eq_maxDegree`: neighbors of any
  degree-$\Delta(G)$ vertex in $TCG(G, \Psi)$ form a vertex cover when
  $\Delta(TCG(G, \Psi)) = \Delta(G)$.
- `Papers.arxiv_2301_09979.exists_totalCoalitionGraph_iso`: every finite isolate-free graph is
  realisable as a total coalition graph.

## Source correspondence

Corresponds to Section 1 and Section 2 (, ,
, , , and the unlabelled realization
lemma at lines 126–155) of `arXiv:2301.09979`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_09979

open SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Total Coalitions, Partitions, and Total Coalition Graphs -/

section CoreDefs

variable {V : Type*}

/-- Two vertex subsets `A` and `B` form a **total coalition** in `G` if they are disjoint, neither
`A` nor `B` is a total dominating set of `G`, and `A ∪ B` is a total dominating set of `G`. -/
def IsTotalCoalition (G : SimpleGraph V) (A B : Set V) : Prop :=
  Disjoint A B ∧ ¬ IsTotalDominatingSet G A ∧ ¬ IsTotalDominatingSet G B ∧
    IsTotalDominatingSet G (A ∪ B)

lemma isTotalCoalition_def (G : SimpleGraph V) (A B : Set V) :
    IsTotalCoalition G A B =
      (Disjoint A B ∧ ¬ IsTotalDominatingSet G A ∧ ¬ IsTotalDominatingSet G B ∧
        IsTotalDominatingSet G (A ∪ B)) :=
  rfl

@[grind =]
lemma isTotalCoalition_iff (G : SimpleGraph V) (A B : Set V) :
    IsTotalCoalition G A B ↔
      Disjoint A B ∧ ¬ IsTotalDominatingSet G A ∧ ¬ IsTotalDominatingSet G B ∧
        IsTotalDominatingSet G (A ∪ B) :=
  Iff.rfl

lemma IsTotalCoalition.symm {G : SimpleGraph V} {A B : Set V} (h : IsTotalCoalition G A B) :
    IsTotalCoalition G B A :=
  ⟨h.1.symm, h.2.2.1, h.2.1, Set.union_comm A B ▸ h.2.2.2⟩

lemma IsTotalCoalition.not_self (G : SimpleGraph V) (A : Set V) :
    ¬ IsTotalCoalition G A A := fun h ↦ by
  have hdisj : A = ∅ := disjoint_self.mp h.1
  subst hdisj
  have := h.2.2.2
  rw [Set.union_self] at this
  exact h.2.1 this

lemma IsTotalCoalition.nonempty_left {G : SimpleGraph V} {A B : Set V}
    (h : IsTotalCoalition G A B) : A.Nonempty := by
  by_contra hA
  rw [Set.not_nonempty_iff_eq_empty] at hA
  have hB := h.2.2.2
  rw [hA, Set.empty_union] at hB
  exact h.2.2.1 hB

lemma IsTotalCoalition.nonempty_right {G : SimpleGraph V} {A B : Set V}
    (h : IsTotalCoalition G A B) : B.Nonempty :=
  h.symm.nonempty_left

lemma IsTotalCoalition.hasNoIsolatedVertices {G : SimpleGraph V} {A B : Set V}
    (h : IsTotalCoalition G A B) : G.HasNoIsolatedVertices :=
  h.2.2.2.hasNoIsolatedVertices

/-- A vertex partition `P` of a finite graph `G` is a **total coalition partition** if no class
of `P` is a total dominating set and every class `A ∈ P.parts` forms a total coalition with some
other class `B ∈ P.parts` (`B ≠ A`). -/
def IsTotalCoalitionPartition [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V)) : Prop :=
  (∀ A ∈ P.parts, ¬ IsTotalDominatingSet G (A : Set V)) ∧
    ∀ A ∈ P.parts, ∃ B ∈ P.parts, B ≠ A ∧ IsTotalCoalition G (A : Set V) (B : Set V)

lemma isTotalCoalitionPartition_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V)) :
    IsTotalCoalitionPartition G P =
      ((∀ A ∈ P.parts, ¬ IsTotalDominatingSet G (A : Set V)) ∧
        ∀ A ∈ P.parts, ∃ B ∈ P.parts, B ≠ A ∧ IsTotalCoalition G (A : Set V) (B : Set V)) :=
  rfl

/-- Constructor for `IsTotalCoalitionPartition` from pairwise disjointness and total domination of
paired unions. -/
lemma isTotalCoalitionPartition_of_forall_not_dom [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V))
    (hnot : ∀ A ∈ P.parts, ¬ IsTotalDominatingSet G (A : Set V))
    (hpair : ∀ A ∈ P.parts, ∃ B ∈ P.parts, B ≠ A ∧
      IsTotalDominatingSet G ((A : Set V) ∪ (B : Set V))) :
    IsTotalCoalitionPartition G P := by
  refine ⟨hnot, fun A hA ↦ ?_⟩
  obtain ⟨B, hB, hBA, hdom⟩ := hpair A hA
  exact ⟨B, hB, hBA, Finset.disjoint_coe.mpr (P.disjoint hA hB hBA.symm),
    hnot A hA, hnot B hB, hdom⟩

lemma IsTotalCoalitionPartition.hasNoIsolatedVertices [Fintype V] [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} {P : Finpartition (Finset.univ : Finset V)}
    (hP : IsTotalCoalitionPartition G P) : G.HasNoIsolatedVertices := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv : v ∈ (Finset.univ : Finset V) := Finset.mem_univ v
  rw [← P.sup_parts, Finset.mem_sup] at hv
  obtain ⟨A, hA, _⟩ := hv
  obtain ⟨B, _, _, hcoal⟩ := hP.2 A hA
  exact hcoal.hasNoIsolatedVertices

lemma IsTotalCoalitionPartition.two_le_card [Fintype V] [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} {P : Finpartition (Finset.univ : Finset V)}
    (hP : IsTotalCoalitionPartition G P) : 2 ≤ P.parts.card := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv : v ∈ (Finset.univ : Finset V) := Finset.mem_univ v
  rw [← P.sup_parts, Finset.mem_sup] at hv
  obtain ⟨A, hA, _⟩ := hv
  obtain ⟨B, hB, hBA, _⟩ := hP.2 A hA
  exact Finset.one_lt_card.mpr ⟨A, hA, B, hB, hBA.symm⟩

/-- The **total coalition graph** $TCG(G, P)$ has the partition classes `P.parts` as vertices,
with an edge between two classes iff they form a total coalition in `G`. -/
def totalCoalitionGraph [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V)) : SimpleGraph P.parts where
  Adj A B := IsTotalCoalition G (A.1 : Set V) (B.1 : Set V)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.not_self⟩

@[simp, grind =]
lemma totalCoalitionGraph_adj [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V)) (A B : P.parts) :
    (totalCoalitionGraph G P).Adj A B ↔ IsTotalCoalition G (A.1 : Set V) (B.1 : Set V) :=
  Iff.rfl

/-- Decidable `IsTotalCoalition G (A : Set V) (B : Set V)` on finite graphs with decidable
adjacency. -/
instance instDecidableIsTotalCoalitionCoe [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) :
    Decidable (IsTotalCoalition G (A : Set V) (B : Set V)) := by
  rw [isTotalCoalition_iff, Finset.disjoint_coe, ← Finset.coe_union]
  exact inferInstance

/-- Decidable adjacency on `totalCoalitionGraph G P` when `G.Adj` is decidable. -/
instance instDecidableRelTotalCoalitionGraphAdj [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : Finpartition (Finset.univ : Finset V)) :
    DecidableRel (totalCoalitionGraph G P).Adj :=
  fun A B ↦ instDecidableIsTotalCoalitionCoe G A.1 B.1

/-- Every total coalition graph of a total coalition partition has no isolated vertices. -/
lemma IsTotalCoalitionPartition.hasNoIsolatedVertices_totalCoalitionGraph
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} {P : Finpartition (Finset.univ : Finset V)}
    (hP : IsTotalCoalitionPartition G P) :
    (totalCoalitionGraph G P).HasNoIsolatedVertices := by
  rintro ⟨A, hA⟩
  obtain ⟨B, hB, _, hcoal⟩ := hP.2 A hA
  exact ⟨⟨B, hB⟩, hcoal⟩

/-- The **total coalition number** $TC(G)$ of a finite simple graph `G`: the maximum cardinality of
a total coalition partition of `G`. -/
noncomputable def totalCoalitionNumber [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ P : Finpartition (Finset.univ : Finset V),
    IsTotalCoalitionPartition G P ∧ P.parts.card = k}

lemma totalCoalitionNumber_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    totalCoalitionNumber G =
      sSup {k : ℕ | ∃ P : Finpartition (Finset.univ : Finset V),
        IsTotalCoalitionPartition G P ∧ P.parts.card = k} :=
  rfl

/-- A total coalition partition is **optimal** if its cardinality equals `totalCoalitionNumber G`.
-/
def IsOptimalTotalCoalitionPartition [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V)) : Prop :=
  IsTotalCoalitionPartition G P ∧ P.parts.card = totalCoalitionNumber G

lemma isOptimalTotalCoalitionPartition_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V)) :
    IsOptimalTotalCoalitionPartition G P ↔
      IsTotalCoalitionPartition G P ∧ P.parts.card = totalCoalitionNumber G :=
  Iff.rfl

lemma totalCoalitionNumber_le_card [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    totalCoalitionNumber G ≤ Fintype.card V := by
  refine csSup_le' ?_
  rintro k ⟨P, -, rfl⟩
  exact P.card_parts_le_card.trans_eq (by simp)

lemma le_totalCoalitionNumber_of_isTotalCoalitionPartition [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {P : Finpartition (Finset.univ : Finset V)}
    (hP : IsTotalCoalitionPartition G P) :
    P.parts.card ≤ totalCoalitionNumber G := by
  refine le_csSup ⟨Fintype.card V, ?_⟩ ⟨P, hP, rfl⟩
  rintro k ⟨Q, -, rfl⟩
  exact Q.card_parts_le_card.trans_eq (by simp)

lemma totalCoalitionNumber_le_of_forall_isTotalCoalitionPartition [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {b : ℕ} (hb : ∀ P : Finpartition (Finset.univ : Finset V),
      IsTotalCoalitionPartition G P → P.parts.card ≤ b) :
    totalCoalitionNumber G ≤ b := by
  refine csSup_le' ?_
  rintro k ⟨P, hP, rfl⟩
  exact hb P hP

lemma exists_isOptimalTotalCoalitionPartition_of_pos [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hpos : 0 < totalCoalitionNumber G) :
    ∃ P : Finpartition (Finset.univ : Finset V), IsOptimalTotalCoalitionPartition G P := by
  have hne : {k : ℕ | ∃ P : Finpartition (Finset.univ : Finset V),
      IsTotalCoalitionPartition G P ∧ P.parts.card = k}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    simp [totalCoalitionNumber_def, hempty] at hpos
  have hbdd : BddAbove {k : ℕ | ∃ P : Finpartition (Finset.univ : Finset V),
      IsTotalCoalitionPartition G P ∧ P.parts.card = k} :=
    ⟨Fintype.card V, fun _ ⟨Q, _, hq⟩ ↦ hq ▸ Q.card_parts_le_card.trans_eq (by simp)⟩
  obtain ⟨P, hP, hcard⟩ := Nat.sSup_mem hne hbdd
  exact ⟨P, hP, hcard⟩

/-- Build a `Finpartition Finset.univ` from a family of pairwise disjoint nonempty
finsets covering `Finset.univ`. -/
noncomputable def finpartitionOfIndexed [Fintype V] {ι : Type*} [Fintype ι] [DecidableEq V]
    (C : ι → Finset V)
    (hdisj : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hne : ∀ i, (C i).Nonempty)
    (hcov : ∀ v : V, ∃ i, v ∈ C i) :
    Finpartition (Finset.univ : Finset V) where
  parts := Finset.univ.image C
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hB
    exact hdisj fun hij ↦ hAB (congrArg C hij)
  sup_parts := by
    ext v
    simp only [Finset.sup_eq_biUnion, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and, iff_true]
    obtain ⟨i, hi⟩ := hcov v
    exact ⟨C i, ⟨i, rfl⟩, hi⟩
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi
    exact (hne i).ne_empty hi

@[simp]
lemma mem_finpartitionOfIndexed_parts [Fintype V] {ι : Type*} [Fintype ι] [DecidableEq V]
    (C : ι → Finset V)
    (hdisj : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hne : ∀ i, (C i).Nonempty)
    (hcov : ∀ v : V, ∃ i, v ∈ C i) (A : Finset V) :
    A ∈ (finpartitionOfIndexed C hdisj hne hcov).parts ↔ ∃ i, C i = A := by
  simp [finpartitionOfIndexed]

lemma finpartitionOfIndexed_parts_card [Fintype V] {ι : Type*} [Fintype ι] [DecidableEq V]
    (C : ι → Finset V) (hinj : Function.Injective C)
    (hdisj : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hne : ∀ i, (C i).Nonempty)
    (hcov : ∀ v : V, ∃ i, v ∈ C i) :
    (finpartitionOfIndexed C hdisj hne hcov).parts.card = Fintype.card ι := by
  rw [finpartitionOfIndexed, Finset.card_image_of_injective _ hinj, Finset.card_univ]

lemma isTotalCoalition_image_iff {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (A B : Set V) :
    IsTotalCoalition H (e '' A) (e '' B) ↔ IsTotalCoalition G A B := by
  refine ⟨fun ⟨hdisj, hnA, hnB, hAB⟩ ↦ ?_, fun ⟨hdisj, hnA, hnB, hAB⟩ ↦ ?_⟩
  · refine ⟨(Set.disjoint_image_iff e.injective).mp hdisj,
      mt (PaperLib.SimpleGraph.Iso.isTotalDominatingSet_image_iff e A).mpr hnA,
      mt (PaperLib.SimpleGraph.Iso.isTotalDominatingSet_image_iff e B).mpr hnB, ?_⟩
    rw [← PaperLib.SimpleGraph.Iso.isTotalDominatingSet_image_iff e, Set.image_union]
    exact hAB
  · refine ⟨hdisj.image e.injective.injOn (Set.subset_univ A) (Set.subset_univ B),
      mt (PaperLib.SimpleGraph.Iso.isTotalDominatingSet_image_iff e A).mp hnA,
      mt (PaperLib.SimpleGraph.Iso.isTotalDominatingSet_image_iff e B).mp hnB, ?_⟩
    rw [← Set.image_union, PaperLib.SimpleGraph.Iso.isTotalDominatingSet_image_iff e]
    exact hAB

/-- The canonical **star-clique graph** with `s` centers (forming a clique $K_s$) and `l`
private leaves attached to each center ($s$ disjoint stars $K_{1, l}$ with centers joined into
$K_s$). -/
def starCliqueGraph (s l : ℕ) : SimpleGraph (Fin s ⊕ (Fin s × Fin l)) where
  Adj x y := match x, y with
    | .inl i, .inl j => i ≠ j
    | .inl i, .inr (j, _) => i = j
    | .inr (i, _), .inl j => i = j
    | .inr _, .inr _ => False
  symm := ⟨fun x y ↦ by cases x <;> cases y <;> simp [eq_comm]⟩
  loopless := ⟨fun x ↦ by cases x <;> simp⟩

@[simp]
lemma starCliqueGraph_adj_inl_inl (s l : ℕ) (i j : Fin s) :
    (starCliqueGraph s l).Adj (.inl i) (.inl j) ↔ i ≠ j := Iff.rfl

@[simp]
lemma starCliqueGraph_adj_inl_inr (s l : ℕ) (i j : Fin s) (a : Fin l) :
    (starCliqueGraph s l).Adj (.inl i) (.inr (j, a)) ↔ i = j := Iff.rfl

@[simp]
lemma starCliqueGraph_adj_inr_inl (s l : ℕ) (i j : Fin s) (a : Fin l) :
    (starCliqueGraph s l).Adj (.inr (i, a)) (.inl j) ↔ i = j := Iff.rfl

@[simp]
lemma starCliqueGraph_adj_inr_inr (s l : ℕ) (p q : Fin s × Fin l) :
    (starCliqueGraph s l).Adj (.inr p) (.inr q) ↔ False := Iff.rfl

end CoreDefs

/-! ### 2. Basic Properties of the Total Coalition Graph (Section 2) -/

section BasicLemmas

variable {V : Type*}

/-- Every total dominating set `S` of a finite graph `G` satisfies $|V| \le |S| \cdot \Delta(G)$. -/
lemma card_le_card_mul_maxDegree_of_isTotalDominatingSet [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} (hS : IsTotalDominatingSet G (S : Set V)) :
    Fintype.card V ≤ S.card * G.maxDegree := by
  classical
  have hcov : (Finset.univ : Finset V) ⊆ S.biUnion fun u ↦ G.neighborFinset u := by
    intro v _
    obtain ⟨u, huS, hvu⟩ := hS v
    exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_coe.mp huS, (mem_neighborFinset G u v).mpr hvu.symm⟩
  calc
    Fintype.card V = (Finset.univ : Finset V).card := (Finset.card_univ).symm
    _ ≤ (S.biUnion fun u ↦ G.neighborFinset u).card := Finset.card_le_card hcov
    _ ≤ ∑ u ∈ S, (G.neighborFinset u).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ S, G.maxDegree := Finset.sum_le_sum fun u _ ↦ by
        rw [card_neighborFinset_eq_degree]
        exact G.degree_le_maxDegree u
    _ = S.card * G.maxDegree := by simp

/-- The maximum degree of $TCG(G, \Psi)$ is at most the maximum degree of `G`. -/
theorem totalCoalitionGraph_maxDegree_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Finpartition (Finset.univ : Finset V)}
    (hP : IsTotalCoalitionPartition G P) :
    (totalCoalitionGraph G P).maxDegree ≤ G.maxDegree := by
  classical
  refine maxDegree_le_of_forall_degree_le _ _ fun A ↦ ?_
  have hnotA : ¬ IsTotalDominatingSet G (A.1 : Set V) := hP.1 A.1 A.2
  rw [isTotalDominatingSet_iff, not_forall] at hnotA
  obtain ⟨v, hv⟩ := hnotA
  push Not at hv
  have hinj : ∀ B ∈ (totalCoalitionGraph G P).neighborFinset A,
      ∃ w ∈ G.neighborFinset v, w ∈ B.1 := by
    intro B hB
    have hadj : IsTotalCoalition G (A.1 : Set V) (B.1 : Set V) :=
      (mem_neighborFinset _ A B).mp hB
    obtain ⟨w, hwAB, hvw⟩ := hadj.2.2.2 v
    rcases hwAB with hwA | hwB
    · exact (hv w hwA hvw).elim
    · exact ⟨w, (mem_neighborFinset G v w).mpr hvw, Finset.mem_coe.mp hwB⟩
  choose f hfN hfB using hinj
  calc
    (totalCoalitionGraph G P).degree A
        = ((totalCoalitionGraph G P).neighborFinset A).card :=
          (card_neighborFinset_eq_degree _ _).symm
    _ = (((totalCoalitionGraph G P).neighborFinset A).attach.image
          fun B ↦ f B.1 B.2).card := by
          rw [Finset.card_image_of_injective]
          · simp
          · intro ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩ h
            apply Subtype.ext
            by_contra hne
            have hdisj := P.disjoint B₁.2 B₂.2 (Subtype.coe_ne_coe.mpr hne)
            have heq : f B₁ hB₁ = f B₂ hB₂ := h
            exact Finset.disjoint_left.mp hdisj (hfB B₁ hB₁) (heq ▸ hfB B₂ hB₂)
    _ ≤ (G.neighborFinset v).card := Finset.card_le_card fun w hw ↦ by
          obtain ⟨⟨B, hB⟩, -, rfl⟩ := Finset.mem_image.mp hw
          exact hfN B hB
    _ = G.degree v := card_neighborFinset_eq_degree G v
    _ ≤ G.maxDegree := G.degree_le_maxDegree v

/-- Helper: every edge `e` of a matching `M` in `TCG(G, P)` contributes two disjoint classes whose
union is total dominating, so `|V| ≤ (|A| + |B|) * Δ(G)`. -/
lemma card_le_edge_classes_mul_maxDegree [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Finpartition (Finset.univ : Finset V)} {e : Sym2 P.parts}
    (he : e ∈ (totalCoalitionGraph G P).edgeSet) :
    Fintype.card V ≤
      (Sym2.lift ⟨fun (A B : P.parts) ↦ A.1.card + B.1.card, fun _ _ ↦ add_comm _ _⟩ e) *
        G.maxDegree := by
  induction e using Sym2.ind with | _ A B =>
  have hadj : IsTotalCoalition G (A.1 : Set V) (B.1 : Set V) := he
  have hdisj : Disjoint A.1 B.1 := Finset.disjoint_coe.mp hadj.1
  have hunion : IsTotalDominatingSet G (((A.1 ∪ B.1 : Finset V)) : Set V) := by
    rw [Finset.coe_union]
    exact hadj.2.2.2
  have hcard := card_le_card_mul_maxDegree_of_isTotalDominatingSet hunion
  rwa [Finset.card_union_of_disjoint hdisj] at hcard

/-- Helper: summing `|A| + |B|` over all edges `e` of a matching `M` in `TCG(G, P)` is at most
`|V|`. -/
lemma sum_edge_classes_card_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {P : Finpartition (Finset.univ : Finset V)} {M : Finset (Sym2 P.parts)}
    (hM : (totalCoalitionGraph G P).IsMatchingSet (M : Set (Sym2 P.parts))) :
    ∑ e ∈ M,
      Sym2.lift ⟨fun (A B : P.parts) ↦ A.1.card + B.1.card, fun _ _ ↦ add_comm _ _⟩ e ≤
      Fintype.card V := by
  classical
  have hsum_parts :
      ∑ A ∈ edgeMatchingVerts M, A.1.card ≤ Fintype.card V := by
    calc
      ∑ A ∈ edgeMatchingVerts M, A.1.card
          = ((edgeMatchingVerts M).biUnion fun A : P.parts ↦ A.1).card := by
            rw [Finset.card_biUnion]
            intro A _ B _ hAB
            exact P.disjoint A.2 B.2 (Subtype.coe_ne_coe.mpr hAB)
      _ ≤ Fintype.card V := Finset.card_le_univ _
  have hsum_eq :
      ∑ e ∈ M,
        Sym2.lift ⟨fun (A B : P.parts) ↦ A.1.card + B.1.card, fun _ _ ↦ add_comm _ _⟩ e =
        ∑ A ∈ edgeMatchingVerts M, A.1.card := by
    rw [edgeMatchingVerts_def, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      have hnd : ¬ e.IsDiag := hM.not_isDiag he
      induction e using Sym2.ind with | _ A B =>
      have hAB : A ≠ B := by simpa using hnd
      have hto : (s(A, B) : Sym2 P.parts).toFinset = {A, B} := by
        ext x; simp [Sym2.mem_toFinset]
      rw [hto, Finset.sum_pair hAB]
      rfl
    · intro e₁ he₁ e₂ he₂ hne
      exact Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
        Set.disjoint_left.mp (hM.2 he₁ he₂ hne)
          (Sym2.mem_toFinset.mp hv₁) (Sym2.mem_toFinset.mp hv₂)
  rw [hsum_eq]
  exact hsum_parts

/-- The maximum matching size of $TCG(G, \Psi)$ is at most the maximum degree of `G`:
$\nu(TCG(G, \Psi)) \le \Delta(G)$. -/
theorem totalCoalitionGraph_maxMatchingSize_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (P : Finpartition (Finset.univ : Finset V)) :
    (totalCoalitionGraph G P).maxMatchingSize ≤ G.maxDegree := by
  cases isEmpty_or_nonempty V
  · rw [maxMatchingSize_le_iff]
    intro M hM
    suffices hM0 : M = ∅ by simp [hM0]
    ext e
    simp only [Finset.notMem_empty, iff_false]
    intro he
    induction e using Sym2.ind with | _ A B =>
    obtain ⟨v, _⟩ := P.nonempty_of_mem_parts A.2
    exact isEmptyElim v
  rw [maxMatchingSize_le_iff]
  intro M hM
  have hVpos : 0 < Fintype.card V := Fintype.card_pos
  have hmul : M.card * Fintype.card V ≤ G.maxDegree * Fintype.card V := by
    calc
      M.card * Fintype.card V
          = ∑ _e ∈ M, Fintype.card V := by simp [mul_comm]
      _ ≤ ∑ e ∈ M,
            (Sym2.lift ⟨fun (A B : P.parts) ↦ A.1.card + B.1.card,
              fun _ _ ↦ add_comm _ _⟩ e) * G.maxDegree :=
            Finset.sum_le_sum fun e he ↦ card_le_edge_classes_mul_maxDegree (hM.1 he)
      _ = (∑ e ∈ M,
            Sym2.lift ⟨fun (A B : P.parts) ↦ A.1.card + B.1.card,
              fun _ _ ↦ add_comm _ _⟩ e) * G.maxDegree := (Finset.sum_mul _ _ _).symm
      _ ≤ Fintype.card V * G.maxDegree :=
            Nat.mul_le_mul_right G.maxDegree (sum_edge_classes_card_le hM)
      _ = G.maxDegree * Fintype.card V := mul_comm _ _
  exact Nat.le_of_mul_le_mul_right hmul hVpos

/-- If $\nu(TCG(G, \Psi)) = \Delta(G)$ for a nonempty isolate-free graph `G`, then for any
matching `M` of $TCG(G, \Psi)$ of size $\Delta(G)$, every edge `{A, B}` of `M` satisfies
`(|A| + |B|) * Δ(G) = |V|`, every vertex of $TCG(G, \Psi)$ is incident to `M`, and the number
of partition classes is `2 * Δ(G)`. -/
theorem forall_of_totalCoalitionGraph_maxMatchingSize_eq [Fintype V] [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.HasNoIsolatedVertices)
    {P : Finpartition (Finset.univ : Finset V)}
    {M : Finset (Sym2 P.parts)}
    (hM : (totalCoalitionGraph G P).IsMatchingSet (M : Set (Sym2 P.parts)))
    (hMcard : M.card = G.maxDegree) :
    (∀ A B : P.parts, s(A, B) ∈ M → (A.1.card + B.1.card) * G.maxDegree = Fintype.card V) ∧
      (∀ A : P.parts, ∃ e ∈ M, A ∈ e) ∧
      P.parts.card = 2 * G.maxDegree := by
  classical
  have hΔpos : 0 < G.maxDegree := PaperLib.SimpleGraph.HasNoIsolatedVertices.one_le_maxDegree hG
  let w : Sym2 P.parts → ℕ :=
    Sym2.lift ⟨fun (A B : P.parts) ↦ A.1.card + B.1.card, fun _ _ ↦ add_comm _ _⟩
  have hterm : ∀ e ∈ M, Fintype.card V ≤ w e * G.maxDegree := fun e he ↦
    card_le_edge_classes_mul_maxDegree (hM.1 he)
  have hsum_parts : ∑ A ∈ edgeMatchingVerts M, A.1.card ≤ Fintype.card V := by
    calc
      ∑ A ∈ edgeMatchingVerts M, A.1.card
          = ((edgeMatchingVerts M).biUnion fun A : P.parts ↦ A.1).card := by
            rw [Finset.card_biUnion]
            intro A _ B _ hAB
            exact P.disjoint A.2 B.2 (Subtype.coe_ne_coe.mpr hAB)
      _ ≤ Fintype.card V := Finset.card_le_univ _
  have hsum_eq_verts : ∑ e ∈ M, w e = ∑ A ∈ edgeMatchingVerts M, A.1.card := by
    rw [edgeMatchingVerts_def, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      have hnd : ¬ e.IsDiag := hM.not_isDiag he
      induction e using Sym2.ind with | _ A B =>
      have hAB : A ≠ B := by simpa using hnd
      have hto : (s(A, B) : Sym2 P.parts).toFinset = {A, B} := by
        ext x; simp [Sym2.mem_toFinset]
      rw [hto, Finset.sum_pair hAB]
      rfl
    · intro e₁ he₁ e₂ he₂ hne
      exact Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
        Set.disjoint_left.mp (hM.2 he₁ he₂ hne)
          (Sym2.mem_toFinset.mp hv₁) (Sym2.mem_toFinset.mp hv₂)
  have hsum_ub : (∑ e ∈ M, w e) * G.maxDegree ≤ Fintype.card V * G.maxDegree :=
    Nat.mul_le_mul_right G.maxDegree (hsum_eq_verts ▸ hsum_parts)
  have hsum_lb : Fintype.card V * G.maxDegree ≤ (∑ e ∈ M, w e) * G.maxDegree := by
    calc
      Fintype.card V * G.maxDegree
          = G.maxDegree * Fintype.card V := mul_comm _ _
      _ = ∑ _e ∈ M, Fintype.card V := by simp [hMcard]
      _ ≤ ∑ e ∈ M, w e * G.maxDegree := Finset.sum_le_sum hterm
      _ = (∑ e ∈ M, w e) * G.maxDegree := (Finset.sum_mul _ _ _).symm
  have hterm_eq : ∀ e ∈ M, w e * G.maxDegree = Fintype.card V := by
    intro e he
    by_contra hne
    have hlt : Fintype.card V < w e * G.maxDegree := lt_of_le_of_ne (hterm e he) (Ne.symm hne)
    have hstrict : ∑ _e ∈ M, Fintype.card V < ∑ e ∈ M, w e * G.maxDegree :=
      Finset.sum_lt_sum hterm ⟨e, he, hlt⟩
    rw [Finset.sum_const, hMcard, smul_eq_mul, mul_comm, ← Finset.sum_mul] at hstrict
    omega
  have hsum_eq_V : ∑ A ∈ edgeMatchingVerts M, A.1.card = Fintype.card V := by
    have hmul_eq : (∑ A ∈ edgeMatchingVerts M, A.1.card) * G.maxDegree =
        Fintype.card V * G.maxDegree := by
      rw [← hsum_eq_verts]
      exact le_antisymm hsum_ub hsum_lb
    exact Nat.eq_of_mul_eq_mul_right hΔpos hmul_eq
  have hbi_eq : (edgeMatchingVerts M).biUnion (fun A : P.parts ↦ A.1) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_biUnion]
    · exact hsum_eq_V
    · intro A _ B _ hAB
      exact P.disjoint A.2 B.2 (Subtype.coe_ne_coe.mpr hAB)
  have hall_matched : ∀ A : P.parts, ∃ e ∈ M, A ∈ e := by
    intro A
    obtain ⟨v, hvA⟩ := P.nonempty_of_mem_parts A.2
    have hv_univ : v ∈ (edgeMatchingVerts M).biUnion (fun B : P.parts ↦ B.1) := by
      rw [hbi_eq]; exact Finset.mem_univ v
    obtain ⟨B, hBM, hvB⟩ := Finset.mem_biUnion.mp hv_univ
    have hAB : B = A := by
      by_contra hne
      exact Finset.disjoint_left.mp (P.disjoint B.2 A.2 (Subtype.coe_ne_coe.mpr hne)) hvB hvA
    rw [hAB] at hBM
    exact (mem_edgeMatchingVerts_iff).mp hBM
  have huniv_eq : (edgeMatchingVerts M) = Finset.univ := by
    ext A
    simp only [Finset.mem_univ, iff_true, mem_edgeMatchingVerts_iff]
    exact hall_matched A
  have hcard_parts : P.parts.card = 2 * G.maxDegree := by
    have h1 : (edgeMatchingVerts M).card = 2 * M.card := hM.card_edgeMatchingVerts
    rw [huniv_eq, Finset.card_univ, Fintype.card_coe, hMcard] at h1
    exact h1
  exact ⟨fun A B hab ↦ hterm_eq s(A, B) hab, hall_matched, hcard_parts⟩

/-- If $\nu(TCG(G, \Psi)) = \Delta(G)$ for a nonempty isolate-free graph `G`, then there exists a
maximum matching `M` of $TCG(G, \Psi)$ of size $\Delta(G)$, every edge `{A, B}` of `M` satisfies
`(|A| + |B|) * Δ(G) = |V|`, every vertex of $TCG(G, \Psi)$ is incident to `M`, and the number of
partition classes is `2 * Δ(G)`. -/
theorem eq_of_totalCoalitionGraph_maxMatchingSize_eq [Fintype V] [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.HasNoIsolatedVertices)
    {P : Finpartition (Finset.univ : Finset V)}
    (heq : (totalCoalitionGraph G P).maxMatchingSize = G.maxDegree) :
    ∃ M : Finset (Sym2 P.parts),
      (totalCoalitionGraph G P).IsMatchingSet (M : Set (Sym2 P.parts)) ∧
      M.card = G.maxDegree ∧
      (∀ A B : P.parts, s(A, B) ∈ M → (A.1.card + B.1.card) * G.maxDegree = Fintype.card V) ∧
      (∀ A : P.parts, ∃ e ∈ M, A ∈ e) ∧
      P.parts.card = 2 * G.maxDegree := by
  obtain ⟨M, hM, hMcard⟩ := (totalCoalitionGraph G P).exists_isMatchingSet_card_eq_maxMatchingSize
  rw [heq] at hMcard
  obtain ⟨h1, h2, h3⟩ := forall_of_totalCoalitionGraph_maxMatchingSize_eq hG hM hMcard
  exact ⟨M, hM, hMcard, h1, h2, h3⟩

/-- If $\Delta(TCG(G, \Psi)) = \Delta(G)$, then the neighbors of any vertex of degree $\Delta(G)$
in $TCG(G, \Psi)$ form a vertex cover of $TCG(G, \Psi)$. -/
theorem isVertexCover_neighborSet_of_degree_eq_maxDegree [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finpartition (Finset.univ : Finset V)}
    (hP : IsTotalCoalitionPartition G P)
    {A : P.parts} (hdegA : (totalCoalitionGraph G P).degree A = G.maxDegree) :
    (totalCoalitionGraph G P).IsVertexCover ((totalCoalitionGraph G P).neighborSet A) := by
  classical
  have hnotA : ¬ IsTotalDominatingSet G (A.1 : Set V) := hP.1 A.1 A.2
  rw [isTotalDominatingSet_iff, not_forall] at hnotA
  obtain ⟨v, hv⟩ := hnotA
  push Not at hv
  have hinj : ∀ B ∈ (totalCoalitionGraph G P).neighborFinset A,
      ∃ w ∈ G.neighborFinset v, w ∈ B.1 := by
    intro B hB
    have hadj : IsTotalCoalition G (A.1 : Set V) (B.1 : Set V) :=
      (mem_neighborFinset _ A B).mp hB
    obtain ⟨w, hwAB, hvw⟩ := hadj.2.2.2 v
    rcases hwAB with hwA | hwB
    · exact (hv w hwA hvw).elim
    · exact ⟨w, (mem_neighborFinset G v w).mpr hvw, Finset.mem_coe.mp hwB⟩
  choose f hfN hfB using hinj
  let S : Finset V := ((totalCoalitionGraph G P).neighborFinset A).attach.image
    fun B ↦ f B.1 B.2
  have hS_sub : S ⊆ G.neighborFinset v := by
    intro w hw
    obtain ⟨⟨B, hB⟩, -, rfl⟩ := Finset.mem_image.mp hw
    exact hfN B hB
  have hS_card : S.card = G.maxDegree := by
    rw [Finset.card_image_of_injective]
    · simp [card_neighborFinset_eq_degree, hdegA]
    · intro ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩ h
      apply Subtype.ext
      by_contra hne
      have hdisj := P.disjoint B₁.2 B₂.2 (Subtype.coe_ne_coe.mpr hne)
      have heq : f B₁ hB₁ = f B₂ hB₂ := h
      exact Finset.disjoint_left.mp hdisj (hfB B₁ hB₁) (heq ▸ hfB B₂ hB₂)
  have hS_eq : S = G.neighborFinset v := by
    refine Finset.eq_of_subset_of_card_le hS_sub ?_
    rw [hS_card, card_neighborFinset_eq_degree]
    exact G.degree_le_maxDegree v
  intro B C hBC
  obtain ⟨w, hwBC, hvw⟩ := hBC.2.2.2 v
  have hwN : w ∈ S := hS_eq ▸ (mem_neighborFinset G v w).mpr hvw
  obtain ⟨⟨D, hD⟩, -, rfl⟩ := Finset.mem_image.mp hwN
  have hwD : f D hD ∈ D.1 := hfB D hD
  rcases hwBC with hwB | hwC
  · left
    have hBD : B = D := by
      by_contra hne
      exact Finset.disjoint_left.mp (P.disjoint B.2 D.2 (Subtype.coe_ne_coe.mpr hne))
        (Finset.mem_coe.mp hwB) hwD
    rw [hBD]
    exact (mem_neighborFinset _ A D).mp hD
  · right
    have hCD : C = D := by
      by_contra hne
      exact Finset.disjoint_left.mp (P.disjoint C.2 D.2 (Subtype.coe_ne_coe.mpr hne))
        (Finset.mem_coe.mp hwC) hwD
    rw [hCD]
    exact (mem_neighborFinset _ A D).mp hD

section Realization

private abbrev RealizationVertex (G : SimpleGraph V) : Type _ :=
  V ⊕ {p : V × V // G.Adj p.1 p.2} ⊕ {e : Sym2 V // ¬ e.IsDiag ∧ e ∉ G.edgeSet}

private noncomputable def realizationOutsideChoice [Fintype V] [DecidableEq V]
    (e : Sym2 V) (hne : (Finset.univ \ e.toFinset).Nonempty) : V :=
  hne.choose

private def realizationGraph (G : SimpleGraph V) :
    SimpleGraph (RealizationVertex G) where
  Adj x y := match x, y with
    | .inl a, .inl b => a ≠ b
    | .inl a, .inr (.inl p) => a ≠ p.1.1
    | .inr (.inl p), .inl a => a ≠ p.1.1
    | .inl a, .inr (.inr e) => a ∉ e.1
    | .inr (.inr e), .inl a => a ∉ e.1
    | .inr _, .inr _ => False
  symm := ⟨fun x y ↦ by
    cases x with
    | inl a => cases y with
      | inl b => exact ne_comm.mp
      | inr y => cases y <;> exact id
    | inr x => cases x <;> cases y with
      | inl a => exact id
      | inr y => cases y <;> exact id⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | inl a => exact h rfl
    | inr x => cases x <;> exact h⟩

private noncomputable def realizationClass [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (i : V) : Finset (RealizationVertex G) := by
  classical
  exact Finset.univ.filter fun x ↦ match x with
    | .inl a => a = i
    | .inr (.inl p) => p.1.2 = i
    | .inr (.inr e) =>
        if hne : (Finset.univ \ e.1.toFinset).Nonempty then
          realizationOutsideChoice e.1 hne = i
        else False

/-- Every finite isolate-free graph `G` is isomorphic to the total coalition graph $TCG(H, \pi)$
of some finite isolate-free graph `H` and total coalition partition $\pi$. -/
theorem exists_totalCoalitionGraph_iso.{u} {V : Type u} [Finite V] (G : SimpleGraph V)
    (hG : G.HasNoIsolatedVertices) :
    ∃ (W : Type u) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W)
      (P : Finpartition (Finset.univ : Finset W)),
      H.HasNoIsolatedVertices ∧ IsTotalCoalitionPartition H P ∧
        Nonempty (G ≃g totalCoalitionGraph H P) := by
  classical
  cases nonempty_fintype V
  cases isEmpty_or_nonempty V
  · refine ⟨V, inferInstance, inferInstance, ⊥, ⊥, fun v ↦ isEmptyElim v,
      ⟨fun A hA ↦ by simp at hA, fun A hA ↦ by simp at hA⟩, ⟨?_⟩⟩
    exact
      { toFun := fun v ↦ isEmptyElim v
        invFun := fun A ↦ by have := A.2; simp at this
        left_inv := fun v ↦ isEmptyElim v
        right_inv := fun A ↦ by have := A.2; simp at this
        map_rel_iff' := fun {a} ↦ isEmptyElim a }
  have hnonempty_diff : ∀ e : {e : Sym2 V // ¬ e.IsDiag ∧ e ∉ G.edgeSet},
      (Finset.univ \ e.1.toFinset).Nonempty := by
    rintro ⟨e, _, hne_edge⟩
    induction e using Sym2.ind with | _ i j =>
    obtain ⟨k, hik⟩ := hG i
    have hki : k ≠ i := hik.ne'
    have hkj : k ≠ j := fun h ↦ hne_edge (h ▸ hik)
    exact ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, by simp [Sym2.mem_toFinset, hki, hkj]⟩⟩
  let C := realizationClass G
  have hmem_C : ∀ (i : V) (x : RealizationVertex G),
      x ∈ C i ↔ match x with
        | .inl a => a = i
        | .inr (.inl p) => p.1.2 = i
        | .inr (.inr e) => realizationOutsideChoice e.1 (hnonempty_diff e) = i := by
    intro i x
    simp only [C, realizationClass, Finset.mem_filter, Finset.mem_univ, true_and]
    cases x with
    | inl a => rfl
    | inr x => cases x with
      | inl p => rfl
      | inr e => simp [hnonempty_diff e]
  have hinj : Function.Injective C := by
    intro i j hij
    have hi : (.inl i : RealizationVertex G) ∈ C j := hij ▸ (hmem_C i (.inl i)).mpr rfl
    exact (hmem_C j (.inl i)).mp hi
  have hdisj : Pairwise fun i j ↦ Disjoint (C i) (C j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    rw [hmem_C] at hxi hxj
    cases x with
    | inl a => exact hij (hxi.symm.trans hxj)
    | inr x => cases x with
      | inl p => exact hij (hxi.symm.trans hxj)
      | inr e => exact hij (hxi.symm.trans hxj)
  have hne : ∀ i, (C i).Nonempty := fun i ↦ ⟨.inl i, (hmem_C i (.inl i)).mpr rfl⟩
  have hcov : ∀ x : RealizationVertex G, ∃ i, x ∈ C i := by
    intro x
    cases x with
    | inl a => exact ⟨a, (hmem_C a (.inl a)).mpr rfl⟩
    | inr x => cases x with
      | inl p => exact ⟨p.1.2, (hmem_C p.1.2 (.inr (.inl p))).mpr rfl⟩
      | inr e =>
          exact ⟨realizationOutsideChoice e.1 (hnonempty_diff e),
            (hmem_C _ (.inr (.inr e))).mpr rfl⟩
  let P := finpartitionOfIndexed C hdisj hne hcov
  have hnot_dom : ∀ A ∈ P.parts, ¬ IsTotalDominatingSet (realizationGraph G) (A : Set _) := by
    intro A hA
    obtain ⟨i, rfl⟩ := (mem_finpartitionOfIndexed_parts C hdisj hne hcov A).mp hA
    obtain ⟨j, hij⟩ := hG i
    intro hdom
    obtain ⟨w, hwC, hadj⟩ := hdom (.inr (.inl ⟨(i, j), hij⟩))
    have hwC' := (hmem_C i w).mp (Finset.mem_coe.mp hwC)
    cases w with
    | inl a =>
        simp only [realizationGraph] at hadj
        exact hadj hwC'
    | inr w => cases w <;> exact hadj
  have hadj_iff : ∀ i j : V, i ≠ j →
      (IsTotalDominatingSet (realizationGraph G) ((C i : Set _) ∪ (C j : Set _)) ↔ G.Adj i j) := by
    intro i j hij
    refine ⟨fun hdom ↦ ?_, fun hadj_ij x ↦ ?_⟩
    · by_contra hnadj
      have hnd : ¬ (s(i, j) : Sym2 _).IsDiag := Sym2.mk_isDiag_iff.not.mpr hij
      have hne_edge : s(i, j) ∉ G.edgeSet := hnadj
      obtain ⟨w, hw, hadj⟩ := hdom (.inr (.inr ⟨s(i, j), hnd, hne_edge⟩))
      rcases hw with hwi | hwj
      · have hwi' := (hmem_C i w).mp (Finset.mem_coe.mp hwi)
        cases w with
        | inl a =>
            dsimp only at hwi'
            subst hwi'
            exact hadj (Sym2.mem_mk_left a j)
        | inr w => cases w <;> exact hadj
      · have hwj' := (hmem_C j w).mp (Finset.mem_coe.mp hwj)
        cases w with
        | inl a =>
            dsimp only at hwj'
            subst hwj'
            exact hadj (Sym2.mem_mk_right i a)
        | inr w => cases w <;> exact hadj
    · cases x with
      | inl a =>
          by_cases hai : a = i
          · exact ⟨.inl j, Set.mem_union_right _ (Finset.mem_coe.mpr ((hmem_C j _).mpr rfl)),
              by simp [realizationGraph, hai, hij]⟩
          · exact ⟨.inl i, Set.mem_union_left _ (Finset.mem_coe.mpr ((hmem_C i _).mpr rfl)),
              by simp [realizationGraph, hai]⟩
      | inr x => cases x with
        | inl p =>
            by_cases hpi : i = p.1.1
            · exact ⟨.inl j, Set.mem_union_right _ (Finset.mem_coe.mpr ((hmem_C j _).mpr rfl)),
                by simp [realizationGraph, ← hpi, hij.symm]⟩
            · exact ⟨.inl i, Set.mem_union_left _ (Finset.mem_coe.mpr ((hmem_C i _).mpr rfl)),
                by simp [realizationGraph, hpi]⟩
        | inr e =>
            by_cases hie : i ∈ e.1
            · have hje : j ∉ e.1 := by
                intro hje
                obtain ⟨e₁, _, hne_e⟩ := e
                have heq : e₁ = s(i, j) := by
                  induction e₁ using Sym2.ind with | _ a b =>
                  dsimp only at hie hje
                  rcases Sym2.mem_iff.mp hie with rfl | rfl <;>
                    rcases Sym2.mem_iff.mp hje with h1 | h2
                  · exact (hij h1.symm).elim
                  · subst h2; rfl
                  · subst h1; exact Sym2.eq_swap
                  · exact (hij h2.symm).elim
                exact hne_e (heq ▸ hadj_ij)
              exact ⟨.inl j, Set.mem_union_right _ (Finset.mem_coe.mpr ((hmem_C j _).mpr rfl)),
                hje⟩
            · exact ⟨.inl i, Set.mem_union_left _ (Finset.mem_coe.mpr ((hmem_C i _).mpr rfl)),
                hie⟩
  have hP : IsTotalCoalitionPartition (realizationGraph G) P := by
    refine isTotalCoalitionPartition_of_forall_not_dom _ P hnot_dom fun A hA ↦ ?_
    obtain ⟨i, rfl⟩ := (mem_finpartitionOfIndexed_parts C hdisj hne hcov A).mp hA
    obtain ⟨j, hij⟩ := hG i
    exact ⟨C j, (mem_finpartitionOfIndexed_parts C hdisj hne hcov _).mpr ⟨j, rfl⟩,
      fun h ↦ hij.ne (hinj h).symm, (hadj_iff i j hij.ne).mpr hij⟩
  have hH_iso : (realizationGraph G).HasNoIsolatedVertices := by
    let i₀ : V := Classical.arbitrary V
    obtain ⟨j₀, hij₀⟩ := hG i₀
    have hdom : IsTotalDominatingSet (realizationGraph G) ((C i₀ : Set _) ∪ (C j₀ : Set _)) :=
      (hadj_iff i₀ j₀ hij₀.ne).mpr hij₀
    exact hdom.hasNoIsolatedVertices
  let eParts : V ≃ P.parts :=
    { toFun := fun i ↦ ⟨C i, (mem_finpartitionOfIndexed_parts C hdisj hne hcov _).mpr ⟨i, rfl⟩⟩
      invFun := fun A ↦ Classical.choose
        ((mem_finpartitionOfIndexed_parts C hdisj hne hcov A.1).mp A.2)
      left_inv := fun i ↦ hinj (Classical.choose_spec
        ((mem_finpartitionOfIndexed_parts C hdisj hne hcov (C i)).mp
          ((mem_finpartitionOfIndexed_parts C hdisj hne hcov _).mpr ⟨i, rfl⟩)))
      right_inv := fun A ↦ Subtype.ext (Classical.choose_spec
        ((mem_finpartitionOfIndexed_parts C hdisj hne hcov A.1).mp A.2)) }
  have hisoP : G ≃g totalCoalitionGraph (realizationGraph G) P :=
    { toEquiv := eParts
      map_rel_iff' := fun {i j} ↦ by
        simp only [totalCoalitionGraph_adj, isTotalCoalition_iff, eParts, Equiv.coe_fn_mk]
        refine ⟨fun ⟨_, _, _, hdom⟩ ↦ ?_, fun hadj ↦ ?_⟩
        · by_cases hij : i = j
          · subst hij
            rw [Set.union_self] at hdom
            exact (hnot_dom (C i)
              ((mem_finpartitionOfIndexed_parts C hdisj hne hcov _).mpr ⟨i, rfl⟩) hdom).elim
          · exact (hadj_iff i j hij).mp hdom
        · have hij : i ≠ j := hadj.ne
          exact ⟨Finset.disjoint_coe.mpr (hdisj hij),
            hnot_dom (C i) ((mem_finpartitionOfIndexed_parts C hdisj hne hcov _).mpr ⟨i, rfl⟩),
            hnot_dom (C j) ((mem_finpartitionOfIndexed_parts C hdisj hne hcov _).mpr ⟨j, rfl⟩),
            (hadj_iff i j hij).mpr hadj⟩ }
  exact ⟨RealizationVertex G, inferInstance, inferInstance, realizationGraph G, P, hH_iso, hP,
    ⟨hisoP⟩⟩

end Realization

end BasicLemmas

end Papers.arxiv_2301_09979
