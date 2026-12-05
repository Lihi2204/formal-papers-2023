module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loïc Crombez, Guilherme D. da Fonseca,
   Florian Fontan, Yan Gerard, Aldo Gonzalez-Lorenzo, Pascal Lafourcade, Luc Libralesso,
   Benjamin Momège, Jack Spalding-Jamieson, Brandon Zhang, Da Wei Zheng, "Conflict Optimization
   for Binary CSP Applied to Minimum Partition into Plane Subgraphs and Graph Coloring",
   arXiv:2303.09632, https://arxiv.org/abs/2303.09632. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.GreedyColoring
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import PaperLib.Geometry.Euclidean.SegmentGraph
public import Papers.arxiv_2303_09632.GraphColoringOpt
public import Papers.arxiv_2303_09632.PlanePartition

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Degeneracy Order, Easy Vertices, and Greedy Graph Coloring Initializers

Formalizes the degeneracy-order easy-vertex reduction (Section 5, lines 382–385) and the greedy
initial-solution algorithms — arbitrary-order greedy coloring, DSATUR, Welsh–Powell, and
orientation greedy for segment graphs (Section 1.1, lines 170–174; Section 3.1, lines 257–268;
Section 4.1, lines 297–307) — of `arXiv:2303.09632`, reusing upstream
`PaperLib.Combinatorics.SimpleGraph.Degeneracy` and
`CslibFrontier.Foundations.Combinatorics.SimpleGraph.GreedyColoring`.

## Main definitions

* `Papers.arxiv_2303_09632.IsEasyVertexSet`: vertex subset $Y$ whose removal preserves
  $c$-colorability extension for all $c \ge k$.
* `Papers.arxiv_2303_09632.IsPeelingOrderFrom`, `IsPeelingOrder`, `IsMaximalPeelingOrder`:
  iterative $(k - 1)$-degree peeling order $Y$ (`main.tex:384`).
* `Papers.arxiv_2303_09632.kCoreVerts`, `kCore`: the $k$-core remaining after peeling all
  vertices of induced degree $< k$.
* `Papers.arxiv_2303_09632.extendGreedyReverse`: executable reverse-order greedy coloring of
  the peeled vertices $Y$ from last to first (`main.tex:384`).
* `Papers.arxiv_2303_09632.greedyColoring`: executable ordered greedy coloring assigning each
  vertex the smallest non-conflicting color (`main.tex:171`).
* `Papers.arxiv_2303_09632.saturationDegree`, `IsDSATURChoice`: DSATUR saturation degree and
  maximum-saturation / maximum-degree vertex selection (`main.tex:173`).
* `Papers.arxiv_2303_09632.IsWelshPowellOrder`: decreasing-degree ordering (`main.tex:299-302`).
* `Papers.arxiv_2303_09632.segmentOrientation`: segment orientation angle in
  $(-\pi/2, \pi/2]$ (`main.tex:262-265`).

## Main results

* `Papers.arxiv_2303_09632.isEasyVertexSet_of_isPeelingOrder`: any $k$-peeling sequence $Y$
  is an easy vertex set via reverse-order greedy coloring (`main.tex:383-384`).
* `Papers.arxiv_2303_09632.compl_maximal_peelingOrder_eq_kCoreVerts`: the remainder after
  maximal $k$-peeling equals the $k$-core `kCoreVerts G k`.
* `Papers.arxiv_2303_09632.colorable_iff_kCore_colorable`: for $c \ge k$, $G$ is
  $c$-colorable iff `kCore G k` is $c$-colorable.
* `Papers.arxiv_2303_09632.kCoreVerts_empty_iff_isDegenerate`: for $k \ge 1$, the $k$-core is
  empty iff `G.IsDegenerate (k - 1)` (upstream `PaperLib.Combinatorics.SimpleGraph.Degeneracy`).
* `Papers.arxiv_2303_09632.greedyColoring_le_min_index_degree`: Welsh–Powell color bound
  `color (order[i]) ≤ min i (G.degree (order[i]))`.
* `Papers.arxiv_2303_09632.exists_dsatur_coloring`: DSATUR produces a valid coloring using at
  most `G.maxDegree + 1` colors.
* `Papers.arxiv_2303_09632.exists_orientationGreedy_planePartition`: orientation greedy yields
  a valid plane-subgraph partition using at most `(crossingGraph G).maxDegree + 1` colors.
-/

public section

namespace Papers.arxiv_2303_09632

universe u

section DegeneracyEasyVertices

variable {V : Type u}

/-- A set of vertices `Y : Set V` is an *easy vertex set* for target color count `k`
(`main.tex:383-384`) if for every `c ≥ k`, every valid `c`-coloring of the remainder
`G.induce Yᶜ` extends to a valid `c`-coloring of all of `G`. -/
def IsEasyVertexSet (G : SimpleGraph V) (k : ℕ) (Y : Set V) : Prop :=
  ∀ (c : ℕ), k ≤ c → ∀ C₀ : (G.induce Yᶜ).Coloring (Fin c),
    ∃ C : G.Coloring (Fin c), ∀ v : (Yᶜ : Set V), C v.1 = C₀ v

/-- Iterative `k`-peeling sequence starting from a vertex subset `S : Finset V` (`main.tex:384`):
each vertex `v` removed next belongs to the current remaining set `S`, has strictly fewer than
`k` (i.e., at most `k - 1`) neighbors inside `S`, and is removed before peeling `rest`. -/
def IsPeelingOrderFrom [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) : Finset V → List V → Prop
  | _, [] => True
  | S, v :: rest =>
      v ∈ S ∧ (S.filter (G.Adj v)).card < k ∧ IsPeelingOrderFrom G k (S.erase v) rest

/-- A `k`-peeling (degeneracy-order) prefix `Y` of a finite graph `G` (`main.tex:384`). -/
def IsPeelingOrder [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (Y : List V) : Prop :=
  IsPeelingOrderFrom G k Finset.univ Y

/-- A maximal `k`-peeling sequence `Y`: no remaining vertex outside `Y` has fewer than `k`
neighbors in the remaining subgraph (`main.tex:384`). -/
def IsMaximalPeelingOrder [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (Y : List V) : Prop :=
  IsPeelingOrder G k Y ∧
    ∀ v ∈ Finset.univ \ Y.toFinset, k ≤ ((Finset.univ \ Y.toFinset).filter (G.Adj v)).card

/-- Every vertex in a peeling sequence belongs to the initial set `S`. -/
theorem IsPeelingOrderFrom.subset [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} : ∀ {S : Finset V} {Y : List V}, IsPeelingOrderFrom G k S Y → Y.toFinset ⊆ S
  | _, [], _ => Finset.empty_subset _
  | S, v :: rest, ⟨hvS, _, hrest⟩ => by
      intro u hu
      simp only [List.toFinset_cons, Finset.mem_insert] at hu
      rcases hu with rfl | hmem
      · exact hvS
      · exact Finset.erase_subset v S (IsPeelingOrderFrom.subset hrest hmem)

/-- Every peeling sequence is duplicate-free. -/
theorem IsPeelingOrderFrom.nodup [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} : ∀ {S : Finset V} {Y : List V}, IsPeelingOrderFrom G k S Y → Y.Nodup
  | _, [], _ => List.nodup_nil
  | S, v :: rest, ⟨_, _, hrest⟩ => by
      rw [List.nodup_cons]
      refine ⟨fun hvmem ↦ ?_, IsPeelingOrderFrom.nodup hrest⟩
      have hsub := IsPeelingOrderFrom.subset hrest (List.mem_toFinset.mpr hvmem)
      exact (Finset.notMem_erase v S) hsub

/-- Single reverse-greedy coloring step on `Fin c`: assigns `v` the smallest color in `Fin c`
having no neighbor of `v` in `P`, if one exists (`main.tex:384`). -/
def greedyAssignFin [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : ℕ} (P : PartialColoring G (Fin c)) (v : V) : PartialColoring G (Fin c) :=
  match (List.finRange c).find? fun col ↦ decide (P.adjInColorClass v col = ∅) with
  | some col => P.insertVertex v col
  | none => P

/-- **Reverse-order greedy extension** (`main.tex:384`): colors the peeled vertices `Y` from
last to first (`Y.reverse`) using `greedyAssignFin`. -/
def extendGreedyReverse [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : ℕ} (P : PartialColoring G (Fin c)) (Y : List V) : PartialColoring G (Fin c) :=
  Y.reverse.foldl (fun acc v ↦ greedyAssignFin acc v) P

/-- `extendGreedyReverse` folds `greedyAssignFin` from right to left over `Y`. -/
theorem extendGreedyReverse_eq_foldr [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c : ℕ} (P : PartialColoring G (Fin c)) (Y : List V) :
    extendGreedyReverse P Y = Y.foldr (fun v acc ↦ greedyAssignFin acc v) P := by
  dsimp [extendGreedyReverse]
  rw [List.foldl_reverse]

/-- If `v` has strictly fewer than `c` colored neighbors in `P`, then `greedyAssignFin P v`
finds a conflict-free color for `v`, erasing `v` from `P.conflictFinset` and preserving the
color of every other vertex. -/
private lemma greedyAssignFin_spec [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c : ℕ} (P : PartialColoring G (Fin c)) {v : V}
    (hlt : ((Finset.univ \ P.conflictFinset).filter (G.Adj v)).card < c) :
    (greedyAssignFin P v).conflictFinset = P.conflictFinset.erase v ∧
    ∀ u : V, u ≠ v → (greedyAssignFin P v).color u = P.color u := by
  let nbrs := (Finset.univ \ P.conflictFinset).filter (G.Adj v)
  let used : Finset (Fin c) := nbrs.biUnion fun u ↦ (P.color u).toFinset
  have hcard_used : used.card < (Finset.univ : Finset (Fin c)).card := by
    have hbi : used.card ≤ ∑ u ∈ nbrs, (P.color u).toFinset.card := Finset.card_biUnion_le
    have hle1 : ∀ u ∈ nbrs, (P.color u).toFinset.card ≤ 1 := by
      intro u _
      cases P.color u <;> simp
    have hsum : ∑ u ∈ nbrs, (P.color u).toFinset.card ≤ nbrs.card := by
      calc ∑ u ∈ nbrs, (P.color u).toFinset.card
          ≤ ∑ _u ∈ nbrs, 1 := Finset.sum_le_sum hle1
        _ = nbrs.card := by simp
    rw [Finset.card_univ, Fintype.card_fin]
    exact (hbi.trans hsum).trans_lt hlt
  obtain ⟨col₀, _, hcol₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_used
  have hex : ∃ col ∈ List.finRange c, decide (P.adjInColorClass v col = ∅) = true := by
    refine ⟨col₀, List.mem_finRange col₀, decide_eq_true ?_⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    rcases (P.mem_adjInColorClass_iff v col₀ u).mp hu with ⟨hcu, hadj⟩
    have hu_nbr : u ∈ nbrs := by
      simp only [nbrs, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        PartialColoring.mem_conflictFinset]
      exact ⟨by rw [hcu]; exact Option.some_ne_none col₀, hadj.symm⟩
    exact hcol₀ (Finset.mem_biUnion.mpr ⟨u, hu_nbr, by simp [hcu]⟩)
  cases hfind : (List.finRange c).find? (fun col ↦ decide (P.adjInColorClass v col = ∅)) with
  | none =>
    rcases hex with ⟨col, hmem, hpred⟩
    have hfalse := List.find?_eq_none.mp hfind col hmem
    rw [hpred] at hfalse
    exact (hfalse rfl).elim
  | some col =>
    have hdec := List.find?_some (p := fun col ↦ decide (P.adjInColorClass v col = ∅)) hfind
    have hfree : P.adjInColorClass v col = ∅ := of_decide_eq_true hdec
    dsimp [greedyAssignFin]
    rw [hfind]
    refine ⟨by rw [P.conflictFinset_insertVertex v col, hfree, Finset.union_empty], ?_⟩
    intro u huv
    rw [P.insertVertex_of_ne huv col]
    split_ifs with hc
    · exfalso
      have hmem : u ∈ P.adjInColorClass v col :=
        (P.mem_adjInColorClass_iff v col u).mpr ⟨hc.2, hc.1⟩
      rw [hfree] at hmem
      exact Finset.notMem_empty u hmem
    · rfl

/-- Inductive invariant for `extendGreedyReverse` along `IsPeelingOrderFrom`. -/
private lemma extendGreedyReverse_from_spec [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k c : ℕ} (hkc : k ≤ c) :
    ∀ {S : Finset V} {Y : List V}, IsPeelingOrderFrom G k S Y →
      ∀ (P : PartialColoring G (Fin c)),
      P.conflictFinset = (Finset.univ \ S) ∪ Y.toFinset →
      (extendGreedyReverse P Y).conflictFinset = Finset.univ \ S ∧
      ∀ u ∈ S \ Y.toFinset, (extendGreedyReverse P Y).color u = P.color u
  | S, [], _, P, hconf => by
      simp only [List.toFinset_nil, Finset.union_empty] at hconf
      exact ⟨by simpa [extendGreedyReverse] using hconf, fun _ _ ↦ rfl⟩
  | S, v :: rest, ⟨hvS, hdeg, hrest⟩, P, hconf => by
      have hv_not_rest : v ∉ rest := by
        intro hvmem
        exact Finset.notMem_erase v S
          (IsPeelingOrderFrom.subset hrest (List.mem_toFinset.mpr hvmem))
      have hconf' : P.conflictFinset = (Finset.univ \ S.erase v) ∪ rest.toFinset := by
        rw [hconf]
        ext u
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
          List.toFinset_cons, Finset.mem_insert, Finset.mem_erase, not_and]
        by_cases huv : u = v
        · subst huv; simp [hvS]
        · simp [huv]
      obtain ⟨hconf₁, hpres₁⟩ := extendGreedyReverse_from_spec hkc hrest P hconf'
      let P₁ := extendGreedyReverse P rest
      have hcolored : Finset.univ \ P₁.conflictFinset = S.erase v := by
        rw [hconf₁]
        ext u
        simp
      have hlt : ((Finset.univ \ P₁.conflictFinset).filter (G.Adj v)).card < c := by
        rw [hcolored]
        have hsub : (S.erase v).filter (G.Adj v) ⊆ S.filter (G.Adj v) :=
          Finset.filter_subset_filter _ (Finset.erase_subset v S)
        exact ((Finset.card_le_card hsub).trans_lt hdeg).trans_le hkc
      obtain ⟨hconf₂, hpres₂⟩ := greedyAssignFin_spec P₁ hlt
      have heq_step : extendGreedyReverse P (v :: rest) = greedyAssignFin P₁ v := by
        rw [extendGreedyReverse_eq_foldr, List.foldr_cons, ← extendGreedyReverse_eq_foldr]
      rw [heq_step]
      refine ⟨?_, ?_⟩
      · rw [hconf₂, hconf₁]
        ext u
        simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and, not_and]
        by_cases huv : u = v
        · subst huv; simp [hvS]
        · simp [huv]
      · intro u hu
        simp only [Finset.mem_sdiff, List.toFinset_cons, Finset.mem_insert, not_or] at hu
        have hu' : u ∈ S.erase v \ rest.toFinset := by
          simp only [Finset.mem_sdiff, Finset.mem_erase]
          exact ⟨⟨hu.2.1, hu.1⟩, hu.2.2⟩
        exact (hpres₂ u hu.2.1).trans (hpres₁ u hu')

/-- Embedding a coloring of `G.induce {v | v ∉ Y}` as a `PartialColoring` whose conflict set is
precisely `Y.toFinset`. -/
def partialColoringOfCompl [DecidableEq V] {G : SimpleGraph V} {c : ℕ} (Y : List V)
    (C₀ : (G.induce ({v : V | v ∈ Y}ᶜ)).Coloring (Fin c)) : PartialColoring G (Fin c) where
  color v := if h : v ∈ Y then none else some (C₀ ⟨v, h⟩)
  valid u v col hadj hu hv := by
    by_cases hiu : u ∈ Y
    · simp only [hiu, ↓reduceDIte] at hu; cases hu
    · by_cases hiv : v ∈ Y
      · simp only [hiv, ↓reduceDIte] at hv; cases hv
      · simp only [hiu, ↓reduceDIte] at hu
        simp only [hiv, ↓reduceDIte] at hv
        exact C₀.valid (show (G.induce ({x : V | x ∈ Y}ᶜ)).Adj ⟨u, hiu⟩ ⟨v, hiv⟩ from hadj)
          (Option.some.inj (hu.trans hv.symm))

/-- **Easy-vertices / degeneracy-order extension theorem** (`main.tex:382-385`): if `Y` is a
`k`-peeling sequence of a finite graph `G`, then `Y` is an easy vertex set: for any `c ≥ k`,
reverse-order greedy coloring `extendGreedyReverse` extends any `c`-coloring of `V \ Y` to a
valid `c`-coloring of all of `G`. -/
theorem isEasyVertexSet_of_isPeelingOrder [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {Y : List V} (hpeel : IsPeelingOrder G k Y) :
    IsEasyVertexSet G k {v : V | v ∈ Y} := by
  intro c hkc C₀
  let P₀ := partialColoringOfCompl Y C₀
  have hconf₀ : P₀.conflictFinset = (Finset.univ \ Finset.univ) ∪ Y.toFinset := by
    ext u
    simp only [PartialColoring.mem_conflictFinset, P₀, partialColoringOfCompl, Finset.sdiff_self,
      Finset.empty_union, List.mem_toFinset]
    by_cases hu : u ∈ Y <;> simp [hu]
  obtain ⟨hconf_fin, hpres⟩ := extendGreedyReverse_from_spec hkc hpeel P₀ hconf₀
  have hconf_empty_fin : (extendGreedyReverse P₀ Y).conflictFinset = ∅ := by
    rw [hconf_fin, Finset.sdiff_self]
  have hconf_empty : (extendGreedyReverse P₀ Y).conflictSet = ∅ := by
    rw [← (extendGreedyReverse P₀ Y).coe_conflictFinset, hconf_empty_fin, Finset.coe_empty]
  refine ⟨(extendGreedyReverse P₀ Y).toColoring hconf_empty, fun v ↦ ?_⟩
  have hv_mem : v.1 ∈ Finset.univ \ Y.toFinset := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, List.mem_toFinset]
    exact v.2
  have hsome : some ((extendGreedyReverse P₀ Y).toColoring hconf_empty v.1) =
      some (C₀ v) := by
    rw [PartialColoring.some_toColoring, hpres v.1 hv_mem]
    have hv_not : v.1 ∉ Y := v.2
    simp only [P₀, partialColoringOfCompl, hv_not, ↓reduceDIte]
  exact Option.some.inj hsome

/-- **$k$-Colorability reduction via easy vertices** (`main.tex:383-385`): if `Y` is a
`k`-peeling sequence, then for every `c ≥ k`, `G` is `c`-colorable iff the induced subgraph on
`V \ Y` is `c`-colorable. -/
theorem colorable_iff_induce_compl_of_isPeelingOrder [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k c : ℕ} {Y : List V}
    (hpeel : IsPeelingOrder G k Y) (hkc : k ≤ c) :
    G.Colorable c ↔ (G.induce ({v : V | v ∈ Y}ᶜ)).Colorable c := by
  constructor
  · rintro ⟨C⟩
    exact ⟨C.comap (SimpleGraph.Embedding.induce _).toHom⟩
  · rintro ⟨C₀⟩
    obtain ⟨C, _⟩ := isEasyVertexSet_of_isPeelingOrder hpeel c hkc C₀
    exact ⟨C⟩

/-- Strong-induction existence of a maximal peeling sequence starting from any `S : Finset V`. -/
private lemma exists_maximal_peelingOrderFrom [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    ∀ (n : ℕ) (S : Finset V), S.card = n →
      ∃ Y : List V, IsPeelingOrderFrom G k S Y ∧
        ∀ v ∈ S \ Y.toFinset, k ≤ ((S \ Y.toFinset).filter (G.Adj v)).card
  | n, S, hcard => by
      by_cases hlow : ∃ v ∈ S, (S.filter (G.Adj v)).card < k
      · rcases hlow with ⟨v, hvS, hdeg⟩
        have hlt : (S.erase v).card < n := by
          rw [← hcard]
          exact Finset.card_erase_lt_of_mem hvS
        obtain ⟨rest, hrest, hmax⟩ :=
          exists_maximal_peelingOrderFrom G k (S.erase v).card (S.erase v) rfl
        refine ⟨v :: rest, ⟨hvS, hdeg, hrest⟩, ?_⟩
        have hsdiff : S \ (v :: rest).toFinset = S.erase v \ rest.toFinset := by
          ext u
          simp only [Finset.mem_sdiff, List.toFinset_cons, Finset.mem_insert, not_or,
            Finset.mem_erase]
          tauto
        rw [hsdiff]
        exact hmax
      · push Not at hlow
        refine ⟨[], trivial, ?_⟩
        simpa using hlow

/-- **Termination of iterative easy-vertex peeling** (`main.tex:384`): on any finite graph `G`
and target `k`, there exists a maximal `k`-peeling sequence `Y`. -/
theorem exists_isMaximalPeelingOrder [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    ∃ Y : List V, IsMaximalPeelingOrder G k Y :=
  exists_maximal_peelingOrderFrom G k (Fintype.card V) Finset.univ Finset.card_univ

/-- One step of parallel `k`-core peeling on a vertex subset `S`, retaining vertices with at
least `k` neighbors in `S`. -/
def kCoreStep (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V) : Finset V :=
  S.filter fun v ↦ k ≤ (S.filter (G.Adj v)).card

private lemma kCoreStep_subset (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V) :
    kCoreStep G k S ⊆ S :=
  Finset.filter_subset _ S

private lemma kCoreStep_mono (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {S T : Finset V}
    (hST : S ⊆ T) : kCoreStep G k S ⊆ kCoreStep G k T := by
  intro v hv
  simp only [kCoreStep, Finset.mem_filter] at hv ⊢
  exact ⟨hST hv.1, hv.2.trans (Finset.card_le_card (Finset.filter_subset_filter _ hST))⟩

private lemma kCoreStep_eq_self_iff {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {S : Finset V} :
    kCoreStep G k S = S ↔ ∀ v ∈ S, k ≤ (S.filter (G.Adj v)).card := by
  constructor
  · intro h v hv
    rw [← h] at hv
    exact (Finset.mem_filter.mp hv).2
  · intro h
    ext v
    simp only [kCoreStep, Finset.mem_filter, and_iff_left_iff_imp]
    exact h v

private lemma iterate_kCoreStep_eq_of_eq {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {S : Finset V} {t₀ : ℕ} (hfix : kCoreStep G k ((kCoreStep G k)^[t₀] S) =
      (kCoreStep G k)^[t₀] S) :
    ∀ d : ℕ, (kCoreStep G k)^[t₀ + d] S = (kCoreStep G k)^[t₀] S
  | 0 => rfl
  | d + 1 => by
    rw [← Nat.add_assoc, Function.iterate_succ_apply', iterate_kCoreStep_eq_of_eq hfix d, hfix]

/-- The vertex finset of the `k`-core of a finite graph `G` (`main.tex:384`), obtained by
iterating `kCoreStep G k` `|V|` times starting from `Finset.univ`. -/
def kCoreVerts [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Finset V :=
  (kCoreStep G k)^[Fintype.card V] Finset.univ

/-- The induced `k`-core subgraph `G.induce (kCoreVerts G k)`. -/
def kCore [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    SimpleGraph (kCoreVerts G k) :=
  G.induce (kCoreVerts G k : Set V)

/-- Every vertex in `kCoreVerts G k` has at least `k` neighbors inside `kCoreVerts G k`. -/
theorem le_card_filter_adj_kCoreVerts [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) : ∀ v ∈ kCoreVerts G k, k ≤ ((kCoreVerts G k).filter (G.Adj v)).card := by
  rw [← kCoreStep_eq_self_iff]
  by_contra hne
  have hchain : ∀ t ≤ Fintype.card V,
      ((kCoreStep G k)^[t] Finset.univ).card + t ≤ Fintype.card V := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have ih' := ih (Nat.le_of_succ_le ht)
      have hne_t : kCoreStep G k ((kCoreStep G k)^[t] Finset.univ) ≠
          (kCoreStep G k)^[t] Finset.univ := fun hfix ↦ by
        have heq := iterate_kCoreStep_eq_of_eq hfix (Fintype.card V - t)
        rw [Nat.add_sub_of_le (Nat.le_of_succ_le ht)] at heq
        exact hne (by rw [kCoreVerts, heq, hfix])
      have hlt : (kCoreStep G k ((kCoreStep G k)^[t] Finset.univ)).card <
          ((kCoreStep G k)^[t] Finset.univ).card :=
        Finset.card_lt_card ⟨kCoreStep_subset G k _, fun hsub ↦
          hne_t (kCoreStep_eq_self_iff.mpr fun _ hv ↦ (Finset.mem_filter.mp (hsub hv)).2)⟩
      rw [Function.iterate_succ_apply']
      omega
  have hlast := hchain (Fintype.card V) le_rfl
  have hlt : (kCoreStep G k (kCoreVerts G k)).card < (kCoreVerts G k).card :=
    Finset.card_lt_card ⟨kCoreStep_subset G k _, fun hsub ↦
      hne (kCoreStep_eq_self_iff.mpr fun _ hv ↦ (Finset.mem_filter.mp (hsub hv)).2)⟩
  dsimp [kCoreVerts] at hlt
  omega

/-- Every vertex subset `S` of minimum induced degree at least `k` is contained in
`kCoreVerts G k`. -/
theorem subset_kCoreVerts_of_minDegree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {S : Finset V} (hmin : ∀ v ∈ S, k ≤ (S.filter (G.Adj v)).card) :
    S ⊆ kCoreVerts G k := by
  have hit : ∀ t : ℕ, S ⊆ (kCoreStep G k)^[t] Finset.univ := fun t ↦ by
    induction t with
    | zero => exact Finset.subset_univ S
    | succ t ih =>
      rw [Function.iterate_succ_apply', ← kCoreStep_eq_self_iff.mpr hmin]
      exact kCoreStep_mono G k ih
  exact hit (Fintype.card V)

/-- No vertex of `kCoreVerts G k` is ever removed during `k`-peeling. -/
private lemma kCoreVerts_subset_sdiff_peelingOrderFrom [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} :
    ∀ {S : Finset V} {Y : List V}, IsPeelingOrderFrom G k S Y →
      kCoreVerts G k ⊆ S → kCoreVerts G k ⊆ S \ Y.toFinset
  | _, [], _, hsub => by simpa using hsub
  | S, v :: rest, ⟨_, hdeg, hrest⟩, hsub => by
      have hv_not_core : v ∉ kCoreVerts G k := by
        intro hvcore
        have hcore_deg : k ≤ ((kCoreVerts G k).filter (G.Adj v)).card :=
          le_card_filter_adj_kCoreVerts G k v hvcore
        have hle : ((kCoreVerts G k).filter (G.Adj v)).card ≤ (S.filter (G.Adj v)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ hsub)
        omega
      have hsub' : kCoreVerts G k ⊆ S.erase v := by
        intro u hu
        exact Finset.mem_erase.mpr ⟨fun heq ↦ hv_not_core (heq ▸ hu), hsub hu⟩
      have hrec := kCoreVerts_subset_sdiff_peelingOrderFrom hrest hsub'
      intro u hu
      have hu' := hrec hu
      simp only [Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert,
        not_or] at hu' ⊢
      exact ⟨hu'.1.2, hu'.1.1, hu'.2⟩

/-- **Maximal peeling remainder equals the $k$-core** (`main.tex:384`): for every maximal
`k`-peeling sequence `Y`, the remaining unpeeled vertex set equals `kCoreVerts G k`. -/
theorem compl_maximal_peelingOrder_eq_kCoreVerts [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {Y : List V}
    (hmax : IsMaximalPeelingOrder G k Y) :
    Finset.univ \ Y.toFinset = kCoreVerts G k := by
  refine Finset.Subset.antisymm ?_ ?_
  · exact subset_kCoreVerts_of_minDegree hmax.2
  · exact kCoreVerts_subset_sdiff_peelingOrderFrom hmax.1 (Finset.subset_univ _)

/-- **$k$-Core colorability reduction** (`main.tex:383-385`): for any finite graph `G` and any
`c ≥ k`, `G` is `c`-colorable if and only if its `k`-core `kCore G k` is `c`-colorable. -/
theorem colorable_iff_kCore_colorable [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k c : ℕ} (hkc : k ≤ c) :
    G.Colorable c ↔ (kCore G k).Colorable c := by
  classical
  obtain ⟨Y, hmax⟩ := exists_isMaximalPeelingOrder G k
  rw [colorable_iff_induce_compl_of_isPeelingOrder hmax.1 hkc, kCore]
  have hset : ({v : V | v ∈ Y}ᶜ : Set V) = (kCoreVerts G k : Set V) := by
    rw [← compl_maximal_peelingOrder_eq_kCoreVerts hmax]
    ext v
    simp
  rw [hset]

/-- **Bridge between $k$-core emptiness and upstream degeneracy** (`main.tex:383-384`, bridging
to `PaperLib.Combinatorics.SimpleGraph.Degeneracy`): for `k ≥ 1`, `kCoreVerts G k = ∅` if and
only if `G.IsDegenerate (k - 1)`. -/
theorem kCoreVerts_empty_iff_isDegenerate [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) :
    kCoreVerts G k = ∅ ↔ G.IsDegenerate (k - 1) := by
  classical
  rw [← SimpleGraph.isSubgraphDegenerate_iff_isDegenerate]
  constructor
  · intro hempty
    obtain ⟨Y, hmax⟩ := exists_isMaximalPeelingOrder G k
    have hYuniv : Y.toFinset = Finset.univ := by
      have hsdiff := compl_maximal_peelingOrder_eq_kCoreVerts hmax
      rw [hempty, Finset.sdiff_eq_empty_iff_subset] at hsdiff
      exact Finset.Subset.antisymm (Finset.subset_univ _) hsdiff
    intro S hSfin hSne
    let Sfin : Finset V := hSfin.toFinset
    have hSfin_ne : Sfin.Nonempty := by
      rcases hSne with ⟨x, hx⟩
      exact ⟨x, hSfin.mem_toFinset.mpr hx⟩
    have hpeel_sub : ∀ (L : List V) (T : Finset V), IsPeelingOrderFrom G k T L →
        ∀ {A : Finset V}, A.Nonempty → A ⊆ L.toFinset →
          ∃ x ∈ A, (A.filter (G.Adj x)).card ≤ k - 1 := by
      intro L
      induction L with
      | nil =>
        intro T _ A hAne hAsub
        rcases hAne with ⟨x, hx⟩
        exact (Finset.notMem_empty x (hAsub hx)).elim
      | cons v rest ih =>
        intro T hL A hAne hAsub
        rcases hL with ⟨hvT, hdegv, hrest⟩
        by_cases hvA : v ∈ A
        · refine ⟨v, hvA, ?_⟩
          have hAsubT : A ⊆ T := by
            intro u hu
            have huL := hAsub hu
            simp only [List.toFinset_cons, Finset.mem_insert] at huL
            rcases huL with rfl | hmem
            · exact hvT
            · exact Finset.erase_subset v T (IsPeelingOrderFrom.subset hrest hmem)
          have hlt : (A.filter (G.Adj v)).card < k :=
            (Finset.card_le_card (Finset.filter_subset_filter _ hAsubT)).trans_lt hdegv
          omega
        · have hArest : A ⊆ rest.toFinset := by
            intro u hu
            have huL := hAsub hu
            simp only [List.toFinset_cons, Finset.mem_insert] at huL
            rcases huL with rfl | hmem
            · exact (hvA hu).elim
            · exact hmem
          exact ih (T.erase v) hrest hAne hArest
    obtain ⟨x, hxA, hxdeg⟩ :=
      hpeel_sub Y Finset.univ hmax.1 hSfin_ne (by rw [hYuniv]; exact Finset.subset_univ _)
    refine ⟨x, hSfin.mem_toFinset.mp hxA, ?_⟩
    have hseteq : {w ∈ S | G.Adj x w} = (Sfin.filter (G.Adj x) : Set V) := by
      ext w
      simp [Sfin]
    rw [hseteq, Set.ncard_coe_finset]
    exact hxdeg
  · intro hdeg
    by_contra hne
    have hnonempty : (kCoreVerts G k).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨x, hxcore, hcard⟩ :=
      hdeg (kCoreVerts G k : Set V) (kCoreVerts G k).finite_toSet hnonempty
    have hseteq : {w ∈ (kCoreVerts G k : Set V) | G.Adj x w} =
        ((kCoreVerts G k).filter (G.Adj x) : Set V) := by
      ext w
      simp
    rw [hseteq, Set.ncard_coe_finset] at hcard
    have hge := le_card_filter_adj_kCoreVerts G k x hxcore
    omega

end DegeneracyEasyVertices

section GreedyInitializers

variable {V : Type u}

/-- Fuel-bounded search for the first natural number `≥ k` not belonging to `used`. -/
private def firstFreeFrom (used : Finset ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | fuel + 1, k => if k ∈ used then firstFreeFrom used fuel (k + 1) else k

private lemma firstFreeFrom_le (used : Finset ℕ) :
    ∀ (fuel k : ℕ), firstFreeFrom used fuel k ≤ k + fuel
  | 0, k => le_rfl
  | fuel + 1, k => by
      dsimp [firstFreeFrom]
      split_ifs
      · have ih := firstFreeFrom_le used fuel (k + 1)
        omega
      · omega

private lemma firstFreeFrom_notMem (used : Finset ℕ) :
    ∀ (fuel k : ℕ), (used.filter (k ≤ ·)).card ≤ fuel → firstFreeFrom used fuel k ∉ used
  | 0, k, hle => by
      intro hk
      have hpos : 0 < (used.filter (k ≤ ·)).card :=
        Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, le_rfl⟩⟩
      omega
  | fuel + 1, k, hle => by
      dsimp [firstFreeFrom]
      split_ifs with hk
      · apply firstFreeFrom_notMem used fuel (k + 1)
        have hsub : used.filter (k + 1 ≤ ·) ⊆ (used.filter (k ≤ ·)).erase k := by
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxu, hkx⟩
          exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr ⟨hxu, by omega⟩⟩
        have hkmem : k ∈ used.filter (k ≤ ·) := Finset.mem_filter.mpr ⟨hk, le_rfl⟩
        have hcard : ((used.filter (k ≤ ·)).erase k).card + 1 = (used.filter (k ≤ ·)).card :=
          Finset.card_erase_add_one hkmem
        have hle' := Finset.card_le_card hsub
        omega
      · exact hk

private lemma mem_of_lt_firstFreeFrom (used : Finset ℕ) :
    ∀ (fuel k c : ℕ), k ≤ c → c < firstFreeFrom used fuel k → c ∈ used
  | 0, k, c, hkc, hlt => by
      dsimp [firstFreeFrom] at hlt
      omega
  | fuel + 1, k, c, hkc, hlt => by
      dsimp [firstFreeFrom] at hlt
      split_ifs at hlt with hk
      · by_cases hck : c = k
        · exact hck ▸ hk
        · exact mem_of_lt_firstFreeFrom used fuel (k + 1) c (by omega) hlt
      · omega

/-- Computes the smallest natural number not belonging to a finite set `used : Finset ℕ`. -/
def smallestFreeNat (used : Finset ℕ) : ℕ :=
  firstFreeFrom used used.card 0

/-- `smallestFreeNat used` does not belong to `used`. -/
theorem smallestFreeNat_notMem (used : Finset ℕ) : smallestFreeNat used ∉ used :=
  firstFreeFrom_notMem used used.card 0 (Finset.card_le_card (Finset.filter_subset _ used))

/-- `smallestFreeNat used` is bounded above by `used.card`. -/
theorem smallestFreeNat_le_card (used : Finset ℕ) : smallestFreeNat used ≤ used.card := by
  simpa [smallestFreeNat] using firstFreeFrom_le used used.card 0

/-- Every natural number strictly smaller than `smallestFreeNat used` belongs to `used`. -/
theorem mem_of_lt_smallestFreeNat {used : Finset ℕ} {c : ℕ} (hlt : c < smallestFreeNat used) :
    c ∈ used :=
  mem_of_lt_firstFreeFrom used used.card 0 c (Nat.zero_le c) hlt

/-- Single greedy step assigning vertex `v` the smallest non-conflicting natural color
(`main.tex:171`). -/
def greedyStepNat [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : PartialColoring G ℕ) (v : V) : PartialColoring G ℕ :=
  let used : Finset ℕ := (G.neighborFinset v).biUnion fun u ↦ (P.color u).toFinset
  P.insertVertex v (smallestFreeNat used)

/-- Color assigned by `greedyStepNat P v` at `v` is `smallestFreeNat` of its neighbors' colors,
and every other vertex keeps its exact color. -/
private lemma greedyStepNat_spec [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (P : PartialColoring G ℕ) (v : V) :
    let used : Finset ℕ := (G.neighborFinset v).biUnion fun u ↦ (P.color u).toFinset
    (greedyStepNat P v).color v = some (smallestFreeNat used) ∧
    (∀ u : V, u ≠ v → (greedyStepNat P v).color u = P.color u) ∧
    (greedyStepNat P v).conflictFinset = P.conflictFinset.erase v := by
  intro used
  have hfree : P.adjInColorClass v (smallestFreeNat used) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    rcases (P.mem_adjInColorClass_iff v (smallestFreeNat used) u).mp hu with ⟨hcu, hadj⟩
    have hu_nbr : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hadj.symm
    exact smallestFreeNat_notMem used (Finset.mem_biUnion.mpr ⟨u, hu_nbr, by simp [hcu]⟩)
  refine ⟨by simp [greedyStepNat, used], ?_, ?_⟩
  · intro u huv
    dsimp [greedyStepNat]
    rw [P.insertVertex_of_ne huv (smallestFreeNat used)]
    split_ifs with hc
    · exfalso
      have hmem : u ∈ P.adjInColorClass v (smallestFreeNat used) :=
        (P.mem_adjInColorClass_iff v (smallestFreeNat used) u).mpr ⟨hc.2, hc.1⟩
      rw [hfree] at hmem
      exact Finset.notMem_empty u hmem
    · rfl
  · dsimp [greedyStepNat]
    rw [P.conflictFinset_insertVertex v (smallestFreeNat used), hfree, Finset.union_empty]

/-- **Classic ordered greedy coloring** (`main.tex:171`): processes vertices in `order` and
assigns each vertex the smallest non-conflicting color in `ℕ`. -/
def greedyPartialColoring [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (order : List V) : PartialColoring G ℕ :=
  order.foldl (fun acc v ↦ greedyStepNat acc v)
    { color := fun _ ↦ none
      valid := fun _ _ _ _ h ↦ nomatch h }

/-- Auxiliary invariant tracking the colored prefix and color bound during
`greedyPartialColoring`. -/
private lemma greedyFoldl_spec [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (P : PartialColoring G ℕ) (L : List V) :
    (L.foldl (fun acc v ↦ greedyStepNat acc v) P).conflictFinset =
      P.conflictFinset \ L.toFinset ∧
    (∀ u : V, u ∉ L → (L.foldl (fun acc v ↦ greedyStepNat acc v) P).color u = P.color u) := by
  induction L generalizing P with
  | nil => simp
  | cons v rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨_, hpres, hconf⟩ := greedyStepNat_spec P v
    obtain ⟨hconf_rest, hpres_rest⟩ := ih (greedyStepNat P v)
    refine ⟨?_, ?_⟩
    · rw [hconf_rest, hconf]
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert,
        not_or]
      tauto
    · intro u hu
      simp only [List.mem_cons, not_or] at hu
      exact (hpres_rest u hu.2).trans (hpres u hu.1)

/-- Total `G.Coloring ℕ` produced by `greedyPartialColoring` on any complete vertex ordering
`order` (`main.tex:171`). -/
def greedyColoring [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (order : List V) (hcomplete : ∀ v : V, v ∈ order) : G.Coloring ℕ :=
  (greedyPartialColoring G order).toColoring (by
    rw [← (greedyPartialColoring G order).coe_conflictFinset]
    have hconf := (greedyFoldl_spec
      ({ color := fun _ ↦ none, valid := fun _ _ _ _ h ↦ nomatch h } : PartialColoring G ℕ)
      order).1
    have hempty : (greedyPartialColoring G order).conflictFinset = ∅ := by
      rw [greedyPartialColoring, hconf, Finset.sdiff_eq_empty_iff_subset]
      intro v _
      exact List.mem_toFinset.mpr (hcomplete v)
    rw [hempty, Finset.coe_empty])

/-- **Welsh–Powell / Ordered Greedy Color Bound** (`main.tex:171,299-302`): in any duplicate-free
complete ordering `order`, the `i`-th vertex receives color at most
`min i (G.degree (order[i]))` (and hence strictly less than `G.maxDegree + 1`). -/
theorem greedyColoring_le_min_index_degree [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {order : List V} (hnodup : order.Nodup)
    (hcomplete : ∀ v : V, v ∈ order) (i : Fin order.length) :
    greedyColoring G order hcomplete (order[i.1]'i.2) ≤
      min i.1 (G.degree (order[i.1]'i.2)) := by
  let v := order[i.1]'i.2
  have hsplit : order = order.take i.1 ++ v :: order.drop (i.1 + 1) := by
    simp [v]
  let P₀ : PartialColoring G ℕ :=
    { color := fun _ ↦ none, valid := fun _ _ _ _ h ↦ nomatch h }
  let P_pre := (order.take i.1).foldl (fun acc u ↦ greedyStepNat acc u) P₀
  let P_mid := greedyStepNat P_pre v
  let P_all := (order.drop (i.1 + 1)).foldl (fun acc u ↦ greedyStepNat acc u) P_mid
  have hfold_eq : greedyPartialColoring G order = P_all := by
    dsimp [greedyPartialColoring, P_all, P_mid, P_pre, P₀]
    conv_lhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_cons]
  have hv_not_drop : v ∉ order.drop (i.1 + 1) := by
    have hnodup' : (order.take i.1 ++ v :: order.drop (i.1 + 1)).Nodup := hsplit ▸ hnodup
    exact (List.nodup_cons.mp (List.nodup_append.mp hnodup').2.1).1
  have hcol_v : (greedyPartialColoring G order).color v = P_mid.color v := by
    rw [hfold_eq]
    exact (greedyFoldl_spec P_mid (order.drop (i.1 + 1))).2 v hv_not_drop
  let used : Finset ℕ := (G.neighborFinset v).biUnion fun u ↦ (P_pre.color u).toFinset
  have hmid_v : P_mid.color v = some (smallestFreeNat used) := (greedyStepNat_spec P_pre v).1
  have hval : greedyColoring G order hcomplete v = smallestFreeNat used := by
    apply Option.some.inj
    rw [← hmid_v, ← hcol_v]
    exact (greedyPartialColoring G order).some_toColoring _ v
  rw [hval]
  have hused_le_deg : used.card ≤ G.degree v := by
    calc used.card
        ≤ ∑ u ∈ G.neighborFinset v, (P_pre.color u).toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ G.neighborFinset v, 1 := Finset.sum_le_sum fun u _ ↦ by
            cases P_pre.color u <;> simp
      _ = (G.neighborFinset v).card := by simp
      _ = G.degree v := G.card_neighborFinset_eq_degree v
  have hused_le_i : used.card ≤ i.1 := by
    have hsub : used ⊆ (order.take i.1).toFinset.biUnion fun u ↦ (P_pre.color u).toFinset := by
      intro c hc
      rcases Finset.mem_biUnion.mp hc with ⟨u, _, hcu⟩
      refine Finset.mem_biUnion.mpr ⟨u, ?_, hcu⟩
      rw [List.mem_toFinset]
      by_contra hunot
      have hnone : P_pre.color u = none := (greedyFoldl_spec P₀ (order.take i.1)).2 u hunot
      rw [hnone] at hcu
      simp at hcu
    calc used.card
        ≤ ((order.take i.1).toFinset.biUnion fun u ↦ (P_pre.color u).toFinset).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ u ∈ (order.take i.1).toFinset, (P_pre.color u).toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ (order.take i.1).toFinset, 1 := Finset.sum_le_sum fun u _ ↦ by
            cases P_pre.color u <;> simp
      _ = (order.take i.1).toFinset.card := by simp
      _ ≤ (order.take i.1).length := List.toFinset_card_le _
      _ = i.1 := by simp
  exact le_min ((smallestFreeNat_le_card used).trans hused_le_i)
    ((smallestFreeNat_le_card used).trans hused_le_deg)

/-- Every vertex colored by `greedyColoring` receives a color strictly below `G.maxDegree + 1`
(matching `CslibFrontier`'s `SimpleGraph.chromaticNumber_le_maxDegree_add_one`). -/
theorem greedyColoring_lt_maxDegree_add_one [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {order : List V} (hnodup : order.Nodup)
    (hcomplete : ∀ v : V, v ∈ order) (v : V) :
    greedyColoring G order hcomplete v < G.maxDegree + 1 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hcomplete v)
  have hle := greedyColoring_le_min_index_degree G hnodup hcomplete ⟨i, hi⟩
  have hdeg : G.degree order[i] ≤ G.maxDegree := G.degree_le_maxDegree _
  exact Nat.lt_succ_of_le ((hle.trans (min_le_right _ _)).trans hdeg)

/-- **Greedy upper bound on minimum plane subgraphs** (`main.tex:55-56,171`), combining
`minPlaneSubgraphs_eq_chromaticNumber` with `CslibFrontier`'s
`SimpleGraph.chromaticNumber_le_maxDegree_add_one`: a finite segment graph can be partitioned
into at most `(crossingGraph G).maxDegree + 1` plane subgraphs. -/
theorem minPlaneSubgraphs_le_crossingGraph_maxDegree_add_one {EId E : Type*}
    [AddCommGroup E] [Module ℝ E] [Fintype EId]
    (G : EuclideanGeometry.SegmentGraph V EId E) [DecidableRel (crossingGraph G).Adj] :
    minPlaneSubgraphs G ≤ (crossingGraph G).maxDegree + 1 := by
  rw [minPlaneSubgraphs_eq_chromaticNumber]
  exact SimpleGraph.chromaticNumber_le_maxDegree_add_one (crossingGraph G)

/-- A Welsh–Powell vertex ordering (`main.tex:299-302`): duplicate-free enumeration of all
vertices in non-increasing order of degree. -/
def IsWelshPowellOrder [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (order : List V) :
    Prop :=
  order.Nodup ∧ (∀ v : V, v ∈ order) ∧ order.Pairwise fun u v ↦ G.degree v ≤ G.degree u

/-- Every finite graph admits a Welsh–Powell decreasing-degree ordering (`main.tex:299-302`). -/
theorem exists_isWelshPowellOrder [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ order : List V, IsWelshPowellOrder G order := by
  classical
  let base : List V := (Finset.univ : Finset V).toList
  let sorted := base.mergeSort (fun u v ↦ decide (G.degree v ≤ G.degree u))
  refine ⟨sorted, ?_, ?_, ?_⟩
  · exact (List.mergeSort_perm base _).nodup_iff.mpr (Finset.nodup_toList _)
  · intro v
    exact (List.mergeSort_perm base _).mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ v))
  · have hpair := List.pairwise_mergeSort
      (le := fun u v ↦ decide (G.degree v ≤ G.degree u))
      (fun a b c hab hbc ↦ decide_eq_true ((of_decide_eq_true hbc).trans (of_decide_eq_true hab)))
      (fun a b ↦ by
        rcases le_total (G.degree b) (G.degree a) with h | h <;> simp [h])
      base
    exact hpair.imp fun h ↦ of_decide_eq_true h

/-- **DSATUR saturation degree** (`main.tex:173`): the number of distinct colors currently used
in the neighborhood of vertex `v`. -/
def saturationDegree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : PartialColoring G ℕ) (v : V) : ℕ :=
  ((G.neighborFinset v).biUnion fun u ↦ (P.color u).toFinset).card

/-- **DSATUR vertex-selection rule** (`main.tex:173`): selects an uncolored vertex maximizing
`saturationDegree`, breaking ties by maximum graph degree `G.degree`. -/
def IsDSATURChoice [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : PartialColoring G ℕ) (v : V) : Prop :=
  P.color v = none ∧
    ∀ w : V, P.color w = none →
      saturationDegree P w < saturationDegree P v ∨
      (saturationDegree P w = saturationDegree P v ∧ G.degree w ≤ G.degree v)

/-- Whenever the conflict set `S` is nonempty, there exists a vertex satisfying the DSATUR
selection criterion (`main.tex:173`). -/
theorem exists_isDSATURChoice [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : PartialColoring G ℕ) (hne : P.conflictFinset.Nonempty) :
    ∃ v : V, IsDSATURChoice G P v := by
  let score : V → ℕ := fun u ↦ saturationDegree P u * (Fintype.card V + 1) + G.degree u
  obtain ⟨v, hvmem, hvmax⟩ := Finset.exists_max_image P.conflictFinset score hne
  refine ⟨v, (P.mem_conflictFinset v).mp hvmem, fun w hw ↦ ?_⟩
  have hle : score w ≤ score v := hvmax w ((P.mem_conflictFinset w).mpr hw)
  have hdw : G.degree w < Fintype.card V + 1 := Nat.lt_succ_of_le (G.degree_lt_card_verts w).le
  have hdv : G.degree v < Fintype.card V + 1 := Nat.lt_succ_of_le (G.degree_lt_card_verts v).le
  dsimp [score] at hle
  rcases lt_trichotomy (saturationDegree P w) (saturationDegree P v) with hlt | heq | hgt
  · exact Or.inl hlt
  · rw [heq] at hle
    exact Or.inr ⟨heq, by omega⟩
  · exfalso
    have hmul : (saturationDegree P v + 1) * (Fintype.card V + 1) ≤
        saturationDegree P w * (Fintype.card V + 1) :=
      Nat.mul_le_mul_right _ hgt
    nlinarith

/-- **DSATUR validity and color bound** (`main.tex:172-173`): iteratively selecting DSATUR vertices
and coloring each with `greedyStepNat` terminates in `|V|` steps at a valid `G.Coloring ℕ` using
colors strictly below `G.maxDegree + 1`. -/
theorem exists_dsatur_coloring [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ (order : List V) (_ : order.Nodup) (hcomp : ∀ v : V, v ∈ order),
      (∀ i : Fin order.length,
        IsDSATURChoice G (greedyPartialColoring G (order.take i.1)) (order[i.1]'i.2)) ∧
      ∀ v : V, greedyColoring G order hcomp v < G.maxDegree + 1 := by
  have hbuild : ∀ (n : ℕ) (pre : List V), pre.Nodup →
      (Finset.univ \ pre.toFinset).card = n →
      ∃ suf : List V, (pre ++ suf).Nodup ∧ (∀ v : V, v ∈ pre ++ suf) ∧
        ∀ j : Fin suf.length,
          IsDSATURChoice G (greedyPartialColoring G (pre ++ suf.take j.1)) (suf[j.1]'j.2) := by
    intro n
    induction n with
    | zero =>
      intro pre hnodup hcard
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hcard
      refine ⟨[], by simpa using hnodup, fun v ↦ ?_, fun j ↦ (Nat.not_lt_zero _ j.2).elim⟩
      simpa using List.mem_toFinset.mp (hcard (Finset.mem_univ v))
    | succ m ih =>
      intro pre hnodup hcard
      have hconf_pre : (greedyPartialColoring G pre).conflictFinset =
          Finset.univ \ pre.toFinset := by
        have h := (greedyFoldl_spec
          ({ color := fun _ ↦ none, valid := fun _ _ _ _ h ↦ nomatch h } : PartialColoring G ℕ)
          pre).1
        rw [greedyPartialColoring, h]
        congr 1
        ext u
        simp [PartialColoring.mem_conflictFinset]
      have hne : (greedyPartialColoring G pre).conflictFinset.Nonempty := by
        rw [hconf_pre, ← Finset.card_pos, hcard]
        exact Nat.succ_pos m
      obtain ⟨v, hv⟩ := exists_isDSATURChoice G (greedyPartialColoring G pre) hne
      have hv_not_pre : v ∉ pre := by
        have hmem : v ∈ (greedyPartialColoring G pre).conflictFinset :=
          ((greedyPartialColoring G pre).mem_conflictFinset v).mpr hv.1
        rw [hconf_pre, Finset.mem_sdiff] at hmem
        exact fun h ↦ hmem.2 (List.mem_toFinset.mpr h)
      have hnodup' : (pre ++ [v]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnodup, List.nodup_singleton v, fun u hu w hw heq ↦
          hv_not_pre (by rw [List.mem_singleton.mp hw] at heq; exact heq ▸ hu)⟩
      have hcard' : (Finset.univ \ (pre ++ [v]).toFinset).card = m := by
        have heq : Finset.univ \ (pre ++ [v]).toFinset = (Finset.univ \ pre.toFinset).erase v := by
          ext u
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, List.toFinset_append,
            List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert,
            Finset.notMem_empty, or_false, not_or, Finset.mem_erase]
          tauto
        rw [heq, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ v, fun h ↦ hv_not_pre (List.mem_toFinset.mp h)⟩), hcard]
        simp
      obtain ⟨suf, hsuf_nodup, hsuf_comp, hsuf_dsat⟩ := ih (pre ++ [v]) hnodup' hcard'
      refine ⟨v :: suf, ?_, ?_, ?_⟩
      · simpa [List.append_assoc] using hsuf_nodup
      · intro u
        simpa [List.append_assoc] using hsuf_comp u
      · intro ⟨j, hj⟩
        cases j with
        | zero => simpa using hv
        | succ j' =>
          have hj' : j' < suf.length := Nat.lt_of_succ_lt_succ hj
          have h := hsuf_dsat ⟨j', hj'⟩
          simpa [List.append_assoc] using h
  obtain ⟨order, hnodup, hcomp, hdsat⟩ :=
    hbuild (Fintype.card V) [] List.nodup_nil (by simp)
  exact ⟨order, hnodup, hcomp, fun i ↦ by simpa using hdsat i,
    fun v ↦ greedyColoring_lt_maxDegree_add_one G hnodup hcomp v⟩

end GreedyInitializers

section OrientationGreedy

variable {V EId : Type*}

/-- **Segment orientation angle** (`main.tex:262-263`): maps each straight-line segment in `ℝ²`
to its undirected slope angle in $(-\pi/2, \pi/2]$ (using $\pi/2$ for vertical segments). -/
noncomputable def segmentOrientation
    (G : EuclideanGeometry.SegmentGraph V EId (EuclideanSpace ℝ (Fin 2))) (e : EId) : ℝ :=
  let dx := G.endPt e 0 - G.startPt e 0
  let dy := G.endPt e 1 - G.startPt e 1
  if dx = 0 then Real.pi / 2 else Real.arctan (dy / dx)

/-- Every segment orientation lies in $(-\pi/2, \pi/2]$ (`main.tex:263`). -/
theorem segmentOrientation_mem_Ioc
    (G : EuclideanGeometry.SegmentGraph V EId (EuclideanSpace ℝ (Fin 2))) (e : EId) :
    segmentOrientation G e ∈ Set.Ioc (-(Real.pi / 2)) (Real.pi / 2) := by
  dsimp [segmentOrientation]
  split_ifs with hdx
  · exact ⟨by linarith [Real.pi_pos], le_rfl⟩
  · exact ⟨Real.neg_pi_div_two_lt_arctan _, (Real.arctan_lt_pi_div_two _).le⟩

/-- Reversing a segment leaves its undirected orientation unchanged. -/
theorem segmentOrientation_reverse
    (G : EuclideanGeometry.SegmentGraph V EId (EuclideanSpace ℝ (Fin 2))) (e : EId) :
    segmentOrientation G.reverse e = segmentOrientation G e := by
  simp only [segmentOrientation, EuclideanGeometry.SegmentGraph.startPt_reverse,
    EuclideanGeometry.SegmentGraph.endPt_reverse]
  by_cases h1 : (G.startPt e).ofLp 0 - (G.endPt e).ofLp 0 = 0
  · have h2 : (G.endPt e).ofLp 0 - (G.startPt e).ofLp 0 = 0 := by linarith
    simp [h1, h2]
  · have h2 : (G.endPt e).ofLp 0 - (G.startPt e).ofLp 0 ≠ 0 := fun h ↦ h1 (by linarith)
    simp only [h1, h2, ↓reduceIte]
    congr 1
    have hdx : (G.startPt e).ofLp 0 - (G.endPt e).ofLp 0 =
        -((G.endPt e).ofLp 0 - (G.startPt e).ofLp 0) := by ring
    have hdy : (G.startPt e).ofLp 1 - (G.endPt e).ofLp 1 =
        -((G.endPt e).ofLp 1 - (G.startPt e).ofLp 1) := by ring
    rw [hdx, hdy, neg_div_neg_eq]

/-- **Orientation greedy plane partition** (`main.tex:260-268`): sorting the segments of a
finite `SegmentGraph` in `ℝ²` by non-decreasing `segmentOrientation` and running greedy
first-available coloring yields a valid `PlanePartition` using at most
`(crossingGraph G).maxDegree + 1` plane subgraphs. -/
theorem exists_orientationGreedy_planePartition [Fintype EId] [DecidableEq EId]
    (G : EuclideanGeometry.SegmentGraph V EId (EuclideanSpace ℝ (Fin 2)))
    [DecidableRel (crossingGraph G).Adj] :
    ∃ (order : List EId) (_ : order.Nodup) (hcomp : ∀ e : EId, e ∈ order)
      (P : PlanePartition G (Fin ((crossingGraph G).maxDegree + 1))),
      order.Pairwise (fun e₁ e₂ ↦ segmentOrientation G e₁ ≤ segmentOrientation G e₂) ∧
      ∀ e : EId, (P.part e).val = greedyColoring (crossingGraph G) order hcomp e := by
  classical
  let base : List EId := (Finset.univ : Finset EId).toList
  let sorted :=
    base.mergeSort (fun e₁ e₂ ↦ decide (segmentOrientation G e₁ ≤ segmentOrientation G e₂))
  have hnodup : sorted.Nodup :=
    (List.mergeSort_perm base _).nodup_iff.mpr (Finset.nodup_toList _)
  have hcomp : ∀ e : EId, e ∈ sorted := fun e ↦
    (List.mergeSort_perm base _).mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ e))
  have hpair : sorted.Pairwise fun e₁ e₂ ↦ segmentOrientation G e₁ ≤ segmentOrientation G e₂ := by
    have h := List.pairwise_mergeSort
      (le := fun e₁ e₂ ↦ decide (segmentOrientation G e₁ ≤ segmentOrientation G e₂))
      (fun a b c hab hbc ↦ decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
      (fun a b ↦ by
        rcases le_total (segmentOrientation G a) (segmentOrientation G b) with h | h <;> simp [h])
      base
    exact h.imp fun h' ↦ of_decide_eq_true h'
  let Cnat := greedyColoring (crossingGraph G) sorted hcomp
  let Cfin : (crossingGraph G).Coloring (Fin ((crossingGraph G).maxDegree + 1)) :=
    SimpleGraph.Coloring.mk
      (fun e ↦ ⟨Cnat e, greedyColoring_lt_maxDegree_add_one (crossingGraph G) hnodup hcomp e⟩)
      (fun {e₁ e₂} hadj heq ↦ Cnat.valid hadj (congrArg Fin.val heq))
  refine ⟨sorted, hnodup, hcomp, (planePartitionEquivColoring G _).symm Cfin, hpair, fun e ↦ ?_⟩
  rw [planePartitionEquivColoring_symm_part]
  rfl

end OrientationGreedy

section ConcreteWitness

/-- Adjacency predicate for the `5`-vertex tadpole graph: triangle `{0, 1, 2}` with tail
`2 - 3 - 4`. -/
private def tadpoleAdj (u v : Fin 5) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
  (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
  (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
  (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
  (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)

/-- A `5`-vertex tadpole graph: triangle `{0, 1, 2}` with a `2`-vertex tail `2 - 3 - 4`.
Under target `k = 2`, `[4, 3]` is a nontrivial maximal `2`-peeling order of easy vertices whose
remaining `2`-core is the nonempty triangle `{0, 1, 2}`. -/
def tadpoleGraph : SimpleGraph (Fin 5) where
  Adj := tadpoleAdj
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h | h | h | h | h | h | h <;> tauto⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp [tadpoleAdj] at h⟩

/-- Decidable adjacency instance for `tadpoleGraph`. -/
instance instDecidableRelTadpoleAdj : DecidableRel tadpoleGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)))

/-- **Concrete easy-vertex / $k$-core witness on `tadpoleGraph`**:
1. `[4, 3]` is a maximal `2`-peeling order of easy vertices,
2. the remaining `2`-core equals the nonempty triangle `{0, 1, 2}`,
3. `{3, 4}` is an easy vertex set for `k = 2`, and
4. `tadpoleGraph` is `3`-colorable (and not `2`-colorable because its `2`-core is `K₃`). -/
theorem degeneracy_easy_vertices_tadpole_witness :
    IsMaximalPeelingOrder tadpoleGraph 2 [4, 3] ∧
    kCoreVerts tadpoleGraph 2 = {0, 1, 2} ∧
    IsEasyVertexSet tadpoleGraph 2 {v : Fin 5 | v ∈ ([4, 3] : List (Fin 5))} ∧
    tadpoleGraph.Colorable 3 ∧
    ¬ tadpoleGraph.Colorable 2 := by
  have hpeel : IsPeelingOrder tadpoleGraph 2 [4, 3] := by
    refine ⟨Finset.mem_univ 4, by decide, ?_, by decide, trivial⟩
    decide
  have hmax : IsMaximalPeelingOrder tadpoleGraph 2 [4, 3] := by
    refine ⟨hpeel, fun v ↦ ?_⟩
    fin_cases v <;> decide
  have hcore : kCoreVerts tadpoleGraph 2 = {0, 1, 2} := by
    rw [← compl_maximal_peelingOrder_eq_kCoreVerts hmax]
    decide
  have heasy : IsEasyVertexSet tadpoleGraph 2 {v : Fin 5 | v ∈ ([4, 3] : List (Fin 5))} :=
    isEasyVertexSet_of_isPeelingOrder hpeel
  have hcol3 : tadpoleGraph.Colorable 3 := by
    refine ⟨SimpleGraph.Coloring.mk ![0, 1, 2, 0, 1] fun {u v} ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> decide
  have hnot2 : ¬ tadpoleGraph.Colorable 2 := by
    have hclique : tadpoleGraph.IsNClique 3 {0, 1, 2} := by
      refine ⟨?_, by decide⟩
      intro u hu v hv huv
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | exact (huv rfl).elim | decide
    exact not_colorable_of_isNClique_succ hclique
  exact ⟨hmax, hcore, heasy, hcol3, hnot2⟩

end ConcreteWitness

end Papers.arxiv_2303_09632
