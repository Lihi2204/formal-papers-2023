module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eytan Singher, Shachar Itzhaky, "Colored
   E-Graph: Equality Reasoning with Conditions", arXiv:2305.19203,
   https://arxiv.org/abs/2305.19203. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19203.ColoredEGraph
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Colored E-Graph Optimizations: Data Structures and Procedures

This module formalizes Section 4 (*Optimizations*) and the relative e-node overhead metric from
Section 5 of Eytan Singher and Shachar Itzhaky, *Colored E-Graph: Equality Reasoning with
Conditions* (`arXiv:2305.19203`, `main.tex`, lines 553–708,
859–860).

## Main definitions

* `Papers.arxiv_2305_19203.blackRepsInColorClass` and `blackCanonNodesFor`: black-canonical
  representatives of an e-node `f(x₁,…,xᵣ)` inside colored e-classes `[xᵢ]_c` (`main.tex:609-611`).
* `Papers.arxiv_2305_19203.OptColoredEGraph`: optimized colored e-graph with differential
  per-color e-nodes `coloredNodes` (`main.tex:619-630`), colored hash-cons insertion
  `insertColoredENode`, deferred pruning `pruneColor` (`main.tex:637-646`), colored minimization
  `minimizeColorClasses` (`main.tex:649-654`), and black-reuse rebuilding
  `rebuildColorReuseBlack` (`main.tex:657-665`).
* `Papers.arxiv_2305_19203.ColorMatchPath`, `BlackMatchPath`, `ForkedMatchPath`: explicit
  top-down matching derivation trees for black-reuse e-matching with on-demand sibling forking
  (`main.tex:668-678`).
* `Papers.arxiv_2305_19203.relativeENodeOverhead`: normalized per-assumption e-node overhead
  `(|total| - |base|) / |assumptions|` (`main.tex:859-860`).

## Main results

* `Papers.arxiv_2305_19203.card_blackCanonNodesFor`: exact combinatorial count
  `∏ i, |[xᵢ]_c|` of black-canonical e-node representations (`main.tex:610`).
* `Papers.arxiv_2305_19203.OptColoredEGraph.insertColoredENode_blackEGraph`,
  `insertColoredENode_other_color`, and `insertColoredENode_preserves_uniqueColoredCanon`:
  isolation and colored hash-cons deduplication (at most one copy per colored canonical e-node,
  `main.tex:627-629`).
* `Papers.arxiv_2305_19203.OptColoredEGraph.pruneColor_represents_iff`,
  `pruneColor_termEquiv_iff`, `pruneColor_matches_iff`, `pruneColor_isCongruent`, and
  `pruneColor_totalColoredNodes_le`: deferred pruning preserves all represented terms, term
  equivalences, e-matches, and congruence while shrinking colored e-node counts
  (`main.tex:637-646`).
* `Papers.arxiv_2305_19203.OptColoredEGraph.minimizeColorClasses_colorEGraph_self`,
  `minimizeColorClasses_preserves_black_represents`, and
  `minimizeColorClasses_at_most_one_black_class`: colored minimization preserves black and colored
  semantics while establishing at most one black e-class per colored class holding dedicated
  colored e-nodes (`main.tex:649-654`).
* `Papers.arxiv_2305_19203.OptColoredEGraph.rebuildColorReuseBlack_eq_naive` and
  `rebuildDepth_reuseBlack_le_naive`: black-reuse rebuilding computes the identical congruence
  closure in at most as many rebuild rounds (`main.tex:657-665`).
* `Papers.arxiv_2305_19203.colorMatchPathEquivBlackSumForked`: exact bijection partitioning all
  color-`c` matching paths into pure black paths and uniquely forked colored paths (completeness +
  zero duplicate paths, `main.tex:668-678`).
* `Papers.arxiv_2305_19203.clone_vs_colored_overhead_saving` and
  `nested_binary_splits_clone_count`: exact overhead reduction and exponential clone scaling
  (`main.tex:189, 385, 859-860`).
-/

public section

namespace Papers.arxiv_2305_19203

open FirstOrder FirstOrder.Language
open Cslib.DataStructure.DisjointSet

universe u v w z

/-! ### Combinatorial Representation Count (`main.tex:607-611`) -/

section RepresentationCount

variable {L : Language.{u, v}} {n : ℕ}

/-- The finite set of canonical black e-class representatives contained inside the colored
equivalence class `[x]_c` (`main.tex:609-610`). -/
def blackRepsInColorClass (black col : Partition n) (x : Fin n) : Finset (Fin n) :=
  (col.classOf x).image (partitionRep black)

/-- Membership characterization for `blackRepsInColorClass`. -/
theorem mem_blackRepsInColorClass_iff {black col : Partition n} {x r : Fin n} :
    r ∈ blackRepsInColorClass black col x ↔
      ∃ y : Fin n, col.rel x y = true ∧ partitionRep black y = r := by
  simp only [blackRepsInColorClass, Finset.mem_image, Partition.mem_classOf]

/-- Every element of `blackRepsInColorClass black col x` is a canonical black representative. -/
theorem partitionRep_eq_self_of_mem_blackReps {black col : Partition n} {x r : Fin n}
    (hr : r ∈ blackRepsInColorClass black col x) :
    partitionRep black r = r := by
  rcases mem_blackRepsInColorClass_iff.mp hr with ⟨y, _, rfl⟩
  exact partitionRep_idem black y

/-- If `col` coarsens `black`, every element of `blackRepsInColorClass black col x` is
`col`-equivalent to `x`. -/
theorem col_rel_of_mem_blackReps {black col : Partition n} (hle : PartitionLe black col)
    {x r : Fin n} (hr : r ∈ blackRepsInColorClass black col x) :
    col.rel x r = true := by
  rcases mem_blackRepsInColorClass_iff.mp hr with ⟨y, hxy, rfl⟩
  exact col.trans hxy (hle.rel (rel_partitionRep black y))

/-- The finite set of black-canonicalized e-nodes `f(e₁,…,eᵣ)` whose children `eᵢ` range over
canonical black representatives in `[xs i]_c` (`main.tex:609-611`). -/
def blackCanonNodesFor [∀ r, DecidableEq (L.Functions r)]
    (black col : Partition n) {r : ℕ} (f : L.Functions r) (xs : Fin r → Fin n) :
    Finset (ENode L (Fin n)) :=
  (Fintype.piFinset fun i ↦ blackRepsInColorClass black col (xs i)).image (ENode.mk r f)

/-- Membership characterization for `blackCanonNodesFor`. -/
theorem mem_blackCanonNodesFor_iff [∀ r, DecidableEq (L.Functions r)]
    (black col : Partition n) {r : ℕ} (f : L.Functions r) (xs : Fin r → Fin n)
    (nd : ENode L (Fin n)) :
    nd ∈ blackCanonNodesFor black col f xs ↔
      ∃ cs : Fin r → Fin n,
        (∀ i, cs i ∈ blackRepsInColorClass black col (xs i)) ∧ nd = ENode.mk r f cs := by
  simp only [blackCanonNodesFor, Finset.mem_image, Fintype.mem_piFinset, eq_comm]

/-- Combinatorial blowup formula (`main.tex:609-610`): without colored canonicalization, an e-node
`f(x₁,…,xᵣ)` admits exactly `∏ i, |[xᵢ]_c|` distinct black-canonical e-node representations. -/
theorem card_blackCanonNodesFor [∀ r, DecidableEq (L.Functions r)]
    (black col : Partition n) {r : ℕ} (f : L.Functions r) (xs : Fin r → Fin n) :
    (blackCanonNodesFor black col f xs).card =
      ∏ i : Fin r, (blackRepsInColorClass black col (xs i)).card := by
  have hinj : Function.Injective (ENode.mk (L := L) (Id := Fin n) r f) := by
    intro cs₁ cs₂ h
    have h' := (ENode.mk.injEq r f cs₁ r f cs₂).mp h
    exact eq_of_heq h'.2.2
  rw [blackCanonNodesFor, Finset.card_image_of_injective _ hinj, Fintype.card_piFinset]

/-- Every e-node in `blackCanonNodesFor black col f xs` is black-canonical yet shares the exact
same `col`-canonicalization as `ENode.mk r f xs`. -/
theorem blackCanonNodesFor_isCanonical_and_col_congr [∀ r, DecidableEq (L.Functions r)]
    {black col : Partition n} (hle : PartitionLe black col)
    {r : ℕ} (f : L.Functions r) (xs : Fin r → Fin n)
    {nd : ENode L (Fin n)} (hnd : nd ∈ blackCanonNodesFor black col f xs) :
    nd.IsCanonical black ∧ nd.canon col = (ENode.mk r f xs).canon col := by
  rcases (mem_blackCanonNodesFor_iff black col f xs nd).mp hnd with ⟨cs, hcs, rfl⟩
  constructor
  · exact ENode.isCanonical_mk_iff.mpr fun i ↦ partitionRep_eq_self_of_mem_blackReps (hcs i)
  · exact (ENode.canon_mk_eq_iff col f cs xs).mpr fun i ↦
      col.symm (col_rel_of_mem_blackReps hle (hcs i))

end RepresentationCount

/-! ### Optimized Colored E-Graph with Differential Colored E-Nodes (`main.tex:619-665`) -/

section OptColoredEGraphAPI

/-- Optimized colored e-graph (`main.tex:619-630`): keeps shared `blackNodes` in the root layer
and stores only the differential per-color e-nodes `coloredNodes c` for each color `c : C`. -/
@[ext]
structure OptColoredEGraph (L : Language.{u, v}) (C : Type w) (n : ℕ) where
  /-- Master (black) equivalence relation on e-class IDs. -/
  black : Partition n
  /-- Per-color overlay equivalence relations. -/
  overlay : C → Partition n
  /-- Shared root (black) e-class map. -/
  blackNodes : Fin n → Finset (ENode L (Fin n))
  /-- Differential colored e-class map for each color `c`. -/
  coloredNodes : C → Fin n → Finset (ENode L (Fin n))

namespace OptColoredEGraph

variable {L : Language.{u, v}} {C : Type w} {n : ℕ}

/-- Effective equivalence relation of color `c`: lattice join of `black` and `overlay c`. -/
def colorPartition (G : OptColoredEGraph L C n) (c : C) : Partition n :=
  partitionJoin G.black (G.overlay c)

/-- Characterization of `OptColoredEGraph.colorPartition` as `partitionJoin`. -/
theorem colorPartition_eq_join (G : OptColoredEGraph L C n) (c : C) :
    G.colorPartition c = partitionJoin G.black (G.overlay c) := by
  rfl

/-- Coarsening invariant: `G.colorPartition c` always coarsens `G.black`. -/
theorem black_le_colorPartition (G : OptColoredEGraph L C n) (c : C) :
    PartitionLe G.black (G.colorPartition c) :=
  partitionLe_join_left G.black (G.overlay c)

/-- Effective e-nodes visible in color `c`: union of black e-nodes and color-`c` e-nodes
(`main.tex:622-626`). -/
def effectiveNodes [∀ r, DecidableEq (L.Functions r)]
    (G : OptColoredEGraph L C n) (c : C) (e : Fin n) : Finset (ENode L (Fin n)) :=
  G.blackNodes e ∪ G.coloredNodes c e

/-- Equation lemma for `effectiveNodes`. -/
theorem effectiveNodes_eq [∀ r, DecidableEq (L.Functions r)]
    (G : OptColoredEGraph L C n) (c : C) (e : Fin n) :
    G.effectiveNodes c e = G.blackNodes e ∪ G.coloredNodes c e := by
  rfl

theorem mem_effectiveNodes_iff [∀ r, DecidableEq (L.Functions r)]
    (G : OptColoredEGraph L C n) (c : C) (e : Fin n) (nd : ENode L (Fin n)) :
    nd ∈ G.effectiveNodes c e ↔ nd ∈ G.blackNodes e ∨ nd ∈ G.coloredNodes c e :=
  Finset.mem_union

/-- Black e-graph view of `G`. -/
def blackEGraph (G : OptColoredEGraph L C n) : EGraph L n where
  partition := G.black
  nodes := G.blackNodes

/-- Color-`c` e-graph view of `G` combining black and color-`c` e-nodes. -/
def colorEGraph [∀ r, DecidableEq (L.Functions r)]
    (G : OptColoredEGraph L C n) (c : C) : EGraph L n where
  partition := G.colorPartition c
  nodes := G.effectiveNodes c

@[simp]
theorem blackEGraph_partition (G : OptColoredEGraph L C n) :
    G.blackEGraph.partition = G.black := by
  rfl

@[simp]
theorem blackEGraph_nodes (G : OptColoredEGraph L C n) :
    G.blackEGraph.nodes = G.blackNodes := by
  rfl

@[simp]
theorem colorEGraph_partition [∀ r, DecidableEq (L.Functions r)]
    (G : OptColoredEGraph L C n) (c : C) :
    (G.colorEGraph c).partition = G.colorPartition c := by
  rfl

@[simp]
theorem colorEGraph_nodes [∀ r, DecidableEq (L.Functions r)]
    (G : OptColoredEGraph L C n) (c : C) :
    (G.colorEGraph c).nodes = G.effectiveNodes c := by
  rfl

/-- Every term represented in the black layer is represented in every color `c`. -/
theorem blackRepresents_imp_colorRepresents [∀ r, DecidableEq (L.Functions r)]
    (G : OptColoredEGraph L C n) (c : C) {e : Fin n} {t : L.Term Empty}
    (h : G.blackEGraph.Represents e t) :
    (G.colorEGraph c).Represents e t :=
  EGraph.represents_mono (G.black_le_colorPartition c)
    (fun _ ↦ Finset.subset_union_left) h

/-! #### Data-Structure Optimization 1: Colored E-Nodes & Canonical Colored Hash-Cons -/

/-- Canonical colored hash-cons membership check (`main.tex:627-629`): tests whether color `c`
already stores a colored e-node with the same `colorPartition c`-canonicalization as `nd`. -/
def coloredHashconsContains [∀ r, DecidableEq (L.Functions r)]
    (G : OptColoredEGraph L C n) (c : C) (nd : ENode L (Fin n)) : Bool :=
  decide (∃ e : Fin n, ∃ nd' ∈ G.coloredNodes c e,
    nd'.canon (G.colorPartition c) = nd.canon (G.colorPartition c))

/-- Colored hash-cons deduplication invariant (`main.tex:627-629`): across `G.coloredNodes c`,
no two distinct stored `(class, e-node)` entries share the same `colorPartition c`-canonical
form, and every stored colored e-node is canonical in color `c`. -/
def HasUniqueColoredCanon (G : OptColoredEGraph L C n) (c : C) : Prop :=
  (∀ e : Fin n, ∀ nd ∈ G.coloredNodes c e, nd.IsCanonical (G.colorPartition c)) ∧
  (∀ e₁ e₂ : Fin n, ∀ n₁ ∈ G.coloredNodes c e₁, ∀ n₂ ∈ G.coloredNodes c e₂,
    n₁.canon (G.colorPartition c) = n₂.canon (G.colorPartition c) → e₁ = e₂ ∧ n₁ = n₂)

/-- Insert a colored e-node `nd` into e-class `target` of color `c₀`, checking the canonical
colored hash-cons first to avoid duplicates (`main.tex:627-629`). -/
def insertColoredENode [DecidableEq C] [∀ r, DecidableEq (L.Functions r)]
    (G : OptColoredEGraph L C n) (c₀ : C) (target : Fin n) (nd : ENode L (Fin n)) :
    OptColoredEGraph L C n :=
  if G.coloredHashconsContains c₀ nd then
    G
  else
    { G with
      coloredNodes c e :=
        if c = c₀ ∧ e = target then
          insert (nd.canon (G.colorPartition c₀)) (G.coloredNodes c e)
        else
          G.coloredNodes c e }

/-- Inserting a colored e-node never modifies the black e-graph (`main.tex:620-624`). -/
theorem insertColoredENode_blackEGraph [DecidableEq C] [∀ r, DecidableEq (L.Functions r)]
    (G : OptColoredEGraph L C n) (c₀ : C) (target : Fin n) (nd : ENode L (Fin n)) :
    (G.insertColoredENode c₀ target nd).blackEGraph = G.blackEGraph := by
  dsimp only [insertColoredENode]
  split_ifs <;> rfl

/-- Inserting a colored e-node in color `c₀` leaves every other color `c ≠ c₀` unchanged. -/
theorem insertColoredENode_other_color [DecidableEq C] [∀ r, DecidableEq (L.Functions r)]
    (G : OptColoredEGraph L C n) {c₀ c : C} (hne : c ≠ c₀)
    (target : Fin n) (nd : ENode L (Fin n)) :
    (G.insertColoredENode c₀ target nd).colorEGraph c = G.colorEGraph c := by
  dsimp only [insertColoredENode]
  split_ifs
  · rfl
  · apply EGraph.ext
    · rfl
    · funext e
      simp [effectiveNodes, hne]

/-- Inserting a colored e-node via the canonical colored hash-cons preserves `HasUniqueColoredCanon`
(`main.tex:627-629`). -/
theorem insertColoredENode_preserves_uniqueColoredCanon
    [DecidableEq C] [∀ r, DecidableEq (L.Functions r)]
    {G : OptColoredEGraph L C n} {c₀ : C} (huniq : G.HasUniqueColoredCanon c₀)
    (target : Fin n) (nd : ENode L (Fin n)) :
    (G.insertColoredENode c₀ target nd).HasUniqueColoredCanon c₀ := by
  dsimp only [insertColoredENode]
  split_ifs with hcont
  · exact huniq
  · have hno : ∀ e : Fin n, ∀ nd' ∈ G.coloredNodes c₀ e,
        nd'.canon (G.colorPartition c₀) ≠ nd.canon (G.colorPartition c₀) := by
      simp only [coloredHashconsContains, decide_eq_true_eq, not_exists, not_and] at hcont
      exact hcont
    constructor
    · intro e m hm
      by_cases he : e = target
      · subst he
        simp only [true_and, ↓reduceIte, Finset.mem_insert] at hm
        rcases hm with rfl | hm'
        · exact ENode.isCanonical_canon (G.colorPartition c₀) nd
        · exact huniq.1 e m hm'
      · simp only [he, and_false, ↓reduceIte] at hm
        exact huniq.1 e m hm
    · intro e₁ e₂ n₁ hn₁ n₂ hn₂ hcanon
      have hmem : ∀ e m,
          m ∈ (if c₀ = c₀ ∧ e = target then
            insert (nd.canon (G.colorPartition c₀)) (G.coloredNodes c₀ e)
          else G.coloredNodes c₀ e) →
          (e = target ∧ m = nd.canon (G.colorPartition c₀)) ∨ m ∈ G.coloredNodes c₀ e := by
        intro e m hm
        by_cases he : e = target
        · subst he
          simp only [true_and, ↓reduceIte, Finset.mem_insert] at hm
          rcases hm with rfl | hm'
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr hm'
        · simp only [he, and_false, ↓reduceIte] at hm
          exact Or.inr hm
      rcases hmem e₁ n₁ hn₁ with ⟨rfl, rfl⟩ | hn₁'
      · rcases hmem e₂ n₂ hn₂ with ⟨rfl, rfl⟩ | hn₂'
        · exact ⟨rfl, rfl⟩
        · have heq : n₂.canon (G.colorPartition c₀) = nd.canon (G.colorPartition c₀) := by
            simpa only [colorPartition, ENode.canon_idem] using hcanon.symm
          exact absurd heq (hno e₂ n₂ hn₂')
      · rcases hmem e₂ n₂ hn₂ with ⟨rfl, rfl⟩ | hn₂'
        · have heq : n₁.canon (G.colorPartition c₀) = nd.canon (G.colorPartition c₀) := by
            simpa only [colorPartition, ENode.canon_idem] using hcanon
          exact absurd heq (hno e₁ n₁ hn₁')
        · exact huniq.2 e₁ e₂ n₁ hn₁' n₂ hn₂' hcanon

/-- Under `HasUniqueColoredCanon`, every colored canonical key appears at most once across all
colored e-classes (hence at most one redundant copy relative to the black layer, `main.tex:629`).
-/
theorem card_colored_entries_with_canon_le_one [∀ r, DecidableEq (L.Functions r)]
    {G : OptColoredEGraph L C n} {c : C} (huniq : G.HasUniqueColoredCanon c)
    (k : ENode L (Fin n)) :
    (Finset.univ.biUnion fun e : Fin n ↦
      ((G.coloredNodes c e).filter fun nd ↦ nd.canon (G.colorPartition c) = k).image
        fun nd ↦ (e, nd)).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro a ha b hb
  rcases Finset.mem_biUnion.mp ha with ⟨e₁, _, ha₁⟩
  rcases Finset.mem_image.mp ha₁ with ⟨n₁, hn₁, rfl⟩
  rcases Finset.mem_filter.mp hn₁ with ⟨hn₁m, hk₁⟩
  rcases Finset.mem_biUnion.mp hb with ⟨e₂, _, hb₂⟩
  rcases Finset.mem_image.mp hb₂ with ⟨n₂, hn₂, rfl⟩
  rcases Finset.mem_filter.mp hn₂ with ⟨hn₂m, hk₂⟩
  have ⟨he, hn⟩ := huniq.2 e₁ e₂ n₁ hn₁m n₂ hn₂m (hk₁.trans hk₂.symm)
  exact Prod.ext he hn

/-! #### Data-Structure Optimization 2: Deferred Pruning (`main.tex:637-646`) -/

/-- A colored e-node `nd` in e-class `e` of color `c` is subsumed by the black layer iff some
`c`-equivalent e-class `e'` contains a black e-node with the exact same `colorPartition c`-
canonicalization (`main.tex:638-644`). -/
def isSubsumedByBlack (G : OptColoredEGraph L C n) (c : C)
    (e : Fin n) (nd : ENode L (Fin n)) : Prop :=
  ∃ e' : Fin n, (G.colorPartition c).rel e e' = true ∧
    ∃ nd' ∈ G.blackNodes e', nd.canon (G.colorPartition c) = nd'.canon (G.colorPartition c)

/-- Characterization of `isSubsumedByBlack`. -/
theorem isSubsumedByBlack_iff (G : OptColoredEGraph L C n) (c : C)
    (e : Fin n) (nd : ENode L (Fin n)) :
    G.isSubsumedByBlack c e nd ↔
      ∃ e' : Fin n, (G.colorPartition c).rel e e' = true ∧
        ∃ nd' ∈ G.blackNodes e', nd.canon (G.colorPartition c) = nd'.canon (G.colorPartition c) :=
  Iff.rfl

/-- Decidability of `isSubsumedByBlack`. -/
instance instDecidableIsSubsumedByBlack [∀ r, DecidableEq (L.Functions r)]
    (G : OptColoredEGraph L C n) (c : C) (e : Fin n) (nd : ENode L (Fin n)) :
    Decidable (G.isSubsumedByBlack c e nd) :=
  inferInstanceAs (Decidable (∃ e' : Fin n, (G.colorPartition c).rel e e' = true ∧
    ∃ nd' ∈ G.blackNodes e', nd.canon (G.colorPartition c) = nd'.canon (G.colorPartition c)))

/-- Deferred pruning (`main.tex:637-646`): removes from `coloredNodes c₀` every colored e-node
subsumed by a black e-node in color `c₀`. -/
def pruneColor [DecidableEq C] [∀ r, DecidableEq (L.Functions r)]
    (G : OptColoredEGraph L C n) (c₀ : C) : OptColoredEGraph L C n where
  black := G.black
  overlay := G.overlay
  blackNodes := G.blackNodes
  coloredNodes c e :=
    if c = c₀ then
      (G.coloredNodes c e).filter fun nd ↦ !decide (G.isSubsumedByBlack c e nd)
    else
      G.coloredNodes c e

@[simp]
theorem pruneColor_blackEGraph [DecidableEq C] [∀ r, DecidableEq (L.Functions r)]
    (G : OptColoredEGraph L C n) (c₀ : C) :
    (G.pruneColor c₀).blackEGraph = G.blackEGraph := by
  rfl

theorem pruneColor_other_color [DecidableEq C] [∀ r, DecidableEq (L.Functions r)]
    (G : OptColoredEGraph L C n) {c₀ c : C} (hne : c ≠ c₀) :
    (G.pruneColor c₀).colorEGraph c = G.colorEGraph c := by
  apply EGraph.ext
  · rfl
  · funext e
    simp [pruneColor, effectiveNodes, hne]

theorem pruneColor_coloredNodes_subset [DecidableEq C] [∀ r, DecidableEq (L.Functions r)]
    (G : OptColoredEGraph L C n) (c₀ : C) (e : Fin n) :
    (G.pruneColor c₀).coloredNodes c₀ e ⊆ G.coloredNodes c₀ e := by
  simp only [pruneColor, ↓reduceIte]
  exact Finset.filter_subset _ _

theorem pruneColor_effectiveNodes_subset [DecidableEq C] [∀ r, DecidableEq (L.Functions r)]
    (G : OptColoredEGraph L C n) (c₀ : C) (e : Fin n) :
    (G.pruneColor c₀).effectiveNodes c₀ e ⊆ G.effectiveNodes c₀ e :=
  Finset.union_subset_union_right (G.pruneColor_coloredNodes_subset c₀ e)

/-- Pruning preserves term representation in every e-class of color `c₀` (`main.tex:638-645`). -/
theorem pruneColor_represents_iff [DecidableEq C] [∀ r, DecidableEq (L.Functions r)]
    (G : OptColoredEGraph L C n) (c₀ : C) (e : Fin n) (t : L.Term Empty) :
    ((G.pruneColor c₀).colorEGraph c₀).Represents e t ↔ (G.colorEGraph c₀).Represents e t := by
  constructor
  · intro h
    exact EGraph.represents_mono
      (G₁ := (G.pruneColor c₀).colorEGraph c₀) (G₂ := G.colorEGraph c₀)
      (partitionLe_refl _) (G.pruneColor_effectiveNodes_subset c₀) h
  · intro h
    induction h with
    | @func c c' r f cs ts hrel hmem _ ih =>
      rcases (G.mem_effectiveNodes_iff c₀ c' _).mp hmem with hblk | hcol
      · refine EGraph.Represents.func f cs ts hrel ?_ ih
        exact ((G.pruneColor c₀).mem_effectiveNodes_iff c₀ c' _).mpr (Or.inl hblk)
      · by_cases hsub : G.isSubsumedByBlack c₀ c' (ENode.mk r f cs)
        · rcases hsub with ⟨e'', hrel'', nd', hblk', hcanon'⟩
          rcases nd' with ⟨r', f', cs'⟩
          obtain ⟨hr, hf, hcs⟩ := ENode.canon_eq_iff.mp hcanon'
          dsimp only at hr hf hcs
          subst hr
          have hf' : f = f' := eq_of_heq hf
          subst f'
          refine EGraph.Represents.func f cs' ts ((G.colorPartition c₀).trans hrel hrel'') ?_ ?_
          · exact ((G.pruneColor c₀).mem_effectiveNodes_iff c₀ e'' _).mpr (Or.inl hblk')
          · intro i
            exact EGraph.represents_of_rel ((G.colorPartition c₀).symm (hcs i)) (ih i)
        · refine EGraph.Represents.func f cs ts hrel ?_ ih
          refine ((G.pruneColor c₀).mem_effectiveNodes_iff c₀ c' _).mpr (Or.inr ?_)
          simp only [pruneColor, ↓reduceIte, Finset.mem_filter, Bool.not_eq_true',
            decide_eq_false_iff_not]
          exact ⟨hcol, hsub⟩

/-- Pruning preserves exact term equivalence in color `c₀`. -/
theorem pruneColor_termEquiv_iff [DecidableEq C] [∀ r, DecidableEq (L.Functions r)]
    (G : OptColoredEGraph L C n) (c₀ : C) (t₁ t₂ : L.Term Empty) :
    ((G.pruneColor c₀).colorEGraph c₀).TermEquiv t₁ t₂ ↔
      (G.colorEGraph c₀).TermEquiv t₁ t₂ := by
  simp only [EGraph.termEquiv_iff, pruneColor_represents_iff]

/-- Pruning preserves exact e-matching in color `c₀`. -/
theorem pruneColor_matches_iff {V : Type z} [DecidableEq C] [∀ r, DecidableEq (L.Functions r)]
    (G : OptColoredEGraph L C n) (c₀ : C) (e : Fin n) (p : L.Term V) (σ : V → Fin n) :
    ((G.pruneColor c₀).colorEGraph c₀).Matches e p σ ↔
      (G.colorEGraph c₀).Matches e p σ := by
  constructor
  · intro h
    exact EGraph.matches_mono
      (G₁ := (G.pruneColor c₀).colorEGraph c₀) (G₂ := G.colorEGraph c₀)
      (partitionLe_refl _) (G.pruneColor_effectiveNodes_subset c₀) h
  · intro h
    induction h with
    | var hrel => exact EGraph.Matches.var hrel
    | @func c c' r f cs ps σ hrel hmem _ ih =>
      rcases (G.mem_effectiveNodes_iff c₀ c' _).mp hmem with hblk | hcol
      · refine EGraph.Matches.func hrel ?_ ih
        exact ((G.pruneColor c₀).mem_effectiveNodes_iff c₀ c' _).mpr (Or.inl hblk)
      · by_cases hsub : G.isSubsumedByBlack c₀ c' (ENode.mk r f cs)
        · rcases hsub with ⟨e'', hrel'', nd', hblk', hcanon'⟩
          rcases nd' with ⟨r', f', cs'⟩
          obtain ⟨hr, hf, hcs⟩ := ENode.canon_eq_iff.mp hcanon'
          dsimp only at hr hf hcs
          subst hr
          have hf' : f = f' := eq_of_heq hf
          subst f'
          refine EGraph.Matches.func (cs := cs') ((G.colorPartition c₀).trans hrel hrel'') ?_ ?_
          · exact ((G.pruneColor c₀).mem_effectiveNodes_iff c₀ e'' _).mpr (Or.inl hblk')
          · intro i
            exact EGraph.matches_of_rel ((G.colorPartition c₀).symm (hcs i)) (ih i)
        · refine EGraph.Matches.func hrel ?_ ih
          refine ((G.pruneColor c₀).mem_effectiveNodes_iff c₀ c' _).mpr (Or.inr ?_)
          simp only [pruneColor, ↓reduceIte, Finset.mem_filter, Bool.not_eq_true',
            decide_eq_false_iff_not]
          exact ⟨hcol, hsub⟩

/-- Pruning preserves congruence closure of color `c₀`. -/
theorem pruneColor_isCongruent [DecidableEq C] [∀ r, DecidableEq (L.Functions r)]
    {G : OptColoredEGraph L C n} {c₀ : C} (hcong : (G.colorEGraph c₀).IsCongruent) :
    ((G.pruneColor c₀).colorEGraph c₀).IsCongruent := by
  refine EGraph.isCongruent_intro fun e₁ e₂ n₁ hn₁ n₂ hn₂ hcanon ↦ ?_
  exact hcong.rel (G.pruneColor_effectiveNodes_subset c₀ e₁ hn₁)
    (G.pruneColor_effectiveNodes_subset c₀ e₂ hn₂) hcanon

/-- Pruning weakly reduces the total number of colored e-nodes stored in color `c₀`, and strictly
reduces it whenever at least one colored e-node is subsumed by black (`main.tex:639-644`). -/
theorem pruneColor_totalColoredNodes_le [DecidableEq C] [∀ r, DecidableEq (L.Functions r)]
    (G : OptColoredEGraph L C n) (c₀ : C) :
    ∑ e : Fin n, ((G.pruneColor c₀).coloredNodes c₀ e).card ≤
      ∑ e : Fin n, (G.coloredNodes c₀ e).card :=
  Finset.sum_le_sum fun e _ ↦ Finset.card_le_card (G.pruneColor_coloredNodes_subset c₀ e)

/-- Strict size reduction when at least one colored e-node is subsumed by black. -/
theorem pruneColor_totalColoredNodes_lt [DecidableEq C] [∀ r, DecidableEq (L.Functions r)]
    {G : OptColoredEGraph L C n} {c₀ : C} {e₀ : Fin n} {nd₀ : ENode L (Fin n)}
    (hmem : nd₀ ∈ G.coloredNodes c₀ e₀) (hsub : G.isSubsumedByBlack c₀ e₀ nd₀) :
    ∑ e : Fin n, ((G.pruneColor c₀).coloredNodes c₀ e).card <
      ∑ e : Fin n, (G.coloredNodes c₀ e).card := by
  refine Finset.sum_lt_sum
    (fun e _ ↦ Finset.card_le_card (G.pruneColor_coloredNodes_subset c₀ e)) ?_
  refine ⟨e₀, Finset.mem_univ e₀, Finset.card_lt_card ?_⟩
  refine Finset.ssubset_iff_subset_ne.mpr ⟨G.pruneColor_coloredNodes_subset c₀ e₀, ?_⟩
  intro heq
  have hmem' : nd₀ ∈ (G.pruneColor c₀).coloredNodes c₀ e₀ := heq ▸ hmem
  simp only [pruneColor, ↓reduceIte, Finset.mem_filter, Bool.not_eq_true',
    decide_eq_false_iff_not] at hmem'
  exact hmem'.2 hsub

/-! #### Data-Structure Optimization 3: Colored Minimization (`main.tex:649-654`) -/

/-- An e-class `e` is dedicated to color `c₀` if it holds no black e-nodes, is not referenced as a
child by any black e-node, and belongs to a black equivalence class containing only classes
without black e-nodes (`main.tex:650-653`). -/
def IsDedicatedBlackFree (G : OptColoredEGraph L C n) (e : Fin n) : Prop :=
  (∀ a : Fin n, G.black.rel e a = true → G.blackNodes a = ∅) ∧
  (∀ a : Fin n, ∀ nd ∈ G.blackNodes a, ∀ i : Fin nd.arity, nd.children i ≠ e)

/-- Decidability of `IsDedicatedBlackFree`. -/
instance instDecidableIsDedicatedBlackFree (G : OptColoredEGraph L C n) (e : Fin n) :
    Decidable (G.IsDedicatedBlackFree e) :=
  decidable_of_iff
    ((∀ a : Fin n, G.black.rel e a = true → (G.blackNodes a).card = 0) ∧
     (∀ a : Fin n, ∀ nd ∈ G.blackNodes a, ∀ i : Fin nd.arity, nd.children i ≠ e))
    (by simp only [IsDedicatedBlackFree, Finset.card_eq_zero])

/-- Predicate selecting black-free e-classes that are dedicated to color `c₀` (having a colored
e-node of color `c₀`, or simply any black-free e-class dedicated to `c₀` and isolated from black).
-/
def IsColorDedicated (G : OptColoredEGraph L C n) (c₀ : C) (e : Fin n) : Prop :=
  G.IsDedicatedBlackFree e ∧ (G.coloredNodes c₀ e).Nonempty

/-- Characterization of `IsColorDedicated`. -/
theorem isColorDedicated_iff (G : OptColoredEGraph L C n) (c₀ : C) (e : Fin n) :
    G.IsColorDedicated c₀ e ↔
      ((∀ a : Fin n, G.black.rel e a = true → G.blackNodes a = ∅) ∧
       (∀ a : Fin n, ∀ nd ∈ G.blackNodes a, ∀ i : Fin nd.arity, nd.children i ≠ e)) ∧
      (G.coloredNodes c₀ e).Nonempty :=
  Iff.rfl

/-- Decidability of `IsColorDedicated`. -/
instance instDecidableIsColorDedicated (G : OptColoredEGraph L C n) (c₀ : C) (e : Fin n) :
    Decidable (G.IsColorDedicated c₀ e) :=
  inferInstanceAs (Decidable (G.IsDedicatedBlackFree e ∧ (G.coloredNodes c₀ e).Nonempty))

/-- Colored minimization (`main.tex:649-654`): merges in `G.black` any two black-free dedicated
color-`c₀` e-classes that already belong to the same `c₀`-colored equivalence class. -/
def minimizeColorClasses (G : OptColoredEGraph L C n) (c₀ : C) : OptColoredEGraph L C n where
  black :=
    mergePairs G.black
      (((List.finRange n).flatMap fun e₁ ↦ (List.finRange n).map fun e₂ ↦ (e₁, e₂)).filter
        fun uv ↦ decide (G.IsColorDedicated c₀ uv.1 ∧ G.IsColorDedicated c₀ uv.2 ∧
          (G.colorPartition c₀).rel uv.1 uv.2 = true))
  overlay := G.overlay
  blackNodes := G.blackNodes
  coloredNodes := G.coloredNodes

/-- Colored minimization preserves `colorPartition c₀` identically (`main.tex:652`). -/
theorem minimizeColorClasses_colorPartition_self (G : OptColoredEGraph L C n) (c₀ : C) :
    (G.minimizeColorClasses c₀).colorPartition c₀ = G.colorPartition c₀ := by
  apply partitionLe_antisymm
  · refine partitionJoin_le ?_ (partitionLe_join_right G.black (G.overlay c₀))
    refine mergePairs_le (G.black_le_colorPartition c₀) ?_
    intro uv huv
    simp only [List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and,
      decide_eq_true_eq] at huv
    exact huv.2.2.2
  · exact partitionJoin_mono (partitionLe_mergePairs G.black _) (partitionLe_refl _)

/-- Colored minimization leaves `colorEGraph c₀` completely unchanged. -/
theorem minimizeColorClasses_colorEGraph_self [∀ r, DecidableEq (L.Functions r)]
    (G : OptColoredEGraph L C n) (c₀ : C) :
    (G.minimizeColorClasses c₀).colorEGraph c₀ = G.colorEGraph c₀ := by
  apply EGraph.ext
  · exact G.minimizeColorClasses_colorPartition_self c₀
  · rfl

/-- Invariant established by colored minimization (`main.tex:653`): any two dedicated color-`c₀`
e-classes in the same `c₀`-colored equivalence class are merged into the same black e-class
(at most one black e-class per `c₀`-colored class holds dedicated `c₀`-colored e-nodes). -/
theorem minimizeColorClasses_at_most_one_black_class (G : OptColoredEGraph L C n) (c₀ : C)
    {e₁ e₂ : Fin n}
    (h₁ : G.IsColorDedicated c₀ e₁) (h₂ : G.IsColorDedicated c₀ e₂)
    (hcol : (G.colorPartition c₀).rel e₁ e₂ = true) :
    (G.minimizeColorClasses c₀).black.rel e₁ e₂ = true := by
  refine mergePairs_rel_of_mem ?_
  simp only [List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and,
    decide_eq_true_eq, Prod.mk.injEq]
  exact ⟨⟨e₁, e₂, rfl, rfl⟩, h₁, h₂, hcol⟩

private def dedicatedMergeUpperBound (G : OptColoredEGraph L C n) (c₀ : C) : Partition n where
  rel a b :=
    G.black.rel a b ||
      (decide (∃ x : Fin n, G.IsColorDedicated c₀ x ∧ G.black.rel a x = true) &&
       decide (∃ y : Fin n, G.IsColorDedicated c₀ y ∧ G.black.rel b y = true) &&
       (G.colorPartition c₀).rel a b)
  refl a := by simp
  symm {a b} h := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    rcases h with hab | ⟨⟨hx, hy⟩, hcol⟩
    · exact Or.inl (G.black.symm hab)
    · exact Or.inr ⟨⟨hy, hx⟩, (G.colorPartition c₀).symm hcol⟩
  trans {a b c} h₁ h₂ := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h₁ h₂ ⊢
    rcases h₁ with hab | ⟨⟨ha, hb⟩, hcol₁⟩
    · rcases h₂ with hbc | ⟨⟨hb, hc⟩, hcol₂⟩
      · exact Or.inl (G.black.trans hab hbc)
      · rcases hb with ⟨y, hy, hby⟩
        exact Or.inr ⟨⟨⟨y, hy, G.black.trans hab hby⟩, hc⟩,
          (G.colorPartition c₀).trans ((G.black_le_colorPartition c₀).rel hab) hcol₂⟩
    · rcases h₂ with hbc | ⟨⟨_, hc⟩, hcol₂⟩
      · rcases hb with ⟨y, hy, hby⟩
        exact Or.inr ⟨⟨ha, ⟨y, hy, G.black.trans (G.black.symm hbc) hby⟩⟩,
          (G.colorPartition c₀).trans hcol₁ ((G.black_le_colorPartition c₀).rel hbc)⟩
      · exact Or.inr ⟨⟨ha, hc⟩, (G.colorPartition c₀).trans hcol₁ hcol₂⟩

private theorem minimizeColorClasses_black_le_upper (G : OptColoredEGraph L C n) (c₀ : C) :
    PartitionLe (G.minimizeColorClasses c₀).black (dedicatedMergeUpperBound G c₀) := by
  refine mergePairs_le ?_ ?_
  · exact partitionLe_intro fun a b hab ↦ by simp [dedicatedMergeUpperBound, hab]
  · intro uv huv
    simp only [List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and,
      decide_eq_true_eq] at huv
    simp only [dedicatedMergeUpperBound, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact Or.inr ⟨⟨⟨uv.1, huv.2.1, G.black.refl uv.1⟩, ⟨uv.2, huv.2.2.1, G.black.refl uv.2⟩⟩,
      huv.2.2.2⟩

/-- Colored minimization preserves all black e-class equivalences among classes with black e-nodes,
and preserves exact black term representation for every e-class and term (`main.tex:650-654`). -/
theorem minimizeColorClasses_preserves_black_represents (G : OptColoredEGraph L C n) (c₀ : C)
    (e : Fin n) (t : L.Term Empty) :
    (G.minimizeColorClasses c₀).blackEGraph.Represents e t ↔ G.blackEGraph.Represents e t := by
  constructor
  · intro h
    induction h with
    | @func c c' r f cs ts hrel hmem _ ih =>
      have hub := (G.minimizeColorClasses_black_le_upper c₀).rel hrel
      simp only [dedicatedMergeUpperBound, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at hub
      rcases hub with hblk | ⟨⟨_, ⟨y, hy, hc'y⟩⟩, _⟩
      · exact EGraph.Represents.func f cs ts hblk hmem ih
      · have hempty : G.blackNodes c' = ∅ := hy.1.1 c' (G.black.symm hc'y)
        have hmem' : ENode.mk r f cs ∈ G.blackNodes c' := hmem
        rw [hempty] at hmem'
        exact absurd hmem' (Finset.notMem_empty _)
  · intro h
    exact EGraph.represents_mono
      (G₁ := G.blackEGraph) (G₂ := (G.minimizeColorClasses c₀).blackEGraph)
      (partitionLe_mergePairs G.black _) (fun _ ↦ Finset.Subset.refl _) h

/-- Colored minimization preserves exact black term equivalence. -/
theorem minimizeColorClasses_preserves_black_termEquiv (G : OptColoredEGraph L C n) (c₀ : C)
    (t₁ t₂ : L.Term Empty) :
    (G.minimizeColorClasses c₀).blackEGraph.TermEquiv t₁ t₂ ↔
      G.blackEGraph.TermEquiv t₁ t₂ := by
  simp only [EGraph.termEquiv_iff, minimizeColorClasses_preserves_black_represents]

/-! #### Procedural Optimization 1: Black-Reuse Rebuilding (`main.tex:657-665`) -/

/-- Naive color-`c` rebuilding directly from `G.colorPartition c`. -/
def rebuildColorNaive [∀ r, DecidableEq (L.Functions r)]
    (G : OptColoredEGraph L C n) (c : C) : EGraph L n :=
  (G.colorEGraph c).rebuild

/-- Color-`c` e-graph after incorporating all unions deduced by rebuilding the black layer
(`main.tex:658-660`). -/
def colorAfterBlackRebuild [∀ r, DecidableEq (L.Functions r)]
    (G : OptColoredEGraph L C n) (c : C) : EGraph L n where
  partition := partitionJoin G.blackEGraph.rebuild.partition (G.colorPartition c)
  nodes := G.effectiveNodes c

/-- Partition of `colorAfterBlackRebuild`. -/
theorem colorAfterBlackRebuild_partition [∀ r, DecidableEq (L.Functions r)]
    (G : OptColoredEGraph L C n) (c : C) :
    (G.colorAfterBlackRebuild c).partition =
      partitionJoin G.blackEGraph.rebuild.partition (G.colorPartition c) := by
  rfl

/-- Nodes of `colorAfterBlackRebuild`. -/
theorem colorAfterBlackRebuild_nodes [∀ r, DecidableEq (L.Functions r)]
    (G : OptColoredEGraph L C n) (c : C) :
    (G.colorAfterBlackRebuild c).nodes = G.effectiveNodes c := by
  rfl

/-- Optimized black-reuse rebuilding (`main.tex:657-665`): rebuild the black layer first, apply
its unions to color `c`, and then rebuild color `c`. -/
def rebuildColorReuseBlack [∀ r, DecidableEq (L.Functions r)]
    (G : OptColoredEGraph L C n) (c : C) : EGraph L n :=
  (G.colorAfterBlackRebuild c).rebuild

/-- Characterization of `rebuildColorReuseBlack`. -/
theorem rebuildColorReuseBlack_eq [∀ r, DecidableEq (L.Functions r)]
    (G : OptColoredEGraph L C n) (c : C) :
    G.rebuildColorReuseBlack c = (G.colorAfterBlackRebuild c).rebuild := by
  rfl

/-- Semantic equivalence of black-reuse rebuilding (`main.tex:658-660`): reusing black congruence
conclusions produces the exact same colored congruence closure as naive colored rebuilding. -/
theorem rebuildColorReuseBlack_eq_naive [∀ r, DecidableEq (L.Functions r)]
    (G : OptColoredEGraph L C n) (c : C) :
    G.rebuildColorReuseBlack c = G.rebuildColorNaive c := by
  apply EGraph.ext
  · have hblk_le_cc :
        PartitionLe G.blackEGraph.rebuild.partition (G.colorEGraph c).rebuild.partition :=
      EGraph.rebuild_mono (G.black_le_colorPartition c) (fun _ ↦ Finset.subset_union_left)
    have hjoin_le_cc :
        PartitionLe (G.colorAfterBlackRebuild c).partition (G.colorEGraph c).rebuild.partition :=
      partitionJoin_le hblk_le_cc (EGraph.partitionLe_rebuild (G.colorEGraph c))
    have hcong_cc : (EGraph.mk (G.colorEGraph c).rebuild.partition (G.effectiveNodes c)).IsCongruent
        := by
      have heq : EGraph.mk (G.colorEGraph c).rebuild.partition (G.effectiveNodes c) =
          (G.colorEGraph c).rebuild :=
        EGraph.ext rfl (EGraph.rebuild_nodes (G.colorEGraph c)).symm
      rw [heq]
      exact EGraph.rebuild_isCongruent _
    refine partitionLe_antisymm ?_ ?_
    · exact EGraph.rebuild_minimal (G := G.colorAfterBlackRebuild c) hjoin_le_cc hcong_cc
    · exact EGraph.rebuild_mono (partitionLe_join_right _ _) (fun _ ↦ Finset.Subset.refl _)
  · simp only [rebuildColorReuseBlack, rebuildColorNaive, EGraph.rebuild_nodes,
      colorAfterBlackRebuild, colorEGraph_nodes]

/-- Rebuilding depth reduction (`main.tex:661-664`): incorporating the rebuilt black congruence
relation never increases—and can strictly reduce—the number of colored rebuild passes required. -/
theorem rebuildDepth_reuseBlack_le_naive [∀ r, DecidableEq (L.Functions r)]
    (G : OptColoredEGraph L C n) (c : C) :
    (G.colorAfterBlackRebuild c).rebuildDepth ≤ (G.colorEGraph c).rebuildDepth := by
  have hblk_le_cc : PartitionLe G.blackEGraph.rebuild.partition (G.colorEGraph c).rebuild.partition
      := EGraph.rebuild_mono (G.black_le_colorPartition c) (fun _ ↦ Finset.subset_union_left)
  have h₁₂ : PartitionLe (G.colorPartition c) (G.colorAfterBlackRebuild c).partition :=
    partitionLe_join_right _ _
  have h₂cc : PartitionLe (G.colorAfterBlackRebuild c).partition
      (EGraph.mk (G.colorPartition c) (G.effectiveNodes c)).rebuild.partition :=
    partitionJoin_le hblk_le_cc (EGraph.partitionLe_rebuild (G.colorEGraph c))
  exact EGraph.rebuildDepth_le_of_partitionLe h₁₂ h₂cc

end OptColoredEGraph

end OptColoredEGraphAPI

/-! ### Procedural Optimization 2: Forked Colored E-Matching (`main.tex:668-678`) -/

section ForkedEMatching

variable {L : Language.{u, v}} {C : Type w} {V : Type z} {n : ℕ}

/-- Explicit top-down matching derivation tree in color `c` (`main.tex:668-678`), recording the
exact sibling transitions and e-node choices along pattern `p`. -/
inductive ColorMatchPath [∀ r, DecidableEq (L.Functions r)]
    (G : OptColoredEGraph L C n) (c : C) :
    Fin n → L.Term V → (V → Fin n) → Type (max u z)
  | var {e : Fin n} {v : V} {σ : V → Fin n}
      (hrel : (G.colorPartition c).rel e (σ v) = true) :
      ColorMatchPath G c e (.var v) σ
  | func {e e' : Fin n} {r : ℕ} {f : L.Functions r} {cs : Fin r → Fin n}
      {ps : Fin r → L.Term V} {σ : V → Fin n}
      (hrel : (G.colorPartition c).rel e e' = true)
      (hmem : ENode.mk r f cs ∈ G.effectiveNodes c e')
      (args : ∀ i, ColorMatchPath G c (cs i) (ps i) σ) :
      ColorMatchPath G c e (.func f ps) σ

/-- Explicit top-down matching derivation tree restricted purely to the black layer
(`main.tex:670`). -/
inductive BlackMatchPath (G : OptColoredEGraph L C n) :
    Fin n → L.Term V → (V → Fin n) → Type (max u z)
  | var {e : Fin n} {v : V} {σ : V → Fin n}
      (hrel : G.black.rel e (σ v) = true) :
      BlackMatchPath G e (.var v) σ
  | func {e e' : Fin n} {r : ℕ} {f : L.Functions r} {cs : Fin r → Fin n}
      {ps : Fin r → L.Term V} {σ : V → Fin n}
      (hrel : G.black.rel e e' = true)
      (hmem : ENode.mk r f cs ∈ G.blackNodes e')
      (args : ∀ i, BlackMatchPath G (cs i) (ps i) σ) :
      BlackMatchPath G e (.func f ps) σ

/-- Explicit forked colored matching derivation tree (`main.tex:672-677`): follows the black
traversal until a unique *first* fork—either a strict `$c$-color sibling` jump, a strictly colored
e-node, or the first child index `i₀ : Fin r` that forks while all earlier children `j < i₀` stay
purely black—and then continues matching downward in color `c`. -/
inductive ForkedMatchPath [∀ r, DecidableEq (L.Functions r)]
    (G : OptColoredEGraph L C n) (c : C) :
    Fin n → L.Term V → (V → Fin n) → Type (max u z)
  /-- Fork at a variable leaf by jumping to a strict `$c$-color sibling` (`¬ black.rel`). -/
  | varFork {e : Fin n} {v : V} {σ : V → Fin n}
      (hcol : (G.colorPartition c).rel e (σ v) = true)
      (hnotBlk : G.black.rel e (σ v) = false) :
      ForkedMatchPath G c e (.var v) σ
  /-- Fork immediately at a function node (either jumping to a strict `$c$-color sibling` or
  selecting a strictly colored e-node not in `blackNodes`). -/
  | funcHere {e e' : Fin n} {r : ℕ} {f : L.Functions r} {cs : Fin r → Fin n}
      {ps : Fin r → L.Term V} {σ : V → Fin n}
      (hcol : (G.colorPartition c).rel e e' = true)
      (hmem : ENode.mk r f cs ∈ G.effectiveNodes c e')
      (hfork : G.black.rel e e' = false ∨ ENode.mk r f cs ∉ G.blackNodes e')
      (args : ∀ i, ColorMatchPath G c (cs i) (ps i) σ) :
      ForkedMatchPath G c e (.func f ps) σ
  /-- Stay black at the current function node and fork for the first time inside child `i₀`
  (with every earlier child `j < i₀` purely black and every later child `j > i₀` arbitrary in
  color `c`). -/
  | funcChild {e e' : Fin n} {r : ℕ} {f : L.Functions r} {cs : Fin r → Fin n}
      {ps : Fin r → L.Term V} {σ : V → Fin n}
      (hblk : G.black.rel e e' = true)
      (hmem : ENode.mk r f cs ∈ G.blackNodes e')
      (i₀ : Fin r)
      (before : ∀ j : Fin r, j < i₀ → BlackMatchPath G (cs j) (ps j) σ)
      (atFork : ForkedMatchPath G c (cs i₀) (ps i₀) σ)
      (after : ∀ j : Fin r, i₀ < j → ColorMatchPath G c (cs j) (ps j) σ) :
      ForkedMatchPath G c e (.func f ps) σ

/-- Embed every pure black matching path into color `c` (`main.tex:670`). -/
def BlackMatchPath.toColor [∀ r, DecidableEq (L.Functions r)]
    {G : OptColoredEGraph L C n} {e : Fin n} {p : L.Term V} {σ : V → Fin n}
    (c : C) : BlackMatchPath G e p σ → ColorMatchPath G c e p σ
  | .var hrel => .var ((G.black_le_colorPartition c).rel hrel)
  | .func hrel hmem args =>
    .func ((G.black_le_colorPartition c).rel hrel)
      ((G.mem_effectiveNodes_iff c _ _).mpr (Or.inl hmem))
      fun i ↦ (args i).toColor c

/-- Embed every forked colored matching path into `ColorMatchPath`. -/
def ForkedMatchPath.toColor [∀ r, DecidableEq (L.Functions r)]
    {G : OptColoredEGraph L C n} {c : C} {e : Fin n} {p : L.Term V} {σ : V → Fin n} :
    ForkedMatchPath G c e p σ → ColorMatchPath G c e p σ
  | .varFork hcol _ => .var hcol
  | .funcHere hcol hmem _ args => .func hcol hmem args
  | .funcChild hblk hmem i₀ before atFork after =>
    .func ((G.black_le_colorPartition c).rel hblk)
      ((G.mem_effectiveNodes_iff c _ _).mpr (Or.inl hmem))
      fun j ↦
        if hlt : j < i₀ then (before j hlt).toColor c
        else if heq : j = i₀ then heq ▸ atFork.toColor
        else after j (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq))

private def splitTuple :
    ∀ {r : ℕ} {α : Fin r → Type u} {β : Fin r → Type v},
      (∀ i : Fin r, α i ⊕ β i) →
      (∀ i : Fin r, α i) ⊕
        (Σ i₀ : Fin r,
          (∀ j : Fin r, j < i₀ → α j) × β i₀ × (∀ j : Fin r, i₀ < j → α j ⊕ β j))
  | 0, _, _, _ => Sum.inl fun i ↦ Fin.elim0 i
  | _ + 1, α, β, f =>
    match f 0 with
    | Sum.inr b =>
      Sum.inr ⟨0, fun j hlt ↦ absurd hlt (Fin.not_lt_zero j), b, fun j _ ↦ f j⟩
    | Sum.inl a =>
      match splitTuple (fun i ↦ f i.succ) with
      | Sum.inl rest => Sum.inl (Fin.cases a rest)
      | Sum.inr ⟨i₀, bef, b, aft⟩ =>
        Sum.inr ⟨i₀.succ,
          fun j hlt ↦ Fin.cases (motive := fun x ↦ x < i₀.succ → α x) (fun _ ↦ a)
            (fun j' hlt' ↦ bef j' (Fin.succ_lt_succ_iff.mp hlt')) j hlt,
          b,
          fun j hgt ↦ Fin.cases (motive := fun x ↦ i₀.succ < x → α x ⊕ β x)
            (fun h ↦ absurd h (Fin.not_lt_zero i₀.succ))
            (fun j' hgt' ↦ aft j' (Fin.succ_lt_succ_iff.mp hgt')) j hgt⟩

private def unsplitTuple {r : ℕ} {α : Fin r → Type u} {β : Fin r → Type v} :
    ((∀ i : Fin r, α i) ⊕
      (Σ i₀ : Fin r,
        (∀ j : Fin r, j < i₀ → α j) × β i₀ × (∀ j : Fin r, i₀ < j → α j ⊕ β j))) →
    (∀ i : Fin r, α i ⊕ β i)
  | Sum.inl allA => fun i ↦ Sum.inl (allA i)
  | Sum.inr ⟨i₀, bef, b, aft⟩ => fun j ↦
      if hlt : j < i₀ then Sum.inl (bef j hlt)
      else if heq : j = i₀ then Sum.inr (heq ▸ b)
      else aft j (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq))

private theorem unsplitTuple_splitTuple :
    ∀ {r : ℕ} {α : Fin r → Type u} {β : Fin r → Type v} (f : ∀ i : Fin r, α i ⊕ β i),
      unsplitTuple (splitTuple f) = f
  | 0, _, _, _ => by
    funext i
    exact Fin.elim0 i
  | r + 1, α, β, f => by
    simp only [splitTuple]
    cases h0 : f 0 with
    | inr b =>
      funext j
      induction j using Fin.cases with
      | zero => simp [unsplitTuple, h0]
      | succ j' =>
        have hne : j'.succ ≠ 0 := Fin.succ_ne_zero j'
        simp [unsplitTuple, hne]
    | inl a =>
      have ih' := unsplitTuple_splitTuple (fun i : Fin r ↦ f i.succ)
      cases hs : splitTuple (fun i : Fin r ↦ f i.succ) with
      | inl rest =>
        rw [hs] at ih'
        funext j
        induction j using Fin.cases with
        | zero => simp [unsplitTuple, h0]
        | succ j' => simpa [unsplitTuple] using congrFun ih' j'
      | inr s =>
        rw [hs] at ih'
        rcases s with ⟨i₀, bef, b, aft⟩
        funext j
        induction j using Fin.cases with
        | zero =>
          have hlt : (0 : Fin (r + 1)) < i₀.succ := Fin.succ_pos i₀
          simp [unsplitTuple, hlt, h0]
        | succ j' =>
          have hstep := congrFun ih' j'
          dsimp only [unsplitTuple] at hstep ⊢
          by_cases hlt : j' < i₀
          · have hlt' : j'.succ < i₀.succ := Fin.succ_lt_succ_iff.mpr hlt
            simpa [hlt, hlt'] using hstep
          · have hlt' : ¬ j'.succ < i₀.succ := fun h ↦ hlt (Fin.succ_lt_succ_iff.mp h)
            by_cases heq : j' = i₀
            · subst heq
              simpa [hlt, hlt'] using hstep
            · have heq' : j'.succ ≠ i₀.succ := fun h ↦ heq (Fin.succ_injective _ h)
              simpa [hlt, hlt', heq, heq'] using hstep

private theorem splitTuple_unsplitTuple :
    ∀ {r : ℕ} {α : Fin r → Type u} {β : Fin r → Type v}
      (x : (∀ i : Fin r, α i) ⊕
        (Σ i₀ : Fin r,
          (∀ j : Fin r, j < i₀ → α j) × β i₀ × (∀ j : Fin r, i₀ < j → α j ⊕ β j))),
      splitTuple (unsplitTuple x) = x
  | 0, _, _, Sum.inl allA => by
    simp only [splitTuple, Sum.inl.injEq]
    funext i
    exact Fin.elim0 i
  | 0, _, _, Sum.inr s => Fin.elim0 s.1
  | r + 1, α, β, Sum.inl allA => by
    have ih' := splitTuple_unsplitTuple (β := fun i : Fin r ↦ β i.succ)
      (Sum.inl fun i : Fin r ↦ allA i.succ)
    change splitTuple (fun i : Fin r ↦ Sum.inl (allA i.succ)) = _ at ih'
    simp only [splitTuple, unsplitTuple, ih', Sum.inl.injEq]
    funext j
    induction j using Fin.cases <;> rfl
  | r + 1, α, β, Sum.inr ⟨i₀, bef, b, aft⟩ => by
    induction i₀ using Fin.cases with
    | zero =>
      simp only [splitTuple, unsplitTuple, lt_irrefl, ↓reduceDIte, Sum.inr.injEq, Sigma.mk.injEq,
        heq_eq_eq, true_and, Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · funext j hlt
        exact absurd hlt (Fin.not_lt_zero j)
      · funext j hgt
        have hnotlt : ¬ j < 0 := Fin.not_lt_zero j
        have hne : j ≠ 0 := ne_of_gt hgt
        simp [hnotlt, hne]
    | succ i₀' =>
      have hpos : (0 : Fin (r + 1)) < i₀'.succ := Fin.succ_pos i₀'
      have htail :
          (fun i : Fin r ↦ unsplitTuple (Sum.inr ⟨i₀'.succ, bef, b, aft⟩) i.succ) =
            unsplitTuple (Sum.inr ⟨i₀',
              fun j hlt ↦ bef j.succ (Fin.succ_lt_succ_iff.mpr hlt), b,
              fun j hgt ↦ aft j.succ (Fin.succ_lt_succ_iff.mpr hgt)⟩) := by
        funext j
        dsimp only [unsplitTuple]
        by_cases hlt : j < i₀'
        · have hlt' : j.succ < i₀'.succ := Fin.succ_lt_succ_iff.mpr hlt
          simp [hlt, hlt']
        · have hlt' : ¬ j.succ < i₀'.succ := fun h ↦ hlt (Fin.succ_lt_succ_iff.mp h)
          by_cases heq : j = i₀'
          · subst heq
            simp
          · have heq' : j.succ ≠ i₀'.succ := fun h ↦ heq (Fin.succ_injective _ h)
            simp [hlt, hlt', heq, heq']
      have ih' := splitTuple_unsplitTuple (Sum.inr ⟨i₀',
        fun j hlt ↦ bef j.succ (Fin.succ_lt_succ_iff.mpr hlt), b,
        fun j hgt ↦ aft j.succ (Fin.succ_lt_succ_iff.mpr hgt)⟩)
      rw [← htail] at ih'
      simp only [splitTuple, unsplitTuple, hpos, ↓reduceDIte]
      have hstep :
          splitTuple (fun i : Fin r ↦
            if hlt : i.succ < i₀'.succ then Sum.inl (bef i.succ hlt)
            else if heq : i.succ = i₀'.succ then Sum.inr (heq ▸ b)
            else aft i.succ (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq))) =
          Sum.inr ⟨i₀', fun j hlt ↦ bef j.succ (Fin.succ_lt_succ_iff.mpr hlt), b,
            fun j hgt ↦ aft j.succ (Fin.succ_lt_succ_iff.mpr hgt)⟩ := ih'
      rw [hstep]
      simp only [Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · funext j hlt
        induction j using Fin.cases with
        | zero => rfl
        | succ j' => rfl
      · funext j hgt
        induction j using Fin.cases with
        | zero => exact absurd hgt (Fin.not_lt_zero i₀'.succ)
        | succ j' => rfl

private def sumToColor [∀ r, DecidableEq (L.Functions r)]
    {G : OptColoredEGraph L C n} {c : C} {e : Fin n} {p : L.Term V} {σ : V → Fin n} :
    BlackMatchPath G e p σ ⊕ ForkedMatchPath G c e p σ → ColorMatchPath G c e p σ
  | Sum.inl b => b.toColor c
  | Sum.inr f => f.toColor

/-- Decompose any `ColorMatchPath` into either a pure `BlackMatchPath` or a unique
`ForkedMatchPath` (`main.tex:672-677`). -/
def ColorMatchPath.classify [∀ r, DecidableEq (L.Functions r)]
    {G : OptColoredEGraph L C n} {c : C} {e : Fin n} {p : L.Term V} {σ : V → Fin n} :
    ColorMatchPath G c e p σ → BlackMatchPath G e p σ ⊕ ForkedMatchPath G c e p σ
  | .var (e := e) (v := v) (σ := σ) hcol =>
    if hblk : G.black.rel e (σ v) = true then
      Sum.inl (.var hblk)
    else
      Sum.inr (.varFork hcol (Bool.eq_false_iff.mpr hblk))
  | .func (e := e) (e' := e') (r := r) (f := f) (cs := cs) (ps := ps) (σ := σ)
      hcol hmem args =>
    if hblk : G.black.rel e e' = true then
      if hnd : ENode.mk r f cs ∈ G.blackNodes e' then
        match splitTuple (fun i ↦ (args i).classify) with
        | Sum.inl allBlk => Sum.inl (.func hblk hnd allBlk)
        | Sum.inr ⟨i₀, bef, fk, aft⟩ =>
          Sum.inr (.funcChild hblk hnd i₀ bef fk fun j hgt ↦ sumToColor (aft j hgt))
      else
        Sum.inr (.funcHere hcol hmem (Or.inr hnd) args)
    else
      Sum.inr (.funcHere hcol hmem (Or.inl (Bool.eq_false_iff.mpr hblk)) args)

private theorem sumToColor_classify [∀ r, DecidableEq (L.Functions r)]
    {G : OptColoredEGraph L C n} {c : C} {e : Fin n} {p : L.Term V} {σ : V → Fin n}
    (π : ColorMatchPath G c e p σ) :
    sumToColor π.classify = π := by
  induction π with
  | @var e v σ hcol =>
    simp only [ColorMatchPath.classify]
    by_cases hblk : G.black.rel e (σ v) = true <;>
      simp [hblk, sumToColor, BlackMatchPath.toColor, ForkedMatchPath.toColor]
  | @func e e' r f cs ps σ hcol hmem args ih =>
    simp only [ColorMatchPath.classify]
    by_cases hblk : G.black.rel e e' = true
    · simp only [hblk, ↓reduceDIte]
      by_cases hnd : ENode.mk r f cs ∈ G.blackNodes e'
      · simp only [hnd, ↓reduceDIte]
        have hun := unsplitTuple_splitTuple (fun i ↦ (args i).classify)
        cases hs : splitTuple (fun i ↦ (args i).classify) with
        | inl allBlk =>
          rw [hs] at hun
          simp only [sumToColor, BlackMatchPath.toColor, ColorMatchPath.func.injEq, heq_eq_eq,
            true_and]
          funext i
          have hi := congrFun hun i
          dsimp only [unsplitTuple] at hi
          have hsum := congrArg sumToColor hi
          rw [ih i] at hsum
          simpa only [sumToColor] using hsum
        | inr s =>
          rw [hs] at hun
          rcases s with ⟨i₀, bef, fk, aft⟩
          simp only [sumToColor, ForkedMatchPath.toColor, ColorMatchPath.func.injEq, heq_eq_eq,
            true_and]
          funext j
          have hj := congrFun hun j
          have hsum := congrArg sumToColor hj
          rw [ih j] at hsum
          dsimp only [unsplitTuple] at hsum
          by_cases hlt : j < i₀
          · simpa [hlt, sumToColor] using hsum
          · by_cases heq : j = i₀
            · subst heq
              simpa [hlt, sumToColor] using hsum
            · simpa [hlt, heq, sumToColor] using hsum
      · simp [hnd, sumToColor, ForkedMatchPath.toColor]
    · simp [hblk, sumToColor, ForkedMatchPath.toColor]

private theorem classify_blackToColor [∀ r, DecidableEq (L.Functions r)]
    {G : OptColoredEGraph L C n} {c : C} {e : Fin n} {p : L.Term V} {σ : V → Fin n}
    (b : BlackMatchPath G e p σ) :
    (b.toColor c).classify = Sum.inl b := by
  induction b with
  | var hrel =>
    simp [BlackMatchPath.toColor, ColorMatchPath.classify, hrel]
  | @func e e' r f cs ps σ hrel hmem args ih =>
    have hsp : splitTuple (fun i ↦ ((args i).toColor c).classify) = Sum.inl args := by
      have := splitTuple_unsplitTuple (α := fun i ↦ BlackMatchPath G (cs i) (ps i) σ)
        (β := fun i ↦ ForkedMatchPath G c (cs i) (ps i) σ) (Sum.inl args)
      simpa only [unsplitTuple, ih] using this
    simp [BlackMatchPath.toColor, ColorMatchPath.classify, hrel, hmem, hsp]

private theorem classify_forkedToColor [∀ r, DecidableEq (L.Functions r)]
    {G : OptColoredEGraph L C n} {c : C} {e : Fin n} {p : L.Term V} {σ : V → Fin n}
    (f : ForkedMatchPath G c e p σ) :
    f.toColor.classify = Sum.inr f := by
  induction f with
  | varFork hcol hnot =>
    simp [ForkedMatchPath.toColor, ColorMatchPath.classify, hnot]
  | @funcHere e e' r f cs ps σ hcol hmem hfork args =>
    simp only [ForkedMatchPath.toColor, ColorMatchPath.classify]
    rcases hfork with hblk | hnd
    · simp [hblk]
    · by_cases hblk : G.black.rel e e' = true
      · simp [hblk, hnd]
      · simp [hblk]
  | funcChild hblk hmem i₀ before atFork after ih =>
    have hcl :
        (fun j ↦ (if hlt : j < i₀ then (before j hlt).toColor c
          else if heq : j = i₀ then heq ▸ atFork.toColor
          else after j (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq))).classify) =
        unsplitTuple (Sum.inr ⟨i₀, before, atFork, fun j hgt ↦ (after j hgt).classify⟩) := by
      funext j
      dsimp only [unsplitTuple]
      by_cases hlt : j < i₀
      · simp [hlt, classify_blackToColor]
      · by_cases heq : j = i₀
        · subst heq
          simp [ih]
        · simp [hlt, heq]
    have hsp := splitTuple_unsplitTuple
      (Sum.inr ⟨i₀, before, atFork, fun j hgt ↦ (after j hgt).classify⟩)
    rw [← hcl] at hsp
    simp only [ForkedMatchPath.toColor, ColorMatchPath.classify, hblk, hmem, ↓reduceDIte, hsp,
      Sum.inr.injEq, ForkedMatchPath.funcChild.injEq, heq_eq_eq, true_and]
    funext j hgt
    exact sumToColor_classify (after j hgt)

/-- Fundamental bijection for forked colored e-matching (`main.tex:668-678`):
all color-`c` matching paths partition bijectively into pure black matching paths and uniquely
forked colored matching paths. In particular, every black match is valid in color `c`, no black
match is repeated during forked matching, every forked path is unique, and all color-`c` matches
are found. -/
def colorMatchPathEquivBlackSumForked [∀ r, DecidableEq (L.Functions r)]
    (G : OptColoredEGraph L C n) (c : C) (e : Fin n) (p : L.Term V) (σ : V → Fin n) :
    ColorMatchPath G c e p σ ≃ BlackMatchPath G e p σ ⊕ ForkedMatchPath G c e p σ where
  toFun := ColorMatchPath.classify
  invFun := sumToColor
  left_inv := sumToColor_classify
  right_inv x := by
    cases x with
    | inl b => exact classify_blackToColor b
    | inr f => exact classify_forkedToColor f

/-- `ColorMatchPath` is nonempty iff `EGraph.Matches` holds in `G.colorEGraph c`. -/
theorem nonempty_colorMatchPath_iff_matches [∀ r, DecidableEq (L.Functions r)]
    (G : OptColoredEGraph L C n) (c : C) (e : Fin n) (p : L.Term V) (σ : V → Fin n) :
    Nonempty (ColorMatchPath G c e p σ) ↔ (G.colorEGraph c).Matches e p σ := by
  constructor
  · rintro ⟨π⟩
    induction π with
    | var hrel => exact EGraph.Matches.var hrel
    | func hrel hmem _ ih => exact EGraph.Matches.func hrel hmem ih
  · intro hm
    induction hm with
    | var hrel => exact ⟨.var hrel⟩
    | func hrel hmem _ ih =>
      exact ⟨.func hrel hmem fun i ↦ Classical.choice (ih i)⟩

/-- `BlackMatchPath` is nonempty iff `EGraph.Matches` holds in `G.blackEGraph`. -/
theorem nonempty_blackMatchPath_iff_matches
    (G : OptColoredEGraph L C n) (e : Fin n) (p : L.Term V) (σ : V → Fin n) :
    Nonempty (BlackMatchPath G e p σ) ↔ G.blackEGraph.Matches e p σ := by
  constructor
  · rintro ⟨π⟩
    induction π with
    | var hrel => exact EGraph.Matches.var hrel
    | func hrel hmem _ ih => exact EGraph.Matches.func hrel hmem ih
  · intro hm
    induction hm with
    | var hrel => exact ⟨.var hrel⟩
    | func hrel hmem _ ih =>
      exact ⟨.func hrel hmem fun i ↦ Classical.choice (ih i)⟩

/-- Completeness of forked colored e-matching for match substitutions (`main.tex:670-677`):
a substitution `σ` matches pattern `p` at e-class `e` in color `c` iff it matches in the black
layer or via a forked colored matching path. -/
theorem colorMatches_iff_black_or_forked [∀ r, DecidableEq (L.Functions r)]
    (G : OptColoredEGraph L C n) (c : C) (e : Fin n) (p : L.Term V) (σ : V → Fin n) :
    (G.colorEGraph c).Matches e p σ ↔
      G.blackEGraph.Matches e p σ ∨ Nonempty (ForkedMatchPath G c e p σ) := by
  rw [← nonempty_colorMatchPath_iff_matches, ← nonempty_blackMatchPath_iff_matches]
  constructor
  · rintro ⟨π⟩
    cases (colorMatchPathEquivBlackSumForked G c e p σ) π with
    | inl b => exact Or.inl ⟨b⟩
    | inr f => exact Or.inr ⟨f⟩
  · intro h
    rcases h with hb | hf
    · exact ⟨hb.some.toColor c⟩
    · exact ⟨hf.some.toColor⟩

end ForkedEMatching

/-! ### Relative E-Node Overhead and Case-Split Clone Scaling (`main.tex:189, 385, 859-860`) -/

section OverheadMetrics

/-- Relative e-node overhead per assumption (`main.tex:859-860`):
`(|total e-nodes| - |base e-nodes|) / |assumptions|`. -/
def relativeENodeOverhead (totalNodes baseNodes numAssumptions : ℚ) : ℚ :=
  (totalNodes - baseNodes) / numAssumptions

/-- Exact analytical overhead saving of colored e-graphs over separate clones (`main.tex:470,
859-860`): if `k > 0` assumptions each add `deltas c` new e-nodes on top of `B` base e-nodes,
separate clones require `(k + 1) * B + ∑ c, deltas c` total e-nodes whereas a colored e-graph
shares the `B` base e-nodes (`B + ∑ c, deltas c`), saving exactly `B` e-nodes per assumption. -/
theorem clone_vs_colored_overhead_saving {k : ℕ} (hk : 0 < k) (B : ℚ) (deltas : Fin k → ℚ) :
    relativeENodeOverhead ((k + 1 : ℚ) * B + ∑ c : Fin k, deltas c) B k -
      relativeENodeOverhead (B + ∑ c : Fin k, deltas c) B k = B := by
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  simp only [relativeENodeOverhead]
  field_simp [hk0]
  ring

/-- Exponential duplication factor under nested binary case splits (`main.tex:189, 384-385`):
`k` independent binary case splits produce `2 ^ k` separate clones (`k = 2 ↦ 4`, `k = 4 ↦ 16`). -/
theorem nested_binary_splits_clone_count (k : ℕ) :
    Fintype.card (Fin k → Bool) = 2 ^ k := by
  simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

end OverheadMetrics

end Papers.arxiv_2305_19203

