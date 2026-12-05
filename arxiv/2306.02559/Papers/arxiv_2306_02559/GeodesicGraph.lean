module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuma Tateiri, "Efficient Exact
   Enumeration of Single-Source Geodesics on a Non-Convex Polyhedron", arXiv:2306.02559,
   https://arxiv.org/abs/2306.02559, DOI: https://doi.org/10.1142/S0218195923500048. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.WithBot
public import Papers.arxiv_2306_02559.AngleReduction
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Fintype.List
import Mathlib.Tactic.Linarith

/-!
# Reduced-GIT Geodesic Query (Algorithm 9) and Single-Pair Geodesic Graph (Def. 6.2 & Alg. 10)

This module formalizes Sections 6.3 and 6.4 of Kazuma Tateiri,
*Efficient Exact Enumeration of Single-Source Geodesics on a Non-Convex Polyhedron*
(`arXiv:2306.02559`):

- **Definition 6.2 (`main.tex:697–703`)**: the single-pair geodesic graph `𝒢_{st}^R` as a
  directed multigraph with distinct source and sink vertices (Remarks 6.3–6.4).
- **Algorithm 9 (`GeodesicEnumQuery` for the reduced GIT, `main.tex:648–685`)**: backward
  depth-first enumeration with length-lower-bound pruning `d + l + J.Depth < R`.
- **Algorithm 10 (`ConstructGeodesicGraph`, `main.tex:750–796`)**: modified backward
  Dijkstra algorithm on the reversed angle-compatible primitive-geodesic line graph, using the
  minimum-depth invariant of the reduced GIT (`AngleReduction.reducedRanges_min_depth`).

## Main definitions

* `GraphNode`: vertices of `𝒢_{st}^R` (`source`, `sink`, or hyperbolic vertices `hyp v`),
  treating `source` and `sink` as distinct from all polyhedron vertices (Remark 6.3).
* `PrimitiveArc`, `PrimitiveNetwork`: finite directed multigraph of primitive geodesics with
  positive lengths and incoming/outgoing angles at hyperbolic vertices (Remark 6.4).
* `PrimitiveNetwork.CanFollow`, `IsValidChain`, `IsSourceToSink`, `boundedGeodesics`:
  angle-compatible chains of primitive geodesics and the bounded query set `G_{st}^R`.
* `PrimitiveNetwork.geodesicGraphEdges`, `geodesicGraphVertices`: exact specification of
  Definition 6.2 (`𝒢_{st}^R`).
* `PrimitiveNetwork.minPrefixDepth`, `minSuffixDist`: attained minimum prefix and suffix
  geodesic lengths (over `Nodup` chains) on the angle-compatible line graph.
* `PrimitiveNetwork.reducedEnumDFS`, `reducedEnumQuery`: Algorithm 9 backward DFS query.
* `PrimitiveNetwork.DijkstraInv`, `relaxArc`, `dijkstraStep`, `runConstructGeodesicGraph`:
  Algorithm 10 backward Dijkstra invariant and executable construction.

## Main results

* `PrimitiveNetwork.nodup_shortcut`: every valid primitive chain can be shortened to a
  duplicate-free valid chain with identical first/last arcs and no greater length.
* `PrimitiveNetwork.mem_geodesicGraphEdges_iff`: **Factoring Theorem (`main.tex:734`)** —
  an arc `a` belongs to `𝒢_{st}^R` iff `minPrefixDepth a + len a + minSuffixDist a < R`.
* `PrimitiveNetwork.reducedEnumQuery_exact`: **Exactness of Algorithm 9** — given exact
  reduced-GIT prefix depths and sufficient fuel, `reducedEnumQuery` outputs precisely `G_{st}^R`.
* `PrimitiveNetwork.DijkstraInv.init`, `DijkstraInv.step`,
  `runConstructGeodesicGraph_eq_geodesicGraphEdges`: **Exactness of Algorithm 10** —
  `ConstructGeodesicGraph` outputs precisely the edge set of Definition 6.2's `𝒢_{st}^R`.
-/

public section

namespace Papers.arxiv_2306_02559

/-- Vertices of the single-pair geodesic graph `𝒢_{st}^R` (Definition 6.2, Remark 6.3):
`source` and `sink` are distinct from every hyperbolic vertex `hyp v` of `𝒫`. -/
inductive GraphNode (H : Type)
  | source
  | sink
  | hyp (v : H)
  deriving DecidableEq

/-- A directed primitive geodesic arc between two nodes of the geodesic network
(Section 6.4, Remarks 6.3–6.4). -/
structure PrimitiveArc (H : Type) where
  /-- Starting node (`source` or a hyperbolic vertex). -/
  startNode : GraphNode H
  /-- Ending node (`sink` or a hyperbolic vertex). -/
  endNode : GraphNode H
  /-- No primitive geodesic starts at `sink`. -/
  start_ne_sink : startNode ≠ GraphNode.sink
  /-- No primitive geodesic ends at `source`. -/
  end_ne_source : endNode ≠ GraphNode.source
  /-- Euclidean length of this primitive geodesic. -/
  length : ℝ
  /-- Every primitive geodesic between distinct nodes or looping at a hyperbolic vertex has
  strictly positive length. -/
  length_pos : 0 < length
  /-- Outgoing angle at `startNode` (used when `startNode = .hyp v`). -/
  outAngle : ℝ
  /-- Incoming angle at `endNode` (used when `endNode = .hyp v`). -/
  inAngle : ℝ

/-- A finite network of primitive geodesics among `{source, sink}` and the hyperbolic vertices
`H` (with multi-edges explicitly allowed by the distinct `Arc` index type, Remark 6.4). -/
structure PrimitiveNetwork where
  /-- Hyperbolic vertices of the polyhedron. -/
  H : Type
  /-- Finiteness of hyperbolic vertices. -/
  [fintypeH : Fintype H]
  /-- Decidable equality on hyperbolic vertices. -/
  [decEqH : DecidableEq H]
  /-- Total angle `τ(v)` around each hyperbolic vertex `v`. -/
  totalAngle : H → ℝ
  /-- Every vertex in `H` is hyperbolic (`τ(v) > 2π`). -/
  hyperbolic : ∀ v : H, 2 * Real.pi < totalAngle v
  /-- Index type of directed primitive geodesic arcs (allowing multi-edges). -/
  Arc : Type
  /-- Finiteness of primitive arcs. -/
  [fintypeArc : Fintype Arc]
  /-- Decidable equality on primitive arcs. -/
  [decEqArc : DecidableEq Arc]
  /-- Geometric data of each primitive geodesic arc. -/
  arc : Arc → PrimitiveArc H

namespace PrimitiveNetwork

instance instFintypeH (N : PrimitiveNetwork) : Fintype N.H := N.fintypeH
instance instDecEqH (N : PrimitiveNetwork) : DecidableEq N.H := N.decEqH
instance instFintypeArc (N : PrimitiveNetwork) : Fintype N.Arc := N.fintypeArc
instance instDecEqArc (N : PrimitiveNetwork) : DecidableEq N.Arc := N.decEqArc

variable (N : PrimitiveNetwork)

/-- Two primitive geodesic arcs `a, b` can be concatenated as consecutive pieces of a valid
geodesic iff `a` ends at a hyperbolic vertex `v`, `b` starts at `v`, and their incoming and
outgoing angles at `v` are connectable (Definition 2.3(2), Section 6.3). -/
def CanFollow (a b : N.Arc) : Prop :=
  ∃ v : N.H,
    (N.arc a).endNode = GraphNode.hyp v ∧
    (N.arc b).startNode = GraphNode.hyp v ∧
    Connectable (N.totalAngle v) (N.arc a).inAngle (N.arc b).outAngle

theorem canFollow_iff (a b : N.Arc) :
    N.CanFollow a b ↔
      ∃ v : N.H,
        (N.arc a).endNode = GraphNode.hyp v ∧
        (N.arc b).startNode = GraphNode.hyp v ∧
        Connectable (N.totalAngle v) (N.arc a).inAngle (N.arc b).outAngle :=
  Iff.rfl

/-- A list of primitive arcs is a valid angle-compatible geodesic chain iff every consecutive
pair satisfies `CanFollow`. -/
def IsValidChain : List N.Arc → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => N.CanFollow a b ∧ IsValidChain (b :: rest)

theorem isValidChain_singleton (a : N.Arc) : N.IsValidChain [a] := trivial

theorem isValidChain_cons_cons (a b : N.Arc) (rest : List N.Arc) :
    N.IsValidChain (a :: b :: rest) ↔ N.CanFollow a b ∧ N.IsValidChain (b :: rest) :=
  Iff.rfl

/-- Total length of a chain of primitive geodesic arcs. -/
def chainLength (p : List N.Arc) : ℝ :=
  (p.map (fun a => (N.arc a).length)).sum

/-- Length of the empty chain. -/
@[simp] theorem chainLength_nil : N.chainLength [] = 0 := by
  simp [chainLength]

/-- Total length of a chain is always nonnegative. -/
theorem chainLength_nonneg (p : List N.Arc) : 0 ≤ N.chainLength p := by
  unfold chainLength
  exact List.sum_nonneg (by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨a, _, rfl⟩ := hx
    exact (N.arc a).length_pos.le)

/-- Additivity of `chainLength` under list concatenation. -/
@[simp] theorem chainLength_append (p q : List N.Arc) :
    N.chainLength (p ++ q) = N.chainLength p + N.chainLength q := by
  unfold chainLength
  rw [List.map_append, List.sum_append]

/-- Length of a single-arc chain. -/
theorem chainLength_singleton (a : N.Arc) :
    N.chainLength [a] = (N.arc a).length := by
  simp [chainLength]

/-- Length of a cons chain. -/
@[simp] theorem chainLength_cons (a : N.Arc) (p : List N.Arc) :
    N.chainLength (a :: p) = (N.arc a).length + N.chainLength p := by
  simp [chainLength]

/-- A valid chain splits cleanly across concatenation. -/
theorem isValidChain_append_iff {p q : List N.Arc} :
    N.IsValidChain (p ++ q) ↔
      N.IsValidChain p ∧ N.IsValidChain q ∧
        ∀ (hp : p ≠ []) (hq : q ≠ []), N.CanFollow (p.getLast hp) (q.head hq) := by
  induction p with
  | nil => simp [IsValidChain]
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases q with
      | nil => simp [IsValidChain]
      | cons b q' => simp [IsValidChain, and_comm]
    | cons a₂ rest' =>
      have hstep : N.IsValidChain (a :: a₂ :: rest' ++ q) ↔
          N.CanFollow a a₂ ∧ N.IsValidChain (a₂ :: rest' ++ q) := Iff.rfl
      rw [hstep, ih]
      simp only [IsValidChain]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨⟨h1, h2⟩, h3, fun _ hq => ?_⟩
        simpa [List.getLast_cons] using h4 (List.cons_ne_nil a₂ rest') hq
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        refine ⟨h1, h2, h3, fun _ hq => ?_⟩
        simpa [List.getLast_cons] using h4 (List.cons_ne_nil a (a₂ :: rest')) hq

/-- A nonempty valid chain from `source` to `sink`. -/
def IsSourceToSink (p : List N.Arc) : Prop :=
  ∃ hp : p ≠ [],
    (N.arc (p.head hp)).startNode = GraphNode.source ∧
    (N.arc (p.getLast hp)).endNode = GraphNode.sink ∧
    N.IsValidChain p

theorem isSourceToSink_iff (p : List N.Arc) :
    N.IsSourceToSink p ↔
      ∃ hp : p ≠ [],
        (N.arc (p.head hp)).startNode = GraphNode.source ∧
        (N.arc (p.getLast hp)).endNode = GraphNode.sink ∧
        N.IsValidChain p :=
  Iff.rfl

/-- The target query set `G_{st}^R` of all valid source-to-sink geodesics of length `< R`. -/
def boundedGeodesics (R : ℝ) : Set (List N.Arc) :=
  { p | N.IsSourceToSink p ∧ N.chainLength p < R }

theorem mem_boundedGeodesics_iff (R : ℝ) (p : List N.Arc) :
    p ∈ N.boundedGeodesics R ↔ N.IsSourceToSink p ∧ N.chainLength p < R :=
  Iff.rfl

/-- **Definition 6.2 (`main.tex:697–703`, edge set of `𝒢_{st}^R`)**:
The set of directed primitive geodesics contained in at least one geodesic in `G_{st}^R`. -/
noncomputable def geodesicGraphEdges (R : ℝ) : Finset N.Arc := by
  classical
  exact Finset.univ.filter (fun a => ∃ p ∈ N.boundedGeodesics R, a ∈ p)

theorem mem_geodesicGraphEdges_iff_exists (R : ℝ) (a : N.Arc) :
    a ∈ N.geodesicGraphEdges R ↔ ∃ p ∈ N.boundedGeodesics R, a ∈ p := by
  classical
  unfold geodesicGraphEdges
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Definition 6.2 (`main.tex:697–703`, vertex set of `𝒢_{st}^R`)**:
`source`, `sink`, and all hyperbolic vertices traversed by at least one geodesic in `G_{st}^R`. -/
noncomputable def geodesicGraphVertices (R : ℝ) : Finset (GraphNode N.H) := by
  classical
  exact ({GraphNode.source, GraphNode.sink} : Finset (GraphNode N.H)) ∪
    ((Finset.univ : Finset N.H).filter (fun v =>
      ∃ a ∈ N.geodesicGraphEdges R,
        (N.arc a).startNode = GraphNode.hyp v ∨ (N.arc a).endNode = GraphNode.hyp v)).image
      GraphNode.hyp

/-! ### Cycle-Removal Shortcut Lemma & Attained Prefix/Suffix Minima -/

/-- **Cycle-Removal Shortcut Lemma**: any nonempty valid chain `p` can be shortened to a
duplicate-free (`Nodup`) valid sub-chain `q` having the same first arc, same last arc,
only arcs drawn from `p`, and length `≤ chainLength p`. -/
theorem nodup_shortcut (p : List N.Arc) (hp : p ≠ []) (hval : N.IsValidChain p) :
    ∃ q : List N.Arc, ∃ hq : q ≠ [],
      q.Nodup ∧
      q.head hq = p.head hp ∧
      q.getLast hq = p.getLast hp ∧
      N.IsValidChain q ∧
      (∀ a ∈ q, a ∈ p) ∧
      N.chainLength q ≤ N.chainLength p := by
  classical
  induction hn : p.length using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    cases p with
    | nil => exact absurd rfl hp
    | cons a rest =>
      cases rest with
      | nil =>
        exact ⟨[a], List.cons_ne_nil _ _, List.nodup_singleton a, rfl, rfl, trivial,
          fun _ h => h, le_rfl⟩
      | cons b rest' =>
        by_cases hmem : a ∈ b :: rest'
        · obtain ⟨l₁, l₂, heq⟩ := List.append_of_mem hmem
          have hval_suf : N.IsValidChain (a :: l₂) := by
            have h1 : N.IsValidChain (b :: rest') := hval.2
            rw [heq] at h1
            exact (N.isValidChain_append_iff.mp h1).2.1
          have hlen_lt : (a :: l₂).length < n := by
            rw [← hn]
            have hlen_eq := congrArg List.length heq
            simp only [List.length_cons, List.length_append] at hlen_eq ⊢
            omega
          obtain ⟨q, hq, hnod, hhead, hlast, hqval, hqsub, hqlen⟩ :=
            ih (a :: l₂).length hlen_lt (a :: l₂) (List.cons_ne_nil _ _) hval_suf rfl
          refine ⟨q, hq, hnod, ?_, ?_, hqval, ?_, ?_⟩
          · simpa using hhead
          · rw [hlast, List.getLast_cons (List.cons_ne_nil b rest')]
            have hgl : (b :: rest').getLast (List.cons_ne_nil b rest') =
                (l₁ ++ a :: l₂).getLast
                  (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil a l₂)) := by
              simp only [heq]
            rw [hgl, List.getLast_append_of_ne_nil]
          · intro x hx
            have hx' := hqsub x hx
            simp only [List.mem_cons] at hx'
            rcases hx' with rfl | hx₂
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (by
                rw [heq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx₂))
          · have hle_suf : N.chainLength (a :: l₂) ≤ N.chainLength (a :: b :: rest') := by
              rw [chainLength_cons, chainLength_cons, heq,
                chainLength_append, chainLength_cons]
              linarith [N.chainLength_nonneg l₁, (N.arc a).length_pos]
            exact hqlen.trans hle_suf
        · have hlen_lt : (b :: rest').length < n := by rw [← hn]; simp
          obtain ⟨q', hq', hnod', hhead', hlast', hqval', hqsub', hqlen'⟩ :=
            ih (b :: rest').length hlen_lt (b :: rest') (List.cons_ne_nil _ _) hval.2 rfl
          have ha_notMem : a ∉ q' := fun ha => hmem (hqsub' a ha)
          refine ⟨a :: q', List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨ha_notMem, hnod'⟩,
            rfl, ?_, ?_, ?_, ?_⟩
          · rw [List.getLast_cons hq', hlast', List.getLast_cons (List.cons_ne_nil b rest')]
          · cases q' with
            | nil => exact absurd rfl hq'
            | cons c q'' =>
              simp only [List.head_cons] at hhead'
              subst hhead'
              exact ⟨hval.1, hqval'⟩
          · intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx'
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (hqsub' x hx')
          · rw [chainLength_cons, chainLength_cons]
            linarith

/-- A valid prefix chain `p` preceding arc `a`: either `a` starts at `source` with `p = []`,
or `p` is a nonempty valid chain starting at `source` whose last arc can be followed by `a`. -/
def ValidPrefix (a : N.Arc) (p : List N.Arc) : Prop :=
  ((N.arc a).startNode = GraphNode.source ∧ p = []) ∨
    ∃ hp : p ≠ [],
      (N.arc (p.head hp)).startNode = GraphNode.source ∧
      N.IsValidChain p ∧
      N.CanFollow (p.getLast hp) a

/-- A valid suffix chain `q` following arc `a`: either `a` ends at `sink` with `q = []`,
or `q` is a nonempty valid chain ending at `sink` whose first arc can follow `a`. -/
def ValidSuffix (a : N.Arc) (q : List N.Arc) : Prop :=
  ((N.arc a).endNode = GraphNode.sink ∧ q = []) ∨
    ∃ hq : q ≠ [],
      (N.arc (q.getLast hq)).endNode = GraphNode.sink ∧
      N.IsValidChain q ∧
      N.CanFollow a (q.head hq)

/-- Concatenating a valid prefix `p`, arc `a`, and a valid suffix `q` yields a valid
source-to-sink geodesic containing `a` of length `chainLength p + len a + chainLength q`. -/
theorem isSourceToSink_of_prefix_suffix {a : N.Arc} {p q : List N.Arc}
    (hp : N.ValidPrefix a p) (hq : N.ValidSuffix a q) :
    N.IsSourceToSink (p ++ a :: q) := by
  have hne : p ++ a :: q ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  refine ⟨hne, ?_, ?_, ?_⟩
  · rcases hp with ⟨hsrc, rfl⟩ | ⟨hpne, hsrc, _, _⟩
    · simpa using hsrc
    · rw [List.head_append_of_ne_nil hpne]; exact hsrc
  · rcases hq with ⟨hsnk, rfl⟩ | ⟨hqne, hsnk, _, _⟩
    · simp [hsnk]
    · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hqne]
      exact hsnk
  · rw [isValidChain_append_iff]
    refine ⟨?_, ?_, ?_⟩
    · rcases hp with ⟨_, rfl⟩ | ⟨_, _, hvp, _⟩
      · trivial
      · exact hvp
    · rcases hq with ⟨_, rfl⟩ | ⟨hqne, _, hvq, hcf⟩
      · trivial
      · cases q with
        | nil => exact absurd rfl hqne
        | cons b q' => exact ⟨hcf, hvq⟩
    · intro hpne _
      rcases hp with ⟨_, rfl⟩ | ⟨_, _, _, hcf⟩
      · exact absurd rfl hpne
      · simpa using hcf

/-- Splitting a source-to-sink chain around any member arc `a` yields a valid prefix and a
valid suffix whose lengths plus `(N.arc a).length` sum to `N.chainLength p`. -/
theorem split_sourceToSink {p : List N.Arc} (hp : N.IsSourceToSink p) {a : N.Arc} (ha : a ∈ p) :
    ∃ pref suff : List N.Arc,
      p = pref ++ a :: suff ∧
      N.ValidPrefix a pref ∧
      N.ValidSuffix a suff ∧
      N.chainLength p = N.chainLength pref + (N.arc a).length + N.chainLength suff := by
  obtain ⟨pref, suff, rfl⟩ := List.append_of_mem ha
  obtain ⟨hne, hsrc, hsnk, hval⟩ := hp
  obtain ⟨hvp, hvaq, hcfp⟩ := N.isValidChain_append_iff.mp hval
  refine ⟨pref, suff, rfl, ?_, ?_, by simp; ring⟩
  · cases pref with
    | nil =>
      left; exact ⟨by simpa using hsrc, rfl⟩
    | cons x xs =>
      right
      refine ⟨List.cons_ne_nil _ _, ?_, hvp, ?_⟩
      · simpa using hsrc
      · simpa using hcfp (List.cons_ne_nil x xs) (List.cons_ne_nil a suff)
  · cases suff with
    | nil =>
      left; exact ⟨by simpa using hsnk, rfl⟩
    | cons y ys =>
      right
      refine ⟨List.cons_ne_nil _ _, ?_, hvaq.2, hvaq.1⟩
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast_cons (List.cons_ne_nil _ _)] at hsnk
      exact hsnk

/-- Finite universe of all duplicate-free chains of arcs in `N` (lists of length
`≤ Fintype.card N.Arc`, built as `{ l : List N.Arc // l.Nodup }`). -/
private noncomputable def allNodupChains : Finset (List N.Arc) := by
  classical
  exact (Finset.univ : Finset { l : List N.Arc // l.Nodup }).image Subtype.val

private theorem mem_allNodupChains_iff {l : List N.Arc} :
    l ∈ N.allNodupChains ↔ l.Nodup := by
  classical
  simp [allNodupChains]

/-- Exact minimum prefix length for arc `a` (`J.Depth` in the reduced GIT), computed over the
finite set of duplicate-free valid prefixes (`⊤` if no valid prefix exists). -/
noncomputable def minPrefixDepth (a : N.Arc) : WithTop ℝ := by
  classical
  exact ((N.allNodupChains.filter (fun p => N.ValidPrefix a p)).image
    (fun p => (N.chainLength p : WithTop ℝ))).inf id

/-- Exact minimum suffix length after arc `a`, computed over the finite set of duplicate-free
valid suffixes (`⊤` if no valid suffix exists). -/
noncomputable def minSuffixDist (a : N.Arc) : WithTop ℝ := by
  classical
  exact ((N.allNodupChains.filter (fun q => N.ValidSuffix a q)).image
    (fun q => (N.chainLength q : WithTop ℝ))).inf id

/-- Every valid prefix `p` of arc `a` has length at least `N.minPrefixDepth a`. -/
theorem minPrefixDepth_le {a : N.Arc} {p : List N.Arc} (hp : N.ValidPrefix a p) :
    N.minPrefixDepth a ≤ (N.chainLength p : WithTop ℝ) := by
  classical
  rcases hp with ⟨hsrc, rfl⟩ | ⟨hpne, hsrc, hval, hcf⟩
  · have hmem : ([] : List N.Arc) ∈ N.allNodupChains.filter (fun l => N.ValidPrefix a l) := by
      rw [Finset.mem_filter, mem_allNodupChains_iff]
      exact ⟨List.nodup_nil, Or.inl ⟨hsrc, rfl⟩⟩
    exact Finset.inf_le (f := id) (Finset.mem_image_of_mem _ hmem)
  · obtain ⟨q, hq, hnod, hhead, hlast, hqval, _, hqlen⟩ := N.nodup_shortcut p hpne hval
    have hqpref : N.ValidPrefix a q :=
      Or.inr ⟨hq, by rw [hhead]; exact hsrc, hqval, by rw [hlast]; exact hcf⟩
    have hmem : q ∈ N.allNodupChains.filter (fun l => N.ValidPrefix a l) := by
      rw [Finset.mem_filter, mem_allNodupChains_iff]
      exact ⟨hnod, hqpref⟩
    have hinf : N.minPrefixDepth a ≤ (N.chainLength q : WithTop ℝ) :=
      Finset.inf_le (f := id) (Finset.mem_image_of_mem _ hmem)
    exact hinf.trans (WithTop.coe_le_coe.mpr hqlen)

/-- Every valid suffix `q` of arc `a` has length at least `N.minSuffixDist a`. -/
theorem minSuffixDist_le {a : N.Arc} {q : List N.Arc} (hq : N.ValidSuffix a q) :
    N.minSuffixDist a ≤ (N.chainLength q : WithTop ℝ) := by
  classical
  rcases hq with ⟨hsnk, rfl⟩ | ⟨hqne, hsnk, hval, hcf⟩
  · have hmem : ([] : List N.Arc) ∈ N.allNodupChains.filter (fun l => N.ValidSuffix a l) := by
      rw [Finset.mem_filter, mem_allNodupChains_iff]
      exact ⟨List.nodup_nil, Or.inl ⟨hsnk, rfl⟩⟩
    exact Finset.inf_le (f := id) (Finset.mem_image_of_mem _ hmem)
  · obtain ⟨q', hq', hnod, hhead, hlast, hqval, _, hqlen⟩ := N.nodup_shortcut q hqne hval
    have hqsuf : N.ValidSuffix a q' :=
      Or.inr ⟨hq', by rw [hlast]; exact hsnk, hqval, by rw [hhead]; exact hcf⟩
    have hmem : q' ∈ N.allNodupChains.filter (fun l => N.ValidSuffix a l) := by
      rw [Finset.mem_filter, mem_allNodupChains_iff]
      exact ⟨hnod, hqsuf⟩
    have hinf : N.minSuffixDist a ≤ (N.chainLength q' : WithTop ℝ) :=
      Finset.inf_le (f := id) (Finset.mem_image_of_mem _ hmem)
    exact hinf.trans (WithTop.coe_le_coe.mpr hqlen)

/-- Whenever `N.minPrefixDepth a ≠ ⊤`, it is attained by a concrete `ValidPrefix a p`. -/
theorem exists_attaining_prefix {a : N.Arc} (hfin : N.minPrefixDepth a ≠ ⊤) :
    ∃ p : List N.Arc, N.ValidPrefix a p ∧ (N.chainLength p : WithTop ℝ) = N.minPrefixDepth a := by
  classical
  set S := (N.allNodupChains.filter (fun p => N.ValidPrefix a p)).image
    (fun p => (N.chainLength p : WithTop ℝ))
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hfin
    unfold minPrefixDepth
    change S.inf id = ⊤
    rw [hemp]; rfl
  obtain ⟨m, hmS, hmin⟩ := Finset.exists_mem_eq_inf S hne id
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hmS
  exact ⟨p, (Finset.mem_filter.mp hp).2, hmin.symm⟩

/-- Whenever `N.minSuffixDist a ≠ ⊤`, it is attained by a concrete `ValidSuffix a q`. -/
theorem exists_attaining_suffix {a : N.Arc} (hfin : N.minSuffixDist a ≠ ⊤) :
    ∃ q : List N.Arc, N.ValidSuffix a q ∧ (N.chainLength q : WithTop ℝ) = N.minSuffixDist a := by
  classical
  set S := (N.allNodupChains.filter (fun q => N.ValidSuffix a q)).image
    (fun q => (N.chainLength q : WithTop ℝ))
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hfin
    unfold minSuffixDist
    change S.inf id = ⊤
    rw [hemp]; rfl
  obtain ⟨m, hmS, hmin⟩ := Finset.exists_mem_eq_inf S hne id
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hmS
  exact ⟨q, (Finset.mem_filter.mp hq).2, hmin.symm⟩

/-- **Factoring Theorem (Section 6.4, `main.tex:734`, Figure 15)**:
A primitive geodesic arc `a` belongs to the single-pair geodesic graph `𝒢_{st}^R` iff the
minimum length of a source-to-sink geodesic containing `a` — namely
`minPrefixDepth a + len a + minSuffixDist a` — is strictly less than `R`. -/
theorem mem_geodesicGraphEdges_iff (R : ℝ) (a : N.Arc) :
    a ∈ N.geodesicGraphEdges R ↔
      N.minPrefixDepth a + ((N.arc a).length : WithTop ℝ) +
        N.minSuffixDist a < (R : WithTop ℝ) := by
  classical
  have hmem_iff : a ∈ N.geodesicGraphEdges R ↔
      ∃ p, (N.IsSourceToSink p ∧ N.chainLength p < R) ∧ a ∈ p := by
    unfold geodesicGraphEdges boundedGeodesics
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  rw [hmem_iff]
  constructor
  · rintro ⟨p, ⟨hsts, hlen⟩, ha⟩
    obtain ⟨pref, suff, _, hpref, hsuff, hsum⟩ := N.split_sourceToSink hsts ha
    have h1 := N.minPrefixDepth_le hpref
    have h2 := N.minSuffixDist_le hsuff
    calc
      N.minPrefixDepth a + ((N.arc a).length : WithTop ℝ) + N.minSuffixDist a
          ≤ (N.chainLength pref : WithTop ℝ) + ((N.arc a).length : WithTop ℝ) +
              (N.chainLength suff : WithTop ℝ) := add_le_add (add_le_add h1 le_rfl) h2
      _ = (N.chainLength p : WithTop ℝ) := by
            rw [hsum]; norm_cast
      _ < (R : WithTop ℝ) := WithTop.coe_lt_coe.mpr hlen
  · intro hlt
    have hpref_ne : N.minPrefixDepth a ≠ ⊤ := by
      intro htop
      rw [htop, WithTop.top_add, WithTop.top_add] at hlt
      exact not_top_lt hlt
    have hsuff_ne : N.minSuffixDist a ≠ ⊤ := by
      intro htop
      rw [htop, WithTop.add_top] at hlt
      exact not_top_lt hlt
    obtain ⟨pref, hpref, hpref_eq⟩ := N.exists_attaining_prefix hpref_ne
    obtain ⟨suff, hsuff, hsuff_eq⟩ := N.exists_attaining_suffix hsuff_ne
    refine ⟨pref ++ a :: suff, ⟨N.isSourceToSink_of_prefix_suffix hpref hsuff, ?_⟩,
      List.mem_append_right _ (List.mem_cons_self ..)⟩
    have hsum : (N.chainLength (pref ++ a :: suff) : WithTop ℝ) < (R : WithTop ℝ) := by
      rw [chainLength_append, chainLength_cons]
      have hcast : ((N.chainLength pref + ((N.arc a).length + N.chainLength suff) : ℝ) :
          WithTop ℝ) =
          (N.chainLength pref : WithTop ℝ) + ((N.arc a).length : WithTop ℝ) +
            (N.chainLength suff : WithTop ℝ) := by
        rw [← add_assoc]; norm_cast
      rw [hcast, hpref_eq, hsuff_eq]
      exact hlt
    exact WithTop.coe_lt_coe.mp hsum

/-! ### Algorithm 9: Backward DFS Enumeration for the Reduced GIT (`main.tex:648–685`) -/

/-- Recursive backward depth-first search (Algorithm 9 `GeodesicEnumQueryRec`,
`main.tex:662–684`) starting from suffix `g` ending at `sink` with current arc `a` and suffix
length `d` (including `len a`), pruning any predecessor `b` violating
`d + len b + depth b < R`. -/
noncomputable def reducedEnumDFS (R : ℝ) (depth : N.Arc → WithTop ℝ) :
    ℕ → N.Arc → List N.Arc → ℝ → List (List N.Arc)
  | 0, _, _, _ => []
  | fuel + 1, a, g, d =>
      let _ := Classical.decEq (GraphNode N.H)
      let _ := Classical.propDecidable
      if (N.arc a).startNode = GraphNode.source then
        if d < R then [a :: g] else []
      else
        (Finset.univ.toList.filter (fun b =>
          N.CanFollow b a ∧
          (d : WithTop ℝ) + ((N.arc b).length : WithTop ℝ) + depth b < (R : WithTop ℝ))).flatMap
            (fun b => reducedEnumDFS R depth fuel b (a :: g) (d + (N.arc b).length))

/-- Top-level reduced-GIT enumeration query (Algorithm 9 `GeodesicEnumQuery`,
`main.tex:651–659`): initializes from all terminal arcs `a` ending at `sink` with
`len a + depth a < R`. -/
noncomputable def reducedEnumQuery (R : ℝ) (depth : N.Arc → WithTop ℝ) (fuel : ℕ) :
    List (List N.Arc) := by
  classical
  exact (Finset.univ.toList.filter (fun a =>
    (N.arc a).endNode = GraphNode.sink ∧
    ((N.arc a).length : WithTop ℝ) + depth a < (R : WithTop ℝ))).flatMap
      (fun a => N.reducedEnumDFS R depth fuel a [] (N.arc a).length)

/-- Helper: exact characterization of paths returned by `reducedEnumDFS`. -/
private theorem mem_reducedEnumDFS_iff (R : ℝ) (fuel : ℕ) (a : N.Arc) (g : List N.Arc) (d : ℝ)
    (p : List N.Arc) :
    p ∈ N.reducedEnumDFS R N.minPrefixDepth fuel a g d ↔
      ∃ pref : List N.Arc,
        p = pref ++ a :: g ∧
        N.ValidPrefix a pref ∧
        pref.length < fuel ∧
        d + N.chainLength pref < R := by
  classical
  induction fuel generalizing a g d p with
  | zero =>
    simp [reducedEnumDFS]
  | succ k ih =>
    unfold reducedEnumDFS
    split_ifs with hsrc hlt
    · simp only [List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨[], rfl, Or.inl ⟨hsrc, rfl⟩, Nat.zero_lt_succ k, by simp [chainLength, hlt]⟩
      · rintro ⟨pref, rfl, hpref, _, _⟩
        rcases hpref with ⟨_, rfl⟩ | ⟨hpne, _, _, hcf⟩
        · rfl
        · obtain ⟨v, _, hstart, _⟩ := hcf
          rw [hsrc] at hstart
          cases hstart
    · simp only [List.not_mem_nil, false_iff]
      rintro ⟨pref, _, hpref, _, hlen⟩
      rcases hpref with ⟨_, rfl⟩ | ⟨_, _, _, hcf⟩
      · simp only [chainLength, List.map_nil, List.sum_nil, add_zero] at hlen
        exact hlt hlen
      · obtain ⟨v, _, hstart, _⟩ := hcf
        rw [hsrc] at hstart
        cases hstart
    · simp only [List.mem_flatMap, List.mem_filter, Finset.mem_toList, Finset.mem_univ,
        true_and, decide_eq_true_eq]
      constructor
      · rintro ⟨b, ⟨hcf, _⟩, hmem⟩
        rw [ih] at hmem
        obtain ⟨pref', rfl, hpref', hlen_pref', hcost⟩ := hmem
        refine ⟨pref' ++ [b], by simp [List.append_assoc], ?_, ?_, ?_⟩
        · right
          refine ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_, ?_, ?_⟩
          · rcases hpref' with ⟨hbsrc, rfl⟩ | ⟨hpne', hhead', _, _⟩
            · simpa using hbsrc
            · rw [List.head_append_of_ne_nil hpne']; exact hhead'
          · rw [isValidChain_append_iff]
            refine ⟨?_, trivial, ?_⟩
            · rcases hpref' with ⟨_, rfl⟩ | ⟨_, _, hvp', _⟩
              · trivial
              · exact hvp'
            · intro hpne' _
              rcases hpref' with ⟨_, rfl⟩ | ⟨_, _, _, hcfb⟩
              · exact absurd rfl hpne'
              · simpa using hcfb
          · simpa using hcf
        · simp only [List.length_append, List.length_singleton]
          omega
        · simp only [chainLength_append, chainLength_singleton]
          linarith
      · rintro ⟨pref, rfl, hpref, hlen_pref, hcost⟩
        rcases hpref with ⟨ha_src, rfl⟩ | ⟨hpne, hhead, hvp, hcf⟩
        · exact absurd ha_src hsrc
        · have hcat : pref = pref.dropLast ++ [pref.getLast hpne] :=
            (List.dropLast_append_getLast hpne).symm
          set pref' := pref.dropLast
          set b := pref.getLast hpne
          have hhead' : (N.arc ((pref' ++ [b]).head
              (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)))).startNode =
              GraphNode.source := by
            simpa only [← hcat] using hhead
          rw [hcat] at hvp hlen_pref hcost ⊢
          have hcf_ba : N.CanFollow b a := hcf
          have hpref' : N.ValidPrefix b pref' := by
            obtain ⟨hvp', _, hcfb⟩ := N.isValidChain_append_iff.mp hvp
            cases hpf : pref' with
            | nil =>
              left
              simp only [hpf, List.nil_append, List.head_cons] at hhead'
              exact ⟨hhead', rfl⟩
            | cons x xs =>
              right
              refine ⟨List.cons_ne_nil _ _, ?_, by rwa [hpf] at hvp', ?_⟩
              · simp only [hpf, List.cons_append, List.head_cons] at hhead'; exact hhead'
              · have := hcfb (by rw [hpf]; exact List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
                simpa [hpf] using this
          have hprune : (d : WithTop ℝ) + ((N.arc b).length : WithTop ℝ) +
              N.minPrefixDepth b < (R : WithTop ℝ) := by
            have hle := N.minPrefixDepth_le hpref'
            calc
              (d : WithTop ℝ) + ((N.arc b).length : WithTop ℝ) + N.minPrefixDepth b
                  ≤ (d : WithTop ℝ) + ((N.arc b).length : WithTop ℝ) +
                      (N.chainLength pref' : WithTop ℝ) := add_le_add le_rfl hle
              _ = ((d + (N.arc b).length + N.chainLength pref' : ℝ) : WithTop ℝ) := by norm_cast
              _ < (R : WithTop ℝ) := by
                    apply WithTop.coe_lt_coe.mpr
                    simp only [chainLength_append, chainLength_singleton] at hcost
                    linarith
          refine ⟨b, ⟨hcf_ba, hprune⟩, ?_⟩
          rw [ih]
          refine ⟨pref', by simp [List.append_assoc], hpref', ?_, ?_⟩
          · simp only [List.length_append, List.length_singleton] at hlen_pref
            omega
          · simp only [chainLength_append, chainLength_singleton] at hcost
            linarith

/-- Minimum positive length among all arcs in `N` (when `N.Arc` is nonempty), guaranteeing
a finite upper bound on the number of arcs in any geodesic of length `< R`. -/
theorem exists_arcCount_bound (R : ℝ) :
    ∃ fuel : ℕ, ∀ p : List N.Arc, N.chainLength p < R → p.length ≤ fuel := by
  classical
  by_cases hemp : (Finset.univ : Finset N.Arc).Nonempty
  · let imgs : Finset ℝ := (Finset.univ : Finset N.Arc).image (fun a : N.Arc => (N.arc a).length)
    let Lmin := imgs.min' (hemp.image _)
    have hLmin_pos : 0 < Lmin := by
      have hmem := Finset.min'_mem imgs (hemp.image _)
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hmem
      change 0 < imgs.min' (hemp.image _)
      rw [← ha]; exact (N.arc a).length_pos
    have hLmin_le : ∀ a : N.Arc, Lmin ≤ (N.arc a).length := fun a =>
      Finset.min'_le imgs _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
    have hchain_lb : ∀ p : List N.Arc, (p.length : ℝ) * Lmin ≤ N.chainLength p := by
      intro p
      induction p with
      | nil => simp [chainLength]
      | cons a rest ih =>
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one, chainLength_cons]
        nlinarith [hLmin_le a]
    obtain ⟨fuel, hfuel⟩ := exists_nat_gt (R / Lmin)
    refine ⟨fuel, fun p hp => ?_⟩
    have h1 : (p.length : ℝ) * Lmin < R := lt_of_le_of_lt (hchain_lb p) hp
    have h2 : (p.length : ℝ) < R / Lmin := (lt_div_iff₀ hLmin_pos).mpr h1
    have h3 : (p.length : ℝ) < (fuel : ℝ) := lt_trans h2 hfuel
    exact Nat.le_of_lt (by exact_mod_cast h3)
  · refine ⟨0, fun p _ => ?_⟩
    cases p with
    | nil => exact le_rfl
    | cons a _ => exact absurd ⟨a, Finset.mem_univ a⟩ hemp

/-- **Exactness of Algorithm 9 (`GeodesicEnumQuery` for the Reduced GIT, `main.tex:648–685`)**:
For any length upper bound `R` and any fuel upper-bounding the arc count of geodesics of length
`< R` (which always exists by `exists_arcCount_bound`), `reducedEnumQuery` using the exact
reduced-GIT depths `minPrefixDepth` outputs precisely `G_{st}^R` (`boundedGeodesics R`). -/
theorem reducedEnumQuery_exact (R : ℝ) {fuel : ℕ}
    (hfuel : ∀ p : List N.Arc, N.chainLength p < R → p.length ≤ fuel) (p : List N.Arc) :
    p ∈ N.reducedEnumQuery R N.minPrefixDepth fuel ↔ p ∈ N.boundedGeodesics R := by
  classical
  unfold reducedEnumQuery boundedGeodesics
  simp only [List.mem_flatMap, List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and,
    decide_eq_true_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ⟨hsnk, _⟩, hmem⟩
    rw [mem_reducedEnumDFS_iff] at hmem
    obtain ⟨pref, rfl, hpref, _, hcost⟩ := hmem
    refine ⟨N.isSourceToSink_of_prefix_suffix hpref (Or.inl ⟨hsnk, rfl⟩), ?_⟩
    simp only [chainLength_append, chainLength_singleton]
    linarith
  · rintro ⟨hsts, hlen⟩
    obtain ⟨hpne, hsrc, hsnk, hval⟩ := hsts
    have hcat : p = p.dropLast ++ [p.getLast hpne] :=
      (List.dropLast_append_getLast hpne).symm
    set pref := p.dropLast
    set a := p.getLast hpne
    have hplen := hfuel p hlen
    have hsrc' : (N.arc ((pref ++ [a]).head
        (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)))).startNode =
        GraphNode.source := by
      simpa only [← hcat] using hsrc
    rw [hcat] at hval hlen hplen ⊢
    have ha_snk : (N.arc a).endNode = GraphNode.sink := hsnk
    have hpref : N.ValidPrefix a pref := by
      obtain ⟨hvp, _, hcf⟩ := N.isValidChain_append_iff.mp hval
      cases hpf : pref with
      | nil =>
        left
        simp only [hpf, List.nil_append, List.head_cons] at hsrc'
        exact ⟨hsrc', rfl⟩
      | cons x xs =>
        right
        refine ⟨List.cons_ne_nil _ _, ?_, by rwa [hpf] at hvp, ?_⟩
        · simp only [hpf, List.cons_append, List.head_cons] at hsrc'; exact hsrc'
        · have := hcf (by rw [hpf]; exact List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
          simpa [hpf] using this
    have hinit : ((N.arc a).length : WithTop ℝ) + N.minPrefixDepth a < (R : WithTop ℝ) := by
      have hle := N.minPrefixDepth_le hpref
      calc
        ((N.arc a).length : WithTop ℝ) + N.minPrefixDepth a
            ≤ ((N.arc a).length : WithTop ℝ) + (N.chainLength pref : WithTop ℝ) :=
              add_le_add le_rfl hle
        _ = (((N.arc a).length + N.chainLength pref : ℝ) : WithTop ℝ) := by norm_cast
        _ < (R : WithTop ℝ) := by
              apply WithTop.coe_lt_coe.mpr
              simp only [chainLength_append, chainLength_singleton] at hlen
              linarith
    refine ⟨a, ⟨ha_snk, hinit⟩, ?_⟩
    rw [mem_reducedEnumDFS_iff]
    simp only [List.length_append, List.length_singleton] at hplen
    refine ⟨pref, rfl, hpref, by omega, ?_⟩
    simp only [chainLength_append, chainLength_singleton] at hlen
    linarith

/-! ### Algorithm 10: Modified Backward Dijkstra for `𝒢_{st}^R` (`main.tex:750–796`) -/

/-- Exact shortest distance from `startNode a` to `sink` along valid geodesics beginning with
arc `a` (`len a + minSuffixDist a`, corresponding to the priority `d` in Algorithm 10). -/
noncomputable def arcToSinkDist (a : N.Arc) : WithTop ℝ :=
  ((N.arc a).length : WithTop ℝ) + N.minSuffixDist a

/-- Relaxation of arc `b`'s distance estimate upon popping arc `a` with distance `D a`
(Algorithm 10, lines 784–789). -/
noncomputable def relaxArc (D : N.Arc → WithTop ℝ) (a b : N.Arc) : WithTop ℝ := by
  classical
  exact if N.CanFollow b a then min (D b) (D a + ((N.arc b).length : WithTop ℝ)) else D b

/-- Initial distance map for Algorithm 10 (lines 757–760): arcs ending at `sink` start at
priority `(N.arc a).length`, all other arcs start at `⊤`. -/
noncomputable def initDist : N.Arc → WithTop ℝ := by
  classical
  exact fun a => if (N.arc a).endNode = GraphNode.sink then ((N.arc a).length : WithTop ℝ) else ⊤

/-- **Dijkstra Invariant for Algorithm 10 (`ConstructGeodesicGraph`)**, adapted to the reversed
angle-compatible primitive-geodesic line graph with `WithTop ℝ` weights (generalizing the
invariant pattern of `Cslib.Algorithms.Dijkstra.Instance.Inv`):
- `dist_ge`: every `D a` is an upper bound on `arcToSinkDist a`;
- `eq_of_visited`: every visited arc `a ∈ vis` has exact distance `D a = arcToSinkDist a`;
- `visited_lt_R`: every visited arc `a ∈ vis` satisfies `D a + minPrefixDepth a < R` (hence
  belongs to `𝒢_{st}^R`);
- `sink_init`: every terminal arc ending at `sink` has `D a ≤ len a`;
- `relaxed`: every arc `b` preceding a visited arc `a ∈ vis` satisfies
  `D b ≤ D a + len b`. -/
structure DijkstraInv (R : ℝ) (vis : Finset N.Arc) (D : N.Arc → WithTop ℝ) : Prop where
  /-- Distance estimates never underestimate the true shortest arc-to-sink distance. -/
  dist_ge : ∀ a : N.Arc, N.arcToSinkDist a ≤ D a
  /-- Visited arcs have finalized exact shortest distances to `sink`. -/
  eq_of_visited : ∀ a ∈ vis, D a = N.arcToSinkDist a
  /-- Every visited arc passes the `< R` upper-bound filter. -/
  visited_lt_R : ∀ a ∈ vis, D a + N.minPrefixDepth a < (R : WithTop ℝ)
  /-- Every terminal arc ending at `sink` is initialized with at most its own length. -/
  sink_init : ∀ a : N.Arc, (N.arc a).endNode = GraphNode.sink → D a ≤ ((N.arc a).length : WithTop ℝ)
  /-- Every backward edge from a visited arc has been relaxed. -/
  relaxed : ∀ a ∈ vis, ∀ b : N.Arc, N.CanFollow b a →
    D b ≤ D a + ((N.arc b).length : WithTop ℝ)

/-- Triangle inequality along an angle-compatible arc transition `CanFollow b a`. -/
theorem arcToSinkDist_le_of_canFollow {b a : N.Arc} (hcf : N.CanFollow b a) :
    N.arcToSinkDist b ≤ N.arcToSinkDist a + ((N.arc b).length : WithTop ℝ) := by
  by_cases ha : N.minSuffixDist a = ⊤
  · simp [arcToSinkDist, ha]
  · obtain ⟨q, hq, hq_eq⟩ := N.exists_attaining_suffix ha
    have hq_b : N.ValidSuffix b (a :: q) := by
      right
      refine ⟨List.cons_ne_nil _ _, ?_, ?_, hcf⟩
      · rcases hq with ⟨hsnk, rfl⟩ | ⟨hqne, hsnk, _, _⟩
        · simpa using hsnk
        · rw [List.getLast_cons hqne]; exact hsnk
      · rcases hq with ⟨_, rfl⟩ | ⟨hqne, _, hvq, hcfa⟩
        · trivial
        · cases q with
          | nil => exact absurd rfl hqne
          | cons c q' => exact ⟨hcfa, hvq⟩
    have hle := N.minSuffixDist_le hq_b
    unfold arcToSinkDist
    have hstep : ((N.arc b).length : WithTop ℝ) + N.minSuffixDist b ≤
        ((N.arc b).length : WithTop ℝ) + (N.chainLength (a :: q) : WithTop ℝ) :=
      add_le_add le_rfl hle
    have hcast : ((N.arc b).length : WithTop ℝ) + (N.chainLength (a :: q) : WithTop ℝ) =
        ((N.arc a).length : WithTop ℝ) + (N.chainLength q : WithTop ℝ) +
          ((N.arc b).length : WithTop ℝ) := by
      rw [chainLength_cons]
      have : (N.arc b).length + ((N.arc a).length + N.chainLength q) =
          (N.arc a).length + N.chainLength q + (N.arc b).length := by ring
      norm_cast
    rw [hcast, hq_eq] at hstep
    exact hstep

/-- The initial state `(∅, initDist)` satisfies `DijkstraInv R`. -/
theorem DijkstraInv.init (R : ℝ) : N.DijkstraInv R ∅ N.initDist := by
  classical
  refine ⟨?_, by simp, by simp, ?_, by simp⟩
  · intro a
    unfold initDist
    split_ifs with hsnk
    · have h0 : N.minSuffixDist a ≤ (0 : WithTop ℝ) := by
        simpa [chainLength] using N.minSuffixDist_le (a := a) (q := []) (Or.inl ⟨hsnk, rfl⟩)
      unfold arcToSinkDist
      calc
        ((N.arc a).length : WithTop ℝ) + N.minSuffixDist a
            ≤ ((N.arc a).length : WithTop ℝ) + (0 : WithTop ℝ) := add_le_add le_rfl h0
        _ = ((N.arc a).length : WithTop ℝ) := add_zero _
    · exact le_top
  · intro a hsnk
    unfold initDist
    simp [hsnk]

section DijkstraInvLemmas

variable {N}

/-- Key shortest-path settling lemma for Algorithm 10: under `DijkstraInv R vis D`, if
`u ∉ vis` satisfies `D u + minPrefixDepth u < R` and minimizes `D` among all eligible
unvisited arcs (`{ v ∉ vis | D v + minPrefixDepth v < R }`), then `D u = N.arcToSinkDist u`.
This justifies Algorithm 10's priority-queue pruning (`main.tex:786`). -/
theorem DijkstraInv.eq_arcToSinkDist_of_min {R : ℝ} {vis : Finset N.Arc} {D : N.Arc → WithTop ℝ}
    (hinv : N.DijkstraInv R vis D) {u : N.Arc} (hu : u ∉ vis)
    (hbound : D u + N.minPrefixDepth u < (R : WithTop ℝ))
    (hmin : ∀ v ∉ vis, D v + N.minPrefixDepth v < (R : WithTop ℝ) → D u ≤ D v) :
    D u = N.arcToSinkDist u := by
  classical
  apply le_antisymm _ (hinv.dist_ge u)
  have hfin : D u ≠ ⊤ := by
    intro htop; rw [htop, WithTop.top_add] at hbound; exact not_top_lt hbound
  have hpr_ne : N.minPrefixDepth u ≠ ⊤ := by
    intro htop; rw [htop, WithTop.add_top] at hbound; exact not_top_lt hbound
  have hsu_ne : N.minSuffixDist u ≠ ⊤ := by
    intro htop
    have hge := hinv.dist_ge u
    simp only [arcToSinkDist, htop, WithTop.add_top, top_le_iff] at hge
    exact hfin hge
  obtain ⟨pref, hpref, hpref_eq⟩ := N.exists_attaining_prefix hpr_ne
  obtain ⟨q, hq, hq_eq⟩ := N.exists_attaining_suffix hsu_ne
  -- Along `u :: q`, let `i₀` be the LAST index whose arc is unvisited (exists since `u ∉ vis`).
  let sufChain : List N.Arc := u :: q
  have hsnk_uq : (N.arc (sufChain.getLast (List.cons_ne_nil u q))).endNode = GraphNode.sink := by
    rcases hq with ⟨hsnk, rfl⟩ | ⟨hqne, hsnk, _, _⟩
    · simpa [sufChain] using hsnk
    · simp only [sufChain, List.getLast_cons hqne]; exact hsnk
  have hval_uq : N.IsValidChain sufChain := by
    rcases hq with ⟨_, rfl⟩ | ⟨hqne, _, hvq, hcf⟩
    · trivial
    · cases q with
      | nil => exact absurd rfl hqne
      | cons y q' => exact ⟨hcf, hvq⟩
  let S_idx : Finset (Fin sufChain.length) :=
    Finset.univ.filter (fun i => sufChain.get i ∉ vis)
  have h0_mem : (⟨0, Nat.zero_lt_succ _⟩ : Fin sufChain.length) ∈ S_idx :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
  have hSne : S_idx.Nonempty := ⟨⟨0, Nat.zero_lt_succ _⟩, h0_mem⟩
  let i₀ := S_idx.max' hSne
  let w := sufChain.get i₀
  have hw_not : w ∉ vis := (Finset.mem_filter.mp (Finset.max'_mem S_idx hSne)).2
  have hsplit : sufChain = sufChain.take i₀.val ++ w :: sufChain.drop (i₀.val + 1) := by
    simp [w, List.take_append_drop]
  -- Bound `D w ≤ len w + chainLength (sufChain.drop (i₀ + 1))`
  have hval_split : N.IsValidChain (sufChain.take i₀.val ++ w :: sufChain.drop (i₀.val + 1)) :=
    hsplit ▸ hval_uq
  obtain ⟨hvp_w, hvw_drop, hcf_w⟩ := N.isValidChain_append_iff.mp hval_split
  have hDw_le : D w ≤ ((N.arc w).length : WithTop ℝ) +
      (N.chainLength (sufChain.drop (i₀.val + 1)) : WithTop ℝ) := by
    have hlast_split : sufChain.getLast (List.cons_ne_nil u q) =
        (w :: sufChain.drop (i₀.val + 1)).getLast (List.cons_ne_nil _ _) := by
      have h1 : sufChain.getLast (List.cons_ne_nil u q) =
          (sufChain.take i₀.val ++ w :: sufChain.drop (i₀.val + 1)).getLast
            (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) := by
        congr 1
      exact h1.trans (List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _))
    cases hdp : sufChain.drop (i₀.val + 1) with
    | nil =>
      have hw_snk : (N.arc w).endNode = GraphNode.sink := by
        simp only [hdp, List.getLast_singleton] at hlast_split
        rw [← hlast_split]; exact hsnk_uq
      simpa [chainLength] using hinv.sink_init w hw_snk
    | cons y ys =>
      have hi1 : i₀.val + 1 < sufChain.length := by
        have hlen_dp : (sufChain.drop (i₀.val + 1)).length > 0 := by rw [hdp]; simp
        rw [List.length_drop] at hlen_dp; omega
      have hy_eq : sufChain.get ⟨i₀.val + 1, hi1⟩ = y := by
        have h0 : (sufChain.drop (i₀.val + 1))[0]'(by rw [hdp]; simp) = y := by simp [hdp]
        simpa [List.getElem_drop] using h0
      have hy_vis : y ∈ vis := by
        by_contra hynot
        have hmem_idx : ⟨i₀.val + 1, hi1⟩ ∈ S_idx :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hy_eq]⟩
        have hle_max := Finset.le_max' S_idx ⟨i₀.val + 1, hi1⟩ hmem_idx
        change i₀.val + 1 ≤ i₀.val at hle_max
        omega
      rw [hdp] at hvw_drop
      have hrel := hinv.relaxed y hy_vis w hvw_drop.1
      rw [hinv.eq_of_visited y hy_vis] at hrel
      have hlast_y : (N.arc ((y :: ys).getLast (List.cons_ne_nil y ys))).endNode =
          GraphNode.sink := by
        simp only [hdp, List.getLast_cons (List.cons_ne_nil y ys)] at hlast_split
        rw [← hlast_split]; exact hsnk_uq
      have hysuf : N.ValidSuffix y ys := by
        cases ys with
        | nil => left; exact ⟨by simpa using hlast_y, rfl⟩
        | cons z zs =>
          right
          refine ⟨List.cons_ne_nil _ _, by simpa using hlast_y, hvw_drop.2.2, hvw_drop.2.1⟩
      have hy_le := N.minSuffixDist_le hysuf
      have h1 : N.arcToSinkDist y + ((N.arc w).length : WithTop ℝ) ≤
          ((N.arc y).length : WithTop ℝ) + (N.chainLength ys : WithTop ℝ) +
            ((N.arc w).length : WithTop ℝ) := by
        unfold arcToSinkDist
        exact add_le_add (add_le_add le_rfl hy_le) le_rfl
      have hcast : ((N.arc y).length : WithTop ℝ) + (N.chainLength ys : WithTop ℝ) +
          ((N.arc w).length : WithTop ℝ) =
          ((N.arc w).length : WithTop ℝ) + (N.chainLength (y :: ys) : WithTop ℝ) := by
        rw [chainLength_cons]
        have : (N.arc y).length + N.chainLength ys + (N.arc w).length =
            (N.arc w).length + ((N.arc y).length + N.chainLength ys) := by ring
        norm_cast
      exact hrel.trans (h1.trans (le_of_eq hcast))
  -- Show `pref ++ sufChain.take i₀.val` is a valid prefix of `w`, hence `w` is eligible!
  have hsts_full : N.IsSourceToSink (pref ++ sufChain) :=
    N.isSourceToSink_of_prefix_suffix hpref hq
  have hfull_eq : pref ++ sufChain =
      (pref ++ sufChain.take i₀.val) ++ w :: sufChain.drop (i₀.val + 1) := by
    rw [List.append_assoc, ← hsplit]
  have hpref_w : N.ValidPrefix w (pref ++ sufChain.take i₀.val) := by
    obtain ⟨hne_full, hsrc_full, _, hval_full⟩ := hsts_full
    have hsrc_split : (N.arc (((pref ++ sufChain.take i₀.val) ++
        w :: sufChain.drop (i₀.val + 1)).head
        (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)))).startNode =
        GraphNode.source := by
      simpa only [← hfull_eq] using hsrc_full
    rw [hfull_eq] at hval_full
    obtain ⟨hv_pw, _, hcf_pw⟩ := N.isValidChain_append_iff.mp hval_full
    cases hpw : pref ++ sufChain.take i₀.val with
    | nil =>
      left
      simp only [hpw, List.nil_append, List.head_cons] at hsrc_split
      exact ⟨hsrc_split, rfl⟩
    | cons x xs =>
      right
      refine ⟨List.cons_ne_nil _ _, ?_, by rwa [hpw] at hv_pw, ?_⟩
      · simp only [hpw, List.cons_append, List.head_cons] at hsrc_split; exact hsrc_split
      · have := hcf_pw (by rw [hpw]; exact List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
        simpa [hpw] using this
  have hsum_suf : N.chainLength sufChain =
      N.chainLength (sufChain.take i₀.val) + (N.arc w).length +
        N.chainLength (sufChain.drop (i₀.val + 1)) := by
    conv_lhs => rw [hsplit]
    rw [chainLength_append, chainLength_cons]; ring
  have hw_elig : D w + N.minPrefixDepth w < (R : WithTop ℝ) := by
    have hpw_le := N.minPrefixDepth_le hpref_w
    calc
      D w + N.minPrefixDepth w
          ≤ (((N.arc w).length : WithTop ℝ) +
              (N.chainLength (sufChain.drop (i₀.val + 1)) : WithTop ℝ)) +
              (N.chainLength (pref ++ sufChain.take i₀.val) : WithTop ℝ) :=
            add_le_add hDw_le hpw_le
      _ = (N.chainLength sufChain : WithTop ℝ) + (N.chainLength pref : WithTop ℝ) := by
            rw [chainLength_append, hsum_suf]
            have : ((N.arc w).length + N.chainLength (sufChain.drop (i₀.val + 1))) +
                (N.chainLength pref + N.chainLength (sufChain.take i₀.val)) =
                (N.chainLength (sufChain.take i₀.val) + (N.arc w).length +
                  N.chainLength (sufChain.drop (i₀.val + 1))) + N.chainLength pref := by ring
            norm_cast
      _ = N.arcToSinkDist u + N.minPrefixDepth u := by
            unfold arcToSinkDist
            rw [← hpref_eq, ← hq_eq]
            dsimp only [sufChain]
            rw [chainLength_cons]
            norm_cast
      _ ≤ D u + N.minPrefixDepth u := add_le_add (hinv.dist_ge u) le_rfl
      _ < (R : WithTop ℝ) := hbound
  have hDu_le_Dw : D u ≤ D w := hmin w hw_not hw_elig
  have hDw_le_suf : D w ≤ N.arcToSinkDist u := by
    calc
      D w ≤ ((N.arc w).length : WithTop ℝ) +
              (N.chainLength (sufChain.drop (i₀.val + 1)) : WithTop ℝ) := hDw_le
      _ ≤ (N.chainLength sufChain : WithTop ℝ) := by
            apply WithTop.coe_le_coe.mpr
            rw [hsum_suf]
            linarith [N.chainLength_nonneg (sufChain.take i₀.val)]
      _ = N.arcToSinkDist u := by
            unfold arcToSinkDist
            rw [← hq_eq]
            dsimp only [sufChain]
            rw [chainLength_cons]
            norm_cast
  exact hDu_le_Dw.trans hDw_le_suf

/-- **Step Preservation of Algorithm 10**: popping the minimum-distance eligible unvisited
arc `u` (`D u + minPrefixDepth u < R`), marking `u` visited, and relaxing incoming arcs
preserves `DijkstraInv R`. -/
theorem DijkstraInv.step {R : ℝ} {vis : Finset N.Arc} {D : N.Arc → WithTop ℝ}
    (hinv : N.DijkstraInv R vis D) {u : N.Arc} (hu : u ∉ vis)
    (hbound : D u + N.minPrefixDepth u < (R : WithTop ℝ))
    (hmin : ∀ v ∉ vis, D v + N.minPrefixDepth v < (R : WithTop ℝ) → D u ≤ D v) :
    N.DijkstraInv R (insert u vis) (N.relaxArc D u) := by
  classical
  have hu_eq : D u = N.arcToSinkDist u := hinv.eq_arcToSinkDist_of_min hu hbound hmin
  have hrel_le : ∀ b, N.relaxArc D u b ≤ D b := by
    intro b; unfold relaxArc
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b
    unfold relaxArc
    split_ifs with hcf
    · refine le_min (hinv.dist_ge b) ?_
      rw [hu_eq]
      exact N.arcToSinkDist_le_of_canFollow hcf
    · exact hinv.dist_ge b
  · intro a ha
    rw [Finset.mem_insert] at ha
    apply le_antisymm _ (by
      unfold relaxArc
      split_ifs with hcf
      · refine le_min (hinv.dist_ge a) ?_
        rw [hu_eq]; exact N.arcToSinkDist_le_of_canFollow hcf
      · exact hinv.dist_ge a)
    rcases ha with rfl | ha_vis
    · exact (hrel_le a).trans (le_of_eq hu_eq)
    · exact (hrel_le a).trans (le_of_eq (hinv.eq_of_visited a ha_vis))
  · intro a ha
    rw [Finset.mem_insert] at ha
    rcases ha with rfl | ha_vis
    · exact lt_of_le_of_lt (add_le_add (hrel_le a) le_rfl) hbound
    · exact lt_of_le_of_lt (add_le_add (hrel_le a) le_rfl) (hinv.visited_lt_R a ha_vis)
  · intro a hsnk
    exact (hrel_le a).trans (hinv.sink_init a hsnk)
  · intro a ha b hcf
    rw [Finset.mem_insert] at ha
    rcases ha with ha_eq | ha_vis
    · subst ha_eq
      have h1 : N.relaxArc D a b ≤ D a + ((N.arc b).length : WithTop ℝ) := by
        unfold relaxArc; simp [hcf]
      have hu_unch : N.relaxArc D a a = D a := by
        apply le_antisymm (hrel_le a)
        rw [hu_eq]
        unfold relaxArc
        split_ifs with hself
        · refine le_min (hinv.dist_ge a) ?_
          rw [hu_eq]; exact N.arcToSinkDist_le_of_canFollow hself
        · exact hinv.dist_ge a
      rw [hu_unch]
      exact h1
    · have ha_unch : N.relaxArc D u a = D a := by
        apply le_antisymm (hrel_le a)
        rw [hinv.eq_of_visited a ha_vis]
        unfold relaxArc
        split_ifs with hself
        · refine le_min (hinv.dist_ge a) ?_
          rw [hu_eq]; exact N.arcToSinkDist_le_of_canFollow hself
        · exact hinv.dist_ge a
      rw [ha_unch]
      exact (hrel_le b).trans (hinv.relaxed a ha_vis b hcf)

/-- **Termination Exactness of Algorithm 10 (`ConstructGeodesicGraph`, `main.tex:734, 750–796`)**:
When `DijkstraInv R vis D` holds and no unvisited arc satisfies `D a + minPrefixDepth a < R`,
the visited set `vis` (output edge set `𝒢`) equals **precisely** Definition 6.2's
`N.geodesicGraphEdges R`! -/
theorem DijkstraInv.eq_geodesicGraphEdges {R : ℝ} {vis : Finset N.Arc} {D : N.Arc → WithTop ℝ}
    (hinv : N.DijkstraInv R vis D)
    (hdone : ∀ a ∉ vis, ¬ (D a + N.minPrefixDepth a < (R : WithTop ℝ))) :
    vis = N.geodesicGraphEdges R := by
  classical
  ext a
  rw [N.mem_geodesicGraphEdges_iff]
  constructor
  · intro ha
    have hlt := hinv.visited_lt_R a ha
    rw [hinv.eq_of_visited a ha] at hlt
    unfold arcToSinkDist at hlt
    have hcomm : N.minPrefixDepth a + ((N.arc a).length : WithTop ℝ) + N.minSuffixDist a =
        ((N.arc a).length : WithTop ℝ) + N.minSuffixDist a + N.minPrefixDepth a := by
      ac_rfl
    rw [hcomm]
    exact hlt
  · intro hlt
    by_contra hnot
    have hsu_ne : N.minSuffixDist a ≠ ⊤ := by
      intro htop; rw [htop, WithTop.add_top] at hlt; exact not_top_lt hlt
    obtain ⟨q, hq, hq_eq⟩ := N.exists_attaining_suffix hsu_ne
    have hpr_ne : N.minPrefixDepth a ≠ ⊤ := by
      intro htop; rw [htop, WithTop.top_add, WithTop.top_add] at hlt; exact not_top_lt hlt
    obtain ⟨pref, hpref, hpref_eq⟩ := N.exists_attaining_prefix hpr_ne
    let full : List N.Arc := pref ++ a :: q
    have hsts : N.IsSourceToSink full := N.isSourceToSink_of_prefix_suffix hpref hq
    have hfull_len : N.chainLength full < R := by
      have hcast : (N.chainLength full : WithTop ℝ) < (R : WithTop ℝ) := by
        dsimp only [full]
        rw [chainLength_append, chainLength_cons]
        have heq : ((N.chainLength pref + ((N.arc a).length + N.chainLength q) : ℝ) :
            WithTop ℝ) =
            (N.chainLength pref : WithTop ℝ) + ((N.arc a).length : WithTop ℝ) +
              (N.chainLength q : WithTop ℝ) := by rw [← add_assoc]; norm_cast
        rw [heq, hpref_eq, hq_eq]
        exact hlt
      exact WithTop.coe_lt_coe.mp hcast
    have hex_unvis : ∃ i : Fin full.length, full.get i ∉ vis := by
      have ha_mem : a ∈ full := List.mem_append_right _ (List.mem_cons_self ..)
      obtain ⟨i, hi, ha_eq⟩ := List.getElem_of_mem ha_mem
      exact ⟨⟨i, hi⟩, by simpa [ha_eq] using hnot⟩
    let S_idx : Finset (Fin full.length) := Finset.univ.filter (fun i => full.get i ∉ vis)
    have hSne : S_idx.Nonempty := by
      obtain ⟨i, hi⟩ := hex_unvis
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let i₀ := S_idx.max' hSne
    have hi₀_mem : full.get i₀ ∉ vis := (Finset.mem_filter.mp (Finset.max'_mem S_idx hSne)).2
    let w := full.get i₀
    have hsplit : full = full.take i₀.val ++ w :: full.drop (i₀.val + 1) := by
      simp [w, List.take_append_drop]
    obtain ⟨hne_full, hsrc_full, hsnk_full, hval_full⟩ := hsts
    have hsrc_split : (N.arc ((full.take i₀.val ++ w :: full.drop (i₀.val + 1)).head
        (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)))).startNode =
        GraphNode.source := by
      simpa only [← hsplit] using hsrc_full
    have hsnk_split : (N.arc ((w :: full.drop (i₀.val + 1)).getLast
        (List.cons_ne_nil _ _))).endNode = GraphNode.sink := by
      have hgl : full.getLast hne_full =
          (w :: full.drop (i₀.val + 1)).getLast (List.cons_ne_nil _ _) := by
        have h1 : full.getLast hne_full =
            (full.take i₀.val ++ w :: full.drop (i₀.val + 1)).getLast
              (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) := by
          congr 1
        exact h1.trans (List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _))
      rw [← hgl]; exact hsnk_full
    rw [hsplit] at hval_full
    obtain ⟨hvp_w, hvw_drop, hcf_w⟩ := N.isValidChain_append_iff.mp hval_full
    have hpref_w : N.ValidPrefix w (full.take i₀.val) := by
      cases htk : full.take i₀.val with
      | nil =>
        left
        simp only [htk, List.nil_append, List.head_cons] at hsrc_split
        exact ⟨hsrc_split, rfl⟩
      | cons x xs =>
        right
        refine ⟨List.cons_ne_nil _ _, ?_, by rwa [htk] at hvp_w, ?_⟩
        · simp only [htk, List.cons_append, List.head_cons] at hsrc_split; exact hsrc_split
        · have := hcf_w (by rw [htk]; exact List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
          simpa [htk] using this
    have hDw_le : D w ≤ ((N.arc w).length : WithTop ℝ) +
        (N.chainLength (full.drop (i₀.val + 1)) : WithTop ℝ) := by
      cases hdp : full.drop (i₀.val + 1) with
      | nil =>
        simp only [hdp, List.getLast_singleton] at hsnk_split
        simpa [chainLength] using hinv.sink_init w hsnk_split
      | cons y ys =>
        have hi1 : i₀.val + 1 < full.length := by
          have hlen_dp : (full.drop (i₀.val + 1)).length > 0 := by rw [hdp]; simp
          rw [List.length_drop] at hlen_dp
          omega
        have hy_eq : full.get ⟨i₀.val + 1, hi1⟩ = y := by
          have h0 : (full.drop (i₀.val + 1))[0]'(by rw [hdp]; simp) = y := by simp [hdp]
          simpa [List.getElem_drop] using h0
        have hy_vis : y ∈ vis := by
          by_contra hynot
          have hmem_idx : ⟨i₀.val + 1, hi1⟩ ∈ S_idx :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hy_eq]⟩
          have hle_max := Finset.le_max' S_idx ⟨i₀.val + 1, hi1⟩ hmem_idx
          change i₀.val + 1 ≤ i₀.val at hle_max
          omega
        rw [hdp] at hvw_drop
        simp only [hdp, List.getLast_cons (List.cons_ne_nil y ys)] at hsnk_split
        have hrel := hinv.relaxed y hy_vis w hvw_drop.1
        rw [hinv.eq_of_visited y hy_vis] at hrel
        have hysuf : N.ValidSuffix y ys := by
          cases ys with
          | nil => left; exact ⟨by simpa using hsnk_split, rfl⟩
          | cons z zs =>
            right
            refine ⟨List.cons_ne_nil _ _, ?_, hvw_drop.2.2, hvw_drop.2.1⟩
            simpa using hsnk_split
        have hy_le := N.minSuffixDist_le hysuf
        have h1 : N.arcToSinkDist y + ((N.arc w).length : WithTop ℝ) ≤
            ((N.arc y).length : WithTop ℝ) + (N.chainLength ys : WithTop ℝ) +
              ((N.arc w).length : WithTop ℝ) := by
          unfold arcToSinkDist
          exact add_le_add (add_le_add le_rfl hy_le) le_rfl
        have hcast : ((N.arc y).length : WithTop ℝ) + (N.chainLength ys : WithTop ℝ) +
            ((N.arc w).length : WithTop ℝ) =
            ((N.arc w).length : WithTop ℝ) + (N.chainLength (y :: ys) : WithTop ℝ) := by
          rw [chainLength_cons]
          have : (N.arc y).length + N.chainLength ys + (N.arc w).length =
              (N.arc w).length + ((N.arc y).length + N.chainLength ys) := by ring
          norm_cast
        exact hrel.trans (h1.trans (le_of_eq hcast))
    have hDw_lt : D w + N.minPrefixDepth w < (R : WithTop ℝ) := by
      have hpw_le := N.minPrefixDepth_le hpref_w
      calc
        D w + N.minPrefixDepth w
            ≤ (((N.arc w).length : WithTop ℝ) +
                (N.chainLength (full.drop (i₀.val + 1)) : WithTop ℝ)) +
                (N.chainLength (full.take i₀.val) : WithTop ℝ) := add_le_add hDw_le hpw_le
        _ = (N.chainLength full : WithTop ℝ) := by
              have hcl : N.chainLength full =
                  N.chainLength (full.take i₀.val) + (N.arc w).length +
                    N.chainLength (full.drop (i₀.val + 1)) := by
                conv_lhs => rw [hsplit]
                rw [chainLength_append, chainLength_cons]; ring
              rw [hcl]
              have : ((N.arc w).length + N.chainLength (full.drop (i₀.val + 1))) +
                  N.chainLength (full.take i₀.val) =
                  N.chainLength (full.take i₀.val) + (N.arc w).length +
                    N.chainLength (full.drop (i₀.val + 1)) := by ring
              norm_cast
        _ < (R : WithTop ℝ) := WithTop.coe_lt_coe.mpr hfull_len
    exact hdone w hi₀_mem hDw_lt

end DijkstraInvLemmas

/-- One iteration of Algorithm 10's Dijkstra loop: picks an eligible unvisited arc `u`
(`u ∉ vis ∧ D u + minPrefixDepth u < R`) minimizing `D u`, marks it visited, and relaxes
incoming arcs. -/
noncomputable def dijkstraStep (R : ℝ) (st : Finset N.Arc × (N.Arc → WithTop ℝ)) :
    Finset N.Arc × (N.Arc → WithTop ℝ) := by
  classical
  let vis := st.1
  let D := st.2
  let elig := Finset.univ.filter (fun a : N.Arc =>
    a ∉ vis ∧ D a + N.minPrefixDepth a < (R : WithTop ℝ))
  exact if hne : elig.Nonempty then
    let u := (Finset.exists_min_image elig D hne).choose
    (insert u vis, N.relaxArc D u)
  else
    st

/-- Executable `ConstructGeodesicGraph` (Algorithm 10, `main.tex:750–796`): iterates
`dijkstraStep` `Fintype.card N.Arc` times from `(∅, initDist)` and returns the resulting edge
set `𝒢`. -/
noncomputable def runConstructGeodesicGraph (R : ℝ) : Finset N.Arc :=
  ((N.dijkstraStep R)^[Fintype.card N.Arc] (∅, N.initDist)).1

/-- **Complete End-to-End Exactness of Algorithm 10 (`ConstructGeodesicGraph`)**:
The edge set returned by `runConstructGeodesicGraph R` coincides identically with Definition 6.2's
`N.geodesicGraphEdges R`. -/
theorem runConstructGeodesicGraph_eq_geodesicGraphEdges (R : ℝ) :
    N.runConstructGeodesicGraph R = N.geodesicGraphEdges R := by
  classical
  let step := N.dijkstraStep R
  have hstep_inv : ∀ st : Finset N.Arc × (N.Arc → WithTop ℝ),
      N.DijkstraInv R st.1 st.2 →
      N.DijkstraInv R (step st).1 (step st).2 ∧
        ((step st).1.card = st.1.card + 1 ∨
          (step st = st ∧ ∀ a ∉ st.1, ¬ (st.2 a + N.minPrefixDepth a < (R : WithTop ℝ)))) := by
    intro ⟨vis, D⟩ hinv
    dsimp only [step, dijkstraStep]
    split_ifs with hne
    · set elig := Finset.univ.filter (fun a : N.Arc =>
        a ∉ vis ∧ D a + N.minPrefixDepth a < (R : WithTop ℝ))
      set u := (Finset.exists_min_image elig D hne).choose
      have hu_spec := (Finset.exists_min_image elig D hne).choose_spec
      have hu_filt := (Finset.mem_filter.mp hu_spec.1).2
      have hmin : ∀ v ∉ vis, D v + N.minPrefixDepth v < (R : WithTop ℝ) → D u ≤ D v :=
        fun v hv hb => hu_spec.2 v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hb⟩)
      exact ⟨hinv.step hu_filt.1 hu_filt.2 hmin, Or.inl (Finset.card_insert_of_notMem hu_filt.1)⟩
    · refine ⟨hinv, Or.inr ⟨rfl, fun a ha hb => ?_⟩⟩
      exact hne ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hb⟩⟩
  have hiter : ∀ k : ℕ,
      let st := step^[k] (∅, N.initDist)
      N.DijkstraInv R st.1 st.2 ∧
        (st.1.card = k ∨ ∀ a ∉ st.1, ¬ (st.2 a + N.minPrefixDepth a < (R : WithTop ℝ))) := by
    intro k
    induction k with
    | zero =>
      exact ⟨DijkstraInv.init N R, Or.inl rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hinv_k, hcard | hdone⟩ := ih
      · obtain ⟨hinv_next, hinc | ⟨heq, hdone_k⟩⟩ := hstep_inv _ hinv_k
        · exact ⟨hinv_next, Or.inl (by omega)⟩
        · exact ⟨hinv_next, Or.inr (by rw [heq]; exact hdone_k)⟩
      · obtain ⟨hinv_next, hinc | ⟨heq, hdone_k⟩⟩ := hstep_inv _ hinv_k
        · -- Cannot actually increment if `hdone` held, because `elig` is empty!
          exfalso
          have hnoop : step (step^[k] (∅, N.initDist)) = step^[k] (∅, N.initDist) := by
            dsimp only [step, dijkstraStep]
            split_ifs with hne
            · obtain ⟨a, ha⟩ := hne
              have hf := (Finset.mem_filter.mp ha).2
              exact absurd hf.2 (hdone a hf.1)
            · rfl
          rw [hnoop] at hinc
          omega
        · exact ⟨hinv_next, Or.inr (by rw [heq]; exact hdone_k)⟩
  obtain ⟨hinv_fin, hcard | hdone⟩ := hiter (Fintype.card N.Arc)
  · have hall : ((step^[Fintype.card N.Arc] (∅, N.initDist)).1) = Finset.univ :=
      Finset.eq_univ_of_card _ hcard
    have hdone_univ : ∀ a ∉ (step^[Fintype.card N.Arc] (∅, N.initDist)).1,
        ¬ ((step^[Fintype.card N.Arc] (∅, N.initDist)).2 a + N.minPrefixDepth a <
          (R : WithTop ℝ)) := by
      intro a ha
      rw [hall] at ha
      exact absurd (Finset.mem_univ a) ha
    exact hinv_fin.eq_geodesicGraphEdges hdone_univ
  · exact hinv_fin.eq_geodesicGraphEdges hdone

end PrimitiveNetwork

end Papers.arxiv_2306_02559
