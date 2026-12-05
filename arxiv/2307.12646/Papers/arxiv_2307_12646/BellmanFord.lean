module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, Dawod Kahba, "A
   1.5-pproximation algorithms for activating 2 disjoint $st$-paths", arXiv:2307.12646,
   https://arxiv.org/abs/2307.12646. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12646.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import Mathlib.Data.Nat.Size
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Decomposition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.EncLen

/-!
# Polynomial-time Bellman–Ford shortest paths and simple `st`-path extraction

Implements and verifies two reusable polynomial-time (`Turing.MultiTapeTM.ComputableInPolyTime`)
graph primitives needed across `arXiv:2307.12646`:

1. **Bellman–Ford with path reconstruction** (`bfSolve`) on finite non-negatively weighted
   directed multigraphs (`WDigraph`).
2. **Minimum-hop simple `st`-path extraction** (`findSimplePath`) for initial subgraphs `G₀`
   in *Activation 2-DP Augmentation*.

## Main definitions

* `WDigraphEdge`, `WDigraph`, `WDigraph.IsDirWalk`, `WDigraph.walkWeight`, `WDigraph.walkVerts`:
  finite directed multigraphs with non-negative binary weights and unary edge tags.
* `bfSolve`: `|V|`-round Jacobi Bellman–Ford returning `some (dist, revEdgeIndices)` or `none`.
* `findSimplePath`: shortest (hence simple) `st`-path extractor on `AugInstance.zeroEdges`.

## Main results

* `bfSolve_sound`, `bfSolve_complete`, `computableInPolyTime_bfSolve`: exactness and
  polynomial-time computability of Bellman–Ford.
* `findSimplePath_spec`, `computableInPolyTime_findSimplePath`: extracts a duplicate-free simple
  `st`-path in `G₀` in polynomial time.
-/

public section

namespace Papers.arxiv_2307_12646

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Weighted directed multigraphs and directed walks -/

/-- A directed weighted edge `(src, dst, weight, tag)` in a finite digraph. -/
@[ext]
structure WDigraphEdge where
  /-- Tail vertex index. -/
  src : ℕ
  /-- Head vertex index. -/
  dst : ℕ
  /-- Non-negative binary edge weight. -/
  weight : ℕ
  /-- Auxiliary edge tag (e.g., original undirected edge index). -/
  tag : ℕ
  deriving DecidableEq, Repr

/-- Encoding of `WDigraphEdge`. -/
enc_structure encWDigraphEdge : WDigraphEdge where
  src : encUnary, dst : encUnary, weight : encNat, tag : encUnary

/-- A finite directed multigraph on `{0, ..., numVerts - 1}` with non-negative edge weights. -/
@[ext]
structure WDigraph where
  /-- Number of vertices. -/
  numVerts : ℕ
  /-- List of directed weighted edges. -/
  edges : List WDigraphEdge
  deriving DecidableEq, Repr

/-- Encoding of `WDigraph`. -/
enc_structure encWDigraph : WDigraph where
  numVerts : encUnary, edges : (encList encWDigraphEdge)

/-- Default sentinel directed edge for totalized indexing. -/
def defaultWEdge : WDigraphEdge := ⟨0, 0, 0, 0⟩

/-- Default sentinel undirected activation edge for totalized indexing. -/
def defaultActEdge : ActivationEdge := ⟨0, 0, 0, 0⟩

/-- Encoding of a single Bellman–Ford table entry `Option (ℕ × List ℕ)`. -/
abbrev encBFEntry : Option (ℕ × List ℕ) ↪ List Bool :=
  encOption (encPair encNat encEdgeList)

/-- Encoding length of `some q` under `encBFEntry`. -/
theorem length_encBFEntry_some (q : ℕ × List ℕ) :
    (encBFEntry (some q)).length = (encPair encNat encEdgeList q).length + 1 := by
  simp [encBFEntry, encOption_some]

/-- Encoding of a Bellman–Ford table `List (Option (ℕ × List ℕ))`. -/
abbrev encBFTable : List (Option (ℕ × List ℕ)) ↪ List Bool :=
  encList encBFEntry

/-- A list of edge indices `es` forms a valid directed walk in `D` from `s` to `t`. -/
def WDigraph.IsDirWalk (D : WDigraph) : ℕ → ℕ → List ℕ → Prop
  | s, t, [] => s = t ∧ s < D.numVerts
  | s, t, idx :: rest =>
      ∃ h : idx < D.edges.length,
        D.edges[idx].src = s ∧ D.edges[idx].src < D.numVerts ∧
        D.edges[idx].dst < D.numVerts ∧
        D.IsDirWalk D.edges[idx].dst t rest

/-- Total weight of a list of edge indices in `D`. -/
def WDigraph.walkWeight (D : WDigraph) : List ℕ → ℕ
  | [] => 0
  | idx :: rest => (D.edges.getD idx defaultWEdge).weight + D.walkWeight rest

/-- Vertices visited by a directed walk starting at `s`. -/
def WDigraph.walkVerts (D : WDigraph) : ℕ → List ℕ → List ℕ
  | s, [] => [s]
  | s, idx :: rest => s :: D.walkVerts (D.edges.getD idx defaultWEdge).dst rest

/-- `IsDirWalk` for empty walk. -/
@[simp]
theorem WDigraph.isDirWalk_nil {D : WDigraph} {s t : ℕ} :
    D.IsDirWalk s t [] ↔ s = t ∧ s < D.numVerts := by
  rfl

/-- `IsDirWalk` for cons walk. -/
theorem WDigraph.isDirWalk_cons {D : WDigraph} {s t idx : ℕ} {rest : List ℕ} :
    D.IsDirWalk s t (idx :: rest) ↔
      ∃ h : idx < D.edges.length,
        D.edges[idx].src = s ∧ D.edges[idx].src < D.numVerts ∧
        D.edges[idx].dst < D.numVerts ∧
        D.IsDirWalk D.edges[idx].dst t rest := by
  rfl

/-- `walkWeight` of empty list is `0`. -/
@[simp]
theorem WDigraph.walkWeight_nil (D : WDigraph) : D.walkWeight [] = 0 := by rfl

/-- `walkWeight` of cons. -/
@[simp]
theorem WDigraph.walkWeight_cons (D : WDigraph) (idx : ℕ) (rest : List ℕ) :
    D.walkWeight (idx :: rest) = (D.edges.getD idx defaultWEdge).weight + D.walkWeight rest := by
  rfl

/-- `walkWeight` distributes over `++`. -/
theorem WDigraph.walkWeight_append (D : WDigraph) (l₁ l₂ : List ℕ) :
    D.walkWeight (l₁ ++ l₂) = D.walkWeight l₁ + D.walkWeight l₂ := by
  induction l₁ with
  | nil => simp
  | cons a t ih => simp [ih, Nat.add_assoc]

/-- Concatenation of valid directed walks is a valid directed walk. -/
theorem WDigraph.IsDirWalk.append {D : WDigraph} {a b c : ℕ} {l₁ l₂ : List ℕ}
    (h1 : D.IsDirWalk a b l₁) (h2 : D.IsDirWalk b c l₂) : D.IsDirWalk a c (l₁ ++ l₂) := by
  induction l₁ generalizing a with
  | nil =>
    rcases h1 with ⟨rfl, _⟩
    exact h2
  | cons idx rest ih =>
    rcases h1 with ⟨hidx, hsrc, hsrc_lt, hdst_lt, hrest⟩
    exact ⟨hidx, hsrc, hsrc_lt, hdst_lt, ih hrest⟩

/-- Endpoint of a valid directed walk is `< D.numVerts`. -/
theorem WDigraph.IsDirWalk.end_lt {D : WDigraph} {s t : ℕ} {l : List ℕ}
    (h : D.IsDirWalk s t l) : t < D.numVerts := by
  induction l generalizing s with
  | nil => exact h.1 ▸ h.2
  | cons _ _ ih => rcases h with ⟨_, _, _, _, hrest⟩; exact ih hrest

/-- Every edge index in a valid directed walk is `< D.edges.length`. -/
theorem WDigraph.IsDirWalk.mem_lt {D : WDigraph} {s t : ℕ} {l : List ℕ}
    (h : D.IsDirWalk s t l) {idx : ℕ} (hmem : idx ∈ l) : idx < D.edges.length := by
  induction l generalizing s with
  | nil => simp at hmem
  | cons a rest ih =>
    rcases h with ⟨ha, _, _, _, hrest⟩
    rcases List.mem_cons.1 hmem with rfl | hmem'
    · exact ha
    · exact ih hrest hmem'

/-- Length of `walkVerts` is `l.length + 1`. -/
theorem WDigraph.length_walkVerts (D : WDigraph) (s : ℕ) (l : List ℕ) :
    (D.walkVerts s l).length = l.length + 1 := by
  induction l generalizing s with
  | nil => simp [walkVerts]
  | cons a rest ih => simp [walkVerts, ih]

/-- Every vertex in `walkVerts` of a valid directed walk is `< D.numVerts`. -/
theorem WDigraph.IsDirWalk.walkVerts_lt {D : WDigraph} {s t : ℕ} {l : List ℕ}
    (h : D.IsDirWalk s t l) : ∀ v ∈ D.walkVerts s l, v < D.numVerts := by
  induction l generalizing s with
  | nil =>
    intro v hv
    simp only [WDigraph.walkVerts, List.mem_singleton] at hv
    exact hv ▸ h.2
  | cons idx rest ih =>
    rcases h with ⟨hidx, hsrc, hsrc_lt, hdst_lt, hrest⟩
    intro v hv
    simp only [WDigraph.walkVerts, List.mem_cons] at hv
    rcases hv with rfl | hv'
    · exact hsrc ▸ hsrc_lt
    · have hget : D.edges.getD idx defaultWEdge = D.edges[idx] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; rfl
      rw [hget] at hv'
      exact ih hrest v hv'

/-- Splitting a valid directed walk at a vertex appearing in `walkVerts`. -/
theorem WDigraph.IsDirWalk.split_at_vert {D : WDigraph} {s t v : ℕ} {l : List ℕ}
    (h : D.IsDirWalk s t l) (hv : v ∈ D.walkVerts s l) :
    ∃ l₁ l₂ : List ℕ, l = l₁ ++ l₂ ∧ D.IsDirWalk s v l₁ ∧ D.IsDirWalk v t l₂ := by
  induction l generalizing s with
  | nil =>
    simp only [WDigraph.walkVerts, List.mem_singleton] at hv
    subst hv
    exact ⟨[], [], rfl, ⟨rfl, h.2⟩, h⟩
  | cons idx rest ih =>
    rcases h with ⟨hidx, hsrc, hsrc_lt, hdst_lt, hrest⟩
    simp only [WDigraph.walkVerts, List.mem_cons] at hv
    rcases hv with rfl | hv'
    · exact ⟨[], idx :: rest, rfl, ⟨rfl, hsrc ▸ hsrc_lt⟩,
        ⟨hidx, hsrc, hsrc_lt, hdst_lt, hrest⟩⟩
    · have hget : D.edges.getD idx defaultWEdge = D.edges[idx] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; rfl
      rw [hget] at hv'
      obtain ⟨l₁, l₂, rfl, h1, h2⟩ := ih hrest hv'
      exact ⟨idx :: l₁, l₂, rfl, ⟨hidx, hsrc, hsrc_lt, hdst_lt, h1⟩, h2⟩

/-- Any valid directed walk in `D` can be shortened to a duplicate-free walk of length
`< D.numVerts` with weight at most the original walk's weight. -/
theorem WDigraph.IsDirWalk.exists_nodup_le {D : WDigraph} {s t : ℕ} {l : List ℕ}
    (h : D.IsDirWalk s t l) :
    ∃ l' : List ℕ, D.IsDirWalk s t l' ∧ (D.walkVerts s l').Nodup ∧
      l'.length < D.numVerts ∧ D.walkWeight l' ≤ D.walkWeight l := by
  suffices hgen : ∀ k {s' : ℕ} (l₀ : List ℕ), l₀.length ≤ k → D.IsDirWalk s' t l₀ →
      ∃ l' : List ℕ, D.IsDirWalk s' t l' ∧ (D.walkVerts s' l').Nodup ∧
        D.walkWeight l' ≤ D.walkWeight l₀ by
    obtain ⟨l', hl', hnod, hw⟩ := hgen l.length l le_rfl h
    have hcard : (D.walkVerts s l').length ≤ D.numVerts := by
      have hsub : (D.walkVerts s l').toFinset ⊆ Finset.range D.numVerts := by
        intro v hv
        rw [List.mem_toFinset] at hv
        rw [Finset.mem_range]
        exact hl'.walkVerts_lt v hv
      have hle := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hnod, Finset.card_range] at hle
      exact hle
    rw [D.length_walkVerts] at hcard
    exact ⟨l', hl', hnod, by omega, hw⟩
  intro k
  induction k with
  | zero =>
    intro s' l₀ hlen hl₀
    cases l₀ with
    | nil => exact ⟨[], hl₀, by simp [WDigraph.walkVerts], le_rfl⟩
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro s' l₀ hlen hl₀
    cases l₀ with
    | nil => exact ⟨[], hl₀, by simp [WDigraph.walkVerts], le_rfl⟩
    | cons idx rest =>
      rcases hl₀ with ⟨hidx, hsrc, hsrc_lt, hdst_lt, hrest⟩
      have hget : D.edges.getD idx defaultWEdge = D.edges[idx] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; rfl
      obtain ⟨r', hr', hr'_nod, hr'_w⟩ := ih rest (by simpa using hlen) hrest
      by_cases hs' : s' ∈ D.walkVerts D.edges[idx].dst r'
      · obtain ⟨l₁, l₂, rfl, h1, h2⟩ := hr'.split_at_vert hs'
        have hl2_nod : (D.walkVerts s' l₂).Nodup := by
          have hsuf : ∀ {a b : ℕ} (p q : List ℕ), D.IsDirWalk a b p →
              D.walkVerts b q <:+ D.walkVerts a (p ++ q) := by
            intro a b p q hp
            induction p generalizing a with
            | nil => rcases hp with ⟨rfl, _⟩; exact List.suffix_rfl
            | cons i₀ r₀ ihp =>
              rcases hp with ⟨hi₀, _, _, _, hr₀⟩
              have hg : D.edges.getD i₀ defaultWEdge = D.edges[i₀] := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₀]; rfl
              simp only [List.cons_append, WDigraph.walkVerts, hg]
              exact (ihp hr₀).trans (List.suffix_cons _ _)
          exact hr'_nod.sublist (hsuf l₁ l₂ h1).sublist
        have hw_le : D.walkWeight l₂ ≤ D.walkWeight (idx :: rest) := by
          rw [D.walkWeight_append] at hr'_w
          rw [WDigraph.walkWeight_cons]
          omega
        exact ⟨l₂, h2, hl2_nod, hw_le⟩
      · refine ⟨idx :: r', ⟨hidx, hsrc, hsrc_lt, hdst_lt, hr'⟩, ?_, ?_⟩
        · simp only [WDigraph.walkVerts, hget, List.nodup_cons]
          exact ⟨hs', hr'_nod⟩
        · simp only [WDigraph.walkWeight_cons, hget]
          omega

/-! ### Bellman–Ford with path reconstruction -/

/-- Pick the smaller-weight option between two `(weight, revPath)` entries. -/
@[expose] def betterBF (a b : Option (ℕ × List ℕ)) : Option (ℕ × List ℕ) :=
  a.elim b fun x => b.elim (some x) fun y => if y.1 < x.1 then some y else some x

/-- `betterBF` with `none` on the left returns the right entry. -/
@[simp]
theorem betterBF_none_left (b : Option (ℕ × List ℕ)) : betterBF none b = b :=
  rfl

/-- `betterBF` with `none` on the right returns the left entry. -/
@[simp]
theorem betterBF_none_right (a : Option (ℕ × List ℕ)) : betterBF a none = a := by
  cases a <;> rfl

/-- `betterBF` on two `some` entries selects `y` iff `y.1 < x.1`. -/
theorem betterBF_some_some (x y : ℕ × List ℕ) :
    betterBF (some x) (some y) = if y.1 < x.1 then some y else some x :=
  rfl

/-- One Jacobi-style relaxation round of Bellman–Ford for vertex `v`. -/
def bfRelaxVert (D : WDigraph) (table : List (Option (ℕ × List ℕ))) (v : ℕ) :
    Option (ℕ × List ℕ) :=
  let init := table.getD v none
  (D.edges.zipIdx).foldl (fun acc pair =>
    let e := pair.1
    let idx := pair.2
    if e.dst == v && decide (e.src < D.numVerts) && decide (e.dst < D.numVerts) then
      (table.getD e.src none).elim acc fun p =>
        betterBF acc (some (p.1 + e.weight, idx :: p.2))
    else acc) init

/-- One full Bellman–Ford relaxation round updating all `D.numVerts` vertices. -/
def bfRound (D : WDigraph) (table : List (Option (ℕ × List ℕ))) :
    List (Option (ℕ × List ℕ)) :=
  (List.range D.numVerts).map fun v => bfRelaxVert D table v

/-- Initial Bellman–Ford table: `some (0, [])` at `s` and `none` elsewhere. -/
def bfInit (D : WDigraph) (s : ℕ) : List (Option (ℕ × List ℕ)) :=
  (List.range D.numVerts).map fun v => if v == s then some (0, []) else none

/-- Bellman–Ford shortest-path solver returning `some (dist, revEdgeIndices)` from `s` to `t`,
or `none` if `t` is unreachable from `s`. -/
def bfSolve (D : WDigraph) (s t : ℕ) : Option (ℕ × List ℕ) :=
  ((bfRound D)^[D.numVerts] (bfInit D s)).getD t none

private theorem betterBF_spec {P : ℕ × List ℕ → Prop} {a b : Option (ℕ × List ℕ)}
    (ha : ∀ x, a = some x → P x) (hb : ∀ y, b = some y → P y) :
    ∀ z, betterBF a b = some z → P z := by
  cases a with
  | none => simpa [betterBF] using hb
  | some x =>
    cases b with
    | none => simpa [betterBF] using ha
    | some y =>
      intro z hz
      simp only [betterBF, Option.elim_some] at hz
      split_ifs at hz
      · exact hb z hz
      · exact ha z hz

private theorem betterBF_le_left {a b : Option (ℕ × List ℕ)} {x : ℕ × List ℕ}
    (ha : a = some x) : ∃ z, betterBF a b = some z ∧ z.1 ≤ x.1 := by
  subst ha
  cases b with
  | none => exact ⟨x, rfl, le_rfl⟩
  | some y =>
    simp only [betterBF, Option.elim_some]
    split_ifs with hlt
    · exact ⟨y, rfl, Nat.le_of_lt hlt⟩
    · exact ⟨x, rfl, le_rfl⟩

private theorem betterBF_le_right {a b : Option (ℕ × List ℕ)} {y : ℕ × List ℕ}
    (hb : b = some y) : ∃ z, betterBF a b = some z ∧ z.1 ≤ y.1 := by
  subst hb
  cases a with
  | none => exact ⟨y, rfl, le_rfl⟩
  | some x =>
    simp only [betterBF, Option.elim_some]
    split_ifs with hlt
    · exact ⟨y, rfl, le_rfl⟩
    · exact ⟨x, rfl, Nat.le_of_not_lt hlt⟩

private theorem length_bfInit (D : WDigraph) (s : ℕ) : (bfInit D s).length = D.numVerts := by
  simp [bfInit]

private theorem length_bfRound (D : WDigraph) (table : List (Option (ℕ × List ℕ))) :
    (bfRound D table).length = D.numVerts := by
  simp [bfRound]

private theorem getD_bfRound_of_lt (D : WDigraph) (table : List (Option (ℕ × List ℕ)))
    {v : ℕ} (hv : v < D.numVerts) :
    (bfRound D table).getD v none = bfRelaxVert D table v := by
  rw [List.getD_eq_getElem?_getD, bfRound, List.getElem?_map, List.getElem?_range hv]
  rfl

private theorem getD_bfInit_of_lt (D : WDigraph) (s : ℕ) {v : ℕ} (hv : v < D.numVerts) :
    (bfInit D s).getD v none = if v == s then some (0, []) else none := by
  rw [List.getD_eq_getElem?_getD, bfInit, List.getElem?_map, List.getElem?_range hv]
  rfl

/-- Soundness invariant after `k` rounds of Bellman–Ford. -/
private def BFSound (D : WDigraph) (s k : ℕ) (table : List (Option (ℕ × List ℕ))) : Prop :=
  table.length = D.numVerts ∧
  ∀ v < D.numVerts, ∀ d path, table.getD v none = some (d, path) →
    D.IsDirWalk s v path.reverse ∧ D.walkWeight path.reverse = d ∧ path.length ≤ k

private theorem bfSound_init (D : WDigraph) (s : ℕ) : BFSound D s 0 (bfInit D s) := by
  refine ⟨length_bfInit D s, fun v hv d path hget => ?_⟩
  rw [getD_bfInit_of_lt D s hv] at hget
  split_ifs at hget with hvs
  simp only [beq_iff_eq] at hvs
  rcases Option.some.inj hget with ⟨rfl, rfl⟩
  exact ⟨⟨hvs.symm, hvs ▸ hv⟩, rfl, le_rfl⟩

private theorem bfSound_round {D : WDigraph} {s k : ℕ} {table : List (Option (ℕ × List ℕ))}
    (h : BFSound D s k table) : BFSound D s (k + 1) (bfRound D table) := by
  refine ⟨length_bfRound D table, fun v hv d path hget => ?_⟩
  rw [getD_bfRound_of_lt D table hv] at hget
  unfold bfRelaxVert at hget
  let P : ℕ × List ℕ → Prop := fun z =>
    D.IsDirWalk s v z.2.reverse ∧ D.walkWeight z.2.reverse = z.1 ∧ z.2.length ≤ k + 1
  suffices ∀ (es : List (WDigraphEdge × ℕ)) (init : Option (ℕ × List ℕ)),
      (∀ p ∈ es, p.2 < D.edges.length ∧ D.edges[p.2]? = some p.1) →
      (∀ z, init = some z → P z) →
      ∀ z, es.foldl (fun acc pair =>
        let e := pair.1
        let idx := pair.2
        if e.dst == v && decide (e.src < D.numVerts) && decide (e.dst < D.numVerts) then
          (table.getD e.src none).elim acc fun p =>
            betterBF acc (some (p.1 + e.weight, idx :: p.2))
        else acc) init = some z → P z by
    have hzip : ∀ p ∈ D.edges.zipIdx, p.2 < D.edges.length ∧ D.edges[p.2]? = some p.1 := by
      intro p hp
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
      rw [List.length_zipIdx] at hj
      simp only [List.getElem_zipIdx, Nat.zero_add]
      exact ⟨hj, List.getElem?_eq_getElem hj⟩
    have hinit : ∀ z, table.getD v none = some z → P z := by
      intro z hz
      obtain ⟨hw, hwt, hlen⟩ := h.2 v hv z.1 z.2 hz
      exact ⟨hw, hwt, Nat.le_succ_of_le hlen⟩
    exact this D.edges.zipIdx (table.getD v none) hzip hinit (d, path) hget
  intro es
  induction es with
  | nil => intro init _ hinit z hz; exact hinit z hz
  | cons pair rest ih =>
    intro init hmem hinit z hz
    rw [List.foldl_cons] at hz
    apply ih _ (fun p hp => hmem p (List.mem_cons_of_mem _ hp)) _ z hz
    intro w hw
    have hp0 := hmem pair List.mem_cons_self
    dsimp only at hw
    split_ifs at hw with hcond
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨hdst_eq, hsrc_lt⟩, hdst_lt⟩
      cases hsrc_get : table.getD pair.1.src none with
      | none =>
        rw [hsrc_get] at hw
        exact hinit w hw
      | some p =>
        rw [hsrc_get] at hw
        refine betterBF_spec hinit ?_ w hw
        intro y hy
        rcases Option.some.inj hy with rfl
        obtain ⟨hwalk, hweight, hlen⟩ := h.2 pair.1.src hsrc_lt p.1 p.2 hsrc_get
        have hedge : D.edges[pair.2]'hp0.1 = pair.1 := by
          have := hp0.2
          rw [List.getElem?_eq_getElem hp0.1] at this
          exact Option.some.inj this
        have hstep_walk : D.IsDirWalk pair.1.src v [pair.2] := by
          refine ⟨hp0.1, ?_, ?_, ?_, ?_⟩
          · rw [hedge]
          · rw [hedge]; exact hsrc_lt
          · rw [hedge]; exact hdst_lt
          · rw [hedge, hdst_eq]; exact ⟨rfl, hv⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [List.reverse_cons]
          exact hwalk.append hstep_walk
        · rw [List.reverse_cons, D.walkWeight_append, hweight, WDigraph.walkWeight_cons,
            WDigraph.walkWeight_nil, Nat.add_zero]
          have hgetD : D.edges.getD pair.2 defaultWEdge = pair.1 := by
            rw [List.getD_eq_getElem?_getD, hp0.2]; rfl
          rw [hgetD]
        · simp only [List.length_cons]
          omega
    · exact hinit w hw

private theorem bfRelaxVert_mono_init (D : WDigraph) (table : List (Option (ℕ × List ℕ)))
    (v : ℕ) {x : ℕ × List ℕ} (hx : table.getD v none = some x) :
    ∃ z, bfRelaxVert D table v = some z ∧ z.1 ≤ x.1 := by
  unfold bfRelaxVert
  suffices ∀ (es : List (WDigraphEdge × ℕ)) (init : Option (ℕ × List ℕ)) (x0 : ℕ × List ℕ),
      init = some x0 →
      ∃ z, es.foldl (fun acc pair =>
        let e := pair.1
        let idx := pair.2
        if e.dst == v && decide (e.src < D.numVerts) && decide (e.dst < D.numVerts) then
          (table.getD e.src none).elim acc fun p =>
            betterBF acc (some (p.1 + e.weight, idx :: p.2))
        else acc) init = some z ∧ z.1 ≤ x0.1 by
    exact this D.edges.zipIdx (table.getD v none) x hx
  intro es
  induction es with
  | nil => intro init x0 h0; exact ⟨x0, h0, le_rfl⟩
  | cons pair rest ih =>
    intro init x0 h0
    rw [List.foldl_cons]
    dsimp only
    split_ifs with hcond
    · cases hsrc : table.getD pair.1.src none with
      | none => exact ih init x0 h0
      | some p =>
        obtain ⟨y, hy, hyle⟩ := betterBF_le_left
          (b := some (p.1 + pair.1.weight, pair.2 :: p.2)) h0
        obtain ⟨z, hz, hzle⟩ := ih _ y hy
        exact ⟨z, hz, hzle.trans hyle⟩
    · exact ih init x0 h0

private theorem bfRelaxVert_le_edge (D : WDigraph) (table : List (Option (ℕ × List ℕ)))
    {idx : ℕ} (hidx : idx < D.edges.length)
    (hsrc_lt : D.edges[idx].src < D.numVerts) (hdst_lt : D.edges[idx].dst < D.numVerts)
    {p : ℕ × List ℕ} (hsrc : table.getD D.edges[idx].src none = some p) :
    ∃ z, bfRelaxVert D table D.edges[idx].dst = some z ∧ z.1 ≤ p.1 + D.edges[idx].weight := by
  unfold bfRelaxVert
  set v := D.edges[idx].dst
  have hmem : (D.edges[idx], idx) ∈ D.edges.zipIdx := by
    have hlt : idx < D.edges.zipIdx.length := by rw [List.length_zipIdx]; exact hidx
    have heq : D.edges.zipIdx[idx]'hlt = (D.edges[idx], idx) := by
      simp [List.getElem_zipIdx]
    rw [← heq]
    exact List.getElem_mem hlt
  suffices ∀ (es : List (WDigraphEdge × ℕ)) (init : Option (ℕ × List ℕ)),
      (D.edges[idx], idx) ∈ es →
      ∃ z, es.foldl (fun acc pair =>
        let e := pair.1
        let i := pair.2
        if e.dst == v && decide (e.src < D.numVerts) && decide (e.dst < D.numVerts) then
          (table.getD e.src none).elim acc fun q =>
            betterBF acc (some (q.1 + e.weight, i :: q.2))
        else acc) init = some z ∧ z.1 ≤ p.1 + D.edges[idx].weight by
    exact this D.edges.zipIdx (table.getD v none) hmem
  intro es
  induction es with
  | nil => intro _ hm; simp at hm
  | cons pair rest ih =>
    intro init hm
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hm with rfl | hm'
    · dsimp only
      have hcond : (D.edges[idx].dst == v && decide (D.edges[idx].src < D.numVerts) &&
          decide (D.edges[idx].dst < D.numVerts)) = true := by
        simp [v, hsrc_lt, hdst_lt]
      simp only [hcond, ↓reduceIte, hsrc, Option.elim_some]
      obtain ⟨y, hy, hyle⟩ := betterBF_le_right (a := init)
        (y := (p.1 + D.edges[idx].weight, idx :: p.2)) rfl
      have hmono : ∀ (es' : List (WDigraphEdge × ℕ)) (acc0 : Option (ℕ × List ℕ))
          (y0 : ℕ × List ℕ),
          acc0 = some y0 →
          ∃ z, es'.foldl (fun acc pr =>
            let e := pr.1
            let i := pr.2
            if e.dst == v && decide (e.src < D.numVerts) && decide (e.dst < D.numVerts) then
              (table.getD e.src none).elim acc fun q =>
                betterBF acc (some (q.1 + e.weight, i :: q.2))
            else acc) acc0 = some z ∧ z.1 ≤ y0.1 := by
        intro es'
        induction es' with
        | nil => intro acc0 y0 h0; exact ⟨y0, h0, le_rfl⟩
        | cons pr rs ihr =>
          intro acc0 y0 h0
          rw [List.foldl_cons]
          dsimp only
          split_ifs
          · cases hq : table.getD pr.1.src none with
            | none => exact ihr acc0 y0 h0
            | some q =>
              obtain ⟨y1, hy1, hy1le⟩ := betterBF_le_left
                (b := some (q.1 + pr.1.weight, pr.2 :: q.2)) h0
              obtain ⟨z, hz, hzle⟩ := ihr _ y1 hy1
              exact ⟨z, hz, hzle.trans hy1le⟩
          · exact ihr acc0 y0 h0
      obtain ⟨z, hz, hzle⟩ := hmono rest _ y hy
      exact ⟨z, hz, hzle.trans hyle⟩
    · exact ih _ hm'

/-- Completeness after `k` rounds: every valid directed walk from `s` to `v` of length `≤ k`
is bounded above by the table entry at `v`. -/
private theorem bfComplete_iterate (D : WDigraph) (s : ℕ) :
    ∀ k v (l : List ℕ), l.length ≤ k → D.IsDirWalk s v l →
      ∃ d path, ((bfRound D)^[k] (bfInit D s)).getD v none = some (d, path) ∧
        d ≤ D.walkWeight l := by
  intro k
  induction k with
  | zero =>
    intro v l hlen hwalk
    cases l with
    | nil =>
      rcases hwalk with ⟨rfl, hs_lt⟩
      refine ⟨0, [], ?_, le_rfl⟩
      change (bfInit D s).getD s none = some (0, [])
      rw [getD_bfInit_of_lt D s hs_lt]
      simp
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro v l hlen hwalk
    rw [Function.iterate_succ_apply']
    have hv_lt : v < D.numVerts := hwalk.end_lt
    rw [getD_bfRound_of_lt D _ hv_lt]
    by_cases hle : l.length ≤ k
    · obtain ⟨d0, path0, hget0, hd0⟩ := ih v l hle hwalk
      obtain ⟨z, hz, hzle⟩ := bfRelaxVert_mono_init D _ v hget0
      exact ⟨z.1, z.2, hz, hzle.trans hd0⟩
    · rcases List.eq_nil_or_concat l with rfl | ⟨l_pre, idx, rfl⟩
      · simp at hle
      · rw [List.concat_eq_append] at hlen hwalk ⊢
        have hlen_pre : l_pre.length ≤ k := by simp at hlen; omega
        have hsplit : ∀ {a : ℕ} (p : List ℕ), D.IsDirWalk a v (p ++ [idx]) →
            ∃ hidx : idx < D.edges.length,
              D.edges[idx].src < D.numVerts ∧ D.edges[idx].dst = v ∧
              D.IsDirWalk a D.edges[idx].src p := by
          intro a p hp
          induction p generalizing a with
          | nil =>
            rcases hp with ⟨hidx, hsrc, hsrc_lt, _, hnil⟩
            exact ⟨hidx, hsrc_lt, hnil.1, ⟨hsrc.symm, hsrc ▸ hsrc_lt⟩⟩
          | cons i₀ r₀ ihp =>
            rcases hp with ⟨hi₀, hsrc, hsrc_lt, hdst_lt, hr₀⟩
            obtain ⟨hidx, hs_lt, hd_eq, hpre⟩ := ihp hr₀
            exact ⟨hidx, hs_lt, hd_eq, ⟨hi₀, hsrc, hsrc_lt, hdst_lt, hpre⟩⟩
        obtain ⟨hidx, hsrc_lt, hdst_eq, hpre_walk⟩ := hsplit l_pre hwalk
        obtain ⟨d0, path0, hget0, hd0⟩ := ih D.edges[idx].src l_pre hlen_pre hpre_walk
        have hdst_lt : D.edges[idx].dst < D.numVerts := hdst_eq ▸ hv_lt
        obtain ⟨z, hz, hzle⟩ := bfRelaxVert_le_edge D _ hidx hsrc_lt hdst_lt hget0
        rw [hdst_eq] at hz
        have hgetD : D.edges.getD idx defaultWEdge = D.edges[idx] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; rfl
        refine ⟨z.1, z.2, hz, ?_⟩
        rw [D.walkWeight_append, WDigraph.walkWeight_cons, WDigraph.walkWeight_nil, Nat.add_zero,
          hgetD]
        omega

/-- Soundness of `bfSolve`: if `bfSolve D s t = some (d, revPath)` then `revPath.reverse` is a
valid directed `s`-`t` walk of weight `d` and length `≤ D.numVerts`. -/
theorem bfSolve_sound {D : WDigraph} {s t d : ℕ} {revPath : List ℕ}
    (h : bfSolve D s t = some (d, revPath)) :
    D.IsDirWalk s t revPath.reverse ∧ D.walkWeight revPath.reverse = d ∧
      revPath.length ≤ D.numVerts := by
  have hsound : ∀ k, BFSound D s k ((bfRound D)^[k] (bfInit D s)) := by
    intro k
    induction k with
    | zero => exact bfSound_init D s
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact bfSound_round ih
  have hs := hsound D.numVerts
  unfold bfSolve at h
  have ht_lt : t < D.numVerts := by
    by_contra hge
    have hlen := hs.1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h
    cases h
  exact hs.2 t ht_lt d revPath h

/-- Completeness and optimality of `bfSolve`: if any valid directed `s`-`t` walk `l` exists, then
`bfSolve D s t = some (d, revPath)` with `d ≤ D.walkWeight l`. -/
theorem bfSolve_complete {D : WDigraph} {s t : ℕ} {l : List ℕ} (h : D.IsDirWalk s t l) :
    ∃ d revPath, bfSolve D s t = some (d, revPath) ∧ d ≤ D.walkWeight l := by
  obtain ⟨l', hl', _, hlen', hw'⟩ := h.exists_nodup_le
  obtain ⟨d, revPath, hget, hd⟩ := bfComplete_iterate D s D.numVerts t l' hlen'.le hl'
  exact ⟨d, revPath, hget, hd.trans hw'⟩

/-! ### Polynomial-time certificates for Bellman–Ford -/

/-- Polynomial-time certificate for `betterBF`. -/
theorem computableInPolyTime_betterBF :
    ComputableInPolyTime (fun p : Option (ℕ × List ℕ) × Option (ℕ × List ℕ) => betterBF p.1 p.2)
      (encPair encBFEntry encBFEntry) encBFEntry := by
  unfold betterBF
  let encE := encPair encNat encEdgeList
  have hbody : ComputableInPolyTime
      (fun q : (Option (ℕ × List ℕ) × Option (ℕ × List ℕ)) × (ℕ × List ℕ) =>
        q.1.2.elim (some q.2) fun y => if y.1 < q.2.1 then some y else some q.2)
      (encPair (encPair encBFEntry encBFEntry) encE) encBFEntry := by
    have hval : ComputableInPolyTime
        (fun q : (Option (ℕ × List ℕ) × Option (ℕ × List ℕ)) × (ℕ × List ℕ) => q.1.2)
        (encPair (encPair encBFEntry encBFEntry) encE) encBFEntry :=
      (snd encBFEntry encBFEntry).comp (fst _ _)
    have hfb : ComputableInPolyTime
        (fun q : (Option (ℕ × List ℕ) × Option (ℕ × List ℕ)) × (ℕ × List ℕ) => some q.2)
        (encPair (encPair encBFEntry encBFEntry) encE) encBFEntry :=
      (optionSome encE).comp (snd _ _)
    have hinner : ComputableInPolyTime
        (fun r : ((Option (ℕ × List ℕ) × Option (ℕ × List ℕ)) × (ℕ × List ℕ)) × (ℕ × List ℕ) =>
          if r.2.1 < r.1.2.1 then some r.2 else some r.1.2)
        (encPair (encPair (encPair encBFEntry encBFEntry) encE) encE) encBFEntry := by
      have hlt : ComputableInPolyTime
          (fun r : ((Option (ℕ × List ℕ) × Option (ℕ × List ℕ)) × (ℕ × List ℕ)) × (ℕ × List ℕ) =>
            decide (r.2.1 < r.1.2.1))
          (encPair (encPair (encPair encBFEntry encBFEntry) encE) encE) encBool :=
        binary_lt' ((fst encNat encEdgeList).comp (snd _ _))
          ((fst encNat encEdgeList).comp ((snd _ _).comp (fst _ _)))
      exact ite_decide hlt ((optionSome encE).comp (snd _ _))
        ((optionSome encE).comp ((snd _ _).comp (fst _ _)))
    exact optionElimWithInput hval hfb hinner
  exact optionElimWithInput (fst encBFEntry encBFEntry) (snd encBFEntry encBFEntry) hbody

/-- Polynomial-time certificate for `bfRelaxVert`. -/
private theorem computableInPolyTime_bfRelaxVert :
    ComputableInPolyTime
      (fun p : (WDigraph × List (Option (ℕ × List ℕ))) × ℕ => bfRelaxVert p.1.1 p.1.2 p.2)
      (encPair (encPair encWDigraph encBFTable) encUnary) encBFEntry := by
  unfold bfRelaxVert
  let encIn := encPair (encPair encWDigraph encBFTable) encUnary
  let encPairE := encPair encWDigraphEdge encUnary
  have hinit : ComputableInPolyTime
      (fun p : (WDigraph × List (Option (ℕ × List ℕ))) × ℕ => p.1.2.getD p.2 none)
      encIn encBFEntry :=
    listGetDWithInput ((snd encWDigraph encBFTable).comp (fst _ _)) (snd _ _) none
  have hlist : ComputableInPolyTime
      (fun p : (WDigraph × List (Option (ℕ × List ℕ))) × ℕ => p.1.1.edges.zipIdx)
      encIn (encList encPairE) :=
    (ComputableInPolyTime.zipIdx encWDigraphEdge).comp
      (encWDigraph_edges_polyTime ((fst encWDigraph encBFTable).comp (fst _ _)))
  let stepFn : ((WDigraph × List (Option (ℕ × List ℕ))) × ℕ) → Option (ℕ × List ℕ) →
      (WDigraphEdge × ℕ) → Option (ℕ × List ℕ) :=
    fun par acc pair =>
      if pair.1.dst == par.2 && decide (pair.1.src < par.1.1.numVerts) &&
          decide (pair.1.dst < par.1.1.numVerts) then
        (par.1.2.getD pair.1.src none).elim acc fun p =>
          betterBF acc (some (p.1 + pair.1.weight, pair.2 :: p.2))
      else acc
  have hstep : ComputableInPolyTime
      (fun q : (((WDigraph × List (Option (ℕ × List ℕ))) × ℕ) × Option (ℕ × List ℕ)) ×
          (WDigraphEdge × ℕ) => stepFn q.1.1 q.1.2 q.2)
      (encPair (encPair encIn encBFEntry) encPairE) encBFEntry := by
    let encQ := encPair (encPair encIn encBFEntry) encPairE
    have hpar : ComputableInPolyTime (fun q => q.1.1) encQ encIn :=
      (fst encIn encBFEntry).comp (fst _ _)
    have hacc : ComputableInPolyTime (fun q => q.1.2) encQ encBFEntry :=
      (snd encIn encBFEntry).comp (fst _ _)
    have hpair : ComputableInPolyTime (fun q => q.2) encQ encPairE := snd _ _
    have hedge : ComputableInPolyTime (fun q => q.2.1) encQ encWDigraphEdge :=
      (fst encWDigraphEdge encUnary).comp hpair
    have hidx : ComputableInPolyTime (fun q => q.2.2) encQ encUnary :=
      (snd encWDigraphEdge encUnary).comp hpair
    have hD : ComputableInPolyTime (fun q => q.1.1.1.1) encQ encWDigraph :=
      (fst encWDigraph encBFTable).comp ((fst _ _).comp hpar)
    have htab : ComputableInPolyTime (fun q => q.1.1.1.2) encQ encBFTable :=
      (snd encWDigraph encBFTable).comp ((fst _ _).comp hpar)
    have hv : ComputableInPolyTime (fun q => q.1.1.2) encQ encUnary :=
      (snd _ _).comp hpar
    have hn : ComputableInPolyTime (fun q => q.1.1.1.1.numVerts) encQ encUnary :=
      encWDigraph_numVerts_polyTime hD
    have hsrc : ComputableInPolyTime (fun q => q.2.1.src) encQ encUnary :=
      encWDigraphEdge_src_polyTime hedge
    have hdst : ComputableInPolyTime (fun q => q.2.1.dst) encQ encUnary :=
      encWDigraphEdge_dst_polyTime hedge
    have hw : ComputableInPolyTime (fun q => q.2.1.weight) encQ encNat :=
      encWDigraphEdge_weight_polyTime hedge
    have hcond := bool_and' (bool_and' (unary_beq hdst hv) (unary_lt' hsrc hn)) (unary_lt' hdst hn)
    have hlookup : ComputableInPolyTime (fun q => q.1.1.1.2.getD q.2.1.src none)
        encQ encBFEntry := listGetDWithInput htab hsrc none
    have hbody : ComputableInPolyTime
        (fun r : ((((WDigraph × List (Option (ℕ × List ℕ))) × ℕ) × Option (ℕ × List ℕ)) ×
            (WDigraphEdge × ℕ)) × (ℕ × List ℕ) =>
          betterBF r.1.1.2 (some (r.2.1 + r.1.2.1.weight, r.1.2.2 :: r.2.2)))
        (encPair encQ (encPair encNat encEdgeList)) encBFEntry := by
      have hr1 := fst encQ (encPair encNat encEdgeList)
      have hr2 := snd encQ (encPair encNat encEdgeList)
      have hadd := binary_add' ((fst encNat encEdgeList).comp hr2) (hw.comp hr1)
      have hcons := (ComputableInPolyTime.cons encUnary).comp
        ((hidx.comp hr1).prod ((snd encNat encEdgeList).comp hr2))
      exact computableInPolyTime_betterBF.comp
        ((hacc.comp hr1).prod ((optionSome (encPair encNat encEdgeList)).comp (hadd.prod hcons)))
    exact ite' hcond (optionElimWithInput hlookup hacc hbody) hacc
  let boundFn : ((WDigraph × List (Option (ℕ × List ℕ))) × ℕ) → ℕ :=
    fun p => 8 * (encIn p).length + 16
  have hpoly : PolyBounded (fun p => (encIn p).length) boundFn :=
    ((PolyBounded.const 8).mul .self).add (.const 16)
  refine (foldlWith_spec (encA := encPairE) (step := stepFn) id' hlist hinit hstep
    (invariant := fun p _ acc => (encBFEntry acc).length ≤ boundFn p)
    (fun p => ?_) ?_ hpoly (fun _ _ _ _ h => h)).1
  · have h1 : (encBFEntry (p.1.2.getD p.2 none)).length ≤ (encBFTable p.1.2).length + 1 := by
      cases hget : p.1.2[p.2]? with
      | none => rw [List.getD_eq_getElem?_getD, hget]; simp
      | some e =>
        rw [List.getD_eq_getElem?_getD, hget]
        exact (length_le_encList_of_mem encBFEntry (List.mem_of_getElem? hget)).trans
          (Nat.le_succ _)
    have h2 := length_le_encPair_right encWDigraph encBFTable p.1
    have h3 := length_le_encPair_left (encPair encWDigraph encBFTable) encUnary p
    dsimp only [boundFn, encIn]
    omega
  · intro p consumed acc pair hpref hacc
    have hmem : pair ∈ p.1.1.edges.zipIdx := hpref.subset (by simp)
    obtain ⟨j, hj, hpair_eq⟩ := List.getElem_of_mem hmem
    rw [List.length_zipIdx] at hj
    simp only [List.getElem_zipIdx, Nat.zero_add] at hpair_eq
    dsimp only [stepFn]
    split_ifs
    · cases hsrc : p.1.2.getD pair.1.src none with
      | none => simpa [hsrc] using hacc
      | some q =>
        simp only [Option.elim_some]
        cases hres : betterBF acc (some (q.1 + pair.1.weight, pair.2 :: q.2)) with
        | none => simp
        | some z =>
          have hcase : acc = some z ∨ z = (q.1 + pair.1.weight, pair.2 :: q.2) := by
            cases acc with
            | none =>
              simp only [betterBF, Option.elim_none] at hres
              exact Or.inr (Option.some.inj hres).symm
            | some x =>
              simp only [betterBF, Option.elim_some] at hres
              split_ifs at hres
              · exact Or.inr (Option.some.inj hres).symm
              · exact Or.inl (congrArg some (Option.some.inj hres))
          rcases hcase with hacc_eq | rfl
          · rw [← hacc_eq]; exact hacc
          · have hq_mem : some q ∈ p.1.2 := by
              cases hg : p.1.2[pair.1.src]? with
              | none => rw [List.getD_eq_getElem?_getD, hg] at hsrc; cases hsrc
              | some o =>
                rw [List.getD_eq_getElem?_getD, hg] at hsrc
                exact hsrc ▸ List.mem_of_getElem? hg
            have hq_le : (encBFEntry (some q)).length ≤ (encBFTable p.1.2).length :=
              length_le_encList_of_mem encBFEntry hq_mem
            have he_mem : pair.1 ∈ p.1.1.edges := by
              have h1 : pair.1 = p.1.1.edges[j]'hj := (congrArg Prod.fst hpair_eq).symm
              rw [h1]; exact List.getElem_mem hj
            have he_le : (encWDigraphEdge pair.1).length ≤
                (encList encWDigraphEdge p.1.1.edges).length :=
              length_le_encList_of_mem encWDigraphEdge he_mem
            have hw_le : (encNat pair.1.weight).length ≤ (encWDigraphEdge pair.1).length :=
              encWDigraphEdge_weight_length_le pair.1
            have hidx_le : pair.2 ≤ (encList encWDigraphEdge p.1.1.edges).length := by
              have h2 : pair.2 = j := (congrArg Prod.snd hpair_eq).symm
              have hlen_le := length_le_length_encList encWDigraphEdge p.1.1.edges
              omega
            have hadd_len : (encNat (q.1 + pair.1.weight)).length ≤
                (encNat q.1).length + (encNat pair.1.weight).length + 1 := by
              simp only [encNat_apply, Nat.size_eq_bits_len]
              exact Nat.size_add_le q.1 pair.1.weight
            have hD_le := (encWDigraph_edges_length_le p.1.1).trans
              ((length_le_encPair_left encWDigraph encBFTable p.1).trans
                (length_le_encPair_left (encPair encWDigraph encBFTable) encUnary p))
            have hT_le := (length_le_encPair_right encWDigraph encBFTable p.1).trans
              (length_le_encPair_left (encPair encWDigraph encBFTable) encUnary p)
            have hq1_le : (encNat q.1).length ≤ (encBFEntry (some q)).length := by
              have := length_le_encPair_left encNat encEdgeList q
              simp only [encBFEntry, encOption_some, List.length_cons]
              omega
            have hq2_le : (encEdgeList q.2).length ≤ (encBFEntry (some q)).length := by
              have := length_le_encPair_right encNat encEdgeList q
              simp only [encBFEntry, encOption_some, List.length_cons]
              omega
            have hcons_le : (encEdgeList (pair.2 :: q.2)).length ≤
                2 * pair.2 + 2 + (encEdgeList q.2).length :=
              length_encEdgeList_cons_le pair.2 q.2
            have hpair_le : (encPair encNat encEdgeList
                (q.1 + pair.1.weight, pair.2 :: q.2)).length ≤
                2 * (encNat (q.1 + pair.1.weight)).length + 2 +
                  (encEdgeList (pair.2 :: q.2)).length := by
              enc_len
            simp only [encBFEntry, encOption_some, List.length_cons]
            dsimp only [boundFn, encIn]
            omega
    · exact hacc

/-- Polynomial-time certificate for `bfRound`. -/
private theorem computableInPolyTime_bfRound :
    ComputableInPolyTime (fun p : WDigraph × List (Option (ℕ × List ℕ)) => bfRound p.1 p.2)
      (encPair encWDigraph encBFTable) encBFTable := by
  unfold bfRound
  have hrange : ComputableInPolyTime
      (fun p : WDigraph × List (Option (ℕ × List ℕ)) => List.range p.1.numVerts)
      (encPair encWDigraph encBFTable) (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (encWDigraph_numVerts_polyTime (fst encWDigraph encBFTable))
  exact mapWith computableInPolyTime_bfRelaxVert id' hrange

/-- Factored polynomial length bound on any sound Bellman–Ford table at round `k ≤ D.numVerts`. -/
private theorem length_encBFTable_le_of_bfSound {D : WDigraph} {s k L : ℕ}
    {table : List (Option (ℕ × List ℕ))}
    (hD_le : (encWDigraph D).length ≤ L) (hk : k ≤ D.numVerts)
    (hsound : BFSound D s k table) :
    (encBFTable table).length ≤ (L + 1) * (8 * (L + 1) ^ 2 + 16) := by
  have hn_le : D.numVerts ≤ L := by
    have := encWDigraph_numVerts_length_le D
    simp only [encUnary_apply, List.length_replicate] at this
    omega
  have hm_le : D.edges.length ≤ L := by
    have h1 := length_le_length_encList encWDigraphEdge D.edges
    have h2 := encWDigraph_edges_length_le D
    omega
  have hentry : ∀ o ∈ table, (encBFEntry o).length ≤ 4 * (L + 1) ^ 2 + 6 := by
    intro o ho
    cases o with
    | none => simp [encBFEntry]
    | some z =>
      obtain ⟨v, hv, hget⟩ := List.getElem_of_mem ho
      have hv_lt : v < D.numVerts := by rw [← hsound.1]; exact hv
      have hgetD : table.getD v none = some z := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, hget]; rfl
      obtain ⟨hwalk, hwt, hplen⟩ := hsound.2 v hv_lt z.1 z.2 hgetD
      have hsum_eq : D.walkWeight z.2.reverse =
          (z.2.reverse.map fun idx => (D.edges.getD idx defaultWEdge).weight).sum := by
        clear hwalk hwt hplen
        induction z.2.reverse with
        | nil => simp
        | cons a t iht => simp [iht]
      have hmem_sz : ∀ w ∈ z.2.reverse.map (fun idx => (D.edges.getD idx defaultWEdge).weight),
          w.size ≤ L := by
        intro w hw
        obtain ⟨idx, hidx_mem, rfl⟩ := List.mem_map.1 hw
        have hidx_lt := hwalk.mem_lt hidx_mem
        have hget_e : D.edges.getD idx defaultWEdge = D.edges[idx] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt]; rfl
        rw [hget_e]
        have h1 := encWDigraphEdge_weight_length_le (D.edges[idx]'hidx_lt)
        have h2 := length_le_encList_of_mem encWDigraphEdge (List.getElem_mem hidx_lt)
        have h3 := encWDigraph_edges_length_le D
        simp only [encNat_apply, Nat.size_eq_bits_len] at h1
        omega
      have hz1_le : (encNat z.1).length ≤ 2 * L := by
        simp only [encNat_apply, Nat.size_eq_bits_len]
        rw [← hwt, hsum_eq]
        have hsz := Nat.size_sum_le hmem_sz
        rw [List.length_map, List.length_reverse] at hsz
        have hle_sz : z.2.length.size ≤ L.size := Nat.size_le_size (by omega)
        have hL_sz : L.size ≤ L := Nat.size_le_self L
        omega
      have hz2_le : (encEdgeList z.2).length ≤ (L + 1) * (2 * L + 2) := by
        have h1 := length_encList_le encUnary z.2 (b := L) fun idx hidx => by
          have hlt := hwalk.mem_lt (List.mem_reverse.2 hidx)
          simp only [encUnary_apply, List.length_replicate]
          omega
        calc
          (encEdgeList z.2).length ≤ z.2.length * (2 * L + 1) := h1
          _ ≤ (L + 1) * (2 * L + 2) := Nat.mul_le_mul (by omega) (by omega)
      have hpair_le : (encPair encNat encEdgeList z).length ≤
          2 * (encNat z.1).length + 2 + (encEdgeList z.2).length := by
        enc_len
      simp only [encBFEntry, encOption_some, List.length_cons]
      have hsq : 4 * L + (L + 1) * (2 * L + 2) + 3 ≤ 4 * (L + 1) ^ 2 + 6 := by nlinarith
      omega
  have htab_le := length_encList_le encBFEntry table (b := 4 * (L + 1) ^ 2 + 6) hentry
  rw [hsound.1] at htab_le
  calc
    (encBFTable table).length ≤ D.numVerts * (2 * (4 * (L + 1) ^ 2 + 6) + 1) := htab_le
    _ ≤ (L + 1) * (8 * (L + 1) ^ 2 + 16) := by
      have h1 : D.numVerts ≤ L + 1 := by omega
      have h2 : 2 * (4 * (L + 1) ^ 2 + 6) + 1 ≤ 8 * (L + 1) ^ 2 + 16 := by omega
      exact Nat.mul_le_mul h1 h2

/-- Polynomial-time certificate for `bfSolve`. -/
theorem computableInPolyTime_bfSolve :
    ComputableInPolyTime (fun p : (WDigraph × ℕ) × ℕ => bfSolve p.1.1 p.1.2 p.2)
      (encPair (encPair encWDigraph encUnary) encUnary) encBFEntry := by
  unfold bfSolve
  let encIn := encPair (encPair encWDigraph encUnary) encUnary
  have hD : ComputableInPolyTime (fun p : (WDigraph × ℕ) × ℕ => p.1.1) encIn encWDigraph :=
    (fst encWDigraph encUnary).comp (fst _ _)
  have hs : ComputableInPolyTime (fun p : (WDigraph × ℕ) × ℕ => p.1.2) encIn encUnary :=
    (snd encWDigraph encUnary).comp (fst _ _)
  have ht : ComputableInPolyTime (fun p : (WDigraph × ℕ) × ℕ => p.2) encIn encUnary :=
    snd _ _
  have hcnt : ComputableInPolyTime (fun p : (WDigraph × ℕ) × ℕ => p.1.1.numVerts) encIn encUnary :=
    encWDigraph_numVerts_polyTime hD
  have hinit : ComputableInPolyTime (fun p : (WDigraph × ℕ) × ℕ => bfInit p.1.1 p.1.2)
      encIn encBFTable := by
    unfold bfInit
    have hrange := ComputableInPolyTime.range.comp hcnt
    have hf : ComputableInPolyTime
        (fun q : ((WDigraph × ℕ) × ℕ) × ℕ => if q.2 == q.1.1.2 then some (0, []) else none)
        (encPair encIn encUnary) encBFEntry :=
      ite' (unary_beq (snd _ _) (hs.comp (fst _ _))) (const (some (0, []))) (const none)
    exact mapWith hf id' hrange
  let B : ((WDigraph × ℕ) × ℕ) → ℕ :=
    fun p => ((encIn p).length + 1) * (8 * ((encIn p).length + 1) ^ 2 + 16)
  have hBpoly : PolyBounded (fun p => (encIn p).length) B :=
    (PolyBounded.self.add (.const 1)).mul
      (((PolyBounded.const 8).mul ((PolyBounded.self.add (.const 1)).pow 2)).add (.const 16))
  have hiter : ComputableInPolyTime
      (fun p : (WDigraph × ℕ) × ℕ => (bfRound p.1.1)^[p.1.1.numVerts] (bfInit p.1.1 p.1.2))
      encIn encBFTable := by
    refine iterateWith hD hcnt hinit computableInPolyTime_bfRound hBpoly ?_
    intro p k hk
    have hD_le : (encWDigraph p.1.1).length ≤ (encIn p).length :=
      (length_le_encPair_left encWDigraph encUnary p.1).trans
        (length_le_encPair_left (encPair encWDigraph encUnary) encUnary p)
    have hsound : BFSound p.1.1 p.1.2 k ((bfRound p.1.1)^[k] (bfInit p.1.1 p.1.2)) := by
      induction k with
      | zero => exact bfSound_init p.1.1 p.1.2
      | succ k' ih =>
        rw [Function.iterate_succ_apply']
        exact bfSound_round (ih (by omega))
    exact length_encBFTable_le_of_bfSound hD_le hk hsound
  exact listGetDWithInput hiter ht none

/-! ### Minimum-hop simple `st`-path extraction (for `AugInstance` initial subgraph `G₀`) -/

/-- Build unit-weight digraph from `A.zeroEdges` in `A.graph`. -/
def zeroSubgraphDigraph (A : AugInstance) : WDigraph where
  numVerts := A.graph.numVerts
  edges := A.zeroEdges.flatMap fun idx =>
    if idx < A.graph.edges.length then
      let e := A.graph.edges.getD idx defaultActEdge
      [⟨e.u, e.v, 1, idx⟩, ⟨e.v, e.u, 1, idx⟩]
    else []

/-- Extract a shortest (hence simple, duplicate-free) `st`-path from `A.zeroEdges`, returning
the list of vertex indices `[v₀ = s, v₁, ..., vₙ = t]` and traversed edge indices `[e₀, ..., eₙ₋₁]`,
or `none` if `s` cannot reach `t` in `G₀`. -/
def findSimplePath (A : AugInstance) : Option (List ℕ × List ℕ) :=
  let D := zeroSubgraphDigraph A
  (bfSolve D A.graph.s A.graph.t).map fun res =>
    let fwd := res.2.reverse
    let verts := D.walkVerts A.graph.s fwd
    let tags := fwd.map fun idx => (D.edges.getD idx defaultWEdge).tag
    (verts, tags)

/-- Every edge of `zeroSubgraphDigraph A` has weight `1` and corresponds to an edge in
`A.zeroEdges`. -/
theorem zeroSubgraphDigraph_edge_spec (A : AugInstance) {idx : ℕ}
    (hidx : idx < (zeroSubgraphDigraph A).edges.length) :
    let we := (zeroSubgraphDigraph A).edges[idx]
    we.weight = 1 ∧ we.tag ∈ A.zeroEdges ∧ we.tag < A.graph.edges.length ∧
      ((we.src = (A.graph.edges.getD we.tag defaultActEdge).u ∧
        we.dst = (A.graph.edges.getD we.tag defaultActEdge).v) ∨
       (we.src = (A.graph.edges.getD we.tag defaultActEdge).v ∧
        we.dst = (A.graph.edges.getD we.tag defaultActEdge).u)) := by
  set we := (zeroSubgraphDigraph A).edges[idx]
  have hmem : we ∈ (zeroSubgraphDigraph A).edges := List.getElem_mem hidx
  simp only [zeroSubgraphDigraph, List.mem_flatMap] at hmem
  obtain ⟨eidx, heidx_mem, hpair⟩ := hmem
  by_cases hlt : eidx < A.graph.edges.length
  · simp only [hlt, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hpair
    rcases hpair with h1 | h2
    · rw [h1]; exact ⟨rfl, heidx_mem, hlt, Or.inl ⟨rfl, rfl⟩⟩
    · rw [h2]; exact ⟨rfl, heidx_mem, hlt, Or.inr ⟨rfl, rfl⟩⟩
  · simp [hlt] at hpair

/-- Every valid directed walk in `zeroSubgraphDigraph A` has weight equal to its length. -/
theorem walkWeight_zeroSubgraphDigraph (A : AugInstance) {s t : ℕ} {l : List ℕ}
    (h : (zeroSubgraphDigraph A).IsDirWalk s t l) :
    (zeroSubgraphDigraph A).walkWeight l = l.length := by
  induction l generalizing s with
  | nil => simp
  | cons idx rest ih =>
    rcases h with ⟨hidx, _, _, _, hrest⟩
    have hget : (zeroSubgraphDigraph A).edges.getD idx defaultWEdge =
        (zeroSubgraphDigraph A).edges[idx] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; rfl
    rw [WDigraph.walkWeight_cons, hget, (zeroSubgraphDigraph_edge_spec A hidx).1, ih hrest]
    simp [Nat.add_comm]

/-- A valid walk in `A.graph.toGraph A.zeroSet` yields a valid directed walk in
`zeroSubgraphDigraph A`. -/
private theorem exists_dirWalk_zeroSubgraphDigraph {A : AugInstance}
    {x y : Fin A.graph.numVerts}
    (p : (A.graph.toGraph (A.zeroSet : Set (Fin A.graph.edges.length))).Walk x y) :
    ∃ l : List ℕ, (zeroSubgraphDigraph A).IsDirWalk x.val y.val l := by
  induction p with
  | @nil x => exact ⟨[], rfl, x.isLt⟩
  | @cons x z y e he p ih =>
    obtain ⟨l, hl⟩ := ih
    rw [ActivationInstance.toGraph_isLink_iff] at he
    have he_mem : e.val ∈ A.zeroEdges := (AugInstance.mem_zeroSet).1 he.1
    have hget : A.graph.edges.getD e.val defaultActEdge = A.graph.edges[e] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem e.isLt]; rfl
    have hwe_mem : (⟨x.val, z.val, 1, e.val⟩ : WDigraphEdge) ∈ (zeroSubgraphDigraph A).edges := by
      simp only [zeroSubgraphDigraph, List.mem_flatMap]
      refine ⟨e.val, he_mem, ?_⟩
      simp only [e.isLt, ↓reduceIte, hget, List.mem_cons, List.not_mem_nil, or_false]
      rcases he.2 with ⟨hx, hz⟩ | ⟨hx, hz⟩
      · left; ext <;> simp [hx, hz]
      · right; ext <;> simp [hx, hz]
    obtain ⟨idx, hidx, hwe_eq⟩ := List.getElem_of_mem hwe_mem
    refine ⟨idx :: l, hidx, ?_, ?_, ?_, ?_⟩
    · rw [hwe_eq]
    · rw [hwe_eq]; exact x.isLt
    · rw [hwe_eq]; exact z.isLt
    · rw [hwe_eq]; exact hl

/-- Correctness of `findSimplePath`: on any valid `AugInstance`, `findSimplePath A` returns
`some (verts, tags)` with `verts` duplicate-free, `verts.head? = some s`, `verts.getLast? = some t`,
`verts.length = tags.length + 1`, `tags.length ≥ 1`, and consecutive vertices linked by the
corresponding edge in `A.zeroEdges`. -/
theorem findSimplePath_spec {A : AugInstance} (hA : A.Valid) :
    ∃ verts tags, findSimplePath A = some (verts, tags) ∧
      verts.Nodup ∧ verts.length = tags.length + 1 ∧ 1 ≤ tags.length ∧
      verts.head? = some A.graph.s ∧ verts.getLast? = some A.graph.t ∧
      (∀ v ∈ verts, v < A.graph.numVerts) ∧
      (∀ idx ∈ tags, idx ∈ A.zeroEdges ∧ idx < A.graph.edges.length) ∧
      (∀ (k : ℕ) (hk : k < tags.length) (h1 : k < verts.length) (h2 : k + 1 < verts.length),
        let e := A.graph.edges.getD (tags[k]'hk) defaultActEdge
        let u := verts[k]'h1
        let w := verts[k + 1]'h2
        (u = e.u ∧ w = e.v) ∨ (u = e.v ∧ w = e.u)) := by
  obtain ⟨p, -⟩ := hA.initial_reachable.exists_isPath
  obtain ⟨l0, hl0⟩ := exists_dirWalk_zeroSubgraphDigraph p
  set D := zeroSubgraphDigraph A
  change D.IsDirWalk A.graph.s A.graph.t l0 at hl0
  obtain ⟨d, revPath, hbf, _⟩ := bfSolve_complete hl0
  obtain ⟨hwalk, hwt, _⟩ := bfSolve_sound hbf
  set fwd := revPath.reverse
  have hnod : (D.walkVerts A.graph.s fwd).Nodup := by
    by_contra hnot
    have hshort : ∀ {s' : ℕ} (w : List ℕ), D.IsDirWalk s' A.graph.t w →
        ¬ (D.walkVerts s' w).Nodup →
        ∃ w', D.IsDirWalk s' A.graph.t w' ∧ w'.length < w.length := by
      intro s' w hw hnn
      induction w generalizing s' with
      | nil => exact (hnn (by simp [WDigraph.walkVerts])).elim
      | cons i rest ih =>
        rcases hw with ⟨hi, hsrc, hsrc_lt, hdst_lt, hrest⟩
        have hg : D.edges.getD i defaultWEdge = D.edges[i] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
        simp only [WDigraph.walkVerts, hg, List.nodup_cons, not_and_or, not_not] at hnn
        rcases hnn with hmem | hnn_rest
        · obtain ⟨l₁, l₂, hEq, -, h2⟩ := hrest.split_at_vert hmem
          refine ⟨l₂, h2, ?_⟩
          have : rest.length = l₁.length + l₂.length := by rw [hEq, List.length_append]
          simp; omega
        · obtain ⟨w', hw', hlt⟩ := ih hrest hnn_rest
          exact ⟨i :: w', ⟨hi, hsrc, hsrc_lt, hdst_lt, hw'⟩, by simp; omega⟩
    obtain ⟨w', hw', hlt⟩ := hshort fwd hwalk hnot
    obtain ⟨d', rp', hbf', hd'⟩ := bfSolve_complete hw'
    rw [hbf] at hbf'
    rcases Option.some.inj hbf' with ⟨rfl, rfl⟩
    rw [walkWeight_zeroSubgraphDigraph A hw'] at hd'
    rw [walkWeight_zeroSubgraphDigraph A hwalk] at hwt
    omega
  have hlen_pos : 1 ≤ fwd.length := by
    cases h : fwd with
    | nil =>
      rw [h] at hwalk
      exact (hA.graph_valid.s_ne_t hwalk.1).elim
    | cons _ _ => simp
  refine ⟨D.walkVerts A.graph.s fwd,
    fwd.map fun idx => (D.edges.getD idx defaultWEdge).tag, ?_, hnod, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [findSimplePath, D, fwd, hbf]
  · simp [D.length_walkVerts]
  · simpa using hlen_pos
  · cases fwd <;> simp [WDigraph.walkVerts]
  · have hlast : ∀ {a : ℕ} (w : List ℕ), D.IsDirWalk a A.graph.t w →
        (D.walkVerts a w).getLast? = some A.graph.t := by
      intro a w hw
      induction w generalizing a with
      | nil => rcases hw with ⟨rfl, _⟩; simp [WDigraph.walkVerts]
      | cons i rest ih =>
        rcases hw with ⟨hi, _, _, _, hrest⟩
        have hg : D.edges.getD i defaultWEdge = D.edges[i] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
        have hne : D.walkVerts D.edges[i].dst rest ≠ [] := by
          cases rest <;> simp [WDigraph.walkVerts]
        simp only [WDigraph.walkVerts, hg]
        cases htail : D.walkVerts D.edges[i].dst rest with
        | nil => exact (hne htail).elim
        | cons b bs =>
          have ih' := ih hrest
          rw [htail] at ih'
          simpa using ih'
    exact hlast fwd hwalk
  · exact hwalk.walkVerts_lt
  · intro idx hmem
    obtain ⟨i, hi_mem, rfl⟩ := List.mem_map.1 hmem
    have hi_lt := hwalk.mem_lt hi_mem
    have hg : D.edges.getD i defaultWEdge = D.edges[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]; rfl
    rw [hg]
    exact ⟨(zeroSubgraphDigraph_edge_spec A hi_lt).2.1,
      (zeroSubgraphDigraph_edge_spec A hi_lt).2.2.1⟩
  · intro k hk h1 h2
    rw [List.length_map] at hk
    have hconsec : ∀ {a : ℕ} (w : List ℕ) (j : ℕ) (hj : j < w.length)
        (hw : D.IsDirWalk a A.graph.t w),
        let idx := w[j]'hj
        let hidx := hw.mem_lt (List.getElem_mem hj)
        (D.walkVerts a w)[j]'(by rw [D.length_walkVerts]; omega) = D.edges[idx].src ∧
        (D.walkVerts a w)[j + 1]'(by rw [D.length_walkVerts]; omega) = D.edges[idx].dst := by
      intro a w
      induction w generalizing a with
      | nil => intro j hj _; simp at hj
      | cons i rest ih =>
        intro j hj hw
        rcases hw with ⟨hi, hsrc, _, _, hrest⟩
        have hg : D.edges.getD i defaultWEdge = D.edges[i] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
        cases j with
        | zero =>
          refine ⟨by simp [WDigraph.walkVerts, hsrc], ?_⟩
          cases rest with
          | nil => simp [WDigraph.walkVerts, hi]
          | cons i2 r2 => simp [WDigraph.walkVerts, hi]
        | succ j' =>
          have hj' : j' < rest.length := by simpa using hj
          simpa only [WDigraph.walkVerts, hg, List.getElem_cons_succ] using ih j' hj' hrest
    have hc := hconsec fwd k hk hwalk
    have hi_lt := hwalk.mem_lt (List.getElem_mem hk)
    have hg : D.edges.getD (fwd[k]'hk) defaultWEdge = D.edges[fwd[k]'hk] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]; rfl
    have hspec := (zeroSubgraphDigraph_edge_spec A hi_lt).2.2.2
    simp only [List.getElem_map, hg, hc.1, hc.2]
    exact hspec

/-- Polynomial-time certificate for `zeroSubgraphDigraph`. -/
theorem computableInPolyTime_zeroSubgraphDigraph :
    ComputableInPolyTime zeroSubgraphDigraph encAugInstance encWDigraph := by
  unfold zeroSubgraphDigraph
  have hnv : ComputableInPolyTime (fun A : AugInstance => A.graph.numVerts)
      encAugInstance encUnary :=
    encActivationInstance_numVerts_polyTime (encAugInstance_graph_polyTime id')
  have hedges : ComputableInPolyTime
      (fun A : AugInstance =>
        A.zeroEdges.flatMap fun idx =>
          if idx < A.graph.edges.length then
            let e := A.graph.edges.getD idx defaultActEdge
            [⟨e.u, e.v, 1, idx⟩, ⟨e.v, e.u, 1, idx⟩]
          else [])
      encAugInstance (encList encWDigraphEdge) := by
    have hbody : ComputableInPolyTime
        (fun p : AugInstance × ℕ =>
          if p.2 < p.1.graph.edges.length then
            let e := p.1.graph.edges.getD p.2 defaultActEdge
            [⟨e.u, e.v, 1, p.2⟩, ⟨e.v, e.u, 1, p.2⟩]
          else [])
        (encPair encAugInstance encUnary) (encList encWDigraphEdge) := by
      have hG := encAugInstance_graph_polyTime (fst encAugInstance encUnary)
      have hE := encActivationInstance_edges_polyTime hG
      have hidx := snd encAugInstance encUnary
      have hlt := unary_lt' hidx ((ComputableInPolyTime.length encActivationEdge).comp hE)
      have he := listGetDWithInput hE hidx defaultActEdge
      have hu := encActivationEdge_u_polyTime he
      have hv := encActivationEdge_v_polyTime he
      have he1 := encWDigraphEdge_mk_polyTime hu hv (const 1) hidx
      have he2 := encWDigraphEdge_mk_polyTime hv hu (const 1) hidx
      have hlist2 := (ComputableInPolyTime.cons encWDigraphEdge).comp
        (he1.prod ((ComputableInPolyTime.cons encWDigraphEdge).comp (he2.prod (const []))))
      exact ite_decide hlt hlist2 (const [])
    exact flatMapWith hbody id' (encAugInstance_zeroEdges_polyTime id')
  exact encWDigraph_mk_polyTime hnv hedges

/-- Polynomial-time certificate for `WDigraph.walkVerts`. -/
theorem computableInPolyTime_walkVerts :
    ComputableInPolyTime (fun p : (WDigraph × ℕ) × List ℕ => p.1.1.walkVerts p.1.2 p.2)
      (encPair (encPair encWDigraph encUnary) encEdgeList) encEdgeList := by
  have heq : ∀ (D : WDigraph) (s : ℕ) (l : List ℕ),
      D.walkVerts s l = s :: l.map fun idx => (D.edges.getD idx defaultWEdge).dst := by
    intro D s l
    induction l generalizing s with
    | nil => rfl
    | cons idx rest ih => simp [WDigraph.walkVerts, ih]
  have hfn : ComputableInPolyTime
      (fun p : (WDigraph × ℕ) × List ℕ =>
        p.1.2 :: p.2.map fun idx => (p.1.1.edges.getD idx defaultWEdge).dst)
      (encPair (encPair encWDigraph encUnary) encEdgeList) encEdgeList := by
    let encIn := encPair (encPair encWDigraph encUnary) encEdgeList
    have hD' : ComputableInPolyTime (fun p : (WDigraph × ℕ) × List ℕ => p.1.1) encIn encWDigraph :=
      (fst encWDigraph encUnary).comp (fst _ _)
    have hs : ComputableInPolyTime (fun p : (WDigraph × ℕ) × List ℕ => p.1.2) encIn encUnary :=
      (snd encWDigraph encUnary).comp (fst _ _)
    have hl : ComputableInPolyTime (fun p : (WDigraph × ℕ) × List ℕ => p.2) encIn encEdgeList :=
      snd _ _
    have hmap : ComputableInPolyTime
        (fun p : (WDigraph × ℕ) × List ℕ =>
          p.2.map fun idx => (p.1.1.edges.getD idx defaultWEdge).dst)
        encIn encEdgeList := by
      have hf : ComputableInPolyTime
          (fun q : WDigraph × ℕ => (q.1.edges.getD q.2 defaultWEdge).dst)
          (encPair encWDigraph encUnary) encUnary :=
        encWDigraphEdge_dst_polyTime
          (listGetDWithInput (encWDigraph_edges_polyTime (fst _ _)) (snd _ _) defaultWEdge)
      exact mapWith hf hD' hl
    exact (ComputableInPolyTime.cons encUnary).comp (hs.prod hmap)
  convert hfn using 1
  funext p
  exact heq p.1.1 p.1.2 p.2

/-- Polynomial-time certificate for `findSimplePath`. -/
theorem computableInPolyTime_findSimplePath :
    ComputableInPolyTime findSimplePath encAugInstance
      (encOption (encPair encEdgeList encEdgeList)) := by
  unfold findSimplePath
  have hD := computableInPolyTime_zeroSubgraphDigraph
  have hs := encActivationInstance_s_polyTime (encAugInstance_graph_polyTime id')
  have ht := encActivationInstance_t_polyTime (encAugInstance_graph_polyTime id')
  have hbf := computableInPolyTime_bfSolve.comp ((hD.prod hs).prod ht)
  have hbody : ComputableInPolyTime
      (fun q : AugInstance × (ℕ × List ℕ) =>
        let D := zeroSubgraphDigraph q.1
        let fwd := q.2.2.reverse
        let verts := D.walkVerts q.1.graph.s fwd
        let tags := fwd.map fun idx => (D.edges.getD idx defaultWEdge).tag
        (verts, tags))
      (encPair encAugInstance (encPair encNat encEdgeList))
      (encPair encEdgeList encEdgeList) := by
    let encQ := encPair encAugInstance (encPair encNat encEdgeList)
    have hq1 := fst encAugInstance (encPair encNat encEdgeList)
    have hq2 := snd encAugInstance (encPair encNat encEdgeList)
    have hDq := hD.comp hq1
    have hsq := hs.comp hq1
    have hfwd := (ComputableInPolyTime.listReverse encUnary).comp
      ((snd encNat encEdgeList).comp hq2)
    have hverts := computableInPolyTime_walkVerts.comp ((hDq.prod hsq).prod hfwd)
    have htags : ComputableInPolyTime
        (fun q : AugInstance × (ℕ × List ℕ) =>
          q.2.2.reverse.map fun idx =>
            ((zeroSubgraphDigraph q.1).edges.getD idx defaultWEdge).tag)
        encQ encEdgeList := by
      have hf : ComputableInPolyTime
          (fun r : WDigraph × ℕ => (r.1.edges.getD r.2 defaultWEdge).tag)
          (encPair encWDigraph encUnary) encUnary :=
        encWDigraphEdge_tag_polyTime
          (listGetDWithInput (encWDigraph_edges_polyTime (fst _ _)) (snd _ _) defaultWEdge)
      exact mapWith hf hDq hfwd
    exact hverts.prod htags
  exact optionMapWithInput hbf hbody

end Papers.arxiv_2307_12646
