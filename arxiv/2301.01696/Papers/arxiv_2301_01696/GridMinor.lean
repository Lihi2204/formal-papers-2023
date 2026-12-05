module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
public import Papers.arxiv_2301_01696.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Linarith

/-!
# Grid-Minor Reductions from `⊕Clique` to `⊕cp-Hom`

This module formalizes the exact (parsimonious) 1-query reduction from `k`-clique counting to
colour-preserving homomorphism counting `⊕cp-Hom(Q)` for any pattern graph `Q` equipped with a
`k × k` grid-minor certificate (`GridMinorCert`), together with the Turing-machine simulation bridge
that turns any computable family of valid `k × k` grid-minor certificates in a graph class `𝒬` into
a parameterised reduction `⊕Clique ≤^{fpt}_T ⊕cp-Hom(𝒬)`.

## Main definitions

* `Papers.arxiv_2301_01696.GridMinorCert`, `GridMinorCert.IsValid`: certificate of a `k × k`
  grid minor model inside a pattern graph `Q`.
* `Papers.arxiv_2301_01696.gridMinorHost`: exact 1-query `CpHomInstance` whose colour-preserving
  homomorphisms from `(Q, id_Q)` are in 1-to-1 bijection with `k`-cliques of `G`.
* `Papers.arxiv_2301_01696.graphDecoder`, `gridMinorCertDecoder`: strict polynomial-time decoders.
* `Papers.arxiv_2301_01696.rectGrid`, `hexWall`, `torusGrid`, `completeBipartite`: explicit
  constant-degree grid-minor families and complete bipartite graphs used throughout Sections 3–4.

## Main results

* `Papers.arxiv_2301_01696.colHomCount_gridMinorHost`: exact bijection
  `#Hom((Q, id_Q) → gridMinorHost c G) = #Sub(K_k → G)`.
* `Papers.arxiv_2301_01696.parityW1Hard_parityCpHom_of_gridMinorFamily`: any computable family
  of `k × k` grid-minor certificates in `𝒬` (for `k ≥ 2`) implies `⊕W[1]`-hardness of `⊕cp-Hom(𝒬)`.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### Strict Polynomial-Time Decoders for `Graph` and `GridMinorCert` -/

section Decoders

/-- Strict polynomial-time partial decoder for `Cslib.Complexity.Graph`. -/
def graphDecoder : PartialDecoder encGraph :=
  let dNat : PartialDecoder encNat := PartialDecoder.ofDecoder Decoder.nat
  let dFields : PartialDecoder encGraphFields :=
    PartialDecoder.pair (PartialDecoder.list dNat)
      (PartialDecoder.list (PartialDecoder.pair dNat dNat))
  PartialDecoder.checked
    (fun w => (dFields.decode w).map fun p => Graph.mk p.1 p.2)
    (fun G => by
      change (dFields.decode (encGraphFields (G.vertices, G.edges))).map
        (fun p => Graph.mk p.1 p.2) = some G
      rw [dFields.decode_enc]
      rfl)
    (dFields.computable.optionMapWithInput
      (encGraph_mk_polyTime
        ((ComputableInPolyTime.fst (encList encNat) (encList (encPair encNat encNat))).comp
          (ComputableInPolyTime.snd encBits encGraphFields))
        ((ComputableInPolyTime.snd (encList encNat) (encList (encPair encNat encNat))).comp
          (ComputableInPolyTime.snd encBits encGraphFields))))

/-- A certificate of a `k × k` grid minor model inside `pattern`: `cell` lists pairs `(q, (i, j))`
assigning pattern vertex `q ∈ pattern.vertices` to grid bag `B(i, j)` (`i, j < k`). -/
@[ext]
structure GridMinorCert where
  /-- The pattern graph `Q`. -/
  pattern : Graph
  /-- Side length `k` of the `k × k` grid minor. -/
  k : ℕ
  /-- Bag assignment `(q, (i, j))` for vertices `q` participating in the grid minor model. -/
  cell : List (ℕ × (ℕ × ℕ))
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `GridMinorCert`. -/
enc_structure encGridMinorCert : GridMinorCert where
  pattern : encGraph,
  k : encNat,
  cell : (encList (encPair encNat (encPair encNat encNat)))

attribute [local fun_prop] encGridMinorCert_pattern_polyTime
  encGridMinorCert_k_polyTime encGridMinorCert_cell_polyTime encGridMinorCert_mk_polyTime

/-- Strict polynomial-time partial decoder for `GridMinorCert`. -/
def gridMinorCertDecoder : PartialDecoder encGridMinorCert :=
  let dNat : PartialDecoder encNat := PartialDecoder.ofDecoder Decoder.nat
  let dCell : PartialDecoder (encList (encPair encNat (encPair encNat encNat))) :=
    PartialDecoder.list (PartialDecoder.pair dNat (PartialDecoder.pair dNat dNat))
  let dFields : PartialDecoder encGridMinorCertFields :=
    PartialDecoder.pair graphDecoder (PartialDecoder.pair dNat dCell)
  PartialDecoder.checked
    (fun w => (dFields.decode w).map fun p => GridMinorCert.mk p.1 p.2.1 p.2.2)
    (fun c => by
      change (dFields.decode (encGridMinorCertFields (c.pattern, c.k, c.cell))).map
        (fun p => GridMinorCert.mk p.1 p.2.1 p.2.2) = some c
      rw [dFields.decode_enc]
      rfl)
    (by
      let encC := encList (encPair encNat (encPair encNat encNat))
      let encKC := encPair encNat encC
      have hp : ComputableInPolyTime
          (fun x : List Bool × (Graph × (ℕ × List (ℕ × (ℕ × ℕ)))) => x.2.1)
          (encPair encBits encGridMinorCertFields) encGraph :=
        (ComputableInPolyTime.fst encGraph encKC).comp
          (ComputableInPolyTime.snd encBits encGridMinorCertFields)
      have hkc : ComputableInPolyTime
          (fun x : List Bool × (Graph × (ℕ × List (ℕ × (ℕ × ℕ)))) => x.2.2)
          (encPair encBits encGridMinorCertFields) encKC :=
        (ComputableInPolyTime.snd encGraph encKC).comp
          (ComputableInPolyTime.snd encBits encGridMinorCertFields)
      have hk : ComputableInPolyTime
          (fun x : List Bool × (Graph × (ℕ × List (ℕ × (ℕ × ℕ)))) => x.2.2.1)
          (encPair encBits encGridMinorCertFields) encNat :=
        (ComputableInPolyTime.fst encNat encC).comp hkc
      have hc : ComputableInPolyTime
          (fun x : List Bool × (Graph × (ℕ × List (ℕ × (ℕ × ℕ)))) => x.2.2.2)
          (encPair encBits encGridMinorCertFields) encC :=
        (ComputableInPolyTime.snd encNat encC).comp hkc
      exact dFields.computable.optionMapWithInput (encGridMinorCert_mk_polyTime hp hk hc))

end Decoders

/-! ### Grid-Minor Certificates and Bag Lookup Primitives -/

section GridMinorCertDefs

/-- Boolean test checking whether vertex `q` belongs to some bag of `cell`. -/
@[expose]
def inBag (cell : List (ℕ × (ℕ × ℕ))) (q : ℕ) : Bool :=
  decide (q ∈ cell.map Prod.fst)

/-- Grid coordinates `(i, j)` assigned to vertex `q` in `cell` (or `(0, 0)` if absent). -/
@[expose]
def cellCoord (cell : List (ℕ × (ℕ × ℕ))) (q : ℕ) : ℕ × ℕ :=
  cell.foldl (fun acc e => if e.1 = q then e.2 else acc) (0, 0)

theorem inBag_eq_true_iff (cell : List (ℕ × (ℕ × ℕ))) (q : ℕ) :
    inBag cell q = true ↔ ∃ p, (q, p) ∈ cell := by
  simp only [inBag, decide_eq_true_eq, List.mem_map]
  constructor
  · rintro ⟨⟨a, p⟩, hab, rfl⟩; exact ⟨p, hab⟩
  · rintro ⟨p, hp⟩; exact ⟨(q, p), hp, rfl⟩

theorem cellCoord_eq_of_mem {cell : List (ℕ × (ℕ × ℕ))}
    (hnodup : (cell.map Prod.fst).Nodup) {q : ℕ} {p : ℕ × ℕ} (hmem : (q, p) ∈ cell) :
    cellCoord cell q = p := by
  have hgen : ∀ (l : List (ℕ × (ℕ × ℕ))) (acc : ℕ × ℕ),
      (l.map Prod.fst).Nodup →
      ((q, p) ∈ l → l.foldl (fun a e => if e.1 = q then e.2 else a) acc = p) ∧
      (q ∉ l.map Prod.fst → l.foldl (fun a e => if e.1 = q then e.2 else a) acc = acc) := by
    intro l
    induction l with
    | nil => intro acc _; exact ⟨(fun h => nomatch h), (fun _ => rfl)⟩
    | cons x xs ih =>
      intro acc hnd
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases hnd with ⟨hxnot, hxsnd⟩
      constructor
      · intro hqp
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hqp with rfl | htail
        · simp only [↓reduceIte]
          exact (ih p hxsnd).2 hxnot
        · have hne : x.1 ≠ q := fun heq => hxnot (heq ▸ List.mem_map_of_mem htail)
          simp only [hne, ↓reduceIte]
          exact (ih acc hxsnd).1 htail
      · intro hnot
        simp only [List.map_cons, List.mem_cons, not_or] at hnot
        simp only [List.foldl_cons, Ne.symm hnot.1, ↓reduceIte]
        exact (ih acc hxsnd).2 hnot.2
  exact (hgen cell (0, 0) hnodup).1 hmem

/-- Validity of a `k × k` grid-minor certificate: `k ≥ 2`, disjoint nonempty connected bags
`B(i, j) ⊆ V(Q)` (`i, j < k`), and at least one edge of `Q` between horizontally and vertically
adjacent bags. -/
@[expose]
def GridMinorCert.IsValid (c : GridMinorCert) : Prop :=
  2 ≤ c.k ∧
  (c.cell.map Prod.fst).Nodup ∧
  (∀ e ∈ c.cell, e.1 ∈ c.pattern.vertices ∧ e.2.1 < c.k ∧ e.2.2 < c.k) ∧
  (∀ i j, i < c.k → j < c.k → ∃ q, (q, (i, j)) ∈ c.cell) ∧
  (∀ i j q₁ q₂ (h₁ : (q₁, (i, j)) ∈ c.cell) (h₂ : (q₂, (i, j)) ∈ c.cell)
      (hv₁ : q₁ ∈ c.pattern.vertices) (hv₂ : q₂ ∈ c.pattern.vertices),
    (c.pattern.induced.induce {v | (v.1, (i, j)) ∈ c.cell}).Reachable
      ⟨⟨q₁, hv₁⟩, h₁⟩ ⟨⟨q₂, hv₂⟩, h₂⟩) ∧
  (∀ i j, i < c.k → j + 1 < c.k →
    ∃ q₁ q₂, (q₁, (i, j)) ∈ c.cell ∧ (q₂, (i, j + 1)) ∈ c.cell ∧
      c.pattern.toSimpleGraph.Adj q₁ q₂) ∧
  (∀ i j, i + 1 < c.k → j < c.k →
    ∃ q₁ q₂, (q₁, (i, j)) ∈ c.cell ∧ (q₂, (i + 1, j)) ∈ c.cell ∧
      c.pattern.toSimpleGraph.Adj q₁ q₂)

/-- Every bag vertex of a valid `k × k` grid-minor certificate (`k ≥ 2`) has at least one neighbor
in `c.pattern`. -/
theorem GridMinorCert.IsValid.exists_adj_of_mem {c : GridMinorCert} (hc : c.IsValid)
    {q i j : ℕ} (hq : (q, (i, j)) ∈ c.cell) :
    ∃ q' ∈ c.pattern.vertices, c.pattern.toSimpleGraph.Adj q q' := by
  rcases hc with ⟨hk2, hnodup, hbounds, _, hconn, hhoriz, _⟩
  have hqv : q ∈ c.pattern.vertices := (hbounds (q, (i, j)) hq).1
  have hi : i < c.k := (hbounds (q, (i, j)) hq).2.1
  have hj : j < c.k := (hbounds (q, (i, j)) hq).2.2
  have hstep : ∀ q₁ q₂ (hq₁ : (q₁, (i, j)) ∈ c.cell) (hq₂ : (q₂, (i, j)) ∈ c.cell),
      q₁ ≠ q₂ → ∃ q' ∈ c.pattern.vertices, c.pattern.toSimpleGraph.Adj q₁ q' := by
    intro q₁ q₂ hq₁ hq₂ hne
    have hreach := hconn i j q₁ q₂ hq₁ hq₂ (hbounds _ hq₁).1 (hbounds _ hq₂).1
    rcases hreach with ⟨w⟩
    cases w with
    | nil => exact absurd rfl hne
    | @cons u v _ hadj _ => exact ⟨v.1.1, v.1.2, hadj⟩
  by_cases hj1 : j + 1 < c.k
  · rcases hhoriz i j hi hj1 with ⟨q₁, q₂, hq₁, hq₂, hadj⟩
    by_cases heq : q = q₁
    · subst heq; exact ⟨q₂, (hbounds _ hq₂).1, hadj⟩
    · exact hstep q q₁ hq hq₁ heq
  · have hjpos : 1 ≤ j := by omega
    rcases hhoriz i (j - 1) hi (by omega) with ⟨q₁, q₂, hq₁, hq₂, hadj⟩
    have hq₂' : (q₂, (i, j)) ∈ c.cell := by
      have : j - 1 + 1 = j := by omega
      rwa [this] at hq₂
    by_cases heq : q = q₂
    · subst heq; exact ⟨q₁, (hbounds _ hq₁).1, hadj.symm⟩
    · exact hstep q q₂ hq hq₂' heq

end GridMinorCertDefs

/-! ### Exact 1-Query Host Construction (`gridMinorHost`) -/

section GridMinorHost

/-- Pair-validity predicate for a regular copy `(u, v)` at grid cell `(i, j)`. -/
@[expose]
def gridPairValid (G : Graph) (gs : List ℕ) (i j u v : ℕ) : Bool :=
  (decide (i = j) && decide (u = v)) ||
  (decide (i < j) && decide (u < v) && G.adjBool (gs.getD u 0) (gs.getD v 0)) ||
  (decide (j < i) && decide (v < u) && G.adjBool (gs.getD v 0) (gs.getD u 0))

theorem gridPairValid_def (G : Graph) (gs : List ℕ) (i j u v : ℕ) :
    gridPairValid G gs i j u v = (
      (decide (i = j) && decide (u = v)) ||
      (decide (i < j) && decide (u < v) && G.adjBool (gs.getD u 0) (gs.getD v 0)) ||
      (decide (j < i) && decide (v < u) && G.adjBool (gs.getD v 0) (gs.getD u 0))) := rfl

/-- Edge compatibility between regular copies `(u₁, v₁)` at `(i₁, j₁)` and `(u₂, v₂)` at
`(i₂, j₂)`: coordinates along shared grid row or column must match. -/
@[expose]
def gridEdgeCompat (i₁ j₁ i₂ j₂ u₁ v₁ u₂ v₂ : ℕ) : Bool :=
  (!decide (i₁ = i₂) || decide (u₁ = u₂)) && (!decide (j₁ = j₂) || decide (v₁ = v₂))

/-- Vertex-colour pairs `(vid, q)` of `gridMinorHost c G`. -/
@[expose]
def gridMinorHostVertsWithCol (c : GridMinorCert) (G : Graph) : List (ℕ × ℕ) :=
  let qs := c.pattern.distinctVertices
  let gs := G.distinctVertices
  let n := gs.length
  let stride := n * n + 2
  (List.range qs.length).flatMap fun idx =>
    let q := qs.getD idx 0
    if inBag c.cell q then
      let ij := cellCoord c.cell q
      ((List.range n).flatMap fun u =>
        ((List.range n).filter fun v => gridPairValid G gs ij.1 ij.2 u v).map fun v =>
          (idx * stride + u * n + v, q)) ++ [(idx * stride + n * n + 1, q)]
    else
      [(idx * stride + n * n, q)]

/-- Edge list of `gridMinorHost c G`. -/
@[expose]
def gridMinorHostEdges (c : GridMinorCert) (G : Graph) : List (ℕ × ℕ) :=
  let qs := c.pattern.distinctVertices
  let gs := G.distinctVertices
  let n := gs.length
  let stride := n * n + 2
  (List.range qs.length).flatMap fun idx₁ =>
    let q₁ := qs.getD idx₁ 0
    (List.range qs.length).flatMap fun idx₂ =>
      let q₂ := qs.getD idx₂ 0
      if decide (idx₁ < idx₂) && c.pattern.adjBool q₁ q₂ then
        if inBag c.cell q₁ then
          let ij₁ := cellCoord c.cell q₁
          if inBag c.cell q₂ then
            let ij₂ := cellCoord c.cell q₂
            (List.range n).flatMap fun u₁ =>
              ((List.range n).filter fun v₁ => gridPairValid G gs ij₁.1 ij₁.2 u₁ v₁).flatMap
                fun v₁ =>
                  (List.range n).flatMap fun u₂ =>
                    ((List.range n).filter fun v₂ =>
                      gridPairValid G gs ij₂.1 ij₂.2 u₂ v₂ &&
                        gridEdgeCompat ij₁.1 ij₁.2 ij₂.1 ij₂.2 u₁ v₁ u₂ v₂).map fun v₂ =>
                      (idx₁ * stride + u₁ * n + v₁, idx₂ * stride + u₂ * n + v₂)
          else
            (List.range n).flatMap fun u₁ =>
              ((List.range n).filter fun v₁ => gridPairValid G gs ij₁.1 ij₁.2 u₁ v₁).map fun v₁ =>
                (idx₁ * stride + u₁ * n + v₁, idx₂ * stride + n * n)
        else
          if inBag c.cell q₂ then
            let ij₂ := cellCoord c.cell q₂
            (List.range n).flatMap fun u₂ =>
              ((List.range n).filter fun v₂ => gridPairValid G gs ij₂.1 ij₂.2 u₂ v₂).map fun v₂ =>
                (idx₁ * stride + n * n, idx₂ * stride + u₂ * n + v₂)
          else
            [(idx₁ * stride + n * n, idx₂ * stride + n * n)]
      else []

/-- Exact 1-query `CpHomInstance` reducing `k`-clique counting in `G` to `⊕cp-Hom(c.pattern)`. -/
@[expose]
def gridMinorHost (c : GridMinorCert) (G : Graph) : CpHomInstance :=
  let vc := gridMinorHostVertsWithCol c G
  { pattern := c.pattern
    host := ⟨vc.map Prod.fst, gridMinorHostEdges c G⟩
    colList := vc.map Prod.snd }

/-! #### Structural Properties of `gridMinorHost` -/

private theorem gridMinorHost_id_inj {n idx₁ idx₂ off₁ off₂ : ℕ}
    (h₁ : off₁ < n * n + 2) (h₂ : off₂ < n * n + 2)
    (heq : idx₁ * (n * n + 2) + off₁ = idx₂ * (n * n + 2) + off₂) :
    idx₁ = idx₂ ∧ off₁ = off₂ := by
  have hpos : 0 < n * n + 2 := by omega
  have hq : idx₁ = idx₂ := by
    have := congrArg (· / (n * n + 2)) heq
    rw [mul_comm idx₁, mul_comm idx₂, Nat.mul_add_div hpos, Nat.mul_add_div hpos,
      Nat.div_eq_of_lt h₁, Nat.div_eq_of_lt h₂] at this
    omega
  subst hq
  exact ⟨rfl, by omega⟩

private theorem gridMinorHost_pair_inj {n u₁ v₁ u₂ v₂ : ℕ}
    (hv₁ : v₁ < n) (hv₂ : v₂ < n) (heq : u₁ * n + v₁ = u₂ * n + v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have hpos : 0 < n := by omega
  have hu : u₁ = u₂ := by
    have := congrArg (· / n) heq
    rw [mul_comm u₁, mul_comm u₂, Nat.mul_add_div hpos, Nat.mul_add_div hpos,
      Nat.div_eq_of_lt hv₁, Nat.div_eq_of_lt hv₂] at this
    omega
  subst hu
  exact ⟨rfl, by omega⟩

private theorem gridMinorHost_pair_lt_sq {n u v : ℕ} (hu : u < n) (hv : v < n) :
    u * n + v < n * n := by nlinarith

private theorem gridMinorHost_pair_lt_stride {n u v : ℕ} (hu : u < n) (hv : v < n) :
    u * n + v < n * n + 2 := by
  have := gridMinorHost_pair_lt_sq hu hv
  omega

private theorem mem_gridMinorHostVertsWithCol_iff (c : GridMinorCert) (G : Graph) (vid col : ℕ) :
    (vid, col) ∈ gridMinorHostVertsWithCol c G ↔
      ∃ idx < c.pattern.distinctVertices.length,
        let q := c.pattern.distinctVertices.getD idx 0
        let n := G.distinctVertices.length
        let stride := n * n + 2
        col = q ∧
        ((inBag c.cell q = true ∧
          ((∃ u < n, ∃ v < n,
            gridPairValid G G.distinctVertices (cellCoord c.cell q).1 (cellCoord c.cell q).2 u v =
              true ∧ vid = idx * stride + u * n + v) ∨
           vid = idx * stride + n * n + 1)) ∨
         (inBag c.cell q = false ∧ vid = idx * stride + n * n)) := by
  unfold gridMinorHostVertsWithCol
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨idx, hidx, hmem⟩
    refine ⟨idx, hidx, ?_⟩
    set q := c.pattern.distinctVertices.getD idx 0
    set n := G.distinctVertices.length
    set stride := n * n + 2
    by_cases hbag : inBag c.cell q = true
    · simp only [hbag, ↓reduceIte, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_filter, List.mem_range, List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨u, hu, v, ⟨hv, hval⟩, rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, Or.inl ⟨hbag, Or.inl ⟨u, hu, v, hv, hval, rfl⟩⟩⟩
      · exact ⟨rfl, Or.inl ⟨hbag, Or.inr rfl⟩⟩
    · have hbf : inBag c.cell q = false := Bool.eq_false_iff.mpr hbag
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      exact ⟨rfl, Or.inr ⟨hbf, rfl⟩⟩
  · rintro ⟨idx, hidx, rfl, hcases⟩
    refine ⟨idx, hidx, ?_⟩
    set q := c.pattern.distinctVertices.getD idx 0
    set n := G.distinctVertices.length
    set stride := n * n + 2
    rcases hcases with ⟨hbag, hreg | rfl⟩ | ⟨hbf, rfl⟩
    · simp only [hbag, ↓reduceIte, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_filter, List.mem_range, List.mem_singleton]
      rcases hreg with ⟨u, hu, v, hv, hval, rfl⟩
      exact Or.inl ⟨u, hu, v, ⟨hv, hval⟩, rfl⟩
    · simp [hbag]
    · simp only [hbf, Bool.false_eq_true, ↓reduceIte, List.mem_singleton]

private theorem gridMinorHostVertsWithCol_fst_unique (c : GridMinorCert) (G : Graph)
    {vid col₁ col₂ : ℕ}
    (h₁ : (vid, col₁) ∈ gridMinorHostVertsWithCol c G)
    (h₂ : (vid, col₂) ∈ gridMinorHostVertsWithCol c G) : col₁ = col₂ := by
  rw [mem_gridMinorHostVertsWithCol_iff] at h₁ h₂
  rcases h₁ with ⟨idx₁, _, rfl, hc₁⟩
  rcases h₂ with ⟨idx₂, _, rfl, hc₂⟩
  set n := G.distinctVertices.length
  have hoff : ∀ {idx : ℕ} {q : ℕ},
      ((inBag c.cell q = true ∧
        ((∃ u < n, ∃ v < n,
          gridPairValid G G.distinctVertices (cellCoord c.cell q).1 (cellCoord c.cell q).2 u v =
            true ∧ vid = idx * (n * n + 2) + u * n + v) ∨
         vid = idx * (n * n + 2) + n * n + 1)) ∨
       (inBag c.cell q = false ∧ vid = idx * (n * n + 2) + n * n)) →
      ∃ off < n * n + 2, vid = idx * (n * n + 2) + off := by
    rintro idx q (⟨_, ⟨u, hu, v, hv, _, hvid⟩ | hvid⟩ | ⟨_, hvid⟩)
    · exact ⟨u * n + v, gridMinorHost_pair_lt_stride hu hv, by omega⟩
    · exact ⟨n * n + 1, by omega, by omega⟩
    · exact ⟨n * n, by omega, hvid⟩
  rcases hoff hc₁ with ⟨off₁, ho₁, heq₁⟩
  rcases hoff hc₂ with ⟨off₂, ho₂, heq₂⟩
  have hidx := (gridMinorHost_id_inj ho₁ ho₂ (heq₁.symm.trans heq₂)).1
  subst hidx; rfl

private theorem lookupCol_gridMinorHost {c : GridMinorCert} {G : Graph} {vid col : ℕ}
    (hmem : (vid, col) ∈ gridMinorHostVertsWithCol c G) :
    lookupCol (gridMinorHost c G).host (gridMinorHost c G).colList vid = col := by
  simp only [lookupCol_def]; unfold gridMinorHost
  dsimp only
  set vc := gridMinorHostVertsWithCol c G
  have hmem_fst : vid ∈ vc.map Prod.fst := List.mem_map_of_mem hmem
  set i := (vc.map Prod.fst).idxOf vid
  have hi_lt : i < vc.length := by
    have := List.idxOf_lt_length_of_mem hmem_fst
    simpa [List.length_map] using this
  have hget_fst : (vc[i]'hi_lt).1 = vid := by
    have h := List.getElem_idxOf (xs := vc.map Prod.fst) (x := vid)
      (List.idxOf_lt_length_of_mem hmem_fst)
    rw [List.getElem_map] at h
    exact h
  have hpair_mem : (vid, (vc[i]'hi_lt).2) ∈ vc := by
    rw [← hget_fst]
    exact List.getElem_mem hi_lt
  have hcol_eq : (vc[i]'hi_lt).2 = col :=
    gridMinorHostVertsWithCol_fst_unique c G hpair_mem hmem
  have hgetD : (vc.map Prod.snd).getD i 0 = (vc[i]'hi_lt).2 := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simpa [List.length_map] using hi_lt)]
    simp
  rw [hgetD, hcol_eq]

private theorem mem_gridMinorHostEdges_spec {c : GridMinorCert} {G : Graph} {x y : ℕ}
    (hxy : (x, y) ∈ gridMinorHostEdges c G) :
    ∃ idx₁ idx₂, idx₁ < idx₂ ∧ idx₂ < c.pattern.distinctVertices.length ∧
      let q₁ := c.pattern.distinctVertices.getD idx₁ 0
      let q₂ := c.pattern.distinctVertices.getD idx₂ 0
      let n := G.distinctVertices.length
      let stride := n * n + 2
      c.pattern.toSimpleGraph.Adj q₁ q₂ ∧
      (x, q₁) ∈ gridMinorHostVertsWithCol c G ∧
      (y, q₂) ∈ gridMinorHostVertsWithCol c G ∧
      ((inBag c.cell q₁ = true ∧ inBag c.cell q₂ = true ∧
        ∃ u₁ < n, ∃ v₁ < n, ∃ u₂ < n, ∃ v₂ < n,
          x = idx₁ * stride + u₁ * n + v₁ ∧ y = idx₂ * stride + u₂ * n + v₂ ∧
          gridPairValid G G.distinctVertices (cellCoord c.cell q₁).1 (cellCoord c.cell q₁).2 u₁ v₁ =
            true ∧
          gridPairValid G G.distinctVertices (cellCoord c.cell q₂).1 (cellCoord c.cell q₂).2 u₂ v₂ =
            true ∧
          gridEdgeCompat (cellCoord c.cell q₁).1 (cellCoord c.cell q₁).2
            (cellCoord c.cell q₂).1 (cellCoord c.cell q₂).2 u₁ v₁ u₂ v₂ = true) ∨
       (inBag c.cell q₁ = true ∧ inBag c.cell q₂ = false ∧
        ∃ u₁ < n, ∃ v₁ < n,
          x = idx₁ * stride + u₁ * n + v₁ ∧ y = idx₂ * stride + n * n ∧
          gridPairValid G G.distinctVertices (cellCoord c.cell q₁).1 (cellCoord c.cell q₁).2 u₁ v₁ =
            true) ∨
       (inBag c.cell q₁ = false ∧ inBag c.cell q₂ = true ∧
        ∃ u₂ < n, ∃ v₂ < n,
          x = idx₁ * stride + n * n ∧ y = idx₂ * stride + u₂ * n + v₂ ∧
          gridPairValid G G.distinctVertices (cellCoord c.cell q₂).1 (cellCoord c.cell q₂).2 u₂ v₂ =
            true) ∨
       (inBag c.cell q₁ = false ∧ inBag c.cell q₂ = false ∧
        x = idx₁ * stride + n * n ∧ y = idx₂ * stride + n * n)) := by
  unfold gridMinorHostEdges at hxy
  simp only [List.mem_flatMap, List.mem_range] at hxy
  rcases hxy with ⟨idx₁, hidx₁, idx₂, hidx₂, hmem⟩
  set q₁ := c.pattern.distinctVertices.getD idx₁ 0
  set q₂ := c.pattern.distinctVertices.getD idx₂ 0
  set n := G.distinctVertices.length
  set stride := n * n + 2
  by_cases hcond : (decide (idx₁ < idx₂) && c.pattern.adjBool q₁ q₂) = true
  · simp only [hcond, ↓reduceIte] at hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨hlt, hadjB⟩
    have hadj : c.pattern.toSimpleGraph.Adj q₁ q₂ := by
      simpa [Graph.adjBool_eq_true_iff] using hadjB
    refine ⟨idx₁, idx₂, hlt, hidx₂, hadj, ?_⟩
    by_cases hb₁ : inBag c.cell q₁ = true
    · by_cases hb₂ : inBag c.cell q₂ = true
      · simp only [hb₁, hb₂, ↓reduceIte, List.mem_flatMap, List.mem_map, List.mem_filter,
          List.mem_range, Bool.and_eq_true, Prod.mk.injEq] at hmem
        rcases hmem with ⟨u₁, hu₁, v₁, ⟨hv₁, hp₁⟩, u₂, hu₂, v₂, ⟨hv₂, hp₂, hcomp⟩, rfl, rfl⟩
        refine ⟨?_, ?_, Or.inl ⟨hb₁, hb₂, u₁, hu₁, v₁, hv₁, u₂, hu₂, v₂, hv₂,
          rfl, rfl, hp₁, hp₂, hcomp⟩⟩
        · rw [mem_gridMinorHostVertsWithCol_iff]
          exact ⟨idx₁, hidx₁, rfl, Or.inl ⟨hb₁, Or.inl ⟨u₁, hu₁, v₁, hv₁, hp₁, rfl⟩⟩⟩
        · rw [mem_gridMinorHostVertsWithCol_iff]
          exact ⟨idx₂, hidx₂, rfl, Or.inl ⟨hb₂, Or.inl ⟨u₂, hu₂, v₂, hv₂, hp₂, rfl⟩⟩⟩
      · have hb₂f : inBag c.cell q₂ = false := Bool.eq_false_iff.mpr hb₂
        simp only [hb₁, hb₂f, ↓reduceIte, Bool.false_eq_true, List.mem_flatMap, List.mem_map,
          List.mem_filter, List.mem_range, Prod.mk.injEq] at hmem
        rcases hmem with ⟨u₁, hu₁, v₁, ⟨hv₁, hp₁⟩, rfl, rfl⟩
        refine ⟨?_, ?_, Or.inr (Or.inl ⟨hb₁, hb₂f, u₁, hu₁, v₁, hv₁, rfl, rfl, hp₁⟩)⟩
        · rw [mem_gridMinorHostVertsWithCol_iff]
          exact ⟨idx₁, hidx₁, rfl, Or.inl ⟨hb₁, Or.inl ⟨u₁, hu₁, v₁, hv₁, hp₁, rfl⟩⟩⟩
        · rw [mem_gridMinorHostVertsWithCol_iff]
          exact ⟨idx₂, hidx₂, rfl, Or.inr ⟨hb₂f, rfl⟩⟩
    · have hb₁f : inBag c.cell q₁ = false := Bool.eq_false_iff.mpr hb₁
      by_cases hb₂ : inBag c.cell q₂ = true
      · simp only [hb₁f, hb₂, ↓reduceIte, Bool.false_eq_true, List.mem_flatMap, List.mem_map,
          List.mem_filter, List.mem_range, Prod.mk.injEq] at hmem
        rcases hmem with ⟨u₂, hu₂, v₂, ⟨hv₂, hp₂⟩, rfl, rfl⟩
        refine ⟨?_, ?_, Or.inr (Or.inr (Or.inl ⟨hb₁f, hb₂, u₂, hu₂, v₂, hv₂, rfl, rfl, hp₂⟩))⟩
        · rw [mem_gridMinorHostVertsWithCol_iff]
          exact ⟨idx₁, hidx₁, rfl, Or.inr ⟨hb₁f, rfl⟩⟩
        · rw [mem_gridMinorHostVertsWithCol_iff]
          exact ⟨idx₂, hidx₂, rfl, Or.inl ⟨hb₂, Or.inl ⟨u₂, hu₂, v₂, hv₂, hp₂, rfl⟩⟩⟩
      · have hb₂f : inBag c.cell q₂ = false := Bool.eq_false_iff.mpr hb₂
        simp only [hb₁f, hb₂f, Bool.false_eq_true, ↓reduceIte, List.mem_singleton,
          Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩
        refine ⟨?_, ?_, Or.inr (Or.inr (Or.inr ⟨hb₁f, hb₂f, rfl, rfl⟩))⟩
        · rw [mem_gridMinorHostVertsWithCol_iff]
          exact ⟨idx₁, hidx₁, rfl, Or.inr ⟨hb₁f, rfl⟩⟩
        · rw [mem_gridMinorHostVertsWithCol_iff]
          exact ⟨idx₂, hidx₂, rfl, Or.inr ⟨hb₂f, rfl⟩⟩
  · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte,
      List.not_mem_nil] at hmem

/-- `gridMinorHost c G` is always a valid surjectively `c.pattern`-coloured `CpHomInstance`. -/
theorem gridMinorHost_validSurjective (c : GridMinorCert) (G : Graph) :
    (gridMinorHost c G).IsValidSurjective := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    change v ∈ (gridMinorHostVertsWithCol c G).map Prod.fst at hv
    rw [List.mem_map] at hv
    rcases hv with ⟨⟨v', col⟩, hmem, rfl⟩
    rw [lookupCol_gridMinorHost hmem]
    rw [mem_gridMinorHostVertsWithCol_iff] at hmem
    rcases hmem with ⟨idx, hidx, rfl, _⟩
    have hq : c.pattern.distinctVertices.getD idx 0 ∈ c.pattern.distinctVertices := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
      exact List.getElem_mem hidx
    exact Graph.mem_distinctVertices.mp hq
  · intro u v _ _ huv
    rcases huv with ⟨_, hmem | hmem⟩
    · rcases mem_gridMinorHostEdges_spec hmem with ⟨_, _, _, _, hadj, hu, hv, _⟩
      rw [lookupCol_gridMinorHost hu, lookupCol_gridMinorHost hv]
      exact hadj
    · rcases mem_gridMinorHostEdges_spec hmem with ⟨_, _, _, _, hadj, hv, hu, _⟩
      rw [lookupCol_gridMinorHost hu, lookupCol_gridMinorHost hv]
      exact hadj.symm
  · intro w hw
    have hw' : w ∈ c.pattern.distinctVertices := Graph.mem_distinctVertices.mpr hw
    set idx := c.pattern.distinctVertices.idxOf w
    have hidx : idx < c.pattern.distinctVertices.length := List.idxOf_lt_length_of_mem hw'
    have hget : c.pattern.distinctVertices.getD idx 0 = w := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
      simp [idx]
    set n := G.distinctVertices.length
    by_cases hbag : inBag c.cell w = true
    · refine ⟨idx * (n * n + 2) + n * n + 1, ?_, ?_⟩
      · have hpair : (idx * (n * n + 2) + n * n + 1, w) ∈ gridMinorHostVertsWithCol c G := by
          rw [mem_gridMinorHostVertsWithCol_iff]
          exact ⟨idx, hidx, hget.symm, Or.inl ⟨hget.symm ▸ hbag, Or.inr rfl⟩⟩
        exact List.mem_map_of_mem hpair
      · have hpair : (idx * (n * n + 2) + n * n + 1, w) ∈ gridMinorHostVertsWithCol c G := by
          rw [mem_gridMinorHostVertsWithCol_iff]
          exact ⟨idx, hidx, hget.symm, Or.inl ⟨hget.symm ▸ hbag, Or.inr rfl⟩⟩
        exact lookupCol_gridMinorHost hpair
    · have hbf : inBag c.cell w = false := Bool.eq_false_iff.mpr hbag
      have hpair : (idx * (n * n + 2) + n * n, w) ∈ gridMinorHostVertsWithCol c G := by
        rw [mem_gridMinorHostVertsWithCol_iff]
        exact ⟨idx, hidx, hget.symm, Or.inr ⟨hget.symm ▸ hbf, rfl⟩⟩
      exact ⟨idx * (n * n + 2) + n * n, List.mem_map_of_mem hpair, lookupCol_gridMinorHost hpair⟩

/-- Strictly increasing `k`-cliques in `G`: maps `ι : Fin k → Fin |V(G)|` that are strictly
increasing and map distinct indices to adjacent vertices of `G`. -/
@[expose]
def IncreasingCliques (k : ℕ) (G : Graph) : Type :=
  {ι : Fin k → Fin G.distinctVertices.length //
    ∀ i j : Fin k, i < j → ι i < ι j ∧ G.induced.Adj (G.vertexEquiv (ι i)) (G.vertexEquiv (ι j))}

/-- Equivalence between subgraph copies of `K_k` in `G.induced` and strictly increasing `k`-tuples
of pairwise-adjacent vertex indices in `G`. -/
noncomputable def subgraphCopiesTopEquivIncreasingCliques (k : ℕ) (G : Graph) :
    SubgraphCopies (⊤ : SimpleGraph (Fin k)) G.induced ≃ IncreasingCliques k G := by
  classical
  have hcard : ∀ S : G.induced.Subgraph, S ∈ SubgraphCopies (⊤ : SimpleGraph (Fin k)) G.induced →
      (Finset.univ.filter fun u : Fin G.distinctVertices.length =>
        G.vertexEquiv u ∈ S.verts).card = k := by
    intro S hS
    let e : (⊤ : SimpleGraph (Fin k)) ≃g S.coe := (Classical.choice hS).symm
    have hbij : (Finset.univ.filter fun u : Fin G.distinctVertices.length =>
        G.vertexEquiv u ∈ S.verts).card = Fintype.card S.verts := by
      rw [← Fintype.card_coe]
      refine Fintype.card_of_bijective (f := fun x :
          (Finset.univ.filter fun u : Fin G.distinctVertices.length =>
            G.vertexEquiv u ∈ S.verts) =>
            (⟨G.vertexEquiv x.1, (Finset.mem_filter.mp x.2).2⟩ : S.verts)) ⟨?_, ?_⟩
      · intro a b hab
        exact Subtype.ext (G.vertexEquiv.injective (congrArg Subtype.val hab))
      · rintro ⟨v, hv⟩
        exact ⟨⟨G.vertexEquiv.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa⟩⟩,
          Subtype.ext (G.vertexEquiv.apply_symm_apply v)⟩
    rw [hbij, ← Fintype.card_of_bijective e.bijective, Fintype.card_fin]
  let toFun : SubgraphCopies (⊤ : SimpleGraph (Fin k)) G.induced → IncreasingCliques k G :=
    fun ⟨S, hS⟩ =>
      let emb := (Finset.univ.filter fun u : Fin G.distinctVertices.length =>
        G.vertexEquiv u ∈ S.verts).orderEmbOfFin (hcard S hS)
      ⟨emb, fun i j hij => by
        refine ⟨emb.strictMono hij, ?_⟩
        have hmem_i : G.vertexEquiv (emb i) ∈ S.verts :=
          (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ (hcard S hS) i)).2
        have hmem_j : G.vertexEquiv (emb j) ∈ S.verts :=
          (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ (hcard S hS) j)).2
        have hne : (⟨G.vertexEquiv (emb i), hmem_i⟩ : S.verts) ≠
            ⟨G.vertexEquiv (emb j), hmem_j⟩ := by
          intro h
          have := G.vertexEquiv.injective (congrArg Subtype.val h)
          exact ne_of_lt (emb.strictMono hij) this
        let e : S.coe ≃g (⊤ : SimpleGraph (Fin k)) := Classical.choice hS
        have hadj : S.coe.Adj ⟨G.vertexEquiv (emb i), hmem_i⟩ ⟨G.vertexEquiv (emb j), hmem_j⟩ := by
          rw [← e.map_rel_iff]
          exact fun h => hne (e.injective h)
        exact S.adj_sub hadj⟩
  let invFun : IncreasingCliques k G → SubgraphCopies (⊤ : SimpleGraph (Fin k)) G.induced :=
    fun ⟨ι, hι⟩ =>
      let S : G.induced.Subgraph :=
        { verts := Set.range (fun i => G.vertexEquiv (ι i))
          Adj := fun x y =>
            x ∈ Set.range (fun i => G.vertexEquiv (ι i)) ∧
            y ∈ Set.range (fun i => G.vertexEquiv (ι i)) ∧ x ≠ y
          adj_sub := by
            rintro _ _ ⟨⟨i, rfl⟩, ⟨j, rfl⟩, hne⟩
            have hij : i ≠ j := fun h => hne (by subst h; rfl)
            rcases lt_or_gt_of_ne hij with h | h
            · exact (hι i j h).2
            · exact (hι j i h).2.symm
          edge_vert := fun h => h.1
          symm := ⟨fun _ _ ⟨hx, hy, hne⟩ => ⟨hy, hx, hne.symm⟩⟩ }
      have hι_inj : Function.Injective ι := fun i j hij => by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact ne_of_lt (hι i j h).1 hij
        · exact ne_of_gt (hι j i h).1 hij
      have hS : Nonempty (S.coe ≃g (⊤ : SimpleGraph (Fin k))) := by
        let e : (⊤ : SimpleGraph (Fin k)) ≃g S.coe :=
          { toEquiv := Equiv.ofBijective
              (fun i => ⟨G.vertexEquiv (ι i), ⟨i, rfl⟩⟩)
              ⟨fun i j h => hι_inj (G.vertexEquiv.injective (congrArg Subtype.val h)),
               fun ⟨_, i, rfl⟩ => ⟨i, rfl⟩⟩
            map_rel_iff' := fun {i j} => by
              simp only [SimpleGraph.top_adj, SimpleGraph.Subgraph.coe_adj, S]
              constructor
              · rintro ⟨_, _, hne⟩ h; exact hne (by subst h; rfl)
              · intro hne
                exact ⟨⟨i, rfl⟩, ⟨j, rfl⟩, fun h => hne (hι_inj (G.vertexEquiv.injective h))⟩ }
        exact ⟨e.symm⟩
      ⟨S, hS⟩
  refine ⟨toFun, invFun, ?_, ?_⟩
  · rintro ⟨S, hS⟩
    apply Subtype.ext
    set emb := (Finset.univ.filter fun u : Fin G.distinctVertices.length =>
      G.vertexEquiv u ∈ S.verts).orderEmbOfFin (hcard S hS)
    have hverts : ∀ x, x ∈ Set.range (fun i => G.vertexEquiv (emb i)) ↔ x ∈ S.verts := fun x => by
      constructor
      · rintro ⟨i, rfl⟩
        exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ (hcard S hS) i)).2
      · intro hx
        have hmem : G.vertexEquiv.symm x ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa⟩
        rcases hmem with ⟨i, hi⟩
        exact ⟨i, by dsimp only; rw [hi, G.vertexEquiv.apply_symm_apply]⟩
    ext x y
    · exact hverts x
    · change (x ∈ Set.range (fun i => G.vertexEquiv (emb i)) ∧
        y ∈ Set.range (fun i => G.vertexEquiv (emb i)) ∧ x ≠ y) ↔ S.Adj x y
      rw [hverts x, hverts y]
      constructor
      · rintro ⟨hx, hy, hne⟩
        let e : S.coe ≃g (⊤ : SimpleGraph (Fin k)) := Classical.choice hS
        have hne' : (⟨x, hx⟩ : S.verts) ≠ ⟨y, hy⟩ := fun h => hne (congrArg Subtype.val h)
        have : S.coe.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
          rw [← e.map_rel_iff]; exact fun h => hne' (e.injective h)
        exact this
      · intro hxy
        exact ⟨S.edge_vert hxy, S.edge_vert hxy.symm, G.induced.ne_of_adj (S.adj_sub hxy)⟩
  · rintro ⟨ι, hι⟩
    apply Subtype.ext
    dsimp only [toFun]
    have hstrict : StrictMono ι := fun i j hij => (hι i j hij).1
    refine congrArg DFunLike.coe
      (OrderEmbedding.eq_of_range_eq (g := OrderEmbedding.ofStrictMono ι hstrict) ?_)
    rw [Finset.range_orderEmbOfFin]
    ext u
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and, Set.mem_range,
      OrderEmbedding.coe_ofStrictMono, invFun]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨i, G.vertexEquiv.injective hi⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩

private theorem gridMinorHost_adj_of_reg {c : GridMinorCert} {G : Graph}
    {idx₁ idx₂ u₁ v₁ u₂ v₂ : ℕ}
    (hidx₁ : idx₁ < c.pattern.distinctVertices.length)
    (hidx₂ : idx₂ < c.pattern.distinctVertices.length)
    (hu₁ : u₁ < G.distinctVertices.length) (hv₁ : v₁ < G.distinctVertices.length)
    (hu₂ : u₂ < G.distinctVertices.length) (hv₂ : v₂ < G.distinctVertices.length)
    (hadj : c.pattern.toSimpleGraph.Adj
      (c.pattern.distinctVertices.getD idx₁ 0) (c.pattern.distinctVertices.getD idx₂ 0))
    (hb₁ : inBag c.cell (c.pattern.distinctVertices.getD idx₁ 0) = true)
    (hb₂ : inBag c.cell (c.pattern.distinctVertices.getD idx₂ 0) = true)
    (hp₁ : gridPairValid G G.distinctVertices
      (cellCoord c.cell (c.pattern.distinctVertices.getD idx₁ 0)).1
      (cellCoord c.cell (c.pattern.distinctVertices.getD idx₁ 0)).2 u₁ v₁ = true)
    (hp₂ : gridPairValid G G.distinctVertices
      (cellCoord c.cell (c.pattern.distinctVertices.getD idx₂ 0)).1
      (cellCoord c.cell (c.pattern.distinctVertices.getD idx₂ 0)).2 u₂ v₂ = true)
    (hcomp : gridEdgeCompat
      (cellCoord c.cell (c.pattern.distinctVertices.getD idx₁ 0)).1
      (cellCoord c.cell (c.pattern.distinctVertices.getD idx₁ 0)).2
      (cellCoord c.cell (c.pattern.distinctVertices.getD idx₂ 0)).1
      (cellCoord c.cell (c.pattern.distinctVertices.getD idx₂ 0)).2 u₁ v₁ u₂ v₂ = true) :
    (gridMinorHost c G).host.toSimpleGraph.Adj
      (idx₁ * (G.distinctVertices.length * G.distinctVertices.length + 2) +
        u₁ * G.distinctVertices.length + v₁)
      (idx₂ * (G.distinctVertices.length * G.distinctVertices.length + 2) +
        u₂ * G.distinctVertices.length + v₂) := by
  set n := G.distinctVertices.length
  set stride := n * n + 2
  have hne_idx : idx₁ ≠ idx₂ := fun h => by
    subst h; exact c.pattern.toSimpleGraph.loopless.irrefl _ hadj
  have hne_v : idx₁ * stride + u₁ * n + v₁ ≠ idx₂ * stride + u₂ * n + v₂ := fun heq => by
    have ho₁ := gridMinorHost_pair_lt_stride hu₁ hv₁
    have ho₂ := gridMinorHost_pair_lt_stride hu₂ hv₂
    have hEq : idx₁ * (n * n + 2) + (u₁ * n + v₁) = idx₂ * (n * n + 2) + (u₂ * n + v₂) := by
      rw [← add_assoc, ← add_assoc]; exact heq
    exact hne_idx (gridMinorHost_id_inj ho₁ ho₂ hEq).1
  refine ⟨hne_v, ?_⟩
  rcases lt_or_gt_of_ne hne_idx with hlt | hlt
  · left
    unfold gridMinorHost gridMinorHostEdges
    simp only [List.mem_flatMap, List.mem_range]
    refine ⟨idx₁, hidx₁, idx₂, hidx₂, ?_⟩
    have hcond : (decide (idx₁ < idx₂) && c.pattern.adjBool
        (c.pattern.distinctVertices.getD idx₁ 0)
        (c.pattern.distinctVertices.getD idx₂ 0)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff]
      exact ⟨hlt, hadj⟩
    simp only [hcond, hb₁, hb₂, ↓reduceIte, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_range, Bool.and_eq_true]
    exact ⟨u₁, hu₁, v₁, ⟨hv₁, hp₁⟩, u₂, hu₂, v₂, ⟨hv₂, hp₂, hcomp⟩, rfl⟩
  · right
    unfold gridMinorHost gridMinorHostEdges
    simp only [List.mem_flatMap, List.mem_range]
    refine ⟨idx₂, hidx₂, idx₁, hidx₁, ?_⟩
    have hcond : (decide (idx₂ < idx₁) && c.pattern.adjBool
        (c.pattern.distinctVertices.getD idx₂ 0)
        (c.pattern.distinctVertices.getD idx₁ 0)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff]
      exact ⟨hlt, hadj.symm⟩
    have hcomp' : gridEdgeCompat
        (cellCoord c.cell (c.pattern.distinctVertices.getD idx₂ 0)).1
        (cellCoord c.cell (c.pattern.distinctVertices.getD idx₂ 0)).2
        (cellCoord c.cell (c.pattern.distinctVertices.getD idx₁ 0)).1
        (cellCoord c.cell (c.pattern.distinctVertices.getD idx₁ 0)).2 u₂ v₂ u₁ v₁ = true := by
      unfold gridEdgeCompat at hcomp ⊢
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq] at hcomp ⊢
      exact ⟨hcomp.1.imp (fun h => Ne.symm h) Eq.symm, hcomp.2.imp (fun h => Ne.symm h) Eq.symm⟩
    simp only [hcond, hb₁, hb₂, ↓reduceIte, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_range, Bool.and_eq_true]
    exact ⟨u₂, hu₂, v₂, ⟨hv₂, hp₂⟩, u₁, hu₁, v₁, ⟨hv₁, hp₁, hcomp'⟩, rfl⟩

/-- **Exact 1-to-1 bijection** between colour-preserving homomorphisms
`(Q, id_Q) → gridMinorHost c G` and `k`-cliques in `G` for every valid
`k × k` grid-minor certificate `c`. -/
theorem colHomCount_gridMinorHost {c : GridMinorCert} (hc : c.IsValid) (G : Graph) :
    colHomCount (QColouredGraph.id c.pattern.induced)
      ((gridMinorHost c G).toQColoured (gridMinorHost_validSurjective c G)) =
      subgraphCount (⊤ : SimpleGraph (Fin c.k)) G.induced := by
  classical
  set Q := c.pattern
  set qs := Q.distinctVertices
  set gs := G.distinctVertices
  set n := gs.length
  set stride := n * n + 2
  set Hc := (gridMinorHost c G).toQColoured (gridMinorHost_validSurjective c G)
  have hqIdx : ∀ q ∈ Q.vertices,
      qs.idxOf q < qs.length ∧ qs.getD (qs.idxOf q) 0 = q := fun q hq => by
    have hmem : q ∈ qs := Graph.mem_distinctVertices.mpr hq
    have hlt := List.idxOf_lt_length_of_mem hmem
    refine ⟨hlt, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    exact List.getElem_idxOf hlt
  have hidx_eq : ∀ {idx : ℕ} (hidx : idx < qs.length) {q : ℕ},
      qs.getD idx 0 = q → qs.idxOf q = idx := by
    intro idx hidx q hq
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx] at hq
    subst hq
    exact List.Nodup.idxOf_getElem (Graph.nodup_distinctVertices Q) idx hidx
  have hgpv_iff : ∀ i j (u v : Fin n),
      gridPairValid G gs i j u.1 v.1 = true ↔
        (i = j ∧ u = v) ∨
        (i < j ∧ u < v ∧ G.induced.Adj (G.vertexEquiv u) (G.vertexEquiv v)) ∨
        (j < i ∧ v < u ∧ G.induced.Adj (G.vertexEquiv v) (G.vertexEquiv u)) := by
    intro i j u v
    unfold gridPairValid
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff]
    have hget : ∀ a : Fin n, gs.getD a.1 0 = (G.vertexEquiv a).1 := fun a => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem a.2]
      rfl
    rw [hget u, hget v]
    simp only [Fin.ext_iff, Fin.lt_def, SimpleGraph.comap_adj, Function.Embedding.coe_subtype,
      Graph.induced]
    tauto
  -- Helper: extract regular coordinates of `φ q` for every bag vertex `q`.
  have hbag_reg : ∀ (φ : ColHom (QColouredGraph.id Q.induced) Hc) (q : {v // v ∈ Q.vertices})
      (i j : ℕ), (q.1, (i, j)) ∈ c.cell →
      ∃ u : Fin n, ∃ v : Fin n,
        (φ.toHom q).1 = qs.idxOf q.1 * stride + u.1 * n + v.1 ∧
        gridPairValid G gs i j u.1 v.1 = true := by
    intro φ q i j hq
    rcases hc.exists_adj_of_mem hq with ⟨q', hq'v, hadj⟩
    have hφadj : (gridMinorHost c G).host.toSimpleGraph.Adj (φ.toHom q).1 (φ.toHom ⟨q', hq'v⟩).1 :=
      φ.toHom.map_rel hadj
    have hcol :
        lookupCol (gridMinorHost c G).host (gridMinorHost c G).colList (φ.toHom q).1 = q.1 :=
      congrArg Subtype.val (φ.col_comp q)
    have hmem_pair : ((φ.toHom q).1, q.1) ∈ gridMinorHostVertsWithCol c G := by
      have hv : (φ.toHom q).1 ∈ (gridMinorHostVertsWithCol c G).map Prod.fst := (φ.toHom q).2
      rw [List.mem_map] at hv
      rcases hv with ⟨⟨vid, col⟩, hpair, hvid⟩
      dsimp only at hvid; subst hvid
      have := lookupCol_gridMinorHost hpair
      rw [hcol] at this; subst this; exact hpair
    have hbag : inBag c.cell q.1 = true := (inBag_eq_true_iff c.cell q.1).mpr ⟨(i, j), hq⟩
    have hcoord : cellCoord c.cell q.1 = (i, j) := cellCoord_eq_of_mem hc.2.1 hq
    rw [mem_gridMinorHostVertsWithCol_iff] at hmem_pair
    rcases hmem_pair with ⟨idx, hidx, hqeq, ⟨_, ⟨u, hu, v, hv, hval, hvid⟩ | hdummy⟩ | ⟨hbf, _⟩⟩
    · have hidx' : idx = qs.idxOf q.1 := (hidx_eq hidx hqeq.symm).symm
      subst hidx'
      rw [← hqeq, hcoord] at hval
      exact ⟨⟨u, hu⟩, ⟨v, hv⟩, hvid, hval⟩
    · -- Dummy vertex is isolated, contradicting `hφadj`
      exfalso
      rcases hφadj with ⟨_, hedge | hedge⟩
      · rcases mem_gridMinorHostEdges_spec hedge with ⟨idx₁, _, _, _, _, _, _, hcases⟩
        have hnot : (φ.toHom q).1 ≠ idx * stride + n * n + 1 := by
          rcases hcases with ⟨_, _, u₁, hu₁, v₁, hv₁, _, _, _, _, hx, _, _, _, _⟩ |
            ⟨_, _, u₁, hu₁, v₁, hv₁, hx, _, _⟩ | ⟨_, _, _, _, _, _, hx, _, _⟩ |
            ⟨_, _, hx, _⟩
          · intro heq
            have hEq : idx₁ * (n * n + 2) + (u₁ * n + v₁) = idx * (n * n + 2) + (n * n + 1) := by
              rw [← add_assoc, ← add_assoc, ← hx, heq]
            have h2 := (gridMinorHost_id_inj (gridMinorHost_pair_lt_stride hu₁ hv₁)
              (by omega : n * n + 1 < n * n + 2) hEq).2
            have hlt : u₁ * n + v₁ < n * n := gridMinorHost_pair_lt_sq hu₁ hv₁
            exact Nat.ne_of_lt (Nat.lt_succ_of_lt hlt) h2
          · intro heq
            have hEq : idx₁ * (n * n + 2) + (u₁ * n + v₁) = idx * (n * n + 2) + (n * n + 1) := by
              rw [← add_assoc, ← add_assoc, ← hx, heq]
            have h2 := (gridMinorHost_id_inj (gridMinorHost_pair_lt_stride hu₁ hv₁)
              (by omega : n * n + 1 < n * n + 2) hEq).2
            have hlt : u₁ * n + v₁ < n * n := gridMinorHost_pair_lt_sq hu₁ hv₁
            exact Nat.ne_of_lt (Nat.lt_succ_of_lt hlt) h2
          · intro heq
            have hEq : idx₁ * (n * n + 2) + n * n = idx * (n * n + 2) + (n * n + 1) := by
              rw [← add_assoc, ← hx, heq]
            have h2 := (gridMinorHost_id_inj (by omega : n * n < n * n + 2)
              (by omega : n * n + 1 < n * n + 2) hEq).2
            omega
          · intro heq
            have hEq : idx₁ * (n * n + 2) + n * n = idx * (n * n + 2) + (n * n + 1) := by
              rw [← add_assoc, ← hx, heq]
            have h2 := (gridMinorHost_id_inj (by omega : n * n < n * n + 2)
              (by omega : n * n + 1 < n * n + 2) hEq).2
            omega
        exact hnot hdummy
      · rcases mem_gridMinorHostEdges_spec hedge with ⟨_, idx₂, _, _, _, _, _, hcases⟩
        have hnot : (φ.toHom q).1 ≠ idx * stride + n * n + 1 := by
          rcases hcases with ⟨_, _, _, _, _, _, u₂, hu₂, v₂, hv₂, _, hy, _, _, _⟩ |
            ⟨_, _, _, _, _, _, _, hy, _⟩ | ⟨_, _, u₂, hu₂, v₂, hv₂, _, hy, _⟩ |
            ⟨_, _, _, hy⟩
          · intro heq
            have hEq : idx₂ * (n * n + 2) + (u₂ * n + v₂) = idx * (n * n + 2) + (n * n + 1) := by
              rw [← add_assoc, ← add_assoc, ← hy, heq]
            have h2 := (gridMinorHost_id_inj (gridMinorHost_pair_lt_stride hu₂ hv₂)
              (by omega : n * n + 1 < n * n + 2) hEq).2
            have hlt : u₂ * n + v₂ < n * n := gridMinorHost_pair_lt_sq hu₂ hv₂
            exact Nat.ne_of_lt (Nat.lt_succ_of_lt hlt) h2
          · intro heq
            have hEq : idx₂ * (n * n + 2) + n * n = idx * (n * n + 2) + (n * n + 1) := by
              rw [← add_assoc, ← hy, heq]
            have h2 := (gridMinorHost_id_inj (by omega : n * n < n * n + 2)
              (by omega : n * n + 1 < n * n + 2) hEq).2
            omega
          · intro heq
            have hEq : idx₂ * (n * n + 2) + (u₂ * n + v₂) = idx * (n * n + 2) + (n * n + 1) := by
              rw [← add_assoc, ← add_assoc, ← hy, heq]
            have h2 := (gridMinorHost_id_inj (gridMinorHost_pair_lt_stride hu₂ hv₂)
              (by omega : n * n + 1 < n * n + 2) hEq).2
            have hlt : u₂ * n + v₂ < n * n := gridMinorHost_pair_lt_sq hu₂ hv₂
            exact Nat.ne_of_lt (Nat.lt_succ_of_lt hlt) h2
          · intro heq
            have hEq : idx₂ * (n * n + 2) + n * n = idx * (n * n + 2) + (n * n + 1) := by
              rw [← add_assoc, ← hy, heq]
            have h2 := (gridMinorHost_id_inj (by omega : n * n < n * n + 2)
              (by omega : n * n + 1 < n * n + 2) hEq).2
            omega
        exact hnot hdummy
    · rw [← hqeq, hbag] at hbf; exact Bool.noConfusion hbf
  -- Edge compatibility extraction for adjacent bag vertices
  have hbag_adj_compat : ∀ (φ : ColHom (QColouredGraph.id Q.induced) Hc)
      {q₁ q₂ : {v // v ∈ Q.vertices}} {i₁ j₁ i₂ j₂ : ℕ} {u₁ v₁ u₂ v₂ : Fin n},
      (q₁.1, (i₁, j₁)) ∈ c.cell → (q₂.1, (i₂, j₂)) ∈ c.cell →
      Q.toSimpleGraph.Adj q₁.1 q₂.1 →
      (φ.toHom q₁).1 = qs.idxOf q₁.1 * stride + u₁.1 * n + v₁.1 →
      (φ.toHom q₂).1 = qs.idxOf q₂.1 * stride + u₂.1 * n + v₂.1 →
      (i₁ = i₂ → u₁ = u₂) ∧ (j₁ = j₂ → v₁ = v₂) := by
    intro φ q₁ q₂ i₁ j₁ i₂ j₂ u₁ v₁ u₂ v₂ hq₁ hq₂ hadj hφ₁ hφ₂
    have hφadj : (gridMinorHost c G).host.toSimpleGraph.Adj (φ.toHom q₁).1 (φ.toHom q₂).1 :=
      φ.toHom.map_rel hadj
    have extract : ∀ {x y : ℕ} {qA qB : {v // v ∈ Q.vertices}} {iA jA iB jB : ℕ}
        {uA vA uB vB : Fin n},
        (x, y) ∈ gridMinorHostEdges c G →
        (qA.1, (iA, jA)) ∈ c.cell → (qB.1, (iB, jB)) ∈ c.cell →
        x = qs.idxOf qA.1 * stride + uA.1 * n + vA.1 →
        y = qs.idxOf qB.1 * stride + uB.1 * n + vB.1 →
        (iA = iB → uA = uB) ∧ (jA = jB → vA = vB) := by
      intro x y qA qB iA jA iB jB uA vA uB vB hedge hqA hqB hx hy
      rcases mem_gridMinorHostEdges_spec hedge with
        ⟨idx₁, idx₂, _, hidx₂, _, hpair₁, hpair₂, hcases⟩
      have hoA := gridMinorHost_pair_lt_stride uA.2 vA.2
      have hoB := gridMinorHost_pair_lt_stride uB.2 vB.2
      rcases hcases with ⟨hb₁, hb₂, u₁', hu₁', v₁', hv₁', u₂', hu₂', v₂', hv₂',
          hx', hy', _, _, hcomp⟩ |
        ⟨_, hb₂f, _, _, _, _, _, hy', _⟩ | ⟨hb₁f, _, _, _, _, _, hx', _, _⟩ |
        ⟨hb₁f, _, hx', _⟩
      · have ho₁' := gridMinorHost_pair_lt_stride hu₁' hv₁'
        have ho₂' := gridMinorHost_pair_lt_stride hu₂' hv₂'
        have hEq1 : qs.idxOf qA.1 * (n * n + 2) + (uA.1 * n + vA.1) =
            idx₁ * (n * n + 2) + (u₁' * n + v₁') := by
          rw [← add_assoc, ← add_assoc, ← hx, hx']
        have hEq2 : qs.idxOf qB.1 * (n * n + 2) + (uB.1 * n + vB.1) =
            idx₂ * (n * n + 2) + (u₂' * n + v₂') := by
          rw [← add_assoc, ← add_assoc, ← hy, hy']
        have h1 := gridMinorHost_id_inj hoA ho₁' hEq1
        have h2 := gridMinorHost_id_inj hoB ho₂' hEq2
        have huvA := gridMinorHost_pair_inj vA.2 hv₁' h1.2
        have huvB := gridMinorHost_pair_inj vB.2 hv₂' h2.2
        have hqA_eq : qs.getD idx₁ 0 = qA.1 := by
          rw [← h1.1]; exact (hqIdx qA.1 qA.2).2
        have hqB_eq : qs.getD idx₂ 0 = qB.1 := by
          rw [← h2.1]; exact (hqIdx qB.1 qB.2).2
        rw [hqA_eq, hqB_eq, cellCoord_eq_of_mem hc.2.1 hqA, cellCoord_eq_of_mem hc.2.1 hqB] at hcomp
        unfold gridEdgeCompat at hcomp
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not, decide_eq_true_eq] at hcomp
        refine ⟨fun hi => Fin.ext ?_, fun hj => Fin.ext ?_⟩
        · rcases hcomp.1 with hne | heq
          · exact absurd hi hne
          · omega
        · rcases hcomp.2 with hne | heq
          · exact absurd hj hne
          · omega
      · exfalso
        have hEq2 : qs.idxOf qB.1 * (n * n + 2) + (uB.1 * n + vB.1) =
            idx₂ * (n * n + 2) + n * n := by
          rw [← add_assoc, ← hy, hy']
        have h2 := (gridMinorHost_id_inj hoB (by omega : n * n < n * n + 2) hEq2).2
        have hlt : uB.1 * n + vB.1 < n * n := gridMinorHost_pair_lt_sq uB.2 vB.2
        omega
      · exfalso
        have hEq1 : qs.idxOf qA.1 * (n * n + 2) + (uA.1 * n + vA.1) =
            idx₁ * (n * n + 2) + n * n := by
          rw [← add_assoc, ← hx, hx']
        have h1 := (gridMinorHost_id_inj hoA (by omega : n * n < n * n + 2) hEq1).2
        have hlt : uA.1 * n + vA.1 < n * n := gridMinorHost_pair_lt_sq uA.2 vA.2
        omega
      · exfalso
        have hEq1 : qs.idxOf qA.1 * (n * n + 2) + (uA.1 * n + vA.1) =
            idx₁ * (n * n + 2) + n * n := by
          rw [← add_assoc, ← hx, hx']
        have h1 := (gridMinorHost_id_inj hoA (by omega : n * n < n * n + 2) hEq1).2
        have hlt : uA.1 * n + vA.1 < n * n := gridMinorHost_pair_lt_sq uA.2 vA.2
        omega
    rcases hφadj with ⟨_, hedge | hedge⟩
    · exact extract hedge hq₁ hq₂ hφ₁ hφ₂
    · have hrev := extract hedge hq₂ hq₁ hφ₂ hφ₁
      exact ⟨fun hi => (hrev.1 hi.symm).symm, fun hj => (hrev.2 hj.symm).symm⟩
  -- Build bijection `ColHom (id Q.induced) Hc ≃ IncreasingCliques c.k G`
  have hbag_const : ∀ (φ : ColHom (QColouredGraph.id Q.induced) Hc) (i j : ℕ)
      (q₁ q₂ : {v // v ∈ Q.vertices}) (hq₁ : (q₁.1, (i, j)) ∈ c.cell)
      (hq₂ : (q₂.1, (i, j)) ∈ c.cell) (u₁ v₁ u₂ v₂ : Fin n),
      (φ.toHom q₁).1 = qs.idxOf q₁.1 * stride + u₁.1 * n + v₁.1 →
      (φ.toHom q₂).1 = qs.idxOf q₂.1 * stride + u₂.1 * n + v₂.1 →
      u₁ = u₂ ∧ v₁ = v₂ := by
    intro φ i j q₁ q₂ hq₁ hq₂ u₁ v₁ u₂ v₂ hφ₁ hφ₂
    have hreach := hc.2.2.2.2.1 i j q₁.1 q₂.1 hq₁ hq₂ q₁.2 q₂.2
    rcases hreach with ⟨w⟩
    have hwalk : ∀ {a b : {v : {v // v ∈ Q.vertices} // (v.1, (i, j)) ∈ c.cell}}
        (_ : (Q.induced.induce {v | (v.1, (i, j)) ∈ c.cell}).Walk a b)
        {u₁ v₁ u₂ v₂ : Fin n},
        (φ.toHom a.1).1 = qs.idxOf a.1.1 * stride + u₁.1 * n + v₁.1 →
        (φ.toHom b.1).1 = qs.idxOf b.1.1 * stride + u₂.1 * n + v₂.1 →
        u₁ = u₂ ∧ v₁ = v₂ := by
      intro a b w'
      induction w' with
      | @nil a =>
        intro u₁ v₁ u₂ v₂ h₁ h₂
        have ho₁ := gridMinorHost_pair_lt_stride u₁.2 v₁.2
        have ho₂ := gridMinorHost_pair_lt_stride u₂.2 v₂.2
        have hEq : qs.idxOf a.1.1 * (n * n + 2) + (u₁.1 * n + v₁.1) =
            qs.idxOf a.1.1 * (n * n + 2) + (u₂.1 * n + v₂.1) := by
          rw [← add_assoc, ← add_assoc, ← h₁, h₂]
        have h := (gridMinorHost_id_inj ho₁ ho₂ hEq).2
        have huv := gridMinorHost_pair_inj v₁.2 v₂.2 h
        exact ⟨Fin.ext huv.1, Fin.ext huv.2⟩
      | @cons a b d hab w'' ih =>
        intro u₁ v₁ u₂ v₂ h₁ h₂
        rcases hbag_reg φ b.1 i j b.2 with ⟨ub, vb, hφb, _⟩
        have hstep := hbag_adj_compat φ a.2 b.2 hab h₁ hφb
        have hrest := ih hφb h₂
        exact ⟨(hstep.1 rfl).trans hrest.1, (hstep.2 rfl).trans hrest.2⟩
    exact hwalk w hφ₁ hφ₂
  -- For any `φ`, extract the unique diagonal vertex `ι : Fin c.k → Fin n`.
  have hcell_exists : ∀ (i j : Fin c.k), ∃ q : {v // v ∈ Q.vertices}, (q.1, (i.1, j.1)) ∈ c.cell :=
    fun i j => by
      rcases hc.2.2.2.1 i.1 j.1 i.2 j.2 with ⟨q, hq⟩
      exact ⟨⟨q, (hc.2.2.1 _ hq).1⟩, hq⟩
  let cellVert (i j : Fin c.k) : {v // v ∈ Q.vertices} := (hcell_exists i j).choose
  have cellVert_mem (i j : Fin c.k) : ((cellVert i j).1, (i.1, j.1)) ∈ c.cell :=
    (hcell_exists i j).choose_spec
  let U (φ : ColHom (QColouredGraph.id Q.induced) Hc) (i j : Fin c.k) : Fin n :=
    (hbag_reg φ (cellVert i j) i.1 j.1 (cellVert_mem i j)).choose
  let V (φ : ColHom (QColouredGraph.id Q.induced) Hc) (i j : Fin c.k) : Fin n :=
    (hbag_reg φ (cellVert i j) i.1 j.1 (cellVert_mem i j)).choose_spec.choose
  have hUV : ∀ φ i j,
      (φ.toHom (cellVert i j)).1 =
        qs.idxOf (cellVert i j).1 * stride + (U φ i j).1 * n + (V φ i j).1 ∧
      gridPairValid G gs i.1 j.1 (U φ i j).1 (V φ i j).1 = true := fun φ i j =>
    (hbag_reg φ (cellVert i j) i.1 j.1 (cellVert_mem i j)).choose_spec.choose_spec
  have hU_horiz : ∀ φ (i : Fin c.k) (j : ℕ) (hj : j + 1 < c.k),
      U φ i ⟨j, by omega⟩ = U φ i ⟨j + 1, hj⟩ := by
    intro φ i j hj
    rcases hc.2.2.2.2.2.1 i.1 j i.2 hj with ⟨q₁, q₂, hq₁, hq₂, hadj⟩
    let v₁ : {v // v ∈ Q.vertices} := ⟨q₁, (hc.2.2.1 _ hq₁).1⟩
    let v₂ : {v // v ∈ Q.vertices} := ⟨q₂, (hc.2.2.1 _ hq₂).1⟩
    rcases hbag_reg φ v₁ i.1 j hq₁ with ⟨u₁, w₁, hφ₁, _⟩
    rcases hbag_reg φ v₂ i.1 (j + 1) hq₂ with ⟨u₂, w₂, hφ₂, _⟩
    have h1 := (hbag_const φ i.1 j (cellVert i ⟨j, by omega⟩) v₁
      (cellVert_mem i ⟨j, by omega⟩) hq₁ _ _ u₁ w₁ (hUV φ i ⟨j, by omega⟩).1 hφ₁).1
    have h2 := (hbag_adj_compat φ hq₁ hq₂ hadj hφ₁ hφ₂).1 rfl
    have h3 := (hbag_const φ i.1 (j + 1) v₂ (cellVert i ⟨j + 1, hj⟩)
      hq₂ (cellVert_mem i ⟨j + 1, hj⟩) u₂ w₂ _ _ hφ₂ (hUV φ i ⟨j + 1, hj⟩).1).1
    exact h1.trans (h2.trans h3)
  have hV_vert : ∀ φ (i : ℕ) (hi : i + 1 < c.k) (j : Fin c.k),
      V φ ⟨i, by omega⟩ j = V φ ⟨i + 1, hi⟩ j := by
    intro φ i hi j
    rcases hc.2.2.2.2.2.2 i j.1 hi j.2 with ⟨q₁, q₂, hq₁, hq₂, hadj⟩
    let v₁ : {v // v ∈ Q.vertices} := ⟨q₁, (hc.2.2.1 _ hq₁).1⟩
    let v₂ : {v // v ∈ Q.vertices} := ⟨q₂, (hc.2.2.1 _ hq₂).1⟩
    rcases hbag_reg φ v₁ i j.1 hq₁ with ⟨u₁, w₁, hφ₁, _⟩
    rcases hbag_reg φ v₂ (i + 1) j.1 hq₂ with ⟨u₂, w₂, hφ₂, _⟩
    have h1 := (hbag_const φ i j.1 (cellVert ⟨i, by omega⟩ j) v₁
      (cellVert_mem ⟨i, by omega⟩ j) hq₁ _ _ u₁ w₁ (hUV φ ⟨i, by omega⟩ j).1 hφ₁).2
    have h2 := (hbag_adj_compat φ hq₁ hq₂ hadj hφ₁ hφ₂).2 rfl
    have h3 := (hbag_const φ (i + 1) j.1 v₂ (cellVert ⟨i + 1, hi⟩ j)
      hq₂ (cellVert_mem ⟨i + 1, hi⟩ j) u₂ w₂ _ _ hφ₂ (hUV φ ⟨i + 1, hi⟩ j).1).2
    exact h1.trans (h2.trans h3)
  have hU_eq : ∀ φ (i j : Fin c.k), U φ i j = U φ i i := by
    have h0 : ∀ φ (i : Fin c.k) (m : ℕ) (hm : m < c.k),
        U φ i ⟨0, by have := hc.1; omega⟩ = U φ i ⟨m, hm⟩ := by
      intro φ i m; induction m with
      | zero => intro _; rfl
      | succ m ih => intro hm; exact (ih (by omega)).trans (hU_horiz φ i m hm)
    intro φ i j
    exact (h0 φ i j.1 j.2).symm.trans (h0 φ i i.1 i.2)
  have hV_eq : ∀ φ (i j : Fin c.k), V φ i j = V φ j j := by
    have h0 : ∀ φ (m : ℕ) (hm : m < c.k) (j : Fin c.k),
        V φ ⟨0, by have := hc.1; omega⟩ j = V φ ⟨m, hm⟩ j := by
      intro φ m; induction m with
      | zero => intro _ _; rfl
      | succ m ih => intro hm j; exact (ih (by omega) j).trans (hV_vert φ m hm j)
    intro φ i j
    exact (h0 φ i.1 i.2 j).symm.trans (h0 φ j.1 j.2 j)
  have hdiag : ∀ φ (i : Fin c.k), U φ i i = V φ i i := fun φ i => by
    have h := (hgpv_iff i.1 i.1 (U φ i i) (V φ i i)).mp (hUV φ i i).2
    rcases h with ⟨_, heq⟩ | ⟨hlt, _⟩ | ⟨hlt, _⟩
    · exact heq
    · omega
    · omega
  let toFun : ColHom (QColouredGraph.id Q.induced) Hc → IncreasingCliques c.k G := fun φ =>
    ⟨fun i => U φ i i, fun i j hij => by
      have h := (hgpv_iff i.1 j.1 (U φ i j) (V φ i j)).mp (hUV φ i j).2
      rw [hU_eq φ i j, hV_eq φ i j, ← hdiag φ j] at h
      have hij' : i.1 < j.1 := hij
      rcases h with ⟨heq, _⟩ | ⟨_, hlt, hadj⟩ | ⟨hgt, _⟩
      · omega
      · exact ⟨hlt, hadj⟩
      · omega⟩
  -- Inverse map: build `ColHom` from an increasing `k`-clique `ι`.
  let invFun : IncreasingCliques c.k G → ColHom (QColouredGraph.id Q.induced) Hc := fun ⟨ι, hι⟩ =>
    have hval : ∀ (q : {v // v ∈ Q.vertices}) (hbag : inBag c.cell q.1 = true),
        let ij := cellCoord c.cell q.1
        ∃ (hi : ij.1 < c.k) (hj : ij.2 < c.k),
          gridPairValid G gs ij.1 ij.2 (ι ⟨ij.1, hi⟩).1 (ι ⟨ij.2, hj⟩).1 = true := by
      intro q hbag
      rcases (inBag_eq_true_iff c.cell q.1).mp hbag with ⟨⟨i, j⟩, hq⟩
      have hcc : cellCoord c.cell q.1 = (i, j) := cellCoord_eq_of_mem hc.2.1 hq
      have hi : i < c.k := (hc.2.2.1 _ hq).2.1
      have hj : j < c.k := (hc.2.2.1 _ hq).2.2
      rw [hcc]
      refine ⟨hi, hj, (hgpv_iff i j (ι ⟨i, hi⟩) (ι ⟨j, hj⟩)).mpr ?_⟩
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact Or.inr (Or.inl ⟨hlt, hι ⟨i, hi⟩ ⟨j, hj⟩ hlt⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr ⟨hgt, hι ⟨j, hj⟩ ⟨i, hi⟩ hgt⟩)
    let fVid (q : {v // v ∈ Q.vertices}) : ℕ :=
      if hbag : inBag c.cell q.1 = true then
        let ij := cellCoord c.cell q.1
        let hi := (hval q hbag).choose
        let hj := (hval q hbag).choose_spec.choose
        qs.idxOf q.1 * stride + (ι ⟨ij.1, hi⟩).1 * n + (ι ⟨ij.2, hj⟩).1
      else
        qs.idxOf q.1 * stride + n * n
    have hfMem : ∀ q : {v // v ∈ Q.vertices},
        (fVid q, q.1) ∈ gridMinorHostVertsWithCol c G := fun q => by
      rw [mem_gridMinorHostVertsWithCol_iff]
      refine ⟨qs.idxOf q.1, (hqIdx q.1 q.2).1, (hqIdx q.1 q.2).2.symm, ?_⟩
      rw [(hqIdx q.1 q.2).2]
      by_cases hbag : inBag c.cell q.1 = true
      · left
        refine ⟨hbag, Or.inl ?_⟩
        dsimp only [fVid]
        simp only [hbag, ↓reduceDIte]
        set hi := (hval q hbag).choose
        set hj := (hval q hbag).choose_spec.choose
        have hp := (hval q hbag).choose_spec.choose_spec
        exact ⟨(ι ⟨(cellCoord c.cell q.1).1, hi⟩).1, (ι _).2,
          (ι ⟨(cellCoord c.cell q.1).2, hj⟩).1, (ι _).2, hp, rfl⟩
      · right
        have hbf : inBag c.cell q.1 = false := Bool.eq_false_iff.mpr hbag
        dsimp only [fVid]
        rw [dite_eq_right_of_eq_false (eq_false hbag)]
        exact ⟨hbf, rfl⟩
    { toHom :=
        { toFun := fun q => ⟨fVid q, List.mem_map_of_mem (hfMem q)⟩
          map_rel' := fun {q₁ q₂} hadj => by
            change (gridMinorHost c G).host.toSimpleGraph.Adj (fVid q₁) (fVid q₂)
            set idx₁ := qs.idxOf q₁.1
            set idx₂ := qs.idxOf q₂.1
            have hidx₁ := (hqIdx q₁.1 q₁.2).1
            have hidx₂ := (hqIdx q₂.1 q₂.2).1
            have hq₁ : c.pattern.distinctVertices.getD idx₁ 0 = q₁.1 := (hqIdx q₁.1 q₁.2).2
            have hq₂ : c.pattern.distinctVertices.getD idx₂ 0 = q₂.1 := (hqIdx q₂.1 q₂.2).2
            have hne_idx : idx₁ ≠ idx₂ := fun h => by
              have hq_eq : q₁ = q₂ := Subtype.ext (by
                rw [← hq₁, ← hq₂]; exact congrArg (fun k => c.pattern.distinctVertices.getD k 0) h)
              exact Q.induced.loopless.irrefl _ (hq_eq ▸ hadj)
            by_cases hb₁ : inBag c.cell q₁.1 = true <;> by_cases hb₂ : inBag c.cell q₂.1 = true
            · dsimp only [fVid]
              rw [dite_eq_left_of_eq_true (eq_true hb₁), dite_eq_left_of_eq_true (eq_true hb₂)]
              set hi₁ := (hval q₁ hb₁).choose
              set hj₁ := (hval q₁ hb₁).choose_spec.choose
              set hp₁ := (hval q₁ hb₁).choose_spec.choose_spec
              set hi₂ := (hval q₂ hb₂).choose
              set hj₂ := (hval q₂ hb₂).choose_spec.choose
              set hp₂ := (hval q₂ hb₂).choose_spec.choose_spec
              have hcomp : gridEdgeCompat
                  (cellCoord c.cell q₁.1).1 (cellCoord c.cell q₁.1).2
                  (cellCoord c.cell q₂.1).1 (cellCoord c.cell q₂.1).2
                  (ι ⟨(cellCoord c.cell q₁.1).1, hi₁⟩).1 (ι ⟨(cellCoord c.cell q₁.1).2, hj₁⟩).1
                  (ι ⟨(cellCoord c.cell q₂.1).1, hi₂⟩).1 (ι ⟨(cellCoord c.cell q₂.1).2, hj₂⟩).1 =
                  true := by
                unfold gridEdgeCompat
                simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
                  decide_eq_false_iff_not, decide_eq_true_eq]
                constructor
                · by_cases h : (cellCoord c.cell q₁.1).1 = (cellCoord c.cell q₂.1).1
                  · right; congr 2; exact Fin.ext h
                  · left; exact h
                · by_cases h : (cellCoord c.cell q₁.1).2 = (cellCoord c.cell q₂.1).2
                  · right; congr 2; exact Fin.ext h
                  · left; exact h
              exact gridMinorHost_adj_of_reg hidx₁ hidx₂ (ι _).2 (ι _).2 (ι _).2 (ι _).2
                (by rwa [hq₁, hq₂]) (by rwa [hq₁]) (by rwa [hq₂])
                (by rwa [hq₁]) (by rwa [hq₂]) (by rwa [hq₁, hq₂])
            · have hb₂f : inBag c.cell q₂.1 = false := Bool.eq_false_iff.mpr hb₂
              dsimp only [fVid]
              rw [dite_eq_left_of_eq_true (eq_true hb₁), dite_eq_right_of_eq_false (eq_false hb₂)]
              set hi₁ := (hval q₁ hb₁).choose
              set hj₁ := (hval q₁ hb₁).choose_spec.choose
              set hp₁ := (hval q₁ hb₁).choose_spec.choose_spec
              have ho₁ := gridMinorHost_pair_lt_stride
                (ι ⟨(cellCoord c.cell q₁.1).1, hi₁⟩).2 (ι ⟨(cellCoord c.cell q₁.1).2, hj₁⟩).2
              have hne_v : idx₁ * stride + (ι _).1 * n + (ι _).1 ≠ idx₂ * stride + n * n :=
                fun heq => hne_idx (gridMinorHost_id_inj ho₁ (by omega : n * n < n * n + 2)
                  (by rw [← add_assoc]; exact heq)).1
              refine ⟨hne_v, ?_⟩
              rcases lt_or_gt_of_ne hne_idx with hlt | hlt
              · left; unfold gridMinorHost gridMinorHostEdges
                simp only [List.mem_flatMap, List.mem_range]
                refine ⟨idx₁, hidx₁, idx₂, hidx₂, ?_⟩
                have hcond : (decide (idx₁ < idx₂) && c.pattern.adjBool
                    (c.pattern.distinctVertices.getD idx₁ 0)
                    (c.pattern.distinctVertices.getD idx₂ 0)) = true := by
                  simp only [Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff]
                  exact ⟨hlt, by rwa [hq₁, hq₂]⟩
                rw [hcond]
                simp only [hq₁, hq₂, hb₁, hb₂f, ↓reduceIte, Bool.false_eq_true,
                  List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
                exact ⟨_, (ι _).2, _, ⟨(ι _).2, hp₁⟩, rfl⟩
              · right; unfold gridMinorHost gridMinorHostEdges
                simp only [List.mem_flatMap, List.mem_range]
                refine ⟨idx₂, hidx₂, idx₁, hidx₁, ?_⟩
                have hcond : (decide (idx₂ < idx₁) && c.pattern.adjBool
                    (c.pattern.distinctVertices.getD idx₂ 0)
                    (c.pattern.distinctVertices.getD idx₁ 0)) = true := by
                  simp only [Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff]
                  exact ⟨hlt, by rw [hq₁, hq₂]; exact hadj.symm⟩
                rw [hcond]
                simp only [hq₁, hq₂, hb₁, hb₂f, ↓reduceIte, Bool.false_eq_true,
                  List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
                exact ⟨_, (ι _).2, _, ⟨(ι _).2, hp₁⟩, rfl⟩
            · have hb₁f : inBag c.cell q₁.1 = false := Bool.eq_false_iff.mpr hb₁
              dsimp only [fVid]
              rw [dite_eq_right_of_eq_false (eq_false hb₁), dite_eq_left_of_eq_true (eq_true hb₂)]
              set hi₂ := (hval q₂ hb₂).choose
              set hj₂ := (hval q₂ hb₂).choose_spec.choose
              set hp₂ := (hval q₂ hb₂).choose_spec.choose_spec
              have ho₂ := gridMinorHost_pair_lt_stride
                (ι ⟨(cellCoord c.cell q₂.1).1, hi₂⟩).2 (ι ⟨(cellCoord c.cell q₂.1).2, hj₂⟩).2
              have hne_v : idx₁ * stride + n * n ≠ idx₂ * stride + (ι _).1 * n + (ι _).1 :=
                fun heq => hne_idx (gridMinorHost_id_inj (by omega : n * n < n * n + 2) ho₂
                  (by rw [← add_assoc]; exact heq)).1
              refine ⟨hne_v, ?_⟩
              rcases lt_or_gt_of_ne hne_idx with hlt | hlt
              · left; unfold gridMinorHost gridMinorHostEdges
                simp only [List.mem_flatMap, List.mem_range]
                refine ⟨idx₁, hidx₁, idx₂, hidx₂, ?_⟩
                have hcond : (decide (idx₁ < idx₂) && c.pattern.adjBool
                    (c.pattern.distinctVertices.getD idx₁ 0)
                    (c.pattern.distinctVertices.getD idx₂ 0)) = true := by
                  simp only [Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff]
                  exact ⟨hlt, by rwa [hq₁, hq₂]⟩
                rw [hcond]
                simp only [hq₁, hq₂, hb₁f, hb₂, ↓reduceIte, Bool.false_eq_true,
                  List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
                exact ⟨_, (ι _).2, _, ⟨(ι _).2, hp₂⟩, rfl⟩
              · right; unfold gridMinorHost gridMinorHostEdges
                simp only [List.mem_flatMap, List.mem_range]
                refine ⟨idx₂, hidx₂, idx₁, hidx₁, ?_⟩
                have hcond : (decide (idx₂ < idx₁) && c.pattern.adjBool
                    (c.pattern.distinctVertices.getD idx₂ 0)
                    (c.pattern.distinctVertices.getD idx₁ 0)) = true := by
                  simp only [Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff]
                  exact ⟨hlt, by rw [hq₁, hq₂]; exact hadj.symm⟩
                rw [hcond]
                simp only [hq₁, hq₂, hb₁f, hb₂, ↓reduceIte, Bool.false_eq_true,
                  List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
                exact ⟨_, (ι _).2, _, ⟨(ι _).2, hp₂⟩, rfl⟩
            · have hb₁f : inBag c.cell q₁.1 = false := Bool.eq_false_iff.mpr hb₁
              have hb₂f : inBag c.cell q₂.1 = false := Bool.eq_false_iff.mpr hb₂
              dsimp only [fVid]
              rw [dite_eq_right_of_eq_false (eq_false hb₁),
                dite_eq_right_of_eq_false (eq_false hb₂)]
              have hne_v : idx₁ * stride + n * n ≠ idx₂ * stride + n * n :=
                fun heq => hne_idx (gridMinorHost_id_inj (by omega : n * n < n * n + 2)
                  (by omega : n * n < n * n + 2) heq).1
              refine ⟨hne_v, ?_⟩
              rcases lt_or_gt_of_ne hne_idx with hlt | hlt
              · left; unfold gridMinorHost gridMinorHostEdges
                simp only [List.mem_flatMap, List.mem_range]
                refine ⟨idx₁, hidx₁, idx₂, hidx₂, ?_⟩
                have hcond : (decide (idx₁ < idx₂) && c.pattern.adjBool
                    (c.pattern.distinctVertices.getD idx₁ 0)
                    (c.pattern.distinctVertices.getD idx₂ 0)) = true := by
                  simp only [Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff]
                  exact ⟨hlt, by rwa [hq₁, hq₂]⟩
                rw [hcond]
                simp only [hq₁, hq₂, hb₁f, hb₂f, Bool.false_eq_true, ↓reduceIte,
                  List.mem_singleton]
                rfl
              · right; unfold gridMinorHost gridMinorHostEdges
                simp only [List.mem_flatMap, List.mem_range]
                refine ⟨idx₂, hidx₂, idx₁, hidx₁, ?_⟩
                have hcond : (decide (idx₂ < idx₁) && c.pattern.adjBool
                    (c.pattern.distinctVertices.getD idx₂ 0)
                    (c.pattern.distinctVertices.getD idx₁ 0)) = true := by
                  simp only [Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff]
                  exact ⟨hlt, by rw [hq₁, hq₂]; exact hadj.symm⟩
                rw [hcond]
                simp only [hq₁, hq₂, hb₁f, hb₂f, Bool.false_eq_true, ↓reduceIte,
                  List.mem_singleton]
                rfl }
      col_comp := fun q => Subtype.ext (lookupCol_gridMinorHost (hfMem q)) }
  have hbij : ColHom (QColouredGraph.id Q.induced) Hc ≃ IncreasingCliques c.k G := by
    refine ⟨toFun, invFun, ?_, ?_⟩
    · intro φ
      ext q
      by_cases hbag : inBag c.cell q.1 = true
      · rcases (inBag_eq_true_iff c.cell q.1).mp hbag with ⟨⟨i, j⟩, hq⟩
        have hcc : cellCoord c.cell q.1 = (i, j) := cellCoord_eq_of_mem hc.2.1 hq
        have hi : i < c.k := (hc.2.2.1 _ hq).2.1
        have hj : j < c.k := (hc.2.2.1 _ hq).2.2
        have hi_cc : (cellCoord c.cell q.1).1 < c.k := by rw [hcc]; exact hi
        have hj_cc : (cellCoord c.cell q.1).2 < c.k := by rw [hcc]; exact hj
        change (if _ : inBag c.cell q.1 = true then
            qs.idxOf q.1 * stride + ((toFun φ).1 ⟨(cellCoord c.cell q.1).1, hi_cc⟩).1 * n +
              ((toFun φ).1 ⟨(cellCoord c.cell q.1).2, hj_cc⟩).1
          else qs.idxOf q.1 * stride + n * n) = (φ.toHom q).1
        rw [dite_eq_left_of_eq_true (eq_true hbag)]
        rcases hbag_reg φ q i j hq with ⟨uq, vq, hφq, _⟩
        set iF : Fin c.k := ⟨i, hi⟩
        set jF : Fin c.k := ⟨j, hj⟩
        have hsame := hbag_const φ i j q (cellVert iF jF) hq (cellVert_mem iF jF) uq vq
          (U φ iF jF) (V φ iF jF) hφq (hUV φ iF jF).1
        have huq : (toFun φ).1 ⟨(cellCoord c.cell q.1).1, hi_cc⟩ = uq := by
          have : (⟨(cellCoord c.cell q.1).1, hi_cc⟩ : Fin c.k) = iF := by
            apply Fin.ext; dsimp only; rw [hcc]
          rw [this]; change U φ iF iF = uq
          rw [← hU_eq φ iF jF, ← hsame.1]
        have hvq : (toFun φ).1 ⟨(cellCoord c.cell q.1).2, hj_cc⟩ = vq := by
          have : (⟨(cellCoord c.cell q.1).2, hj_cc⟩ : Fin c.k) = jF := by
            apply Fin.ext; dsimp only; rw [hcc]
          rw [this]; change U φ jF jF = vq
          rw [hdiag φ jF, ← hV_eq φ iF jF, ← hsame.2]
        rw [hφq, huq, hvq]
      · change (if hbag' : inBag c.cell q.1 = true then
            qs.idxOf q.1 * stride +
              ((toFun φ).1 ⟨(cellCoord c.cell q.1).1,
                by
                  rcases (inBag_eq_true_iff c.cell q.1).mp hbag' with ⟨⟨i, j⟩, hq⟩
                  rw [cellCoord_eq_of_mem hc.2.1 hq]; exact (hc.2.2.1 _ hq).2.1⟩).1 * n +
              ((toFun φ).1 ⟨(cellCoord c.cell q.1).2,
                by
                  rcases (inBag_eq_true_iff c.cell q.1).mp hbag' with ⟨⟨i, j⟩, hq⟩
                  rw [cellCoord_eq_of_mem hc.2.1 hq]; exact (hc.2.2.1 _ hq).2.2⟩).1
          else qs.idxOf q.1 * stride + n * n) = (φ.toHom q).1
        rw [dite_eq_right_of_eq_false (eq_false hbag)]
        have hbf : inBag c.cell q.1 = false := Bool.eq_false_iff.mpr hbag
        have hcol : lookupCol (gridMinorHost c G).host (gridMinorHost c G).colList (φ.toHom q).1 =
            q.1 := congrArg Subtype.val (φ.col_comp q)
        have hmem_pair : ((φ.toHom q).1, q.1) ∈ gridMinorHostVertsWithCol c G := by
          have hv : (φ.toHom q).1 ∈ (gridMinorHostVertsWithCol c G).map Prod.fst := (φ.toHom q).2
          rw [List.mem_map] at hv
          rcases hv with ⟨⟨vid, col⟩, hpair, hvid⟩
          dsimp only at hvid; subst hvid
          have := lookupCol_gridMinorHost hpair
          rw [hcol] at this; subst this; exact hpair
        rw [mem_gridMinorHostVertsWithCol_iff] at hmem_pair
        rcases hmem_pair with ⟨idx, hidx, hqeq, ⟨hbt, _⟩ | ⟨_, hvid⟩⟩
        · rw [← hqeq, hbf] at hbt; exact Bool.noConfusion hbt
        · have hidx' : idx = qs.idxOf q.1 := (hidx_eq hidx hqeq.symm).symm
          rw [hvid, hidx']
    · rintro ⟨ι, hι⟩
      apply Subtype.ext
      funext i
      dsimp only [toFun]
      set q := cellVert i i
      have hq : (q.1, (i.1, i.1)) ∈ c.cell := cellVert_mem i i
      have hbag : inBag c.cell q.1 = true := (inBag_eq_true_iff c.cell q.1).mpr ⟨(i.1, i.1), hq⟩
      have hcc : cellCoord c.cell q.1 = (i.1, i.1) := cellCoord_eq_of_mem hc.2.1 hq
      have hspec := (hUV (invFun ⟨ι, hι⟩) i i).1
      have hinv : ((invFun ⟨ι, hι⟩).toHom q).1 =
          qs.idxOf q.1 * stride + (ι i).1 * n + (ι i).1 := by
        have hi_cc : (cellCoord c.cell q.1).1 < c.k := by rw [hcc]; exact i.2
        have hj_cc : (cellCoord c.cell q.1).2 < c.k := by rw [hcc]; exact i.2
        change (if _ : inBag c.cell q.1 = true then
            qs.idxOf q.1 * stride + (ι ⟨(cellCoord c.cell q.1).1, hi_cc⟩).1 * n +
              (ι ⟨(cellCoord c.cell q.1).2, hj_cc⟩).1
          else qs.idxOf q.1 * stride + n * n) = _
        rw [dite_eq_left_of_eq_true (eq_true hbag)]
        have hi' : (⟨(cellCoord c.cell q.1).1, hi_cc⟩ : Fin c.k) = i := by
          apply Fin.ext; dsimp only; rw [hcc]
        have hj' : (⟨(cellCoord c.cell q.1).2, hj_cc⟩ : Fin c.k) = i := by
          apply Fin.ext; dsimp only; rw [hcc]
        rw [hi', hj']
      have ho₁ := gridMinorHost_pair_lt_stride (U (invFun ⟨ι, hι⟩) i i).2 (V (invFun ⟨ι, hι⟩) i i).2
      have ho₂ := gridMinorHost_pair_lt_stride (ι i).2 (ι i).2
      have hEq : qs.idxOf q.1 * (n * n + 2) + ((U (invFun ⟨ι, hι⟩) i i).1 * n +
            (V (invFun ⟨ι, hι⟩) i i).1) =
          qs.idxOf q.1 * (n * n + 2) + ((ι i).1 * n + (ι i).1) := by
        rw [← add_assoc, ← add_assoc, ← hspec, hinv]
      have h := (gridMinorHost_id_inj ho₁ ho₂ hEq).2
      exact Fin.ext (gridMinorHost_pair_inj (V (invFun ⟨ι, hι⟩) i i).2 (ι i).2 h).1
  simp only [subgraphCount_def]
  exact Nat.card_congr (hbij.trans (subgraphCopiesTopEquivIncreasingCliques c.k G).symm)

/-- A graph has exactly one `0`-clique (the empty subgraph). -/
theorem subgraphCount_top_zero (G : Graph) :
    subgraphCount (⊤ : SimpleGraph (Fin 0)) G.induced = 1 := by
  simp only [subgraphCount_def]
  change Nat.card (SubgraphCopies (⊤ : SimpleGraph (Fin 0)) G.induced) = 1
  rw [Nat.card_congr (subgraphCopiesTopEquivIncreasingCliques 0 G)]
  have : Unique (IncreasingCliques 0 G) :=
    { default := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
      uniq := fun ⟨ι, _⟩ => Subtype.ext (funext fun i => Fin.elim0 i) }
  exact Nat.card_unique

/-- The number of `1`-cliques in `G` equals the number of distinct vertices of `G`. -/
theorem subgraphCount_top_one (G : Graph) :
    subgraphCount (⊤ : SimpleGraph (Fin 1)) G.induced = G.distinctVertices.length := by
  simp only [subgraphCount_def]
  change Nat.card (SubgraphCopies (⊤ : SimpleGraph (Fin 1)) G.induced) = G.distinctVertices.length
  rw [Nat.card_congr (subgraphCopiesTopEquivIncreasingCliques 1 G)]
  let e : IncreasingCliques 1 G ≃ Fin G.distinctVertices.length :=
    { toFun := fun ⟨ι, _⟩ => ι 0
      invFun := fun u => ⟨fun _ => u, fun i j hij => by
        have := i.2; have := j.2; omega⟩
      left_inv := fun ⟨ι, _⟩ => Subtype.ext (funext fun i => by
        have hi : i = 0 := Fin.ext (by have := i.2; omega)
        rw [hi])
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

end GridMinorHost

end Papers.arxiv_2301_01696
