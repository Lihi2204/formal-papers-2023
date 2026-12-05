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

public import Papers.arxiv_2301_01696.FracturePipeline
public import Papers.arxiv_2301_01696.BenesLowerBound

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Computability.Primrec.List
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Induced Edge-Colouring Pipeline and Odd-Top-Coefficient Reductions

This module unifies the `⊕cp-Hom` → `⊕Sub` reductions of Sections 3.1 and 3.2 of Goldberg and Roth
(`arXiv:2301.01696`) for both parameterised (`⊕W[1]`) and fine-grained (`rETH`) complexity:

1. **Concrete induced edge-colouring** (`canonicalEdges`, `inducedEdgeColHost`): represents the
   edge-colouring of a `Q`-coloured host graph by the undirected edges of `Q` as a colour-disjoint
   `EdgeColHost` computable in polynomial time, whose rainbow `H`-subgraphs match
   `colSubCount H G (inducedEdgeCol G)` whenever `|E(H)| = |E(Q)|`.
2. **Mod-2 top-coefficient criterion** (`odd_fractureCoeff_top_iff`): `Odd (fractureCoeff Q H ⊤)`
   iff the number of 2-block fractures `ρ` of `Q` with `Q ♯ ρ ≃g H` is odd.
3. **Parameterised reduction** (`parityCpHom_fptQueryList_paritySub_of_oddTopCoeff`): turns any
   poly-time family `Q ↦ H_Q ∈ ℋ` with `Odd (fractureCoeff Q H_Q ⊤)` into an
   `FPTQueryListReduction` from `ParityCpHom 𝒬` to `ParitySub ℋ`.
4. **Fixed-length `ComputableInO` XOR** (`computableInO_xorList`): XORs any finite list of
   `ComputableInO` Boolean deciders without increasing the encoding-length polynomial exponent.
5. **Fine-grained `rETH` transfer**
   (`rETH_not_solvableInSubLogExpTime_paritySub_of_benes_oddTopCoeff`):
   lifts any Beneš `rETH` lower bound on `Q_d` to `ParitySub ℋ` whenever `H_d ∈ ℋ` satisfies
   `Odd (fractureCoeff (Q d) (H d) ⊤)` and `|V(Q d)| ≤ |V(H d)| ≤ C_H * |V(Q d)|`.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Canonical Undirected Edges and Concrete Induced Edge-Colouring -/

section InducedEdgeCol

/-- Canonical ordered pair `(min a b, max a b)`. -/
@[expose]
def ordPair (a b : ℕ) : ℕ × ℕ :=
  if a < b then (a, b) else (b, a)
theorem ordPair_def (a b : ℕ) : ordPair a b = (if a < b then (a, b) else (b, a)) := rfl
theorem ordPair_comm (a b : ℕ) : ordPair a b = ordPair b a := by
  unfold ordPair
  by_cases h1 : a < b
  · have h2 : ¬(b < a) := by omega
    simp [h1, h2]
  · by_cases h2 : b < a
    · simp [h1, h2]
    · have hab : a = b := by omega
      subst hab; simp

theorem ordPair_fst_lt_snd {a b : ℕ} (h : a ≠ b) : (ordPair a b).1 < (ordPair a b).2 := by
  unfold ordPair; split_ifs <;> omega

theorem ordPair_eq_iff {a b c d : ℕ} :
    ordPair a b = ordPair c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold ordPair
  split_ifs <;> constructor <;> intro h <;>
    (simp only [Prod.mk.injEq] at h ⊢) <;> omega

theorem computableInPolyTime_ordPair :
    ComputableInPolyTime (fun p : ℕ × ℕ => ordPair p.1 p.2)
      (encPair encNat encNat) (encPair encNat encNat) := by
  have ha := ComputableInPolyTime.fst encNat encNat
  have hb := ComputableInPolyTime.snd encNat encNat
  have hite := ComputableInPolyTime.ite (ComputableInPolyTime.binary_lt' ha hb)
    (ha.prod hb) (hb.prod ha)
  have heq : (fun p : ℕ × ℕ => if decide (p.1 < p.2) = true then (p.1, p.2) else (p.2, p.1)) =
      fun p => ordPair p.1 p.2 := by
    funext p; unfold ordPair; simp
  rwa [heq] at hite

/-- Deduplicated list of canonical undirected edges `ordPair a b` of `Q` (valid non-loops with
both endpoints in `Q.vertices`). -/
@[expose]
def canonicalEdges (Q : Graph) : List (ℕ × ℕ) :=
  dedupFirst
    ((Q.edges.filter fun e =>
        decide (e.1 ≠ e.2) && decide (e.1 ∈ Q.vertices) && decide (e.2 ∈ Q.vertices)).map
      fun e => ordPair e.1 e.2)

theorem canonicalEdges_nodup (Q : Graph) : (canonicalEdges Q).Nodup :=
  nodup_dedupFirst _

theorem mem_canonicalEdges_iff (Q : Graph) (p : ℕ × ℕ) :
    p ∈ canonicalEdges Q ↔
      p.1 < p.2 ∧ p.1 ∈ Q.vertices ∧ p.2 ∈ Q.vertices ∧ Q.toSimpleGraph.Adj p.1 p.2 := by
  unfold canonicalEdges
  rw [mem_dedupFirst, List.mem_map]
  constructor
  · rintro ⟨e, he, hord⟩
    rw [List.mem_filter] at he
    rcases he with ⟨he_mem, hcond⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨hne, hv1⟩, hv2⟩
    have hlt := ordPair_fst_lt_snd hne
    rw [hord] at hlt
    have hp_ord : p = ordPair p.1 p.2 := by unfold ordPair; simp [hlt]
    have heq := ordPair_eq_iff.mp (hord.trans hp_ord)
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨hlt, h1 ▸ hv1, h2 ▸ hv2, h1 ▸ h2 ▸ hne, Or.inl (by rwa [← h1, ← h2])⟩
    · exact ⟨hlt, h2 ▸ hv2, h1 ▸ hv1, h1 ▸ h2 ▸ Ne.symm hne, Or.inr (by rwa [← h1, ← h2])⟩
  · rintro ⟨hlt, hv1, hv2, hne, hadj | hadj⟩
    · refine ⟨(p.1, p.2), List.mem_filter.mpr ⟨hadj, ?_⟩, ?_⟩
      · simp [hne, hv1, hv2]
      · unfold ordPair; simp [hlt]
    · refine ⟨(p.2, p.1), List.mem_filter.mpr ⟨hadj, ?_⟩, ?_⟩
      · simp [Ne.symm hne, hv1, hv2]
      · rw [ordPair_comm]; unfold ordPair; simp [hlt]

theorem ordPair_mem_canonicalEdges_iff (Q : Graph) {a b : ℕ}
    (ha : a ∈ Q.vertices) (hb : b ∈ Q.vertices) :
    ordPair a b ∈ canonicalEdges Q ↔ Q.toSimpleGraph.Adj a b := by
  rw [mem_canonicalEdges_iff]
  constructor
  · rintro ⟨_, _, _, hadj⟩
    unfold ordPair at hadj; split_ifs at hadj
    · exact hadj
    · exact hadj.symm
  · intro hadj
    have hne : a ≠ b := Q.toSimpleGraph.ne_of_adj hadj
    refine ⟨ordPair_fst_lt_snd hne, ?_, ?_, ?_⟩
    · unfold ordPair; split_ifs <;> assumption
    · unfold ordPair; split_ifs <;> assumption
    · unfold ordPair; split_ifs
      · exact hadj
      · exact hadj.symm

theorem canonicalEdges_length_le (Q : Graph) : (canonicalEdges Q).length ≤ Q.edges.length := by
  unfold canonicalEdges
  have h1 : (dedupFirst
      ((Q.edges.filter fun e =>
          decide (e.1 ≠ e.2) && decide (e.1 ∈ Q.vertices) && decide (e.2 ∈ Q.vertices)).map
        fun e => ordPair e.1 e.2)).length ≤
      ((Q.edges.filter fun e =>
          decide (e.1 ≠ e.2) && decide (e.1 ∈ Q.vertices) && decide (e.2 ∈ Q.vertices)).map
        fun e => ordPair e.1 e.2).length := by
    rw [(dedupFirst_perm_dedup _).length_eq]
    exact List.Sublist.length_le (List.dedup_sublist _)
  exact h1.trans (by rw [List.length_map]; exact List.length_filter_le _ _)

theorem canonicalEdges_length_eq_card_edgeSet (Q : Graph) :
    (canonicalEdges Q).length = Nat.card Q.induced.edgeSet := by
  classical
  symm; refine Nat.card_eq_of_equiv_fin ?_
  let f : Q.induced.edgeSet → Fin (canonicalEdges Q).length := fun ⟨s, hs⟩ =>
    ⟨(canonicalEdges Q).idxOf (Sym2.lift ⟨fun u v => ordPair u.1 v.1,
        fun u v => ordPair_comm u.1 v.1⟩ s), by
      rw [List.idxOf_lt_length_iff]
      induction s using Sym2.ind with
      | _ u v => exact (ordPair_mem_canonicalEdges_iff Q u.2 v.2).mpr hs⟩
  let g : Fin (canonicalEdges Q).length → Q.induced.edgeSet := fun i =>
    let p := (canonicalEdges Q)[i.1]
    have hp := (mem_canonicalEdges_iff Q p).mp (List.getElem_mem i.2)
    ⟨s(⟨p.1, hp.2.1⟩, ⟨p.2, hp.2.2.1⟩), hp.2.2.2⟩
  refine ⟨f, g, ?_, ?_⟩
  · rintro ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      ext1; dsimp only [f, g]
      have hmem : ordPair u.1 v.1 ∈ canonicalEdges Q :=
        (ordPair_mem_canonicalEdges_iff Q u.2 v.2).mpr hs
      have hidx_lt : (canonicalEdges Q).idxOf (ordPair u.1 v.1) < (canonicalEdges Q).length :=
        List.idxOf_lt_length_iff.mpr hmem
      have hget : (canonicalEdges Q)[(canonicalEdges Q).idxOf (ordPair u.1 v.1)]'hidx_lt =
          ordPair u.1 v.1 := List.getElem_idxOf hidx_lt
      have h1 := congrArg Prod.fst hget
      have h2 := congrArg Prod.snd hget
      rw [Sym2.eq_iff]
      by_cases hlt : u.1 < v.1
      · have ho : ordPair u.1 v.1 = (u.1, v.1) := by unfold ordPair; simp [hlt]
        left; exact ⟨Subtype.ext (h1.trans (congrArg Prod.fst ho)),
          Subtype.ext (h2.trans (congrArg Prod.snd ho))⟩
      · have ho : ordPair u.1 v.1 = (v.1, u.1) := by unfold ordPair; simp [hlt]
        right; exact ⟨Subtype.ext (h1.trans (congrArg Prod.fst ho)),
          Subtype.ext (h2.trans (congrArg Prod.snd ho))⟩
  · intro i
    ext
    dsimp only [f, g]
    set p := (canonicalEdges Q)[i.1]
    have hp := (mem_canonicalEdges_iff Q p).mp (List.getElem_mem i.2)
    have hord : ordPair p.1 p.2 = p := by unfold ordPair; simp [hp.1]
    change (canonicalEdges Q).idxOf (ordPair p.1 p.2) = i.1
    rw [hord]
    exact List.Nodup.idxOf_getElem (canonicalEdges_nodup Q) i.1 i.2

theorem computableInPolyTime_canonicalEdges :
    ComputableInPolyTime canonicalEdges encGraph (encList (encPair encNat encNat)) := by
  unfold canonicalEdges
  have hfilt : ComputableInPolyTime
      (fun Q : Graph => Q.edges.filter fun e =>
        decide (e.1 ≠ e.2) && decide (e.1 ∈ Q.vertices) && decide (e.2 ∈ Q.vertices))
      encGraph (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.filterWithInput
      (encGraph_edges_polyTime (ComputableInPolyTime.id' (encIn := encGraph))) ?_
    let encE := encPair encNat encNat
    have hQ := ComputableInPolyTime.fst encGraph encE
    have he := ComputableInPolyTime.snd encGraph encE
    have hverts := encGraph_vertices_polyTime hQ
    have he1 := (ComputableInPolyTime.fst encNat encNat).comp he
    have he2 := (ComputableInPolyTime.snd encNat encNat).comp he
    have hne := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_eq' he1 he2)
    have hm1 := ComputableInPolyTime.decide_mem hverts he1
    have hm2 := ComputableInPolyTime.decide_mem hverts he2
    have hraw := ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hne hm1) hm2
    have heq : (fun p : Graph × (ℕ × ℕ) =>
          decide (p.2.1 ≠ p.2.2) && decide (p.2.1 ∈ p.1.vertices) &&
            decide (p.2.2 ∈ p.1.vertices)) =
        fun p => (!(decide (p.2.1 = p.2.2)) && decide (p.2.1 ∈ p.1.vertices)) &&
          decide (p.2.2 ∈ p.1.vertices) := by
      funext p; by_cases h : p.2.1 = p.2.2 <;> simp [h]
    rw [heq]; exact hraw
  have hmap := (ComputableInPolyTime.map computableInPolyTime_ordPair).comp hfilt
  exact (computableInPolyTime_dedupFirst (encPair encNat encNat)).comp hmap

/-- Concrete edge-coloured host graph obtained from a `CpHomInstance` by colouring each valid
non-loop edge `(u, v)` of `x.host` by the index of `ordPair (c u) (c v)` in
`canonicalEdges x.pattern`. -/
@[expose]
def inducedEdgeColHost (x : CpHomInstance) : EdgeColHost :=
  let ces := canonicalEdges x.pattern
  let validEdges := x.host.edges.filter fun e =>
    decide (e.1 ≠ e.2) && decide (e.1 ∈ x.host.vertices) && decide (e.2 ∈ x.host.vertices)
  { vertices := x.host.vertices
    alwaysEdges := []
    coloredEdges := validEdges.map fun e =>
      (e, ces.idxOf (ordPair (lookupCol x.host x.colList e.1) (lookupCol x.host x.colList e.2)))
    numColors := ces.length }

theorem computableInPolyTime_inducedEdgeColHost :
    ComputableInPolyTime inducedEdgeColHost encCpHomInstance encEdgeColHost := by
  unfold inducedEdgeColHost
  have hx := ComputableInPolyTime.id' (encIn := encCpHomInstance)
  have hpat := encCpHomInstance_pattern_polyTime hx
  have hhost := encCpHomInstance_host_polyTime hx
  have hcol := encCpHomInstance_colList_polyTime hx
  have hverts := encGraph_vertices_polyTime hhost
  have hedges := encGraph_edges_polyTime hhost
  have hces := computableInPolyTime_canonicalEdges.comp hpat
  have hvalid : ComputableInPolyTime
      (fun x : CpHomInstance => x.host.edges.filter fun e =>
        decide (e.1 ≠ e.2) && decide (e.1 ∈ x.host.vertices) && decide (e.2 ∈ x.host.vertices))
      encCpHomInstance (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.filterWithInput hedges ?_
    let encE := encPair encNat encNat
    have hx' := ComputableInPolyTime.fst encCpHomInstance encE
    have he := ComputableInPolyTime.snd encCpHomInstance encE
    have hverts' := hverts.comp hx'
    have he1 := (ComputableInPolyTime.fst encNat encNat).comp he
    have he2 := (ComputableInPolyTime.snd encNat encNat).comp he
    have hne := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_eq' he1 he2)
    have hm1 := ComputableInPolyTime.decide_mem hverts' he1
    have hm2 := ComputableInPolyTime.decide_mem hverts' he2
    have hraw := ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hne hm1) hm2
    have heq : (fun p : CpHomInstance × (ℕ × ℕ) =>
          decide (p.2.1 ≠ p.2.2) && decide (p.2.1 ∈ p.1.host.vertices) &&
            decide (p.2.2 ∈ p.1.host.vertices)) =
        fun p => (!(decide (p.2.1 = p.2.2)) && decide (p.2.1 ∈ p.1.host.vertices)) &&
          decide (p.2.2 ∈ p.1.host.vertices) := by
      funext p; by_cases h : p.2.1 = p.2.2 <;> simp [h]
    rw [heq]; exact hraw
  have hcolEdges : ComputableInPolyTime
      (fun x : CpHomInstance =>
        (x.host.edges.filter fun e =>
          decide (e.1 ≠ e.2) && decide (e.1 ∈ x.host.vertices) &&
            decide (e.2 ∈ x.host.vertices)).map fun e =>
          (e, (canonicalEdges x.pattern).idxOf
            (ordPair (lookupCol x.host x.colList e.1) (lookupCol x.host x.colList e.2))))
      encCpHomInstance (encList (encPair (encPair encNat encNat) encNat)) := by
    refine ComputableInPolyTime.mapWithInput hvalid ?_
    let encE := encPair encNat encNat
    have hx' := ComputableInPolyTime.fst encCpHomInstance encE
    have he := ComputableInPolyTime.snd encCpHomInstance encE
    have he1 := (ComputableInPolyTime.fst encNat encNat).comp he
    have he2 := (ComputableInPolyTime.snd encNat encNat).comp he
    have hhc := (hhost.comp hx').prod (hcol.comp hx')
    have hc1 := computableInPolyTime_lookupCol.comp (hhc.prod he1)
    have hc2 := computableInPolyTime_lookupCol.comp (hhc.prod he2)
    have hop := computableInPolyTime_ordPair.comp (hc1.prod hc2)
    have hidx := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.idxOfWithInput (hces.comp hx') hop)
    exact he.prod hidx
  have hnum := (ComputableInPolyTime.length (enc := encPair encNat encNat)).comp hces
  exact encEdgeColHost_mk_polyTime hverts (ComputableInPolyTime.const []) hcolEdges hnum

theorem inducedEdgeColHost_toGraph_vertices (x : CpHomInstance) :
    (inducedEdgeColHost x).toGraph.vertices = x.host.vertices := rfl

theorem inducedEdgeColHost_toGraph_induced (x : CpHomInstance) :
    (inducedEdgeColHost x).toGraph.induced = x.host.induced := by
  ext u v
  simp only [Graph.induced, Graph.toSimpleGraph, EdgeColHost.toGraph_def, inducedEdgeColHost,
    List.nil_append, List.map_map, Function.comp_def, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hne, ⟨e, ⟨he, _⟩, heq⟩ | ⟨e, ⟨he, _⟩, heq⟩⟩
    · exact ⟨hne, Or.inl (by rcases heq with rfl; exact he)⟩
    · exact ⟨hne, Or.inr (by rcases heq with rfl; exact he)⟩
  · rintro ⟨hne, he | he⟩
    · exact ⟨hne, Or.inl ⟨(u.1, v.1), ⟨he, ⟨hne, u.2⟩, v.2⟩, rfl⟩⟩
    · exact ⟨hne, Or.inr ⟨(v.1, u.1), ⟨he, ⟨Ne.symm hne, v.2⟩, u.2⟩, rfl⟩⟩

theorem inducedEdgeColHost_hasEdgeColor_iff {x : CpHomInstance} (_hx : x.IsValidSurjective)
    {u v c : ℕ} :
    (inducedEdgeColHost x).HasEdgeColor u v c ↔
      u ∈ x.host.vertices ∧ v ∈ x.host.vertices ∧ x.host.toSimpleGraph.Adj u v ∧
        c = (canonicalEdges x.pattern).idxOf
          (ordPair (lookupCol x.host x.colList u) (lookupCol x.host x.colList v)) := by
  simp only [EdgeColHost.HasEdgeColor_def]; unfold inducedEdgeColHost
  simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro (⟨e, ⟨he, ⟨hne, hu⟩, hv⟩, rfl, rfl⟩ | ⟨e, ⟨he, ⟨hne, hv⟩, hu⟩, rfl, rfl⟩)
    · exact ⟨hu, hv, ⟨hne, Or.inl he⟩, rfl⟩
    · exact ⟨hu, hv, ⟨Ne.symm hne, Or.inr he⟩, by rw [ordPair_comm]⟩
  · rintro ⟨hu, hv, ⟨hne, he | he⟩, rfl⟩
    · exact Or.inl ⟨(u, v), ⟨he, ⟨hne, hu⟩, hv⟩, rfl, rfl⟩
    · exact Or.inr ⟨(v, u), ⟨he, ⟨Ne.symm hne, hv⟩, hu⟩, rfl, by rw [ordPair_comm]⟩

theorem inducedEdgeColHost_isColorDisjoint {x : CpHomInstance} (hx : x.IsValidSurjective) :
    (inducedEdgeColHost x).IsColorDisjoint := by
  refine ⟨?_, ?_, ?_⟩
  · intro ec hec
    simp only [inducedEdgeColHost, List.mem_map, List.mem_filter, Bool.and_eq_true,
      decide_eq_true_eq] at hec
    rcases hec with ⟨e, ⟨he, ⟨hne, hu⟩, hv⟩, rfl⟩
    change (canonicalEdges x.pattern).idxOf _ < (canonicalEdges x.pattern).length
    rw [List.idxOf_lt_length_iff]
    have hcu := hx.1 e.1 hu
    have hcv := hx.1 e.2 hv
    have hadj : x.pattern.toSimpleGraph.Adj
        (lookupCol x.host x.colList e.1) (lookupCol x.host x.colList e.2) :=
      hx.2.1 e.1 e.2 hu hv ⟨hne, Or.inl he⟩
    exact (ordPair_mem_canonicalEdges_iff x.pattern hcu hcv).mpr hadj
  · intro _ _ _ _; simp [inducedEdgeColHost]
  · intro u v c₁ c₂ h1 h2
    rw [inducedEdgeColHost_hasEdgeColor_iff hx] at h1 h2
    rw [h1.2.2.2, h2.2.2.2]

/-- Rainbow copies of `H` in `inducedEdgeColHost x` are equinumerous with edge-colourful copies
`colSubCount H (x.toQColoured hx).graph (inducedEdgeCol (x.toQColoured hx))` whenever
`|E(H)| = |E(x.pattern)|`. -/
theorem inducedEdgeColHost_rainbow_eq_colSubCount {U : Type*}
    {H : SimpleGraph U} {x : CpHomInstance} (hx : x.IsValidSurjective)
    (hcard : Nat.card H.edgeSet = Nat.card x.pattern.induced.edgeSet) :
    Nat.card {S : (inducedEdgeColHost x).toGraph.induced.Subgraph //
        Nonempty (S.coe ≃g H) ∧ (inducedEdgeColHost x).IsRainbow S} =
      colSubCount H (x.toQColoured hx).graph (inducedEdgeCol (x.toQColoured hx)) := by
  classical
  have hGeq : (inducedEdgeColHost x).toGraph.induced = x.host.induced :=
    inducedEdgeColHost_toGraph_induced x
  simp only [colSubCount_def]
  let eCol : x.pattern.induced.edgeSet ≃ Fin (canonicalEdges x.pattern).length :=
    { toFun := fun ⟨s, hs⟩ =>
        ⟨(canonicalEdges x.pattern).idxOf (Sym2.lift ⟨fun u v => ordPair u.1 v.1,
            fun u v => ordPair_comm u.1 v.1⟩ s), by
          rw [List.idxOf_lt_length_iff]
          induction s using Sym2.ind with
          | _ u v => exact (ordPair_mem_canonicalEdges_iff x.pattern u.2 v.2).mpr hs⟩
      invFun := fun i =>
        let p := (canonicalEdges x.pattern)[i.1]
        have hp := (mem_canonicalEdges_iff x.pattern p).mp (List.getElem_mem i.2)
        ⟨s(⟨p.1, hp.2.1⟩, ⟨p.2, hp.2.2.1⟩), hp.2.2.2⟩
      left_inv := fun ⟨s, hs⟩ => by
        induction s using Sym2.ind with
        | _ u v =>
          ext1
          dsimp only
          have hmem : ordPair u.1 v.1 ∈ canonicalEdges x.pattern :=
            (ordPair_mem_canonicalEdges_iff x.pattern u.2 v.2).mpr hs
          have hidx_lt : (canonicalEdges x.pattern).idxOf (ordPair u.1 v.1) <
              (canonicalEdges x.pattern).length := List.idxOf_lt_length_iff.mpr hmem
          have hget : (canonicalEdges x.pattern)[
              (canonicalEdges x.pattern).idxOf (ordPair u.1 v.1)]'hidx_lt = ordPair u.1 v.1 :=
            List.getElem_idxOf hidx_lt
          have h1 := congrArg Prod.fst hget
          have h2 := congrArg Prod.snd hget
          simp only [Sym2.lift_mk]
          rw [Sym2.eq_iff]
          by_cases hlt : u.1 < v.1
          · have ho : ordPair u.1 v.1 = (u.1, v.1) := by unfold ordPair; simp [hlt]
            left; exact ⟨Subtype.ext (h1.trans (congrArg Prod.fst ho)),
              Subtype.ext (h2.trans (congrArg Prod.snd ho))⟩
          · have ho : ordPair u.1 v.1 = (v.1, u.1) := by unfold ordPair; simp [hlt]
            right; exact ⟨Subtype.ext (h1.trans (congrArg Prod.fst ho)),
              Subtype.ext (h2.trans (congrArg Prod.snd ho))⟩
      right_inv := fun i => by
        ext
        dsimp only
        set p := (canonicalEdges x.pattern)[i.1]
        have hp := (mem_canonicalEdges_iff x.pattern p).mp (List.getElem_mem i.2)
        have hord : ordPair p.1 p.2 = p := by unfold ordPair; simp [hp.1]
        change (canonicalEdges x.pattern).idxOf (ordPair p.1 p.2) = i.1
        rw [hord]
        exact List.Nodup.idxOf_getElem (canonicalEdges_nodup x.pattern) i.1 i.2 }
  have hcast : ∀ (G' : SimpleGraph {w // w ∈ x.host.vertices}) (hEq : G' = x.host.induced),
      Nat.card {S : G'.Subgraph //
          Nonempty (S.coe ≃g H) ∧
            ∀ c : Fin (canonicalEdges x.pattern).length,
              ∃ u v : {w // w ∈ x.host.vertices},
                S.Adj u v ∧ (inducedEdgeColHost x).HasEdgeColor u.1 v.1 c.1} =
      Nat.card {S : x.host.induced.Subgraph //
          Nonempty (S.coe ≃g H) ∧
            Function.Bijective
              (fun e : S.edgeSet =>
                inducedEdgeCol (x.toQColoured hx) ⟨e.1, S.edgeSet_subset e.2⟩)} := by
    rintro _ rfl
    refine Nat.card_congr
      { toFun := fun ⟨S, hS, hR⟩ => ⟨S, hS, ?_⟩
        invFun := fun ⟨S, hS, hB⟩ => ⟨S, hS, ?_⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    · have hScard : Nat.card S.edgeSet = Nat.card x.pattern.induced.edgeSet := by
        rw [← hcard]
        let iso := hS.some
        let e1 : S.coe.edgeSet ≃ S.edgeSet :=
          { toFun := fun ⟨e, he⟩ => ⟨Sym2.map Subtype.val e, by
              induction e using Sym2.ind with | _ a b => exact he⟩
            invFun := fun ⟨e, he⟩ =>
              ⟨Sym2.pmap (fun w hw => ⟨w, hw⟩) e (fun w hw => by
                induction e using Sym2.ind with
                | _ a b =>
                  rcases Sym2.mem_iff.mp hw with rfl | rfl
                  · exact S.edge_vert he
                  · exact S.edge_vert he.symm), by
                induction e using Sym2.ind with | _ a b => exact he⟩
            left_inv := fun ⟨e, _⟩ => Subtype.ext (by
              induction e using Sym2.ind with | _ a b => rfl)
            right_inv := fun ⟨e, _⟩ => Subtype.ext (by
              induction e using Sym2.ind with | _ a b => rfl) }
        let e2 : S.coe.edgeSet ≃ H.edgeSet :=
          { toFun := fun ⟨e, he⟩ => ⟨Sym2.map iso e, by
              induction e using Sym2.ind with | _ a b => exact iso.map_rel_iff.mpr he⟩
            invFun := fun ⟨e, he⟩ => ⟨Sym2.map iso.symm e, by
              induction e using Sym2.ind with | _ a b => exact iso.symm.map_rel_iff.mpr he⟩
            left_inv := fun ⟨e, _⟩ => Subtype.ext (by
              induction e using Sym2.ind with | _ a b => simp)
            right_inv := fun ⟨e, _⟩ => Subtype.ext (by
              induction e using Sym2.ind with | _ a b => simp) }
        exact Nat.card_congr (e1.symm.trans e2)
      rw [Fintype.bijective_iff_surjective_and_card]
      refine ⟨fun q => ?_, ?_⟩
      · obtain ⟨u, v, huv, hcol⟩ := hR (eCol q)
        refine ⟨⟨s(u, v), huv⟩, eCol.injective ?_⟩
        rw [inducedEdgeColHost_hasEdgeColor_iff hx] at hcol
        ext
        exact hcol.2.2.2.symm
      · simpa only [Nat.card_eq_fintype_card] using hScard
    · intro c
      obtain ⟨⟨e, he⟩, hqe⟩ := hB.2 (eCol.symm c)
      induction e using Sym2.ind with
      | _ u v =>
        refine ⟨u, v, he, (inducedEdgeColHost_hasEdgeColor_iff hx).mpr
          ⟨u.2, v.2, S.adj_sub he, ?_⟩⟩
        have h1 : eCol (inducedEdgeCol (x.toQColoured hx) ⟨s(u, v), S.edgeSet_subset he⟩) = c := by
          dsimp only at hqe
          rw [hqe, eCol.apply_symm_apply]
        exact (congrArg Fin.val h1).symm
  exact hcast (inducedEdgeColHost x).toGraph.induced hGeq
private theorem edgeList_length_eq_card_edgeSet (G : Graph) :
    G.edgeList.length = Nat.card G.induced.edgeSet := by
  classical
  let f : Fin G.edgeList.length → G.induced.edgeSet := fun i =>
    let e := G.edgeList.getD i.1 (0, 0)
    have hm := G.of_mem_edgeList (G.getD_edgeList_mem i.2)
    ⟨s(⟨e.1, hm.2.2.1⟩, ⟨e.2, hm.2.2.2⟩), ⟨hm.2.1, Or.inl hm.1⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j hij => ?_, fun ⟨s, hs⟩ => ?_⟩
    · have hsq : s((G.edgeList.getD i.1 (0, 0)).1, (G.edgeList.getD i.1 (0, 0)).2) =
          s((G.edgeList.getD j.1 (0, 0)).1, (G.edgeList.getD j.1 (0, 0)).2) := by
        have h1 := congrArg (Sym2.map Subtype.val ∘ Subtype.val) hij
        simpa [f] using h1
      rw [Sym2.eq_iff] at hsq
      rcases hsq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Fin.ext (G.eq_of_getD_edgeList i.2 j.2 (Or.inl (Prod.ext h1 h2)))
      · exact Fin.ext (G.eq_of_getD_edgeList i.2 j.2 (Or.inr (Prod.ext h1 h2)))
    · induction s using Sym2.ind with
      | _ u v =>
        rcases G.exists_mem_edgeList hs with h | h
        · obtain ⟨i, hi, heq⟩ := List.getElem_of_mem h
          refine ⟨⟨i, hi⟩, Subtype.ext ?_⟩
          have hd : G.edgeList.getD i (0, 0) = (u.1, v.1) := by
            rw [List.getD_eq_getElem _ _ hi]; exact heq
          change s(⟨(G.edgeList.getD i (0, 0)).1, _⟩, ⟨(G.edgeList.getD i (0, 0)).2, _⟩) = s(u, v)
          rw [Sym2.eq_iff]; left
          exact ⟨Subtype.ext (congrArg Prod.fst hd), Subtype.ext (congrArg Prod.snd hd)⟩
        · obtain ⟨i, hi, heq⟩ := List.getElem_of_mem h
          refine ⟨⟨i, hi⟩, Subtype.ext ?_⟩
          have hd : G.edgeList.getD i (0, 0) = (v.1, u.1) := by
            rw [List.getD_eq_getElem _ _ hi]; exact heq
          change s(⟨(G.edgeList.getD i (0, 0)).1, _⟩, ⟨(G.edgeList.getD i (0, 0)).2, _⟩) = s(u, v)
          rw [Sym2.eq_iff]; right
          exact ⟨Subtype.ext (congrArg Prod.fst hd), Subtype.ext (congrArg Prod.snd hd)⟩
  simpa using Nat.card_congr (Equiv.ofBijective f hf)

/-- Linear size bound for `concreteFiberProduct`: `graphSize ≤ 2 * graphSize x.host`. -/
theorem graphSize_concreteFiberProduct_le (x : CpHomInstance) (S : List (ℕ × ℕ)) :
    graphSize (concreteFiberProduct x S).host ≤ 2 * graphSize x.host := by
  classical
  have hv : (concreteFiberProduct x S).host.distinctVertices.length ≤
      2 * x.host.distinctVertices.length := by
    rw [Graph.length_distinctVertices]
    exact (List.toFinset_card_le _).trans (concreteFiberProduct_verts_le x S)
  have he : (concreteFiberProduct x S).host.edgeList.length ≤ x.host.edgeList.length := by
    rw [edgeList_length_eq_card_edgeSet, edgeList_length_eq_card_edgeSet]
    have hmem_e : ∀ {a b : ℕ}, (a, b) ∈ (concreteFiberProduct x S).host.edges →
        ∃ u v : ℕ, u ≠ v ∧ u ∈ x.host.vertices ∧ v ∈ x.host.vertices ∧ (u, v) ∈ x.host.edges ∧
          a = 2 * u + (if twoBlockSide S (lookupCol x.host x.colList u)
              (lookupCol x.host x.colList v) then 1 else 0) ∧
          b = 2 * v + (if twoBlockSide S (lookupCol x.host x.colList v)
              (lookupCol x.host x.colList u) then 1 else 0) := by
      intro a b hab
      change (a, b) ∈ concreteFiberEdges x S at hab
      simp only [concreteFiberEdges_def] at hab
      rw [List.mem_flatMap] at hab
      rcases hab with ⟨e, he, hmem⟩
      by_cases hc : decide (e.1 ≠ e.2 ∧ e.1 ∈ x.host.distinctVertices ∧
          e.2 ∈ x.host.distinctVertices) = true
      · simp only [hc, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hmem
        simp only [decide_eq_true_eq] at hc
        exact ⟨e.1, e.2, hc.1, Graph.mem_distinctVertices.mp hc.2.1,
          Graph.mem_distinctVertices.mp hc.2.2, he, hmem.1, hmem.2⟩
      · simp [hc] at hmem
    have hdiv : ∀ {a b : ℕ}, (a, b) ∈ (concreteFiberProduct x S).host.edges →
        a / 2 ≠ b / 2 ∧ a / 2 ∈ x.host.vertices ∧ b / 2 ∈ x.host.vertices ∧
          (a / 2, b / 2) ∈ x.host.edges ∧
          a = 2 * (a / 2) + (if twoBlockSide S (lookupCol x.host x.colList (a / 2))
              (lookupCol x.host x.colList (b / 2)) then 1 else 0) ∧
          b = 2 * (b / 2) + (if twoBlockSide S (lookupCol x.host x.colList (b / 2))
              (lookupCol x.host x.colList (a / 2)) then 1 else 0) := by
      intro a b hab
      obtain ⟨u, v, hne, hu, hv, huv, ha, hb⟩ := hmem_e hab
      have ha2 : a / 2 = u := by subst ha; split_ifs <;> omega
      have hb2 : b / 2 = v := by subst hb; split_ifs <;> omega
      rw [ha2, hb2]
      exact ⟨hne, hu, hv, huv, ha, hb⟩
    let ψ : (concreteFiberProduct x S).host.induced.edgeSet → Sym2 ℕ :=
      fun ⟨e, _⟩ =>
        Sym2.map (fun w : {u // u ∈ (concreteFiberProduct x S).host.vertices} => w.1 / 2) e
    have hψ_inj : Function.Injective ψ := by
      rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hEq
      induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with
        | _ a₂ b₂ =>
          have h1 : ∀ {a b : {u // u ∈ (concreteFiberProduct x S).host.vertices}},
              (concreteFiberProduct x S).host.induced.Adj a b →
              a.1 = 2 * (a.1 / 2) + (if twoBlockSide S (lookupCol x.host x.colList (a.1 / 2))
                  (lookupCol x.host x.colList (b.1 / 2)) then 1 else 0) ∧
              b.1 = 2 * (b.1 / 2) + (if twoBlockSide S (lookupCol x.host x.colList (b.1 / 2))
                  (lookupCol x.host x.colList (a.1 / 2)) then 1 else 0) := by
            intro a b hab
            rcases hab with ⟨_, h | h⟩
            · exact ⟨(hdiv h).2.2.2.2.1, (hdiv h).2.2.2.2.2⟩
            · exact ⟨(hdiv h).2.2.2.2.2, (hdiv h).2.2.2.2.1⟩
          have ⟨ha₁, hb₁⟩ := h1 he₁
          have ⟨ha₂, hb₂⟩ := h1 he₂
          change s(a₁.1 / 2, b₁.1 / 2) = s(a₂.1 / 2, b₂.1 / 2) at hEq
          rw [Sym2.eq_iff] at hEq
          ext1
          rw [Sym2.eq_iff]
          rcases hEq with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
          · left
            exact ⟨Subtype.ext (by rw [ha₁, ha₂, hd1, hd2]),
              Subtype.ext (by rw [hb₁, hb₂, hd1, hd2])⟩
          · right
            exact ⟨Subtype.ext (by rw [ha₁, hb₂, hd1, hd2]),
              Subtype.ext (by rw [hb₁, ha₂, hd1, hd2])⟩
    let img : x.host.induced.edgeSet → Sym2 ℕ :=
      fun ⟨e, _⟩ => Sym2.map Subtype.val e
    have hmap : ∀ e : (concreteFiberProduct x S).host.induced.edgeSet,
        ∃ e' : x.host.induced.edgeSet, img e' = ψ e := by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        rcases he with ⟨_, hab | hba⟩
        · obtain ⟨hne, hu, hv, huv, _, _⟩ := hdiv hab
          exact ⟨⟨s(⟨a.1 / 2, hu⟩, ⟨b.1 / 2, hv⟩), ⟨hne, Or.inl huv⟩⟩, rfl⟩
        · obtain ⟨hne, hv, hu, hvu, _, _⟩ := hdiv hba
          exact ⟨⟨s(⟨a.1 / 2, hu⟩, ⟨b.1 / 2, hv⟩), ⟨Ne.symm hne, Or.inr hvu⟩⟩, rfl⟩
    let θ : (concreteFiberProduct x S).host.induced.edgeSet → x.host.induced.edgeSet :=
      fun e => (hmap e).choose
    have hθ_inj : Function.Injective θ := fun e₁ e₂ h =>
      hψ_inj ((hmap e₁).choose_spec.symm.trans ((congrArg img h).trans (hmap e₂).choose_spec))
    simpa only [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective θ hθ_inj
  simp only [graphSize_def]
  omega

/-- Masking an `inducedEdgeColHost` never increases `graphSize`. -/
theorem graphSize_inducedEdgeColHost_subgraphMask_le (x : CpHomInstance) (cMask : ℕ) :
    graphSize ((inducedEdgeColHost x).subgraphMask cMask) ≤ graphSize x.host := by
  classical
  have hv : ((inducedEdgeColHost x).subgraphMask cMask).distinctVertices =
      x.host.distinctVertices := rfl
  have he : ((inducedEdgeColHost x).subgraphMask cMask).edgeList.length ≤
      x.host.edgeList.length := by
    rw [edgeList_length_eq_card_edgeSet, edgeList_length_eq_card_edgeSet]
    have hle : ((inducedEdgeColHost x).subgraphMask cMask).induced ≤ x.host.induced := by
      intro u v huv
      rcases huv with ⟨hne, he' | he'⟩
      · simp only [EdgeColHost.subgraphMask_def, inducedEdgeColHost, List.nil_append, List.mem_map,
          List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at he'
        rcases he' with ⟨⟨e, c⟩, ⟨⟨e', ⟨he', _⟩, hpair⟩, _⟩, rfl⟩
        rcases Prod.mk.inj hpair with ⟨rfl, _⟩
        exact ⟨hne, Or.inl he'⟩
      · simp only [EdgeColHost.subgraphMask_def, inducedEdgeColHost, List.nil_append, List.mem_map,
          List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at he'
        rcases he' with ⟨⟨e, c⟩, ⟨⟨e', ⟨he', _⟩, hpair⟩, _⟩, rfl⟩
        rcases Prod.mk.inj hpair with ⟨rfl, _⟩
        exact ⟨hne, Or.inr he'⟩
    let ι : ((inducedEdgeColHost x).subgraphMask cMask).induced.edgeSet →
        x.host.induced.edgeSet := fun ⟨e, he'⟩ =>
      ⟨e, by induction e using Sym2.ind with | _ u v => exact hle he'⟩
    have hι : Function.Injective ι := by
      rintro ⟨e₁, _⟩ ⟨e₂, _⟩ h
      have hval : (e₁ : Sym2 {w // w ∈ x.host.vertices}) = e₂ := congrArg Subtype.val h
      exact Subtype.ext hval
    simpa only [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective ι hι
  simp only [graphSize_def]; rw [hv]; omega

end InducedEdgeCol

/-! ### 2. Odd Top-Coefficient Criterion and Mod-2 Inversion -/

section OddTopCoeff
private theorem zmod2_intCast_eq_one_iff_odd (z : ℤ) : ((z : ZMod 2) = 1) ↔ Odd z := by
  rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) from rfl, ZMod.intCast_eq_intCast_iff_dvd_sub]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨-k, by omega⟩
  · rintro ⟨k, rfl⟩; exact ⟨-k, by omega⟩
private theorem zmod2_natCast_eq_one_iff_odd' (n : ℕ) : ((n : ZMod 2) = 1) ↔ Odd n := by
  simpa only [Int.cast_natCast, Int.odd_natCast] using zmod2_intCast_eq_one_iff_odd (n : ℤ)

/-- **Mod-2 top-coefficient characterization**: `fractureCoeff Q H ⊤` is odd if and only if the
number of 2-block fractures `ρ` of `Q` with `Q ♯ ρ ≃g H` is odd. -/
theorem odd_fractureCoeff_top_iff {V U : Type*} [Fintype V] (Q : SimpleGraph V)
    (H : SimpleGraph U) :
    Odd (fractureCoeff Q H (Fracture.top Q)) ↔
      Odd (@Finset.filter _ (fun ρ : Fracture Q =>
        (∀ v : V, ρ.numBlocks v ≤ 2) ∧ Nonempty (fractureGraph Q ρ ≃g H))
        (fun _ => @instDecidableAnd _ _ Fintype.decidableForallFintype (Classical.propDecidable _))
        Finset.univ).card := by
  classical
  rw [← zmod2_intCast_eq_one_iff_odd, ← zmod2_natCast_eq_one_iff_odd', fractureCoeff_top]
  have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  push_cast
  refine Iff.of_eq (congrArg (· = (1 : ZMod 2)) (Finset.sum_congr rfl fun ρ _ => ?_))
  by_cases hIso : Nonempty (fractureGraph Q ρ ≃g H)
  · simp only [hIso, and_true, ↓reduceIte]
    have hmob : Odd ρ.mobiusTop ↔ ∀ v : V, ρ.numBlocks v ≤ 2 := by
      rw [← fractureMobius_top, fractureMobius_top_odd_iff]
    split_ifs with h2
    · exact (zmod2_intCast_eq_one_iff_odd _).mpr (hmob.mpr h2)
    · rcases hz (ρ.mobiusTop : ZMod 2) with h0 | h1
      · exact h0
      · exact absurd (hmob.mp ((zmod2_intCast_eq_one_iff_odd _).mp h1)) h2
  · simp [hIso]

/-- Canonical edge bijection between `Q ♯ ρ` and `Q`. -/
noncomputable def fractureGraphEdgeEquiv {V : Type*} (Q : SimpleGraph V) (ρ : Fracture Q) :
    (fractureGraph Q ρ).edgeSet ≃ Q.edgeSet :=
  Equiv.ofBijective
    (fun ⟨e, he⟩ =>
      ⟨Sym2.map Sigma.fst e, by
        induction e using Sym2.ind with
        | _ a b => exact he.1⟩)
    (by
      classical
      refine ⟨?_, ?_⟩
      · rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hEq
        induction e₁ using Sym2.ind with
        | _ a₁ b₁ =>
          induction e₂ using Sym2.ind with
          | _ a₂ b₂ =>
            rcases a₁ with ⟨u₁, bu₁⟩; rcases b₁ with ⟨v₁, bv₁⟩
            rcases a₂ with ⟨u₂, bu₂⟩; rcases b₂ with ⟨v₂, bv₂⟩
            rcases he₁ with ⟨huv₁, hbu₁, hbv₁⟩
            rcases he₂ with ⟨huv₂, hbu₂, hbv₂⟩
            have h1 := congrArg Subtype.val hEq
            change s(u₁, v₁) = s(u₂, v₂) at h1
            rw [Sym2.eq_iff] at h1
            ext1; rw [Sym2.eq_iff]
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · left; exact ⟨Sigma.ext rfl (heq_of_eq (hbu₁.trans hbu₂.symm)),
                Sigma.ext rfl (heq_of_eq (hbv₁.trans hbv₂.symm))⟩
            · right
              have hswap : incidentEdgeOfAdj huv₁ = incidentEdgeOfAdj huv₂.symm :=
                Subtype.ext (Subtype.ext (by simp [incidentEdgeOfAdj_def]))
              have hswap' : incidentEdgeOfAdj huv₁.symm = incidentEdgeOfAdj huv₂ :=
                Subtype.ext (Subtype.ext (by simp [incidentEdgeOfAdj_def]))
              exact ⟨Sigma.ext rfl (heq_of_eq (hbu₁.trans ((congrArg _ hswap).trans hbv₂.symm))),
                Sigma.ext rfl (heq_of_eq (hbv₁.trans ((congrArg _ hswap').trans hbu₂.symm)))⟩
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ u v =>
          have huv : Q.Adj u v := he
          refine ⟨⟨s(⟨u, Quotient.mk (ρ.rel u) (incidentEdgeOfAdj huv)⟩,
              ⟨v, Quotient.mk (ρ.rel v) (incidentEdgeOfAdj huv.symm)⟩),
            ⟨huv, rfl, rfl⟩⟩, rfl⟩)

/-- If `Odd (fractureCoeff Q H ⊤)`, then `H` has no isolated vertices and `|E(H)| = |E(Q)|`. -/
theorem noIsolated_and_card_edgeSet_of_odd_fractureCoeff_top {V U : Type*} [Fintype V]
    {Q : SimpleGraph V} {H : SimpleGraph U}
    (hodd : Odd (fractureCoeff Q H (Fracture.top Q))) :
    NoIsolated H ∧ Nat.card H.edgeSet = Nat.card Q.edgeSet := by
  classical
  have hpos : 0 < (Finset.univ.filter fun ρ : Fracture Q =>
      (∀ v : V, ρ.numBlocks v ≤ 2) ∧ Nonempty (fractureGraph Q ρ ≃g H)).card := by
    have hcard := (odd_fractureCoeff_top_iff Q H).mp hodd
    rcases hcard with ⟨k, hk⟩; omega
  obtain ⟨ρ, hρ⟩ := Finset.card_pos.mp hpos
  obtain ⟨iso⟩ := (Finset.mem_filter.mp hρ).2.2
  refine ⟨fun u => ?_, ?_⟩
  · obtain ⟨w, hw⟩ := fractureGraph_noIsolated ρ (iso.symm u)
    exact ⟨iso w, by simpa using iso.map_rel_iff.mpr hw⟩
  · let eIso : H.edgeSet ≃ (fractureGraph Q ρ).edgeSet :=
      { toFun := fun ⟨e, he⟩ => ⟨Sym2.map iso.symm e, by
          induction e using Sym2.ind with | _ a b => exact iso.symm.map_rel_iff.mpr he⟩
        invFun := fun ⟨e, he⟩ => ⟨Sym2.map iso e, by
          induction e using Sym2.ind with | _ a b => exact iso.map_rel_iff.mpr he⟩
        left_inv := fun ⟨e, _⟩ => Subtype.ext (by induction e using Sym2.ind with | _ a b => simp)
        right_inv := fun ⟨e,
          _⟩ => Subtype.ext (by induction e using Sym2.ind with | _ a b => simp) }
    exact Nat.card_congr (eIso.trans (fractureGraphEdgeEquiv Q ρ))

/-- **Unified Mod-2 Inversion via Induced Edge-Colouring**: if `x` is a valid surjective
`Q`-coloured instance (`Q` without isolated vertices) and `Odd (fractureCoeff Q H ⊤)`, then
`⊕ColHom((Q, id) → x)` equals the parity of the double sum over all 2-block fracture masks `m`
and all edge-colour subsets `cMask` of `#Sub(H → (G ×_Q (Q ♯ σ_m))_{cMask})`. -/
theorem odd_colHomCount_iff_sum_inducedEdgeCol {x : CpHomInstance} (hx : x.IsValidSurjective)
    (hNoIso : NoIsolated x.pattern.induced) {H : Graph}
    (hodd : Odd (fractureCoeff x.pattern.induced H.induced (Fracture.top x.pattern.induced))) :
    Odd (colHomCount (QColouredGraph.id x.pattern.induced) (x.toQColoured hx)) ↔
      Odd (∑ m : Fin (2 ^ (nonFirstPairs x.pattern).length),
        ∑ cMask : Fin (2 ^ (canonicalEdges x.pattern).length),
          subgraphCount H.induced
            ((inducedEdgeColHost (concreteFiberProduct x
              (filterByMask (nonFirstPairs x.pattern) m.1))).subgraphMask cMask.1).induced) := by
  classical
  obtain ⟨hNoIsoH, hCardH⟩ := noIsolated_and_card_edgeSet_of_odd_fractureCoeff_top hodd
  have hinv := fracture_lincomb_inversion_mod_two (x.toQColoured hx)
    (fractureCoeff x.pattern.induced H.induced) (Fracture.top x.pattern.induced) hodd
  rw [colHomCount_top hNoIso (x.toQColoured hx)] at hinv
  rw [hinv]
  have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hterm : ∀ m : Fin (2 ^ (nonFirstPairs x.pattern).length),
      Odd (∑ cMask : Fin (2 ^ (canonicalEdges x.pattern).length),
          subgraphCount H.induced
            ((inducedEdgeColHost (concreteFiberProduct x
              (filterByMask (nonFirstPairs x.pattern) m.1))).subgraphMask cMask.1).induced) ↔
        Odd (∑ ρ : Fracture x.pattern.induced,
          fractureCoeff x.pattern.induced H.induced ρ *
            (colHomCount (canonicalCol x.pattern.induced ρ)
              (fiberProduct (x.toQColoured hx)
                (canonicalCol x.pattern.induced
                  (fractureOfSubset x.pattern
                    (filterByMask (nonFirstPairs x.pattern) m.1)))) : ℤ)) := by
    intro m
    set S := filterByMask (nonFirstPairs x.pattern) m.1
    have hS : ∀ r ∈ S, r ∈ nonFirstPairs x.pattern := fun _ hr => filterByMask_subset _ _ hr
    have hxm := concreteFiberProduct_validSurjective hx hNoIso hS
    set E := inducedEdgeColHost (concreteFiberProduct x S)
    have hEdisj := inducedEdgeColHost_isColorDisjoint hxm
    have h1 := EdgeColHost.odd_sum_subgraphCount_iff H.induced E hEdisj
    have hpat : (concreteFiberProduct x S).pattern = x.pattern := rfl
    have hcard' : Nat.card H.induced.edgeSet =
        Nat.card (concreteFiberProduct x S).pattern.induced.edgeSet := hCardH
    have h2 := inducedEdgeColHost_rainbow_eq_colSubCount (H := H.induced) hxm hcard'
    have h3 : colSubCount H.induced ((concreteFiberProduct x S).toQColoured hxm).graph
          (inducedEdgeCol ((concreteFiberProduct x S).toQColoured hxm)) =
        colSubCount H.induced
          (fiberProduct (x.toQColoured hx)
            (canonicalCol x.pattern.induced (fractureOfSubset x.pattern S))).graph
          (inducedEdgeCol (fiberProduct (x.toQColoured hx)
            (canonicalCol x.pattern.induced (fractureOfSubset x.pattern S)))) := by
      rw [colSubCount_eq_sum_colEmb hNoIsoH, colSubCount_eq_sum_colEmb hNoIsoH]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      change (if Nonempty (fractureGraph x.pattern.induced ρ ≃g H.induced) then _ else 0) = _
      by_cases hIso : Nonempty (fractureGraph x.pattern.induced ρ ≃g H.induced)
      · simp only [hIso, ↓reduceIte]
        exact colEmbCount_concreteFiberProduct hx hNoIso hS (canonicalCol x.pattern.induced ρ)
      · simp only [hIso, ↓reduceIte]
    have h4 := colSubCount_eq_fracture_lincomb hNoIsoH
      (fiberProduct (x.toQColoured hx)
        (canonicalCol x.pattern.induced (fractureOfSubset x.pattern S)))
    change Odd (∑ cMask : Fin (2 ^ E.numColors),
        subgraphCount H.induced (E.subgraphMask cMask.1).induced) ↔ _
    rw [h1, h2, h3, ← Int.odd_natCast, h4]
  let e2 : Fin (2 ^ (nonFirstPairs x.pattern).length) ≃
      {σ : Fracture x.pattern.induced // ∀ v, σ.numBlocks v ≤ 2} :=
    Equiv.ofBijective _ (fractureOfSubset_bijective_on_masks hNoIso)
  rw [← zmod2_intCast_eq_one_iff_odd, ← zmod2_natCast_eq_one_iff_odd']
  refine Iff.of_eq (congrArg (· = (1 : ZMod 2)) ?_)
  let Fσ : Fracture x.pattern.induced → ZMod 2 := fun σ =>
    if Odd (∑ ρ : Fracture x.pattern.induced,
      fractureCoeff x.pattern.induced H.induced ρ *
        (colHomCount (canonicalCol x.pattern.induced ρ)
          (fiberProduct (x.toQColoured hx) (canonicalCol x.pattern.induced σ)) : ℤ))
    then (1 : ZMod 2) else 0
  have hlhs :
      ((∑ σ : Fracture x.pattern.induced,
        if σ ≤ Fracture.top x.pattern.induced ∧
            Odd (fractureMobius σ (Fracture.top x.pattern.induced)) then
          if Odd (∑ ρ : Fracture x.pattern.induced,
            fractureCoeff x.pattern.induced H.induced ρ *
              (colHomCount (canonicalCol x.pattern.induced ρ)
                (fiberProduct (x.toQColoured hx) (canonicalCol x.pattern.induced σ)) : ℤ))
          then (1 : ℤ) else 0
        else 0 : ℤ) : ZMod 2) =
      ∑ m : Fin (2 ^ (nonFirstPairs x.pattern).length),
        Fσ (fractureOfSubset x.pattern (filterByMask (nonFirstPairs x.pattern) m.1)) := by
    push_cast
    have hsimp :
        (∑ σ : Fracture x.pattern.induced,
          if σ ≤ Fracture.top x.pattern.induced ∧
              Odd (fractureMobius σ (Fracture.top x.pattern.induced)) then Fσ σ else 0) =
        ∑ σ ∈ Finset.univ.filter (fun σ : Fracture x.pattern.induced =>
            ∀ v, σ.numBlocks v ≤ 2), Fσ σ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp [Fracture.le_top σ, fractureMobius_top_odd_iff]
    change (∑ σ : Fracture x.pattern.induced,
      if σ ≤ Fracture.top x.pattern.induced ∧
          Odd (fractureMobius σ (Fracture.top x.pattern.induced)) then Fσ σ else 0) = _
    rw [hsimp]
    symm
    refine (Fintype.sum_equiv e2 _ (fun σ => Fσ σ.1) (fun _ => rfl)).trans ?_
    exact (Finset.sum_subtype (Finset.univ.filter fun σ : Fracture x.pattern.induced =>
        ∀ v, σ.numBlocks v ≤ 2) (fun _ => by simp) Fσ).symm
  trans (∑ m : Fin (2 ^ (nonFirstPairs x.pattern).length),
      Fσ (fractureOfSubset x.pattern (filterByMask (nonFirstPairs x.pattern) m.1)))
  · convert hlhs
  push_cast
  refine Finset.sum_congr rfl fun m _ => ?_
  dsimp only [Fσ]
  by_cases ho : Odd (∑ cMask : Fin (2 ^ (canonicalEdges x.pattern).length),
      subgraphCount H.induced
        ((inducedEdgeColHost (concreteFiberProduct x
          (filterByMask (nonFirstPairs x.pattern) m.1))).subgraphMask cMask.1).induced)
  · simp only [(hterm m).mp ho, ↓reduceIte]
    have h1 := (zmod2_natCast_eq_one_iff_odd' _).mpr ho
    push_cast at h1; exact h1.symm
  · have hne : ¬Odd (∑ ρ : Fracture x.pattern.induced,
        fractureCoeff x.pattern.induced H.induced ρ *
          (colHomCount (canonicalCol x.pattern.induced ρ)
            (fiberProduct (x.toQColoured hx)
              (canonicalCol x.pattern.induced
                (fractureOfSubset x.pattern
                  (filterByMask (nonFirstPairs x.pattern) m.1)))) : ℤ)) :=
      fun h => ho ((hterm m).mpr h)
    simp only [hne, ↓reduceIte]
    rcases hz (∑ cMask : Fin (2 ^ (canonicalEdges x.pattern).length),
        (subgraphCount H.induced
          ((inducedEdgeColHost (concreteFiberProduct x
            (filterByMask (nonFirstPairs x.pattern) m.1))).subgraphMask cMask.1).induced :
            ZMod 2)) with h0 | h1
    · exact h0.symm
    · have h1' : ((∑ cMask : Fin (2 ^ (canonicalEdges x.pattern).length),
          subgraphCount H.induced
            ((inducedEdgeColHost (concreteFiberProduct x
              (filterByMask (nonFirstPairs x.pattern) m.1))).subgraphMask cMask.1).induced : ℕ) :
          ZMod 2) = 1 := by push_cast; exact h1
      exact absurd ((zmod2_natCast_eq_one_iff_odd' _).mp h1') ho

end OddTopCoeff

/-! ### 3. Parameterised `⊕W[1]`-Hardness Transfer via Odd Top Coefficient -/

section ParameterisedTransfer
private theorem nonFirstPairs_length_le' (Q : Graph) :
    (nonFirstPairs Q).length ≤ graphSize Q * graphSize Q := by
  have hsub : (nonFirstPairs Q).toFinset ⊆
      Q.distinctVertices.toFinset ×ˢ Q.distinctVertices.toFinset := by
    intro p hp
    rw [List.mem_toFinset] at hp
    simp only [nonFirstPairs_def, List.mem_flatMap, List.mem_map] at hp
    rcases hp with ⟨v, hv, w, hw, rfl⟩
    rw [Finset.mem_product, List.mem_toFinset, List.mem_toFinset]
    exact ⟨hv, (List.mem_filter.mp (List.mem_of_mem_drop hw)).1⟩
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (nodup_nonFirstPairs Q), Finset.card_product,
    List.toFinset_card_of_nodup (Graph.nodup_distinctVertices Q)] at hcard
  have hvle : Q.distinctVertices.length ≤ graphSize Q := Nat.le_add_right _ _
  exact le_trans hcard (Nat.mul_le_mul hvle hvle)

private def inducedFractureRawQueries (patternOf : Graph → Graph)
    (p : CpHomInstance × ℕ) : List SubInstance :=
  let H := patternOf p.1.pattern
  (List.range (cappedPow2 (nonFirstPairs p.1.pattern).length p.2)).flatMap fun m =>
    let xm := concreteFiberProduct p.1 (filterByMask (nonFirstPairs p.1.pattern) m)
    let E := inducedEdgeColHost xm
    (List.range (cappedPow2 E.numColors p.2)).map fun cMask =>
      ⟨H, E.subgraphMask cMask⟩

private theorem computableInPolyTime_inducedHostOfMask :
    ComputableInPolyTime
      (fun p : CpHomInstance × ℕ =>
        inducedEdgeColHost
          (concreteFiberProduct p.1 (filterByMask (nonFirstPairs p.1.pattern) p.2)))
      (encPair encCpHomInstance encUnary) encEdgeColHost := by
  have hx := ComputableInPolyTime.fst encCpHomInstance encUnary
  have hm := ComputableInPolyTime.snd encCpHomInstance encUnary
  have hpairs := computableInPolyTime_nonFirstPairs.comp (encCpHomInstance_pattern_polyTime hx)
  have hS := (computableInPolyTime_filterByMask (encPair encNat encNat)).comp (hpairs.prod hm)
  have hxm := computableInPolyTime_concreteFiberProduct.comp (hx.prod hS)
  exact ComputableInPolyTime.of_enc_eq (computableInPolyTime_inducedEdgeColHost.comp hxm)
    (fun _ => rfl)

private theorem computableInPolyTime_inducedFractureRawQueries {patternOf : Graph → Graph}
    (hpat : ComputableInPolyTime patternOf encGraph encGraph) :
    ComputableInPolyTime (inducedFractureRawQueries patternOf)
      (encPair encCpHomInstance encUnary) (encList encSubInstance) := by
  unfold inducedFractureRawQueries
  let encP := encPair encCpHomInstance encUnary
  have hx := ComputableInPolyTime.fst encCpHomInstance encUnary
  have hpad := ComputableInPolyTime.snd encCpHomInstance encUnary
  have hQ := encCpHomInstance_pattern_polyTime hx
  have hH := hpat.comp hQ
  have hpairs := computableInPolyTime_nonFirstPairs.comp hQ
  have hlen := (ComputableInPolyTime.length (enc := encPair encNat encNat)).comp hpairs
  have hM := computableInPolyTime_cappedPow2.comp (hlen.prod hpad)
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hM) ?_
  let encA := encPair encP encUnary
  have hpA := ComputableInPolyTime.fst encP encUnary
  have hmA := ComputableInPolyTime.snd encP encUnary
  have hE := computableInPolyTime_inducedHostOfMask.comp ((hx.comp hpA).prod hmA)
  have hK := computableInPolyTime_cappedPow2.comp
    ((encEdgeColHost_numColors_polyTime hE).prod (hpad.comp hpA))
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hK) ?_
  have haB := ComputableInPolyTime.fst encA encUnary
  have hcB := ComputableInPolyTime.snd encA encUnary
  exact ComputableInPolyTime.of_enc_eq
    (encSubInstance_mk_polyTime (hH.comp (hpA.comp haB))
      (computableInPolyTime_edgeColSubgraphMask.comp ((hE.comp haB).prod hcB)))
    (fun _ => rfl)

private theorem odd_sum_ite_odd_iff {M K : ℕ} (F : Fin M → Fin K → ℕ) :
    Odd (∑ m : Fin M, ∑ c : Fin K, if Odd (F m c) then 1 else 0) ↔
      Odd (∑ m : Fin M, ∑ c : Fin K, F m c) := by
  rw [← zmod2_natCast_eq_one_iff_odd', ← zmod2_natCast_eq_one_iff_odd']
  refine Iff.of_eq (congrArg (· = (1 : ZMod 2)) ?_); push_cast
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun c _ => ?_
  have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  by_cases ho : Odd (F m c)
  · simp [ho, (zmod2_natCast_eq_one_iff_odd' _).mpr ho]
  · rcases hz ((F m c : ℕ) : ZMod 2) with h0 | h1
    · simp only [ho, ↓reduceIte, h0]
    · exact absurd ((zmod2_natCast_eq_one_iff_odd' _).mp h1) ho

private theorem isComputable_nat_pow2' : IsComputable (fun n : ℕ => 2 ^ n) encNat encNat := by
  refine isComputable_nat_of_computable ?_
  have hstep : Computable (fun p : ℕ × (ℕ × ℕ) => 2 * p.2.2) :=
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)).to_comp
  have hr : Partrec (fun n : ℕ =>
      Nat.rec (motive := fun _ => Part ℕ) (Part.some 1)
        (fun _ ih => ih.bind fun acc => Part.some (2 * acc)) n) :=
    Partrec.nat_rec Computable.id (Computable.const 1) hstep.partrec.to₂
  have hrec : Computable (fun n : ℕ =>
      Nat.rec (motive := fun _ => ℕ) 1 (fun _ acc => 2 * acc) n) :=
    hr.of_eq fun n => by
      induction n with
      | zero => rfl
      | succ k ih =>
        change (Nat.rec (motive := fun _ => Part ℕ) (Part.some 1)
          (fun _ ih => ih.bind fun acc => Part.some (2 * acc)) k).bind
          (fun acc => Part.some (2 * acc)) = _
        rw [ih]; simp [Part.bind_some]
  exact hrec.of_eq fun n => by
    induction n with
    | zero => rfl
    | succ k ih =>
      change 2 * Nat.rec (motive := fun _ => ℕ) 1 (fun _ acc => 2 * acc) k = 2 ^ (k + 1)
      rw [ih, pow_succ']

private theorem isComputable_nat_sq' : IsComputable (fun n : ℕ => n * n) encNat encNat :=
  isComputable_nat_of_computable (Primrec.nat_mul.comp Primrec.id Primrec.id).to_comp

private theorem countP_flatMap_range {α : Type*} (n : ℕ) (f : ℕ → List α) (p : α → Bool) :
    ((List.range n).flatMap f).countP p = ∑ i : Fin n, (f i.1).countP p := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.countP_append, ih,
      List.flatMap_singleton, Fin.sum_univ_castSucc]
    rfl

private theorem countP_map_range {α : Type*} (n : ℕ) (f : ℕ → α) (p : α → Bool) :
    ((List.range n).map f).countP p = ∑ i : Fin n, if p (f i.1) = true then 1 else 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.countP_append, ih,
      List.map_singleton, List.countP_singleton, Fin.sum_univ_castSucc]
    rfl

/-- **Odd-Top-Coefficient FPT Reduction (`⊕cp-Hom(𝒬) ≤^{fpt}_T ⊕Sub(ℋ)`)**:
Works uniformly for any odd number of 2-block fractures isomorphic to `patternOf Q` (both the
unique fracture of Section 3.1 and the `3^{|V(H)|}` odd fractures of Section 3.2). -/
noncomputable def parityCpHom_fptQueryList_paritySub_of_oddTopCoeff
    {𝒬 ℋ : Set Graph}
    (hNoIso : ∀ Q ∈ 𝒬, NoIsolated Q.induced)
    (patternOf : Graph → Graph)
    (hpat_poly : ComputableInPolyTime patternOf encGraph encGraph)
    (g_H : ℕ → ℕ) (hg_H : IsComputable g_H encNat encNat)
    (hpat_mem : ∀ Q ∈ 𝒬, patternOf Q ∈ ℋ)
    (hpat_size : ∀ Q ∈ 𝒬, graphSize (patternOf Q) ≤ g_H (graphSize Q))
    (hodd : ∀ Q ∈ 𝒬, Odd (fractureCoeff Q.induced (patternOf Q).induced (Fracture.top Q.induced))) :
    FPTQueryListReduction (encCpHomInstanceOn 𝒬) (encSubInstanceOn ℋ)
      (paramCpHom 𝒬) (paramSub ℋ) (ParityCpHom 𝒬) (ParitySub ℋ) := by
  classical
  let f : ℕ → ℕ := fun k => max (2 ^ (k * k)) (2 ^ k)
  have hf : IsComputable f encNat encNat :=
    isComputable_nat_max (isComputable_nat_pow2'.comp isComputable_nat_sq') isComputable_nat_pow2'
  have hraw_mem : ∀ (p : CpHomInstanceOn 𝒬 × ℕ) (q : SubInstance),
      q ∈ inducedFractureRawQueries patternOf (p.1.1, p.2) → q.pattern ∈ ℋ := by
    intro p q hq
    simp only [inducedFractureRawQueries, List.mem_flatMap, List.mem_map] at hq
    rcases hq with ⟨_, _, _, _, rfl⟩; exact hpat_mem _ p.1.2.1
  let queries (p : CpHomInstanceOn 𝒬 × ℕ) : List (SubInstanceOn ℋ) :=
    (inducedFractureRawQueries patternOf (p.1.1, p.2)).attach.map fun ⟨q, hq⟩ => ⟨q,
      hraw_mem p q hq⟩
  refine FPTQueryListReduction.of_xor queries f g_H hf hg_H ?_ ?_ ?_
  · have hproj : ComputableInPolyTime (fun p : CpHomInstanceOn 𝒬 × ℕ => (p.1.1, p.2))
        (encPair (encCpHomInstanceOn 𝒬) encUnary) (encPair encCpHomInstance encUnary) :=
      ComputableInPolyTime.of_enc_eq
        (ComputableInPolyTime.id' (encIn := encPair (encCpHomInstanceOn 𝒬) encUnary)) fun _ => rfl
    refine ComputableInPolyTime.of_enc_eq
      ((computableInPolyTime_inducedFractureRawQueries hpat_poly).comp hproj) fun p => ?_
    change ((inducedFractureRawQueries patternOf (p.1.1, p.2)).attach.map
        fun q => (⟨q.1, hraw_mem p q.1 q.2⟩ : SubInstanceOn ℋ)).flatMap
        (frame ∘ ⇑(encSubInstanceOn ℋ)) =
      (inducedFractureRawQueries patternOf (p.1.1, p.2)).flatMap (frame ∘ ⇑encSubInstance)
    rw [List.flatMap_map]
    have h := List.flatMap_map (f := Subtype.val) (g := frame ∘ ⇑encSubInstance)
      (l := (inducedFractureRawQueries patternOf (p.1.1, p.2)).attach)
    rw [List.attach_map_subtype_val] at h; exact h.symm
  · intro x pad hpad
    have hcount_eq : (queries (x, pad)).countP (fun b => decide (b ∈ ParitySub ℋ)) =
        (inducedFractureRawQueries patternOf (x.1, pad)).countP
          (fun b => decide (Odd (subgraphCount b.pattern.induced b.host.induced))) := by
      simp only [queries, List.countP_map]
      rw [← List.countP_attach (p := fun b : SubInstance =>
          decide (Odd (subgraphCount b.pattern.induced b.host.induced)))]
      refine List.countP_congr fun q _ => ?_
      dsimp only [Function.comp_apply]; rw [decide_eq_true_iff, decide_eq_true_iff]; rfl
    rw [hcount_eq]
    have hM_le : 2 ^ (nonFirstPairs x.1.pattern).length ≤ pad :=
      (Nat.pow_le_pow_right (by omega) (nonFirstPairs_length_le' x.1.pattern)).trans
        ((le_max_left _ _).trans hpad)
    have hK_le : 2 ^ (canonicalEdges x.1.pattern).length ≤ pad := by
      have hle : (canonicalEdges x.1.pattern).length ≤ graphSize x.1.pattern := by
        have h1 : (canonicalEdges x.1.pattern).length = x.1.pattern.edgeList.length := by
          rw [canonicalEdges_length_eq_card_edgeSet, edgeList_length_eq_card_edgeSet]
        rw [h1]; exact Nat.le_add_left _ _
      exact (Nat.pow_le_pow_right (by omega) hle).trans ((le_max_right _ _).trans hpad)
    unfold inducedFractureRawQueries
    rw [cappedPow2_eq_pow hM_le, countP_flatMap_range]
    have hinner : ∀ m : Fin (2 ^ (nonFirstPairs x.1.pattern).length),
        ((List.range (cappedPow2 (inducedEdgeColHost (concreteFiberProduct x.1
            (filterByMask (nonFirstPairs x.1.pattern) m.1))).numColors pad)).map fun cMask =>
          SubInstance.mk (patternOf x.1.pattern)
            ((inducedEdgeColHost (concreteFiberProduct x.1
              (filterByMask (nonFirstPairs x.1.pattern) m.1))).subgraphMask cMask)).countP
          (fun b => decide (Odd (subgraphCount b.pattern.induced b.host.induced))) =
        ∑ cMask : Fin (2 ^ (canonicalEdges x.1.pattern).length),
          if Odd (subgraphCount (patternOf x.1.pattern).induced
              ((inducedEdgeColHost (concreteFiberProduct x.1
                (filterByMask (nonFirstPairs x.1.pattern) m.1))).subgraphMask cMask.1).induced)
          then 1 else 0 := fun m => by
      have hnum : (inducedEdgeColHost (concreteFiberProduct x.1
          (filterByMask (nonFirstPairs x.1.pattern) m.1))).numColors =
          (canonicalEdges x.1.pattern).length := rfl
      rw [hnum, cappedPow2_eq_pow hK_le, countP_map_range]
      refine Finset.sum_congr rfl fun cMask _ => by simp
    simp_rw [hinner]
    rw [odd_sum_ite_odd_iff,
      ← odd_colHomCount_iff_sum_inducedEdgeCol x.2.2 (hNoIso _ x.2.1) (hodd _ x.2.1)]
    rfl
  · intro x pad _ b hb
    simp only [queries, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hb
    rcases hb with ⟨q, hq, rfl⟩
    simp only [inducedFractureRawQueries, List.mem_flatMap, List.mem_map] at hq
    rcases hq with ⟨_, _, _, _, rfl⟩; exact hpat_size _ x.2.1

end ParameterisedTransfer

/-! ### 4. Fixed-Length `ComputableInO` XOR Combinator -/

section XorList

theorem computableInPolyTime_bool_xor :
    ComputableInPolyTime (fun p : Bool × Bool => xor p.1 p.2)
      (encPair encBool encBool) encBool := by
  have h := ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.fst encBool encBool)
      (ComputableInPolyTime.snd encBool encBool))
  exact ComputableInPolyTime.of_enc_eq h fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl

theorem foldl_xor_cons (b : Bool) (l : List Bool) :
    (b :: l).foldl xor false = xor b (l.foldl xor false) := by
  have hgen : ∀ (acc : Bool) (xs : List Bool),
      xs.foldl xor (xor b acc) = xor b (xs.foldl xor acc) := by
    intro acc xs
    induction xs generalizing acc with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldl_cons]
      have hassoc : xor (xor b acc) x = xor b (xor acc x) := by
        cases b <;> cases acc <;> cases x <;> rfl
      rw [hassoc, ih]
  simpa [List.foldl_cons, Bool.false_xor] using hgen false l

theorem foldl_xor_eq_true_iff_odd_countP (l : List Bool) :
    l.foldl xor false = true ↔ Odd (l.countP id) := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    rw [foldl_xor_cons, List.countP_cons]
    cases b with
    | false => simpa using ih
    | true =>
      simp only [Bool.true_xor, Bool.not_eq_true', id_eq, ↓reduceIte]
      rw [Nat.odd_add_one, ← Bool.not_eq_true]
      exact not_congr ih

/-- Fixed-length XOR of any finite list of `ComputableInO` Boolean functions, adding only a
linear input-length term and a constant (preserving any encoding-length degree `d_enc ≥ 1`). -/
theorem computableInO_xorList {α : Type} {encIn : α ↪ List Bool}
    (gs : List (α → Bool)) (ts : List (α → ℕ))
    (hlen : gs.length = ts.length)
    (hO : ∀ (i : ℕ) (hi : i < gs.length),
      ComputableInO (gs[i]) encIn encBool (ts[i]'(hlen ▸ hi)) (ts[i]'(hlen ▸ hi))) :
    ∃ C : ℕ,
      ComputableInO (fun x => (gs.map (· x)).foldl xor false) encIn encBool
        (fun x => (encIn x).length + (ts.map (· x)).sum + C)
        (fun x => (encIn x).length + (ts.map (· x)).sum + C) := by
  obtain ⟨d_xor, _, hxor_deg⟩ := computableInPolyTime_bool_xor.exists_degree
  let K_xor : ℕ := 16 ^ d_xor
  have hlen_pair : ∀ p : Bool × Bool, ((encPair encBool encBool p).length + 1) ^ d_xor ≤ K_xor := by
    intro ⟨a, b⟩
    have h1 : (encPair encBool encBool (a, b)).length + 1 ≤ 16 := by
      cases a <;> cases b <;> decide
    exact Nat.pow_le_pow_left h1 d_xor
  have hxor_O : ComputableInO (fun p : Bool × Bool => xor p.1 p.2)
      (encPair encBool encBool) encBool (fun _ => K_xor) (fun _ => K_xor) :=
    hxor_deg.inO.mono_le (fun p => hlen_pair p) (fun p => hlen_pair p)
  induction gs generalizing ts with
  | nil =>
    cases ts with
    | nil =>
      refine ⟨0, ?_⟩
      simpa using (ComputableInO.const (encIn := encIn) (encMid := encBool) false)
    | cons _ _ => cases hlen
  | cons g gs' ih =>
    cases ts with
    | nil => cases hlen
    | cons t ts' =>
      have hlen' : gs'.length = ts'.length := Nat.succ.inj hlen
      have hg : ComputableInO g encIn encBool t t := hO 0 (Nat.zero_lt_succ _)
      have hO' : ∀ (i : ℕ) (hi : i < gs'.length),
          ComputableInO (gs'[i]) encIn encBool (ts'[i]'(hlen' ▸ hi)) (ts'[i]'(hlen' ▸ hi)) :=
        fun i hi => hO (i + 1) (Nat.succ_lt_succ hi)
      obtain ⟨C', hrest⟩ := ih ts' hlen' hO'
      refine ⟨C' + K_xor, ?_⟩
      have hcomp := hxor_O.comp (hg.prod hrest)
      have heq : ((fun p : Bool × Bool => xor p.1 p.2) ∘
          fun x => (g x, (gs'.map (· x)).foldl xor false)) =
          fun x => ((g :: gs').map (· x)).foldl xor false := by
        funext x; simp only [Function.comp_apply, List.map_cons, foldl_xor_cons]
      rw [heq] at hcomp
      refine hcomp.mono_le (fun x => ?_) (fun x => ?_) <;>
        (simp only [List.map_cons, List.sum_cons]; omega)

end XorList

/-! ### 5. Fine-Grained `rETH` Transfer via Beneš Networks and Odd Top Coefficient -/

section FineGrainedTransfer

/-- Single-query builder for fixed `(H, m, cMask)`: uniform polynomial degree independent of `d`! -/
@[expose]
def inducedSingleQuery (p : CpHomInstance × (Graph × (ℕ × ℕ))) : SubInstance :=
  let x := p.1
  let H := p.2.1
  let m := p.2.2.1
  let cMask := p.2.2.2
  let xm := concreteFiberProduct x (filterByMask (nonFirstPairs x.pattern) m)
  let E := inducedEdgeColHost xm
  ⟨H, E.subgraphMask cMask⟩

theorem computableInPolyTime_inducedSingleQuery :
    ComputableInPolyTime inducedSingleQuery
      (encPair encCpHomInstance (encPair encGraph (encPair encUnary encUnary)))
      encSubInstance := by
  unfold inducedSingleQuery
  let encM := encPair encUnary encUnary
  let encR := encPair encGraph encM
  have hx := ComputableInPolyTime.fst encCpHomInstance encR
  have hr := ComputableInPolyTime.snd encCpHomInstance encR
  have hH := (ComputableInPolyTime.fst encGraph encM).comp hr
  have hmm := (ComputableInPolyTime.snd encGraph encM).comp hr
  have hm := (ComputableInPolyTime.fst encUnary encUnary).comp hmm
  have hc := (ComputableInPolyTime.snd encUnary encUnary).comp hmm
  have hE := computableInPolyTime_inducedHostOfMask.comp (hx.prod hm)
  exact ComputableInPolyTime.of_enc_eq
    (encSubInstance_mk_polyTime hH (computableInPolyTime_edgeColSubgraphMask.comp (hE.prod hc)))
    (fun _ => rfl)

private theorem pair_len_mul_le {a b c : ℕ} (hc : c + 4 ≤ b) :
    2 * a + 1 + c + 1 ≤ b * (a + 1) := by
  nlinarith

/-- **Fine-Grained `rETH` Lower Bound Transfer for `⊕Sub(ℋ)`**:
If `Q_d` (`d ≥ 2`) is a Beneš-routable graph family without isolated vertices and
`2^d ≤ |V(Q_d)| ≤ C_V * d * 2^d`, and `H_d ∈ ℋ` satisfies `Odd (fractureCoeff (Q d) (H d) ⊤)`
and `|V(Q_d)| ≤ |V(H_d)| ≤ C_H * |V(Q_d)|` (`1 ≤ C_H`), then assuming `rETH`, `⊕Sub(ℋ)` cannot
be solved in time `f(|H|) · |G|^{o(|V(H)| / log |V(H)|)}`. -/
theorem rETH_not_solvableInSubLogExpTime_paritySub_of_benes_oddTopCoeff
    (Q : ℕ → Graph) (R : ∀ d : ℕ, 2 ≤ d → BenesRouter (Q d) d)
    (hNoIso : ∀ d : ℕ, 2 ≤ d → NoIsolated (Q d).induced)
    {C_V C_H : ℕ} (hCV : 1 ≤ C_V) (hCH : 1 ≤ C_H)
    (hV_lo : ∀ d : ℕ, 2 ≤ d → 2 ^ d ≤ (Q d).distinctVertices.length)
    (hV_hi : ∀ d : ℕ, 2 ≤ d → (Q d).distinctVertices.length ≤ C_V * d * 2 ^ d)
    (ℋ : Set Graph) (H : ℕ → Graph)
    (hH_mem : ∀ d : ℕ, 2 ≤ d → H d ∈ ℋ)
    (hH_lo : ∀ d : ℕ, 2 ≤ d → (Q d).distinctVertices.length ≤ (H d).distinctVertices.length)
    (hH_hi : ∀ d : ℕ, 2 ≤ d → (H d).distinctVertices.length ≤ C_H * (Q d).distinctVertices.length)
    (hodd : ∀ d : ℕ, 2 ≤ d →
      Odd (fractureCoeff (Q d).induced (H d).induced (Fracture.top (Q d).induced)))
    (hrETH : rETH) :
    ¬SolvableInSubLogExpTime (encSubInstanceOn ℋ) (ParitySub ℋ)
      (paramSub ℋ) (fun x => x.1.pattern.distinctVertices.length)
      (fun x => graphSize x.1.host) := by
  rintro ⟨f_sub, hsub⟩
  obtain ⟨d_q, _, hq_deg⟩ := computableInPolyTime_inducedSingleQuery.exists_degree
  let 𝒬 : Set Graph := {G | ∃ d, 2 ≤ d ∧ G = Q d}
  have hQ_mem : ∀ d : ℕ, 2 ≤ d → Q d ∈ 𝒬 := fun d hd => ⟨d, hd, rfl⟩
  refine rETH_not_solvableInSubLogExpTime_parityCpHom_of_benes_dec
    Q R hNoIso hCV hV_lo hV_hi 𝒬 hQ_mem (fun _ => 1) (max 1 d_q) (fun ε hε d hd => ?_) hrETH
  let ε' : ℝ := ε / (C_H : ℝ)
  have hCH_pos : (0 : ℝ) < (C_H : ℝ) := by exact_mod_cast hCH
  have hε'_pos : 0 < ε' := div_pos hε hCH_pos
  obtain ⟨dec_sub, t_sub, c_sub, hsub_O, hsub_iff, ht_sub⟩ :=
    DecidableInTimeO.exists_computableInO (hsub ε' hε'_pos)
  set Qd := Q d; set Hd := H d
  have hHd_mem : Hd ∈ ℋ := hH_mem d hd
  set M := 2 ^ (nonFirstPairs Qd).length; set K := 2 ^ (canonicalEdges Qd).length
  let pairs : List (ℕ × ℕ) :=
    (List.range M).flatMap fun m => (List.range K).map fun cMask => (m, cMask)
  let mkQuery (mc : ℕ × ℕ) (x : CpHomInstanceOn 𝒬) : SubInstanceOn ℋ :=
    ⟨inducedSingleQuery (x.1, (Hd, mc)), hHd_mem⟩
  let gOf (mc : ℕ × ℕ) (x : CpHomInstanceOn 𝒬) : Bool := dec_sub (mkQuery mc x)
  let encCfg := encPair encGraph (encPair encUnary encUnary)
  let tOf (mc : ℕ × ℕ) (x : CpHomInstanceOn 𝒬) : ℕ :=
    ((encCpHomInstance x.1).length + (encCpHomInstance x.1).length) +
      ((encPair encCpHomInstance encCfg (x.1, (Hd, mc))).length + 1) ^ d_q + t_sub (mkQuery mc x)
  have hO_mc : ∀ mc : ℕ × ℕ,
      ComputableInO (gOf mc) (encCpHomInstanceOn 𝒬) encBool (tOf mc) (tOf mc) := fun mc => by
    have hx_id : ComputableInO (fun x : CpHomInstanceOn 𝒬 => x.1)
        (encCpHomInstanceOn 𝒬) encCpHomInstance
        (fun x => (encCpHomInstance x.1).length) (fun x => (encCpHomInstance x.1).length) :=
      (ComputableInO.id' (encMid := encCpHomInstanceOn 𝒬)).of_enc_eq fun _ => rfl
    have hconst : ComputableInO (fun _ : CpHomInstanceOn 𝒬 => (Hd, mc))
        (encCpHomInstanceOn 𝒬) encCfg
        (fun x => (encCpHomInstance x.1).length) (fun x => (encCpHomInstance x.1).length) :=
      ComputableInO.const (Hd, mc)
    have hq_on : ComputableInO (mkQuery mc) (encCpHomInstanceOn 𝒬) (encSubInstanceOn ℋ)
        (fun x => ((encCpHomInstance x.1).length + (encCpHomInstance x.1).length) +
          ((encPair encCpHomInstance encCfg (x.1, (Hd, mc))).length + 1) ^ d_q)
        (fun x => ((encCpHomInstance x.1).length + (encCpHomInstance x.1).length) +
          ((encPair encCpHomInstance encCfg (x.1, (Hd, mc))).length + 1) ^ d_q) :=
      (hq_deg.inO.comp (hx_id.prod hconst)).of_enc_eq fun _ => rfl
    exact hsub_O.comp hq_on
  let gs := pairs.map gOf; let ts := pairs.map tOf
  have hlen_gt : gs.length = ts.length := by simp [gs, ts]
  obtain ⟨C_xor, hdec_O⟩ := computableInO_xorList gs ts hlen_gt fun i hi => by
    have hi' : i < pairs.length := by simpa [gs] using hi
    simpa [gs, ts, List.getElem_map] using hO_mc (pairs[i])
  set VQ := Qd.distinctVertices.length; set VH := Hd.distinctVertices.length
  have hVQ_R : (0 : ℝ) < (VQ : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (Nat.two_pow_pos d) (hV_lo d hd)
  have hVH_lo_R : (VQ : ℝ) ≤ (VH : ℝ) := by exact_mod_cast hH_lo d hd
  have hVH_hi_R : (VH : ℝ) ≤ (C_H : ℝ) * (VQ : ℝ) := by exact_mod_cast hH_hi d hd
  have hdenom_pos : (0 : ℝ) < max 1 (Real.log (VQ : ℝ)) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hexp_le : ε' * ((VH : ℝ) / max 1 (Real.log (VH : ℝ))) ≤
      ε * ((VQ : ℝ) / max 1 (Real.log (VQ : ℝ))) := by
    have hdiv := div_le_div₀ (by positivity) hVH_hi_R hdenom_pos
      (max_le_max_left 1 (Real.log_le_log hVQ_R hVH_lo_R))
    calc ε' * ((VH : ℝ) / max 1 (Real.log (VH : ℝ)))
        ≤ ε' * (((C_H : ℝ) * (VQ : ℝ)) / max 1 (Real.log (VQ : ℝ))) :=
          mul_le_mul_of_nonneg_left hdiv hε'_pos.le
      _ = ε * ((VQ : ℝ) / max 1 (Real.log (VQ : ℝ))) := by
        dsimp only [ε']; field_simp [ne_of_gt hCH_pos]
  let L_max : ℕ := (pairs.map fun mc => (encCfg (Hd, mc)).length).foldl max 0 + 4
  have hL_ge : ∀ mc ∈ pairs, (encCfg (Hd, mc)).length + 4 ≤ L_max := fun mc hmc => by
    have hfold : ∀ (l : List ℕ) (init a : ℕ), a ∈ l → a ≤ l.foldl max init := fun l => by
      induction l with
      | nil => intro _ _ h; cases h
      | cons b bs ih =>
        intro init a ha; simp only [List.foldl_cons]
        rcases List.mem_cons.mp ha with rfl | hbs
        · have hge : ∀ (xs : List ℕ) (v : ℕ), v ≤ xs.foldl max v := fun xs => by
            induction xs with
            | nil => intro _; exact le_rfl
            | cons y ys ihy =>
              intro v; simp only [List.foldl_cons]; exact le_trans (le_max_left v y) (ihy (max v y))
          exact le_trans (le_max_right init a) (hge bs (max init a))
        · exact ih (max init b) a hbs
    exact Nat.add_le_add_right
      (hfold (pairs.map fun mc => (encCfg (Hd, mc)).length) 0 _ (List.mem_map.mpr ⟨mc, hmc, rfl⟩)) 4
  let α_H : ℝ := ε' * ((VH : ℝ) / max 1 (Real.log (VH : ℝ)))
  have hα_nonneg : 0 ≤ α_H := by
    have : (0 : ℝ) < max 1 (Real.log (VH : ℝ)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  let C_2 : ℕ := ⌈(2 : ℝ) ^ α_H⌉₊ + 1
  have hC2_ge : (2 : ℝ) ^ α_H ≤ (C_2 : ℝ) := by
    have h1 := Nat.le_ceil ((2 : ℝ) ^ α_H); push_cast [C_2]; linarith
  let c_each : ℕ := 2 + L_max ^ d_q + c_sub * (f_sub (graphSize Hd) * C_2 + 1)
  let c_dec : ℕ := 1 + pairs.length * c_each + C_xor
  refine ⟨fun x => (gs.map (· x)).foldl xor false,
      fun x => (encCpHomInstanceOn 𝒬 x).length + (ts.map (· x)).sum + C_xor,
      c_dec, hdec_O, ?_, ?_⟩
  · intro x hpat
    rw [foldl_xor_eq_true_iff_odd_countP]
    have hmap : gs.map (· x) = pairs.map fun mc => dec_sub (mkQuery mc x) := by simp [gs, gOf]
    rw [hmap, List.countP_map]
    have hcp : (pairs.countP (id ∘ fun mc => dec_sub (mkQuery mc x))) =
        ∑ m : Fin M, ∑ cMask : Fin K,
          if Odd (subgraphCount Hd.induced
              ((inducedEdgeColHost (concreteFiberProduct x.1
                (filterByMask (nonFirstPairs x.1.pattern) m.1))).subgraphMask cMask.1).induced)
          then 1 else 0 := by
      dsimp only [pairs]; rw [countP_flatMap_range]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [countP_map_range]; refine Finset.sum_congr rfl fun cMask _ => ?_
      dsimp only [Function.comp_apply, id_eq]
      have hiff : dec_sub (mkQuery (m.1, cMask.1) x) = true ↔
          Odd (subgraphCount Hd.induced
            ((inducedEdgeColHost (concreteFiberProduct x.1
              (filterByMask (nonFirstPairs x.1.pattern) m.1))).subgraphMask cMask.1).induced) := by
        rw [← hsub_iff (mkQuery (m.1, cMask.1) x)]; rfl
      by_cases ho : Odd (subgraphCount Hd.induced
          ((inducedEdgeColHost (concreteFiberProduct x.1
            (filterByMask (nonFirstPairs x.1.pattern) m.1))).subgraphMask cMask.1).induced)
      · simp [ho, hiff.mpr ho]
      · have hf : dec_sub (mkQuery (m.1, cMask.1) x) ≠ true := fun ht => ho (hiff.mp ht)
        simp [ho, hf]
    rw [hcp, odd_sum_ite_odd_iff]
    have hNoIso_x : NoIsolated x.1.pattern.induced := by rw [hpat]; exact hNoIso d hd
    have hodd_x : Odd (fractureCoeff x.1.pattern.induced Hd.induced
        (Fracture.top x.1.pattern.induced)) := by rw [hpat]; exact hodd d hd
    have hinv := odd_colHomCount_iff_sum_inducedEdgeCol x.2.2 hNoIso_x hodd_x
    have hM_eq : 2 ^ (nonFirstPairs x.1.pattern).length = M := by rw [hpat]
    have hK_eq : 2 ^ (canonicalEdges x.1.pattern).length = K := by rw [hpat]
    change Odd (colHomCount (QColouredGraph.id x.1.pattern.induced) (x.1.toQColoured x.2.2)) ↔ _
    rw [hinv]
    have hrew : ∀ (M' K' : ℕ) (hM' : M' = M) (hK' : K' = K) (F : ℕ → ℕ → ℕ),
        (∑ m : Fin M', ∑ c : Fin K', F m.1 c.1) = ∑ m : Fin M, ∑ c : Fin K, F m.1 c.1 := by
      rintro _ _ rfl rfl _; rfl
    exact Iff.of_eq (congrArg Odd (hrew _ _ hM_eq hK_eq fun m c =>
      subgraphCount Hd.induced ((inducedEdgeColHost (concreteFiberProduct x.1
        (filterByMask (nonFirstPairs x.1.pattern) m))).subgraphMask c).induced))
  · intro x _
    have hL1 : (1 : ℝ) ≤ ((encCpHomInstance x.1).length : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) (encCpHomInstance x.1).length]
    have hpow_le : (((encCpHomInstance x.1).length : ℝ) + 1) ^ d_q ≤
        (((encCpHomInstance x.1).length : ℝ) + 1) ^ (max 1 d_q) :=
      pow_le_pow_right₀ hL1 (le_max_right 1 d_q)
    have hlin_le : ((encCpHomInstance x.1).length : ℝ) + 1 ≤
        (((encCpHomInstance x.1).length : ℝ) + 1) ^ (max 1 d_q) := by
      simpa using pow_le_pow_right₀ hL1 (le_max_left 1 d_q)
    have hterm_le : ∀ mc ∈ pairs,
        (tOf mc x : ℝ) ≤
          ((2 + L_max ^ d_q : ℕ) : ℝ) * (((encCpHomInstance x.1).length : ℝ) + 1) ^ (max 1 d_q) +
          ((c_sub * (f_sub (graphSize Hd) * C_2) : ℕ) : ℝ) *
            ((graphSize x.1.host + 2 : ℕ) : ℝ) ^
              (ε * ((VQ : ℝ) / max 1 (Real.log (VQ : ℝ)))) +
          (c_sub : ℝ) := fun mc hmc => by
      have hpair : (encPair encCpHomInstance encCfg (x.1, (Hd, mc))).length + 1 ≤
          L_max * ((encCpHomInstance x.1).length + 1) := by
        rw [length_encPair (x.1, (Hd, mc)) (enc₁ := encCpHomInstance) (enc₂ := encCfg)]
        exact pair_len_mul_le (hL_ge mc hmc)
      have hpair_pow :
          (((encPair encCpHomInstance encCfg (x.1, (Hd, mc))).length : ℝ) + 1) ^ d_q ≤
            ((L_max ^ d_q : ℕ) : ℝ) * (((encCpHomInstance x.1).length : ℝ) + 1) ^ (max 1 d_q) := by
        have h1 : (((encPair encCpHomInstance encCfg (x.1, (Hd, mc))).length : ℝ) + 1) ^ d_q ≤
            ((L_max : ℝ) * (((encCpHomInstance x.1).length : ℝ) + 1)) ^ d_q :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast hpair) d_q
        rw [mul_pow] at h1; push_cast
        exact h1.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
      have hgs : graphSize (mkQuery mc x).1.host + 2 ≤ 2 * (graphSize x.1.host + 2) := by
        have h1 := graphSize_inducedEdgeColHost_subgraphMask_le
          (concreteFiberProduct x.1 (filterByMask (nonFirstPairs x.1.pattern) mc.1)) mc.2
        have h2 := graphSize_concreteFiberProduct_le x.1
          (filterByMask (nonFirstPairs x.1.pattern) mc.1)
        have heq_h : (mkQuery mc x).1.host =
            (inducedEdgeColHost (concreteFiberProduct x.1
              (filterByMask (nonFirstPairs x.1.pattern) mc.1))).subgraphMask mc.2 := rfl
        rw [heq_h]; omega
      have hsub_le : (t_sub (mkQuery mc x) : ℝ) ≤
          ((c_sub * (f_sub (graphSize Hd) * C_2) : ℕ) : ℝ) *
            ((graphSize x.1.host + 2 : ℕ) : ℝ) ^
              (ε * ((VQ : ℝ) / max 1 (Real.log (VQ : ℝ)))) + (c_sub : ℝ) := by
        have ht := ht_sub (mkQuery mc x)
        change (t_sub (mkQuery mc x) : ℝ) ≤ (c_sub : ℝ) * ((f_sub (graphSize Hd) : ℝ) *
            ((graphSize (mkQuery mc x).1.host + 2 : ℕ) : ℝ) ^ α_H) + (c_sub : ℝ) at ht
        have hr1 : ((graphSize (mkQuery mc x).1.host + 2 : ℕ) : ℝ) ^ α_H ≤
            (2 : ℝ) ^ α_H * ((graphSize x.1.host + 2 : ℕ) : ℝ) ^ α_H := by
          have hgsR : ((graphSize (mkQuery mc x).1.host + 2 : ℕ) : ℝ) ≤
              2 * ((graphSize x.1.host + 2 : ℕ) : ℝ) := by exact_mod_cast hgs
          calc ((graphSize (mkQuery mc x).1.host + 2 : ℕ) : ℝ) ^ α_H
              ≤ (2 * ((graphSize x.1.host + 2 : ℕ) : ℝ)) ^ α_H :=
                Real.rpow_le_rpow (by positivity) hgsR hα_nonneg
            _ = (2 : ℝ) ^ α_H * ((graphSize x.1.host + 2 : ℕ) : ℝ) ^ α_H :=
                Real.mul_rpow (by norm_num) (by positivity)
        have hr2 : ((graphSize x.1.host + 2 : ℕ) : ℝ) ^ α_H ≤
            ((graphSize x.1.host + 2 : ℕ) : ℝ) ^ (ε * ((VQ : ℝ) / max 1 (Real.log (VQ : ℝ)))) :=
          Real.rpow_le_rpow_of_exponent_le (by
            have h2R : (2 : ℝ) ≤ ((graphSize x.1.host + 2 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 2 ≤ graphSize x.1.host + 2)
            linarith) hexp_le
        have hr3 := hr1.trans (mul_le_mul hC2_ge hr2 (by positivity) (by positivity))
        have hmul := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hr3 (Nat.cast_nonneg (f_sub (graphSize Hd))))
          (Nat.cast_nonneg c_sub)
        rw [Nat.cast_mul, Nat.cast_mul]; linarith
      dsimp only [tOf]; push_cast
      have h2x : ((encCpHomInstance x.1).length : ℝ) + ((encCpHomInstance x.1).length : ℝ) ≤
          2 * (((encCpHomInstance x.1).length : ℝ) + 1) ^ (max 1 d_q) := by linarith
      push_cast at hpair_pow hsub_le; linarith
    have hsum_le :
        (((ts.map (· x)).sum : ℕ) : ℝ) ≤ (pairs.length : ℝ) * (
            ((2 + L_max ^ d_q : ℕ) : ℝ) * (((encCpHomInstance x.1).length : ℝ) + 1) ^ (max 1 d_q) +
            ((c_sub * (f_sub (graphSize Hd) * C_2) : ℕ) : ℝ) *
              ((graphSize x.1.host + 2 : ℕ) : ℝ) ^
                (ε * ((VQ : ℝ) / max 1 (Real.log (VQ : ℝ)))) + (c_sub : ℝ)) := by
      have hmap_ts : (ts.map (· x)).sum = (pairs.map fun mc => tOf mc x).sum := by simp [ts]; rfl
      have hgen : ∀ (l : List (ℕ × ℕ)) (B : ℝ), (∀ mc ∈ l, (tOf mc x : ℝ) ≤ B) →
          (((l.map fun mc => tOf mc x).sum : ℕ) : ℝ) ≤ (l.length : ℝ) * B := fun l B hB => by
        induction l with
        | nil => simp
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith [hB a (List.mem_cons_self ..),
            ih fun mc hmc => hB mc (List.mem_cons_of_mem _ hmc)]
      rw [hmap_ts]; exact hgen pairs _ hterm_le
    have henc_eq : (encCpHomInstanceOn 𝒬 x).length = (encCpHomInstance x.1).length := rfl
    have hcoeff1 : (1 : ℝ) + (pairs.length : ℝ) * ((2 + L_max ^ d_q : ℕ) : ℝ) ≤ (c_dec : ℝ) := by
      exact_mod_cast le_trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right (2 + L_max ^ d_q) _)) 1)
        (Nat.le_add_right _ C_xor)
    have hcoeff2 : (pairs.length : ℝ) * ((c_sub * (f_sub (graphSize Hd) * C_2) : ℕ) : ℝ) ≤
        (c_dec : ℝ) := by
      have hle : c_sub * (f_sub (graphSize Hd) * C_2) ≤ c_each :=
        le_trans (Nat.mul_le_mul_left c_sub (Nat.le_add_right _ 1)) (Nat.le_add_left _ _)
      exact_mod_cast le_trans (Nat.mul_le_mul_left _ hle)
        (le_trans (Nat.le_add_left _ 1) (Nat.le_add_right _ C_xor))
    have hcoeff3 : (pairs.length : ℝ) * (c_sub : ℝ) + (C_xor : ℝ) ≤ (c_dec : ℝ) := by
      have hle : c_sub ≤ c_each := le_trans
        (by simpa using Nat.mul_le_mul_left c_sub (Nat.le_add_left 1 (f_sub (graphSize Hd) * C_2)))
        (Nat.le_add_left _ _)
      exact_mod_cast Nat.add_le_add_right
        (le_trans (Nat.mul_le_mul_left _ hle) (Nat.le_add_left _ 1)) C_xor
    have hE_nonneg : (0 : ℝ) ≤ (((encCpHomInstance x.1).length : ℝ) + 1) ^ (max 1 d_q) := by
      positivity
    have hG_nonneg : (0 : ℝ) ≤ ((graphSize x.1.host + 2 : ℕ) : ℝ) ^
        (ε * ((VQ : ℝ) / max 1 (Real.log (VQ : ℝ)))) := by positivity
    dsimp only; rw [henc_eq, Nat.cast_add, Nat.cast_add, Nat.cast_one, mul_one]
    nlinarith [mul_le_mul_of_nonneg_right hcoeff1 hE_nonneg,
      mul_le_mul_of_nonneg_right hcoeff2 hG_nonneg]
end FineGrainedTransfer
end Papers.arxiv_2301_01696
