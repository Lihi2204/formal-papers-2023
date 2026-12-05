module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Friggstad, Ramin Mousavi, "An
   $O(\log k)$-Approximation for Directed Steiner Tree in Planar Graphs", arXiv:2302.04747,
   https://arxiv.org/abs/2302.04747. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04747.ComputableBase
public import Papers.arxiv_2302_04747.Subinstances

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Multi-Source Shortest-Path Bellman–Ford

This module implements and certifies under `Turing.MultiTapeTM.ComputableInPolyTime` the
multi-source lexicographic `(cost, hops)` Bellman–Ford subroutine (`multiBFS`) used throughout
the polynomial-time formalization of Friggstad and Mousavi (`arXiv:2302.04747`). It computes
exact shortest-dipath distances `distFromSet` and minimum-hop parent pointers defining pairwise
vertex-disjoint shortest-path arborescences covering all reachable vertices.

## Main definitions

* `Papers.arxiv_2302_04747.BfsEntry`, `Papers.arxiv_2302_04747.encBfsEntry`: table entry
  `some (dist, (hops, parentEdgePos))`.
* `Papers.arxiv_2302_04747.multiBFS`: polynomial-time multi-source shortest-path Bellman–Ford.

## Main results

* `Papers.arxiv_2302_04747.computableInPolyTime_multiBFS`: multi-tape Turing machine
  polynomial-time certificate for `multiBFS`.
* `Papers.arxiv_2302_04747.multiBFS_spec`: exact agreement of `multiBFS` with `distFromSet`,
  minimum hop counts, and acyclic parent pointers.
-/

public section

namespace Papers.arxiv_2302_04747

open Cslib.Complexity Cslib.Complexity.Graph Turing.MultiTapeTM
open scoped Cslib.Complexity List

/-! ### Multi-Source Shortest-Path (Cost, Hops) Bellman–Ford -/

/-- Entry of the multi-source shortest-path table: `some (dist, (hops, parentEdgePos))` where
`parentEdgePos = edges.length` for roots and `< edges.length` for non-root reachable vertices. -/
abbrev BfsEntry := Option (ℕ × (ℕ × ℕ))

/-- Framed binary encoding of `BfsEntry`. -/
abbrev encBfsEntry : BfsEntry ↪ List Bool :=
  encOption (encPair encNat (encPair encNat encNat))

/-- Encoding length bound for `BfsEntry`. -/
theorem length_encBfsEntry_some (d h p : ℕ) :
    (encBfsEntry (some (d, (h, p)))).length =
      2 * (encNat d).length + 2 * (encNat h).length + (encNat p).length + 3 := by
  simp only [encBfsEntry, encOption_some, List.length_cons, length_encPair]
  omega

/-- Compare two `BfsEntry` values lexicographically by `(dist, hops)`. -/
@[expose] def betterBfs (a b : BfsEntry) : BfsEntry :=
  a.elim b fun pa =>
    b.elim (some pa) fun pb =>
      if decide (pa.1 < pb.1) || (decide (pa.1 = pb.1) && decide (pa.2.1 ≤ pb.2.1)) then
        some pa
      else some pb

/-- `betterBfs` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_betterBfs :
    ComputableInPolyTime (fun p : BfsEntry × BfsEntry => betterBfs p.1 p.2)
      (encPair encBfsEntry encBfsEntry) encBfsEntry := by
  unfold betterBfs
  let encIn := encPair encBfsEntry encBfsEntry
  let encVal := encPair encNat (encPair encNat encNat)
  have ha := ComputableInPolyTime.fst encBfsEntry encBfsEntry
  have hb := ComputableInPolyTime.snd encBfsEntry encBfsEntry
  have hinner : ComputableInPolyTime
      (fun q : (BfsEntry × BfsEntry) × (ℕ × (ℕ × ℕ)) =>
        q.1.2.elim (some q.2) fun pb =>
          if decide (q.2.1 < pb.1) || (decide (q.2.1 = pb.1) && decide (q.2.2.1 ≤ pb.2.1)) then
            some q.2
          else some pb)
      (encPair encIn encVal) encBfsEntry := by
    have hq1 := ComputableInPolyTime.fst encIn encVal
    have hq2 := ComputableInPolyTime.snd encIn encVal
    have hsome_a := (ComputableInPolyTime.optionSome encVal).comp hq2
    have hbody2 : ComputableInPolyTime
        (fun r : ((BfsEntry × BfsEntry) × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ)) =>
          if decide (r.1.2.1 < r.2.1) ||
              (decide (r.1.2.1 = r.2.1) && decide (r.1.2.2.1 ≤ r.2.2.1)) then
            some r.1.2
          else some r.2)
        (encPair (encPair encIn encVal) encVal) encBfsEntry := by
      have hr1 := ComputableInPolyTime.fst (encPair encIn encVal) encVal
      have hr2 := ComputableInPolyTime.snd (encPair encIn encVal) encVal
      have hpa := hr1.snd'
      have hlt := ComputableInPolyTime.binary_lt.comp (hpa.fst'.prod hr2.fst')
      have heq : ComputableInPolyTime
          (fun r : ((BfsEntry × BfsEntry) × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ)) =>
            decide (r.1.2.1 = r.2.1))
          (encPair (encPair encIn encVal) encVal) encBool := by
        have hle1 := ComputableInPolyTime.binary_le.comp (hpa.fst'.prod hr2.fst')
        have hle2 := ComputableInPolyTime.binary_le.comp (hr2.fst'.prod hpa.fst')
        exact (hle1.ite hle2 (ComputableInPolyTime.const false)).of_enc_eq fun r => by
          by_cases h : r.1.2.1 = r.2.1
          · simp [h]
          · by_cases h1 : r.1.2.1 ≤ r.2.1
            · have h2 : ¬ (r.2.1 ≤ r.1.2.1) := fun h2 => h (le_antisymm h1 h2)
              simp [h, h1, h2]
            · simp [h, h1]
      have hle := ComputableInPolyTime.binary_le.comp (hpa.snd'.fst'.prod hr2.snd'.fst')
      have hand : ComputableInPolyTime
          (fun r : ((BfsEntry × BfsEntry) × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ)) =>
            decide (r.1.2.1 = r.2.1) && decide (r.1.2.2.1 ≤ r.2.2.1))
          (encPair (encPair encIn encVal) encVal) encBool :=
        (heq.ite hle (ComputableInPolyTime.const false)).of_enc_eq fun r => by
          cases decide (r.1.2.1 = r.2.1) <;> simp
      have hor : ComputableInPolyTime
          (fun r : ((BfsEntry × BfsEntry) × (ℕ × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ)) =>
            decide (r.1.2.1 < r.2.1) ||
              (decide (r.1.2.1 = r.2.1) && decide (r.1.2.2.1 ≤ r.2.2.1)))
          (encPair (encPair encIn encVal) encVal) encBool :=
        (hlt.ite (ComputableInPolyTime.const true) hand).of_enc_eq fun r => by
          by_cases h : r.1.2.1 < r.2.1 <;> simp [h]
      exact hor.ite ((ComputableInPolyTime.optionSome encVal).comp hpa)
        ((ComputableInPolyTime.optionSome encVal).comp hr2)
    exact ComputableInPolyTime.optionElimWithInput (hb.comp hq1) hsome_a hbody2
  exact ComputableInPolyTime.optionElimWithInput ha hb hinner

/-- `betterBfs a b` always returns either `a` or `b`. -/
theorem betterBfs_eq_left_or_right (a b : BfsEntry) :
    betterBfs a b = a ∨ betterBfs a b = b := by
  cases a with
  | none => exact Or.inr rfl
  | some pa =>
    cases b with
    | none => exact Or.inl rfl
    | some pb =>
      dsimp only [betterBfs, Option.elim_some]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl

/-- Initial multi-source BFS table: roots get `(0, (0, m))`, all other vertices `none`. -/
@[expose] def bfsInit (verts : List ℕ) (m : ℕ) (roots : List ℕ) : List BfsEntry :=
  verts.map fun v => if memNat v roots then some (0, (0, m)) else none

/-- `bfsInit` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_bfsInit :
    ComputableInPolyTime (fun p : (List ℕ × ℕ) × List ℕ => bfsInit p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) encNat) (encList encNat)) (encList encBfsEntry) := by
  unfold bfsInit
  polytime

/-- Single-edge relaxation step for vertex `v` in `multiBFS`. -/
@[expose] def bfsRelaxEdge (verts : List ℕ) (tbl : List BfsEntry) (v : ℕ)
    (cur : BfsEntry) (ei : WorkEdge × ℕ) : BfsEntry :=
  if ei.1.1.2 == v then
    (tbl.getD (verts.idxOf ei.1.1.1) none).elim cur fun pu =>
      betterBfs cur (some (pu.1 + ei.1.2.1, (pu.2.1 + 1, ei.2)))
  else cur

/-- `bfsRelaxEdge` is computable in polynomial time (with edge index `ei.2` in unary). -/
@[fun_prop]
theorem computableInPolyTime_bfsRelaxEdge :
    ComputableInPolyTime
      (fun p : (((List ℕ × List BfsEntry) × ℕ) × BfsEntry) × (WorkEdge × ℕ) =>
        bfsRelaxEdge p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encList encNat) (encList encBfsEntry)) encNat)
        encBfsEntry) (encPair encWorkEdge encUnary))
      encBfsEntry := by
  unfold bfsRelaxEdge
  let encP := encPair (encPair (encPair (encList encNat) (encList encBfsEntry)) encNat) encBfsEntry
  let encIn := encPair encP (encPair encWorkEdge encUnary)
  have hpar := ComputableInPolyTime.fst encP (encPair encWorkEdge encUnary)
  have hei := ComputableInPolyTime.snd encP (encPair encWorkEdge encUnary)
  have hcur := hpar.snd'
  have hv := hpar.fst'.snd'
  have htbl := hpar.fst'.fst'.snd'
  have hverts := hpar.fst'.fst'.fst'
  have he := hei.fst'
  have hidx_bin := ComputableInPolyTime.unary_to_binary.comp hei.snd'
  have hcond : ComputableInPolyTime
      (fun p : (((List ℕ × List BfsEntry) × ℕ) × BfsEntry) × (WorkEdge × ℕ) =>
        p.2.1.1.2 == p.1.1.2)
      encIn encBool := by
    have hle1 := ComputableInPolyTime.binary_le.comp (he.fst'.snd'.prod hv)
    have hle2 := ComputableInPolyTime.binary_le.comp (hv.prod he.fst'.snd')
    exact (hle1.ite hle2 (ComputableInPolyTime.const false)).of_enc_eq fun p => by
      by_cases h : p.2.1.1.2 = p.1.1.2
      · simp [h]
      · by_cases h1 : p.2.1.1.2 ≤ p.1.1.2
        · have h2 : ¬ (p.1.1.2 ≤ p.2.1.1.2) := fun h2 => h (le_antisymm h1 h2)
          simp [h, h1, h2]
        · simp [h, h1]
  have hlookup : ComputableInPolyTime
      (fun p : (((List ℕ × List BfsEntry) × ℕ) × BfsEntry) × (WorkEdge × ℕ) =>
        p.1.1.1.2.getD (p.1.1.1.1.idxOf p.2.1.1.1) none)
      encIn encBfsEntry := by
    have hidxOf : ComputableInPolyTime
        (fun p : (((List ℕ × List BfsEntry) × ℕ) × BfsEntry) × (WorkEdge × ℕ) =>
          p.1.1.1.1.idxOf p.2.1.1.1) encIn encUnary :=
      ComputableInPolyTime.idxOfWithInput hverts he.fst'.fst'
    exact ComputableInPolyTime.listGetDWithInput htbl hidxOf none
  have hbody : ComputableInPolyTime
      (fun q : ((((List ℕ × List BfsEntry) × ℕ) × BfsEntry) × (WorkEdge × ℕ)) ×
          (ℕ × (ℕ × ℕ)) =>
        betterBfs q.1.1.2 (some (q.2.1 + q.1.2.1.2.1, (q.2.2.1 + 1, q.1.2.2))))
      (encPair encIn (encPair encNat (encPair encNat encNat))) encBfsEntry := by
    have hq1 := ComputableInPolyTime.fst encIn (encPair encNat (encPair encNat encNat))
    have hq2 := ComputableInPolyTime.snd encIn (encPair encNat (encPair encNat encNat))
    have hsum1 := ComputableInPolyTime.binary_add.comp (hq2.fst'.prod (he.comp hq1).snd'.fst')
    have hsum2 := ComputableInPolyTime.binary_add.comp
      (hq2.snd'.fst'.prod (ComputableInPolyTime.const 1))
    have hidx2 := hidx_bin.comp hq1
    have hcand := (ComputableInPolyTime.optionSome (encPair encNat (encPair encNat encNat))).comp
      (hsum1.prod (hsum2.prod hidx2))
    exact computableInPolyTime_betterBfs.comp ((hcur.comp hq1).prod hcand)
  exact hcond.ite (ComputableInPolyTime.optionElimWithInput hlookup hcur hbody) hcur

/-- Relax all edges into vertex `v`, starting from `cur`. -/
@[expose] def bfsRelaxVertex (verts : List ℕ) (edges : List WorkEdge) (tbl : List BfsEntry)
    (v : ℕ) (cur : BfsEntry) : BfsEntry :=
  edges.zipIdx.foldl (bfsRelaxEdge verts tbl v) cur

/-- Bound on the encoded length of any entry produced by `bfsRelaxEdge`. -/
private theorem length_encBfsEntry_relaxEdge_le (verts : List ℕ) (edges : List WorkEdge)
    (tbl : List BfsEntry) (v : ℕ) (cur : BfsEntry) (ei : WorkEdge × ℕ)
    (hei : ei ∈ edges.zipIdx) :
    (encBfsEntry (bfsRelaxEdge verts tbl v cur ei)).length ≤
      max (encBfsEntry cur).length
        (5 * (encList encBfsEntry tbl).length + 5 * (encList encWorkEdge edges).length + 20) := by
  dsimp only [bfsRelaxEdge]
  split_ifs
  · cases hlu : tbl.getD (verts.idxOf ei.1.1.1) none with
    | none => exact le_max_left _ _
    | some pu =>
      rcases pu with ⟨d', h', p'⟩
      dsimp only [Option.elim_some]
      rcases betterBfs_eq_left_or_right cur
          (some (d' + ei.1.2.1, (h' + 1, ei.2))) with h | h
      · rw [h]; exact le_max_left _ _
      · rw [h]
        refine le_trans ?_ (le_max_right _ _)
        rw [length_encBfsEntry_some]
        have hpu_mem : some (d', (h', p')) ∈ tbl := by
          by_cases hlt : verts.idxOf ei.1.1.1 < tbl.length
          · rw [List.getD_eq_getElem _ _ hlt] at hlu
            exact hlu ▸ List.getElem_mem hlt
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at hlu
            cases hlu
        have hpu_len := length_enc_le_of_mem_encList encBfsEntry hpu_mem
        rw [length_encBfsEntry_some] at hpu_len
        have he_mem : ei.1 ∈ edges := by
          have := List.mem_zipIdx hei
          exact this.2.2 ▸ List.getElem_mem (by omega)
        have he_len := length_enc_le_of_mem_encList encWorkEdge he_mem
        have hc_len : (encNat ei.1.2.1).length ≤ (encList encWorkEdge edges).length :=
          (length_encWorkEdge_ge ei.1).2.2.1.trans he_len
        have hi_lt : ei.2 < edges.length := by
          have := List.mem_zipIdx hei
          omega
        have hi_len : (encNat ei.2).length ≤ (encList encWorkEdge edges).length := by
          refine (length_encNat_le_self ei.2).trans (le_trans hi_lt.le ?_)
          exact length_le_length_encList encWorkEdge edges
        have h1 : (encNat (d' + ei.1.2.1)).length ≤
            (encNat d').length + (encNat ei.1.2.1).length + 1 := by
          simp only [length_encNat_eq_size]; exact Nat.size_add_le _ _
        have h2 : (encNat (h' + 1)).length ≤ (encNat h').length + 2 := by
          simp only [length_encNat_eq_size]
          have := Nat.size_add_le h' 1
          have : (1 : ℕ).size = 1 := by decide
          omega
        omega
  · exact le_max_left _ _

/-- `bfsRelaxVertex` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_bfsRelaxVertex :
    ComputableInPolyTime
      (fun p : ((List ℕ × List WorkEdge) × (List BfsEntry × ℕ)) × BfsEntry =>
        bfsRelaxVertex p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encPair (encList encNat) (encList encWorkEdge))
        (encPair (encList encBfsEntry) encNat)) encBfsEntry)
      encBfsEntry := by
  unfold bfsRelaxVertex
  let encIn := encPair (encPair (encPair (encList encNat) (encList encWorkEdge))
    (encPair (encList encBfsEntry) encNat)) encBfsEntry
  have hpar : ComputableInPolyTime
      (fun p : ((List ℕ × List WorkEdge) × (List BfsEntry × ℕ)) × BfsEntry =>
        ((p.1.1.1, p.1.2.1), p.1.2.2))
      encIn (encPair (encPair (encList encNat) (encList encBfsEntry)) encNat) := by
    polytime
  have hlist : ComputableInPolyTime
      (fun p : ((List ℕ × List WorkEdge) × (List BfsEntry × ℕ)) × BfsEntry => p.1.1.2.zipIdx)
      encIn (encList (encPair encWorkEdge encUnary)) :=
    (ComputableInPolyTime.zipIdx encWorkEdge).comp
      (ComputableInPolyTime.fst _ _ |>.fst'.snd')
  have hinit : ComputableInPolyTime
      (fun p : ((List ℕ × List WorkEdge) × (List BfsEntry × ℕ)) × BfsEntry => p.2)
      encIn encBfsEntry :=
    ComputableInPolyTime.snd _ _
  refine ComputableInPolyTime.foldlWith
    (step := fun par cur ei => bfsRelaxEdge par.1.1 par.1.2 par.2 cur ei)
    hpar hlist hinit computableInPolyTime_bfsRelaxEdge
    (B := fun p => 10 * (encIn p).length + 20)
    (PolyBounded.of_forall_le 20 1 fun p => by simp only [pow_one]; omega)
    (fun p i _ => ?_)
  have hgen : ∀ (l : List (WorkEdge × ℕ)), (∀ ei ∈ l, ei ∈ p.1.1.2.zipIdx) →
      (encBfsEntry (l.foldl (bfsRelaxEdge p.1.1.1 p.1.2.1 p.1.2.2) p.2)).length ≤
        max (encBfsEntry p.2).length
          (5 * (encList encBfsEntry p.1.2.1).length +
            5 * (encList encWorkEdge p.1.1.2).length + 20) := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro _; exact le_max_left _ _
    | append_singleton xs x ih =>
      intro hmem
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hx := length_encBfsEntry_relaxEdge_le p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2
        (xs.foldl (bfsRelaxEdge p.1.1.1 p.1.2.1 p.1.2.2) p.2) x (hmem x (by simp))
      have hxs := ih fun y hy => hmem y (List.mem_append_left _ hy)
      omega
  have hbound := hgen (p.1.1.2.zipIdx.take i) fun ei hei => List.mem_of_mem_take hei
  have hlen_p : (encBfsEntry p.2).length ≤ (encIn p).length ∧
      (encList encBfsEntry p.1.2.1).length ≤ (encIn p).length ∧
      (encList encWorkEdge p.1.1.2).length ≤ (encIn p).length := by
    simp only [encIn, length_encPair]
    omega
  change (encBfsEntry ((p.1.1.2.zipIdx.take i).foldl
    (bfsRelaxEdge p.1.1.1 p.1.2.1 p.1.2.2) p.2)).length ≤ 10 * (encIn p).length + 20
  omega

/-- One full Bellman–Ford relaxation round over all vertices in `verts`. -/
@[expose] def bfsStep (verts : List ℕ) (edges : List WorkEdge) (tbl : List BfsEntry) :
    List BfsEntry :=
  (List.range verts.length).map fun i =>
    bfsRelaxVertex verts edges tbl (verts.getD i 0) (tbl.getD i none)

/-- `bfsStep` preserves table length `verts.length`. -/
@[simp] theorem length_bfsStep (verts : List ℕ) (edges : List WorkEdge) (tbl : List BfsEntry) :
    (bfsStep verts edges tbl).length = verts.length := by
  simp [bfsStep]

/-- `bfsStep` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_bfsStep :
    ComputableInPolyTime
      (fun p : (List ℕ × List WorkEdge) × List BfsEntry => bfsStep p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) (encList encWorkEdge)) (encList encBfsEntry))
      (encList encBfsEntry) := by
  unfold bfsStep
  let encIn := encPair (encPair (encList encNat) (encList encWorkEdge)) (encList encBfsEntry)
  have hlist : ComputableInPolyTime
      (fun p : (List ℕ × List WorkEdge) × List BfsEntry => List.range p.1.1.length)
      encIn (encList encUnary) := by
    polytime
  have hbody : ComputableInPolyTime
      (fun q : ((List ℕ × List WorkEdge) × List BfsEntry) × ℕ =>
        bfsRelaxVertex q.1.1.1 q.1.1.2 q.1.2 (q.1.1.1.getD q.2 0) (q.1.2.getD q.2 none))
      (encPair encIn encUnary) encBfsEntry := by
    have hq1 := ComputableInPolyTime.fst encIn encUnary
    have hq2 := ComputableInPolyTime.snd encIn encUnary
    have hverts := hq1.fst'.fst'
    have hedges := hq1.fst'.snd'
    have htbl := hq1.snd'
    have hv := ComputableInPolyTime.listGetDWithInput hverts hq2 0
    have hcur := ComputableInPolyTime.listGetDWithInput htbl hq2 none
    exact computableInPolyTime_bfsRelaxVertex.comp
      (((hverts.prod hedges).prod (htbl.prod hv)).prod hcur)
  exact ComputableInPolyTime.mapWithInput hlist hbody

/-- Multi-source shortest-path Bellman–Ford over `verts.length` rounds. -/
@[expose] def multiBFS (verts : List ℕ) (edges : List WorkEdge) (roots : List ℕ) :
    List BfsEntry :=
  (bfsStep verts edges)^[verts.length] (bfsInit verts edges.length roots)

/-- Length of `multiBFS` equals `verts.length`. -/
@[simp] theorem length_multiBFS (verts : List ℕ) (edges : List WorkEdge) (roots : List ℕ) :
    (multiBFS verts edges roots).length = verts.length := by
  have hgen : ∀ k, ((bfsStep verts edges)^[k] (bfsInit verts edges.length roots)).length =
      verts.length := by
    intro k
    induction k with
    | zero => simp [bfsInit]
    | succ k _ => rw [Function.iterate_succ_apply']; exact length_bfsStep _ _ _
  exact hgen verts.length

/-- Numeric upper bound on entries produced at round `k` of `multiBFS`. -/
private theorem multiBFS_iter_bound (verts : List ℕ) (edges : List WorkEdge) (roots : List ℕ)
    (k : ℕ) :
    let L := (encList encWorkEdge edges).length
    ((bfsStep verts edges)^[k] (bfsInit verts edges.length roots)).length = verts.length ∧
    ∀ e ∈ (bfsStep verts edges)^[k] (bfsInit verts edges.length roots),
      ∀ d h p, e = some (d, (h, p)) → d ≤ k * 2 ^ L ∧ h ≤ k ∧ p ≤ edges.length := by
  let L := (encList encWorkEdge edges).length
  have hcost_lt : ∀ e ∈ edges, e.2.1 ≤ 2 ^ L := by
    intro e he
    have hel := length_enc_le_of_mem_encList encWorkEdge he
    have hc : e.2.1.size ≤ L := by
      rw [← length_encNat_eq_size]
      exact (length_encWorkEdge_ge e).2.2.1.trans hel
    exact (Nat.lt_size_self e.2.1).le.trans (Nat.pow_le_pow_right (by decide) hc)
  induction k with
  | zero =>
    refine ⟨by simp [bfsInit], fun entry hentry d h p heq => ?_⟩
    simp only [Function.iterate_zero, id_eq, bfsInit, List.mem_map] at hentry
    obtain ⟨v, -, hv⟩ := hentry
    split_ifs at hv
    · rw [heq] at hv; cases hv; exact ⟨by simp, le_rfl, le_rfl⟩
    · rw [heq] at hv; cases hv
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hlen, hbd⟩ := ih
    refine ⟨length_bfsStep _ _ _, fun entry hentry d h p heq => ?_⟩
    simp only [bfsStep, List.mem_map, List.mem_range] at hentry
    obtain ⟨i, hi, hrelax⟩ := hentry
    have hfold : ∀ (l : List (WorkEdge × ℕ)) (cur : BfsEntry),
        (∀ ei ∈ l, ei ∈ edges.zipIdx) →
        (∀ d' h' p', cur = some (d', (h', p')) →
          d' ≤ (k + 1) * 2 ^ L ∧ h' ≤ k + 1 ∧ p' ≤ edges.length) →
        ∀ d' h' p',
          l.foldl (bfsRelaxEdge verts ((bfsStep verts edges)^[k]
            (bfsInit verts edges.length roots)) (verts.getD i 0)) cur = some (d', (h', p')) →
          d' ≤ (k + 1) * 2 ^ L ∧ h' ≤ k + 1 ∧ p' ≤ edges.length := by
      intro l
      induction l with
      | nil => intro cur _ hcur d' h' p' heq'; exact hcur d' h' p' heq'
      | cons ei rest ihr =>
        intro cur hmem hcur d' h' p' heq'
        rw [List.foldl_cons] at heq'
        refine ihr _ (fun x hx => hmem x (List.mem_cons_of_mem ei hx)) ?_ d' h' p' heq'
        intro d'' h'' p'' heq''
        dsimp only [bfsRelaxEdge] at heq''
        split_ifs at heq''
        · cases hlu : ((bfsStep verts edges)^[k]
              (bfsInit verts edges.length roots)).getD (verts.idxOf ei.1.1.1) none with
          | none =>
            rw [hlu] at heq''
            exact hcur d'' h'' p'' heq''
          | some pu =>
            rw [hlu] at heq''
            dsimp only [Option.elim_some] at heq''
            rcases betterBfs_eq_left_or_right cur
                (some (pu.1 + ei.1.2.1, (pu.2.1 + 1, ei.2))) with h1 | h1
            · rw [h1] at heq''; exact hcur d'' h'' p'' heq''
            · rw [h1] at heq''; cases heq''
              have hpu_mem : some pu ∈ (bfsStep verts edges)^[k]
                  (bfsInit verts edges.length roots) := by
                by_cases hlt : verts.idxOf ei.1.1.1 <
                    ((bfsStep verts edges)^[k] (bfsInit verts edges.length roots)).length
                · rw [List.getD_eq_getElem _ _ hlt] at hlu
                  exact hlu ▸ List.getElem_mem hlt
                · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at hlu; cases hlu
              obtain ⟨hdu, hhu, -⟩ := hbd _ hpu_mem pu.1 pu.2.1 pu.2.2 rfl
              have hzi := List.mem_zipIdx (hmem ei List.mem_cons_self)
              have he_mem : ei.1 ∈ edges := hzi.2.2 ▸ List.getElem_mem (by omega)
              have hc := hcost_lt ei.1 he_mem
              dsimp only [L] at hc hdu ⊢
              exact ⟨by rw [Nat.succ_mul]; omega, by omega, by omega⟩
        · exact hcur d'' h'' p'' heq''
    refine hfold edges.zipIdx _ (fun _ h => h) ?_ d h p (hrelax.trans heq)
    intro d' h' p' hcur
    by_cases hlt : i < ((bfsStep verts edges)^[k] (bfsInit verts edges.length roots)).length
    · rw [List.getD_eq_getElem _ _ hlt] at hcur
      obtain ⟨hd, hh, hp⟩ := hbd _ (List.getElem_mem hlt) d' h' p' hcur
      exact ⟨hd.trans (Nat.mul_le_mul_right _ (Nat.le_succ k)), by omega, hp⟩
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at hcur; cases hcur

/-- `multiBFS` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_multiBFS :
    ComputableInPolyTime
      (fun p : (List ℕ × List WorkEdge) × List ℕ => multiBFS p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) (encList encWorkEdge)) (encList encNat))
      (encList encBfsEntry) := by
  unfold multiBFS
  let encIn := encPair (encPair (encList encNat) (encList encWorkEdge)) (encList encNat)
  have hpar : ComputableInPolyTime
      (fun p : (List ℕ × List WorkEdge) × List ℕ => p.1)
      encIn (encPair (encList encNat) (encList encWorkEdge)) :=
    ComputableInPolyTime.fst _ _
  have hcount : ComputableInPolyTime
      (fun p : (List ℕ × List WorkEdge) × List ℕ => p.1.1.length) encIn encUnary := by
    polytime
  have hinit : ComputableInPolyTime
      (fun p : (List ℕ × List WorkEdge) × List ℕ => bfsInit p.1.1 p.1.2.length p.2)
      encIn (encList encBfsEntry) := by
    have hlen_bin : ComputableInPolyTime
        (fun p : (List ℕ × List WorkEdge) × List ℕ => p.1.2.length) encIn encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by polytime)
    exact computableInPolyTime_bfsInit.comp
      ((hpar.fst'.prod hlen_bin).prod (ComputableInPolyTime.snd _ _))
  refine ComputableInPolyTime.iterateWith (step := fun par tbl => bfsStep par.1 par.2 tbl)
    hpar hcount hinit computableInPolyTime_bfsStep
    (bound := fun p => 20 * ((encIn p).length + 1) ^ 2)
    (PolyBounded.of_forall_le 20 2 fun _ => le_rfl)
    (fun p k hk => ?_)
  obtain ⟨hlen, hbd⟩ := multiBFS_iter_bound p.1.1 p.1.2 p.2 k
  set N := (encIn p).length
  have hv_le : p.1.1.length ≤ N := by
    have h1 := length_le_length_encList encNat p.1.1
    have h2 : (encList encNat p.1.1).length ≤ N := by
      simp only [N, encIn, length_encPair]; omega
    exact h1.trans h2
  have hL_le : (encList encWorkEdge p.1.2).length ≤ N := by
    simp only [N, encIn, length_encPair]; omega
  have hm_le : p.1.2.length ≤ N :=
    (length_le_length_encList encWorkEdge p.1.2).trans hL_le
  have hElem : ∀ e ∈ (bfsStep p.1.1 p.1.2)^[k] (bfsInit p.1.1 p.1.2.length p.2),
      (encBfsEntry e).length ≤ 7 * N + 7 := by
    intro e he
    cases e with
    | none => simp [encBfsEntry, encOption_none]
    | some val =>
      rcases val with ⟨d, h, q⟩
      obtain ⟨hd, hh, hq⟩ := hbd _ he d h q rfl
      rw [length_encBfsEntry_some]
      have hd_sz : (encNat d).length ≤ N + N + 1 := by
        rw [length_encNat_eq_size]
        have h1 := Nat.size_le_size hd
        have h2 := Nat.size_mul_le k (2 ^ (encList encWorkEdge p.1.2).length)
        have h3 : (2 ^ (encList encWorkEdge p.1.2).length).size =
            (encList encWorkEdge p.1.2).length + 1 := Nat.size_pow
        have h4 : k.size ≤ N := (Nat.size_le_self k).trans (hk.trans hv_le)
        omega
      have hh_sz : (encNat h).length ≤ N :=
        (length_encNat_le_self h).trans (hh.trans (hk.trans hv_le))
      have hq_sz : (encNat q).length ≤ N := (length_encNat_le_self q).trans (hq.trans hm_le)
      omega
  have hlist_le := length_encList_le_of_forall encBfsEntry _ hElem
  rw [hlen] at hlist_le
  nlinarith

/-! ### Exact Correctness Specification of `multiBFS` -/

/-- Convenience: lookup `i`-th entry of a `multiBFS` table as `Option`. -/
private theorem getElem_bfsStep (verts : List ℕ) (edges : List WorkEdge) (tbl : List BfsEntry)
    {i : ℕ} (hi : i < verts.length) :
    (bfsStep verts edges tbl)[i]'(by simp [hi]) =
      bfsRelaxVertex verts edges tbl verts[i] (tbl.getD i none) := by
  simp [bfsStep, hi]

/-- Ordering predicate on `BfsEntry`: `some (da, ha, _) ≤_lex some (db, hb, _)`, with `none` as `⊤`.
-/
private def bfsLe (a b : BfsEntry) : Prop :=
  match a, b with
  | _, none => True
  | none, some _ => False
  | some pa, some pb => pa.1 < pb.1 ∨ (pa.1 = pb.1 ∧ pa.2.1 ≤ pb.2.1)

private theorem bfsLe_refl (a : BfsEntry) : bfsLe a a := by
  cases a with
  | none => trivial
  | some pa => exact Or.inr ⟨rfl, le_rfl⟩

private theorem bfsLe_trans {a b c : BfsEntry} (h1 : bfsLe a b) (h2 : bfsLe b c) :
    bfsLe a c := by
  cases a with
  | none =>
    cases b with
    | none => cases c <;> exact h2
    | some _ => exact h1.elim
  | some pa =>
    cases c with
    | none => trivial
    | some pc =>
      cases b with
      | none => exact h2.elim
      | some pb =>
        dsimp only [bfsLe] at h1 h2 ⊢
        rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact Or.inr ⟨e1.trans e2, h1.trans h2⟩

private theorem bfsLe_betterBfs_left (a b : BfsEntry) : bfsLe (betterBfs a b) a := by
  cases a with
  | none => trivial
  | some pa =>
    cases b with
    | none => exact bfsLe_refl _
    | some pb =>
      dsimp only [betterBfs, Option.elim_some]
      split_ifs with h
      · exact bfsLe_refl _
      · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and,
          not_lt, not_le] at h
        by_cases heq : pa.1 = pb.1
        · exact Or.inr ⟨heq.symm, (h.2 heq).le⟩
        · exact Or.inl (lt_of_le_of_ne h.1 (Ne.symm heq))

private theorem bfsLe_betterBfs_right (a b : BfsEntry) : bfsLe (betterBfs a b) b := by
  cases a with
  | none => cases b <;> exact bfsLe_refl _
  | some pa =>
    cases b with
    | none => trivial
    | some pb =>
      dsimp only [betterBfs, Option.elim_some]
      split_ifs with h
      · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        exact h
      · exact bfsLe_refl _

private theorem bfsLe_relaxVertex_self (verts : List ℕ) (edges : List WorkEdge)
    (tbl : List BfsEntry) (v : ℕ) (cur : BfsEntry) :
    bfsLe (bfsRelaxVertex verts edges tbl v cur) cur := by
  have hgen : ∀ (l : List (WorkEdge × ℕ)) (c : BfsEntry),
      bfsLe (l.foldl (bfsRelaxEdge verts tbl v) c) c := by
    intro l
    induction l with
    | nil => intro c; exact bfsLe_refl c
    | cons ei rest ih =>
      intro c
      rw [List.foldl_cons]
      refine bfsLe_trans (ih _) ?_
      dsimp only [bfsRelaxEdge]
      split_ifs
      · cases tbl.getD (verts.idxOf ei.1.1.1) none with
        | none => exact bfsLe_refl c
        | some pu => exact bfsLe_betterBfs_left c _
      · exact bfsLe_refl c
  exact hgen edges.zipIdx cur

private theorem bfsLe_relaxVertex_edge (verts : List ℕ) (edges : List WorkEdge)
    (tbl : List BfsEntry) (v : ℕ) (cur : BfsEntry) {idx : ℕ} (hidx : idx < edges.length)
    (htgt : edges[idx].1.2 = v) {pu : ℕ × (ℕ × ℕ)}
    (hlu : tbl.getD (verts.idxOf edges[idx].1.1) none = some pu) :
    bfsLe (bfsRelaxVertex verts edges tbl v cur)
      (some (pu.1 + edges[idx].2.1, (pu.2.1 + 1, idx))) := by
  have hmem : (edges[idx], idx) ∈ edges.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simp [hidx]
  have hgen : ∀ (l : List (WorkEdge × ℕ)) (c : BfsEntry),
      (edges[idx], idx) ∈ l →
      bfsLe (l.foldl (bfsRelaxEdge verts tbl v) c)
        (some (pu.1 + edges[idx].2.1, (pu.2.1 + 1, idx))) := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons ei rest ih =>
      intro c h
      rw [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | hrest
      · have hstep : bfsLe (bfsRelaxEdge verts tbl v c (edges[idx], idx))
            (some (pu.1 + edges[idx].2.1, (pu.2.1 + 1, idx))) := by
          simp only [bfsRelaxEdge, htgt, beq_self_eq_true, ↓reduceIte, hlu, Option.elim_some]
          exact bfsLe_betterBfs_right c _
        have hmono : ∀ (l' : List (WorkEdge × ℕ)) (c' : BfsEntry),
            bfsLe (l'.foldl (bfsRelaxEdge verts tbl v) c') c' := by
          intro l'
          induction l' with
          | nil => intro c'; exact bfsLe_refl c'
          | cons y ys ihy =>
            intro c'; rw [List.foldl_cons]
            refine bfsLe_trans (ihy _) ?_
            dsimp only [bfsRelaxEdge]; split_ifs
            · cases tbl.getD (verts.idxOf y.1.1.1) none with
              | none => exact bfsLe_refl c'
              | some _ => exact bfsLe_betterBfs_left c' _
            · exact bfsLe_refl c'
        exact bfsLe_trans (hmono rest _) hstep
      · exact ih _ hrest
  exact hgen edges.zipIdx cur hmem

/-- Exact correctness specification of `multiBFS`:
for any duplicate-free vertex list `verts` containing all endpoints of `edges` and all `roots`:
1. every `some (d, (h, p))` entry at `verts[i]` is witnessed by a directed walk from some root of
   exact cost `d` and length `h`, with valid parent edge `p` when `verts[i] ∉ roots`;
2. every reachable vertex `v = verts[i]` has `tbl[i] = some (d, (h, p))` with `d = distFromSet`
   (exact shortest-dipath distance) and `h` minimal among all shortest walks;
3. for every reachable non-root `v = verts[i]`, `p < edges.length`, `edges[p].1.2 = v`, and the
   tail `u = edges[p].1.1` satisfies `tbl[idxOf u] = some (du, (hu, _))` with `du + c_p = d` and
   `hu + 1 = h` (strictly decreasing hop count). -/
theorem multiBFS_spec (verts : List ℕ) (edges : List WorkEdge) (roots : List ℕ)
    (hnd : verts.Nodup)
    (hedges : ∀ e ∈ edges, e.1.1 ∈ verts ∧ e.1.2 ∈ verts)
    (hroots : ∀ r ∈ roots, r ∈ verts) :
    let G : Graph := ⟨verts, edges.map Prod.fst⟩
    let c : Fin G.edges.length → ℝ := fun e =>
      ((edges[e.val]'(by simpa [G] using e.isLt)).2.1 : ℝ)
    let R : Finset ℕ := roots.toFinset
    let tbl := multiBFS verts edges roots
    ∀ (i : ℕ) (hi : i < verts.length),
      let v := verts[i]
      (tbl[i]'(by simp [tbl, hi]) = none ↔ ¬ ∃ r ∈ R, Reachable G Finset.univ r v) ∧
      ∀ d h p, tbl[i]'(by simp [tbl, hi]) = some (d, (h, p)) →
        (∃ r ∈ R, ∃ q : List (Fin G.edges.length),
          IsDiwalk G Finset.univ r v q ∧ walkCost c q = (d : ℝ) ∧ q.length = h) ∧
        ((d : ℝ) : WithTop ℝ) = distFromSet G c R v ∧
        (v ∈ R → d = 0 ∧ h = 0 ∧ p = edges.length) ∧
        (v ∉ R → ∃ hp : p < edges.length,
          edges[p].1.2 = v ∧
          let j := verts.idxOf edges[p].1.1
          ∃ hj : j < verts.length, ∃ du hu pu,
            tbl[j]'(by simp [tbl, hj]) = some (du, (hu, pu)) ∧
            du + edges[p].2.1 = d ∧ hu + 1 = h) := by
  intro G c R tbl
  have hG_len : G.edges.length = edges.length := by simp [G]
  have hc_nn : ∀ e, 0 ≤ c e := fun _ => Nat.cast_nonneg _
  -- Step 1: Soundness + origin round at every round `k`.
  have hsound : ∀ k (i : ℕ) (hi : i < verts.length) d h p,
      ((bfsStep verts edges)^[k] (bfsInit verts edges.length roots))[i]'(by
        have := (multiBFS_iter_bound verts edges roots k).1; omega) = some (d, (h, p)) →
      (∃ r ∈ R, ∃ q : List (Fin G.edges.length),
        IsDiwalk G Finset.univ r verts[i] q ∧ walkCost c q = (d : ℝ) ∧ q.length = h) ∧
      (verts[i] ∈ R → d = 0 ∧ h = 0 ∧ p = edges.length) ∧
      (verts[i] ∉ R → ∃ hp : p < edges.length,
        edges[p].1.2 = verts[i] ∧
        let j := verts.idxOf edges[p].1.1
        ∃ hj : j < verts.length, ∃ t < k, ∃ du hu pu,
          ((bfsStep verts edges)^[t] (bfsInit verts edges.length roots))[j]'(by
            have := (multiBFS_iter_bound verts edges roots t).1; omega) = some (du, (hu, pu)) ∧
          du + edges[p].2.1 = d ∧ hu + 1 = h) := by
    intro k
    induction k with
    | zero =>
      intro i hi d h p heq
      simp only [Function.iterate_zero, id_eq, bfsInit, List.getElem_map] at heq
      split_ifs at heq with hmem
      · cases heq
        have hvR : verts[i] ∈ R := List.mem_toFinset.mpr ((memNat_eq_true_iff _ _).mp hmem)
        refine ⟨⟨verts[i], hvR, [], by rw [isDiwalk_nil], by simp, rfl⟩,
          fun _ => ⟨rfl, rfl, rfl⟩, fun hnot => (hnot hvR).elim⟩
    | succ k ih =>
      intro i hi d h p heq
      have hlen_k := (multiBFS_iter_bound verts edges roots k).1
      set prev := (bfsStep verts edges)^[k] (bfsInit verts edges.length roots)
      have heq_step : ((bfsStep verts edges)^[k + 1] (bfsInit verts edges.length roots))[i]'(by
          have := (multiBFS_iter_bound verts edges roots (k + 1)).1; omega) =
          bfsRelaxVertex verts edges prev verts[i] (prev.getD i none) := by
        simp only [Function.iterate_succ_apply']
        exact getElem_bfsStep _ _ _ hi
      rw [heq_step] at heq
      have hsrc : prev.getD i none = some (d, (h, p)) ∨
          ∃ idx, ∃ hidx : idx < edges.length, edges[idx].1.2 = verts[i] ∧
            ∃ pu : ℕ × (ℕ × ℕ), prev.getD (verts.idxOf edges[idx].1.1) none = some pu ∧
            d = pu.1 + edges[idx].2.1 ∧ h = pu.2.1 + 1 ∧ p = idx := by
        have hfold : ∀ (l : List (WorkEdge × ℕ)) (cur : BfsEntry),
            (∀ ei ∈ l, ei ∈ edges.zipIdx) →
            l.foldl (bfsRelaxEdge verts prev verts[i]) cur = some (d, (h, p)) →
            cur = some (d, (h, p)) ∨
              ∃ idx, ∃ hidx : idx < edges.length, edges[idx].1.2 = verts[i] ∧
                ∃ pu, prev.getD (verts.idxOf edges[idx].1.1) none = some pu ∧
                d = pu.1 + edges[idx].2.1 ∧ h = pu.2.1 + 1 ∧ p = idx := by
          intro l
          induction l using List.reverseRecOn with
          | nil => intro cur _ h'; exact Or.inl h'
          | append_singleton xs x ihx =>
            intro cur hmem h'
            rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at h'
            dsimp only [bfsRelaxEdge] at h'
            split_ifs at h' with hbe
            · cases hlu : prev.getD (verts.idxOf x.1.1.1) none with
              | none =>
                rw [hlu] at h'
                exact ihx cur (fun y hy => hmem y (List.mem_append_left _ hy)) h'
              | some pu =>
                rw [hlu] at h'
                dsimp only [Option.elim_some] at h'
                rcases betterBfs_eq_left_or_right _
                    (some (pu.1 + x.1.2.1, (pu.2.1 + 1, x.2))) with h1 | h1
                · rw [h1] at h'
                  exact ihx cur (fun y hy => hmem y (List.mem_append_left _ hy)) h'
                · rw [h1] at h'; cases h'
                  have hzi := List.mem_zipIdx (hmem x (by simp))
                  have hlt : x.2 < edges.length := by omega
                  have hx_eq : edges[x.2] = x.1 := hzi.2.2.symm
                  refine Or.inr ⟨x.2, hlt, ?_, pu, ?_, ?_, rfl, rfl⟩
                  · rw [hx_eq]; exact beq_iff_eq.mp hbe
                  · rw [hx_eq]; exact hlu
                  · rw [hx_eq]
            · exact ihx cur (fun y hy => hmem y (List.mem_append_left _ hy)) h'
        exact hfold edges.zipIdx (prev.getD i none) (fun _ h => h) heq
      have hroot_eq : verts[i] ∈ R → d = 0 ∧ h = 0 ∧ p = edges.length := by
        intro hvR
        have hprev_root : prev[i]'(by omega) = some (0, (0, edges.length)) := by
          have h0 : (bfsInit verts edges.length roots)[i]'(by simp [bfsInit, hi]) =
              some (0, (0, edges.length)) := by
            simp [bfsInit, (memNat_eq_true_iff _ _).mpr (List.mem_toFinset.mp hvR)]
          have hmono_all : ∀ t, bfsLe (((bfsStep verts edges)^[t]
              (bfsInit verts edges.length roots))[i]'(by
                have := (multiBFS_iter_bound verts edges roots t).1; omega))
              (some (0, (0, edges.length))) := by
            intro t
            induction t with
            | zero => simp [h0, bfsLe]
            | succ t iht =>
              have hstep_t : ((bfsStep verts edges)^[t + 1]
                  (bfsInit verts edges.length roots))[i]'(by
                    have := (multiBFS_iter_bound verts edges roots (t + 1)).1; omega) =
                  bfsRelaxVertex verts edges
                    ((bfsStep verts edges)^[t] (bfsInit verts edges.length roots)) verts[i]
                    (((bfsStep verts edges)^[t] (bfsInit verts edges.length roots)).getD
                      i none) := by
                simp only [Function.iterate_succ_apply']
                exact getElem_bfsStep _ _ _ hi
              rw [hstep_t, List.getD_eq_getElem _ _ (by
                have := (multiBFS_iter_bound verts edges roots t).1; omega)]
              exact bfsLe_trans (bfsLe_relaxVertex_self _ _ _ _ _) iht
          cases hpv : prev[i]'(by omega) with
          | none =>
            have hle := hmono_all k
            change bfsLe (prev[i]'(by omega)) _ at hle
            rw [hpv] at hle
            exact hle.elim
          | some val =>
            rcases val with ⟨d0, h0', p0⟩
            obtain ⟨-, hroot0, -⟩ := ih i hi d0 h0' p0 hpv
            obtain ⟨rfl, rfl, rfl⟩ := hroot0 hvR
            rfl
        have hkeep : ∀ (l : List (WorkEdge × ℕ)),
            l.foldl (bfsRelaxEdge verts prev verts[i]) (some (0, (0, edges.length))) =
              some (0, (0, edges.length)) := by
          intro l
          induction l with
          | nil => rfl
          | cons ei rest ihr =>
            rw [List.foldl_cons]
            have hstep : bfsRelaxEdge verts prev verts[i] (some (0, (0, edges.length))) ei =
                some (0, (0, edges.length)) := by
              dsimp only [bfsRelaxEdge]; split_ifs
              · cases prev.getD (verts.idxOf ei.1.1.1) none with
                | none => rfl
                | some pu =>
                  simp only [Option.elim_some, betterBfs]
                  by_cases hz : pu.1 + ei.1.2.1 = 0
                  · simp [hz]
                  · have hpos : 0 < pu.1 + ei.1.2.1 := Nat.pos_iff_ne_zero.mpr hz
                    simp [hpos]
              · rfl
            rw [hstep]; exact ihr
        rw [List.getD_eq_getElem _ _ (by omega), hprev_root] at heq
        dsimp only [bfsRelaxVertex] at heq
        rw [hkeep] at heq
        cases heq; exact ⟨rfl, rfl, rfl⟩
      rcases hsrc with hprev | ⟨idx, hidx, htgt, pu, hlu, rfl, rfl, rfl⟩
      · rw [List.getD_eq_getElem _ _ (by omega)] at hprev
        obtain ⟨hw, -, hpar⟩ := ih i hi d h p hprev
        refine ⟨hw, hroot_eq, fun hnotR => ?_⟩
        obtain ⟨hp, htgt, hj, t, htk, du, hu, pu', htu, hdu, hhu⟩ := hpar hnotR
        exact ⟨hp, htgt, hj, t, Nat.lt_succ_of_lt htk, du, hu, pu', htu, hdu, hhu⟩
      · have hu_mem : edges[p].1.1 ∈ verts := (hedges edges[p] (List.getElem_mem hidx)).1
        have hj : verts.idxOf edges[p].1.1 < verts.length := List.idxOf_lt_length_iff.mpr hu_mem
        rw [List.getD_eq_getElem _ _ (by omega)] at hlu
        have hverts_j : verts[verts.idxOf edges[p].1.1]'hj = edges[p].1.1 :=
          List.getElem_idxOf hj
        obtain ⟨⟨r, hr, qu, hqu, hqu_cost, hqu_len⟩, -, -⟩ := ih _ hj pu.1 pu.2.1 pu.2.2 hlu
        let eG : Fin G.edges.length := ⟨p, by omega⟩
        have heG_eq : G.edges[eG] = edges[p].1 := by simp [G, eG]
        have hwalk_v : IsDiwalk G Finset.univ r verts[i] (qu ++ [eG]) := by
          have hstep : IsDiwalk G Finset.univ edges[p].1.1 verts[i] [eG] := by
            rw [isDiwalk_cons, isDiwalk_nil, heG_eq]
            exact ⟨Finset.mem_univ _, rfl, htgt⟩
          exact (hverts_j ▸ hqu).append hstep
        have hcost_v : walkCost c (qu ++ [eG]) = ((pu.1 + edges[p].2.1 : ℕ) : ℝ) := by
          rw [walkCost_append, walkCost_cons, walkCost_nil, add_zero, hqu_cost, Nat.cast_add]
        have hlen_v : (qu ++ [eG]).length = pu.2.1 + 1 := by simp [hqu_len]
        refine ⟨⟨r, hr, qu ++ [eG], hwalk_v, hcost_v, hlen_v⟩, hroot_eq, fun _ => ?_⟩
        exact ⟨hidx, htgt, hj, k, Nat.lt_succ_self k, pu.1, pu.2.1, pu.2.2, hlu, rfl, rfl⟩
  -- Step 2: Monotonicity across rounds (`t ≤ k`).
  have hmono_le : ∀ {t k : ℕ}, t ≤ k → ∀ (i : ℕ) (hi : i < verts.length),
      bfsLe (((bfsStep verts edges)^[k] (bfsInit verts edges.length roots))[i]'(by
          have := (multiBFS_iter_bound verts edges roots k).1; omega))
        (((bfsStep verts edges)^[t] (bfsInit verts edges.length roots))[i]'(by
          have := (multiBFS_iter_bound verts edges roots t).1; omega)) := by
    intro t k htk
    induction htk with
    | refl => intro i hi; exact bfsLe_refl _
    | @step m _ ihm =>
      intro i hi
      have hstep_eq : ((bfsStep verts edges)^[m.succ] (bfsInit verts edges.length roots))[i]'(by
          have := (multiBFS_iter_bound verts edges roots m.succ).1; omega) =
          bfsRelaxVertex verts edges ((bfsStep verts edges)^[m] (bfsInit verts edges.length roots))
            verts[i]
            (((bfsStep verts edges)^[m] (bfsInit verts edges.length roots)).getD i none) := by
        simp only [Function.iterate_succ_apply']
        exact getElem_bfsStep _ _ _ hi
      rw [hstep_eq, List.getD_eq_getElem _ _ (by
        have := (multiBFS_iter_bound verts edges roots m).1; omega)]
      exact bfsLe_trans (bfsLe_relaxVertex_self _ _ _ _ _) (ihm i hi)
  -- Step 3: Completeness for walks of length `≤ k`.
  let natWalkCost (q : List (Fin G.edges.length)) : ℕ :=
    (q.map fun e => (edges[e.val]'(by omega)).2.1).sum
  have hnatWalkCost_cast : ∀ q, (natWalkCost q : ℝ) = walkCost c q := by
    intro q
    induction q with
    | nil => simp [natWalkCost]
    | cons e es ih =>
      simp only [natWalkCost, List.map_cons, List.sum_cons, Nat.cast_add, walkCost_cons]
      rw [ih]
  have hcomp : ∀ k (i : ℕ) (hi : i < verts.length) (r : ℕ) (_hr : r ∈ R)
      (q : List (Fin G.edges.length)),
      IsDiwalk G Finset.univ r verts[i] q → q.length ≤ k →
      bfsLe (((bfsStep verts edges)^[k] (bfsInit verts edges.length roots))[i]'(by
          have := (multiBFS_iter_bound verts edges roots k).1; omega))
        (some (natWalkCost q, (q.length, 0))) := by
    intro k
    induction k with
    | zero =>
      intro i hi r hr q hq hlen0
      have hq0 : q = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen0)
      subst hq0
      rw [isDiwalk_nil] at hq
      subst hq
      simp only [Function.iterate_zero, id_eq, bfsInit, List.getElem_map,
        (memNat_eq_true_iff _ _).mpr (List.mem_toFinset.mp hr), ↓reduceIte, natWalkCost,
        List.map_nil, List.sum_nil, List.length_nil]
      exact Or.inr ⟨rfl, le_rfl⟩
    | succ k ih =>
      intro i hi r hr q hq hlen
      cases hrev : q.reverse with
      | nil =>
        have hq0 : q = [] := List.reverse_eq_nil_iff.mp hrev
        subst hq0
        exact bfsLe_trans (hmono_le (Nat.zero_le (k + 1)) i hi)
          (by
            rw [isDiwalk_nil] at hq; subst hq
            simp only [Function.iterate_zero, id_eq, bfsInit, List.getElem_map,
              (memNat_eq_true_iff _ _).mpr (List.mem_toFinset.mp hr), ↓reduceIte, natWalkCost,
              List.map_nil, List.sum_nil, List.length_nil]
            exact Or.inr ⟨rfl, le_rfl⟩)
      | cons eG rs =>
        have hq_eq : q = rs.reverse ++ [eG] := by
          have := congrArg List.reverse hrev; simpa using this
        rw [hq_eq] at hq hlen
        obtain ⟨-, htgt, hpref⟩ := isDiwalk_append_singleton hq
        have he_lt : eG.val < edges.length := by omega
        have heG_eq : G.edges[eG] = edges[eG.val].1 := by simp [G]
        have hu_mem : edges[eG.val].1.1 ∈ verts := (hedges edges[eG.val] (List.getElem_mem he_lt)).1
        have hj : verts.idxOf edges[eG.val].1.1 < verts.length :=
          List.idxOf_lt_length_iff.mpr hu_mem
        have hverts_j : verts[verts.idxOf edges[eG.val].1.1]'hj = edges[eG.val].1.1 :=
          List.getElem_idxOf hj
        have hpref_len : rs.reverse.length ≤ k := by
          simp only [List.length_append, List.length_singleton] at hlen; omega
        have hih := ih _ hj r hr rs.reverse (by rw [hverts_j, ← heG_eq]; exact hpref) hpref_len
        have hlen_k := (multiBFS_iter_bound verts edges roots k).1
        cases hlu : ((bfsStep verts edges)^[k] (bfsInit verts edges.length roots))[
            verts.idxOf edges[eG.val].1.1]'(by omega) with
        | none => rw [hlu] at hih; exact hih.elim
        | some pu =>
          rw [hlu] at hih
          have hgetD : ((bfsStep verts edges)^[k] (bfsInit verts edges.length roots)).getD
              (verts.idxOf edges[eG.val].1.1) none = some pu := by
            rw [List.getD_eq_getElem _ _ (by omega), hlu]
          have hstep := bfsLe_relaxVertex_edge verts edges
            ((bfsStep verts edges)^[k] (bfsInit verts edges.length roots)) verts[i]
            (((bfsStep verts edges)^[k] (bfsInit verts edges.length roots)).getD i none)
            he_lt (by rw [← heG_eq]; exact htgt) hgetD
          have hstep_eq : ((bfsStep verts edges)^[k + 1] (bfsInit verts edges.length roots))[i]'(by
              have := (multiBFS_iter_bound verts edges roots (k + 1)).1; omega) =
              bfsRelaxVertex verts edges
                ((bfsStep verts edges)^[k] (bfsInit verts edges.length roots)) verts[i]
                (((bfsStep verts edges)^[k] (bfsInit verts edges.length roots)).getD i none) := by
            simp only [Function.iterate_succ_apply']
            exact getElem_bfsStep _ _ _ hi
          rw [hstep_eq]
          refine bfsLe_trans hstep ?_
          have hcost_eq : natWalkCost q = natWalkCost rs.reverse + edges[eG.val].2.1 := by
            rw [hq_eq]; simp [natWalkCost]
          have hlen_eq : q.length = rs.reverse.length + 1 := by rw [hq_eq]; simp
          rw [hcost_eq, hlen_eq]
          dsimp only [bfsLe] at hih ⊢
          rcases hih with hlt | ⟨heq_c, hle_h⟩
          · exact Or.inl (by omega)
          · exact Or.inr ⟨by omega, by omega⟩
  -- Step 4: Global optimality at round `k = verts.length` via cycle erasure on walks of length > n.
  have hglobal : ∀ (i : ℕ) (hi : i < verts.length) (r : ℕ) (_hr : r ∈ R)
      (q : List (Fin G.edges.length)),
      IsDiwalk G Finset.univ r verts[i] q →
      bfsLe (tbl[i]'(by simp [tbl, hi])) (some (natWalkCost q, (q.length, 0))) := by
    intro i hi r hr q hq
    by_cases hle : q.length ≤ verts.length
    · exact hcomp verts.length i hi r hr q hq hle
    · obtain ⟨q', hq'dip, -, -, hq'cost⟩ := exists_isDipath_le_cost_of_isDiwalk hc_nn hq
      have hq'len_lt : q'.length < verts.length := by
        have hall : ∀ (a : ℕ) (l : List (Fin G.edges.length)),
            IsDiwalk G Finset.univ a verts[i] l → a ∈ verts →
            ∀ y ∈ diwalkVertices G a l, y ∈ verts := by
          intro a l hl ha y hy
          induction l generalizing a with
          | nil =>
            rw [diwalkVertices_nil] at hy
            exact (List.mem_singleton.mp hy) ▸ ha
          | cons e es ihs =>
            rw [isDiwalk_cons] at hl
            rw [diwalkVertices_cons] at hy
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact ha
            · have he_lt : e.val < edges.length := by omega
              have hb : (G.edges[e]).2 ∈ verts := by
                have := (hedges edges[e.val] (List.getElem_mem he_lt)).2
                simpa [G] using this
              exact ihs _ hl.2.2 hb hy'
        have hsub : (diwalkVertices G r q').toFinset ⊆ verts.toFinset := by
          intro x hx
          exact List.mem_toFinset.mpr
            (hall r q' hq'dip.isDiwalk (hroots r (List.mem_toFinset.mp hr)) x
              (List.mem_toFinset.mp hx))
        have hcard := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup hq'dip.nodup_vertices,
          List.toFinset_card_of_nodup hnd, length_diwalkVertices] at hcard
        omega
      have hq'nat_le : natWalkCost q' ≤ natWalkCost q := by
        have : (natWalkCost q' : ℝ) ≤ (natWalkCost q : ℝ) := by
          rw [hnatWalkCost_cast, hnatWalkCost_cast]; exact hq'cost
        exact_mod_cast this
      have hbase := hcomp verts.length i hi r hr q' hq'dip.isDiwalk hq'len_lt.le
      refine bfsLe_trans hbase ?_
      dsimp only [bfsLe]
      by_cases hlt_c : natWalkCost q' < natWalkCost q
      · exact Or.inl hlt_c
      · exact Or.inr ⟨by omega, by omega⟩
  -- Assemble all conclusions of `multiBFS_spec`.
  intro i hi
  constructor
  · constructor
    · intro hnone ⟨r, hr, hreach⟩
      obtain ⟨q, hq⟩ := reachable_iff_exists_isDipath.mp hreach
      have hgl := hglobal i hi r hr q hq.isDiwalk
      rw [hnone] at hgl
      exact hgl.elim
    · intro hnot
      cases hval : tbl[i]'(by simp [tbl, hi]) with
      | none => rfl
      | some val =>
        rcases val with ⟨d, h, p⟩
        obtain ⟨⟨r, hr, q, hq, -, -⟩, -, -⟩ := hsound verts.length i hi d h p hval
        exact (hnot ⟨r, hr, Reachable.of_isDiwalk hq⟩).elim
  · intro d h p hval
    obtain ⟨⟨r, hr, q, hq, hq_cost, hq_len⟩, hroot_eq, hpar⟩ :=
      hsound verts.length i hi d h p hval
    have hdist_eq : ((d : ℝ) : WithTop ℝ) = distFromSet G c R verts[i] := by
      apply le_antisymm
      · obtain ⟨r₀, hr₀, hdeq⟩ := exists_mem_distFromSet_eq (G := G) (c := c) ⟨r, hr⟩ verts[i]
        have hreach0 : Reachable G Finset.univ r₀ verts[i] := by
          rw [← dist_ne_top_iff_reachable (c := c), ← hdeq, distFromSet_ne_top_iff]
          exact ⟨r, hr, Reachable.of_isDiwalk hq⟩
        obtain ⟨p0, hp0, hp0_cost, -⟩ := exists_min_dipath_of_reachable hc_nn hreach0
        have hgl := hglobal i hi r₀ hr₀ p0 hp0.isDiwalk
        rw [hval] at hgl
        dsimp only [bfsLe] at hgl
        have hd_le : d ≤ natWalkCost p0 := by rcases hgl with hlt | ⟨heq, -⟩ <;> omega
        rw [hdeq, ← hp0_cost, ← hnatWalkCost_cast]
        exact WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hd_le)
      · rw [← hq_cost]
        exact (distFromSet_le hr).trans (dist_le_walkCost hc_nn hq)
    refine ⟨⟨r, hr, q, hq, hq_cost, hq_len⟩, hdist_eq, hroot_eq, fun hnotR => ?_⟩
    obtain ⟨hp, htgt, hj, t, htn, du, hu, pu, htu, hdu, hhu⟩ := hpar hnotR
    have hmon := hmono_le htn.le (verts.idxOf edges[p].1.1) hj
    rw [htu] at hmon
    cases hval_j : tbl[verts.idxOf edges[p].1.1]'(by simp [tbl, hj]) with
    | none =>
      have : ((bfsStep verts edges)^[verts.length] (bfsInit verts edges.length roots))[
          verts.idxOf edges[p].1.1]'(by
            have := (multiBFS_iter_bound verts edges roots verts.length).1; omega) = none := hval_j
      rw [this] at hmon
      exact hmon.elim
    | some val_j =>
      rcases val_j with ⟨du', hu', pu'⟩
      have hval_j' : ((bfsStep verts edges)^[verts.length] (bfsInit verts edges.length roots))[
          verts.idxOf edges[p].1.1]'(by
            have := (multiBFS_iter_bound verts edges roots verts.length).1; omega) =
          some (du', (hu', pu')) := hval_j
      rw [hval_j'] at hmon
      dsimp only [bfsLe] at hmon
      obtain ⟨⟨ru, hru, qu, hqu, hqu_cost, hqu_len⟩, -, -⟩ :=
        hsound verts.length (verts.idxOf edges[p].1.1) hj du' hu' pu' hval_j'
      have hverts_j : verts[verts.idxOf edges[p].1.1]'hj = edges[p].1.1 := List.getElem_idxOf hj
      let eG : Fin G.edges.length := ⟨p, by omega⟩
      have heG_eq : G.edges[eG] = edges[p].1 := by simp [G, eG]
      have hwalk_v : IsDiwalk G Finset.univ ru verts[i] (qu ++ [eG]) := by
        have hstep : IsDiwalk G Finset.univ edges[p].1.1 verts[i] [eG] := by
          rw [isDiwalk_cons, isDiwalk_nil, heG_eq]
          exact ⟨Finset.mem_univ _, rfl, htgt⟩
        exact (hverts_j ▸ hqu).append hstep
      have hgl := hglobal i hi ru hru (qu ++ [eG]) hwalk_v
      rw [hval] at hgl
      dsimp only [bfsLe] at hgl
      have hcost_qu : natWalkCost qu = du' := by
        have : (natWalkCost qu : ℝ) = (du' : ℝ) := by rw [hnatWalkCost_cast, hqu_cost]
        exact_mod_cast this
      have hcost_comb : natWalkCost (qu ++ [eG]) = du' + edges[p].2.1 := by
        simp [natWalkCost, hcost_qu, eG]
      have hlen_comb : (qu ++ [eG]).length = hu' + 1 := by simp [hqu_len]
      rw [hcost_comb, hlen_comb] at hgl
      have hdu_eq : du' = du := by
        rcases hmon with h1 | ⟨h1, h2⟩ <;> rcases hgl with g1 | ⟨g1, g2⟩ <;> omega
      have hhu_eq : hu' = hu := by
        rcases hmon with h1 | ⟨h1, h2⟩ <;> rcases hgl with g1 | ⟨g1, g2⟩ <;> omega
      exact ⟨hp, htgt, hj, du', hu', pu', hval_j, by omega, by omega⟩

end Papers.arxiv_2302_04747
