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

public import Papers.arxiv_2302_04747.ComputableBFS

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Parent-Pointer Path Tracing and Reconstructed BFS Arborescences

This module certifies parent-pointer backtracking (`traceBfs`) from a `multiBFS` table under
`Turing.MultiTapeTM.ComputableInPolyTime`, proves that `traceBfs` extracts exact simple shortest
dipaths from roots to reachable vertices (`traceBfs_spec`), and packages the resulting
parent-pointer forest into genuine pairwise vertex-disjoint shortest-path `PartialArborescence`s
(`multiBFS_arborescence_family`).

## Main definitions

* `Papers.arxiv_2302_04747.TraceState`, `Papers.arxiv_2302_04747.encTraceState`: state of
  parent-pointer backtracking `((pathVerts, (pathEdgePos, pathOrigIds)), curVert)`.
* `Papers.arxiv_2302_04747.traceBfsStep`, `Papers.arxiv_2302_04747.traceBfs`: polynomial-time
  parent-pointer backtracking returning the root-to-vertex dipath vertices, edge positions,
  original edge IDs, and starting root.

## Main results

* `Papers.arxiv_2302_04747.computableInPolyTime_traceBfs`: polynomial-time certificate for
  `traceBfs`.
* `Papers.arxiv_2302_04747.traceBfs_spec`: `traceBfs` returns a simple shortest dipath inside
  the `multiBFS` parent-edge forest whose cost equals `distFromSet`.
* `Papers.arxiv_2302_04747.multiBFS_arborescence_family`: exact family of pairwise
  vertex-disjoint shortest-path `PartialArborescence`s induced by `multiBFS`.
-/

public section

namespace Papers.arxiv_2302_04747

open Cslib.Complexity Cslib.Complexity.Graph Turing.MultiTapeTM
open scoped Cslib.Complexity List

/-! ### Path Tracing from `multiBFS` -/

/-- State during parent-pointer backtracking in `multiBFS`:
`((pathVerts, (pathEdgePos, pathOrigIds)), curVert)`. -/
abbrev TraceState := (List ℕ × (List ℕ × List ℕ)) × ℕ

/-- Framed encoding of `TraceState`. -/
abbrev encTraceState : TraceState ↪ List Bool :=
  encPair (encPair (encList encNat) (encPair (encList encNat) (encList encNat))) encNat

/-- One parent-pointer backtracking step from `st.2` using `tbl`. -/
@[expose] def traceBfsStep (verts : List ℕ) (edges : List WorkEdge) (tbl : List BfsEntry)
    (st : TraceState) : TraceState :=
  (tbl.getD (verts.idxOf st.2) none).elim st fun entry =>
    if decide (entry.2.2 < edges.length) then
      let e := edges.getD entry.2.2 ((0, 0), (0, 0))
      ((e.1.1 :: st.1.1, (entry.2.2 :: st.1.2.1, e.2.2 :: st.1.2.2)), e.1.1)
    else st

/-- `traceBfsStep` is computable in polynomial time. -/
theorem computableInPolyTime_traceBfsStep :
    ComputableInPolyTime
      (fun p : ((List ℕ × List WorkEdge) × List BfsEntry) × TraceState =>
        traceBfsStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList encNat) (encList encWorkEdge)) (encList encBfsEntry))
        encTraceState)
      encTraceState := by
  unfold traceBfsStep
  let encPar := encPair (encPair (encList encNat) (encList encWorkEdge)) (encList encBfsEntry)
  let encIn := encPair encPar encTraceState
  have hp := ComputableInPolyTime.fst encPar encTraceState
  have hst := ComputableInPolyTime.snd encPar encTraceState
  have hverts := hp.fst'.fst'
  have hedges := hp.fst'.snd'
  have htbl := hp.snd'
  have hlu : ComputableInPolyTime
      (fun p : ((List ℕ × List WorkEdge) × List BfsEntry) × TraceState =>
        p.1.2.getD (p.1.1.1.idxOf p.2.2) none)
      encIn encBfsEntry :=
    ComputableInPolyTime.listGetDWithInput htbl
      (ComputableInPolyTime.idxOfWithInput hverts hst.snd') none
  have hbody : ComputableInPolyTime
      (fun q : (((List ℕ × List WorkEdge) × List BfsEntry) × TraceState) × (ℕ × (ℕ × ℕ)) =>
        if decide (q.2.2.2 < q.1.1.1.2.length) then
          let e := q.1.1.1.2.getD q.2.2.2 ((0, 0), (0, 0))
          ((e.1.1 :: q.1.2.1.1, (q.2.2.2 :: q.1.2.1.2.1, e.2.2 :: q.1.2.1.2.2)), e.1.1)
        else q.1.2)
      (encPair encIn (encPair encNat (encPair encNat encNat))) encTraceState := by
    have hq1 := ComputableInPolyTime.fst encIn (encPair encNat (encPair encNat encNat))
    have hq2 := ComputableInPolyTime.snd encIn (encPair encNat (encPair encNat encNat))
    have hedges' := hedges.comp hq1
    have hst' := hst.comp hq1
    have hpIdx := hq2.snd'.snd'
    have hlen_bin := ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encWorkEdge).comp hedges')
    have hcond := ComputableInPolyTime.binary_lt.comp (hpIdx.prod hlen_bin)
    have hgetE := ComputableInPolyTime.listGetD_binary (encA := encWorkEdge)
      ((0, 0), (0, 0)) hedges' hpIdx
    have hcons1 := (ComputableInPolyTime.cons encNat).comp (hgetE.fst'.fst'.prod hst'.fst'.fst')
    have hcons2 := (ComputableInPolyTime.cons encNat).comp (hpIdx.prod hst'.fst'.snd'.fst')
    have hcons3 := (ComputableInPolyTime.cons encNat).comp
      (hgetE.snd'.snd'.prod hst'.fst'.snd'.snd')
    exact hcond.ite ((hcons1.prod (hcons2.prod hcons3)).prod hgetE.fst'.fst') hst'
  exact ComputableInPolyTime.optionElimWithInput hlu hst hbody

/-- Backtrack parent pointers for `verts.length` steps from `v` to recover
`((pathVerts, (pathEdgePos, pathOrigIds)), rootVert)`. -/
@[expose] def traceBfs (verts : List ℕ) (edges : List WorkEdge) (tbl : List BfsEntry) (v : ℕ) :
    TraceState :=
  (traceBfsStep verts edges tbl)^[verts.length] (([v], ([], [])), v)

/-- Size invariant of `traceBfs` iterates for `ComputableInPolyTime`. -/
private theorem traceBfs_iter_bound (verts : List ℕ) (edges : List WorkEdge)
    (tbl : List BfsEntry) (v : ℕ) (k : ℕ) :
    let st := (traceBfsStep verts edges tbl)^[k] (([v], ([], [])), v)
    let M := max (encNat v).length (encList encWorkEdge edges).length
    st.1.1.length ≤ k + 1 ∧ st.1.2.1.length ≤ k ∧ st.1.2.2.length ≤ k ∧
    (∀ x ∈ st.1.1, (encNat x).length ≤ M) ∧
    (∀ x ∈ st.1.2.1, (encNat x).length ≤ M) ∧
    (∀ x ∈ st.1.2.2, (encNat x).length ≤ M) ∧
    (encNat st.2).length ≤ M := by
  set M := max (encNat v).length (encList encWorkEdge edges).length
  induction k with
  | zero =>
    refine ⟨le_rfl, le_rfl, le_rfl, ?_, ?_, ?_, le_max_left _ _⟩
    · intro x hx; rw [List.mem_singleton.mp hx]; exact le_max_left _ _
    · intro x hx; cases hx
    · intro x hx; cases hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hl1, hl2, hl3, hb1, hb2, hb3, hbv⟩ := ih
    set st := (traceBfsStep verts edges tbl)^[k] (([v], ([], [])), v)
    dsimp only [traceBfsStep]
    cases tbl.getD (verts.idxOf st.2) none with
    | none =>
      dsimp only [Option.elim_none]
      exact ⟨by omega, by omega, by omega, hb1, hb2, hb3, hbv⟩
    | some entry =>
      dsimp only [Option.elim_some]
      split_ifs with hlt
      · have hlt' : entry.2.2 < edges.length := decide_eq_true_eq.mp hlt
        have he_mem : edges.getD entry.2.2 ((0, 0), (0, 0)) ∈ edges := by
          rw [List.getD_eq_getElem _ _ hlt']; exact List.getElem_mem hlt'
        have he_len := length_enc_le_of_mem_encList encWorkEdge he_mem
        have hu_len : (encNat (edges.getD entry.2.2 ((0, 0), (0, 0))).1.1).length ≤ M :=
          ((length_encWorkEdge_ge _).1.trans he_len).trans (le_max_right _ _)
        have hid_len : (encNat (edges.getD entry.2.2 ((0, 0), (0, 0))).2.2).length ≤ M :=
          ((length_encWorkEdge_ge _).2.2.2.trans he_len).trans (le_max_right _ _)
        have hp_len : (encNat entry.2.2).length ≤ M := by
          refine (length_encNat_le_self _).trans
            ((hlt'.le.trans (length_le_length_encList encWorkEdge edges)).trans (le_max_right _ _))
        refine ⟨by simp; omega, by simp; omega, by simp; omega, ?_, ?_, ?_, hu_len⟩
        · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exacts [hu_len, hb1 x hx']
        · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exacts [hp_len, hb2 x hx']
        · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exacts [hid_len, hb3 x hx']
      · exact ⟨by omega, by omega, by omega, hb1, hb2, hb3, hbv⟩

/-- `traceBfs` is computable in polynomial time. -/
theorem computableInPolyTime_traceBfs :
    ComputableInPolyTime
      (fun p : ((List ℕ × List WorkEdge) × List BfsEntry) × ℕ =>
        traceBfs p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList encNat) (encList encWorkEdge)) (encList encBfsEntry))
        encNat)
      encTraceState := by
  unfold traceBfs
  let encPar := encPair (encPair (encList encNat) (encList encWorkEdge)) (encList encBfsEntry)
  let encIn := encPair encPar encNat
  have hpar := ComputableInPolyTime.fst encPar encNat
  have hv := ComputableInPolyTime.snd encPar encNat
  have hcount : ComputableInPolyTime
      (fun p : ((List ℕ × List WorkEdge) × List BfsEntry) × ℕ => p.1.1.1.length)
      encIn encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hpar.fst'.fst'
  have hinit : ComputableInPolyTime
      (fun p : ((List ℕ × List WorkEdge) × List BfsEntry) × ℕ => (([p.2], ([], [])), p.2))
      encIn encTraceState := by
    have hnil : ComputableInPolyTime
        (fun _ : ((List ℕ × List WorkEdge) × List BfsEntry) × ℕ => ([] : List ℕ))
        encIn (encList encNat) := ComputableInPolyTime.const []
    have hsing := (ComputableInPolyTime.cons encNat).comp (hv.prod hnil)
    exact (hsing.prod (hnil.prod hnil)).prod hv
  refine ComputableInPolyTime.iterateWith
    (encIn := encIn) (encState := encTraceState) (encPar := encPar)
    (step := fun par => traceBfsStep par.1.1 par.1.2 par.2)
    hpar hcount hinit computableInPolyTime_traceBfsStep
    (bound := fun p => 40 * ((encIn p).length + 1) ^ 2)
    (PolyBounded.of_forall_le 40 2 fun _ => le_rfl)
    (fun p k hk => ?_)
  obtain ⟨hl1, hl2, hl3, hb1, hb2, hb3, hbv⟩ :=
    traceBfs_iter_bound p.1.1.1 p.1.1.2 p.1.2 p.2 k
  set N := (encIn p).length
  have hM_le : max (encNat p.2).length (encList encWorkEdge p.1.1.2).length ≤ N := by
    simp only [N, encIn, encPar, length_encPair]
    omega
  have hk_le : k ≤ N := by
    have h1 := hk.trans (length_le_length_encList encNat p.1.1.1)
    have h2 : (encList encNat p.1.1.1).length ≤ N := by
      simp only [N, encIn, encPar, length_encPair]; omega
    exact h1.trans h2
  have hL1 := length_encList_le_of_forall encNat _ (fun x hx => (hb1 x hx).trans hM_le)
  have hL2 := length_encList_le_of_forall encNat _ (fun x hx => (hb2 x hx).trans hM_le)
  have hL3 := length_encList_le_of_forall encNat _ (fun x hx => (hb3 x hx).trans hM_le)
  have hcur := hbv.trans hM_le
  change (encTraceState ((traceBfsStep p.1.1.1 p.1.1.2 p.1.2)^[k]
    (([p.2], ([], [])), p.2))).length ≤ 40 * (N + 1) ^ 2
  set st := (traceBfsStep p.1.1.1 p.1.1.2 p.1.2)^[k] (([p.2], ([], [])), p.2)
  have h1 : st.1.1.length * (2 * N + 1) ≤ (N + 1) * (2 * N + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : st.1.2.1.length * (2 * N + 1) ≤ N * (2 * N + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h3 : st.1.2.2.length * (2 * N + 1) ≤ N * (2 * N + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hL1' : (encList encNat st.1.1).length ≤ (N + 1) * (2 * N + 1) := hL1.trans h1
  have hL2' : (encList encNat st.1.2.1).length ≤ N * (2 * N + 1) := hL2.trans h2
  have hL3' : (encList encNat st.1.2.2).length ≤ N * (2 * N + 1) := hL3.trans h3
  have hsq : (N + 1) * (2 * N + 1) ≤ 2 * (N + 1) ^ 2 := by
    rw [sq, ← Nat.mul_assoc, Nat.mul_comm 2 (N + 1), Nat.mul_assoc]
    exact Nat.mul_le_mul_left (N + 1) (by omega)
  have hsq2 : N * (2 * N + 1) ≤ 2 * (N + 1) ^ 2 :=
    (Nat.mul_le_mul_right (2 * N + 1) (Nat.le_succ N)).trans hsq
  have hNsq : N ≤ (N + 1) ^ 2 :=
    (Nat.le_succ N).trans (Nat.le_self_pow (by decide) (N + 1))
  have hpos : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  simp only [encTraceState, length_encPair]
  omega

/-! ### Correctness of `traceBfs` and Reconstructed Shortest-Path Arborescences -/

/-- `idxOf` recovers the exact position in a duplicate-free list. -/
private theorem idxOf_getElem_eq {l : List ℕ} (hnd : l.Nodup) (i : ℕ) (hi : i < l.length) :
    l.idxOf l[i] = i := by
  have hlt : l.idxOf l[i] < l.length := List.idxOf_lt_length_iff.mpr (List.getElem_mem hi)
  exact (hnd.getElem_inj_iff (i := l.idxOf l[i]) (j := i) (hi := hlt) (hj := hi)).mp
    (List.getElem_idxOf hlt)

/-- Appending one edge to a directed walk appends its target vertex to `diwalkVertices`. -/
private theorem diwalkVertices_append_edge {G : Graph} {F : Finset (Fin G.edges.length)}
    {a b : ℕ} {q : List (Fin G.edges.length)} (hq : IsDiwalk G F a b q)
    (e : Fin G.edges.length) (_hsrc : (G.edges[e]).1 = b) :
    diwalkVertices G a (q ++ [e]) = diwalkVertices G a q ++ [(G.edges[e]).2] := by
  induction q generalizing a with
  | nil =>
    rw [isDiwalk_nil] at hq; subst hq
    simp only [List.nil_append, diwalkVertices_cons, diwalkVertices_nil, List.singleton_append]
  | cons x xs ih =>
    rw [isDiwalk_cons] at hq
    simp only [List.cons_append, diwalkVertices_cons, ih hq.2.2]

/-- Real-valued edge cost function on `(verts, edges.map Prod.fst)` induced by `WorkEdge` costs. -/
abbrev workEdgeCost (verts : List ℕ) (edges : List WorkEdge) :
    Fin (⟨verts, edges.map Prod.fst⟩ : Graph).edges.length → ℝ :=
  fun e => ((edges[e.val]'(by simpa using e.isLt)).2.1 : ℝ)

/-- Parent-pointer edge subset of `G` induced by a `multiBFS` table. -/
abbrev multiBFSParEdgeSet (verts : List ℕ) (G : Graph) (tbl : List BfsEntry) :
    Finset (Fin G.edges.length) :=
  Finset.univ.filter fun e =>
    let j := verts.idxOf (G.edges[e]).2
    (tbl.getD j none).elim false fun entry => decide (entry.2.2 = e.val)

/-- Exact correctness of `traceBfs` on a table produced by `multiBFS`:
for any reachable vertex `v ∈ verts` (with `tbl[idxOf v] = some (d, h, p)`), `traceBfs` returns
`((pathVerts, (pathPos, pathOrigIds)), r)` where `r ∈ R`, `pathPos` is a valid simple shortest
dipath from `r` to `v` of cost `d` and length `h` whose edges are all `multiBFS` parent edges,
`pathVerts = diwalkVertices G r pathPos`, and `pathOrigIds = pathPos.map (edges[·].2.2)`. -/
theorem traceBfs_spec (verts : List ℕ) (edges : List WorkEdge) (roots : List ℕ)
    (hnd : verts.Nodup)
    (hedges : ∀ e ∈ edges, e.1.1 ∈ verts ∧ e.1.2 ∈ verts)
    (hroots : ∀ r ∈ roots, r ∈ verts) :
    let G : Graph := ⟨verts, edges.map Prod.fst⟩
    let c := workEdgeCost verts edges
    let R : Finset ℕ := roots.toFinset
    let tbl := multiBFS verts edges roots
    let parEdgeSet := multiBFSParEdgeSet verts G tbl
    ∀ (i : ℕ) (hi : i < verts.length) (d h p : ℕ),
      tbl[i]'(by simp [tbl, hi]) = some (d, (h, p)) →
      let res := traceBfs verts edges tbl verts[i]
      res.2 ∈ R ∧
      ∃ (hp_lt : ∀ idx ∈ res.1.2.1, idx < G.edges.length),
        let q : List (Fin G.edges.length) :=
          res.1.2.1.attach.map fun x => ⟨x.1, hp_lt x.1 x.2⟩
        IsDipath G parEdgeSet res.2 verts[i] q ∧
        walkCost c q = (d : ℝ) ∧ q.length = h ∧
        diwalkVertices G res.2 q = res.1.1 ∧
        res.1.2.2 = res.1.2.1.map fun idx => (edges.getD idx ((0, 0), (0, 0))).2.2 := by
  intro G c R tbl parEdgeSet i hi d h p hval
  have hG_len : G.edges.length = edges.length := by simp [G]
  have hspec := multiBFS_spec verts edges roots hnd hedges hroots
  have hpar_inc : ∀ (a b : ℕ) (l : List (Fin G.edges.length)),
      IsDiwalk G parEdgeSet a b l →
      ∀ ia (hia : ia < verts.length) ib (hib : ib < verts.length),
        verts[ia] = a → verts[ib] = b →
        ∀ da ha pa db hb pb,
          tbl[ia]'(by simp [tbl, hia]) = some (da, (ha, pa)) →
          tbl[ib]'(by simp [tbl, hib]) = some (db, (hb, pb)) →
          ha + l.length = hb := by
    intro a b l hl
    induction l generalizing a with
    | nil =>
      rw [isDiwalk_nil] at hl; subst hl
      intro ia hia ib hib hae hbe da ha pa db hb pb hta htb
      have hiab : ia = ib := hnd.getElem_inj_iff.mp (hae.trans hbe.symm)
      subst hiab
      rw [hta] at htb; cases htb; simp
    | cons e es ihs =>
      rw [isDiwalk_cons] at hl
      intro ia hia ib hib hae hbe da ha pa db hb pb hta htb
      have he_lt : e.val < edges.length := by omega
      have h2_mem : (G.edges[e]).2 ∈ verts := by
        have := (hedges edges[e.val] (List.getElem_mem he_lt)).2
        simpa [G] using this
      have hmid : verts.idxOf (G.edges[e]).2 < verts.length :=
        List.idxOf_lt_length_iff.mpr h2_mem
      have hmid_eq : verts[verts.idxOf (G.edges[e]).2]'hmid = (G.edges[e]).2 :=
        List.getElem_idxOf hmid
      have he_par := hl.1
      simp only [parEdgeSet, Finset.mem_filter, Finset.mem_univ, true_and] at he_par
      cases htm : tbl[verts.idxOf (G.edges[e]).2]'(by rw [length_multiBFS]; exact hmid) with
      | none =>
        rw [List.getD_eq_getElem _ _ (by rw [length_multiBFS]; exact hmid), htm] at he_par
        simp at he_par
      | some vm =>
        rcases vm with ⟨dm', hm', pm'⟩
        rw [List.getD_eq_getElem _ _ (by rw [length_multiBFS]; exact hmid), htm] at he_par
        simp only [Option.elim_some, decide_eq_true_eq] at he_par
        have hnotR' : verts[verts.idxOf (G.edges[e]).2] ∉ R := by
          intro hR'
          obtain ⟨-, -, hreq', -⟩ := (hspec _ hmid).2 dm' hm' pm' htm
          have := (hreq' hR').2.2
          omega
        obtain ⟨-, -, -, hpar'⟩ := (hspec _ hmid).2 dm' hm' pm' htm
        obtain ⟨hpm', -, hju', du', hu', pu', htu', -, hhu'⟩ := hpar' hnotR'
        have hsrc_eq : edges[pm'].1.1 = verts[ia] := by
          subst he_par; rw [hae, ← hl.2.1]; simp [G]
        have hju_ia : verts.idxOf edges[pm'].1.1 = ia := by
          rw [hsrc_eq, idxOf_getElem_eq hnd ia hia]
        have htu_ia : tbl[ia]'(by simp [tbl, hia]) = some (du', (hu', pu')) := by
          simpa [hju_ia] using htu'
        rw [hta] at htu_ia; cases htu_ia
        have hrest := ihs _ hl.2.2 _ hmid ib hib hmid_eq hbe dm' hm' pm' db hb pb htm htb
        simp; omega
  have hcomm : ∀ t (v0 : ℕ) (vs0 ps0 os0 : List ℕ),
      let res := (traceBfsStep verts edges tbl)^[t] (([v0], ([], [])), v0)
      (traceBfsStep verts edges tbl)^[t] ((v0 :: vs0, (ps0, os0)), v0) =
        ((res.1.1 ++ vs0, (res.1.2.1 ++ ps0, res.1.2.2 ++ os0)), res.2) := by
    intro t
    induction t with
    | zero => intro v0 vs0 ps0 os0; simp
    | succ t iht =>
      intro v0 vs0 ps0 os0
      dsimp only
      rw [Function.iterate_succ_apply', iht v0 vs0 ps0 os0, Function.iterate_succ_apply']
      dsimp only [traceBfsStep]
      set r0 := (traceBfsStep verts edges tbl)^[t] (([v0], ([], [])), v0)
      cases tbl.getD (verts.idxOf r0.2) none with
      | none => simp only [Option.elim_none]
      | some entry =>
        dsimp only [Option.elim_some]
        split_ifs <;> simp
  have hstep_dec : ∀ (m : ℕ) (j : ℕ) (hj : j < verts.length) (dm hm pm : ℕ),
      tbl[j]'(by simp [tbl, hj]) = some (dm, (hm, pm)) → hm ≤ m →
      ∃ (r' : ℕ) (vs ps os : List ℕ),
        (traceBfsStep verts edges tbl)^[m] (([verts[j]], ([], [])), verts[j]) =
          ((vs, (ps, os)), r') ∧
        r' ∈ R ∧
        (∃ (hlt : ∀ idx ∈ ps, idx < G.edges.length),
          let q' : List (Fin G.edges.length) := ps.attach.map fun x => ⟨x.1, hlt x.1 x.2⟩
          IsDiwalk G parEdgeSet r' verts[j] q' ∧
          walkCost c q' = (dm : ℝ) ∧ q'.length = hm ∧
          diwalkVertices G r' q' = vs ∧
          vs.Nodup ∧
          os = ps.map fun idx => (edges.getD idx ((0, 0), (0, 0))).2.2) := by
    intro m
    induction m with
    | zero =>
      intro j hj dm hm pm hvalj hle0
      have hm0 : hm = 0 := Nat.eq_zero_of_le_zero hle0
      subst hm0
      have hjR : verts[j] ∈ R := by
        by_contra hnotR
        obtain ⟨-, -, -, hpar⟩ := (hspec j hj).2 dm 0 pm hvalj
        obtain ⟨-, -, -, _, _, _, -, -, hhu⟩ := hpar hnotR
        omega
      refine ⟨verts[j], [verts[j]], [], [], rfl, hjR,
        (fun _ h => by cases h), ?_, ?_, rfl, ?_, List.nodup_singleton _, rfl⟩
      · simp only [List.attach_nil, List.map_nil, isDiwalk_nil]
      · obtain ⟨-, -, hreq, -⟩ := (hspec j hj).2 dm 0 pm hvalj
        simp [(hreq hjR).1]
      · simp only [List.attach_nil, List.map_nil, diwalkVertices_nil]
    | succ m ihm =>
      intro j hj dm hm pm hvalj hle
      by_cases hjR : verts[j] ∈ R
      · obtain ⟨-, -, hreq, -⟩ := (hspec j hj).2 dm hm pm hvalj
        obtain ⟨rfl, rfl, rfl⟩ := hreq hjR
        have hfix : ∀ t, (traceBfsStep verts edges tbl)^[t]
            (([verts[j]], ([], [])), verts[j]) = (([verts[j]], ([], [])), verts[j]) := by
          intro t
          induction t with
          | zero => rfl
          | succ t iht =>
            rw [Function.iterate_succ_apply', iht]
            dsimp only [traceBfsStep]
            rw [idxOf_getElem_eq hnd j hj, List.getD_eq_getElem _ _ (by simp [tbl, hj]), hvalj]
            simp
        exact ⟨verts[j], [verts[j]], [], [], hfix (m + 1), hjR, (fun _ h => by cases h),
          by simp only [List.attach_nil, List.map_nil, isDiwalk_nil], by simp, rfl,
          by simp only [List.attach_nil, List.map_nil, diwalkVertices_nil],
          List.nodup_singleton _, rfl⟩
      · obtain ⟨-, -, -, hpar⟩ := (hspec j hj).2 dm hm pm hvalj
        obtain ⟨hpm, htgt, hju, du, hu, pu, hvalu, hdu, hhu⟩ := hpar hjR
        have hverts_u : verts[verts.idxOf edges[pm].1.1]'hju = edges[pm].1.1 :=
          List.getElem_idxOf hju
        have hstep1 : traceBfsStep verts edges tbl (([verts[j]], ([], [])), verts[j]) =
            (([edges[pm].1.1, verts[j]], ([pm], [edges[pm].2.2])), edges[pm].1.1) := by
          dsimp only [traceBfsStep]
          rw [idxOf_getElem_eq hnd j hj, List.getD_eq_getElem _ _ (by simp [tbl, hj]), hvalj]
          simp [hpm]
        obtain ⟨r', vs', ps', os', hiter_u, hr', hps'_lt, hwalk_u, hcost_u, hlen_u,
          hverts_u_eq, hnd_u, hos'_eq⟩ := ihm (verts.idxOf edges[pm].1.1) hju du hu pu hvalu
            (by omega)
        rw [Function.iterate_succ_apply, hstep1]
        have hcomm_u := hcomm m edges[pm].1.1 [verts[j]] [pm] [edges[pm].2.2]
        rw [← hverts_u] at hcomm_u ⊢
        rw [hcomm_u, hiter_u]
        have hps_all : ∀ idx ∈ ps' ++ [pm], idx < G.edges.length := by
          intro idx hidx
          rcases List.mem_append.mp hidx with h1 | h1
          · exact hps'_lt idx h1
          · rw [List.mem_singleton.mp h1]; omega
        let eG : Fin G.edges.length := ⟨pm, by omega⟩
        have hmap_eq : ((ps' ++ [pm]).attach.map fun x => (⟨x.1, hps_all x.1 x.2⟩ :
            Fin G.edges.length)) =
            (ps'.attach.map fun x => (⟨x.1, hps'_lt x.1 x.2⟩ : Fin G.edges.length)) ++ [eG] := by
          apply List.ext_getElem (by simp)
          intro idx hi1 hi2
          by_cases hlt : idx < ps'.length
          · simp [List.getElem_append_left, hlt]
          · have heqi : idx = ps'.length := by simp at hi1; omega
            subst heqi
            simp [List.getElem_append_right, eG]
        refine ⟨r', vs' ++ [verts[j]], ps' ++ [pm], os' ++ [edges[pm].2.2], rfl, hr',
          hps_all, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have heG_par : eG ∈ parEdgeSet := by
            simp only [parEdgeSet, Finset.mem_filter, Finset.mem_univ, true_and]
            have heG_2 : (G.edges[eG]).2 = verts[j] := by simp [G, eG, htgt]
            rw [heG_2, idxOf_getElem_eq hnd j hj, List.getD_eq_getElem _ _ (by simp [tbl, hj]),
              hvalj]
            simp [eG]
          have hstep_walk : IsDiwalk G parEdgeSet verts[verts.idxOf edges[pm].1.1]
              verts[j] [eG] := by
            rw [isDiwalk_cons, isDiwalk_nil]
            exact ⟨heG_par, by simp [G, eG, hverts_u], by simp [G, eG, htgt]⟩
          rw [hmap_eq]
          exact hwalk_u.append hstep_walk
        · rw [hmap_eq, walkCost_append, walkCost_cons, walkCost_nil, add_zero, hcost_u, ← hdu,
            Nat.cast_add]
        · rw [hmap_eq, List.length_append, List.length_singleton, hlen_u, hhu]
        · rw [hmap_eq, diwalkVertices_append_edge hwalk_u eG (by simp [G, eG, hverts_u]),
            hverts_u_eq]
          simp [G, eG, htgt]
        · rw [List.nodup_append]
          refine ⟨hnd_u, List.nodup_singleton _, fun x hx y hy => ?_⟩
          rw [List.mem_singleton.mp hy]
          intro hxy; subst hxy
          have hmem_v : verts[j] ∈ diwalkVertices G r'
              (ps'.attach.map fun x => (⟨x.1, hps'_lt x.1 x.2⟩ : Fin G.edges.length)) := by
            rwa [hverts_u_eq]
          obtain ⟨q1, q2, _, _, hq2⟩ := hwalk_u.split_at_vertex hmem_v
          have hq2_inc := hpar_inc verts[j] verts[verts.idxOf edges[pm].1.1] q2 hq2
            j hj (verts.idxOf edges[pm].1.1) hju rfl rfl dm hm pm du hu pu hvalj hvalu
          omega
        · rw [List.map_append, List.map_singleton, ← hos'_eq, List.getD_eq_getElem _ _ hpm]
  -- Deduce `h < verts.length` from `hstep_dec` at `m = h` via `vs'.Nodup` and `vs' ⊆ verts`.
  have hh_lt : h < verts.length := by
    obtain ⟨r', vs', ps', os', -, hr', hlt', hwalk', -, hlen', hveq', hnd', -⟩ :=
      hstep_dec h i hi d h p hval le_rfl
    have hall : ∀ (a : ℕ) (l : List (Fin G.edges.length)),
        IsDiwalk G Finset.univ a verts[i] l → a ∈ verts →
        ∀ y ∈ diwalkVertices G a l, y ∈ verts := by
      intro a l hl ha y hy
      induction l generalizing a with
      | nil => rw [diwalkVertices_nil] at hy; exact (List.mem_singleton.mp hy) ▸ ha
      | cons e es ihs =>
        rw [isDiwalk_cons] at hl; rw [diwalkVertices_cons] at hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact ha
        · have he_lt : e.val < edges.length := by omega
          have hb : (G.edges[e]).2 ∈ verts := by
            have := (hedges edges[e.val] (List.getElem_mem he_lt)).2; simpa [G] using this
          exact ihs _ hl.2.2 hb hy'
    have hsub : vs'.toFinset ⊆ verts.toFinset := by
      intro x hx
      have hxmem := List.mem_toFinset.mp hx
      rw [← hveq'] at hxmem
      exact List.mem_toFinset.mpr
        (hall r' _ (hwalk'.mono (Finset.subset_univ _))
          (hroots r' (List.mem_toFinset.mp hr')) x hxmem)
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd', List.toFinset_card_of_nodup hnd, ← hveq',
      length_diwalkVertices, hlen'] at hcard
    omega
  -- Apply `hstep_dec` at `m = verts.length`.
  obtain ⟨r', vs', ps', os', heq, hr', hlt', hwalk', hcost', hlen', hveq', hnd', hos'⟩ :=
    hstep_dec verts.length i hi d h p hval hh_lt.le
  change (traceBfs verts edges tbl verts[i]).2 ∈ R ∧ _
  have htrace_eq : traceBfs verts edges tbl verts[i] = ((vs', (ps', os')), r') := heq
  rw [htrace_eq]
  exact ⟨hr', hlt', IsDipath.mk hwalk' (hveq'.symm ▸ hnd'), hcost', hlen', hveq', hos'⟩

/-- Convenience corollary: for any `v ∈ verts` that is reachable from `roots.toFinset`,
`traceBfs` returns a simple shortest dipath from a root `r ∈ roots.toFinset` to `v` of cost
`distFromSet G c roots.toFinset v`. -/
theorem traceBfs_of_reachable (verts : List ℕ) (edges : List WorkEdge) (roots : List ℕ)
    (hnd : verts.Nodup)
    (hedges : ∀ e ∈ edges, e.1.1 ∈ verts ∧ e.1.2 ∈ verts)
    (hroots : ∀ r ∈ roots, r ∈ verts)
    (v : ℕ) (hv : v ∈ verts)
    (hreach : ∃ r ∈ roots.toFinset, Reachable ⟨verts, edges.map Prod.fst⟩ Finset.univ r v) :
    let G : Graph := ⟨verts, edges.map Prod.fst⟩
    let c := workEdgeCost verts edges
    let tbl := multiBFS verts edges roots
    let parEdgeSet := multiBFSParEdgeSet verts G tbl
    let res := traceBfs verts edges tbl v
    res.2 ∈ roots.toFinset ∧
    ∃ (hp_lt : ∀ idx ∈ res.1.2.1, idx < G.edges.length),
      let q : List (Fin G.edges.length) :=
        res.1.2.1.attach.map fun x => ⟨x.1, hp_lt x.1 x.2⟩
      IsDipath G parEdgeSet res.2 v q ∧
      (walkCost c q : WithTop ℝ) = distFromSet G c roots.toFinset v ∧
      diwalkVertices G res.2 q = res.1.1 ∧
      res.1.2.2 = res.1.2.1.map fun idx => (edges.getD idx ((0, 0), (0, 0))).2.2 := by
  intro G c tbl parEdgeSet res
  have hi : verts.idxOf v < verts.length := List.idxOf_lt_length_iff.mpr hv
  have hvi : verts[verts.idxOf v]'hi = v := List.getElem_idxOf hi
  have hspec := multiBFS_spec verts edges roots hnd hedges hroots (verts.idxOf v) hi
  cases hval : tbl[verts.idxOf v]'(by rw [length_multiBFS]; exact hi) with
  | none =>
    exact ((hspec.1.mp hval) (by simpa [G, hvi] using hreach)).elim
  | some entry =>
    rcases entry with ⟨d, h, p⟩
    have hdist : ((d : ℝ) : WithTop ℝ) = distFromSet G c roots.toFinset verts[verts.idxOf v] :=
      (hspec.2 d h p hval).2.1
    have htr := traceBfs_spec verts edges roots hnd hedges hroots (verts.idxOf v) hi d h p hval
    rw [hvi] at hdist htr
    obtain ⟨hr, hlt, hdip, hcost, -, hvseq, hoseq⟩ := htr
    exact ⟨hr, hlt, hdip, by rw [hcost, hdist], hvseq, hoseq⟩

/-- Reconstructed family of pairwise vertex-disjoint shortest-path `PartialArborescence`s defined
by the `multiBFS` parent-pointer table: each root `r ∈ R` owns all reachable vertices `v ∈ verts`
whose `traceBfs` path starts at `r`, together with their `multiBFS` parent edges. -/
theorem multiBFS_arborescence_family (verts : List ℕ) (edges : List WorkEdge) (roots : List ℕ)
    (hnd : verts.Nodup)
    (hedges : ∀ e ∈ edges, e.1.1 ∈ verts ∧ e.1.2 ∈ verts)
    (hroots : ∀ r ∈ roots, r ∈ verts) :
    let G : Graph := ⟨verts, edges.map Prod.fst⟩
    let c := workEdgeCost verts edges
    let R : Finset ℕ := roots.toFinset
    let tbl := multiBFS verts edges roots
    let parEdgeSet := multiBFSParEdgeSet verts G tbl
    ∃ (A : (r : ℕ) → r ∈ R → PartialArborescence G r),
      (∀ r (hr : r ∈ R) v, v ∈ (A r hr).verts ↔
        v ∈ verts ∧ (tbl.getD (verts.idxOf v) none).isSome = true ∧
          (traceBfs verts edges tbl v).2 = r) ∧
      (∀ r (hr : r ∈ R), (A r hr).edges ⊆ parEdgeSet) ∧
      (∀ r₁ (h₁ : r₁ ∈ R) r₂ (h₂ : r₂ ∈ R), r₁ ≠ r₂ →
        Disjoint (A r₁ h₁).verts (A r₂ h₂).verts) ∧
      (∀ r (hr : r ∈ R) v, v ∈ (A r hr).verts →
        ∃ (hp_lt : ∀ idx ∈ (traceBfs verts edges tbl v).1.2.1, idx < G.edges.length),
          let q : List (Fin G.edges.length) :=
            (traceBfs verts edges tbl v).1.2.1.attach.map fun x => ⟨x.1, hp_lt x.1 x.2⟩
          IsDipath G (A r hr).edges r v q ∧ (walkCost c q : WithTop ℝ) = distFromSet G c R v) := by
  intro G c R tbl parEdgeSet
  have hG_len : G.edges.length = edges.length := by simp [G]
  have hspec := multiBFS_spec verts edges roots hnd hedges hroots
  have htr_spec := traceBfs_spec verts edges roots hnd hedges hroots
  -- Helper: any vertex along a `parEdgeSet` walk from `r ∈ R` to `v` has `traceBfs.2 = r`.
  have hroot_of_par_walk : ∀ (r : ℕ) (hr : r ∈ R) (v : ℕ) (q : List (Fin G.edges.length)),
      IsDiwalk G parEdgeSet r v q →
      v ∈ verts ∧ (tbl.getD (verts.idxOf v) none).isSome = true ∧
        (traceBfs verts edges tbl v).2 = r := by
    intro r hr v q hq
    induction q using List.reverseRecOn generalizing v with
    | nil =>
      rw [isDiwalk_nil] at hq; subst hq
      have hv : r ∈ verts := hroots r (List.mem_toFinset.mp hr)
      have hi : verts.idxOf r < verts.length := List.idxOf_lt_length_iff.mpr hv
      have hri : verts[verts.idxOf r]'hi = r := List.getElem_idxOf hi
      cases hval : tbl[verts.idxOf r]'(by rw [length_multiBFS]; exact hi) with
      | none =>
        exact (((hspec _ hi).1.mp hval)
          ⟨r, hr, hri.symm ▸ Reachable.refl G Finset.univ r⟩).elim
      | some entry =>
        rcases entry with ⟨d, h, p⟩
        have hreq := ((hspec _ hi).2 d h p hval).2.2.1 (by rwa [hri])
        obtain ⟨rfl, rfl, rfl⟩ := hreq
        have hfix : ∀ t, (traceBfsStep verts edges tbl)^[t] (([r], ([], [])), r) =
            (([r], ([], [])), r) := by
          intro t
          induction t with
          | zero => rfl
          | succ t iht =>
            rw [Function.iterate_succ_apply', iht]
            dsimp only [traceBfsStep]
            rw [List.getD_eq_getElem _ _ (by rw [length_multiBFS]; exact hi), hval]
            simp
        refine ⟨hv, ?_, ?_⟩
        · rw [List.getD_eq_getElem _ _ (by rw [length_multiBFS]; exact hi), hval]; rfl
        · change ((traceBfsStep verts edges tbl)^[verts.length] (([r], ([], [])), r)).2 = r
          rw [hfix]
    | append_singleton qs e ih =>
      obtain ⟨he_par, he2, hqs⟩ := isDiwalk_append_singleton hq
      set u := (G.edges[e]).1
      obtain ⟨huV, huSome, huRoot⟩ := ih u hqs
      have he_lt : e.val < edges.length := by omega
      have hv : v ∈ verts := by
        have := (hedges edges[e.val] (List.getElem_mem he_lt)).2
        rw [← he2]; simpa [G] using this
      have hi : verts.idxOf v < verts.length := List.idxOf_lt_length_iff.mpr hv
      have hvi : verts[verts.idxOf v]'hi = v := List.getElem_idxOf hi
      simp only [parEdgeSet, Finset.mem_filter, Finset.mem_univ, true_and, he2] at he_par
      cases hval : tbl[verts.idxOf v]'(by simp [tbl, hi]) with
      | none =>
        rw [List.getD_eq_getElem _ _ (by simp [tbl, hi]), hval] at he_par; simp at he_par
      | some entry =>
        rcases entry with ⟨d, h, p⟩
        rw [List.getD_eq_getElem _ _ (by simp [tbl, hi]), hval] at he_par
        simp only [Option.elim_some, decide_eq_true_eq] at he_par
        -- Check `traceBfs` of `v` has root equal to `traceBfs` of `u`!
        have htr_v := htr_spec (verts.idxOf v) hi d h p hval
        rw [hvi] at htr_v
        have hnotRv : v ∉ R := by
          intro hvR
          have hreq := ((hspec _ hi).2 d h p hval).2.2.1 (by rwa [hvi])
          omega
        have hpar_v := ((hspec _ hi).2 d h p hval).2.2.2 (by rwa [hvi])
        obtain ⟨hpm, -, hju, du, hu, pu, hvalu, -, hhu⟩ := hpar_v
        -- Uniqueness of `parEdgeSet` walks? Even easier: `traceBfs` from `v` steps to `u` first!
        have hsrc_u : edges[p].1.1 = u := by
          subst he_par; simp [G, u]
        -- Since `h < verts.length` (from `traceBfs_spec`), stepping `verts.length` times from `v`
        -- takes 1 step to `u` and then `verts.length - 1` steps from `u`, which already reaches
        -- `r` because `hu < h < verts.length` implies `hu ≤ verts.length - 1`!
        have hstep_v : traceBfsStep verts edges tbl (([v], ([], [])), v) =
            (([u, v], ([p], [edges[p].2.2])), u) := by
          dsimp only [traceBfsStep]
          rw [List.getD_eq_getElem _ _ (by simp [tbl, hi]), hval]
          simp [hpm, hsrc_u]
        have hsnd_only : ∀ t (st₁ st₂ : TraceState), st₁.2 = st₂.2 →
            ((traceBfsStep verts edges tbl)^[t] st₁).2 =
            ((traceBfsStep verts edges tbl)^[t] st₂).2 := by
          intro t
          induction t with
          | zero => intro _ _ h; exact h
          | succ t iht =>
            intro st₁ st₂ h
            rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
            apply iht
            dsimp only [traceBfsStep]
            rw [h]
            cases tbl.getD (verts.idxOf st₂.2) none with
            | none => exact h
            | some en => dsimp only [Option.elim_some]; split_ifs <;> simp [h]
        have hroot_fix : ∀ (r' : ℕ), r' ∈ R → ∀ (st : TraceState), st.2 = r' →
            (traceBfsStep verts edges tbl st).2 = r' := by
          intro r' hr' st hst2
          have hr'V : r' ∈ verts := hroots r' (List.mem_toFinset.mp hr')
          have hj' : verts.idxOf r' < verts.length := List.idxOf_lt_length_iff.mpr hr'V
          have hr'j : verts[verts.idxOf r']'hj' = r' := List.getElem_idxOf hj'
          cases hval' : tbl[verts.idxOf r']'(by rw [length_multiBFS]; exact hj') with
          | none =>
            exact (((hspec _ hj').1.mp hval')
              ⟨r', hr', hr'j.symm ▸ Reachable.refl G Finset.univ r'⟩).elim
          | some en' =>
            rcases en' with ⟨d', h', p'⟩
            have hreq' := ((hspec _ hj').2 d' h' p' hval').2.2.1 (by rwa [hr'j])
            dsimp only [traceBfsStep]
            rw [hst2, List.getD_eq_getElem _ _ (by rw [length_multiBFS]; exact hj'), hval']
            simp [hreq'.2.2, hst2]
        have hstep_plus : ((traceBfsStep verts edges tbl)^[verts.length + 1]
            (([v], ([], [])), v)).2 = (traceBfs verts edges tbl v).2 := by
          rw [Function.iterate_succ_apply']
          exact hroot_fix _ htr_v.1 _ rfl
        have hstep_shift : ((traceBfsStep verts edges tbl)^[verts.length + 1]
            (([v], ([], [])), v)).2 = (traceBfs verts edges tbl u).2 := by
          rw [Function.iterate_succ_apply, hstep_v]
          exact hsnd_only verts.length _ _ rfl
        refine ⟨hv, ?_, ?_⟩
        · rw [List.getD_eq_getElem _ _ (by simp [tbl, hi]), hval]; rfl
        · rw [← hstep_plus, hstep_shift, huRoot]
  -- Now construct `A r hr` explicitly!
  let vertsR (r : ℕ) : Finset ℕ :=
    verts.toFinset.filter fun v =>
      (tbl.getD (verts.idxOf v) none).isSome = true ∧ (traceBfs verts edges tbl v).2 = r
  let edgesR (r : ℕ) : Finset (Fin G.edges.length) :=
    parEdgeSet.filter fun e => (G.edges[e]).2 ∈ vertsR r
  refine ⟨fun r hr =>
    { verts := vertsR r
      edges := edgesR r
      verts_sub := fun v hv => by
        have hv' := (Finset.mem_filter.mp hv).1
        simpa [G] using List.mem_toFinset.mp hv'
      root_mem := by
        have h0 := hroot_of_par_walk r hr r [] (by rw [isDiwalk_nil])
        exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h0.1, h0.2.1, h0.2.2⟩
      edges_in := fun e he => by
        obtain ⟨he_par, he_tgt⟩ := Finset.mem_filter.mp he
        refine ⟨?_, he_tgt⟩
        have hvt := (Finset.mem_filter.mp he_tgt)
        have hvV : (G.edges[e]).2 ∈ verts := List.mem_toFinset.mp hvt.1
        have hi : verts.idxOf (G.edges[e]).2 < verts.length := List.idxOf_lt_length_iff.mpr hvV
        have hvi : verts[verts.idxOf (G.edges[e]).2]'hi = (G.edges[e]).2 := List.getElem_idxOf hi
        have he_par' := (Finset.mem_filter.mp he_par).2
        dsimp only at he_par'
        cases hval : tbl[verts.idxOf (G.edges[e]).2]'(by rw [length_multiBFS]; exact hi) with
        | none =>
          rw [List.getD_eq_getElem _ _ (by rw [length_multiBFS]; exact hi), hval] at he_par'
          simp at he_par'
        | some entry =>
          rcases entry with ⟨d, h, p⟩
          rw [List.getD_eq_getElem _ _ (by rw [length_multiBFS]; exact hi), hval] at he_par'
          simp only [Option.elim_some, decide_eq_true_eq] at he_par'
          have hnotRv : (G.edges[e]).2 ∉ R := by
            intro hR
            have hreq := ((hspec _ hi).2 d h p hval).2.2.1 (by rwa [hvi])
            omega
          have hpar_v := ((hspec _ hi).2 d h p hval).2.2.2 (by rwa [hvi])
          obtain ⟨hpm, -, hju, du, hu, pu, hvalu, -, -⟩ := hpar_v
          have hsrc : edges[p].1.1 = (G.edges[e]).1 := by subst he_par'; simp [G]
          have hverts_u : verts[verts.idxOf edges[p].1.1]'hju = (G.edges[e]).1 := by
            rw [List.getElem_idxOf hju, hsrc]
          have htr_u := htr_spec (verts.idxOf edges[p].1.1) hju du hu pu hvalu
          rw [hverts_u] at htr_u
          obtain ⟨hr_u, hlt_u, hdip_u, -, -, -, -⟩ := htr_u
          have hwalk_comb : IsDiwalk G parEdgeSet (traceBfs verts edges tbl (G.edges[e]).1).2
              (G.edges[e]).2
              ((traceBfs verts edges tbl (G.edges[e]).1).1.2.1.attach.map
                (fun x => ⟨x.1, hlt_u x.1 x.2⟩) ++ [e]) :=
            hdip_u.isDiwalk.append (by rw [isDiwalk_cons, isDiwalk_nil]; exact ⟨he_par, rfl, rfl⟩)
          have hrt_eq := (hroot_of_par_walk _ hr_u _ _ hwalk_comb).2.2
          have hr_eq : (traceBfs verts edges tbl (G.edges[e]).1).2 = r := by
            rw [← hrt_eq, hvt.2.2]
          have huV : (G.edges[e]).1 ∈ verts := by rw [← hverts_u]; exact List.getElem_mem hju
          refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr huV, ?_, hr_eq⟩
          have hju' : verts.idxOf (G.edges[e]).1 = verts.idxOf edges[p].1.1 := by rw [hsrc]
          rw [hju', List.getD_eq_getElem _ _ (by rw [length_multiBFS]; exact hju), hvalu]; rfl
      root_indeg_zero := fun e he htgt => by
        obtain ⟨he_par, -⟩ := Finset.mem_filter.mp he
        have hrV : r ∈ verts := hroots r (List.mem_toFinset.mp hr)
        have hi : verts.idxOf r < verts.length := List.idxOf_lt_length_iff.mpr hrV
        have hri : verts[verts.idxOf r]'hi = r := List.getElem_idxOf hi
        have he_par' := (Finset.mem_filter.mp he_par).2
        dsimp only at he_par'
        rw [htgt] at he_par'
        cases hval : tbl[verts.idxOf r]'(by rw [length_multiBFS]; exact hi) with
        | none =>
          rw [List.getD_eq_getElem _ _ (by rw [length_multiBFS]; exact hi), hval] at he_par'
          simp at he_par'
        | some entry =>
          rcases entry with ⟨d, h, p⟩
          rw [List.getD_eq_getElem _ _ (by rw [length_multiBFS]; exact hi), hval] at he_par'
          simp only [Option.elim_some, decide_eq_true_eq] at he_par'
          have hreq := ((hspec _ hi).2 d h p hval).2.2.1 (by rwa [hri])
          omega
      indeg_one := fun v hv hne => by
        have hvt := Finset.mem_filter.mp hv
        have hvV : v ∈ verts := List.mem_toFinset.mp hvt.1
        have hi : verts.idxOf v < verts.length := List.idxOf_lt_length_iff.mpr hvV
        have hvi : verts[verts.idxOf v]'hi = v := List.getElem_idxOf hi
        cases hval : tbl[verts.idxOf v]'(by rw [length_multiBFS]; exact hi) with
        | none =>
          have hsome := hvt.2.1
          rw [List.getD_eq_getElem _ _ (by rw [length_multiBFS]; exact hi), hval] at hsome
          simp at hsome
        | some entry =>
          rcases entry with ⟨d, h, p⟩
          have hnotRv : v ∉ R := by
            intro hvR
            have h0 := hroot_of_par_walk v hvR v [] (by rw [isDiwalk_nil])
            exact hne (h0.2.2.symm.trans hvt.2.2)
          obtain ⟨hpm, htgt, -, -, -, -, -, -, -⟩ :=
            ((hspec _ hi).2 d h p hval).2.2.2 (by rwa [hvi])
          let e0 : Fin G.edges.length := ⟨p, by omega⟩
          have he0_tgt : (G.edges[e0]).2 = v := by simp [G, e0, htgt, hvi]
          have he0_par : e0 ∈ parEdgeSet := by
            simp only [parEdgeSet, Finset.mem_filter, Finset.mem_univ, true_and, he0_tgt]
            rw [List.getD_eq_getElem _ _ (by rw [length_multiBFS]; exact hi), hval]
            simp [e0]
          refine ⟨e0, ⟨Finset.mem_filter.mpr ⟨he0_par, he0_tgt.symm ▸ hv⟩, he0_tgt⟩,
            fun e' ⟨he', he'_tgt⟩ => ?_⟩
          have he'_par := (Finset.mem_filter.mp (Finset.mem_filter.mp he').1).2
          dsimp only at he'_par
          rw [he'_tgt, List.getD_eq_getElem _ _ (by rw [length_multiBFS]; exact hi),
            hval] at he'_par
          simp only [Option.elim_some, decide_eq_true_eq] at he'_par
          exact Fin.ext he'_par.symm
      reachable := fun v hv => by
        have hvt := Finset.mem_filter.mp hv
        have hvV : v ∈ verts := List.mem_toFinset.mp hvt.1
        have hi : verts.idxOf v < verts.length := List.idxOf_lt_length_iff.mpr hvV
        have hvi : verts[verts.idxOf v]'hi = v := List.getElem_idxOf hi
        cases hval : tbl[verts.idxOf v]'(by rw [length_multiBFS]; exact hi) with
        | none =>
          have hsome := hvt.2.1
          rw [List.getD_eq_getElem _ _ (by rw [length_multiBFS]; exact hi), hval] at hsome
          simp at hsome
        | some entry =>
          rcases entry with ⟨d, h, p⟩
          have htr := htr_spec (verts.idxOf v) hi d h p hval
          rw [hvi] at htr
          obtain ⟨-, hlt, hdip, -, -, -, -⟩ := htr
          rw [hvt.2.2] at hdip
          have hsub_walk : ∀ (a b : ℕ) (l : List (Fin G.edges.length)),
              IsDiwalk G parEdgeSet a b l → (∃ q0, IsDiwalk G parEdgeSet r a q0) →
              IsDiwalk G (edgesR r) a b l := by
            intro a b l hl
            induction l generalizing a with
            | nil => intro _; rw [isDiwalk_nil] at hl ⊢; exact hl
            | cons e es ihs =>
              intro ⟨q0, hq0⟩
              rw [isDiwalk_cons] at hl ⊢
              have hq1 : IsDiwalk G parEdgeSet r (G.edges[e]).2 (q0 ++ [e]) :=
                hq0.append (by rw [isDiwalk_cons, isDiwalk_nil]; exact ⟨hl.1, hl.2.1, rfl⟩)
              have h0 := hroot_of_par_walk r hr (G.edges[e]).2 (q0 ++ [e]) hq1
              have he_in : e ∈ edgesR r := Finset.mem_filter.mpr
                ⟨hl.1, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h0.1, h0.2.1, h0.2.2⟩⟩
              exact ⟨he_in, hl.2.1, ihs _ hl.2.2 ⟨q0 ++ [e], hq1⟩⟩
          exact Reachable.of_isDiwalk (hsub_walk r v _ hdip.isDiwalk ⟨[], by rw [isDiwalk_nil]⟩) },
    ?_, ?_, ?_, ?_⟩
  · intro r hr v
    simp only [vertsR, Finset.mem_filter, List.mem_toFinset]
  · intro r hr e he
    exact (Finset.mem_filter.mp he).1
  · intro r₁ h₁ r₂ h₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hne ((Finset.mem_filter.mp hv₁).2.2.symm.trans (Finset.mem_filter.mp hv₂).2.2)
  · intro r hr v hv
    have hvt := Finset.mem_filter.mp hv
    have hvV : v ∈ verts := List.mem_toFinset.mp hvt.1
    have hi : verts.idxOf v < verts.length := List.idxOf_lt_length_iff.mpr hvV
    have hvi : verts[verts.idxOf v]'hi = v := List.getElem_idxOf hi
    cases hval : tbl[verts.idxOf v]'(by rw [length_multiBFS]; exact hi) with
    | none =>
      have hsome := hvt.2.1
      rw [List.getD_eq_getElem _ _ (by rw [length_multiBFS]; exact hi), hval] at hsome
      simp at hsome
    | some entry =>
      rcases entry with ⟨d, h, p⟩
      have htr := htr_spec (verts.idxOf v) hi d h p hval
      have hdist := ((hspec _ hi).2 d h p hval).2.1
      rw [hvi] at htr hdist
      obtain ⟨-, hlt, hdip, hcost, -, -, -⟩ := htr
      rw [hvt.2.2] at hdip
      refine ⟨hlt, IsDipath.mk ?_ hdip.nodup_vertices, by rw [hcost, hdist]⟩
      have hsub_walk : ∀ (a b : ℕ) (l : List (Fin G.edges.length)),
          IsDiwalk G parEdgeSet a b l → (∃ q0, IsDiwalk G parEdgeSet r a q0) →
          IsDiwalk G (edgesR r) a b l := by
        intro a b l hl
        induction l generalizing a with
        | nil => intro _; rw [isDiwalk_nil] at hl ⊢; exact hl
        | cons e es ihs =>
          intro ⟨q0, hq0⟩
          rw [isDiwalk_cons] at hl ⊢
          have hq1 : IsDiwalk G parEdgeSet r (G.edges[e]).2 (q0 ++ [e]) :=
            hq0.append (by rw [isDiwalk_cons, isDiwalk_nil]; exact ⟨hl.1, hl.2.1, rfl⟩)
          have h0 := hroot_of_par_walk r hr (G.edges[e]).2 (q0 ++ [e]) hq1
          have he_in : e ∈ edgesR r := Finset.mem_filter.mpr
            ⟨hl.1, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h0.1, h0.2.1, h0.2.2⟩⟩
          exact ⟨he_in, hl.2.1, ihs _ hl.2.2 ⟨q0 ++ [e], hq1⟩⟩
      exact hsub_walk r v _ hdip.isDiwalk ⟨[], by rw [isDiwalk_nil]⟩

end Papers.arxiv_2302_04747
