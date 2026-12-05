module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiri Chechik, Shay Mozes, Oren Weimann,
   "Õptimal Fault-Tolerant Reachability Labeling in Planar Graphs", arXiv:2307.07222,
   https://arxiv.org/abs/2307.07222. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07222.FinQ

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complete Single-Slice Fault-Tolerant Reachability Labeling (Section 3)

This module assembles Section 3.1 (`f ∉ Q(H_tf)`), Section 3.2 (`f ∈ Q(H_tf)`), leaf pieces, and
edge-reversal symmetry (`G` vs `revDigraph G`) into a complete pure-data polylogarithmic-size
fault-tolerant reachability labeling `SingleSliceLabel` for any triangulated single-slice digraph
`(G, Tri, T, DT)` (`main.tex` lines 210--360).

## Main definitions

* `Papers.arxiv_2307_07222.SingleSliceDirLabel`, `singleSliceDirLabel`, `singleSliceDirQuery`:
  one-sided directed labeling and query handling the WLOG case `H_tf <+: home s`.
* `Papers.arxiv_2307_07222.PlanarTriangulation.rev`, `DipathSpanningTree.rev`, `DecompTree.rev`:
  canonical reversal of the triangulation, spanning tree, and decomposition tree for `revDigraph G`.
* `Papers.arxiv_2307_07222.SingleSliceLabel`, `singleSliceLabel`, `singleSliceQuery`,
  `singleSliceQueryNoFault`: full symmetric single-slice label and queries.

## Main results

* `Papers.arxiv_2307_07222.ftReachable_iff_fNotInQ`: Section 3.1 exact characterization.
* `Papers.arxiv_2307_07222.singleSliceDirQuery_correct`: exact one-sided correctness.
* `Papers.arxiv_2307_07222.singleSliceQuery_correct`: exact single-slice fault-tolerant
  reachability correctness for all `s, t, f : V`.
* `Papers.arxiv_2307_07222.singleSliceQueryNoFault_correct`: exact single-slice non-faulty
  reachability correctness for all `s, t : V`.
* `Papers.arxiv_2307_07222.singleSliceLabel_bounds`: explicit polynomial-in-`DT.depth` list-length
  and value bounds on every field of `singleSliceLabel`.

## References

* Shiri Chechik, Shay Mozes, Oren Weimann,
  *"Õptimal Fault-Tolerant Reachability Labeling in Planar Graphs"*, arXiv:2307.07222 (2023).
-/

public section

namespace Papers.arxiv_2307_07222

open SimpleGraph

section FNotInQ

variable {V : Type*} {G : Digraph V}
variable {Tri : PlanarTriangulation G.toSimpleGraphInclusive} {T : DipathSpanningTree G}

/-- **Section 3.1 exact reduction (`main.tex` L230--241)**: when
`H_tf = commonPrefix (home t) (home f)` is internal, `H_tf <+: home s`, and `H_tf ≠ home f`
(so `f ∉ Q(H_tf)`), let `b_f` be the bit of `home f` at `H_tf.length` and `H := H_tf ++ [!b_f]`.
Then:
1. `H ∈ DT.ancPieces t`, `t ∈ DT.pieceVerts H`, `f ∉ DT.pieceVerts H`;
2. Every `P ∈ DT.bdrySubPaths H` has `f ∉ P.verts` and
   `PathId.bdry H j ∈ DT.relevantPathIds s ∩ DT.relevantPathIds f`;
3. `FTReachable G s t f` holds iff either `ReachableIn G (DT.interior H) s t` OR some
   `P ∈ DT.bdrySubPaths H` satisfies
   `OptLe (P.firstReach ({f}ᶜ) s) (P.lastReach (DT.pieceVerts H) t)`. -/
theorem ftReachable_iff_fNotInQ [Finite V] (DT : DecompTree Tri T Finset.univ)
    {s t f : V}
    {htf : PieceId} (hhtf_eq : htf = commonPrefix (DT.home t) (DT.home f))
    (hs_htf : htf <+: DT.home s) (hf_strict : htf ≠ DT.home f) :
    ∃ (b_f : Bool),
      htf ++ [b_f] <+: DT.home f ∧
      let H := htf ++ [!b_f]
      H ∈ DT.allPieces ∧ H ∈ DT.ancPieces t ∧ f ∉ DT.pieceVerts H ∧
      (∀ j, ∀ hj : j < (DT.bdrySubPaths H).length,
        f ∉ ((DT.bdrySubPaths H)[j]'hj).path.verts ∧
        PathId.bdry H j ∈ DT.relevantPathIds s ∧
        PathId.bdry H j ∈ DT.relevantPathIds f) ∧
      (FTReachable G s t f ↔
        ReachableIn G (DT.interior H : Set V) s t ∨
        ∃ j, ∃ hj : j < (DT.bdrySubPaths H).length,
          OptLe (((DT.bdrySubPaths H)[j]'hj).path.firstReach ({f}ᶜ : Set V) s)
                (((DT.bdrySubPaths H)[j]'hj).path.lastReach (DT.pieceVerts H : Set V) t)) := by
  classical
  have hhtf_f : htf <+: DT.home f := hhtf_eq ▸ commonPrefix_isPrefix_right _ _
  have hhtf_t : htf <+: DT.home t := hhtf_eq ▸ commonPrefix_isPrefix_left _ _
  obtain ⟨b_f, hbf_pre⟩ := exists_child_prefix_of_strictPrefix hhtf_f hf_strict
  have hhtf_all : htf ∈ DT.allPieces := DT.prefix_mem_allPieces hhtf_f (DT.home_mem_allPieces f)
  have hnl : DT.isLeaf htf = false :=
    DT.isLeaf_eq_false_of_child_mem (DT.prefix_mem_allPieces hbf_pre (DT.home_mem_allPieces f))
  set H := htf ++ [!b_f]
  have hH_all : H ∈ DT.allPieces := DT.child_mem_allPieces_of_not_isLeaf hhtf_all hnl (!b_f)
  have hf_notH : f ∉ DT.pieceVerts H :=
    DT.notMem_other_child_of_child_prefix_home hhtf_all hnl hbf_pre
  have hH_anc_t : H ∈ DT.ancPieces t := by
    by_cases ht_eq : htf = DT.home t
    · simpa [H, ht_eq] using DT.child_home_mem_ancPieces (ht_eq ▸ hnl) (!b_f)
    · obtain ⟨b_t, hbt_pre⟩ := exists_child_prefix_of_strictPrefix hhtf_t ht_eq
      have hbt_ne : b_t ≠ b_f := by
        intro heq; subst heq
        have hsub : htf ++ [b_t] <+: commonPrefix (DT.home t) (DT.home f) :=
          isPrefix_commonPrefix_iff.mpr ⟨hbt_pre, hbf_pre⟩
        rw [← hhtf_eq] at hsub
        have := hsub.length_le; simp at this
      have hbt_eq : b_t = !b_f := by cases b_t <;> cases b_f <;> simp_all
      have hH_pre : H <+: DT.home t := by simpa only [H, ← hbt_eq] using hbt_pre
      exact DT.prefix_home_mem_ancPieces hH_pre
  have ht_VH : t ∈ DT.pieceVerts H := (DT.ancPieces_subset_allPieces hH_anc_t).2
  refine ⟨b_f, hbf_pre, hH_all, hH_anc_t, hf_notH, ?_, ?_⟩
  · intro j hj
    refine ⟨fun hfP ↦ hf_notH (DT.mem_bdry_iff.mp
        (((DT.bdrySubPaths H)[j]'hj).subset_bdry f hfP)).1,
      DT.child_bdry_mem_relevantPathIds (DT.prefix_home_mem_ancPieces hs_htf) (!b_f) hj,
      DT.child_bdry_mem_relevantPathIds (DT.prefix_home_mem_ancPieces hhtf_f) (!b_f) hj⟩
  · constructor
    · intro hft
      by_cases hint : ReachableIn G (DT.interior H : Set V) s t
      · exact Or.inl hint
      · right
        obtain ⟨l, hch, hh, hl, hS⟩ := reachableIn_iff_exists_list.mp (ftReachable_iff.mp hft)
        have hne : l ≠ [] := fun h0 ↦ by simp [h0] at hh
        have hlast : l.getLast hne = t := by
          have := List.getLast?_eq_some_getLast hne; rw [hl] at this
          exact Option.some.inj this.symm
        have hex_w : ∃ w ∈ DT.bdry H, FTReachable G s w f ∧
          ReachableIn G (DT.pieceVerts H : Set V) w t := by
          by_cases ht_b : t ∈ DT.bdry H
          · exact ⟨t, ht_b, hft, reachableIn_refl ht_VH⟩
          · have ht_int : t ∈ DT.interior H := DT.mem_interior_iff_notMem_bdry.mpr ⟨ht_VH, ht_b⟩
            have hexit : ∃ k, ∃ hk : k < l.length, l[k]'hk ∉ DT.interior H := by
              by_contra hall
              push Not at hall
              apply hint
              rw [reachableIn_iff_exists_list]
              exact ⟨l, hch, hh, hl, fun x hx ↦ by
                obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx; exact hall k hk⟩
            obtain ⟨k, hk, _, hk_bdry, hafter⟩ :=
              DT.walk_last_entry_mem_bdry hH_all hch hne (hlast.symm ▸ ht_int) hexit
            refine ⟨l[k]'hk, hk_bdry, ?_, ?_⟩
            · rw [ftReachable_iff, reachableIn_iff_exists_list]
              have hlen_t : (l.take (k + 1)).length = k + 1 := by
                rw [List.length_take, Nat.min_eq_left (by omega)]
              refine ⟨l.take (k + 1), ?_, ?_, ?_, fun x hx ↦ hS x (List.mem_of_mem_take hx)⟩
              · rw [List.isChain_iff_getElem] at hch ⊢
                intro m hm; rw [hlen_t] at hm; simp only [List.getElem_take]
                exact hch m (by omega)
              · rw [List.head?_take, ite_eq_right_iff.mpr (fun _ ↦ by omega), hh]
              · rw [List.getLast?_eq_getElem?, hlen_t, Nat.add_sub_cancel,
                  List.getElem?_eq_getElem (by omega : k < (l.take (k + 1)).length),
                  List.getElem_take]
            · rw [reachableIn_iff_exists_list]
              refine ⟨l.drop k, ?_, ?_, ?_, fun x hx ↦ ?_⟩
              · rw [List.isChain_iff_getElem] at hch ⊢
                intro m hm; simp only [List.length_drop] at hm; simp only [List.getElem_drop]
                simpa [Nat.add_assoc] using hch (k + m) (by omega)
              · rw [List.head?_drop, List.getElem?_eq_getElem hk]
              · have hnot : ¬ l.length ≤ k := by omega
                rw [List.getLast?_drop, ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim), hl]
              · obtain ⟨m, hm, hxm⟩ := List.getElem_of_mem hx
                simp only [List.length_drop] at hm; simp only [List.getElem_drop] at hxm
                by_cases hm0 : m = 0
                · subst hm0; rw [← hxm]; simpa using (DT.mem_bdry_iff.mp hk_bdry).1
                · rw [← hxm]
                  exact DT.interior_subset_pieceVerts H (hafter (k + m) (by omega) (by omega))
        obtain ⟨w, hw_b, hsw_ft, hwt_H⟩ := hex_w
        obtain ⟨eb, heb, hw_eb⟩ := (DT.mem_bdry_iff_exists_bdrySubPaths hH_all w).mp hw_b
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem heb
        obtain ⟨iw, hiw, hw_eq⟩ := List.getElem_of_mem hw_eb
        set Pj := ((DT.bdrySubPaths H)[j]'hj).path
        refine ⟨j, hj, ?_⟩
        cases h1 : Pj.firstReach ({f}ᶜ : Set V) s with
        | none =>
          exact ((DirectedPath.firstReach_eq_none_iff.mp h1) iw hiw
            (hw_eq ▸ ftReachable_iff.mp hsw_ft)).elim
        | some i1 =>
          cases h2 : Pj.lastReach (DT.pieceVerts H : Set V) t with
          | none =>
            exact ((DirectedPath.lastReach_eq_none_iff.mp h2) iw hiw (hw_eq ▸ hwt_H)).elim
          | some i2 =>
            have hle1 := (DirectedPath.firstReach_eq_some_iff.mp h1).2.2 iw hiw
              (hw_eq ▸ ftReachable_iff.mp hsw_ft)
            have hle2 := (DirectedPath.lastReach_eq_some_iff.mp h2).2.2 iw hiw (hw_eq ▸ hwt_H)
            exact OptLe_iff.mpr ⟨i1, i2, rfl, rfl, le_trans hle1 hle2⟩
    · rintro (hint | ⟨j, hj, hopt⟩)
      · rw [ftReachable_iff]
        refine hint.mono_set ?_
        intro x hx heq
        exact hf_notH (heq ▸ DT.interior_subset_pieceVerts H hx)
      · set Pj := ((DT.bdrySubPaths H)[j]'hj).path
        have hPj_sub : ∀ x ∈ Pj.verts, x ∈ DT.pieceVerts H := fun x hx ↦
          (DT.mem_bdry_iff.mp (((DT.bdrySubPaths H)[j]'hj).subset_bdry x hx)).1
        obtain ⟨i1, i2, h1, h2, hle⟩ := OptLe_iff.mp hopt
        obtain ⟨hi1, hr1, _⟩ := DirectedPath.firstReach_eq_some_iff.mp h1
        obtain ⟨hi2, hr2, _⟩ := DirectedPath.lastReach_eq_some_iff.mp h2
        have hmid : ReachableIn G ({f}ᶜ : Set V) (Pj.verts[i1]'hi1) (Pj.verts[i2]'hi2) :=
          Pj.reachableIn_of_le hle hi2 fun m hm _ _ (heq : _ = f) ↦
            hf_notH (heq ▸ hPj_sub _ (List.getElem_mem hm))
        have htail : ReachableIn G ({f}ᶜ : Set V) (Pj.verts[i2]'hi2) t := by
          refine hr2.mono_set ?_
          intro x hx heq
          exact hf_notH (heq ▸ hx)
        exact ftReachable_iff.mpr ((hr1.trans hmid).trans htail)

end FNotInQ

section DirectedSliceLabel

variable {V : Type*} {G : Digraph V}
variable {Tri : PlanarTriangulation G.toSimpleGraphInclusive} {T : DipathSpanningTree G}

/-- Pure-data comparison `i + r + 1 ≤ len` for `firstReach` vs reversed `firstReach`
(matching `optLe_first_last_iff_rev`). -/
@[expose] def optRevLeBool (a b : Option ℕ) (len : ℕ) : Bool :=
  match a, b with
  | some i, some r => decide (i + r + 1 ≤ len)
  | _, _ => false

/-- Pure-data one-sided single-slice fault-tolerant reachability label (covering the case
`H_tf <+: home s` of Section 3, `main.tex` L224--360). -/
structure SingleSliceDirLabel where
  /-- Integer identifier of the vertex in this slice. -/
  vertId : ℕ
  /-- Home piece identifier `DT.home v` of the vertex. -/
  homeId : PieceId
  /-- Whether `DT.home v` is a leaf piece of the decomposition tree. -/
  homeIsLeaf : Bool
  /-- Direct FT-reachability table when `homeId` is a leaf (`≤ 9` entries): `(vid s, vid t, b)`. -/
  leafFT : List (ℕ × ℕ × Bool)
  /-- Non-faulty Thorup labels on `DT.interior p` for every `p ∈ weakAncestors (DT.home v)`. -/
  interiorThorup : List (PieceId × ThorupLabel)
  /-- Piece-local last-reachability to boundary subpaths of each `a ∈ DT.ancPiecesList v`:
  `(a, [(k, lastReach)])`. -/
  bdryLastInPiece : List (PieceId × List (ℕ × Option ℕ))
  /-- Forward Corollary 1 source label (`rev = false`). -/
  cor41FwdS : Cor41SLabel
  /-- Forward Corollary 1 fault label (`rev = false`). -/
  cor41FwdF : Cor41FLabel
  /-- Reversed Corollary 1 source label (`rev = true`). -/
  cor41RevS : Cor41SLabel
  /-- Reversed Corollary 1 fault label (`rev = true`). -/
  cor41RevF : Cor41FLabel
  /-- Indexed lengths `(k, len)` of boundary subpaths of `DT.home v`. -/
  homeBdryLens : List (ℕ × ℕ)
  /-- Indexed lengths `(j, len)` of separator paths of `DT.home v`. -/
  homeSepLens : List (ℕ × ℕ)
  /-- Forward separator-path index of `v` in `DT.sepPaths (DT.home v)`. -/
  homeSepIdx : ℕ
  /-- Forward position of `v` along its home separator path. -/
  homeSepPos : ℕ
  /-- Section 4.2 secondary label of `v` on its home separator path. -/
  homeSecLabel : SecondaryVertexLabel
  /-- Section 3.2 entry recovery source label (`rev = false`, `SecondaryVertexLabel` payload). -/
  entryFwdS : EntrySLabel SecondaryVertexLabel
  /-- Section 3.2 entry recovery fault label (`rev = false`, `SecondaryVertexLabel` payload). -/
  entryFwdF : EntryFLabel SecondaryVertexLabel
  /-- Section 3.2 exit recovery source label (`rev = true`, `Unit` payload). -/
  entryRevS : EntrySLabel Unit
  /-- Section 3.2 exit recovery fault label (`rev = true`, `Unit` payload). -/
  entryRevF : EntryFLabel Unit

/-- Construct the one-sided single-slice label `singleSliceDirLabel DT vid v`. -/
noncomputable def singleSliceDirLabel [Fintype V] (DT : DecompTree Tri T Finset.univ)
    (vid : V ≃ Fin (Fintype.card V)) (v : V) : SingleSliceDirLabel := by
  classical
  let h := DT.home v
  let pos := DT.homeSepPos false v
  exact {
    vertId := (vid v).val
    homeId := h
    homeIsLeaf := DT.isLeaf h
    leafFT :=
      if DT.isLeaf h then
        (DT.pieceVerts h).toList.flatMap fun s ↦
          (DT.pieceVerts h).toList.map fun t ↦
            ((vid s).val, (vid t).val, decide (FTReachable G s t v))
      else []
    interiorThorup := (weakAncestors h).map fun p ↦ (p, thorupLabel DT (DT.interior p : Set V) v)
    bdryLastInPiece := (DT.ancPiecesList v).map fun a ↦
      (a, (List.finRange (DT.bdrySubPaths a).length).map fun j ↦
        (j.val, ((DT.bdrySubPaths a)[j.val]'j.isLt).path.lastReach (DT.pieceVerts a : Set V) v))
    cor41FwdS := cor41SLabel DT vid false v
    cor41FwdF := cor41FLabel DT vid false v
    cor41RevS := cor41SLabel DT vid true v
    cor41RevF := cor41FLabel DT vid true v
    homeBdryLens := (List.finRange (DT.bdrySubPaths h).length).map fun k ↦
      (k.val, ((DT.bdrySubPaths h)[k.val]'k.isLt).path.verts.length)
    homeSepLens := (List.finRange (DT.sepPaths h).length).map fun j ↦
      (j.val, ((DT.sepPaths h)[j.val]'j.isLt).path.verts.length)
    homeSepIdx := pos.1
    homeSepPos := pos.2
    homeSecLabel := DT.secLabelOf h pos.1 pos.2
    entryFwdS := entrySLabel DT vid false DT.secLabelOf v
    entryFwdF := entryFLabel DT vid false DT.secLabelOf v
    entryRevS := entrySLabel DT vid true (fun _ _ _ ↦ ()) v
    entryRevF := entryFLabel DT vid true (fun _ _ _ ↦ ()) v }

/-- Pure-data non-faulty reachability query strictly inside `DT.interior p`. -/
@[expose] def interiorThorupQuery (ls lt : SingleSliceDirLabel) (p : PieceId) : Bool :=
  match ls.interiorThorup.find? fun e ↦ e.1 == p, lt.interiorThorup.find? fun e ↦ e.1 == p with
  | some (_, ts), some (_, tt) => thorupQuery ts tt
  | _, _ => false

/-- Pure-data one-sided single-slice fault-tolerant reachability query (`H_tf <+: home s`). -/
@[expose] def singleSliceDirQuery (ls lt lf : SingleSliceDirLabel) : Bool :=
  if ls.vertId == lf.vertId || lt.vertId == lf.vertId then false
  else if ls.vertId == lt.vertId then true
  else
    let htf := commonPrefix lt.homeId lf.homeId
    if htf == lf.homeId && lf.homeIsLeaf then
      ((lf.leafFT.find? fun e ↦ e.1 == ls.vertId && e.2.1 == lt.vertId).map
        fun e ↦ e.2.2).getD false
    else if htf.length < lf.homeId.length then
      -- Section 3.1 (`f ∉ Q(H_tf)`)
      let b_f := lf.homeId.getD htf.length false
      let H := htf ++ [!b_f]
      if interiorThorupQuery ls lt H then true
      else
        match lt.bdryLastInPiece.find? fun e ↦ e.1 == H with
        | none => false
        | some (_, lasts) =>
          lasts.any fun jl ↦
            optLeBool (cor41Query ls.cor41FwdS lf.cor41FwdF (.bdry H jl.1)) jl.2
    else
      -- Section 3.2 (`f ∈ Q(H_tf)`, internal `htf = DT.home f`)
      let cBdry := lf.homeBdryLens.any fun kl ↦
        optRevLeBool (cor41Query ls.cor41FwdS lf.cor41FwdF (.bdry htf kl.1))
          (cor41Query lt.cor41RevS lf.cor41RevF (.bdry htf kl.1)) kl.2
      let cSep := lf.homeSepLens.any fun jl ↦
        (jl.1 != lf.homeSepIdx) &&
          optRevLeBool (cor41Query ls.cor41FwdS lf.cor41FwdF (.sep htf jl.1))
            (cor41Query lt.cor41RevS lf.cor41RevF (.sep htf jl.1)) jl.2
      let cChild := interiorThorupQuery ls lt (htf ++ [true]) ||
        interiorThorupQuery ls lt (htf ++ [false])
      let bCands : Option (ℕ × SecondaryVertexLabel) × Option (ℕ × SecondaryVertexLabel) :=
        if ls.homeId == htf then
          if ls.homeSepIdx == lf.homeSepIdx then (some (ls.homeSepPos, ls.homeSecLabel), none)
          else (none, none)
        else if htf.length < ls.homeId.length then
          entryQuery ls.entryFwdS lf.entryFwdF (ls.homeId.getD htf.length false)
        else (none, none)
      let eCands : Option ℕ × Option ℕ :=
        if lt.homeId == htf then
          if lt.homeSepIdx == lf.homeSepIdx then (some lt.homeSepPos, none)
          else (none, none)
        else if htf.length < lt.homeId.length then
          let L := ((lf.homeSepLens.find? fun x ↦ x.1 == lf.homeSepIdx).map Prod.snd).getD 0
          let r := entryQuery lt.entryRevS lf.entryRevF (lt.homeId.getD htf.length false)
          (r.2.map fun x ↦ L - 1 - x.1, r.1.map fun x ↦ L - 1 - x.1)
        else (none, none)
      let cSec :=
        checkSecPair lf.homeSepPos lf.homeSecLabel bCands.1 eCands.1 ||
        checkSecPair lf.homeSepPos lf.homeSecLabel bCands.1 eCands.2 ||
        checkSecPair lf.homeSepPos lf.homeSecLabel bCands.2 eCands.1 ||
        checkSecPair lf.homeSepPos lf.homeSecLabel bCands.2 eCands.2
      cBdry || cSep || cChild || cSec

private lemma bool_or4_iff {a b c d : Bool} {P Q R S : Prop}
    (ha : a = true ↔ P) (hb : b = true ↔ Q) (hc : c = true ↔ R) (hd : d = true ↔ S) :
    (a || b || c || d) = true ↔ P ∨ Q ∨ R ∨ S := by
  simp only [Bool.or_eq_true, ha, hb, hc, hd, or_assoc]

private lemma find?_map_fst_eq {α β : Type*} [BEq α] [LawfulBEq α]
    (l : List α) (f : α → β) (a : α) :
    (l.map fun x ↦ (x, f x)).find? (fun e ↦ e.1 == a) =
      if a ∈ l then some (a, f a) else none := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.find?_cons, List.mem_cons]
    by_cases h : x = a
    · subst h; simp
    · have hbeq : (x == a) = false := beq_false_of_ne h
      have hne : a ≠ x := Ne.symm h
      simp only [hbeq, ih, List.mem_cons, hne, false_or]

private lemma interiorThorupQuery_eq_true_iff [Fintype V] (DT : DecompTree Tri T Finset.univ)
    (vid : V ≃ Fin (Fintype.card V)) {p : PieceId} (hp : p ∈ DT.allPieces) (s t : V) :
    interiorThorupQuery (singleSliceDirLabel DT vid s) (singleSliceDirLabel DT vid t) p = true ↔
      ReachableIn G (DT.interior p : Set V) s t := by
  dsimp only [interiorThorupQuery, singleSliceDirLabel]
  rw [find?_map_fst_eq, find?_map_fst_eq]
  simp only [mem_weakAncestors_iff]
  by_cases hs : p <+: DT.home s
  · by_cases ht : p <+: DT.home t
    · simp only [hs, ht, ↓reduceIte]
      exact thorupQuery_interior_correct DT hp s t
    · simp only [hs, ht, ↓reduceIte, Bool.false_eq_true, false_iff]
      intro hr; exact ht (DT.prefix_home_of_mem_interior hp hr.right_mem)
  · simp only [hs, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro hr; exact hs (DT.prefix_home_of_mem_interior hp hr.left_mem)

/-- **Exact correctness of `singleSliceDirQuery`** whenever
`commonPrefix (DT.home t) (DT.home f) <+: DT.home s`. -/
theorem singleSliceDirQuery_correct [Fintype V] (DT : DecompTree Tri T Finset.univ)
    (vid : V ≃ Fin (Fintype.card V)) {s t f : V}
    (hs_pre : commonPrefix (DT.home t) (DT.home f) <+: DT.home s) :
    singleSliceDirQuery (singleSliceDirLabel DT vid s) (singleSliceDirLabel DT vid t)
      (singleSliceDirLabel DT vid f) = true ↔ FTReachable G s t f := by
  classical
  dsimp only [singleSliceDirQuery]
  by_cases hsf : s = f
  · subst hsf
    simp only [singleSliceDirLabel, beq_self_eq_true, Bool.true_or, ↓reduceIte, Bool.false_eq_true,
      false_iff]
    intro hr; exact (ftReachable_iff.mp hr).left_mem rfl
  by_cases htf_ne : t = f
  · subst htf_ne
    simp only [singleSliceDirLabel, beq_self_eq_true, Bool.or_true, ↓reduceIte, Bool.false_eq_true,
      false_iff]
    intro hr; exact (ftReachable_iff.mp hr).right_mem rfl
  have hsf_vid : ((vid s).val == (vid f).val) = false :=
    beq_false_of_ne fun h ↦ hsf (vid.injective (Fin.ext h))
  have htf_vid : ((vid t).val == (vid f).val) = false :=
    beq_false_of_ne fun h ↦ htf_ne (vid.injective (Fin.ext h))
  change (if ((vid s).val == (vid f).val || (vid t).val == (vid f).val) = true then false
    else _) = true ↔ _
  rw [hsf_vid, htf_vid]
  simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  by_cases hst : s = t
  · subst hst
    simp only [singleSliceDirLabel, beq_self_eq_true, ↓reduceIte, true_iff]
    exact ftReachable_iff.mpr (reachableIn_refl hsf)
  have hst_vid : ((vid s).val == (vid t).val) = false :=
    beq_false_of_ne fun h ↦ hst (vid.injective (Fin.ext h))
  change (if ((vid s).val == (vid t).val) = true then true else _) = true ↔ _
  rw [hst_vid]; simp only [Bool.false_eq_true, ↓reduceIte]
  set htf := commonPrefix (DT.home t) (DT.home f) with hhtf_eq
  have hhtf_f : htf <+: DT.home f := commonPrefix_isPrefix_right _ _
  have hhtf_t : htf <+: DT.home t := commonPrefix_isPrefix_left _ _
  by_cases hleaf : htf = DT.home f ∧ DT.isLeaf (DT.home f) = true
  · -- Leaf case: `home s = home t = home f = htf`, look up directly in `leafFT`!
    obtain ⟨hfeq, hfl⟩ := hleaf
    have hcond : (htf == DT.home f && DT.isLeaf (DT.home f)) = true := by simp [hfeq, hfl]
    change (if (htf == DT.home f && DT.isLeaf (DT.home f)) = true then _ else _) = true ↔ _
    rw [hcond]; simp only [↓reduceIte]
    have hhome_eq : ∀ u : V, DT.home f <+: DT.home u → u ∈ DT.pieceVerts (DT.home f) := by
      intro u hu
      have hfu : DT.home u = DT.home f := by
        by_contra hne
        obtain ⟨b, hb⟩ := exists_child_prefix_of_strictPrefix hu (Ne.symm hne)
        have hch := DT.prefix_mem_allPieces hb (DT.home_mem_allPieces u)
        exact Bool.false_ne_true ((DT.isLeaf_eq_false_of_child_mem hch).symm.trans hfl)
      exact DT.interior_subset_pieceVerts _
        (DT.sepVerts_subset_interior _ (hfu ▸ DT.mem_sepVerts_home u))
    have hs_in : s ∈ DT.pieceVerts (DT.home f) := hhome_eq s (hfeq ▸ hs_pre)
    have ht_in : t ∈ DT.pieceVerts (DT.home f) := hhome_eq t (hfeq ▸ hhtf_t)
    have hmem : ((vid s).val, (vid t).val, decide (FTReachable G s t f)) ∈
        (singleSliceDirLabel DT vid f).leafFT := by
      simp only [singleSliceDirLabel, hfl, ↓reduceIte, List.mem_flatMap, Finset.mem_toList,
        List.mem_map]
      exact ⟨s, hs_in, t, ht_in, rfl⟩
    cases hfnd : (singleSliceDirLabel DT vid f).leafFT.find?
        (fun e ↦ e.1 == (vid s).val && e.2.1 == (vid t).val) with
    | none =>
      have := List.find?_eq_none.mp hfnd _ hmem; simp at this
    | some e =>
      have he_mem := List.mem_of_find?_eq_some hfnd
      have he_pred := List.find?_some hfnd
      simp only [Bool.and_eq_true, beq_iff_eq] at he_pred
      simp only [singleSliceDirLabel, hfl, ↓reduceIte, List.mem_flatMap, Finset.mem_toList,
        List.mem_map] at he_mem
      obtain ⟨s', _, t', _, hmap⟩ := he_mem
      have hs' : s' = s := vid.injective (Fin.ext ((congrArg Prod.fst hmap).trans he_pred.1))
      have ht' : t' = t := vid.injective (Fin.ext ((congrArg (fun x ↦ x.2.1) hmap).trans he_pred.2))
      subst s'; subst t'
      have hres : e.2.2 = decide (FTReachable G s t f) := (congrArg (fun x ↦ x.2.2) hmap).symm
      change ((Option.map (fun e ↦ e.2.2)
          ((singleSliceDirLabel DT vid f).leafFT.find?
            fun e ↦ e.1 == (vid s).val && e.2.1 == (vid t).val)).getD false) = true ↔ _
      rw [hfnd, Option.map_some, Option.getD_some, hres, decide_eq_true_iff]
  · -- Non-leaf case!
    have hcond_f : (htf == DT.home f && DT.isLeaf (DT.home f)) = false := by
      rw [Bool.and_eq_false_iff]; by_cases h1 : htf = DT.home f
      · right; exact Bool.eq_false_iff.mpr fun h2 ↦ hleaf ⟨h1, h2⟩
      · left; exact beq_false_of_ne h1
    change (if (htf == DT.home f && DT.isLeaf (DT.home f)) = true then _ else _) = true ↔ _
    rw [hcond_f]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : htf.length < (DT.home f).length
    · -- Section 3.1 (`f ∉ Q(H_tf)`)
      have hf_ne : htf ≠ DT.home f := fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt
      obtain ⟨b_f, hbf_pre, hH_all, hH_anc_t, _, hbdry_info, hchar⟩ :=
        ftReachable_iff_fNotInQ DT hhtf_eq hs_pre hf_ne
      have hget_bf : (DT.home f).getD htf.length false = b_f := by
        obtain ⟨tail, htail⟩ := hbf_pre
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        have : (DT.home f)[htf.length]'hlt = (htf ++ [b_f] ++ tail)[htf.length]'(by
            rw [htail]; exact hlt) := by congr 1; exact htail.symm
        simpa [List.append_assoc] using this
      set H := htf ++ [!b_f]
      rw [hchar]
      have hhome_t : (singleSliceDirLabel DT vid t).homeId = DT.home t := rfl
      have hhome_f : (singleSliceDirLabel DT vid f).homeId = DT.home f := rfl
      change (if htf.length < (DT.home f).length then _ else _) = true ↔ _
      simp only [hlt, ↓reduceIte, hhome_t, hhome_f]
      change (if interiorThorupQuery (singleSliceDirLabel DT vid s)
          (singleSliceDirLabel DT vid t) (htf ++ [!(DT.home f).getD htf.length false]) = true
        then true else _) = true ↔ _
      rw [hget_bf]
      change (if interiorThorupQuery (singleSliceDirLabel DT vid s)
          (singleSliceDirLabel DT vid t) H = true then true else _) = true ↔ _
      by_cases hint : ReachableIn G (DT.interior H : Set V) s t
      · have hint_b : interiorThorupQuery (singleSliceDirLabel DT vid s)
            (singleSliceDirLabel DT vid t) H = true :=
          (interiorThorupQuery_eq_true_iff DT vid hH_all s t).mpr hint
        simp [hint, hint_b]
      · have hint_b : interiorThorupQuery (singleSliceDirLabel DT vid s)
            (singleSliceDirLabel DT vid t) H = false :=
          Bool.eq_false_iff.mpr fun h ↦
            hint ((interiorThorupQuery_eq_true_iff DT vid hH_all s t).mp h)
        rw [hint_b]
        simp only [hint, false_or, Bool.false_eq_true, ↓reduceIte]
        have hfind_t : (singleSliceDirLabel DT vid t).bdryLastInPiece.find? (fun e ↦ e.1 == H) =
            some (H, (List.finRange (DT.bdrySubPaths H).length).map fun j ↦
              (j.val, ((DT.bdrySubPaths H)[j.val]'j.isLt).path.lastReach
                (DT.pieceVerts H : Set V) t)) := by
          dsimp only [singleSliceDirLabel]
          rw [find?_map_fst_eq, ite_eq_left_iff.mpr fun h ↦
            (h (DT.mem_ancPieces_iff_mem_ancPiecesList.mp hH_anc_t)).elim]
        change (match (singleSliceDirLabel DT vid t).bdryLastInPiece.find? (fun e ↦ e.1 == H) with
          | none => false
          | some (_, lasts) => lasts.any fun jl ↦
              optLeBool (cor41Query (cor41SLabel DT vid false s) (cor41FLabel DT vid false f)
                (.bdry H jl.1)) jl.2) = true ↔ _
        rw [hfind_t]
        simp only [List.any_eq_true, List.mem_map, List.mem_finRange, true_and]
        constructor
        · rintro ⟨_, ⟨⟨j, hj⟩, rfl⟩, hopt⟩
          have hres := DT.resolvePath_bdry hj
          have hc41 := cor41Query_correct DT vid false hres (hbdry_info j hj).2.1
            (hbdry_info j hj).2.2
          rw [dirPath_firstReach_false] at hc41
          rw [hc41, optLeBool_eq_true_iff] at hopt
          exact ⟨j, hj, hopt⟩
        · rintro ⟨j, hj, hopt⟩
          refine ⟨(j, ((DT.bdrySubPaths H)[j]'hj).path.lastReach (DT.pieceVerts H : Set V) t),
            ⟨⟨j, hj⟩, rfl⟩, ?_⟩
          have hres := DT.resolvePath_bdry hj
          have hc41 := cor41Query_correct DT vid false hres (hbdry_info j hj).2.1
            (hbdry_info j hj).2.2
          rw [dirPath_firstReach_false] at hc41
          rwa [hc41, optLeBool_eq_true_iff]
    · -- Section 3.2 (`f ∈ Q(H_tf)`, internal `htf = DT.home f`)
      have hfeq : htf = DT.home f :=
        List.IsPrefix.eq_of_length hhtf_f (le_antisymm hhtf_f.length_le (by omega))
      have hnl : DT.isLeaf (DT.home f) = false :=
        Bool.eq_false_iff.mpr fun hl ↦ hleaf ⟨hfeq, hl⟩
      have hs_pre' : DT.home f <+: DT.home s := hfeq ▸ hs_pre
      have ht_pre' : DT.home f <+: DT.home t := hfeq ▸ hhtf_t
      have hhtf_all : DT.home f ∈ DT.allPieces := DT.home_mem_allPieces f
      have hcb_T : DT.home f ++ [true] ∈ DT.allPieces :=
        DT.child_mem_allPieces_of_not_isLeaf hhtf_all hnl true
      have hcb_F : DT.home f ++ [false] ∈ DT.allPieces :=
        DT.child_mem_allPieces_of_not_isLeaf hhtf_all hnl false
      change (if htf.length < (DT.home f).length then _ else _) = true ↔ _
      simp only [hlt, ↓reduceIte]
      have hchar := ftReachable_iff_fInQ DT hnl hs_pre' ht_pre' hsf htf_ne
      dsimp only at hchar
      rw [hchar]
      let j := (DT.homeSepPos false f).1
      let fi := (DT.homeSepPos false f).2
      have hj : j < (DT.sepPaths (DT.home f)).length := (DT.homeSepPos_spec false f).choose
      have hanc_s : DT.home f ∈ DT.ancPieces s := DT.prefix_home_mem_ancPieces hs_pre'
      have hanc_t : DT.home f ∈ DT.ancPieces t := DT.prefix_home_mem_ancPieces ht_pre'
      have hanc_f : DT.home f ∈ DT.ancPieces f := DT.prefix_home_mem_ancPieces List.prefix_rfl
      -- Match each of the 4 disjuncts!
      have hcBdry_iff :
          ((singleSliceDirLabel DT vid f).homeBdryLens.any fun kl ↦
            optRevLeBool (cor41Query (cor41SLabel DT vid false s) (cor41FLabel DT vid false f)
                (.bdry htf kl.1))
              (cor41Query (cor41SLabel DT vid true t) (cor41FLabel DT vid true f)
                (.bdry htf kl.1)) kl.2) = true ↔
          ∃ k, ∃ hk : k < (DT.bdrySubPaths (DT.home f)).length,
            OptLe (((DT.bdrySubPaths (DT.home f))[k]'hk).path.firstReach ({f}ᶜ : Set V) s)
                  (((DT.bdrySubPaths (DT.home f))[k]'hk).path.lastReach ({f}ᶜ : Set V) t) := by
        simp only [singleSliceDirLabel, List.any_eq_true, List.mem_map, List.mem_finRange,
          true_and, hfeq]
        constructor
        · rintro ⟨_, ⟨⟨k, hk⟩, rfl⟩, hopt⟩
          have hres := DT.resolvePath_bdry hk
          rw [cor41Query_correct DT vid false hres (DT.bdry_mem_relevantPathIds hanc_s hk)
                (DT.bdry_mem_relevantPathIds hanc_f hk),
              cor41Query_correct DT vid true hres (DT.bdry_mem_relevantPathIds hanc_t hk)
                (DT.bdry_mem_relevantPathIds hanc_f hk),
              dirPath_firstReach_false, dirPath_firstReach_true] at hopt
          dsimp only [optRevLeBool] at hopt
          exact ⟨k, hk, (optLe_first_last_iff_rev _).mpr hopt⟩
        · rintro ⟨k, hk, hopt⟩
          refine ⟨(k, ((DT.bdrySubPaths (DT.home f))[k]'hk).path.verts.length), ⟨⟨k, hk⟩, rfl⟩, ?_⟩
          have hres := DT.resolvePath_bdry hk
          rw [cor41Query_correct DT vid false hres (DT.bdry_mem_relevantPathIds hanc_s hk)
                (DT.bdry_mem_relevantPathIds hanc_f hk),
              cor41Query_correct DT vid true hres (DT.bdry_mem_relevantPathIds hanc_t hk)
                (DT.bdry_mem_relevantPathIds hanc_f hk),
              dirPath_firstReach_false, dirPath_firstReach_true]
          dsimp only [optRevLeBool]
          exact (optLe_first_last_iff_rev _).mp hopt
      have hcSep_iff :
          ((singleSliceDirLabel DT vid f).homeSepLens.any fun jl ↦
            (jl.1 != (DT.homeSepPos false f).1) &&
              optRevLeBool (cor41Query (cor41SLabel DT vid false s) (cor41FLabel DT vid false f)
                  (.sep htf jl.1))
                (cor41Query (cor41SLabel DT vid true t) (cor41FLabel DT vid true f)
                  (.sep htf jl.1)) jl.2) = true ↔
          ∃ j', ∃ hj' : j' < (DT.sepPaths (DT.home f)).length, j' ≠ j ∧
            OptLe (((DT.sepPaths (DT.home f))[j']'hj').path.firstReach ({f}ᶜ : Set V) s)
                  (((DT.sepPaths (DT.home f))[j']'hj').path.lastReach ({f}ᶜ : Set V) t) := by
        simp only [singleSliceDirLabel, List.any_eq_true, List.mem_map, List.mem_finRange,
          true_and, Bool.and_eq_true, bne_iff_ne, hfeq]
        constructor
        · rintro ⟨_, ⟨⟨j', hj'⟩, rfl⟩, hne, hopt⟩
          have hres := DT.resolvePath_sep hj'
          rw [cor41Query_correct DT vid false hres (DT.sep_mem_relevantPathIds hanc_s hj')
                (DT.sep_mem_relevantPathIds hanc_f hj'),
              cor41Query_correct DT vid true hres (DT.sep_mem_relevantPathIds hanc_t hj')
                (DT.sep_mem_relevantPathIds hanc_f hj'),
              dirPath_firstReach_false, dirPath_firstReach_true] at hopt
          dsimp only [optRevLeBool] at hopt
          exact ⟨j', hj', hne, (optLe_first_last_iff_rev _).mpr hopt⟩
        · rintro ⟨j', hj', hne, hopt⟩
          refine ⟨(j', ((DT.sepPaths (DT.home f))[j']'hj').path.verts.length), ⟨⟨j', hj'⟩, rfl⟩,
            hne, ?_⟩
          have hres := DT.resolvePath_sep hj'
          rw [cor41Query_correct DT vid false hres (DT.sep_mem_relevantPathIds hanc_s hj')
                (DT.sep_mem_relevantPathIds hanc_f hj'),
              cor41Query_correct DT vid true hres (DT.sep_mem_relevantPathIds hanc_t hj')
                (DT.sep_mem_relevantPathIds hanc_f hj'),
              dirPath_firstReach_false, dirPath_firstReach_true]
          dsimp only [optRevLeBool]
          exact (optLe_first_last_iff_rev _).mp hopt
      have hcChild_iff :
          (interiorThorupQuery (singleSliceDirLabel DT vid s) (singleSliceDirLabel DT vid t)
              (htf ++ [true]) ||
           interiorThorupQuery (singleSliceDirLabel DT vid s) (singleSliceDirLabel DT vid t)
              (htf ++ [false])) = true ↔
          ∃ b : Bool, ReachableIn G (DT.interior (DT.home f ++ [b]) : Set V) s t := by
        rw [hfeq, Bool.or_eq_true, interiorThorupQuery_eq_true_iff DT vid hcb_T s t,
          interiorThorupQuery_eq_true_iff DT vid hcb_F s t]
        exact ⟨fun h ↦ h.elim (fun hT ↦ ⟨true, hT⟩) (fun hF ↦ ⟨false, hF⟩),
          fun ⟨b, hb⟩ ↦ by cases b <;> [exact Or.inr hb; exact Or.inl hb]⟩
      -- Show computed `bCands` equals `fInQEntryCands DT s f` and `eCands` equals `fInQExitCands`!
      have hbCands_eq :
          (if (DT.home s == htf) = true then
            if ((DT.homeSepPos false s).1 == (DT.homeSepPos false f).1) = true then
              (some ((DT.homeSepPos false s).2,
                DT.secLabelOf (DT.home s) (DT.homeSepPos false s).1 (DT.homeSepPos false s).2),
                none)
            else (none, none)
          else if htf.length < (DT.home s).length then
            entryQuery (entrySLabel DT vid false DT.secLabelOf s)
              (entryFLabel DT vid false DT.secLabelOf f) ((DT.home s).getD htf.length false)
          else (none, none)) = fInQEntryCands DT s f := by
        rw [hfeq, fInQEntryCands_eq]; dsimp only
        by_cases hseq : DT.home s = DT.home f
        · simp only [hseq, beq_self_eq_true, ↓reduceIte]
          by_cases hjs : (DT.homeSepPos false s).1 = (DT.homeSepPos false f).1
          · simp [hjs]
          · simp [beq_false_of_ne hjs, hjs]
        · have hlen_s : (DT.home f).length < (DT.home s).length :=
            lt_of_le_of_ne hs_pre'.length_le fun heq ↦
              hseq (List.IsPrefix.eq_of_length hs_pre' heq).symm
          have hget_s : (DT.home s).getD (DT.home f).length false =
              (DT.home s)[(DT.home f).length]'hlen_s := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_s, Option.getD_some]
          have hs_child : DT.home f ++ [(DT.home s)[(DT.home f).length]'hlen_s] <+: DT.home s := by
            obtain ⟨tail, htail⟩ := hs_pre'
            cases tail with
            | nil => simp only [List.append_nil] at htail; exact (hseq htail.symm).elim
            | cons c cs =>
              have hc : c = (DT.home s)[(DT.home f).length]'hlen_s := by simp [← htail]
              exact ⟨cs, by simpa [hc] using htail⟩
          have hs_U := DT.mem_interior_of_prefix_home hs_child
          simp only [beq_false_of_ne hseq, hseq, Bool.false_eq_true, ↓reduceIte, hlen_s, hget_s,
            ↓reduceDIte]
          obtain ⟨h1, h2⟩ := entryQuery_correct DT vid false DT.secLabelOf hnl hs_U
          exact Prod.ext h1 h2
      have heCands_eq :
          (if (DT.home t == htf) = true then
            if ((DT.homeSepPos false t).1 == (DT.homeSepPos false f).1) = true then
              (some (DT.homeSepPos false t).2, none)
            else (none, none)
          else if htf.length < (DT.home t).length then
            let L := (((singleSliceDirLabel DT vid f).homeSepLens.find?
              fun x ↦ x.1 == (DT.homeSepPos false f).1).map Prod.snd).getD 0
            let r := entryQuery (entrySLabel DT vid true (fun _ _ _ ↦ ()) t)
              (entryFLabel DT vid true (fun _ _ _ ↦ ()) f) ((DT.home t).getD htf.length false)
            (r.2.map fun x ↦ L - 1 - x.1, r.1.map fun x ↦ L - 1 - x.1)
          else (none, none)) = fInQExitCands DT t f := by
        rw [hfeq, fInQExitCands_eq]; dsimp only
        by_cases hteq : DT.home t = DT.home f
        · simp only [hteq, beq_self_eq_true, ↓reduceIte]
          by_cases hjt : (DT.homeSepPos false t).1 = (DT.homeSepPos false f).1
          · simp [hjt]
          · simp [beq_false_of_ne hjt, hjt]
        · have hlen_t : (DT.home f).length < (DT.home t).length :=
            lt_of_le_of_ne ht_pre'.length_le fun heq ↦
              hteq (List.IsPrefix.eq_of_length ht_pre' heq).symm
          have hget_t : (DT.home t).getD (DT.home f).length false =
              (DT.home t)[(DT.home f).length]'hlen_t := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_t, Option.getD_some]
          have ht_child : DT.home f ++ [(DT.home t)[(DT.home f).length]'hlen_t] <+: DT.home t := by
            obtain ⟨tail, htail⟩ := ht_pre'
            cases tail with
            | nil => simp only [List.append_nil] at htail; exact (hteq htail.symm).elim
            | cons c cs =>
              have hc : c = (DT.home t)[(DT.home f).length]'hlen_t := by simp [← htail]
              exact ⟨cs, by simpa [hc] using htail⟩
          have ht_U := DT.mem_interior_of_prefix_home ht_child
          have hL_eq : (((singleSliceDirLabel DT vid f).homeSepLens.find?
              fun x ↦ x.1 == (DT.homeSepPos false f).1).map Prod.snd).getD 0 =
              ((DT.sepPaths (DT.home f))[j]'hj).path.verts.length := by
            dsimp only [singleSliceDirLabel]
            have hmem : (j, ((DT.sepPaths (DT.home f))[j]'hj).path.verts.length) ∈
                (List.finRange (DT.sepPaths (DT.home f)).length).map fun k ↦
                  (k.val, ((DT.sepPaths (DT.home f))[k.val]'k.isLt).path.verts.length) :=
              List.mem_map.mpr ⟨⟨j, hj⟩, List.mem_finRange _, rfl⟩
            cases hfnd : ((List.finRange (DT.sepPaths (DT.home f)).length).map fun k ↦
                (k.val, ((DT.sepPaths (DT.home f))[k.val]'k.isLt).path.verts.length)).find?
                (fun x ↦ x.1 == j) with
            | none => have := List.find?_eq_none.mp hfnd _ hmem; simp at this
            | some x =>
              obtain ⟨⟨k, hk⟩, _, hx⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hfnd)
              have hx1 : x.1 = j := by simpa using List.find?_some hfnd
              have hkj : k = j := (congrArg Prod.fst hx).trans hx1
              subst hkj; rw [← hx]; rfl
          simp only [beq_false_of_ne hteq, hteq, Bool.false_eq_true, ↓reduceIte, hlen_t, hget_t,
            ↓reduceDIte, hL_eq]
          obtain ⟨h1, h2⟩ := entryQuery_correct DT vid true (fun _ _ _ ↦ ()) hnl ht_U
          have hj_rev : (DT.homeSepPos true f).1 = j := (DT.homeSepPos_rev_eq f).1
          have hP_cast : ∀ (a b : ℕ) (_ : a = b) (ha : a < (DT.sepPaths (DT.home f)).length)
              (hb : b < (DT.sepPaths (DT.home f)).length),
              ((DT.sepPaths (DT.home f))[a]'ha).path = ((DT.sepPaths (DT.home f))[b]'hb).path := by
            rintro a _ rfl _ _; rfl
          have hP_eq := hP_cast _ _ hj_rev (DT.homeSepPos_spec true f).choose hj
          rw [hP_eq] at h1 h2
          apply Prod.ext
          · dsimp only; rw [h2, Option.map_map]; rfl
          · dsimp only; rw [h1]
            cases firstIntDisj (dirDigraph G true)
                (DT.interior (DT.home f ++ [(DT.home t)[(DT.home f).length]'hlen_t]) : Set V) t
                (dirPath ((DT.sepPaths (DT.home f))[j]'hj).path true) with
            | none => rfl
            | some r => dsimp only; split_ifs <;> rfl
      have hcSec_iff :
          (let bCands :=
            if (DT.home s == htf) = true then
              if ((DT.homeSepPos false s).1 == (DT.homeSepPos false f).1) = true then
                (some ((DT.homeSepPos false s).2,
                  DT.secLabelOf (DT.home s) (DT.homeSepPos false s).1 (DT.homeSepPos false s).2),
                  none)
              else (none, none)
            else if htf.length < (DT.home s).length then
              entryQuery (entrySLabel DT vid false DT.secLabelOf s)
                (entryFLabel DT vid false DT.secLabelOf f) ((DT.home s).getD htf.length false)
            else (none, none)
          let eCands :=
            if (DT.home t == htf) = true then
              if ((DT.homeSepPos false t).1 == (DT.homeSepPos false f).1) = true then
                (some (DT.homeSepPos false t).2, none)
              else (none, none)
            else if htf.length < (DT.home t).length then
              let L := (((singleSliceDirLabel DT vid f).homeSepLens.find?
                fun x ↦ x.1 == (DT.homeSepPos false f).1).map Prod.snd).getD 0
              let r := entryQuery (entrySLabel DT vid true (fun _ _ _ ↦ ()) t)
                (entryFLabel DT vid true (fun _ _ _ ↦ ()) f) ((DT.home t).getD htf.length false)
              (r.2.map fun x ↦ L - 1 - x.1, r.1.map fun x ↦ L - 1 - x.1)
            else (none, none)
          checkSecPair fi (DT.secLabelOf (DT.home f) j fi) bCands.1 eCands.1 ||
          checkSecPair fi (DT.secLabelOf (DT.home f) j fi) bCands.1 eCands.2 ||
          checkSecPair fi (DT.secLabelOf (DT.home f) j fi) bCands.2 eCands.1 ||
          checkSecPair fi (DT.secLabelOf (DT.home f) j fi) bCands.2 eCands.2) = true ↔
          (checkSecPair fi (DT.secLabelOf (DT.home f) j fi)
              (fInQEntryCands DT s f).1 (fInQExitCands DT t f).1 = true ∨
           checkSecPair fi (DT.secLabelOf (DT.home f) j fi)
              (fInQEntryCands DT s f).1 (fInQExitCands DT t f).2 = true ∨
           checkSecPair fi (DT.secLabelOf (DT.home f) j fi)
              (fInQEntryCands DT s f).2 (fInQExitCands DT t f).1 = true ∨
           checkSecPair fi (DT.secLabelOf (DT.home f) j fi)
              (fInQEntryCands DT s f).2 (fInQExitCands DT t f).2 = true) := by
        dsimp only
        rw [hbCands_eq, heCands_eq]
        simp only [Bool.or_eq_true, or_assoc]
      exact bool_or4_iff hcBdry_iff hcSep_iff hcChild_iff hcSec_iff

end DirectedSliceLabel

section ReversalSymmetry

variable {V : Type*} {G : Digraph V}

/-- Reverse a `PlanarTriangulation` from `G` to `revDigraph G` (identical `M` and `D`). -/
abbrev PlanarTriangulation.rev (Tri : PlanarTriangulation G.toSimpleGraphInclusive) :
    PlanarTriangulation (revDigraph G).toSimpleGraphInclusive where
  M := Tri.M
  le_M := fun _ _ h ↦ Tri.le_M (by rwa [revDigraph_toSimpleGraphInclusive] at h)
  isVertexConnected_three := Tri.isVertexConnected_three
  D := Tri.D
  outer_length := Tri.outer_length
  faces_length := Tri.faces_length

/-- Reverse a `DipathSpanningTree` from `G` to `revDigraph G` (identical underlying `tree`). -/
abbrev DipathSpanningTree.rev (T : DipathSpanningTree G) : DipathSpanningTree (revDigraph G)
    where
  tree := T.tree
  tree_le := fun _ _ h ↦ by rw [revDigraph_toSimpleGraphInclusive]; exact T.tree_le h
  isTree := T.isTree
  sliceCover := fun u v p hp ↦ by
    obtain ⟨slices, hlen, hflat, hvalid⟩ := T.sliceCover u v p hp
    refine ⟨slices.map fun s ↦ (s.1, !s.2), by simpa using hlen,
      by simpa [List.map_map, Function.comp_def] using hflat, fun s hs ↦ ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    obtain ⟨hne, hch⟩ := hvalid t ht
    refine ⟨hne, ?_⟩
    cases hb : t.2 <;> simp only [hb, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte] at hch ⊢
    · rw [List.isChain_iff_getElem] at hch ⊢
      intro i hi
      rw [revDigraph_adj]
      have hi' : t.1.length - 2 - i + 1 < t.1.reverse.length := by
        rw [List.length_reverse]; omega
      have hstep := hch (t.1.length - 2 - i) hi'
      simp only [List.getElem_reverse] at hstep
      have h1 : t.1.length - 1 - (t.1.length - 2 - i) = i + 1 := by omega
      have h2 : t.1.length - 1 - (t.1.length - 2 - i + 1) = i := by omega
      simpa only [h1, h2] using hstep
    · rw [List.isChain_iff_getElem] at hch ⊢
      intro i hi
      rw [List.length_reverse] at hi
      rw [revDigraph_adj, List.getElem_reverse, List.getElem_reverse]
      have hi' : t.1.length - 1 - (i + 1) + 1 < t.1.length := by omega
      have hstep := hch (t.1.length - 1 - (i + 1)) hi'
      have h1 : t.1.length - 1 - (i + 1) + 1 = t.1.length - 1 - i := by omega
      simpa only [h1] using hstep

lemma fundamentalCycle_rev (Tri : PlanarTriangulation G.toSimpleGraphInclusive)
    (T : DipathSpanningTree G) {u v : V} (huv : Tri.M.Adj u v) (hnT : ¬ T.tree.Adj u v) :
    fundamentalCycle Tri.rev T.rev huv hnT = fundamentalCycle Tri T huv hnT := by
  rw [fundamentalCycle_eq, fundamentalCycle_eq]
  have huniq : (treePath T.rev u v).1 = (treePath T u v).1 :=
    (T.isTree.existsUnique_path u v).unique (treePath T.rev u v).2 (treePath T u v).2
  exact congrArg SimpleGraph.Walk.support huniq

private lemma facesIn_rev (Tri : PlanarTriangulation G.toSimpleGraphInclusive) (C : List V)
    (f : Tri.Face) : f ∈ facesIn Tri.rev C ↔ f ∈ facesIn Tri C := by
  have aux : ∀ (H : SimpleGraph V) (_ : H = G.toSimpleGraphInclusive)
      (T' : PlanarTriangulation H) (_ : T'.M = Tri.M) (_ : HEq T'.D Tri.D)
      (hf : T'.Face = Tri.Face) (f' : T'.Face),
      f' ∈ facesIn T' C ↔ cast hf f' ∈ facesIn Tri C := by
    rintro _ rfl ⟨M', le', c', D', ol', fl'⟩ hM hD hf f'
    cases Tri
    dsimp only at hM hD
    subst hM; cases hD
    rfl
  exact aux _ (revDigraph_toSimpleGraphInclusive G) Tri.rev rfl HEq.rfl rfl f

private lemma facesOut_rev (Tri : PlanarTriangulation G.toSimpleGraphInclusive) (C : List V)
    (f : Tri.Face) : f ∈ facesOut Tri.rev C ↔ f ∈ facesOut Tri C := by
  have aux : ∀ (H : SimpleGraph V) (_ : H = G.toSimpleGraphInclusive)
      (T' : PlanarTriangulation H) (_ : T'.M = Tri.M) (_ : HEq T'.D Tri.D)
      (hf : T'.Face = Tri.Face) (f' : T'.Face),
      f' ∈ facesOut T' C ↔ cast hf f' ∈ facesOut Tri C := by
    rintro _ rfl ⟨M', le', c', D', ol', fl'⟩ hM hD hf f'
    cases Tri
    dsimp only at hM hD
    subst hM; cases hD
    rfl
  exact aux _ (revDigraph_toSimpleGraphInclusive G) Tri.rev rfl HEq.rfl rfl f

/-- Canonical reversal of a `DecompTree` from `G` to `revDigraph G`. -/
def DecompTree.rev {Tri : PlanarTriangulation G.toSimpleGraphInclusive}
    {T : DipathSpanningTree G} :
    ∀ {S : Finset Tri.Face}, DecompTree Tri T S → DecompTree Tri.rev T.rev S
  | _, .leaf S hc => @DecompTree.leaf _ _ Tri.rev T.rev S hc
  | _, .node S SL SR hS2 u v huv hnT hSL hSR hSLb hSRb L R =>
    @DecompTree.node _ _ Tri.rev T.rev S SL SR hS2 u v huv hnT
      (fun f ↦ by rw [fundamentalCycle_rev, facesIn_rev]; exact hSL f)
      (fun f ↦ by rw [fundamentalCycle_rev, facesOut_rev]; exact hSR f)
      hSLb hSRb L.rev R.rev

lemma DecompTree.rev_depth {Tri : PlanarTriangulation G.toSimpleGraphInclusive}
    {T : DipathSpanningTree G} {S : Finset Tri.Face} (DT : DecompTree Tri T S) :
    DT.rev.depth = DT.depth := by
  induction DT with
  | leaf _ _ => simp only [DecompTree.rev, DecompTree.depth_leaf]
  | node _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihL ihR =>
    simp only [DecompTree.rev, DecompTree.depth_node, ihL, ihR]

lemma DecompTree.rev_allPieces {Tri : PlanarTriangulation G.toSimpleGraphInclusive}
    {T : DipathSpanningTree G} {S : Finset Tri.Face} (DT : DecompTree Tri T S) :
    DT.rev.allPieces = DT.allPieces := by
  induction DT with
  | leaf _ _ => simp only [DecompTree.rev, DecompTree.allPieces_leaf]
  | node _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihL ihR =>
    simp only [DecompTree.rev, DecompTree.allPieces_node, ihL, ihR]

private lemma DecompTree.rev_lookup {Tri : PlanarTriangulation G.toSimpleGraphInclusive}
    {T : DipathSpanningTree G} {S : Finset Tri.Face} (DT : DecompTree Tri T S) (p : PieceId) :
    DT.rev.lookup p = (DT.lookup p).map fun st ↦ ⟨st.1, st.2.rev⟩ := by
  induction DT generalizing p with
  | leaf _ _ =>
    cases p with
    | nil => simp only [DecompTree.rev, DecompTree.lookup_nil, Option.map_some]
    | cons b rest => simp only [DecompTree.rev, DecompTree.lookup_leaf_cons, Option.map_none]
  | node _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihL ihR =>
    cases p with
    | nil => simp only [DecompTree.rev, DecompTree.lookup_nil, Option.map_some]
    | cons b rest =>
      cases b
      · simp only [DecompTree.rev, DecompTree.lookup_node_false]; exact ihR rest
      · simp only [DecompTree.rev, DecompTree.lookup_node_true]; exact ihL rest

lemma DecompTree.rev_pieceFaces {Tri : PlanarTriangulation G.toSimpleGraphInclusive}
    {T : DipathSpanningTree G} {S : Finset Tri.Face} (DT : DecompTree Tri T S) (p : PieceId) :
    DT.rev.pieceFaces p = DT.pieceFaces p := by
  rw [DecompTree.pieceFaces_eq_match, DecompTree.pieceFaces_eq_match, DT.rev_lookup]
  cases DT.lookup p <;> rfl

lemma DecompTree.rev_nodeCycle {Tri : PlanarTriangulation G.toSimpleGraphInclusive}
    {T : DipathSpanningTree G} {S : Finset Tri.Face} (DT : DecompTree Tri T S) (p : PieceId) :
    DT.rev.nodeCycle p = DT.nodeCycle p := by
  rw [DecompTree.nodeCycle_eq_match, DecompTree.nodeCycle_eq_match, DT.rev_lookup]
  cases DT.lookup p with
  | none => rfl
  | some st =>
    rcases st with ⟨_, t⟩
    cases t with
    | leaf _ _ => rfl
    | node _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact congrArg some (fundamentalCycle_rev Tri T _ _)

lemma DecompTree.rev_pieceVerts {Tri : PlanarTriangulation G.toSimpleGraphInclusive}
    {T : DipathSpanningTree G} {S : Finset Tri.Face} (DT : DecompTree Tri T S) (p : PieceId) :
    DT.rev.pieceVerts p = DT.pieceVerts p := by
  classical
  ext v; simp only [DT.mem_pieceVerts_iff, DT.rev.mem_pieceVerts_iff, DT.rev_pieceFaces]
  have hfv : ∀ f : Tri.Face, Tri.rev.faceVerts f = Tri.faceVerts f := fun f ↦ by
    cases f <;> simp [PlanarTriangulation.faceVerts_none, PlanarTriangulation.faceVerts_some]
  simp only [hfv]

lemma DecompTree.rev_interior {Tri : PlanarTriangulation G.toSimpleGraphInclusive}
    {T : DipathSpanningTree G} {S : Finset Tri.Face} (DT : DecompTree Tri T S) (p : PieceId) :
    DT.rev.interior p = DT.interior p := by
  classical
  ext v
  simp only [DT.mem_interior_iff, DT.rev.mem_interior_iff, DT.rev_pieceVerts, DT.rev_nodeCycle]

lemma DecompTree.rev_sepVerts {Tri : PlanarTriangulation G.toSimpleGraphInclusive}
    {T : DipathSpanningTree G} {S : Finset Tri.Face} (DT : DecompTree Tri T S) (p : PieceId) :
    DT.rev.sepVerts p = DT.sepVerts p := by
  classical
  rw [DecompTree.sepVerts_eq_match, DecompTree.sepVerts_eq_match, DT.rev_nodeCycle, DT.rev_interior]

lemma DecompTree.rev_home [Finite V] {Tri : PlanarTriangulation G.toSimpleGraphInclusive}
    {T : DipathSpanningTree G} (DT : DecompTree Tri T Finset.univ) (v : V) :
    DT.rev.home v = DT.home v :=
  (DT.rev.eq_home_of_mem_sepVerts (DT.rev_allPieces ▸ DT.home_mem_allPieces v)
    (DT.rev_sepVerts _ ▸ DT.mem_sepVerts_home v)).symm

end ReversalSymmetry

section SymmetricSingleSlice

variable {V : Type*} {G : Digraph V}
variable {Tri : PlanarTriangulation G.toSimpleGraphInclusive} {T : DipathSpanningTree G}

/-- Pure-data symmetric single-slice label storing the forward label for `DT`, the reversed label
for `DT.rev` on `revDigraph G`, and a global non-faulty Thorup label on `Set.univ`. -/
structure SingleSliceLabel where
  /-- One-sided single-slice label built on the forward digraph `G`. -/
  fwd : SingleSliceDirLabel
  /-- One-sided single-slice label built on the reversed digraph `revDigraph G`. -/
  rev : SingleSliceDirLabel
  /-- Global non-faulty Thorup label on `Set.univ`. -/
  univThorup : ThorupLabel

/-- Construct the symmetric single-slice label `singleSliceLabel DT vid v`. -/
noncomputable def singleSliceLabel [Fintype V] (DT : DecompTree Tri T Finset.univ)
    (vid : V ≃ Fin (Fintype.card V)) (v : V) : SingleSliceLabel where
  fwd := singleSliceDirLabel DT vid v
  rev := singleSliceDirLabel DT.rev vid v
  univThorup := thorupLabel DT Set.univ v

/-- Pure-data symmetric single-slice fault-tolerant reachability query (`main.tex` L224). -/
@[expose] def singleSliceQuery (ls lt lf : SingleSliceLabel) : Bool :=
  if (commonPrefix lt.fwd.homeId lf.fwd.homeId).length ≤
      (commonPrefix ls.fwd.homeId lf.fwd.homeId).length then
    singleSliceDirQuery ls.fwd lt.fwd lf.fwd
  else
    singleSliceDirQuery lt.rev ls.rev lf.rev

/-- Pure-data single-slice non-faulty reachability query (used when `f` lies outside the slice). -/
@[expose] def singleSliceQueryNoFault (ls lt : SingleSliceLabel) : Bool :=
  thorupQuery ls.univThorup lt.univThorup

private lemma isPrefix_of_isPrefix_of_length_le {p q r : PieceId}
    (hp : p <+: r) (hq : q <+: r) (hle : p.length ≤ q.length) : p <+: q := by
  obtain ⟨tp, htp⟩ := hp
  obtain ⟨tq, htq⟩ := hq
  have h1 : p = r.take p.length := by rw [← htp, List.take_left]
  have h2 : q = r.take q.length := by rw [← htq, List.take_left]
  have h3 : (r.take q.length).take p.length = r.take p.length := by
    rw [List.take_take, Nat.min_eq_left hle]
  rw [h1, h2, ← h3]
  exact List.take_prefix _ _

/-- **Exact single-slice fault-tolerant reachability correctness**: for any `s, t, f : V`,
`singleSliceQuery` returns `true ↔ FTReachable G s t f`. -/
theorem singleSliceQuery_correct [Fintype V] (DT : DecompTree Tri T Finset.univ)
    (vid : V ≃ Fin (Fintype.card V)) (s t f : V) :
    singleSliceQuery (singleSliceLabel DT vid s) (singleSliceLabel DT vid t)
      (singleSliceLabel DT vid f) = true ↔ FTReachable G s t f := by
  dsimp only [singleSliceQuery, singleSliceLabel]
  set htf := commonPrefix (DT.home t) (DT.home f)
  set hsf := commonPrefix (DT.home s) (DT.home f)
  have htf_f : htf <+: DT.home f := commonPrefix_isPrefix_right _ _
  have hsf_f : hsf <+: DT.home f := commonPrefix_isPrefix_right _ _
  change (if htf.length ≤ hsf.length then _ else _) = true ↔ _
  by_cases hle : htf.length ≤ hsf.length
  · simp only [hle, ↓reduceIte]
    have hs_pre : htf <+: DT.home s :=
      (isPrefix_of_isPrefix_of_length_le htf_f hsf_f hle).trans (commonPrefix_isPrefix_left _ _)
    exact singleSliceDirQuery_correct DT vid hs_pre
  · simp only [hle, ↓reduceIte]
    have ht_pre : hsf <+: DT.home t :=
      (isPrefix_of_isPrefix_of_length_le hsf_f htf_f (by omega)).trans
        (commonPrefix_isPrefix_left _ _)
    have ht_pre_rev : commonPrefix (DT.rev.home s) (DT.rev.home f) <+: DT.rev.home t := by
      simpa only [DT.rev_home] using ht_pre
    rw [singleSliceDirQuery_correct DT.rev vid ht_pre_rev, ftReachable_iff, ftReachable_iff,
      reachableIn_revDigraph_iff]

/-- **Exact single-slice non-faulty reachability correctness**. -/
theorem singleSliceQueryNoFault_correct [Fintype V] (DT : DecompTree Tri T Finset.univ)
    (vid : V ≃ Fin (Fintype.card V)) (s t : V) :
    singleSliceQueryNoFault (singleSliceLabel DT vid s) (singleSliceLabel DT vid t) = true ↔
      ReachableIn G Set.univ s t := by
  dsimp only [singleSliceQueryNoFault, singleSliceLabel]
  exact thorupQuery_univ_correct DT s t

/-- Uniform polynomial length and value bounds on a `SecondaryVertexLabel`. -/
structure SecLabelBounded (N : ℕ) (l : SecondaryVertexLabel) : Prop where
  idx_le : l.idx ≤ N
  auxFwd_len : l.auxFwd.length ≤ Nat.log 2 N + 1
  auxRev_len : l.auxRev.length ≤ Nat.log 2 N + 1
  auxFwd_mem : ∀ p ∈ l.auxFwd, p.1.1 ≤ N ∧ p.1.2 ≤ N ∧ ∀ d, p.2 = some d → d.1 ≤ N ∧ d.2 ≤ N
  auxRev_mem : ∀ p ∈ l.auxRev, p.1.1 ≤ N ∧ p.1.2 ≤ N ∧ ∀ d, p.2 = some d → d.1 ≤ N ∧ d.2 ≤ N
  cross_mem : ∀ c ∈ [l.bypassLeft, l.bypassRight, l.bywayLeft, l.bywayRight], ∀ e, c = some e →
    e.testEnd ≤ N ∧ (∀ a, e.firstBefore = some a → a ≤ N) ∧ (∀ a, e.firstAfter = some a → a ≤ N)

/-- Uniform polynomial-in-`D` and `N` bounds on a `ThorupLabel`. -/
structure ThorupLabelBounded (D N : ℕ) (l : ThorupLabel) : Prop where
  homeId_len : l.homeId.length ≤ D
  entries_len : l.entries.length ≤ 6 * (D + 1) ^ 2
  entries_mem : ∀ e ∈ l.entries, e.1.length ≤ D ∧ e.2.1 ≤ 6 * (D + 1) ∧
    (∀ a, e.2.2.1 = some a → a ≤ N) ∧ (∀ a, e.2.2.2 = some a → a ≤ N)

/-- Uniform polynomial-in-`D` and `N` bounds on a `Cor41SLabel`. -/
structure Cor41SLabelBounded (D N : ℕ) (l : Cor41SLabel) : Prop where
  vertId_le : l.vertId ≤ N
  ancPieces_len : l.ancPieces.length ≤ 2 * (D + 1)
  ancPieces_mem : ∀ p ∈ l.ancPieces, p.length ≤ D
  firstGlobal_len : l.firstGlobal.length ≤ 200 * (D + 2) ^ 4
  firstGlobal_mem : ∀ e ∈ l.firstGlobal, e.1.piece.length ≤ D + 1 ∧ e.1.idx ≤ 30 * (D + 2) ^ 3 ∧
    ∀ a, e.2 = some a → a ≤ N
  firstInPiece_len : l.firstInPiece.length ≤ 400 * (D + 2) ^ 5
  firstInPiece_mem : ∀ e ∈ l.firstInPiece, e.1.length ≤ D ∧ e.2.1.piece.length ≤ D + 1 ∧
    e.2.1.idx ≤ 30 * (D + 2) ^ 3 ∧ ∀ a, e.2.2 = some a → a ≤ N
  explicit_len : l.explicit.length ≤ 2500 * (D + 2) ^ 6
  explicit_mem : ∀ e ∈ l.explicit, e.1 ≤ N ∧ e.2.1.piece.length ≤ D + 1 ∧
    e.2.1.idx ≤ 30 * (D + 2) ^ 3 ∧ ∀ a, e.2.2 = some a → a ≤ N
  pairEntries_len : l.pairEntries.length ≤ 12000 * (D + 2) ^ 8
  pairEntries_mem : ∀ e ∈ l.pairEntries, e.hsf.length ≤ D ∧ e.psfIdx ≤ 30 * (D + 2) ^ 3 ∧
    e.targetPid.piece.length ≤ D + 1 ∧ e.targetPid.idx ≤ 30 * (D + 2) ^ 3 ∧
    (∀ a, e.firstInHsf = some a → a ≤ N) ∧ (∀ a, e.firstAvoidS = some a → a ≤ N)

/-- Uniform polynomial-in-`D` and `N` bounds on a `Cor41FLabel`. -/
structure Cor41FLabelBounded (D N : ℕ) (l : Cor41FLabel) : Prop where
  vertId_le : l.vertId ≤ N
  ancPieces_len : l.ancPieces.length ≤ 2 * (D + 1)
  ancPieces_mem : ∀ p ∈ l.ancPieces, p.length ≤ D
  firstGlobal_len : l.firstGlobal.length ≤ 200 * (D + 2) ^ 4
  firstGlobal_mem : ∀ e ∈ l.firstGlobal, e.1.piece.length ≤ D + 1 ∧ e.1.idx ≤ 30 * (D + 2) ^ 3 ∧
    ∀ a, e.2 = some a → a ≤ N
  explicit_len : l.explicit.length ≤ 2500 * (D + 2) ^ 6
  explicit_mem : ∀ e ∈ l.explicit, e.1 ≤ N ∧ e.2.1.piece.length ≤ D + 1 ∧
    e.2.1.idx ≤ 30 * (D + 2) ^ 3 ∧ ∀ a, e.2.2 = some a → a ≤ N
  pairEntries_len : l.pairEntries.length ≤ 24000 * (D + 2) ^ 8
  pairEntries_mem : ∀ e ∈ l.pairEntries, e.hsf.length ≤ D + 1 ∧ e.psfIdx ≤ 30 * (D + 2) ^ 3 ∧
    e.targetPid.piece.length ≤ D + 1 ∧ e.targetPid.idx ≤ 30 * (D + 2) ^ 3 ∧
    (∀ a, e.ftPrefixEnd = some a → a ≤ N) ∧ (∀ a, e.firstFromU = some a → a ≤ N)

/-- Uniform polynomial-in-`D` and `N` bounds on an `EntrySLabel α`. -/
structure EntrySLabelBounded {α : Type*} (D N : ℕ) (Ppay : α → Prop) (l : EntrySLabel α) : Prop
    where
  vertId_le : l.vertId ≤ N
  homeId_len : l.homeId.length ≤ D
  ancPieces_len : l.ancPieces.length ≤ 2 * (D + 1)
  ancPieces_mem : ∀ p ∈ l.ancPieces, p.length ≤ D
  firstAll_len : l.firstAll.length ≤ 24 * (D + 2) ^ 2
  firstAll_mem : ∀ e ∈ l.firstAll, e.1.length ≤ D ∧ e.2.2.1 ≤ 6 * (D + 1) ∧
    ∀ ip, e.2.2.2 = some ip → ip.1 ≤ N ∧ Ppay ip.2
  explicit_len : l.explicit.length ≤ 300 * (D + 2) ^ 4
  explicit_mem : ∀ e ∈ l.explicit, e.1 ≤ N ∧ e.2.1.length ≤ D ∧ e.2.2.2.1 ≤ 6 * (D + 1) ∧
    ∀ ip, e.2.2.2.2 = some ip → ip.1 ≤ N ∧ Ppay ip.2
  zEntries_len : l.zEntries.length ≤ 1500 * (D + 2) ^ 6
  zEntries_mem : ∀ e ∈ l.zEntries, e.htf.length ≤ D ∧ e.sepIdx ≤ 6 * (D + 1) ∧
    e.hsf.length ≤ D ∧ e.psfIdx ≤ 30 * (D + 2) ^ 3 ∧
    (∀ ip, e.directCand = some ip → ip.1 ≤ N ∧ Ppay ip.2) ∧
    (∀ x, e.int1 = some x → x.1.1 ≤ N ∧ x.1.2 ≤ N ∧ Ppay x.2) ∧
    (∀ x, e.int2 = some x → x.1.1 ≤ N ∧ x.1.2 ≤ N ∧ Ppay x.2)

/-- Uniform polynomial-in-`D` and `N` bounds on an `EntryFLabel α`. -/
structure EntryFLabelBounded {α : Type*} (D N : ℕ) (Ppay : α → Prop) (l : EntryFLabel α) : Prop
    where
  vertId_le : l.vertId ≤ N
  homeId_len : l.homeId.length ≤ D
  ancPieces_len : l.ancPieces.length ≤ 2 * (D + 1)
  ancPieces_mem : ∀ p ∈ l.ancPieces, p.length ≤ D
  sepIdx_le : l.sepIdx ≤ 6 * (D + 1)
  posOnPath_le : l.posOnPath ≤ N
  explicit_len : l.explicit.length ≤ 24 * (D + 2) ^ 2
  explicit_mem : ∀ e ∈ l.explicit, e.1 ≤ N ∧ ∀ ip, e.2.2 = some ip → ip.1 ≤ N ∧ Ppay ip.2
  zEntries_len : l.zEntries.length ≤ 120 * (D + 2) ^ 4
  zEntries_mem : ∀ e ∈ l.zEntries, e.hsf.length ≤ D + 1 ∧ e.psfIdx ≤ 30 * (D + 2) ^ 3 ∧
    ∀ ip, e.firstZAfter = some ip → ip.1 ≤ N ∧ Ppay ip.2

/-- Uniform polynomial-in-`D` and `N` bounds on a `SingleSliceDirLabel`. -/
structure DirLabelBounded (D N : ℕ) (l : SingleSliceDirLabel) : Prop where
  vertId_le : l.vertId ≤ N
  homeId_len : l.homeId.length ≤ D
  leafFT_len : l.leafFT.length ≤ 9
  leafFT_mem : ∀ e ∈ l.leafFT, e.1 ≤ N ∧ e.2.1 ≤ N
  interiorThorup_len : l.interiorThorup.length ≤ D + 1
  interiorThorup_mem : ∀ e ∈ l.interiorThorup, e.1.length ≤ D ∧ ThorupLabelBounded D N e.2
  bdryLastInPiece_len : l.bdryLastInPiece.length ≤ 2 * (D + 1)
  bdryLastInPiece_mem : ∀ e ∈ l.bdryLastInPiece, e.1.length ≤ D ∧
    e.2.length ≤ 30 * (D + 2) ^ 3 ∧
    ∀ x ∈ e.2, x.1 ≤ 30 * (D + 2) ^ 3 ∧ ∀ a, x.2 = some a → a ≤ N
  cor41FwdS_bd : Cor41SLabelBounded D N l.cor41FwdS
  cor41FwdF_bd : Cor41FLabelBounded D N l.cor41FwdF
  cor41RevS_bd : Cor41SLabelBounded D N l.cor41RevS
  cor41RevF_bd : Cor41FLabelBounded D N l.cor41RevF
  homeBdryLens_len : l.homeBdryLens.length ≤ 30 * (D + 2) ^ 3
  homeBdryLens_mem : ∀ e ∈ l.homeBdryLens, e.1 ≤ 30 * (D + 2) ^ 3 ∧ e.2 ≤ N
  homeSepLens_len : l.homeSepLens.length ≤ 6 * (D + 1)
  homeSepLens_mem : ∀ e ∈ l.homeSepLens, e.1 ≤ 6 * (D + 1) ∧ e.2 ≤ N
  homeSepIdx_le : l.homeSepIdx ≤ 6 * (D + 1)
  homeSepPos_le : l.homeSepPos ≤ N
  homeSecLabel_bd : SecLabelBounded N l.homeSecLabel
  entryFwdS_bd : EntrySLabelBounded D N (SecLabelBounded N) l.entryFwdS
  entryFwdF_bd : EntryFLabelBounded D N (SecLabelBounded N) l.entryFwdF
  entryRevS_bd : EntrySLabelBounded D N (fun _ ↦ True) l.entryRevS
  entryRevF_bd : EntryFLabelBounded D N (fun _ ↦ True) l.entryRevF

/-- Uniform polynomial-in-`D` and `N` bounds on a `SingleSliceLabel`. -/
structure SingleSliceLabelBounded (D N : ℕ) (l : SingleSliceLabel) : Prop where
  fwd_bd : DirLabelBounded D N l.fwd
  rev_bd : DirLabelBounded D N l.rev
  univThorup_bd : ThorupLabelBounded D N l.univThorup

lemma secLabelBounded_mono {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) {l : SecondaryVertexLabel}
    (hb : SecLabelBounded N₁ l) : SecLabelBounded N₂ l where
  idx_le := le_trans hb.idx_le h
  auxFwd_len := le_trans hb.auxFwd_len (Nat.add_le_add_right (Nat.log_mono_right h) 1)
  auxRev_len := le_trans hb.auxRev_len (Nat.add_le_add_right (Nat.log_mono_right h) 1)
  auxFwd_mem := fun p hp ↦
    let ⟨a, b, hd⟩ := hb.auxFwd_mem p hp
    ⟨le_trans a h, le_trans b h, fun d hd' ↦ ⟨le_trans (hd d hd').1 h, le_trans (hd d hd').2 h⟩⟩
  auxRev_mem := fun p hp ↦
    let ⟨a, b, hd⟩ := hb.auxRev_mem p hp
    ⟨le_trans a h, le_trans b h, fun d hd' ↦ ⟨le_trans (hd d hd').1 h, le_trans (hd d hd').2 h⟩⟩
  cross_mem := fun c hc e he ↦
    let ⟨a, hb', ha'⟩ := hb.cross_mem c hc e he
    ⟨le_trans a h, fun x hx ↦ le_trans (hb' x hx) h, fun x hx ↦ le_trans (ha' x hx) h⟩

lemma thorupLabelBounded_mono {D₁ D₂ N₁ N₂ : ℕ} (hD : D₁ ≤ D₂) (hN : N₁ ≤ N₂)
    {l : ThorupLabel} (hb : ThorupLabelBounded D₁ N₁ l) : ThorupLabelBounded D₂ N₂ l where
  homeId_len := le_trans hb.homeId_len hD
  entries_len := le_trans hb.entries_len
    (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left (by omega) 2))
  entries_mem := fun e he ↦
    let ⟨a, b, c, d⟩ := hb.entries_mem e he
    ⟨le_trans a hD, by omega, fun x hx ↦ le_trans (c x hx) hN, fun x hx ↦ le_trans (d x hx) hN⟩

lemma cor41SLabelBounded_mono {D₁ D₂ N₁ N₂ : ℕ} (hD : D₁ ≤ D₂) (hN : N₁ ≤ N₂)
    {l : Cor41SLabel} (hb : Cor41SLabelBounded D₁ N₁ l) : Cor41SLabelBounded D₂ N₂ l := by
  have hp : ∀ k, (D₁ + 2) ^ k ≤ (D₂ + 2) ^ k := fun k ↦ Nat.pow_le_pow_left (by omega) k
  refine ⟨le_trans hb.vertId_le hN, by have := hb.ancPieces_len; omega,
    fun p hp' ↦ le_trans (hb.ancPieces_mem p hp') hD,
    le_trans hb.firstGlobal_len (Nat.mul_le_mul_left _ (hp 4)), fun e he ↦ ?_,
    le_trans hb.firstInPiece_len (Nat.mul_le_mul_left _ (hp 5)), fun e he ↦ ?_,
    le_trans hb.explicit_len (Nat.mul_le_mul_left _ (hp 6)), fun e he ↦ ?_,
    le_trans hb.pairEntries_len (Nat.mul_le_mul_left _ (hp 8)), fun e he ↦ ?_⟩
  · obtain ⟨a, b, c⟩ := hb.firstGlobal_mem e he
    exact ⟨by omega, le_trans b (Nat.mul_le_mul_left _ (hp 3)), fun x hx ↦ le_trans (c x hx) hN⟩
  · obtain ⟨a, b, c, d⟩ := hb.firstInPiece_mem e he
    exact ⟨le_trans a hD, by omega, le_trans c (Nat.mul_le_mul_left _ (hp 3)),
      fun x hx ↦ le_trans (d x hx) hN⟩
  · obtain ⟨a, b, c, d⟩ := hb.explicit_mem e he
    exact ⟨le_trans a hN, by omega, le_trans c (Nat.mul_le_mul_left _ (hp 3)),
      fun x hx ↦ le_trans (d x hx) hN⟩
  · obtain ⟨a, b, c, d, f1, f2⟩ := hb.pairEntries_mem e he
    exact ⟨le_trans a hD, le_trans b (Nat.mul_le_mul_left _ (hp 3)), by omega,
      le_trans d (Nat.mul_le_mul_left _ (hp 3)),
      fun x hx ↦ le_trans (f1 x hx) hN, fun x hx ↦ le_trans (f2 x hx) hN⟩

lemma cor41FLabelBounded_mono {D₁ D₂ N₁ N₂ : ℕ} (hD : D₁ ≤ D₂) (hN : N₁ ≤ N₂)
    {l : Cor41FLabel} (hb : Cor41FLabelBounded D₁ N₁ l) : Cor41FLabelBounded D₂ N₂ l := by
  have hp : ∀ k, (D₁ + 2) ^ k ≤ (D₂ + 2) ^ k := fun k ↦ Nat.pow_le_pow_left (by omega) k
  refine ⟨le_trans hb.vertId_le hN, by have := hb.ancPieces_len; omega,
    fun p hp' ↦ le_trans (hb.ancPieces_mem p hp') hD,
    le_trans hb.firstGlobal_len (Nat.mul_le_mul_left _ (hp 4)), fun e he ↦ ?_,
    le_trans hb.explicit_len (Nat.mul_le_mul_left _ (hp 6)), fun e he ↦ ?_,
    le_trans hb.pairEntries_len (Nat.mul_le_mul_left _ (hp 8)), fun e he ↦ ?_⟩
  · obtain ⟨a, b, c⟩ := hb.firstGlobal_mem e he
    exact ⟨by omega, le_trans b (Nat.mul_le_mul_left _ (hp 3)), fun x hx ↦ le_trans (c x hx) hN⟩
  · obtain ⟨a, b, c, d⟩ := hb.explicit_mem e he
    exact ⟨le_trans a hN, by omega, le_trans c (Nat.mul_le_mul_left _ (hp 3)),
      fun x hx ↦ le_trans (d x hx) hN⟩
  · obtain ⟨a, b, c, d, f1, f2⟩ := hb.pairEntries_mem e he
    exact ⟨by omega, le_trans b (Nat.mul_le_mul_left _ (hp 3)), by omega,
      le_trans d (Nat.mul_le_mul_left _ (hp 3)),
      fun x hx ↦ le_trans (f1 x hx) hN, fun x hx ↦ le_trans (f2 x hx) hN⟩

lemma entrySLabelBounded_mono {α : Type*} {D₁ D₂ N₁ N₂ : ℕ} {P₁ P₂ : α → Prop}
    (hD : D₁ ≤ D₂) (hN : N₁ ≤ N₂) (hP : ∀ x, P₁ x → P₂ x)
    {l : EntrySLabel α} (hb : EntrySLabelBounded D₁ N₁ P₁ l) : EntrySLabelBounded D₂ N₂ P₂ l := by
  have hp : ∀ k, (D₁ + 2) ^ k ≤ (D₂ + 2) ^ k := fun k ↦ Nat.pow_le_pow_left (by omega) k
  refine ⟨le_trans hb.vertId_le hN, le_trans hb.homeId_len hD, by have := hb.ancPieces_len; omega,
    fun p hp' ↦ le_trans (hb.ancPieces_mem p hp') hD,
    le_trans hb.firstAll_len (Nat.mul_le_mul_left _ (hp 2)), fun e he ↦ ?_,
    le_trans hb.explicit_len (Nat.mul_le_mul_left _ (hp 4)), fun e he ↦ ?_,
    le_trans hb.zEntries_len (Nat.mul_le_mul_left _ (hp 6)), fun e he ↦ ?_⟩
  · obtain ⟨a, b, c⟩ := hb.firstAll_mem e he
    exact ⟨le_trans a hD, by omega, fun ip hip ↦ ⟨le_trans (c ip hip).1 hN, hP _ (c ip hip).2⟩⟩
  · obtain ⟨a, b, c, d⟩ := hb.explicit_mem e he
    exact ⟨le_trans a hN, le_trans b hD, by omega,
      fun ip hip ↦ ⟨le_trans (d ip hip).1 hN, hP _ (d ip hip).2⟩⟩
  · obtain ⟨a, b, c, d, f1, f2, f3⟩ := hb.zEntries_mem e he
    exact ⟨le_trans a hD, by omega, le_trans c hD, le_trans d (Nat.mul_le_mul_left _ (hp 3)),
      fun ip hip ↦ ⟨le_trans (f1 ip hip).1 hN, hP _ (f1 ip hip).2⟩,
      fun x hx ↦ ⟨le_trans (f2 x hx).1 hN, le_trans (f2 x hx).2.1 hN, hP _ (f2 x hx).2.2⟩,
      fun x hx ↦ ⟨le_trans (f3 x hx).1 hN, le_trans (f3 x hx).2.1 hN, hP _ (f3 x hx).2.2⟩⟩

lemma entryFLabelBounded_mono {α : Type*} {D₁ D₂ N₁ N₂ : ℕ} {P₁ P₂ : α → Prop}
    (hD : D₁ ≤ D₂) (hN : N₁ ≤ N₂) (hP : ∀ x, P₁ x → P₂ x)
    {l : EntryFLabel α} (hb : EntryFLabelBounded D₁ N₁ P₁ l) : EntryFLabelBounded D₂ N₂ P₂ l := by
  have hp : ∀ k, (D₁ + 2) ^ k ≤ (D₂ + 2) ^ k := fun k ↦ Nat.pow_le_pow_left (by omega) k
  refine ⟨le_trans hb.vertId_le hN, le_trans hb.homeId_len hD, by have := hb.ancPieces_len; omega,
    fun p hp' ↦ le_trans (hb.ancPieces_mem p hp') hD, by have := hb.sepIdx_le; omega,
    le_trans hb.posOnPath_le hN,
    le_trans hb.explicit_len (Nat.mul_le_mul_left _ (hp 2)), fun e he ↦ ?_,
    le_trans hb.zEntries_len (Nat.mul_le_mul_left _ (hp 4)), fun e he ↦ ?_⟩
  · obtain ⟨a, b⟩ := hb.explicit_mem e he
    exact ⟨le_trans a hN, fun ip hip ↦ ⟨le_trans (b ip hip).1 hN, hP _ (b ip hip).2⟩⟩
  · obtain ⟨a, b, c⟩ := hb.zEntries_mem e he
    exact ⟨by omega, le_trans b (Nat.mul_le_mul_left _ (hp 3)),
      fun ip hip ↦ ⟨le_trans (c ip hip).1 hN, hP _ (c ip hip).2⟩⟩

lemma dirLabelBounded_mono {D₁ D₂ N₁ N₂ : ℕ} (hD : D₁ ≤ D₂) (hN : N₁ ≤ N₂)
    {l : SingleSliceDirLabel} (hb : DirLabelBounded D₁ N₁ l) : DirLabelBounded D₂ N₂ l := by
  have hp3 : (D₁ + 2) ^ 3 ≤ (D₂ + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  refine ⟨le_trans hb.vertId_le hN, le_trans hb.homeId_len hD, hb.leafFT_len,
    fun e he ↦ ⟨le_trans (hb.leafFT_mem e he).1 hN, le_trans (hb.leafFT_mem e he).2 hN⟩,
    by have := hb.interiorThorup_len; omega,
    fun e he ↦ ⟨le_trans (hb.interiorThorup_mem e he).1 hD,
      thorupLabelBounded_mono hD hN (hb.interiorThorup_mem e he).2⟩,
    by have := hb.bdryLastInPiece_len; omega, fun e he ↦ ?_,
    cor41SLabelBounded_mono hD hN hb.cor41FwdS_bd,
    cor41FLabelBounded_mono hD hN hb.cor41FwdF_bd,
    cor41SLabelBounded_mono hD hN hb.cor41RevS_bd,
    cor41FLabelBounded_mono hD hN hb.cor41RevF_bd,
    le_trans hb.homeBdryLens_len (Nat.mul_le_mul_left _ hp3),
    fun e he ↦ ⟨le_trans (hb.homeBdryLens_mem e he).1 (Nat.mul_le_mul_left _ hp3),
      le_trans (hb.homeBdryLens_mem e he).2 hN⟩,
    by have := hb.homeSepLens_len; omega,
    fun e he ↦ ⟨by have := (hb.homeSepLens_mem e he).1; omega,
      le_trans (hb.homeSepLens_mem e he).2 hN⟩,
    by have := hb.homeSepIdx_le; omega, le_trans hb.homeSepPos_le hN,
    secLabelBounded_mono hN hb.homeSecLabel_bd,
    entrySLabelBounded_mono hD hN (fun _ ↦ secLabelBounded_mono hN) hb.entryFwdS_bd,
    entryFLabelBounded_mono hD hN (fun _ ↦ secLabelBounded_mono hN) hb.entryFwdF_bd,
    entrySLabelBounded_mono hD hN (fun _ _ ↦ trivial) hb.entryRevS_bd,
    entryFLabelBounded_mono hD hN (fun _ _ ↦ trivial) hb.entryRevF_bd⟩
  obtain ⟨a, b, c⟩ := hb.bdryLastInPiece_mem e he
  exact ⟨le_trans a hD, le_trans b (Nat.mul_le_mul_left _ hp3), fun x hx ↦
    ⟨le_trans (c x hx).1 (Nat.mul_le_mul_left _ hp3), fun y hy ↦ le_trans ((c x hx).2 y hy) hN⟩⟩

lemma singleSliceLabelBounded_mono {D₁ D₂ N₁ N₂ : ℕ} (hD : D₁ ≤ D₂) (hN : N₁ ≤ N₂)
    {l : SingleSliceLabel} (hb : SingleSliceLabelBounded D₁ N₁ l) :
    SingleSliceLabelBounded D₂ N₂ l where
  fwd_bd := dirLabelBounded_mono hD hN hb.fwd_bd
  rev_bd := dirLabelBounded_mono hD hN hb.rev_bd
  univThorup_bd := thorupLabelBounded_mono hD hN hb.univThorup_bd

lemma singleSliceDirLabel_bounds [Fintype V] (DT : DecompTree Tri T Finset.univ)
    (vid : V ≃ Fin (Fintype.card V)) (v : V) :
    DirLabelBounded DT.depth (Fintype.card V) (singleSliceDirLabel DT vid v) := by
  classical
  let D := DT.depth
  let N := Fintype.card V
  have hbdry : ∀ a, (DT.bdrySubPaths a).length ≤ 30 * (D + 2) ^ 3 := fun a ↦ by
    have h := DT.length_bdrySubPaths_le a; nlinarith [sq_nonneg D]
  have hhome_len : (DT.home v).length ≤ D := DT.length_le_depth (DT.home_mem_allPieces v)
  obtain ⟨⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩,
    ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩⟩ := cor41Label_bounds DT vid false v
  obtain ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩,
    ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩⟩ := cor41Label_bounds DT vid true v
  have hsec_mk : ∀ htf j idx, SecLabelBounded N (DT.secLabelOf htf j idx) := fun htf j idx ↦
    let ⟨a, b, c, d, e, f⟩ := DT.secLabelOf_bounds htf j idx
    ⟨a, b, c, d, e, f⟩
  obtain ⟨⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩,
    ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u10⟩⟩ :=
    entryLabel_bounds DT vid false DT.secLabelOf (Ppay := SecLabelBounded N) hsec_mk v
  obtain ⟨⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10⟩,
    ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10⟩⟩ :=
    entryLabel_bounds DT vid true (fun _ _ _ ↦ ()) (Ppay := fun _ ↦ True) (fun _ _ _ ↦ trivial) v
  obtain ⟨hj_v, hfi_v, _⟩ := DT.homeSepPos_spec false v
  have hsep_v : (DT.homeSepPos false v).1 ≤ 6 * (D + 1) :=
    le_trans (le_of_lt hj_v) (DT.length_sepPaths_le _)
  have hpos_v : (DT.homeSepPos false v).2 ≤ N :=
    le_trans (le_of_lt (lt_of_lt_of_eq hfi_v (length_dirPath_verts _ false)))
      ((DT.sepPaths (DT.home v))[(DT.homeSepPos false v).1]'hj_v).path.nodup.length_le_card
  refine ⟨le_of_lt (vid v).isLt, hhome_len, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩, ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩,
    ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩, ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩,
    ?_, ?_, ?_, ?_, hsep_v, hpos_v, hsec_mk _ _ _,
    ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩, ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u10⟩,
    ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10⟩, ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10⟩⟩
  · dsimp only [singleSliceDirLabel]
    split_ifs with hl
    · have hc3 : (DT.pieceVerts (DT.home v)).card ≤ 3 :=
        DT.card_pieceVerts_le_three_of_isLeaf (DT.home_mem_allPieces v) hl
      calc _ ≤ (DT.pieceVerts (DT.home v)).toList.length * 3 :=
            length_flatMap_le_mul _ _ fun _ _ ↦ by simpa [Finset.length_toList] using hc3
        _ ≤ 3 * 3 := Nat.mul_le_mul_right 3 (by simpa [Finset.length_toList] using hc3)
        _ = 9 := rfl
    · simp
  · intro e he; dsimp only [singleSliceDirLabel] at he
    split_ifs at he with hl
    · simp only [List.mem_flatMap, Finset.mem_toList, List.mem_map] at he
      obtain ⟨s, _, t, _, rfl⟩ := he
      exact ⟨le_of_lt (vid s).isLt, le_of_lt (vid t).isLt⟩
    · simp at he
  · simp only [singleSliceDirLabel, List.length_map, length_weakAncestors]; omega
  · intro e he; simp only [singleSliceDirLabel, List.mem_map, mem_weakAncestors_iff] at he
    obtain ⟨p, hp, rfl⟩ := he
    obtain ⟨t1, t2, t3⟩ := thorupLabel_bounds DT (DT.interior p : Set V) v
    exact ⟨le_trans hp.length_le hhome_len, ⟨t1, t2, t3⟩⟩
  · simpa [singleSliceDirLabel] using DT.length_ancPiecesList_le v
  · intro e he; simp only [singleSliceDirLabel, List.mem_map] at he
    obtain ⟨a, ha, rfl⟩ := he
    refine ⟨DT.length_le_depth_of_mem_ancPiecesList ha, by simpa using hbdry a, fun x hx ↦ ?_⟩
    simp only [List.mem_map, List.mem_finRange, true_and] at hx
    obtain ⟨⟨j, hj⟩, rfl⟩ := hx
    exact ⟨le_trans (le_of_lt hj) (hbdry a), fun k hk ↦
      le_trans (le_of_lt (DirectedPath.lastReach_eq_some_iff.mp hk).1)
        ((DT.bdrySubPaths a)[j]'hj).path.nodup.length_le_card⟩
  · simpa [singleSliceDirLabel] using hbdry (DT.home v)
  · intro e he; simp only [singleSliceDirLabel, List.mem_map, List.mem_finRange, true_and] at he
    obtain ⟨⟨k, hk⟩, rfl⟩ := he
    exact ⟨le_trans (le_of_lt hk) (hbdry (DT.home v)),
      ((DT.bdrySubPaths (DT.home v))[k]'hk).path.nodup.length_le_card⟩
  · simpa [singleSliceDirLabel] using DT.length_sepPaths_le (DT.home v)
  · intro e he; simp only [singleSliceDirLabel, List.mem_map, List.mem_finRange, true_and] at he
    obtain ⟨⟨j, hj⟩, rfl⟩ := he
    exact ⟨le_trans (le_of_lt hj) (DT.length_sepPaths_le (DT.home v)),
      ((DT.sepPaths (DT.home v))[j]'hj).path.nodup.length_le_card⟩

/-- Explicit polynomial-in-`DT.depth` and `Fintype.card V` bounds on `singleSliceLabel DT vid v`. -/
lemma singleSliceLabel_bounds [Fintype V] (DT : DecompTree Tri T Finset.univ)
    (vid : V ≃ Fin (Fintype.card V)) (v : V) :
    SingleSliceLabelBounded DT.depth (Fintype.card V) (singleSliceLabel DT vid v) := by
  dsimp only [singleSliceLabel]
  obtain ⟨t1, t2, t3⟩ := thorupLabel_bounds DT Set.univ v
  refine ⟨singleSliceDirLabel_bounds DT vid v, ?_, ⟨t1, t2, t3⟩⟩
  rw [← DT.rev_depth]
  exact singleSliceDirLabel_bounds DT.rev vid v

end SymmetricSingleSlice

end Papers.arxiv_2307_07222
