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

public import Papers.arxiv_2307_07222.ClaimZ

import Mathlib.Tactic.Linarith

/-!
# Internally-Disjoint Entry and Exit Recovery (Section 3.2)

This module formalizes the pure-data polylogarithmic-size labeling recovering the earliest
internally-disjoint entry vertices $b_1, b_2$ (and symmetrically latest exit vertices $e_1, e_2$
via `rev = true`) on the separator path $P \in Q(H_{tf})$ containing the failed vertex $f$
(`main.tex` lines 317--350), using Claim 1 (`claim_z_two_intervals`).

## Main definitions

* `Papers.arxiv_2307_07222.firstIntDisj` and `firstIntDisjAfter`: earliest indices on
  `dirPath P rev` reachable via `IntDisjReach` (globally and strictly after `fi`).
* `Papers.arxiv_2307_07222.DecompTree.homeSepPos`: separator-path index and position of `f` in
  `DT.sepPaths (DT.home f)`.
* `Papers.arxiv_2307_07222.EntrySLabel`, `EntryFLabel`, `entrySLabel`, `entryFLabel`,
  `entryQuery`: generic pure-data polylogarithmic-size labeling and query recovering `(b_1, b_2)`
  together with an arbitrary payload `α`.

## Main results

* `Papers.arxiv_2307_07222.entryQuery_correct`: exact recovery of `(b_1, b_2)` (and `(e_1, e_2)`
  via `rev = true`) together with their payloads.

## References

* Shiri Chechik, Shay Mozes, Oren Weimann,
  *"Õptimal Fault-Tolerant Reachability Labeling in Planar Graphs"*, arXiv:2307.07222 (2023).
-/

public section

namespace Papers.arxiv_2307_07222

open SimpleGraph

section EntryRecovery

variable {V : Type*} {G : Digraph V}
variable {Tri : PlanarTriangulation G.toSimpleGraphInclusive} {T : DipathSpanningTree G}

/-- Entry stored by `s` for a boundary subpath `P_sf = (DT.bdrySubPaths hsf)[k]` relative to
`(htf, b_s, j)` (`main.tex` L342): either a direct hit (`ancPiece = htf`, `sepIdx = j`) giving an
explicit `(index, payload)` strictly inside `P_sf`, OR a Claim 1 two-interval record
`(I₁_with_start_payload, I₂_with_start_payload)`. -/
structure ClaimZSEntry (α : Type*) where
  /-- Piece `H_{tf}` containing the separator path `P`. -/
  htf : PieceId
  /-- Child bit `b_s` identifying the child interior `U = interior (htf ++ [b_s])`. -/
  childBit : Bool
  /-- Index of separator path `P` in `DT.sepPaths htf`. -/
  sepIdx : ℕ
  /-- Ancestor piece `H_{sf}` whose boundary subpath `P_{sf}` is indexed. -/
  hsf : PieceId
  /-- Index of `P_{sf}` in `DT.bdrySubPaths hsf`. -/
  psfIdx : ℕ
  /-- Direct hit `(index, payload)` when `P_{sf}` lies directly on `P`. -/
  directCand : Option (ℕ × α)
  /-- First Claim 1 interval `((a₁, b₁), payload a₁)` along `P`. -/
  int1 : Option ((ℕ × ℕ) × α)
  /-- Second Claim 1 interval `((a₂, b₂), payload a₂)` along `P`. -/
  int2 : Option ((ℕ × ℕ) × α)
  deriving DecidableEq

/-- Entry stored by `f` (at `htf = DT.home f`, `j` = `f`'s sepPath index) for a boundary subpath
`P_sf = (DT.bdrySubPaths hsf)[k]` (`main.tex` L343): the first index `v > fi` in `Pz(z)` together
with its payload. -/
structure ClaimZFEntry (α : Type*) where
  /-- Child piece `H_{sf}` of an ancestor of `f`. -/
  hsf : PieceId
  /-- Index of `P_{sf}` in `DT.bdrySubPaths hsf`. -/
  psfIdx : ℕ
  /-- First index `> fi` in `Pz(z)` together with its payload. -/
  firstZAfter : Option (ℕ × α)
  deriving DecidableEq

/-- Pure-data polylogarithmic-size source label for `(b_1, b_2)` recovery (Section 3.2). -/
structure EntrySLabel (α : Type*) where
  /-- Integer identifier of the source vertex. -/
  vertId : ℕ
  /-- Home piece identifier of `s`. -/
  homeId : PieceId
  /-- Ancestor pieces of `s` in the decomposition tree. -/
  ancPieces : List PieceId
  /-- Global earliest `IntDisjReach` on `(htf, b_s, j)` for `b_1` recovery (`main.tex` L317). -/
  firstAll : List (PieceId × Bool × ℕ × Option (ℕ × α))
  /-- Explicit `b_2` for `f ∈ explicitPeers s` (`main.tex` L319): `(vid f, htf, b_s, j, b_2)`. -/
  explicit : List (ℕ × PieceId × Bool × ℕ × Option (ℕ × α))
  /-- Claim 1 interval records across `(htf, b_s, j, hsf, k)` (`main.tex` L342). -/
  zEntries : List (ClaimZSEntry α)

/-- Pure-data polylogarithmic-size fault label for `(b_1, b_2)` recovery (Section 3.2). -/
structure EntryFLabel (α : Type*) where
  /-- Integer identifier of the fault vertex. -/
  vertId : ℕ
  /-- Home piece identifier of `f`. -/
  homeId : PieceId
  /-- Ancestor pieces of `f` in the decomposition tree. -/
  ancPieces : List PieceId
  /-- Index `j` of the unique `P ∈ DT.sepPaths (home f)` containing `f`. -/
  sepIdx : ℕ
  /-- Position `fi` of `f` along `dirPath P rev`. -/
  posOnPath : ℕ
  /-- Explicit `b_2` for `s ∈ explicitPeers f`: `(vid s, b_s, b_2)`. -/
  explicit : List (ℕ × Bool × Option (ℕ × α))
  /-- Claim 1 `v = firstZAfter` records across `hsf = a ++ [b]` (`a ∈ ancPieces f`) and `k`. -/
  zEntries : List (ClaimZFEntry α)

/-- Unique separator-path index and position on `dirPath P rev` of vertex `f` in
`DT.sepPaths (DT.home f)`. -/
noncomputable def DecompTree.homeSepPos [Finite V] (DT : DecompTree Tri T Finset.univ)
    (rev : Bool) (f : V) : ℕ × ℕ :=
  let h := DT.home f
  let hex := (DT.mem_sepVerts_iff_exists_sepPaths (DT.home_mem_allPieces f) f).mp
    (DT.mem_sepVerts_home f)
  let e := hex.choose
  have he_mem : e ∈ DT.sepPaths h := hex.choose_spec.1
  have hf_e : f ∈ e.path.verts := hex.choose_spec.2
  let j := (List.getElem_of_mem he_mem).choose
  let fi := (List.getElem_of_mem ((mem_dirPath_verts (rev := rev)).mpr hf_e)).choose
  (j, fi)

lemma DecompTree.homeSepPos_spec [Finite V] (DT : DecompTree Tri T Finset.univ)
    (rev : Bool) (f : V) :
    let (j, fi) := DT.homeSepPos rev f
    ∃ (hj : j < (DT.sepPaths (DT.home f)).length)
      (hfi : fi < (dirPath ((DT.sepPaths (DT.home f))[j]'hj).path rev).verts.length),
      (dirPath ((DT.sepPaths (DT.home f))[j]'hj).path rev).verts[fi]'hfi = f := by
  classical
  dsimp only [DecompTree.homeSepPos]
  set h := DT.home f
  have hex := (DT.mem_sepVerts_iff_exists_sepPaths (DT.home_mem_allPieces f) f).mp
    (DT.mem_sepVerts_home f)
  have h1 := (List.getElem_of_mem hex.choose_spec.1).choose_spec
  have h2 := (List.getElem_of_mem ((mem_dirPath_verts (rev := rev)).mpr
    hex.choose_spec.2)).choose_spec
  have heq : (DT.sepPaths (DT.home f))[(List.getElem_of_mem hex.choose_spec.1).choose]'h1.1 =
      hex.choose := h1.2
  have hcast : ∀ (e₁ e₂ : SepPathEntry Tri T DT (DT.home f)) (_ : e₁ = e₂) (i : ℕ)
      (hi₁ : i < (dirPath e₁.path rev).verts.length)
      (hi₂ : i < (dirPath e₂.path rev).verts.length),
      (dirPath e₁.path rev).verts[i]'hi₁ = (dirPath e₂.path rev).verts[i]'hi₂ := by
    rintro e _ rfl i _ _; rfl
  refine ⟨h1.1, heq.symm ▸ h2.1, ?_⟩
  exact (hcast _ _ heq _ _ h2.1).trans h2.2

/-- Non-direct Claim 1 branch of `mkClaimZSEntry`. -/
private noncomputable def mkClaimZSEntryElse [Finite V] {α : Type*}
    (DT : DecompTree Tri T Finset.univ) (rev : Bool) (pay : PieceId → ℕ → ℕ → α)
    (s : V) (htf : PieceId) (b_s : Bool) (j : Fin (DT.sepPaths htf).length)
    (hsf : PieceId) (k : Fin (DT.bdrySubPaths hsf).length) : ClaimZSEntry α := by
  classical
  let U : Set V := (DT.interior (htf ++ [b_s]) : Set V)
  let eb : BdrySubPathEntry Tri T DT hsf := (DT.bdrySubPaths hsf)[k.val]'k.isLt
  let Psf := dirPath eb.path rev
  exact if hcond : ∃ (C : List V) (_hC : DT.nodeCycle htf = some C)
      (_hsub : htf ++ [b_s] <+: eb.ancPiece) (pidx : ℕ)
      (_hpidx : pidx < Psf.verts.length),
      Psf.firstReach U s = some pidx ∧ eb.ancPiece ∈ DT.allPieces then
    have hC := hcond.choose_spec.choose
    have hsub := hcond.choose_spec.choose_spec.choose
    let pidx := hcond.choose_spec.choose_spec.choose_spec.choose
    have hpidx : pidx < Psf.verts.length :=
      hcond.choose_spec.choose_spec.choose_spec.choose_spec.choose
    have hz_pos : 0 < Psf.verts.length := by omega
    have hanc_all : eb.ancPiece ∈ DT.allPieces :=
      hcond.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2
    have hPsf_in_U : ∀ m, ∀ hm : m < Psf.verts.length,
        Psf.verts[m]'hm ∈ DT.interior (htf ++ [b_s]) := by
      intro m hm
      have hmem : Psf.verts[m]'hm ∈ eb.path.verts :=
        (mem_dirPath_verts (rev := rev)).mp (List.getElem_mem hm)
      obtain ⟨r, hr, hreq⟩ := List.getElem_of_mem hmem
      have hv_eq := ((DT.sepPaths eb.ancPiece)[eb.sepIdx]'eb.sepIdxLt).subset_sepVerts _
        (hreq ▸ eb.get_eq r hr ▸ List.getElem_mem _)
      have hhc_all : htf ++ [b_s] ∈ DT.allPieces := DT.prefix_mem_allPieces hsub hanc_all
      rcases DT.sepVerts_subset_or_disjoint_interior hhc_all hanc_all with ⟨_, hss⟩ | ⟨hnp, _⟩
      · exact hss hv_eq
      · exact (hnp hsub).elim
    let hex2 := claim_z_two_intervals DT hC j.isLt b_s rev (hPsf_in_U 0 hz_pos)
      (hPsf_in_U pidx hpidx)
      (Psf.reachableIn_of_le (Nat.zero_le pidx) hpidx fun m hm _ _ ↦ hPsf_in_U m hm)
    ⟨htf, b_s, j.val, hsf, k.val, none,
      hex2.choose.map fun ab ↦ (ab, pay htf j.val ab.1),
      hex2.choose_spec.choose.map fun ab ↦ (ab, pay htf j.val ab.1)⟩
  else
    ⟨htf, b_s, j.val, hsf, k.val, none, none, none⟩

/-- Single `ClaimZSEntry` constructed for source `s` at `(htf, b_s, j, hsf, k)`. -/
private noncomputable def mkClaimZSEntry [Finite V] {α : Type*}
    (DT : DecompTree Tri T Finset.univ) (rev : Bool) (pay : PieceId → ℕ → ℕ → α)
    (s : V) (htf : PieceId) (b_s : Bool) (j : Fin (DT.sepPaths htf).length)
    (hsf : PieceId) (k : Fin (DT.bdrySubPaths hsf).length) : ClaimZSEntry α :=
  let Pe := dirPath ((DT.sepPaths htf)[j.val]'j.isLt).path rev
  let eb : BdrySubPathEntry Tri T DT hsf := (DT.bdrySubPaths hsf)[k.val]'k.isLt
  if _hdirect : eb.ancPiece = htf ∧ eb.sepIdx = j.val then
    let cand := (firstIntDisj (dirDigraph G rev) (DT.interior hsf : Set V) s
      (dirPath eb.path rev)).map fun m ↦
      let idx := if rev then Pe.verts.length - (eb.offset + eb.path.verts.length) + m
        else eb.offset + m
      (idx, pay htf j.val idx)
    ⟨htf, b_s, j.val, hsf, k.val, cand, none, none⟩
  else
    mkClaimZSEntryElse DT rev pay s htf b_s j hsf k

private lemma mkClaimZSEntry_keys [Finite V] {α : Type*}
    (DT : DecompTree Tri T Finset.univ) (rev : Bool) (pay : PieceId → ℕ → ℕ → α)
    (s : V) (htf : PieceId) (b_s : Bool) (j : Fin (DT.sepPaths htf).length)
    (hsf : PieceId) (k : Fin (DT.bdrySubPaths hsf).length) :
    let e := mkClaimZSEntry DT rev pay s htf b_s j hsf k
    e.htf = htf ∧ e.childBit = b_s ∧ e.sepIdx = j.val ∧ e.hsf = hsf := by
  dsimp only [mkClaimZSEntry, mkClaimZSEntryElse]
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩

private lemma mkClaimZSEntry_of_direct [Finite V] {α : Type*}
    (DT : DecompTree Tri T Finset.univ) (rev : Bool) (pay : PieceId → ℕ → ℕ → α)
    (s : V) (htf : PieceId) (b_s : Bool) (j : Fin (DT.sepPaths htf).length)
    (hsf : PieceId) (k : Fin (DT.bdrySubPaths hsf).length)
    (hdirect : ((DT.bdrySubPaths hsf)[k.val]'k.isLt).ancPiece = htf ∧
      ((DT.bdrySubPaths hsf)[k.val]'k.isLt).sepIdx = j.val) :
    let Pe := dirPath ((DT.sepPaths htf)[j.val]'j.isLt).path rev
    let eb := (DT.bdrySubPaths hsf)[k.val]'k.isLt
    mkClaimZSEntry DT rev pay s htf b_s j hsf k =
      ⟨htf, b_s, j.val, hsf, k.val,
        (firstIntDisj (dirDigraph G rev) (DT.interior hsf : Set V) s
          (dirPath eb.path rev)).map fun m ↦
          let idx := if rev then Pe.verts.length - (eb.offset + eb.path.verts.length) + m
            else eb.offset + m
          (idx, pay htf j.val idx),
        none, none⟩ := by
  dsimp only [mkClaimZSEntry]
  rw [dite_eq_left_of_eq_true (eq_true hdirect)]

private lemma mkClaimZSEntry_of_not_direct [Finite V] {α : Type*}
    (DT : DecompTree Tri T Finset.univ) (rev : Bool) (pay : PieceId → ℕ → ℕ → α)
    (s : V) (htf : PieceId) (b_s : Bool) (j : Fin (DT.sepPaths htf).length)
    (hsf : PieceId) (k : Fin (DT.bdrySubPaths hsf).length)
    (hnot : ¬ (((DT.bdrySubPaths hsf)[k.val]'k.isLt).ancPiece = htf ∧
      ((DT.bdrySubPaths hsf)[k.val]'k.isLt).sepIdx = j.val)) :
    mkClaimZSEntry DT rev pay s htf b_s j hsf k =
      mkClaimZSEntryElse DT rev pay s htf b_s j hsf k := by
  dsimp only [mkClaimZSEntry]
  rw [dite_eq_right_of_eq_false (eq_false hnot)]

/-- Construct the Section 3.2 `EntrySLabel` of `s` with arbitrary payload `pay htf j idx`. -/
noncomputable def entrySLabel [Fintype V] {α : Type*}
    (DT : DecompTree Tri T Finset.univ) (vid : V ≃ Fin (Fintype.card V)) (rev : Bool)
    (pay : PieceId → ℕ → ℕ → α) (s : V) : EntrySLabel α where
  vertId := (vid s).val
  homeId := DT.home s
  ancPieces := DT.ancPiecesList s
  firstAll := (DT.ancPiecesList s).flatMap fun htf ↦
    ([true, false]).flatMap fun b_s ↦
      let U : Set V := (DT.interior (htf ++ [b_s]) : Set V)
      (List.finRange (DT.sepPaths htf).length).map fun j ↦
        let Pe := dirPath ((DT.sepPaths htf)[j.val]'j.isLt).path rev
        let res := (firstIntDisj (dirDigraph G rev) U s Pe).map fun i ↦ (i, pay htf j.val i)
        (htf, b_s, j.val, res)
  explicit := (DT.explicitPeers s).toList.flatMap fun f ↦
    (DT.ancPiecesList s).flatMap fun htf ↦
      ([true, false]).flatMap fun b_s ↦
        let U : Set V := (DT.interior (htf ++ [b_s]) : Set V)
        let fi := (DT.homeSepPos rev f).2
        (List.finRange (DT.sepPaths htf).length).map fun j ↦
          let Pe := dirPath ((DT.sepPaths htf)[j.val]'j.isLt).path rev
          let res := (firstIntDisjAfter (dirDigraph G rev) U s Pe fi).map fun i ↦ (i,
            pay htf j.val i)
          ((vid f).val, htf, b_s, j.val, res)
  zEntries := (DT.ancPiecesList s).flatMap fun htf ↦
    ([true, false]).flatMap fun b_s ↦
      (List.finRange (DT.sepPaths htf).length).flatMap fun j ↦
        (DT.ancPiecesList s).flatMap fun hsf ↦
          (List.finRange (DT.bdrySubPaths hsf).length).map fun k ↦
            mkClaimZSEntry DT rev pay s htf b_s j hsf k

/-- Construct the Section 3.2 `EntryFLabel` of `f` with arbitrary payload `pay htf j idx`. -/
noncomputable def entryFLabel [Fintype V] {α : Type*}
    (DT : DecompTree Tri T Finset.univ) (vid : V ≃ Fin (Fintype.card V)) (rev : Bool)
    (pay : PieceId → ℕ → ℕ → α) (f : V) : EntryFLabel α := by
  classical
  let htf := DT.home f
  let pos := DT.homeSepPos rev f
  let j := pos.1
  let fi := pos.2
  have hj : j < (DT.sepPaths htf).length := (DT.homeSepPos_spec rev f).choose
  let Pe := dirPath ((DT.sepPaths htf)[j]'hj).path rev
  exact {
    vertId := (vid f).val
    homeId := htf
    ancPieces := DT.ancPiecesList f
    sepIdx := j
    posOnPath := fi
    explicit := (DT.explicitPeers f).toList.flatMap fun s ↦
      ([true, false]).map fun b_s ↦
        let U : Set V := (DT.interior (htf ++ [b_s]) : Set V)
        let res := (firstIntDisjAfter (dirDigraph G rev) U s Pe fi).map fun i ↦ (i, pay htf j i)
        ((vid s).val, b_s, res)
    zEntries := (DT.ancPiecesList f).flatMap fun a ↦
      ([true, false]).flatMap fun b ↦
        let hsf := a ++ [b]
        (List.finRange (DT.bdrySubPaths hsf).length).map fun k ↦
          let eb := (DT.bdrySubPaths hsf)[k.val]'k.isLt
          let Psf := dirPath eb.path rev
          let res : Option (ℕ × α) :=
            if hz_pos : 0 < Psf.verts.length then
              if hsub : ∃ b_s : Bool, htf ++ [b_s] <+: eb.ancPiece then
                let U : Set V := (DT.interior (htf ++ [hsub.choose]) : Set V)
                (firstIntDisjAfter (dirDigraph G rev) U (Psf.verts[0]'hz_pos) Pe fi).map
                  fun i ↦ (i, pay htf j i)
              else none
            else none
          ⟨hsf, k.val, res⟩ }

/-- Pure-data recovery of `b_1` (minimum `< fi`) and `b_2` (minimum `> fi`) with their payloads,
when `s ∈ DT.interior (htf ++ [b_s])` and `f ∈ DT.sepVerts htf` (`main.tex` L317--350). -/
@[expose] def entryQuery {α : Type*} (ls : EntrySLabel α) (lf : EntryFLabel α) (b_s : Bool) :
    Option (ℕ × α) × Option (ℕ × α) :=
  let htf := lf.homeId
  let j := lf.sepIdx
  let fi := lf.posOnPath
  -- 1. `b_1`: check if global earliest `IntDisjReach` is `< fi`!
  let b1 : Option (ℕ × α) :=
    match (ls.firstAll.find? fun e ↦
        e.1 == htf && e.2.1 == b_s && e.2.2.1 == j).bind (fun e ↦ e.2.2.2) with
    | none => none
    | some (i, p) => if i < fi then some (i, p) else none
  -- 2. `b_2`: explicit peer tables first, else `selectHsf` below `htf ++ [b_s]` + Claim 1!
  let b2 : Option (ℕ × α) :=
    match ls.explicit.find? fun e ↦
        e.1 == lf.vertId && e.2.1 == htf && e.2.2.1 == b_s && e.2.2.2.1 == j with
    | some e => e.2.2.2.2
    | none =>
      match lf.explicit.find? fun e ↦ e.1 == ls.vertId && e.2.1 == b_s with
      | some e => e.2.2
      | none =>
        match selectHsf ls.ancPieces lf.ancPieces (htf ++ [b_s]) with
        | none => none
        | some (hsf', b_c) =>
          let hsf := hsf' ++ [b_c]
          let cands := ls.zEntries.filter fun e ↦
            e.htf == htf && e.childBit == b_s && e.sepIdx == j && e.hsf == hsf
          cands.foldl (fun acc es ↦
            -- Direct subpath candidate (if `fi < idx`)
            let cDir : Option (ℕ × α) := match es.directCand with
              | none => none
              | some (idx, p) => if fi < idx then some (idx, p) else none
            -- Claim 1 two-interval candidate using `lf.zEntries`!
            let vf : Option (ℕ × α) :=
              (lf.zEntries.find? fun ef ↦ ef.hsf == hsf && ef.psfIdx == es.psfIdx).bind
                ClaimZFEntry.firstZAfter
            let cInt : Option (ℕ × α) :=
              match vf with
              | none => none
              | some (vidx, vp) =>
                if inOptInterval (es.int1.map Prod.fst) vidx ||
                    inOptInterval (es.int2.map Prod.fst) vidx then
                  some (vidx, vp)
                else
                  let c1 := match es.int1 with
                    | none => none
                    | some ((a1, _), p1) => if fi < a1 then some (a1, p1) else none
                  let c2 := match es.int2 with
                    | none => none
                    | some ((a2, _), p2) => if fi < a2 then some (a2, p2) else none
                  optMinPayload c1 c2
            optMinPayload acc (optMinPayload cDir cInt)) none
  (b1, b2)

/-- Helper for `entryQuery_correct`: Part 1 (`b_1` lookup) and explicit peer table lookups. -/
private lemma entryQuery_fst_and_explicit [Fintype V] {α : Type*}
    (DT : DecompTree Tri T Finset.univ) (vid : V ≃ Fin (Fintype.card V)) (rev : Bool)
    (pay : PieceId → ℕ → ℕ → α) {s f : V} {b_s : Bool}
    (hhtf_anc_s : DT.home f ∈ DT.ancPieces s) :
    let htf := DT.home f
    let j := (DT.homeSepPos rev f).1
    let fi := (DT.homeSepPos rev f).2
    have hj : j < (DT.sepPaths htf).length := (DT.homeSepPos_spec rev f).choose
    let Ge := dirDigraph G rev
    let Pe := dirPath ((DT.sepPaths htf)[j]'hj).path rev
    let U : Set V := (DT.interior (htf ++ [b_s]) : Set V)
    let _ := Classical.propDecidable (f ∈ DT.explicitPeers s)
    let _ := Classical.propDecidable (s ∈ DT.explicitPeers f)
    (entryQuery (entrySLabel DT vid rev pay s) (entryFLabel DT vid rev pay f) b_s).1 =
      (match firstIntDisj Ge U s Pe with
       | none => none | some i => if i < fi then some (i, pay htf j i) else none) ∧
    ((entrySLabel DT vid rev pay s).explicit.find?
        fun e ↦ e.1 == (vid f).val && e.2.1 == htf && e.2.2.1 == b_s && e.2.2.2.1 == j) =
      (if f ∈ DT.explicitPeers s then
        some ((vid f).val, htf, b_s, j, (firstIntDisjAfter Ge U s Pe fi).map fun i ↦ (i,
          pay htf j i))
      else none) ∧
    ((entryFLabel DT vid rev pay f).explicit.find?
        fun e ↦ e.1 == (vid s).val && e.2.1 == b_s) =
      (if s ∈ DT.explicitPeers f then
        some ((vid s).val, b_s, (firstIntDisjAfter Ge U s Pe fi).map fun i ↦ (i, pay htf j i))
      else none) := by
  classical
  dsimp only
  let htf := DT.home f
  let j := (DT.homeSepPos rev f).1
  let fi := (DT.homeSepPos rev f).2
  have hj : j < (DT.sepPaths htf).length := (DT.homeSepPos_spec rev f).choose
  let Ge := dirDigraph G rev
  let Pe := dirPath ((DT.sepPaths htf)[j]'hj).path rev
  let U : Set V := (DT.interior (htf ++ [b_s]) : Set V)
  refine ⟨?_, ?_, ?_⟩
  · have hfind : ((entrySLabel DT vid rev pay s).firstAll.find?
        fun e ↦ e.1 == htf && e.2.1 == b_s && e.2.2.1 == j).bind (fun e ↦ e.2.2.2) =
        (firstIntDisj Ge U s Pe).map fun i ↦ (i, pay htf j i) := by
      have hmem : (htf, b_s, j, (firstIntDisj Ge U s Pe).map fun i ↦ (i, pay htf j i)) ∈
          (entrySLabel DT vid rev pay s).firstAll := by
        simp only [entrySLabel, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map, List.mem_finRange, true_and]
        exact ⟨htf, DT.mem_ancPieces_iff_mem_ancPiecesList.mp hhtf_anc_s, b_s,
          by cases b_s <;> simp, ⟨j, hj⟩, rfl⟩
      cases hf : (entrySLabel DT vid rev pay s).firstAll.find?
          (fun e ↦ e.1 == htf && e.2.1 == b_s && e.2.2.1 == j) with
      | none => have := List.find?_eq_none.mp hf _ hmem; simp at this
      | some e =>
        have he_mem := List.mem_of_find?_eq_some hf
        have he_pred := List.find?_some hf
        simp only [Bool.and_eq_true, beq_iff_eq] at he_pred
        simp only [entrySLabel, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map, List.mem_finRange, true_and] at he_mem
        obtain ⟨htf', _, b_s', _, ⟨j', hj'⟩, hmap⟩ := he_mem
        have h1 : htf' = htf := (congrArg Prod.fst hmap).trans he_pred.1.1
        have h2 : b_s' = b_s := (congrArg (fun x ↦ x.2.1) hmap).trans he_pred.1.2
        have h3 : j' = j := (congrArg (fun x ↦ x.2.2.1) hmap).trans he_pred.2
        subst h1; subst h2; subst h3; rw [← hmap]; rfl
    dsimp only [entryQuery, entryFLabel]
    change (match ((entrySLabel DT vid rev pay s).firstAll.find?
        fun e ↦ e.1 == htf && e.2.1 == b_s && e.2.2.1 == j).bind (fun e ↦ e.2.2.2) with
      | none => none | some (i, p) => if i < fi then some (i, p) else none) = _
    rw [hfind]
    cases firstIntDisj Ge U s Pe <;> rfl
  · by_cases hf_e : f ∈ DT.explicitPeers s
    · simp only [hf_e, ↓reduceIte]
      have hmem : ((vid f).val, htf, b_s, j,
          (firstIntDisjAfter Ge U s Pe fi).map fun i ↦ (i, pay htf j i)) ∈
          (entrySLabel DT vid rev pay s).explicit := by
        simp only [entrySLabel, List.mem_flatMap, Finset.mem_toList, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_map, List.mem_finRange, true_and]
        exact ⟨f, hf_e, htf, DT.mem_ancPieces_iff_mem_ancPiecesList.mp hhtf_anc_s, b_s,
          by cases b_s <;> simp, ⟨j, hj⟩, rfl⟩
      cases hf : (entrySLabel DT vid rev pay s).explicit.find?
          (fun e ↦ e.1 == (vid f).val && e.2.1 == htf && e.2.2.1 == b_s && e.2.2.2.1 == j) with
      | none => have := List.find?_eq_none.mp hf _ hmem; simp at this
      | some e =>
        have he_mem := List.mem_of_find?_eq_some hf
        have he_pred := List.find?_some hf
        simp only [Bool.and_eq_true, beq_iff_eq] at he_pred
        simp only [entrySLabel, List.mem_flatMap, Finset.mem_toList, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_map, List.mem_finRange, true_and] at he_mem
        obtain ⟨f', _, htf', _, b_s', _, ⟨j', hj'⟩, hmap⟩ := he_mem
        have hf' : f' = f := vid.injective (Fin.ext ((congrArg Prod.fst hmap).trans he_pred.1.1.1))
        have h1 : htf' = htf := (congrArg (fun x ↦ x.2.1) hmap).trans he_pred.1.1.2
        have h2 : b_s' = b_s := (congrArg (fun x ↦ x.2.2.1) hmap).trans he_pred.1.2
        have h3 : j' = j := (congrArg (fun x ↦ x.2.2.2.1) hmap).trans he_pred.2
        subst hf'; subst h1; subst h2; subst h3; exact congrArg some hmap.symm
    · simp only [hf_e, ↓reduceIte, List.find?_eq_none, Bool.and_eq_true, beq_iff_eq]
      intro e he_mem h1
      simp only [entrySLabel, List.mem_flatMap, Finset.mem_toList, List.mem_cons,
        List.not_mem_nil, or_false, List.mem_map, List.mem_finRange, true_and] at he_mem
      obtain ⟨f', hf'_m, _, _, _, _, _, hmap⟩ := he_mem
      exact hf_e (vid.injective (Fin.ext ((congrArg Prod.fst hmap).trans h1.1.1.1)) ▸ hf'_m)
  · by_cases hs_e : s ∈ DT.explicitPeers f
    · simp only [hs_e, ↓reduceIte]
      have hmem : ((vid s).val, b_s,
          (firstIntDisjAfter Ge U s Pe fi).map fun i ↦ (i, pay htf j i)) ∈
          (entryFLabel DT vid rev pay f).explicit := by
        simp only [entryFLabel, List.mem_flatMap, Finset.mem_toList, List.mem_map,
          List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨s, hs_e, b_s, by cases b_s <;> simp, rfl⟩
      cases hf : (entryFLabel DT vid rev pay f).explicit.find?
          (fun e ↦ e.1 == (vid s).val && e.2.1 == b_s) with
      | none => have := List.find?_eq_none.mp hf _ hmem; simp at this
      | some e =>
        have he_mem := List.mem_of_find?_eq_some hf
        have he_pred := List.find?_some hf
        simp only [Bool.and_eq_true, beq_iff_eq] at he_pred
        simp only [entryFLabel, List.mem_flatMap, Finset.mem_toList, List.mem_map,
          List.mem_cons, List.not_mem_nil, or_false] at he_mem
        obtain ⟨s', _, b_s', _, hmap⟩ := he_mem
        have hs' : s' = s := vid.injective (Fin.ext ((congrArg Prod.fst hmap).trans he_pred.1))
        have h2 : b_s' = b_s := (congrArg (fun x ↦ x.2.1) hmap).trans he_pred.2
        subst hs'; subst h2; exact congrArg some hmap.symm
    · simp only [hs_e, ↓reduceIte, List.find?_eq_none, Bool.and_eq_true, beq_iff_eq, not_and]
      intro e he_mem h1 _
      simp only [entryFLabel, List.mem_flatMap, Finset.mem_toList, List.mem_map,
        List.mem_cons, List.not_mem_nil, or_false] at he_mem
      obtain ⟨s', hs'_m, _, _, hmap⟩ := he_mem
      exact hs_e (vid.injective (Fin.ext ((congrArg Prod.fst hmap).trans h1)) ▸ hs'_m)

/-- **Exact correctness of `entryQuery` (`main.tex` L317--350)**:
whenever `htf = DT.home f` is internal, `b_s : Bool`, and `s ∈ DT.interior (htf ++ [b_s])`,
`entryQuery (entrySLabel DT vid rev pay s) (entryFLabel DT vid rev pay f) b_s` returns exact
`(b_1, b_2)` matching `firstIntDisj` (`< fi`) and `firstIntDisjAfter` (`> fi`) together with
`pay htf j idx`! -/
theorem entryQuery_correct [Fintype V] {α : Type*} (DT : DecompTree Tri T Finset.univ)
    (vid : V ≃ Fin (Fintype.card V)) (rev : Bool) (pay : PieceId → ℕ → ℕ → α)
    {s f : V} {b_s : Bool}
    (hnl : DT.isLeaf (DT.home f) = false)
    (hs_U : s ∈ DT.interior (DT.home f ++ [b_s])) :
    let htf := DT.home f
    let j := (DT.homeSepPos rev f).1
    let fi := (DT.homeSepPos rev f).2
    have hj : j < (DT.sepPaths htf).length := (DT.homeSepPos_spec rev f).choose
    let Pe := dirPath ((DT.sepPaths htf)[j]'hj).path rev
    let U : Set V := (DT.interior (htf ++ [b_s]) : Set V)
    let res := entryQuery (entrySLabel DT vid rev pay s) (entryFLabel DT vid rev pay f) b_s
    res.1 = (match firstIntDisj (dirDigraph G rev) U s Pe with
      | none => none | some i => if i < fi then some (i, pay htf j i) else none) ∧
    res.2 = (firstIntDisjAfter (dirDigraph G rev) U s Pe fi).map fun i ↦ (i, pay htf j i) := by
  classical
  dsimp only
  let htf := DT.home f
  let j := (DT.homeSepPos rev f).1
  let fi := (DT.homeSepPos rev f).2
  have hj : j < (DT.sepPaths htf).length := (DT.homeSepPos_spec rev f).choose
  have hfi_lt : fi < (dirPath ((DT.sepPaths htf)[j]'hj).path rev).verts.length :=
    (DT.homeSepPos_spec rev f).choose_spec.choose
  have hfi_eq : (dirPath ((DT.sepPaths htf)[j]'hj).path rev).verts[fi]'hfi_lt = f :=
    (DT.homeSepPos_spec rev f).choose_spec.choose_spec
  let Ge := dirDigraph G rev
  let Pe := dirPath ((DT.sepPaths htf)[j]'hj).path rev
  let U : Set V := (DT.interior (htf ++ [b_s]) : Set V)
  have hhtf_all : htf ∈ DT.allPieces := DT.home_mem_allPieces f
  have hhc_all : htf ++ [b_s] ∈ DT.allPieces :=
    DT.child_mem_allPieces_of_not_isLeaf hhtf_all hnl b_s
  have hs_hc : htf ++ [b_s] <+: DT.home s := DT.prefix_home_of_mem_interior hhc_all hs_U
  have hhtf_anc_s : htf ∈ DT.ancPieces s :=
    DT.prefix_home_mem_ancPieces (List.IsPrefix.trans ⟨[b_s], rfl⟩ hs_hc)
  have hhc_anc_s : htf ++ [b_s] ∈ DT.ancPieces s := DT.prefix_home_mem_ancPieces hs_hc
  -- Show `htf ++ [b_s] ∈ DT.ancPieces f` (because `f ∈ sepVerts htf` and `htf` is internal!)
  have hhc_anc_f : htf ++ [b_s] ∈ DT.ancPieces f := DT.child_home_mem_ancPieces hnl b_s
  obtain ⟨hb1_eq, hfind_expS, hfind_expF⟩ := entryQuery_fst_and_explicit DT vid rev pay hhtf_anc_s
  refine ⟨hb1_eq, ?_⟩
  dsimp only [entryQuery]
  change (match (entrySLabel DT vid rev pay s).explicit.find?
      (fun e ↦ e.1 == (vid f).val && e.2.1 == htf && e.2.2.1 == b_s && e.2.2.2.1 == j) with
      | some e => e.2.2.2.2 | none => _) = _
  rw [hfind_expS]
  by_cases hf_exp : f ∈ DT.explicitPeers s
  · simp only [hf_exp, ↓reduceIte]; rfl
  simp only [hf_exp, ↓reduceIte]
  change (match (entryFLabel DT vid rev pay f).explicit.find?
      (fun e ↦ e.1 == (vid s).val && e.2.1 == b_s) with
      | some e => e.2.2 | none => _) = _
  rw [hfind_expF]
  by_cases hs_exp : s ∈ DT.explicitPeers f
  · simp only [hs_exp, ↓reduceIte]; rfl
  simp only [hs_exp, ↓reduceIte]
  -- Non-explicit case: invoke `DT.selectHsf_spec` at `htf ++ [b_s]`!
  obtain ⟨hsf', b_c, hsel_eq, hhc_pre, _, hhsf'_f, _, hhsf_s, hs_hsf, hf_nhsf, _, _, _⟩ :=
    DT.selectHsf_spec hf_exp hs_exp hhc_anc_s hhc_anc_f
  change (match selectHsf (DT.ancPiecesList s) (DT.ancPiecesList f) (htf ++ [b_s]) with
      | none => none | some (hsf', b_c) => _) = _
  rw [hsel_eq]
  dsimp only
  set hsf := hsf' ++ [b_c]
  have hhsf_all : hsf ∈ DT.allPieces := (DT.ancPieces_subset_allPieces hhsf_s).1
  have hhc_strict_hsf : htf ++ [b_s] <+: hsf ∧ htf ++ [b_s] ≠ hsf :=
    ⟨hhc_pre.trans ⟨[b_c], rfl⟩, fun heq ↦ by
      have := hhc_pre.length_le; rw [heq] at this; simp [hsf] at this⟩
  have hhsf_int_sub_U : DT.interior hsf ⊆ DT.interior (htf ++ [b_s]) := by
    intro v hv
    exact DT.mem_interior_of_prefix_home
      (hhc_strict_hsf.1.trans (DT.prefix_home_of_mem_interior hhsf_all hv))
  -- Obtain cycle `C` of `htf`
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp ((DT.nodeCycle_isSome_iff hhtf_all).mpr hnl)
  -- Helper: evaluate one `es ∈ cands` step (`stepOf es`)
  let stepOf : ClaimZSEntry α → Option (ℕ × α) := fun es ↦
    let cDir := match es.directCand with
      | none => none
      | some (idx, p) => if fi < idx then some (idx, p) else none
    let vf := ((entryFLabel DT vid rev pay f).zEntries.find?
      fun ef ↦ ef.hsf == hsf && ef.psfIdx == es.psfIdx).bind ClaimZFEntry.firstZAfter
    let cInt := match vf with
      | none => none
      | some (vidx, vp) =>
        if inOptInterval (es.int1.map Prod.fst) vidx ||
            inOptInterval (es.int2.map Prod.fst) vidx then
          some (vidx, vp)
        else
          let c1 := match es.int1 with
            | none => none | some ((a1, _), p1) => if fi < a1 then some (a1, p1) else none
          let c2 := match es.int2 with
            | none => none | some ((a2, _), p2) => if fi < a2 then some (a2, p2) else none
          optMinPayload c1 c2
    optMinPayload cDir cInt
  let cands := (entrySLabel DT vid rev pay s).zEntries.filter fun e ↦
    e.htf == htf && e.childBit == b_s && e.sepIdx == j && e.hsf == hsf
  -- General foldl specification for `optMinPayload`!
  have hfold_spec := optMinPayload_foldl_spec stepOf
  -- Helper: lookup `lf.zEntries` at `(hsf, k)`!
  have hfind_fZ : ∀ k, ∀ hk : k < (DT.bdrySubPaths hsf).length,
      ((entryFLabel DT vid rev pay f).zEntries.find?
          fun ef ↦ ef.hsf == hsf && ef.psfIdx == k).bind ClaimZFEntry.firstZAfter =
        let eb := (DT.bdrySubPaths hsf)[k]'hk
        let Psf := dirPath eb.path rev
        if hz_pos : 0 < Psf.verts.length then
          if hsub : ∃ b_s' : Bool, htf ++ [b_s'] <+: eb.ancPiece then
            (firstIntDisjAfter Ge (DT.interior (htf ++ [hsub.choose]) : Set V)
              (Psf.verts[0]'hz_pos) Pe fi).map fun i ↦ (i, pay htf j i)
          else none
        else none := by
    intro k hk
    set eb := (DT.bdrySubPaths hsf)[k]'hk
    set Psf := dirPath eb.path rev
    have hmem : (⟨hsf, k,
        if hz_pos : 0 < Psf.verts.length then
          if hsub : ∃ b_s' : Bool, htf ++ [b_s'] <+: eb.ancPiece then
            (firstIntDisjAfter Ge (DT.interior (htf ++ [hsub.choose]) : Set V)
              (Psf.verts[0]'hz_pos) Pe fi).map fun i ↦ (i, pay htf j i)
          else none
        else none⟩ : ClaimZFEntry α) ∈ (entryFLabel DT vid rev pay f).zEntries := by
      simp only [entryFLabel, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_finRange, true_and]
      exact ⟨hsf', DT.mem_ancPieces_iff_mem_ancPiecesList.mp hhsf'_f, b_c,
        by cases b_c <;> simp, ⟨k, hk⟩, rfl⟩
    cases hf : (entryFLabel DT vid rev pay f).zEntries.find?
        (fun ef ↦ ef.hsf == hsf && ef.psfIdx == k) with
    | none => have := List.find?_eq_none.mp hf _ hmem; simp at this
    | some ef =>
      have hef_mem := List.mem_of_find?_eq_some hf
      have hef_pred := List.find?_some hf
      simp only [Bool.and_eq_true, beq_iff_eq] at hef_pred
      simp only [entryFLabel, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_finRange, true_and] at hef_mem
      obtain ⟨a', _, b', _, ⟨k', hk'⟩, hmap⟩ := hef_mem
      have hhsf_eq : a' ++ [b'] = hsf := (congrArg ClaimZFEntry.hsf hmap).trans hef_pred.1
      have hk_eq : k' = k := (congrArg ClaimZFEntry.psfIdx hmap).trans hef_pred.2
      have hlen : a'.length = hsf'.length := by
        have := congrArg List.length hhsf_eq; simp [hsf] at this; omega
      have h1 : a' = hsf' := (List.append_inj hhsf_eq hlen).1
      have h2 : b' = b_c := List.singleton_injective (List.append_inj hhsf_eq hlen).2
      subst h1; subst h2; subst hk_eq; rw [← hmap]; rfl
  -- Soundness of EVERY `es ∈ cands`!
  have hsound_cand : ∀ es ∈ cands, ∀ i p, stepOf es = some (i, p) →
      ∃ hi : i < Pe.verts.length, fi < i ∧ IntDisjReach Ge U s (Pe.verts[i]'hi) ∧
        p = pay htf j i := by
    intro es hes i p hst
    obtain ⟨hes_mem, hes_pred⟩ := List.mem_filter.mp hes
    simp only [Bool.and_eq_true, beq_iff_eq] at hes_pred
    simp only [entrySLabel, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_finRange, true_and] at hes_mem
    obtain ⟨htf1, _, bs1, _, ⟨j1, hj1⟩, hsf1, _, ⟨k, hk⟩, hmap⟩ := hes_mem
    obtain ⟨hk1, hk2, hk3, hk4⟩ :=
      mkClaimZSEntry_keys DT rev pay s htf1 bs1 ⟨j1, hj1⟩ hsf1 ⟨k, hk⟩
    have hhtf1 : htf1 = htf :=
      hk1.symm.trans ((congrArg ClaimZSEntry.htf hmap).trans hes_pred.1.1.1)
    have hbs1 : bs1 = b_s :=
      hk2.symm.trans ((congrArg ClaimZSEntry.childBit hmap).trans hes_pred.1.1.2)
    have hj1_eq : j1 = j := hk3.symm.trans ((congrArg ClaimZSEntry.sepIdx hmap).trans hes_pred.1.2)
    have hhsf1 : hsf1 = hsf := hk4.symm.trans ((congrArg ClaimZSEntry.hsf hmap).trans hes_pred.2)
    subst htf1; subst bs1; subst j1; subst hsf1
    let eb := (DT.bdrySubPaths hsf)[k]'hk
    let Psf := dirPath eb.path rev
    by_cases hdirect : eb.ancPiece = htf ∧ eb.sepIdx = j
    · -- Direct subpath candidate
      rw [mkClaimZSEntry_of_direct DT rev pay s htf b_s ⟨j, hj1⟩ hsf ⟨k, hk⟩ hdirect] at hmap
      dsimp only at hmap
      rw [← hmap] at hst
      simp only [stepOf, Option.map_none, inOptInterval_none, Bool.or_self, Bool.false_eq_true,
        ↓reduceIte, optMinPayload_none_right] at hst
      cases hm : firstIntDisj (dirDigraph G rev) (DT.interior hsf : Set V) s
          (dirPath ((DT.bdrySubPaths hsf)[k]'hk).path rev) with
      | none =>
        rw [hm] at hst
        simp only [Option.map_none] at hst
        cases hbind : ((entryFLabel DT vid rev pay f).zEntries.find?
          fun ef ↦ ef.hsf == hsf && ef.psfIdx == k).bind ClaimZFEntry.firstZAfter with
        | none => rw [hbind] at hst; simp at hst
        | some _ => rw [hbind] at hst; simp at hst
      | some m =>
        rw [hm] at hst
        simp only [Option.map_some] at hst
        set idx := if rev then Pe.verts.length - (eb.offset + eb.path.verts.length) +
          m else eb.offset + m
        split_ifs at hst with hlt
        · have hstep_eq : optMinPayload (some (idx, pay htf j idx)) none = some (i, p) := by
            convert hst using 2
            cases ((entryFLabel DT vid rev pay f).zEntries.find?
              fun ef ↦ ef.hsf == hsf && ef.psfIdx == k).bind ClaimZFEntry.firstZAfter <;> simp
          simp only [optMinPayload_none_right, Option.some.injEq, Prod.mk.injEq] at hstep_eq
          obtain ⟨rfl, rfl⟩ := hstep_eq
          obtain ⟨hm_lt, hrm, _⟩ := firstIntDisj_eq_some_iff.mp hm
          obtain ⟨w, hw_hsf, hsw, hwm⟩ := intDisjReach_iff.mp hrm
          obtain ⟨hidx_lt, hget_idx⟩ :=
            bdrySubPath_dirPath_getElem DT hj hk hdirect.1 hdirect.2 rev hm_lt
          refine ⟨hidx_lt, hlt, ?_, rfl⟩
          exact intDisjReach_iff.mpr
            ⟨w, hhsf_int_sub_U hw_hsf, hsw.mono_set (fun x hx ↦ hhsf_int_sub_U hx),
              hget_idx.symm ▸ hwm⟩
        · have hstep_eq : optMinPayload none none = some (i, p) := by
            convert hst using 2
            cases ((entryFLabel DT vid rev pay f).zEntries.find?
              fun ef ↦ ef.hsf == hsf && ef.psfIdx == k).bind ClaimZFEntry.firstZAfter <;> simp
          simp at hstep_eq
    · -- Non-direct candidate: either `hcond` holds (Claim 1 intervals) or `none`!
      rw [mkClaimZSEntry_of_not_direct DT rev pay s htf b_s ⟨j, hj1⟩ hsf ⟨k, hk⟩ hdirect] at hmap
      dsimp only [mkClaimZSEntryElse] at hmap
      split_ifs at hmap with hcond
      · rw [← hmap] at hst
        -- Extract `hsub`, `pidx`, `hpidx`, `hreach_p` from `hcond`
        have hC' := hcond.choose_spec.choose
        have hsub : htf ++ [b_s] <+: eb.ancPiece := hcond.choose_spec.choose_spec.choose
        set pidx := hcond.choose_spec.choose_spec.choose_spec.choose
        have hpidx : pidx < Psf.verts.length :=
          hcond.choose_spec.choose_spec.choose_spec.choose_spec.choose
        have hfp : Psf.firstReach U s = some pidx :=
          hcond.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
        have hsp_U : ReachableIn Ge U s (Psf.verts[pidx]'hpidx) :=
          (DirectedPath.firstReach_eq_some_iff.mp hfp).2.1
        have hz_pos : 0 < Psf.verts.length := by omega
        -- `hsub` uniquely determines `b_s' = b_s` in `hfind_fZ`!
        have hb_uniq : ∀ b_s' : Bool, htf ++ [b_s'] <+: eb.ancPiece → b_s' = b_s := by
          intro b_s' hpre'
          obtain ⟨t1, ht1⟩ := hsub; obtain ⟨t2, ht2⟩ := hpre'
          have heq := ht1.trans ht2.symm
          simp only [List.append_assoc, List.cons_append, List.nil_append] at heq
          exact ((List.cons.inj (List.append_cancel_left heq)).1).symm
        have hsub_ex : ∃ b_s' : Bool, htf ++ [b_s'] <+: eb.ancPiece := ⟨b_s, hsub⟩
        have hch_eq : hsub_ex.choose = b_s := hb_uniq _ hsub_ex.choose_spec
        -- Extract Claim 1 interval properties
        have hanc_all : eb.ancPiece ∈ DT.allPieces :=
          DT.prefix_mem_allPieces (mem_strictAncestors_iff.mp eb.ancMem).1 hhsf_all
        have hPsf_sub_U : ∀ m, ∀ hm : m < Psf.verts.length,
          Psf.verts[m]'hm ∈ DT.interior (htf ++ [b_s]) := by
          intro m hm
          have hmem : Psf.verts[m]'hm ∈ eb.path.verts :=
            (mem_dirPath_verts (rev := rev)).mp (List.getElem_mem hm)
          obtain ⟨r, hr, hreq⟩ := List.getElem_of_mem hmem
          have hv_eq := ((DT.sepPaths eb.ancPiece)[eb.sepIdx]'eb.sepIdxLt).subset_sepVerts _
            (hreq ▸ eb.get_eq r hr ▸ List.getElem_mem _)
          rcases DT.sepVerts_subset_or_disjoint_interior hhc_all hanc_all with ⟨_, hss⟩ | ⟨hnp, _⟩
          · exact hss hv_eq
          · exact (hnp hsub).elim
        have hzp : ReachableIn Ge U (Psf.verts[0]'hz_pos) (Psf.verts[pidx]'hpidx) :=
          Psf.reachableIn_of_le (Nat.zero_le pidx) hpidx fun m hm _ _ ↦ hPsf_sub_U m hm
        let hex2 := claim_z_two_intervals DT hC' hj b_s rev
          (hPsf_sub_U 0 hz_pos) (hPsf_sub_U pidx hpidx) hzp
        have h2spec := hex2.choose_spec.choose_spec
        let I₁ := hex2.choose
        let I₂ := hex2.choose_spec.choose
        -- Evaluate `stepOf` using `hfind_fZ k hk`!
        have hvf_eq : ((entryFLabel DT vid rev pay f).zEntries.find?
            fun ef ↦ ef.hsf == hsf && ef.psfIdx == k).bind ClaimZFEntry.firstZAfter =
            (firstIntDisjAfter Ge U (Psf.verts[0]'hz_pos) Pe fi).map fun r ↦ (r, pay htf j r) := by
          rw [hfind_fZ k hk]
          dsimp only
          rw [dite_eq_left_of_eq_true (eq_true hz_pos), dite_eq_left_of_eq_true (eq_true hsub_ex)]
          simp only [hch_eq]; rfl
        dsimp only [stepOf] at hst
        simp only [optMinPayload_none_left] at hst
        rw [hvf_eq] at hst
        cases hv : firstIntDisjAfter Ge U (Psf.verts[0]'hz_pos) Pe fi with
        | none => simp only [hv, Option.map_none] at hst; simp at hst
        | some vidx =>
          simp only [hv, Option.map_some] at hst
          have hv_spec := firstIntDisjAfter_eq_some_iff.mp hv
          have hv_inZ : vidx ∈ (Finset.range Pe.verts.length).filter fun q ↦
              ∃ hq : q < Pe.verts.length,
                IntDisjReach Ge U (Psf.verts[0]'hz_pos) (Pe.verts[q]'hq) :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv_spec.1, hv_spec.1, hv_spec.2.2.1⟩
          -- Note `(o.map fun ab ↦ (ab, pay htf j ab.1)).map Prod.fst = o`!
          have hmap_fst : ∀ (o : Option (ℕ × ℕ)),
              (o.map fun ab ↦ (ab, pay htf j ab.1)).map Prod.fst = o :=
            fun o ↦ by cases o <;> rfl
          simp only [hmap_fst] at hst
          split_ifs at hst with hin
          · simp only [Option.some.injEq, Prod.mk.injEq] at hst
            obtain ⟨rfl, rfl⟩ := hst
            have hin_or : inOptInterval I₁ vidx = true ∨ inOptInterval I₂ vidx = true :=
              Bool.or_eq_true _ _ |>.mp hin
            have hv_inP := (h2spec.1 vidx hv_inZ).mpr hin_or
            obtain ⟨_, hlt, hpr⟩ := Finset.mem_filter.mp hv_inP
            exact ⟨hlt, hv_spec.2.1, hpr.of_reachable_trans hsp_U, rfl⟩
          · -- Returned one of `I₁.start` or `I₂.start` (which is `> fi` and `∈ Pz_p`!)
            have hor : (match I₁.map fun ab ↦ (ab, pay htf j ab.1) with
                | none => none | some ((a1, _), p1) => if fi < a1 then some (a1, p1) else none) =
                  some (i, p) ∨
              (match I₂.map fun ab ↦ (ab, pay htf j ab.1) with
                | none => none | some ((a2, _), p2) => if fi < a2 then some (a2, p2) else none) =
                  some (i, p) := optMinPayload_eq_some hst
            rcases hor with hc1 | hc2
            · cases hI1 : I₁ with
              | none => rw [hI1] at hc1; cases hc1
              | some ab =>
                rw [hI1] at hc1
                simp only [Option.map_some] at hc1
                split_ifs at hc1 with hlt
                simp only [Option.some.injEq, Prod.mk.injEq] at hc1
                obtain ⟨rfl, rfl⟩ := hc1
                have ha_inP := (h2spec.2.1 ab.1 ab.2 hI1).2.1
                obtain ⟨_, halt, hpr⟩ := Finset.mem_filter.mp ha_inP
                exact ⟨halt, hlt, hpr.of_reachable_trans hsp_U, rfl⟩
            · cases hI2 : I₂ with
              | none => rw [hI2] at hc2; cases hc2
              | some ab =>
                rw [hI2] at hc2
                simp only [Option.map_some] at hc2
                split_ifs at hc2 with hlt
                simp only [Option.some.injEq, Prod.mk.injEq] at hc2
                obtain ⟨rfl, rfl⟩ := hc2
                have ha_inP := (h2spec.2.2.1 ab.1 ab.2 hI2).2.1
                obtain ⟨_, halt, hpr⟩ := Finset.mem_filter.mp ha_inP
                exact ⟨halt, hlt, hpr.of_reachable_trans hsp_U, rfl⟩
      · -- `¬ hcond`: all fields are `none`!
        rw [← hmap] at hst
        dsimp only [stepOf] at hst
        cases hbind : ((entryFLabel DT vid rev pay f).zEntries.find?
          fun ef ↦ ef.hsf == hsf && ef.psfIdx == k).bind ClaimZFEntry.firstZAfter with
        | none => rw [hbind] at hst; simp at hst
        | some v =>
          rw [hbind] at hst
          simp only [Option.map_none, inOptInterval_none, Bool.or_self, Bool.false_eq_true,
            ↓reduceIte, optMinPayload_none_left] at hst
          cases hst
  -- Completeness: any `q > fi` with `IntDisjReach Ge U s Pe[q]` is matched by some `es ∈ cands`
  -- giving `some (i', _)` with `i' ≤ q`!
  have hcomp : ∀ q, ∀ hq : q < Pe.verts.length, fi < q → IntDisjReach Ge U s (Pe.verts[q]'hq) →
      ∃ es ∈ cands, ∃ i' p', stepOf es = some (i', p') ∧ i' ≤ q := by
    intro q hq hfq hrq
    obtain ⟨w, hwU, hsw, hwq⟩ := intDisjReach_iff.mp hrq
    -- Notice `Pe[q] ∈ DT.sepVerts htf`, so `Pe[q] ∉ U`, hence `Pe[q] ∉ DT.interior hsf`!
    have hq_sep : Pe.verts[q]'hq ∈ DT.sepVerts htf :=
      ((DT.sepPaths htf)[j]'hj).subset_sepVerts _
        ((mem_dirPath_verts (rev := rev)).mp (List.getElem_mem hq))
    have hq_notU : Pe.verts[q]'hq ∉ U := by
      intro hmem
      have h1 := DT.prefix_home_of_mem_interior hhc_all hmem
      have h2 := DT.eq_home_of_mem_sepVerts hhtf_all hq_sep
      rw [← h2] at h1
      have := h1.length_le; simp at this
    have hq_not_hsf_int : Pe.verts[q]'hq ∉ DT.interior hsf := fun h ↦ hq_notU (hhsf_int_sub_U h)
    -- Build the full walk `l` from `s` to `Pe[q]` (`l.dropLast` in `U`, last vertex `Pe[q]`)
    obtain ⟨l0, hch0, hh0, hl0, hU0⟩ := reachableIn_iff_exists_list.mp hsw
    have hne0 : l0 ≠ [] := fun h0 ↦ by simp [h0] at hh0
    let l := l0 ++ [Pe.verts[q]'hq]
    have hl_ne : l ≠ [] := by simp [l]
    have hl_ch : l.IsChain Ge.Adj := by
      rw [List.isChain_iff_getElem] at hch0 ⊢
      intro m hm
      simp only [l, List.length_append, List.length_singleton] at hm
      by_cases hm0 : m + 1 < l0.length
      · simp only [l, List.getElem_append_left (by omega : m < l0.length),
          List.getElem_append_left hm0]
        exact hch0 m hm0
      · have hmeq : m = l0.length - 1 := by omega
        have hm1 : m + 1 = l0.length := by omega
        simp only [l, List.getElem_append_left (by omega : m < l0.length), hm1,
          List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
        have hlast0 : l0[m]'(by omega) = w := by
          have := List.getLast?_eq_some_getLast hne0
          rw [hl0] at this
          have := Option.some.inj this.symm
          rw [List.getLast_eq_getElem] at this
          simpa [hmeq] using this
        rw [hlast0]; exact hwq
    -- Find a vertex `x ∈ DT.bdry hsf` on `l` (either `x = s` if `s ∈ DT.bdry hsf`, or the first
    -- exit from `DT.interior hsf` along `l`)!
    have hex_x : ∃ m, ∃ hm : m < l.length, l[m]'hm ∈ DT.bdry hsf ∧
        ∀ r, ∀ hr : r < m, l[r]'(lt_trans hr hm) ∈ DT.interior hsf := by
      by_cases hs_b : s ∈ DT.bdry hsf
      · refine ⟨0, List.length_pos_of_ne_nil hl_ne, ?_, fun _ hr ↦ by omega⟩
        have h0 : l[0]'(List.length_pos_of_ne_nil hl_ne) = s := by
          have := List.head?_eq_some_head hne0; rw [hh0] at this
          have := Option.some.inj this.symm
          rw [List.head_eq_getElem_zero] at this
          simpa [l, List.getElem_append_left (List.length_pos_of_ne_nil hne0)] using this
        rwa [h0]
      · have hs_int : s ∈ DT.interior hsf := DT.mem_interior_iff_notMem_bdry.mpr ⟨hs_hsf, hs_b⟩
        have hexit : ∃ r, ∃ hr : r < l.length, l[r]'hr ∉ DT.interior hsf :=
          ⟨l0.length, by simp [l], by simp [l, hq_not_hsf_int]⟩
        let m := Nat.find hexit
        obtain ⟨hm, hm_not⟩ := Nat.find_spec hexit
        have hm0 : 0 < m := by
          by_contra h0; have hm_zero : m = 0 := by omega
          have hget0 : l[m]'hm = s := by
            have hh1 := List.head?_eq_some_head hne0; rw [hh0] at hh1
            have hh2 := Option.some.inj hh1.symm
            rw [List.head_eq_getElem_zero] at hh2
            simpa [l, hm_zero, List.getElem_append_left (List.length_pos_of_ne_nil hne0)] using hh2
          exact hm_not (hget0 ▸ hs_int)
        have hprev_in : l[m - 1]'(by omega) ∈ DT.interior hsf := by
          by_contra hnot; exact Nat.find_min hexit (show m - 1 < m by omega) ⟨by omega, hnot⟩
        have hadj : Ge.Adj (l[m - 1]'(by omega)) (l[m]'hm) := by
          have := List.isChain_iff_getElem.mp hl_ch (m - 1) (by omega)
          simpa [Nat.sub_add_cancel hm0] using this
        have hadj_or : G.Adj (l[m - 1]'(by omega)) (l[m]'hm) ∨
          G.Adj (l[m]'hm) (l[m - 1]'(by omega)) := dirDigraph_adj_or hadj
        have hmem_v : l[m]'hm ∈ DT.pieceVerts hsf :=
          DT.adj_in_pieceVerts_of_mem_interior hhsf_all hprev_in hadj_or
        have hmem_b : l[m]'hm ∈ DT.bdry hsf := by
          by_contra hnb; exact hm_not (DT.mem_interior_iff_notMem_bdry.mpr ⟨hmem_v, hnb⟩)
        exact ⟨m, hm, hmem_b, fun r hr ↦ by
          by_contra hnot; exact Nat.find_min hexit hr ⟨lt_trans hr hm, hnot⟩⟩
    obtain ⟨m, hm, hx_bdry, hbefore_hsf⟩ := hex_x
    set x := l[m]'hm
    obtain ⟨eb, heb, hx_eb⟩ := (DT.mem_bdry_iff_exists_bdrySubPaths hhsf_all x).mp hx_bdry
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem heb
    let eb := (DT.bdrySubPaths hsf)[k]'hk
    let Psf := dirPath eb.path rev
    have hx_Psf : x ∈ Psf.verts := (mem_dirPath_verts (rev := rev)).mpr hx_eb
    obtain ⟨ix, hix, hget_ix⟩ := List.getElem_of_mem hx_Psf
    -- Check `eb.ancPiece` vs `htf`!
    have hanc_pre_hsf : eb.ancPiece <+: hsf ∧ eb.ancPiece ≠ hsf :=
      mem_strictAncestors_iff.mp eb.ancMem
    have hanc_all : eb.ancPiece ∈ DT.allPieces := DT.prefix_mem_allPieces hanc_pre_hsf.1 hhsf_all
    have hx_sep_anc : x ∈ DT.sepVerts eb.ancPiece := by
      obtain ⟨r, hr, hreq⟩ := List.getElem_of_mem hx_eb
      exact ((DT.sepPaths eb.ancPiece)[eb.sepIdx]'eb.sepIdxLt).subset_sepVerts _
        (hreq ▸ eb.get_eq r hr ▸ List.getElem_mem _)
    have hx_home : DT.home x = eb.ancPiece := (DT.eq_home_of_mem_sepVerts hanc_all hx_sep_anc).symm
    -- Every vertex of `l` lies in `DT.interior htf` (`U ⊆ interior htf` and `Pe[q] ∈ sepVerts htf ⊆
    -- interior htf`)!
    have hx_in_htf : x ∈ DT.interior htf := by
      simp only [l, List.length_append, List.length_singleton] at hm
      by_cases hm0 : m < l0.length
      · have hxU : x ∈ U := by
          simpa [x, l, List.getElem_append_left hm0] using hU0 _ (List.getElem_mem hm0)
        exact DT.mem_interior_of_prefix_home
          (List.IsPrefix.trans ⟨[b_s], rfl⟩ (DT.prefix_home_of_mem_interior hhc_all hxU))
      · have hmeq : m = l0.length := by omega
        have hx_eq : x = Pe.verts[q]'hq := by
          simp [x, l, List.getElem_append_right (by omega : l0.length ≤ m), hmeq]
        exact hx_eq ▸ DT.sepVerts_subset_interior htf hq_sep
    have hhtf_pre_anc : htf <+: eb.ancPiece :=
      hx_home ▸ DT.prefix_home_of_mem_interior hhtf_all hx_in_htf
    -- Split: `eb.ancPiece = htf` (Case 2) vs `htf < eb.ancPiece` (Case 3)!
    by_cases hanc_eq : eb.ancPiece = htf
    · -- Case 2: `x ∈ DT.sepVerts htf`, so `x ∉ U`, forcing `m = l0.length` and `x = Pe[q]`!
      have hx_notU : x ∉ U := fun h ↦ by
        have h1 := DT.prefix_home_of_mem_interior hhc_all h
        rw [hx_home, hanc_eq] at h1
        have := h1.length_le; simp at this
      have hm_eq : m = l0.length := by
        simp only [l, List.length_append, List.length_singleton] at hm
        by_contra hne
        have hm0 : m < l0.length := by omega
        exact hx_notU (by simpa [x, l,
          List.getElem_append_left hm0] using hU0 _ (List.getElem_mem hm0))
      have hx_eq_q : x = Pe.verts[q]'hq := by
        simp [x, l, List.getElem_append_right (by omega : l0.length ≤ m), hm_eq]
      -- Since `x = Pe[q] ∈ (DT.sepPaths htf)[j]` AND `x ∈ (DT.sepPaths htf)[eb.sepIdx]`, `eb.sepIdx
      -- = j`!
      have hsep_eq : eb.sepIdx = j := by
        by_contra hne_j
        have hq_in_j : Pe.verts[q]'hq ∈ ((DT.sepPaths htf)[j]'hj).path.verts :=
          mem_dirPath_verts.mp (List.getElem_mem hq)
        have hq_in_eb :
            Pe.verts[q]'hq ∈ ((DT.sepPaths htf)[eb.sepIdx]'(hanc_eq ▸ eb.sepIdxLt)).path.verts := by
          rw [← hx_eq_q]
          obtain ⟨r, hr, hreq⟩ := List.getElem_of_mem hx_eb
          have hr' : r < eb.path.verts.length := hr
          have h1 := eb.get_eq r hr'
          have h2 : ((DT.sepPaths eb.ancPiece)[eb.sepIdx]'eb.sepIdxLt).path.verts[eb.offset + r]'(by
              have := eb.sub_sep; omega) ∈
              ((DT.sepPaths eb.ancPiece)[eb.sepIdx]'eb.sepIdxLt).path.verts := List.getElem_mem _
          rw [h1, hreq] at h2
          have hcast : ∀ (p₁ p₂ : PieceId) (_ : p₁ = p₂) (idx : ℕ)
              (hs₁ : idx < (DT.sepPaths p₁).length) (hs₂ : idx < (DT.sepPaths p₂).length),
              x ∈ ((DT.sepPaths p₁)[idx]'hs₁).path.verts →
              x ∈ ((DT.sepPaths p₂)[idx]'hs₂).path.verts := by
            rintro p _ rfl idx _ _ h; exact h
          exact hcast _ _ hanc_eq eb.sepIdx eb.sepIdxLt (hanc_eq ▸ eb.sepIdxLt) h2
        exact DT.sepPaths_pairwise_disjoint hhtf_all (hanc_eq ▸ eb.sepIdxLt) hj hne_j
          hq_in_eb hq_in_j
      -- Also `IntDisjReach Ge (DT.interior hsf) s x` (from `l.take (m + 1)`)!
      have hm_pos : 0 < m := by
        by_contra h0; have : m = 0 := by omega
        have hxs : x = s := by
          have := List.head?_eq_some_head hne0; rw [hh0] at this
          have := Option.some.inj this.symm; rw [List.head_eq_getElem_zero] at this
          simpa [x, l, ‹m =
            0›, List.getElem_append_left (List.length_pos_of_ne_nil hne0)] using this
        exact hx_notU (hxs ▸ hs_U)
      have hint_hsf_x : IntDisjReach Ge (DT.interior hsf : Set V) s x := by
        rw [intDisjReach_iff]
        refine ⟨l[m - 1]'(by omega), hbefore_hsf (m - 1) (by omega), ?_, ?_⟩
        · rw [reachableIn_iff_exists_list]
          have hlen_t : (l.take m).length = m := by
            rw [List.length_take, Nat.min_eq_left (by omega)]
          refine ⟨l.take m, ?_, ?_, ?_, fun v hv ↦ ?_⟩
          · rw [List.isChain_iff_getElem] at hl_ch ⊢
            intro r hr; rw [hlen_t] at hr; simp only [List.getElem_take]; exact hl_ch r (by omega)
          · rw [List.head?_take, ite_eq_right_iff.mpr (fun _ ↦ by omega)]
            simp [l, List.head?_append_of_ne_nil _ hne0, hh0]
          · rw [List.getLast?_eq_getElem?, hlen_t,
              List.getElem?_eq_getElem (by omega : m - 1 < (l.take m).length), List.getElem_take]
          · obtain ⟨r, hr, hvr⟩ := List.getElem_of_mem hv
            rw [hlen_t] at hr; rw [List.getElem_take] at hvr
            exact hvr ▸ hbefore_hsf r hr
        · have := List.isChain_iff_getElem.mp hl_ch (m - 1) (by omega)
          simpa [Nat.sub_add_cancel hm_pos, x] using this
      -- Now evaluate `es` at `(htf, b_s, j, hsf, k)`!
      have hdirect : eb.ancPiece = htf ∧ eb.sepIdx = j := ⟨hanc_eq, hsep_eq⟩
      cases hfm : firstIntDisj Ge (DT.interior hsf : Set V) s Psf with
      | none =>
        rw [firstIntDisj_eq_none_iff] at hfm
        exact (hfm ix hix (hget_ix.symm ▸ hint_hsf_x)).elim
      | some m0 =>
        obtain ⟨hm0_lt, hm0_r, hm0_min⟩ := firstIntDisj_eq_some_iff.mp hfm
        have hm0_le : m0 ≤ ix := hm0_min ix hix (hget_ix.symm ▸ hint_hsf_x)
        set idx0 := if rev then Pe.verts.length - (eb.offset + eb.path.verts.length) +
          m0 else eb.offset + m0
        set idx_x := if rev then Pe.verts.length - (eb.offset + eb.path.verts.length) +
          ix else eb.offset + ix
        obtain ⟨hidx0_lt, hget0⟩ :=
          bdrySubPath_dirPath_getElem DT hj hk hdirect.1 hdirect.2 rev hm0_lt
        obtain ⟨hidxx_lt, hgetx⟩ := bdrySubPath_dirPath_getElem DT hj hk hdirect.1 hdirect.2 rev hix
        have hidxx_eq : idx_x = q :=
          (List.Nodup.getElem_inj_iff Pe.nodup).mp (hgetx.trans (hget_ix.trans hx_eq_q))
        have hidx0_le_q : idx0 ≤ q := by
          rw [← hidxx_eq]; dsimp only [idx0, idx_x]; split_ifs <;> omega
        -- Crucial: `fi < idx0` because `f ∉ DT.pieceVerts hsf`, so `f ∉ Psf.verts`, and `idx_x = q
        -- > fi`!
        have hfi_lt_idx0 : fi < idx0 := by
          by_contra hge
          have hfi_ge_start : (if rev then Pe.verts.length - (eb.offset +
            eb.path.verts.length) else eb.offset) ≤ fi := by
            dsimp only [idx0] at hge; split_ifs at hge ⊢ <;> omega
          have hPsf_len : Psf.verts.length = eb.path.verts.length :=
            length_dirPath_verts eb.path rev
          have hfi_lt_end : fi < (if rev then Pe.verts.length - (eb.offset +
            eb.path.verts.length) else eb.offset) + Psf.verts.length := by
            dsimp only [idx_x] at hidxx_eq
            have : idx_x < (if rev then Pe.verts.length - (eb.offset +
              eb.path.verts.length) else eb.offset) + Psf.verts.length := by
              dsimp only [idx_x]; split_ifs <;> omega
            omega
          -- So `fi` lies inside `Psf`, forcing `f ∈ eb.path.verts ⊆ DT.pieceVerts hsf` —
          -- CONTRADICTION!
          let m_f := fi - (if rev then Pe.verts.length - (eb.offset +
            eb.path.verts.length) else eb.offset)
          have hmf_lt : m_f < Psf.verts.length := by
            dsimp only [m_f]; split_ifs at hfi_ge_start hfi_lt_end ⊢ <;> omega
          obtain ⟨hmf_idx, hget_mf⟩ :=
            bdrySubPath_dirPath_getElem DT hj hk hdirect.1 hdirect.2 rev hmf_lt
          have hidx_mf_eq : (if rev then Pe.verts.length - (eb.offset + eb.path.verts.length) +
            m_f else eb.offset + m_f) = fi := by
            dsimp only [m_f]; split_ifs at hfi_ge_start hfi_lt_end ⊢ <;> omega
          have hf_in_Psf : f ∈ Psf.verts := by
            have hveq : Pe.verts[fi]'hfi_lt = (dirPath eb.path rev).verts[m_f]'hmf_lt :=
              Eq.trans (by congr 1; exact hidx_mf_eq.symm) hget_mf
            rw [← hfi_eq, hveq]; exact List.getElem_mem hmf_lt
          exact hf_nhsf (DT.mem_bdry_iff.mp
            (eb.subset_bdry f ((mem_dirPath_verts (rev := rev)).mp hf_in_Psf))).1
        let es : ClaimZSEntry α := ⟨htf, b_s, j, hsf, k, some (idx0, pay htf j idx0), none, none⟩
        have hes_cands : es ∈ cands := by
          refine List.mem_filter.mpr ⟨?_, by simp [es]⟩
          simp only [entrySLabel, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_map, List.mem_finRange, true_and]
          refine ⟨htf, DT.mem_ancPieces_iff_mem_ancPiecesList.mp hhtf_anc_s, b_s,
            by cases b_s <;> simp, ⟨j, hj⟩,
            hsf, DT.mem_ancPieces_iff_mem_ancPiecesList.mp hhsf_s, ⟨k, hk⟩, ?_⟩
          rw [mkClaimZSEntry_of_direct DT rev pay s htf b_s ⟨j, hj⟩ hsf ⟨k, hk⟩ hdirect]
          dsimp only
          have hfm' : firstIntDisj (dirDigraph G rev) (DT.interior hsf : Set V) s
              (dirPath eb.path rev) = some m0 := hfm
          rw [hfm']; rfl
        refine ⟨es, hes_cands, idx0, pay htf j idx0, ?_, hidx0_le_q⟩
        dsimp only [stepOf, es]
        simp only [hfi_lt_idx0, ↓reduceIte]
        cases ((entryFLabel DT vid rev pay f).zEntries.find?
          fun ef ↦ ef.hsf == hsf && ef.psfIdx == k).bind ClaimZFEntry.firstZAfter with
        | none => exact optMinPayload_none_right _
        | some v =>
          dsimp only
          rw [Option.map_none, inOptInterval_none, Bool.or_self]
          simp
    · -- Case 3: `htf` is a STRICT prefix of `eb.ancPiece`!
      -- Since `eb.ancPiece <+: hsf` and `htf ++ [b_s] <+: hsf`, we MUST have `htf ++ [b_s] <+:
      -- eb.ancPiece`!
      have hsub : htf ++ [b_s] <+: eb.ancPiece := by
        obtain ⟨b', hb'⟩ := exists_child_prefix_of_strictPrefix hhtf_pre_anc (Ne.symm hanc_eq)
        have hb'_eq : b' = b_s := by
          obtain ⟨t1, ht1⟩ := hb'.trans hanc_pre_hsf.1
          obtain ⟨t2, ht2⟩ := hhc_strict_hsf.1
          have heq := ht1.trans ht2.symm
          simp only [List.append_assoc, List.cons_append, List.nil_append] at heq
          exact (List.cons.inj (List.append_cancel_left heq)).1
        exact hb'_eq ▸ hb'
      have hnot_dir : ¬ (eb.ancPiece = htf ∧ eb.sepIdx = j) := fun h ↦ hanc_eq h.1
      -- Every vertex of `Psf` lies in `U`!
      have hPsf_sub_U : ∀ r, ∀ hr : r < Psf.verts.length,
        Psf.verts[r]'hr ∈ DT.interior (htf ++ [b_s]) := by
        intro r hr
        have hmem : Psf.verts[r]'hr ∈ eb.path.verts := mem_dirPath_verts.mp (List.getElem_mem hr)
        obtain ⟨t, ht, hteq⟩ := List.getElem_of_mem hmem
        have hv_eq := ((DT.sepPaths eb.ancPiece)[eb.sepIdx]'eb.sepIdxLt).subset_sepVerts _
          (hteq ▸ eb.get_eq t ht ▸ List.getElem_mem _)
        rcases DT.sepVerts_subset_or_disjoint_interior hhc_all hanc_all with ⟨_, hss⟩ | ⟨hnp, _⟩
        · exact hss hv_eq
        · exact (hnp hsub).elim
      -- Since `x ∈ U` (`hPsf_sub_U ix hix`), `m < l0.length`, so `s ⇝ x` in `U` and `IntDisjReach
      -- Ge U x Pe[q]`!
      have hm_lt0 : m < l0.length := by
        simp only [l, List.length_append, List.length_singleton] at hm
        by_contra hge
        have hmeq : m = l0.length := by omega
        have hxq : x = Pe.verts[q]'hq := by
          simp [x, l, List.getElem_append_right (by omega : l0.length ≤ m), hmeq]
        exact hq_notU (hxq ▸ hget_ix ▸ hPsf_sub_U ix hix)
      have hsx_U : ReachableIn Ge U s x := by
        rw [reachableIn_iff_exists_list]
        have hlen_t : (l0.take (m + 1)).length = m + 1 := by
          rw [List.length_take, Nat.min_eq_left (by omega)]
        refine ⟨l0.take (m + 1), ?_, ?_, ?_, fun v hv ↦ hU0 v (List.mem_of_mem_take hv)⟩
        · rw [List.isChain_iff_getElem] at hch0 ⊢
          intro r hr; rw [hlen_t] at hr; simp only [List.getElem_take]; exact hch0 r (by omega)
        · rw [List.head?_take, ite_eq_right_iff.mpr (fun _ ↦ by omega), hh0]
        · rw [List.getLast?_eq_getElem?, hlen_t, Nat.add_sub_cancel,
            List.getElem?_eq_getElem (by omega : m < (l0.take (m + 1)).length), List.getElem_take]
          simp [x, l, List.getElem_append_left hm_lt0]
      have hxw_U : ReachableIn Ge U x w := by
        rw [reachableIn_iff_exists_list]
        refine ⟨l0.drop m, ?_, ?_, ?_, fun v hv ↦ hU0 v (List.mem_of_mem_drop hv)⟩
        · rw [List.isChain_iff_getElem] at hch0 ⊢
          intro r hr; simp only [List.length_drop] at hr; simp only [List.getElem_drop]
          simpa [Nat.add_assoc] using hch0 (m + r) (by omega)
        · rw [List.head?_drop, List.getElem?_eq_getElem hm_lt0]
          simp [x, l, List.getElem_append_left hm_lt0]
        · rw [List.getLast?_drop, ite_eq_right_iff.mpr (fun _ ↦ by omega), hl0]
      have hxq_id : IntDisjReach Ge U x (Pe.verts[q]'hq) :=
        intDisjReach_iff.mpr ⟨w, hwU, hxw_U, hwq⟩
      -- So `pidx := Psf.firstReach U s` exists (`pidx ≤ ix`), and `Psf[pidx]` reaches `Pe[q]`!
      cases hfp : Psf.firstReach U s with
      | none =>
        exact ((DirectedPath.firstReach_eq_none_iff.mp hfp) ix hix (hget_ix.symm ▸ hsx_U)).elim
      | some pidx =>
        obtain ⟨hpidx, hsp_U, hmin_p⟩ := DirectedPath.firstReach_eq_some_iff.mp hfp
        have hp_le_ix : pidx ≤ ix := hmin_p ix hix (hget_ix.symm ▸ hsx_U)
        have hpx_U : ReachableIn Ge U (Psf.verts[pidx]'hpidx) x :=
          hget_ix ▸ Psf.reachableIn_of_le hp_le_ix hix fun r hr _ _ ↦ hPsf_sub_U r hr
        have hpq_id : IntDisjReach Ge U (Psf.verts[pidx]'hpidx) (Pe.verts[q]'hq) :=
          hxq_id.of_reachable_trans hpx_U
        have hz_pos : 0 < Psf.verts.length := by omega
        have hzp_U : ReachableIn Ge U (Psf.verts[0]'hz_pos) (Psf.verts[pidx]'hpidx) :=
          Psf.reachableIn_of_le (Nat.zero_le pidx) hpidx fun r hr _ _ ↦ hPsf_sub_U r hr
        have hzq_id : IntDisjReach Ge U (Psf.verts[0]'hz_pos) (Pe.verts[q]'hq) :=
          hpq_id.of_reachable_trans hzp_U
        -- Thus `hcond` holds in `entrySLabel`!
        have hcond : ∃ (C' : List V) (_hC' : DT.nodeCycle htf = some C')
            (_hsub' : htf ++ [b_s] <+: eb.ancPiece) (pidx' : ℕ)
            (_hpidx' : pidx' < Psf.verts.length),
            Psf.firstReach U s = some pidx' ∧ eb.ancPiece ∈ DT.allPieces :=
          ⟨C, hC, hsub, pidx, hpidx, hfp, hanc_all⟩
        -- Note `hcond.choose_spec...` picks the EXACT same `pidx` (since `firstReach = some pidx`)!
        have hpidx_eq : hcond.choose_spec.choose_spec.choose_spec.choose = pidx :=
          Option.some.inj
            (hcond.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1.symm.trans hfp)
        let hex2 := claim_z_two_intervals DT hcond.choose_spec.choose hj b_s rev
          (hPsf_sub_U 0 hz_pos)
          (hPsf_sub_U _ hcond.choose_spec.choose_spec.choose_spec.choose_spec.choose)
          (Psf.reachableIn_of_le (Nat.zero_le _) _ fun r hr _ _ ↦ hPsf_sub_U r hr)
        let I₁ := hex2.choose
        let I₂ := hex2.choose_spec.choose
        have h2spec := hex2.choose_spec.choose_spec
        let es : ClaimZSEntry α := ⟨htf, b_s, j, hsf, k, none,
          I₁.map fun ab ↦ (ab, pay htf j ab.1),
          I₂.map fun ab ↦ (ab, pay htf j ab.1)⟩
        have hes_cands : es ∈ cands := by
          refine List.mem_filter.mpr ⟨?_, by simp [es]⟩
          simp only [entrySLabel, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_map, List.mem_finRange, true_and]
          refine ⟨htf, DT.mem_ancPieces_iff_mem_ancPiecesList.mp hhtf_anc_s, b_s,
            by cases b_s <;> simp, ⟨j, hj⟩,
            hsf, DT.mem_ancPieces_iff_mem_ancPiecesList.mp hhsf_s, ⟨k, hk⟩, ?_⟩
          rw [mkClaimZSEntry_of_not_direct DT rev pay s htf b_s ⟨j, hj⟩ hsf ⟨k, hk⟩ hnot_dir]
          dsimp only [mkClaimZSEntryElse]
          rw [dite_eq_left_of_eq_true (eq_true hcond)]
        -- Compute `vf = firstIntDisjAfter Ge U z Pe fi` (exists since `q > fi` and `hzq_id`!)
        have hsub_ex : ∃ b_s' : Bool, htf ++ [b_s'] <+: eb.ancPiece := ⟨b_s, hsub⟩
        have hb_uniq : hsub_ex.choose = b_s := by
          obtain ⟨t1, ht1⟩ := hsub; obtain ⟨t2, ht2⟩ := hsub_ex.choose_spec
          have heq := ht1.trans ht2.symm
          simp only [List.append_assoc, List.cons_append, List.nil_append] at heq
          exact ((List.cons.inj (List.append_cancel_left heq)).1).symm
        cases hv : firstIntDisjAfter Ge U (Psf.verts[0]'hz_pos) Pe fi with
        | none => exact ((firstIntDisjAfter_eq_none_iff.mp hv) q hq hfq hzq_id).elim
        | some vidx =>
          obtain ⟨hv_lt, hfi_v, hzv, hv_min⟩ := firstIntDisjAfter_eq_some_iff.mp hv
          have hv_le_q : vidx ≤ q := hv_min q hq hfq hzq_id
          have hmap1 : (I₁.map fun ab ↦ (ab, pay htf j ab.1)).map Prod.fst = I₁ := by
            cases I₁ <;> rfl
          have hmap2 : (I₂.map fun ab ↦ (ab, pay htf j ab.1)).map Prod.fst = I₂ := by
            cases I₂ <;> rfl
          have hq_inZ : q ∈ (Finset.range Pe.verts.length).filter fun r ↦
              ∃ hr : r < Pe.verts.length,
                IntDisjReach Ge U (Psf.verts[0]'hz_pos) (Pe.verts[r]'hr) :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq, hq, hzq_id⟩
          have hget_p : Psf.verts[hcond.choose_spec.choose_spec.choose_spec.choose]'
              hcond.choose_spec.choose_spec.choose_spec.choose_spec.choose =
              Psf.verts[pidx]'hpidx := by congr 1
          have hq_inP : q ∈ (Finset.range Pe.verts.length).filter fun r ↦
              ∃ hr : r < Pe.verts.length,
                IntDisjReach Ge U
                  (Psf.verts[hcond.choose_spec.choose_spec.choose_spec.choose]'
                    hcond.choose_spec.choose_spec.choose_spec.choose_spec.choose)
                  (Pe.verts[r]'hr) :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq, hq, hget_p.symm ▸ hpq_id⟩
          have hq_inI := (h2spec.1 q hq_inZ).mp hq_inP
          have hvf_eq : ((entryFLabel DT vid rev pay f).zEntries.find?
              fun ef ↦ ef.hsf == hsf && ef.psfIdx == k).bind ClaimZFEntry.firstZAfter =
              some (vidx, pay htf j vidx) := by
            rw [hfind_fZ k hk]
            dsimp only
            rw [dite_eq_left_of_eq_true (eq_true hz_pos), dite_eq_left_of_eq_true (eq_true hsub_ex)]
            simp only [hb_uniq]
            change Option.map (fun i ↦ (i, pay htf j i))
                (firstIntDisjAfter Ge U (Psf.verts[0]'hz_pos) Pe fi) = _
            rw [hv]; rfl
          by_cases hin : (inOptInterval I₁ vidx || inOptInterval I₂ vidx) = true
          · refine ⟨es, hes_cands, vidx, pay htf j vidx, ?_, hv_le_q⟩
            dsimp only [stepOf, es]
            rw [hvf_eq]
            simp only [hmap1, hmap2, hin, ↓reduceIte, optMinPayload_none_left]
          · have hinf : (inOptInterval I₁ vidx || inOptInterval I₂ vidx) = false :=
              Bool.eq_false_iff.mpr hin
            -- `vidx` is NOT in `I₁` or `I₂`, while `q ≥ vidx` IS in `I₁` or `I₂`!
            have hstart_le : ∃ i' p',
                optMinPayload
                  (match I₁.map fun ab ↦ (ab, pay htf j ab.1) with
                    | none => none | some ((a1, _), p1) => if fi < a1 then some (a1, p1) else none)
                  (match I₂.map fun ab ↦ (ab, pay htf j ab.1) with
                    | none => none | some ((a2, _), p2) => if fi < a2 then some (a2,
                      p2) else none) =
                some (i', p') ∧ i' ≤ q := by
              rcases hq_inI with hq1 | hq2
              · change inOptInterval I₁ q = true at hq1
                cases hI1 : I₁ with
                | none => rw [hI1, inOptInterval_none] at hq1; exact (Bool.false_ne_true hq1).elim
                | some ab =>
                  rw [hI1, inOptInterval_some, decide_eq_true_eq] at hq1
                  have hv_not1 : ¬ (ab.1 ≤ vidx ∧ vidx ≤ ab.2) := by
                    intro h; apply hin; rw [Bool.or_eq_true]; left
                    rw [hI1, inOptInterval_some, decide_eq_true_eq]; exact h
                  have hfi_a : fi < ab.1 := lt_trans hfi_v (by omega)
                  have hc1 : (match (some ab).map fun ab ↦ (ab, pay htf j ab.1) with
                      | none => none
                      | some ((a1, _), p1) => if fi < a1 then some (a1, p1) else none) =
                      some (ab.1, pay htf j ab.1) := by simp [hfi_a]
                  obtain ⟨i', p', heq', hle'⟩ := optMinPayload_le_left
                    (b := match I₂.map fun ab ↦ (ab, pay htf j ab.1) with
                      | none => none
                      | some ((a2, _), p2) => if fi < a2 then some (a2, p2) else none) hc1
                  exact ⟨i', p', heq', le_trans hle' hq1.1⟩
              · change inOptInterval I₂ q = true at hq2
                cases hI2 : I₂ with
                | none => rw [hI2, inOptInterval_none] at hq2; exact (Bool.false_ne_true hq2).elim
                | some ab =>
                  rw [hI2, inOptInterval_some, decide_eq_true_eq] at hq2
                  have hv_not2 : ¬ (ab.1 ≤ vidx ∧ vidx ≤ ab.2) := by
                    intro h; apply hin; rw [Bool.or_eq_true]; right
                    rw [hI2, inOptInterval_some, decide_eq_true_eq]; exact h
                  have hfi_a : fi < ab.1 := lt_trans hfi_v (by omega)
                  have hc2 : (match (some ab).map fun ab ↦ (ab, pay htf j ab.1) with
                      | none => none
                      | some ((a2, _), p2) => if fi < a2 then some (a2, p2) else none) =
                      some (ab.1, pay htf j ab.1) := by simp [hfi_a]
                  obtain ⟨i', p', heq', hle'⟩ := optMinPayload_le_right
                    (a := match I₁.map fun ab ↦ (ab, pay htf j ab.1) with
                      | none => none
                      | some ((a1, _), p1) => if fi < a1 then some (a1, p1) else none) hc2
                  exact ⟨i', p', heq', le_trans hle' hq2.1⟩
            obtain ⟨i', p', heq', hle'⟩ := hstart_le
            refine ⟨es, hes_cands, i', p', ?_, hle'⟩
            dsimp only [stepOf, es]
            rw [hvf_eq]
            simp only [hmap1, hmap2, hinf, Bool.false_eq_true, ↓reduceIte, optMinPayload_none_left]
            exact heq'
  -- Combine foldl soundness & completeness to finish `b_2`!
  change cands.foldl (fun acc es ↦ optMinPayload acc (stepOf es)) none = _
  obtain ⟨hfl_sound, hfl_comp, _⟩ := hfold_spec cands none
  cases hres : cands.foldl (fun acc es ↦ optMinPayload acc (stepOf es)) none with
  | none =>
    symm; simp only [Option.map_eq_none_iff, firstIntDisjAfter_eq_none_iff]
    intro q hq hfq hrq
    obtain ⟨es, hes, i', p', hst, _⟩ := hcomp q hq hfq hrq
    obtain ⟨i'', p'', heq'', _⟩ := hfl_comp es hes i' p' hst
    rw [hres] at heq''; simp at heq''
  | some ip =>
    rcases ip with ⟨i, p⟩
    have ⟨es, hes, hst⟩ := (hfl_sound i p hres).resolve_left (by simp)
    obtain ⟨hi, hfi_i, hri, rfl⟩ := hsound_cand es hes i p hst
    have hfa : firstIntDisjAfter Ge U s Pe fi = some i := by
      refine firstIntDisjAfter_eq_some_iff.mpr ⟨hi, hfi_i, hri, fun q hq hfq hrq ↦ ?_⟩
      obtain ⟨es', hes', i', p', hst', hle'⟩ := hcomp q hq hfq hrq
      obtain ⟨i'', p'', heq'', hle''⟩ := hfl_comp es' hes' i' p' hst'
      rw [hres] at heq''
      have hi_eq : i'' = i := (Prod.mk.inj (Option.some.inj heq'')).1.symm
      omega
    rw [hfa]; rfl

/-- Explicit polynomial length and value bounds on `entrySLabel` and `entryFLabel`. -/
lemma entryLabel_bounds [Fintype V] {α : Type*} (DT : DecompTree Tri T Finset.univ)
    (vid : V ≃ Fin (Fintype.card V)) (rev : Bool) (pay : PieceId → ℕ → ℕ → α)
    {Ppay : α → Prop} (hpay : ∀ htf j idx, Ppay (pay htf j idx)) (v : V) :
    let D := DT.depth
    let N := Fintype.card V
    let ls := entrySLabel DT vid rev pay v
    let lf := entryFLabel DT vid rev pay v
    (ls.vertId ≤ N ∧ ls.homeId.length ≤ D ∧ ls.ancPieces.length ≤ 2 * (D + 1) ∧
     (∀ p ∈ ls.ancPieces, p.length ≤ D) ∧
     ls.firstAll.length ≤ 24 * (D + 2) ^ 2 ∧
     (∀ e ∈ ls.firstAll, e.1.length ≤ D ∧ e.2.2.1 ≤ 6 * (D + 1) ∧
       ∀ ip, e.2.2.2 = some ip → ip.1 ≤ N ∧ Ppay ip.2) ∧
     ls.explicit.length ≤ 300 * (D + 2) ^ 4 ∧
     (∀ e ∈ ls.explicit, e.1 ≤ N ∧ e.2.1.length ≤ D ∧ e.2.2.2.1 ≤ 6 * (D + 1) ∧
       ∀ ip, e.2.2.2.2 = some ip → ip.1 ≤ N ∧ Ppay ip.2) ∧
     ls.zEntries.length ≤ 1500 * (D + 2) ^ 6 ∧
     (∀ e ∈ ls.zEntries, e.htf.length ≤ D ∧ e.sepIdx ≤ 6 * (D + 1) ∧
       e.hsf.length ≤ D ∧ e.psfIdx ≤ 30 * (D + 2) ^ 3 ∧
       (∀ ip, e.directCand = some ip → ip.1 ≤ N ∧ Ppay ip.2) ∧
       (∀ x, e.int1 = some x → x.1.1 ≤ N ∧ x.1.2 ≤ N ∧ Ppay x.2) ∧
       (∀ x, e.int2 = some x → x.1.1 ≤ N ∧ x.1.2 ≤ N ∧ Ppay x.2))) ∧
    (lf.vertId ≤ N ∧ lf.homeId.length ≤ D ∧ lf.ancPieces.length ≤ 2 * (D + 1) ∧
     (∀ p ∈ lf.ancPieces, p.length ≤ D) ∧ lf.sepIdx ≤ 6 * (D + 1) ∧ lf.posOnPath ≤ N ∧
     lf.explicit.length ≤ 24 * (D + 2) ^ 2 ∧
     (∀ e ∈ lf.explicit, e.1 ≤ N ∧ ∀ ip, e.2.2 = some ip → ip.1 ≤ N ∧ Ppay ip.2) ∧
     lf.zEntries.length ≤ 120 * (D + 2) ^ 4 ∧
     (∀ e ∈ lf.zEntries, e.hsf.length ≤ D + 1 ∧ e.psfIdx ≤ 30 * (D + 2) ^ 3 ∧
       ∀ ip, e.firstZAfter = some ip → ip.1 ≤ N ∧ Ppay ip.2)) := by
  classical
  set D := DT.depth
  have hsep : ∀ a, (DT.sepPaths a).length ≤ 6 * (D + 2) := fun a ↦
    le_trans (DT.length_sepPaths_le a) (by omega)
  have hbdry : ∀ a, (DT.bdrySubPaths a).length ≤ 30 * (D + 2) ^ 3 := fun a ↦ by
    have h := DT.length_bdrySubPaths_le a; nlinarith [sq_nonneg D]
  have hanc_len : (DT.ancPiecesList v).length ≤ 2 * (D + 2) :=
    le_trans (DT.length_ancPiecesList_le v) (by omega)
  have hexp_len : (DT.explicitPeers v).toList.length ≤ 12 * (D + 2) ^ 2 := by
    rw [Finset.length_toList]; have h := DT.card_explicitPeers_le v; nlinarith [sq_nonneg D]
  have hfid_le : ∀ {U : Set V} {u : V} {P : DirectedPath G} {i : ℕ},
      firstIntDisj (dirDigraph G rev) U u (dirPath P rev) = some i → i ≤ Fintype.card V := by
    intro U u P i hi
    have h1 := (firstIntDisj_eq_some_iff.mp hi).1
    rw [length_dirPath_verts] at h1
    exact le_trans (le_of_lt h1) P.nodup.length_le_card
  have hfia_le : ∀ {U : Set V} {u : V} {P : DirectedPath G} {fi i : ℕ},
      firstIntDisjAfter (dirDigraph G rev) U u (dirPath P rev) fi = some i →
        i ≤ Fintype.card V := by
    intro U u P fi i hi
    have h1 := (firstIntDisjAfter_eq_some_iff.mp hi).1
    rw [length_dirPath_verts] at h1
    exact le_trans (le_of_lt h1) P.nodup.length_le_card
  have hinner_len : ∀ a, (([true, false]).flatMap fun b_s ↦
      (List.finRange (DT.sepPaths a).length).map fun j ↦
        (a, b_s, j.val, (firstIntDisj (dirDigraph G rev) (DT.interior (a ++ [b_s]) : Set V) v
          (dirPath ((DT.sepPaths a)[j.val]'j.isLt).path rev)).map fun i ↦
            (i, pay a j.val i))).length ≤ 12 * (D + 2) := fun a ↦ by
    simp only [List.length_flatMap, List.map_cons, List.map_nil, List.length_map,
      List.length_finRange, List.sum_cons, List.sum_nil, add_zero]
    have := hsep a; omega
  obtain ⟨hj_v, hfi_v, _⟩ := DT.homeSepPos_spec rev v
  have hsep_v : (DT.homeSepPos rev v).1 ≤ 6 * (D + 1) :=
    le_trans (le_of_lt hj_v) (DT.length_sepPaths_le _)
  have hpos_v : (DT.homeSepPos rev v).2 ≤ Fintype.card V :=
    le_trans (le_of_lt (lt_of_lt_of_eq hfi_v (length_dirPath_verts _ rev)))
      ((DT.sepPaths (DT.home v))[(DT.homeSepPos rev v).1]'hj_v).path.nodup.length_le_card
  refine ⟨⟨le_of_lt (vid v).isLt, DT.length_le_depth (DT.home_mem_allPieces v),
    DT.length_ancPiecesList_le v, fun _ hp ↦ DT.length_le_depth_of_mem_ancPiecesList hp,
    ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨le_of_lt (vid v).isLt, DT.length_le_depth (DT.home_mem_allPieces v),
    DT.length_ancPiecesList_le v, fun _ hp ↦ DT.length_le_depth_of_mem_ancPiecesList hp,
    hsep_v, hpos_v, ?_, ?_, ?_, ?_⟩⟩
  · calc (entrySLabel DT vid rev pay v).firstAll.length
        ≤ (DT.ancPiecesList v).length * (12 * (D + 2)) :=
          length_flatMap_le_mul _ _ fun a _ ↦ hinner_len a
      _ ≤ 2 * (D + 2) * (12 * (D + 2)) := Nat.mul_le_mul_right _ hanc_len
      _ = 24 * (D + 2) ^ 2 := by ring
  · intro e he; simp only [entrySLabel, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_finRange, true_and] at he
    obtain ⟨htf, hhtf, b_s, _, ⟨j, hj⟩, rfl⟩ := he
    refine ⟨DT.length_le_depth_of_mem_ancPiecesList hhtf,
      le_trans (le_of_lt hj) (DT.length_sepPaths_le htf), fun ip hip ↦ ?_⟩
    obtain ⟨i, hi, heq⟩ := Option.map_eq_some_iff.mp hip
    rcases heq with rfl; exact ⟨hfid_le hi, hpay _ _ _⟩
  · calc (entrySLabel DT vid rev pay v).explicit.length
        ≤ (DT.explicitPeers v).toList.length * (24 * (D + 2) ^ 2) :=
          length_flatMap_le_mul _ _ fun _ _ ↦
            calc _ ≤ (DT.ancPiecesList v).length * (12 * (D + 2)) :=
                  length_flatMap_le_mul _ _ fun a _ ↦ by
                    simp only [List.length_flatMap, List.map_cons, List.map_nil, List.length_map,
                      List.length_finRange, List.sum_cons, List.sum_nil, add_zero]
                    have := hsep a; omega
              _ ≤ 2 * (D + 2) * (12 * (D + 2)) := Nat.mul_le_mul_right _ hanc_len
              _ = 24 * (D + 2) ^ 2 := by ring
      _ ≤ 12 * (D + 2) ^ 2 * (24 * (D + 2) ^ 2) := Nat.mul_le_mul_right _ hexp_len
      _ ≤ 300 * (D + 2) ^ 4 := by nlinarith [pow_nonneg (Nat.zero_le (D + 2)) 4]
  · intro e he; simp only [entrySLabel, List.mem_flatMap, Finset.mem_toList, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_map, List.mem_finRange, true_and] at he
    obtain ⟨f, _, htf, hhtf, b_s, _, ⟨j, hj⟩, rfl⟩ := he
    refine ⟨le_of_lt (vid f).isLt, DT.length_le_depth_of_mem_ancPiecesList hhtf,
      le_trans (le_of_lt hj) (DT.length_sepPaths_le htf), fun ip hip ↦ ?_⟩
    obtain ⟨i, hi, heq⟩ := Option.map_eq_some_iff.mp hip
    rcases heq with rfl; exact ⟨hfia_le hi, hpay _ _ _⟩
  · calc (entrySLabel DT vid rev pay v).zEntries.length
        ≤ (DT.ancPiecesList v).length * (2 * (6 * (D + 2) * (2 * (D + 2) * (30 * (D + 2) ^ 3)))) :=
          length_flatMap_le_mul _ _ fun htf _ ↦
            le_trans (length_flatMap_le_mul _ _ fun _ _ ↦
              le_trans (length_flatMap_le_mul _ _ fun _ _ ↦
                le_trans (length_flatMap_le_mul _ _ fun hsf _ ↦ by simpa using hbdry hsf)
                  (Nat.mul_le_mul_right _ hanc_len))
                (by simpa using Nat.mul_le_mul_right _ (hsep htf))) (by simp)
      _ ≤ 2 * (D + 2) * (2 * (6 * (D + 2) * (2 * (D + 2) * (30 * (D + 2) ^ 3)))) :=
          Nat.mul_le_mul_right _ hanc_len
      _ ≤ 1500 * (D + 2) ^ 6 := by nlinarith [pow_nonneg (Nat.zero_le (D + 2)) 6]
  · intro e he; simp only [entrySLabel, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_finRange, true_and] at he
    obtain ⟨htf, hhtf, b_s, _, ⟨j, hj⟩, hsf, hhsf, ⟨k, hk⟩, rfl⟩ := he
    have hhtf_le := DT.length_le_depth_of_mem_ancPiecesList hhtf
    have hhsf_le := DT.length_le_depth_of_mem_ancPiecesList hhsf
    have hj_le := le_trans (le_of_lt hj) (DT.length_sepPaths_le htf)
    have hk_le := le_trans (le_of_lt hk) (hbdry hsf)
    by_cases hdir : ((DT.bdrySubPaths hsf)[k]'hk).ancPiece = htf ∧
        ((DT.bdrySubPaths hsf)[k]'hk).sepIdx = j
    · rw [mkClaimZSEntry_of_direct DT rev pay v htf b_s ⟨j, hj⟩ hsf ⟨k, hk⟩ hdir]
      refine ⟨hhtf_le, hj_le, hhsf_le, hk_le, fun ip hip ↦ ?_, by simp, by simp⟩
      obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hip
      have hm_lt := (firstIntDisj_eq_some_iff.mp hm).1
      obtain ⟨hidx_lt, _⟩ := bdrySubPath_dirPath_getElem DT hj hk hdir.1 hdir.2 rev hm_lt
      refine ⟨le_trans (le_of_lt (lt_of_lt_of_eq hidx_lt (length_dirPath_verts _ rev)))
        ((DT.sepPaths htf)[j]'hj).path.nodup.length_le_card, hpay _ _ _⟩
    · rw [mkClaimZSEntry_of_not_direct DT rev pay v htf b_s ⟨j, hj⟩ hsf ⟨k, hk⟩ hdir]
      generalize he : mkClaimZSEntryElse DT rev pay v htf b_s ⟨j, hj⟩ hsf ⟨k, hk⟩ = e'
      dsimp only [mkClaimZSEntryElse] at he
      split_ifs at he with hcond
      · subst he
        have hP := ((DT.sepPaths htf)[j]'hj).path.nodup.length_le_card
        have hab_le : ∀ {S : Finset ℕ} {a b : ℕ},
            S ⊆ Finset.range (dirPath ((DT.sepPaths htf)[j]'hj).path rev).verts.length →
            a ∈ S → b ∈ S → a ≤ Fintype.card V ∧ b ≤ Fintype.card V ∧ Ppay (pay htf j a) := by
          intro S a b hsub ha hb
          have ha_lt := Finset.mem_range.mp (hsub ha)
          have hb_lt := Finset.mem_range.mp (hsub hb)
          rw [length_dirPath_verts] at ha_lt hb_lt
          exact ⟨le_trans (le_of_lt ha_lt) hP, le_trans (le_of_lt hb_lt) hP, hpay _ _ _⟩
        refine ⟨hhtf_le, hj_le, hhsf_le, hk_le, by simp, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
        · obtain ⟨ab, hab, rfl⟩ := Option.map_eq_some_iff.mp hx
          have hspec := ((fun {P : Option (ℕ × ℕ) → Prop} {h : ∃ I₁, P I₁} {ab}
            (_ : h.choose = some ab) ↦ h.choose_spec) hab).choose_spec.2.1 ab.1 ab.2 hab
          exact hab_le (Finset.filter_subset _ _) hspec.2.1 hspec.2.2
        · obtain ⟨ab, hab, rfl⟩ := Option.map_eq_some_iff.mp hx
          have hspec := ((fun {P : Option (ℕ × ℕ) → Prop} {h : ∃ I₂, P I₂} {ab}
            (_ : h.choose = some ab) ↦ h.choose_spec) hab).2.2.1 ab.1 ab.2 hab
          exact hab_le (Finset.filter_subset _ _) hspec.2.1 hspec.2.2
      · subst he; exact ⟨hhtf_le, hj_le, hhsf_le, hk_le, by simp, by simp, by simp⟩
  · calc (entryFLabel DT vid rev pay v).explicit.length
        ≤ (DT.explicitPeers v).toList.length * 2 :=
          length_flatMap_le_mul _ _ fun _ _ ↦ by simp
      _ ≤ 12 * (D + 2) ^ 2 * 2 := Nat.mul_le_mul_right _ hexp_len
      _ = 24 * (D + 2) ^ 2 := by ring
  · intro e he; simp only [entryFLabel, List.mem_flatMap, Finset.mem_toList, List.mem_map,
      List.mem_cons, List.not_mem_nil, or_false] at he
    obtain ⟨s, _, b_s, _, rfl⟩ := he
    refine ⟨le_of_lt (vid s).isLt, fun ip hip ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp hip
    exact ⟨hfia_le hi, hpay _ _ _⟩
  · calc (entryFLabel DT vid rev pay v).zEntries.length
        ≤ (DT.ancPiecesList v).length * (2 * (30 * (D + 2) ^ 3)) :=
          length_flatMap_le_mul _ _ fun a _ ↦
            le_trans (length_flatMap_le_mul _ _ fun b _ ↦ by simpa using hbdry (a ++ [b])) (by simp)
      _ ≤ 2 * (D + 2) * (2 * (30 * (D + 2) ^ 3)) := Nat.mul_le_mul_right _ hanc_len
      _ = 120 * (D + 2) ^ 4 := by ring
  · intro e he; simp only [entryFLabel, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_finRange, true_and] at he
    obtain ⟨a, ha, b, _, ⟨k, hk⟩, rfl⟩ := he
    have ha_le := DT.length_le_depth_of_mem_ancPiecesList ha
    refine ⟨by simp; omega, le_trans (le_of_lt hk) (hbdry (a ++ [b])), fun ip hip ↦ ?_⟩
    dsimp only at hip; split_ifs at hip with hz hsub
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp hip
    exact ⟨hfia_le hi, hpay _ _ _⟩

end EntryRecovery

end Papers.arxiv_2307_07222
