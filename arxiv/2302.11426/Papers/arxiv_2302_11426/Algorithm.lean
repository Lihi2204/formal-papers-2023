module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tai Dinh, Philippe Fournier-Viger, Huynh
   Van Hong, "Mining compact high utility sequential patterns", arXiv:2302.11426,
   https://arxiv.org/abs/2302.11426. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11426.Pruning
public import Mathlib.Data.Finset.Sort

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange

/-!
# CHUS Data Structures and the CHUSP Mining Algorithm

This module formalizes the ULS, UCS, and CHUS data structures (Definitions 16–18,
`main.tex:347-373`), incremental ULS construction under I-Extension and S-Extension
(`main.tex:470, 483, 535`), Algorithm 2 (`checkClosedPatterns`, `main.tex:499-522`), and
Algorithm 1 (`CHUSP`, `main.tex:448-497`) from Tai Dinh, Philippe Fournier-Viger, and
Huynh Van Hong, *Mining compact high utility sequential patterns* (`arXiv:2302.11426`).

## Main definitions

* `ULSEntry`, `buildULS`, `ulsMaxAcu` — utility list structure (Definition 16).
* `extendULS_iExt`, `extendULS_sExt` — incremental ULS updates for I- and S-extensions.
* `UCS`, `buildUCS` — utility chain structure (Definition 17).
* `CHUSNode`, `buildCHUS` — CHUS tree node structure (Definition 18).
* `ClosedSearchState`, `checkClosedPatterns` — Algorithm 2 (`main.tex:499-522`).
* `chuspExpand`, `postFilterCHUSP`, `chuspAlgorithm` — Algorithm 1 (`main.tex:448-497`).

## Main results

* `buildULS_pairwise_lt`, `ulsMaxAcu_buildULS` — structural and utility invariants of ULS.
* `extendULS_iExt_buildULS`, `extendULS_sExt_buildULS` — exact correctness of incremental
  I-Extension and S-Extension ULS construction.
* `buildCHUS_support`, `buildCHUS_peu`, `buildCHUS_dbMaxUtil` — CHUS aggregation identities.
* `checkClosedPatterns_notChuspSet_sound`, `checkClosedPatterns_preserves_chusp` — exact
  soundness and closure-preservation invariants of Algorithm 2.
* `mem_chuspAlgorithm_iff` — end-to-end soundness and completeness of Algorithm 1 under
  `0 < minUtil ∨ 1 ≤ minSup`.
-/

public section

namespace Papers.arxiv_2302_11426

private theorem list_ne_nil_iff {α : Type*} {l : List α} : l ≠ [] ↔ ∃ x, x ∈ l := by
  cases l with
  | nil => simp
  | cons a as => exact ⟨fun _ ↦ ⟨a, List.mem_cons_self⟩, fun _ ↦ List.cons_ne_nil a as⟩

/-! ### Decidable pattern subsequence containment -/

/-- Recursive path matcher deciding whether a list of itemsets embeds strictly into another. -/
@[expose]
def matchPatternPaths {ι : Type*} [LinearOrder ι] (ys : List (Itemset ι)) :
    List (Itemset ι) → ℕ → List (List (Fin ys.length))
  | [], _ => [[]]
  | T :: ts, start =>
    (List.finRange ys.length).flatMap fun j ↦
      if start ≤ j.val ∧ T ≤ ys[j] then
        (matchPatternPaths ys ts (j.val + 1)).map (j :: ·)
      else []

private theorem mem_matchPatternPaths {ι : Type*} [LinearOrder ι]
    (ys ts : List (Itemset ι)) (start : ℕ) (l : List (Fin ys.length)) :
    l ∈ matchPatternPaths ys ts start ↔
      ∃ hlen : l.length = ts.length,
        l.Pairwise (· < ·) ∧
          (∀ j ∈ l, start ≤ j.val) ∧
          ∀ (k : Fin ts.length), ts[k] ≤ ys[l[k.val]'(by rw [hlen]; exact k.isLt)] := by
  induction ts generalizing start l with
  | nil =>
    simp only [matchPatternPaths, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨rfl, List.Pairwise.nil, fun _ h ↦ False.elim (List.not_mem_nil h),
        fun k ↦ Fin.elim0 k⟩
    · rintro ⟨hlen, _, _, _⟩
      exact List.eq_nil_of_length_eq_zero hlen
  | cons T ts ih =>
    simp only [matchPatternPaths, List.mem_flatMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨j, hj⟩
      split_ifs at hj with hcond
      · rcases List.mem_map.mp hj with ⟨ls, hls, rfl⟩
        rcases (ih (j.val + 1) ls).mp hls with ⟨hlen, hpw, hge, hsub⟩
        refine ⟨by simp [hlen], ?_, ?_, ?_⟩
        · refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, hpw⟩
          exact Nat.lt_of_succ_le (hge x hx)
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hxls
          · exact hcond.1
          · have := hge x hxls; omega
        · intro k
          refine Fin.cases ?_ (fun k' ↦ ?_) k
          · simpa using hcond.2
          · simpa using hsub k'
      · exact False.elim (List.not_mem_nil hj)
    · rintro ⟨hlen, hpw, hge, hsub⟩
      cases l with
      | nil => simp at hlen
      | cons j js =>
        rw [List.pairwise_cons] at hpw
        refine ⟨j, ?_⟩
        have hcond : start ≤ j.val ∧ T ≤ ys[j] :=
          ⟨hge j List.mem_cons_self, by simpa using hsub ⟨0, Nat.succ_pos _⟩⟩
        rw [ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hcond))]
        refine List.mem_map.mpr ⟨js, (ih (j.val + 1) js).mpr ?_, rfl⟩
        refine ⟨by simpa using hlen, hpw.2, fun x hx ↦ Nat.succ_le_of_lt (hpw.1 x hx),
          fun k ↦ by simpa using hsub k.succ⟩

/-- Soundness and completeness of `matchPatternPaths` for pattern subsequence order `t₁ ≤ t₂`. -/
theorem pattern_le_iff_matchPatternPaths_ne_nil {ι : Type*} [LinearOrder ι]
    {t₁ t₂ : Pattern ι} :
    t₁ ≤ t₂ ↔ matchPatternPaths t₂.itemsets t₁.itemsets 0 ≠ [] := by
  rw [Pattern.le_iff_exists_embedding, list_ne_nil_iff]
  constructor
  · rintro ⟨f, hf, hsub⟩
    let g : Fin t₁.itemsets.length → Fin t₂.itemsets.length := fun k ↦ f k
    refine ⟨(List.finRange t₁.itemsets.length).map g,
      (mem_matchPatternPaths t₂.itemsets t₁.itemsets 0 _).mpr
        ⟨by simp, ?_, fun _ _ ↦ Nat.zero_le _, ?_⟩⟩
    · exact List.pairwise_map.mpr
        ((List.pairwise_lt_finRange t₁.itemsets.length).imp fun {a b} hab ↦ hf hab)
    · intro k
      have hk :
          (((List.finRange t₁.itemsets.length).map g)[k.val]'(by simp)).val = (f k).val := by
        rw [List.getElem_map, List.getElem_finRange]
        dsimp only [g]
        congr 2
      have hsubk : t₁.itemsets[k.val]'k.isLt ≤ t₂.itemsets[(f k).val]'(f k).isLt := hsub k
      refine le_trans hsubk (le_of_eq ?_)
      generalize_proofs h1 h2
      congr 1
      exact hk.symm
  · rintro ⟨l, hl⟩
    rcases (mem_matchPatternPaths t₂.itemsets t₁.itemsets 0 l).mp hl with ⟨hlen, hpw, _, hsub⟩
    refine ⟨fun k ↦ l[k.val]'(by rw [hlen]; exact k.isLt), ?_, ?_⟩
    · intro i j hij
      exact List.pairwise_iff_getElem.mp hpw i.val j.val
        (by rw [hlen]; exact i.isLt) (by rw [hlen]; exact j.isLt) hij
    · intro k
      exact hsub k

instance Pattern.instDecidableLE {ι : Type*} [LinearOrder ι] :
    DecidableRel (· ≤ · : Pattern ι → Pattern ι → Prop) := fun t₁ t₂ ↦
  decidable_of_iff (matchPatternPaths t₂.itemsets t₁.itemsets 0 ≠ [])
    pattern_le_iff_matchPatternPaths_ne_nil.symm

instance Pattern.instDecidableLT {ι : Type*} [LinearOrder ι] :
    DecidableRel (· < · : Pattern ι → Pattern ι → Prop) := fun t₁ t₂ ↦
  decidable_of_iff (t₁ ≤ t₂ ∧ t₁ ≠ t₂) lt_iff_le_and_ne.symm

/-! ### ULS, UCS, and CHUS structures (Definitions 16–18, `main.tex:347-373`) -/

/-- Definition 16 (`main.tex:347-355`): an element `(tid, acu)` of the utility list structure
(ULS) of a pattern `t` in a q-sequence `s`. The singly linked list `List (ULSEntry s.size R)`
represents the `link` pointers to subsequent entries or `null`. -/
@[ext]
structure ULSEntry (n : ℕ) (R : Type*) where
  /-- Transaction (itemset) ID of the ending q-item in `s`. -/
  tid : Fin n
  /-- Maximum utility `u(t, i_{tid}, s)` of occurrences ending at `tid`. -/
  acu : R

instance ULSEntry.instDecidableEq {n : ℕ} {R : Type*} [DecidableEq R] :
    DecidableEq (ULSEntry n R) := fun a b ↦
  if h1 : a.tid = b.tid then
    if h2 : a.acu = b.acu then isTrue (ULSEntry.ext h1 h2)
    else isFalse (fun h ↦ h2 (congrArg ULSEntry.acu h))
  else isFalse (fun h ↦ h1 (congrArg ULSEntry.tid h))

/-- Definition 17 (`main.tex:357-364`): the utility chain structure `UCS(t, s)` storing
`peuts = PEU(t, s)` and `uls = ULS(t, s)`. -/
@[ext]
structure UCS (n : ℕ) (R : Type*) where
  /-- Prefix extension utility `PEU(t, s)`. -/
  peuts : R
  /-- Utility list structure `ULS(t, s)`. -/
  uls : List (ULSEntry n R)

/-- Definition 18 (`main.tex:366-373`): the CHUS node structure `CHUS(t)` storing the set of
sequence IDs containing `t` and the per-sequence utility chains `UCS(t, s)`. -/
@[ext]
structure CHUSNode (σ : Type*) (sSize : σ → ℕ) (R : Type*) where
  /-- Set of sequence IDs containing `t` in `SDB`. -/
  sidSet : Finset σ
  /-- Per-sequence utility chain `UCS(t, s)` for each `sid ∈ sidSet`. -/
  ucp : (sid : σ) → Option (UCS (sSize sid) R)

section DataStructures

variable {σ ι R : Type*} [LinearOrder ι] [Semiring R] [LinearOrder R]

/-- Construct `ULS(t, s)` (Definition 16) in strictly increasing `tid` order. -/
@[expose]
def buildULS (p : ι → R) (t : Pattern ι) (s : QSeq ι R) : List (ULSEntry s.size R) :=
  (List.finRange s.size).filterMap fun tid ↦
    if tid ∈ endingTids t s then some ⟨tid, endingMaxUtil p t s tid⟩ else none

/-- Maximum `acu` value stored in a ULS list, or `0` if empty. -/
@[expose]
def ulsMaxAcu {n : ℕ} (uls : List (ULSEntry n R)) : R :=
  maxOrZero (uls.map ULSEntry.acu).toFinset

theorem mem_buildULS {p : ι → R} {t : Pattern ι} {s : QSeq ι R} {e : ULSEntry s.size R} :
    e ∈ buildULS p t s ↔ e.tid ∈ endingTids t s ∧ e.acu = endingMaxUtil p t s e.tid := by
  unfold buildULS
  simp only [List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨tid, h⟩
    split_ifs at h with htid
    have heq := Option.some.inj h
    subst heq
    exact ⟨htid, rfl⟩
  · rintro ⟨htid, hacu⟩
    refine ⟨e.tid, ?_⟩
    simp only [htid, ↓reduceIte, Option.some.injEq]
    exact ULSEntry.ext rfl hacu.symm

theorem buildULS_pairwise_lt (p : ι → R) (t : Pattern ι) (s : QSeq ι R) :
    (buildULS p t s).Pairwise (fun a b ↦ a.tid < b.tid) := by
  unfold buildULS
  have haux : ∀ l : List (Fin s.size), l.Pairwise (· < ·) →
      (l.filterMap fun tid ↦
        if tid ∈ endingTids t s then some (ULSEntry.mk tid (endingMaxUtil p t s tid))
        else none).Pairwise (fun a b ↦ a.tid < b.tid) := by
    intro l hpw
    induction l with
    | nil => simp
    | cons a as ih =>
      rw [List.pairwise_cons] at hpw
      simp only [List.filterMap_cons]
      split_ifs with ha
      · refine List.pairwise_cons.mpr ⟨fun e he ↦ ?_, ih hpw.2⟩
        rcases List.mem_filterMap.mp he with ⟨b, hb, hbe⟩
        split_ifs at hbe with hbt
        have hEq := Option.some.inj hbe
        rw [← hEq]
        exact hpw.1 b hb
      · exact ih hpw.2
  exact haux (List.finRange s.size) (List.pairwise_lt_finRange s.size)

theorem buildULS_ne_nil_iff (p : ι → R) (t : Pattern ι) (s : QSeq ι R) :
    buildULS p t s ≠ [] ↔ s.ContainsPattern t := by
  rw [list_ne_nil_iff, QSeq.containsPattern_iff_nonempty_occurrence]
  constructor
  · rintro ⟨e, he⟩
    rcases mem_endingTids.mp (mem_buildULS.mp he).1 with ⟨occ, _⟩
    exact ⟨occ⟩
  · rintro ⟨occ⟩
    exact ⟨⟨occ.endingTid, endingMaxUtil p t s occ.endingTid⟩,
      mem_buildULS.mpr ⟨mem_endingTids.mpr ⟨occ, rfl⟩, rfl⟩⟩

theorem ulsMaxAcu_buildULS [IsStrictOrderedRing R] {p : ι → R} (hp : ∀ i, 0 < p i)
    (t : Pattern ι) (s : QSeq ι R) :
    ulsMaxAcu (buildULS p t s) = seqMaxUtil p t s := by
  rw [seqMaxUtil_eq_max_endingMaxUtil hp]
  unfold ulsMaxAcu
  congr 1
  ext r
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    rcases mem_buildULS.mp he with ⟨htid, hacu⟩
    exact ⟨e.tid, htid, hacu.symm⟩
  · rintro ⟨tid, htid, rfl⟩
    exact ⟨⟨tid, endingMaxUtil p t s tid⟩, mem_buildULS.mpr ⟨htid, rfl⟩, rfl⟩

/-- Construct `UCS(t, s)` (Definition 17). -/
@[expose]
def buildUCS (p : ι → R) (t : Pattern ι) (s : QSeq ι R) : UCS s.size R :=
  ⟨peuInSeq p t s, buildULS p t s⟩

/-- Construct `CHUS(t)` (Definition 18). -/
@[expose]
def buildCHUS [Fintype σ] (db : SeqDB σ ι R) (t : Pattern ι) :
    CHUSNode σ (fun sid ↦ (db.seq sid).size) R where
  sidSet := sidSet db t
  ucp sid :=
    if (db.seq sid).ContainsPattern t then some (buildUCS db.profit t (db.seq sid)) else none

theorem buildCHUS_support [Fintype σ] (db : SeqDB σ ι R) (t : Pattern ι) :
    (buildCHUS db t).sidSet.card = support db t :=
  rfl

theorem buildCHUS_peu [Fintype σ] (db : SeqDB σ ι R) (t : Pattern ι) :
    ∑ sid ∈ (buildCHUS db t).sidSet,
        (((buildCHUS db t).ucp sid).map UCS.peuts).getD 0 = peu db t := by
  refine Finset.sum_congr rfl fun sid hsid ↦ ?_
  have hcont : (db.seq sid).ContainsPattern t := mem_sidSet.mp hsid
  simp [buildCHUS, buildUCS, hcont]

theorem buildCHUS_dbMaxUtil [IsStrictOrderedRing R] [Fintype σ] (db : SeqDB σ ι R) (t : Pattern ι) :
    ∑ sid ∈ (buildCHUS db t).sidSet,
        (((buildCHUS db t).ucp sid).map (fun u ↦ ulsMaxAcu u.uls)).getD 0 = dbMaxUtil db t := by
  rw [dbMaxUtil_eq_sum_sidSet]
  refine Finset.sum_congr rfl fun sid hsid ↦ ?_
  have hcont : (db.seq sid).ContainsPattern t := mem_sidSet.mp hsid
  simp only [buildCHUS, hcont, ↓reduceIte, Option.map_some, Option.getD_some, buildUCS]
  exact ulsMaxAcu_buildULS db.profit_pos t (db.seq sid)

/-! ### Incremental ULS construction under I-Extension and S-Extension (`main.tex:470, 483, 535`) -/

/-- Construct an occurrence of `t.iExtend i hi` from an occurrence of `t` whose ending
transaction contains `i`. -/
private def extendOcc_iExt {t : Pattern ι} {s : QSeq ι R} {i : ι} (hi : t.lastItem < i)
    (occ : Occurrence t s) (himem : i ∈ (s.itemsets[occ.endingTid]).toItemset.items) :
    Occurrence (t.iExtend i hi) s where
  tids := occ.tids
  length_eq := occ.length_eq.trans (t.size_iExtend i hi).symm
  strictMono := occ.strictMono
  subset k := by
    have hsz : (t.iExtend i hi).size = t.size := t.size_iExtend i hi
    have hk : k.val < t.size := hsz ▸ k.isLt
    change (t.iExtend i hi).itemsets[k.val]'k.isLt ≤
      (s.itemsets[occ.tids[k.val]'(by rw [occ.length_eq]; exact hk)]).toItemset
    by_cases hlast : k.val < t.size - 1
    · exact le_trans (le_of_eq (Pattern.getElem_iExtend_of_lt t i hi hlast))
        (occ.subset ⟨k.val, hk⟩)
    · have hkeq : k.val = t.size - 1 := by omega
      have hget1 : (t.iExtend i hi).itemsets[k.val]'k.isLt = t.lastItemset.appendMax i hi := by
        simpa [hkeq] using Pattern.getElem_iExtend_last t i hi
      have htid_eq : occ.tids[k.val]'(by rw [occ.length_eq]; exact hk) = occ.endingTid := by
        rw [occ.endingTid_eq_tidAt, Occurrence.tidAt_eq_getElem]
        simp [hkeq]
      have hlast_pos : t.size - 1 < t.size := Nat.sub_lt t.size_pos Nat.one_pos
      have hsub0 : t.lastItemset ≤ (s.itemsets[occ.endingTid]).toItemset := by
        have h0 := occ.subset ⟨t.size - 1, hlast_pos⟩
        have hlast_t : t.itemsets[t.size - 1]'hlast_pos = t.lastItemset :=
          t.lastItemset_eq_getElem.symm
        have htid0 : occ.tidAt ⟨t.size - 1, hlast_pos⟩ = occ.endingTid :=
          occ.endingTid_eq_tidAt.symm
        change t.itemsets[t.size - 1]'hlast_pos ≤
          (s.itemsets[occ.tidAt ⟨t.size - 1, hlast_pos⟩]).toItemset at h0
        rwa [hlast_t, htid0] at h0
      have hEqS : (s.itemsets[occ.tids[k.val]'(by rw [occ.length_eq]; exact hk)]).toItemset =
          (s.itemsets[occ.endingTid]).toItemset :=
        congrArg (fun j : Fin s.size ↦ (s.itemsets[j]).toItemset) htid_eq
      refine le_trans (le_of_eq hget1) (le_trans ?_ (le_of_eq hEqS.symm))
      rw [Itemset.le_iff_subset]
      intro x hx
      have hx' : x ∈ t.lastItemset.items ++ [i] :=
        (Itemset.appendMax_items t.lastItemset i hi) ▸ hx
      rw [List.mem_append, List.mem_singleton] at hx'
      rcases hx' with hxT | rfl
      · exact (Itemset.le_iff_subset.mp hsub0) x hxT
      · exact himem

/-- Construct an occurrence of `t.sExtend i` from an occurrence of `t` and a strictly later
transaction `tid'` containing `i`. -/
private def extendOcc_sExt {t : Pattern ι} {s : QSeq ι R} {i : ι}
    (occ : Occurrence t s) (tid' : Fin s.size) (hlt : occ.endingTid < tid')
    (himem : i ∈ (s.itemsets[tid']).toItemset.items) :
    Occurrence (t.sExtend i) s where
  tids := occ.tids ++ [tid']
  length_eq := by simp [occ.length_eq, Pattern.size_sExtend]
  strictMono := by
    rw [List.pairwise_append]
    refine ⟨occ.strictMono, List.pairwise_singleton _ tid', fun x hx y hy ↦ ?_⟩
    rw [List.mem_singleton.mp hy]
    rcases List.mem_iff_getElem.mp hx with ⟨m, hm, rfl⟩
    have hm' : m < t.size := occ.length_eq ▸ hm
    have hle : occ.tids[m]'hm ≤ occ.endingTid := by
      rw [occ.endingTid_eq_tidAt, Occurrence.tidAt_eq_getElem]
      by_cases heq : m = t.size - 1
      · subst heq; exact le_rfl
      · exact le_of_lt (List.pairwise_iff_getElem.mp occ.strictMono m (t.size - 1) hm
          (by rw [occ.length_eq]; exact Nat.sub_lt t.size_pos Nat.one_pos) (by omega))
    exact lt_of_le_of_lt hle hlt
  subset k := by
    have hsz : (t.sExtend i).size = t.size + 1 := t.size_sExtend i
    have hk_lt : k.val < t.size + 1 := hsz ▸ k.isLt
    have hlen_ext : k.val < (occ.tids ++ [tid']).length := by
      rw [List.length_append, List.length_singleton, occ.length_eq]
      exact hk_lt
    change (t.sExtend i).itemsets[k.val]'k.isLt ≤
      (s.itemsets[(occ.tids ++ [tid'])[k.val]'hlen_ext]).toItemset
    by_cases hpre : k.val < t.size
    · have hlen_lt : k.val < occ.tids.length := occ.length_eq.symm ▸ hpre
      have hget : (occ.tids ++ [tid'])[k.val]'hlen_ext = occ.tids[k.val]'hlen_lt :=
        List.getElem_append_left hlen_lt
      have hEqS : (s.itemsets[(occ.tids ++ [tid'])[k.val]'hlen_ext]).toItemset =
          (s.itemsets[occ.tids[k.val]'hlen_lt]).toItemset :=
        congrArg (fun j : Fin s.size ↦ (s.itemsets[j]).toItemset) hget
      exact le_trans (le_of_eq (Pattern.getElem_sExtend_of_lt t i hpre))
        (le_trans (occ.subset ⟨k.val, hpre⟩) (le_of_eq hEqS.symm))
    · have hkeq : k.val = t.size := by omega
      have hget1 : (t.sExtend i).itemsets[k.val]'k.isLt = Itemset.singleton i := by
        simpa [hkeq] using Pattern.getElem_sExtend_last t i
      have hget2 : (occ.tids ++ [tid'])[k.val]'hlen_ext = tid' := by
        simp [occ.length_eq, hkeq]
      have hEqS : (s.itemsets[(occ.tids ++ [tid'])[k.val]'hlen_ext]).toItemset =
          (s.itemsets[tid']).toItemset :=
        congrArg (fun j : Fin s.size ↦ (s.itemsets[j]).toItemset) hget2
      refine le_trans (le_of_eq hget1) (le_trans ?_ (le_of_eq hEqS.symm))
      rw [Itemset.le_iff_subset]
      intro x hx
      simp only [Itemset.singleton_items, List.mem_singleton] at hx
      rwa [hx]

/-- Incremental ULS update for canonical I-Extension (`main.tex:470, 535`). -/
@[expose]
def extendULS_iExt (p : ι → R) (s : QSeq ι R) (i : ι)
    (uls : List (ULSEntry s.size R)) : List (ULSEntry s.size R) :=
  uls.filterMap fun e ↦
    if i ∈ (s.itemsets[e.tid]).toItemset.items then
      some ⟨e.tid, e.acu + qItemsetItemUtil p (s.itemsets[e.tid]) i⟩
    else none

/-- Incremental ULS update for S-Extension (`main.tex:483, 535`). -/
@[expose]
def extendULS_sExt (p : ι → R) (s : QSeq ι R) (i : ι)
    (uls : List (ULSEntry s.size R)) : List (ULSEntry s.size R) :=
  (List.finRange s.size).filterMap fun tid ↦
    let prev := uls.filter (fun e ↦ decide (e.tid < tid))
    if i ∈ (s.itemsets[tid]).toItemset.items ∧ prev ≠ [] then
      some ⟨tid, ulsMaxAcu prev + qItemsetItemUtil p (s.itemsets[tid]) i⟩
    else none

/-- Exact correctness of incremental I-Extension ULS construction:
`extendULS_iExt p s i (buildULS p t s) = buildULS p (t.iExtend i hi) s`. -/
theorem extendULS_iExt_buildULS [IsStrictOrderedRing R] {p : ι → R}
    (t : Pattern ι) (s : QSeq ι R) (i : ι) (hi : t.lastItem < i) :
    extendULS_iExt p s i (buildULS p t s) = buildULS p (t.iExtend i hi) s := by
  have hpw1 : (extendULS_iExt p s i (buildULS p t s)).Pairwise (fun a b ↦ a.tid < b.tid) := by
    unfold extendULS_iExt
    have haux : ∀ l : List (ULSEntry s.size R), l.Pairwise (fun a b ↦ a.tid < b.tid) →
        (l.filterMap fun e ↦
          if i ∈ (s.itemsets[e.tid]).toItemset.items then
            some (ULSEntry.mk e.tid (e.acu + qItemsetItemUtil p (s.itemsets[e.tid]) i))
          else none).Pairwise (fun a b ↦ a.tid < b.tid) := by
      intro l hpw
      induction l with
      | nil => simp
      | cons a as ih =>
        rw [List.pairwise_cons] at hpw
        simp only [List.filterMap_cons]
        split_ifs with ha
        · refine List.pairwise_cons.mpr ⟨fun e he ↦ ?_, ih hpw.2⟩
          rcases List.mem_filterMap.mp he with ⟨b, hb, hbe⟩
          split_ifs at hbe with hbi
          have hEq := Option.some.inj hbe
          rw [← hEq]
          exact hpw.1 b hb
        · exact ih hpw.2
    exact haux (buildULS p t s) (buildULS_pairwise_lt p t s)
  have hpw2 := buildULS_pairwise_lt p (t.iExtend i hi) s
  have hmem_iff : ∀ e : ULSEntry s.size R,
      e ∈ extendULS_iExt p s i (buildULS p t s) ↔ e ∈ buildULS p (t.iExtend i hi) s := by
    intro e
    rw [mem_buildULS]
    have htid_iff : e.tid ∈ endingTids (t.iExtend i hi) s ↔
        e.tid ∈ endingTids t s ∧ i ∈ (s.itemsets[e.tid]).toItemset.items := by
      rw [mem_endingTids, mem_endingTids]
      constructor
      · rintro ⟨occ', hend'⟩
        rcases occurrence_iExtend_decomp p occ' with ⟨occ, _, hend, himem, _⟩
        exact ⟨⟨occ, hend.trans hend'⟩, hend' ▸ himem⟩
      · rintro ⟨⟨occ, hend⟩, himem⟩
        have himem' : i ∈ (s.itemsets[occ.endingTid]).toItemset.items := hend ▸ himem
        exact ⟨extendOcc_iExt hi occ himem', hend⟩
    have hacu_eq : e.tid ∈ endingTids t s → i ∈ (s.itemsets[e.tid]).toItemset.items →
        endingMaxUtil p t s e.tid + qItemsetItemUtil p (s.itemsets[e.tid]) i =
          endingMaxUtil p (t.iExtend i hi) s e.tid := by
      intro htid himem
      apply le_antisymm
      · rcases endingMaxUtil_eq_exists (p := p) htid with ⟨occ, hend, hmax⟩
        have himem' : i ∈ (s.itemsets[occ.endingTid]).toItemset.items := hend ▸ himem
        let occ' := extendOcc_iExt hi occ himem'
        rcases occurrence_iExtend_decomp p occ' with ⟨occ0, htids0, _, _, hutil⟩
        have hocc_eq : occ0 = occ := Occurrence.ext htids0
        have hend' : occ'.endingTid = e.tid := hend
        have hitem_eq : qItemsetItemUtil p (s.itemsets[occ'.endingTid]) i =
            qItemsetItemUtil p (s.itemsets[e.tid]) i :=
          congrArg (fun j : Fin s.size ↦ qItemsetItemUtil p (s.itemsets[j]) i) hend'
        have hutil' : occ'.util p = occ.util p + qItemsetItemUtil p (s.itemsets[e.tid]) i := by
          rw [hutil, hocc_eq, hitem_eq]
        rw [hmax, ← hutil', ← hend']
        exact util_le_endingMaxUtil p occ'
      · have htid' : e.tid ∈ endingTids (t.iExtend i hi) s := htid_iff.mpr ⟨htid, himem⟩
        rcases endingMaxUtil_eq_exists (p := p) htid' with ⟨occ', hend', hmax'⟩
        rcases occurrence_iExtend_decomp p occ' with ⟨occ, _, hend, _, hutil⟩
        have hitem_eq : qItemsetItemUtil p (s.itemsets[occ'.endingTid]) i =
            qItemsetItemUtil p (s.itemsets[e.tid]) i :=
          congrArg (fun j : Fin s.size ↦ qItemsetItemUtil p (s.itemsets[j]) i) hend'
        rw [hmax', hutil, hitem_eq]
        have h1 : occ.util p ≤ endingMaxUtil p t s e.tid := by
          rw [← hend', ← hend]
          exact util_le_endingMaxUtil p occ
        exact add_le_add_left h1 _
    unfold extendULS_iExt
    simp only [List.mem_filterMap]
    constructor
    · rintro ⟨e₀, he₀, hsome⟩
      split_ifs at hsome with himem
      have hEq := Option.some.inj hsome
      subst hEq
      rcases mem_buildULS.mp he₀ with ⟨htid, hacu⟩
      refine ⟨htid_iff.mpr ⟨htid, himem⟩, ?_⟩
      rw [hacu]
      exact hacu_eq htid himem
    · rintro ⟨htid', hacu'⟩
      rcases htid_iff.mp htid' with ⟨htid, himem⟩
      refine ⟨⟨e.tid, endingMaxUtil p t s e.tid⟩, mem_buildULS.mpr ⟨htid, rfl⟩, ?_⟩
      simp only [himem, ↓reduceIte, Option.some.injEq]
      exact ULSEntry.ext rfl ((hacu_eq htid himem).trans hacu'.symm)
  have hsub : ∀ {l₁ l₂ : List (ULSEntry s.size R)},
      l₁.Pairwise (fun a b ↦ a.tid < b.tid) → l₂.Pairwise (fun a b ↦ a.tid < b.tid) →
      (∀ e, e ∈ l₁ ↔ e ∈ l₂) → l₁ = l₂ := by
    intro l₁ l₂ h1 h2 hiff
    induction l₁ generalizing l₂ with
    | nil =>
      cases l₂ with
      | nil => rfl
      | cons b bs => exact False.elim (List.not_mem_nil ((hiff b).mpr List.mem_cons_self))
    | cons a as ih =>
      cases l₂ with
      | nil => exact False.elim (List.not_mem_nil ((hiff a).mp List.mem_cons_self))
      | cons b bs =>
        rw [List.pairwise_cons] at h1 h2
        have hab : a = b := by
          have ha : a ∈ b :: bs := (hiff a).mp List.mem_cons_self
          have hb : b ∈ a :: as := (hiff b).mpr List.mem_cons_self
          rcases List.mem_cons.mp ha with rfl | habs
          · rfl
          · rcases List.mem_cons.mp hb with rfl | hbas
            · rfl
            · exact False.elim (lt_asymm (h1.1 b hbas) (h2.1 a habs))
        subst hab
        congr 1
        refine ih h1.2 h2.2 fun e ↦ ?_
        constructor
        · intro he
          rcases List.mem_cons.mp ((hiff e).mp (List.mem_cons_of_mem a he)) with rfl | hes
          · exact False.elim (lt_irrefl _ (h1.1 e he))
          · exact hes
        · intro he
          rcases List.mem_cons.mp ((hiff e).mpr (List.mem_cons_of_mem a he)) with rfl | hes
          · exact False.elim (lt_irrefl _ (h2.1 e he))
          · exact hes
  exact hsub hpw1 hpw2 hmem_iff

/-- Exact correctness of incremental S-Extension ULS construction:
`extendULS_sExt p s i (buildULS p t s) = buildULS p (t.sExtend i) s`. -/
theorem extendULS_sExt_buildULS [IsStrictOrderedRing R] {p : ι → R}
    (t : Pattern ι) (s : QSeq ι R) (i : ι) :
    extendULS_sExt p s i (buildULS p t s) = buildULS p (t.sExtend i) s := by
  conv_lhs => unfold extendULS_sExt
  conv_rhs => unfold buildULS
  congr 1
  funext tid
  dsimp only
  set prev := (buildULS p t s).filter (fun e ↦ decide (e.tid < tid))
  have hcond_iff :
      (i ∈ (s.itemsets[tid]).toItemset.items ∧ prev ≠ []) ↔ tid ∈ endingTids (t.sExtend i) s := by
    rw [mem_endingTids, list_ne_nil_iff]
    constructor
    · rintro ⟨himem, ⟨e, he⟩⟩
      rcases List.mem_filter.mp he with ⟨heuls, hlt⟩
      have hlt' : e.tid < tid := decide_eq_true_eq.mp hlt
      rcases mem_endingTids.mp (mem_buildULS.mp heuls).1 with ⟨occ, hend⟩
      have hlt_occ : occ.endingTid < tid := hend.symm ▸ hlt'
      refine ⟨extendOcc_sExt occ tid hlt_occ himem, ?_⟩
      rw [Occurrence.endingTid_eq_getLast _ (by simp [extendOcc_sExt])]
      simp [extendOcc_sExt]
    · rintro ⟨occ', hend'⟩
      rcases occurrence_sExtend_decomp p occ' with ⟨occ, _, hlt, himem, _⟩
      refine ⟨hend' ▸ himem, ⟨⟨occ.endingTid, endingMaxUtil p t s occ.endingTid⟩, ?_⟩⟩
      exact List.mem_filter.mpr ⟨mem_buildULS.mpr ⟨mem_endingTids.mpr ⟨occ, rfl⟩, rfl⟩,
        decide_eq_true_eq.mpr (hend' ▸ hlt)⟩
  by_cases hcond : i ∈ (s.itemsets[tid]).toItemset.items ∧ prev ≠ []
  · have htid : tid ∈ endingTids (t.sExtend i) s := hcond_iff.mp hcond
    rw [ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hcond)),
      ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot htid))]
    congr 1
    congr 1
    change ulsMaxAcu prev + qItemsetItemUtil p (s.itemsets[tid]) i =
      endingMaxUtil p (t.sExtend i) s tid
    apply le_antisymm
    · have hne_prev : (prev.map ULSEntry.acu).toFinset.Nonempty := by
        rcases list_ne_nil_iff.mp hcond.2 with ⟨e, he⟩
        exact ⟨e.acu, List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, rfl⟩)⟩
      have hmem_max := maxOrZero_mem hne_prev
      rcases List.mem_map.mp (List.mem_toFinset.mp hmem_max) with ⟨e, he, heq⟩
      rcases List.mem_filter.mp he with ⟨heuls, hlt⟩
      have hlt' : e.tid < tid := decide_eq_true_eq.mp hlt
      rcases mem_buildULS.mp heuls with ⟨hetid, heacu⟩
      rcases endingMaxUtil_eq_exists (p := p) hetid with ⟨occ, hend, hmax⟩
      have hlt_occ : occ.endingTid < tid := hend.symm ▸ hlt'
      let occ' := extendOcc_sExt occ tid hlt_occ hcond.1
      have hend' : occ'.endingTid = tid := by
        rw [Occurrence.endingTid_eq_getLast _ (by simp [occ', extendOcc_sExt])]
        simp [occ', extendOcc_sExt]
      rcases occurrence_sExtend_decomp p occ' with ⟨occ0, htids0, _, _, hutil⟩
      have hocc0 : occ0 = occ := by
        apply Occurrence.ext
        rw [htids0]
        simp [occ', extendOcc_sExt]
      have hitem_eq : qItemsetItemUtil p (s.itemsets[occ'.endingTid]) i =
          qItemsetItemUtil p (s.itemsets[tid]) i :=
        congrArg (fun j : Fin s.size ↦ qItemsetItemUtil p (s.itemsets[j]) i) hend'
      have hutil' : occ'.util p = occ.util p + qItemsetItemUtil p (s.itemsets[tid]) i := by
        rw [hutil, hocc0, hitem_eq]
      calc
        ulsMaxAcu prev + qItemsetItemUtil p (s.itemsets[tid]) i
          = e.acu + qItemsetItemUtil p (s.itemsets[tid]) i :=
            congrArg (· + qItemsetItemUtil p (s.itemsets[tid]) i) heq.symm
        _ = occ.util p + qItemsetItemUtil p (s.itemsets[tid]) i := by rw [heacu, hmax]
        _ = occ'.util p := hutil'.symm
        _ ≤ endingMaxUtil p (t.sExtend i) s tid := by
            rw [← hend']
            exact util_le_endingMaxUtil p occ'
    · rcases endingMaxUtil_eq_exists (p := p) htid with ⟨occ', hend', hmax'⟩
      rcases occurrence_sExtend_decomp p occ' with ⟨occ, _, hlt, _, hutil⟩
      have hitem_eq : qItemsetItemUtil p (s.itemsets[occ'.endingTid]) i =
          qItemsetItemUtil p (s.itemsets[tid]) i :=
        congrArg (fun j : Fin s.size ↦ qItemsetItemUtil p (s.itemsets[j]) i) hend'
      rw [hmax', hutil, hitem_eq]
      have hmem_e : ⟨occ.endingTid, endingMaxUtil p t s occ.endingTid⟩ ∈ prev :=
        List.mem_filter.mpr ⟨mem_buildULS.mpr ⟨mem_endingTids.mpr ⟨occ, rfl⟩, rfl⟩,
          decide_eq_true_eq.mpr (hend' ▸ hlt)⟩
      have hle_acu : occ.util p ≤ ulsMaxAcu prev :=
        le_trans (util_le_endingMaxUtil p occ)
          (le_maxOrZero (List.mem_toFinset.mpr
            (List.mem_map.mpr ⟨⟨occ.endingTid, endingMaxUtil p t s occ.endingTid⟩, hmem_e, rfl⟩)))
      exact add_le_add_left hle_acu _
  · have hnot : tid ∉ endingTids (t.sExtend i) s := fun h ↦ hcond (hcond_iff.mpr h)
    simp only [hcond, hnot, ↓reduceIte]

end DataStructures

/-! ### Algorithm 2 (`checkClosedPatterns`, `main.tex:499-522`) -/

/-- Mutable candidate state `(CHUSP_Set, ¬CHUSP_Set)` maintained by Algorithms 1 and 2
(`main.tex:454-455, 502`). -/
@[ext]
structure ClosedSearchState (ι : Type*) [LinearOrder ι] where
  /-- Current candidate set `CHUSP_Set`. -/
  chuspSet : Finset (Pattern ι)
  /-- Known non-closed patterns `¬CHUSP_Set`. -/
  notChuspSet : Finset (Pattern ι)

section Algorithm2

variable {σ ι R : Type*} [LinearOrder ι] [Zero R] [LT R] [Fintype σ]

/-- Algorithm 2 (, `main.tex:499-522`): `checkClosedPatterns`
updating `(CHUSP_Set, ¬CHUSP_Set)` given parent pattern `t` and child extension `t'`. -/
@[expose]
def checkClosedPatterns (db : SeqDB σ ι R) (t t' : Pattern ι)
    (st : ClosedSearchState ι) : ClosedSearchState ι :=
  if support db t = support db t' then
    ⟨insert t' (st.chuspSet.erase t), insert t st.notChuspSet⟩
  else
    ⟨if t ∈ st.notChuspSet then insert t' st.chuspSet else insert t (insert t' st.chuspSet),
     st.notChuspSet⟩

theorem notChuspSet_subset_checkClosedPatterns (db : SeqDB σ ι R) (t t' : Pattern ι)
    (st : ClosedSearchState ι) :
    st.notChuspSet ⊆ (checkClosedPatterns db t t' st).notChuspSet := by
  unfold checkClosedPatterns
  split_ifs
  · exact Finset.subset_insert _ _
  · exact Finset.Subset.refl _
  · exact Finset.Subset.refl _

theorem mem_chuspSet_checkClosedPatterns_child (db : SeqDB σ ι R) (t t' : Pattern ι)
    (st : ClosedSearchState ι) :
    t' ∈ (checkClosedPatterns db t t' st).chuspSet := by
  unfold checkClosedPatterns
  split_ifs <;> simp

end Algorithm2

section Algorithm2Invariants

variable {σ ι R : Type*} [LinearOrder ι] [Semiring R] [LinearOrder R] [Fintype σ]

/-- Soundness invariant of Algorithm 2: every pattern placed in `¬CHUSP_Set` is genuinely not
a CHUSP. -/
theorem checkClosedPatterns_notChuspSet_sound {db : SeqDB σ ι R} {minUtil : R} {minSup : ℕ}
    {t t' : Pattern ι} {st : ClosedSearchState ι}
    (hlt : t < t') (hfh' : IsFHUSP db minUtil minSup t')
    (hinv : ∀ x ∈ st.notChuspSet, ¬ IsCHUSP db minUtil minSup x) :
    ∀ x ∈ (checkClosedPatterns db t t' st).notChuspSet, ¬ IsCHUSP db minUtil minSup x := by
  unfold checkClosedPatterns
  split_ifs with hsupp
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxst
    · intro hc
      exact (isCHUSP_iff.mp hc).2 t' hfh' hlt hsupp
    · exact hinv x hxst
  · exact hinv
  · exact hinv

/-- Preservation invariant of Algorithm 2: no genuine CHUSP already in `CHUSP_Set` is ever
removed by `checkClosedPatterns`. -/
theorem checkClosedPatterns_preserves_chusp {db : SeqDB σ ι R} {minUtil : R} {minSup : ℕ}
    {t t' x : Pattern ι} {st : ClosedSearchState ι}
    (hlt : t < t') (hfh' : IsFHUSP db minUtil minSup t')
    (hx : x ∈ st.chuspSet) (hxc : IsCHUSP db minUtil minSup x) :
    x ∈ (checkClosedPatterns db t t' st).chuspSet := by
  unfold checkClosedPatterns
  split_ifs with hsupp hnot
  · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, hx⟩)
    rintro rfl
    exact (isCHUSP_iff.mp hxc).2 t' hfh' hlt hsupp
  · exact Finset.mem_insert_of_mem hx
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)

end Algorithm2Invariants

/-! ### Algorithm 1 (`CHUSP`, `main.tex:448-497`) and Soundness / Completeness -/

section Algorithm1

variable {σ ι R : Type*} [LinearOrder ι] [Semiring R] [LinearOrder R] [Fintype σ]

/-- Finite set of all distinct items occurring anywhere in dataset `db`. -/
@[expose]
def allDbItems (db : SeqDB σ ι R) : Finset ι :=
  Finset.univ.biUnion fun sid ↦ (db.seq sid).distinctItems.toFinset

theorem mem_allDbItems_of_contains_item {db : SeqDB σ ι R} {t : Pattern ι} {sid : σ}
    (hcont : (db.seq sid).ContainsPattern t) {X : Itemset ι} (hX : X ∈ t.itemsets)
    {i : ι} (hi : i ∈ X.items) : i ∈ allDbItems db := by
  rcases QSeq.containsPattern_iff_nonempty_occurrence.mp hcont with ⟨occ⟩
  rcases List.mem_iff_getElem.mp hX with ⟨k, hk, rfl⟩
  have hsub := occ.subset ⟨k, hk⟩
  have hiS : i ∈ ((db.seq sid).itemsets[occ.tidAt ⟨k, hk⟩]).toItemset.items :=
    (Itemset.le_iff_subset.mp hsub) i hi
  refine Finset.mem_biUnion.mpr ⟨sid, Finset.mem_univ sid, List.mem_toFinset.mpr ?_⟩
  exact ((db.seq sid).mem_distinctItems i).mpr
    ⟨(db.seq sid).itemsets[occ.tidAt ⟨k, hk⟩], List.getElem_mem _, hiS⟩

theorem lastItem_mem_allDbItems_of_support_pos {db : SeqDB σ ι R} {t : Pattern ι}
    (hsupp : 0 < support db t) : t.lastItem ∈ allDbItems db := by
  rcases Finset.card_pos.mp hsupp with ⟨sid, hsid⟩
  exact mem_allDbItems_of_contains_item (mem_sidSet.mp hsid)
    (List.getLast_mem t.nonempty) t.lastItemset.lastItem_mem

/-- Recursive LQS-tree expansion step of Algorithm 1 (`main.tex:458-492`): prunes by `PEU`,
filters I-Extensions and S-Extensions by `RSU` and `MSP`, updates `(CHUSP_Set, ¬CHUSP_Set)`
via `checkClosedPatterns`, and recurses with depth bound `fuel`. -/
@[expose]
def chuspExpand (db : SeqDB σ ι R) (minUtil : R) (minSup : ℕ) (items : List ι) :
    ℕ → Pattern ι → ClosedSearchState ι → ClosedSearchState ι
  | 0, _, st => st
  | fuel + 1, t, st =>
    if peu db t < minUtil then st
    else
      let st1 := items.foldl (fun acc i ↦
        if hi : t.lastItem < i then
          let t' := t.iExtend i hi
          if minUtil ≤ rsu db t t' ∧ minSup ≤ support db t' ∧ 0 < support db t' then
            let acc' :=
              if minUtil ≤ dbMaxUtil db t' then checkClosedPatterns db t t' acc else acc
            chuspExpand db minUtil minSup items fuel t' acc'
          else acc
        else acc) st
      items.foldl (fun acc i ↦
        let t' := t.sExtend i
        if minUtil ≤ rsu db t t' ∧ minSup ≤ support db t' ∧ 0 < support db t' then
          let acc' :=
            if minUtil ≤ dbMaxUtil db t' then checkClosedPatterns db t t' acc else acc
          chuspExpand db minUtil minSup items fuel t' acc'
        else acc) st1

/-- Post-filtering pass of Algorithm 1 (`main.tex:493`, "Remove non-CHUSPs from CHUSP_Set"). -/
@[expose]
def postFilterCHUSP (db : SeqDB σ ι R) (minUtil : R) (minSup : ℕ)
    (S : Finset (Pattern ι)) : Finset (Pattern ι) :=
  let F := S.filter fun t ↦ IsFHUSP db minUtil minSup t
  F.filter fun t ↦ ∀ t' ∈ F, t < t' → support db t ≠ support db t'

/-- Algorithm 1 (, `main.tex:448-497`): complete CHUSP mining algorithm.
Scans 1-item roots pruned by SWU and MSP, checks each 1-item root for `IsFHUSP` before
recursively expanding its proper descendants via `chuspExpand`, and removes remaining
non-CHUSPs via `postFilterCHUSP`. -/
@[expose]
def chuspAlgorithm (db : SeqDB σ ι R) (minUtil : R) (minSup : ℕ) : Finset (Pattern ι) :=
  let items := (allDbItems db).sort (· ≤ ·)
  let initState : ClosedSearchState ι := ⟨∅, ∅⟩
  let finalState := items.foldl (fun acc i ↦
    let t₁ := Pattern.singleton i
    if minUtil ≤ swu db t₁ ∧ minSup ≤ support db t₁ ∧ 0 < support db t₁ then
      let acc' :=
        if minUtil ≤ dbMaxUtil db t₁ then ⟨insert t₁ acc.chuspSet, acc.notChuspSet⟩ else acc
      chuspExpand db minUtil minSup items (maxSeqLength db) t₁ acc'
    else acc) initState
  postFilterCHUSP db minUtil minSup finalState.chuspSet

/-- Explicit expansion of `chuspAlgorithm` given a concrete sorted item list. -/
theorem chuspAlgorithm_eq_of_sort_eq (db : SeqDB σ ι R) (minUtil : R) (minSup : ℕ)
    {items : List ι} (hitems : (allDbItems db).sort (· ≤ ·) = items) :
    chuspAlgorithm db minUtil minSup =
      postFilterCHUSP db minUtil minSup
        (items.foldl (fun acc i ↦
          let t₁ := Pattern.singleton i
          if minUtil ≤ swu db t₁ ∧ minSup ≤ support db t₁ ∧ 0 < support db t₁ then
            let acc' :=
              if minUtil ≤ dbMaxUtil db t₁ then ⟨insert t₁ acc.chuspSet, acc.notChuspSet⟩
              else acc
            chuspExpand db minUtil minSup items (maxSeqLength db) t₁ acc'
          else acc) ⟨∅, ∅⟩).chuspSet := by
  unfold chuspAlgorithm
  rw [hitems]

/-! ### Preservation and discovery invariants for `chuspExpand` and `chuspAlgorithm` -/

private theorem foldl_preserves {α β : Type*} (P : β → Prop) (f : β → α → β)
    (hstep : ∀ b a, P b → P (f b a)) (l : List α) {b₀ : β} (hb₀ : P b₀) :
    P (l.foldl f b₀) := by
  induction l generalizing b₀ with
  | nil => exact hb₀
  | cons a as ih => exact ih (hstep b₀ a hb₀)

private theorem foldl_establishes_and_preserves {α β : Type*} (P : β → Prop) (f : β → α → β)
    (hpres : ∀ b a, P b → P (f b a)) (l : List α) {a₀ : α} (ha₀ : a₀ ∈ l)
    (hest : ∀ b, P (f b a₀)) (b₀ : β) : P (l.foldl f b₀) := by
  induction l generalizing b₀ with
  | nil => exact False.elim (List.not_mem_nil ha₀)
  | cons a as ih =>
    rcases List.mem_cons.mp ha₀ with rfl | has
    · exact foldl_preserves P f hpres as (hest b₀)
    · exact ih has (f b₀ a)

/-- `chuspExpand` never deletes a genuine CHUSP that is already present in `CHUSP_Set`. -/
theorem chuspExpand_preserves_chusp (db : SeqDB σ ι R) (minUtil : R) (minSup : ℕ)
    (items : List ι) (fuel : ℕ) (t : Pattern ι) (st : ClosedSearchState ι)
    {c : Pattern ι} (hc : IsCHUSP db minUtil minSup c) (hmem : c ∈ st.chuspSet) :
    c ∈ (chuspExpand db minUtil minSup items fuel t st).chuspSet := by
  induction fuel generalizing t st with
  | zero => exact hmem
  | succ fuel' ih =>
    unfold chuspExpand
    split_ifs with hpeu
    · exact hmem
    · have hst1 : c ∈ (items.foldl (fun acc i ↦
          if hi : t.lastItem < i then
            let t' := t.iExtend i hi
            if minUtil ≤ rsu db t t' ∧ minSup ≤ support db t' ∧ 0 < support db t' then
              let acc' :=
                if minUtil ≤ dbMaxUtil db t' then checkClosedPatterns db t t' acc else acc
              chuspExpand db minUtil minSup items fuel' t' acc'
            else acc
          else acc) st).chuspSet := by
        refine foldl_preserves (fun acc : ClosedSearchState ι ↦ c ∈ acc.chuspSet) _
          (fun acc i hacc ↦ ?_) items hmem
        dsimp only
        split_ifs with hi hcond hu
        · exact ih (t.iExtend i hi) _
            (checkClosedPatterns_preserves_chusp (t.lt_iExtend i hi)
              (isFHUSP_iff.mpr ⟨isHUSP_iff.mpr hu, hcond.2.1⟩) hacc hc)
        · exact ih (t.iExtend i hi) _ hacc
        · exact hacc
        · exact hacc
      refine foldl_preserves (fun acc : ClosedSearchState ι ↦ c ∈ acc.chuspSet) _
        (fun acc i hacc ↦ ?_) items hst1
      dsimp only
      split_ifs with hcond hu
      · exact ih (t.sExtend i) _
          (checkClosedPatterns_preserves_chusp (t.lt_sExtend i)
            (isFHUSP_iff.mpr ⟨isHUSP_iff.mpr hu, hcond.2.1⟩) hacc hc)
      · exact ih (t.sExtend i) _ hacc
      · exact hacc

/-- `chuspExpand` preserves soundness of `¬CHUSP_Set`. -/
theorem chuspExpand_notChuspSet_sound (db : SeqDB σ ι R) (minUtil : R) (minSup : ℕ)
    (items : List ι) (fuel : ℕ) (t : Pattern ι) (st : ClosedSearchState ι)
    (hinv : ∀ x ∈ st.notChuspSet, ¬ IsCHUSP db minUtil minSup x) :
    ∀ x ∈ (chuspExpand db minUtil minSup items fuel t st).notChuspSet,
      ¬ IsCHUSP db minUtil minSup x := by
  induction fuel generalizing t st with
  | zero => exact hinv
  | succ fuel' ih =>
    unfold chuspExpand
    split_ifs with hpeu
    · exact hinv
    · have hst1 : ∀ x ∈ (items.foldl (fun acc i ↦
          if hi : t.lastItem < i then
            let t' := t.iExtend i hi
            if minUtil ≤ rsu db t t' ∧ minSup ≤ support db t' ∧ 0 < support db t' then
              let acc' :=
                if minUtil ≤ dbMaxUtil db t' then checkClosedPatterns db t t' acc else acc
              chuspExpand db minUtil minSup items fuel' t' acc'
            else acc
          else acc) st).notChuspSet, ¬ IsCHUSP db minUtil minSup x := by
        refine foldl_preserves
          (fun acc : ClosedSearchState ι ↦ ∀ x ∈ acc.notChuspSet, ¬ IsCHUSP db minUtil minSup x) _
          (fun acc i hacc ↦ ?_) items hinv
        dsimp only
        split_ifs with hi hcond hu
        · exact ih (t.iExtend i hi) _
            (checkClosedPatterns_notChuspSet_sound (t.lt_iExtend i hi)
              (isFHUSP_iff.mpr ⟨isHUSP_iff.mpr hu, hcond.2.1⟩) hacc)
        · exact ih (t.iExtend i hi) _ hacc
        · exact hacc
        · exact hacc
      refine foldl_preserves
        (fun acc : ClosedSearchState ι ↦ ∀ x ∈ acc.notChuspSet, ¬ IsCHUSP db minUtil minSup x) _
        (fun acc i hacc ↦ ?_) items hst1
      dsimp only
      split_ifs with hcond hu
      · exact ih (t.sExtend i) _
          (checkClosedPatterns_notChuspSet_sound (t.lt_sExtend i)
            (isFHUSP_iff.mpr ⟨isHUSP_iff.mpr hu, hcond.2.1⟩) hacc)
      · exact ih (t.sExtend i) _ hacc
      · exact hacc

/-- Discovery invariant of `chuspExpand`: any CHUSP `c` with positive support that is a proper
LQS-tree descendant of `t` within depth `fuel` is placed into `CHUSP_Set`. -/
theorem chuspExpand_finds_descendant_chusp [IsStrictOrderedRing R]
    (db : SeqDB σ ι R) (minUtil : R) (minSup : ℕ) (items : List ι)
    (hitems : ∀ i, i ∈ allDbItems db → i ∈ items)
    (fuel : ℕ) (t : Pattern ι) (st : ClosedSearchState ι)
    {c : Pattern ι} (hc : IsCHUSP db minUtil minSup c) (hsupp_c : 0 < support db c)
    (hdesc : IsProperDescendant t c) (hfuel : c.length - t.length ≤ fuel) :
    c ∈ (chuspExpand db minUtil minSup items fuel t st).chuspSet := by
  induction fuel generalizing t st with
  | zero =>
    have hlt_len : t.length < c.length := Pattern.length_lt_of_lt (isProperDescendant_lt hdesc)
    omega
  | succ fuel' ih =>
    have hfh_c : IsFHUSP db minUtil minSup c := isFHUSP_of_isCHUSP hc
    have hhusp_c : IsHUSP db minUtil c := isHUSP_of_isFHUSP hfh_c
    have hpeu_ge : minUtil ≤ peu db t :=
      le_trans (isHUSP_iff.mp hhusp_c) (dbMaxUtil_le_peu_of_isProperDescendant db hdesc)
    have hnot_peu : ¬ peu db t < minUtil := not_lt_of_ge hpeu_ge
    unfold chuspExpand
    simp only [hnot_peu, ↓reduceIte]
    have hstep_pres_i : ∀ (acc : ClosedSearchState ι) (i : ι), c ∈ acc.chuspSet →
        c ∈ (if hi : t.lastItem < i then
          let t' := t.iExtend i hi
          if minUtil ≤ rsu db t t' ∧ minSup ≤ support db t' ∧ 0 < support db t' then
            let acc' :=
              if minUtil ≤ dbMaxUtil db t' then checkClosedPatterns db t t' acc else acc
            chuspExpand db minUtil minSup items fuel' t' acc'
          else acc
        else acc).chuspSet := by
      intro acc i hacc
      dsimp only
      split_ifs with hi hcond hu
      · exact chuspExpand_preserves_chusp db minUtil minSup items fuel' (t.iExtend i hi) _ hc
          (checkClosedPatterns_preserves_chusp (t.lt_iExtend i hi)
            (isFHUSP_iff.mpr ⟨isHUSP_iff.mpr hu, hcond.2.1⟩) hacc hc)
      · exact chuspExpand_preserves_chusp db minUtil minSup items fuel' (t.iExtend i hi) _ hc hacc
      · exact hacc
      · exact hacc
    have hstep_pres_s : ∀ (acc : ClosedSearchState ι) (i : ι), c ∈ acc.chuspSet →
        c ∈ (let t' := t.sExtend i
          if minUtil ≤ rsu db t t' ∧ minSup ≤ support db t' ∧ 0 < support db t' then
            let acc' :=
              if minUtil ≤ dbMaxUtil db t' then checkClosedPatterns db t t' acc else acc
            chuspExpand db minUtil minSup items fuel' t' acc'
          else acc).chuspSet := by
      intro acc i hacc
      dsimp only
      split_ifs with hcond hu
      · exact chuspExpand_preserves_chusp db minUtil minSup items fuel' (t.sExtend i) _ hc
          (checkClosedPatterns_preserves_chusp (t.lt_sExtend i)
            (isFHUSP_iff.mpr ⟨isHUSP_iff.mpr hu, hcond.2.1⟩) hacc hc)
      · exact chuspExpand_preserves_chusp db minUtil minSup items fuel' (t.sExtend i) _ hc hacc
      · exact hacc
    rcases isProperDescendant_head hdesc with ⟨t₁, hstep, htail⟩
    have hdesc_t1_c : IsDescendant t₁ c := by
      rcases htail with rfl | hprop
      · exact isDescendant_refl _
      · exact isDescendant_of_isProperDescendant hprop
    have hrsu_ge : minUtil ≤ rsu db t t₁ :=
      le_trans (isHUSP_iff.mp hhusp_c)
        (dbMaxUtil_le_rsu_of_isDescendant db (isProperDescendant_of_isOneStepExt hstep) hdesc_t1_c)
    have hsupp_t1_ge : minSup ≤ support db t₁ :=
      le_trans (isFHUSP_iff.mp hfh_c).2 (support_antitone db (isDescendant_le hdesc_t1_c))
    have hsupp_t1_pos : 0 < support db t₁ :=
      lt_of_lt_of_le hsupp_c (support_antitone db (isDescendant_le hdesc_t1_c))
    have hcond_t1 : minUtil ≤ rsu db t t₁ ∧ minSup ≤ support db t₁ ∧ 0 < support db t₁ :=
      ⟨hrsu_ge, hsupp_t1_ge, hsupp_t1_pos⟩
    have hi_mem : t₁.lastItem ∈ items :=
      hitems t₁.lastItem (lastItem_mem_allDbItems_of_support_pos hsupp_t1_pos)
    have hlen_t1 : t₁.length = t.length + 1 := length_of_isOneStepExt hstep
    rcases isOneStepExt_iff.mp hstep with ⟨i, hi, rfl⟩ | ⟨i, rfl⟩
    · rw [Pattern.lastItem_iExtend] at hi_mem
      have hst1_has : c ∈ (items.foldl (fun acc j ↦
          if hj : t.lastItem < j then
            let t' := t.iExtend j hj
            if minUtil ≤ rsu db t t' ∧ minSup ≤ support db t' ∧ 0 < support db t' then
              let acc' :=
                if minUtil ≤ dbMaxUtil db t' then checkClosedPatterns db t t' acc else acc
              chuspExpand db minUtil minSup items fuel' t' acc'
            else acc
          else acc) st).chuspSet := by
        refine foldl_establishes_and_preserves (fun acc : ClosedSearchState ι ↦ c ∈ acc.chuspSet) _
          hstep_pres_i items hi_mem (fun acc ↦ ?_) st
        dsimp only
        simp only [hi, ↓reduceDIte]
        rw [ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hcond_t1))]
        rcases htail with heqc | hprop
        · subst heqc
          have hu : minUtil ≤ dbMaxUtil db (t.iExtend i hi) := isHUSP_iff.mp hhusp_c
          simp only [hu, ↓reduceIte]
          exact chuspExpand_preserves_chusp db minUtil minSup items fuel' (t.iExtend i hi) _ hc
            (mem_chuspSet_checkClosedPatterns_child db t (t.iExtend i hi) acc)
        · have hfuel' : c.length - (t.iExtend i hi).length ≤ fuel' := by omega
          exact ih (t.iExtend i hi) _ hprop hfuel'
      exact foldl_preserves (fun acc : ClosedSearchState ι ↦ c ∈ acc.chuspSet) _ hstep_pres_s
        items hst1_has
    · rw [Pattern.lastItem_sExtend] at hi_mem
      refine foldl_establishes_and_preserves (fun acc : ClosedSearchState ι ↦ c ∈ acc.chuspSet) _
        hstep_pres_s items hi_mem (fun acc ↦ ?_) _
      dsimp only
      rw [ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hcond_t1))]
      rcases htail with heqc | hprop
      · subst heqc
        have hu : minUtil ≤ dbMaxUtil db (t.sExtend i) := isHUSP_iff.mp hhusp_c
        simp only [hu, ↓reduceIte]
        exact chuspExpand_preserves_chusp db minUtil minSup items fuel' (t.sExtend i) _ hc
          (mem_chuspSet_checkClosedPatterns_child db t (t.sExtend i) acc)
      · have hfuel' : c.length - (t.sExtend i).length ≤ fuel' := by omega
        exact ih (t.sExtend i) _ hprop hfuel'

/-- Exactness of `postFilterCHUSP` (Algorithm 1, line 493): whenever candidate set `S` contains
every CHUSP and `0 < minUtil ∨ 1 ≤ minSup`, filtering `S` against itself yields exactly the set
of all CHUSPs. -/
theorem mem_postFilterCHUSP_iff {db : SeqDB σ ι R} {minUtil : R} {minSup : ℕ}
    (hthresh : 0 < minUtil ∨ 1 ≤ minSup) {S : Finset (Pattern ι)}
    (hcomplete : ∀ c : Pattern ι, IsCHUSP db minUtil minSup c → c ∈ S) (t : Pattern ι) :
    t ∈ postFilterCHUSP db minUtil minSup S ↔ IsCHUSP db minUtil minSup t := by
  unfold postFilterCHUSP
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨_, hfh⟩, hmax⟩
    rw [isCHUSP_iff]
    refine ⟨hfh, fun t' hfh' hlt hsupp_eq ↦ ?_⟩
    have hsupp_pos : 0 < support db t' := by
      rcases hthresh with hminU | hminS
      · exact support_pos_of_isHUSP hminU (isHUSP_of_isFHUSP hfh')
      · exact lt_of_lt_of_le Nat.one_pos (le_trans hminS (isFHUSP_iff.mp hfh').2)
    rcases exists_isCHUSP_ge_of_isFHUSP hfh' hsupp_pos with ⟨tStar, htStarC, hleStar, hsuppStar⟩
    have htStar_mem : tStar ∈ S := hcomplete tStar htStarC
    have htStar_fh : IsFHUSP db minUtil minSup tStar := isFHUSP_of_isCHUSP htStarC
    exact hmax tStar ⟨htStar_mem, htStar_fh⟩ (lt_of_lt_of_le hlt hleStar)
      (hsupp_eq.trans hsuppStar.symm)
  · intro hc
    refine ⟨⟨hcomplete t hc, isFHUSP_of_isCHUSP hc⟩, fun t' ht' hlt ↦ ?_⟩
    exact (isCHUSP_iff.mp hc).2 t' ht'.2 hlt

/-- Main correctness theorem for Algorithm 1 (, `main.tex:448-497`):
for any quantitative sequence dataset `db` with positive utilities and thresholds satisfying
`0 < minUtil ∨ 1 ≤ minSup`, `chuspAlgorithm db minUtil minSup` returns the exact set of all
closed frequent high utility sequential patterns (Definition 15). -/
theorem mem_chuspAlgorithm_iff [IsStrictOrderedRing R] (db : SeqDB σ ι R)
    (minUtil : R) (minSup : ℕ) (hthresh : 0 < minUtil ∨ 1 ≤ minSup) (t : Pattern ι) :
    t ∈ chuspAlgorithm db minUtil minSup ↔ IsCHUSP db minUtil minSup t := by
  unfold chuspAlgorithm
  refine mem_postFilterCHUSP_iff hthresh (fun c hc ↦ ?_) t
  set items := (allDbItems db).sort (· ≤ ·)
  have hitems : ∀ i, i ∈ allDbItems db → i ∈ items := fun i hi ↦
    (Finset.mem_sort (· ≤ ·)).mpr hi
  have hfh_c : IsFHUSP db minUtil minSup c := isFHUSP_of_isCHUSP hc
  have hhusp_c : IsHUSP db minUtil c := isHUSP_of_isFHUSP hfh_c
  have hsupp_c : 0 < support db c := by
    rcases hthresh with hminU | hminS
    · exact support_pos_of_isHUSP hminU hhusp_c
    · exact lt_of_lt_of_le Nat.one_pos (le_trans hminS (isFHUSP_iff.mp hfh_c).2)
  rcases exists_singleton_isDescendant c with ⟨i, hdesc⟩
  let t₁ := Pattern.singleton i
  have hle_t1_c : t₁ ≤ c := isDescendant_le hdesc
  have hswu_t1 : minUtil ≤ swu db t₁ :=
    le_trans (isHUSP_iff.mp hhusp_c)
      (le_trans (dbMaxUtil_le_swu db c) (swu_antitone db hle_t1_c))
  have hsupp_t1_ge : minSup ≤ support db t₁ :=
    le_trans (isFHUSP_iff.mp hfh_c).2 (support_antitone db hle_t1_c)
  have hsupp_t1_pos : 0 < support db t₁ :=
    lt_of_lt_of_le hsupp_c (support_antitone db hle_t1_c)
  have hcond_t1 : minUtil ≤ swu db t₁ ∧ minSup ≤ support db t₁ ∧ 0 < support db t₁ :=
    ⟨hswu_t1, hsupp_t1_ge, hsupp_t1_pos⟩
  have hi_mem : i ∈ items := by
    have hlast_t1 : t₁.lastItem = i := Pattern.singleton_lastItem i
    exact hitems i (hlast_t1 ▸ lastItem_mem_allDbItems_of_support_pos hsupp_t1_pos)
  have hpres : ∀ (acc : ClosedSearchState ι) (j : ι), c ∈ acc.chuspSet →
      c ∈ (let s₁ := Pattern.singleton j
        if minUtil ≤ swu db s₁ ∧ minSup ≤ support db s₁ ∧ 0 < support db s₁ then
          let acc' :=
            if minUtil ≤ dbMaxUtil db s₁ then ⟨insert s₁ acc.chuspSet, acc.notChuspSet⟩ else acc
          chuspExpand db minUtil minSup items (maxSeqLength db) s₁ acc'
        else acc).chuspSet := by
    intro acc j hacc
    dsimp only
    split_ifs with hcond hu
    · exact chuspExpand_preserves_chusp db minUtil minSup items (maxSeqLength db)
        (Pattern.singleton j) _ hc (Finset.mem_insert_of_mem hacc)
    · exact chuspExpand_preserves_chusp db minUtil minSup items (maxSeqLength db)
        (Pattern.singleton j) _ hc hacc
    · exact hacc
  refine foldl_establishes_and_preserves (fun acc : ClosedSearchState ι ↦ c ∈ acc.chuspSet) _
    hpres items hi_mem (fun acc ↦ ?_) (⟨∅, ∅⟩ : ClosedSearchState ι)
  dsimp only
  rw [ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hcond_t1))]
  rcases isDescendant_head hdesc with hEq | ⟨t₂, hstep, hrest⟩
  · have hEq' : t₁ = c := hEq
    subst hEq'
    have hu : minUtil ≤ dbMaxUtil db (Pattern.singleton i) := isHUSP_iff.mp hhusp_c
    rw [ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hu))]
    exact chuspExpand_preserves_chusp db minUtil minSup items (maxSeqLength db)
      (Pattern.singleton i) _ hc (Finset.mem_insert_self (Pattern.singleton i) acc.chuspSet)
  · have hprop : IsProperDescendant t₁ c :=
      isProperDescendant_of_isProperDescendant_of_isDescendant
        (isProperDescendant_of_isOneStepExt hstep) hrest
    have hlen_c : c.length ≤ maxSeqLength db := length_le_maxSeqLength_of_support_pos db hsupp_c
    have hfuel : c.length - t₁.length ≤ maxSeqLength db := by omega
    exact chuspExpand_finds_descendant_chusp db minUtil minSup items hitems (maxSeqLength db) t₁ _
      hc hsupp_c hprop hfuel

end Algorithm1

end Papers.arxiv_2302_11426
