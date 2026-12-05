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

public import Papers.arxiv_2302_11426.Defs
public import Mathlib.Data.Finset.Max

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange

/-!
# Occurrences, Sequence Utilities, Support, and Pattern Classifications

This module formalizes occurrences, ending q-item maximum utility, sequence utility sets,
sequence maximum utility, HUSPs, support, FHUSPs, and CHUSPs from Section 3 of
Tai Dinh, Philippe Fournier-Viger, and Huynh Van Hong,
*Mining compact high utility sequential patterns* (`arXiv:2302.11426`, `main.tex:253-345`).

## Main definitions

* `Occurrence`, `occurrencesList`, `occurrencesFinset` — embeddings of patterns into q-sequences
  and their computable complete enumeration.
* `endingTids`, `endingMaxUtil` — ending q-item maximum utility (Definition 9).
* `seqUtilSet`, `seqUtilMultiset`, `dbUtilSet`, `dbUtilMultiset` — sequence utility sets and
  occurrence multisets (Definition 10).
* `seqMaxUtil`, `dbMaxUtil` — sequence and dataset maximum utility (Definition 11).
* `IsHUSP`, `sidSet`, `support`, `IsFHUSP`, `IsCHUSP` — HUSP, support, FHUSP, and CHUSP
  (Definitions 12–15).
-/

public section

namespace Papers.arxiv_2302_11426

/-! ### Occurrences and matched q-subsequences -/

/-- An occurrence (embedding) of pattern `t` inside q-sequence `s`, recording the strictly
increasing transaction indices `tids` matching each itemset of `t`. -/
@[ext]
structure Occurrence {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    (t : Pattern ι) (s : QSeq ι R) where
  /-- Strictly increasing transaction indices matching each itemset of `t`. -/
  tids : List (Fin s.size)
  /-- Length matches the number of itemsets in `t`. -/
  length_eq : tids.length = t.size
  /-- Transaction indices are strictly increasing (`j₁ < j₂ < ... < jₘ`). -/
  strictMono : tids.Pairwise (· < ·)
  /-- Each itemset of `t` is contained in the matched q-itemset of `s`. -/
  subset : ∀ (k : Fin t.size),
    t.itemsets[k] ≤ (s.itemsets[tids[k.val]'(by rw [length_eq]; exact k.isLt)]).toItemset

instance Occurrence.instDecidableEq {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    {t : Pattern ι} {s : QSeq ι R} : DecidableEq (Occurrence t s) := fun a b ↦
  if h : a.tids = b.tids then isTrue (Occurrence.ext h)
  else isFalse (fun hab ↦ h (congrArg Occurrence.tids hab))

/-- The transaction index matched to the `k`-th itemset of `t` in occurrence `occ`. -/
@[expose]
def Occurrence.tidAt {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    {t : Pattern ι} {s : QSeq ι R} (occ : Occurrence t s) (k : Fin t.size) : Fin s.size :=
  occ.tids[k.val]'(by rw [occ.length_eq]; exact k.isLt)

theorem Occurrence.tidAt_eq_getElem {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    {t : Pattern ι} {s : QSeq ι R} (occ : Occurrence t s) (k : Fin t.size) :
    occ.tidAt k = occ.tids[k.val]'(by rw [occ.length_eq]; exact k.isLt) :=
  rfl

theorem Occurrence.tidAt_strictMono {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    {t : Pattern ι} {s : QSeq ι R} (occ : Occurrence t s) : StrictMono occ.tidAt := by
  intro i j hij
  exact List.pairwise_iff_getElem.mp occ.strictMono i.val j.val
    (by rw [occ.length_eq]; exact i.isLt) (by rw [occ.length_eq]; exact j.isLt) hij

/-- The transaction index of the ending q-item of occurrence `occ` (`main.tex:263`). -/
@[expose]
def Occurrence.endingTid {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    {t : Pattern ι} {s : QSeq ι R} (occ : Occurrence t s) : Fin s.size :=
  occ.tids.getLast (by
    intro h
    have hlen := occ.length_eq
    rw [h, List.length_nil] at hlen
    exact Nat.ne_of_gt t.size_pos hlen.symm)

theorem Occurrence.endingTid_eq_tidAt {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    {t : Pattern ι} {s : QSeq ι R} (occ : Occurrence t s) :
    occ.endingTid = occ.tidAt ⟨t.size - 1, Nat.sub_lt t.size_pos Nat.one_pos⟩ := by
  unfold Occurrence.endingTid Occurrence.tidAt
  rw [List.getLast_eq_getElem]
  congr 1
  simp [occ.length_eq]

theorem Occurrence.endingTid_eq_getLast {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    {t : Pattern ι} {s : QSeq ι R} (occ : Occurrence t s) (hne : occ.tids ≠ []) :
    occ.endingTid = occ.tids.getLast hne :=
  rfl

/-- The matched q-itemset extracted from q-itemset `X` by keeping items in `T`. -/
@[expose]
def restrictQItemset {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    (X : QItemset ι R) (T : Itemset ι) (hT : T ≤ X.toItemset) : QItemset ι R where
  items := X.items.filter (fun x ↦ decide (x.item ∈ T.items))
  nonempty := by
    have hmem : T.firstItem ∈ T.items := List.head_mem T.nonempty
    have hmemX : T.firstItem ∈ X.toItemset.items := (Itemset.le_iff_subset.mp hT) _ hmem
    rcases List.mem_map.mp hmemX with ⟨x, hx, hxi⟩
    intro hnil
    have hxin : x ∈ X.items.filter (fun y ↦ decide (y.item ∈ T.items)) :=
      List.mem_filter.mpr ⟨hx, decide_eq_true_eq.mpr (hxi ▸ hmem)⟩
    rw [hnil] at hxin
    exact List.not_mem_nil hxin
  sorted := X.sorted.filter _

theorem restrictQItemset_toItemset {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    (X : QItemset ι R) (T : Itemset ι) (hT : T ≤ X.toItemset) :
    (restrictQItemset X T hT).toItemset = T := by
  apply Itemset.ext
  have hp1 : ((X.items.filter (fun x ↦ decide (x.item ∈ T.items))).map QItem.item).Pairwise
      (· < ·) := (restrictQItemset X T hT).toItemset.sorted
  refine eq_of_sublist_antisymm
    (sublist_of_pairwise_lt_of_subset hp1 T.sorted fun i hi ↦ ?_)
    (sublist_of_pairwise_lt_of_subset T.sorted hp1 fun i hi ↦ ?_)
  · rcases List.mem_map.mp hi with ⟨x, hx, rfl⟩
    exact decide_eq_true_eq.mp (List.mem_filter.mp hx).2
  · have hiX : i ∈ X.toItemset.items := (Itemset.le_iff_subset.mp hT) i hi
    rcases List.mem_map.mp hiX with ⟨x, hx, rfl⟩
    exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, decide_eq_true_eq.mpr hi⟩, rfl⟩

theorem restrictQItemset_contains {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    (X : QItemset ι R) (T : Itemset ι) (hT : T ≤ X.toItemset) :
    X.Contains (restrictQItemset X T hT) :=
  QItemset.contains_iff.mpr List.filter_sublist

@[simp]
theorem restrictQItemset_items {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    (X : QItemset ι R) (T : Itemset ι) (hT : T ≤ X.toItemset) :
    (restrictQItemset X T hT).items = X.items.filter (fun x ↦ decide (x.item ∈ T.items)) :=
  rfl

theorem qItemsetUtil_restrictQItemset_singleton {ι R : Type*} [LinearOrder ι] [Semiring R] [LT R]
    (p : ι → R) (X : QItemset ι R) (i : ι) (hi : Itemset.singleton i ≤ X.toItemset) :
    qItemsetUtil p (restrictQItemset X (Itemset.singleton i) hi) = qItemsetItemUtil p X i := by
  rw [qItemsetUtil_eq_sum, qItemsetItemUtil_eq_sum, restrictQItemset_items]
  simp only [Itemset.singleton_items, List.mem_singleton]

/-- The matched q-subsequence `s' ⊆ s` corresponding to an occurrence `occ` of `t` in `s`. -/
@[expose]
def Occurrence.toQSeq {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    {t : Pattern ι} {s : QSeq ι R} (occ : Occurrence t s) : QSeq ι R where
  itemsets := (List.finRange t.size).map fun k ↦
    restrictQItemset (s.itemsets[occ.tidAt k]) (t.itemsets[k]) (occ.subset k)
  nonempty := by
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_map, List.length_finRange, List.length_nil] at hlen
    exact Nat.ne_of_gt t.size_pos hlen

theorem Occurrence.toQSeq_matches {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    {t : Pattern ι} {s : QSeq ι R} (occ : Occurrence t s) :
    occ.toQSeq.Matches t := by
  rw [QSeq.matches_iff]
  have hsz : occ.toQSeq.size = t.size := by
    rw [QSeq.size_eq_itemsets_length]
    simp [Occurrence.toQSeq]
  refine ⟨hsz, fun k ↦ ?_⟩
  have hk : k.val < t.size := by simpa [hsz] using k.isLt
  have hget : occ.toQSeq.itemsets[k.val]'k.isLt =
      restrictQItemset (s.itemsets[occ.tidAt ⟨k.val, hk⟩]) (t.itemsets[k.val]'hk)
        (occ.subset ⟨k.val, hk⟩) := by
    simp only [Occurrence.toQSeq, List.getElem_map, List.getElem_finRange]
    rfl
  change (occ.toQSeq.itemsets[k.val]'k.isLt).toItemset = t.itemsets[k.val]'hk
  rw [hget]
  exact restrictQItemset_toItemset _ _ _

theorem Occurrence.toQSeq_isSubseq {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    {t : Pattern ι} {s : QSeq ι R} (occ : Occurrence t s) :
    occ.toQSeq.IsSubseq s := by
  rw [QSeq.isSubseq_iff]
  have hsz : occ.toQSeq.size = t.size := by
    rw [QSeq.size_eq_itemsets_length]
    simp [Occurrence.toQSeq]
  refine ⟨fun k ↦ occ.tidAt ⟨k.val, hsz ▸ k.isLt⟩, ?_, ?_⟩
  · intro i j hij
    exact occ.tidAt_strictMono
      (show (⟨i.val, hsz ▸ i.isLt⟩ : Fin t.size) < ⟨j.val, hsz ▸ j.isLt⟩ from hij)
  · intro k
    have hk : k.val < t.size := hsz ▸ k.isLt
    have hget : occ.toQSeq.itemsets[k.val]'k.isLt =
        restrictQItemset (s.itemsets[occ.tidAt ⟨k.val, hk⟩]) (t.itemsets[k.val]'hk)
          (occ.subset ⟨k.val, hk⟩) := by
      simp only [Occurrence.toQSeq, List.getElem_map, List.getElem_finRange]
      rfl
    change (s.itemsets[occ.tidAt ⟨k.val, hk⟩]).Contains (occ.toQSeq.itemsets[k.val]'k.isLt)
    rw [hget]
    exact restrictQItemset_contains _ _ _

theorem QSeq.containsPattern_iff_nonempty_occurrence {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    {s : QSeq ι R} {t : Pattern ι} :
    s.ContainsPattern t ↔ Nonempty (Occurrence t s) := by
  rw [QSeq.containsPattern_iff, Pattern.le_iff_exists_embedding]
  constructor
  · rintro ⟨f, hf, hsub⟩
    refine ⟨⟨(List.finRange t.size).map (fun k ↦ Fin.cast (QSeq.toPattern_size s) (f k)),
      by simp, ?_, ?_⟩⟩
    · rw [List.pairwise_map]
      exact (List.pairwise_lt_finRange t.size).imp fun {a b} hab ↦ hf hab
    · intro k
      have hfk : (f k).val < s.itemsets.length :=
        lt_of_lt_of_eq (f k).isLt ((QSeq.toPattern_size s).trans (QSeq.size_eq_itemsets_length s))
      have hmap : s.toPattern.itemsets[f k] = (s.itemsets[(f k).val]'hfk).toItemset :=
        List.getElem_map (f := QItemset.toItemset)
      have hk := hsub k
      rw [hmap] at hk
      simpa using hk
  · rintro ⟨occ⟩
    refine ⟨fun k ↦ Fin.cast (QSeq.toPattern_size s).symm (occ.tidAt k), ?_, ?_⟩
    · intro i j hij
      exact occ.tidAt_strictMono hij
    · intro k
      have hk := occ.subset k
      simp only [QSeq.toPattern_itemsets, Fin.getElem_fin, List.getElem_map]
      exact hk

theorem QSeq.containsPattern_iff_exists_subseq_matches {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    {s : QSeq ι R} {t : Pattern ι} :
    s.ContainsPattern t ↔ ∃ s' : QSeq ι R, s'.IsSubseq s ∧ s'.Matches t := by
  rw [QSeq.containsPattern_iff_nonempty_occurrence]
  constructor
  · rintro ⟨occ⟩
    exact ⟨occ.toQSeq, occ.toQSeq_isSubseq, occ.toQSeq_matches⟩
  · rintro ⟨s', hsubseq, hmatch⟩
    rcases QSeq.isSubseq_iff.mp hsubseq with ⟨f, hf, hcont⟩
    rcases QSeq.matches_iff.mp hmatch with ⟨hsz, hitem⟩
    have hsub : ∀ k : Fin t.size,
        t.itemsets[k] ≤ (s.itemsets[f ⟨k.val, by rw [hsz]; exact k.isLt⟩]).toItemset := by
      intro k
      have hk : k.val < s'.size := by rw [hsz]; exact k.isLt
      have h1 : (s'.itemsets[k.val]'hk).toItemset = t.itemsets[k] := hitem ⟨k.val, hk⟩
      have h2 : (s'.itemsets[k.val]'hk).toItemset ≤ (s.itemsets[f ⟨k.val, hk⟩]).toItemset := by
        rw [Itemset.le_iff_sublist]
        exact (QItemset.contains_iff.mp (hcont ⟨k.val, hk⟩)).map QItem.item
      rwa [h1] at h2
    refine ⟨⟨(List.finRange t.size).map (fun k ↦ f ⟨k.val, by rw [hsz]; exact k.isLt⟩),
      by simp, ?_, ?_⟩⟩
    · rw [List.pairwise_map]
      exact (List.pairwise_lt_finRange t.size).imp fun {a b} hab ↦ hf hab
    · intro k
      simpa using hsub k

/-- Utility of an occurrence `occ` of `t` in `s` (`u(s')`). -/
@[expose]
def Occurrence.util {ι R : Type*} [LinearOrder ι] [Semiring R] [LT R]
    (p : ι → R) {t : Pattern ι} {s : QSeq ι R} (occ : Occurrence t s) : R :=
  qSeqUtil p occ.toQSeq

theorem Occurrence.util_eq_sum {ι R : Type*} [LinearOrder ι] [Semiring R] [LT R]
    (p : ι → R) {t : Pattern ι} {s : QSeq ι R} (occ : Occurrence t s) :
    occ.util p =
      ∑ k : Fin t.size,
        qItemsetUtil p
          (restrictQItemset (s.itemsets[occ.tidAt k]) (t.itemsets[k]) (occ.subset k)) := by
  unfold Occurrence.util
  rw [qSeqUtil_eq_sum]
  unfold Occurrence.toQSeq
  rw [List.map_map]
  exact list_finRange_map_sum t.size _

theorem Occurrence.util_pos {ι R : Type*} [LinearOrder ι] [Semiring R] [LinearOrder R]
    [IsStrictOrderedRing R] {p : ι → R} (hp : ∀ i, 0 < p i) {t : Pattern ι} {s : QSeq ι R}
    (occ : Occurrence t s) : 0 < occ.util p :=
  qSeqUtil_pos hp occ.toQSeq

theorem Occurrence.util_le_qSeqUtil {ι R : Type*} [LinearOrder ι] [Semiring R] [LinearOrder R]
    [IsStrictOrderedRing R] {p : ι → R} (hp : ∀ i, 0 < p i) {t : Pattern ι} {s : QSeq ι R}
    (occ : Occurrence t s) : occ.util p ≤ qSeqUtil p s := by
  rw [occ.util_eq_sum]
  have hle_itemset : ∀ k : Fin t.size,
      qItemsetUtil p (restrictQItemset (s.itemsets[occ.tidAt k]) (t.itemsets[k]) (occ.subset k)) ≤
      qItemsetUtil p (s.itemsets[occ.tidAt k]) := fun k ↦
    sum_filter_le_sum hp _ (s.itemsets[occ.tidAt k]).items
  calc
    ∑ k : Fin t.size,
        qItemsetUtil p
          (restrictQItemset (s.itemsets[occ.tidAt k]) (t.itemsets[k]) (occ.subset k))
      ≤ ∑ k : Fin t.size, qItemsetUtil p (s.itemsets[occ.tidAt k]) :=
        Finset.sum_le_sum fun k _ ↦ hle_itemset k
    _ = ∑ j ∈ Finset.univ.image occ.tidAt, qItemsetUtil p (s.itemsets[j]) := by
        rw [Finset.sum_image (fun _ _ _ _ hab ↦ occ.tidAt_strictMono.injective hab)]
    _ ≤ ∑ j : Fin s.size, qItemsetUtil p (s.itemsets[j]) :=
        Finset.sum_le_univ_sum_of_nonneg fun j ↦ qItemsetUtil_nonneg hp (s.itemsets[j])
    _ = qSeqUtil p s := (list_map_sum_eq_fin_sum s.itemsets (qItemsetUtil p)).symm

/-! ### Computable enumeration of all occurrences of `t` in `s` -/

/-- Recursive DFS enumerating strictly increasing transaction-index paths matching `ts` in `s`
starting from index `start`. -/
@[expose]
def matchPathsAux {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    (s : QSeq ι R) : List (Itemset ι) → ℕ → List (List (Fin s.size))
  | [], _ => [[]]
  | T :: ts, start =>
    (List.finRange s.size).flatMap fun j ↦
      if start ≤ j.val ∧ T ≤ (s.itemsets[j]).toItemset then
        (matchPathsAux s ts (j.val + 1)).map (j :: ·)
      else []

/-- Exact membership specification for `matchPathsAux`. -/
theorem mem_matchPathsAux {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    (s : QSeq ι R) (ts : List (Itemset ι)) (start : ℕ) (l : List (Fin s.size)) :
    l ∈ matchPathsAux s ts start ↔
      ∃ hlen : l.length = ts.length,
        l.Pairwise (· < ·) ∧
          (∀ j ∈ l, start ≤ j.val) ∧
          ∀ (k : Fin ts.length),
            ts[k] ≤ (s.itemsets[l[k.val]'(by rw [hlen]; exact k.isLt)]).toItemset := by
  induction ts generalizing start l with
  | nil =>
    simp only [matchPathsAux, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨rfl, List.Pairwise.nil, fun _ h ↦ False.elim (List.not_mem_nil h),
        fun k ↦ Fin.elim0 k⟩
    · rintro ⟨hlen, _, _, _⟩
      exact List.eq_nil_of_length_eq_zero hlen
  | cons T ts ih =>
    simp only [matchPathsAux, List.mem_flatMap, List.mem_finRange, true_and]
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
        have hcond : start ≤ j.val ∧ T ≤ (s.itemsets[j]).toItemset :=
          ⟨hge j List.mem_cons_self, by simpa using hsub ⟨0, Nat.succ_pos _⟩⟩
        rw [ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hcond))]
        refine List.mem_map.mpr ⟨js, (ih (j.val + 1) js).mpr ?_, rfl⟩
        refine ⟨by simpa using hlen, hpw.2, fun x hx ↦ Nat.succ_le_of_lt (hpw.1 x hx),
          fun k ↦ by simpa using hsub k.succ⟩

private theorem nodup_matchPathsAux {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    (s : QSeq ι R) (ts : List (Itemset ι)) (start : ℕ) :
    (matchPathsAux s ts start).Nodup := by
  induction ts generalizing start with
  | nil => simp [matchPathsAux]
  | cons T ts ih =>
    unfold matchPathsAux
    rw [List.nodup_flatMap]
    refine ⟨fun j _ ↦ ?_, ?_⟩
    · split_ifs
      · exact (ih (j.val + 1)).map List.cons_injective
      · exact List.nodup_nil
    · refine (List.nodup_finRange s.size).imp_of_mem fun {a b} _ _ hab _ h1 h2 ↦ ?_
      dsimp only at h1 h2
      split_ifs at h1 with hc1
      · split_ifs at h2 with hc2
        · rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩
          rcases List.mem_map.mp h2 with ⟨_, _, hEq⟩
          exact hab (List.cons.inj hEq).1.symm
        · exact List.not_mem_nil h2
      · exact List.not_mem_nil h1

/-- Computable list of all occurrences of pattern `t` in q-sequence `s`. -/
@[expose]
def occurrencesList {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    (t : Pattern ι) (s : QSeq ι R) : List (Occurrence t s) :=
  (matchPathsAux s t.itemsets 0).attach.map fun ⟨l, hl⟩ ↦
    let h := (mem_matchPathsAux s t.itemsets 0 l).mp hl
    ⟨l, h.1, h.2.1, h.2.2.2⟩

theorem mem_occurrencesList {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    {t : Pattern ι} {s : QSeq ι R} (occ : Occurrence t s) :
    occ ∈ occurrencesList t s := by
  unfold occurrencesList
  have hl : occ.tids ∈ matchPathsAux s t.itemsets 0 :=
    (mem_matchPathsAux s t.itemsets 0 occ.tids).mpr
      ⟨occ.length_eq, occ.strictMono, fun _ _ ↦ Nat.zero_le _, occ.subset⟩
  exact List.mem_map.mpr ⟨⟨occ.tids, hl⟩, List.mem_attach _ _, Occurrence.ext rfl⟩

theorem nodup_occurrencesList {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    (t : Pattern ι) (s : QSeq ι R) : (occurrencesList t s).Nodup := by
  unfold occurrencesList
  have hnd : (matchPathsAux s t.itemsets 0).attach.Nodup :=
    List.nodup_attach.mpr (nodup_matchPathsAux s t.itemsets 0)
  refine hnd.map fun a b hab ↦ ?_
  exact Subtype.ext (congrArg Occurrence.tids hab)

/-- Finite set of all occurrences of pattern `t` in q-sequence `s`. -/
@[expose]
def occurrencesFinset {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    (t : Pattern ι) (s : QSeq ι R) : Finset (Occurrence t s) :=
  ⟨occurrencesList t s, nodup_occurrencesList t s⟩

@[simp]
theorem mem_occurrencesFinset {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    {t : Pattern ι} {s : QSeq ι R} (occ : Occurrence t s) :
    occ ∈ occurrencesFinset t s :=
  mem_occurrencesList occ

theorem occurrencesFinset_nonempty_iff {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    {t : Pattern ι} {s : QSeq ι R} :
    (occurrencesFinset t s).Nonempty ↔ s.ContainsPattern t := by
  rw [QSeq.containsPattern_iff_nonempty_occurrence]
  exact ⟨fun ⟨occ, _⟩ ↦ ⟨occ⟩, fun ⟨occ⟩ ↦ ⟨occ, mem_occurrencesFinset occ⟩⟩

instance QSeq.instDecidableContainsPattern {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    (s : QSeq ι R) (t : Pattern ι) : Decidable (s.ContainsPattern t) :=
  decidable_of_iff (occurrencesFinset t s).Nonempty occurrencesFinset_nonempty_iff

/-- Maximum element of a finite set, or `0` if the set is empty. -/
@[expose]
def maxOrZero {R : Type*} [LinearOrder R] [Zero R] (S : Finset R) : R :=
  if h : S.Nonempty then S.max' h else 0

@[simp]
theorem maxOrZero_empty {R : Type*} [LinearOrder R] [Zero R] :
    maxOrZero (∅ : Finset R) = 0 := by
  simp [maxOrZero]

theorem le_maxOrZero {R : Type*} [LinearOrder R] [Zero R] {S : Finset R} {x : R} (hx : x ∈ S) :
    x ≤ maxOrZero S := by
  have hne : S.Nonempty := ⟨x, hx⟩
  simp only [maxOrZero, hne, ↓reduceDIte]
  exact Finset.le_max' S x hx

theorem maxOrZero_le {R : Type*} [LinearOrder R] [Zero R] {S : Finset R} {b : R}
    (hb : 0 ≤ b) (hS : ∀ x ∈ S, x ≤ b) : maxOrZero S ≤ b := by
  by_cases hne : S.Nonempty
  · simp only [maxOrZero, hne, ↓reduceDIte]
    exact (Finset.max'_le_iff S hne).mpr hS
  · simp only [maxOrZero, hne, ↓reduceDIte]
    exact hb

theorem maxOrZero_nonneg {R : Type*} [LinearOrder R] [Zero R] {S : Finset R}
    (hS : ∀ x ∈ S, 0 ≤ x) : 0 ≤ maxOrZero S := by
  by_cases hne : S.Nonempty
  · rcases hne with ⟨x, hx⟩
    exact le_trans (hS x hx) (le_maxOrZero hx)
  · simp [maxOrZero, hne]

theorem maxOrZero_mem {R : Type*} [LinearOrder R] [Zero R] {S : Finset R} (hS : S.Nonempty) :
    maxOrZero S ∈ S := by
  simp only [maxOrZero, hS, ↓reduceDIte]
  exact Finset.max'_mem S hS

theorem maxOrZero_mono {R : Type*} [LinearOrder R] [Zero R] {S₁ S₂ : Finset R}
    (hsub : S₁ ⊆ S₂) (hS₂ : ∀ x ∈ S₂, 0 ≤ x) : maxOrZero S₁ ≤ maxOrZero S₂ :=
  maxOrZero_le (maxOrZero_nonneg hS₂) fun _ hx ↦ le_maxOrZero (hsub hx)

/-! ### Pattern utilities, support, HUSP, FHUSP, and CHUSP (Definitions 9–15) -/

section PatternUtilities

variable {σ ι R : Type*} [LinearOrder ι]

/-- Finite set of transaction indices where occurrences of `t` in `s` end (`main.tex:263`). -/
@[expose]
def endingTids [Zero R] [LT R] (t : Pattern ι) (s : QSeq ι R) : Finset (Fin s.size) :=
  (occurrencesFinset t s).image Occurrence.endingTid

theorem mem_endingTids [Zero R] [LT R] {t : Pattern ι} {s : QSeq ι R} {tid : Fin s.size} :
    tid ∈ endingTids t s ↔ ∃ occ : Occurrence t s, occ.endingTid = tid := by
  simp [endingTids]

/-- Definition 13 (`main.tex:310-313`, `main.tex:370`): the set of sequence IDs containing `t`
in `SDB`. -/
@[expose]
def sidSet [Zero R] [LT R] [Fintype σ] (db : SeqDB σ ι R) (t : Pattern ι) : Finset σ :=
  Finset.univ.filter fun sid ↦ (db.seq sid).ContainsPattern t

theorem mem_sidSet [Zero R] [LT R] [Fintype σ] {db : SeqDB σ ι R} {t : Pattern ι} {sid : σ} :
    sid ∈ sidSet db t ↔ (db.seq sid).ContainsPattern t := by
  simp [sidSet]

theorem sidSet_antitone [Zero R] [LT R] [Fintype σ] (db : SeqDB σ ι R)
    {t₁ t₂ : Pattern ι} (h : t₁ ≤ t₂) : sidSet db t₂ ⊆ sidSet db t₁ := by
  intro sid hsid
  rw [mem_sidSet, QSeq.containsPattern_iff] at hsid ⊢
  exact h.trans hsid

/-- Definition 13 (`main.tex:310-313`): support `supp(t)` of `t` in `SDB`. -/
@[expose]
def support [Zero R] [LT R] [Fintype σ] (db : SeqDB σ ι R) (t : Pattern ι) : ℕ :=
  (sidSet db t).card

theorem support_antitone [Zero R] [LT R] [Fintype σ] (db : SeqDB σ ι R)
    {t₁ t₂ : Pattern ι} (h : t₁ ≤ t₂) : support db t₂ ≤ support db t₁ :=
  Finset.card_le_card (sidSet_antitone db h)

variable [Semiring R] [LinearOrder R]

/-- Definition 9 (`main.tex:261-264`): ending q-item maximum utility `u(t, i_{tid}, s)`. -/
@[expose]
def endingMaxUtil (p : ι → R) (t : Pattern ι) (s : QSeq ι R) (tid : Fin s.size) : R :=
  maxOrZero (((occurrencesFinset t s).filter (fun occ ↦ occ.endingTid = tid)).image
    (Occurrence.util p))

theorem util_le_endingMaxUtil (p : ι → R) {t : Pattern ι} {s : QSeq ι R}
    (occ : Occurrence t s) : occ.util p ≤ endingMaxUtil p t s occ.endingTid :=
  le_maxOrZero (Finset.mem_image.mpr ⟨occ, Finset.mem_filter.mpr
    ⟨mem_occurrencesFinset occ, rfl⟩, rfl⟩)

theorem endingMaxUtil_eq_exists {p : ι → R} {t : Pattern ι} {s : QSeq ι R} {tid : Fin s.size}
    (htid : tid ∈ endingTids t s) :
    ∃ occ : Occurrence t s, occ.endingTid = tid ∧ endingMaxUtil p t s tid = occ.util p := by
  rcases mem_endingTids.mp htid with ⟨occ₀, hocc₀⟩
  have hne : (((occurrencesFinset t s).filter (fun occ ↦ occ.endingTid = tid)).image
      (Occurrence.util p)).Nonempty :=
    ⟨occ₀.util p, Finset.mem_image.mpr ⟨occ₀, Finset.mem_filter.mpr
      ⟨mem_occurrencesFinset occ₀, hocc₀⟩, rfl⟩⟩
  have hmem := maxOrZero_mem hne
  rcases Finset.mem_image.mp hmem with ⟨occ, hocc, heq⟩
  exact ⟨occ, (Finset.mem_filter.mp hocc).2, heq.symm⟩

/-- Definition 10 (`main.tex:269-272`): sequence utility set `v(t, s)` of `t` in `s`. -/
@[expose]
def seqUtilSet (p : ι → R) (t : Pattern ι) (s : QSeq ι R) : Finset R :=
  (occurrencesFinset t s).image (Occurrence.util p)

/-- Multiset of occurrence utilities of `t` in `s`, preserving multiplicities across distinct
occurrences as shown in Example 7 (`main.tex:274`). -/
@[expose]
def seqUtilMultiset (p : ι → R) (t : Pattern ι) (s : QSeq ι R) : Multiset R :=
  (occurrencesFinset t s).val.map (Occurrence.util p)

/-- Definition 10 (`main.tex:271`): dataset-level sequence utility set `v(t)` in `SDB`. -/
@[expose]
def dbUtilSet [Fintype σ] (db : SeqDB σ ι R) (t : Pattern ι) : Finset R :=
  Finset.univ.biUnion fun sid ↦ seqUtilSet db.profit t (db.seq sid)

/-- Dataset-level occurrence utility multiset of `t` in `SDB` (Example 7, `main.tex:274`). -/
@[expose]
def dbUtilMultiset [Fintype σ] (db : SeqDB σ ι R) (t : Pattern ι) : Multiset R :=
  ∑ sid : σ, seqUtilMultiset db.profit t (db.seq sid)

/-- Definition 11 (`main.tex:277-280`): maximum utility `u_max(t, s)` of `t` in `s`. -/
@[expose]
def seqMaxUtil (p : ι → R) (t : Pattern ι) (s : QSeq ι R) : R :=
  maxOrZero (seqUtilSet p t s)

theorem util_le_seqMaxUtil (p : ι → R) {t : Pattern ι} {s : QSeq ι R} (occ : Occurrence t s) :
    occ.util p ≤ seqMaxUtil p t s :=
  le_maxOrZero (Finset.mem_image.mpr ⟨occ, mem_occurrencesFinset occ, rfl⟩)

theorem seqMaxUtil_le {p : ι → R} {t : Pattern ι} {s : QSeq ι R} {b : R}
    (hb : 0 ≤ b) (h : ∀ occ : Occurrence t s, occ.util p ≤ b) :
    seqMaxUtil p t s ≤ b :=
  maxOrZero_le hb fun r hr ↦ by
    rcases Finset.mem_image.mp hr with ⟨occ, _, rfl⟩
    exact h occ

theorem seqMaxUtil_eq_zero_of_not_contains (p : ι → R) {t : Pattern ι} {s : QSeq ι R}
    (h : ¬ s.ContainsPattern t) : seqMaxUtil p t s = 0 := by
  have hempty : seqUtilSet p t s = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨occ, _, _⟩
    exact h (QSeq.containsPattern_iff_nonempty_occurrence.mpr ⟨occ⟩)
  simp [seqMaxUtil, hempty]

/-- Definition 11 (`main.tex:279`): maximum utility `u_max(t)` of `t` in dataset `SDB`. -/
@[expose]
def dbMaxUtil [Fintype σ] (db : SeqDB σ ι R) (t : Pattern ι) : R :=
  ∑ sid : σ, seqMaxUtil db.profit t (db.seq sid)

theorem dbMaxUtil_eq_sum_sidSet [Fintype σ] (db : SeqDB σ ι R) (t : Pattern ι) :
    dbMaxUtil db t = ∑ sid ∈ sidSet db t, seqMaxUtil db.profit t (db.seq sid) := by
  unfold dbMaxUtil
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun sid _ hnot ↦ ?_
  rw [mem_sidSet] at hnot
  exact seqMaxUtil_eq_zero_of_not_contains db.profit hnot

theorem dbMaxUtil_eq_zero_of_sidSet_empty [Fintype σ] {db : SeqDB σ ι R} {t : Pattern ι}
    (h : sidSet db t = ∅) : dbMaxUtil db t = 0 := by
  rw [dbMaxUtil_eq_sum_sidSet, h, Finset.sum_empty]

/-- Definition 12 (`main.tex:286-290`): `t` is a high utility sequential pattern (HUSP) iff
`u_max(t) ≥ minUtil`. -/
def IsHUSP [Fintype σ] (db : SeqDB σ ι R) (minUtil : R) (t : Pattern ι) : Prop :=
  minUtil ≤ dbMaxUtil db t

/-- Characterization of `IsHUSP`. -/
theorem isHUSP_iff [Fintype σ] {db : SeqDB σ ι R} {minUtil : R} {t : Pattern ι} :
    IsHUSP db minUtil t ↔ minUtil ≤ dbMaxUtil db t :=
  Iff.rfl

instance instDecidableIsHUSP [Fintype σ] (db : SeqDB σ ι R) (minUtil : R) (t : Pattern ι) :
    Decidable (IsHUSP db minUtil t) :=
  decidable_of_iff (minUtil ≤ dbMaxUtil db t) isHUSP_iff.symm

theorem support_pos_of_isHUSP [Fintype σ] {db : SeqDB σ ι R} {minUtil : R} {t : Pattern ι}
    (hmin : 0 < minUtil) (ht : IsHUSP db minUtil t) : 0 < support db t := by
  unfold support
  rw [Finset.card_pos, Finset.nonempty_iff_ne_empty]
  intro hemp
  have hzero : dbMaxUtil db t = 0 := dbMaxUtil_eq_zero_of_sidSet_empty hemp
  have hle : minUtil ≤ 0 := hzero ▸ ht
  exact not_lt_of_ge hle hmin

/-- Definition 14 (`main.tex:315-318`): `t` is a frequent high utility sequential pattern (FHUSP)
iff `t` is a HUSP and `supp(t) ≥ minSup`. -/
def IsFHUSP [Fintype σ] (db : SeqDB σ ι R) (minUtil : R) (minSup : ℕ) (t : Pattern ι) : Prop :=
  IsHUSP db minUtil t ∧ minSup ≤ support db t

/-- Characterization of `IsFHUSP`. -/
theorem isFHUSP_iff [Fintype σ] {db : SeqDB σ ι R} {minUtil : R} {minSup : ℕ} {t : Pattern ι} :
    IsFHUSP db minUtil minSup t ↔ IsHUSP db minUtil t ∧ minSup ≤ support db t :=
  Iff.rfl

instance instDecidableIsFHUSP [Fintype σ] (db : SeqDB σ ι R) (minUtil : R) (minSup : ℕ)
    (t : Pattern ι) : Decidable (IsFHUSP db minUtil minSup t) :=
  decidable_of_iff (IsHUSP db minUtil t ∧ minSup ≤ support db t) isFHUSP_iff.symm

/-- Definition 15 (`main.tex:320-326`): `t` is a closed frequent high utility sequential pattern
(CHUSP) iff `t` is a FHUSP and has no proper super-sequence `t'` that is also a FHUSP with the
same support. -/
def IsCHUSP [Fintype σ] (db : SeqDB σ ι R) (minUtil : R) (minSup : ℕ) (t : Pattern ι) : Prop :=
  IsFHUSP db minUtil minSup t ∧
    ∀ t' : Pattern ι, IsFHUSP db minUtil minSup t' → t < t' → support db t ≠ support db t'

/-- Characterization of `IsCHUSP`. -/
theorem isCHUSP_iff [Fintype σ] {db : SeqDB σ ι R} {minUtil : R} {minSup : ℕ} {t : Pattern ι} :
    IsCHUSP db minUtil minSup t ↔
      IsFHUSP db minUtil minSup t ∧
        ∀ t' : Pattern ι, IsFHUSP db minUtil minSup t' → t < t' → support db t ≠ support db t' :=
  Iff.rfl

theorem isCHUSP_iff_support_lt [Fintype σ] {db : SeqDB σ ι R} {minUtil : R} {minSup : ℕ}
    {t : Pattern ι} :
    IsCHUSP db minUtil minSup t ↔
      IsFHUSP db minUtil minSup t ∧
        ∀ t' : Pattern ι, IsFHUSP db minUtil minSup t' → t < t' →
          support db t' < support db t := by
  unfold IsCHUSP
  refine and_congr_right fun _ ↦ forall_congr' fun t' ↦ imp_congr_right fun _ ↦
    imp_congr_right fun hlt ↦ ?_
  have hle : support db t' ≤ support db t := support_antitone db hlt.le
  constructor
  · intro hne
    exact lt_of_le_of_ne hle (Ne.symm hne)
  · intro hlt'
    exact Ne.symm (ne_of_lt hlt')

section StrictOrdered

variable [IsStrictOrderedRing R]

theorem endingMaxUtil_nonneg {p : ι → R} (hp : ∀ i, 0 < p i) (t : Pattern ι)
    (s : QSeq ι R) (tid : Fin s.size) : 0 ≤ endingMaxUtil p t s tid :=
  maxOrZero_nonneg fun r hr ↦ by
    rcases Finset.mem_image.mp hr with ⟨occ, _, rfl⟩
    exact le_of_lt (occ.util_pos hp)

theorem seqMaxUtil_nonneg {p : ι → R} (hp : ∀ i, 0 < p i) (t : Pattern ι) (s : QSeq ι R) :
    0 ≤ seqMaxUtil p t s :=
  maxOrZero_nonneg fun r hr ↦ by
    rcases Finset.mem_image.mp hr with ⟨occ, _, rfl⟩
    exact le_of_lt (occ.util_pos hp)

theorem seqMaxUtil_le_qSeqUtil {p : ι → R} (hp : ∀ i, 0 < p i) (t : Pattern ι) (s : QSeq ι R) :
    seqMaxUtil p t s ≤ qSeqUtil p s :=
  seqMaxUtil_le (qSeqUtil_nonneg hp s) fun occ ↦ occ.util_le_qSeqUtil hp

/-- Equivalence with Definition 11's ending-item formula (`main.tex:279`):
`u_max(t, s) = max { u(t, i, s) : i ending q-item of t in s }`. -/
theorem seqMaxUtil_eq_max_endingMaxUtil {p : ι → R} (hp : ∀ i, 0 < p i)
    (t : Pattern ι) (s : QSeq ι R) :
    seqMaxUtil p t s =
      maxOrZero ((endingTids t s).image (fun tid ↦ endingMaxUtil p t s tid)) := by
  apply le_antisymm
  · refine seqMaxUtil_le (maxOrZero_nonneg fun r hr ↦ ?_) fun occ ↦ ?_
    · rcases Finset.mem_image.mp hr with ⟨tid, _, rfl⟩
      exact endingMaxUtil_nonneg hp t s tid
    · refine le_trans (util_le_endingMaxUtil p occ) (le_maxOrZero ?_)
      exact Finset.mem_image.mpr ⟨occ.endingTid, mem_endingTids.mpr ⟨occ, rfl⟩, rfl⟩
  · refine maxOrZero_le (seqMaxUtil_nonneg hp t s) fun r hr ↦ ?_
    rcases Finset.mem_image.mp hr with ⟨tid, htid, rfl⟩
    rcases endingMaxUtil_eq_exists htid with ⟨occ, _, heq⟩
    rw [heq]
    exact util_le_seqMaxUtil p occ

theorem dbMaxUtil_nonneg [Fintype σ] (db : SeqDB σ ι R) (t : Pattern ι) :
    0 ≤ dbMaxUtil db t :=
  Finset.sum_nonneg fun sid _ ↦ seqMaxUtil_nonneg db.profit_pos t (db.seq sid)

end StrictOrdered

end PatternUtilities

end Papers.arxiv_2302_11426
