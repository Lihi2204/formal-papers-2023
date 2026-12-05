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

public import Papers.arxiv_2307_07222.DualCotree

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Recursive Fundamental-Cycle Decomposition Tree $\mathcal{T}$ (Section 2)

This module constructs the balanced recursive decomposition tree $\mathcal{T}$ (`DecompTree`) of a
triangulated finite planar digraph $(G, \mathrm{Tri}, T)$ using Miller's balanced fundamental-cycle
separators (`exists_balanced_fundamentalCycle`), indexed by binary piece addresses
`PieceId := List Bool`.

## Main definitions

* `Papers.arxiv_2307_07222.PieceId`, `commonPrefix`, `weakAncestors`, `strictAncestors`,
  `sibling`: binary piece identifiers and tree-order operations.
* `Papers.arxiv_2307_07222.DecompTree`: balanced recursive triangle-partition tree splitting each
  internal piece of $|S| \ge 2$ faces into inside/outside children of size $\le (2|S| + 1)/3$.
* `Papers.arxiv_2307_07222.DecompTree.pieceFaces`, `pieceVerts`, `bdry`, `interior`, `sepVerts`:
  face set, vertex set $V(H)$, boundary $\partial H$, interior $H^\circ$, and separator $Q(H)$.
* `Papers.arxiv_2307_07222.contiguousRuns`: linear partition of Boolean-filtered sublists into
  maximal contiguous runs.

## Main results

* `Papers.arxiv_2307_07222.exists_decompTree`: every `PlanarTriangulation` with `|V| ≥ 5` and
  `DipathSpanningTree G` admits a `DecompTree` of depth $\le 2 \lfloor \log_2 |V| \rfloor + 4$.
* `Papers.arxiv_2307_07222.DecompTree.mem_pieceFaces_iff_ancestors`: exact characterization of
  piece faces via ancestor fundamental-cycle side predicates.
* `Papers.arxiv_2307_07222.length_contiguousRuns_le_of_false_intervals`: upper bound on maximal
  true-run count from the number of forbidden false intervals.

## References

* Mikkel Thorup, *"Compact oracles for reachability and approximate distances in planar digraphs"*,
  Journal of the ACM **51**(6) (2004), 993--1024, Section 2.
* Shiri Chechik, Shay Mozes, Oren Weimann,
  *"Õptimal Fault-Tolerant Reachability Labeling in Planar Graphs"*, arXiv:2307.07222 (2023).
-/

public section

namespace Papers.arxiv_2307_07222

open SimpleGraph TauCeti ChenYuPlanar

section PieceIds

/-- Binary tree address of a piece in the recursive decomposition tree $\mathcal{T}$:
`true` descends into `facesIn`, `false` descends into `facesOut`. -/
abbrev PieceId := List Bool

/-- Longest common prefix (lowest common ancestor) of two `PieceId`s. -/
@[expose] def commonPrefix : PieceId → PieceId → PieceId
  | a :: as, b :: bs => if a = b then a :: commonPrefix as bs else []
  | _, _ => []

lemma commonPrefix_nil_left (q : PieceId) : commonPrefix [] q = [] := rfl

lemma commonPrefix_nil_right (p : PieceId) : commonPrefix p [] = [] := by cases p <;> rfl

lemma commonPrefix_cons_cons (a b : Bool) (as bs : PieceId) :
    commonPrefix (a :: as) (b :: bs) = if a = b then a :: commonPrefix as bs else [] := rfl

lemma commonPrefix_isPrefix_left (p q : PieceId) : commonPrefix p q <+: p := by
  induction p generalizing q with
  | nil => simp [commonPrefix]
  | cons a as ih =>
    cases q with
    | nil => simp [commonPrefix]
    | cons b bs =>
      simp only [commonPrefix]
      split_ifs with h
      · exact List.cons_prefix_cons.mpr ⟨rfl, ih bs⟩
      · exact List.nil_prefix

lemma commonPrefix_isPrefix_right (p q : PieceId) : commonPrefix p q <+: q := by
  induction p generalizing q with
  | nil => simp [commonPrefix]
  | cons a as ih =>
    cases q with
    | nil => simp [commonPrefix]
    | cons b bs =>
      simp only [commonPrefix]
      split_ifs with h
      · subst h; exact List.cons_prefix_cons.mpr ⟨rfl, ih bs⟩
      · exact List.nil_prefix

lemma isPrefix_commonPrefix_iff {r p q : PieceId} :
    r <+: commonPrefix p q ↔ r <+: p ∧ r <+: q := by
  constructor
  · intro hr
    exact ⟨hr.trans (commonPrefix_isPrefix_left p q), hr.trans (commonPrefix_isPrefix_right p q)⟩
  · rintro ⟨hrp, hrq⟩
    induction r generalizing p q with
    | nil => exact List.nil_prefix
    | cons x xs ih =>
      cases p with
      | nil => simp at hrp
      | cons a as =>
        cases q with
        | nil => simp at hrq
        | cons b bs =>
          obtain ⟨rfl, h1⟩ := List.cons_prefix_cons.mp hrp
          obtain ⟨rfl, h2⟩ := List.cons_prefix_cons.mp hrq
          simp only [commonPrefix, ↓reduceIte]
          exact List.cons_prefix_cons.mpr ⟨rfl, ih h1 h2⟩

lemma commonPrefix_comm (p q : PieceId) : commonPrefix p q = commonPrefix q p := by
  induction p generalizing q with
  | nil => cases q <;> rfl
  | cons a as ih =>
    cases q with
    | nil => rfl
    | cons b bs =>
      simp only [commonPrefix]
      split_ifs with h1 h2 h3
      · rw [h1, ih bs]
      · exact (h2 h1.symm).elim
      · exact (h1 h3.symm).elim
      · rfl

lemma commonPrefix_self (p : PieceId) : commonPrefix p p = p := by
  induction p with
  | nil => rfl
  | cons a as ih => simp [commonPrefix, ih]

lemma commonPrefix_eq_left_of_isPrefix {p q : PieceId} (h : p <+: q) : commonPrefix p q = p := by
  have h1 : commonPrefix p q <+: p := commonPrefix_isPrefix_left p q
  have h2 : p <+: commonPrefix p q := isPrefix_commonPrefix_iff.mpr ⟨List.prefix_rfl, h⟩
  exact List.IsPrefix.eq_of_length h1 (le_antisymm h1.length_le h2.length_le)

lemma commonPrefix_length_le_left (p q : PieceId) : (commonPrefix p q).length ≤ p.length :=
  (commonPrefix_isPrefix_left p q).length_le

lemma commonPrefix_length_le_right (p q : PieceId) : (commonPrefix p q).length ≤ q.length :=
  (commonPrefix_isPrefix_right p q).length_le

lemma commonPrefix_append_opposite (p : PieceId) (b : Bool) :
    commonPrefix (p ++ [b]) (p ++ [!b]) = p := by
  induction p with
  | nil => cases b <;> rfl
  | cons x xs ih => simp [commonPrefix, ih]

/-- If `p` is a strict prefix of `q`, then `p ++ [b] <+: q` for a unique bit `b`. -/
lemma exists_child_prefix_of_strictPrefix {p q : PieceId} (h : p <+: q) (hne : p ≠ q) :
    ∃ b : Bool, p ++ [b] <+: q := by
  obtain ⟨t, rfl⟩ := h
  cases t with
  | nil => exact (hne (by simp)).elim
  | cons b bs => exact ⟨b, bs, by simp⟩

/-- If `p` and `q` are incomparable in prefix order, they branch to opposite children of
`commonPrefix p q`. -/
lemma exists_opposite_children_of_incomparable {p q : PieceId}
    (h1 : ¬ p <+: q) (h2 : ¬ q <+: p) :
    ∃ b : Bool,
      commonPrefix p q ++ [b] <+: p ∧ commonPrefix p q ++ [!b] <+: q := by
  set a := commonPrefix p q
  have ha_p : a <+: p := commonPrefix_isPrefix_left p q
  have ha_q : a <+: q := commonPrefix_isPrefix_right p q
  have hap : a ≠ p := fun heq ↦ h1 (heq ▸ ha_q)
  have haq : a ≠ q := fun heq ↦ h2 (heq ▸ ha_p)
  obtain ⟨b1, hb1⟩ := exists_child_prefix_of_strictPrefix ha_p hap
  obtain ⟨b2, hb2⟩ := exists_child_prefix_of_strictPrefix ha_q haq
  have hne : b1 ≠ b2 := by
    intro heq
    subst heq
    have hsub : a ++ [b1] <+: a := isPrefix_commonPrefix_iff.mpr ⟨hb1, hb2⟩
    have := hsub.length_le
    simp at this
  have hb2_eq : b2 = !b1 := by cases b1 <;> cases b2 <;> simp_all
  exact ⟨b1, hb1, hb2_eq ▸ hb2⟩

/-- All weak ancestors (prefixes) of `p`, ordered from root `[]` down to `p`. -/
def weakAncestors (p : PieceId) : List PieceId :=
  (List.range (p.length + 1)).map fun k ↦ p.take k

/-- All strict ancestors (proper prefixes) of `p`, ordered from root `[]` down to parent. -/
def strictAncestors (p : PieceId) : List PieceId :=
  (List.range p.length).map fun k ↦ p.take k

lemma length_weakAncestors (p : PieceId) : (weakAncestors p).length = p.length + 1 := by
  simp [weakAncestors]

lemma length_strictAncestors (p : PieceId) : (strictAncestors p).length = p.length := by
  simp [strictAncestors]

lemma strictAncestors_nodup (p : PieceId) : (strictAncestors p).Nodup := by
  rw [strictAncestors, List.nodup_map_iff_inj_on List.nodup_range]
  intro k₁ hk₁ k₂ hk₂ heq
  have h1 := congrArg List.length heq
  rw [List.length_take, List.length_take,
    Nat.min_eq_left (Nat.le_of_lt (List.mem_range.mp hk₁)),
    Nat.min_eq_left (Nat.le_of_lt (List.mem_range.mp hk₂))] at h1
  exact h1

lemma mem_weakAncestors_iff {p a : PieceId} : a ∈ weakAncestors p ↔ a <+: p := by
  simp only [weakAncestors, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, _, rfl⟩
    exact List.take_prefix k p
  · rintro ⟨t, rfl⟩
    refine ⟨a.length, by simp, ?_⟩
    rw [List.take_left]

lemma mem_strictAncestors_iff {p a : PieceId} : a ∈ strictAncestors p ↔ a <+: p ∧ a ≠ p := by
  simp only [strictAncestors, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨List.take_prefix k p, fun heq ↦ ?_⟩
    have := congrArg List.length heq
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)] at this
    omega
  · rintro ⟨⟨t, rfl⟩, hne⟩
    have ht : 0 < t.length := by
      cases t with
      | nil => exact (hne (by simp)).elim
      | cons _ _ => simp
    refine ⟨a.length, by simp; omega, ?_⟩
    rw [List.take_left]

/-- Sibling of a non-root `PieceId`: flips the last bit. -/
def sibling (p : PieceId) : Option PieceId :=
  match p.reverse with
  | [] => none
  | b :: rest => some (rest.reverse ++ [!b])

lemma sibling_append_singleton (p : PieceId) (b : Bool) :
    sibling (p ++ [b]) = some (p ++ [!b]) := by
  simp [sibling]

lemma sibling_nil : sibling [] = none := by rfl

end PieceIds

section ContiguousRuns

/-- Split a list `L` into its maximal nonempty contiguous runs of elements satisfying `pred`,
together with each run's starting offset in `L`. -/
def contiguousRunsAux {α : Type*} (pred : α → Bool) (off : ℕ) :
    List α → List (ℕ × List α)
  | [] => []
  | x :: xs =>
    if pred x then
      match contiguousRunsAux pred (off + 1) xs with
      | (o, r) :: rest =>
        if o = off + 1 then (off, x :: r) :: rest
        else (off, [x]) :: (o, r) :: rest
      | [] => [(off, [x])]
    else
      contiguousRunsAux pred (off + 1) xs

/-- Maximal nonempty contiguous runs of `L` where `pred` holds, with starting offsets. -/
def contiguousRuns {α : Type*} (pred : α → Bool) (L : List α) : List (ℕ × List α) :=
  contiguousRunsAux pred 0 L

lemma contiguousRuns_eq {α : Type*} (pred : α → Bool) (L : List α) :
    contiguousRuns pred L = contiguousRunsAux pred 0 L := by rfl

lemma contiguousRunsAux_spec {α : Type*} (pred : α → Bool) (L : List α) (off : ℕ) :
    (∀ entry ∈ contiguousRunsAux pred off L,
      entry.2 ≠ [] ∧ off ≤ entry.1 ∧
      entry.1 - off + entry.2.length ≤ L.length ∧
      (∀ i, ∀ hi : i < entry.2.length, ∀ hbound : entry.1 - off + i < L.length,
        L[entry.1 - off + i]'hbound = entry.2[i]'hi) ∧
      ∀ x ∈ entry.2, pred x = true) ∧
    (∀ j, ∀ hj : j < L.length, pred (L[j]'hj) = true →
      ∃ entry ∈ contiguousRunsAux pred off L,
        entry.1 ≤ off + j ∧ off + j < entry.1 + entry.2.length) ∧
    (List.Pairwise (fun a b : ℕ × List α ↦ a.1 + a.2.length < b.1)
      (contiguousRunsAux pred off L)) := by
  induction L generalizing off with
  | nil =>
    refine ⟨fun _ h ↦ by simp [contiguousRunsAux] at h, fun _ hj ↦ by simp at hj,
      by simp [contiguousRunsAux]⟩
  | cons x xs ih =>
    obtain ⟨h1, h2, h3⟩ := ih (off + 1)
    simp only [contiguousRunsAux]
    by_cases hpx : pred x = true
    · simp only [hpx, ↓reduceIte]
      cases hrec : contiguousRunsAux pred (off + 1) xs with
      | nil =>
        refine ⟨?_, ?_, List.pairwise_singleton _ _⟩
        · intro e he
          simp only [List.mem_singleton] at he
          subst he
          refine ⟨by simp, le_rfl, by simp, fun i hi _ ↦ ?_,
            fun y hy ↦ by simp only [List.mem_singleton] at hy; rwa [hy]⟩
          simp only [List.length_singleton] at hi
          have hi0 : i = 0 := by omega
          subst hi0; simp
        · intro j hj hpred
          cases j with
          | zero => exact ⟨(off, [x]), List.mem_singleton.mpr rfl, le_rfl, by simp⟩
          | succ j' =>
            obtain ⟨e, he, _⟩ := h2 j' (by simpa using hj) (by simpa using hpred)
            rw [hrec] at he; simp at he
      | cons head tail =>
        rcases head with ⟨o, r⟩
        have hhd_mem : (o, r) ∈ contiguousRunsAux pred (off + 1) xs := by rw [hrec]; simp
        have hhd := h1 (o, r) hhd_mem
        dsimp only at hhd
        have hpw_cons := hrec ▸ h3
        obtain ⟨hpw_hd, hpw_tl⟩ := List.pairwise_cons.mp hpw_cons
        dsimp only at hpw_hd
        by_cases ho : o = off + 1
        · subst ho
          simp only [↓reduceIte]
          refine ⟨?_, ?_, ?_⟩
          · intro e he
            rcases List.mem_cons.mp he with rfl | htl
            · refine ⟨by simp, le_rfl, by simp only [List.length_cons]; omega, fun i hi _ ↦ ?_,
                fun y hy ↦ ?_⟩
              · cases i with
                | zero => simp
                | succ i' =>
                  simp only [List.length_cons] at hi
                  have hget := hhd.2.2.2.1 i' (by omega) (by omega)
                  simpa [Nat.sub_self, Nat.zero_add] using hget
              · rcases List.mem_cons.mp hy with rfl | hyr
                · exact hpx
                · exact hhd.2.2.2.2 y hyr
            · have he' := h1 e (by rw [hrec]; exact List.mem_cons_of_mem _ htl)
              refine ⟨he'.1, by omega, by simp only [List.length_cons]; omega, fun i hi _ ↦ ?_,
                he'.2.2.2.2⟩
              have hget := he'.2.2.2.1 i hi (by omega)
              calc (x :: xs)[e.1 - off + i]'_
                  = (x :: xs)[(e.1 - (off + 1) + i) + 1]'(by simp; omega) := by congr 1; omega
                _ = xs[e.1 - (off + 1) + i]'(by omega) := rfl
                _ = e.2[i]'hi := hget
          · intro j hj hpred
            cases j with
            | zero => exact ⟨(off, x :: r), List.mem_cons_self .., le_rfl, by simp⟩
            | succ j' =>
              obtain ⟨e, he, hle, hlt⟩ := h2 j' (by simpa using hj) (by simpa using hpred)
              rw [hrec] at he
              rcases List.mem_cons.mp he with rfl | htl
              · dsimp only at hle hlt
                exact ⟨(off, x :: r), List.mem_cons_self .., by omega, by simp; omega⟩
              · exact ⟨e, List.mem_cons_of_mem _ htl, by omega, by omega⟩
          · refine List.pairwise_cons.mpr ⟨fun e he ↦ ?_, hpw_tl⟩
            have := hpw_hd e he
            simp only [List.length_cons]; omega
        · simp only [ho, ↓reduceIte]
          have ho_gt : off + 1 < o := by have := hhd.2.1; omega
          refine ⟨?_, ?_, ?_⟩
          · intro e he
            rcases List.mem_cons.mp he with rfl | htl
            · refine ⟨by simp, le_rfl, by simp, fun i hi _ ↦ ?_,
                fun y hy ↦ by simp only [List.mem_singleton] at hy; rwa [hy]⟩
              simp only [List.length_singleton] at hi
              have hi0 : i = 0 := by omega
              subst hi0; simp
            · have he' := h1 e (by rw [hrec]; exact htl)
              refine ⟨he'.1, by omega, by simp only [List.length_cons]; omega, fun i hi _ ↦ ?_,
                he'.2.2.2.2⟩
              have hget := he'.2.2.2.1 i hi (by omega)
              calc (x :: xs)[e.1 - off + i]'_
                  = (x :: xs)[(e.1 - (off + 1) + i) + 1]'(by simp; omega) := by congr 1; omega
                _ = xs[e.1 - (off + 1) + i]'(by omega) := rfl
                _ = e.2[i]'hi := hget
          · intro j hj hpred
            cases j with
            | zero => exact ⟨(off, [x]), List.mem_cons_self .., le_rfl, by simp⟩
            | succ j' =>
              obtain ⟨e, he, hle, hlt⟩ := h2 j' (by simpa using hj) (by simpa using hpred)
              rw [hrec] at he
              exact ⟨e, List.mem_cons_of_mem _ he, by omega, by omega⟩
          · refine List.pairwise_cons.mpr ⟨fun e he ↦ ?_, hpw_cons⟩
            rcases List.mem_cons.mp he with rfl | he_tl
            · simp; omega
            · have := hpw_hd e he_tl; simp; omega
    · have hpxf : pred x = false := Bool.eq_false_iff.mpr hpx
      simp only [hpxf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun e he ↦ ?_, fun j hj hpred ↦ ?_, h3⟩
      · have he' := h1 e he
        refine ⟨he'.1, by omega, by simp only [List.length_cons]; omega, fun i hi _ ↦ ?_,
          he'.2.2.2.2⟩
        have hget := he'.2.2.2.1 i hi (by omega)
        calc (x :: xs)[e.1 - off + i]'_
            = (x :: xs)[(e.1 - (off + 1) + i) + 1]'(by simp; omega) := by congr 1; omega
          _ = xs[e.1 - (off + 1) + i]'(by omega) := rfl
          _ = e.2[i]'hi := hget
      · cases j with
        | zero => simp [hpxf] at hpred
        | succ j' =>
          obtain ⟨e, he, hle, hlt⟩ := h2 j' (by simpa using hj) (by simpa using hpred)
          exact ⟨e, he, by omega, by omega⟩

/-- Between any two consecutive entries of `contiguousRuns pred L`, there is an index where
`pred` is `false`. -/
lemma contiguousRuns_gap_false {α : Type*} (pred : α → Bool) (L : List α) :
    ∀ k, ∀ hk : k + 1 < (contiguousRuns pred L).length,
      let a := (contiguousRuns pred L)[k]'(by omega)
      let b := (contiguousRuns pred L)[k + 1]'hk
      a.1 + a.2.length < b.1 ∧
      ∃ j, ∃ hj : j < L.length,
        a.1 + a.2.length ≤ j ∧ j < b.1 ∧ pred (L[j]'hj) = false := by
  have ⟨h1, h2, h3⟩ := contiguousRunsAux_spec pred L 0
  intro k hk
  set runs := contiguousRuns pred L
  have hruns : runs = contiguousRunsAux pred 0 L := rfl
  rw [← hruns] at h1 h2 h3
  have hlt : runs[k].1 + runs[k].2.length < runs[k + 1].1 :=
    (List.pairwise_iff_getElem.mp h3) k (k + 1) (by omega) hk (by omega)
  refine ⟨hlt, ?_⟩
  have hb := h1 (runs[k + 1]'hk) (List.getElem_mem hk)
  have hgap_lt : runs[k].1 + runs[k].2.length < L.length := by omega
  refine ⟨runs[k].1 + runs[k].2.length, hgap_lt, le_rfl, hlt, ?_⟩
  by_contra hne
  have htrue : pred (L[runs[k].1 + runs[k].2.length]'hgap_lt) = true := by
    cases hval : pred (L[runs[k].1 + runs[k].2.length]'hgap_lt) <;> simp_all
  obtain ⟨e, he, hle_e, hlt_e⟩ := h2 _ hgap_lt htrue
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem he
  by_cases hmk : m ≤ k
  · rcases eq_or_lt_of_le hmk with rfl | hlt_mk
    · omega
    · have := (List.pairwise_iff_getElem.mp h3) m k hm (by omega) hlt_mk
      omega
  · have hge : k + 1 ≤ m := by omega
    rcases eq_or_lt_of_le hge with rfl | hlt_km
    · omega
    · have := (List.pairwise_iff_getElem.mp h3) (k + 1) m hk hm hlt_km
      omega

/-- **Interval-cutting bound**: if every index `j < L.length` with `pred L[j] = false` belongs to
one of `badIntervals` (a list of closed intervals `[lo, hi]`), and every interval in `badIntervals`
contains ONLY `false` indices (so no run can straddle a bad interval), then
`(contiguousRuns pred L).length ≤ badIntervals.length + 1`. -/
lemma length_contiguousRuns_le_of_false_intervals {α : Type*} (pred : α → Bool) (L : List α)
    (badIntervals : List (ℕ × ℕ))
    (hcover : ∀ j, ∀ hj : j < L.length, pred (L[j]'hj) = false →
      ∃ I ∈ badIntervals, I.1 ≤ j ∧ j ≤ I.2)
    (hbad : ∀ I ∈ badIntervals, ∀ j, ∀ hj : j < L.length, I.1 ≤ j → j ≤ I.2 →
      pred (L[j]'hj) = false) :
    (contiguousRuns pred L).length ≤ badIntervals.length + 1 := by
  classical
  set runs := contiguousRuns pred L
  have ⟨h1, _, h3⟩ := contiguousRunsAux_spec pred L 0
  have hruns : runs = contiguousRunsAux pred 0 L := rfl
  rw [← hruns] at h1 h3
  by_cases h0 : runs.length ≤ 1
  · omega
  · -- Map each gap `k : Fin (runs.length - 1)` to an index in `Fin badIntervals.length`!
    have hgap_map : ∀ k : Fin (runs.length - 1),
        ∃ r : Fin badIntervals.length,
          let a := runs[k.val]'(by omega)
          let b := runs[k.val + 1]'(by omega)
          let I := badIntervals[r.val]'r.isLt
          a.1 + a.2.length ≤ I.2 ∧ I.1 < b.1 ∧
          ∃ j, ∃ hj : j < L.length, a.1 + a.2.length ≤ j ∧ j < b.1 ∧ I.1 ≤ j ∧ j ≤ I.2 := by
      intro k
      obtain ⟨_, j, hj, hle, hlt, hfalse⟩ :=
        contiguousRuns_gap_false pred L k.val (by change k.val + 1 < runs.length; omega)
      change (runs[k.val]'(by omega)).1 + (runs[k.val]'(by omega)).2.length ≤ j at hle
      change j < (runs[k.val + 1]'(by omega)).1 at hlt
      obtain ⟨I, hI_mem, hI1, hI2⟩ := hcover j hj hfalse
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hI_mem
      exact ⟨⟨r, hr⟩, le_trans hle hI2, lt_of_le_of_lt hI1 hlt, j, hj, hle, hlt, hI1, hI2⟩
    let f : Fin (runs.length - 1) → Fin badIntervals.length := fun k ↦ (hgap_map k).choose
    have hf_inj : Function.Injective f := by
      intro k₁ k₂ heq
      by_contra hne
      wlog hlt : k₁.val < k₂.val generalizing k₁ k₂
      · exact this heq.symm (Ne.symm hne) (by omega)
      have hs1 := (hgap_map k₁).choose_spec
      have hs2 := (hgap_map k₂).choose_spec
      have hI_eq : badIntervals[(f k₁).val]'(f k₁).isLt = badIntervals[(f k₂).val]'(f k₂).isLt := by
        congr 1; exact congrArg Fin.val heq
      obtain ⟨j₁, hj₁, h1a, h1b, h1I1, h1I2⟩ := hs1.2.2
      obtain ⟨j₂, hj₂, h2a, h2b, h2I1, h2I2⟩ := hs2.2.2
      -- The first element of `runs[k₁ + 1]` lies strictly between `j₁` and `j₂`!
      let mid := runs[k₁.val + 1]'(by omega)
      have hmid_spec := h1 mid (List.getElem_mem (by omega))
      have hmid_len : 0 < mid.2.length := List.length_pos_of_ne_nil hmid_spec.1
      have hmid_j : mid.1 < L.length := by omega
      have hmid_true : pred (L[mid.1]'hmid_j) = true := by
        have hget := hmid_spec.2.2.2.1 0 hmid_len (by omega)
        have hmem : mid.2[0]'hmid_len ∈ mid.2 := List.getElem_mem hmid_len
        have hpred := hmid_spec.2.2.2.2 _ hmem
        simpa [Nat.sub_zero, add_zero] using hget.symm ▸ hpred
      -- Yet `j₁ < mid.1` and `mid.1 < j₂`, so `mid.1 ∈ [I.1, I.2]`, forcing `pred = false`!
      have hk2_pos : 0 < (runs[k₂.val]'(by omega)).2.length :=
        List.length_pos_of_ne_nil (h1 (runs[k₂.val]'(by omega)) (List.getElem_mem (by omega))).1
      have hmid_le_k2 :
          mid.1 < (runs[k₂.val]'(by omega)).1 + (runs[k₂.val]'(by omega)).2.length := by
        by_cases heqk : k₁.val + 1 = k₂.val
        · have hmeq : mid = runs[k₂.val]'(by omega) := by simp [mid, heqk]
          rw [hmeq]; omega
        · have hpw := (List.pairwise_iff_getElem.mp h3) (k₁.val + 1) k₂.val (by omega) (by omega)
            (by omega)
          dsimp only [mid]
          omega
      have hI_in : (badIntervals[(f k₁).val]'(f k₁).isLt).1 ≤ mid.1 ∧
          mid.1 ≤ (badIntervals[(f k₁).val]'(f k₁).isLt).2 := by
        dsimp only [mid] at hmid_le_k2 ⊢
        change (badIntervals[(f k₁).val]'(f k₁).isLt).1 ≤ j₁ at h1I1
        change j₂ ≤ (badIntervals[(f k₂).val]'(f k₂).isLt).2 at h2I2
        rw [hI_eq] at h1I1 ⊢
        refine ⟨by omega, by omega⟩
      have hfalse := hbad _ (List.getElem_mem (f k₁).isLt) mid.1 hmid_j hI_in.1 hI_in.2
      rw [hmid_true] at hfalse; simp at hfalse
    have hcard := Fintype.card_le_of_injective f hf_inj
    simp only [Fintype.card_fin] at hcard
    omega

end ContiguousRuns

section DecompTreeDef

variable {V : Type*} {G : Digraph V}

/-- Balanced recursive fundamental-cycle decomposition tree $\mathcal{T}$ over a face subset
`S : Finset Tri.Face`. Every leaf has `S.card = 1`, and every internal node splits `S`
(`2 ≤ S.card`) via a fundamental cycle `C` into `SL = S ∩ facesIn C` and `SR = S ∩ facesOut C`,
each of cardinality `≤ (2 * S.card + 1) / 3`. -/
inductive DecompTree (Tri : PlanarTriangulation G.toSimpleGraphInclusive)
    (T : DipathSpanningTree G) : Finset Tri.Face → Type _
  | leaf (S : Finset Tri.Face) (hcard : S.card = 1) : DecompTree Tri T S
  | node (S SL SR : Finset Tri.Face) (hS2 : 2 ≤ S.card)
      (u v : V) (huv : Tri.M.Adj u v) (hnT : ¬ T.tree.Adj u v)
      (hSL_eq : ∀ f, f ∈ SL ↔ f ∈ S ∧ f ∈ facesIn Tri (fundamentalCycle Tri T huv hnT))
      (hSR_eq : ∀ f, f ∈ SR ↔ f ∈ S ∧ f ∈ facesOut Tri (fundamentalCycle Tri T huv hnT))
      (hSL_bal : SL.card ≤ (2 * S.card + 1) / 3)
      (hSR_bal : SR.card ≤ (2 * S.card + 1) / 3)
      (left : DecompTree Tri T SL)
      (right : DecompTree Tri T SR) : DecompTree Tri T S

/-- Depth of a `DecompTree` (`0` at leaves, `1 + max depth_L depth_R` at internal nodes). -/
def DecompTree.depth {Tri : PlanarTriangulation G.toSimpleGraphInclusive}
    {T : DipathSpanningTree G} : ∀ {S : Finset Tri.Face}, DecompTree Tri T S → ℕ
  | _, .leaf _ _ => 0
  | _, .node _ _ _ _ _ _ _ _ _ _ _ _ left right => 1 + max left.depth right.depth

lemma DecompTree.card_pos {Tri : PlanarTriangulation G.toSimpleGraphInclusive}
    {T : DipathSpanningTree G} {S : Finset Tri.Face} (t : DecompTree Tri T S) : 1 ≤ S.card := by
  cases t with
  | leaf _ hcard => omega
  | node _ _ _ hS2 _ _ _ _ _ _ _ _ _ _ => omega

private lemma DecompTree.depth_pow_bound {Tri : PlanarTriangulation G.toSimpleGraphInclusive}
    {T : DipathSpanningTree G} {S : Finset Tri.Face} (t : DecompTree Tri T S)
    (hd : 1 ≤ t.depth) :
    3 ^ (t.depth - 1) ≤ 2 ^ (t.depth - 1) * (S.card - 1) := by
  induction t with
  | leaf _ _ => simp [DecompTree.depth] at hd
  | node S SL SR hS2 _ _ _ _ _ _ hSL_bal hSR_bal left right ihL ihR =>
    simp only [DecompTree.depth, Nat.add_sub_cancel_left]
    have hstep : ∀ {S' : Finset Tri.Face} (t' : DecompTree Tri T S'),
        S'.card ≤ (2 * S.card + 1) / 3 →
        (1 ≤ t'.depth → 3 ^ (t'.depth - 1) ≤ 2 ^ (t'.depth - 1) * (S'.card - 1)) →
        3 ^ t'.depth ≤ 2 ^ t'.depth * (S.card - 1) := by
      intro S' t' hbal ih'
      by_cases hd0 : t'.depth = 0
      · rw [hd0]; simp; omega
      · have hd1 : 1 ≤ t'.depth := by omega
        have hih := ih' hd1
        have h32 : 3 * (S'.card - 1) ≤ 2 * (S.card - 1) := by omega
        have hpow : t'.depth = (t'.depth - 1) + 1 := by omega
        rw [hpow, pow_succ, pow_succ]
        calc 3 ^ (t'.depth - 1) * 3
            ≤ (2 ^ (t'.depth - 1) * (S'.card - 1)) * 3 := Nat.mul_le_mul_right 3 hih
          _ = 2 ^ (t'.depth - 1) * (3 * (S'.card - 1)) := by ring
          _ ≤ 2 ^ (t'.depth - 1) * (2 * (S.card - 1)) := Nat.mul_le_mul_left _ h32
          _ = 2 ^ (t'.depth - 1) * 2 * (S.card - 1) := by ring
    rcases le_total left.depth right.depth with hlr | hrl
    · rw [max_eq_right hlr]; exact hstep right hSR_bal ihR
    · rw [max_eq_left hrl]; exact hstep left hSL_bal ihL

/-- Every `DecompTree Tri T S` has depth at most `2 * Nat.log 2 S.card + 2`. -/
theorem DecompTree.depth_le_two_mul_log {Tri : PlanarTriangulation G.toSimpleGraphInclusive}
    {T : DipathSpanningTree G} {S : Finset Tri.Face} (t : DecompTree Tri T S) :
    t.depth ≤ 2 * Nat.log 2 S.card + 2 := by
  by_cases hd : t.depth ≤ 2
  · omega
  · have hd1 : 1 ≤ t.depth := by omega
    have hpow := t.depth_pow_bound hd1
    set m := (t.depth - 1) / 2
    have h2m_le : 2 * m ≤ t.depth - 1 := Nat.mul_div_le (t.depth - 1) 2
    -- Since `(3 / 2)^2 = 9 / 4 > 2`, `2^m * 2^(2m) = 8^m ≤ 9^m = 3^(2m)`!
    have h89 : 2 ^ m * 2 ^ (2 * m) ≤ 3 ^ (2 * m) := by
      have h1 : 2 ^ m * 2 ^ (2 * m) = 8 ^ m := by
        rw [← pow_add, show m + 2 * m = 3 * m by omega, pow_mul]; norm_num
      have h2 : 3 ^ (2 * m) = 9 ^ m := by rw [pow_mul]; norm_num
      rw [h1, h2]
      exact Nat.pow_le_pow_left (by decide) m
    have h2m_le_S : 2 ^ m ≤ S.card := by
      have hmul : 2 ^ m * 2 ^ (t.depth - 1) ≤ 3 ^ (t.depth - 1) := by
        have hdiff : t.depth - 1 = 2 * m + (t.depth - 1 - 2 * m) := by omega
        rw [hdiff, pow_add, pow_add]
        have h23 : 2 ^ (t.depth - 1 - 2 * m) ≤ 3 ^ (t.depth - 1 - 2 * m) :=
          Nat.pow_le_pow_left (by decide) _
        calc 2 ^ m * (2 ^ (2 * m) * 2 ^ (t.depth - 1 - 2 * m))
            = (2 ^ m * 2 ^ (2 * m)) * 2 ^ (t.depth - 1 - 2 * m) := by ring
          _ ≤ 3 ^ (2 * m) * 3 ^ (t.depth - 1 - 2 * m) := Nat.mul_le_mul h89 h23
      have hcomb : 2 ^ m * 2 ^ (t.depth - 1) ≤ 2 ^ (t.depth - 1) * S.card :=
        le_trans hmul (le_trans hpow (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
      rw [mul_comm (2 ^ (t.depth - 1)) S.card] at hcomb
      exact Nat.le_of_mul_le_mul_right hcomb (by positivity)
    have hm_le_log : m ≤ Nat.log 2 S.card :=
      (Nat.le_log_iff_pow_le (by decide) (by have := t.card_pos; omega)).mpr h2m_le_S
    omega

private lemma exists_decompTree_aux [Fintype V] (hcard5 : 5 ≤ Fintype.card V)
    (Tri : PlanarTriangulation G.toSimpleGraphInclusive) (T : DipathSpanningTree G) :
    ∀ n : ℕ, ∀ S : Finset Tri.Face, S.card = n → 1 ≤ n → Nonempty (DecompTree Tri T S) := by
  classical
  intro n
  refine Nat.strongRecOn n fun n ih S hn hpos ↦ ?_
  by_cases h1 : n = 1
  · exact ⟨.leaf S (by omega)⟩
  · have hS2 : 2 ≤ S.card := by omega
    obtain ⟨u, v, huv, hnT, hbal_in, hbal_out⟩ :=
      exists_balanced_fundamentalCycle hcard5 Tri T S hS2
    set C := fundamentalCycle Tri T huv hnT
    have hC := fundamentalCycle_isSimpleCycle Tri T huv hnT
    let SL := S.filter (· ∈ facesIn Tri C)
    let SR := S.filter (· ∈ facesOut Tri C)
    have hSL_eq : ∀ f, f ∈ SL ↔ f ∈ S ∧ f ∈ facesIn Tri C := fun f ↦ Finset.mem_filter
    have hSR_eq : ∀ f, f ∈ SR ↔ f ∈ S ∧ f ∈ facesOut Tri C := fun f ↦ Finset.mem_filter
    have hdisj : Disjoint SL SR := Finset.disjoint_left.mpr fun f hL hR ↦
      Set.disjoint_left.mp (disjoint_facesIn_facesOut Tri C) (hSL_eq f |>.mp hL).2
        (hSR_eq f |>.mp hR).2
    have hunion : SL ∪ SR = S := by
      ext f
      simp only [Finset.mem_union, hSL_eq, hSR_eq]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hf
        rcases mem_facesIn_or_facesOut Tri hC f with hin | hout
        · exact Or.inl ⟨hf, hin⟩
        · exact Or.inr ⟨hf, hout⟩
    have hsum : SL.card + SR.card = S.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hSL_bal' : SL.card ≤ (2 * S.card + 1) / 3 := by convert hbal_in
    have hSR_bal' : SR.card ≤ (2 * S.card + 1) / 3 := by convert hbal_out
    have hSL_lt : SL.card < n := by omega
    have hSR_lt : SR.card < n := by omega
    have hSL_pos : 1 ≤ SL.card := by omega
    have hSR_pos : 1 ≤ SR.card := by omega
    obtain ⟨tL⟩ := ih SL.card hSL_lt SL rfl hSL_pos
    obtain ⟨tR⟩ := ih SR.card hSR_lt SR rfl hSR_pos
    exact ⟨.node S SL SR hS2 u v huv hnT hSL_eq hSR_eq hSL_bal' hSR_bal' tL tR⟩

/-- Number of faces of a `PlanarTriangulation` is bounded by `2 * |V|` and is at least `2`. -/
lemma card_face_bounds [Fintype V] (hcard5 : 5 ≤ Fintype.card V)
    (Tri : PlanarTriangulation G.toSimpleGraphInclusive) :
    2 ≤ Fintype.card Tri.Face ∧ Fintype.card Tri.Face ≤ 2 * Fintype.card V := by
  classical
  have hE := Tri.euler_card_face
  -- Double-count incidences `(e, f)` where `e ∈ cycleEdgeSet (Tri.faceVerts f)`:
  -- each `e ∈ Tri.M.edgeSet` lies on 2 faces, and each face has ≤ 3 edges, so `2|E| ≤ 3|F|`!
  let edgeFin : Finset (Sym2 V) := Finset.univ.filter (· ∈ Tri.M.edgeSet)
  have hedge_card : edgeFin.card = Tri.M.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext e; simp [edgeFin]
  -- Every face has exact 3 edges (actually `≤ 3`, which gives `2|E| ≤ 3|F|`; and `3|F| ≤ ...`?
  -- Wait: for upper bound `|F| ≤ 2|V|`, we need `3|F| ≤ 2|E|`! Since `Tri.faceVerts f` has
  -- length 3 and is a simple cycle in `Tri.M`, it has EXACTLY 3 edges in `Tri.M.edgeSet`!)
  let inc : Finset (Sym2 V × Tri.Face) :=
    (edgeFin ×ˢ Finset.univ).filter fun p ↦ p.1 ∈ cycleEdgeSet (Tri.faceVerts p.2)
  have hby_edge : inc.card = 2 * edgeFin.card := by
    have hpart : inc.card = ∑ e ∈ edgeFin,
        (Finset.univ.filter fun f : Tri.Face ↦ e ∈ cycleEdgeSet (Tri.faceVerts f)).card := by
      have hbi : inc = edgeFin.biUnion fun e ↦
          (Finset.univ.filter fun f : Tri.Face ↦ e ∈ cycleEdgeSet (Tri.faceVerts f)).map
            ⟨fun f ↦ (e, f), fun _ _ h ↦ congrArg Prod.snd h⟩ := by
        ext ⟨e, f⟩
        simp only [inc, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
          Finset.mem_biUnion, Finset.mem_map, true_and]
        exact ⟨fun ⟨he, hm⟩ ↦ ⟨e, he, f, hm, rfl⟩,
          fun ⟨_, he, _, hm, h⟩ ↦ by cases h; exact ⟨he, hm⟩⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun e _ ↦ Finset.card_map _
      · intro e₁ _ e₂ _ hne
        exact Finset.disjoint_left.mpr fun p h1 h2 ↦ by
          simp only [Finset.mem_map] at h1 h2
          rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, heq⟩
          exact hne (congrArg Prod.fst heq).symm
    have hsum2 : ∑ e ∈ edgeFin,
        (Finset.univ.filter fun f : Tri.Face ↦ e ∈ cycleEdgeSet (Tri.faceVerts f)).card =
        ∑ _e ∈ edgeFin, 2 := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have heM : e ∈ Tri.M.edgeSet := (Finset.mem_filter.mp he).2
      induction e using Sym2.ind with
      | _ u v =>
        have huv : Tri.M.Adj u v := heM
        obtain ⟨f₁, f₂, hne, hiff⟩ := Tri.edge_incident_two_faces huv
        have hset : (Finset.univ.filter fun f : Tri.Face ↦
            s(u, v) ∈ cycleEdgeSet (Tri.faceVerts f)) = {f₁, f₂} := by
          ext f
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, ← Tri.edgeOnFace_iff_mem_cycleEdgeSet]
          exact hiff f
        rw [hset, Finset.card_pair hne]
    rw [hpart, hsum2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hby_face : 3 * Fintype.card Tri.Face ≤ inc.card := by
    have hpart : inc.card = ∑ f : Tri.Face,
        (edgeFin.filter fun e ↦ e ∈ cycleEdgeSet (Tri.faceVerts f)).card := by
      have : inc = Finset.univ.biUnion fun f : Tri.Face ↦
          (edgeFin.filter fun e ↦ e ∈ cycleEdgeSet (Tri.faceVerts f)).map
            ⟨fun e ↦ (e, f), fun _ _ h ↦ congrArg Prod.fst h⟩ := by
        ext ⟨e, f⟩
        simp only [inc, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
          Finset.mem_biUnion, Finset.mem_map, true_and]
        exact ⟨fun ⟨he, hm⟩ ↦ ⟨f, e, ⟨he, hm⟩, rfl⟩,
          fun ⟨_, _, ⟨he, hm⟩, h⟩ ↦ by cases h; exact ⟨he, hm⟩⟩
      rw [this, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun f _ ↦ Finset.card_map _
      · intro f₁ _ f₂ _ hne
        exact Finset.disjoint_left.mpr fun p h1 h2 ↦ by
          simp only [Finset.mem_map] at h1 h2
          rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, heq⟩
          exact hne (congrArg Prod.snd heq).symm
    rw [hpart]
    have hge3 : ∀ f : Tri.Face,
        3 ≤ (edgeFin.filter fun e ↦ e ∈ cycleEdgeSet (Tri.faceVerts f)).card := by
      intro f
      set L := Tri.faceVerts f
      have hC := isSimpleCycle_of_isCycleList (Tri.faceVerts_isCycleList f)
      have hlen : L.length = 3 := Tri.faceVerts_length f
      let g : Fin 3 → Sym2 V := fun i ↦
        s(L[i.val]'(by omega), L[(i.val + 1) % 3]'(by omega))
      have hg_inj : Function.Injective g := by
        intro i j heq
        have hnd := hC.1
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
        · have := (List.Nodup.getElem_inj_iff hnd).mp h1
          exact Fin.ext this
        · have h1' := (List.Nodup.getElem_inj_iff hnd).mp h1
          have h2' := (List.Nodup.getElem_inj_iff hnd).mp h2
          omega
      have hg_mem : ∀ i : Fin 3, g i ∈ edgeFin.filter (· ∈ cycleEdgeSet L) := by
        intro i
        have hiL : i.val < L.length := by omega
        have hadj : Tri.M.Adj (L[i.val]'hiL) (L[(i.val + 1) % 3]'(by omega)) := by
          dsimp only [L] at hiL ⊢
          simpa [Tri.faceVerts_length f] using hC.2.2 i.val hiL
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩,
          i.val, hiL, ?_⟩
        simp [g, hlen]
      have hsub : Finset.univ.image g ⊆ edgeFin.filter (· ∈ cycleEdgeSet L) := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
        exact hg_mem i
      calc 3 = (Finset.univ : Finset (Fin 3)).card := by simp
        _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hg_inj).symm
        _ ≤ (edgeFin.filter (· ∈ cycleEdgeSet L)).card := Finset.card_le_card hsub
    calc 3 * Fintype.card Tri.Face = ∑ _f : Tri.Face, 3 := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ ≤ ∑ f : Tri.Face, (edgeFin.filter fun e ↦ e ∈ cycleEdgeSet (Tri.faceVerts f)).card :=
          Finset.sum_le_sum fun f _ ↦ hge3 f
  -- Also at least 2 faces since `Tri.M` has an edge (`deg ≥ 3`)
  have hF2 : 2 ≤ Fintype.card Tri.Face := by
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨w, hvw⟩ := exists_adj_of_isVertexConnected_three Tri.isVertexConnected_three
      (Classical.arbitrary V)
    obtain ⟨f₁, f₂, hne, _⟩ := Tri.edge_incident_two_faces hvw
    have h2 : ({f₁, f₂} : Finset Tri.Face).card ≤ Fintype.card Tri.Face := Finset.card_le_univ _
    rw [Finset.card_pair hne] at h2
    exact h2
  rw [hedge_card] at hby_edge
  omega

/-- **Existence of Balanced Recursive Decomposition Tree**: every `PlanarTriangulation` on
`5 ≤ |V|` vertices with a `DipathSpanningTree G` admits a `DecompTree` on `Finset.univ` of depth
`≤ 2 * Nat.log 2 (Fintype.card V) + 4`. -/
theorem exists_decompTree [Fintype V] (hcard5 : 5 ≤ Fintype.card V)
    (Tri : PlanarTriangulation G.toSimpleGraphInclusive) (T : DipathSpanningTree G) :
    ∃ DT : DecompTree Tri T Finset.univ, DT.depth ≤ 2 * Nat.log 2 (Fintype.card V) + 4 := by
  have ⟨hF2, hF_le⟩ := card_face_bounds hcard5 Tri
  obtain ⟨DT⟩ := exists_decompTree_aux hcard5 Tri T (Finset.univ : Finset Tri.Face).card
    Finset.univ rfl (by rw [Finset.card_univ]; omega)
  refine ⟨DT, ?_⟩
  have hlog : Nat.log 2 (Finset.univ : Finset Tri.Face).card ≤ Nat.log 2 (Fintype.card V) + 1 := by
    simp only [Finset.card_univ]
    calc Nat.log 2 (Fintype.card Tri.Face)
        ≤ Nat.log 2 (2 * Fintype.card V) := Nat.log_mono_right hF_le
      _ = Nat.log 2 (Fintype.card V) + 1 := by
          rw [mul_comm 2, Nat.log_mul_base (by decide) (by omega)]
  have := DT.depth_le_two_mul_log
  omega

end DecompTreeDef

section PieceNavigation

variable {V : Type*} {G : Digraph V}
variable {Tri : PlanarTriangulation G.toSimpleGraphInclusive} {T : DipathSpanningTree G}

/-- Look up the subtree at binary address `p : PieceId` inside `t`. -/
def DecompTree.lookup : ∀ {S : Finset Tri.Face}, DecompTree Tri T S → PieceId →
    Option (Σ S' : Finset Tri.Face, DecompTree Tri T S')
  | S, t, [] => some ⟨S, t⟩
  | _, .leaf _ _, _ :: _ => none
  | _, .node _ _ _ _ _ _ _ _ _ _ _ _ left _, true :: rest => left.lookup rest
  | _, .node _ _ _ _ _ _ _ _ _ _ _ _ _ right, false :: rest => right.lookup rest

/-- Finite set of all valid `PieceId`s in `t`. -/
def DecompTree.allPieces : ∀ {S : Finset Tri.Face}, DecompTree Tri T S → Finset PieceId
  | _, .leaf _ _ => {[]}
  | _, .node _ _ _ _ _ _ _ _ _ _ _ _ left right =>
      insert [] (left.allPieces.image (true :: ·) ∪ right.allPieces.image (false :: ·))

lemma DecompTree.mem_allPieces_iff_isSome {S : Finset Tri.Face} (t : DecompTree Tri T S)
    (p : PieceId) : p ∈ t.allPieces ↔ (t.lookup p).isSome := by
  induction t generalizing p with
  | leaf _ _ =>
    cases p <;> simp [DecompTree.allPieces, DecompTree.lookup]
  | node _ _ _ _ _ _ _ _ _ _ _ _ left right ihL ihR =>
    cases p with
    | nil => simp [DecompTree.allPieces, DecompTree.lookup]
    | cons b rest =>
      cases b <;> simp [DecompTree.allPieces, DecompTree.lookup, ihL, ihR]

lemma DecompTree.root_mem_allPieces {S : Finset Tri.Face} (t : DecompTree Tri T S) :
    [] ∈ t.allPieces := by
  rw [t.mem_allPieces_iff_isSome]; simp [DecompTree.lookup]

lemma DecompTree.length_le_depth {S : Finset Tri.Face} (t : DecompTree Tri T S) {p : PieceId}
    (hp : p ∈ t.allPieces) : p.length ≤ t.depth := by
  induction t generalizing p with
  | leaf _ _ =>
    simp only [DecompTree.allPieces, Finset.mem_singleton] at hp
    subst hp; simp [DecompTree.depth]
  | node _ _ _ _ _ _ _ _ _ _ _ _ left right ihL ihR =>
    cases p with
    | nil => simp
    | cons b rest =>
      simp only [DecompTree.allPieces, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hp
      rcases hp with h0 | ⟨r, hr, heq⟩ | ⟨r, hr, heq⟩
      · simp at h0
      · obtain ⟨rfl, rfl⟩ := List.cons.inj heq
        have := ihL hr
        simp only [List.length_cons, DecompTree.depth]; omega
      · obtain ⟨rfl, rfl⟩ := List.cons.inj heq
        have := ihR hr
        simp only [List.length_cons, DecompTree.depth]; omega

lemma DecompTree.prefix_mem_allPieces {S : Finset Tri.Face} (t : DecompTree Tri T S)
    {a p : PieceId} (hap : a <+: p) (hp : p ∈ t.allPieces) : a ∈ t.allPieces := by
  induction t generalizing a p with
  | leaf _ _ =>
    simp only [DecompTree.allPieces, Finset.mem_singleton] at hp ⊢
    subst hp; exact List.prefix_nil.mp hap
  | node _ _ _ _ _ _ _ _ _ _ _ _ left right ihL ihR =>
    cases a with
    | nil => exact DecompTree.root_mem_allPieces _
    | cons ba as =>
      cases p with
      | nil => simp at hap
      | cons bp ps =>
        obtain ⟨rfl, hpre⟩ := List.cons_prefix_cons.mp hap
        rw [DecompTree.mem_allPieces_iff_isSome] at hp ⊢
        cases ba
        · exact (right.mem_allPieces_iff_isSome as).mp
            (ihR hpre ((right.mem_allPieces_iff_isSome ps).mpr hp))
        · exact (left.mem_allPieces_iff_isSome as).mp
            (ihL hpre ((left.mem_allPieces_iff_isSome ps).mpr hp))

/-- Whether `p` is a leaf of `t` (returns `false` if `p` is not in `t` or is internal). -/
def DecompTree.isLeaf {S : Finset Tri.Face} (t : DecompTree Tri T S) (p : PieceId) : Bool :=
  match t.lookup p with
  | some ⟨_, .leaf _ _⟩ => true
  | _ => false

/-- Face set `F(H)` of piece `p` in `t` (`∅` if `p ∉ t.allPieces`). -/
def DecompTree.pieceFaces {S : Finset Tri.Face} (t : DecompTree Tri T S) (p : PieceId) :
    Finset Tri.Face :=
  match t.lookup p with
  | some ⟨S', _⟩ => S'
  | none => ∅

/-- Vertex set `V(H)` of piece `p`: union of triangle vertices of all faces in `pieceFaces p`. -/
noncomputable def DecompTree.pieceVerts {S : Finset Tri.Face} (t : DecompTree Tri T S)
    (p : PieceId) : Finset V := by
  classical
  exact (t.pieceFaces p).biUnion fun f ↦ (Tri.faceVerts f).toFinset

/-- Fundamental cycle `C(p)` of an internal piece `p` (`none` at leaves or invalid addresses). -/
noncomputable def DecompTree.nodeCycle {S : Finset Tri.Face} (t : DecompTree Tri T S)
    (p : PieceId) : Option (List V) :=
  match t.lookup p with
  | some ⟨_, .node _ _ _ _ _ _ huv hnT _ _ _ _ _ _⟩ => some (fundamentalCycle Tri T huv hnT)
  | _ => none

/-- Tree-path endpoints `(u, v)` of the non-tree edge defining `C(p)` at internal `p`. -/
def DecompTree.nodeEdge {S : Finset Tri.Face} (t : DecompTree Tri T S) (p : PieceId) :
    Option (V × V) :=
  match t.lookup p with
  | some ⟨_, .node _ _ _ _ u v _ _ _ _ _ _ _ _⟩ => some (u, v)
  | _ => none

lemma DecompTree.lookup_append {S : Finset Tri.Face} (t : DecompTree Tri T S) (p q : PieceId) :
    t.lookup (p ++ q) = match t.lookup p with
      | none => none
      | some ⟨_, t'⟩ => t'.lookup q := by
  induction t generalizing p with
  | leaf _ _ =>
    cases p <;> simp [DecompTree.lookup]
  | node _ _ _ _ _ _ _ _ _ _ _ _ left right ihL ihR =>
    cases p with
    | nil => simp [DecompTree.lookup]
    | cons b rest =>
      cases b <;> simp [DecompTree.lookup, ihL, ihR]

lemma DecompTree.child_mem_allPieces_of_not_isLeaf {S : Finset Tri.Face}
    (t : DecompTree Tri T S) {p : PieceId} (hp : p ∈ t.allPieces) (hnl : t.isLeaf p = false)
    (b : Bool) : p ++ [b] ∈ t.allPieces := by
  rw [t.mem_allPieces_iff_isSome, t.lookup_append]
  rw [t.mem_allPieces_iff_isSome] at hp
  cases hlp : t.lookup p with
  | none => simp [hlp] at hp
  | some pair =>
    rcases pair with ⟨S', t'⟩
    cases t' with
    | leaf _ _ => simp [DecompTree.isLeaf, hlp] at hnl
    | node _ _ _ _ _ _ _ _ _ _ _ _ left right =>
      cases b <;> simp [DecompTree.lookup]

lemma DecompTree.nodeCycle_isSome_iff {S : Finset Tri.Face} (t : DecompTree Tri T S)
    {p : PieceId} (hp : p ∈ t.allPieces) :
    (t.nodeCycle p).isSome ↔ t.isLeaf p = false := by
  rw [t.mem_allPieces_iff_isSome] at hp
  cases hlp : t.lookup p with
  | none => simp [hlp] at hp
  | some pair =>
    rcases pair with ⟨S', t'⟩
    cases t' <;> simp [DecompTree.nodeCycle, DecompTree.isLeaf, hlp]

lemma DecompTree.nodeCycle_spec [Finite V] {S : Finset Tri.Face} (t : DecompTree Tri T S)
    {p : PieceId} {C : List V} (hC : t.nodeCycle p = some C) :
    let _ := Classical.decEq V
    ∃ (u v : V) (huv : Tri.M.Adj u v) (hnT : ¬ T.tree.Adj u v),
      C = fundamentalCycle Tri T huv hnT ∧
      IsSimpleCycle Tri.M C ∧
      t.nodeEdge p = some (u, v) ∧
      (∀ f, f ∈ t.pieceFaces (p ++ [true]) ↔ f ∈ t.pieceFaces p ∧ f ∈ facesIn Tri C) ∧
      (∀ f, f ∈ t.pieceFaces (p ++ [false]) ↔ f ∈ t.pieceFaces p ∧ f ∈ facesOut Tri C) ∧
      t.pieceFaces p = t.pieceFaces (p ++ [true]) ∪ t.pieceFaces (p ++ [false]) ∧
      Disjoint (t.pieceFaces (p ++ [true])) (t.pieceFaces (p ++ [false])) := by
  classical
  cases hlp : t.lookup p with
  | none => simp [DecompTree.nodeCycle, hlp] at hC
  | some pair =>
    rcases pair with ⟨S', t'⟩
    cases t' with
    | leaf _ _ => simp [DecompTree.nodeCycle, hlp] at hC
    | node S' SL SR _ u v huv hnT hSL hSR _ _ left right =>
      simp only [DecompTree.nodeCycle, hlp, Option.some.injEq] at hC
      subst hC
      have hSC := fundamentalCycle_isSimpleCycle Tri T huv hnT
      have hft : t.pieceFaces (p ++ [true]) = SL := by
        simp [DecompTree.pieceFaces, t.lookup_append, hlp, DecompTree.lookup]
      have hff : t.pieceFaces (p ++ [false]) = SR := by
        simp [DecompTree.pieceFaces, t.lookup_append, hlp, DecompTree.lookup]
      have hfp : t.pieceFaces p = S' := by simp [DecompTree.pieceFaces, hlp]
      refine ⟨u, v, huv, hnT, rfl, hSC, by simp [DecompTree.nodeEdge, hlp],
        fun f ↦ by rw [hft, hfp]; exact hSL f,
        fun f ↦ by rw [hff, hfp]; exact hSR f, ?_, ?_⟩
      · ext f
        rw [Finset.mem_union, hft, hff, hfp, hSL, hSR]
        constructor
        · intro hf
          rcases mem_facesIn_or_facesOut Tri hSC f with hin | hout
          · exact Or.inl ⟨hf, hin⟩
          · exact Or.inr ⟨hf, hout⟩
        · rintro (⟨hf, _⟩ | ⟨hf, _⟩) <;> exact hf
      · rw [hft, hff]
        exact Finset.disjoint_left.mpr fun f hL hR ↦
          Set.disjoint_left.mp (disjoint_facesIn_facesOut Tri _) (hSL f |>.mp hL).2
            (hSR f |>.mp hR).2

lemma DecompTree.pieceFaces_subset_of_prefix [Finite V] {S : Finset Tri.Face}
    (t : DecompTree Tri T S)
    {a p : PieceId} (hap : a <+: p) (hp : p ∈ t.allPieces) :
    t.pieceFaces p ⊆ t.pieceFaces a := by
  obtain ⟨r, rfl⟩ := hap
  induction r using List.reverseRecOn with
  | nil => simp
  | append_singleton r b ih =>
    have har : a ++ r ∈ t.allPieces :=
      t.prefix_mem_allPieces ⟨[b], by simp [List.append_assoc]⟩ hp
    have hnl : t.isLeaf (a ++ r) = false := by
      cases hlp : t.lookup (a ++ r) with
      | none =>
        rw [t.mem_allPieces_iff_isSome] at har; simp [hlp] at har
      | some pair =>
        rcases pair with ⟨S', t'⟩
        cases t' with
        | leaf _ _ =>
          rw [t.mem_allPieces_iff_isSome, show a ++ (r ++ [b]) = (a ++ r) ++ [b] by simp,
            t.lookup_append, hlp] at hp
          simp [DecompTree.lookup] at hp
        | node _ _ _ _ _ _ _ _ _ _ _ _ _ _ => simp [DecompTree.isLeaf, hlp]
    obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp ((t.nodeCycle_isSome_iff har).mpr hnl)
    obtain ⟨_, _, _, _, _, _, _, hL, hR, _, _⟩ := t.nodeCycle_spec hC
    have hstep : t.pieceFaces (a ++ (r ++ [b])) ⊆ t.pieceFaces (a ++ r) := by
      rw [show a ++ (r ++ [b]) = (a ++ r) ++ [b] by simp]
      intro f hf
      cases b
      · exact (hR f).mp hf |>.1
      · exact (hL f).mp hf |>.1
    exact hstep.trans (ih har)

lemma DecompTree.pieceVerts_subset_of_prefix [Finite V] {S : Finset Tri.Face}
    (t : DecompTree Tri T S)
    {a p : PieceId} (hap : a <+: p) (hp : p ∈ t.allPieces) :
    t.pieceVerts p ⊆ t.pieceVerts a := by
  classical
  exact Finset.biUnion_subset_biUnion_of_subset_left _ (t.pieceFaces_subset_of_prefix hap hp)

lemma DecompTree.pieceVerts_eq_union_children [Finite V] {S : Finset Tri.Face}
    (t : DecompTree Tri T S)
    {p : PieceId} (hp : p ∈ t.allPieces) (hnl : t.isLeaf p = false) :
    let _ := Classical.decEq V
    t.pieceVerts p = t.pieceVerts (p ++ [true]) ∪ t.pieceVerts (p ++ [false]) := by
  classical
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp ((t.nodeCycle_isSome_iff hp).mpr hnl)
  obtain ⟨_, _, _, _, _, _, _, _, _, hunion, _⟩ := t.nodeCycle_spec hC
  ext v
  simp only [DecompTree.pieceVerts, hunion, Finset.mem_biUnion, Finset.mem_union, List.mem_toFinset]
  exact ⟨fun ⟨a, ha, hv⟩ ↦ ha.elim (fun h ↦ Or.inl ⟨a, h, hv⟩) (fun h ↦ Or.inr ⟨a, h, hv⟩),
    fun h ↦ h.elim (fun ⟨a, ha, hv⟩ ↦ ⟨a, Or.inl ha, hv⟩) (fun ⟨a, ha, hv⟩ ↦ ⟨a, Or.inr ha, hv⟩)⟩

lemma DecompTree.pieceVerts_root_eq_univ [Fintype V] (DT : DecompTree Tri T Finset.univ) :
    DT.pieceVerts [] = Finset.univ := by
  classical
  ext v
  simp only [DecompTree.pieceVerts, DecompTree.pieceFaces, DecompTree.lookup, Finset.mem_biUnion,
    Finset.mem_univ, true_and, List.mem_toFinset, iff_true]
  obtain ⟨w, hvw⟩ := exists_adj_of_isVertexConnected_three Tri.isVertexConnected_three v
  obtain ⟨f₁, _, _, hiff⟩ := Tri.edge_incident_two_faces hvw
  have hf1 : Tri.edgeOnFace f₁ v w := (hiff f₁).mpr (Or.inl rfl)
  exact ⟨f₁, (mem_of_mem_cycleEdgeSet ((Tri.edgeOnFace_iff_mem_cycleEdgeSet).mp hf1)).1⟩

/-- Exact characterization of `f ∈ DT.pieceFaces p` by the side of `f` relative to every strict
ancestor cycle of `p`. -/
lemma DecompTree.mem_pieceFaces_iff_ancestors [Finite V] (DT : DecompTree Tri T Finset.univ)
    {p : PieceId} (hp : p ∈ DT.allPieces) (f : Tri.Face) :
    f ∈ DT.pieceFaces p ↔
      ∀ k, ∀ hk : k < p.length,
        ∃ C, DT.nodeCycle (p.take k) = some C ∧
          (if p[k]'hk then f ∈ facesIn Tri C else f ∈ facesOut Tri C) := by
  induction p using List.reverseRecOn with
  | nil =>
    simp [DecompTree.pieceFaces, DecompTree.lookup]
  | append_singleton q b ih =>
    have hq : q ∈ DT.allPieces := DT.prefix_mem_allPieces ⟨[b], rfl⟩ hp
    have hnl : DT.isLeaf q = false := by
      cases hlp : DT.lookup q with
      | none => rw [DT.mem_allPieces_iff_isSome] at hq; simp [hlp] at hq
      | some pair =>
        rcases pair with ⟨S', t'⟩
        cases t' with
        | leaf _ _ =>
          rw [DT.mem_allPieces_iff_isSome, DT.lookup_append, hlp] at hp
          simp [DecompTree.lookup] at hp
        | node _ _ _ _ _ _ _ _ _ _ _ _ _ _ => simp [DecompTree.isLeaf, hlp]
    obtain ⟨Cq, hCq⟩ := Option.isSome_iff_exists.mp ((DT.nodeCycle_isSome_iff hq).mpr hnl)
    obtain ⟨_, _, _, _, _, _, _, hL, hR, _, _⟩ := DT.nodeCycle_spec hCq
    constructor
    · intro hf k hk
      simp only [List.length_append, List.length_singleton] at hk
      by_cases hkq : k < q.length
      · have hfq : f ∈ DT.pieceFaces q := DT.pieceFaces_subset_of_prefix ⟨[b], rfl⟩ hp hf
        obtain ⟨C, hC, hside⟩ := (ih hq).mp hfq k hkq
        refine ⟨C, ?_, ?_⟩
        · simpa [List.take_append_of_le_length (Nat.le_of_lt hkq)] using hC
        · simpa [List.getElem_append_left hkq] using hside
      · have hkeq : k = q.length := by omega
        subst hkeq
        refine ⟨Cq, by simpa using hCq, ?_⟩
        simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
        cases b
        · exact (hR f).mp hf |>.2
        · exact (hL f).mp hf |>.2
    · intro hall
      have hfq : f ∈ DT.pieceFaces q := (ih hq).mpr fun k hk ↦ by
        obtain ⟨C, hC, hside⟩ := hall k (by simp; omega)
        refine ⟨C, ?_, ?_⟩
        · simpa [List.take_append_of_le_length (Nat.le_of_lt hk)] using hC
        · simpa [List.getElem_append_left hk] using hside
      obtain ⟨C, hC, hside⟩ := hall q.length (by simp)
      simp only [List.take_left, List.getElem_append_right le_rfl, Nat.sub_self,
        List.getElem_singleton] at hC hside
      rw [hCq] at hC
      have hCeq : Cq = C := Option.some.inj hC
      subst hCeq
      cases b
      · exact (hR f).mpr ⟨hfq, hside⟩
      · exact (hL f).mpr ⟨hfq, hside⟩

/-- Boundary `∂H` of piece `p`: vertices of `V(H)` lying on some strict ancestor cycle `C(a)`. -/
noncomputable def DecompTree.bdry {S : Finset Tri.Face} (t : DecompTree Tri T S)
    (p : PieceId) : Finset V := by
  classical
  exact (t.pieceVerts p).filter fun v ↦
    ∃ a ∈ strictAncestors p, ∃ C, t.nodeCycle a = some C ∧ v ∈ C

/-- Interior `H^\circ = V(H) \ ∂H` of piece `p`. -/
noncomputable def DecompTree.interior {S : Finset Tri.Face} (t : DecompTree Tri T S)
    (p : PieceId) : Finset V := by
  classical
  exact t.pieceVerts p \ t.bdry p

/-- Separator vertex set `Q(H)` of piece `p`:
- at internal `p`: vertices of `C(p)` in `H^\circ`,
- at leaf `p`: all vertices of `H^\circ` (at most 3 vertices). -/
noncomputable def DecompTree.sepVerts {S : Finset Tri.Face} (t : DecompTree Tri T S)
    (p : PieceId) : Finset V :=
  let _ := Classical.decEq V
  match t.nodeCycle p with
  | some C => (t.interior p).filter (· ∈ C)
  | none => t.interior p

lemma DecompTree.bdry_root {S : Finset Tri.Face} (t : DecompTree Tri T S) :
    t.bdry [] = ∅ := by
  classical
  ext v; simp [DecompTree.bdry, strictAncestors]

lemma DecompTree.sepVerts_subset_interior {S : Finset Tri.Face} (t : DecompTree Tri T S)
    (p : PieceId) : t.sepVerts p ⊆ t.interior p := by
  classical
  unfold DecompTree.sepVerts
  split
  · exact Finset.filter_subset _ _
  · exact Finset.Subset.rfl

lemma DecompTree.interior_subset_pieceVerts {S : Finset Tri.Face} (t : DecompTree Tri T S)
    (p : PieceId) : t.interior p ⊆ t.pieceVerts p := by
  classical
  exact Finset.sdiff_subset

lemma DecompTree.mem_interior_iff {S : Finset Tri.Face} (t : DecompTree Tri T S)
    {p : PieceId} {v : V} :
    v ∈ t.interior p ↔
      v ∈ t.pieceVerts p ∧ ∀ a ∈ strictAncestors p, ∀ C, t.nodeCycle a = some C → v ∉ C := by
  classical
  simp only [DecompTree.interior, DecompTree.bdry, Finset.mem_sdiff, Finset.mem_filter, not_and,
    not_exists]
  constructor
  · rintro ⟨hv, hnot⟩
    exact ⟨hv, fun a ha C hC hvC ↦ hnot hv a ha C hC hvC⟩
  · rintro ⟨hv, hall⟩
    exact ⟨hv, fun _ a ha C hC hvC ↦ hall a ha C hC hvC⟩

lemma DecompTree.mem_pieceVerts_iff {S : Finset Tri.Face} (t : DecompTree Tri T S)
    {p : PieceId} {v : V} :
    v ∈ t.pieceVerts p ↔ ∃ f ∈ t.pieceFaces p, v ∈ Tri.faceVerts f := by
  classical
  simp only [DecompTree.pieceVerts, Finset.mem_biUnion, List.mem_toFinset]

lemma DecompTree.mem_bdry_iff {S : Finset Tri.Face} (t : DecompTree Tri T S)
    {p : PieceId} {v : V} :
    v ∈ t.bdry p ↔
      v ∈ t.pieceVerts p ∧ ∃ a ∈ strictAncestors p, ∃ C, t.nodeCycle a = some C ∧ v ∈ C := by
  classical
  simp only [DecompTree.bdry, Finset.mem_filter]

lemma DecompTree.mem_interior_iff_notMem_bdry {S : Finset Tri.Face} (t : DecompTree Tri T S)
    {p : PieceId} {v : V} :
    v ∈ t.interior p ↔ v ∈ t.pieceVerts p ∧ v ∉ t.bdry p := by
  classical
  simp only [DecompTree.interior, Finset.mem_sdiff]

lemma DecompTree.mem_sepVerts_iff_of_nodeCycle {S : Finset Tri.Face} (t : DecompTree Tri T S)
    {p : PieceId} {C : List V} (hC : t.nodeCycle p = some C) {v : V} :
    v ∈ t.sepVerts p ↔ v ∈ t.interior p ∧ v ∈ C := by
  classical
  simp only [DecompTree.sepVerts, hC, Finset.mem_filter]

lemma DecompTree.sepVerts_eq_interior_of_none {S : Finset Tri.Face} (t : DecompTree Tri T S)
    {p : PieceId} (hC : t.nodeCycle p = none) :
    t.sepVerts p = t.interior p := by
  classical
  simp [DecompTree.sepVerts, hC]

lemma DecompTree.mem_pieceVerts_root [Finite V] (DT : DecompTree Tri T Finset.univ) (v : V) :
    v ∈ DT.pieceVerts [] := by
  classical
  simp only [DecompTree.pieceVerts, DecompTree.pieceFaces, DecompTree.lookup, Finset.mem_biUnion,
    Finset.mem_univ, true_and, List.mem_toFinset]
  obtain ⟨w, hvw⟩ := exists_adj_of_isVertexConnected_three Tri.isVertexConnected_three v
  obtain ⟨f₁, _, _, hiff⟩ := Tri.edge_incident_two_faces hvw
  have hf1 : Tri.edgeOnFace f₁ v w := (hiff f₁).mpr (Or.inl rfl)
  exact ⟨f₁, (mem_of_mem_cycleEdgeSet ((Tri.edgeOnFace_iff_mem_cycleEdgeSet).mp hf1)).1⟩

lemma DecompTree.mem_interior_root [Finite V] (DT : DecompTree Tri T Finset.univ) (v : V) :
    v ∈ DT.interior [] := by
  rw [DT.mem_interior_iff_notMem_bdry, DT.bdry_root]
  exact ⟨DT.mem_pieceVerts_root v, Finset.notMem_empty v⟩

lemma DecompTree.isLeaf_eq_false_of_child_mem {S : Finset Tri.Face} (t : DecompTree Tri T S)
    {p : PieceId} {b : Bool} (hcb : p ++ [b] ∈ t.allPieces) :
    t.isLeaf p = false := by
  rw [t.mem_allPieces_iff_isSome, t.lookup_append] at hcb
  cases hlp : t.lookup p with
  | none => simp [hlp] at hcb
  | some pair =>
    rcases pair with ⟨S', t'⟩
    cases t' with
    | leaf _ _ => simp [hlp, DecompTree.lookup] at hcb
    | node _ _ _ _ _ _ _ _ _ _ _ _ _ _ => simp [DecompTree.isLeaf, hlp]

lemma DecompTree.nodeCycle_eq_none_of_isLeaf {S : Finset Tri.Face} (t : DecompTree Tri T S)
    {p : PieceId} (hp : p ∈ t.allPieces) (hleaf : t.isLeaf p = true) :
    t.nodeCycle p = none := by
  cases hnc : t.nodeCycle p with
  | none => rfl
  | some C =>
    have := (t.nodeCycle_isSome_iff hp).mp (by simp [hnc])
    rw [hleaf] at this; simp at this

lemma DecompTree.isLeaf_of_nodeCycle_eq_none {S : Finset Tri.Face} (t : DecompTree Tri T S)
    {p : PieceId} (hp : p ∈ t.allPieces) (hnc : t.nodeCycle p = none) :
    t.isLeaf p = true := by
  cases hl : t.isLeaf p with
  | true => rfl
  | false =>
    obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp ((t.nodeCycle_isSome_iff hp).mpr hl)
    rw [hnc] at hC; simp at hC

lemma DecompTree.card_pieceVerts_le_three_of_isLeaf {S : Finset Tri.Face}
    (t : DecompTree Tri T S) {p : PieceId} (hp : p ∈ t.allPieces)
    (hleaf : t.isLeaf p = true) : (t.pieceVerts p).card ≤ 3 := by
  classical
  cases hlp : t.lookup p with
  | none => rw [t.mem_allPieces_iff_isSome] at hp; simp [hlp] at hp
  | some pair =>
    rcases pair with ⟨S', t'⟩
    cases t' with
    | leaf S' hS1 =>
      obtain ⟨f, rfl⟩ := Finset.card_eq_one.mp hS1
      have hsub : t.pieceVerts p ⊆ (Tri.faceVerts f).toFinset := by
        simp [DecompTree.pieceVerts, DecompTree.pieceFaces, hlp]
      calc (t.pieceVerts p).card ≤ (Tri.faceVerts f).toFinset.card := Finset.card_le_card hsub
        _ ≤ (Tri.faceVerts f).length := List.toFinset_card_le _
        _ = 3 := Tri.faceVerts_length f
    | node _ _ _ _ _ _ _ _ _ _ _ _ _ _ => simp [DecompTree.isLeaf, hlp] at hleaf

lemma DecompTree.depth_leaf {S : Finset Tri.Face} (hS : S.card = 1) :
    (DecompTree.leaf (Tri := Tri) (T := T) S hS).depth = 0 := by rfl

lemma DecompTree.depth_node {S SL SR : Finset Tri.Face} (hS2 : 2 ≤ S.card)
    (u v : V) (huv : Tri.M.Adj u v) (hnT : ¬ T.tree.Adj u v)
    (hSL : ∀ f, f ∈ SL ↔ f ∈ S ∧ f ∈ facesIn Tri (fundamentalCycle Tri T huv hnT))
    (hSR : ∀ f, f ∈ SR ↔ f ∈ S ∧ f ∈ facesOut Tri (fundamentalCycle Tri T huv hnT))
    (hSLb : SL.card ≤ (2 * S.card + 1) / 3) (hSRb : SR.card ≤ (2 * S.card + 1) / 3)
    (L : DecompTree Tri T SL) (R : DecompTree Tri T SR) :
    (DecompTree.node S SL SR hS2 u v huv hnT hSL hSR hSLb hSRb L R).depth =
      1 + max L.depth R.depth := by rfl

lemma DecompTree.allPieces_leaf {S : Finset Tri.Face} (hS : S.card = 1) :
    (DecompTree.leaf (Tri := Tri) (T := T) S hS).allPieces = {[]} := by rfl

lemma DecompTree.allPieces_node {S SL SR : Finset Tri.Face} (hS2 : 2 ≤ S.card)
    (u v : V) (huv : Tri.M.Adj u v) (hnT : ¬ T.tree.Adj u v)
    (hSL : ∀ f, f ∈ SL ↔ f ∈ S ∧ f ∈ facesIn Tri (fundamentalCycle Tri T huv hnT))
    (hSR : ∀ f, f ∈ SR ↔ f ∈ S ∧ f ∈ facesOut Tri (fundamentalCycle Tri T huv hnT))
    (hSLb : SL.card ≤ (2 * S.card + 1) / 3) (hSRb : SR.card ≤ (2 * S.card + 1) / 3)
    (L : DecompTree Tri T SL) (R : DecompTree Tri T SR) :
    (DecompTree.node S SL SR hS2 u v huv hnT hSL hSR hSLb hSRb L R).allPieces =
      insert [] (L.allPieces.image (true :: ·) ∪ R.allPieces.image (false :: ·)) := by rfl

lemma DecompTree.lookup_nil {S : Finset Tri.Face} (t : DecompTree Tri T S) :
    t.lookup [] = some ⟨S, t⟩ := by cases t <;> rfl

lemma DecompTree.lookup_leaf_cons {S : Finset Tri.Face} (hS : S.card = 1) (b : Bool)
    (rest : PieceId) :
    (DecompTree.leaf (Tri := Tri) (T := T) S hS).lookup (b :: rest) = none := by rfl

lemma DecompTree.lookup_node_true {S SL SR : Finset Tri.Face} (hS2 : 2 ≤ S.card)
    (u v : V) (huv : Tri.M.Adj u v) (hnT : ¬ T.tree.Adj u v)
    (hSL : ∀ f, f ∈ SL ↔ f ∈ S ∧ f ∈ facesIn Tri (fundamentalCycle Tri T huv hnT))
    (hSR : ∀ f, f ∈ SR ↔ f ∈ S ∧ f ∈ facesOut Tri (fundamentalCycle Tri T huv hnT))
    (hSLb : SL.card ≤ (2 * S.card + 1) / 3) (hSRb : SR.card ≤ (2 * S.card + 1) / 3)
    (L : DecompTree Tri T SL) (R : DecompTree Tri T SR) (rest : PieceId) :
    (DecompTree.node S SL SR hS2 u v huv hnT hSL hSR hSLb hSRb L R).lookup (true :: rest) =
      L.lookup rest := by rfl

lemma DecompTree.lookup_node_false {S SL SR : Finset Tri.Face} (hS2 : 2 ≤ S.card)
    (u v : V) (huv : Tri.M.Adj u v) (hnT : ¬ T.tree.Adj u v)
    (hSL : ∀ f, f ∈ SL ↔ f ∈ S ∧ f ∈ facesIn Tri (fundamentalCycle Tri T huv hnT))
    (hSR : ∀ f, f ∈ SR ↔ f ∈ S ∧ f ∈ facesOut Tri (fundamentalCycle Tri T huv hnT))
    (hSLb : SL.card ≤ (2 * S.card + 1) / 3) (hSRb : SR.card ≤ (2 * S.card + 1) / 3)
    (L : DecompTree Tri T SL) (R : DecompTree Tri T SR) (rest : PieceId) :
    (DecompTree.node S SL SR hS2 u v huv hnT hSL hSR hSLb hSRb L R).lookup (false :: rest) =
      R.lookup rest := by rfl

lemma DecompTree.pieceFaces_eq_match {S : Finset Tri.Face} (t : DecompTree Tri T S)
    (p : PieceId) :
    t.pieceFaces p = match t.lookup p with | some ⟨S', _⟩ => S' | none => ∅ := by rfl

lemma DecompTree.nodeCycle_eq_match {S : Finset Tri.Face} (t : DecompTree Tri T S) (p : PieceId) :
    t.nodeCycle p = match t.lookup p with
      | some ⟨_, .node _ _ _ _ _ _ huv hnT _ _ _ _ _ _⟩ => some (fundamentalCycle Tri T huv hnT)
      | _ => none := by rfl

lemma DecompTree.sepVerts_eq_match {S : Finset Tri.Face} (t : DecompTree Tri T S) (p : PieceId) :
    let _ := Classical.decEq V
    t.sepVerts p = match t.nodeCycle p with
      | some C => (t.interior p).filter (· ∈ C)
      | none => t.interior p := by rfl

end PieceNavigation

end Papers.arxiv_2307_07222
