module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Lutz, James Walsh, "A theory
   satisfying a strong version of Tennenbaum's theorem", arXiv:2309.11598v1,
   https://arxiv.org/abs/2309.11598v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11598.SuccessorGuessing

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import TauCeti.Computability.RecursiveIn

/-!
# Neighborhood and Predicate-$A$ Guessing Algorithms

This module formalizes the second half of Section 4.4 (`main.tex` lines 783--827) of Patrick Lutz
and James Walsh, *"A theory satisfying a strong version of Tennenbaum's theorem"*
(`arXiv:2309.11598v1`), under standard Lean axioms:

1. **List and deduplication combinators**: `computableIn_listMap`, `computableIn_listFindOr`,
   `dedupEnc`, `find?_getD_eq_of_unique`, and `card_le_of_nodup_subset`.
2. **Stage-bounded bucket collection (`stageCandPairs`, `stageBuckets`)**: oracle-computable
   enumeration of bounded-distance candidate buckets for $a - \underline{N}, \ldots, a +
   \underline{N}$ using `exists_guessingAlg_succ_pred`, proved finite, monotone, eventually complete
   for `nhd M N a`, and stabilizing at a least total-cardinality stage `(i, m)`.
3. **Neighborhood guessing algorithm**: `exists_guessingAlg_nhd`,
   enumerating at most $C n^2$ guesses for $a - \underline{n}, \ldots, a + \underline{n}$ via
   stage stabilization and phase-2 exact extraction (`phase2Seq`).
4. **Guessing algorithm for $A$**: `exists_guessingAlg_modelPath` and
   `isGuessableIn_modelPath`, proving `Computability.IsGuessableIn` relative to
   `Computability.structureOracleSet L' M`.
-/

public section

namespace Papers.arxiv_2309_11598

open FirstOrder FirstOrder.Language
open PaperLib.FirstOrder.Language PaperLib.Computability
open scoped FirstOrder

universe u₁ v₁ u₂ v₂

/-! ### 1. List, Search, and Deduplication Combinators -/

section GuessingCombinators

private lemma computableIn_of_eq {G : Set (ℕ →. ℕ)} {α β : Type*}
    [Primcodable α] [Primcodable β] {f g : α → β}
    (hf : ComputableIn G f) (h : ∀ a, f a = g a) : ComputableIn G g :=
  hf.of_eq fun a ↦ congrArg Part.some (h a)

private lemma computableIn_listMap {G : Set (ℕ →. ℕ)} {α β γ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable γ] {f : α × β → γ}
    (hf : ComputableIn G f) {ls : α → List β} (hls : ComputableIn G ls) :
    ComputableIn G (fun a ↦ (ls a).map fun b ↦ f (a, b)) := by
  have hfm := computableIn_listFlatMap (Primrec.list_cons.computableIn.comp
    (hf.pair (ComputableIn.const ([] : List γ)))) hls
  refine hfm.of_eq fun a ↦ congrArg Part.some ?_
  have hid (l : List β) : l.flatMap (fun b ↦ [f (a, b)]) = l.map (fun b ↦ f (a, b)) := by
    induction l with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  exact hid (ls a)

private lemma computableIn_listFilter {G : Set (ℕ →. ℕ)} {α β : Type*}
    [Primcodable α] [Primcodable β] {p : α × β → Bool}
    (hp : ComputableIn G p) {ls : α → List β} (hls : ComputableIn G ls) :
    ComputableIn G (fun a ↦ (ls a).filter fun b ↦ p (a, b)) := by
  have hcond : ComputableIn G (fun q : α × β ↦
      cond (p q) [q.2] ([] : List β)) :=
    (Primrec.cond Primrec.fst (Primrec.list_cons.comp Primrec.snd (Primrec.const []))
      (Primrec.const [])).computableIn.comp (hp.pair ComputableIn.snd)
  have hfm := computableIn_listFlatMap hcond hls
  refine hfm.of_eq fun a ↦ congrArg Part.some ?_
  have hid (l : List β) :
      l.flatMap (fun b ↦ cond (p (a, b)) [b] []) = l.filter (fun b ↦ p (a, b)) := by
    induction l with
    | nil => rfl
    | cons b bs ih =>
      simp only [Bool.cond_eq_ite] at ih ⊢
      rw [List.flatMap_cons, List.filter_cons]
      cases p (a, b) <;> simp [ih]
  exact hid (ls a)

private lemma computableIn_listFindOr {G : Set (ℕ →. ℕ)} {α β : Type*}
    [Primcodable α] [Primcodable β] {p : α × β → Bool}
    (hp : ComputableIn G p) {ls : α → List β} (hls : ComputableIn G ls)
    {d : α → β} (hd : ComputableIn G d) :
    ComputableIn G (fun a ↦ ((ls a).find? (fun b ↦ p (a, b))).getD (d a)) := by
  have hfil := computableIn_listFilter hp hls
  have hres := (Primrec.option_getD.comp (Primrec.list_head?.comp Primrec.fst)
    Primrec.snd).computableIn.comp (hfil.pair hd)
  refine hres.of_eq fun a ↦ congrArg Part.some ?_
  have hid (l : List β) :
      (l.filter (fun b ↦ p (a, b))).head?.getD (d a) =
        (l.find? (fun b ↦ p (a, b))).getD (d a) := by
    induction l with
    | nil => simp
    | cons b bs =>
      rw [List.filter_cons, List.find?_cons]
      by_cases hpab : p (a, b) = true <;> simp [hpab]
  exact hid (ls a)

private lemma computableIn_listGetD {G : Set (ℕ →. ℕ)} {α β : Type*}
    [Primcodable α] [Primcodable β] (d : β)
    {ls : α → List β} (hls : ComputableIn G ls)
    {idx : α → ℕ} (hidx : ComputableIn G idx) :
    ComputableIn G (fun a ↦ (ls a).getD (idx a) d) :=
  (Primrec.list_getD d).computableIn.comp (hls.pair hidx)

private lemma computableIn_ite {G : Set (ℕ →. ℕ)} {α β : Type*}
    [Primcodable α] [Primcodable β] {c : α → Bool} (hc : ComputableIn G c)
    {f g : α → β} (hf : ComputableIn G f) (hg : ComputableIn G g) :
    ComputableIn G (fun a ↦ if c a then f a else g a) :=
  ((Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.snd)).computableIn.comp
    (hc.pair (hf.pair hg))).of_eq fun a ↦ congrArg Part.some (by simp [Bool.cond_eq_ite])

private lemma find?_getD_eq_of_unique {α : Type*} {p : α → Bool} {l : List α} {target d : α}
    (hmem : target ∈ l) (htrue : p target = true)
    (huniq : ∀ b ∈ l, p b = true → b = target) :
    (l.find? p).getD d = target := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    dsimp only [List.find?_cons]
    cases hx : p x
    · have hne : x ≠ target := fun h ↦ by subst h; simp [htrue] at hx
      have hxs : target ∈ xs := (List.mem_cons.mp hmem).resolve_left hne.symm
      exact ih hxs fun b hb hp ↦ huniq b (List.mem_cons_of_mem x hb) hp
    · exact huniq x List.mem_cons_self hx

private def insertUniqueEnc {M : Type*} [Encodable M] (x : M) (l : List M) : List M :=
  if l.any (fun y ↦ Encodable.encode x == Encodable.encode y) then l else x :: l

private lemma mem_insertUniqueEnc_iff {M : Type*} [Encodable M] {x y : M} {l : List M} :
    y ∈ insertUniqueEnc x l ↔ y = x ∨ y ∈ l := by
  dsimp only [insertUniqueEnc]
  split_ifs with h
  · rw [List.any_eq_true] at h
    obtain ⟨z, hz, heq⟩ := h
    have hxz : x = z := Encodable.encode_injective (beq_iff_eq.mp heq)
    subst hxz; exact ⟨fun hy ↦ Or.inr hy, fun h' ↦ h'.elim (fun h1 ↦ h1 ▸ hz) id⟩
  · exact List.mem_cons

private lemma nodup_insertUniqueEnc {M : Type*} [Encodable M] {x : M} {l : List M}
    (hl : l.Nodup) : (insertUniqueEnc x l).Nodup := by
  dsimp only [insertUniqueEnc]
  split_ifs with h
  · exact hl
  · refine List.nodup_cons.mpr ⟨fun hx ↦ h ?_, hl⟩
    rw [List.any_eq_true]; exact ⟨x, hx, by simp⟩

private def dedupEnc {M : Type*} [Encodable M] (l : List M) : List M :=
  l.foldr insertUniqueEnc []

private lemma mem_dedupEnc_iff {M : Type*} [Encodable M] {x : M} {l : List M} :
    x ∈ dedupEnc l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupEnc]
  | cons a t ih =>
    change x ∈ insertUniqueEnc a (dedupEnc t) ↔ _
    rw [mem_insertUniqueEnc_iff, ih, List.mem_cons]

private lemma nodup_dedupEnc {M : Type*} [Encodable M] (l : List M) : (dedupEnc l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih => exact nodup_insertUniqueEnc ih

private lemma primrec_dedupEnc {M : Type*} [Primcodable M] :
    Primrec (dedupEnc : List M → List M) := by
  have hidx : Primrec₂ (fun (x : M) (l : List M) ↦
      l.findIdx (fun y ↦ Encodable.encode x == Encodable.encode y)) :=
    (Primrec.list_findIdx Primrec.snd
      (Primrec.beq.comp (Primrec.encode.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.encode.comp Primrec.snd)).to₂).to₂
  have hcond : PrimrecRel (fun (x : M) (l : List M) ↦
      l.findIdx (fun y ↦ Encodable.encode x == Encodable.encode y) < l.length) :=
    Primrec.nat_lt.comp hidx (Primrec.list_length.comp Primrec.snd)
  have hins : Primrec₂ (insertUniqueEnc : M → List M → List M) := by
    refine (Primrec.ite hcond Primrec.snd (Primrec.list_cons.comp Primrec.fst Primrec.snd)).of_eq
      ?_
    rintro ⟨x, l⟩
    dsimp only [insertUniqueEnc]
    have hlt : (l.findIdx (fun y ↦ Encodable.encode x == Encodable.encode y) < l.length) ↔
        l.any (fun y ↦ Encodable.encode x == Encodable.encode y) = true := by
      rw [List.findIdx_lt_length, List.any_eq_true]
    by_cases h : l.any (fun y ↦ Encodable.encode x == Encodable.encode y) = true
    · simp [h, hlt.mpr h]
    · simp [h, mt hlt.mp h]
  exact Primrec.list_foldr Primrec.id (Primrec.const [])
    (hins.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

private lemma card_le_of_nodup_subset {M : Type*} {l : List M} (hnodup : l.Nodup)
    {S : Finset M} (hsub : ∀ x ∈ l, x ∈ S) : l.length ≤ S.card := by
  classical
  have hcard : l.toFinset.card = l.length := List.toFinset_card_of_nodup hnodup
  rw [← hcard]
  exact Finset.card_le_card fun x hx ↦ hsub x (List.mem_toFinset.mp hx)

private lemma nodup_subset_length_le {M : Type*} {l₁ l₂ : List M} (hnd : l₁.Nodup)
    (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  classical
  rw [← List.toFinset_card_of_nodup hnd]
  exact (Finset.card_le_card fun x hx ↦ List.mem_toFinset.mpr
    (hsub x (List.mem_toFinset.mp hx))).trans (List.toFinset_card_le l₂)

end GuessingCombinators

/-! ### 2. Stage-Bounded Bucket Enumeration and Stabilization -/

section StageBuckets

private def stageCandPairs {M : Type*} [Primcodable M] (s : ℕ) : List (M × ℕ) :=
  (List.range (s + 1)).flatMap fun cCode ↦
    ((Encodable.decode₂ M cCode).toList).flatMap fun c ↦
      (List.range (s + 1)).map fun w ↦ (c, w)

private lemma mem_stageCandPairs_iff {M : Type*} [Primcodable M] {s : ℕ} {c : M} {w : ℕ} :
    (c, w) ∈ (stageCandPairs s : List (M × ℕ)) ↔ Encodable.encode c ≤ s ∧ w ≤ s := by
  dsimp only [stageCandPairs]
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨cCode, hcRange, hmem⟩
    rw [List.mem_flatMap] at hmem
    obtain ⟨c', hc', hmemW⟩ := hmem
    have hc'' : Encodable.encode c' = cCode :=
      Encodable.mem_decode₂.mp (Option.mem_def.mpr (Option.mem_toList.mp hc'))
    rw [List.mem_map] at hmemW
    obtain ⟨w', hwRange, hpair⟩ := hmemW
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    rw [hc'']
    exact ⟨Nat.lt_succ_iff.mp (List.mem_range.mp hcRange),
      Nat.lt_succ_iff.mp (List.mem_range.mp hwRange)⟩
  · rintro ⟨hc, hw⟩
    refine ⟨Encodable.encode c, List.mem_range.mpr (Nat.lt_succ_of_le hc), ?_⟩
    rw [List.mem_flatMap]
    refine ⟨c, Option.mem_toList.mpr (Encodable.mem_decode₂.mpr rfl), ?_⟩
    exact List.mem_map.mpr ⟨w, List.mem_range.mpr (Nat.lt_succ_of_le hw), rfl⟩

private lemma primrec_stageCandPairs {M : Type*} [Primcodable M] :
    Primrec (stageCandPairs : ℕ → List (M × ℕ)) := by
  have hinner : Primrec₂ (fun (s : ℕ) (c : M) ↦ (List.range (s + 1)).map fun w ↦ (c, w)) :=
    (Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp Primrec.fst))
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd).to₂).to₂
  have hmid : Primrec₂ (fun (s cCode : ℕ) ↦
      ((Encodable.decode₂ M cCode).toList).flatMap fun c ↦
        (List.range (s + 1)).map fun w ↦ (c, w)) :=
    (Primrec.list_flatMap (Primrec.optionToList.comp (Primrec.decode₂.comp Primrec.snd))
      (hinner.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).to₂
  exact Primrec.list_flatMap (Primrec.list_range.comp Primrec.succ) hmid

private def stageSuccBucket {M : Type*} (N : ℕ) (checkSucc : M × M × ℕ → Bool)
    (pairs : List (M × ℕ)) (prev : List (List M)) (j : ℕ) : List M :=
  if N < j then
    (prev.getD (j - 1) []).flatMap fun b ↦
      pairs.flatMap fun p ↦ if checkSucc (b, p.1, p.2) then [p.1] else []
  else []

private def stagePredBucket {M : Type*} (N : ℕ) (checkPred : M × M × ℕ → Bool)
    (pairs : List (M × ℕ)) (prev : List (List M)) (j : ℕ) : List M :=
  if j < N then
    (prev.getD (j + 1) []).flatMap fun b ↦
      pairs.flatMap fun p ↦ if checkPred (b, p.1, p.2) then [p.1] else []
  else []

private def stageCell {M : Type*} [Primcodable M] (N : ℕ)
    (checkSucc checkPred : M × M × ℕ → Bool) (s : ℕ) (prev : List (List M)) (j : ℕ) : List M :=
  let pairs := stageCandPairs (M := M) s
  dedupEnc (prev.getD j [] ++ stageSuccBucket N checkSucc pairs prev j ++
    stagePredBucket N checkPred pairs prev j)

private def stageBucketsStep {M : Type*} [Primcodable M] (N : ℕ)
    (checkSucc checkPred : M × M × ℕ → Bool) (s : ℕ) (prev : List (List M)) : List (List M) :=
  (List.range (2 * N + 1)).map (stageCell N checkSucc checkPred s prev)

private def stageBuckets {M : Type*} [Primcodable M]
    (r₁ r₂ : ℕ) (checkSucc checkPred : M × M × ℕ → Bool)
    (a : M) (n : ℕ) : ℕ → List (List M)
  | 0 => (List.range (2 * (r₁ * n + r₂) + 1)).map fun j ↦
      if j = r₁ * n + r₂ then [a] else []
  | s + 1 => stageBucketsStep (r₁ * n + r₂) checkSucc checkPred s
      (stageBuckets r₁ r₂ checkSucc checkPred a n s)

private lemma stageBuckets_length {M : Type*} [Primcodable M]
    (r₁ r₂ : ℕ) (checkSucc checkPred : M × M × ℕ → Bool) (a : M) (n s : ℕ) :
    (stageBuckets r₁ r₂ checkSucc checkPred a n s).length = 2 * (r₁ * n + r₂) + 1 := by
  cases s with
  | zero => simp [stageBuckets]
  | succ s => simp [stageBuckets, stageBucketsStep]

private lemma stageBuckets_nodup {M : Type*} [Primcodable M]
    (r₁ r₂ : ℕ) (checkSucc checkPred : M × M × ℕ → Bool) (a : M) (n s j : ℕ) :
    ((stageBuckets r₁ r₂ checkSucc checkPred a n s).getD j []).Nodup := by
  cases s with
  | zero =>
    dsimp only [stageBuckets]
    by_cases hj : j < 2 * (r₁ * n + r₂) + 1
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
        Option.map_some, Option.getD_some]
      split_ifs <;> simp
    · have hnone : (List.range (2 * (r₁ * n + r₂) + 1))[j]? = none :=
        List.getElem?_eq_none (by simp; omega)
      simp [List.getD_eq_getElem?_getD, hnone]
  | succ s =>
    by_cases hj : j < 2 * (r₁ * n + r₂) + 1
    · simp only [stageBuckets, stageBucketsStep, stageCell, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]
      exact nodup_dedupEnc _
    · have hnone : (List.range (2 * (r₁ * n + r₂) + 1))[j]? = none :=
        List.getElem?_eq_none (by simp; omega)
      simp [stageBuckets, stageBucketsStep, List.getD_eq_getElem?_getD, hnone]

private lemma mem_stageSuccBucket_iff {M : Type*} [Primcodable M]
    {N : ℕ} {checkSucc : M × M × ℕ → Bool} {s : ℕ} {prev : List (List M)} {j : ℕ} {x : M} :
    x ∈ stageSuccBucket N checkSucc (stageCandPairs s) prev j ↔
      N < j ∧ ∃ b ∈ prev.getD (j - 1) [],
        ∃ w : ℕ, Encodable.encode x ≤ s ∧ w ≤ s ∧ checkSucc (b, x, w) = true := by
  dsimp only [stageSuccBucket]
  split_ifs with hlt
  · simp only [hlt, true_and, List.mem_flatMap]
    constructor
    · rintro ⟨b, hb, p, hp, hmem⟩
      split_ifs at hmem with hchk
      · rw [List.mem_singleton] at hmem; subst hmem
        obtain ⟨hx, hw⟩ := mem_stageCandPairs_iff.mp hp
        exact ⟨b, hb, p.2, hx, hw, hchk⟩
      · simp at hmem
    · rintro ⟨b, hb, w, hx, hw, hchk⟩
      exact ⟨b, hb, (x, w), mem_stageCandPairs_iff.mpr ⟨hx, hw⟩, by simp [hchk]⟩
  · simp [hlt]

private lemma mem_stagePredBucket_iff {M : Type*} [Primcodable M]
    {N : ℕ} {checkPred : M × M × ℕ → Bool} {s : ℕ} {prev : List (List M)} {j : ℕ} {x : M} :
    x ∈ stagePredBucket N checkPred (stageCandPairs s) prev j ↔
      j < N ∧ ∃ b ∈ prev.getD (j + 1) [],
        ∃ w : ℕ, Encodable.encode x ≤ s ∧ w ≤ s ∧ checkPred (b, x, w) = true := by
  dsimp only [stagePredBucket]
  split_ifs with hlt
  · simp only [hlt, true_and, List.mem_flatMap]
    constructor
    · rintro ⟨b, hb, p, hp, hmem⟩
      split_ifs at hmem with hchk
      · rw [List.mem_singleton] at hmem; subst hmem
        obtain ⟨hx, hw⟩ := mem_stageCandPairs_iff.mp hp
        exact ⟨b, hb, p.2, hx, hw, hchk⟩
      · simp at hmem
    · rintro ⟨b, hb, w, hx, hw, hchk⟩
      exact ⟨b, hb, (x, w), mem_stageCandPairs_iff.mpr ⟨hx, hw⟩, by simp [hchk]⟩
  · simp [hlt]

private lemma mem_stageBuckets_succ_iff {M : Type*} [Primcodable M]
    {r₁ r₂ : ℕ} {checkSucc checkPred : M × M × ℕ → Bool} {a : M} {n s j : ℕ} {x : M} :
    x ∈ (stageBuckets r₁ r₂ checkSucc checkPred a n (s + 1)).getD j [] ↔
      j < 2 * (r₁ * n + r₂) + 1 ∧
      (x ∈ (stageBuckets r₁ r₂ checkSucc checkPred a n s).getD j [] ∨
       (r₁ * n + r₂ < j ∧ ∃ b ∈ (stageBuckets r₁ r₂ checkSucc checkPred a n s).getD (j - 1) [],
          ∃ w : ℕ, Encodable.encode x ≤ s ∧ w ≤ s ∧ checkSucc (b, x, w) = true) ∨
       (j < r₁ * n + r₂ ∧ ∃ b ∈ (stageBuckets r₁ r₂ checkSucc checkPred a n s).getD (j + 1) [],
          ∃ w : ℕ, Encodable.encode x ≤ s ∧ w ≤ s ∧ checkPred (b, x, w) = true)) := by
  by_cases hj : j < 2 * (r₁ * n + r₂) + 1
  · simp only [stageBuckets, stageBucketsStep, stageCell, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some, hj, true_and,
      mem_dedupEnc_iff, List.mem_append, or_assoc, mem_stageSuccBucket_iff,
      mem_stagePredBucket_iff]
  · have hnone : (List.range (2 * (r₁ * n + r₂) + 1))[j]? = none :=
      List.getElem?_eq_none (by simp; omega)
    simp [stageBuckets, stageBucketsStep, List.getD_eq_getElem?_getD, hj]

private lemma mem_stageBuckets_mono {M : Type*} [Primcodable M]
    {r₁ r₂ : ℕ} {checkSucc checkPred : M × M × ℕ → Bool} {a : M} {n s₁ s₂ j : ℕ} {x : M}
    (hs : s₁ ≤ s₂) (hx : x ∈ (stageBuckets r₁ r₂ checkSucc checkPred a n s₁).getD j []) :
    x ∈ (stageBuckets r₁ r₂ checkSucc checkPred a n s₂).getD j [] := by
  induction hs with
  | refl => exact hx
  | @step m hle ih =>
    have hj : j < 2 * (r₁ * n + r₂) + 1 := by
      by_contra hnot
      have hlen := stageBuckets_length r₁ r₂ checkSucc checkPred a n m
      have hnone : (stageBuckets r₁ r₂ checkSucc checkPred a n m)[j]? = none :=
        List.getElem?_eq_none (by omega)
      simp [List.getD_eq_getElem?_getD, hnone] at ih
    exact mem_stageBuckets_succ_iff.mpr ⟨hj, Or.inl ih⟩

private lemma computableIn_stageSuccBucket {M : Type*} [Primcodable M]
    {G : Set (ℕ →. ℕ)} (r₁ r₂ : ℕ) {checkSucc : M × M × ℕ → Bool}
    (hSucc : ComputableIn G checkSucc) :
    ComputableIn G (fun r : ((M × ℕ) × (ℕ × List (List M))) × ℕ ↦
      stageSuccBucket (r₁ * r.1.1.2 + r₂) checkSucc (stageCandPairs r.1.2.1) r.1.2.2 r.2) := by
  have hchk : ComputableIn G (fun u : ((((M × ℕ) × (ℕ × List (List M))) × ℕ) × M) × (M × ℕ) ↦
      checkSucc (u.1.2, u.2.1, u.2.2)) :=
    hSucc.comp ((ComputableIn.snd.comp ComputableIn.fst).pair
      ((Primrec.fst.comp Primrec.snd).computableIn.pair
        (Primrec.snd.comp Primrec.snd).computableIn))
  have hcell : ComputableIn G (fun u : ((((M × ℕ) × (ℕ × List (List M))) × ℕ) × M) × (M × ℕ) ↦
      if checkSucc (u.1.2, u.2.1, u.2.2) then [u.2.1] else ([] : List M)) :=
    computableIn_ite hchk
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.const [])).computableIn
      (ComputableIn.const [])
  have hpairs : ComputableIn G (fun q : (((M × ℕ) × (ℕ × List (List M))) × ℕ) × M ↦
      stageCandPairs (M := M) q.1.1.2.1) :=
    (primrec_stageCandPairs.comp
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))).computableIn
  have hflat : ComputableIn G (fun q : (((M × ℕ) × (ℕ × List (List M))) × ℕ) × M ↦
      (stageCandPairs (M := M) q.1.1.2.1).flatMap fun p ↦
        if checkSucc (q.2, p.1, p.2) then [p.1] else []) :=
    computableIn_listFlatMap hcell hpairs
  have hprev : ComputableIn G (fun r : ((M × ℕ) × (ℕ × List (List M))) × ℕ ↦
      (r.1.2.2).getD (r.2 - 1) ([] : List M)) :=
    computableIn_listGetD []
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).computableIn
      (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)).computableIn
  have hbody := computableIn_listFlatMap hflat hprev
  have hcond : ComputableIn G (fun r : ((M × ℕ) × (ℕ × List (List M))) × ℕ ↦
      decide (r₁ * r.1.1.2 + r₂ < r.2)) :=
    (Primrec.nat_lt.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const r₁)
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.const r₂))
      Primrec.snd).decide.computableIn
  exact (computableIn_ite hcond hbody (ComputableIn.const [])).of_eq fun _ ↦
    congrArg Part.some (by simp [stageSuccBucket])

private lemma computableIn_stagePredBucket {M : Type*} [Primcodable M]
    {G : Set (ℕ →. ℕ)} (r₁ r₂ : ℕ) {checkPred : M × M × ℕ → Bool}
    (hPred : ComputableIn G checkPred) :
    ComputableIn G (fun r : ((M × ℕ) × (ℕ × List (List M))) × ℕ ↦
      stagePredBucket (r₁ * r.1.1.2 + r₂) checkPred (stageCandPairs r.1.2.1) r.1.2.2 r.2) := by
  have hchk : ComputableIn G (fun u : ((((M × ℕ) × (ℕ × List (List M))) × ℕ) × M) × (M × ℕ) ↦
      checkPred (u.1.2, u.2.1, u.2.2)) :=
    hPred.comp ((ComputableIn.snd.comp ComputableIn.fst).pair
      ((Primrec.fst.comp Primrec.snd).computableIn.pair
        (Primrec.snd.comp Primrec.snd).computableIn))
  have hcell : ComputableIn G (fun u : ((((M × ℕ) × (ℕ × List (List M))) × ℕ) × M) × (M × ℕ) ↦
      if checkPred (u.1.2, u.2.1, u.2.2) then [u.2.1] else ([] : List M)) :=
    computableIn_ite hchk
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.const [])).computableIn
      (ComputableIn.const [])
  have hpairs : ComputableIn G (fun q : (((M × ℕ) × (ℕ × List (List M))) × ℕ) × M ↦
      stageCandPairs (M := M) q.1.1.2.1) :=
    (primrec_stageCandPairs.comp
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))).computableIn
  have hflat : ComputableIn G (fun q : (((M × ℕ) × (ℕ × List (List M))) × ℕ) × M ↦
      (stageCandPairs (M := M) q.1.1.2.1).flatMap fun p ↦
        if checkPred (q.2, p.1, p.2) then [p.1] else []) :=
    computableIn_listFlatMap hcell hpairs
  have hprev : ComputableIn G (fun r : ((M × ℕ) × (ℕ × List (List M))) × ℕ ↦
      (r.1.2.2).getD (r.2 + 1) ([] : List M)) :=
    computableIn_listGetD []
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).computableIn
      (Primrec.succ.comp Primrec.snd).computableIn
  have hbody := computableIn_listFlatMap hflat hprev
  have hcond : ComputableIn G (fun r : ((M × ℕ) × (ℕ × List (List M))) × ℕ ↦
      decide (r.2 < r₁ * r.1.1.2 + r₂)) :=
    (Primrec.nat_lt.comp Primrec.snd
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const r₁)
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.const r₂))).decide.computableIn
  exact (computableIn_ite hcond hbody (ComputableIn.const [])).of_eq fun _ ↦
    congrArg Part.some (by simp [stagePredBucket])

private lemma computableIn_stageCell {M : Type*} [Primcodable M]
    {G : Set (ℕ →. ℕ)} (r₁ r₂ : ℕ) {checkSucc checkPred : M × M × ℕ → Bool}
    (hSucc : ComputableIn G checkSucc) (hPred : ComputableIn G checkPred) :
    ComputableIn G (fun r : ((M × ℕ) × (ℕ × List (List M))) × ℕ ↦
      stageCell (r₁ * r.1.1.2 + r₂) checkSucc checkPred r.1.2.1 r.1.2.2 r.2) := by
  have hcur : ComputableIn G (fun r : ((M × ℕ) × (ℕ × List (List M))) × ℕ ↦
      (r.1.2.2).getD r.2 ([] : List M)) :=
    computableIn_listGetD []
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).computableIn
      Primrec.snd.computableIn
  have hS := computableIn_stageSuccBucket r₁ r₂ hSucc
  have hP := computableIn_stagePredBucket r₁ r₂ hPred
  exact (primrec_dedupEnc.computableIn.comp
    (Primrec.list_append.computableIn.comp
      ((Primrec.list_append.computableIn.comp (hcur.pair hS)).pair hP))).of_eq fun _ ↦
    congrArg Part.some rfl

private lemma computableIn_stageBuckets {M : Type*} [Primcodable M]
    {G : Set (ℕ →. ℕ)} (r₁ r₂ : ℕ) {checkSucc checkPred : M × M × ℕ → Bool}
    (hSucc : ComputableIn G checkSucc) (hPred : ComputableIn G checkPred) :
    ComputableIn G (fun q : (M × ℕ) × ℕ ↦
      stageBuckets r₁ r₂ checkSucc checkPred q.1.1 q.1.2 q.2) := by
  have hjList : ComputableIn G (fun q : (M × ℕ) × (ℕ × List (List M)) ↦
      List.range (2 * (r₁ * q.1.2 + r₂) + 1)) :=
    (Primrec.list_range.comp (Primrec.succ.comp
      (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const r₁)
          (Primrec.snd.comp Primrec.fst)) (Primrec.const r₂))))).computableIn
  have hstep₀ : ComputableIn₂ G (fun (p : M × ℕ) (q : ℕ × List (List M)) ↦
      stageBucketsStep (r₁ * p.2 + r₂) checkSucc checkPred q.1 q.2) :=
    computableIn_of_eq (computableIn_listMap (computableIn_stageCell r₁ r₂ hSucc hPred) hjList)
      fun _ ↦ rfl
  have hstep : ComputableIn₂ G (fun (x : (M × ℕ) × ℕ) (q : ℕ × List (List M)) ↦
      stageBucketsStep (r₁ * x.1.2 + r₂) checkSucc checkPred q.1 q.2) :=
    computableIn_of_eq
      (hstep₀.comp ((ComputableIn.fst.comp ComputableIn.fst).pair ComputableIn.snd))
      fun _ ↦ rfl
  have hinit : ComputableIn G (fun p : M × ℕ ↦
      (List.range (2 * (r₁ * p.2 + r₂) + 1)).map fun j ↦
        if j = r₁ * p.2 + r₂ then [p.1] else []) := by
    have hcond : PrimrecPred fun q : (M × ℕ) × ℕ ↦ q.2 = r₁ * q.1.2 + r₂ :=
      Primrec.eq.comp Primrec.snd
        (Primrec.nat_add.comp
          (Primrec.nat_mul.comp (Primrec.const r₁) (Primrec.snd.comp Primrec.fst))
          (Primrec.const r₂))
    have hcell : Primrec fun q : (M × ℕ) × ℕ ↦
        if q.2 = r₁ * q.1.2 + r₂ then [q.1.1] else ([] : List M) :=
      Primrec.ite hcond
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.fst) (Primrec.const []))
        (Primrec.const [])
    have hrange : Primrec fun p : M × ℕ ↦ List.range (2 * (r₁ * p.2 + r₂) + 1) :=
      Primrec.list_range.comp (Primrec.succ.comp
        (Primrec.nat_mul.comp (Primrec.const 2)
          (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const r₁) Primrec.snd)
            (Primrec.const r₂))))
    exact computableIn_of_eq (computableIn_listMap hcell.computableIn hrange.computableIn)
      fun _ ↦ rfl
  have hrec := ComputableIn.nat_rec ComputableIn.snd (hinit.comp ComputableIn.fst) hstep
  refine computableIn_of_eq hrec fun ⟨p, s⟩ ↦ ?_
  induction s with
  | zero => rfl
  | succ s ih => exact congrArg (stageBucketsStep (r₁ * p.2 + r₂) checkSucc checkPred s) ih

end StageBuckets

/-! ### 3. Neighborhood Guessing Algorithm -/

section NeighborhoodGuessing

variable {L' : Language.{u₁, v₁}} {L'' : Language.{u₂, v₂}}
variable {ι₁ : counterexampleLang →ᴸ L''} {ι₂ : L' →ᴸ L''}
variable {T' : L'.Theory} {T'' : L''.Theory}
variable (h₁ : Theory.IsDefinitionalExtension ι₁ counterexampleTheory T'')
variable (h₂ : Theory.IsDefinitionalExtension ι₂ T' T'')

private def phase2NegStep {M : Type*} (N : ℕ)
    (algS : (Fin 2 → M) × List M → Bool) (a : M) (buckets : List (List M))
    (U : List M) (k : ℕ) (acc : M × List M) : M × List M :=
  let bucket := buckets.getD (N - (k + 1)) []
  let nxt := (bucket.find? fun b ↦ algS (![b, acc.1], U)).getD a
  (nxt, nxt :: acc.2)

private def phase2PosStep {M : Type*} (N : ℕ)
    (algS : (Fin 2 → M) × List M → Bool) (a : M) (buckets : List (List M))
    (U : List M) (k : ℕ) (acc : M × List M) : M × List M :=
  let bucket := buckets.getD (N + k + 1) []
  let nxt := (bucket.find? fun b ↦ algS (![acc.1, b], U)).getD a
  (nxt, nxt :: acc.2)

private def phase2Seq {M : Type*} (r₁ r₂ : ℕ) (algS : (Fin 2 → M) × List M → Bool)
    (a : M) (n : ℕ) (buckets : List (List M)) : List M :=
  let N := r₁ * n + r₂
  let U := buckets.flatten
  let neg := Nat.rec (motive := fun _ ↦ M × List M) (a, [])
    (phase2NegStep N algS a buckets U) n
  let pos := Nat.rec (motive := fun _ ↦ M × List M) (a, [a])
    (phase2PosStep N algS a buckets U) n
  neg.2 ++ pos.2.reverse

private lemma phase2Seq_length {M : Type*} (r₁ r₂ : ℕ) (algS : (Fin 2 → M) × List M → Bool)
    (a : M) (n : ℕ) (buckets : List (List M)) :
    (phase2Seq r₁ r₂ algS a n buckets).length = 2 * n + 1 := by
  dsimp only [phase2Seq]
  have hneg : ∀ m : ℕ, (Nat.rec (motive := fun _ ↦ M × List M) (a, [])
      (phase2NegStep (r₁ * n + r₂) algS a buckets buckets.flatten) m).2.length = m := by
    intro m; induction m with | zero => rfl | succ k ih => simp [phase2NegStep, ih]
  have hpos : ∀ m : ℕ, (Nat.rec (motive := fun _ ↦ M × List M) (a, [a])
      (phase2PosStep (r₁ * n + r₂) algS a buckets buckets.flatten) m).2.length = m + 1 := by
    intro m; induction m with | zero => rfl | succ k ih => simp [phase2PosStep, ih]
  rw [List.length_append, List.length_reverse, hneg n, hpos n]; omega

private lemma computableIn_phase2Seq {M : Type*} [Primcodable M] {G : Set (ℕ →. ℕ)}
    (r₁ r₂ : ℕ) {algS : (Fin 2 → M) × List M → Bool} (halgS : ComputableIn G algS) :
    ComputableIn G (fun q : (M × ℕ) × List (List M) ↦
      phase2Seq r₁ r₂ algS q.1.1 q.1.2 q.2) := by
  let S := (M × ℕ) × List (List M)
  have hU : ComputableIn G (fun q : S ↦ q.2.flatten) :=
    (Primrec.list_flatten.comp Primrec.snd).computableIn
  have hnegStep : ComputableIn₂ G (fun (q : S) (r : ℕ × (M × List M)) ↦
      phase2NegStep (r₁ * q.1.2 + r₂) algS q.1.1 q.2 q.2.flatten r.1 r.2) := by
    let A := S × (ℕ × (M × List M))
    have hbucket : ComputableIn G (fun x : A ↦
        x.1.2.getD (r₁ * x.1.1.2 + r₂ - (x.2.1 + 1)) ([] : List M)) :=
      computableIn_listGetD []
        (Primrec.snd.comp Primrec.fst).computableIn
        (Primrec.nat_sub.comp
          (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const r₁)
            (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))) (Primrec.const r₂))
          (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))).computableIn
    have htup : ComputableIn G (fun y : A × M ↦ ![y.2, y.1.2.2.1]) :=
      computableIn_finTuple 2 fun i ↦ by
        fin_cases i
        · exact ComputableIn.snd
        · exact (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).computableIn
    have hpred : ComputableIn G (fun y : A × M ↦ algS (![y.2, y.1.2.2.1], y.1.1.2.flatten)) :=
      computableIn_of_eq (halgS.comp (htup.pair (hU.comp (ComputableIn.fst.comp ComputableIn.fst))))
        fun _ ↦ rfl
    have ha : ComputableIn G (fun x : A ↦ x.1.1.1) :=
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).computableIn
    have hnxt := computableIn_listFindOr hpred hbucket ha
    exact computableIn_of_eq (hnxt.pair (Primrec.list_cons.computableIn.comp
      (hnxt.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).computableIn)))
      fun _ ↦ rfl
  have hposStep : ComputableIn₂ G (fun (q : S) (r : ℕ × (M × List M)) ↦
      phase2PosStep (r₁ * q.1.2 + r₂) algS q.1.1 q.2 q.2.flatten r.1 r.2) := by
    let A := S × (ℕ × (M × List M))
    have hbucket : ComputableIn G (fun x : A ↦
        x.1.2.getD (r₁ * x.1.1.2 + r₂ + x.2.1 + 1) ([] : List M)) :=
      computableIn_listGetD []
        (Primrec.snd.comp Primrec.fst).computableIn
        (Primrec.succ.comp (Primrec.nat_add.comp
          (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const r₁)
            (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))) (Primrec.const r₂))
          (Primrec.fst.comp Primrec.snd))).computableIn
    have htup : ComputableIn G (fun y : A × M ↦ ![y.1.2.2.1, y.2]) :=
      computableIn_finTuple 2 fun i ↦ by
        fin_cases i
        · exact (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).computableIn
        · exact ComputableIn.snd
    have hpred : ComputableIn G (fun y : A × M ↦ algS (![y.1.2.2.1, y.2], y.1.1.2.flatten)) :=
      computableIn_of_eq (halgS.comp (htup.pair (hU.comp (ComputableIn.fst.comp ComputableIn.fst))))
        fun _ ↦ rfl
    have ha : ComputableIn G (fun x : A ↦ x.1.1.1) :=
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).computableIn
    have hnxt := computableIn_listFindOr hpred hbucket ha
    exact computableIn_of_eq (hnxt.pair (Primrec.list_cons.computableIn.comp
      (hnxt.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).computableIn)))
      fun _ ↦ rfl
  have hneg : ComputableIn G (fun q : S ↦
      (Nat.rec (motive := fun _ ↦ M × List M) (q.1.1, [])
        (phase2NegStep (r₁ * q.1.2 + r₂) algS q.1.1 q.2 q.2.flatten) q.1.2).2) :=
    computableIn_of_eq (ComputableIn.snd.comp (ComputableIn.nat_rec
      (Primrec.snd.comp Primrec.fst).computableIn
      ((Primrec.fst.comp Primrec.fst).pair (Primrec.const ([] : List M))).computableIn
      hnegStep)) fun _ ↦ rfl
  have hpos : ComputableIn G (fun q : S ↦
      (Nat.rec (motive := fun _ ↦ M × List M) (q.1.1, [q.1.1])
        (phase2PosStep (r₁ * q.1.2 + r₂) algS q.1.1 q.2 q.2.flatten) q.1.2).2) :=
    computableIn_of_eq (ComputableIn.snd.comp (ComputableIn.nat_rec
      (Primrec.snd.comp Primrec.fst).computableIn
      ((Primrec.fst.comp Primrec.fst).pair
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.fst) (Primrec.const []))).computableIn
      hposStep)) fun _ ↦ rfl
  exact computableIn_of_eq (Primrec.list_append.computableIn.comp
    (hneg.pair (Primrec.list_reverse.computableIn.comp hpos))) fun _ ↦ rfl

private lemma exists_guessingVerifier_nhd
    (M : Type*) [L'.Structure M] [M ⊨ T'] [Nonempty M] [Primcodable M] :
    ∃ (Q : ((M × ℕ) × List M) × ℕ → Prop) (C : ℕ),
      ComputablePredIn (Computability.structureOracleSet L' M) Q ∧
      (∀ a n σ w, Q (((a, n), σ), w) → σ.length = 2 * n + 1) ∧
      (∀ a n, 1 ≤ n → ({σ : List M | ∃ w, Q (((a, n), σ), w)}).encard ≤ C * n ^ 2) ∧
      (∀ a n, ∃ w, Q (((a, n), (List.range (2 * n + 1)).map fun (j : ℕ) ↦
        @intShift M (unprimeStructure h₁ h₂ M) ((j : ℤ) - (n : ℤ)) a), w)) := by
  classical
  let _ : counterexampleLang.Structure M := unprimeStructure h₁ h₂ M
  have _ : M ⊨ counterexampleTheory := unprimeStructure_models h₁ h₂ M
  obtain ⟨r₁, checkSucc, checkPred, hr₁_ge1, hSucc_comp, hPred_comp,
      hSucc_has, hPred_has, hSucc_dist, hPred_dist⟩ := exists_guessingAlg_succ_pred h₁ h₂ M
  obtain ⟨r₂, algS, halgS_comp, halgS_iff⟩ :=
    exists_satisfactionAlg h₁ h₂ M (succDefFormula h₁ h₂)
  let G := Computability.structureOracleSet L' M
  let N (n : ℕ) : ℕ := r₁ * n + r₂
  let buckets (a : M) (n s : ℕ) : List (List M) :=
    stageBuckets r₁ r₂ checkSucc checkPred a n s
  have hbuckets_comp : ComputableIn G (fun q : (M × ℕ) × ℕ ↦ buckets q.1.1 q.1.2 q.2) :=
    computableIn_stageBuckets r₁ r₂ hSucc_comp hPred_comp
  have hdist : ∀ (a : M) (n s j : ℕ) (x : M),
      x ∈ (buckets a n s).getD j [] →
        chainDist M a x ≤ ((r₁ * Int.natAbs ((j : ℤ) - N n) : ℕ) : ℕ∞) := by
    intro a n s
    induction s with
    | zero =>
      intro j x hx
      dsimp only [buckets, stageBuckets] at hx
      by_cases hj : j < 2 * N n + 1
      · have hj' : j < 2 * (r₁ * n + r₂) + 1 := hj
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj',
          Option.map_some, Option.getD_some] at hx
        split_ifs at hx with hjeq
        · subst hjeq
          rw [List.mem_singleton] at hx; subst hx
          simp
        · simp at hx
      · have hnone : (List.range (2 * (r₁ * n + r₂) + 1))[j]? = none :=
          List.getElem?_eq_none (by dsimp only [N] at hj; simp; omega)
        simp [List.getD_eq_getElem?_getD, hnone] at hx
    | succ s ih =>
      intro j x hx
      obtain ⟨hj, hcases⟩ := mem_stageBuckets_succ_iff.mp hx
      rcases hcases with hprev | ⟨hlt, b, hb, w, _, _, hchk⟩ | ⟨hlt, b, hb, w, _, _, hchk⟩
      · exact ih j x hprev
      · have hb_dist := ih (j - 1) b hb
        have hx_dist := hSucc_dist b x w hchk
        have htri := (chainDist_triangle a b x).trans (add_le_add hb_dist hx_dist)
        have hj1 : 1 ≤ j := by omega
        have habs : Int.natAbs (((j - 1 : ℕ) : ℤ) - N n) + 1 = Int.natAbs ((j : ℤ) - N n) := by
          dsimp only [N] at *; omega
        refine htri.trans (le_of_eq ?_)
        rw [← Nat.cast_add, ← Nat.mul_succ, Nat.succ_eq_add_one, habs]
      · have hb_dist := ih (j + 1) b hb
        have hx_dist := hPred_dist b x w hchk
        have htri := (chainDist_triangle a b x).trans (add_le_add hb_dist hx_dist)
        have habs : Int.natAbs (((j + 1 : ℕ) : ℤ) - N n) + 1 = Int.natAbs ((j : ℤ) - N n) := by
          dsimp only [N] at *; omega
        refine htri.trans (le_of_eq ?_)
        rw [← Nat.cast_add, ← Nat.mul_succ, Nat.succ_eq_add_one, habs]
  have hsub_nhd : ∀ (a : M) (n s j : ℕ) (x : M),
      x ∈ (buckets a n s).getD j [] → x ∈ nhd M (r₁ * N n) a := by
    intro a n s j x hx
    have hj : j < 2 * N n + 1 := by
      by_contra hnot
      have hlen : (buckets a n s).length = 2 * N n + 1 :=
        stageBuckets_length r₁ r₂ checkSucc checkPred a n s
      have hnone : (buckets a n s)[j]? = none := List.getElem?_eq_none (by omega)
      simp [buckets, List.getD_eq_getElem?_getD, hnone] at hx
    have hdx := hdist a n s j x hx
    have hnat : r₁ * Int.natAbs ((j : ℤ) - N n) ≤ r₁ * N n :=
      Nat.mul_le_mul_left r₁ (by dsimp only [N] at *; omega)
    exact mem_nhd_iff.mpr (hdx.trans (Nat.cast_le.mpr hnat))
  have hlen_le : ∀ (a : M) (n s j : ℕ),
      ((buckets a n s).getD j []).length ≤ 2 * (r₁ * N n) + 1 := by
    intro a n s j
    rw [← card_nhd (M := M) (r₁ * N n) a]
    exact card_le_of_nodup_subset (stageBuckets_nodup r₁ r₂ checkSucc checkPred a n s j)
      fun x hx ↦ hsub_nhd a n s j x hx
  have hmem_pos : ∀ (a : M) (n k : ℕ), k ≤ N n →
      ∃ s : ℕ, intShift M (k : ℤ) a ∈ (buckets a n s).getD (N n + k) [] := by
    intro a n k hk
    induction k with
    | zero =>
      refine ⟨0, ?_⟩
      have hlt : r₁ * n + r₂ < 2 * (r₁ * n + r₂) + 1 := by omega
      dsimp only [buckets, stageBuckets, N]
      simp only [Nat.cast_zero, intShift_zero, Nat.add_zero, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.getD_some,
        ↓reduceIte, List.mem_singleton]
    | succ k ih =>
      obtain ⟨s₀, hs₀⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨w, hw⟩ := hSucc_has (intShift M (k : ℤ) a)
      let x := intShift M ((k + 1 : ℕ) : ℤ) a
      have hx_eq : succFn M (intShift M (k : ℤ) a) = x := by
        rw [succFn_intShift]; rfl
      rw [hx_eq] at hw
      let s := max s₀ (max (Encodable.encode x) w)
      refine ⟨s + 1, mem_stageBuckets_succ_iff.mpr ⟨by dsimp only [N] at *; omega,
        Or.inr (Or.inl ⟨by dsimp only [N] at *; omega,
          intShift M (k : ℤ) a, ?_, w,
          (le_max_left _ _).trans (le_max_right _ _),
          (le_max_right _ _).trans (le_max_right _ _), hw⟩)⟩⟩
      have hj1 : N n + (k + 1) - 1 = N n + k := by omega
      rw [hj1]
      exact mem_stageBuckets_mono (le_max_left _ _) hs₀
  have hmem_neg : ∀ (a : M) (n k : ℕ), k ≤ N n →
      ∃ s : ℕ, intShift M (-(k : ℤ)) a ∈ (buckets a n s).getD (N n - k) [] := by
    intro a n k hk
    induction k with
    | zero =>
      refine ⟨0, ?_⟩
      have hlt : r₁ * n + r₂ < 2 * (r₁ * n + r₂) + 1 := by omega
      dsimp only [buckets, stageBuckets, N]
      simp only [Nat.cast_zero, neg_zero, intShift_zero, Nat.sub_zero,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt,
        Option.map_some, Option.getD_some, ↓reduceIte, List.mem_singleton]
    | succ k ih =>
      obtain ⟨s₀, hs₀⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨w, hw⟩ := hPred_has (intShift M (-(k : ℤ)) a)
      let x := intShift M (-((k + 1 : ℕ) : ℤ)) a
      have hx_eq : predFn M (intShift M (-(k : ℤ)) a) = x := by
        rw [predFn_intShift]; dsimp only [x]; congr 1; omega
      rw [hx_eq] at hw
      let s := max s₀ (max (Encodable.encode x) w)
      refine ⟨s + 1, mem_stageBuckets_succ_iff.mpr ⟨by dsimp only [N] at *; omega,
        Or.inr (Or.inr ⟨by dsimp only [N] at *; omega,
          intShift M (-(k : ℤ)) a, ?_, w,
          (le_max_left _ _).trans (le_max_right _ _),
          (le_max_right _ _).trans (le_max_right _ _), hw⟩)⟩⟩
      have hj1 : N n - (k + 1) + 1 = N n - k := by omega
      rw [hj1]
      exact mem_stageBuckets_mono (le_max_left _ _) hs₀
  let bLen (a : M) (n i s : ℕ) : ℕ := ((buckets a n s).getD i []).length
  let totalCard (a : M) (n s : ℕ) : ℕ :=
    ((List.range (2 * N n + 1)).map fun i ↦ bLen a n i s).sum
  have hbLen_mono : ∀ (a : M) (n i s₁ s₂ : ℕ), s₁ ≤ s₂ → bLen a n i s₁ ≤ bLen a n i s₂ :=
    fun a n i _ _ hs ↦ nodup_subset_length_le
      (stageBuckets_nodup r₁ r₂ checkSucc checkPred a n _ i)
      fun _ hx ↦ mem_stageBuckets_mono hs hx
  have htotal_mono : ∀ (a : M) (n s₁ s₂ : ℕ), s₁ ≤ s₂ → totalCard a n s₁ ≤ totalCard a n s₂ :=
    fun a n _ _ hs ↦ List.sum_le_sum fun i _ ↦ hbLen_mono a n i _ _ hs
  have htotal_le : ∀ (a : M) (n s : ℕ),
      totalCard a n s ≤ (2 * N n + 1) * (2 * (r₁ * N n) + 1) := by
    intro a n s
    have hsum := List.sum_le_sum (l := List.range (2 * N n + 1))
      (f := fun i ↦ bLen a n i s) (g := fun _ ↦ 2 * (r₁ * N n) + 1)
      fun i _ ↦ hlen_le a n s i
    simpa [totalCard, List.map_const', List.sum_replicate] using hsum
  let isHit (q : (((M × ℕ) × List M) × ℕ)) : Bool :=
    let a := q.1.1.1; let n := q.1.1.2; let σ := q.1.2
    let i := q.2.unpair.1
    let m := q.2.unpair.2.unpair.1
    let s := q.2.unpair.2.unpair.2
    decide (i < 2 * N n + 1) &&
    decide (m ≤ 2 * (r₁ * N n) + 1) &&
    decide (bLen a n i s = m) &&
    ((List.range s).all fun s' ↦ !decide (bLen a n i s' = m)) &&
    decide (σ = phase2Seq r₁ r₂ algS a n (buckets a n s))
  let Q : ((M × ℕ) × List M) × ℕ → Prop := fun q ↦ isHit q = true
  have hQ_comp : ComputablePredIn G Q := by
    let p₁ : (((M × ℕ) × List M) × ℕ) → Bool := fun q ↦
      decide (q.2.unpair.1 < 2 * N q.1.1.2 + 1) &&
      decide (q.2.unpair.2.unpair.1 ≤ 2 * (r₁ * N q.1.1.2) + 1)
    have hp₁ : ComputableIn G p₁ := by
      have hi : Primrec fun q : ((M × ℕ) × List M) × ℕ ↦ q.2.unpair.1 :=
        Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
      have hm : Primrec fun q : ((M × ℕ) × List M) × ℕ ↦ q.2.unpair.2.unpair.1 :=
        Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
      have hn : Primrec fun q : ((M × ℕ) × List M) × ℕ ↦ r₁ * q.1.1.2 + r₂ :=
        Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const r₁)
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))) (Primrec.const r₂)
      have h1 : Primrec fun q : ((M × ℕ) × List M) × ℕ ↦
          decide (q.2.unpair.1 < 2 * (r₁ * q.1.1.2 + r₂) + 1) :=
        (Primrec.nat_lt.comp hi
          (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hn))).decide
      have h2 : Primrec fun q : ((M × ℕ) × List M) × ℕ ↦
          decide (q.2.unpair.2.unpair.1 ≤ 2 * (r₁ * (r₁ * q.1.1.2 + r₂)) + 1) :=
        (Primrec.nat_le.comp hm
          (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
            (Primrec.nat_mul.comp (Primrec.const r₁) hn)))).decide
      exact (Primrec.and.comp h1 h2).computableIn
    have hlenFn : ComputableIn G (fun r : ((M × ℕ) × ℕ) × ℕ ↦ bLen r.1.1.1 r.1.1.2 r.2 r.1.2) :=
      computableIn_of_eq (Primrec.list_length.computableIn.comp
        (computableIn_listGetD [] (hbuckets_comp.comp ComputableIn.fst) ComputableIn.snd))
        fun _ ↦ rfl
    have hgetAN : Primrec fun q : ((M × ℕ) × List M) × ℕ ↦ q.1.1 :=
      Primrec.fst.comp Primrec.fst
    have hgetI : Primrec fun q : ((M × ℕ) × List M) × ℕ ↦ q.2.unpair.1 :=
      Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
    have hgetM : Primrec fun q : ((M × ℕ) × List M) × ℕ ↦ q.2.unpair.2.unpair.1 :=
      Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
    have hgetS : Primrec fun q : ((M × ℕ) × List M) × ℕ ↦ q.2.unpair.2.unpair.2 :=
      Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
    have hEqNat : ComputableIn G (fun p : ℕ × ℕ ↦ decide (p.1 = p.2)) :=
      (Primrec.eq (α := ℕ)).decide.computableIn
    have hp₂ : ComputableIn G (fun q : ((M × ℕ) × List M) × ℕ ↦
        decide (bLen q.1.1.1 q.1.1.2 q.2.unpair.1 q.2.unpair.2.unpair.2 =
          q.2.unpair.2.unpair.1)) :=
      computableIn_of_eq (hEqNat.comp
        ((hlenFn.comp (((hgetAN.pair hgetS).pair hgetI).computableIn)).pair hgetM.computableIn))
        fun _ ↦ rfl
    have hallStep : ComputableIn G (fun r : (((M × ℕ) × List M) × ℕ) × ℕ ↦
        !decide (bLen r.1.1.1.1 r.1.1.1.2 r.1.2.unpair.1 r.2 = r.1.2.unpair.2.unpair.1)) :=
      computableIn_of_eq (Primrec.not.computableIn.comp (hEqNat.comp
        ((hlenFn.comp (((((hgetAN.comp Primrec.fst).pair Primrec.snd).pair
          (hgetI.comp Primrec.fst))).computableIn)).pair
          (hgetM.comp Primrec.fst).computableIn))) fun _ ↦ rfl
    have hallList : ComputableIn G (fun q : ((M × ℕ) × List M) × ℕ ↦
        (List.range q.2.unpair.2.unpair.2).map fun s' ↦
          !decide (bLen q.1.1.1 q.1.1.2 q.2.unpair.1 s' = q.2.unpair.2.unpair.1)) :=
      computableIn_of_eq
        (computableIn_listMap hallStep (Primrec.list_range.comp hgetS).computableIn)
        fun _ ↦ rfl
    have hp₃ : ComputableIn G (fun q : ((M × ℕ) × List M) × ℕ ↦
        (List.range q.2.unpair.2.unpair.2).all fun s' ↦
          !decide (bLen q.1.1.1 q.1.1.2 q.2.unpair.1 s' = q.2.unpair.2.unpair.1)) := by
      have hall := computableIn_listFilter
        (Primrec.not.comp Primrec.snd).computableIn hallList
      refine ((Primrec.eq.comp (Primrec.list_length.comp Primrec.id)
        (Primrec.const 0)).decide.computableIn.comp hall).of_eq fun q ↦ congrArg Part.some ?_
      dsimp only [id_eq]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, List.length_eq_zero_iff, List.filter_eq_nil_iff, List.all_eq_true]
      constructor
      · intro h s' hs'
        by_contra hfalse
        have hf' : (!decide (bLen q.1.1.1 q.1.1.2 q.2.unpair.1 s' = q.2.unpair.2.unpair.1)) =
            false := by
          simpa using hfalse
        have hmem : (!decide (bLen q.1.1.1 q.1.1.2 q.2.unpair.1 s' = q.2.unpair.2.unpair.1)) ∈
            (List.range q.2.unpair.2.unpair.2).map fun s' ↦
              !decide (bLen q.1.1.1 q.1.1.2 q.2.unpair.1 s' = q.2.unpair.2.unpair.1) :=
          List.mem_map.mpr ⟨s', hs', rfl⟩
        have hnot := h _ hmem
        rw [hf'] at hnot
        exact hnot rfl
      · intro h b hb
        rcases List.mem_map.mp hb with ⟨s', hs', rfl⟩
        simpa using h s' hs'
    have hphase2 := (computableIn_phase2Seq r₁ r₂ halgS_comp).comp
      (hgetAN.computableIn.pair (hbuckets_comp.comp (hgetAN.pair hgetS).computableIn))
    have hp₄ : ComputableIn G (fun q : ((M × ℕ) × List M) × ℕ ↦
        decide (q.1.2 = phase2Seq r₁ r₂ algS q.1.1.1 q.1.1.2
          (buckets q.1.1.1 q.1.1.2 q.2.unpair.2.unpair.2))) :=
      (Primrec.beq.comp (Primrec.encode.comp Primrec.fst)
        (Primrec.encode.comp Primrec.snd)).computableIn.comp
        ((Primrec.snd.comp Primrec.fst).computableIn.pair hphase2) |>.of_eq fun q ↦
          congrArg Part.some (by
            by_cases heq : q.1.2 = phase2Seq r₁ r₂ algS q.1.1.1 q.1.1.2
                (buckets q.1.1.1 q.1.1.2 q.2.unpair.2.unpair.2)
            · simp [heq]
            · simp [heq, Encodable.encode_injective.ne heq])
    have hisHit : ComputableIn G isHit :=
      (Primrec.and.computableIn.comp
        ((Primrec.and.computableIn.comp
          ((Primrec.and.computableIn.comp (hp₁.pair hp₂)).pair hp₃)).pair hp₄)).of_eq fun _ ↦
        congrArg Part.some rfl
    exact computablePredIn_iff.mpr ⟨isHit, hisHit, fun _ ↦ Iff.rfl⟩
  let C : ℕ := (2 * (r₁ + r₂) + 1) * (2 * r₁ * (r₁ + r₂) + 2)
  refine ⟨Q, C, hQ_comp, ?_, ?_, ?_⟩
  · intro a n σ w hQ
    dsimp only [Q, isHit] at hQ
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hQ
    rw [hQ.2, phase2Seq_length]
  · intro a n hn
    let S : Set (List M) := {σ : List M | ∃ w : ℕ, Q (((a, n), σ), w)}
    let I := Fin (2 * N n + 1) × Fin (2 * (r₁ * N n) + 2)
    have huniq_s : ∀ (i m s₁ s₂ : ℕ),
        bLen a n i s₁ = m → (∀ x < s₁, (!decide (bLen a n i x = m)) = true) →
        bLen a n i s₂ = m → (∀ x < s₂, (!decide (bLen a n i x = m)) = true) → s₁ = s₂ := by
      intro i m s₁ s₂ he₁ ha₁ he₂ ha₂
      rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
      · have hne := ha₂ s₁ hlt; simp [he₁] at hne
      · rfl
      · have hne := ha₁ s₂ hgt; simp [he₂] at hne
    let wOf : S → ℕ := fun ⟨_, hσ⟩ ↦ Classical.choose hσ
    have hwOf_spec : ∀ x : S, Q (((a, n), x.1), wOf x) := fun ⟨_, hσ⟩ ↦ Classical.choose_spec hσ
    let f : S → I := fun x ↦
      have hQ := hwOf_spec x
      have hp : (wOf x).unpair.1 < 2 * N n + 1 ∧
          (wOf x).unpair.2.unpair.1 < 2 * (r₁ * N n) + 2 := by
        dsimp only [Q, isHit] at hQ
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hQ
        exact ⟨hQ.1.1.1.1, Nat.lt_succ_of_le hQ.1.1.1.2⟩
      ⟨⟨(wOf x).unpair.1, hp.1⟩, ⟨(wOf x).unpair.2.unpair.1, hp.2⟩⟩
    have hf_inj : Function.Injective f := by
      rintro ⟨σ₁, hσ₁⟩ ⟨σ₂, hσ₂⟩ hfeq
      have hQ₁ := hwOf_spec ⟨σ₁, hσ₁⟩
      have hQ₂ := hwOf_spec ⟨σ₂, hσ₂⟩
      dsimp only [Q, isHit] at hQ₁ hQ₂
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hQ₁ hQ₂
      have hi : (wOf ⟨σ₁, hσ₁⟩).unpair.1 = (wOf ⟨σ₂, hσ₂⟩).unpair.1 :=
        congrArg (fun p : I ↦ p.1.1) hfeq
      have hm : (wOf ⟨σ₁, hσ₁⟩).unpair.2.unpair.1 =
          (wOf ⟨σ₂, hσ₂⟩).unpair.2.unpair.1 :=
        congrArg (fun p : I ↦ p.2.1) hfeq
      have h1a := hQ₁.1.1.2; rw [hi, hm] at h1a
      have h1b := hQ₁.1.2; rw [hi, hm] at h1b
      have hs : (wOf ⟨σ₁, hσ₁⟩).unpair.2.unpair.2 = (wOf ⟨σ₂, hσ₂⟩).unpair.2.unpair.2 :=
        huniq_s _ _ _ _ h1a h1b hQ₂.1.1.2 hQ₂.1.2
      exact Subtype.ext (hQ₁.2.trans ((congrArg (fun s ↦ phase2Seq r₁ r₂ algS a n (buckets a n s))
        hs).trans hQ₂.2.symm))
    have henc_le : S.encard ≤ (Fintype.card I : ℕ∞) :=
      (ENat.card_le_card_of_injective hf_inj).trans_eq ENat.card_eq_coe_fintype_card
    have hcardI : Fintype.card I ≤ C * n ^ 2 := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      have hNle : N n ≤ (r₁ + r₂) * n := by
        dsimp only [N]
        have hr2 : r₂ ≤ r₂ * n := Nat.le_mul_of_pos_right r₂ hn
        calc r₁ * n + r₂ ≤ r₁ * n + r₂ * n := Nat.add_le_add_left hr2 _
          _ = (r₁ + r₂) * n := (Nat.add_mul r₁ r₂ n).symm
      have hA : 2 * N n + 1 ≤ (2 * (r₁ + r₂) + 1) * n := by
        calc 2 * N n + 1 ≤ 2 * ((r₁ + r₂) * n) + n := Nat.add_le_add (Nat.mul_le_mul_left 2 hNle) hn
          _ = (2 * (r₁ + r₂) + 1) * n := by ring
      have hB : 2 * (r₁ * N n) + 2 ≤ (2 * r₁ * (r₁ + r₂) + 2) * n := by
        have h2 : 2 ≤ 2 * n := Nat.mul_le_mul_left 2 hn
        calc 2 * (r₁ * N n) + 2 ≤ 2 * (r₁ * ((r₁ + r₂) * n)) + 2 * n :=
              Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left r₁ hNle)) h2
          _ = (2 * r₁ * (r₁ + r₂) + 2) * n := by ring
      calc (2 * N n + 1) * (2 * (r₁ * N n) + 2)
          ≤ ((2 * (r₁ + r₂) + 1) * n) * ((2 * r₁ * (r₁ + r₂) + 2) * n) := Nat.mul_le_mul hA hB
        _ = C * n ^ 2 := by dsimp only [C]; ring
    exact henc_le.trans (ENat.natCast_le_natCast.mpr hcardI)
  · intro a n
    let M_max := sSup (Set.range (totalCard a n))
    have hM_mem : M_max ∈ Set.range (totalCard a n) :=
      Nat.sSup_mem ⟨totalCard a n 0, 0, rfl⟩
        ⟨(2 * N n + 1) * (2 * (r₁ * N n) + 1), by rintro _ ⟨s, rfl⟩; exact htotal_le a n s⟩
    let sStar := Nat.find hM_mem
    have hsStar_spec : totalCard a n sStar = M_max := Nat.find_spec hM_mem
    have hmax_all : ∀ t : ℕ, totalCard a n t ≤ totalCard a n sStar := fun t ↦ by
      rw [hsStar_spec]
      exact le_csSup ⟨(2 * N n + 1) * (2 * (r₁ * N n) + 1),
        by rintro _ ⟨s, rfl⟩; exact htotal_le a n s⟩ ⟨t, rfl⟩
    have him : ∃ i m : ℕ, i < 2 * N n + 1 ∧ m ≤ 2 * (r₁ * N n) + 1 ∧
        bLen a n i sStar = m ∧ ∀ s' < sStar, bLen a n i s' ≠ m := by
      rcases eq_or_ne sStar 0 with hs0 | hne0
      · refine ⟨N n, 1, by omega, by omega, ?_, ?_⟩
        · dsimp only [bLen, buckets, N]
          rw [hs0, stageBuckets]
          have hlt : r₁ * n + r₂ < 2 * (r₁ * n + r₂) + 1 := by omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
        · intro s' hs'; omega
      · obtain ⟨s₀, hs₀⟩ := Nat.exists_eq_succ_of_ne_zero hne0
        have hlt_tot : totalCard a n s₀ < totalCard a n sStar := by
          have hle := htotal_mono a n s₀ sStar (by omega)
          have hne : totalCard a n s₀ ≠ totalCard a n sStar := by
            intro heq
            exact Nat.find_min hM_mem (m := s₀) (by omega) (heq.trans hsStar_spec)
          exact lt_of_le_of_ne hle hne
        have hex_i : ∃ i ∈ List.range (2 * N n + 1), bLen a n i s₀ < bLen a n i sStar := by
          by_contra! hle
          have hsum_le : totalCard a n sStar ≤ totalCard a n s₀ := by
            dsimp only [totalCard]
            exact List.sum_le_sum fun i hi ↦ hle i hi
          omega
        obtain ⟨i, hi_mem, hi_lt⟩ := hex_i
        refine ⟨i, bLen a n i sStar, List.mem_range.mp hi_mem, hlen_le a n sStar i, rfl,
          fun s' hs' heq ↦ ?_⟩
        have hs'le : s' ≤ s₀ := by omega
        have hm := hbLen_mono a n i s' s₀ hs'le
        omega
    obtain ⟨i, m, hi, hm, hlen_i, hmin_i⟩ := him
    have hbucket_stable : ∀ (j t : ℕ) (x : M), sStar ≤ t →
        j < 2 * N n + 1 →
        x ∈ (buckets a n t).getD j [] →
        x ∈ (buckets a n sStar).getD j [] := by
      intro j t x hst hj hx
      by_contra hnot
      have hlen_lt : bLen a n j sStar < bLen a n j t := by
        have hs1 := stageBuckets_nodup r₁ r₂ checkSucc checkPred a n sStar j
        have hs2 := stageBuckets_nodup r₁ r₂ checkSucc checkPred a n t j
        have hsub : ((buckets a n sStar).getD j []).toFinset ⊂
            ((buckets a n t).getD j []).toFinset := by
          rw [Finset.ssubset_iff_of_subset fun y hy ↦ List.mem_toFinset.mpr
            (mem_stageBuckets_mono hst (List.mem_toFinset.mp hy))]
          exact ⟨x, List.mem_toFinset.mpr hx, fun h ↦ hnot (List.mem_toFinset.mp h)⟩
        have hcard := Finset.card_lt_card hsub
        rwa [List.toFinset_card_of_nodup hs1, List.toFinset_card_of_nodup hs2] at hcard
      have htot_lt : totalCard a n sStar < totalCard a n t := by
        have hle_all : ∀ k ∈ List.range (2 * N n + 1), bLen a n k sStar ≤ bLen a n k t :=
          fun k _ ↦ hbLen_mono a n k sStar t hst
        have hsum_add : totalCard a n sStar + 1 ≤ totalCard a n t := by
          dsimp only [totalCard]
          have hmem : j ∈ List.range (2 * N n + 1) := List.mem_range.mpr hj
          generalize hl : List.range (2 * N n + 1) = l at hmem hle_all ⊢
          clear hl
          induction l with
          | nil => cases hmem
          | cons k ks ih =>
            simp only [List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp hmem with rfl | hks
            · have hsum_ks : (ks.map fun u ↦ bLen a n u sStar).sum ≤
                  (ks.map fun u ↦ bLen a n u t).sum :=
                List.sum_le_sum fun u hu ↦ hle_all u (List.mem_cons_of_mem _ hu)
              omega
            · have hk := hle_all k List.mem_cons_self
              have ih' := ih hks fun u hu ↦ hle_all u (List.mem_cons_of_mem _ hu)
              omega
        exact Nat.lt_of_succ_le hsum_add
      exact absurd (hmax_all t) (not_le_of_gt htot_lt)
    have hpos_in : ∀ k ≤ N n,
        intShift M (k : ℤ) a ∈ (buckets a n sStar).getD (N n + k) [] := by
      intro k hk
      obtain ⟨s_k, hs_k⟩ := hmem_pos a n k hk
      have hs_le : s_k ≤ max sStar s_k := le_max_right _ _
      exact hbucket_stable (N n + k) (max sStar s_k) _ (le_max_left _ _) (by omega)
        (mem_stageBuckets_mono hs_le hs_k)
    have hneg_in : ∀ k ≤ N n,
        intShift M (-(k : ℤ)) a ∈ (buckets a n sStar).getD (N n - k) [] := by
      intro k hk
      obtain ⟨s_k, hs_k⟩ := hmem_neg a n k hk
      have hs_le : s_k ≤ max sStar s_k := le_max_right _ _
      exact hbucket_stable (N n - k) (max sStar s_k) _ (le_max_left _ _) (by omega)
        (mem_stageBuckets_mono hs_le hs_k)
    let U := (buckets a n sStar).flatten
    have hnhd_U : ∀ x ∈ nhd M (N n) a, x ∈ U := by
      intro x hx
      obtain ⟨k, hk1, hk2, rfl⟩ := mem_nhd_iff_exists.mp hx
      have hmemB : ∃ j, intShift M k a ∈ (buckets a n sStar).getD j [] := by
        cases k with
        | ofNat m =>
          rw [Int.ofNat_eq_natCast] at hk1 hk2 ⊢
          exact ⟨N n + m, hpos_in m (by omega)⟩
        | negSucc m =>
          refine ⟨N n - (m + 1), ?_⟩
          have h1 : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := rfl
          rw [h1]
          exact hneg_in (m + 1) (by omega)
      obtain ⟨j, hjB⟩ := hmemB
      have hj_lt : j < (buckets a n sStar).length := by
        by_contra hnot
        have hnone : (buckets a n sStar)[j]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hnot)
        simp [List.getD_eq_getElem?_getD, hnone] at hjB
      rw [List.mem_flatten]
      refine ⟨(buckets a n sStar).getD j [], ?_, hjB⟩
      have hget : (buckets a n sStar).getD j [] = (buckets a n sStar)[j] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]
      rw [hget]
      exact List.getElem_mem hj_lt
    have hU_close : ∀ (x : M), chainDist M a x ≤ ((r₁ * n : ℕ) : ℕ∞) →
        ∀ z ∈ nhd M r₂ x, z ∈ U := by
      intro x hx z hz
      exact hnhd_U z (nhd_subset_nhd_of_chainDist_le hx hz)
    have hneg_correct : ∀ m ≤ n,
        (Nat.rec (motive := fun _ ↦ M × List M) (a, [])
          (phase2NegStep (N n) algS a (buckets a n sStar) U) m) =
        (intShift M (-(m : ℤ)) a,
          (List.range m).reverse.map fun t ↦ intShift M (-((t + 1 : ℕ) : ℤ)) a) := by
      intro m hm
      induction m with
      | zero => simp
      | succ k ih =>
        obtain ⟨ih1, ih2⟩ := Prod.mk.inj (ih (Nat.le_of_succ_le hm))
        change phase2NegStep (N n) algS a (buckets a n sStar) U k _ = _
        dsimp only [phase2NegStep]
        rw [ih1, ih2]
        have hkN : k + 1 ≤ N n := by
          calc k + 1 ≤ n := hm
            _ = 1 * n := (one_mul n).symm
            _ ≤ r₁ * n := Nat.mul_le_mul_right n hr₁_ge1
            _ ≤ r₁ * n + r₂ := Nat.le_add_right _ _
        let target := intShift M (-((k + 1 : ℕ) : ℤ)) a
        have hmem_t : target ∈ (buckets a n sStar).getD (N n - (k + 1)) [] :=
          hneg_in (k + 1) hkN
        have hcur_dist : chainDist M a (intShift M (-(k : ℤ)) a) ≤ ((r₁ * n : ℕ) : ℕ∞) := by
          rw [chainDist_intShift_right, Int.natAbs_neg, Int.natAbs_natCast, Nat.cast_le]
          calc k ≤ n := Nat.le_of_succ_le hm
            _ = 1 * n := (one_mul n).symm
            _ ≤ r₁ * n := Nat.mul_le_mul_right n hr₁_ge1
        have hS_iff : ∀ b ∈ (buckets a n sStar).getD (N n - (k + 1)) [],
            algS (![b, intShift M (-(k : ℤ)) a], U) = true ↔ b = target := by
          intro b hb
          have hb_dist : chainDist M a b ≤ ((r₁ * n : ℕ) : ℕ∞) := by
            have hdb := hdist a n sStar (N n - (k + 1)) b hb
            have habs : Int.natAbs (((N n - (k + 1) : ℕ) : ℤ) - N n) = k + 1 := by omega
            rw [habs] at hdb
            exact hdb.trans (Nat.cast_le.mpr (Nat.mul_le_mul_left r₁ hm))
          have hU_b : ∀ j : Fin 2, ∀ z ∈ nhd M r₂ (![b, intShift M (-(k : ℤ)) a] j), z ∈ U := by
            intro j z hz
            fin_cases j
            · exact hU_close b hb_dist z hz
            · exact hU_close (intShift M (-(k : ℤ)) a) hcur_dist z hz
          rw [halgS_iff ![b, intShift M (-(k : ℤ)) a] U hU_b, realize_succDefFormula_iff]
          constructor
          · intro hs
            have hpred := congrArg (predFn M) hs
            rw [predFn_succFn, predFn_intShift] at hpred
            refine hpred.trans ?_
            dsimp only [target]
            congr 1; omega
          · rintro rfl
            rw [succFn_intShift]
            congr 1; omega
        have hfind : (((buckets a n sStar).getD (N n - (k + 1)) []).find?
            fun b ↦ algS (![b, intShift M (-(k : ℤ)) a], U)).getD a = target :=
          find?_getD_eq_of_unique hmem_t ((hS_iff target hmem_t).mpr rfl)
            fun b hb halg ↦ (hS_iff b hb).mp halg
        rw [hfind]
        refine Prod.ext rfl ?_
        rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.map_cons]
    have hpos_correct : ∀ m ≤ n,
        (Nat.rec (motive := fun _ ↦ M × List M) (a, [a])
          (phase2PosStep (N n) algS a (buckets a n sStar) U) m) =
        (intShift M (m : ℤ) a,
          ((List.range (m + 1)).reverse.map fun (t : ℕ) ↦ intShift M (t : ℤ) a)) := by
      intro m hm
      induction m with
      | zero => simp
      | succ k ih =>
        obtain ⟨ih1, ih2⟩ := Prod.mk.inj (ih (Nat.le_of_succ_le hm))
        change phase2PosStep (N n) algS a (buckets a n sStar) U k _ = _
        dsimp only [phase2PosStep]
        rw [ih1, ih2]
        have hkN : k + 1 ≤ N n := by
          calc k + 1 ≤ n := hm
            _ = 1 * n := (one_mul n).symm
            _ ≤ r₁ * n := Nat.mul_le_mul_right n hr₁_ge1
            _ ≤ r₁ * n + r₂ := Nat.le_add_right _ _
        let target := intShift M ((k + 1 : ℕ) : ℤ) a
        have hmem_t : target ∈ (buckets a n sStar).getD (N n + k + 1) [] := by
          dsimp only [target]
          simpa [Nat.add_assoc, Nat.cast_add, Nat.cast_one] using hpos_in (k + 1) hkN
        have hcur_dist : chainDist M a (intShift M (k : ℤ) a) ≤ ((r₁ * n : ℕ) : ℕ∞) := by
          rw [chainDist_intShift_right, Int.natAbs_natCast, Nat.cast_le]
          calc k ≤ n := Nat.le_of_succ_le hm
            _ = 1 * n := (one_mul n).symm
            _ ≤ r₁ * n := Nat.mul_le_mul_right n hr₁_ge1
        have hS_iff : ∀ b ∈ (buckets a n sStar).getD (N n + k + 1) [],
            algS (![intShift M (k : ℤ) a, b], U) = true ↔ b = target := by
          intro b hb
          have hb_dist : chainDist M a b ≤ ((r₁ * n : ℕ) : ℕ∞) := by
            have hdb := hdist a n sStar (N n + k + 1) b hb
            have habs : Int.natAbs (((N n + k + 1 : ℕ) : ℤ) - N n) = k + 1 := by omega
            rw [habs] at hdb
            exact hdb.trans (Nat.cast_le.mpr (Nat.mul_le_mul_left r₁ hm))
          have hU_b : ∀ j : Fin 2, ∀ z ∈ nhd M r₂ (![intShift M (k : ℤ) a, b] j), z ∈ U := by
            intro j z hz
            fin_cases j
            · exact hU_close (intShift M (k : ℤ) a) hcur_dist z hz
            · exact hU_close b hb_dist z hz
          rw [halgS_iff ![intShift M (k : ℤ) a, b] U hU_b, realize_succDefFormula_iff]
          constructor
          · intro hs
            rw [← hs, succFn_intShift]; rfl
          · rintro rfl
            rw [succFn_intShift]; rfl
        have hfind : (((buckets a n sStar).getD (N n + k + 1) []).find?
            fun b ↦ algS (![intShift M (k : ℤ) a, b], U)).getD a = target :=
          find?_getD_eq_of_unique hmem_t ((hS_iff target hmem_t).mpr rfl)
            fun b hb halg ↦ (hS_iff b hb).mp halg
        rw [hfind]
        refine Prod.ext rfl ?_
        rw [List.range_succ (n := k + 1), List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.map_cons]
    have hseq_eq : phase2Seq r₁ r₂ algS a n (buckets a n sStar) =
        (List.range (2 * n + 1)).map fun (j : ℕ) ↦ intShift M ((j : ℤ) - (n : ℤ)) a := by
      dsimp only [phase2Seq]
      rw [(Prod.mk.inj (hneg_correct n le_rfl)).2, (Prod.mk.inj (hpos_correct n le_rfl)).2,
        ← List.map_reverse, List.reverse_reverse]
      refine List.ext_getElem (by simp; omega) fun j hj₁ hj₂ ↦ ?_
      simp only [List.length_map, List.length_range] at hj₂
      by_cases hjn : j < n
      · have hlen_neg : ((List.range n).reverse.map fun t ↦
            intShift M (-((t + 1 : ℕ) : ℤ)) a).length = n := by simp
        rw [List.getElem_append_left (by omega), List.getElem_map, List.getElem_map,
          List.getElem_range]
        have hrev : (List.range n).reverse[j]'(by simp [hjn]) = n - 1 - j := by
          rw [List.getElem_reverse]; simp [List.getElem_range]
        rw [hrev]
        congr 1; omega
      · have hlen_neg : ((List.range n).reverse.map fun t ↦
            intShift M (-((t + 1 : ℕ) : ℤ)) a).length = n := by simp
        rw [List.getElem_append_right (by omega), List.getElem_map, List.getElem_map,
          List.getElem_range, List.getElem_range]
        congr 1; omega
    refine ⟨Nat.pair i (Nat.pair m sStar), ?_⟩
    dsimp only [Q, isHit]
    simp only [Nat.unpair_pair, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨hi, hm⟩, hlen_i⟩, ?_⟩, hseq_eq.symm⟩
    rw [List.all_eq_true]
    intro s' hs'
    simp [hmin_i s' (List.mem_range.mp hs')]

/-- **Guessing algorithm for neighborhoods**: there exists a constant `C`
and a `(structureOracleSet L' M)`-c.e. relation `P ((a, n), σ)` enumerating at most `C * n ^ 2`
candidate sequences of length `2 * n + 1` (for `1 ≤ n`), always including the true neighborhood
sequence `a - \underline{n}, ..., a + \underline{n}`. -/
theorem exists_guessingAlg_nhd
    (M : Type*) [L'.Structure M] [M ⊨ T'] [Nonempty M] [Primcodable M] :
    ∃ (P : (M × ℕ) × List M → Prop) (C : ℕ),
      REPredIn (Computability.structureOracleSet L' M) P ∧
      (∀ a n σ, P ((a, n), σ) → σ.length = 2 * n + 1) ∧
      (∀ a n, 1 ≤ n → ({σ : List M | P ((a, n), σ)}).encard ≤ C * n ^ 2) ∧
      (∀ a n, P ((a, n), (List.range (2 * n + 1)).map fun (j : ℕ) ↦
        @intShift M (unprimeStructure h₁ h₂ M) ((j : ℤ) - (n : ℤ)) a)) := by
  obtain ⟨Q, C, hQ_comp, hlen, hcard, hmem⟩ := exists_guessingVerifier_nhd h₁ h₂ M
  exact ⟨fun q ↦ ∃ w : ℕ, Q (q, w), C, hQ_comp.rePredIn_exists_nat,
    fun a n σ ⟨w, hw⟩ ↦ hlen a n σ w hw, hcard, hmem⟩

end NeighborhoodGuessing

/-! ### 4. Predicate-$A$ Guessing Algorithm and Guessability -/

section ModelPathGuessing

variable {L' : Language.{u₁, v₁}} {L'' : Language.{u₂, v₂}}
variable {ι₁ : counterexampleLang →ᴸ L''} {ι₂ : L' →ᴸ L''}
variable {T' : L'.Theory} {T'' : L''.Theory}
variable (h₁ : Theory.IsDefinitionalExtension ι₁ counterexampleTheory T'')
variable (h₂ : Theory.IsDefinitionalExtension ι₂ T' T'')

private lemma exists_guessingAlg_prefix_offset
    (M : Type*) [L'.Structure M] [M ⊨ T'] [Nonempty M] [Primcodable M] (k : ℕ)
    (hk : k ≤ 1) :
    ∃ (P : ℕ × List Bool → Prop) (C : ℕ),
      REPredIn (Computability.structureOracleSet L' M) P ∧
      (∀ n σ, P (n, σ) → σ.length = n + k) ∧
      (∀ n, 1 ≤ n → ({σ : List Bool | P (n, σ)}).encard ≤ C * n ^ 2) ∧
      (∀ n, P (n, Computability.prefixWord (@modelPath M (unprimeStructure h₁ h₂ M)) (n + k))) := by
  let _ : counterexampleLang.Structure M := unprimeStructure h₁ h₂ M
  have _ : M ⊨ counterexampleTheory := unprimeStructure_models h₁ h₂ M
  obtain ⟨Q_nhd, C_nhd, hQ_comp, hQ_len, hQ_card, hQ_mem⟩ := exists_guessingVerifier_nhd h₁ h₂ M
  obtain ⟨r, algA, halgA_comp, halgA_iff⟩ := exists_satisfactionAlg h₁ h₂ M (predADefFormula h₁ h₂)
  let G := Computability.structureOracleSet L' M
  let evalSeq (n : ℕ) (τ : List M) : List Bool :=
    (List.range (n + k)).map fun i ↦ algA (fun _ ↦ τ.getD (n + r + i) (zeroElem M), τ)
  have heval_comp : ComputableIn G (fun q : ℕ × List M ↦ evalSeq q.1 q.2) := by
    have hidx : Primrec fun r₀ : (ℕ × List M) × ℕ ↦ r₀.1.1 + r + r₀.2 :=
      Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.const r))
        Primrec.snd
    have helem : ComputableIn G (fun r₀ : (ℕ × List M) × ℕ ↦
        r₀.1.2.getD (r₀.1.1 + r + r₀.2) (zeroElem M)) :=
      computableIn_listGetD (zeroElem M)
        (Primrec.snd.comp Primrec.fst).computableIn hidx.computableIn
    have htup : ComputableIn G (fun r₀ : (ℕ × List M) × ℕ ↦
        (fun _ : Fin 1 ↦ r₀.1.2.getD (r₀.1.1 + r + r₀.2) (zeroElem M))) :=
      computableIn_finTuple 1 fun _ ↦ helem
    have hstep : ComputableIn G (fun r₀ : (ℕ × List M) × ℕ ↦
        algA (fun _ ↦ r₀.1.2.getD (r₀.1.1 + r + r₀.2) (zeroElem M), r₀.1.2)) :=
      halgA_comp.comp (htup.pair (Primrec.snd.comp Primrec.fst).computableIn)
    have hrange : ComputableIn G (fun q : ℕ × List M ↦ List.range (q.1 + k)) :=
      (Primrec.list_range.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const k))).computableIn
    exact computableIn_listMap hstep hrange
  let checkPair : (ℕ × List Bool) × ℕ → Prop := fun q ↦
    let n := q.1.1; let σ := q.1.2
    let τOpt := Encodable.decode₂ (List M) q.2.unpair.1
    let τ := τOpt.getD []
    τOpt.isSome = true ∧ Q_nhd (((zeroElem M, n + r), τ), q.2.unpair.2) ∧ σ = evalSeq n τ
  have hcheck_comp : ComputablePredIn G checkPair := by
    have hτOpt : Primrec fun q : (ℕ × List Bool) × ℕ ↦ Encodable.decode₂ (List M) q.2.unpair.1 :=
      Primrec.decode₂.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
    have hτ : Primrec fun q : (ℕ × List Bool) × ℕ ↦
        (Encodable.decode₂ (List M) q.2.unpair.1).getD ([] : List M) :=
      Primrec.option_getD.comp hτOpt (Primrec.const [])
    have hp₁ : ComputablePredIn G (fun q : (ℕ × List Bool) × ℕ ↦
        (Encodable.decode₂ (List M) q.2.unpair.1).isSome = true) :=
      computablePredIn_iff.mpr ⟨_, (Primrec.option_isSome.comp hτOpt).computableIn, fun _ ↦ Iff.rfl⟩
    have hp₂ : ComputablePredIn G (fun q : (ℕ × List Bool) × ℕ ↦
        Q_nhd (((zeroElem M, q.1.1 + r),
          (Encodable.decode₂ (List M) q.2.unpair.1).getD []), q.2.unpair.2)) :=
      hQ_comp.preimage <|
        (((ComputableIn.const (zeroElem M)).pair
          ((Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst)
            (Primrec.const r)).computableIn)).pair hτ.computableIn).pair
          (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)).computableIn
    have hev : ComputableIn G (fun q : (ℕ × List Bool) × ℕ ↦
        evalSeq q.1.1 ((Encodable.decode₂ (List M) q.2.unpair.1).getD [])) :=
      heval_comp.comp ((Primrec.fst.comp Primrec.fst).computableIn.pair hτ.computableIn)
    have hp₃ : ComputablePredIn G (fun q : (ℕ × List Bool) × ℕ ↦
        q.1.2 = evalSeq q.1.1 ((Encodable.decode₂ (List M) q.2.unpair.1).getD [])) :=
      computablePredIn_iff.mpr ⟨_,
        (Primrec.beq.comp (Primrec.encode.comp Primrec.fst)
          (Primrec.encode.comp Primrec.snd)).computableIn.comp
          ((Primrec.snd.comp Primrec.fst).computableIn.pair hev),
        fun q ↦ by simp [beq_iff_eq, Encodable.encode_injective.eq_iff]⟩
    exact hp₁.and (hp₂.and hp₃)
  let P : ℕ × List Bool → Prop := fun q ↦ ∃ w : ℕ, checkPair (q, w)
  let C := C_nhd * (1 + r) ^ 2
  refine ⟨P, C, hcheck_comp.rePredIn_exists_nat, ?_, ?_, ?_⟩
  · intro n σ ⟨w, _, _, hσ⟩
    dsimp only at hσ
    rw [hσ]; simp [evalSeq]
  · intro n hn
    let T_n : Set (List M) := {τ : List M | ∃ wN : ℕ, Q_nhd (((zeroElem M, n + r), τ), wN)}
    have hsub : {σ : List Bool | P (n, σ)} ⊆ evalSeq n '' T_n := by
      rintro σ ⟨w, _, hwN, hσ⟩
      exact ⟨_, ⟨w.unpair.2, hwN⟩, hσ.symm⟩
    have hnr_pos : 1 ≤ n + r := by omega
    have hT_card : T_n.encard ≤ (C_nhd * (n + r) ^ 2 : ℕ∞) := hQ_card (zeroElem M) (n + r) hnr_pos
    have hbound : C_nhd * (n + r) ^ 2 ≤ C * n ^ 2 := by
      have hnr_le : n + r ≤ (1 + r) * n := by
        calc n + r ≤ 1 * n + r * n := Nat.add_le_add (by omega) (Nat.le_mul_of_pos_right r hn)
          _ = (1 + r) * n := (Nat.add_mul 1 r n).symm
      calc C_nhd * (n + r) ^ 2 ≤ C_nhd * ((1 + r) * n) ^ 2 :=
            Nat.mul_le_mul_left C_nhd (Nat.pow_le_pow_left hnr_le 2)
        _ = C * n ^ 2 := by dsimp only [C]; ring
    exact (Set.encard_mono hsub).trans ((Set.encard_image_le (evalSeq n) T_n).trans
      (hT_card.trans (ENat.natCast_le_natCast.mpr hbound)))
  · intro n
    let τ : List M := (List.range (2 * (n + r) + 1)).map fun (j : ℕ) ↦
      intShift M ((j : ℤ) - ((n + r : ℕ) : ℤ)) (zeroElem M)
    obtain ⟨wN, hwN⟩ := hQ_mem (zeroElem M) (n + r)
    refine ⟨Nat.pair (Encodable.encode τ) wN, ?_, ?_, ?_⟩
    · simp [Nat.unpair_pair, Encodable.decode₂_encode]
    · simp only [Nat.unpair_pair, Encodable.decode₂_encode, Option.getD_some]; exact hwN
    · rw [Nat.unpair_pair, Encodable.decode₂_encode, Option.getD_some]
      refine Computability.prefixWord_eq_iff.mpr ⟨by simp [evalSeq], fun i hi ↦ ?_⟩
      simp only [evalSeq, List.length_map, List.length_range] at hi
      simp only [evalSeq, List.getElem_map, List.getElem_range]
      have hτ_len : τ.length = 2 * (n + r) + 1 := by simp [τ]
      have hget : τ.getD (n + r + i) (zeroElem M) = intElem M (i : ℤ) := by
        have hlt : n + r + i < τ.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        dsimp only [τ]
        rw [List.getElem_map, List.getElem_range, intElem_def]
        congr 1; omega
      have hU : ∀ (j : Fin 1), ∀ z ∈ nhd M r ((fun _ ↦ τ.getD (n + r + i) (zeroElem M)) j),
          z ∈ τ := by
        intro _ z hz
        rw [hget] at hz
        obtain ⟨d, hd1, hd2, rfl⟩ := mem_nhd_iff_exists.mp hz
        let j : ℕ := Int.toNat ((n + r : ℤ) + (i : ℤ) + d)
        have hj : j < 2 * (n + r) + 1 := by omega
        have hj_eq : ((j : ℤ) - ((n + r : ℕ) : ℤ)) = (i : ℤ) + d := by omega
        dsimp only [τ]
        rw [List.mem_map]
        refine ⟨j, List.mem_range.mpr hj, ?_⟩
        rw [hj_eq, intElem_def, add_comm (i : ℤ) d, intShift_add]
      have hiff : algA (fun _ ↦ τ.getD (n + r + i) (zeroElem M), τ) = true ↔
          modelPath M i = true := by
        rw [halgA_iff (fun _ ↦ τ.getD (n + r + i) (zeroElem M)) τ hU]
        have htup : (fun _ : Fin 1 ↦ τ.getD (n + r + i) (zeroElem M)) = ![intElem M (i : ℤ)] :=
          funext (Fin.forall_fin_one.mpr hget)
        rw [htup, realize_predADefFormula_iff h₁ h₂ M (intElem M (i : ℤ)), modelPath_eq_true_iff]
      cases hmp : modelPath M i
      · refine (Bool.eq_false_iff.mpr fun ht ↦ ?_).symm
        simp [hiff.mp ht] at hmp
      · exact (hiff.mpr hmp).symm

/-- **Guessing algorithm for $A$**: there exist a constant `C` and a
`(structureOracleSet L' M)`-c.e. relation `P (n, σ)` enumerating at most `C * n ^ 2` candidate
boolean lists of length `n + 1` (for `1 ≤ n`), always including
$\llbracket A(\underline{0})\rrbracket^M, \ldots, \llbracket A(\underline{n})\rrbracket^M$. -/
theorem exists_guessingAlg_modelPath
    (M : Type*) [L'.Structure M] [M ⊨ T'] [Nonempty M] [Primcodable M] :
    ∃ (P : ℕ × List Bool → Prop) (C : ℕ),
      REPredIn (Computability.structureOracleSet L' M) P ∧
      (∀ n σ, P (n, σ) → σ.length = n + 1) ∧
      (∀ n, 1 ≤ n → ({σ : List Bool | P (n, σ)}).encard ≤ C * n ^ 2) ∧
      (∀ n, P (n, Computability.prefixWord (@modelPath M (unprimeStructure h₁ h₂ M)) (n + 1))) :=
  exists_guessingAlg_prefix_offset h₁ h₂ M 1 le_rfl

/-- The path `@modelPath M (unprimeStructure h₁ h₂ M)` is guessable relative to
`Computability.structureOracleSet L' M`. -/
theorem isGuessableIn_modelPath
    (M : Type*) [L'.Structure M] [M ⊨ T'] [Nonempty M] [Primcodable M] :
    Computability.IsGuessableIn (Computability.structureOracleSet L' M)
      (@modelPath M (unprimeStructure h₁ h₂ M)) := by
  simpa [Computability.isGuessableIn_iff] using
    exists_guessingAlg_prefix_offset h₁ h₂ M 0 (Nat.zero_le 1)

end ModelPathGuessing

end Papers.arxiv_2309_11598
