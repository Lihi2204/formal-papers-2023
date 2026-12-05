module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexey Semenov, Alexander Shen, Nikolay
Vereshchagin, "Kolmogorov's Last Discovery? (Kolmogorov and algorithmic statistics)",
arXiv:2303.13185 (v1), https://arxiv.org/abs/2303.13185. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Computability.KolmogorovComplexity.Kraft
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.Computability.KolmogorovComplexity.Symmetry
import TauCeti.Computability.Primrec.Bitwise

/-!
# Finite-Set Models, Two-Part Descriptions, and Deficiencies

This module formalizes canonical binary encodings of finite sets of binary words, plain and
prefix-free two-part description bounds, and optimality and randomness deficiencies from Section 2
(*Двухчастные описания и структурная функция Колмогорова*, `\label{sec:structure}`, compiled
lines 208–438) and Section 3 of Semenov, Shen, and Vereshchagin, *Kolmogorov's Last Discovery?
(Kolmogorov and algorithmic statistics)* (`arXiv:2303.13185v1`).

## Main declarations & source correspondence (`arXiv:2303.13185v1`, Sections 2–3)

- **Canonical lexicographical encoding of `Finset (List Bool)`**:
  `Papers.«arxiv-2303.13185».finsetSortedList`,
  `Papers.«arxiv-2303.13185».finsetListBoolEquivSorted`,
  `Papers.«arxiv-2303.13185».primrec_finsetSortedList`,
  `Papers.«arxiv-2303.13185».encodeSortedList`, `Papers.«arxiv-2303.13185».decodeSortedList`,
  `Papers.«arxiv-2303.13185».encodeFinset`, `Papers.«arxiv-2303.13185».decodeFinset`,
  `Papers.«arxiv-2303.13185».plainComplexitySet`,
  `Papers.«arxiv-2303.13185».prefixComplexitySet`,
  `Papers.«arxiv-2303.13185».finite_plainComplexitySet_le`,
  `Papers.«arxiv-2303.13185».card_plainComplexitySet_le`.
- **Two-part descriptions, calibrations, and deficiencies**:
  `Papers.«arxiv-2303.13185».prefixComplexity_le_twoPart`,
  `Papers.«arxiv-2303.13185».plainComplexity_le_twoPart`,
  `Papers.«arxiv-2303.13185».plainComplexityCond_le_clog_card`,
  `Papers.«arxiv-2303.13185».plainComplexitySet_singleton_bounds`,
  `Papers.«arxiv-2303.13185».singletonModelOverhead`,
  `Papers.«arxiv-2303.13185».plainComplexitySet_stringsOfLength_le`,
  `Papers.«arxiv-2303.13185».optDeficiency`, `Papers.«arxiv-2303.13185».randDeficiency`,
  `Papers.«arxiv-2303.13185».exists_neg_le_randDeficiency`,
  `Papers.«arxiv-2303.13185».exists_neg_le_optDeficiency`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_13185

open Computability

section FinsetEncoding

private lemma primrec_nat_bits : Primrec Nat.bits := by
  let step (prev : List (List Bool)) : List Bool :=
    if prev.length = 0 then []
    else decide (prev.length % 2 = 1) :: prev.getD (prev.length / 2) []
  have hlen : Primrec (List.length : List (List Bool) → ℕ) := Primrec.list_length
  have hmod : Primrec (fun prev : List (List Bool) ↦ decide (prev.length % 2 = 1)) :=
    (Primrec.eq.comp (Primrec.nat_mod.comp hlen (Primrec.const 2)) (Primrec.const 1)).decide
  have hstep : Primrec step :=
    Primrec.ite (Primrec.eq.comp hlen (Primrec.const 0)) (Primrec.const [])
      (Primrec.list_cons.comp hmod ((Primrec.list_getD ([] : List Bool)).comp Primrec.id
        (Primrec.nat_div.comp hlen (Primrec.const 2))))
  have hf : Primrec₂ (fun (_ : Unit) (n : ℕ) ↦ n.bits) := by
    refine Primrec.nat_strong_rec (fun _ n ↦ n.bits)
      ((Primrec.option_some.comp (hstep.comp Primrec.snd)).to₂) fun _ n ↦ ?_
    rw [Option.some.injEq]; dsimp only [step]; rw [List.length_map, List.length_range]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [hn, ↓reduceIte]
      have hdiv : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hdiv]
      dsimp only [Option.map_some, Option.getD_some]
      have hbit_eq : Nat.bit (decide (n % 2 = 1)) (n / 2) = n := by
        cases hd : decide (n % 2 = 1)
        · simp only [decide_eq_false_iff_not] at hd; simp only [Nat.bit, Bool.cond_false]; omega
        · simp only [decide_eq_true_eq] at hd; simp only [Nat.bit, Bool.cond_true]; omega
      have hzero : n / 2 = 0 → decide (n % 2 = 1) = true := fun _ ↦ by
        simp only [decide_eq_true_eq]; omega
      conv_rhs => rw [← hbit_eq, Nat.bits_append_bit (n / 2) (decide (n % 2 = 1)) hzero]
  exact hf.comp (Primrec.const ()) Primrec.id

private def lexLtAt (u v : List Bool) (i : ℕ) : Prop :=
  u.take i = v.take i ∧ (u[i]? = none ∨ (u[i]? = some false ∧ v[i]? = some true))

private lemma lex_lt_iff_exists_lexLtAt (u v : List Bool) :
    u < v ↔ ∃ i < v.length, lexLtAt u v i := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => change List.Lex (· < ·) [] [] ↔ _; simp
    | cons b vs =>
      change List.Lex (· < ·) [] (b :: vs) ↔ _
      exact ⟨fun _ ↦ ⟨0, Nat.succ_pos _, by simp [lexLtAt]⟩, fun _ ↦ List.Lex.nil⟩
  | cons a us ih =>
    cases v with
    | nil => change List.Lex (· < ·) (a :: us) [] ↔ _; simp
    | cons b vs =>
      change List.Lex (· < ·) (a :: us) (b :: vs) ↔ _
      refine ⟨fun h ↦ ?_, ?_⟩
      · cases h with
        | rel hab =>
          cases a <;> cases b
          · cases hab
          · exact ⟨0, Nat.succ_pos _, by simp [lexLtAt]⟩
          · cases hab
          · cases hab
        | cons hus =>
          obtain ⟨j, hj, hlex⟩ := (ih vs).mp hus
          exact ⟨j + 1, Nat.succ_lt_succ hj, by simpa [lexLtAt] using hlex⟩
      · rintro ⟨_ | j, hi, hlex⟩
        · simp only [lexLtAt, List.take_zero, List.getElem?_cons_zero, Option.some.injEq,
            reduceCtorEq, false_or, true_and] at hlex
          rcases hlex with ⟨rfl, rfl⟩; exact List.Lex.rel (by decide)
        · simp only [lexLtAt, List.take_succ_cons, List.cons.injEq, List.getElem?_cons_succ] at hlex
          rcases hlex with ⟨⟨rfl, htake⟩, hbit⟩
          exact List.Lex.cons ((ih vs).mpr ⟨j, Nat.lt_of_succ_lt_succ hi, htake, hbit⟩)

private lemma primrecRel_listBool_lt : PrimrecRel ((· < ·) : List Bool → List Bool → Prop) := by
  have hu : Primrec (fun p : ℕ × (List Bool × List Bool) ↦ p.2.1) := Primrec.fst.comp Primrec.snd
  have hv : Primrec (fun p : ℕ × (List Bool × List Bool) ↦ p.2.2) := Primrec.snd.comp Primrec.snd
  have hui := Primrec.list_getElem?.comp hu Primrec.fst
  have hvi := Primrec.list_getElem?.comp hv Primrec.fst
  have hR : PrimrecRel (fun (i : ℕ) (uv : List Bool × List Bool) ↦ lexLtAt uv.1 uv.2 i) :=
    (Primrec.eq.comp (Primrec.list_take.comp Primrec.fst hu)
      (Primrec.list_take.comp Primrec.fst hv)).and
      ((Primrec.eq.comp hui (Primrec.const none)).or
        ((Primrec.eq.comp hui (Primrec.const (some false))).and
          (Primrec.eq.comp hvi (Primrec.const (some true)))))
  exact ((PrimrecRel.exists_mem_list hR).comp
    (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd)) Primrec.id).of_eq
    fun ⟨u, v⟩ ↦ by simp [lex_lt_iff_exists_lexLtAt]

/-- Testing whether `L : List (List Bool)` is strictly lexicographically increasing is primitive
recursive. -/
theorem primrecPred_pairwise_listBool_lt :
    PrimrecPred (fun L : List (List Bool) ↦ L.Pairwise (· < ·)) := by
  have hrel : PrimrecRel (fun (i : ℕ) (Lj : List (List Bool) × ℕ) ↦
      Lj.1.getD i [] < Lj.1.getD Lj.2 []) :=
    primrecRel_listBool_lt.comp
      ((Primrec.list_getD ([] : List Bool)).comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
      ((Primrec.list_getD ([] : List Bool)).comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd))
  have hinner : PrimrecRel (fun (j : ℕ) (L : List (List Bool)) ↦
      ∀ i ∈ List.range j, L.getD i [] < L.getD j []) :=
    ((PrimrecRel.forall_mem_list hrel).comp
      (Primrec.list_range.comp Primrec.fst) (Primrec.snd.pair Primrec.fst)).of_eq fun _ ↦ Iff.rfl
  have houter : PrimrecPred (fun L : List (List Bool) ↦
      ∀ j ∈ List.range L.length, ∀ i ∈ List.range j, L.getD i [] < L.getD j []) :=
    ((PrimrecRel.forall_mem_list hinner).comp
      (Primrec.list_range.comp Primrec.list_length) Primrec.id).of_eq fun _ ↦ Iff.rfl
  refine houter.of_eq fun L ↦ ?_
  rw [List.pairwise_iff_getElem]; simp only [List.mem_range]
  constructor
  · intro h i j hi hj hij
    simpa [List.getD_eq_getElem?_getD, hi, hj] using h j hj i hij
  · intro h j hj i hi
    have hij : i < L.length := hi.trans hj
    simpa [List.getD_eq_getElem?_getD, hij, hj] using h i j hij hj hi

private lemma pairwise_lt_wordsOfLength (n : ℕ) : (wordsOfLength n).Pairwise (· < ·) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [wordsOfLength_succ, List.pairwise_append]
    refine ⟨List.pairwise_map.mpr (ih.imp fun h ↦ List.Lex.cons h),
      List.pairwise_map.mpr (ih.imp fun h ↦ List.Lex.cons h), fun u hu v hv ↦ ?_⟩
    rw [List.mem_map] at hu hv
    rcases hu with ⟨_, _, rfl⟩; rcases hv with ⟨_, _, rfl⟩
    exact List.Lex.rel (by decide)

/-- Canonical strictly increasing lexicographical list of elements of `S : Finset (List Bool)`. -/
def finsetSortedList (S : Finset (List Bool)) : List (List Bool) := S.sort (· ≤ ·)
lemma finsetSortedList_def (S : Finset (List Bool)) :
    finsetSortedList S = S.sort (· ≤ ·) := by rfl
@[simp, grind =] lemma finsetSortedList_empty : finsetSortedList ∅ = [] := Finset.sort_empty (· ≤ ·)
@[simp, grind =] lemma finsetSortedList_singleton (x : List Bool) : finsetSortedList {x} = [x] :=
  Finset.sort_singleton (· ≤ ·) x
@[simp, grind =] lemma mem_finsetSortedList {S : Finset (List Bool)} {x : List Bool} :
    x ∈ finsetSortedList S ↔ x ∈ S := Finset.mem_sort (· ≤ ·)
@[simp, grind =] lemma length_finsetSortedList (S : Finset (List Bool)) :
    (finsetSortedList S).length = S.card := Finset.length_sort (· ≤ ·)
lemma nodup_finsetSortedList (S : Finset (List Bool)) : (finsetSortedList S).Nodup :=
  S.sort_nodup (· ≤ ·)
lemma pairwise_lt_finsetSortedList (S : Finset (List Bool)) :
    (finsetSortedList S).Pairwise (· < ·) := S.sortedLT_sort.pairwise
@[simp, grind =] lemma toFinset_finsetSortedList (S : Finset (List Bool)) :
    (finsetSortedList S).toFinset = S := S.sort_toFinset (· ≤ ·)
lemma finsetSortedList_injective : Function.Injective finsetSortedList :=
  fun _ _ h ↦ by simpa using congr_arg List.toFinset h

/-- Canonical equivalence between `Finset (List Bool)` and strictly lexicographically increasing
lists of binary words. -/
def finsetListBoolEquivSorted :
    Finset (List Bool) ≃ {L : List (List Bool) // L.Pairwise (· < ·)} where
  toFun S := ⟨finsetSortedList S, pairwise_lt_finsetSortedList S⟩
  invFun L := L.1.toFinset
  left_inv S := toFinset_finsetSortedList S
  right_inv L := Subtype.ext <|
    (List.toFinset_sort (· ≤ ·) (L.2.imp ne_of_lt)).mpr (L.2.imp le_of_lt)

/-- Primitive recursive coding instance on `Finset (List Bool)` induced by its strictly increasing
lexicographical list representation. -/
scoped instance instPrimcodableFinsetListBool :
    Primcodable (Finset (List Bool)) :=
  have : Primcodable {L : List (List Bool) // L.Pairwise (· < ·)} :=
    Primcodable.subtype primrecPred_pairwise_listBool_lt
  Primcodable.ofEquiv {L : List (List Bool) // L.Pairwise (· < ·)} finsetListBoolEquivSorted

/-- The canonical lexicographical sorting map `Papers.«arxiv-2303.13185».finsetSortedList` is
primitive recursive. -/
theorem primrec_finsetSortedList : Primrec finsetSortedList := by
  let _ : Primcodable {L : List (List Bool) // L.Pairwise (· < ·)} :=
    Primcodable.subtype primrecPred_pairwise_listBool_lt
  have h1 : Primrec finsetListBoolEquivSorted := Primrec.encode_iff.mp Primrec.encode
  exact (Primrec.subtype_val (hp := primrecPred_pairwise_listBool_lt)).comp h1

private lemma primrec_decode_bits_guard {α : Type*} [Primcodable α] (P : List Bool → α → Prop)
    [∀ u a, Decidable (P u a)] (hP : PrimrecPred (fun ua : List Bool × α ↦ P ua.1 ua.2)) :
    Primrec (fun u : List Bool ↦
      match Encodable.decode (α := α) (ofBits u) with
      | none => none
      | some a => if P u a then some a else none) := by
  have hbind : Primrec (fun u : List Bool ↦
      (Encodable.decode (α := α) (ofBits u)).bind fun a ↦ if P u a then some a else none) :=
    Primrec.option_bind (Primrec.decode.comp primrec_ofBits)
      (Primrec.ite hP (Primrec.option_some.comp Primrec.snd) (Primrec.const none)).to₂
  exact hbind.of_eq fun u ↦ by rcases Encodable.decode (α := α) (ofBits u) with _ | a <;> rfl

/-- Primitive recursive binary encoding of a list of binary words via `Encodable.encode` and
`Nat.bits`. -/
def encodeSortedList (L : List (List Bool)) : List Bool := (Encodable.encode L).bits
lemma encodeSortedList_def (L : List (List Bool)) :
    encodeSortedList L = (Encodable.encode L).bits := by rfl

/-- The list encoder `Papers.«arxiv-2303.13185».encodeSortedList` is injective. -/
theorem encodeSortedList_injective : Function.Injective encodeSortedList := fun _ _ h ↦
  Encodable.encode_injective (by simpa [encodeSortedList] using congr_arg ofBits h)

/-- The list encoder `Papers.«arxiv-2303.13185».encodeSortedList` is primitive recursive. -/
theorem primrec_encodeSortedList : Primrec encodeSortedList := primrec_nat_bits.comp Primrec.encode

/-- Primitive recursive partial parser for strictly lexicographically increasing lists of binary
words encoded via `Papers.«arxiv-2303.13185».encodeSortedList`. -/
def decodeSortedList (u : List Bool) : Option (List (List Bool)) :=
  match Encodable.decode (α := List (List Bool)) (ofBits u) with
  | none => none
  | some L => if encodeSortedList L = u ∧ L.Pairwise (· < ·) then some L else none
lemma decodeSortedList_def (u : List Bool) :
    decodeSortedList u =
      match Encodable.decode (α := List (List Bool)) (ofBits u) with
      | none => none
      | some L => if encodeSortedList L = u ∧ L.Pairwise (· < ·) then some L else none := by rfl
@[simp, grind =] lemma decodeSortedList_encodeSortedList {L : List (List Bool)}
    (hL : L.Pairwise (· < ·)) : decodeSortedList (encodeSortedList L) = some L := by
  simp [decodeSortedList, encodeSortedList, hL]
lemma decodeSortedList_eq_some_iff {u : List Bool} {L : List (List Bool)} :
    decodeSortedList u = some L ↔ u = encodeSortedList L ∧ L.Pairwise (· < ·) := by
  refine ⟨fun h ↦ ?_, fun ⟨hu, hL⟩ ↦ hu ▸ decodeSortedList_encodeSortedList hL⟩
  simp only [decodeSortedList] at h
  rcases hd : Encodable.decode (α := List (List Bool)) (ofBits u) with _ | L'
  · simp [hd] at h
  · simp only [hd] at h; split_ifs at h with hcond
    simp only [Option.some.injEq] at h; subst h; exact ⟨hcond.1.symm, hcond.2⟩

/-- The partial parser `Papers.«arxiv-2303.13185».decodeSortedList` is primitive recursive. -/
theorem primrec_decodeSortedList : Primrec decodeSortedList :=
  (primrec_decode_bits_guard (fun u L ↦ encodeSortedList L = u ∧ L.Pairwise (· < ·))
    ((Primrec.eq.comp (primrec_encodeSortedList.comp Primrec.snd) Primrec.fst).and
      (primrecPred_pairwise_listBool_lt.comp Primrec.snd))).of_eq fun u ↦ by
    dsimp only [decodeSortedList]
    rcases Encodable.decode (α := List (List Bool)) (ofBits u) with _ | L <;> rfl

/-- Canonical binary encoding of `S : Finset (List Bool)` via
`Papers.«arxiv-2303.13185».finsetSortedList S`. -/
def encodeFinset (S : Finset (List Bool)) : List Bool := encodeSortedList (finsetSortedList S)
lemma encodeFinset_def (S : Finset (List Bool)) :
    encodeFinset S = encodeSortedList (finsetSortedList S) := by rfl
private lemma encodeFinset_toFinset_of_pairwise {L : List (List Bool)} (hL : L.Pairwise (· < ·)) :
    encodeFinset L.toFinset = encodeSortedList L := by
  have hsort : finsetSortedList L.toFinset = L :=
    (List.toFinset_sort (· ≤ ·) (hL.imp ne_of_lt)).mpr (hL.imp le_of_lt)
  rw [encodeFinset_def, hsort]

/-- Partial inverse parser for `Papers.«arxiv-2303.13185».encodeFinset`. -/
def decodeFinset (u : List Bool) : Option (Finset (List Bool)) :=
  (decodeSortedList u).map List.toFinset
lemma decodeFinset_def (u : List Bool) :
    decodeFinset u = (decodeSortedList u).map List.toFinset := by rfl

/-- Decoding `Papers.«arxiv-2303.13185».encodeFinset S` via
`Papers.«arxiv-2303.13185».decodeFinset` recovers `some S`. -/
@[simp, grind =] theorem decodeFinset_encodeFinset (S : Finset (List Bool)) :
    decodeFinset (encodeFinset S) = some S := by
  simp [decodeFinset, encodeFinset, pairwise_lt_finsetSortedList]

/-- `Papers.«arxiv-2303.13185».decodeFinset u` equals `some S` if and only if
`u = encodeFinset S`. -/
theorem decodeFinset_eq_some_iff {u : List Bool} {S : Finset (List Bool)} :
    decodeFinset u = some S ↔ u = encodeFinset S := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact decodeFinset_encodeFinset S⟩
  simp only [decodeFinset, Option.map_eq_some_iff] at h
  obtain ⟨L, hdec, rfl⟩ := h
  obtain ⟨rfl, hpair⟩ := decodeSortedList_eq_some_iff.mp hdec
  exact (encodeFinset_toFinset_of_pairwise hpair).symm

/-- The canonical finite-set encoder `Papers.«arxiv-2303.13185».encodeFinset` is injective. -/
theorem encodeFinset_injective : Function.Injective encodeFinset :=
  fun _ _ h ↦ by simpa using congr_arg decodeFinset h
@[simp, grind =] lemma encodeFinset_inj {S₁ S₂ : Finset (List Bool)} :
    encodeFinset S₁ = encodeFinset S₂ ↔ S₁ = S₂ := encodeFinset_injective.eq_iff

/-- The canonical finite-set encoder `Papers.«arxiv-2303.13185».encodeFinset` is primitive
recursive. -/
theorem primrec_encodeFinset : Primrec encodeFinset :=
  primrec_encodeSortedList.comp primrec_finsetSortedList

/-- The partial finite-set parser `Papers.«arxiv-2303.13185».decodeFinset` is primitive
recursive. -/
theorem primrec_decodeFinset : Primrec decodeFinset := by
  refine Primrec.encode_iff.mp ((Primrec.encode.comp primrec_decodeSortedList).of_eq fun u ↦ ?_)
  rcases h : decodeSortedList u with _ | L
  · simp [decodeFinset, h]
  · obtain ⟨-, hpair⟩ := decodeSortedList_eq_some_iff.mp h
    have hsort : finsetSortedList L.toFinset = L :=
      (List.toFinset_sort (· ≤ ·) (hpair.imp ne_of_lt)).mpr (hpair.imp le_of_lt)
    simp only [decodeFinset, h, Option.map_some, Encodable.encode_some]
    exact congr_arg (fun M ↦ (Encodable.encode M).succ) hsort.symm

/-- Plain Kolmogorov complexity $C(S) := C(\mathrm{encodeFinset}(S))$ of a finite set of words. -/
noncomputable def plainComplexitySet (S : Finset (List Bool)) : ℕ :=
  plainComplexity (encodeFinset S)
lemma plainComplexitySet_def (S : Finset (List Bool)) :
    plainComplexitySet S = plainComplexity (encodeFinset S) := by rfl

/-- Prefix-free Kolmogorov complexity $K(S) := K(\mathrm{encodeFinset}(S))$ of a finite set. -/
noncomputable def prefixComplexitySet (S : Finset (List Bool)) : ℕ :=
  prefixComplexity (encodeFinset S)
lemma prefixComplexitySet_def (S : Finset (List Bool)) :
    prefixComplexitySet S = prefixComplexity (encodeFinset S) := by rfl

/-- Every finite set `S` has strictly positive plain complexity `0 < plainComplexitySet S`. -/
theorem plainComplexitySet_pos (S : Finset (List Bool)) : 0 < plainComplexitySet S := by
  rw [plainComplexitySet_def]
  obtain ⟨p, hlen, hp⟩ := exists_prog_plainComplexity (encodeFinset S)
  exact Nat.pos_of_ne_zero fun h0 ↦
    ne_nil_of_mem_univPlainMachine hp (List.eq_nil_of_length_eq_zero (hlen.trans h0))

private noncomputable def encodeFinsetSublevel (k : ℕ)
    (S : {S : Finset (List Bool) | plainComplexitySet S ≤ k}) :
    {u : List Bool | plainComplexity u < k + 1} := ⟨encodeFinset S.1, Nat.lt_succ_of_le S.2⟩
private lemma encodeFinsetSublevel_injective (k : ℕ) :
    Function.Injective (encodeFinsetSublevel k) :=
  fun _ _ h ↦ Subtype.ext (encodeFinset_injective (Subtype.ext_iff.mp h))

/-- For every complexity budget `k : ℕ`, `{S | plainComplexitySet S ≤ k}` is finite. -/
theorem finite_plainComplexitySet_le (k : ℕ) :
    {S : Finset (List Bool) | plainComplexitySet S ≤ k}.Finite := by
  have : Finite {u : List Bool | plainComplexity u < k + 1} :=
    (finite_plainComplexity_lt (k + 1)).to_subtype
  exact Set.finite_coe_iff.mp
    (Finite.of_injective (encodeFinsetSublevel k) (encodeFinsetSublevel_injective k))

/-- At most `2 ^ (k + 1) - 1` finite sets of binary words have plain complexity at most `k`. -/
theorem card_plainComplexitySet_le (k : ℕ) :
    Nat.card {S : Finset (List Bool) | plainComplexitySet S ≤ k} ≤ 2 ^ (k + 1) - 1 := by
  have : Finite {u : List Bool | plainComplexity u < k + 1} :=
    (finite_plainComplexity_lt (k + 1)).to_subtype
  exact (Nat.card_le_card_of_injective (encodeFinsetSublevel k)
    (encodeFinsetSublevel_injective k)).trans (card_plainComplexity_lt (k + 1))

end FinsetEncoding

section TwoPartAndDeficiency

private lemma plainComplexity_map_le_length {f : List Bool → List Bool} (hf : Primrec f) :
    ∃ c : ℕ, ∀ p : List Bool, plainComplexity (f p) ≤ p.length + c := by
  obtain ⟨c₁, hc₁⟩ := plainComplexity_map_le hf.to_comp
  obtain ⟨c₂, hc₂⟩ := plainComplexity_le_length
  exact ⟨c₁ + c₂, fun p ↦ (hc₁ p).trans (by have := hc₂ p; omega)⟩

private lemma plainComplexity_le_of_post_univPlain {α : Type*} [Primcodable α]
    {parse : List Bool → α × List Bool} (hparse : Primrec parse)
    {combine : α × List Bool → Option (List Bool)} (hcomb : Primrec combine) :
    ∃ c : ℕ, ∀ (p u x : List Bool),
      u ∈ univPlainMachine (parse p).2 [] → combine ((parse p).1, u) = some x →
      plainComplexity x ≤ p.length + c := by
  let M : List Bool → List Bool →. List Bool := fun p _ ↦
    (univPlainMachine (parse p).2 []).bind fun u ↦ Part.ofOption (combine ((parse p).1, u))
  have hM : IsPlainMachine M := by
    have hu : Partrec (fun py : List Bool × List Bool ↦ univPlainMachine (parse py.1).2 []) :=
      Partrec₂.comp (isPlainMachine_iff.mp isPlainMachine_univPlainMachine)
        ((Primrec.snd.comp (hparse.comp Primrec.fst)).to_comp) (Computable.const [])
    have hc : Primrec (fun b : (List Bool × List Bool) × List Bool ↦
        combine ((parse b.1.1).1, b.2)) :=
      hcomb.comp ((Primrec.fst.comp (hparse.comp (Primrec.fst.comp Primrec.fst))).pair Primrec.snd)
    exact isPlainMachine_iff.mpr (Partrec.bind hu hc.to_comp.ofOption.to₂)
  obtain ⟨c, hc⟩ := plainComplexity_le_of_isPlainMachine hM
  exact ⟨c, fun p u x hu hcx ↦ hc p x
    (by simp only [M, Part.mem_bind_iff, Part.mem_ofOption]; exact ⟨u, hu, hcx⟩)⟩

private lemma sortedIdx_lt_and_getElem {S : Finset (List Bool)} {x : List Bool} (hx : x ∈ S) :
    (finsetSortedList S).idxOf x < S.card ∧
      (finsetSortedList S)[(finsetSortedList S).idxOf x]? = some x := by
  have hlt := List.idxOf_lt_length_of_mem (mem_finsetSortedList.mpr hx)
  exact ⟨by simpa using hlt,
    (List.getElem?_eq_getElem hlt).trans (congr_arg some (List.getElem_idxOf hlt))⟩

private lemma length_bits_le_log2_add_two_succ {k n : ℕ} (hkn : k ≤ n) :
    k.bits.length ≤ Nat.log2 (n + 2) + 1 := by
  have h1 := length_bits_le_log2_add_one k
  have h2 : Nat.log2 k ≤ Nat.log2 (n + 2) := by
    simp only [Nat.log2_eq_log_two]; exact Nat.log_mono_right (by omega)
  omega

private lemma primrec_clog_two : Primrec (Nat.clog 2) := by
  have hrel : PrimrecRel (fun k n : ℕ ↦ 2 ^ k < n) :=
    Primrec.nat_lt.comp (Primrec.nat_pow.comp (Primrec.const 2) Primrec.fst) Primrec.snd
  refine (Primrec.list_length.comp
    ((hrel.listFilter.comp Primrec.list_range Primrec.id).of_eq fun _ ↦ rfl)).of_eq fun n ↦ ?_
  have hle : Nat.clog 2 n ≤ n := by
    rcases eq_or_ne n 0 with rfl | _
    · simp
    · exact Nat.clog_le_of_le_pow n.lt_two_pow_self.le
  have htoFin : ((List.range n).filter (fun k ↦ decide (2 ^ k < n))).toFinset =
      Finset.range (Nat.clog 2 n) := by
    ext k; simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
      Finset.mem_range, ← Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]; omega
  have hcard := congr_arg Finset.card htoFin
  rwa [List.card_toFinset, List.dedup_eq_self.mpr (List.nodup_range.filter _),
    Finset.card_range] at hcard

private lemma length_bits_le_clog_of_lt {idx m : ℕ} (h : idx < m) :
    idx.bits.length ≤ Nat.clog 2 m := by
  rcases eq_or_ne idx 0 with rfl | hidx
  · simp
  · have hpow : idx < 2 ^ Nat.clog 2 m := lt_of_lt_of_le h (Nat.le_pow_clog (by decide : 1 < 2) m)
    have hlog_lt := Nat.log_lt_of_lt_pow hidx hpow
    have hbits := length_bits_le_log2_add_one idx
    rw [Nat.log2_eq_log_two] at hbits; omega

private lemma ofBits_padBits_clog_of_lt {idx m : ℕ} (h : idx < m) :
    ofBits (padBits (Nat.clog 2 m) idx) = idx :=
  ofBits_padBits_of_lt (lt_of_lt_of_le h (Nat.le_pow_clog (by decide : 1 < 2) m))

private def twoPartPrefixCombine (q w : List Bool) (o : Option (List (List Bool))) :
    Option (List Bool) :=
  if q <+: w ∧ o.isSome ∧ (w.drop q.length).length = Nat.clog 2 (o.getD []).length then
    (o.getD [])[ofBits (w.drop q.length)]?
  else none

private lemma primrec_twoPartPrefixCombine :
    Primrec (fun a : (List Bool × List Bool) × Option (List (List Bool)) ↦
      twoPartPrefixCombine a.1.1 a.1.2 a.2) := by
  have hq := Primrec.fst.comp (Primrec.fst (α := List Bool × List Bool)
    (β := Option (List (List Bool))))
  have hw := Primrec.snd.comp (Primrec.fst (α := List Bool × List Bool)
    (β := Option (List (List Bool))))
  have ho := Primrec.snd (α := List Bool × List Bool) (β := Option (List (List Bool)))
  have hL := Primrec.option_getD.comp ho (Primrec.const ([] : List (List Bool)))
  have hsuf := Primrec.list_drop.comp (Primrec.list_length.comp hq) hw
  exact Primrec.ite ((List.primrecRel_isPrefix.comp hq hw).and
    ((Primrec.eq.comp (Primrec.option_isSome.comp ho) (Primrec.const true)).and
      (Primrec.eq.comp (Primrec.list_length.comp hsuf)
        (primrec_clog_two.comp (Primrec.list_length.comp hL)))))
    (Primrec.list_getElem?.comp hL (primrec_ofBits.comp hsuf)) (Primrec.const none)

private noncomputable def twoPartPrefixStage (w y : List Bool) (s : ℕ) : Option (List Bool) :=
  twoPartPrefixCombine (stageProg s) w
    ((evalPrefixStage univPrefixCode (stageProg s) y s).bind decodeSortedList)

private noncomputable def twoPartPrefixMachine (w y : List Bool) : Part (List Bool) :=
  Nat.rfindOpt (twoPartPrefixStage w y)

private lemma mem_twoPartPrefixStage_decomp {w y x : List Bool} {s : ℕ}
    (h : x ∈ twoPartPrefixStage w y s) :
    ∃ (q r u : List Bool) (L : List (List Bool)),
      w = q ++ r ∧ u ∈ evalPrefixCode univPrefixCode q y ∧
      decodeSortedList u = some L ∧ r.length = Nat.clog 2 L.length ∧ L[ofBits r]? = some x := by
  simp only [twoPartPrefixStage, twoPartPrefixCombine, Option.mem_def] at h
  split_ifs at h with hcond
  rcases hcond with ⟨⟨r, hr⟩, hs, hlen⟩
  rcases Option.isSome_iff_exists.mp hs with ⟨L, hL⟩
  rcases Option.bind_eq_some_iff.mp hL with ⟨u, hu, hdec⟩
  have hdrop : w.drop (stageProg s).length = r := by rw [← hr, List.drop_left]
  simp only [hL, Option.getD_some, hdrop] at hlen h
  exact ⟨stageProg s, r, u, L, hr.symm, mem_evalPrefixCode_iff.mpr ⟨s, hu⟩, hdec, hlen, h⟩

private lemma isPrefixFreeMachine_twoPartPrefixMachine :
    IsPrefixFreeMachine twoPartPrefixMachine := by
  have hst : Primrec (fun wys : (List Bool × List Bool) × ℕ ↦
      twoPartPrefixStage wys.1.1 wys.1.2 wys.2) :=
    primrec_twoPartPrefixCombine.comp
      (((primrec_stageProg.comp Primrec.snd).pair (Primrec.fst.comp Primrec.fst)).pair
        (Primrec.option_bind ((primrec_evalPrefixStage_stageProg univPrefixCode).comp
          ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
          (primrec_decodeSortedList.comp Primrec.snd).to₂))
  refine isPrefixFreeMachine_iff.mpr ⟨isPlainMachine_iff.mpr (Partrec.rfindOpt hst.to_comp.to₂),
    fun y w₁ hw₁ w₂ hw₂ hpref ↦ ?_⟩
  rcases Part.dom_iff_mem.mp hw₁ with ⟨x₁, hx₁⟩
  rcases Part.dom_iff_mem.mp hw₂ with ⟨x₂, hx₂⟩
  obtain ⟨q₁, r₁, u₁, L₁, rfl, hu₁, hL₁, hr₁, -⟩ :=
    mem_twoPartPrefixStage_decomp (Nat.rfindOpt_spec hx₁).choose_spec
  obtain ⟨q₂, r₂, u₂, L₂, rfl, hu₂, hL₂, hr₂, -⟩ :=
    mem_twoPartPrefixStage_decomp (Nat.rfindOpt_spec hx₂).choose_spec
  obtain rfl : q₁ = q₂ := eq_left_of_append_prefix_dom_evalPrefixCode hu₁.fst hu₂.fst hpref
  obtain rfl : u₁ = u₂ := Part.mem_unique hu₁ hu₂
  rw [hL₁] at hL₂; injection hL₂ with hL_eq; subst hL_eq
  obtain ⟨t, ht⟩ := (List.prefix_append_right_inj q₁).mp hpref
  have ht_nil : t = [] := List.eq_nil_of_length_eq_zero <| by
    have hlen := congr_arg List.length ht; rw [List.length_append, hr₁, hr₂] at hlen; omega
  rw [← ht, ht_nil, List.append_nil]

/-- Exact prefix-free two-part description upper bound:
$K(x) \le K(S) + \lceil \log_2 |S| \rceil + c$ for all `S` and `x ∈ S`. -/
theorem prefixComplexity_le_twoPart :
    ∃ c : ℕ, ∀ S : Finset (List Bool), ∀ x ∈ S,
      prefixComplexity x ≤ prefixComplexitySet S + Nat.clog 2 S.card + c := by
  obtain ⟨c, hc⟩ := prefixComplexity_le_of_isPrefixFreeMachine
    isPrefixFreeMachine_twoPartPrefixMachine
  refine ⟨c, fun S x hx ↦ ?_⟩
  obtain ⟨hidx_card, hget_idx⟩ := sortedIdx_lt_and_getElem hx
  set L := finsetSortedList S
  set r := padBits (Nat.clog 2 S.card) (L.idxOf x)
  obtain ⟨q, hqlen, hq_univ⟩ := exists_prog_prefixComplexity (encodeFinset S)
  have hq : encodeFinset S ∈ evalPrefixCode univPrefixCode q [] := by
    rwa [evalPrefixCode_univPrefixCode]
  obtain ⟨s, hs⟩ := mem_evalPrefixCode_iff.mp hq
  have hr_len : r.length = Nat.clog 2 L.length := by simp [r, L]
  have hget : L[ofBits r]? = some x := by
    simpa [r, ofBits_padBits_clog_of_lt hidx_card] using hget_idx
  have hs_stage : x ∈ twoPartPrefixStage (q ++ r) [] s := by
    have hq_prog := stageProg_eq_of_mem_evalPrefixStage hs
    simp only [twoPartPrefixStage, twoPartPrefixCombine, Option.mem_def] at hs ⊢
    rw [hq_prog, hs, Option.bind_some, encodeFinset_def,
      decodeSortedList_encodeSortedList (pairwise_lt_finsetSortedList S)]
    simp [L, hr_len, hget]
  have hdom : (twoPartPrefixMachine (q ++ r) []).Dom := Nat.rfindOpt_dom.mpr ⟨s, x, hs_stage⟩
  have hmem : x ∈ twoPartPrefixMachine (q ++ r) [] := by
    obtain ⟨q', r', u', L', hw', hu', hdec', -, hget'⟩ :=
      mem_twoPartPrefixStage_decomp (Nat.rfindOpt_spec (Part.get_mem hdom)).choose_spec
    have hpref : q ++ r <+: q' ++ r' := by rw [hw']
    obtain rfl : q = q' := eq_left_of_append_prefix_dom_evalPrefixCode hq.fst hu'.fst hpref
    obtain rfl : encodeFinset S = u' := Part.mem_unique hq hu'
    rw [encodeFinset_def,
      decodeSortedList_encodeSortedList (pairwise_lt_finsetSortedList S)] at hdec'
    have hL_eq : L = L' := Option.some.inj hdec'
    have hr_eq : r = r' := List.append_cancel_left hw'
    rw [← hr_eq, ← hL_eq, hget] at hget'
    have hx_eq : x = Part.get _ hdom := Option.some.inj hget'
    rw [hx_eq]; exact Part.get_mem hdom
  have hle := hc (q ++ r) x hmem
  rw [List.length_append, hqlen, ← prefixComplexitySet_def,
    length_padBits (Nat.clog 2 S.card) (L.idxOf x)] at hle
  omega

/-- Plain two-part description upper bound: $C(x) \le C(S) + \lceil \log_2 |S| \rceil
+ c_1 \lfloor \log_2(\lceil \log_2 |S| \rceil + 2) \rfloor + c_0$ for all `S` and `x ∈ S`. -/
theorem plainComplexity_le_twoPart :
    ∃ c₁ c₀ : ℕ, ∀ S : Finset (List Bool), ∀ x ∈ S,
      plainComplexity x ≤
        plainComplexitySet S + Nat.clog 2 S.card +
          c₁ * Nat.log2 (Nat.clog 2 S.card + 2) + c₀ := by
  let fpair (wr : List Bool × List Bool) : ℕ × List Bool :=
    (ofBits (wr.2.take (ofBits wr.1)), wr.2.drop (ofBits wr.1))
  have hfpair : Primrec fpair :=
    (primrec_ofBits.comp (Primrec.list_take.comp
      (primrec_ofBits.comp Primrec.fst) Primrec.snd)).pair
      (Primrec.list_drop.comp (primrec_ofBits.comp Primrec.fst) Primrec.snd)
  let parse (p : List Bool) : ℕ × List Bool :=
    ((unpairStrings p).map fpair).getD (0, [])
  have hparse : Primrec parse :=
    Primrec.option_getD.comp
      (Primrec.option_map primrec_unpairStrings (hfpair.comp Primrec.snd).to₂)
      (Primrec.const (0, []))
  have hcomb : Primrec (fun iu : ℕ × List Bool ↦
      (decodeSortedList iu.2).bind fun L ↦ L[iu.1]?) :=
    Primrec.option_bind (primrec_decodeSortedList.comp Primrec.snd)
      (Primrec.list_getElem?.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).to₂
  obtain ⟨cM, hcM⟩ := plainComplexity_le_of_post_univPlain hparse hcomb
  refine ⟨2, cM + 3, fun S x hx ↦ ?_⟩
  obtain ⟨hidx_card, hget_idx⟩ := sortedIdx_lt_and_getElem hx
  set w := Nat.clog 2 S.card
  set idx := (finsetSortedList S).idxOf x
  set r := padBits w idx
  set q := minPlainProg (encodeFinset S) []
  set p := pairStrings w.bits (r ++ q)
  have hr_len : r.length = w := length_padBits w idx
  have hp_parse : parse p = (idx, q) := by
    simp only [parse, fpair, p, unpairStrings_pairStrings, Option.map_some, Option.getD_some,
      ofBits_bits, List.take_left' hr_len, List.drop_left' hr_len]
    rw [ofBits_padBits_clog_of_lt hidx_card]
  have hle := hcM p (encodeFinset S) x
    (by rw [hp_parse]; exact mem_univPlainMachine_minPlainProg (encodeFinset S) [])
    (by rw [hp_parse, encodeFinset_def,
      decodeSortedList_encodeSortedList (pairwise_lt_finsetSortedList S), Option.bind_some]
        exact hget_idx)
  have hp_len : p.length = 2 * w.bits.length + w + plainComplexitySet S + 1 := by
    simp only [p, length_pairStrings, List.length_append, hr_len, q, length_minPlainProg,
      plainComplexityCond_nil, plainComplexitySet_def]; omega
  have := length_bits_le_log2_add_two_succ (le_refl w)
  omega

/-- Conditional index complexity bound: $C(x \mid S) \le \lceil \log_2 |S| \rceil + c$ for
`x ∈ S`. -/
theorem plainComplexityCond_le_clog_card :
    ∃ c : ℕ, ∀ S : Finset (List Bool), ∀ x ∈ S,
      plainComplexityCond x (encodeFinset S) ≤ Nat.clog 2 S.card + c := by
  have hprim : Primrec (fun py : List Bool × List Bool ↦
      (decodeSortedList py.2).bind fun L ↦ L[ofBits py.1]?) :=
    Primrec.option_bind (primrec_decodeSortedList.comp Primrec.snd)
      (Primrec.list_getElem?.comp Primrec.snd
        (primrec_ofBits.comp (Primrec.fst.comp Primrec.fst))).to₂
  let M : List Bool → List Bool →. List Bool :=
    fun p y ↦ Part.ofOption ((decodeSortedList y).bind fun L ↦ L[ofBits p]?)
  obtain ⟨c, hc⟩ := plainComplexityCond_le_of_isPlainMachine
    (M := M) (isPlainMachine_iff.mpr hprim.to_comp.ofOption.to₂)
  refine ⟨c, fun S x hx ↦ ?_⟩
  obtain ⟨hidx_card, hget_idx⟩ := sortedIdx_lt_and_getElem hx
  set idx := (finsetSortedList S).idxOf x
  have hle := hc idx.bits x (encodeFinset S) <| by
    rw [Part.mem_ofOption, encodeFinset_def,
      decodeSortedList_encodeSortedList (pairwise_lt_finsetSortedList S), Option.bind_some,
      ofBits_bits]
    exact hget_idx
  have := length_bits_le_clog_of_lt hidx_card
  omega

/-- Singleton model calibration: `plainComplexitySet {x}` agrees with `plainComplexity x` up to a
uniform additive constant. -/
theorem plainComplexitySet_singleton_bounds :
    ∃ c : ℕ, ∀ x : List Bool,
      plainComplexitySet {x} ≤ plainComplexity x + c ∧
        plainComplexity x ≤ plainComplexitySet {x} + c := by
  have hf : Computable (fun x : List Bool ↦ encodeFinset {x}) :=
    ((primrec_encodeSortedList.comp
      (Primrec.list_cons.comp Primrec.id (Primrec.const []))).of_eq
      fun x ↦ by simp [encodeFinset_def]).to_comp
  have hg : Computable (fun u : List Bool ↦ (((decodeSortedList u).getD [])[0]?).getD []) :=
    (Primrec.option_getD.comp
      (Primrec.list_getElem?.comp
        (Primrec.option_getD.comp primrec_decodeSortedList (Primrec.const ([] : List (List Bool))))
        (Primrec.const 0)) (Primrec.const ([] : List Bool))).to_comp
  obtain ⟨c₁, hc₁⟩ := plainComplexity_map_le hf
  obtain ⟨c₂, hc₂⟩ := plainComplexity_map_le hg
  refine ⟨max c₁ c₂, fun x ↦ ⟨?_, ?_⟩⟩
  · have h1 := hc₁ x; rw [← plainComplexitySet_def] at h1; omega
  · have h2 := hc₂ (encodeFinset {x})
    have hdec : (((decodeSortedList (encodeFinset {x})).getD [])[0]?).getD [] = x := by
      simp [encodeFinset_def]
    rw [hdec, ← plainComplexitySet_def] at h2; omega

/-- Chosen uniform additive overhead constant witnessing `plainComplexitySet_singleton_bounds`. -/
noncomputable def singletonModelOverhead : ℕ := Classical.choose plainComplexitySet_singleton_bounds

/-- Upper bound `plainComplexitySet {x} ≤ plainComplexity x + singletonModelOverhead`. -/
theorem plainComplexitySet_singleton_le (x : List Bool) :
    plainComplexitySet {x} ≤ plainComplexity x + singletonModelOverhead :=
  (Classical.choose_spec plainComplexitySet_singleton_bounds x).1

/-- Upper bound `plainComplexity x ≤ plainComplexitySet {x} + singletonModelOverhead`. -/
theorem plainComplexity_le_singleton (x : List Bool) :
    plainComplexity x ≤ plainComplexitySet {x} + singletonModelOverhead :=
  (Classical.choose_spec plainComplexitySet_singleton_bounds x).2

/-- Full level model bound: `plainComplexitySet (stringsOfLength n) ≤ Nat.log2 n + O(1)`. -/
theorem plainComplexitySet_stringsOfLength_le :
    ∃ c : ℕ, ∀ n : ℕ, plainComplexitySet (stringsOfLength n) ≤ Nat.log2 n + c := by
  obtain ⟨c, hc⟩ := plainComplexity_map_le_length
    (primrec_encodeSortedList.comp (primrec_wordsOfLength.comp primrec_ofBits))
  refine ⟨c + 1, fun n ↦ ?_⟩
  have hle := hc n.bits
  have heq : encodeSortedList (wordsOfLength n) = encodeFinset (stringsOfLength n) := by
    rw [← toFinset_wordsOfLength, encodeFinset_toFinset_of_pairwise (pairwise_lt_wordsOfLength n)]
  simp only [ofBits_bits, heq, ← plainComplexitySet_def] at hle
  have := length_bits_le_log2_add_one n; omega

/-- Optimality deficiency $\delta(x \mid S) := C(S) + \log_2 |S| - C(x)$ of a two-part
description. -/
noncomputable def optDeficiency (x : List Bool) (S : Finset (List Bool)) : ℝ :=
  (plainComplexitySet S : ℝ) + Real.logb 2 S.card - (plainComplexity x : ℝ)
lemma optDeficiency_def (x : List Bool) (S : Finset (List Bool)) :
    optDeficiency x S =
      (plainComplexitySet S : ℝ) + Real.logb 2 S.card - (plainComplexity x : ℝ) := by rfl

/-- Randomness deficiency $d(x \mid S) := \log_2 |S| - C(x \mid S)$ of `x` with respect to `S`. -/
noncomputable def randDeficiency (x : List Bool) (S : Finset (List Bool)) : ℝ :=
  Real.logb 2 S.card - (plainComplexityCond x (encodeFinset S) : ℝ)
lemma randDeficiency_def (x : List Bool) (S : Finset (List Bool)) :
    randDeficiency x S =
      Real.logb 2 S.card - (plainComplexityCond x (encodeFinset S) : ℝ) := by rfl

private lemma nat_clog_two_le_logb_add_one {m : ℕ} (hm : 1 ≤ m) :
    (Nat.clog 2 m : ℝ) ≤ Real.logb 2 m + 1 := by
  rcases eq_or_lt_of_le hm with rfl | hgt
  · simp
  · have hpos := Nat.clog_pos (by decide : 1 < 2) hgt
    have hlt : Nat.clog 2 m - 1 < Nat.clog 2 m := by omega
    have hnat : 2 ^ (Nat.clog 2 m - 1) < m :=
      (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hlt
    have hcast : ((2 : ℝ) ^ (Nat.clog 2 m - 1)) < (m : ℝ) := by exact_mod_cast hnat
    have hlog := Real.logb_lt_logb one_lt_two (by positivity) hcast
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one,
      Nat.cast_sub hpos, Nat.cast_one] at hlog
    linarith

private lemma nat_log2_le_logb {k : ℕ} (hk : 1 ≤ k) : (Nat.log2 k : ℝ) ≤ Real.logb 2 k := by
  have hcast : ((2 : ℝ) ^ Nat.log 2 k) ≤ (k : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hcast
  rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, ← Nat.log2_eq_log_two] at hlog

private lemma log2_clog_le_of_subset_stringsOfLength {n : ℕ} {S : Finset (List Bool)}
    (hS : S ⊆ stringsOfLength n) : Nat.log2 (Nat.clog 2 S.card + 2) ≤ Nat.log2 (n + 2) := by
  have hcard_le : S.card ≤ 2 ^ n :=
    (Finset.card_le_card hS).trans_eq (card_stringsOfLength n)
  have hclog_le : Nat.clog 2 S.card ≤ n := by
    simpa [Nat.clog_pow 2 n (by decide)] using Nat.clog_mono_right 2 hcard_le
  simp only [Nat.log2_eq_log_two]; exact Nat.log_mono_right (by omega)

/-- Randomness deficiency lower bound: `∃ c : ℕ, ∀ S, ∀ x ∈ S, -(c : ℝ) ≤ randDeficiency x S`. -/
theorem exists_neg_le_randDeficiency :
    ∃ c : ℕ, ∀ S : Finset (List Bool), ∀ x ∈ S, -(c : ℝ) ≤ randDeficiency x S := by
  obtain ⟨c, hc⟩ := plainComplexityCond_le_clog_card
  refine ⟨c + 1, fun S x hx ↦ ?_⟩
  have hcond : (plainComplexityCond x (encodeFinset S) : ℝ) ≤ (Nat.clog 2 S.card : ℝ) + c := by
    exact_mod_cast hc S x hx
  have hclog := nat_clog_two_le_logb_add_one (Finset.card_pos.mpr ⟨x, hx⟩)
  rw [randDeficiency_def]; push_cast; linarith

/-- Optimality deficiency lower bound on $n$-bit models: $-\bigl(c_1 \log_2(n + 2) + c_0\bigr)
\le \delta(x \mid S)$ whenever `x ∈ S` and `S ⊆ stringsOfLength n`. -/
theorem exists_neg_le_optDeficiency :
    ∃ c₁ c₀ : ℕ, ∀ (n : ℕ) (S : Finset (List Bool)),
      ∀ x ∈ S, S ⊆ stringsOfLength n →
        -((c₁ : ℝ) * Real.logb 2 (n + 2) + c₀) ≤ optDeficiency x S := by
  obtain ⟨c₁, c₀, hc⟩ := plainComplexity_le_twoPart
  refine ⟨c₁, c₀ + 1, fun n S x hx hS ↦ ?_⟩
  have hlog2_le := log2_clog_le_of_subset_stringsOfLength hS
  have htwo_real : (plainComplexity x : ℝ) ≤
      (plainComplexitySet S : ℝ) + (Nat.clog 2 S.card : ℝ) +
        (c₁ : ℝ) * (Nat.log2 (n + 2) : ℝ) + (c₀ : ℝ) := by
    have hstep : plainComplexity x ≤
        plainComplexitySet S + Nat.clog 2 S.card + c₁ * Nat.log2 (n + 2) + c₀ :=
      (hc S x hx).trans (by gcongr)
    exact_mod_cast hstep
  have hclog := nat_clog_two_le_logb_add_one (Finset.card_pos.mpr ⟨x, hx⟩)
  have hmul : (c₁ : ℝ) * (Nat.log2 (n + 2) : ℝ) ≤ (c₁ : ℝ) * Real.logb 2 ((n : ℝ) + 2) := by
    simpa [Nat.cast_add, Nat.cast_ofNat] using
      mul_le_mul_of_nonneg_left (nat_log2_le_logb (k := n + 2) (by omega)) (Nat.cast_nonneg c₁)
  rw [optDeficiency_def]; push_cast; linarith

end TwoPartAndDeficiency

end Papers.arxiv_2303_13185
