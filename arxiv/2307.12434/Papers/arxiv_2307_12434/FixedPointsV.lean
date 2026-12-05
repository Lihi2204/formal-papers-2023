module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hopkins, Aram Tangboonduangjit,
   "Arndt and De Morgan Integer Compositions", arXiv:2307.12434,
   https://arxiv.org/abs/2307.12434, DOI: https://doi.org/10.5281/zenodo.20597443. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2307_12434.PermutationV

/-!
# Fixed Points of the Permutation V and Duplicated Fibonacci Counts

Characterization and enumeration of the fixed points $C^V(n)$ of the second composition
permutation $V : C(n) \to C(n)$, following Section 3 (Proposition 3.5 and Tables 7--8) of Brian
Hopkins and Aram Tangboonduangjit, *Arndt and De Morgan Integer Compositions* (`arXiv:2307.12434`):

- **Shape characterization**: `IsVFixedShape` and `permV_eq_self_iff` prove that `permV n c = c`
  iff every odd-indexed block equals `1` and every even-indexed block is an odd integer at least
  `3`.
- **Combinatorial bijections and recurrence**: `vFixedOddEquivEven` bijects $C^V(2j + 1)$ with
  $C^V(2j)$ by dropping/appending a terminal `1`, and `vFixedEvenStepEquiv` bijects $C^V(2j)$ with
  $C^V(2j - 2) \oplus C^V(2j - 4)$ for `2 ≤ j`, yielding `card_vFixedFinset_rec` and the
  duplicated-Fibonacci closed forms `card_vFixedFinset_two_mul` and
  `card_vFixedFinset_two_mul_add_one`.
- **Benchmarks and Erratum 2**: verifies `#(vFixedFinset 10) = 3` from Table 7 and formalizes the
  Table 8 discrepancy (`vFixedFinset_six_and_eight_discrepancy`).

## Main declarations

- `Papers.arxiv_2307_12434.IsVFixedShape`,
  `Papers.arxiv_2307_12434.isVFixedShape_iff_evenPaddedPairs`,
  `Papers.arxiv_2307_12434.vFixedFinset`, `Papers.arxiv_2307_12434.permV_eq_self_iff`.
- `Papers.arxiv_2307_12434.hasOddParts_of_isVFixedShape`,
  `Papers.arxiv_2307_12434.even_length_iff_even_of_isVFixedShape`.
- `Papers.arxiv_2307_12434.vFixedOddEquivEven`,
  `Papers.arxiv_2307_12434.vFixedEvenStepEquiv`.
- `Papers.arxiv_2307_12434.card_vFixedFinset_two_mul_add_one_eq`,
  `Papers.arxiv_2307_12434.card_vFixedFinset_two_mul_rec`,
  `Papers.arxiv_2307_12434.card_vFixedFinset_rec`,
  `Papers.arxiv_2307_12434.card_vFixedFinset_zero`,
  `Papers.arxiv_2307_12434.card_vFixedFinset_one`,
  `Papers.arxiv_2307_12434.card_vFixedFinset_two`,
  `Papers.arxiv_2307_12434.card_vFixedFinset_three`,
  `Papers.arxiv_2307_12434.card_vFixedFinset_four`,
  `Papers.arxiv_2307_12434.card_vFixedFinset_two_mul`,
  `Papers.arxiv_2307_12434.card_vFixedFinset_two_mul_add_one`.
- `Papers.arxiv_2307_12434.card_vFixedFinset_ten`,
  `Papers.arxiv_2307_12434.vFixedFinset_six_and_eight_discrepancy`.

## Source correspondence

Source file: `main.tex` (`arXiv:2307.12434`):

- Section 3, Proposition 3.5 (, `main.tex:350-388`): `IsVFixedShape`,
  `vFixedFinset`, `permV_eq_self_iff`, `vFixedOddEquivEven`, `vFixedEvenStepEquiv`,
  `card_vFixedFinset_two_mul_add_one_eq`, `card_vFixedFinset_two_mul_rec`,
  `card_vFixedFinset_rec`, `card_vFixedFinset_zero`, `card_vFixedFinset_one`,
  `card_vFixedFinset_two`, `card_vFixedFinset_three`, `card_vFixedFinset_four`,
  `card_vFixedFinset_two_mul`, `card_vFixedFinset_two_mul_add_one`.
- Section 3, Table 7 (, `main.tex:357-374`): `card_vFixedFinset_ten`.
- Section 3, Table 8 (, `main.tex:392-407`): `vFixedFinset_six_and_eight_discrepancy`.

## Formalization Notes

2. Table 8 (, `main.tex:392-407`): the caption and table describe a bijection between
   two copies of `C^V(6)` (four entries: `15`, `1311`, `1^33`, `1^6`) and `C^V(8)` (eight entries),
   whereas `#(vFixedFinset 6) = 1` (`[1, 5]`) and `#(vFixedFinset 8) = 2` (`[1, 7]`, `[1, 3, 1, 3]`)
   by Proposition 3.5 and Table 7. The remaining three entries listed for `n = 6` (`[1, 3, 1, 1]`,
   `[1, 1, 1, 3]`, `[1, 1, 1, 1, 1, 1]`) violate the condition `3 ≤ c_{2i}` and are not fixed by
   `permV 6` (`vFixedFinset_six_and_eight_discrepancy`).
-/

public section

namespace Papers.arxiv_2307_12434

open Composition
open scoped Finset

/-! ### Shape characterization of $V$-fixed compositions -/

/-- Structural predicate characterizing the compositions fixed by `permV`: odd-indexed blocks
(0-based even indices `2 * i`) equal `1`, and even-indexed blocks (0-based odd indices `2 * i + 1`)
are odd integers at least `3`. -/
def IsVFixedShape {n : ℕ} (c : Composition n) : Prop :=
  (∀ i (h : 2 * i < c.length), c.blocks[2 * i] = 1) ∧
    (∀ i (h : 2 * i + 1 < c.length), Odd c.blocks[2 * i + 1] ∧ 3 ≤ c.blocks[2 * i + 1])

theorem isVFixedShape_def {n : ℕ} (c : Composition n) :
    IsVFixedShape c ↔
      (∀ i (h : 2 * i < c.length), c.blocks[2 * i] = 1) ∧
        (∀ i (h : 2 * i + 1 < c.length), Odd c.blocks[2 * i + 1] ∧ 3 ≤ c.blocks[2 * i + 1]) := by
  rfl

private lemma isVFixedShape_iff_evenPairs {l : List ℕ} (hl : ∀ x ∈ l, 0 < x) :
    ((∀ i (h : 2 * i < l.length), l[2 * i] = 1) ∧
      (∀ i (h : 2 * i + 1 < l.length), Odd l[2 * i + 1] ∧ 3 ≤ l[2 * i + 1])) ↔
      ∀ p ∈ evenPairs l, p.1 = 1 ∧ (p.2 = 0 ∨ (Odd p.2 ∧ 3 ≤ p.2)) := by
  match l with
  | [] => simp
  | [a] =>
    simp only [List.length_singleton, evenPairs_singleton, List.mem_singleton, forall_eq,
      true_or, and_true]
    refine ⟨fun h ↦ h.1 0 (by simp), fun ha ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ by omega⟩⟩
    simpa [show i = 0 by omega] using ha
  | a :: b :: rest =>
    have hb_pos : 0 < b := hl b (by simp)
    rw [evenPairs_cons_cons, List.forall_mem_cons,
      ← isVFixedShape_iff_evenPairs fun x hx ↦ hl x (by simp [hx])]
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨⟨by simpa using h0 0 (by simp), Or.inr (by simpa using h1 0 (by simp))⟩,
        fun i hi ↦ by simpa [Nat.mul_succ] using h0 (i + 1) (by simp; omega),
        fun i hi ↦ by simpa [Nat.mul_succ] using h1 (i + 1) (by simp; omega)⟩
    · rintro ⟨⟨ha1, hb0 | hb3⟩, hrest0, hrest1⟩
      · exact absurd hb0 (Nat.ne_of_gt hb_pos)
      · refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
        · cases i with
          | zero => simpa using ha1
          | succ j => simpa [Nat.mul_succ] using hrest0 j (by simp at hi; omega)
        · cases i with
          | zero => simpa using hb3
          | succ j => simpa [Nat.mul_succ] using hrest1 j (by simp at hi; omega)

/-- Characterization of `IsVFixedShape` via `evenPaddedPairs`: `IsVFixedShape c` holds iff every
pair `p ∈ evenPaddedPairs c` has `p.1 = 1` and `p.2 = 0` or (`Odd p.2 ∧ 3 ≤ p.2`). -/
theorem isVFixedShape_iff_evenPaddedPairs {n : ℕ} {c : Composition n} :
    IsVFixedShape c ↔
      ∀ p ∈ evenPaddedPairs c, p.1 = 1 ∧ (p.2 = 0 ∨ (Odd p.2 ∧ 3 ≤ p.2)) := by
  rw [isVFixedShape_def, evenPaddedPairs_def]
  exact isVFixedShape_iff_evenPairs fun _ hx ↦ c.blocks_pos hx

/-- Decidability of `IsVFixedShape`. -/
instance instDecidablePredIsVFixedShape (n : ℕ) : DecidablePred (@IsVFixedShape n) :=
  fun c ↦
    decidable_of_iff
      (∀ p ∈ evenPaddedPairs c, p.1 = 1 ∧ (p.2 = 0 ∨ (Odd p.2 ∧ 3 ≤ p.2)))
      isVFixedShape_iff_evenPaddedPairs.symm

/-- The finite set $C^V(n)$ of compositions of `n` fixed by the permutation `permV n`. -/
def vFixedFinset (n : ℕ) : Finset (Composition n) := {c : Composition n | permV n c = c}

theorem vFixedFinset_def (n : ℕ) :
    vFixedFinset n = ({c : Composition n | permV n c = c} : Finset (Composition n)) := by rfl

@[simp, grind =] theorem mem_vFixedFinset {n : ℕ} {c : Composition n} :
    c ∈ vFixedFinset n ↔ permV n c = c := by
  simp [vFixedFinset_def]

private lemma permVPair_one_odd {b : ℕ} (hb_odd : Odd b) (hb3 : 3 ≤ b) :
    permVPair (1, b) = (1, b) := by
  rcases hb_odd with ⟨k, hk⟩
  have hk_eq : (b - 1 + 1) / 2 = k := by omega
  rw [permVPair_of_lt (p := (1, b)) (by omega), hk_eq]
  ext <;> dsimp only <;> omega

private lemma spec_of_permVPair_one_eq {b : ℕ} (hb : 0 < b) (hr1 : (permVPair (1, b)).1 = 1)
    (hr2 : (permVPair (1, b)).2 = b) : Odd b ∧ 3 ≤ b := by
  have hlt : 1 < b := by
    by_contra hle1
    have hb1 : b = 1 := by omega
    subst hb1
    simp at hr1
  rw [permVPair_of_lt (p := (1, b)) hlt] at hr2
  dsimp only at hr2
  exact ⟨⟨(b - 1 + 1) / 2, by omega⟩, by omega⟩

private lemma expandRuns_map_permVPair_eq_unpadPairs_iff {ps : List (ℕ × ℕ)}
    (hps : IsValidPairList ps) :
    expandRuns (ps.map permVPair) = unpadPairs ps ↔
      ∀ p ∈ ps, p.1 = 1 ∧ (p.2 = 0 ∨ (Odd p.2 ∧ 3 ≤ p.2)) := by
  match ps with
  | [] => simp
  | [(a, b)] =>
    rw [isValidPairList_singleton_iff] at hps
    dsimp only at hps
    by_cases hb : b = 0
    · subst hb
      simp only [List.map_singleton, permVPair_of_le (p := (a, 0)) (Nat.zero_le a),
        expandRuns_cons, expandRuns_nil, List.append_nil,
        unpadPairs_singleton_zero, List.mem_singleton, forall_eq, true_or, and_true]
      exact ⟨fun h ↦ by simpa using congrArg List.length h, fun ha ↦ by subst ha; simp⟩
    · have hb_pos : 0 < b := Nat.pos_of_ne_zero hb
      rw [List.map_singleton, expandRuns_cons, expandRuns_nil, List.append_nil,
        unpadPairs_singleton_of_ne_zero hb]
      have hr2_ne : (permVPair (a, b)).2 ≠ 0 := by
        have := two_le_snd_permVPair_of_pos (p := (a, b)) hb_pos; omega
      rw [expandRun_of_ne_zero hr2_ne]
      constructor
      · intro h
        have hlen := congrArg List.length h
        simp only [List.length_append, List.length_replicate, List.length_cons,
          List.length_nil] at hlen
        have hr1 : (permVPair (a, b)).1 = 1 := by omega
        have hpair : [1, (permVPair (a, b)).2] = [a, b] := by simpa [hr1] using h
        have ha1 : a = 1 := by simpa using (congrArg List.head? hpair).symm
        have hb_eq : (permVPair (a, b)).2 = b := by
          simpa using congrArg List.head? (congrArg List.tail hpair)
        subst ha1
        exact fun _ hp ↦ (List.mem_singleton.mp hp) ▸
          ⟨rfl, Or.inr (spec_of_permVPair_one_eq hb_pos hr1 hb_eq)⟩
      · intro h
        obtain ⟨ha1, hb0 | ⟨hb_odd, hb3⟩⟩ := h (a, b) (by simp)
        · exact absurd hb0 hb
        · subst ha1
          rw [permVPair_one_odd hb_odd hb3]
          simp
  | p :: q :: rest =>
    rw [isValidPairList_cons_cons_iff] at hps
    rcases p with ⟨a, b⟩
    dsimp only at hps
    have hb_ne : b ≠ 0 := Nat.ne_of_gt hps.2.1
    rw [List.map_cons, expandRuns_cons, unpadPairs_cons_cons]
    have hr2_ne : (permVPair (a, b)).2 ≠ 0 := by
      have := two_le_snd_permVPair_of_pos (p := (a, b)) hps.2.1; omega
    rw [expandRun_of_ne_zero hr2_ne]
    constructor
    · intro h
      have hr1 : (permVPair (a, b)).1 = 1 := by
        by_contra hne1
        rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
        · have hr0 : (permVPair (a, b)).1 = 0 := by omega
          rw [hr0, List.replicate_zero, List.nil_append, List.singleton_append,
            List.cons.injEq] at h
          have ha_eq : (permVPair (a, b)).2 = a := h.1
          by_cases hle : b ≤ a
          · rw [permVPair_of_le hle] at hr0 ha_eq; dsimp only at hr0 ha_eq; omega
          · rw [permVPair_of_lt (not_le.mp hle)] at hr0 ha_eq; dsimp only at hr0 ha_eq; omega
        · obtain ⟨m, hm⟩ : ∃ m, (permVPair (a, b)).1 = m + 2 :=
            ⟨(permVPair (a, b)).1 - 2, by omega⟩
          rw [hm, List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append,
            List.cons.injEq] at h
          have ha1 : a = 1 := h.1.symm
          have hb1 : b = 1 := by simpa using (congrArg List.head? h.2).symm
          subst ha1 hb1
          simp at hm
      rw [hr1, List.replicate_one, List.singleton_append, List.cons_append,
        List.singleton_append, List.cons.injEq, List.cons.injEq] at h
      have ha1 : a = 1 := h.1.symm
      have hb_eq : (permVPair (a, b)).2 = b := h.2.1
      have hrest := (expandRuns_map_permVPair_eq_unpadPairs_iff hps.2.2).mp h.2.2
      subst ha1
      rw [List.forall_mem_cons]
      exact ⟨⟨rfl, Or.inr (spec_of_permVPair_one_eq hps.2.1 hr1 hb_eq)⟩, hrest⟩
    · intro h
      rw [List.forall_mem_cons] at h
      obtain ⟨⟨ha1, hb0 | ⟨hb_odd, hb3⟩⟩, hrest⟩ := h
      · exact absurd hb0 hb_ne
      · subst ha1
        rw [permVPair_one_odd hb_odd hb3, List.replicate_one, List.singleton_append,
          List.cons_append]
        have htail := (expandRuns_map_permVPair_eq_unpadPairs_iff hps.2.2).mpr hrest
        simpa [List.map_cons] using htail

/-- Fixed-point characterization for `permV`: `permV n c = c` iff `IsVFixedShape c`. -/
theorem permV_eq_self_iff {n : ℕ} {c : Composition n} :
    permV n c = c ↔ IsVFixedShape c := by
  rw [Composition.ext_iff, blocks_permV_apply, isVFixedShape_iff_evenPaddedPairs]
  conv_lhs => rhs; rw [← unpadPairs_evenPaddedPairs c]
  exact expandRuns_map_permVPair_eq_unpadPairs_iff (isValidPairList_evenPaddedPairs c)

/-! ### Structural lemmas for $V$-fixed compositions -/

private lemma even_sum_iff_even_length_of_odd {l : List ℕ} (hl : ∀ x ∈ l, Odd x) :
    Even l.sum ↔ Even l.length := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    have ha : Odd a := hl a (by simp)
    have hxs := ih fun x hx ↦ hl x (by simp [hx])
    simp only [List.sum_cons, List.length_cons, Nat.even_iff] at hxs ⊢
    rcases ha with ⟨k, hk⟩
    omega

/-- Every composition satisfying `IsVFixedShape` has all odd parts. -/
theorem hasOddParts_of_isVFixedShape {n : ℕ} {c : Composition n}
    (hc : IsVFixedShape c) : HasOddParts c := by
  rw [hasOddParts_def]
  have hp := isVFixedShape_iff_evenPaddedPairs.mp hc
  intro x hx
  rw [← unpadPairs_evenPaddedPairs c] at hx
  rcases (mem_unpadPairs_iff (isValidPairList_evenPaddedPairs c)).mp hx with
    ⟨p, hpm, rfl | ⟨hp2, rfl⟩⟩
  · rw [(hp p hpm).1]; exact odd_one
  · rcases (hp p hpm).2 with h0 | ⟨hodd, _⟩
    · exact absurd h0 hp2
    · exact hodd

/-- A composition satisfying `IsVFixedShape` has even length iff its sum is even. -/
theorem even_length_iff_even_of_isVFixedShape {n : ℕ} {c : Composition n}
    (hc : IsVFixedShape c) : Even c.length ↔ Even n := by
  have hodd := (hasOddParts_def c).mp (hasOddParts_of_isVFixedShape hc)
  have heq := even_sum_iff_even_length_of_odd hodd
  simpa [c.blocks_sum, c.blocks_length] using heq.symm

/-- For an odd-sum composition satisfying `IsVFixedShape`, the final block equals `1`. -/
theorem getLast_eq_one_of_isVFixedShape_of_odd {n : ℕ} {c : Composition n}
    (hc : IsVFixedShape c) (hodd : Odd n) (hne : c.blocks ≠ []) :
    c.blocks.getLast hne = 1 := by
  have hodd_len : Odd c.length := by
    rw [← Nat.not_even_iff_odd, even_length_iff_even_of_isVFixedShape hc, Nat.not_even_iff_odd]
    exact hodd
  rcases hodd_len with ⟨m, hm⟩
  rw [List.getLast_eq_getElem]
  have hlen : c.blocks.length - 1 = 2 * m := by rw [c.blocks_length, hm]; omega
  simpa [hlen] using ((isVFixedShape_def c).mp hc).1 m (by omega)

/-- For a positive even-sum composition satisfying `IsVFixedShape`, `2 ≤ c.length`. -/
theorem two_le_length_of_isVFixedShape_of_even_pos {n : ℕ} (hn : 0 < n) (heven : Even n)
    {c : Composition n} (hc : IsVFixedShape c) : 2 ≤ c.length := by
  obtain ⟨m, hm⟩ := (even_length_iff_even_of_isVFixedShape hc).mpr heven
  have hpos : 0 < c.length := c.length_pos_iff.mpr hn
  omega

/-- For a positive even-sum composition satisfying `IsVFixedShape`, the final block is odd and at
least `3`. -/
theorem getLast_spec_of_isVFixedShape_of_even_pos {n : ℕ} (hn : 0 < n) (heven : Even n)
    {c : Composition n} (hc : IsVFixedShape c) (hne : c.blocks ≠ []) :
    Odd (c.blocks.getLast hne) ∧ 3 ≤ c.blocks.getLast hne := by
  obtain ⟨m, hm⟩ := (even_length_iff_even_of_isVFixedShape hc).mpr heven
  have h2 := two_le_length_of_isVFixedShape_of_even_pos hn heven hc
  rw [List.getLast_eq_getElem]
  have hlen : c.blocks.length - 1 = 2 * (m - 1) + 1 := by rw [c.blocks_length]; omega
  simpa [hlen] using ((isVFixedShape_def c).mp hc).2 (m - 1) (by omega)

/-- For a positive even-sum composition satisfying `IsVFixedShape`, the penultimate block
(`c.blocks.dropLast.getLast`) equals `1`. -/
theorem dropLast_getLast_eq_one_of_isVFixedShape_of_even_pos {n : ℕ} (hn : 0 < n) (heven : Even n)
    {c : Composition n} (hc : IsVFixedShape c) (hne_dl : c.blocks.dropLast ≠ []) :
    c.blocks.dropLast.getLast hne_dl = 1 := by
  obtain ⟨m, hm⟩ := (even_length_iff_even_of_isVFixedShape hc).mpr heven
  have h2 := two_le_length_of_isVFixedShape_of_even_pos hn heven hc
  rw [List.getLast_eq_getElem, List.getElem_dropLast]
  have hlen : c.blocks.length - 1 - 1 = 2 * (m - 1) := by rw [c.blocks_length]; omega
  simpa [hlen] using ((isVFixedShape_def c).mp hc).1 (m - 1) (by omega)

/-- Dropping the final block of a composition satisfying `IsVFixedShape` preserves
`IsVFixedShape`. -/
theorem isVFixedShape_dropLast {n m : ℕ} {c : Composition n} {d : Composition m}
    (hc : IsVFixedShape c) (hd : d.blocks = c.blocks.dropLast) : IsVFixedShape d := by
  rw [isVFixedShape_def] at hc ⊢
  have hlen : d.length = c.blocks.dropLast.length := by rw [← d.blocks_length, hd]
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hi' : 2 * i < c.blocks.dropLast.length := by omega
    have hic : 2 * i < c.length := by rw [List.length_dropLast, c.blocks_length] at hi'; omega
    simpa [hd, List.getElem_dropLast hi'] using hc.1 i hic
  · have hi' : 2 * i + 1 < c.blocks.dropLast.length := by omega
    have hic : 2 * i + 1 < c.length := by rw [List.length_dropLast, c.blocks_length] at hi'; omega
    simpa [hd, List.getElem_dropLast hi'] using hc.2 i hic

/-- Appending `1` to an even-length composition satisfying `IsVFixedShape` preserves
`IsVFixedShape`. -/
theorem isVFixedShape_append_one {n m : ℕ} {c : Composition n} {d : Composition m}
    (hc : IsVFixedShape c) (heven : Even n) (hd : d.blocks = c.blocks ++ [1]) :
    IsVFixedShape d := by
  have hlen : Even c.blocks.length := by
    rw [c.blocks_length]
    exact (even_length_iff_even_of_isVFixedShape hc).mpr heven
  rw [isVFixedShape_iff_evenPaddedPairs] at hc ⊢
  rw [evenPaddedPairs_def, hd, evenPairs_append_of_even hlen, ← evenPaddedPairs_def]
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact hc p hp
  · simp only [evenPairs_singleton, List.mem_singleton] at hp
    simp [hp]

/-- Replacing the final block of a positive even-sum `IsVFixedShape` composition with an odd
integer `≥ 3` preserves `IsVFixedShape`. -/
theorem isVFixedShape_replace_last {n m : ℕ} (hn : 0 < n) (heven : Even n)
    {c : Composition n} {d : Composition m} (hc : IsVFixedShape c) {a : ℕ} (ha : Odd a ∧ 3 ≤ a)
    (hd : d.blocks = c.blocks.dropLast ++ [a]) : IsVFixedShape d := by
  obtain ⟨k, hk⟩ := (even_length_iff_even_of_isVFixedShape hc).mpr heven
  have h2 := two_le_length_of_isVFixedShape_of_even_pos hn heven hc
  have hdl_len : c.blocks.dropLast.length = 2 * k - 1 := by
    rw [List.length_dropLast, c.blocks_length]; omega
  have hlen_d : d.length = 2 * k := by
    rw [← d.blocks_length, hd, List.length_append, List.length_singleton, hdl_len]; omega
  rw [isVFixedShape_def] at hc ⊢
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hi_dl : 2 * i < c.blocks.dropLast.length := by omega
    simpa [hd, List.getElem_append_left hi_dl, List.getElem_dropLast hi_dl] using hc.1 i (by omega)
  · have hle : 2 * i + 1 ≤ 2 * k - 1 := by omega
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hi_dl : 2 * i + 1 < c.blocks.dropLast.length := by omega
      simpa [hd, List.getElem_append_left hi_dl, List.getElem_dropLast hi_dl] using
        hc.2 i (by omega)
    · have hge_dl : c.blocks.dropLast.length ≤ 2 * i + 1 := by omega
      have hidx : 2 * i + 1 - c.blocks.dropLast.length = 0 := by omega
      simpa [hd, List.getElem_append_right hge_dl, hidx] using ha

/-- Appending `[1, 3]` to an even-sum `IsVFixedShape` composition preserves `IsVFixedShape`. -/
theorem isVFixedShape_append_one_three {n m : ℕ} (heven : Even n) {c : Composition n}
    {d : Composition m} (hc : IsVFixedShape c) (hd : d.blocks = c.blocks ++ [1, 3]) :
    IsVFixedShape d := by
  have hlen : Even c.blocks.length := by
    rw [c.blocks_length]
    exact (even_length_iff_even_of_isVFixedShape hc).mpr heven
  rw [isVFixedShape_iff_evenPaddedPairs] at hc ⊢
  rw [evenPaddedPairs_def, hd, evenPairs_append_of_even hlen, ← evenPaddedPairs_def]
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact hc p hp
  · simp only [evenPairs_cons_cons, evenPairs_nil, List.mem_singleton] at hp
    subst hp
    exact ⟨rfl, Or.inr ⟨⟨1, rfl⟩, le_refl 3⟩⟩

/-! ### Bijections and duplicated-Fibonacci enumeration -/

/-- First bijection for $V$-fixed compositions: removing or appending a terminal `1` gives a
bijection between `C^V(2 * j + 1)` and `C^V(2 * j)`. -/
def vFixedOddEquivEven (j : ℕ) :
    {c : Composition (2 * j + 1) // permV (2 * j + 1) c = c} ≃
      {c : Composition (2 * j) // permV (2 * j) c = c} where
  toFun c :=
    let hne : c.1.blocks ≠ [] := c.1.blocks_eq_nil.not.mpr (by omega)
    have hshape : IsVFixedShape c.1 := permV_eq_self_iff.mp c.2
    have hlast : c.1.blocks.getLast hne = 1 :=
      getLast_eq_one_of_isVFixedShape_of_odd hshape ⟨j, rfl⟩ hne
    let d : Composition (2 * j) :=
      { blocks := c.1.blocks.dropLast
        blocks_pos := fun hx ↦ c.1.blocks_pos (List.mem_of_mem_dropLast hx)
        blocks_sum := by
          have hsum := congrArg List.sum (List.dropLast_append_getLast hne)
          simp only [List.sum_append, List.sum_singleton, hlast, c.1.blocks_sum] at hsum
          omega }
    ⟨d, permV_eq_self_iff.mpr (isVFixedShape_dropLast hshape rfl)⟩
  invFun d :=
    have hshape : IsVFixedShape d.1 := permV_eq_self_iff.mp d.2
    let c : Composition (2 * j + 1) :=
      { blocks := d.1.blocks ++ [1]
        blocks_pos := by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact d.1.blocks_pos hx
          · simp only [List.mem_singleton] at hx
            omega
        blocks_sum := by simp }
    ⟨c, permV_eq_self_iff.mpr (isVFixedShape_append_one hshape ⟨j, by omega⟩ rfl)⟩
  left_inv c := by
    ext1; ext1
    dsimp only
    let hne : c.1.blocks ≠ [] := c.1.blocks_eq_nil.not.mpr (by omega)
    have hlast : c.1.blocks.getLast hne = 1 :=
      getLast_eq_one_of_isVFixedShape_of_odd (permV_eq_self_iff.mp c.2) ⟨j, rfl⟩ hne
    simpa [hlast] using List.dropLast_append_getLast hne
  right_inv d := by
    ext1; ext1
    simp

@[simp] theorem blocks_vFixedOddEquivEven_apply (j : ℕ)
    (c : {c : Composition (2 * j + 1) // permV (2 * j + 1) c = c}) :
    (vFixedOddEquivEven j c).1.blocks = c.1.blocks.dropLast := by rfl

@[simp] theorem blocks_vFixedOddEquivEven_symm_apply (j : ℕ)
    (d : {c : Composition (2 * j) // permV (2 * j) c = c}) :
    ((vFixedOddEquivEven j).symm d).1.blocks = d.1.blocks ++ [1] := by rfl

/-- Second bijection for $V$-fixed compositions: for `2 ≤ j`, every composition in `C^V(2 * j)`
arises uniquely either by increasing the last part of a composition in `C^V(2 * j - 2)` by `2`
(`Sum.inl`) or by appending `[1, 3]` to a composition in `C^V(2 * j - 4)` (`Sum.inr`). -/
def vFixedEvenStepEquiv {j : ℕ} (hj : 2 ≤ j) :
    {c : Composition (2 * j) // permV (2 * j) c = c} ≃
      {c : Composition (2 * j - 2) // permV (2 * j - 2) c = c} ⊕
        {c : Composition (2 * j - 4) // permV (2 * j - 4) c = c} where
  toFun c :=
    let hne : c.1.blocks ≠ [] := c.1.blocks_eq_nil.not.mpr (by omega)
    have hshape : IsVFixedShape c.1 := permV_eq_self_iff.mp c.2
    have hlast_spec := getLast_spec_of_isVFixedShape_of_even_pos (by omega) ⟨j, by omega⟩ hshape hne
    if hlast3 : c.1.blocks.getLast hne = 3 then
      let d : Composition (2 * j - 4) :=
        { blocks := c.1.blocks.dropLast.dropLast
          blocks_pos := fun hx ↦
            c.1.blocks_pos (List.mem_of_mem_dropLast (List.mem_of_mem_dropLast hx))
          blocks_sum := by
            have h2 := two_le_length_of_isVFixedShape_of_even_pos (by omega) ⟨j, by omega⟩ hshape
            have hne_dl : c.1.blocks.dropLast ≠ [] := by
              rw [← List.length_pos_iff_ne_nil, List.length_dropLast, c.1.blocks_length]; omega
            have hdl_last : c.1.blocks.dropLast.getLast hne_dl = 1 :=
              dropLast_getLast_eq_one_of_isVFixedShape_of_even_pos (by omega) ⟨j, by omega⟩
                hshape hne_dl
            have hsum1 := congrArg List.sum (List.dropLast_append_getLast hne)
            have hsum2 := congrArg List.sum (List.dropLast_append_getLast hne_dl)
            simp only [List.sum_append, List.sum_singleton, hlast3, hdl_last,
              c.1.blocks_sum] at hsum1 hsum2
            omega }
      have hdl_shape : IsVFixedShape d :=
        isVFixedShape_dropLast (d := d) (isVFixedShape_dropLast (m := 2 * j - 3) hshape
          (by rfl : (⟨c.1.blocks.dropLast, fun hx ↦ c.1.blocks_pos (List.mem_of_mem_dropLast hx),
            by have h := congrArg List.sum (List.dropLast_append_getLast hne)
               simp only [List.sum_append, List.sum_singleton, hlast3, c.1.blocks_sum] at h
               omega⟩ : Composition (2 * j - 3)).blocks = c.1.blocks.dropLast)) rfl
      Sum.inr ⟨d, permV_eq_self_iff.mpr hdl_shape⟩
    else
      let a := c.1.blocks.getLast hne
      have ha_sub : Odd (a - 2) ∧ 3 ≤ a - 2 := by
        rcases hlast_spec.1 with ⟨k, hk⟩
        have ha5 : 5 ≤ a := by omega
        exact ⟨⟨k - 1, by omega⟩, by omega⟩
      let d : Composition (2 * j - 2) :=
        { blocks := c.1.blocks.dropLast ++ [a - 2]
          blocks_pos := by
            intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact c.1.blocks_pos (List.mem_of_mem_dropLast hx)
            · simp only [List.mem_singleton] at hx
              omega
          blocks_sum := by
            have hsum := congrArg List.sum (List.dropLast_append_getLast hne)
            simp only [List.sum_append, List.sum_singleton, c.1.blocks_sum] at hsum ⊢
            change c.1.blocks.dropLast.sum + (a - 2) = 2 * j - 2
            change c.1.blocks.dropLast.sum + a = 2 * j at hsum
            omega }
      Sum.inl ⟨d, permV_eq_self_iff.mpr
        (isVFixedShape_replace_last (by omega) ⟨j, by omega⟩ hshape ha_sub rfl)⟩
  invFun
    | Sum.inl d =>
      let hne : d.1.blocks ≠ [] := d.1.blocks_eq_nil.not.mpr (by omega)
      have hshape : IsVFixedShape d.1 := permV_eq_self_iff.mp d.2
      have hlast_spec :=
        getLast_spec_of_isVFixedShape_of_even_pos (by omega) ⟨j - 1, by omega⟩ hshape hne
      have ha_add : Odd (d.1.blocks.getLast hne + 2) ∧ 3 ≤ d.1.blocks.getLast hne + 2 := by
        rcases hlast_spec.1 with ⟨k, hk⟩
        exact ⟨⟨k + 1, by omega⟩, by omega⟩
      let c : Composition (2 * j) :=
        { blocks := d.1.blocks.dropLast ++ [d.1.blocks.getLast hne + 2]
          blocks_pos := by
            intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact d.1.blocks_pos (List.mem_of_mem_dropLast hx)
            · simp only [List.mem_singleton] at hx
              omega
          blocks_sum := by
            have hsum := congrArg List.sum (List.dropLast_append_getLast hne)
            simp only [List.sum_append, List.sum_singleton, d.1.blocks_sum] at hsum ⊢
            omega }
      ⟨c, permV_eq_self_iff.mpr
        (isVFixedShape_replace_last (by omega) ⟨j - 1, by omega⟩ hshape ha_add rfl)⟩
    | Sum.inr d =>
      have hshape : IsVFixedShape d.1 := permV_eq_self_iff.mp d.2
      let c : Composition (2 * j) :=
        { blocks := d.1.blocks ++ [1, 3]
          blocks_pos := by
            intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact d.1.blocks_pos hx
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              omega
          blocks_sum := by simp [d.1.blocks_sum]; omega }
      ⟨c, permV_eq_self_iff.mpr
        (isVFixedShape_append_one_three ⟨j - 2, by omega⟩ hshape rfl)⟩
  left_inv c := by
    rcases c with ⟨c, hc⟩
    dsimp only
    let hne : c.blocks ≠ [] := c.blocks_eq_nil.not.mpr (by omega)
    have hshape : IsVFixedShape c := permV_eq_self_iff.mp hc
    split_ifs with hlast3
    · ext1; ext1
      dsimp only
      have h2 := two_le_length_of_isVFixedShape_of_even_pos (by omega) ⟨j, by omega⟩ hshape
      have hne_dl : c.blocks.dropLast ≠ [] := by
        rw [← List.length_pos_iff_ne_nil, List.length_dropLast, c.blocks_length]; omega
      have hdl_last : c.blocks.dropLast.getLast hne_dl = 1 :=
        dropLast_getLast_eq_one_of_isVFixedShape_of_even_pos (by omega) ⟨j, by omega⟩
          hshape hne_dl
      have hstep2 := List.dropLast_append_getLast hne_dl
      have hstep1 := List.dropLast_append_getLast hne
      rw [hdl_last] at hstep2
      rw [hlast3] at hstep1
      calc c.blocks.dropLast.dropLast ++ [1, 3]
          = (c.blocks.dropLast.dropLast ++ [1]) ++ [3] := by simp [List.append_assoc]
        _ = c.blocks.dropLast ++ [3] := by rw [hstep2]
        _ = c.blocks := hstep1
    · ext1; ext1
      dsimp only
      have hlast3_ge := (getLast_spec_of_isVFixedShape_of_even_pos (by omega) ⟨j, by omega⟩
        hshape hne).2
      have hdrop : (c.blocks.dropLast ++ [c.blocks.getLast hne - 2]).dropLast = c.blocks.dropLast :=
        by simp
      have hgl :
          (c.blocks.dropLast ++ [c.blocks.getLast hne - 2]).getLast (by simp) =
            c.blocks.getLast hne - 2 := by simp
      rw [hdrop, hgl, Nat.sub_add_cancel (by omega)]
      exact List.dropLast_append_getLast hne
  right_inv s := by
    rcases s with ⟨d, hd⟩ | ⟨d, hd⟩
    · dsimp only
      let hne : d.blocks ≠ [] := d.blocks_eq_nil.not.mpr (by omega)
      have hshape : IsVFixedShape d := permV_eq_self_iff.mp hd
      have hlast_ge := (getLast_spec_of_isVFixedShape_of_even_pos (by omega) ⟨j - 1, by omega⟩
        hshape hne).2
      split_ifs with hlast3
      · exfalso
        simp only [List.getLast_append_singleton] at hlast3
        omega
      · apply congrArg Sum.inl
        ext1; ext1
        dsimp only
        have hdrop :
            (d.blocks.dropLast ++ [d.blocks.getLast hne + 2]).dropLast = d.blocks.dropLast := by
          simp
        have hgl :
            (d.blocks.dropLast ++ [d.blocks.getLast hne + 2]).getLast (by simp) =
              d.blocks.getLast hne + 2 := by simp
        rw [hdrop, hgl, Nat.add_sub_cancel]
        exact List.dropLast_append_getLast hne
    · dsimp only
      split_ifs with hlast3
      · apply congrArg Sum.inr
        ext1; ext1
        dsimp only
        have heq : d.blocks ++ [1, 3] = (d.blocks ++ [1]) ++ [3] := by simp [List.append_assoc]
        rw [heq]
        simp
      · exfalso
        have hlast : (d.blocks ++ [1, 3]).getLast (by simp) = 3 := by
          rw [List.getLast_append_of_right_ne_nil d.blocks [1, 3] (by simp)]
          rfl
        exact hlast3 hlast

@[simp] theorem blocks_vFixedEvenStepEquiv_symm_inl {j : ℕ} (hj : 2 ≤ j)
    (d : {c : Composition (2 * j - 2) // permV (2 * j - 2) c = c}) (hne : d.1.blocks ≠ []) :
    ((vFixedEvenStepEquiv hj).symm (Sum.inl d)).1.blocks =
      d.1.blocks.dropLast ++ [d.1.blocks.getLast hne + 2] := by rfl

@[simp] theorem blocks_vFixedEvenStepEquiv_symm_inr {j : ℕ} (hj : 2 ≤ j)
    (d : {c : Composition (2 * j - 4) // permV (2 * j - 4) c = c}) :
    ((vFixedEvenStepEquiv hj).symm (Sum.inr d)).1.blocks = d.1.blocks ++ [1, 3] := by rfl

private lemma card_vFixedFinset_eq_fintype_card (n : ℕ) :
    #(vFixedFinset n) = Fintype.card {c : Composition n // permV n c = c} := by
  rw [vFixedFinset_def, Fintype.card_subtype]

/-- Equality of odd and preceding even `C^V` counts:
`#(vFixedFinset (2 * j + 1)) = #(vFixedFinset (2 * j))`. -/
theorem card_vFixedFinset_two_mul_add_one_eq (j : ℕ) :
    #(vFixedFinset (2 * j + 1)) = #(vFixedFinset (2 * j)) := by
  rw [card_vFixedFinset_eq_fintype_card, card_vFixedFinset_eq_fintype_card]
  exact Fintype.card_congr (vFixedOddEquivEven j)

/-- Even-step recurrence for `C^V`: for `2 ≤ j`,
`#(vFixedFinset (2 * j)) = #(vFixedFinset (2 * j - 2)) + #(vFixedFinset (2 * j - 4))`. -/
theorem card_vFixedFinset_two_mul_rec {j : ℕ} (hj : 2 ≤ j) :
    #(vFixedFinset (2 * j)) = #(vFixedFinset (2 * j - 2)) + #(vFixedFinset (2 * j - 4)) := by
  rw [card_vFixedFinset_eq_fintype_card, card_vFixedFinset_eq_fintype_card,
    card_vFixedFinset_eq_fintype_card, Fintype.card_congr (vFixedEvenStepEquiv hj),
    Fintype.card_sum]

/-- Recurrence for `C^V`: for `5 ≤ n`,
`#(vFixedFinset n) = #(vFixedFinset (n - 2)) + #(vFixedFinset (n - 4))`. -/
theorem card_vFixedFinset_rec {n : ℕ} (hn : 5 ≤ n) :
    #(vFixedFinset n) = #(vFixedFinset (n - 2)) + #(vFixedFinset (n - 4)) := by
  rcases Nat.even_or_odd' n with ⟨j, hj | hj⟩
  · have hj_ge : 2 ≤ j := by omega
    subst hj
    exact card_vFixedFinset_two_mul_rec hj_ge
  · have hj_ge : 2 ≤ j := by omega
    subst hj
    have h1 : 2 * j + 1 - 2 = 2 * (j - 1) + 1 := by omega
    have h2 : 2 * j + 1 - 4 = 2 * (j - 2) + 1 := by omega
    have h3 : 2 * j - 2 = 2 * (j - 1) := by omega
    have h4 : 2 * j - 4 = 2 * (j - 2) := by omega
    rw [h1, h2, card_vFixedFinset_two_mul_add_one_eq j,
      card_vFixedFinset_two_mul_add_one_eq (j - 1),
      card_vFixedFinset_two_mul_add_one_eq (j - 2),
      ← h3, ← h4]
    exact card_vFixedFinset_two_mul_rec hj_ge

/-- Base value `n = 0` for `C^V`: `#(vFixedFinset 0) = 1`. -/
theorem card_vFixedFinset_zero : #(vFixedFinset 0) = 1 := by
  have heq : vFixedFinset 0 = {ones 0} := by
    ext c
    simp only [mem_vFixedFinset, permV_eq_self_iff, Finset.mem_singleton]
    refine ⟨fun _ ↦ by ext1; simp [c.blocks_eq_nil.mpr rfl], fun hc ↦ ?_⟩
    subst hc
    rw [isVFixedShape_def]
    exact ⟨fun i hi ↦ by simp at hi, fun i hi ↦ by simp at hi⟩
  rw [heq, Finset.card_singleton]

/-- Initial value `n = 1` for `C^V`: `#(vFixedFinset 1) = 1`. -/
theorem card_vFixedFinset_one : #(vFixedFinset 1) = 1 := by
  simpa using (card_vFixedFinset_two_mul_add_one_eq 0).trans card_vFixedFinset_zero

/-- Initial value `n = 2` for `C^V`: `#(vFixedFinset 2) = 0`. -/
theorem card_vFixedFinset_two : #(vFixedFinset 2) = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro c hc
  rw [mem_vFixedFinset, permV_eq_self_iff] at hc
  have h2 := two_le_length_of_isVFixedShape_of_even_pos (by omega) ⟨1, rfl⟩ hc
  have hlen : 2 ≤ c.blocks.length := by rw [c.blocks_length]; exact h2
  have hc_def := (isVFixedShape_def c).mp hc
  have h0 : c.blocks[0] = 1 := hc_def.1 0 (by omega)
  have h1 : 3 ≤ c.blocks[1] := (hc_def.2 0 (by omega)).2
  rcases c with ⟨blocks, _, hsum⟩
  dsimp only at hlen h0 h1 hsum
  match blocks with
  | [] | [_] => simp at hlen
  | a :: b :: rest =>
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
    simp only [List.sum_cons] at hsum
    omega

/-- Initial value `n = 3` for `C^V`: `#(vFixedFinset 3) = 0`. -/
theorem card_vFixedFinset_three : #(vFixedFinset 3) = 0 := by
  simpa using (card_vFixedFinset_two_mul_add_one_eq 1).trans card_vFixedFinset_two

/-- Initial value `n = 4` for `C^V`: `#(vFixedFinset 4) = 1`. -/
theorem card_vFixedFinset_four : #(vFixedFinset 4) = 1 := by
  have h := card_vFixedFinset_two_mul_rec (j := 2) (le_refl 2)
  simpa [card_vFixedFinset_two, card_vFixedFinset_zero] using h

/-- Duplicated-Fibonacci formula for `C^V` at even arguments: for `1 ≤ j`,
`#(vFixedFinset (2 * j)) = (j - 1).fib`. -/
theorem card_vFixedFinset_two_mul {j : ℕ} (hj : 1 ≤ j) :
    #(vFixedFinset (2 * j)) = (j - 1).fib := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j with
    | 0 => omega
    | 1 => simpa using card_vFixedFinset_two
    | 2 => simpa using card_vFixedFinset_four
    | m + 3 =>
      have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
      have hm2 : 1 ≤ m + 2 := Nat.le_add_left 1 (m + 1)
      have hrec := card_vFixedFinset_two_mul_rec (j := m + 3) (by omega)
      have hsub1 : 2 * (m + 3) - 2 = 2 * (m + 2) := by omega
      have hsub2 : 2 * (m + 3) - 4 = 2 * (m + 1) := by omega
      rw [hsub1, hsub2] at hrec
      rw [hrec, ih (m + 2) (by omega) hm2, ih (m + 1) (by omega) hm1]
      simpa [add_comm] using (Nat.fib_add_two (n := m)).symm

/-- Duplicated-Fibonacci formula for `C^V` at odd arguments: for `1 ≤ j`,
`#(vFixedFinset (2 * j + 1)) = (j - 1).fib`. -/
theorem card_vFixedFinset_two_mul_add_one {j : ℕ} (hj : 1 ≤ j) :
    #(vFixedFinset (2 * j + 1)) = (j - 1).fib :=
  (card_vFixedFinset_two_mul_add_one_eq j).trans (card_vFixedFinset_two_mul hj)

/-! ### Benchmarks and erratum verification -/

/-- Benchmark check for `n = 10`: `#(vFixedFinset 10) = 3`. -/
theorem card_vFixedFinset_ten : #(vFixedFinset 10) = 3 := by
  rw [card_vFixedFinset_two_mul (j := 5) (by decide)]
  decide

/-- Discrepancy witness for `vFixedFinset 6` and `vFixedFinset 8`: `#(vFixedFinset 6) = 1` and
`#(vFixedFinset 8) = 2`, while of `[1, 5]`, `[1, 3, 1, 1]`, `[1, 1, 1, 3]`, and
`[1, 1, 1, 1, 1, 1]`, only `[1, 5]` lies in `vFixedFinset 6`. -/
theorem vFixedFinset_six_and_eight_discrepancy :
    #(vFixedFinset 6) = 1 ∧ #(vFixedFinset 8) = 2 ∧
      (∃ c₁ : Composition 6, c₁.blocks = [1, 5] ∧ c₁ ∈ vFixedFinset 6) ∧
      (∃ c₂ : Composition 6, c₂.blocks = [1, 3, 1, 1] ∧ c₂ ∉ vFixedFinset 6) ∧
      (∃ c₃ : Composition 6, c₃.blocks = [1, 1, 1, 3] ∧ c₃ ∉ vFixedFinset 6) ∧
      (∃ c₄ : Composition 6, c₄.blocks = [1, 1, 1, 1, 1, 1] ∧ c₄ ∉ vFixedFinset 6) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_vFixedFinset_two_mul (j := 3) (by decide)]; decide
  · rw [card_vFixedFinset_two_mul (j := 4) (by decide)]; decide
  · refine ⟨⟨[1, 5], by decide, by decide⟩, rfl, ?_⟩
    rw [mem_vFixedFinset, permV_eq_self_iff, isVFixedShape_iff_evenPaddedPairs]
    simp only [evenPaddedPairs_def, evenPairs_cons_cons, evenPairs_nil, List.mem_singleton,
      forall_eq]
    decide
  · refine ⟨⟨[1, 3, 1, 1], by decide, by decide⟩, rfl, ?_⟩
    rw [mem_vFixedFinset, permV_eq_self_iff, isVFixedShape_iff_evenPaddedPairs]
    simp [evenPaddedPairs_def]
  · refine ⟨⟨[1, 1, 1, 3], by decide, by decide⟩, rfl, ?_⟩
    rw [mem_vFixedFinset, permV_eq_self_iff, isVFixedShape_iff_evenPaddedPairs]
    simp [evenPaddedPairs_def]
  · refine ⟨⟨[1, 1, 1, 1, 1, 1], by decide, by decide⟩, rfl, ?_⟩
    rw [mem_vFixedFinset, permV_eq_self_iff, isVFixedShape_iff_evenPaddedPairs]
    simp [evenPaddedPairs_def]

end Papers.arxiv_2307_12434
