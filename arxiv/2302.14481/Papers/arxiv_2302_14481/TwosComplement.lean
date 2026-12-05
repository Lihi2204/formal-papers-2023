module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Labbé, Jana Lepšová,
   "Dumont-Thomas complement numeration systems for $\mathbb{Z}$", arXiv:2302.14481,
   https://arxiv.org/abs/2302.14481, DOI: https://doi.org/10.5281/zenodo.14340125. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_14481.TotalOrder

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Relation with the Two's Complement Numeration System

Formalization of Section 9.1 (`main.tex:2216-2308`) of Labbé–Lepšová (`arXiv:2302.14481`):

* Two's complement numeration system (`valTwoC`, `langTwoC`, `repTwoC`), its uniqueness, and
  monotonicity with respect to `complementLT` (`≺`).
* Identification with the Dumont–Thomas complement numeration system of any `2`-uniform
  substitution with a two-sided periodic point of period `1` (Proposition 9.1
  `prop:rep_equality_2c`).

## Main declarations

* `complementLT_map_finCast`, `twoSidedPeriod_eq_one_of_isTwoSidedPeriod_one`.
* `valTwoC`, `langTwoC`, `repTwoC`, `valTwoC_repTwoC`, `repTwoC_mem_langTwoC`,
  `repTwoC_valTwoC_of_mem`, `range_repTwoC`, `existsUnique_valTwoC_eq`, `repTwoC_strictMono`.
* `maxImageLen_of_isUniform`, `accepts_letterAutomaton_of_isUniform`, `wMin_of_isUniform_two`,
  `wMax_of_isUniform_two`, `repWithPeriod_eq_repTwoC_of_twoUniform`,
  `rep_eq_repTwoC_of_twoUniform` (Proposition 9.1).

## Source correspondence

Corresponds to `main.tex` Section 9.1 (L2216–2308):
* Two's complement value map, language, and bijection: `valTwoC`, `langTwoC`, `repTwoC`,
  `existsUnique_valTwoC_eq`, `repTwoC_strictMono`.
* Proposition 9.1 (`prop:rep_equality_2c`, L2276–2304): `repWithPeriod_eq_repTwoC_of_twoUniform`,
  `rep_eq_repTwoC_of_twoUniform`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_14481

open AutomaticSequence WordMorphism

section Helpers

private lemma fin2_cases (d : Fin 2) : d = 0 ∨ d = 1 := by
  fin_cases d <;> simp

private lemma msdVal_cons_eq {k : ℕ} (d : Fin k) (v : List (Fin k)) :
    msdVal k (d :: v) = k ^ v.length * d.1 + msdVal k v := by
  simpa [List.singleton_append] using msdVal_append k [d] v

private lemma eq_or_lt_msdVal_of_length_eq {k : ℕ} :
    ∀ {u v : List (Fin k)}, u.length = v.length →
      (u = v ∧ msdVal k u = msdVal k v) ∨
      (List.Lex (· < ·) u v ∧ msdVal k u < msdVal k v) ∨
      (List.Lex (· < ·) v u ∧ msdVal k v < msdVal k u)
  | [], [], _ => Or.inl ⟨rfl, rfl⟩
  | a :: u, b :: v, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have hu_lt : msdVal k u < k ^ u.length := msdVal_lt_pow k u
    have hv_lt : msdVal k v < k ^ u.length := hlen ▸ msdVal_lt_pow k v
    rw [msdVal_cons_eq, msdVal_cons_eq, hlen]
    rcases lt_trichotomy a.1 b.1 with hab | hab | hba
    · right; left
      refine ⟨List.Lex.rel hab, ?_⟩
      have hmul : k ^ v.length * (a.1 + 1) ≤ k ^ v.length * b.1 :=
        Nat.mul_le_mul_left _ (by omega)
      rw [hlen] at hu_lt
      nlinarith
    · have haeq : a = b := Fin.ext hab
      subst haeq
      rcases eq_or_lt_msdVal_of_length_eq hlen with ⟨rfl, hval⟩ | ⟨hlex, hlt⟩ | ⟨hlex, hlt⟩
      · exact Or.inl ⟨rfl, by rw [hval]⟩
      · exact Or.inr (Or.inl ⟨List.Lex.cons hlex, by omega⟩)
      · exact Or.inr (Or.inr ⟨List.Lex.cons hlex, by omega⟩)
    · right; right
      refine ⟨List.Lex.rel hba, ?_⟩
      have hmul : k ^ v.length * (b.1 + 1) ≤ k ^ v.length * a.1 :=
        Nat.mul_le_mul_left _ (by omega)
      rw [hlen] at hv_lt
      nlinarith

private lemma eq_of_length_eq_msdVal_eq {k : ℕ} {u v : List (Fin k)}
    (hlen : u.length = v.length) (hval : msdVal k u = msdVal k v) : u = v := by
  rcases eq_or_lt_msdVal_of_length_eq hlen with ⟨h, _⟩ | ⟨_, hlt⟩ | ⟨_, hlt⟩
  · exact h
  · omega
  · omega

private lemma lex_of_length_eq_msdVal_lt {k : ℕ} {u v : List (Fin k)}
    (hlen : u.length = v.length) (hval : msdVal k u < msdVal k v) : List.Lex (· < ·) u v := by
  rcases eq_or_lt_msdVal_of_length_eq hlen with ⟨_, heq⟩ | ⟨hlex, _⟩ | ⟨_, hlt⟩
  · omega
  · exact hlex
  · omega

/-- `List.map (Fin.cast h)` preserves and reflects `complementLT`. -/
theorem complementLT_map_finCast {d₁ d₂ : ℕ} (h : d₁ = d₂) (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
    {u v : List (Fin d₁)} :
    complementLT hd₁ u v ↔ complementLT hd₂ (u.map (Fin.cast h)) (v.map (Fin.cast h)) := by
  subst h
  simp

private lemma prefix_map_finCast_iff {d₁ d₂ : ℕ} (h : d₁ = d₂) {p u : List (Fin d₁)} :
    p.map (Fin.cast h) <+: u.map (Fin.cast h) ↔ p <+: u := by
  subst h; simp

private lemma repWithPeriod_congr_period {A : Type*} [Fintype A] {η : WordMorphism A}
    (hη : η.IsSubstitution) {u : ℤ → A} {p₁ p₂ : ℕ} (hp : p₁ = p₂)
    (hu₁ : IsTwoSidedPeriod η u p₁) (hu₂ : IsTwoSidedPeriod η u p₂)
    (hseed : IsGrowingSeed η u) (n : ℤ) :
    repWithPeriod hη p₁ hu₁ hseed n = repWithPeriod hη p₂ hu₂ hseed n := by
  subst hp
  rfl

/-- If `u` has period `1`, then its canonical minimal period `twoSidedPeriod η hu` equals `1`. -/
theorem twoSidedPeriod_eq_one_of_isTwoSidedPeriod_one {A : Type*} {η : WordMorphism A}
    {u : ℤ → A} (hu : IsTwoSidedPeriodic η u) (h1 : IsTwoSidedPeriod η u 1) :
    twoSidedPeriod η hu = 1 := by
  have hpos := twoSidedPeriod_pos η hu
  have hle := twoSidedPeriod_le η hu h1
  omega

end Helpers

section TwosComplement

/-- The two's complement integer value of a binary word `w = w_{k-1}⋯w_0` (MSD-first):
`∑_{i=0}^{k-1} w_i 2^i - w_{k-1} 2^k`, with `valTwoC [] = 0`. -/
def valTwoC : List (Fin 2) → ℤ
  | [] => 0
  | d :: v => (msdVal 2 v : ℤ) - (d.1 : ℤ) * (2 ^ v.length : ℤ)

theorem valTwoC_def (w : List (Fin 2)) :
    valTwoC w = match w with
      | [] => 0
      | d :: v => (msdVal 2 v : ℤ) - (d.1 : ℤ) * (2 ^ v.length : ℤ) := by
  cases w <;> rfl

@[simp, grind =]
theorem valTwoC_nil : valTwoC [] = 0 := by rw [valTwoC_def]

@[simp, grind =]
theorem valTwoC_zero_cons (v : List (Fin 2)) : valTwoC (0 :: v) = (msdVal 2 v : ℤ) := by
  rw [valTwoC_def]; simp

@[simp, grind =]
theorem valTwoC_one_cons (v : List (Fin 2)) :
    valTwoC (1 :: v) = (msdVal 2 v : ℤ) - (2 ^ v.length : ℤ) := by
  rw [valTwoC_def]; simp

/-- Equivalent form `valTwoC (d :: v) = msdVal 2 (d :: v) - d * 2 ^ (d :: v).length`. -/
theorem valTwoC_eq_msdVal_sub (d : Fin 2) (v : List (Fin 2)) :
    valTwoC (d :: v) = (msdVal 2 (d :: v) : ℤ) - (d.1 : ℤ) * (2 ^ (d :: v).length : ℤ) := by
  rw [valTwoC_def, msdVal_cons_eq, List.length_cons]
  dsimp only
  have hpow : (2 : ℤ) ^ (v.length + 1) = (2 : ℤ) ^ v.length * 2 := _root_.pow_succ (2 : ℤ) v.length
  push_cast
  rw [hpow]
  ring

private lemma msdVal_eq_sum (w : List (Fin 2)) :
    (msdVal 2 w : ℤ) = ∑ i : Fin w.length, (w[w.length - 1 - i.1].1 : ℤ) * (2 : ℤ) ^ i.1 := by
  induction w with
  | nil => simp
  | cons d v ih =>
    rw [msdVal_cons_eq]
    push_cast
    rw [ih]
    have hsum : (∑ i : Fin (d :: v).length,
        ((d :: v)[(d :: v).length - 1 - i.1].1 : ℤ) * (2 : ℤ) ^ i.1) =
        ∑ i : Fin (v.length + 1),
          ((d :: v)[v.length + 1 - 1 - i.1].1 : ℤ) * (2 : ℤ) ^ i.1 := by
      refine Fintype.sum_equiv (finCongr List.length_cons) _ _ fun i ↦ ?_
      simp
    rw [hsum, Fin.sum_univ_castSucc, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : i.1 < v.length := i.isLt
      have hget : (d :: v)[v.length + 1 - 1 - i.castSucc.1]'(by rw [List.length_cons]; omega) =
          v[v.length - 1 - i.1] := by
        have hidx : v.length + 1 - 1 - i.castSucc.1 = (v.length - 1 - i.1) + 1 := by simp; omega
        simp only [hidx, List.getElem_cons_succ]
      rw [hget, Fin.val_castSucc]
    · simp [mul_comm]

/-- Explicit summation formula `valTwoC w = ∑_{i=0}^{k-1} w_i 2^i - w_{k-1} 2^k` for any
nonempty binary word `w = w_{k-1}⋯w_0`. -/
theorem valTwoC_eq_sum {w : List (Fin 2)} (hw : w ≠ []) :
    valTwoC w =
      (∑ i : Fin w.length, (w[w.length - 1 - i.1].1 : ℤ) * (2 : ℤ) ^ i.1) -
        ((w[0]'(List.length_pos_of_ne_nil hw)).1 : ℤ) * (2 : ℤ) ^ w.length := by
  cases w with
  | nil => exact absurd rfl hw
  | cons d v =>
    rw [valTwoC_eq_msdVal_sub, msdVal_eq_sum]
    simp

/-- Neutral prefix invariance `valTwoC (0 :: 0 :: v) = valTwoC (0 :: v)`. -/
theorem valTwoC_zero_zero_cons (v : List (Fin 2)) : valTwoC (0 :: 0 :: v) = valTwoC (0 :: v) := by
  simp

/-- Neutral prefix invariance `valTwoC (1 :: 1 :: v) = valTwoC (1 :: v)`. -/
theorem valTwoC_one_one_cons (v : List (Fin 2)) : valTwoC (1 :: 1 :: v) = valTwoC (1 :: v) := by
  simp [msdVal_cons_eq, _root_.pow_succ]
  ring

/-- The two's complement language `D^+ \ (00 D^* ∪ 11 D^*)`. -/
def langTwoC : Set (List (Fin 2)) :=
  { w : List (Fin 2) | w ≠ [] ∧ ¬ ([0, 0] <+: w) ∧ ¬ ([1, 1] <+: w) }

theorem langTwoC_def :
    langTwoC = { w : List (Fin 2) | w ≠ [] ∧ ¬ ([0, 0] <+: w) ∧ ¬ ([1, 1] <+: w) } := by
  rw [langTwoC]

theorem mem_langTwoC_iff {w : List (Fin 2)} :
    w ∈ langTwoC ↔ w ≠ [] ∧ ¬ ([0, 0] <+: w) ∧ ¬ ([1, 1] <+: w) := by
  rw [langTwoC_def]; exact Iff.rfl

/-- Structural case split for membership in `langTwoC`. -/
theorem mem_langTwoC_cases {w : List (Fin 2)} :
    w ∈ langTwoC ↔
      w = [0] ∨ w = [1] ∨ (∃ v : List (Fin 2), w = 0 :: 1 :: v) ∨
        (∃ v : List (Fin 2), w = 1 :: 0 :: v) := by
  rw [mem_langTwoC_iff]
  constructor
  · rintro ⟨hne, h00, h11⟩
    rcases w with _ | ⟨d₀, v⟩
    · exact absurd rfl hne
    · rcases v with _ | ⟨d₁, v'⟩
      · rcases fin2_cases d₀ with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · rcases fin2_cases d₀ with rfl | rfl <;> rcases fin2_cases d₁ with rfl | rfl
        · exact absurd ⟨v', rfl⟩ h00
        · exact Or.inr (Or.inr (Or.inl ⟨v', rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨v', rfl⟩))
        · exact absurd ⟨v', rfl⟩ h11
  · rintro (rfl | rfl | ⟨v, rfl⟩ | ⟨v, rfl⟩)
    · refine ⟨by simp, ?_, ?_⟩ <;> intro h <;> have := h.length_le <;> simp at this
    · refine ⟨by simp, ?_, ?_⟩ <;> intro h <;> have := h.length_le <;> simp at this
    · refine ⟨by simp, ?_, ?_⟩
      · rintro ⟨t, ht⟩; cases ht
      · rintro ⟨t, ht⟩; cases ht
    · refine ⟨by simp, ?_, ?_⟩
      · rintro ⟨t, ht⟩; cases ht
      · rintro ⟨t, ht⟩; cases ht

/-- The two's complement representation `rep_{2c} : ℤ → List (Fin 2)`:
* `0 ↦ [0]`, `-1 ↦ [1]`,
* `n ≥ 1 ↦ 0 :: bin(n)`,
* `n ≤ -2 ↦ 1 :: 0 :: padded_bin_L(n + 2^{L + 1})` where `L = ⌊log₂(-n - 1)⌋`. -/
def repTwoC (n : ℤ) : List (Fin 2) :=
  if n = 0 then [0]
  else if n = -1 then [1]
  else if 1 ≤ n then 0 :: msdCanon 2 n.toNat
  else
    let L := Nat.log 2 (-n - 1).toNat
    1 :: 0 :: msdPaddedWord 2 L (n + (2 ^ (L + 1) : ℤ)).toNat

theorem repTwoC_def (n : ℤ) :
    repTwoC n =
      if n = 0 then [0]
      else if n = -1 then [1]
      else if 1 ≤ n then 0 :: msdCanon 2 n.toNat
      else
        let L := Nat.log 2 (-n - 1).toNat
        1 :: 0 :: msdPaddedWord 2 L (n + (2 ^ (L + 1) : ℤ)).toNat := by
  rw [repTwoC]

@[simp, grind =]
theorem repTwoC_zero : repTwoC 0 = [0] := by simp [repTwoC_def]

@[simp, grind =]
theorem repTwoC_neg_one : repTwoC (-1) = [1] := by simp [repTwoC_def]

/-- Positive branch of `repTwoC`: for `n ≥ 1`, `repTwoC n = 0 :: msdCanon 2 n.toNat`. -/
theorem repTwoC_of_pos {n : ℤ} (hn : 1 ≤ n) : repTwoC n = 0 :: msdCanon 2 n.toNat := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ -1 := by omega
  simp [repTwoC_def, h0, h1, hn]

/-- Negative branch of `repTwoC` for `n ≤ -2`. -/
theorem repTwoC_of_neg {n : ℤ} (hn : n ≤ -2) :
    repTwoC n =
      let L := Nat.log 2 (-n - 1).toNat
      1 :: 0 :: msdPaddedWord 2 L (n + (2 ^ (L + 1) : ℤ)).toNat := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ -1 := by omega
  have hnot : ¬ (1 : ℤ) ≤ n := by omega
  simp [repTwoC_def, h0, h1, hnot]

private lemma neg_twoC_bounds {n : ℤ} (hn : n ≤ -2) :
    let L := Nat.log 2 (-n - 1).toNat
    (2 ^ L : ℤ) ≤ (-n - 1) ∧ (-n - 1) < (2 ^ (L + 1) : ℤ) ∧
      (n + (2 ^ (L + 1) : ℤ)).toNat < 2 ^ L ∧
      ((n + (2 ^ (L + 1) : ℤ)).toNat : ℤ) = n + (2 ^ (L + 1) : ℤ) := by
  intro L
  have hm_ne : (-n - 1).toNat ≠ 0 := by omega
  have hlo : 2 ^ L ≤ (-n - 1).toNat := Nat.pow_log_le_self 2 hm_ne
  have hhi : (-n - 1).toNat < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self one_lt_two (-n - 1).toNat
  have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [_root_.pow_succ']
  have h1 : ((2 ^ L : ℕ) : ℤ) = (2 ^ L : ℤ) := by norm_cast
  have h2 : ((2 ^ (L + 1) : ℕ) : ℤ) = (2 ^ (L + 1) : ℤ) := by norm_cast
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- Left inverse identity `valTwoC (repTwoC n) = n` for all `n : ℤ`. -/
@[simp]
theorem valTwoC_repTwoC (n : ℤ) : valTwoC (repTwoC n) = n := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · by_cases hn1 : n = -1
    · subst hn1; simp
    · have hn2 : n ≤ -2 := by omega
      obtain ⟨_, _, hlt, hcast⟩ := neg_twoC_bounds hn2
      set L := Nat.log 2 (-n - 1).toNat
      rw [repTwoC_of_neg hn2, valTwoC_one_cons, msdVal_cons_zero,
        msdVal_msdPaddedWord (k := 2) (by decide), List.length_cons,
        length_msdPaddedWord (k := 2) (by decide) hlt, hcast]
      ring
  · simp
  · have hn1 : 1 ≤ n := by omega
    rw [repTwoC_of_pos hn1, valTwoC_zero_cons, msdVal_msdCanon (k := 2) (by decide)]
    omega

private lemma head_msdCanon_two {k : ℕ} (hk : 1 ≤ k) :
    ∃ v : List (Fin 2), msdCanon 2 k = 1 :: v := by
  have hne : Nat.digits 2 k ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have hlast_ne : (Nat.digits 2 k).getLast hne ≠ 0 := Nat.getLast_digit_ne_zero 2 (by omega)
  have hlast_lt : (Nat.digits 2 k).getLast hne < 2 :=
    Nat.digits_lt_base one_lt_two (List.getLast_mem hne)
  have hlast_eq : (Nat.digits 2 k).getLast hne = 1 := by omega
  have hsplit : Nat.digits 2 k = (Nat.digits 2 k).dropLast ++ [1] := by
    conv_lhs => rw [← List.dropLast_append_getLast hne, hlast_eq]
  refine ⟨((Nat.digits 2 k).dropLast.map (Fin.ofNat 2)).reverse, ?_⟩
  rw [msdCanon_def]
  conv_lhs => rw [hsplit]
  simp

/-- Every `repTwoC n` lies in the language `langTwoC`. -/
theorem repTwoC_mem_langTwoC (n : ℤ) : repTwoC n ∈ langTwoC := by
  rw [mem_langTwoC_cases]
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · by_cases hn1 : n = -1
    · subst hn1; exact Or.inr (Or.inl repTwoC_neg_one)
    · have hn2 : n ≤ -2 := by omega
      exact Or.inr (Or.inr (Or.inr ⟨_, repTwoC_of_neg hn2⟩))
  · exact Or.inl repTwoC_zero
  · have hn1 : 1 ≤ n := by omega
    obtain ⟨v, hv⟩ := head_msdCanon_two (k := n.toNat) (by omega)
    exact Or.inr (Or.inr (Or.inl ⟨v, by rw [repTwoC_of_pos hn1, hv]⟩))

private lemma msdCanon_msdVal_one_cons (v : List (Fin 2)) :
    msdCanon 2 (msdVal 2 (1 :: v)) = 1 :: v := by
  have hv_lt : msdVal 2 v < 2 ^ v.length := msdVal_lt_pow 2 v
  have hval_eq : msdVal 2 (1 :: v) = 2 ^ v.length + msdVal 2 v := by
    simp [msdVal_cons_eq]
  have hlo : 2 ^ v.length ≤ msdVal 2 (1 :: v) := by omega
  have hhi : msdVal 2 (1 :: v) < 2 ^ (v.length + 1) := by rw [_root_.pow_succ']; omega
  have hlen1 : v.length < (Nat.digits 2 (msdVal 2 (1 :: v))).length :=
    (Nat.lt_digits_length_iff one_lt_two _).mpr hlo
  have hlen2 : (Nat.digits 2 (msdVal 2 (1 :: v))).length ≤ v.length + 1 :=
    (Nat.digits_length_le_iff one_lt_two _).mpr hhi
  have hlen : (msdCanon 2 (msdVal 2 (1 :: v))).length = (1 :: v).length := by
    simp only [msdCanon_def, List.length_reverse, List.length_map, List.length_cons]
    omega
  exact eq_of_length_eq_msdVal_eq hlen (msdVal_msdCanon (k := 2) (by decide) _)

private lemma msdPaddedWord_msdVal (v : List (Fin 2)) :
    msdPaddedWord 2 v.length (msdVal 2 v) = v := by
  have hv_lt : msdVal 2 v < 2 ^ v.length := msdVal_lt_pow 2 v
  exact eq_of_length_eq_msdVal_eq (length_msdPaddedWord (k := 2) (by decide) hv_lt)
    (msdVal_msdPaddedWord (k := 2) (by decide) v.length (msdVal 2 v))

/-- Right inverse identity `repTwoC (valTwoC w) = w` for every word `w ∈ langTwoC`. -/
theorem repTwoC_valTwoC_of_mem {w : List (Fin 2)} (hw : w ∈ langTwoC) :
    repTwoC (valTwoC w) = w := by
  rcases mem_langTwoC_cases.mp hw with rfl | rfl | ⟨v, rfl⟩ | ⟨v, rfl⟩
  · simp
  · simp
  · have hpos : 1 ≤ valTwoC (0 :: 1 :: v) := by
      rw [valTwoC_zero_cons, msdVal_cons_eq]
      have : 1 ≤ 2 ^ v.length := Nat.one_le_pow _ _ (by decide)
      simp only [Fin.val_one, mul_one]
      omega
    rw [repTwoC_of_pos hpos, valTwoC_zero_cons, Int.toNat_natCast, msdCanon_msdVal_one_cons]
  · have hv_lt : msdVal 2 v < 2 ^ v.length := msdVal_lt_pow 2 v
    have hval : valTwoC (1 :: 0 :: v) = (msdVal 2 v : ℤ) - (2 ^ (v.length + 1) : ℤ) := by
      simp [_root_.pow_succ']
    have hpowZ : ((2 ^ v.length : ℕ) : ℤ) = (2 ^ v.length : ℤ) := by norm_cast
    have hpow1Z : (2 ^ (v.length + 1) : ℤ) = 2 * (2 ^ v.length : ℤ) := by rw [_root_.pow_succ']
    have hn2 : valTwoC (1 :: 0 :: v) ≤ -2 := by omega
    have hpowNat : 2 ^ (v.length + 1) = 2 * 2 ^ v.length := by rw [_root_.pow_succ']
    have hlog : Nat.log 2 (-valTwoC (1 :: 0 :: v) - 1).toNat = v.length := by
      refine (Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).mpr ⟨?_, ?_⟩
      · omega
      · omega
    rw [repTwoC_of_neg hn2]
    dsimp only
    rw [hlog, hval]
    have hr : ((msdVal 2 v : ℤ) - (2 ^ (v.length + 1) : ℤ) +
        (2 ^ (v.length + 1) : ℤ)).toNat = msdVal 2 v := by omega
    rw [hr, msdPaddedWord_msdVal]

/-- The image of `repTwoC` equals `langTwoC`. -/
theorem range_repTwoC : Set.range repTwoC = langTwoC := by
  ext w
  exact ⟨fun ⟨n, hn⟩ ↦ hn ▸ repTwoC_mem_langTwoC n,
    fun hw ↦ ⟨valTwoC w, repTwoC_valTwoC_of_mem hw⟩⟩

/-- Every integer `n : ℤ` has a unique representation `w ∈ langTwoC` with `valTwoC w = n`. -/
theorem existsUnique_valTwoC_eq (n : ℤ) :
    ∃! w : List (Fin 2), w ∈ langTwoC ∧ valTwoC w = n :=
  ⟨repTwoC n, ⟨repTwoC_mem_langTwoC n, valTwoC_repTwoC n⟩,
    fun _ ⟨hw, hval⟩ ↦ hval ▸ (repTwoC_valTwoC_of_mem hw).symm⟩

/-- `repTwoC` is strictly increasing with respect to `complementLT` (`≺`). -/
theorem repTwoC_strictMono :
    ∀ ⦃m n : ℤ⦄, m < n → complementLT (le_refl 2) (repTwoC m) (repTwoC n) := by
  intro m n hmn
  rcases lt_or_ge m 0 with hm | hm
  · rcases lt_or_ge n 0 with hn | hn
    · by_cases hn1 : n = -1
      · subst hn1
        have hm2 : m ≤ -2 := by omega
        rw [repTwoC_of_neg hm2, repTwoC_neg_one]
        refine (complementLT_one_one_iff (le_refl 2) _ []).mpr ?_
        rw [revLT_iff]
        left
        simp
      · have hm2 : m ≤ -2 := by omega
        have hn2 : n ≤ -2 := by omega
        set Lm := Nat.log 2 (-m - 1).toNat
        set Ln := Nat.log 2 (-n - 1).toNat
        have hL_le : Ln ≤ Lm := Nat.log_mono_right (by omega)
        obtain ⟨_, _, hm_lt, hm_cast⟩ := neg_twoC_bounds hm2
        obtain ⟨_, _, hn_lt, hn_cast⟩ := neg_twoC_bounds hn2
        rw [repTwoC_of_neg hm2, repTwoC_of_neg hn2]
        refine (complementLT_one_one_iff (le_refl 2) _ _).mpr ?_
        rw [revLT_iff]
        rcases lt_or_eq_of_le hL_le with hL_lt | hL_eq
        · left
          simp only [List.length_cons, length_msdPaddedWord (k := 2) (by decide) hm_lt,
            length_msdPaddedWord (k := 2) (by decide) hn_lt]
          omega
        · right
          have hm_len : (msdPaddedWord 2 Lm (m + (2 ^ (Lm + 1) : ℤ)).toNat).length = Lm :=
            length_msdPaddedWord (k := 2) (by decide) hm_lt
          have hn_len : (msdPaddedWord 2 Ln (n + (2 ^ (Ln + 1) : ℤ)).toNat).length = Ln :=
            length_msdPaddedWord (k := 2) (by decide) hn_lt
          have hlen_eq :
              (1 :: 0 :: msdPaddedWord 2 Lm (m + (2 ^ (Lm + 1) : ℤ)).toNat).length =
              (1 :: 0 :: msdPaddedWord 2 Ln (n + (2 ^ (Ln + 1) : ℤ)).toNat).length := by
            rw [List.length_cons, List.length_cons, List.length_cons, List.length_cons,
              hm_len, hn_len, hL_eq]
          refine ⟨hlen_eq, List.Lex.cons (List.Lex.cons ?_)⟩
          refine lex_of_length_eq_msdVal_lt (hm_len.trans (hL_eq.symm ▸ hn_len.symm)) ?_
          rw [msdVal_msdPaddedWord (k := 2) (by decide),
            msdVal_msdPaddedWord (k := 2) (by decide)]
          have hm_cast' : ((m + (2 ^ (Lm + 1) : ℤ)).toNat : ℤ) = m + (2 ^ (Lm + 1) : ℤ) :=
            hm_cast
          have hn_cast' : ((n + (2 ^ (Ln + 1) : ℤ)).toNat : ℤ) = n + (2 ^ (Ln + 1) : ℤ) :=
            hn_cast
          have hpow_eq : (2 ^ (Lm + 1) : ℤ) = (2 ^ (Ln + 1) : ℤ) := by rw [hL_eq]
          exact Int.ofNat_lt.mp <| by
            rw [hm_cast', hn_cast', hpow_eq]
            exact Int.add_lt_add_right hmn _
    · have hm_head : ∃ v : List (Fin 2), repTwoC m = 1 :: v := by
        by_cases hm1 : m = -1
        · subst hm1; exact ⟨[], repTwoC_neg_one⟩
        · exact ⟨_, repTwoC_of_neg (by omega)⟩
      have hn_head : ∃ v : List (Fin 2), repTwoC n = 0 :: v := by
        by_cases hn0 : n = 0
        · subst hn0; exact ⟨[], repTwoC_zero⟩
        · exact ⟨_, repTwoC_of_pos (by omega)⟩
      obtain ⟨v₁, hv₁⟩ := hm_head
      obtain ⟨v₂, hv₂⟩ := hn_head
      rw [hv₁, hv₂]
      exact complementLT_one_zero (le_refl 2) v₁ v₂
  · by_cases hm0 : m = 0
    · subst hm0
      have hn1 : 1 ≤ n := by omega
      obtain ⟨v, hv⟩ := head_msdCanon_two (k := n.toNat) (by omega)
      rw [repTwoC_zero, repTwoC_of_pos hn1, hv]
      refine (complementLT_zero_zero_iff (le_refl 2) [] (1 :: v)).mpr ?_
      rw [radLT_iff]
      left
      simp
    · have hm1 : 1 ≤ m := by omega
      have hn1 : 1 ≤ n := by omega
      rw [repTwoC_of_pos hm1, repTwoC_of_pos hn1]
      refine (complementLT_zero_zero_iff (le_refl 2) _ _).mpr ?_
      rw [radLT_iff]
      have hdig_le : (Nat.digits 2 m.toNat).length ≤ (Nat.digits 2 n.toNat).length :=
        Nat.le_length_digits_le 2 m.toNat n.toNat (by omega)
      have hlen_le : (msdCanon 2 m.toNat).length ≤ (msdCanon 2 n.toNat).length := by
        simpa [msdCanon_def] using hdig_le
      rcases lt_or_eq_of_le hlen_le with hlt | heq
      · left; simp [hlt]
      · right
        refine ⟨by simp [heq], List.Lex.cons ?_⟩
        refine lex_of_length_eq_msdVal_lt heq ?_
        rw [msdVal_msdCanon (k := 2) (by decide), msdVal_msdCanon (k := 2) (by decide)]
        omega

section Prop9_1

/-- For a `d`-uniform morphism on a nonempty finite alphabet, `maxImageLen = d`. -/
theorem maxImageLen_of_isUniform {A : Type*} [Nonempty A] [Fintype A] {ψ : WordMorphism A}
    {d : ℕ} (hd : ψ.IsUniform d) : ψ.maxImageLen = d := by
  rw [maxImageLen_def]
  have hfun : (fun c : A ↦ (ψ.mapLetter c).length) = fun _ ↦ d :=
    funext fun c ↦ isUniform_iff.mp hd c
  rw [hfun]
  exact Finset.sup_const Finset.univ_nonempty d

/-- For a `d`-uniform morphism, `letterAutomaton ψ a` accepts every digit word. -/
theorem accepts_letterAutomaton_of_isUniform {A : Type*} [Fintype A] {ψ : WordMorphism A}
    {d : ℕ} (hd : ψ.IsUniform d) (a : A) :
    (letterAutomaton ψ a).accepts = Set.univ := by
  have : Nonempty A := ⟨a⟩
  have hmax : ψ.maxImageLen = d := maxImageLen_of_isUniform hd
  suffices h : ∀ (w : List (Fin ψ.maxImageLen)) (b : A),
      ∃ c : A, (letterAutomaton ψ a).evalFrom (some b) w = some c by
    refine Set.ext fun w ↦ ?_
    simp only [Set.mem_univ, iff_true]
    obtain ⟨c, hc⟩ := h w a
    exact (PartialDFA.mem_accepts_iff _ _).mpr
      ⟨c, by rw [letterAutomaton_accept]; exact Set.mem_univ c,
       by simpa [PartialDFA.eval_def] using hc⟩
  intro w
  induction w with
  | nil => intro b; exact ⟨b, rfl⟩
  | cons i w ih =>
    intro b
    have hi : i.1 < (ψ.mapLetter b).length := by
      rw [isUniform_iff.mp hd b, ← hmax]; exact i.isLt
    rw [PartialDFA.evalFrom_some_cons, letterAutomaton_step, List.getElem?_eq_getElem hi]
    exact ih _

/-- Neutral minimum word `W_min = [0]` for any `2`-uniform substitution at `p = 1`. -/
theorem wMin_of_isUniform_two {A : Type*} [Nonempty A] [Fintype A] {ψ : WordMorphism A}
    (h2 : ψ.IsUniform 2) (a : A) :
    let hψ := h2.isSubstitution (le_refl 2)
    wMin ψ hψ.nonErasing 1 zero_lt_one a = [digitZero hψ] := by
  intro hψ
  rw [wMin_eq_replicate hψ 1 zero_lt_one a, List.replicate_one]

/-- Neutral maximum word `W_max = [1]` for any `2`-uniform substitution at `p = 1`. -/
theorem wMax_of_isUniform_two {A : Type*} [Nonempty A] [Fintype A] {ψ : WordMorphism A}
    (h2 : ψ.IsUniform 2) (b : A) :
    let hψ := h2.isSubstitution (le_refl 2)
    wMax ψ hψ.nonErasing 1 zero_lt_one b = [digitOne hψ] := by
  intro hψ
  have hlen : (ψ.mapLetter b).length = 2 := isUniform_iff.mp h2 b
  let b₀ := (ψ.mapLetter b)[0]'(by omega)
  let b₁ := (ψ.mapLetter b)[1]'(by omega)
  let seq : Fin 1 → List A × A := fun _ ↦ ([b₀], b₁)
  have hseq : ψ.IsLetterAdmissibleSeq b seq := by
    refine isLetterAdmissibleSeq_iff.mpr ⟨isAdmissibleSeq_iff.mpr fun i hi ↦ by omega, fun _ ↦ ?_⟩
    have heq : [b₀] ++ [b₁] = ψ.mapLetter b := by
      refine List.ext_getElem (by simp [hlen]) fun j hj _ ↦ ?_
      simp only [List.length_append, List.length_singleton] at hj
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> rfl
    exact heq ▸ List.prefix_rfl
  have hsum : ψ.admissibleLengthSum seq = (ψ.iterWord b 1).length - 1 := by
    rw [admissibleLengthSum_one, iterWord_one, hlen]; rfl
  rw [wMax_def, tail_eq_admissibleDigits_of_sum_eq ψ 1 zero_lt_one b _ _ hseq hsum]
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  have hj0 : j = 0 := by simp at hj; omega
  subst hj0
  exact Fin.ext (by simp [seq])

/-- Identification of `repWithPeriod` with `repTwoC`: for any `2`-uniform substitution `ψ` and
any two-sided fixed point `β` of period `1`, `repWithPeriod` coincides (under the canonical
alphabet identification `ψ.maxImageLen = 2`) with `repTwoC`. -/
theorem repWithPeriod_eq_repTwoC_of_twoUniform {A : Type*} [Fintype A] {ψ : WordMorphism A}
    (h2 : ψ.IsUniform 2) {β : ℤ → A} (hβ : IsTwoSidedPeriod ψ β 1) :
    have hψ : ψ.IsSubstitution := @IsUniform.isSubstitution A ⟨β 0⟩ ψ 2 h2 (le_refl 2)
    have hseed : IsGrowingSeed ψ β :=
      isGrowingSeed_iff.mpr
        ⟨h2.isGrowingLetter (le_refl 2) (β (-1)), h2.isGrowingLetter (le_refl 2) (β 0)⟩
    have hmax : ψ.maxImageLen = 2 := @maxImageLen_of_isUniform A ⟨β 0⟩ _ ψ 2 h2
    (fun n ↦ (repWithPeriod hψ 1 hβ hseed n).map (Fin.cast hmax)) = repTwoC := by
  intro hψ hseed hmax
  let f : ℤ → List (Fin 2) := fun n ↦ (repWithPeriod hψ 1 hβ hseed n).map (Fin.cast hmax)
  have hf_mono : ∀ ⦃m n : ℤ⦄, m < n → complementLT (le_refl 2) (f m) (f n) := fun m n hmn ↦
    (complementLT_map_finCast hmax hψ.two_le_maxImageLen (le_refl 2)).mp
      (repWithPeriod_strictMono hψ 1 hβ hseed hmn)
  have hc0_fwd : Fin.cast hmax (digitZero hψ) = 0 := Fin.ext (by simp)
  have hc0_bwd : Fin.cast hmax.symm (0 : Fin 2) = digitZero hψ := Fin.ext (by simp)
  have hc1_bwd : Fin.cast hmax.symm (1 : Fin 2) = digitOne hψ :=
    Fin.ext (by simp)
  have hf_zero : f 0 = [0] := by
    simp [f, repWithPeriod_zero, hc0_fwd]
  have hwMin : wMin ψ hψ.nonErasing 1 zero_lt_one (β 0) = [digitZero hψ] :=
    @wMin_of_isUniform_two A ⟨β 0⟩ _ ψ h2 (β 0)
  have hwMax : wMax ψ hψ.nonErasing 1 zero_lt_one (β (-1)) = [digitOne hψ] :=
    @wMax_of_isUniform_two A ⟨β 0⟩ _ ψ h2 (β (-1))
  have hacc0 : (letterAutomaton ψ (β 0)).accepts = Set.univ :=
    accepts_letterAutomaton_of_isUniform h2 (β 0)
  have hacc1 : (letterAutomaton ψ (β (-1))).accepts = Set.univ :=
    accepts_letterAutomaton_of_isUniform h2 (β (-1))
  have hrange_f : Set.range f = langTwoC := by
    ext w
    have hinv : w ∈ Set.range f ↔
        w.map (Fin.cast hmax.symm) ∈ Set.range (repWithPeriod hψ 1 hβ hseed) := by
      constructor
      · rintro ⟨n, rfl⟩
        refine ⟨n, ?_⟩
        simp only [f, List.map_map]
        rw [show Fin.cast hmax.symm ∘ Fin.cast hmax = _root_.id by funext x; ext; simp,
          List.map_id]
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have h1 := congrArg (List.map (Fin.cast hmax)) hn
        simp only [List.map_map] at h1
        rw [show Fin.cast hmax ∘ Fin.cast hmax.symm = _root_.id by funext x; ext; simp,
          List.map_id] at h1
        exact h1
    rw [hinv, mem_range_repWithPeriod_iff hψ 1 hβ hseed, mem_langTwoC_iff]
    dsimp only
    rw [hwMin, hwMax]
    have hacc_u : w.map (Fin.cast hmax.symm) ∈ (twoSidedAutomaton ψ (β (-1)) (β 0)).accepts ↔
        w ≠ [] := by
      rw [mem_accepts_twoSidedAutomaton_iff ψ hψ (β (-1)) (β 0), hacc0, hacc1]
      constructor
      · rintro ⟨v, ⟨hv, _⟩ | ⟨hv, _⟩⟩ <;> intro hw0 <;> subst hw0 <;> simp at hv
      · intro hw_ne
        rcases w with _ | ⟨d, t⟩
        · exact absurd rfl hw_ne
        · rcases fin2_cases d with rfl | rfl
          · exact ⟨t.map (Fin.cast hmax.symm), Or.inl ⟨by simp [hc0_bwd], Set.mem_univ _⟩⟩
          · exact ⟨t.map (Fin.cast hmax.symm), Or.inr ⟨by simp [hc1_bwd], Set.mem_univ _⟩⟩
    have hlen_u : (∃ ℓ : ℕ, (w.map (Fin.cast hmax.symm)).length = ℓ * 1 + 1) ↔ w ≠ [] := by
      simp only [List.length_map, mul_one]
      constructor
      · rintro ⟨ℓ, hℓ⟩ hw0; subst hw0; simp at hℓ
      · intro hw_ne; exact ⟨w.length - 1, by have := List.length_pos_of_ne_nil hw_ne; omega⟩
    have h00_u : ([digitZero hψ, digitZero hψ] <+: w.map (Fin.cast hmax.symm)) ↔
        ([0, 0] <+: w) := by
      have heq : ([digitZero hψ, digitZero hψ] : List (Fin ψ.maxImageLen)) =
          ([0, 0] : List (Fin 2)).map (Fin.cast hmax.symm) := by
        simp [hc0_bwd]
      rw [heq, prefix_map_finCast_iff hmax.symm]
    have h11_u : ([digitOne hψ, digitOne hψ] <+: w.map (Fin.cast hmax.symm)) ↔
        ([1, 1] <+: w) := by
      have heq : ([digitOne hψ, digitOne hψ] : List (Fin ψ.maxImageLen)) =
          ([1, 1] : List (Fin 2)).map (Fin.cast hmax.symm) := by
        simp [hc1_bwd]
      rw [heq, prefix_map_finCast_iff hmax.symm]
    rw [hlen_u, hacc_u, h00_u, h11_u]
    tauto
  exact eq_of_strictMono_range_zero (complementLT_irrefl (le_refl 2))
    (complementLT_trans (le_refl 2)) hf_mono repTwoC_strictMono
    (hrange_f.trans range_repTwoC.symm) (hf_zero.trans repTwoC_zero.symm)

/-- Identification of canonical `rep` with `repTwoC`: for any `2`-uniform substitution `ψ` and
any two-sided periodic point `β` of period `1`, `twoSidedPeriod = 1` and `rep` coincides with
`repTwoC`. -/
theorem rep_eq_repTwoC_of_twoUniform {A : Type*} [Fintype A] {ψ : WordMorphism A}
    (h2 : ψ.IsUniform 2) {β : ℤ → A} (hβ : IsTwoSidedPeriod ψ β 1) :
    have hψ : ψ.IsSubstitution := @IsUniform.isSubstitution A ⟨β 0⟩ ψ 2 h2 (le_refl 2)
    have hseed : IsGrowingSeed ψ β :=
      isGrowingSeed_iff.mpr
        ⟨h2.isGrowingLetter (le_refl 2) (β (-1)), h2.isGrowingLetter (le_refl 2) (β 0)⟩
    have hmax : ψ.maxImageLen = 2 := @maxImageLen_of_isUniform A ⟨β 0⟩ _ ψ 2 h2
    (fun n ↦ (rep hψ (by rw [isTwoSidedPeriodic_def]; exact ⟨1, hβ⟩) hseed n).map
      (Fin.cast hmax)) = repTwoC := by
  intro hψ hseed hmax
  have hper : IsTwoSidedPeriodic ψ β := by rw [isTwoSidedPeriodic_def]; exact ⟨1, hβ⟩
  have hp : twoSidedPeriod ψ hper = 1 :=
    twoSidedPeriod_eq_one_of_isTwoSidedPeriod_one hper hβ
  have hrep : (fun n ↦ (rep hψ hper hseed n).map (Fin.cast hmax)) =
      (fun n ↦ (repWithPeriod hψ 1 hβ hseed n).map (Fin.cast hmax)) := by
    funext n
    rw [rep_def, repWithPeriod_congr_period hψ hp (isTwoSidedPeriod_twoSidedPeriod ψ hper) hβ]
  rw [hrep]
  exact repWithPeriod_eq_repTwoC_of_twoUniform h2 hβ

end Prop9_1

end TwosComplement

end Papers.arxiv_2302_14481
