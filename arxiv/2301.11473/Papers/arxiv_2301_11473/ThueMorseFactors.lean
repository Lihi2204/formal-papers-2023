module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Proof of a conjecture of
   Krawchuk and Rampersad", arXiv:2301.11473v1, https://arxiv.org/abs/2301.11473v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2301_11473.Defs
public import PaperLib.Combinatorics.Words.Antipower.ThueMorseOverlap

import Mathlib.Tactic

/-!
# Thue–Morse Factor Counts, Parity Decomposition, and Two-Step Recurrences

This module develops the combinatorial structure of the length-`n` factor language `tmL n` of
`TauCeti.thueMorse`, proving under standard Lean axioms that `pCount n`, `dCount n`, and
`(seCount n, eoCount n)` match `pRec`, `dRec`, and `seEoRec`, together with a finite-window
coverage certificate for `n ≤ 7`.

## Main declarations

* `tmTable32`, `thueMorse_eq_tmTable32`, `infSlice_thueMorse_eq_of_lt_32`: `32`-entry lookup
  table for `TauCeti.thueMorse` and finite slices.
* `tmL`, `pCount`, `mismatchSet`, `dCount`, `seSet`, `eoSet`, `seCount`, `eoCount`: factor
  languages and cardinalities.
* `evenExpand`, `evenOddWord`, `oddWord`, `oddEvenWord`: block-expansion maps, injectivity
  lemmas, and slice identifications.
* `tmLEven`, `tmLOdd`, `tmL_eq_even_union_odd`, `disjoint_tmLEven_tmLOdd`: unique parity
  decomposition of factors of length `n ≥ 4`.
* `pCount_eq_pRec`, `dCount_eq_dRec`, `seCount_eoCount_eq_seEoRec`, `tmL_subset_range_of_lt_8`:
  recurrence agreements for all `n : ℕ` and bounded-window factor coverage for `n ≤ 7`.

## Source correspondence

Corresponds to the structural factor-language analysis underlying `p`, `d`, `se`, and `eo` in
`kraw4.tex` (`arXiv:2301.11473`).
-/

public section

namespace Papers.arxiv_2301_11473

private lemma thueMorse_two_mul_ne_succ (k : ℕ) :
    TauCeti.thueMorse (2 * k) ≠ TauCeti.thueMorse (2 * k + 1) := by
  rw [TauCeti.thueMorse_two_mul, TauCeti.thueMorse_two_mul_add_one]
  cases TauCeti.thueMorse k <;> decide

private lemma not_thueMorse_three_consec (i : ℕ) :
    ¬ (TauCeti.thueMorse i = TauCeti.thueMorse (i + 1) ∧
       TauCeti.thueMorse (i + 1) = TauCeti.thueMorse (i + 2)) := by
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · rintro ⟨h1, _⟩
    exact absurd h1 (thueMorse_two_mul_ne_succ k)
  · rintro ⟨_, h2⟩
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
        show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega] at h2
    exact absurd h2 (thueMorse_two_mul_ne_succ (k + 1))

private lemma not_thueMorse_odd_alt_four (j : ℕ) :
    ¬ (TauCeti.thueMorse (2 * j + 1) ≠ TauCeti.thueMorse (2 * j + 2) ∧
       TauCeti.thueMorse (2 * j + 2) ≠ TauCeti.thueMorse (2 * j + 3) ∧
       TauCeti.thueMorse (2 * j + 3) ≠ TauCeti.thueMorse (2 * j + 4)) := by
  rintro ⟨h1, _, h3⟩
  rw [TauCeti.thueMorse_two_mul_add_one,
      show 2 * j + 2 = 2 * (j + 1) by omega, TauCeti.thueMorse_two_mul] at h1
  rw [show 2 * j + 3 = 2 * (j + 1) + 1 by omega, TauCeti.thueMorse_two_mul_add_one,
      show 2 * j + 4 = 2 * (j + 2) by omega, TauCeti.thueMorse_two_mul] at h3
  have h1' : TauCeti.thueMorse j = TauCeti.thueMorse (j + 1) := by
    cases h : TauCeti.thueMorse j <;> cases h' : TauCeti.thueMorse (j + 1) <;> simp_all
  have h3' : TauCeti.thueMorse (j + 1) = TauCeti.thueMorse (j + 2) := by
    cases h : TauCeti.thueMorse (j + 1) <;> cases h' : TauCeti.thueMorse (j + 2) <;> simp_all
  exact not_thueMorse_three_consec j ⟨h1', h3'⟩

/-! ### Fast 32-entry Thue–Morse lookup -/

/-- Explicit 32-entry lookup table of `TauCeti.thueMorse i` for `i < 32`. -/
@[expose] def tmTable32 : List Bool :=
  [false, true, true, false, true, false, false, true,
   true, false, false, true, false, true, true, false,
   true, false, false, true, false, true, true, false,
   false, true, true, false, true, false, false, true]

private def tmFast : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, n =>
    if n = 0 then false
    else if n % 2 = 0 then tmFast f (n / 2) else !tmFast f (n / 2)

private lemma tmFast_eq_thueMorse :
    ∀ {f n : ℕ}, n ≤ f → tmFast f n = TauCeti.thueMorse n
  | 0, n, hn => by
    obtain rfl : n = 0 := by omega
    exact TauCeti.thueMorse_zero.symm
  | f + 1, n, hn => by
    by_cases hn0 : n = 0
    · subst hn0; simp [tmFast, TauCeti.thueMorse_zero]
    · by_cases hev : n % 2 = 0
      · simp only [tmFast, hn0, ↓reduceIte, hev]
        rw [tmFast_eq_thueMorse (f := f) (n := n / 2) (by omega)]
        conv_rhs => rw [show n = 2 * (n / 2) by omega, TauCeti.thueMorse_two_mul]
      · simp only [tmFast, hn0, ↓reduceIte, hev]
        rw [tmFast_eq_thueMorse (f := f) (n := n / 2) (by omega)]
        conv_rhs => rw [show n = 2 * (n / 2) + 1 by omega, TauCeti.thueMorse_two_mul_add_one]

private lemma tmFast_eq_tmTable32 :
    ∀ i : Fin 32, tmFast 32 i.1 = tmTable32[i.1]'(by simp [tmTable32]) := by decide

/-- Exact evaluation of `TauCeti.thueMorse i` for `i < 32` via `tmTable32`. -/
theorem thueMorse_eq_tmTable32 {i : ℕ} (hi : i < 32) :
    TauCeti.thueMorse i = tmTable32[i]'(by simp [tmTable32]; omega) := by
  rw [← tmFast_eq_thueMorse (f := 32) hi.le]; exact tmFast_eq_tmTable32 ⟨i, hi⟩

/-- Exact evaluation of `InfiniteWord.infSlice TauCeti.thueMorse i n` for `i + n ≤ 32`. -/
theorem infSlice_thueMorse_eq_of_lt_32 {i n : ℕ} (hin : i + n ≤ 32) :
    InfiniteWord.infSlice TauCeti.thueMorse i n =
      (List.range n).map fun k ↦ tmTable32[i + k]! := by
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  have hk : k < n := by simpa using hk₁
  have hlen : i + k < tmTable32.length := by simp [tmTable32]; omega
  rw [InfiniteWord.getElem_infSlice, List.getElem_map, List.getElem_range,
    thueMorse_eq_tmTable32 (by omega), getElem!_pos tmTable32 (i + k) hlen]

/-! ### Factor languages, specialized factor sets, and block-expansion maps -/

/-- The set of length-`n` factors of `TauCeti.thueMorse`. -/
abbrev tmL (n : ℕ) : Set (List Bool) :=
  InfiniteWord.oneSidedLanguageOfLength TauCeti.thueMorse n
/-- `tmL n` is finite for every `n : ℕ`. -/
theorem tmL_finite (n : ℕ) : (tmL n).Finite :=
  InfiniteWord.oneSidedLanguageOfLength_finite TauCeti.thueMorse n

/-- Subword complexity `p(n)` of `TauCeti.thueMorse`. -/
noncomputable def pCount (n : ℕ) : ℕ := InfiniteWord.oneSidedComplexity TauCeti.thueMorse n
/-- Defining equation for `pCount`. -/
theorem pCount_def (n : ℕ) :
    pCount n = InfiniteWord.oneSidedComplexity TauCeti.thueMorse n := by rfl
/-- `pCount n` equals `(tmL n).ncard`. -/
theorem pCount_eq_ncard (n : ℕ) : pCount n = (tmL n).ncard := by rfl

/-- Length-`(n + 1)` factors of `TauCeti.thueMorse` with distinct first and last letters. -/
def mismatchSet (n : ℕ) : Set (List Bool) := {u ∈ tmL (n + 1) | u.head? ≠ u.getLast?}
/-- Defining equation for `mismatchSet`. -/
theorem mismatchSet_def (n : ℕ) :
    mismatchSet n = {u ∈ tmL (n + 1) | u.head? ≠ u.getLast?} := by rfl
/-- Membership characterization for `mismatchSet`. -/
@[simp] theorem mem_mismatchSet_iff {n : ℕ} {u : List Bool} :
    u ∈ mismatchSet n ↔ u ∈ tmL (n + 1) ∧ u.head? ≠ u.getLast? := by rfl
/-- `mismatchSet n` is a subset of `tmL (n + 1)`. -/
theorem mismatchSet_subset_tmL (n : ℕ) : mismatchSet n ⊆ tmL (n + 1) := fun _ hu ↦ hu.1
/-- `mismatchSet n` is finite. -/
theorem mismatchSet_finite (n : ℕ) : (mismatchSet n).Finite :=
  (tmL_finite (n + 1)).subset (mismatchSet_subset_tmL n)

/-- Cardinality `d(n)` of `mismatchSet n`. -/
noncomputable def dCount (n : ℕ) : ℕ := (mismatchSet n).ncard
/-- Defining equation for `dCount`. -/
theorem dCount_def (n : ℕ) : dCount n = (mismatchSet n).ncard := by rfl
/-- `dCount n ≤ pCount (n + 1)`. -/
theorem dCount_le_pCount (n : ℕ) : dCount n ≤ pCount (n + 1) :=
  Set.ncard_le_ncard (mismatchSet_subset_tmL n) (tmL_finite (n + 1))

/-- Length-`(n + 1)` factors `u` whose cyclic left shift `u.drop 1 ++ [u[0]]` is a factor. -/
def seSet (n : ℕ) : Set (List Bool) :=
  {u ∈ tmL (n + 1) | u.drop 1 ++ [u.headD false] ∈ tmL (n + 1)}
/-- Defining equation for `seSet`. -/
theorem seSet_def (n : ℕ) :
    seSet n = {u ∈ tmL (n + 1) | u.drop 1 ++ [u.headD false] ∈ tmL (n + 1)} := by rfl
/-- Membership characterization for `seSet`. -/
@[simp] theorem mem_seSet_iff {n : ℕ} {u : List Bool} :
    u ∈ seSet n ↔ u ∈ tmL (n + 1) ∧ u.drop 1 ++ [u.headD false] ∈ tmL (n + 1) := by rfl
/-- `seSet n` is finite. -/
theorem seSet_finite (n : ℕ) : (seSet n).Finite := (tmL_finite (n + 1)).subset fun _ hu ↦ hu.1

/-- Length-`(n + 1)` factors `u` whose complement shift `u.drop 1 ++ [!u[0]]` is a factor. -/
def eoSet (n : ℕ) : Set (List Bool) :=
  {u ∈ tmL (n + 1) | u.drop 1 ++ [!(u.headD false)] ∈ tmL (n + 1)}
/-- Defining equation for `eoSet`. -/
theorem eoSet_def (n : ℕ) :
    eoSet n = {u ∈ tmL (n + 1) | u.drop 1 ++ [!(u.headD false)] ∈ tmL (n + 1)} := by rfl
/-- Membership characterization for `eoSet`. -/
@[simp] theorem mem_eoSet_iff {n : ℕ} {u : List Bool} :
    u ∈ eoSet n ↔ u ∈ tmL (n + 1) ∧ u.drop 1 ++ [!(u.headD false)] ∈ tmL (n + 1) := by rfl
/-- `eoSet n` is finite. -/
theorem eoSet_finite (n : ℕ) : (eoSet n).Finite := (tmL_finite (n + 1)).subset fun _ hu ↦ hu.1

/-- Cardinality `se(n)` of `seSet n`. -/
noncomputable def seCount (n : ℕ) : ℕ := (seSet n).ncard
/-- Defining equation for `seCount`. -/
theorem seCount_def (n : ℕ) : seCount n = (seSet n).ncard := by rfl
/-- Cardinality `eo(n)` of `eoSet n`. -/
noncomputable def eoCount (n : ℕ) : ℕ := (eoSet n).ncard
/-- Defining equation for `eoCount`. -/
theorem eoCount_def (n : ℕ) : eoCount n = (eoSet n).ncard := by rfl

/-- Thue–Morse morphism expansion `b ↦ [b, !b]`. -/
def evenExpand (u : List Bool) : List Bool := u.flatMap fun b ↦ [b, !b]
/-- Defining equation for `evenExpand`. -/
theorem evenExpand_def (u : List Bool) : evenExpand u = u.flatMap fun b ↦ [b, !b] := by rfl
/-- `evenExpand` on `[]`. -/
@[simp] theorem evenExpand_nil : evenExpand [] = [] := by rfl
/-- `evenExpand` on `b :: u`. -/
@[simp] theorem evenExpand_cons (b : Bool) (u : List Bool) :
    evenExpand (b :: u) = b :: (!b) :: evenExpand u := by rfl
/-- `evenExpand` distributes over concatenation. -/
theorem evenExpand_append (u v : List Bool) :
    evenExpand (u ++ v) = evenExpand u ++ evenExpand v := by simp [evenExpand]
/-- Length of `evenExpand u`. -/
@[simp] theorem length_evenExpand (u : List Bool) : (evenExpand u).length = 2 * u.length := by
  induction u with | nil => rfl | cons _ _ ih => simp [ih]; omega

/-- Element lookup for `evenExpand u`. -/
theorem getElem_evenExpand {u : List Bool} {j : ℕ} (hj : j < (evenExpand u).length) :
    (evenExpand u)[j] =
      if j % 2 = 0 then u[j / 2]'(by rw [length_evenExpand] at hj; omega)
      else !(u[j / 2]'(by rw [length_evenExpand] at hj; omega)) := by
  induction u generalizing j with
  | nil => simp at hj
  | cons b u ih =>
    rcases j with _ | _ | j
    · rfl
    · rfl
    · simp only [evenExpand_cons, List.getElem_cons_succ, show (j + 2) % 2 = j % 2 by omega,
        show (j + 2) / 2 = j / 2 + 1 by omega]
      exact ih (by simp only [length_evenExpand, List.length_cons] at hj ⊢; omega)

/-- `evenExpand` is globally injective. -/
theorem evenExpand_injective : Function.Injective evenExpand := by
  intro u v huv
  refine List.ext_getElem (by simpa [length_evenExpand] using congrArg List.length huv)
    fun k hk₁ hk₂ ↦ ?_
  have h2k₁ : 2 * k < (evenExpand u).length := by rw [length_evenExpand]; omega
  have h2k₂ : 2 * k < (evenExpand v).length := by rw [length_evenExpand]; omega
  have hget := congrArg (fun l ↦ l[2 * k]?) huv
  rw [List.getElem?_eq_getElem h2k₁, List.getElem?_eq_getElem h2k₂,
    getElem_evenExpand h2k₁, getElem_evenExpand h2k₂] at hget
  simpa using hget

/-- Even-start odd-length expansion `(evenExpand v).dropLast`. -/
def evenOddWord (v : List Bool) : List Bool := (evenExpand v).dropLast
/-- Defining equation for `evenOddWord`. -/
theorem evenOddWord_def (v : List Bool) : evenOddWord v = (evenExpand v).dropLast := by rfl
/-- `evenOddWord` on `[]`. -/
@[simp] theorem evenOddWord_nil : evenOddWord [] = [] := by rfl
/-- Length of `evenOddWord v`. -/
@[simp] theorem length_evenOddWord (v : List Bool) :
    (evenOddWord v).length = 2 * v.length - 1 := by simp [evenOddWord]
/-- `evenOddWord` on `u ++ [b]`. -/
theorem evenOddWord_append_singleton (u : List Bool) (b : Bool) :
    evenOddWord (u ++ [b]) = evenExpand u ++ [b] := by simp [evenOddWord, evenExpand_append]
/-- Decomposition of `evenOddWord v` for nonempty `v`. -/
theorem evenOddWord_eq_evenExpand_dropLast {v : List Bool} (hv : v ≠ []) :
    evenOddWord v = evenExpand v.dropLast ++ [v.getLast hv] := by
  conv_lhs => rw [← List.dropLast_append_getLast hv]
  exact evenOddWord_append_singleton v.dropLast (v.getLast hv)

/-- `evenOddWord` is injective on lists of fixed length `m + 1`. -/
theorem evenOddWord_injective_of_length {m : ℕ} {u v : List Bool}
    (hu : u.length = m + 1) (hv : v.length = m + 1)
    (h : evenOddWord u = evenOddWord v) : u = v := by
  have hu0 := List.ne_nil_of_length_eq_add_one hu; have hv0 := List.ne_nil_of_length_eq_add_one hv
  rw [evenOddWord_eq_evenExpand_dropLast hu0, evenOddWord_eq_evenExpand_dropLast hv0] at h
  obtain ⟨hdrop, hlast⟩ := List.append_inj h (by simp [hu, hv])
  rw [← List.dropLast_append_getLast hu0, ← List.dropLast_append_getLast hv0,
    evenExpand_injective hdrop, hlast]

/-- Odd-start odd-length expansion `(evenExpand v).drop 1`. -/
def oddWord (v : List Bool) : List Bool := (evenExpand v).drop 1
/-- Defining equation for `oddWord`. -/
theorem oddWord_def (v : List Bool) : oddWord v = (evenExpand v).drop 1 := by rfl
/-- `oddWord` on `[]`. -/
@[simp] theorem oddWord_nil : oddWord [] = [] := by rfl
/-- `oddWord` on `b :: u`. -/
@[simp] theorem oddWord_cons (b : Bool) (u : List Bool) :
    oddWord (b :: u) = (!b) :: evenExpand u := by rfl
/-- Length of `oddWord v`. -/
@[simp] theorem length_oddWord (v : List Bool) :
    (oddWord v).length = 2 * v.length - 1 := by simp [oddWord]

/-- `oddWord` is injective on lists of fixed length `m + 1`. -/
theorem oddWord_injective_of_length {m : ℕ} {u v : List Bool}
    (hu : u.length = m + 1) (hv : v.length = m + 1) (h : oddWord u = oddWord v) : u = v := by
  rcases u with _ | ⟨a, u⟩; · simp at hu
  rcases v with _ | ⟨b, v⟩; · simp at hv
  simp only [oddWord_cons, List.cons.injEq] at h
  rw [Bool.not_inj h.1, evenExpand_injective h.2]

/-- Odd-start even-length expansion `((evenExpand v).drop 1).dropLast`. -/
def oddEvenWord (v : List Bool) : List Bool := ((evenExpand v).drop 1).dropLast
/-- Defining equation for `oddEvenWord`. -/
theorem oddEvenWord_def (v : List Bool) :
    oddEvenWord v = ((evenExpand v).drop 1).dropLast := by rfl
/-- `oddEvenWord` on `[]`. -/
@[simp] theorem oddEvenWord_nil : oddEvenWord [] = [] := by rfl
/-- Length of `oddEvenWord v`. -/
@[simp] theorem length_oddEvenWord (v : List Bool) :
    (oddEvenWord v).length = 2 * v.length - 2 := by simp [oddEvenWord]; omega

/-- `oddEvenWord` on `a :: u` for nonempty `u`. -/
theorem oddEvenWord_cons {a : Bool} {u : List Bool} (hu : u ≠ []) :
    oddEvenWord (a :: u) = (!a) :: evenOddWord u := by
  have hev : evenExpand u ≠ [] := List.ne_nil_of_length_pos (by simp [List.length_pos_iff.mpr hu])
  rw [oddEvenWord, evenExpand_cons, List.drop_succ_cons, List.drop_zero,
    List.dropLast_cons_of_ne_nil hev]; rfl

/-- `oddEvenWord` on `u ++ [b]` for nonempty `u`. -/
theorem oddEvenWord_append_singleton {u : List Bool} (hu : u ≠ []) (b : Bool) :
    oddEvenWord (u ++ [b]) = oddWord u ++ [b] := by
  rcases u with _ | ⟨a, u⟩
  · exact absurd rfl hu
  · simp only [oddEvenWord, List.cons_append, evenExpand_cons, evenExpand_append, evenExpand_nil,
      List.drop_succ_cons, List.drop_zero]
    rw [show (!a) :: (evenExpand u ++ [b, !b]) = ((!a) :: (evenExpand u ++ [b])) ++ [!b] by
      simp [List.append_assoc], List.dropLast_concat]
    simp [oddWord_cons]

/-- `oddEvenWord` is injective on lists of fixed length `m + 1` when `1 ≤ m`. -/
theorem oddEvenWord_injective_of_length {m : ℕ} (hm : 1 ≤ m) {u v : List Bool}
    (hu : u.length = m + 1) (hv : v.length = m + 1)
    (h : oddEvenWord u = oddEvenWord v) : u = v := by
  rcases u with _ | ⟨a, u⟩; · simp at hu
  rcases v with _ | ⟨b, v⟩; · simp at hv
  have hu0 := List.ne_nil_of_length_pos (by simp at hu; omega : 0 < u.length)
  have hv0 := List.ne_nil_of_length_pos (by simp at hv; omega : 0 < v.length)
  rw [oddEvenWord_cons hu0, oddEvenWord_cons hv0, List.cons.injEq] at h
  obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le hm
  rw [Bool.not_inj h.1, evenOddWord_injective_of_length (m := m')
    (by simp at hu; omega) (by simp at hv; omega) h.2]

private lemma drop_one_evenOddWord (v : List Bool) : (evenOddWord v).drop 1 = oddEvenWord v := by
  cases v with | nil => rfl | cons a v =>
    simp only [evenOddWord, evenExpand_cons, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
    rfl

private lemma drop_one_oddEvenWord {v : List Bool} (hv : 2 ≤ v.length) :
    (oddEvenWord v).drop 1 = evenOddWord (v.drop 1) := by
  cases v with | nil => simp at hv | cons _ _ =>
    rw [oddEvenWord_cons (List.ne_nil_of_length_pos (by simp at hv; omega))]; rfl

private lemma getLast_eq_getLastD {v : List Bool} (hv : v ≠ []) :
    v.getLast hv = v.getLastD false := by
  cases v with | nil => exact absurd rfl hv | cons _ _ =>
    rw [List.getLast_eq_getLastD, List.getLastD_cons]

private lemma evenExpand_eq_evenOddWord_append {v : List Bool} (hv : v ≠ []) :
    evenExpand v = evenOddWord v ++ [!(v.getLastD false)] := by
  conv_lhs => rw [← List.dropLast_append_getLast hv]
  rw [evenOddWord_eq_evenExpand_dropLast hv, evenExpand_append, getLast_eq_getLastD hv]
  simp [List.append_assoc]

private lemma oddWord_eq_oddEvenWord_append {v : List Bool} (hv : v ≠ []) :
    oddWord v = oddEvenWord v ++ [!(v.getLastD false)] := by
  have hlen : 1 ≤ (evenOddWord v).length := by
    have := List.length_pos_of_ne_nil hv; simp only [length_evenOddWord]; omega
  rw [oddWord_def, evenExpand_eq_evenOddWord_append hv, List.drop_append_of_le_length hlen,
    drop_one_evenOddWord]

private lemma evenExpand_ends {v : List Bool} (hv : v ≠ []) :
    (evenExpand v).headD false = v.headD false ∧
      (evenExpand v).getLastD false = !(v.getLastD false) := by
  refine ⟨by cases v with | nil => exact absurd rfl hv | cons => rfl, ?_⟩
  rw [evenExpand_eq_evenOddWord_append hv, List.getLastD_concat]

private lemma evenOddWord_ends {v : List Bool} (hv : v ≠ []) :
    (evenOddWord v).headD false = v.headD false ∧
      (evenOddWord v).getLastD false = v.getLastD false := by
  refine ⟨?_, by rw [evenOddWord_eq_evenExpand_dropLast hv, List.getLastD_concat,
    getLast_eq_getLastD hv]⟩
  cases v with | nil => exact absurd rfl hv | cons a v =>
    simp [evenOddWord, List.dropLast_cons_of_ne_nil (List.cons_ne_nil (!a) (evenExpand v))]

private lemma oddWord_ends {v : List Bool} (hv : v ≠ []) :
    (oddWord v).headD false = !(v.headD false) ∧
      (oddWord v).getLastD false = !(v.getLastD false) :=
  ⟨by cases v with | nil => exact absurd rfl hv | cons => rfl,
    by rw [oddWord_eq_oddEvenWord_append hv, List.getLastD_concat]⟩

private lemma oddEvenWord_ends {v : List Bool} (hv : 2 ≤ v.length) :
    (oddEvenWord v).headD false = !(v.headD false) ∧
      (oddEvenWord v).getLastD false = v.getLastD false := by
  have hv0 := List.ne_nil_of_length_pos (by omega : 0 < v.length)
  have hdl := List.ne_nil_of_length_pos (by simp; omega : 0 < v.dropLast.length)
  refine ⟨?_, ?_⟩
  · cases v with
    | nil => simp at hv
    | cons _ _ => rw [oddEvenWord_cons (List.ne_nil_of_length_pos (by simp at hv; omega))]; rfl
  · conv_lhs => rw [← List.dropLast_append_getLast hv0]
    rw [oddEvenWord_append_singleton hdl, List.getLastD_concat, getLast_eq_getLastD hv0]

/-! ### Slice identities and unique parity decomposition (`n ≥ 4`) -/

/-- Even-start, even-length slice identity for `TauCeti.thueMorse`. -/
theorem infSlice_two_mul_even (i m : ℕ) :
    InfiniteWord.infSlice TauCeti.thueMorse (2 * i) (2 * m) =
      evenExpand (InfiniteWord.infSlice TauCeti.thueMorse i m) := by
  refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
  have hj : j < 2 * m := by simpa using hj₁
  rw [InfiniteWord.getElem_infSlice, getElem_evenExpand hj₂]
  split_ifs
  · rw [show 2 * i + j = 2 * (i + j / 2) by omega, TauCeti.thueMorse_two_mul,
      InfiniteWord.getElem_infSlice]
  · rw [show 2 * i + j = 2 * (i + j / 2) + 1 by omega, TauCeti.thueMorse_two_mul_add_one,
      InfiniteWord.getElem_infSlice]

/-- Even-start, odd-length slice identity for `TauCeti.thueMorse`. -/
theorem infSlice_two_mul_odd (i m : ℕ) :
    InfiniteWord.infSlice TauCeti.thueMorse (2 * i) (2 * m + 1) =
      evenOddWord (InfiniteWord.infSlice TauCeti.thueMorse i (m + 1)) := by
  have h := congrArg List.dropLast (infSlice_two_mul_even i (m + 1))
  rwa [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, InfiniteWord.infSlice_add,
    InfiniteWord.infSlice_one, List.dropLast_concat] at h

/-- Odd-start, odd-length slice identity for `TauCeti.thueMorse`. -/
theorem infSlice_two_mul_add_one_odd (i m : ℕ) :
    InfiniteWord.infSlice TauCeti.thueMorse (2 * i + 1) (2 * m + 1) =
      oddWord (InfiniteWord.infSlice TauCeti.thueMorse i (m + 1)) := by
  have h := congrArg (List.drop 1) (infSlice_two_mul_even i (m + 1))
  rwa [InfiniteWord.infSlice_drop, show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at h

/-- Odd-start, even-length slice identity for `TauCeti.thueMorse`. -/
theorem infSlice_two_mul_add_one_even (i m : ℕ) :
    InfiniteWord.infSlice TauCeti.thueMorse (2 * i + 1) (2 * m) =
      oddEvenWord (InfiniteWord.infSlice TauCeti.thueMorse i (m + 1)) := by
  have h := congrArg List.dropLast (infSlice_two_mul_add_one_odd i m)
  rwa [InfiniteWord.infSlice_add, InfiniteWord.infSlice_one, List.dropLast_concat] at h

/-- Length-`n` factors of `TauCeti.thueMorse` occurring at an even starting index. -/
def tmLEven (n : ℕ) : Set (List Bool) :=
  {u | ∃ i : ℕ, InfiniteWord.infSlice TauCeti.thueMorse (2 * i) n = u}
/-- Defining equation for `tmLEven`. -/
theorem tmLEven_def (n : ℕ) :
    tmLEven n = {u | ∃ i : ℕ, InfiniteWord.infSlice TauCeti.thueMorse (2 * i) n = u} := by rfl
/-- Membership characterization for `tmLEven`. -/
@[simp] theorem mem_tmLEven_iff {n : ℕ} {u : List Bool} :
    u ∈ tmLEven n ↔ ∃ i : ℕ, InfiniteWord.infSlice TauCeti.thueMorse (2 * i) n = u := by rfl

/-- Length-`n` factors of `TauCeti.thueMorse` occurring at an odd starting index. -/
def tmLOdd (n : ℕ) : Set (List Bool) :=
  {u | ∃ i : ℕ, InfiniteWord.infSlice TauCeti.thueMorse (2 * i + 1) n = u}
/-- Defining equation for `tmLOdd`. -/
theorem tmLOdd_def (n : ℕ) :
    tmLOdd n = {u | ∃ i : ℕ, InfiniteWord.infSlice TauCeti.thueMorse (2 * i + 1) n = u} := by rfl
/-- Membership characterization for `tmLOdd`. -/
@[simp] theorem mem_tmLOdd_iff {n : ℕ} {u : List Bool} :
    u ∈ tmLOdd n ↔ ∃ i : ℕ, InfiniteWord.infSlice TauCeti.thueMorse (2 * i + 1) n = u := by rfl

/-- Every length-`n` factor of `TauCeti.thueMorse` occurs at an even or odd starting index. -/
theorem tmL_eq_even_union_odd (n : ℕ) : tmL n = tmLEven n ∪ tmLOdd n := by
  ext u
  simp only [InfiniteWord.mem_oneSidedLanguageOfLength_iff, Set.mem_union,
    mem_tmLEven_iff, mem_tmLOdd_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨k, hk⟩ ↦ ⟨2 * k, hk⟩)
    (fun ⟨k, hk⟩ ↦ ⟨2 * k + 1, hk⟩)⟩
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · exact Or.inl ⟨k, hi⟩
  · exact Or.inr ⟨k, hi⟩

/-- For `n ≥ 4`, even-start and odd-start factor sets of `TauCeti.thueMorse` are disjoint. -/
theorem disjoint_tmLEven_tmLOdd {n : ℕ} (hn : 4 ≤ n) : Disjoint (tmLEven n) (tmLOdd n) := by
  rw [Set.disjoint_left]; rintro u ⟨i, rfl⟩ ⟨j, hj⟩
  have hget : ∀ k < 4, TauCeti.thueMorse (2 * i + k) = TauCeti.thueMorse (2 * j + 1 + k) := by
    intro k hk; have hq := congrArg (fun l ↦ l[k]?) hj
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega),
      InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice] at hq
    exact Option.some.inj hq.symm
  refine not_thueMorse_odd_alt_four j ⟨?_, ?_, ?_⟩
  · rw [← hget 0 (by omega), ← hget 1 (by omega)]; exact thueMorse_two_mul_ne_succ i
  · simpa [Nat.mul_add, Nat.add_assoc] using thueMorse_two_mul_ne_succ (j + 1)
  · rw [← hget 2 (by omega), ← hget 3 (by omega)]
    simpa [Nat.mul_add, Nat.add_assoc] using thueMorse_two_mul_ne_succ (i + 1)

private lemma slice_image_eq {k : ℕ} {P : ℕ → List Bool} {f : List Bool → List Bool}
    (hP : ∀ i, P i = f (InfiniteWord.infSlice TauCeti.thueMorse i k)) :
    {u | ∃ i : ℕ, P i = u} = f '' tmL k := by
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_image, InfiniteWord.mem_oneSidedLanguageOfLength_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨_, ⟨i, rfl⟩, hi ▸ (hP i).symm⟩, fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi ▸ hP i⟩⟩

/-- Exact image characterization of `tmLEven (2 * m)`. -/
theorem tmLEven_two_mul (m : ℕ) : tmLEven (2 * m) = evenExpand '' tmL m :=
  slice_image_eq fun i ↦ infSlice_two_mul_even i m

/-- Exact image characterization of `tmLOdd (2 * m)`. -/
theorem tmLOdd_two_mul (m : ℕ) : tmLOdd (2 * m) = oddEvenWord '' tmL (m + 1) :=
  slice_image_eq fun i ↦ infSlice_two_mul_add_one_even i m

/-- Exact image characterization of `tmLEven (2 * m + 1)`. -/
theorem tmLEven_two_mul_add_one (m : ℕ) : tmLEven (2 * m + 1) = evenOddWord '' tmL (m + 1) :=
  slice_image_eq fun i ↦ infSlice_two_mul_odd i m

/-- Exact image characterization of `tmLOdd (2 * m + 1)`. -/
theorem tmLOdd_two_mul_add_one (m : ℕ) : tmLOdd (2 * m + 1) = oddWord '' tmL (m + 1) :=
  slice_image_eq fun i ↦ infSlice_two_mul_add_one_odd i m

/-- Dropping the first or last letter of a length-`(n + 1)` factor yields a length-`n` factor. -/
theorem tmL_take_drop {n : ℕ} {u : List Bool} (hu : u ∈ tmL (n + 1)) :
    u.dropLast ∈ tmL n ∧ u.drop 1 ∈ tmL n := by
  obtain ⟨i, rfl⟩ := hu
  exact ⟨⟨i, by rw [InfiniteWord.infSlice_add, InfiniteWord.infSlice_one, List.dropLast_concat]⟩,
    ⟨i + 1, by rw [InfiniteWord.infSlice_drop, Nat.add_sub_cancel]⟩⟩

private lemma tmL_len {n : ℕ} {u : List Bool} (hu : u ∈ tmL n) : u.length = n :=
  InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hu

private lemma ne_nil_of_mem_tmL {n : ℕ} {v : List Bool} (hv : v ∈ tmL (n + 1)) : v ≠ [] :=
  List.ne_nil_of_length_pos (by rw [tmL_len hv]; omega)

private lemma bool_eq_not_iff (a b : Bool) : (a = !b) ↔ a ≠ b := by cases a <;> cases b <;> decide
private lemma bool_ne_not_iff (a b : Bool) : (a ≠ !b) ↔ a = b := by cases a <;> cases b <;> decide
private lemma bool_not_ne_iff (a b : Bool) : ((!a) ≠ b) ↔ a = b := by
  cases a <;> cases b <;> decide

private lemma injOn_evenOddWord {m : ℕ} {S : Set (List Bool)} (hS : S ⊆ tmL (m + 1)) :
    Set.InjOn evenOddWord S := fun _ hu _ hv huv ↦
  evenOddWord_injective_of_length (tmL_len (hS hu)) (tmL_len (hS hv)) huv

private lemma injOn_oddWord {m : ℕ} {S : Set (List Bool)} (hS : S ⊆ tmL (m + 1)) :
    Set.InjOn oddWord S := fun _ hu _ hv huv ↦
  oddWord_injective_of_length (tmL_len (hS hu)) (tmL_len (hS hv)) huv

private lemma injOn_oddEvenWord {m : ℕ} (hm : 1 ≤ m) {S : Set (List Bool)}
    (hS : S ⊆ tmL (m + 1)) : Set.InjOn oddEvenWord S := fun _ hu _ hv huv ↦
  oddEvenWord_injective_of_length hm (tmL_len (hS hu)) (tmL_len (hS hv)) huv

private lemma inter_image_eq {α β : Type*} {S : Set β} {L T : Set α} {f : α → β}
    (hTL : T ⊆ L) (hiff : ∀ v ∈ L, f v ∈ S ↔ v ∈ T) : S ∩ f '' L = f '' T := by
  ext u; simp only [Set.mem_inter_iff, Set.mem_image]
  exact ⟨fun ⟨hu, v, hv, hvu⟩ ↦ ⟨v, (hiff v hv).1 (hvu ▸ hu), hvu⟩,
    fun ⟨v, hv, hvu⟩ ↦ ⟨hvu ▸ (hiff v (hTL hv)).2 hv, v, hTL hv, hvu⟩⟩

private lemma drop_append_mem_tmL_of_mem_tmLEven {n : ℕ} (hn : 4 ≤ n) {u : List Bool}
    (hu : u ∈ tmLEven (n + 1)) (b : Bool) :
    u.drop 1 ++ [b] ∈ tmL (n + 1) ↔ u.drop 1 ++ [b] ∈ tmLOdd (n + 1) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [tmL_eq_even_union_odd]; exact Or.inr h⟩
  rw [tmL_eq_even_union_odd] at h
  rcases h with ⟨j, hj⟩ | hodd
  · obtain ⟨i, rfl⟩ := hu; have hdl := congrArg List.dropLast hj
    rw [List.dropLast_concat, InfiniteWord.infSlice_drop, Nat.add_sub_cancel,
      InfiniteWord.infSlice_add, InfiniteWord.infSlice_one, List.dropLast_concat] at hdl
    exact absurd (hdl ▸ (⟨i, rfl⟩ : _ ∈ tmLOdd n))
      (Set.disjoint_left.mp (disjoint_tmLEven_tmLOdd hn) ⟨j, rfl⟩)
  · exact hodd

private lemma drop_append_mem_tmL_of_mem_tmLOdd {n : ℕ} (hn : 4 ≤ n) {u : List Bool}
    (hu : u ∈ tmLOdd (n + 1)) (b : Bool) :
    u.drop 1 ++ [b] ∈ tmL (n + 1) ↔ u.drop 1 ++ [b] ∈ tmLEven (n + 1) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [tmL_eq_even_union_odd]; exact Or.inl h⟩
  rw [tmL_eq_even_union_odd] at h
  rcases h with hev | ⟨j, hj⟩
  · exact hev
  · obtain ⟨i, rfl⟩ := hu; have hdl := congrArg List.dropLast hj
    rw [List.dropLast_concat, InfiniteWord.infSlice_drop, Nat.add_sub_cancel,
      show 2 * i + 1 + 1 = 2 * (i + 1) by omega, InfiniteWord.infSlice_add,
      InfiniteWord.infSlice_one, List.dropLast_concat] at hdl
    exact absurd ⟨j, rfl⟩ (Set.disjoint_left.mp (disjoint_tmLEven_tmLOdd hn)
      (hdl ▸ (⟨i + 1, rfl⟩ : _ ∈ tmLEven n)))

private lemma ncard_inter_even_add_odd {k : ℕ} (hk : 4 ≤ k) {S : Set (List Bool)}
    (hS : S ⊆ tmL k) : S.ncard = (S ∩ tmLEven k).ncard + (S ∩ tmLOdd k).ncard := by
  have hfin : S.Finite := (tmL_finite k).subset hS
  have hsplit : S = (S ∩ tmLEven k) ∪ (S ∩ tmLOdd k) := by
    ext u; refine ⟨fun hu ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have huL := hS hu; rw [tmL_eq_even_union_odd] at huL
    exact huL.imp (fun h ↦ ⟨hu, h⟩) (fun h ↦ ⟨hu, h⟩)
  conv_lhs => rw [hsplit]
  exact Set.ncard_union_eq
    ((disjoint_tmLEven_tmLOdd hk).mono Set.inter_subset_right Set.inter_subset_right)
    (hfin.inter_of_left _) (hfin.inter_of_left _)

/-! ### Base cases, finite window for `n ≤ 7`, and `pCount = pRec` -/

private def tmWindow (n : ℕ) : Finset (List Bool) :=
  (Finset.range 24).image fun i ↦ (List.range n).map fun k ↦ tmTable32[i + k]!

private lemma tmWindow_subset_tmL {n : ℕ} (hn : n ≤ 7) :
    (tmWindow n : Set (List Bool)) ⊆ tmL n := by
  intro u hu
  simp only [tmWindow, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hu
  obtain ⟨i, hi, rfl⟩ := hu
  exact ⟨i, infSlice_thueMorse_eq_of_lt_32 (by omega)⟩

private lemma pCount_two : pCount 2 = 4 := by
  have h2 : tmL 2 = (tmWindow 2 : Set (List Bool)) := by
    refine Set.Subset.antisymm ?_ (tmWindow_subset_tmL (by omega))
    rintro u ⟨i, rfl⟩
    rw [show (2 : ℕ) = 1 + 1 by rfl, InfiniteWord.infSlice_add, InfiniteWord.infSlice_one,
      InfiniteWord.infSlice_one]
    cases TauCeti.thueMorse i <;> cases TauCeti.thueMorse (i + 1) <;>
      (rw [Finset.mem_coe]; decide)
  rw [pCount_eq_ncard, h2, Set.ncard_coe_finset]; decide

private lemma pCount_three : pCount 3 = 6 := by
  have h3 : tmL 3 = (tmWindow 3 : Set (List Bool)) := by
    refine Set.Subset.antisymm ?_ (tmWindow_subset_tmL (by omega))
    rintro u ⟨i, rfl⟩
    have hne := not_thueMorse_three_consec i
    rw [show (3 : ℕ) = 1 + 1 + 1 by rfl, InfiniteWord.infSlice_add, InfiniteWord.infSlice_add,
      InfiniteWord.infSlice_one, InfiniteWord.infSlice_one, InfiniteWord.infSlice_one]
    simp only [List.cons_append, List.nil_append, show i + 1 + 1 = i + 2 by omega]
    cases h0 : TauCeti.thueMorse i <;> cases h1 : TauCeti.thueMorse (i + 1) <;>
      cases h2 : TauCeti.thueMorse (i + 2)
    all_goals first
      | (rw [h0, h1, h2] at hne; exact absurd ⟨rfl, rfl⟩ hne)
      | (rw [Finset.mem_coe]; decide)
  rw [pCount_eq_ncard, h3, Set.ncard_coe_finset]; decide

private lemma pCount_two_mul {m : ℕ} (hm : 2 ≤ m) :
    pCount (2 * m) = pCount m + pCount (m + 1) := by
  rw [pCount_eq_ncard, ncard_inter_even_add_odd (by omega : 4 ≤ 2 * m) Set.Subset.rfl,
    Set.inter_eq_right.mpr (fun _ h ↦ by rw [tmL_eq_even_union_odd]; exact Or.inl h),
    Set.inter_eq_right.mpr (fun _ h ↦ by rw [tmL_eq_even_union_odd]; exact Or.inr h),
    tmLEven_two_mul, tmLOdd_two_mul, Set.ncard_image_of_injective _ evenExpand_injective,
    (injOn_oddEvenWord (by omega) Set.Subset.rfl).ncard_image, ← pCount_eq_ncard,
    ← pCount_eq_ncard]

private lemma pCount_two_mul_add_one {m : ℕ} (hm : 2 ≤ m) :
    pCount (2 * m + 1) = 2 * pCount (m + 1) := by
  rw [pCount_eq_ncard, ncard_inter_even_add_odd (by omega : 4 ≤ 2 * m + 1) Set.Subset.rfl,
    Set.inter_eq_right.mpr (fun _ h ↦ by rw [tmL_eq_even_union_odd]; exact Or.inl h),
    Set.inter_eq_right.mpr (fun _ h ↦ by rw [tmL_eq_even_union_odd]; exact Or.inr h),
    tmLEven_two_mul_add_one, tmLOdd_two_mul_add_one,
    (injOn_evenOddWord Set.Subset.rfl).ncard_image, (injOn_oddWord Set.Subset.rfl).ncard_image,
    ← pCount_eq_ncard, two_mul]

private lemma pRecAux_congr :
    ∀ {f g n : ℕ}, n ≤ f → n ≤ g → pRecAux f n = pRecAux g n
  | 0, 0, _, _, _ | 0, _ + 1, 0, _, _ | _ + 1, 0, 0, _, _ | _ + 1, _ + 1, 0, _, _
  | _ + 1, _ + 1, 1, _, _ | _ + 1, _ + 1, 2, _, _ | _ + 1, _ + 1, 3, _, _ => rfl
  | 0, _ + 1, _ + 1, _, _ | _ + 1, 0, _ + 1, _, _ => by omega
  | f + 1, g + 1, n + 4, _, _ => by
    simp only [pRecAux]; split_ifs
    · congr 1 <;> exact pRecAux_congr (by omega) (by omega)
    · congr 1; exact pRecAux_congr (by omega) (by omega)

private lemma pRec_two_mul {m : ℕ} (hm : 2 ≤ m) : pRec (2 * m) = pRec m + pRec (m + 1) := by
  rw [pRec, show 2 * m = (2 * m - 4) + 4 by omega]
  simp only [pRecAux, show (2 * m - 4 + 4) % 2 = 0 by omega, ↓reduceIte,
    show (2 * m - 4 + 4) / 2 = m by omega]
  rw [pRecAux_congr (f := 2 * m - 4 + 4) (g := m + 1) (n := m) (by omega) (by omega),
    pRecAux_congr (f := 2 * m - 4 + 4) (g := m + 2) (n := m + 1) (by omega) (by omega)]; rfl

private lemma pRec_two_mul_add_one {m : ℕ} (hm : 2 ≤ m) :
    pRec (2 * m + 1) = 2 * pRec (m + 1) := by
  rw [pRec, show 2 * m + 1 = (2 * m + 1 - 4) + 4 by omega]
  simp only [pRecAux, show (2 * m + 1 - 4 + 4) % 2 ≠ 0 by omega, ↓reduceIte,
    show (2 * m + 1 - 4 + 4) / 2 = m by omega]
  rw [pRecAux_congr (f := 2 * m + 1 - 4 + 4) (g := m + 2) (n := m + 1) (by omega) (by omega)]; rfl

/-- Exact agreement `pCount n = pRec n` for all `n : ℕ`. -/
theorem pCount_eq_pRec (n : ℕ) : pCount n = pRec n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 4 with hn | hn
    · interval_cases n
      · exact InfiniteWord.oneSidedComplexity_zero TauCeti.thueMorse
      · have h1 : tmL 1 = {[false], [true]} := by
          ext u
          simp only [InfiniteWord.mem_oneSidedLanguageOfLength_iff, InfiniteWord.infSlice_one,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          refine ⟨fun ⟨i, hi⟩ ↦ by cases TauCeti.thueMorse i <;> simp [← hi], fun h ↦ ?_⟩
          rcases h with rfl | rfl
          · exact ⟨0, by simp⟩
          · exact ⟨1, by simp⟩
        rw [pCount_eq_ncard, h1, Set.ncard_pair (by decide)]; rfl
      · exact pCount_two
      · exact pCount_three
    · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hm : 2 ≤ m := by omega
        rw [pCount_two_mul hm, pRec_two_mul hm, ih m (by omega), ih (m + 1) (by omega)]
      · have hm : 2 ≤ m := by omega
        rw [pCount_two_mul_add_one hm, pRec_two_mul_add_one hm, ih (m + 1) (by omega)]

private lemma tmL_eq_tmWindow {n : ℕ} (hn : n ≤ 7) :
    tmL n = (tmWindow n : Set (List Bool)) := by
  symm; refine Set.eq_of_subset_of_ncard_le (tmWindow_subset_tmL hn) ?_ (tmL_finite n)
  have hcard : (tmWindow n).card = pRec n := by interval_cases n <;> decide
  rw [Set.ncard_coe_finset, hcard, ← pCount_eq_pRec n, pCount_eq_ncard]

/-- Every factor of `TauCeti.thueMorse` of length `n ≤ 7` occurs at an index `< 24`. -/
theorem tmL_subset_range_of_lt_8 {n : ℕ} (hn : n ≤ 7) :
    tmL n ⊆ {u | ∃ i < 24, InfiniteWord.infSlice TauCeti.thueMorse i n = u} := by
  intro u hu; rw [tmL_eq_tmWindow hn] at hu
  simp only [tmWindow, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hu
  obtain ⟨i, hi, rfl⟩ := hu
  exact ⟨i, hi, infSlice_thueMorse_eq_of_lt_32 (by omega)⟩

/-! ### Exact agreements `dCount = dRec` and `(seCount, eoCount) = seEoRec` -/

private lemma mem_mismatchSet_iff_headD {n : ℕ} {v : List Bool} (hv : v ∈ tmL (n + 1)) :
    v ∈ mismatchSet n ↔ v.headD false ≠ v.getLastD false := by
  have hv0 := ne_nil_of_mem_tmL hv; rw [mem_mismatchSet_iff, and_iff_right hv]
  cases v with
  | nil => exact absurd rfl hv0
  | cons a w =>
    rw [List.head?_cons, List.headD_cons, List.getLast?_eq_some_getLast (List.cons_ne_nil a w),
      List.getLast_eq_getLastD, List.getLastD_cons, ne_eq, Option.some.injEq]

private lemma dCount_two_mul {m : ℕ} (hm : 2 ≤ m) : dCount (2 * m) = 2 * dCount m := by
  have h1 : mismatchSet (2 * m) ∩ tmLEven (2 * m + 1) = evenOddWord '' mismatchSet m := by
    rw [tmLEven_two_mul_add_one]; refine inter_image_eq (mismatchSet_subset_tmL m) fun v hv ↦ ?_
    have hev : evenOddWord v ∈ tmL (2 * m + 1) := by
      rw [tmL_eq_even_union_odd, tmLEven_two_mul_add_one]; exact Or.inl ⟨v, hv, rfl⟩
    rw [mem_mismatchSet_iff_headD hev, mem_mismatchSet_iff_headD hv,
      (evenOddWord_ends (ne_nil_of_mem_tmL hv)).1, (evenOddWord_ends (ne_nil_of_mem_tmL hv)).2]
  have h2 : mismatchSet (2 * m) ∩ tmLOdd (2 * m + 1) = oddWord '' mismatchSet m := by
    rw [tmLOdd_two_mul_add_one]; refine inter_image_eq (mismatchSet_subset_tmL m) fun v hv ↦ ?_
    have hodd : oddWord v ∈ tmL (2 * m + 1) := by
      rw [tmL_eq_even_union_odd, tmLOdd_two_mul_add_one]; exact Or.inr ⟨v, hv, rfl⟩
    rw [mem_mismatchSet_iff_headD hodd, mem_mismatchSet_iff_headD hv,
      (oddWord_ends (ne_nil_of_mem_tmL hv)).1, (oddWord_ends (ne_nil_of_mem_tmL hv)).2,
      ne_eq, Bool.not_inj_iff, ← ne_eq]
  rw [dCount_def, ncard_inter_even_add_odd (by omega : 4 ≤ 2 * m + 1) (mismatchSet_subset_tmL _),
    h1, h2, (injOn_evenOddWord (mismatchSet_subset_tmL m)).ncard_image,
    (injOn_oddWord (mismatchSet_subset_tmL m)).ncard_image, ← dCount_def, two_mul]

private lemma dCount_two_mul_add_one {m : ℕ} (hm : 2 ≤ m) :
    dCount (2 * m + 1) = pCount (m + 1) + pCount (m + 2) - dCount m - dCount (m + 1) := by
  have hev : mismatchSet (2 * m + 1) ∩ tmLEven (2 * m + 2) =
      evenExpand '' (tmL (m + 1) \ mismatchSet m) := by
    rw [show 2 * m + 2 = 2 * (m + 1) by omega, tmLEven_two_mul]
    refine inter_image_eq Set.sdiff_subset fun v hv ↦ ?_
    have hmem : evenExpand v ∈ tmL (2 * m + 1 + 1) := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, tmL_eq_even_union_odd, tmLEven_two_mul]
      exact Or.inl ⟨v, hv, rfl⟩
    have hv0 := ne_nil_of_mem_tmL hv
    rw [mem_mismatchSet_iff_headD hmem, (evenExpand_ends hv0).1, (evenExpand_ends hv0).2,
      Set.mem_sdiff, and_iff_right hv, mem_mismatchSet_iff_headD hv, not_ne_iff, bool_ne_not_iff]
  have hodd : mismatchSet (2 * m + 1) ∩ tmLOdd (2 * m + 2) =
      oddEvenWord '' (tmL (m + 2) \ mismatchSet (m + 1)) := by
    rw [show 2 * m + 2 = 2 * (m + 1) by omega, tmLOdd_two_mul]
    refine inter_image_eq Set.sdiff_subset fun v hv ↦ ?_
    have hv2 : 2 ≤ v.length := by rw [tmL_len hv]; omega
    have hmem : oddEvenWord v ∈ tmL (2 * m + 1 + 1) := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, tmL_eq_even_union_odd, tmLOdd_two_mul]
      exact Or.inr ⟨v, hv, rfl⟩
    rw [mem_mismatchSet_iff_headD hmem, (oddEvenWord_ends hv2).1, (oddEvenWord_ends hv2).2,
      Set.mem_sdiff, and_iff_right hv, mem_mismatchSet_iff_headD hv, not_ne_iff, bool_not_ne_iff]
  rw [dCount_def, ncard_inter_even_add_odd (by omega : 4 ≤ 2 * m + 2) (mismatchSet_subset_tmL _),
    hev, hodd, Set.ncard_image_of_injective _ evenExpand_injective,
    (injOn_oddEvenWord (by omega) Set.sdiff_subset).ncard_image,
    Set.ncard_sdiff (mismatchSet_subset_tmL m) (mismatchSet_finite m),
    Set.ncard_sdiff (mismatchSet_subset_tmL (m + 1)) (mismatchSet_finite (m + 1)),
    ← pCount_eq_ncard, ← pCount_eq_ncard, ← dCount_def, ← dCount_def]
  have hd1 := dCount_le_pCount m; have hd2 := dCount_le_pCount (m + 1)
  rw [show m + 1 + 1 = m + 2 by omega] at hd2 ⊢; omega

private lemma dRecAux_congr :
    ∀ {f g n : ℕ}, n ≤ f → n ≤ g → dRecAux f n = dRecAux g n
  | 0, 0, _, _, _ | 0, _ + 1, 0, _, _ | _ + 1, 0, 0, _, _ | _ + 1, _ + 1, 0, _, _
  | _ + 1, _ + 1, 1, _, _ | _ + 1, _ + 1, 2, _, _ | _ + 1, _ + 1, 3, _, _ => rfl
  | 0, _ + 1, _ + 1, _, _ | _ + 1, 0, _ + 1, _, _ => by omega
  | f + 1, g + 1, n + 4, _, _ => by
    simp only [dRecAux]; split_ifs
    · congr 1; exact dRecAux_congr (by omega) (by omega)
    · rw [dRecAux_congr (f := f) (g := g) (n := (n + 4) / 2) (by omega) (by omega),
        dRecAux_congr (f := f) (g := g) (n := (n + 4) / 2 + 1) (by omega) (by omega)]

private lemma dRec_two_mul {m : ℕ} (hm : 2 ≤ m) : dRec (2 * m) = 2 * dRec m := by
  rw [dRec, show 2 * m = (2 * m - 4) + 4 by omega]
  simp only [dRecAux, show (2 * m - 4 + 4) % 2 = 0 by omega, ↓reduceIte,
    show (2 * m - 4 + 4) / 2 = m by omega]
  rw [dRecAux_congr (f := 2 * m - 4 + 4) (g := m + 1) (n := m) (by omega) (by omega)]; rfl

private lemma dRec_two_mul_add_one {m : ℕ} (hm : 2 ≤ m) :
    dRec (2 * m + 1) = pRec (m + 1) + pRec (m + 2) - dRec m - dRec (m + 1) := by
  rw [dRec, show 2 * m + 1 = (2 * m + 1 - 4) + 4 by omega]
  simp only [dRecAux, show (2 * m + 1 - 4 + 4) % 2 ≠ 0 by omega, ↓reduceIte,
    show (2 * m + 1 - 4 + 4) / 2 = m by omega]
  rw [dRecAux_congr (f := 2 * m + 1 - 4 + 4) (g := m + 1) (n := m) (by omega) (by omega),
    dRecAux_congr (f := 2 * m + 1 - 4 + 4) (g := m + 2) (n := m + 1) (by omega) (by omega)]; rfl

/-- Exact agreement `dCount n = dRec n` for all `n : ℕ`. -/
theorem dCount_eq_dRec (n : ℕ) : dCount n = dRec n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 4 with hn | hn
    · have hm : mismatchSet n = (((tmWindow (n + 1)).filter fun u ↦
          decide (u.head? ≠ u.getLast?)) : Set (List Bool)) := by
        ext u; simp [tmL_eq_tmWindow (by omega : n + 1 ≤ 7)]
      rw [dCount_def, hm, Set.ncard_coe_finset]; interval_cases n <;> decide
    · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hm : 2 ≤ m := by omega
        rw [dCount_two_mul hm, dRec_two_mul hm, ih m (by omega)]
      · have hm : 2 ≤ m := by omega
        rw [dCount_two_mul_add_one hm, dRec_two_mul_add_one hm, pCount_eq_pRec (m + 1),
          pCount_eq_pRec (m + 2), ih m (by omega), ih (m + 1) (by omega)]

private def extSet (n : ℕ) (flip : Bool) : Set (List Bool) :=
  {u ∈ tmL (n + 1) | u.drop 1 ++ [xor (u.headD false) flip] ∈ tmL (n + 1)}
private def misFlip (n : ℕ) (flip : Bool) : Set (List Bool) :=
  {v ∈ tmL (n + 1) | xor (v.headD false) flip = !(v.getLastD false)}
private lemma extSet_subset_tmL {n : ℕ} {flip : Bool} : extSet n flip ⊆ tmL (n + 1) :=
  fun _ h ↦ h.1
private lemma misFlip_subset_tmL {n : ℕ} {flip : Bool} : misFlip n flip ⊆ tmL (n + 1) :=
  fun _ h ↦ h.1
private lemma extSet_false (n : ℕ) : extSet n false = seSet n := by ext u; simp [extSet, seSet]
private lemma extSet_true (n : ℕ) : extSet n true = eoSet n := by ext u; simp [extSet, eoSet]

private lemma misFlip_ncard (n : ℕ) (flip : Bool) :
    (misFlip n flip).ncard = if flip then pCount (n + 1) - dCount n else dCount n := by
  cases flip
  · have heq : misFlip n false = mismatchSet n := by
      ext v; simp only [misFlip, Set.mem_sep_iff, Bool.xor_false]
      exact ⟨fun ⟨hv, h⟩ ↦ (mem_mismatchSet_iff_headD hv).2 ((bool_eq_not_iff _ _).1 h),
        fun h ↦ ⟨h.1, (bool_eq_not_iff _ _).2 ((mem_mismatchSet_iff_headD h.1).1 h)⟩⟩
    rw [heq, ← dCount_def]; rfl
  · have heq : misFlip n true = tmL (n + 1) \ mismatchSet n := by
      ext v; simp only [misFlip, Set.mem_sep_iff, Set.mem_sdiff, Bool.xor_true]
      refine and_congr_right fun hv ↦ ?_
      rw [mem_mismatchSet_iff_headD hv, not_ne_iff, Bool.not_inj_iff]
    rw [heq, Set.ncard_sdiff (mismatchSet_subset_tmL n) (mismatchSet_finite n),
      ← pCount_eq_ncard, ← dCount_def]; rfl

private lemma append_mem_image_iff {α : Type*} {f g : α → List Bool} {h : α → Bool}
    {S : Set α} (k : ℕ) (hk : ∀ w ∈ S, (g w).length = k) (hInj : Set.InjOn g S)
    (hfg : ∀ w ∈ S, f w = g w ++ [h w]) {a : α} (ha : a ∈ S) {b : Bool} :
    g a ++ [b] ∈ f '' S ↔ b = h a := by
  refine ⟨fun ⟨w, hw, hweq⟩ ↦ ?_, fun hb ↦ ⟨a, ha, by rw [hfg a ha, hb]⟩⟩
  rw [hfg w hw] at hweq; obtain ⟨h1, h2⟩ := List.append_inj hweq (by rw [hk w hw, hk a ha])
  rw [← hInj hw ha h1]; exact (List.singleton_inj.mp h2).symm

private lemma append_mem_split_iff {f g : List Bool → List Bool} (k m : ℕ)
    (hg_len : ∀ w : List Bool, w.length = m → (g w).length = k)
    (hg_inj : ∀ u v : List Bool, u.length = m → v.length = m → g u = g v → u = v)
    {S : Set (List Bool)} (hS : ∀ w ∈ S, w.length = m + 1)
    (hfg : ∀ w ∈ S, f w = g w.dropLast ++ [w.getLastD false])
    {u : List Bool} (hu : u.length = m) {b : Bool} :
    g u ++ [b] ∈ f '' S ↔ u ++ [b] ∈ S := by
  refine ⟨fun ⟨w, hw, hweq⟩ ↦ ?_, fun hb ↦ ⟨u ++ [b], hb, by
    rw [hfg _ hb, List.dropLast_concat, List.getLastD_concat]⟩⟩
  rw [hfg w hw] at hweq
  have hwl := hS w hw; have hw0 := List.ne_nil_of_length_pos (by omega : 0 < w.length)
  obtain ⟨h1, h2⟩ := List.append_inj hweq (by rw [hg_len _ (by simp [hwl]), hg_len _ hu])
  rwa [← List.dropLast_append_getLast hw0, getLast_eq_getLastD hw0,
    hg_inj _ _ (by simp [hwl]) hu h1, List.singleton_inj.mp h2] at hw

private lemma oddEvenWord_append_mem_tmLOdd_iff {m : ℕ} (hm : 2 ≤ m) {v : List Bool}
    (hv : v ∈ tmL (m + 1)) (b : Bool) :
    oddEvenWord v ++ [b] ∈ tmLOdd (2 * m + 1) ↔ b = !(v.getLastD false) := by
  rw [tmLOdd_two_mul_add_one]
  exact append_mem_image_iff (2 * (m + 1) - 2) (fun w hw ↦ by simp [tmL_len hw])
    (injOn_oddEvenWord (by omega) Set.Subset.rfl)
    (fun w hw ↦ oddWord_eq_oddEvenWord_append (ne_nil_of_mem_tmL hw)) hv

private lemma evenExpand_drop_one_append_mem_iff {m : ℕ} {v : List Bool}
    (hv : v ∈ tmL (m + 1)) (b : Bool) :
    evenExpand (v.drop 1) ++ [b] ∈ tmLEven (2 * m + 1) ↔ v.drop 1 ++ [b] ∈ tmL (m + 1) := by
  rw [tmLEven_two_mul_add_one]
  exact append_mem_split_iff (2 * m) m (fun _ hw ↦ by simp [hw])
    (fun _ _ _ _ h ↦ evenExpand_injective h) (fun _ hw ↦ tmL_len hw)
    (fun w hw ↦ by rw [evenOddWord_eq_evenExpand_dropLast (ne_nil_of_mem_tmL hw),
      getLast_eq_getLastD]) (by simp [tmL_len hv])

private lemma oddWord_append_mem_tmLOdd_iff {m : ℕ} {v : List Bool}
    (hv : v ∈ tmL (m + 1)) (b : Bool) :
    oddWord v ++ [b] ∈ tmLOdd (2 * m + 2) ↔ v ++ [b] ∈ tmL (m + 2) := by
  rw [show 2 * m + 2 = 2 * (m + 1) by omega, tmLOdd_two_mul]
  refine append_mem_split_iff (2 * (m + 1) - 1) (m + 1) (fun _ hw ↦ by simp [hw])
    (fun _ _ hu hv' h ↦ oddWord_injective_of_length hu hv' h) (fun _ hw ↦ tmL_len hw) ?_
    (tmL_len hv)
  intro w hw; have hw0 := ne_nil_of_mem_tmL hw
  have hdl0 := List.ne_nil_of_length_pos (by simp [tmL_len hw] : 0 < w.dropLast.length)
  conv_lhs => rw [← List.dropLast_append_getLast hw0]
  rw [oddEvenWord_append_singleton hdl0, getLast_eq_getLastD hw0]

private lemma evenOddWord_drop_one_append_mem_iff {m : ℕ} {w : List Bool}
    (hw : w ∈ tmL (m + 2)) (b : Bool) :
    evenOddWord (w.drop 1) ++ [b] ∈ tmLEven (2 * m + 2) ↔ b = !(w.getLastD false) := by
  have hwlen := tmL_len hw
  have hlast_eq : (w.drop 1).getLastD false = w.getLastD false := by
    rcases w with _ | ⟨_, _ | ⟨_, _⟩⟩
    · simp at hwlen
    · simp at hwlen
    · rfl
  rw [show 2 * m + 2 = 2 * (m + 1) by omega, tmLEven_two_mul, ← hlast_eq]
  exact append_mem_image_iff (2 * (m + 1) - 1) (fun y hy ↦ by simp [tmL_len hy])
    (injOn_evenOddWord Set.Subset.rfl)
    (fun y hy ↦ evenExpand_eq_evenOddWord_append (ne_nil_of_mem_tmL hy)) (tmL_take_drop hw).2

private lemma extSet_two_mul_ncard {m : ℕ} (hm : 2 ≤ m) (flip : Bool) :
    (extSet (2 * m) flip).ncard =
      (if flip then pCount (m + 1) - dCount m else dCount m) + (extSet m (!flip)).ncard := by
  have h1 : extSet (2 * m) flip ∩ tmLEven (2 * m + 1) = evenOddWord '' misFlip m flip := by
    rw [tmLEven_two_mul_add_one]; refine inter_image_eq misFlip_subset_tmL fun v hv ↦ ?_
    have hv0 := ne_nil_of_mem_tmL hv
    have hev : evenOddWord v ∈ tmLEven (2 * m + 1) := tmLEven_two_mul_add_one m ▸ ⟨v, hv, rfl⟩
    have hu : evenOddWord v ∈ tmL (2 * m + 1) := by rw [tmL_eq_even_union_odd]; exact Or.inl hev
    simp only [extSet, misFlip, Set.mem_sep_iff, hu, hv, true_and]
    rw [(evenOddWord_ends hv0).1,
      drop_append_mem_tmL_of_mem_tmLEven (by omega : 4 ≤ 2 * m) hev,
      drop_one_evenOddWord, oddEvenWord_append_mem_tmLOdd_iff hm hv]
  have h2 : extSet (2 * m) flip ∩ tmLOdd (2 * m + 1) = oddWord '' extSet m (!flip) := by
    rw [tmLOdd_two_mul_add_one]; refine inter_image_eq extSet_subset_tmL fun v hv ↦ ?_
    have hv0 := ne_nil_of_mem_tmL hv
    have hodd : oddWord v ∈ tmLOdd (2 * m + 1) := tmLOdd_two_mul_add_one m ▸ ⟨v, hv, rfl⟩
    have hu : oddWord v ∈ tmL (2 * m + 1) := by rw [tmL_eq_even_union_odd]; exact Or.inr hodd
    have hdrop : (oddWord v).drop 1 = evenExpand (v.drop 1) := by
      cases v with | nil => exact absurd rfl hv0 | cons => rfl
    simp only [extSet, Set.mem_sep_iff, hu, hv, true_and]
    rw [(oddWord_ends hv0).1, drop_append_mem_tmL_of_mem_tmLOdd (by omega : 4 ≤ 2 * m) hodd,
      hdrop, evenExpand_drop_one_append_mem_iff hv,
      show (!(v.headD false) ^^ flip) = (v.headD false ^^ !flip) by
        rw [Bool.not_xor, Bool.xor_not]]
  rw [ncard_inter_even_add_odd (by omega : 4 ≤ 2 * m + 1) extSet_subset_tmL, h1, h2,
    (injOn_evenOddWord misFlip_subset_tmL).ncard_image,
    (injOn_oddWord extSet_subset_tmL).ncard_image, misFlip_ncard]

private lemma extSet_two_mul_add_one_ncard {m : ℕ} (hm : 2 ≤ m) (flip : Bool) :
    (extSet (2 * m + 1) flip).ncard =
      2 * (if flip then dCount (m + 1) else pCount (m + 2) - dCount (m + 1)) := by
  have hodd : extSet (2 * m + 1) flip ∩ tmLOdd (2 * m + 2) =
      oddEvenWord '' misFlip (m + 1) (!flip) := by
    rw [show 2 * m + 2 = 2 * (m + 1) by omega, tmLOdd_two_mul]
    refine inter_image_eq misFlip_subset_tmL fun w hw ↦ ?_
    have hwlen := tmL_len hw
    have hw_odd : oddEvenWord w ∈ tmLOdd (2 * (m + 1)) := tmLOdd_two_mul (m + 1) ▸ ⟨w, hw, rfl⟩
    have hu : oddEvenWord w ∈ tmL (2 * m + 1 + 1) := by
      rw [tmL_eq_even_union_odd, show 2 * m + 1 + 1 = 2 * (m + 1) by omega]; exact Or.inr hw_odd
    simp only [extSet, misFlip, Set.mem_sep_iff, hu, hw, true_and]
    rw [(oddEvenWord_ends (by omega)).1,
      drop_append_mem_tmL_of_mem_tmLOdd (by omega : 4 ≤ 2 * m + 1)
        (by simpa [show 2 * m + 1 + 1 = 2 * (m + 1) by omega] using hw_odd),
      drop_one_oddEvenWord (by omega), show 2 * m + 1 + 1 = 2 * m + 2 by omega,
      evenOddWord_drop_one_append_mem_iff hw,
      show (!(w.headD false) ^^ flip) = (w.headD false ^^ !flip) by
        rw [Bool.not_xor, Bool.xor_not]]
  let T : Set (List Bool) := {v ∈ tmL (m + 1) | v ++ [xor (v.headD false) flip] ∈ tmL (m + 2)}
  have hev : extSet (2 * m + 1) flip ∩ tmLEven (2 * m + 2) = evenExpand '' T := by
    rw [show 2 * m + 2 = 2 * (m + 1) by omega, tmLEven_two_mul]
    refine inter_image_eq (fun _ h ↦ h.1) fun v hv ↦ ?_
    have hev' : evenExpand v ∈ tmLEven (2 * m + 1 + 1) := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, tmLEven_two_mul]; exact ⟨v, hv, rfl⟩
    have hu : evenExpand v ∈ tmL (2 * m + 1 + 1) := by
      rw [tmL_eq_even_union_odd]; exact Or.inl hev'
    simp only [extSet, T, Set.mem_sep_iff, hu, hv, true_and]
    rw [(evenExpand_ends (ne_nil_of_mem_tmL hv)).1,
      drop_append_mem_tmL_of_mem_tmLEven (by omega : 4 ≤ 2 * m + 1) hev',
      show (evenExpand v).drop 1 = oddWord v by rfl, oddWord_append_mem_tmLOdd_iff hv]
  have hT : T.ncard = (misFlip (m + 1) (!flip)).ncard := by
    refine Set.ncard_congr (fun v _ ↦ v ++ [xor (v.headD false) flip]) ?_ ?_ ?_
    · intro v ⟨hv, hmem⟩
      have hvh : (v ++ [xor (v.headD false) flip]).headD false = v.headD false := by
        cases v with | nil => exact absurd rfl (ne_nil_of_mem_tmL hv) | cons => rfl
      refine ⟨hmem, ?_⟩; rw [hvh, List.getLastD_concat, Bool.xor_not]
    · intro a b ha hb hab; exact (List.append_inj hab (by rw [tmL_len ha.1, tmL_len hb.1])).1
    · rintro w ⟨hw, hcond⟩
      have hwlen := tmL_len hw; have hw0 := ne_nil_of_mem_tmL hw
      have hhead : w.dropLast.headD false = w.headD false := by
        rcases w with _ | ⟨_, _ | ⟨_, _⟩⟩
        · simp at hwlen
        · simp at hwlen
        · rfl
      have hlast : w.getLast hw0 = xor (w.dropLast.headD false) flip := by
        rw [getLast_eq_getLastD hw0, hhead]
        revert hcond; cases w.headD false <;> cases w.getLastD false <;> cases flip <;> simp
      exact ⟨w.dropLast, ⟨(tmL_take_drop hw).1,
        by rwa [← hlast, List.dropLast_append_getLast hw0]⟩,
        by rw [← hlast, List.dropLast_append_getLast hw0]⟩
  rw [ncard_inter_even_add_odd (by omega : 4 ≤ 2 * m + 2) extSet_subset_tmL, hev, hodd,
    Set.ncard_image_of_injective _ evenExpand_injective, hT,
    (injOn_oddEvenWord (by omega) misFlip_subset_tmL).ncard_image, misFlip_ncard, ← two_mul]
  cases flip <;> simp [Nat.add_assoc]

private lemma seEoRecAux_congr :
    ∀ {f g n : ℕ}, n ≤ f → n ≤ g → seEoRecAux f n = seEoRecAux g n
  | 0, 0, _, _, _ | 0, _ + 1, 0, _, _ | _ + 1, 0, 0, _, _ | _ + 1, _ + 1, 0, _, _
  | _ + 1, _ + 1, 1, _, _ | _ + 1, _ + 1, 2, _, _ | _ + 1, _ + 1, 3, _, _ => rfl
  | 0, _ + 1, _ + 1, _, _ | _ + 1, 0, _ + 1, _, _ => by omega
  | f + 1, g + 1, n + 4, _, _ => by
    simp only [seEoRecAux]; split_ifs
    · rw [seEoRecAux_congr (f := f) (g := g) (n := (n + 4) / 2) (by omega) (by omega)]
    · rfl

private lemma seEoRec_two_mul {m : ℕ} (hm : 2 ≤ m) :
    seEoRec (2 * m) = ((seEoRec m).2 + dRec m, (seEoRec m).1 + pRec (m + 1) - dRec m) := by
  rw [seEoRec, show 2 * m = (2 * m - 4) + 4 by omega]
  simp only [seEoRecAux, show (2 * m - 4 + 4) % 2 = 0 by omega, ↓reduceIte,
    show (2 * m - 4 + 4) / 2 = m by omega]
  rw [seEoRecAux_congr (f := 2 * m - 4 + 4) (g := m + 1) (n := m) (by omega) (by omega)]; rfl

private lemma seEoRec_two_mul_add_one {m : ℕ} (hm : 2 ≤ m) :
    seEoRec (2 * m + 1) = (2 * (pRec (m + 2) - dRec (m + 1)), 2 * dRec (m + 1)) := by
  rw [seEoRec, show 2 * m + 1 = (2 * m + 1 - 4) + 4 by omega]
  simp only [seEoRecAux, show (2 * m + 1 - 4 + 4) % 2 ≠ 0 by omega, ↓reduceIte,
    show (2 * m + 1 - 4 + 4) / 2 = m by omega]

/-- Exact agreement `(seCount n, eoCount n) = seEoRec n` for all `n : ℕ`. -/
theorem seCount_eoCount_eq_seEoRec (n : ℕ) : (seCount n, eoCount n) = seEoRec n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 4 with hn | hn
    · have hse : seSet n = (((tmWindow (n + 1)).filter fun u ↦
          decide (u.drop 1 ++ [u.headD false] ∈ tmWindow (n + 1))) : Set (List Bool)) := by
        ext u; simp [tmL_eq_tmWindow (by omega : n + 1 ≤ 7)]
      have heo : eoSet n = (((tmWindow (n + 1)).filter fun u ↦
          decide (u.drop 1 ++ [!(u.headD false)] ∈ tmWindow (n + 1))) : Set (List Bool)) := by
        ext u; simp [tmL_eq_tmWindow (by omega : n + 1 ≤ 7)]
      rw [seCount_def, eoCount_def, hse, heo, Set.ncard_coe_finset, Set.ncard_coe_finset]
      interval_cases n <;> decide
    · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hm : 2 ≤ m := by omega
        have h1 := extSet_two_mul_ncard hm false; have h2 := extSet_two_mul_ncard hm true
        simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          extSet_false, extSet_true, ← seCount_def, ← eoCount_def] at h1 h2
        have hd := dCount_le_pCount m; rw [pCount_eq_pRec, dCount_eq_dRec] at hd
        rw [seEoRec_two_mul hm, Prod.ext_iff]
        refine ⟨?_, ?_⟩
        · rw [h1, ← ih m (by omega), dCount_eq_dRec, add_comm]
        · rw [h2, ← ih m (by omega), pCount_eq_pRec (m + 1), dCount_eq_dRec]; omega
      · have hm : 2 ≤ m := by omega
        have h1 := extSet_two_mul_add_one_ncard hm false
        have h2 := extSet_two_mul_add_one_ncard hm true
        simp only [Bool.false_eq_true, ↓reduceIte, extSet_false, extSet_true,
          ← seCount_def, ← eoCount_def] at h1 h2
        rw [seEoRec_two_mul_add_one hm, h1, h2, pCount_eq_pRec (m + 2), dCount_eq_dRec (m + 1)]

/-- Exact agreement `seCount n = (seEoRec n).1` for all `n : ℕ`. -/
theorem seCount_eq (n : ℕ) : seCount n = (seEoRec n).1 :=
  congrArg Prod.fst (seCount_eoCount_eq_seEoRec n)
/-- Exact agreement `eoCount n = (seEoRec n).2` for all `n : ℕ`. -/
theorem eoCount_eq (n : ℕ) : eoCount n = (seEoRec n).2 :=
  congrArg Prod.snd (seCount_eoCount_eq_seEoRec n)

end Papers.arxiv_2301_11473
