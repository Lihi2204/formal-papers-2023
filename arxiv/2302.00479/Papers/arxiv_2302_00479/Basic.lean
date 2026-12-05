module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satvik Saha, Sohom Gupta, Sayan Dutta,
   Sourin Chatterjee, "Characterising Solutions of Anomalous Cancellation", arXiv:2302.00479
   (v1), https://arxiv.org/abs/2302.00479v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Repdigit
public import Mathlib.Algebra.Field.Rat

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Foundations of Anomalous Cancellation (`P_{l; k}` and `P*_{l; k}`)

This module defines base-`B` block concatenation, big-endian positional digit extraction via
`Nat.digitsAppend` and `Nat.ofDigits`, the anomalous cancellation property `HasPropP`
(`P_{l; k}`), the non-trivial anomalous cancellation property `HasPropPStar` (`P*_{l; k}`),
the solution set `solutionsPStar`, the middle-digit extension map, and the foundational divisibility
and triviality lemmas.

## Main declarations

- `concatBlocks`, `blockDigit`: base-`B` block concatenation `a * B ^ (k + 1) + b * B ^ k + c`
  and big-endian digit extraction with uniqueness and repunit bridges.
- `HasPropP`, `hasPropP_iff_digits`, `hasPropP_iff_rat_eq`: property `P_{l; k}` and its digit
  and rational-fraction characterizations.
- `HasPropPStar`, `hasPropPStar_iff_digits`, `hasPropPStar_diag_iff`: non-trivial property
  `P*_{l; k}` (requiring nonzero leading digit `B ^ (l - 1) ≤ a`, nonzero blocks, and not all
  digits equal to `b`).
- `solutionsPStar`, `extendNumber`, `extendNumberIter`: the `Finset ℕ` of `(2k + 1)`-digit
  base-`B` solutions of `P*_k`, the middle-digit pumping extension `N ↦ N^+`, and its `m`-fold
  iterates.
- `hasPropP_extend_iff`, `hasPropPStar_extend_iff`, `card_solutionsPStar_le_succ`: middle-digit
  extension equivalence and monotonicity of solution counts.
- `divisibility_of_hasPropP`, `trivial_of_zero_of_hasPropP`, `trivial_of_eq_or_const_of_hasPropP`,
  `all_digits_eq_of_eq_or_const`: divisibility laws and triviality criteria, plus benchmark
  counterexamples for the unguarded `b = 0` / `a = c = 0` edge cases.

## Source correspondence

Formalizes `sn-article.tex` (`arXiv:2302.00479v1`):
- Notation & Definition 1 (`sn-article.tex:187-214`) — `concatBlocks`, `blockDigit`, `HasPropP`,
  `hasPropP_iff_digits`, `hasPropP_iff_rat_eq`
- Convention & Definition 2 (`sn-article.tex:216-229`) — `HasPropPStar`, `hasPropPStar_iff_digits`
- Proposition  (`sn-article.tex:239-252`) —
  `hasPropP_extend_iff`, `hasPropPStar_extend_iff`, `extendNumber_mem_solutionsPStar_iff`
- Lemma  (`sn-article.tex:463-480`) — `divisibility_of_hasPropP`
- Lemma  (`sn-article.tex:482-489`) — `trivial_of_zero_of_hasPropP`
- Lemma  (`sn-article.tex:491-522`) —
  `trivial_of_eq_or_const_of_hasPropP`, `all_digits_eq_of_eq_or_const`

## Formalization Notes

In `lemma:trivial_2` (`sn-article.tex:491-500`), the conclusion asserts both that all digits
satisfy `a_i = c_i = b` and that `N_k` is a trivial solution. When `b = 0` (for example,
`N_1 = 100` in base `10` with `a = 1`, `b = 0`, `c = 0`, where `c_1 = b` holds) or when
`a = c = 0` with `b ≠ 0`, `N_k` is indeed a trivial solution (`¬ HasPropPStar`), but the digits
need not all equal `b`. We prove the unconditional triviality statement
`trivial_of_eq_or_const_of_hasPropP`, the guarded digit-equality version
`all_digits_eq_of_eq_or_const` (requiring `b ≠ 0` and `a = c → a ≠ 0`), and explicit
counterexamples `counterexample_trivial_2_case3`, `counterexample_trivial_2_case1`, and
`counterexample_trivial_2_case2`.
-/

public section

namespace Papers.arxiv_2302_00479

/-! ### Base-`B` Block Concatenation and Big-Endian Digits -/

/-- Base-`B` concatenation `[a, b, c]` where `c` has width `k`:
`a * B ^ (k + 1) + b * B ^ k + c`. -/
def concatBlocks (B k a b c : ℕ) : ℕ :=
  a * B ^ (k + 1) + b * B ^ k + c

/-- Definitional expansion of `concatBlocks`. -/
theorem concatBlocks_def (B k a b c : ℕ) :
    concatBlocks B k a b c = a * B ^ (k + 1) + b * B ^ k + c := by rfl

/-- Strict upper bound `concatBlocks B k a b c < B ^ (l + 1 + k)` from block width bounds. -/
theorem concatBlocks_lt {B l k a b c : ℕ} (ha : a < B ^ l) (hb : b < B) (hc : c < B ^ k) :
    concatBlocks B k a b c < B ^ (l + 1 + k) := by
  rw [concatBlocks_def]
  have h1 : b + 1 ≤ B := hb
  have h2 : a + 1 ≤ B ^ l := ha
  calc a * B ^ (k + 1) + b * B ^ k + c
      < a * B ^ (k + 1) + b * B ^ k + B ^ k := by omega
    _ = a * (B * B ^ k) + (b + 1) * B ^ k := by rw [pow_succ']; ring
    _ ≤ a * (B * B ^ k) + B * B ^ k := by gcongr
    _ = (a + 1) * (B * B ^ k) := by ring
    _ ≤ B ^ l * (B * B ^ k) := by gcongr
    _ = B ^ (l + 1 + k) := by
        rw [← pow_succ', ← pow_add, show l + (k + 1) = l + 1 + k by omega]

/-- Lower bound `B ^ (l + k) ≤ concatBlocks B k a b c` when `B ^ (l - 1) ≤ a` and `1 ≤ l`. -/
theorem concatBlocks_ge {B l k a b c : ℕ} (hl : 1 ≤ l) (ha : B ^ (l - 1) ≤ a) :
    B ^ (l + k) ≤ concatBlocks B k a b c := by
  rw [concatBlocks_def]
  have hpow : B ^ (l + k) = B ^ (l - 1) * B ^ (k + 1) := by
    rw [← pow_add, show l - 1 + (k + 1) = l + k by omega]
  calc B ^ (l + k) = B ^ (l - 1) * B ^ (k + 1) := hpow
    _ ≤ a * B ^ (k + 1) := Nat.mul_le_mul_right _ ha
    _ ≤ a * B ^ (k + 1) + b * B ^ k + c := by omega

/-- Recovering the left block `a` from `concatBlocks B k a b c`. -/
theorem concatBlocks_div_left {B k a b c : ℕ} (hb : b < B) (hc : c < B ^ k) :
    concatBlocks B k a b c / B ^ (k + 1) = a := by
  rw [concatBlocks_def]
  have hposB : 0 < B := by omega
  have hlt : b * B ^ k + c < B ^ (k + 1) := by
    rw [pow_succ']
    have h1 : b + 1 ≤ B := hb
    calc b * B ^ k + c < b * B ^ k + B ^ k := by omega
      _ = (b + 1) * B ^ k := by ring
      _ ≤ B * B ^ k := Nat.mul_le_mul_right _ h1
  rw [show a * B ^ (k + 1) + b * B ^ k + c = (b * B ^ k + c) + B ^ (k + 1) * a by ring]
  rw [Nat.add_mul_div_left _ _ (pow_pos hposB _), Nat.div_eq_of_lt hlt, Nat.zero_add]

/-- Recovering the middle digit `b` from `concatBlocks B k a b c`. -/
theorem concatBlocks_mid {B k a b c : ℕ} (hb : b < B) (hc : c < B ^ k) :
    (concatBlocks B k a b c / B ^ k) % B = b := by
  rw [concatBlocks_def]
  have hposB : 0 < B := by omega
  have hposk : 0 < B ^ k := pow_pos hposB k
  rw [show a * B ^ (k + 1) + b * B ^ k + c = c + B ^ k * (b + B * a) by
    rw [pow_succ']; ring]
  rw [Nat.add_mul_div_left _ _ hposk, Nat.div_eq_of_lt hc, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

/-- Recovering the right block `c` from `concatBlocks B k a b c`. -/
theorem concatBlocks_mod_right {B k a b c : ℕ} (hc : c < B ^ k) :
    concatBlocks B k a b c % B ^ k = c := by
  rw [concatBlocks_def]
  rw [show a * B ^ (k + 1) + b * B ^ k + c = c + B ^ k * (a * B + b) by
    rw [pow_succ']; ring]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

/-- Injectivity of `concatBlocks B k` on `(a, b, c)` with `b < B` and `c < B ^ k`. -/
theorem concatBlocks_inj {B k a₁ b₁ c₁ a₂ b₂ c₂ : ℕ} (hb₁ : b₁ < B) (hc₁ : c₁ < B ^ k)
    (hb₂ : b₂ < B) (hc₂ : c₂ < B ^ k)
    (h : concatBlocks B k a₁ b₁ c₁ = concatBlocks B k a₂ b₂ c₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg (· / B ^ (k + 1)) h
    simpa [concatBlocks_div_left hb₁ hc₁, concatBlocks_div_left hb₂ hc₂] using this
  · have := congrArg (fun n ↦ (n / B ^ k) % B) h
    simpa [concatBlocks_mid hb₁ hc₁, concatBlocks_mid hb₂ hc₂] using this
  · have := congrArg (· % B ^ k) h
    simpa [concatBlocks_mod_right hc₁, concatBlocks_mod_right hc₂] using this

/-- The `i`-th big-endian base-`B` digit (`0` = most significant) of a width-`m` block `x`. -/
def blockDigit (B m x : ℕ) (i : Fin m) : ℕ :=
  (x / B ^ (m - 1 - i.val)) % B

/-- Definitional expansion of `blockDigit`. -/
theorem blockDigit_def (B m x : ℕ) (i : Fin m) :
    blockDigit B m x i = (x / B ^ (m - 1 - i.val)) % B := by rfl

/-- Every `blockDigit` in base `B > 0` is strictly less than `B`. -/
theorem blockDigit_lt {B : ℕ} (hB : 0 < B) (m x : ℕ) (i : Fin m) :
    blockDigit B m x i < B := by
  rw [blockDigit_def]
  exact Nat.mod_lt _ hB

/-- Relation between `blockDigit` and Mathlib's `Nat.digits`. -/
theorem blockDigit_eq_getD_digits {B : ℕ} (hB : 2 ≤ B) (m x : ℕ) (i : Fin m) :
    blockDigit B m x i = (Nat.digits B x).getD (m - 1 - i.val) 0 := by
  rw [blockDigit_def, Nat.getD_digits x (m - 1 - i.val) hB]

private theorem ofDigits_ofFn_blockDigit {B : ℕ} (hB : 2 ≤ B) (m x : ℕ) (hx : x < B ^ m) :
    Nat.ofDigits B (List.ofFn fun j : Fin m ↦ blockDigit B m x ⟨m - 1 - j.val, by omega⟩) =
      x := by
  induction m generalizing x with
  | zero =>
    simp only [pow_zero] at hx
    have : x = 0 := by omega
    simp [this]
  | succ m ih =>
    have hlt : x / B < B ^ m := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      simpa [pow_succ] using hx
    have hfn : (List.ofFn fun j : Fin (m + 1) ↦
        blockDigit B (m + 1) x ⟨m - j.val, by omega⟩) =
        (x % B) :: List.ofFn fun j : Fin m ↦
          blockDigit B m (x / B) ⟨m - 1 - j.val, by omega⟩ := by
      rw [List.ofFn_succ]
      congr 1
      · simp [blockDigit_def]
      · congr 1
        funext j
        simp only [Fin.val_succ, blockDigit_def]
        have hexp : m + 1 - 1 - (m - (j.val + 1)) = (m - 1 - (m - 1 - j.val)) + 1 := by omega
        rw [hexp, pow_succ', Nat.div_div_eq_div_mul]
    have hsimp : (List.ofFn fun j : Fin (m + 1) ↦
        blockDigit B (m + 1) x ⟨m + 1 - 1 - j.val, by omega⟩) =
        (x % B) :: List.ofFn fun j : Fin m ↦
          blockDigit B m (x / B) ⟨m - 1 - j.val, by omega⟩ := by
      simpa only [Nat.add_sub_cancel] using hfn
    rw [hsimp, Nat.ofDigits_cons, ih (x / B) hlt]
    rw [Nat.add_comm, Nat.div_add_mod]

private theorem digitsAppend_eq_ofFn_blockDigit {B : ℕ} (hB : 2 ≤ B) {m x : ℕ} (hx : x < B ^ m) :
    Nat.digitsAppend B m x =
      List.ofFn fun j : Fin m ↦ blockDigit B m x ⟨m - 1 - j.val, by omega⟩ := by
  have h1 : (Nat.digitsAppend B m x).length = m := Nat.length_digitsAppend hB m hx
  have h2 : (List.ofFn fun j : Fin m ↦ blockDigit B m x ⟨m - 1 - j.val, by omega⟩).length = m :=
    List.length_ofFn
  have hw1 : ∀ d ∈ Nat.digitsAppend B m x, d < B :=
    fun d hd ↦ Nat.lt_of_mem_digitsAppend hB m d hd
  have hw2 : ∀ d ∈ List.ofFn (fun j : Fin m ↦ blockDigit B m x ⟨m - 1 - j.val, by omega⟩),
      d < B := by
    intro d hd
    rw [List.mem_ofFn] at hd
    rcases hd with ⟨j, rfl⟩
    exact blockDigit_lt (by omega) m x _
  apply Nat.ofDigits_inj_of_len_eq (by omega) (h1.trans h2.symm) hw1 hw2
  rw [(Nat.setInvOn_digitsAppend_ofDigits hB m).2 hx, ofDigits_ofFn_blockDigit hB m x hx]

/-- Relation between `blockDigit` and Mathlib's `Nat.digitsAppend`. -/
theorem blockDigit_eq_getElem_digitsAppend {B : ℕ} (hB : 2 ≤ B) {m x : ℕ} (hx : x < B ^ m)
    (i : Fin m) :
    blockDigit B m x i =
      (Nat.digitsAppend B m x)[m - 1 - i.val]'(by
        rw [Nat.length_digitsAppend hB m hx]; omega) := by
  simp only [digitsAppend_eq_ofFn_blockDigit hB hx, List.getElem_ofFn]
  have hi : (⟨m - 1 - (m - 1 - i.val), by omega⟩ : Fin m) = i := by
    ext; dsimp; omega
  rw [hi]

/-- Base-`B` value of `[c_k, ..., c_1, b, a_l, ..., a_1]` via `Nat.ofDigits` equals
`concatBlocks B k a b c`. -/
theorem ofDigits_digitsAppend_concatBlocks {B l k a b c : ℕ} (hB : 2 ≤ B) (ha : a < B ^ l)
    (hc : c < B ^ k) :
    Nat.ofDigits B (Nat.digitsAppend B k c ++ [b] ++ Nat.digitsAppend B l a) =
      concatBlocks B k a b c := by
  have hlc : (Nat.digitsAppend B k c).length = k := Nat.length_digitsAppend hB k hc
  rw [List.append_assoc, Nat.ofDigits_append, Nat.ofDigits_append, hlc]
  rw [(Nat.setInvOn_digitsAppend_ofDigits hB k).2 hc,
    (Nat.setInvOn_digitsAppend_ofDigits hB l).2 ha]
  simp [Nat.ofDigits_cons, Nat.ofDigits_nil, concatBlocks_def]
  ring

/-- `Nat.digitsAppend` of `concatBlocks B k a b c` is the concatenation of block digit lists. -/
theorem digitsAppend_concatBlocks {B l k a b c : ℕ} (hB : 2 ≤ B) (ha : a < B ^ l)
    (hb : b < B) (hc : c < B ^ k) :
    Nat.digitsAppend B (l + 1 + k) (concatBlocks B k a b c) =
      Nat.digitsAppend B k c ++ [b] ++ Nat.digitsAppend B l a := by
  have h1 : (Nat.digitsAppend B k c ++ [b] ++ Nat.digitsAppend B l a).length = l + 1 + k := by
    simp [Nat.length_digitsAppend hB k hc, Nat.length_digitsAppend hB l ha]
    omega
  have h2 : ∀ d ∈ Nat.digitsAppend B k c ++ [b] ++ Nat.digitsAppend B l a, d < B := by
    intro d hd
    simp only [List.mem_append, List.mem_singleton] at hd
    rcases hd with (hd | rfl) | hd
    · exact Nat.lt_of_mem_digitsAppend hB k d hd
    · exact hb
    · exact Nat.lt_of_mem_digitsAppend hB l d hd
  have hinv := (Nat.setInvOn_digitsAppend_ofDigits hB (l + 1 + k)).1 ⟨h1, h2⟩
  rwa [ofDigits_digitsAppend_concatBlocks hB ha hc] at hinv

/-- Extensionality of width-`m` blocks in base `B ≥ 2` by their `blockDigit`s. -/
theorem blockDigit_ext {B m x y : ℕ} (hB : 2 ≤ B) (hx : x < B ^ m) (hy : y < B ^ m)
    (h : ∀ i : Fin m, blockDigit B m x i = blockDigit B m y i) : x = y := by
  have hL : Nat.digitsAppend B m x = Nat.digitsAppend B m y := by
    rw [digitsAppend_eq_ofFn_blockDigit hB hx, digitsAppend_eq_ofFn_blockDigit hB hy]
    congr 1
    funext j
    exact h _
  have hof := congrArg (Nat.ofDigits B) hL
  rwa [(Nat.setInvOn_digitsAppend_ofDigits hB m).2 hx,
    (Nat.setInvOn_digitsAppend_ofDigits hB m).2 hy] at hof

/-- Every digit of `d * Nat.repunit B m` (`d < B`) is `d`. -/
theorem blockDigit_mul_repunit {B : ℕ} (hB : 2 ≤ B) {m d : ℕ} (hd : d < B) (i : Fin m) :
    blockDigit B m (d * Nat.repunit B m) i = d := by
  have hlt : d * Nat.repunit B m < B ^ m := by
    have hmul : (B - 1) * Nat.repunit B m = B ^ m - 1 := Nat.sub_one_mul_repunit B m
    have hpos : 1 ≤ B ^ m := Nat.one_le_pow m B (by omega)
    calc d * Nat.repunit B m ≤ (B - 1) * Nat.repunit B m :=
          Nat.mul_le_mul_right _ (by omega)
      _ = B ^ m - 1 := hmul
      _ < B ^ m := by omega
  have hlen1 : (Nat.digitsAppend B m (d * Nat.repunit B m)).length = m :=
    Nat.length_digitsAppend hB m hlt
  have hlen2 : (List.replicate m d).length = m := List.length_replicate
  have hw1 : ∀ x ∈ Nat.digitsAppend B m (d * Nat.repunit B m), x < B :=
    fun x hx ↦ Nat.lt_of_mem_digitsAppend hB m x hx
  have hw2 : ∀ x ∈ List.replicate m d, x < B := by
    intro x hx
    rw [List.mem_replicate] at hx
    exact hx.2 ▸ hd
  have heq : Nat.digitsAppend B m (d * Nat.repunit B m) = List.replicate m d := by
    apply Nat.ofDigits_inj_of_len_eq (by omega) (hlen1.trans hlen2.symm) hw1 hw2
    rw [(Nat.setInvOn_digitsAppend_ofDigits hB m).2 hlt, Nat.ofDigits_replicate]
  rw [blockDigit_eq_getElem_digitsAppend hB hlt i]
  simp [heq]

/-- A width-`m` block equals `d * Nat.repunit B m` iff all of its digits equal `d`. -/
theorem eq_mul_repunit_iff_forall_blockDigit {B m x d : ℕ} (hB : 2 ≤ B) (hx : x < B ^ m)
    (hd : d < B) :
    x = d * Nat.repunit B m ↔ ∀ i : Fin m, blockDigit B m x i = d := by
  constructor
  · rintro rfl i
    exact blockDigit_mul_repunit hB hd i
  · intro h
    have hlt : d * Nat.repunit B m < B ^ m := by
      have hpos : 1 ≤ B ^ m := Nat.one_le_pow m B (by omega)
      calc d * Nat.repunit B m ≤ (B - 1) * Nat.repunit B m :=
            Nat.mul_le_mul_right _ (by omega)
        _ = B ^ m - 1 := Nat.sub_one_mul_repunit B m
        _ < B ^ m := by omega
    exact blockDigit_ext hB hx hlt fun i ↦ by rw [h i, blockDigit_mul_repunit hB hd i]

/-- For `2 ≤ B`, `1 ≤ m`, and `x < B ^ m`, the leading digit `blockDigit B m x ⟨0, hm⟩` is
nonzero iff `B ^ (m - 1) ≤ x`. -/
theorem blockDigit_zero_ne_zero_iff {B m x : ℕ} (hB : 2 ≤ B) (hm : 1 ≤ m) (hx : x < B ^ m) :
    blockDigit B m x ⟨0, hm⟩ ≠ 0 ↔ B ^ (m - 1) ≤ x := by
  rw [blockDigit_def, Nat.sub_zero]
  have hpow : B ^ m = B * B ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  have hdiv_lt : x / B ^ (m - 1) < B := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) (m - 1))]
    simpa [Nat.mul_comm, hpow] using hx
  rw [Nat.mod_eq_of_lt hdiv_lt, ne_eq, Nat.div_eq_zero_iff_lt (pow_pos (by omega) (m - 1))]
  exact not_lt

/-- The last digit `blockDigit B m x ⟨m - 1, _⟩` of a nonempty block equals `x % B`. -/
theorem blockDigit_last {B m x : ℕ} (hm : 1 ≤ m) :
    blockDigit B m x ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ = x % B := by
  rw [blockDigit_def, Nat.sub_self, pow_zero, Nat.div_one]

/-- Left-block digits of `a * B + b` (`b < B`): shifting preserves the prefix `a`. -/
theorem blockDigit_extendLeft_castSucc {B m a b : ℕ} (hB : 2 ≤ B) (hb : b < B) (i : Fin m) :
    blockDigit B (m + 1) (a * B + b) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ =
      blockDigit B m a i := by
  rw [blockDigit_def, blockDigit_def]
  have hexp : m + 1 - 1 - i.val = (m - 1 - i.val) + 1 := by omega
  rw [hexp, pow_succ', ← Nat.div_div_eq_div_mul]
  rw [show a * B + b = b + B * a by ring, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt hb, Nat.zero_add]

/-- The final digit of `a * B + b` (`b < B`) is `b`. -/
theorem blockDigit_extendLeft_last {B m a b : ℕ} (hb : b < B) :
    blockDigit B (m + 1) (a * B + b) ⟨m, Nat.lt_succ_self m⟩ = b := by
  rw [blockDigit_def, show m + 1 - 1 - m = 0 by omega, pow_zero, Nat.div_one,
    show a * B + b = b + B * a by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

/-- Leading digit of `b * B ^ m + c` (`b < B`, `c < B ^ m`) is `b`. -/
theorem blockDigit_extendRight_zero {B m b c : ℕ} (hb : b < B) (hc : c < B ^ m) :
    blockDigit B (m + 1) (b * B ^ m + c) ⟨0, Nat.succ_pos m⟩ = b := by
  rw [blockDigit_def, show m + 1 - 1 - 0 = m by omega]
  by_cases hB0 : B = 0
  · subst hB0; omega
  rw [show b * B ^ m + c = c + B ^ m * b by ring]
  rw [Nat.add_mul_div_left _ _ (pow_pos (Nat.pos_of_ne_zero hB0) m), Nat.div_eq_of_lt hc,
    Nat.zero_add, Nat.mod_eq_of_lt hb]

/-- Shifted digits of `b * B ^ m + c` (`c < B ^ m`) match those of `c`. -/
theorem blockDigit_extendRight_succ {B m b c : ℕ} (hB : 2 ≤ B) (i : Fin m) :
    blockDigit B (m + 1) (b * B ^ m + c) i.succ = blockDigit B m c i := by
  rw [blockDigit_def, blockDigit_def]
  have hexp : m + 1 - 1 - i.succ.val = m - 1 - i.val := by simp; omega
  rw [hexp]
  have hpow : B ^ m = B ^ (m - 1 - i.val) * B ^ (i.val + 1) := by
    rw [← pow_add, show m - 1 - i.val + (i.val + 1) = m by omega]
  rw [hpow, pow_succ]
  rw [show b * (B ^ (m - 1 - i.val) * (B ^ i.val * B)) + c =
      c + B ^ (m - 1 - i.val) * (B * (b * B ^ i.val)) by ring]
  rw [Nat.add_mul_div_left _ _ (pow_pos (by omega) _), Nat.add_mul_mod_self_left]

/-- Dividing a `(m + 1)`-digit number by `B` strips its last digit and keeps the leading `m`
digits. -/
theorem blockDigit_div_base {B m x : ℕ} (i : Fin m) :
    blockDigit B m (x / B) i = blockDigit B (m + 1) x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := by
  rw [blockDigit_def, blockDigit_def, Nat.div_div_eq_div_mul]
  have hexp : m + 1 - 1 - i.val = 1 + (m - 1 - i.val) := by omega
  rw [hexp, pow_add, pow_one]

/-! ### Anomalous Cancellation Properties `P_{l; k}` and `P*_{l; k}` -/

/-- Property `P_{l; k}` in base `B`: blocks `a` (`l` digits), `b` (middle digit), and `c`
(`k` digits) satisfy `(a * B + b) * c = a * (b * B ^ k + c)`. -/
def HasPropP (B l k a b c : ℕ) : Prop :=
  2 ≤ B ∧ 1 ≤ l ∧ 1 ≤ k ∧ a < B ^ l ∧ b < B ∧ c < B ^ k ∧
    (a * B + b) * c = a * (b * B ^ k + c)

/-- Definitional expansion of `HasPropP`. -/
theorem hasPropP_def (B l k a b c : ℕ) :
    HasPropP B l k a b c =
      (2 ≤ B ∧ 1 ≤ l ∧ 1 ≤ k ∧ a < B ^ l ∧ b < B ∧ c < B ^ k ∧
        (a * B + b) * c = a * (b * B ^ k + c)) := by rfl

/-- Equivalence characterization of `HasPropP`. -/
theorem hasPropP_iff {B l k a b c : ℕ} :
    HasPropP B l k a b c ↔
      2 ≤ B ∧ 1 ≤ l ∧ 1 ≤ k ∧ a < B ^ l ∧ b < B ∧ c < B ^ k ∧
        (a * B + b) * c = a * (b * B ^ k + c) := by
  rw [hasPropP_def]

/-- Any `HasPropP B l k a b c` witness has base `2 ≤ B`. -/
theorem HasPropP.two_le_base {B l k a b c : ℕ} (h : HasPropP B l k a b c) : 2 ≤ B :=
  (hasPropP_iff.mp h).1

/-- Any `HasPropP B l k a b c` witness has left block width `1 ≤ l`. -/
theorem HasPropP.one_le_l {B l k a b c : ℕ} (h : HasPropP B l k a b c) : 1 ≤ l :=
  (hasPropP_iff.mp h).2.1

/-- Any `HasPropP B l k a b c` witness has right block width `1 ≤ k`. -/
theorem HasPropP.one_le_k {B l k a b c : ℕ} (h : HasPropP B l k a b c) : 1 ≤ k :=
  (hasPropP_iff.mp h).2.2.1

/-- Left block upper bound `a < B ^ l` from `HasPropP`. -/
theorem HasPropP.a_lt {B l k a b c : ℕ} (h : HasPropP B l k a b c) : a < B ^ l :=
  (hasPropP_iff.mp h).2.2.2.1

/-- Middle digit upper bound `b < B` from `HasPropP`. -/
theorem HasPropP.b_lt {B l k a b c : ℕ} (h : HasPropP B l k a b c) : b < B :=
  (hasPropP_iff.mp h).2.2.2.2.1

/-- Right block upper bound `c < B ^ k` from `HasPropP`. -/
theorem HasPropP.c_lt {B l k a b c : ℕ} (h : HasPropP B l k a b c) : c < B ^ k :=
  (hasPropP_iff.mp h).2.2.2.2.2.1

/-- Homogeneous Diophantine equation `(a * B + b) * c = a * (b * B ^ k + c)` from `HasPropP`. -/
theorem HasPropP.eqn {B l k a b c : ℕ} (h : HasPropP B l k a b c) :
    (a * B + b) * c = a * (b * B ^ k + c) :=
  (hasPropP_iff.mp h).2.2.2.2.2.2

/-- Digit-concatenation characterization of `HasPropP` via `Nat.ofDigits` and
`Nat.digitsAppend`: `[a_1 ... a_l b] * [c_1 ... c_k] = [a_1 ... a_l] * [b c_1 ... c_k]`. -/
theorem hasPropP_iff_digits {B l k a b c : ℕ} :
    HasPropP B l k a b c ↔
      2 ≤ B ∧ 1 ≤ l ∧ 1 ≤ k ∧ a < B ^ l ∧ b < B ∧ c < B ^ k ∧
        Nat.ofDigits B (b :: Nat.digitsAppend B l a) * Nat.ofDigits B (Nat.digitsAppend B k c) =
          Nat.ofDigits B (Nat.digitsAppend B l a) *
            Nat.ofDigits B (Nat.digitsAppend B k c ++ [b]) := by
  rw [hasPropP_iff]
  refine and_congr_right fun hB ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun ha ↦ and_congr_right fun _ ↦ and_congr_right fun hc ↦ ?_
  have h1 : Nat.ofDigits B (b :: Nat.digitsAppend B l a) = a * B + b := by
    rw [Nat.ofDigits_cons, (Nat.setInvOn_digitsAppend_ofDigits hB l).2 ha]
    ring
  have h2 : Nat.ofDigits B (Nat.digitsAppend B k c) = c :=
    (Nat.setInvOn_digitsAppend_ofDigits hB k).2 hc
  have h3 : Nat.ofDigits B (Nat.digitsAppend B l a) = a :=
    (Nat.setInvOn_digitsAppend_ofDigits hB l).2 ha
  have h4 : Nat.ofDigits B (Nat.digitsAppend B k c ++ [b]) = b * B ^ k + c := by
    rw [Nat.ofDigits_append, Nat.length_digitsAppend hB k hc, h2, Nat.ofDigits_singleton]
    ring
  rw [h1, h2, h3, h4]

/-- Rational-fraction equivalence `1 / a + (B - 1) / b = B ^ k / c` when `a, b, c ≠ 0`. -/
theorem hasPropP_iff_rat_eq {B l k a b c : ℕ} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) :
    HasPropP B l k a b c ↔
      2 ≤ B ∧ 1 ≤ l ∧ 1 ≤ k ∧ a < B ^ l ∧ b < B ∧ c < B ^ k ∧
        (1 : ℚ) / a + ((B : ℚ) - 1) / b = (B : ℚ) ^ k / c := by
  rw [hasPropP_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have haq : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha0
  have hbq : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  have hcq : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc0
  constructor
  · intro h
    have hq : ((a : ℚ) * B + b) * c = a * (b * (B : ℚ) ^ k + c) := by exact_mod_cast h
    field_simp
    linarith
  · intro h
    field_simp at h
    have hq : ((a : ℚ) * B + b) * c = a * (b * (B : ℚ) ^ k + c) := by linarith
    exact_mod_cast hq

/-- Non-trivial anomalous cancellation property `P*_{l; k}`: `HasPropP B l k a b c`, nonzero
leading digit (`B ^ (l - 1) ≤ a`), `b ≠ 0`, `c ≠ 0`, and not all digits equal to `b`. -/
def HasPropPStar (B l k a b c : ℕ) : Prop :=
  HasPropP B l k a b c ∧ B ^ (l - 1) ≤ a ∧ b ≠ 0 ∧ c ≠ 0 ∧
    ¬ (a = b * Nat.repunit B l ∧ c = b * Nat.repunit B k)

/-- Definitional expansion of `HasPropPStar`. -/
theorem hasPropPStar_def (B l k a b c : ℕ) :
    HasPropPStar B l k a b c =
      (HasPropP B l k a b c ∧ B ^ (l - 1) ≤ a ∧ b ≠ 0 ∧ c ≠ 0 ∧
        ¬ (a = b * Nat.repunit B l ∧ c = b * Nat.repunit B k)) := by rfl

/-- Equivalence characterization of `HasPropPStar`. -/
theorem hasPropPStar_iff {B l k a b c : ℕ} :
    HasPropPStar B l k a b c ↔
      HasPropP B l k a b c ∧ B ^ (l - 1) ≤ a ∧ b ≠ 0 ∧ c ≠ 0 ∧
        ¬ (a = b * Nat.repunit B l ∧ c = b * Nat.repunit B k) := by
  rw [hasPropPStar_def]

/-- Underlying `HasPropP` witness of a `HasPropPStar` solution. -/
theorem HasPropPStar.hasPropP {B l k a b c : ℕ} (h : HasPropPStar B l k a b c) :
    HasPropP B l k a b c := (hasPropPStar_iff.mp h).1

/-- Any `HasPropPStar` witness has base `2 ≤ B`. -/
theorem HasPropPStar.two_le_base {B l k a b c : ℕ} (h : HasPropPStar B l k a b c) :
    2 ≤ B := h.hasPropP.two_le_base

/-- Any `HasPropPStar` witness has left block width `1 ≤ l`. -/
theorem HasPropPStar.one_le_l {B l k a b c : ℕ} (h : HasPropPStar B l k a b c) :
    1 ≤ l := h.hasPropP.one_le_l

/-- Any `HasPropPStar` witness has right block width `1 ≤ k`. -/
theorem HasPropPStar.one_le_k {B l k a b c : ℕ} (h : HasPropPStar B l k a b c) :
    1 ≤ k := h.hasPropP.one_le_k

/-- Left block upper bound `a < B ^ l` from `HasPropPStar`. -/
theorem HasPropPStar.a_lt {B l k a b c : ℕ} (h : HasPropPStar B l k a b c) :
    a < B ^ l := h.hasPropP.a_lt

/-- Middle digit upper bound `b < B` from `HasPropPStar`. -/
theorem HasPropPStar.b_lt {B l k a b c : ℕ} (h : HasPropPStar B l k a b c) :
    b < B := h.hasPropP.b_lt

/-- Right block upper bound `c < B ^ k` from `HasPropPStar`. -/
theorem HasPropPStar.c_lt {B l k a b c : ℕ} (h : HasPropPStar B l k a b c) :
    c < B ^ k := h.hasPropP.c_lt

/-- Homogeneous Diophantine equation `(a * B + b) * c = a * (b * B ^ k + c)` from `HasPropPStar`. -/
theorem HasPropPStar.eqn {B l k a b c : ℕ} (h : HasPropPStar B l k a b c) :
    (a * B + b) * c = a * (b * B ^ k + c) := h.hasPropP.eqn

/-- Nonzero leading digit bound `B ^ (l - 1) ≤ a` from `HasPropPStar`. -/
theorem HasPropPStar.base_pow_le_a {B l k a b c : ℕ} (h : HasPropPStar B l k a b c) :
    B ^ (l - 1) ≤ a := (hasPropPStar_iff.mp h).2.1

/-- Positivity `0 < a` of the left block from `HasPropPStar`. -/
theorem HasPropPStar.a_pos {B l k a b c : ℕ} (h : HasPropPStar B l k a b c) : 0 < a :=
  lt_of_lt_of_le (pow_pos (by have := h.two_le_base; omega) _) h.base_pow_le_a

/-- Positivity `0 < b` of the middle digit from `HasPropPStar`. -/
theorem HasPropPStar.b_pos {B l k a b c : ℕ} (h : HasPropPStar B l k a b c) : 0 < b :=
  Nat.pos_of_ne_zero (hasPropPStar_iff.mp h).2.2.1

/-- Positivity `0 < c` of the right block from `HasPropPStar`. -/
theorem HasPropPStar.c_pos {B l k a b c : ℕ} (h : HasPropPStar B l k a b c) : 0 < c :=
  Nat.pos_of_ne_zero (hasPropPStar_iff.mp h).2.2.2.1

/-- Non-repdigit condition `¬ (a = b * Nat.repunit B l ∧ c = b * Nat.repunit B k)` from
`HasPropPStar`. -/
theorem HasPropPStar.not_all_digits_eq {B l k a b c : ℕ} (h : HasPropPStar B l k a b c) :
    ¬ (a = b * Nat.repunit B l ∧ c = b * Nat.repunit B k) :=
  (hasPropPStar_iff.mp h).2.2.2.2

/-- Leading digit of `a` is nonzero for any solution of `P*_{l; k}`. -/
theorem HasPropPStar.leading_digit_ne_zero {B l k a b c : ℕ} (h : HasPropPStar B l k a b c) :
    blockDigit B l a ⟨0, h.one_le_l⟩ ≠ 0 :=
  (blockDigit_zero_ne_zero_iff h.two_le_base h.one_le_l h.a_lt).mpr h.base_pow_le_a

/-- Digit-level equivalence for `HasPropPStar`: `HasPropP`, `a_1 ≠ 0`, no two of `a, b, c` are
zero, and not all digits `a_i` and `c_j` equal `b`. -/
theorem hasPropPStar_iff_digits {B l k a b c : ℕ} :
    HasPropPStar B l k a b c ↔
      ∃ hp : HasPropP B l k a b c,
        blockDigit B l a ⟨0, hp.one_le_l⟩ ≠ 0 ∧
        ¬ (a = 0 ∧ b = 0) ∧ ¬ (a = 0 ∧ c = 0) ∧ ¬ (b = 0 ∧ c = 0) ∧
        ¬ ((∀ i : Fin l, blockDigit B l a i = b) ∧ (∀ j : Fin k, blockDigit B k c j = b)) := by
  constructor
  · intro h
    refine ⟨h.hasPropP, h.leading_digit_ne_zero, ?_, ?_, ?_, ?_⟩
    · intro h0; exact h.a_pos.ne' h0.1
    · intro h0; exact h.a_pos.ne' h0.1
    · intro h0; exact h.b_pos.ne' h0.1
    · rintro ⟨ha, hc⟩
      apply h.not_all_digits_eq
      exact ⟨(eq_mul_repunit_iff_forall_blockDigit h.two_le_base h.a_lt h.b_lt).mpr ha,
        (eq_mul_repunit_iff_forall_blockDigit h.two_le_base h.c_lt h.b_lt).mpr hc⟩
  · rintro ⟨hp, ha1, _, _, hbc, hdig⟩
    have ha_le : B ^ (l - 1) ≤ a :=
      (blockDigit_zero_ne_zero_iff hp.two_le_base hp.one_le_l hp.a_lt).mp ha1
    have ha0 : a ≠ 0 :=
      (pow_pos (by have := hp.two_le_base; omega) (l - 1) |>.trans_le ha_le).ne'
    have hb0 : b ≠ 0 := by
      intro hb
      have hdiv := hp.eqn
      simp only [hb, Nat.add_zero, Nat.zero_mul, Nat.zero_add] at hdiv
      have hB1 : 1 ≤ B := by have := hp.two_le_base; omega
      have hmul : a * c * (B - 1) = 0 := by
        zify [hB1] at hdiv ⊢
        linarith
      rcases Nat.mul_eq_zero.mp hmul with hac0 | hB0
      · rcases Nat.mul_eq_zero.mp hac0 with rfl | rfl
        · exact ha0 rfl
        · exact hbc ⟨hb, rfl⟩
      · have := hp.two_le_base; omega
    have hc0 : c ≠ 0 := by
      intro hc
      have hdiv := hp.eqn
      rw [hc, Nat.mul_zero, Nat.add_zero] at hdiv
      have : a * b * B ^ k = 0 := by linarith
      rcases Nat.mul_eq_zero.mp this with hab0 | hpow0
      · rcases Nat.mul_eq_zero.mp hab0 with rfl | rfl
        · exact ha0 rfl
        · exact hb0 rfl
      · exact absurd hpow0 (pow_ne_zero k (by have := hp.two_le_base; omega))
    rw [hasPropPStar_iff]
    refine ⟨hp, ha_le, hb0, hc0, ?_⟩
    rintro ⟨rfl, rfl⟩
    apply hdig
    exact ⟨fun i ↦ blockDigit_mul_repunit hp.two_le_base hp.b_lt i,
      fun j ↦ blockDigit_mul_repunit hp.two_le_base hp.b_lt j⟩

/-! ### Solution Finset and Middle-Digit Extension (`proposition:extension`) -/

/-- The finite set of `(2k + 1)`-digit base-`B` natural numbers having property `P*_k`. -/
noncomputable def solutionsPStar (B k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (B ^ (2 * k + 1))).filter fun N ↦
    HasPropPStar B k k (N / B ^ (k + 1)) ((N / B ^ k) % B) (N % B ^ k)

/-- Definitional expansion of `solutionsPStar`. -/
theorem solutionsPStar_def (B k : ℕ) :
    solutionsPStar B k = by
      classical
      exact (Finset.range (B ^ (2 * k + 1))).filter fun N ↦
        HasPropPStar B k k (N / B ^ (k + 1)) ((N / B ^ k) % B) (N % B ^ k) := by rfl

/-- Membership in `solutionsPStar B k`. -/
theorem mem_solutionsPStar_iff {B k N : ℕ} :
    N ∈ solutionsPStar B k ↔
      N < B ^ (2 * k + 1) ∧
        HasPropPStar B k k (N / B ^ (k + 1)) ((N / B ^ k) % B) (N % B ^ k) := by
  classical
  rw [solutionsPStar_def, Finset.mem_filter, Finset.mem_range]

/-- Every `N ∈ solutionsPStar B k` decomposes into its blocks via `concatBlocks`. -/
theorem eq_concatBlocks_of_mem_solutionsPStar {B k N : ℕ} (hN : N ∈ solutionsPStar B k) :
    N = concatBlocks B k (N / B ^ (k + 1)) ((N / B ^ k) % B) (N % B ^ k) := by
  have hp := (mem_solutionsPStar_iff.mp hN).2
  have hB : 0 < B := by have := hp.two_le_base; omega
  rw [concatBlocks_def]
  have h1 : N = N / B ^ k * B ^ k + N % B ^ k := (Nat.div_add_mod' N (B ^ k)).symm
  have h2 : N / B ^ k = (N / B ^ (k + 1)) * B + (N / B ^ k) % B := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul, Nat.div_add_mod' (N / B ^ k) B]
  calc N = (N / B ^ k) * B ^ k + N % B ^ k := h1
    _ = ((N / B ^ (k + 1)) * B + (N / B ^ k) % B) * B ^ k + N % B ^ k := by
        nth_rw 1 [h2]
    _ = (N / B ^ (k + 1)) * B ^ (k + 1) + ((N / B ^ k) % B) * B ^ k + N % B ^ k := by
        rw [pow_succ]; ring

/-- `concatBlocks B k a b c ∈ solutionsPStar B k` iff `HasPropPStar B k k a b c`. -/
theorem concatBlocks_mem_solutionsPStar_iff {B k a b c : ℕ} (hb : b < B) (hc : c < B ^ k) :
    concatBlocks B k a b c ∈ solutionsPStar B k ↔ HasPropPStar B k k a b c := by
  rw [mem_solutionsPStar_iff, concatBlocks_div_left hb hc, concatBlocks_mid hb hc,
    concatBlocks_mod_right hc]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨?_, h⟩
    simpa [show k + 1 + k = 2 * k + 1 by omega] using concatBlocks_lt h.a_lt hb hc

/-- For `k = 0`, `solutionsPStar B 0 = ∅`. -/
theorem solutionsPStar_zero (B : ℕ) : solutionsPStar B 0 = ∅ := by
  ext N
  rw [mem_solutionsPStar_iff]
  simp only [Finset.notMem_empty, iff_false, not_and]
  intro _ h
  have := h.one_le_k
  omega

/-- Middle-digit extension on the left block: `a ↦ a * B + b`. -/
def extendLeft (B a b : ℕ) : ℕ := a * B + b

/-- Middle-digit extension on the right block: `c ↦ b * B ^ k + c`. -/
def extendRight (B k b c : ℕ) : ℕ := b * B ^ k + c

/-- Middle-digit extension on a `(2k + 1)`-digit base-`B` integer `N = [a b c]`. -/
def extendNumber (B k N : ℕ) : ℕ :=
  concatBlocks B (k + 1) (extendLeft B (N / B ^ (k + 1)) ((N / B ^ k) % B))
    ((N / B ^ k) % B) (extendRight B k ((N / B ^ k) % B) (N % B ^ k))

/-- Definitional expansion of `extendLeft`. -/
theorem extendLeft_def (B a b : ℕ) : extendLeft B a b = a * B + b := by rfl

/-- Definitional expansion of `extendRight`. -/
theorem extendRight_def (B k b c : ℕ) : extendRight B k b c = b * B ^ k + c := by rfl

/-- Definitional expansion of `extendNumber`. -/
theorem extendNumber_def (B k N : ℕ) :
    extendNumber B k N =
      concatBlocks B (k + 1) (extendLeft B (N / B ^ (k + 1)) ((N / B ^ k) % B))
        ((N / B ^ k) % B) (extendRight B k ((N / B ^ k) % B) (N % B ^ k)) := by rfl

/-- Action of `extendNumber` on `concatBlocks B k a b c`. -/
theorem extendNumber_concatBlocks {B k a b c : ℕ} (hb : b < B) (hc : c < B ^ k) :
    extendNumber B k (concatBlocks B k a b c) =
      concatBlocks B (k + 1) (extendLeft B a b) b (extendRight B k b c) := by
  rw [extendNumber_def, concatBlocks_div_left hb hc, concatBlocks_mid hb hc,
    concatBlocks_mod_right hc]

/-- Middle-digit extension equivalence for `HasPropP`: `[a b c]` satisfies `P_{l; k}` if and only
if `[a b b b c]` satisfies `P_{l + 1; k + 1}`. -/
theorem hasPropP_extend_iff {B l k a b c : ℕ} (hB : 2 ≤ B) (hl : 1 ≤ l) (hk : 1 ≤ k)
    (ha : a < B ^ l) (hb : b < B) (hc : c < B ^ k) :
    HasPropP B l k a b c ↔
      HasPropP B (l + 1) (k + 1) (extendLeft B a b) b (extendRight B k b c) := by
  rw [hasPropP_iff, hasPropP_iff, extendLeft_def, extendRight_def]
  have ha_ext : a * B + b < B ^ (l + 1) := by
    have h1 : a + 1 ≤ B ^ l := ha
    calc a * B + b < a * B + B := by omega
      _ = (a + 1) * B := by ring
      _ ≤ B ^ l * B := Nat.mul_le_mul_right B h1
      _ = B ^ (l + 1) := (pow_succ B l).symm
  have hc_ext : b * B ^ k + c < B ^ (k + 1) := by
    have h1 : b + 1 ≤ B := hb
    calc b * B ^ k + c < b * B ^ k + B ^ k := by omega
      _ = (b + 1) * B ^ k := by ring
      _ ≤ B * B ^ k := Nat.mul_le_mul_right (B ^ k) h1
      _ = B ^ (k + 1) := (pow_succ' B k).symm
  constructor
  · intro ⟨_, _, _, _, _, _, heqn⟩
    refine ⟨hB, by omega, by omega, ha_ext, hb, hc_ext, ?_⟩
    calc ((a * B + b) * B + b) * (b * B ^ k + c)
        = (a * B + b) * B * (b * B ^ k + c) + b * (b * B ^ k + c) := by ring
      _ = (a * B + b) * b * B ^ (k + 1) + (a * B + b) * c * B + b * (b * B ^ k + c) := by
          rw [pow_succ']; ring
      _ = (a * B + b) * b * B ^ (k + 1) + a * (b * B ^ k + c) * B + b * (b * B ^ k + c) := by
          rw [heqn]
      _ = (a * B + b) * (b * B ^ (k + 1) + (b * B ^ k + c)) := by
          rw [pow_succ']; ring
  · intro ⟨_, _, _, _, _, _, heqn⟩
    refine ⟨hB, hl, hk, ha, hb, hc, ?_⟩
    have hmul : (a * B + b) * c * B = a * (b * B ^ k + c) * B := by
      have hexp1 : ((a * B + b) * B + b) * (b * B ^ k + c) =
          (a * B + b) * b * B ^ (k + 1) + (a * B + b) * c * B + b * (b * B ^ k + c) := by
        rw [pow_succ']; ring
      have hexp2 : (a * B + b) * (b * B ^ (k + 1) + (b * B ^ k + c)) =
          (a * B + b) * b * B ^ (k + 1) + a * (b * B ^ k + c) * B + b * (b * B ^ k + c) := by
        rw [pow_succ']; ring
      omega
    exact Nat.mul_right_cancel (by omega : 0 < B) hmul

/-- Non-trivial middle-digit extension equivalence: `[a b c]` satisfies `P*_{l; k}` if and only
if `[a b b b c]` satisfies `P*_{l + 1; k + 1}`. -/
theorem hasPropPStar_extend_iff {B l k a b c : ℕ} (hB : 2 ≤ B) (hl : 1 ≤ l) (hk : 1 ≤ k)
    (ha : a < B ^ l) (hb : b < B) (hc : c < B ^ k) :
    HasPropPStar B l k a b c ↔
      HasPropPStar B (l + 1) (k + 1) (extendLeft B a b) b (extendRight B k b c) := by
  rw [hasPropPStar_iff, hasPropPStar_iff]
  have hP := hasPropP_extend_iff hB hl hk ha hb hc
  have hlead : B ^ (l - 1) ≤ a ↔ B ^ (l + 1 - 1) ≤ extendLeft B a b := by
    rw [extendLeft_def, show l + 1 - 1 = l by omega]
    have hpow : B ^ l = B ^ (l - 1) * B := by
      rw [← pow_succ, Nat.sub_add_cancel hl]
    constructor
    · intro hle
      calc B ^ l = B ^ (l - 1) * B := hpow
        _ ≤ a * B := Nat.mul_le_mul_right B hle
        _ ≤ a * B + b := Nat.le_add_right _ _
    · intro hle
      have hlt : B ^ (l - 1) * B < (a + 1) * B := by
        calc B ^ (l - 1) * B = B ^ l := hpow.symm
          _ ≤ a * B + b := hle
          _ < a * B + B := by omega
          _ = (a + 1) * B := by ring
      have := Nat.lt_of_mul_lt_mul_right hlt
      omega
  have hrep_a : extendLeft B a b = b * Nat.repunit B (l + 1) ↔ a = b * Nat.repunit B l := by
    rw [extendLeft_def, Nat.repunit_succ', show b * (1 + B * Nat.repunit B l) =
      b * Nat.repunit B l * B + b by ring]
    constructor
    · intro heq
      have : a * B = b * Nat.repunit B l * B := by omega
      exact Nat.mul_right_cancel (by omega : 0 < B) this
    · intro heq; rw [heq]
  have hrep_c : extendRight B k b c = b * Nat.repunit B (k + 1) ↔ c = b * Nat.repunit B k := by
    rw [extendRight_def, Nat.repunit_succ, Nat.mul_add]
    exact Nat.add_left_cancel_iff
  constructor
  · rintro ⟨hp, ha_le, hb0, hc0, hnot⟩
    refine ⟨hP.mp hp, hlead.mp ha_le, hb0, ?_, ?_⟩
    · rw [extendRight_def]
      have : 0 < b * B ^ k := Nat.mul_pos (Nat.pos_of_ne_zero hb0) (pow_pos (by omega) k)
      omega
    · rintro ⟨h1, h2⟩
      exact hnot ⟨hrep_a.mp h1, hrep_c.mp h2⟩
  · rintro ⟨hp_ext, ha_ext_le, hb0, _, hnot⟩
    have hp := hP.mpr hp_ext
    have ha_le := hlead.mpr ha_ext_le
    have hc0 : c ≠ 0 := by
      intro hc_zero
      have heqn := hp.eqn
      rw [hc_zero, Nat.mul_zero, Nat.add_zero] at heqn
      have ha0 : a ≠ 0 :=
        (pow_pos (by omega : 0 < B) (l - 1) |>.trans_le ha_le).ne'
      have : 0 < a * (b * B ^ k) :=
        Nat.mul_pos (Nat.pos_of_ne_zero ha0)
          (Nat.mul_pos (Nat.pos_of_ne_zero hb0) (pow_pos (by omega) k))
      omega
    refine ⟨hp, ha_le, hb0, hc0, ?_⟩
    rintro ⟨h1, h2⟩
    exact hnot ⟨hrep_a.mpr h1, hrep_c.mpr h2⟩

/-- Number-level middle-digit extension equivalence on `solutionsPStar`. -/
theorem extendNumber_mem_solutionsPStar_iff {B k a b c : ℕ} (hB : 2 ≤ B) (hk : 1 ≤ k)
    (ha : a < B ^ k) (hb : b < B) (hc : c < B ^ k) :
    concatBlocks B k a b c ∈ solutionsPStar B k ↔
      extendNumber B k (concatBlocks B k a b c) ∈ solutionsPStar B (k + 1) := by
  rw [extendNumber_concatBlocks hb hc]
  have hc_ext : extendRight B k b c < B ^ (k + 1) := by
    rw [extendRight_def]
    calc b * B ^ k + c < b * B ^ k + B ^ k := by omega
      _ = (b + 1) * B ^ k := by ring
      _ ≤ B * B ^ k := Nat.mul_le_mul_right _ hb
      _ = B ^ (k + 1) := (pow_succ' B k).symm
  rw [concatBlocks_mem_solutionsPStar_iff hb hc, concatBlocks_mem_solutionsPStar_iff hb hc_ext]
  exact hasPropPStar_extend_iff hB hk hk ha hb hc

/-- Injectivity of `extendNumber B k` on `solutionsPStar B k`. -/
theorem extendNumber_injOn_solutionsPStar (B k : ℕ) :
    Set.InjOn (extendNumber B k) (solutionsPStar B k) := by
  intro N₁ hN₁ N₂ hN₂ hEq
  have hp₁ := (mem_solutionsPStar_iff.mp hN₁).2
  have hp₂ := (mem_solutionsPStar_iff.mp hN₂).2
  have hB : 2 ≤ B := hp₁.two_le_base
  set a₁ := N₁ / B ^ (k + 1)
  set b₁ := (N₁ / B ^ k) % B
  set c₁ := N₁ % B ^ k
  set a₂ := N₂ / B ^ (k + 1)
  set b₂ := (N₂ / B ^ k) % B
  set c₂ := N₂ % B ^ k
  have hN₁_eq : N₁ = concatBlocks B k a₁ b₁ c₁ := eq_concatBlocks_of_mem_solutionsPStar hN₁
  have hN₂_eq : N₂ = concatBlocks B k a₂ b₂ c₂ := eq_concatBlocks_of_mem_solutionsPStar hN₂
  rw [hN₁_eq, hN₂_eq] at hEq ⊢
  rw [extendNumber_concatBlocks hp₁.b_lt hp₁.c_lt,
    extendNumber_concatBlocks hp₂.b_lt hp₂.c_lt] at hEq
  have hc_ext₁ : extendRight B k b₁ c₁ < B ^ (k + 1) := by
    rw [extendRight_def]
    have := hp₁.b_lt; have := hp₁.c_lt
    calc b₁ * B ^ k + c₁ < b₁ * B ^ k + B ^ k := by omega
      _ = (b₁ + 1) * B ^ k := by ring
      _ ≤ B * B ^ k := Nat.mul_le_mul_right _ (by omega)
      _ = B ^ (k + 1) := (pow_succ' B k).symm
  have hc_ext₂ : extendRight B k b₂ c₂ < B ^ (k + 1) := by
    rw [extendRight_def]
    have := hp₂.b_lt; have := hp₂.c_lt
    calc b₂ * B ^ k + c₂ < b₂ * B ^ k + B ^ k := by omega
      _ = (b₂ + 1) * B ^ k := by ring
      _ ≤ B * B ^ k := Nat.mul_le_mul_right _ (by omega)
      _ = B ^ (k + 1) := (pow_succ' B k).symm
  rcases concatBlocks_inj hp₁.b_lt hc_ext₁ hp₂.b_lt hc_ext₂ hEq with ⟨ha_eq, hb_eq, hc_eq⟩
  rw [extendLeft_def, extendLeft_def, hb_eq] at ha_eq
  rw [extendRight_def, extendRight_def, hb_eq] at hc_eq
  have ha : a₁ = a₂ := Nat.mul_right_cancel (by omega : 0 < B) (by omega)
  have hc : c₁ = c₂ := by omega
  rw [ha, hb_eq, hc]

/-- For `1 ≤ k`, the number of `P*_k` solutions cannot decrease from `k` to `k + 1`. -/
theorem card_solutionsPStar_le_succ {B k : ℕ} (hk : 1 ≤ k) :
    (solutionsPStar B k).card ≤ (solutionsPStar B (k + 1)).card := by
  apply Finset.card_le_card_of_injOn (extendNumber B k)
  · intro N hN
    have hp := (mem_solutionsPStar_iff.mp hN).2
    have hN_eq := eq_concatBlocks_of_mem_solutionsPStar hN
    rw [hN_eq]
    exact (extendNumber_mem_solutionsPStar_iff hp.two_le_base hk hp.a_lt hp.b_lt hp.c_lt).mp
      (hN_eq ▸ hN)
  · exact extendNumber_injOn_solutionsPStar B k

/-- Iterated middle-digit extension starting at block width `k₀`: applies `extendNumber B`
`m` times from width `k₀` to width `k₀ + m`. -/
def extendNumberIter (B k₀ m N : ℕ) : ℕ :=
  Nat.rec N (fun m' acc ↦ extendNumber B (k₀ + m') acc) m

/-- Definitional expansion of `extendNumberIter`. -/
theorem extendNumberIter_def (B k₀ m N : ℕ) :
    extendNumberIter B k₀ m N =
      Nat.rec N (fun m' acc ↦ extendNumber B (k₀ + m') acc) m := by rfl

/-- Zero-step middle-digit extension is the identity. -/
@[simp]
theorem extendNumberIter_zero (B k₀ N : ℕ) :
    extendNumberIter B k₀ 0 N = N := by rfl

/-- Successor step of `extendNumberIter` applies `extendNumber B (k₀ + m)`. -/
@[simp]
theorem extendNumberIter_succ (B k₀ m N : ℕ) :
    extendNumberIter B k₀ (m + 1) N = extendNumber B (k₀ + m) (extendNumberIter B k₀ m N) := by
  rfl

/-- Iterating `extendNumber` `m` times maps `solutionsPStar B k₀` (`1 ≤ k₀`) into
`solutionsPStar B (k₀ + m)`. -/
theorem extendNumberIter_mem_solutionsPStar {B k₀ m N : ℕ} (hk₀ : 1 ≤ k₀)
    (hN : N ∈ solutionsPStar B k₀) :
    extendNumberIter B k₀ m N ∈ solutionsPStar B (k₀ + m) := by
  induction m with
  | zero => simpa using hN
  | succ m ih =>
    rw [extendNumberIter_succ, ← Nat.add_assoc]
    have hp := (mem_solutionsPStar_iff.mp ih).2
    have hEq := eq_concatBlocks_of_mem_solutionsPStar ih
    rw [hEq]
    exact (extendNumber_mem_solutionsPStar_iff hp.two_le_base (by omega) hp.a_lt hp.b_lt
      hp.c_lt).mp (hEq ▸ ih)

/-- `extendNumberIter B k₀ m` is injective on `solutionsPStar B k₀` (`1 ≤ k₀`). -/
theorem extendNumberIter_injOn_solutionsPStar (B k₀ m : ℕ) (hk₀ : 1 ≤ k₀) :
    Set.InjOn (extendNumberIter B k₀ m) (solutionsPStar B k₀) := by
  induction m with
  | zero =>
    intro x _ y _ h
    simpa using h
  | succ m ih =>
    intro x hx y hy h
    rw [extendNumberIter_succ, extendNumberIter_succ] at h
    have hx' : extendNumberIter B k₀ m x ∈ solutionsPStar B (k₀ + m) :=
      extendNumberIter_mem_solutionsPStar hk₀ hx
    have hy' : extendNumberIter B k₀ m y ∈ solutionsPStar B (k₀ + m) :=
      extendNumberIter_mem_solutionsPStar hk₀ hy
    exact ih hx hy (extendNumber_injOn_solutionsPStar B (k₀ + m) hx' hy' h)

/-! ### Divisibility and Trivial Solutions -/

/-- If `N_{l; k}` satisfies `HasPropP B l k a b c`, then `a ∣ b * c`, `b ∣ a * c * (B - 1)`,
and `c ∣ a * b * B ^ k`. -/
theorem divisibility_of_hasPropP {B l k a b c : ℕ} (h : HasPropP B l k a b c) :
    a ∣ b * c ∧ b ∣ a * c * (B - 1) ∧ c ∣ a * b * B ^ k := by
  have heqn : ((a : ℤ) * B + b) * c = a * (b * (B : ℤ) ^ k + c) := by exact_mod_cast h.eqn
  have hd1 : (a : ℤ) ∣ (b * c : ℕ) := by
    refine ⟨(b : ℤ) * (B : ℤ) ^ k - ((B : ℤ) - 1) * c, ?_⟩
    push_cast; linarith
  have hd2 : (b : ℤ) ∣ (a * c * (B - 1) : ℕ) := by
    refine ⟨(a : ℤ) * (B : ℤ) ^ k - c, ?_⟩
    have hB : 1 ≤ B := by have := h.two_le_base; omega
    push_cast [Nat.cast_sub hB]
    linarith
  have hd3 : (c : ℤ) ∣ (a * b * B ^ k : ℕ) := by
    refine ⟨(a : ℤ) * ((B : ℤ) - 1) + b, ?_⟩
    push_cast; linarith
  exact ⟨Int.ofNat_dvd.mp hd1, Int.ofNat_dvd.mp hd2, Int.ofNat_dvd.mp hd3⟩

/-- If `N_{l; k}` satisfies `HasPropP B l k a b c` and any one of `a, b, c` is `0`, then at least
two of `a, b, c` are `0`. -/
theorem trivial_of_zero_of_hasPropP {B l k a b c : ℕ} (h : HasPropP B l k a b c)
    (h0 : a = 0 ∨ b = 0 ∨ c = 0) :
    (a = 0 ∧ b = 0) ∨ (a = 0 ∧ c = 0) ∨ (b = 0 ∧ c = 0) := by
  obtain ⟨hd1, hd2, hd3⟩ := divisibility_of_hasPropP h
  have hB : 2 ≤ B := h.two_le_base
  rcases h0 with rfl | rfl | rfl
  · rw [zero_dvd_iff, Nat.mul_eq_zero] at hd1
    rcases hd1 with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · rw [zero_dvd_iff, Nat.mul_eq_zero, Nat.mul_eq_zero] at hd2
    rcases hd2 with (rfl | rfl) | hB0
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · omega
  · rw [zero_dvd_iff, Nat.mul_eq_zero, Nat.mul_eq_zero] at hd3
    rcases hd3 with (rfl | rfl) | hpow0
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact absurd hpow0 (pow_ne_zero k (by omega))

/-- Any `P_{l; k}` solution with `a = 0 ∨ b = 0 ∨ c = 0` cannot satisfy `P*_{l; k}`. -/
theorem not_hasPropPStar_of_zero {B l k a b c : ℕ} (h : HasPropP B l k a b c)
    (h0 : a = 0 ∨ b = 0 ∨ c = 0) : ¬ HasPropPStar B l k a b c := by
  intro hs
  rcases h0 with rfl | rfl | rfl
  · exact hs.a_pos.ne' rfl
  · exact hs.b_pos.ne' rfl
  · exact hs.c_pos.ne' rfl

private theorem repunit_mul_sub_one_le_pow {B k b : ℕ} :
    (B - 1) * (b * Nat.repunit B k) ≤ b * B ^ k := by
  have hmul : (B - 1) * Nat.repunit B k = B ^ k - 1 := Nat.sub_one_mul_repunit B k
  calc (B - 1) * (b * Nat.repunit B k)
      = b * ((B - 1) * Nat.repunit B k) := by ring
    _ = b * (B ^ k - 1) := by rw [hmul]
    _ ≤ b * B ^ k := Nat.mul_le_mul_left b (Nat.sub_le _ _)

/-- If `N_k` satisfies `HasPropP B k k a b c` and either `a = c`, all digits `a_i = b`, or all
digits `c_i = b`, then `N_k` is trivial (`¬ HasPropPStar B k k a b c`). -/
theorem trivial_of_eq_or_const_of_hasPropP {B k a b c : ℕ} (h : HasPropP B k k a b c)
    (hcond : a = c ∨ (∀ i : Fin k, blockDigit B k a i = b) ∨
      (∀ i : Fin k, blockDigit B k c i = b)) :
    ¬ HasPropPStar B k k a b c := by
  intro hs
  have hB : 2 ≤ B := h.two_le_base
  have ha0 : a ≠ 0 := hs.a_pos.ne'
  have hb0 : b ≠ 0 := hs.b_pos.ne'
  have hrep_eqn : (B - 1) * Nat.repunit B k = B ^ k - 1 := Nat.sub_one_mul_repunit B k
  have hpow : 1 ≤ B ^ k := Nat.one_le_pow k B (by omega)
  rcases hcond with rfl | ha_all | hc_all
  · have heq : (a * B + b) * a = a * (b * B ^ k + a) := h.eqn
    have h1 : a * (B - 1) + b = b * B ^ k := by
      have hmul : a * (a * (B - 1) + b) = a * (b * B ^ k) := by
        have hB1 : 1 ≤ B := by omega
        zify [hB1] at heq ⊢
        linarith
      exact Nat.mul_left_cancel (Nat.pos_of_ne_zero ha0) hmul
    have hmul : (B - 1) * a = b * (B ^ k - 1) := by
      have hB1 : 1 ≤ B := by omega
      zify [hB1, hpow] at h1 ⊢
      linarith
    have hmul2 : (B - 1) * a = (B - 1) * (b * Nat.repunit B k) := by
      rw [hmul, ← hrep_eqn]; ring
    have ha_rep : a = b * Nat.repunit B k :=
      Nat.mul_left_cancel (by omega : 0 < B - 1) hmul2
    exact hs.not_all_digits_eq ⟨ha_rep, ha_rep⟩
  · have ha_rep : a = b * Nat.repunit B k :=
      (eq_mul_repunit_iff_forall_blockDigit hB h.a_lt h.b_lt).mpr ha_all
    have heq : (a * B + b) * c = a * (b * B ^ k + c) := h.eqn
    have hden : a * (B - 1) + b = b * B ^ k := by
      rw [ha_rep]
      have hB1 : 1 ≤ B := by omega
      zify [hB1]
      have hrz : ((B - 1 : ℕ) : ℤ) * Nat.repunit B k = (B : ℤ) ^ k - 1 := by
        exact_mod_cast hrep_eqn
      calc (b : ℤ) * Nat.repunit B k * ((B : ℤ) - 1) + b
          = b * (((B - 1 : ℕ) : ℤ) * Nat.repunit B k) + b := by
            rw [Nat.cast_sub hB1]; push_cast; ring
        _ = b * ((B : ℤ) ^ k - 1) + b := by rw [hrz]
        _ = b * (B : ℤ) ^ k := by ring
    have hc_eq : c = a := by
      have h1 : c * (a * (B - 1) + b) = a * (b * B ^ k) := by
        have hB1 : 1 ≤ B := by omega
        zify [hB1] at heq ⊢
        linarith
      rw [hden] at h1
      exact Nat.mul_right_cancel (Nat.mul_pos (Nat.pos_of_ne_zero hb0) hpow) h1
    exact hs.not_all_digits_eq ⟨ha_rep, hc_eq ▸ ha_rep⟩
  · have hc_rep : c = b * Nat.repunit B k :=
      (eq_mul_repunit_iff_forall_blockDigit hB h.c_lt h.b_lt).mpr hc_all
    have heq : (a * B + b) * c = a * (b * B ^ k + c) := h.eqn
    have hle : (B - 1) * c ≤ b * B ^ k :=
      hc_rep ▸ repunit_mul_sub_one_le_pow
    have hden : b * B ^ k - (B - 1) * c = b := by
      rw [hc_rep]
      have hB1 : 1 ≤ B := by omega
      have hrz : ((B - 1 : ℕ) : ℤ) * Nat.repunit B k = (B : ℤ) ^ k - 1 := by
        exact_mod_cast hrep_eqn
      zify [hB1, hc_rep ▸ hle]
      calc (b : ℤ) * (B : ℤ) ^ k - ((B : ℤ) - 1) * (b * Nat.repunit B k)
          = b * (B : ℤ) ^ k - b * (((B - 1 : ℕ) : ℤ) * Nat.repunit B k) := by
            rw [Nat.cast_sub hB1]; push_cast; ring
        _ = b * (B : ℤ) ^ k - b * ((B : ℤ) ^ k - 1) := by rw [hrz]
        _ = b := by ring
    have ha_eq : a = c := by
      have h1 : a * (b * B ^ k - (B - 1) * c) = b * c := by
        have hB1 : 1 ≤ B := by omega
        zify [hB1, hle]
        zify [hB1] at heq
        linarith
      rw [hden] at h1
      exact Nat.mul_left_cancel (Nat.pos_of_ne_zero hb0) (by linarith)
    exact hs.not_all_digits_eq ⟨ha_eq ▸ hc_rep, hc_rep⟩

/-- Assuming `b ≠ 0` (and `a ≠ 0` when `a = c`), if `HasPropP B k k a b c` holds and either
`a = c`, all digits `a_i = b`, or all digits `c_i = b`, then every digit of `a` and `c` equals
`b`. -/
theorem all_digits_eq_of_eq_or_const {B k a b c : ℕ} (h : HasPropP B k k a b c) (hb0 : b ≠ 0)
    (hac0 : a = c → a ≠ 0)
    (hcond : a = c ∨ (∀ i : Fin k, blockDigit B k a i = b) ∨
      (∀ i : Fin k, blockDigit B k c i = b)) :
    (∀ i : Fin k, blockDigit B k a i = b) ∧ (∀ i : Fin k, blockDigit B k c i = b) := by
  have hB : 2 ≤ B := h.two_le_base
  have hrep_eqn : (B - 1) * Nat.repunit B k = B ^ k - 1 := Nat.sub_one_mul_repunit B k
  have hpow : 1 ≤ B ^ k := Nat.one_le_pow k B (by omega)
  rcases hcond with rfl | ha_all | hc_all
  · have ha0 : a ≠ 0 := hac0 rfl
    have heq : (a * B + b) * a = a * (b * B ^ k + a) := h.eqn
    have h1 : a * (B - 1) + b = b * B ^ k := by
      have hmul : a * (a * (B - 1) + b) = a * (b * B ^ k) := by
        have hB1 : 1 ≤ B := by omega
        zify [hB1] at heq ⊢
        linarith
      exact Nat.mul_left_cancel (Nat.pos_of_ne_zero ha0) hmul
    have hmul2 : (B - 1) * a = (B - 1) * (b * Nat.repunit B k) := by
      have hB1 : 1 ≤ B := by omega
      zify [hB1, hpow] at h1 ⊢
      have hrz : ((B - 1 : ℕ) : ℤ) * Nat.repunit B k = (B : ℤ) ^ k - 1 := by
        exact_mod_cast hrep_eqn
      calc ((B : ℤ) - 1) * a = b * (B : ℤ) ^ k - b := by linarith
        _ = b * ((B : ℤ) ^ k - 1) := by ring
        _ = ((B - 1 : ℕ) : ℤ) * Nat.repunit B k * b := by rw [hrz]; ring
        _ = ((B : ℤ) - 1) * (b * Nat.repunit B k) := by rw [Nat.cast_sub hB1]; push_cast; ring
    have ha_rep : a = b * Nat.repunit B k :=
      Nat.mul_left_cancel (by omega : 0 < B - 1) hmul2
    have hd := (eq_mul_repunit_iff_forall_blockDigit hB h.a_lt h.b_lt).mp ha_rep
    exact ⟨hd, hd⟩
  · have ha_rep : a = b * Nat.repunit B k :=
      (eq_mul_repunit_iff_forall_blockDigit hB h.a_lt h.b_lt).mpr ha_all
    have heq : (a * B + b) * c = a * (b * B ^ k + c) := h.eqn
    have hden : a * (B - 1) + b = b * B ^ k := by
      rw [ha_rep]
      have hB1 : 1 ≤ B := by omega
      zify [hB1]
      have hrz : ((B - 1 : ℕ) : ℤ) * Nat.repunit B k = (B : ℤ) ^ k - 1 := by
        exact_mod_cast hrep_eqn
      calc (b : ℤ) * Nat.repunit B k * ((B : ℤ) - 1) + b
          = b * (((B - 1 : ℕ) : ℤ) * Nat.repunit B k) + b := by
            rw [Nat.cast_sub hB1]; push_cast; ring
        _ = b * ((B : ℤ) ^ k - 1) + b := by rw [hrz]
        _ = b * (B : ℤ) ^ k := by ring
    have hc_eq : c = a := by
      have h1 : c * (a * (B - 1) + b) = a * (b * B ^ k) := by
        have hB1 : 1 ≤ B := by omega
        zify [hB1] at heq ⊢
        linarith
      rw [hden] at h1
      exact Nat.mul_right_cancel (Nat.mul_pos (Nat.pos_of_ne_zero hb0) hpow) h1
    exact ⟨ha_all, hc_eq ▸ ha_all⟩
  · have hc_rep : c = b * Nat.repunit B k :=
      (eq_mul_repunit_iff_forall_blockDigit hB h.c_lt h.b_lt).mpr hc_all
    have heq : (a * B + b) * c = a * (b * B ^ k + c) := h.eqn
    have hle : (B - 1) * c ≤ b * B ^ k :=
      hc_rep ▸ repunit_mul_sub_one_le_pow
    have hden : b * B ^ k - (B - 1) * c = b := by
      rw [hc_rep]
      have hB1 : 1 ≤ B := by omega
      have hrz : ((B - 1 : ℕ) : ℤ) * Nat.repunit B k = (B : ℤ) ^ k - 1 := by
        exact_mod_cast hrep_eqn
      zify [hB1, hc_rep ▸ hle]
      calc (b : ℤ) * (B : ℤ) ^ k - ((B : ℤ) - 1) * (b * Nat.repunit B k)
          = b * (B : ℤ) ^ k - b * (((B - 1 : ℕ) : ℤ) * Nat.repunit B k) := by
            rw [Nat.cast_sub hB1]; push_cast; ring
        _ = b * (B : ℤ) ^ k - b * ((B : ℤ) ^ k - 1) := by rw [hrz]
        _ = b := by ring
    have ha_eq : a = c := by
      have h1 : a * (b * B ^ k - (B - 1) * c) = b * c := by
        have hB1 : 1 ≤ B := by omega
        zify [hB1, hle]
        zify [hB1] at heq
        linarith
      rw [hden] at h1
      exact Nat.mul_left_cancel (Nat.pos_of_ne_zero hb0) (by linarith)
    exact ⟨ha_eq ▸ hc_all, hc_all⟩

/-- Diagonal characterization of `HasPropPStar` (`l = k`): not all digits equal `b` is
equivalent to `a ≠ c` given `b ≠ 0` and `a ≠ 0`. -/
theorem hasPropPStar_diag_iff {B k a b c : ℕ} :
    HasPropPStar B k k a b c ↔
      HasPropP B k k a b c ∧ B ^ (k - 1) ≤ a ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ≠ c := by
  constructor
  · intro hs
    refine ⟨hs.hasPropP, hs.base_pow_le_a, hs.b_pos.ne', hs.c_pos.ne', ?_⟩
    rintro rfl
    exact trivial_of_eq_or_const_of_hasPropP hs.hasPropP (Or.inl rfl) hs
  · rintro ⟨hp, ha_le, hb0, hc0, hac⟩
    rw [hasPropPStar_iff]
    refine ⟨hp, ha_le, hb0, hc0, ?_⟩
    rintro ⟨ha_rep, hc_rep⟩
    exact hac (ha_rep.trans hc_rep.symm)

/-- Benchmark counterexample (`N_1 = 100` in base `10`) when `b = 0`: `HasPropP 10 1 1 1 0 0`
holds, the leading digit satisfies `a_1 = 1 ≠ 0`, and `c_1 = b = 0`, yet `a_1 ≠ b`. -/
theorem counterexample_trivial_2_case3 :
    HasPropP 10 1 1 1 0 0 ∧ 10 ^ (1 - 1) ≤ 1 ∧
      (∀ i : Fin 1, blockDigit 10 1 0 i = 0) ∧
      blockDigit 10 1 1 ⟨0, Nat.one_pos⟩ ≠ 0 := by
  rw [hasPropP_iff]
  refine ⟨by decide, by decide, Fin.forall_fin_one.mpr ?_, ?_⟩
  · simp [blockDigit_def]
  · simp [blockDigit_def]

/-- Counterexample (`[0, 1, 0]` in base `10`) when `a = c = 0` is permitted: `HasPropP 10 1 1 0 1 0`
and `a = c = 0` hold, yet `a_1 = 0 ≠ 1 = b`. -/
theorem counterexample_trivial_2_case1 :
    HasPropP 10 1 1 0 1 0 ∧ (0 : ℕ) = 0 ∧
      blockDigit 10 1 0 ⟨0, Nat.one_pos⟩ ≠ 1 := by
  rw [hasPropP_iff]
  exact ⟨by decide, rfl, by simp [blockDigit_def]⟩

/-- Counterexample (`[0, 0, 1]` in base `10`) when `a = b = 0` is permitted: `HasPropP 10 1 1 0 0 1`
and `a_1 = b = 0` hold, yet `c_1 = 1 ≠ 0 = b`. -/
theorem counterexample_trivial_2_case2 :
    HasPropP 10 1 1 0 0 1 ∧ (∀ i : Fin 1, blockDigit 10 1 0 i = 0) ∧
      blockDigit 10 1 1 ⟨0, Nat.one_pos⟩ ≠ 0 := by
  rw [hasPropP_iff]
  refine ⟨by decide, Fin.forall_fin_one.mpr ?_, by simp [blockDigit_def]⟩
  simp [blockDigit_def]

/-- Base-10 non-vacuity benchmark: `164` (`[1, 6, 4]`) belongs to `solutionsPStar 10 1`. -/
theorem mem_164_solutionsPStar : 164 ∈ solutionsPStar 10 1 := by
  have h164 : (164 : ℕ) = concatBlocks 10 1 1 6 4 := by norm_num [concatBlocks_def]
  rw [h164, concatBlocks_mem_solutionsPStar_iff (by decide) (by decide), hasPropPStar_iff,
    hasPropP_iff]
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  norm_num [Nat.repunit_one]

end Papers.arxiv_2302_00479
