module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeffrey Shallit, "A Dombi Counterexample with Positive Lower Density", arXiv:2302.02138
(2023-02-04), https://arxiv.org/abs/2302.02138v1. Original paper copyright (c) 2023 Jeffrey
Shallit, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Combinatorics.Additive.TupleRepCount
public import PaperLib.Computability.AutomaticSequence.Basic

import Mathlib.Data.Nat.Digits.Lemmas
import TauCeti.Computability.AutomaticSequence.ReadingDirection
import TauCeti.Data.Nat.Digits

/-!
# Core Definitions and Automaton Constructions for Shallit's Dombi Counterexample

This module introduces the core definitions, finite automata, and basic properties for Jeffrey
Shallit's paper *"A Dombi Counterexample with Positive Lower Density"* (`arXiv:2302.02138`,
`examp.tex`):

1. **Dombi's conjecture**: the predicate `Papers.arxiv_2302_02138.dombiConjecture k` asserting
   that no co-infinite subset `A ⊆ ℕ` has strictly monotone `k`-tuple representation counts
   `A.tupleRepCount k`.
2. **The excluded set `F` and its complement `A`**: `Papers.arxiv_2302_02138.shallitSet`,
   consisting of natural numbers whose binary expansion has even length and begins with `11`, its
   interval characterization `∃ k, 3 * 4 ^ k ≤ n ∧ n < 4 ^ (k + 1)`, base-4 recursion, infinitude,
   and complement `Papers.arxiv_2302_02138.shallitCompl`.
3. **Automaton, Walnut morphism, and sum-triple language**: the 5-state binary MSB automaton
   `Papers.arxiv_2302_02138.shallitDFA`, the output automaton
   `Papers.arxiv_2302_02138.shallitDFAO`, binary automaticity of `shallitSet` and `shallitCompl`,
   the ternary sum relation `Papers.arxiv_2302_02138.shallitSumTriples`, and the explicit
   LSB-first carry-adder product DFA `Papers.arxiv_2302_02138.shallitSumTriplesDFA` recognizing
   `shallitSumTriples`.
4. **Counting and difference sequences**: `Papers.arxiv_2302_02138.shallitRep3`,
   `Papers.arxiv_2302_02138.shallitDiff`, `Papers.arxiv_2302_02138.shallitF`, and the strict
   monotonicity reduction from positivity of `shallitDiff`.

## Main declarations

- `Papers.arxiv_2302_02138.dombiConjecture`, `Papers.arxiv_2302_02138.dombiConjecture_def`,
  `Papers.arxiv_2302_02138.dombiConjecture_iff_not_exists`:
  Dombi's conjecture at tuple length `k`.
- `Papers.arxiv_2302_02138.shallitSet`, `Papers.arxiv_2302_02138.shallitSet_def`,
  `Papers.arxiv_2302_02138.instDecidableMemShallitSet`,
  `Papers.arxiv_2302_02138.mem_shallitSet_iff_exists_pow`,
  `Papers.arxiv_2302_02138.zero_notMem_shallitSet`,
  `Papers.arxiv_2302_02138.three_mem_shallitSet`,
  `Papers.arxiv_2302_02138.mem_shallitSet_four_mul_add`,
  `Papers.arxiv_2302_02138.mem_shallitSet_iff_rec`,
  `Papers.arxiv_2302_02138.shallitSet_infinite`, `Papers.arxiv_2302_02138.shallitCompl`,
  `Papers.arxiv_2302_02138.shallitCompl_def`, `Papers.arxiv_2302_02138.mem_shallitCompl_iff`,
  `Papers.arxiv_2302_02138.shallitCompl_compl_infinite`,
  `Papers.arxiv_2302_02138.zero_mem_shallitCompl`,
  `Papers.arxiv_2302_02138.three_notMem_shallitCompl`,
  `Papers.arxiv_2302_02138.mem_shallitCompl_four_mul_add`:
  the automatic set `F`, its complement `A = ℕ \ F`, and their arithmetic characterizations.
- `Papers.arxiv_2302_02138.shallitDFA`, `Papers.arxiv_2302_02138.shallitDFAO`,
  `Papers.arxiv_2302_02138.mem_accepts_shallitDFA_iff`,
  `Papers.arxiv_2302_02138.output_eval_shallitDFAO_iff`,
  `Papers.arxiv_2302_02138.isAutomatic_shallitSet`,
  `Papers.arxiv_2302_02138.isAutomatic_shallitCompl`,
  `Papers.arxiv_2302_02138.shallitSumTriples`, `Papers.arxiv_2302_02138.add3CarryDFA`,
  `Papers.arxiv_2302_02138.shallitTripleComplDFAO`,
  `Papers.arxiv_2302_02138.shallitSumTriplesDFA`,
  `Papers.arxiv_2302_02138.mem_accepts_shallitSumTriplesDFA_iff`,
  `Papers.arxiv_2302_02138.isRegular_accepts_shallitSumTriplesDFA`:
  the Figure 1 automaton, Walnut output morphism, automaticity, and regular sum-triple DFA.
- `Papers.arxiv_2302_02138.shallitRep3`, `Papers.arxiv_2302_02138.shallitDiff`,
  `Papers.arxiv_2302_02138.shallitF`, `Papers.arxiv_2302_02138.shallitDiff_zero`,
  `Papers.arxiv_2302_02138.shallitDiff_succ`,
  `Papers.arxiv_2302_02138.strictMono_shallitRep3_of_forall_pos`:
  representation counts, first differences, 4-adic difference sequence `f`, and monotonicity.

## Source correspondence

- `examp.tex` (lines 76–79, 88–91; Abstract and Section 1):
  `Papers.arxiv_2302_02138.dombiConjecture`, `Papers.arxiv_2302_02138.dombiConjecture_def`,
  `Papers.arxiv_2302_02138.dombiConjecture_iff_not_exists`.
- `examp.tex` (lines 100–115, , 154, 174):
  `Papers.arxiv_2302_02138.shallitSet`, `Papers.arxiv_2302_02138.instDecidableMemShallitSet`,
  `Papers.arxiv_2302_02138.mem_shallitSet_iff_exists_pow`,
  `Papers.arxiv_2302_02138.mem_shallitSet_four_mul_add`,
  `Papers.arxiv_2302_02138.mem_shallitSet_iff_rec`,
  `Papers.arxiv_2302_02138.shallitSet_infinite`, `Papers.arxiv_2302_02138.shallitCompl`,
  `Papers.arxiv_2302_02138.shallitCompl_compl_infinite`,
  `Papers.arxiv_2302_02138.shallitDFA`, `Papers.arxiv_2302_02138.mem_accepts_shallitDFA_iff`,
  `Papers.arxiv_2302_02138.isAutomatic_shallitSet`,
  `Papers.arxiv_2302_02138.isAutomatic_shallitCompl`.
- `examp.tex` (lines 174–187; Walnut commands and `G`):
  `Papers.arxiv_2302_02138.shallitDFAO`, `Papers.arxiv_2302_02138.output_eval_shallitDFAO_iff`,
  `Papers.arxiv_2302_02138.shallitSumTriples`, `Papers.arxiv_2302_02138.add3CarryDFA`,
  `Papers.arxiv_2302_02138.shallitSumTriplesDFA`,
  `Papers.arxiv_2302_02138.mem_accepts_shallitSumTriplesDFA_iff`,
  `Papers.arxiv_2302_02138.isRegular_accepts_shallitSumTriplesDFA`.
- `examp.tex` (lines 154–166, ):
  `Papers.arxiv_2302_02138.shallitRep3`, `Papers.arxiv_2302_02138.shallitDiff`,
  `Papers.arxiv_2302_02138.shallitF`, `Papers.arxiv_2302_02138.shallitDiff_zero`,
  `Papers.arxiv_2302_02138.shallitDiff_succ`,
  `Papers.arxiv_2302_02138.strictMono_shallitRep3_of_forall_pos`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2302_02138

/-! ### 1. Dombi's conjecture -/

section DombiConjecture

/-- Dombi's conjecture at tuple length `k`: no co-infinite subset `A ⊆ ℕ` has strictly monotone
`k`-tuple additive representation counts `A.tupleRepCount k`. -/
def dombiConjecture (k : ℕ) : Prop :=
  ∀ A : Set ℕ, Aᶜ.Infinite → ¬ StrictMono (A.tupleRepCount k)

/-- Definitional unfolding of `dombiConjecture`. -/
theorem dombiConjecture_def (k : ℕ) :
    dombiConjecture k = ∀ A : Set ℕ, Aᶜ.Infinite → ¬ StrictMono (A.tupleRepCount k) := by
  rfl

/-- Complement-set reformulation of Dombi's conjecture: there is no infinite excluded set
`F ⊆ ℕ` whose complement `Fᶜ` has strictly monotone `k`-tuple representation counts. -/
theorem dombiConjecture_iff_not_exists (k : ℕ) :
    dombiConjecture k ↔ ¬ ∃ F : Set ℕ, F.Infinite ∧ StrictMono (Fᶜ.tupleRepCount k) := by
  rw [dombiConjecture_def]
  constructor
  · rintro h ⟨F, hFinf, hMono⟩
    exact h Fᶜ (by simpa using hFinf) hMono
  · intro h A hAinf hMono
    exact h ⟨Aᶜ, hAinf, by simpa using hMono⟩

end DombiConjecture

/-! ### 2. The set `F` and its complement `A = ℕ \ F` -/

section ShallitSet

/-- The set `F ⊆ ℕ` of natural numbers whose base-2 expansion has even length and starts with
most significant digits `11`. -/
@[expose] def shallitSet : Set ℕ :=
  {n : ℕ | Even (Nat.digits 2 n).length ∧ (Nat.digits 2 n).reverse.take 2 = [1, 1]}

/-- Definitional unfolding of `shallitSet`. -/
theorem shallitSet_def :
    shallitSet =
      {n : ℕ | Even (Nat.digits 2 n).length ∧ (Nat.digits 2 n).reverse.take 2 = [1, 1]} :=
  rfl

/-- Computable decidable membership instance for `shallitSet`. -/
instance instDecidableMemShallitSet : DecidablePred (· ∈ shallitSet) := fun n ↦
  decidable_of_iff
    ((Nat.digits 2 n).length % 2 = 0 ∧ (Nat.digits 2 n).reverse.take 2 = [1, 1])
    (by simp [shallitSet_def, Nat.even_iff])

private lemma reverse_take_two_eq_iff (L : List ℕ) :
    L.reverse.take 2 = [1, 1] ↔ 2 ≤ L.length ∧ L.drop (L.length - 2) = [1, 1] := by
  constructor
  · intro h
    have hlen_take : (L.reverse.take 2).length = 2 := by rw [h]; rfl
    have hlen : 2 ≤ L.length := by
      rw [List.length_take, List.length_reverse] at hlen_take
      omega
    refine ⟨hlen, ?_⟩
    have hsplit : L = L.take (L.length - 2) ++ L.drop (L.length - 2) :=
      (List.take_append_drop (L.length - 2) L).symm
    have hrev_eq : L.reverse =
        (L.drop (L.length - 2)).reverse ++ (L.take (L.length - 2)).reverse := by
      conv_lhs => rw [hsplit, List.reverse_append]
    have hdrop_len : (L.drop (L.length - 2)).reverse.length = 2 := by
      rw [List.length_reverse, List.length_drop]
      omega
    have htake : L.reverse.take 2 = (L.drop (L.length - 2)).reverse := by
      rw [hrev_eq, List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega)]
    rw [h] at htake
    have hrev2 : (L.drop (L.length - 2)).reverse.reverse = ([1, 1] : List ℕ).reverse :=
      congrArg List.reverse htake.symm
    simpa using hrev2
  · rintro ⟨hlen, hdrop⟩
    have hsplit : L = L.take (L.length - 2) ++ L.drop (L.length - 2) :=
      (List.take_append_drop (L.length - 2) L).symm
    have hrev_eq : L.reverse =
        (L.drop (L.length - 2)).reverse ++ (L.take (L.length - 2)).reverse := by
      conv_lhs => rw [hsplit, List.reverse_append]
    rw [hrev_eq, hdrop]
    simp

private lemma two_pow_two_mul (k : ℕ) : 2 ^ (2 * k) = 4 ^ k := by
  rw [pow_mul]
  norm_num

/-- Interval characterization of `shallitSet`: `n ∈ shallitSet` if and only if
`3 * 4 ^ k ≤ n < 4 ^ (k + 1)` for some `k : ℕ`. -/
theorem mem_shallitSet_iff_exists_pow (n : ℕ) :
    n ∈ shallitSet ↔ ∃ k : ℕ, 3 * 4 ^ k ≤ n ∧ n < 4 ^ (k + 1) := by
  rw [shallitSet_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨heven, htake⟩
    obtain ⟨hlen, hdrop⟩ := (reverse_take_two_eq_iff (Nat.digits 2 n)).mp htake
    obtain ⟨m, hm⟩ := heven
    have hm1 : 1 ≤ m := by omega
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hlen_eq : (Nat.digits 2 n).length = 2 * k + 2 := by omega
    have hlt : n < 4 ^ (k + 1) := by
      have h1 : n < 2 ^ (2 * k + 2) :=
        (Nat.digits_length_le_iff (by decide) n).mp (by omega)
      rwa [show 2 * k + 2 = 2 * (k + 1) by omega, two_pow_two_mul] at h1
    have hdiv : n / 4 ^ k = 3 := by
      rw [← two_pow_two_mul, Nat.self_div_pow_eq_ofDigits_drop (2 * k) n (by decide)]
      rw [show 2 * k = (Nat.digits 2 n).length - 2 by omega, hdrop]
      simp [Nat.ofDigits]
    have hle : 3 * 4 ^ k ≤ n := by
      have hdm := Nat.div_mul_le_self n (4 ^ k)
      rw [hdiv] at hdm
      exact hdm
    exact ⟨k, hle, hlt⟩
  · rintro ⟨k, hle, hlt⟩
    have h4pow : 0 < 4 ^ k := by positivity
    have h2pow1 : 2 ^ (2 * k + 1) < n := by
      rw [pow_succ, two_pow_two_mul]
      omega
    have hlen_gt : 2 * k + 1 < (Nat.digits 2 n).length :=
      (Nat.lt_digits_length_iff (by decide) n).mpr h2pow1.le
    have hlen_le : (Nat.digits 2 n).length ≤ 2 * k + 2 := by
      refine (Nat.digits_length_le_iff (by decide) n).mpr ?_
      rwa [show 2 * k + 2 = 2 * (k + 1) by omega, two_pow_two_mul]
    have hlen_eq : (Nat.digits 2 n).length = 2 * k + 2 := by omega
    have heven : Even (Nat.digits 2 n).length := ⟨k + 1, by omega⟩
    have hdrop_len : ((Nat.digits 2 n).drop (2 * k)).length = 2 := by
      rw [List.length_drop, hlen_eq]
      omega
    have hdiv : n / 2 ^ (2 * k) = 3 := by
      rw [two_pow_two_mul]
      have h4 : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [pow_succ']
      rw [h4] at hlt
      exact Nat.div_eq_of_lt_le hle hlt
    rw [Nat.self_div_pow_eq_ofDigits_drop (2 * k) n (by decide)] at hdiv
    obtain ⟨a, tl1, hdrop1⟩ := List.exists_cons_of_length_eq_add_one hdrop_len
    have htl1_len : tl1.length = 1 := by
      have := congrArg List.length hdrop1
      simp only [hdrop_len, List.length_cons] at this
      omega
    obtain ⟨b, tl2, htl1⟩ := List.exists_cons_of_length_eq_add_one htl1_len
    have htl2 : tl2 = [] := by
      have := congrArg List.length htl1
      simp only [htl1_len, List.length_cons] at this
      exact List.length_eq_zero_iff.mp (by omega)
    subst htl2 htl1
    rw [hdrop1] at hdiv
    have ha_mem : a ∈ Nat.digits 2 n :=
      List.mem_of_mem_drop (hdrop1 ▸ List.mem_cons_self)
    have hb_mem : b ∈ Nat.digits 2 n :=
      List.mem_of_mem_drop (hdrop1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have ha_lt : a < 2 := Nat.digits_lt_base (by decide) ha_mem
    have hb_lt : b < 2 := Nat.digits_lt_base (by decide) hb_mem
    simp only [Nat.ofDigits_cons, Nat.ofDigits_nil, mul_zero, add_zero] at hdiv
    have ha_eq : a = 1 := by omega
    have hb_eq : b = 1 := by omega
    subst ha_eq hb_eq
    refine ⟨heven, (reverse_take_two_eq_iff (Nat.digits 2 n)).mpr ⟨by omega, ?_⟩⟩
    rwa [show (Nat.digits 2 n).length - 2 = 2 * k by omega]

/-- `0` does not belong to `shallitSet`. -/
@[simp]
theorem zero_notMem_shallitSet : 0 ∉ shallitSet := by
  decide

/-- `1` does not belong to `shallitSet`. -/
@[simp]
theorem one_notMem_shallitSet : 1 ∉ shallitSet := by
  decide

/-- `2` does not belong to `shallitSet`. -/
@[simp]
theorem two_notMem_shallitSet : 2 ∉ shallitSet := by
  decide

/-- `3` belongs to `shallitSet`. -/
@[simp]
theorem three_mem_shallitSet : 3 ∈ shallitSet := by
  decide

/-- Base-4 scaling invariance of membership in `shallitSet` for positive quotients. -/
theorem mem_shallitSet_four_mul_add {q r : ℕ} (hq : 0 < q) (hr : r < 4) :
    4 * q + r ∈ shallitSet ↔ q ∈ shallitSet := by
  rw [mem_shallitSet_iff_exists_pow, mem_shallitSet_iff_exists_pow]
  constructor
  · rintro ⟨k, hle, hlt⟩
    cases k with
    | zero =>
      simp only [zero_add, pow_one] at hlt
      omega
    | succ k' =>
      refine ⟨k', ?_, ?_⟩
      · rw [pow_succ'] at hle
        omega
      · rw [pow_succ' 4 (k' + 1)] at hlt
        omega
  · rintro ⟨k, hle, hlt⟩
    refine ⟨k + 1, ?_, ?_⟩
    · rw [pow_succ']
      omega
    · rw [pow_succ' 4 (k + 1)]
      omega

/-- Recursive characterization of `shallitSet`: `n ∈ shallitSet` iff `n = 3` or `n ≥ 4` and
`n / 4 ∈ shallitSet`. -/
theorem mem_shallitSet_iff_rec (n : ℕ) :
    n ∈ shallitSet ↔ n = 3 ∨ (4 ≤ n ∧ n / 4 ∈ shallitSet) := by
  rcases lt_or_ge n 4 with hn4 | hn4
  · interval_cases n <;> simp
  · have hq : 0 < n / 4 := Nat.div_pos hn4 (by decide)
    have hr : n % 4 < 4 := Nat.mod_lt n (by decide)
    have hdecomp : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
    constructor
    · intro hn
      right
      refine ⟨hn4, ?_⟩
      rw [← hdecomp] at hn
      exact (mem_shallitSet_four_mul_add hq hr).mp hn
    · rintro (rfl | ⟨_, hdiv⟩)
      · exact three_mem_shallitSet
      · rw [← hdecomp]
        exact (mem_shallitSet_four_mul_add hq hr).mpr hdiv

/-- `shallitSet` is infinite, witnessed by `k ↦ 3 * 4 ^ k`. -/
theorem shallitSet_infinite : shallitSet.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 3 * 4 ^ k) ?_ ?_
  · intro a b hab
    have hinj : StrictMono (fun k : ℕ ↦ 3 * 4 ^ k) :=
      strictMono_nat_of_lt_succ fun k ↦ by
        have hpos : 0 < 4 ^ k := by positivity
        rw [pow_succ']
        omega
    exact hinj.injective hab
  · intro k
    refine (mem_shallitSet_iff_exists_pow (3 * 4 ^ k)).mpr ⟨k, le_rfl, ?_⟩
    rw [pow_succ']
    have hpos : 0 < 4 ^ k := by positivity
    omega

/-- The complement `A := ℕ \ F` of `shallitSet`. -/
@[expose] def shallitCompl : Set ℕ :=
  shallitSetᶜ

/-- Definitional unfolding of `shallitCompl`. -/
theorem shallitCompl_def : shallitCompl = shallitSetᶜ :=
  rfl

/-- Computable decidable membership instance for `shallitCompl`. -/
instance instDecidableMemShallitCompl : DecidablePred (· ∈ shallitCompl) := fun n ↦
  inferInstanceAs (Decidable (n ∉ shallitSet))

/-- Membership characterization of `shallitCompl`. -/
@[simp]
theorem mem_shallitCompl_iff (n : ℕ) : n ∈ shallitCompl ↔ n ∉ shallitSet :=
  Iff.rfl

/-- The complement of `shallitCompl` (namely `shallitSet`) is infinite. -/
theorem shallitCompl_compl_infinite : shallitComplᶜ.Infinite := by
  simpa [shallitCompl_def] using shallitSet_infinite

/-- `0` belongs to `shallitCompl`. -/
theorem zero_mem_shallitCompl : 0 ∈ shallitCompl :=
  zero_notMem_shallitSet

/-- `1` belongs to `shallitCompl`. -/
theorem one_mem_shallitCompl : 1 ∈ shallitCompl :=
  one_notMem_shallitSet

/-- `2` belongs to `shallitCompl`. -/
theorem two_mem_shallitCompl : 2 ∈ shallitCompl :=
  two_notMem_shallitSet

/-- `3` does not belong to `shallitCompl`. -/
theorem three_notMem_shallitCompl : 3 ∉ shallitCompl := by
  simp [three_mem_shallitSet]

/-- Base-4 scaling invariance of membership in `shallitCompl` for positive quotients. -/
theorem mem_shallitCompl_four_mul_add {q r : ℕ} (hq : 0 < q) (hr : r < 4) :
    4 * q + r ∈ shallitCompl ↔ q ∈ shallitCompl :=
  not_congr (mem_shallitSet_four_mul_add hq hr)

end ShallitSet

/-! ### 3. Figure 1 Automaton, Walnut morphism, and sum triples -/

section Automata

/-- The 5-state binary DFA from Figure 1 of `examp.tex` accepting most-significant-first binary
expansions of elements of `shallitSet`. Transitions match `0->01, 1->23, 2->22, 3->44, 4->33`,
with initial state `0` and unique accepting state `3`. -/
def shallitDFA : DFA (Fin 2) (Fin 5) where
  step q a :=
    match q.val, a.val with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => 2
    | 1, 1 => 3
    | 2, _ => 2
    | 3, _ => 4
    | _, _ => 3
  start := 0
  accept := {3}

/-- Definitional unfolding of `shallitDFA`. -/
theorem shallitDFA_def :
    shallitDFA =
      { step := fun q a ↦
          match q.val, a.val with
          | 0, 0 => 0
          | 0, 1 => 1
          | 1, 0 => 2
          | 1, 1 => 3
          | 2, _ => 2
          | 3, _ => 4
          | _, _ => 3
        start := 0
        accept := {3} } := by
  rfl

/-- Initial state of `shallitDFA`. -/
@[simp]
theorem shallitDFA_start : shallitDFA.start = 0 := by
  rfl

/-- Accepting state set of `shallitDFA`. -/
@[simp]
theorem shallitDFA_accept : shallitDFA.accept = ({3} : Set (Fin 5)) := by
  rfl

/-- Transition function of `shallitDFA`. -/
theorem shallitDFA_step (q : Fin 5) (a : Fin 2) :
    shallitDFA.step q a =
      match q.val, a.val with
      | 0, 0 => 0
      | 0, 1 => 1
      | 1, 0 => 2
      | 1, 1 => 3
      | 2, _ => 2
      | 3, _ => 4
      | _, _ => 3 := by
  rfl

/-- The 5-state Boolean-output DFAO matching the Walnut morphisms `x` and `y` on MSB binary
words: it has the same transitions and initial state as `shallitDFA`, and outputs `true` at
state `3` and `false` elsewhere. -/
def shallitDFAO : TauCeti.DFAO (Fin 2) (Fin 5) Bool where
  step := shallitDFA.step
  start := shallitDFA.start
  output q := decide (q = 3)

/-- Definitional unfolding of `shallitDFAO`. -/
theorem shallitDFAO_def :
    shallitDFAO =
      { step := shallitDFA.step
        start := shallitDFA.start
        output := fun q ↦ decide (q = 3) } := by
  rfl

/-- Transition function of `shallitDFAO`. -/
@[simp]
theorem shallitDFAO_step (q : Fin 5) (a : Fin 2) :
    shallitDFAO.step q a = shallitDFA.step q a := by
  rfl

/-- Initial state of `shallitDFAO`. -/
@[simp]
theorem shallitDFAO_start : shallitDFAO.start = 0 := by
  rfl

/-- Output function of `shallitDFAO`. -/
@[simp]
theorem shallitDFAO_output (q : Fin 5) : shallitDFAO.output q = decide (q = 3) := by
  rfl

/-- Running `shallitDFAO` and `shallitDFA` from any state reaches the same state. -/
theorem evalFrom_shallitDFAO (q : Fin 5) (w : List (Fin 2)) :
    shallitDFAO.evalFrom q w = shallitDFA.evalFrom q w := by
  induction w generalizing q with
  | nil => simp
  | cons a w ih => simpa [TauCeti.DFAO.evalFrom_cons, DFA.evalFrom_cons] using ih _

/-- Running `shallitDFAO` and `shallitDFA` from the start state reaches the same state. -/
@[simp]
theorem eval_shallitDFAO (w : List (Fin 2)) :
    shallitDFAO.eval w = shallitDFA.eval w := by
  rw [TauCeti.DFAO.eval_eq_evalFrom, DFA.eval, shallitDFAO_start, shallitDFA_start]
  exact evalFrom_shallitDFAO 0 w

private noncomputable def shallitState (n : ℕ) : Fin 5 :=
  if n = 0 then 0
  else if n = 1 then 1
  else if n ∈ shallitSet then 3
  else if n / 2 ∈ shallitSet then 4
  else 2

private lemma not_mem_shallitSet_double_add {n a : ℕ} (hn : n ∈ shallitSet) (ha : a < 2) :
    2 * n + a ∉ shallitSet := by
  rw [mem_shallitSet_iff_exists_pow] at hn ⊢
  obtain ⟨k, hle, hlt⟩ := hn
  rintro ⟨j, hjle, hjlt⟩
  rcases le_or_gt j k with hjk | hjk
  · have hpow : 4 ^ (j + 1) ≤ 4 ^ (k + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hpow4 : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [pow_succ']
    omega
  · have hpow : 4 ^ (k + 1) ≤ 4 ^ j :=
      Nat.pow_le_pow_right (by decide) hjk
    have hpow4 : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [pow_succ']
    omega

private lemma mem_shallitSet_double_add_of_div_two {n a : ℕ} (hn : n / 2 ∈ shallitSet)
    (ha : a < 2) : 2 * n + a ∈ shallitSet := by
  rw [mem_shallitSet_iff_exists_pow] at hn ⊢
  obtain ⟨k, hle, hlt⟩ := hn
  refine ⟨k + 1, ?_, ?_⟩
  · have h1 : 6 * 4 ^ k ≤ n := by omega
    rw [pow_succ']
    omega
  · have hpow4 : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [pow_succ']
    have h1 : n < 8 * 4 ^ k := by omega
    rw [pow_succ' 4 (k + 1), hpow4]
    omega

private lemma not_mem_shallitSet_double_add_of_not_div_two {n a : ℕ} (hn2 : 2 ≤ n)
    (hdiv : n / 2 ∉ shallitSet) (ha : a < 2) : 2 * n + a ∉ shallitSet := by
  rw [mem_shallitSet_iff_exists_pow]
  rintro ⟨k, hle, hlt⟩
  cases k with
  | zero =>
    simp only [zero_add, pow_one] at hlt
    omega
  | succ k' =>
    apply hdiv
    rw [mem_shallitSet_iff_exists_pow]
    refine ⟨k', ?_, ?_⟩
    · have hpow4 : 4 ^ (k' + 1) = 4 * 4 ^ k' := by rw [pow_succ']
      rw [hpow4] at hle
      omega
    · have hpow4 : 4 ^ (k' + 1) = 4 * 4 ^ k' := by rw [pow_succ']
      rw [pow_succ' 4 (k' + 1), hpow4] at hlt
      omega

private lemma step_shallitState (n : ℕ) (a : Fin 2) :
    shallitDFA.step (shallitState n) a = shallitState (2 * n + a.val) := by
  have ha : a.val < 2 := a.isLt
  rcases eq_or_ne n 0 with rfl | hn0
  · fin_cases a <;> simp [shallitState, shallitDFA_step]
  · rcases eq_or_ne n 1 with rfl | hn1
    · fin_cases a <;> simp [shallitState, shallitDFA_step]
    · have hn2 : 2 ≤ n := by omega
      have hdiv2 : (2 * n + a.val) / 2 = n := by omega
      by_cases hnF : n ∈ shallitSet
      · have hnot : 2 * n + a.val ∉ shallitSet := not_mem_shallitSet_double_add hnF ha
        simp [shallitState, shallitDFA_step, hn0, hn1, hnF, hnot, hdiv2,
          show 2 * n + a.val ≠ 1 by omega]
      · by_cases hhalf : n / 2 ∈ shallitSet
        · have hmem : 2 * n + a.val ∈ shallitSet :=
            mem_shallitSet_double_add_of_div_two hhalf ha
          simp [shallitState, shallitDFA_step, hn0, hn1, hnF, hhalf, hmem,
            show 2 * n + a.val ≠ 1 by omega]
        · have hnot : 2 * n + a.val ∉ shallitSet :=
            not_mem_shallitSet_double_add_of_not_div_two hn2 hhalf ha
          simp [shallitState, shallitDFA_step, hn0, hn1, hnF, hhalf, hnot, hdiv2,
            show 2 * n + a.val ≠ 1 by omega]

private lemma eval_shallitDFA_eq_shallitState (w : List (Fin 2)) :
    shallitDFA.eval w = shallitState (Nat.ofDigits 2 (w.map Fin.val).reverse) := by
  induction w using List.reverseRecOn with
  | nil => simp [shallitState]
  | append_singleton w a ih =>
    rw [DFA.eval_append_singleton, ih, step_shallitState]
    simp only [List.map_append, List.map_cons, List.map_nil, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      Nat.ofDigits_cons]
    ring_nf

/-- All-word MSB specification of `shallitDFA`: `w ∈ shallitDFA.accepts` if and only if the binary
number represented by `w` (most significant digit first, allowing empty words and leading zeros)
belongs to `shallitSet`. -/
theorem mem_accepts_shallitDFA_iff (w : List (Fin 2)) :
    w ∈ shallitDFA.accepts ↔ Nat.ofDigits 2 (w.map Fin.val).reverse ∈ shallitSet := by
  rw [DFA.mem_accepts, shallitDFA_accept, Set.mem_singleton_iff, eval_shallitDFA_eq_shallitState]
  generalize Nat.ofDigits 2 (w.map Fin.val).reverse = n
  simp only [shallitState]
  split_ifs with h0 h1 hF hhalf
  · simp [h0]
  · simp [h1]
  · simp [hF]
  · simp [hF]
  · simp [hF]

/-- All-word MSB specification of `shallitDFAO`: `shallitDFAO` outputs `true` on `w` if and only if
the MSB binary value of `w` lies in `shallitSet`. -/
theorem output_eval_shallitDFAO_iff (w : List (Fin 2)) :
    shallitDFAO.output (shallitDFAO.eval w) = true ↔
      Nat.ofDigits 2 (w.map Fin.val).reverse ∈ shallitSet := by
  rw [shallitDFAO_output, decide_eq_true_eq, eval_shallitDFAO, ← mem_accepts_shallitDFA_iff,
    DFA.mem_accepts, shallitDFA_accept, Set.mem_singleton_iff]

/-- Exact Boolean output of `shallitDFAO` on any MSB binary word `w`. -/
theorem output_eval_shallitDFAO (w : List (Fin 2)) :
    shallitDFAO.output (shallitDFAO.eval w) =
      decide (Nat.ofDigits 2 (w.map Fin.val).reverse ∈ shallitSet) :=
  Bool.eq_iff_iff.mpr ((output_eval_shallitDFAO_iff w).trans decide_eq_true_iff.symm)

/-- The characteristic indicator of `shallitSet` is `2`-automatic. -/
theorem isAutomatic_shallitSet : TauCeti.IsAutomatic 2 (fun n ↦ decide (n ∈ shallitSet)) := by
  refine TauCeti.isAutomatic_iff_exists_dfao_reverse.mpr ⟨Fin 5, inferInstance, shallitDFAO, ?_⟩
  intro n
  rw [output_eval_shallitDFAO, List.map_reverse, List.reverse_reverse,
    Nat.map_val_map_ofNat_digits (b := 2) (by decide), Nat.ofDigits_digits]

/-- The characteristic indicator of `shallitCompl` is `2`-automatic. -/
theorem isAutomatic_shallitCompl :
    TauCeti.IsAutomatic 2 (fun n ↦ decide (n ∈ shallitCompl)) := by
  have heq : (fun n ↦ decide (n ∈ shallitCompl)) = fun n ↦ !(decide (n ∈ shallitSet)) := by
    funext n
    simp [shallitCompl_def]
  rw [heq]
  exact isAutomatic_shallitSet.map (! ·)

/-- The set `G` of 4-tuples `(n, i, j, k)` with `n = i + j + k` and `i, j, k ∈ shallitCompl`. -/
def shallitSumTriples : Set (ℕ × ℕ × ℕ × ℕ) :=
  {p | p.1 = p.2.1 + p.2.2.1 + p.2.2.2 ∧
    p.2.1 ∈ shallitCompl ∧ p.2.2.1 ∈ shallitCompl ∧ p.2.2.2 ∈ shallitCompl}

/-- Definitional unfolding of `shallitSumTriples`. -/
theorem shallitSumTriples_def :
    shallitSumTriples =
      {p : ℕ × ℕ × ℕ × ℕ | p.1 = p.2.1 + p.2.2.1 + p.2.2.2 ∧
        p.2.1 ∈ shallitCompl ∧ p.2.2.1 ∈ shallitCompl ∧ p.2.2.2 ∈ shallitCompl} := by
  rfl

/-- Membership characterization of `shallitSumTriples`. -/
@[simp, grind =]
theorem mem_shallitSumTriples_iff {n i j k : ℕ} :
    (n, i, j, k) ∈ shallitSumTriples ↔
      n = i + j + k ∧ i ∈ shallitCompl ∧ j ∈ shallitCompl ∧ k ∈ shallitCompl :=
  Iff.rfl

/-- Single-bit carry-adder transition for checking `n = i + j + k` LSB-first in base 2. -/
def add3CarryStep (q : Option (Fin 3)) (a : Fin 2 × Fin 2 × Fin 2 × Fin 2) : Option (Fin 3) :=
  match q with
  | none => none
  | some c =>
    let s := c.val + a.2.1.val + a.2.2.1.val + a.2.2.2.val
    if s % 2 = a.1.val then
      some ⟨s / 2, by
        have h1 := c.isLt
        have h2 := a.2.1.isLt
        have h3 := a.2.2.1.isLt
        have h4 := a.2.2.2.isLt
        omega⟩
    else none

/-- Definitional unfolding of `add3CarryStep`. -/
theorem add3CarryStep_def (q : Option (Fin 3)) (a : Fin 2 × Fin 2 × Fin 2 × Fin 2) :
    add3CarryStep q a =
      match q with
      | none => none
      | some c =>
        let s := c.val + a.2.1.val + a.2.2.1.val + a.2.2.2.val
        if s % 2 = a.1.val then
          some ⟨s / 2, by
            have h1 := c.isLt
            have h2 := a.2.1.isLt
            have h3 := a.2.2.1.isLt
            have h4 := a.2.2.2.isLt
            omega⟩
        else none := by
  rfl

/-- Explicit 4-state finite carry-adder DFA over `Fin 2 × Fin 2 × Fin 2 × Fin 2` checking
`n = i + j + k` on LSB-first padded binary 4-tuple words. -/
def add3CarryDFA : DFA (Fin 2 × Fin 2 × Fin 2 × Fin 2) (Option (Fin 3)) where
  step := add3CarryStep
  start := some 0
  accept := {some 0}

/-- Definitional unfolding of `add3CarryDFA`. -/
theorem add3CarryDFA_def :
    add3CarryDFA =
      { step := add3CarryStep
        start := some 0
        accept := {some 0} } := by
  rfl

private lemma add3CarryDFA_evalFrom_none (w : List (Fin 2 × Fin 2 × Fin 2 × Fin 2)) :
    add3CarryDFA.evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons a w ih => simpa [DFA.evalFrom_cons, add3CarryDFA, add3CarryStep] using ih

private lemma add3CarryDFA_evalFrom_some_iff (c c' : Fin 3)
    (w : List (Fin 2 × Fin 2 × Fin 2 × Fin 2)) :
    add3CarryDFA.evalFrom (some c) w = some c' ↔
      c.val +
          Nat.ofDigits 2 (w.map fun x ↦ x.2.1.val) +
          Nat.ofDigits 2 (w.map fun x ↦ x.2.2.1.val) +
          Nat.ofDigits 2 (w.map fun x ↦ x.2.2.2.val) =
        Nat.ofDigits 2 (w.map fun x ↦ x.1.val) + 2 ^ w.length * c'.val := by
  induction w generalizing c with
  | nil =>
    simp only [DFA.evalFrom_nil, List.map_nil, Nat.ofDigits_nil, List.length_nil, pow_zero,
      one_mul, add_zero, zero_add, Option.some.injEq]
    exact Fin.ext_iff
  | cons a w ih =>
    rw [DFA.evalFrom_cons]
    simp only [List.map_cons, Nat.ofDigits_cons, List.length_cons, pow_succ']
    have hc := c.isLt
    have h21 := a.2.1.isLt
    have h221 := a.2.2.1.isLt
    have h222 := a.2.2.2.isLt
    have hs_lt : (c.val + a.2.1.val + a.2.2.1.val + a.2.2.2.val) / 2 < 3 := by omega
    change add3CarryDFA.evalFrom (add3CarryStep (some c) a) w = some c' ↔ _
    rw [add3CarryStep_def]
    dsimp only
    split_ifs with hmod
    · rw [ih ⟨(c.val + a.2.1.val + a.2.2.1.val + a.2.2.2.val) / 2, hs_lt⟩, mul_assoc]
      dsimp only
      omega
    · rw [add3CarryDFA_evalFrom_none]
      constructor
      · intro h
        cases h
      · intro heq
        exfalso
        apply hmod
        rw [mul_assoc] at heq
        omega

/-- LSB-first all-word specification of `add3CarryDFA`. -/
theorem mem_accepts_add3CarryDFA_iff (w : List (Fin 2 × Fin 2 × Fin 2 × Fin 2)) :
    w ∈ add3CarryDFA.accepts ↔
      Nat.ofDigits 2 (w.map fun x ↦ x.1.val) =
        Nat.ofDigits 2 (w.map fun x ↦ x.2.1.val) +
        Nat.ofDigits 2 (w.map fun x ↦ x.2.2.1.val) +
        Nat.ofDigits 2 (w.map fun x ↦ x.2.2.2.val) := by
  rw [DFA.mem_accepts]
  change add3CarryDFA.evalFrom (some 0) w ∈ ({some 0} : Set (Option (Fin 3))) ↔ _
  rw [Set.mem_singleton_iff, add3CarryDFA_evalFrom_some_iff 0 0 w]
  simp only [Fin.val_zero, zero_add, mul_zero, add_zero]
  exact eq_comm

/-- Product DFAO testing membership in `shallitCompl` simultaneously on the `(i, j, k)` tracks
of an LSB-first 4-tuple binary word via `shallitDFAO.reverse`. -/
def shallitTripleComplDFAO :
    TauCeti.DFAO (Fin 2 × Fin 2 × Fin 2 × Fin 2)
      ((Fin 5 → Set.range shallitDFAO.output) ×
       ((Fin 5 → Set.range shallitDFAO.output) ×
        (Fin 5 → Set.range shallitDFAO.output)))
      (Bool × (Bool × Bool)) :=
  (shallitDFAO.reverse.comap (fun x : Fin 2 × Fin 2 × Fin 2 × Fin 2 ↦ x.2.1)).prod
    ((shallitDFAO.reverse.comap (fun x : Fin 2 × Fin 2 × Fin 2 × Fin 2 ↦ x.2.2.1)).prod
     (shallitDFAO.reverse.comap (fun x : Fin 2 × Fin 2 × Fin 2 × Fin 2 ↦ x.2.2.2)))

/-- Definitional unfolding of `shallitTripleComplDFAO`. -/
theorem shallitTripleComplDFAO_def :
    shallitTripleComplDFAO =
      (shallitDFAO.reverse.comap (fun x : Fin 2 × Fin 2 × Fin 2 × Fin 2 ↦ x.2.1)).prod
        ((shallitDFAO.reverse.comap (fun x : Fin 2 × Fin 2 × Fin 2 × Fin 2 ↦ x.2.2.1)).prod
         (shallitDFAO.reverse.comap (fun x : Fin 2 × Fin 2 × Fin 2 × Fin 2 ↦ x.2.2.2))) := by
  rfl

/-- Explicit finite-state DFA over `Fin 2 × Fin 2 × Fin 2 × Fin 2` reading LSB-first padded
4-tuple binary words and recognizing `shallitSumTriples`, formed as the product of `add3CarryDFA`
with three reversed copies of `shallitDFAO`. -/
def shallitSumTriplesDFA :
    DFA (Fin 2 × Fin 2 × Fin 2 × Fin 2)
      (Option (Fin 3) ×
        ((Fin 5 → Set.range shallitDFAO.output) ×
         ((Fin 5 → Set.range shallitDFAO.output) ×
          (Fin 5 → Set.range shallitDFAO.output)))) :=
  add3CarryDFA.inter (shallitTripleComplDFAO.toDFA {(false, (false, false))})

/-- Definitional unfolding of `shallitSumTriplesDFA`. -/
theorem shallitSumTriplesDFA_def :
    shallitSumTriplesDFA =
      add3CarryDFA.inter (shallitTripleComplDFAO.toDFA {(false, (false, false))}) := by
  rfl

private lemma output_eval_reverse_shallitDFAO_eq_false_iff (u : List (Fin 2)) :
    shallitDFAO.reverse.output (shallitDFAO.reverse.eval u) = false ↔
      Nat.ofDigits 2 (u.map Fin.val) ∈ shallitCompl := by
  rw [TauCeti.DFAO.output_eval_reverse, mem_shallitCompl_iff]
  rw [← Bool.not_eq_true, output_eval_shallitDFAO_iff]
  simp

/-- All-word LSB-first specification of `shallitSumTriplesDFA`: a 4-tuple word `w` is accepted
iff the base-2 values of its four tracks form an element of `shallitSumTriples` (for all word
lengths, including `[]` and trailing zeros). -/
theorem mem_accepts_shallitSumTriplesDFA_iff (w : List (Fin 2 × Fin 2 × Fin 2 × Fin 2)) :
    w ∈ shallitSumTriplesDFA.accepts ↔
      (Nat.ofDigits 2 (w.map fun x ↦ x.1.val),
        Nat.ofDigits 2 (w.map fun x ↦ x.2.1.val),
        Nat.ofDigits 2 (w.map fun x ↦ x.2.2.1.val),
        Nat.ofDigits 2 (w.map fun x ↦ x.2.2.2.val)) ∈ shallitSumTriples := by
  rw [shallitSumTriplesDFA_def, DFA.accepts_inter, Language.mem_inf,
    mem_accepts_add3CarryDFA_iff, TauCeti.DFAO.mem_accepts_toDFA, Set.mem_singleton_iff,
    mem_shallitSumTriples_iff]
  simp only [shallitTripleComplDFAO_def, TauCeti.DFAO.eval_prod, TauCeti.DFAO.prod_output,
    TauCeti.DFAO.eval_comap, TauCeti.DFAO.comap_output, Prod.mk.injEq]
  simp only [output_eval_reverse_shallitDFAO_eq_false_iff, List.map_map, Function.comp_def]

/-- The language accepted by `shallitSumTriplesDFA` is regular. -/
theorem isRegular_accepts_shallitSumTriplesDFA :
    shallitSumTriplesDFA.accepts.IsRegular := by
  rw [shallitSumTriplesDFA_def, DFA.accepts_inter]
  refine Language.IsRegular.inf ?_ ?_
  · exact Language.isRegular_iff.mpr ⟨Option (Fin 3), inferInstance, add3CarryDFA, rfl⟩
  · exact shallitTripleComplDFAO.isRegular_accepts_toDFA {(false, (false, false))}

end Automata

/-! ### 4. Representation count `r(3, A, n)` and difference sequences `d(n)`, `f(n)` -/

section Sequences

/-- Number of ordered triples `(i, j, k)` in `shallitCompl` summing to `n`, i.e.
`r(3, A, n)`. -/
noncomputable def shallitRep3 (n : ℕ) : ℕ :=
  shallitCompl.tupleRepCount 3 n

/-- Definitional unfolding of `shallitRep3`. -/
theorem shallitRep3_def (n : ℕ) :
    shallitRep3 n = shallitCompl.tupleRepCount 3 n := by
  rfl

/-- At `n = 0`, the unique 3-tuple in `shallitCompl` summing to `0` is `(0, 0, 0)`. -/
@[simp]
theorem shallitRep3_zero : shallitRep3 0 = 1 := by
  rw [shallitRep3_def, Set.tupleRepCount_def]
  have hsing : {x : Fin 3 → ℕ | (∀ i, x i ∈ shallitCompl) ∧ ∑ i, x i = 0} = {fun _ ↦ 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, hsum⟩
      ext i
      have hle : x i ≤ ∑ j, x j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    · rintro rfl
      refine ⟨fun _ ↦ zero_mem_shallitCompl, by simp⟩
  rw [hsing, Set.ncard_singleton]

/-- First difference sequence `d(n) := r(3, A, n) - r(3, A, n - 1)` in `ℤ`, with the standard
convention `r(3, A, -1) = 0` so that `shallitDiff 0 = shallitRep3 0 = 1`. -/
noncomputable def shallitDiff (n : ℕ) : ℤ :=
  (shallitRep3 n : ℤ) - if n = 0 then 0 else (shallitRep3 (n - 1) : ℤ)

/-- Definitional unfolding of `shallitDiff`. -/
theorem shallitDiff_def (n : ℕ) :
    shallitDiff n = (shallitRep3 n : ℤ) - if n = 0 then 0 else (shallitRep3 (n - 1) : ℤ) := by
  rfl

/-- At `n = 0`, `shallitDiff 0 = 1`. -/
@[simp]
theorem shallitDiff_zero : shallitDiff 0 = 1 := by
  rw [shallitDiff_def]
  simp

/-- At `n + 1`, `shallitDiff (n + 1) = r(3, A, n + 1) - r(3, A, n)`. -/
@[simp]
theorem shallitDiff_succ (n : ℕ) :
    shallitDiff (n + 1) = (shallitRep3 (n + 1) : ℤ) - (shallitRep3 n : ℤ) := by
  rw [shallitDiff_def]
  simp

/-- The 4-adic difference sequence `f(n) := d(n) - 4 * d(⌊n / 4⌋)` in `ℤ`. -/
noncomputable def shallitF (n : ℕ) : ℤ :=
  shallitDiff n - 4 * shallitDiff (n / 4)

/-- Definitional unfolding of `shallitF`. -/
theorem shallitF_def (n : ℕ) :
    shallitF n = shallitDiff n - 4 * shallitDiff (n / 4) := by
  rfl

/-- Strict positivity of `shallitDiff` everywhere implies `StrictMono shallitRep3`. -/
theorem strictMono_shallitRep3_of_forall_pos (h : ∀ n : ℕ, 0 < shallitDiff n) :
    StrictMono shallitRep3 := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hpos := h (n + 1)
  rw [shallitDiff_succ] at hpos
  omega

end Sequences

end Papers.arxiv_2302_02138
