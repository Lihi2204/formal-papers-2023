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

public import Mathlib.Combinatorics.Enumerative.Composition

/-!
# Core Definitions for Arndt and De Morgan Integer Compositions

Combinatorial pair representations, composition classes, counts, and the signed pairwise
difference statistic for Brian Hopkins and Aram Tangboonduangjit, *Arndt and De Morgan Integer
Compositions* (`arXiv:2307.12434`), formalized on `Composition n`:

- **Even-padded pairs**: `evenPairs`, `unpadPairs`, `IsValidPairList`, `evenPaddedPairs`, and
  `ofValidPairList` represent compositions as valid pair lists by padding an odd-length
  composition with a terminal `0`.
- **Arndt and De Morgan classes**: `IsArndt` / `arndtFinset` ($A(n)$) and `HasOddParts` /
  `oddPartsFinset` ($C_{\mathrm{odd}}(n)$).
- **Signed pairwise difference**: `maxPairwiseDiff` ($h(c)$) and its exact order characterizations
  for `1 ≤ n`.
- **Generalized Arndt compositions**: `IsGenArndtBlocks`, `IsGenArndt`, `genArndtFinset`
  ($A(n, k)$), `genArndtOddFinset` ($A^o(n, k)$), `genArndtEvenFinset` ($A^e(n, k)$), and the
  integer-indexed count `genArndtCount` ($a(n, k)$).
- **Parity-restricted classes**: `HasOddOrBoundedEvenParts` / `oddBoundedEvenFinset` /
  `oddBoundedEvenCount` ($C_{\mathrm{odd}}^{2k}(n), c_{\mathrm{odd}}^{2k}(n)$) and
  `HasEvenOrBoundedOddParts` / `evenBoundedOddFinset` / `evenBoundedOddCount`
  ($C_{\mathrm{even}}^{2k+1}(n), c_{\mathrm{even}}^{2k+1}(n)$).

## Main declarations

- `Papers.arxiv_2307_12434.evenPairs`, `Papers.arxiv_2307_12434.unpadPairs`,
  `Papers.arxiv_2307_12434.IsValidPairList`, `Papers.arxiv_2307_12434.evenPaddedPairs`,
  `Papers.arxiv_2307_12434.ofValidPairList`.
- `Papers.arxiv_2307_12434.IsArndt`, `Papers.arxiv_2307_12434.arndtFinset`,
  `Papers.arxiv_2307_12434.HasOddParts`, `Papers.arxiv_2307_12434.oddPartsFinset`.
- `Papers.arxiv_2307_12434.maxPairwiseDiff`, `Papers.arxiv_2307_12434.maxPairwiseDiff_lt_iff`,
  `Papers.arxiv_2307_12434.maxPairwiseDiff_le_iff`.
- `Papers.arxiv_2307_12434.IsGenArndt`, `Papers.arxiv_2307_12434.IsGenArndtBlocks`,
  `Papers.arxiv_2307_12434.genArndtFinset`, `Papers.arxiv_2307_12434.genArndtOddFinset`,
  `Papers.arxiv_2307_12434.genArndtEvenFinset`, `Papers.arxiv_2307_12434.genArndtCount`.
- `Papers.arxiv_2307_12434.HasOddOrBoundedEvenParts`,
  `Papers.arxiv_2307_12434.oddBoundedEvenFinset`, `Papers.arxiv_2307_12434.oddBoundedEvenCount`,
  `Papers.arxiv_2307_12434.HasEvenOrBoundedOddParts`,
  `Papers.arxiv_2307_12434.evenBoundedOddFinset`, `Papers.arxiv_2307_12434.evenBoundedOddCount`.

## Source correspondence

Source file: `main.tex` (`arXiv:2307.12434`):

- Section 1, Definition 1.1 (`main.tex:64-66`): `IsArndt`, `isArndt_iff_evenPaddedPairs`,
  `arndtFinset`.
- Section 1, Definition 1.2 (`main.tex:88-90`): `HasOddParts`, `oddPartsFinset`.
- Section 2, even-length padding (`main.tex:102`): `evenPairs`, `unpadPairs`, `IsValidPairList`,
  `evenPaddedPairs`, `ofValidPairList`.
- Section 3, Definition 3.2 (, `main.tex:245-249`): `maxPairwiseDiff`,
  `maxPairwiseDiff_lt_iff`, `maxPairwiseDiff_le_iff`, `le_maxPairwiseDiff_iff`,
  `exists_mem_evenPaddedPairs_eq_maxPairwiseDiff`, `maxPairwiseDiff_lt_zero_iff`.
- Section 4, Definition 4.1 (, `main.tex:413-415, 449`): `IsGenArndt`,
  `IsGenArndtBlocks`, `genArndtFinset`, `genArndtOddFinset`, `genArndtEvenFinset`,
  `card_genArndtFinset_eq_odd_add_even`, `genArndtCount`.
- Section 4, Definition 4.3 (`main.tex:530-534`): `HasOddOrBoundedEvenParts`,
  `oddBoundedEvenFinset`, `oddBoundedEvenCount`, `oddBoundedEvenFinset_eq_univ_of_le`,
  `HasEvenOrBoundedOddParts`, `evenBoundedOddFinset`, `evenBoundedOddCount`,
  `evenBoundedOddFinset_eq_univ_of_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_12434

open Composition
open scoped Finset

/-! ### Even-padded pair representation -/

/-- Groups a list of natural numbers into consecutive pairs, padding a trailing singleton `a` as
`(a, 0)` so that every list is represented as a list of pairs. -/
def evenPairs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | [a] => [(a, 0)]
  | a :: b :: rest => (a, b) :: evenPairs rest

@[simp, grind =] theorem evenPairs_nil : evenPairs [] = [] := by rfl
@[simp, grind =] theorem evenPairs_singleton (a : ℕ) : evenPairs [a] = [(a, 0)] := by rfl
@[simp, grind =] theorem evenPairs_cons_cons (a b : ℕ) (rest : List ℕ) :
    evenPairs (a :: b :: rest) = (a, b) :: evenPairs rest := by rfl
@[simp, grind =] theorem evenPairs_eq_nil_iff {l : List ℕ} : evenPairs l = [] ↔ l = [] := by
  match l with | [] | [a] | a :: b :: rest => simp

/-- Appending a list after an even-length prefix commutes with `evenPairs`. -/
theorem evenPairs_append_of_even {l₁ l₂ : List ℕ} (heven : Even l₁.length) :
    evenPairs (l₁ ++ l₂) = evenPairs l₁ ++ evenPairs l₂ := by
  match l₁ with
  | [] => simp
  | [a] => simp at heven
  | a :: b :: rest =>
    rcases heven with ⟨k, hk⟩
    have hrest : Even rest.length := ⟨k - 1, by simp at hk; omega⟩
    simp [evenPairs_append_of_even hrest]

/-- Flattens a list of pairs of natural numbers back into a list of parts, omitting a terminal
zero second coordinate when it appears in the final pair. -/
def unpadPairs : List (ℕ × ℕ) → List ℕ
  | [] => []
  | p :: rest => if rest = [] ∧ p.2 = 0 then [p.1] else p.1 :: p.2 :: unpadPairs rest

@[simp, grind =] theorem unpadPairs_nil : unpadPairs [] = [] := by rfl
@[simp, grind =] theorem unpadPairs_singleton_zero (a : ℕ) : unpadPairs [(a, 0)] = [a] := by rfl
@[simp] theorem unpadPairs_singleton_of_ne_zero {p : ℕ × ℕ} (hp : p.2 ≠ 0) :
    unpadPairs [p] = [p.1, p.2] := by simp [unpadPairs, hp]
@[simp, grind =] theorem unpadPairs_cons_cons (p q : ℕ × ℕ) (rest : List (ℕ × ℕ)) :
    unpadPairs (p :: q :: rest) = p.1 :: p.2 :: unpadPairs (q :: rest) := by simp [unpadPairs]
theorem unpadPairs_cons (p : ℕ × ℕ) (rest : List (ℕ × ℕ)) :
    unpadPairs (p :: rest) =
      if rest = [] ∧ p.2 = 0 then [p.1] else p.1 :: p.2 :: unpadPairs rest := by rfl

@[simp, grind =] theorem unpadPairs_eq_nil_iff {ps : List (ℕ × ℕ)} :
    unpadPairs ps = [] ↔ ps = [] := by
  cases ps with | nil => simp | cons p rest => rw [unpadPairs_cons]; split <;> simp

/-- Predicate on a list of pairs of natural numbers asserting that every pair has positive first
entry and every non-final pair also has positive second entry. -/
def IsValidPairList : List (ℕ × ℕ) → Prop
  | [] => True
  | [p] => 0 < p.1
  | p :: q :: rest => 0 < p.1 ∧ 0 < p.2 ∧ IsValidPairList (q :: rest)

@[simp] theorem isValidPairList_nil : IsValidPairList [] := by trivial
@[simp, grind =] theorem isValidPairList_singleton_iff (p : ℕ × ℕ) :
    IsValidPairList [p] ↔ 0 < p.1 := by rfl
@[simp, grind =] theorem isValidPairList_cons_cons_iff (p q : ℕ × ℕ) (rest : List (ℕ × ℕ)) :
    IsValidPairList (p :: q :: rest) ↔ 0 < p.1 ∧ 0 < p.2 ∧ IsValidPairList (q :: rest) := by rfl
theorem isValidPairList_cons_iff (p : ℕ × ℕ) (rest : List (ℕ × ℕ)) :
    IsValidPairList (p :: rest) ↔ 0 < p.1 ∧ (rest = [] ∨ 0 < p.2) ∧ IsValidPairList rest := by
  cases rest <;> simp

/-- Decidability of `IsValidPairList`. -/
instance instDecidablePredIsValidPairList : DecidablePred IsValidPairList
  | [] => isTrue isValidPairList_nil
  | [p] => decidable_of_iff (0 < p.1) (isValidPairList_singleton_iff p).symm
  | p :: q :: rest =>
    have : Decidable (IsValidPairList (q :: rest)) := instDecidablePredIsValidPairList (q :: rest)
    decidable_of_iff (0 < p.1 ∧ 0 < p.2 ∧ IsValidPairList (q :: rest))
      (isValidPairList_cons_cons_iff p q rest).symm

/-- Every pair in a valid pair list has a positive first coordinate. -/
theorem pos_fst_of_mem_of_isValidPairList {ps : List (ℕ × ℕ)} (hps : IsValidPairList ps)
    {p : ℕ × ℕ} (hp : p ∈ ps) : 0 < p.1 := by
  match ps with
  | [] => simp at hp
  | [q] => simp only [List.mem_singleton] at hp; exact hp ▸ hps
  | q :: r :: rest =>
    rw [isValidPairList_cons_cons_iff] at hps
    exact (List.mem_cons.mp hp).elim (fun h ↦ h ▸ hps.1)
      (pos_fst_of_mem_of_isValidPairList hps.2.2)

/-- Pairing a list of positive natural numbers via `evenPairs` yields a valid pair list. -/
theorem isValidPairList_evenPairs {l : List ℕ} (hl : ∀ x ∈ l, 0 < x) :
    IsValidPairList (evenPairs l) := by
  match l with
  | [] => simp
  | [a] => exact hl a (by simp)
  | a :: b :: rest =>
    rw [evenPairs_cons_cons, isValidPairList_cons_iff]
    exact ⟨hl a (by simp), Or.inr (hl b (by simp)),
      isValidPairList_evenPairs fun x hx ↦ hl x (by simp [hx])⟩

/-- Pairing a list of natural numbers via `evenPairs` preserves the total sum of entries. -/
theorem sum_evenPairs (l : List ℕ) : ((evenPairs l).map fun p ↦ p.1 + p.2).sum = l.sum := by
  match l with | [] | [a] => simp | a :: b :: rest => simp [sum_evenPairs rest, add_assoc]

/-- Unpadding `evenPairs l` recovers `l` whenever every entry of `l` is positive. -/
theorem unpadPairs_evenPairs {l : List ℕ} (hl : ∀ x ∈ l, 0 < x) :
    unpadPairs (evenPairs l) = l := by
  match l with
  | [] | [a] => simp
  | [a, b] => simp [Nat.ne_of_gt (hl b (by simp))]
  | a :: b :: c :: rest =>
    have hne : evenPairs (c :: rest) ≠ [] := by simp
    rw [evenPairs_cons_cons, unpadPairs_cons]
    simp only [hne, false_and, ↓reduceIte]
    rw [unpadPairs_evenPairs fun x hx ↦ hl x (by simp [hx])]

/-- Membership in `unpadPairs ps` for a valid pair list `ps`. -/
theorem mem_unpadPairs_iff {ps : List (ℕ × ℕ)} (hps : IsValidPairList ps) {x : ℕ} :
    x ∈ unpadPairs ps ↔ ∃ p ∈ ps, x = p.1 ∨ (p.2 ≠ 0 ∧ x = p.2) := by
  match ps with
  | [] => simp
  | [(a, b)] => by_cases hb : b = 0 <;> simp [hb]
  | p :: q :: rest =>
    rw [isValidPairList_cons_cons_iff] at hps
    have hp2 : p.2 ≠ 0 := Nat.ne_of_gt hps.2.1
    rw [unpadPairs_cons_cons, List.mem_cons, List.mem_cons, mem_unpadPairs_iff hps.2.2]
    conv_rhs => rw [List.exists_mem_cons_iff]
    rw [and_iff_right hp2, or_assoc]

/-- Every entry produced by `unpadPairs` on a valid pair list is positive. -/
theorem pos_of_mem_unpadPairs {ps : List (ℕ × ℕ)} (hps : IsValidPairList ps)
    {x : ℕ} (hx : x ∈ unpadPairs ps) : 0 < x := by
  rcases (mem_unpadPairs_iff hps).mp hx with ⟨p, hp, rfl | ⟨hp2, rfl⟩⟩
  · exact pos_fst_of_mem_of_isValidPairList hps hp
  · exact Nat.pos_of_ne_zero hp2

/-- Unpadding a list of pairs preserves the total sum of coordinates. -/
theorem sum_unpadPairs (ps : List (ℕ × ℕ)) :
    (unpadPairs ps).sum = (ps.map fun p ↦ p.1 + p.2).sum := by
  match ps with
  | [] => simp
  | [(a, b)] => by_cases hb : b = 0 <;> simp [hb]
  | p :: q :: rest => simp [sum_unpadPairs (q :: rest), add_assoc]

/-- Pairing `unpadPairs ps` via `evenPairs` recovers any valid pair list `ps`. -/
theorem evenPairs_unpadPairs {ps : List (ℕ × ℕ)} (hps : IsValidPairList ps) :
    evenPairs (unpadPairs ps) = ps := by
  match ps with
  | [] => simp
  | [(a, b)] => by_cases hb : b = 0 <;> simp [hb]
  | p :: q :: rest =>
    rw [isValidPairList_cons_cons_iff] at hps; simp [evenPairs_unpadPairs hps.2.2]

/-- For a valid pair list `ps`, `(unpadPairs ps).length` is even iff no pair has `p.2 = 0`. -/
theorem even_length_unpadPairs_iff {ps : List (ℕ × ℕ)} (hps : IsValidPairList ps) :
    Even (unpadPairs ps).length ↔ ∀ p ∈ ps, p.2 ≠ 0 := by
  match ps with
  | [] => simp
  | [(a, b)] => by_cases hb : b = 0 <;> simp [hb]
  | p :: q :: rest =>
    rw [isValidPairList_cons_cons_iff] at hps
    have hp2 : p.2 ≠ 0 := Nat.ne_of_gt hps.2.1
    rw [unpadPairs_cons_cons, List.forall_mem_cons, ← even_length_unpadPairs_iff hps.2.2]
    simp only [List.length_cons]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨hp2, k - 1, by omega⟩, fun ⟨_, k, hk⟩ ↦ ⟨k + 1, by omega⟩⟩

section EvenPaddedPairs

variable {n : ℕ}

/-- The even-padded pair list of `c : Composition n`, grouping consecutive blocks into pairs and
padding a final unpaired block `a` as `(a, 0)`. -/
def evenPaddedPairs (c : Composition n) : List (ℕ × ℕ) := evenPairs c.blocks

theorem evenPaddedPairs_def (c : Composition n) : evenPaddedPairs c = evenPairs c.blocks := by rfl

/-- The even-padded pair list of a composition is always a valid pair list. -/
theorem isValidPairList_evenPaddedPairs (c : Composition n) :
    IsValidPairList (evenPaddedPairs c) := by
  rw [evenPaddedPairs_def]; exact isValidPairList_evenPairs fun _ hx ↦ c.blocks_pos hx

/-- The pair sums of `evenPaddedPairs c` add up to `n`. -/
theorem sum_evenPaddedPairs (c : Composition n) :
    ((evenPaddedPairs c).map fun p ↦ p.1 + p.2).sum = n := by
  rw [evenPaddedPairs_def]; exact (sum_evenPairs c.blocks).trans c.blocks_sum

@[simp, grind =] theorem unpadPairs_evenPaddedPairs (c : Composition n) :
    unpadPairs (evenPaddedPairs c) = c.blocks := by
  rw [evenPaddedPairs_def]; exact unpadPairs_evenPairs fun _ hx ↦ c.blocks_pos hx

/-- Two compositions of `n` are equal if they have the same even-padded pairs. -/
theorem evenPaddedPairs_injective : Function.Injective (@evenPaddedPairs n) := by
  intro c₁ c₂ h; ext1; simpa using congrArg unpadPairs h

@[simp] theorem evenPaddedPairs_inj {c₁ c₂ : Composition n} :
    evenPaddedPairs c₁ = evenPaddedPairs c₂ ↔ c₁ = c₂ := evenPaddedPairs_injective.eq_iff
@[simp, grind =] theorem evenPaddedPairs_eq_nil_iff {c : Composition n} :
    evenPaddedPairs c = [] ↔ n = 0 := by simp [evenPaddedPairs_def]

/-- For positive `n`, the even-padded pair list of `c : Composition n` is nonempty. -/
theorem evenPaddedPairs_ne_nil_of_pos {c : Composition n} (hn : 0 < n) :
    evenPaddedPairs c ≠ [] := by simp [Nat.ne_of_gt hn]

/-- A composition has even length iff every pair in `evenPaddedPairs c` has nonzero second entry. -/
theorem even_length_iff_evenPaddedPairs {c : Composition n} :
    Even c.length ↔ ∀ p ∈ evenPaddedPairs c, p.2 ≠ 0 := by
  simpa using even_length_unpadPairs_iff (isValidPairList_evenPaddedPairs c)

/-- A composition has odd length iff some pair in `evenPaddedPairs c` has second entry `0`. -/
theorem odd_length_iff_evenPaddedPairs {c : Composition n} :
    Odd c.length ↔ ∃ p ∈ evenPaddedPairs c, p.2 = 0 := by
  rw [← Nat.not_even_iff_odd, even_length_iff_evenPaddedPairs]; push Not; rfl

/-- Constructs a composition of `n` from a valid pair list `ps` whose coordinate sums total `n`. -/
def ofValidPairList (ps : List (ℕ × ℕ)) (hps : IsValidPairList ps)
    (hsum : (ps.map fun p ↦ p.1 + p.2).sum = n) : Composition n where
  blocks := unpadPairs ps
  blocks_pos hx := pos_of_mem_unpadPairs hps hx
  blocks_sum := (sum_unpadPairs ps).trans hsum

@[simp, grind =] theorem blocks_ofValidPairList (ps : List (ℕ × ℕ)) (hps : IsValidPairList ps)
    (hsum : (ps.map fun p ↦ p.1 + p.2).sum = n) :
    (ofValidPairList ps hps hsum).blocks = unpadPairs ps := by rfl
@[simp, grind =] theorem evenPaddedPairs_ofValidPairList (ps : List (ℕ × ℕ))
    (hps : IsValidPairList ps) (hsum : (ps.map fun p ↦ p.1 + p.2).sum = n) :
    evenPaddedPairs (ofValidPairList ps hps hsum) = ps := by
  rw [evenPaddedPairs_def, blocks_ofValidPairList]; exact evenPairs_unpadPairs hps
@[simp, grind =] theorem ofValidPairList_evenPaddedPairs (c : Composition n)
    (hps : IsValidPairList (evenPaddedPairs c) := isValidPairList_evenPaddedPairs c)
    (hsum : ((evenPaddedPairs c).map fun p ↦ p.1 + p.2).sum = n := sum_evenPaddedPairs c) :
    ofValidPairList (evenPaddedPairs c) hps hsum = c := by ext1; simp

end EvenPaddedPairs

/-! ### Arndt and De Morgan composition classes -/

/-- A composition `c : Composition n` is an Arndt composition ($c \in A(n)$) if its blocks are
strictly decreasing within each consecutive pair: `c.blocks[2 * i + 1] < c.blocks[2 * i]` whenever
`2 * i + 1 < c.length`. -/
def IsArndt {n : ℕ} (c : Composition n) : Prop :=
  ∀ i (h : 2 * i + 1 < c.length), c.blocks[2 * i + 1] < c.blocks[2 * i]'(Nat.lt_of_succ_lt h)

theorem isArndt_def {n : ℕ} (c : Composition n) :
    IsArndt c ↔
      ∀ i (h : 2 * i + 1 < c.length),
        c.blocks[2 * i + 1] < c.blocks[2 * i]'(Nat.lt_of_succ_lt h) := by rfl

private lemma pairwise_lt_iff_evenPairs {l : List ℕ} (hl : ∀ x ∈ l, 0 < x) :
    (∀ i (h : 2 * i + 1 < l.length), l[2 * i + 1] < l[2 * i]) ↔
      ∀ p ∈ evenPairs l, p.2 < p.1 := by
  match l with
  | [] => simp
  | [a] =>
    simp only [List.length_singleton, evenPairs_singleton, List.mem_singleton, forall_eq]
    exact ⟨fun _ ↦ hl a (by simp), fun _ i hi ↦ by omega⟩
  | a :: b :: rest =>
    rw [evenPairs_cons_cons, List.forall_mem_cons,
      ← pairwise_lt_iff_evenPairs fun x hx ↦ hl x (by simp [hx])]
    refine ⟨fun h ↦ ⟨h 0 (by simp), fun i hi ↦ ?_⟩, fun ⟨hab, hrest⟩ i hi ↦ ?_⟩
    · simpa [Nat.mul_succ] using h (i + 1) (by simp; omega)
    · cases i with
      | zero => simpa using hab
      | succ j => simpa [Nat.mul_succ] using hrest j (by simp at hi; omega)

/-- Characterization of `IsArndt` via `evenPaddedPairs`: `IsArndt c` holds iff every pair
`p ∈ evenPaddedPairs c` satisfies `p.2 < p.1`. -/
theorem isArndt_iff_evenPaddedPairs {n : ℕ} {c : Composition n} :
    IsArndt c ↔ ∀ p ∈ evenPaddedPairs c, p.2 < p.1 := by
  rw [isArndt_def, evenPaddedPairs_def]
  exact pairwise_lt_iff_evenPairs fun _ hx ↦ c.blocks_pos hx

/-- Decidability of `IsArndt`. -/
instance instDecidablePredIsArndt (n : ℕ) : DecidablePred (@IsArndt n) :=
  fun c ↦ decidable_of_iff (∀ p ∈ evenPaddedPairs c, p.2 < p.1) isArndt_iff_evenPaddedPairs.symm

/-- The finite set $A(n)$ of Arndt compositions of `n`. -/
def arndtFinset (n : ℕ) : Finset (Composition n) := {c : Composition n | IsArndt c}

theorem arndtFinset_def (n : ℕ) :
    arndtFinset n = ({c : Composition n | IsArndt c} : Finset (Composition n)) := by rfl
@[simp, grind =] theorem mem_arndtFinset {n : ℕ} {c : Composition n} :
    c ∈ arndtFinset n ↔ IsArndt c := by simp [arndtFinset_def]

/-- A composition `c : Composition n` has odd parts ($c \in C_{\mathrm{odd}}(n)$) if every block of
`c` is odd. -/
def HasOddParts {n : ℕ} (c : Composition n) : Prop := ∀ x ∈ c.blocks, Odd x

theorem hasOddParts_def {n : ℕ} (c : Composition n) :
    HasOddParts c ↔ ∀ x ∈ c.blocks, Odd x := by rfl

/-- Decidability of `HasOddParts`. -/
instance instDecidablePredHasOddParts (n : ℕ) : DecidablePred (@HasOddParts n) :=
  fun c ↦ decidable_of_iff (∀ x ∈ c.blocks, Odd x) (hasOddParts_def c).symm

/-- The finite set $C_{\mathrm{odd}}(n)$ of compositions of `n` into odd parts. -/
def oddPartsFinset (n : ℕ) : Finset (Composition n) := {c : Composition n | HasOddParts c}

theorem oddPartsFinset_def (n : ℕ) :
    oddPartsFinset n = ({c : Composition n | HasOddParts c} : Finset (Composition n)) := by rfl
@[simp, grind =] theorem mem_oddPartsFinset {n : ℕ} {c : Composition n} :
    c ∈ oddPartsFinset n ↔ HasOddParts c := by simp [oddPartsFinset_def]

/-! ### Greatest signed pairwise difference $h(c)$ -/

/-- The greatest signed pairwise difference $h(c) = \max_{1 \le i \le u} (c_{2i} - c_{2i-1})$ of a
composition `c`, taken over `evenPaddedPairs c` (defaulting to `0` when `n = 0`). -/
def maxPairwiseDiff {n : ℕ} (c : Composition n) : ℤ :=
  ((evenPaddedPairs c).map fun p ↦ (p.2 : ℤ) - (p.1 : ℤ)).max?.getD 0

theorem maxPairwiseDiff_def {n : ℕ} (c : Composition n) :
    maxPairwiseDiff c = ((evenPaddedPairs c).map fun p ↦ (p.2 : ℤ) - (p.1 : ℤ)).max?.getD 0 := by
  rfl

private lemma list_max?_spec_of_ne_nil {l : List ℤ} (hl : l ≠ []) :
    l.max?.getD 0 ∈ l ∧ ∀ x ∈ l, x ≤ l.max?.getD 0 := by
  cases l with
  | nil => contradiction
  | cons a rest =>
    obtain ⟨m, hm⟩ : ∃ m, (a :: rest).max? = some m := by simp [List.max?_cons]
    simpa [hm] using List.max?_eq_some_iff.mp hm

/-- For `1 ≤ n`, some pair in `evenPaddedPairs c` attains `maxPairwiseDiff c`. -/
theorem exists_mem_evenPaddedPairs_eq_maxPairwiseDiff {n : ℕ} (hn : 1 ≤ n) (c : Composition n) :
    ∃ p ∈ evenPaddedPairs c, (p.2 : ℤ) - (p.1 : ℤ) = maxPairwiseDiff c := by
  have hne : ((evenPaddedPairs c).map fun p ↦ (p.2 : ℤ) - (p.1 : ℤ)) ≠ [] := by
    simp [evenPaddedPairs_ne_nil_of_pos hn]
  simpa [maxPairwiseDiff_def] using (list_max?_spec_of_ne_nil hne).1

/-- For `1 ≤ n`, `maxPairwiseDiff c ≤ m` holds iff `(p.2 : ℤ) - (p.1 : ℤ) ≤ m` for every
`p ∈ evenPaddedPairs c`. -/
theorem maxPairwiseDiff_le_iff {n : ℕ} (hn : 1 ≤ n) {c : Composition n} {m : ℤ} :
    maxPairwiseDiff c ≤ m ↔ ∀ p ∈ evenPaddedPairs c, (p.2 : ℤ) - (p.1 : ℤ) ≤ m := by
  have hne : ((evenPaddedPairs c).map fun p ↦ (p.2 : ℤ) - (p.1 : ℤ)) ≠ [] := by
    simp [evenPaddedPairs_ne_nil_of_pos hn]
  obtain ⟨_, hmax⟩ := list_max?_spec_of_ne_nil hne
  refine ⟨fun hle p hp ↦ le_trans ?_ hle, fun hall ↦ ?_⟩
  · rw [maxPairwiseDiff_def]; exact hmax _ (List.mem_map_of_mem hp)
  · obtain ⟨p, hp, heq⟩ := exists_mem_evenPaddedPairs_eq_maxPairwiseDiff hn c
    exact heq ▸ hall p hp

/-- For `1 ≤ n`, `maxPairwiseDiff c < m` holds iff `(p.2 : ℤ) - (p.1 : ℤ) < m` for every
`p ∈ evenPaddedPairs c`. -/
theorem maxPairwiseDiff_lt_iff {n : ℕ} (hn : 1 ≤ n) {c : Composition n} {m : ℤ} :
    maxPairwiseDiff c < m ↔ ∀ p ∈ evenPaddedPairs c, (p.2 : ℤ) - (p.1 : ℤ) < m := by
  have hiff : maxPairwiseDiff c < m ↔ maxPairwiseDiff c ≤ m - 1 := by omega
  rw [hiff, maxPairwiseDiff_le_iff hn]
  exact forall₂_congr fun p _ ↦ by omega

/-- For `1 ≤ n`, `m ≤ maxPairwiseDiff c` holds iff `m ≤ (p.2 : ℤ) - (p.1 : ℤ)` for some
`p ∈ evenPaddedPairs c`. -/
theorem le_maxPairwiseDiff_iff {n : ℕ} (hn : 1 ≤ n) {c : Composition n} {m : ℤ} :
    m ≤ maxPairwiseDiff c ↔ ∃ p ∈ evenPaddedPairs c, m ≤ (p.2 : ℤ) - (p.1 : ℤ) := by
  rw [← not_lt, maxPairwiseDiff_lt_iff hn]; push Not; rfl

/-- For `1 ≤ n`, `maxPairwiseDiff c < 0` holds iff `IsArndt c`. -/
theorem maxPairwiseDiff_lt_zero_iff {n : ℕ} (hn : 1 ≤ n) {c : Composition n} :
    maxPairwiseDiff c < 0 ↔ IsArndt c := by
  rw [maxPairwiseDiff_lt_iff hn, isArndt_iff_evenPaddedPairs]
  exact forall₂_congr fun p _ ↦ by omega

/-! ### Generalized Arndt compositions $A(n, k)$ -/

/-- Block-list predicate for generalized Arndt compositions: `IsGenArndtBlocks l k` holds when
`(l[2 * i + 1] : ℤ) + k < (l[2 * i] : ℤ)` for every `i` with `2 * i + 1 < l.length`. -/
def IsGenArndtBlocks (l : List ℕ) (k : ℤ) : Prop :=
  ∀ i (h : 2 * i + 1 < l.length), (l[2 * i + 1] : ℤ) + k < (l[2 * i] : ℤ)

theorem isGenArndtBlocks_def (l : List ℕ) (k : ℤ) :
    IsGenArndtBlocks l k ↔
      ∀ i (h : 2 * i + 1 < l.length), (l[2 * i + 1] : ℤ) + k < (l[2 * i] : ℤ) := by rfl
@[simp] theorem isGenArndtBlocks_nil (k : ℤ) : IsGenArndtBlocks [] k := by
  rw [isGenArndtBlocks_def]; intro i hi; simp at hi
@[simp] theorem isGenArndtBlocks_singleton (a : ℕ) (k : ℤ) : IsGenArndtBlocks [a] k := by
  rw [isGenArndtBlocks_def]; intro i hi; simp at hi

@[simp, grind =] theorem isGenArndtBlocks_cons_cons (a b : ℕ) (rest : List ℕ) (k : ℤ) :
    IsGenArndtBlocks (a :: b :: rest) k ↔ (b : ℤ) + k < (a : ℤ) ∧ IsGenArndtBlocks rest k := by
  simp only [isGenArndtBlocks_def]
  refine ⟨fun h ↦ ⟨by simpa using h 0 (by simp), fun i hi ↦ ?_⟩, fun ⟨hab, hrest⟩ i hi ↦ ?_⟩
  · simpa [Nat.mul_succ] using h (i + 1) (by simp; omega)
  · cases i with
    | zero => simpa using hab
    | succ j => simpa [Nat.mul_succ] using hrest j (by simp at hi; omega)

/-- Decidability of `IsGenArndtBlocks l k`. -/
instance instDecidableIsGenArndtBlocks (l : List ℕ) (k : ℤ) : Decidable (IsGenArndtBlocks l k) :=
  match l with
  | [] => isTrue (isGenArndtBlocks_nil k)
  | [a] => isTrue (isGenArndtBlocks_singleton a k)
  | a :: b :: rest =>
    have : Decidable (IsGenArndtBlocks rest k) := instDecidableIsGenArndtBlocks rest k
    decidable_of_iff _ (isGenArndtBlocks_cons_cons a b rest k).symm

/-- Appending after an even-length prefix splits `IsGenArndtBlocks` across the two factors. -/
theorem isGenArndtBlocks_append_of_even {l₁ l₂ : List ℕ} (heven : Even l₁.length) (k : ℤ) :
    IsGenArndtBlocks (l₁ ++ l₂) k ↔ IsGenArndtBlocks l₁ k ∧ IsGenArndtBlocks l₂ k := by
  match l₁ with
  | [] => simp
  | [a] => simp at heven
  | a :: b :: rest =>
    rcases heven with ⟨m, hm⟩
    have hrest : Even rest.length := ⟨m - 1, by simp at hm; omega⟩
    simp only [List.cons_append, isGenArndtBlocks_cons_cons,
      isGenArndtBlocks_append_of_even hrest k, and_assoc]

/-- A composition `c : Composition n` is a generalized Arndt composition with parameter `k : ℤ`
($c \in A(n, k)$) if `(c.blocks[2 * i + 1] : ℤ) + k < (c.blocks[2 * i] : ℤ)` for all `i` with
`2 * i + 1 < c.length`. -/
def IsGenArndt {n : ℕ} (c : Composition n) (k : ℤ) : Prop :=
  ∀ i (h : 2 * i + 1 < c.length),
    (c.blocks[2 * i + 1] : ℤ) + k < (c.blocks[2 * i]'(Nat.lt_of_succ_lt h) : ℤ)

theorem isGenArndt_def {n : ℕ} (c : Composition n) (k : ℤ) :
    IsGenArndt c k ↔
      ∀ i (h : 2 * i + 1 < c.length),
        (c.blocks[2 * i + 1] : ℤ) + k < (c.blocks[2 * i]'(Nat.lt_of_succ_lt h) : ℤ) := by rfl
theorem isGenArndt_iff_blocks {n : ℕ} {c : Composition n} {k : ℤ} :
    IsGenArndt c k ↔ IsGenArndtBlocks c.blocks k := by rfl

/-- Decidability of `IsGenArndt`. -/
instance instDecidablePredIsGenArndt (n : ℕ) (k : ℤ) :
    DecidablePred (fun c : Composition n ↦ IsGenArndt c k) :=
  fun c ↦ decidable_of_iff (IsGenArndtBlocks c.blocks k) isGenArndt_iff_blocks.symm

@[simp, grind =] theorem isGenArndt_zero_iff {n : ℕ} {c : Composition n} :
    IsGenArndt c 0 ↔ IsArndt c := by
  simp only [isGenArndt_def, isArndt_def, add_zero, Int.ofNat_lt]

private lemma isGenArndtBlocks_iff_evenPairs_of_nonpos {l : List ℕ} (hl : ∀ x ∈ l, 0 < x)
    {k : ℤ} (hk : k ≤ 0) :
    IsGenArndtBlocks l k ↔ ∀ p ∈ evenPairs l, (p.2 : ℤ) + k < (p.1 : ℤ) := by
  match l with
  | [] => simp
  | [a] =>
    have ha : 0 < a := hl a (by simp)
    simp only [isGenArndtBlocks_singleton, evenPairs_singleton, List.mem_singleton, forall_eq,
      Nat.cast_zero, zero_add, true_iff]; omega
  | a :: b :: rest =>
    rw [isGenArndtBlocks_cons_cons, evenPairs_cons_cons, List.forall_mem_cons,
      isGenArndtBlocks_iff_evenPairs_of_nonpos (fun x hx ↦ hl x (by simp [hx])) hk]

/-- For `k ≤ 0`, `IsGenArndt c k` holds iff `(p.2 : ℤ) + k < (p.1 : ℤ)` for every
`p ∈ evenPaddedPairs c`. -/
theorem isGenArndt_iff_evenPaddedPairs_of_nonpos {n : ℕ} {k : ℤ} (hk : k ≤ 0)
    {c : Composition n} :
    IsGenArndt c k ↔ ∀ p ∈ evenPaddedPairs c, (p.2 : ℤ) + k < (p.1 : ℤ) := by
  rw [isGenArndt_iff_blocks, evenPaddedPairs_def]
  exact isGenArndtBlocks_iff_evenPairs_of_nonpos (fun _ hx ↦ c.blocks_pos hx) hk

/-- For `1 ≤ n` and `k ≤ 0`, `IsGenArndt c k` holds iff `maxPairwiseDiff c < -k`. -/
theorem isGenArndt_iff_maxPairwiseDiff_lt {n : ℕ} (hn : 1 ≤ n) {k : ℤ} (hk : k ≤ 0)
    {c : Composition n} : IsGenArndt c k ↔ maxPairwiseDiff c < -k := by
  rw [isGenArndt_iff_evenPaddedPairs_of_nonpos hk, maxPairwiseDiff_lt_iff hn]
  exact forall₂_congr fun p _ ↦ by omega

/-- The finite set $A(n, k)$ of generalized Arndt compositions of `n` with parameter `k`. -/
def genArndtFinset (n : ℕ) (k : ℤ) : Finset (Composition n) := {c : Composition n | IsGenArndt c k}

theorem genArndtFinset_def (n : ℕ) (k : ℤ) :
    genArndtFinset n k = ({c : Composition n | IsGenArndt c k} : Finset (Composition n)) := by rfl
@[simp, grind =] theorem mem_genArndtFinset {n : ℕ} {k : ℤ} {c : Composition n} :
    c ∈ genArndtFinset n k ↔ IsGenArndt c k := by simp [genArndtFinset_def]
@[simp, grind =] theorem genArndtFinset_zero (n : ℕ) : genArndtFinset n 0 = arndtFinset n := by
  ext c; simp
@[simp, grind =] theorem card_genArndtFinset_zero_left (k : ℤ) : #(genArndtFinset 0 k) = 1 := by
  have heq : genArndtFinset 0 k = {ones 0} := by
    ext c
    have hc : c = ones 0 := by ext1; simp [c.blocks_eq_nil.mpr rfl]
    subst hc; simp [isGenArndt_iff_blocks]
  rw [heq, Finset.card_singleton]

/-- The finite set $A^o(n, k)$ of generalized Arndt compositions of `n` having odd length. -/
def genArndtOddFinset (n : ℕ) (k : ℤ) : Finset (Composition n) :=
  {c : Composition n | IsGenArndt c k ∧ Odd c.length}

theorem genArndtOddFinset_def (n : ℕ) (k : ℤ) :
    genArndtOddFinset n k =
      ({c : Composition n | IsGenArndt c k ∧ Odd c.length} : Finset (Composition n)) := by rfl
@[simp, grind =] theorem mem_genArndtOddFinset {n : ℕ} {k : ℤ} {c : Composition n} :
    c ∈ genArndtOddFinset n k ↔ IsGenArndt c k ∧ Odd c.length := by simp [genArndtOddFinset_def]

/-- The finite set $A^e(n, k)$ of generalized Arndt compositions of `n` having even length. -/
def genArndtEvenFinset (n : ℕ) (k : ℤ) : Finset (Composition n) :=
  {c : Composition n | IsGenArndt c k ∧ Even c.length}

theorem genArndtEvenFinset_def (n : ℕ) (k : ℤ) :
    genArndtEvenFinset n k =
      ({c : Composition n | IsGenArndt c k ∧ Even c.length} : Finset (Composition n)) := by rfl
@[simp, grind =] theorem mem_genArndtEvenFinset {n : ℕ} {k : ℤ} {c : Composition n} :
    c ∈ genArndtEvenFinset n k ↔ IsGenArndt c k ∧ Even c.length := by simp [genArndtEvenFinset_def]

/-- Partition of $A(n, k)$ into odd-length and even-length generalized Arndt compositions:
`#(genArndtFinset n k) = #(genArndtOddFinset n k) + #(genArndtEvenFinset n k)`. -/
theorem card_genArndtFinset_eq_odd_add_even (n : ℕ) (k : ℤ) :
    #(genArndtFinset n k) = #(genArndtOddFinset n k) + #(genArndtEvenFinset n k) := by
  have hunion : genArndtFinset n k = genArndtOddFinset n k ∪ genArndtEvenFinset n k := by
    ext c
    simp only [mem_genArndtFinset, Finset.mem_union, mem_genArndtOddFinset, mem_genArndtEvenFinset]
    exact (Nat.even_or_odd c.length).elim (fun he ↦ by tauto) (fun ho ↦ by tauto)
  have hdisj : Disjoint (genArndtOddFinset n k) (genArndtEvenFinset n k) := by
    rw [Finset.disjoint_left]; intro c hodd heven
    exact (Nat.not_odd_iff_even.mpr (mem_genArndtEvenFinset.mp heven).2)
      (mem_genArndtOddFinset.mp hodd).2
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- Integer-indexed count $a(n, k)$ of generalized Arndt compositions of `n` with parameter `k`,
equal to `#(genArndtFinset n.toNat k)` for `0 ≤ n` and `0` for `n < 0`. -/
def genArndtCount (n : ℤ) (k : ℤ) : ℤ := if 0 ≤ n then (#(genArndtFinset n.toNat k) : ℤ) else 0
theorem genArndtCount_def (n : ℤ) (k : ℤ) :
    genArndtCount n k = if 0 ≤ n then (#(genArndtFinset n.toNat k) : ℤ) else 0 := by rfl
@[simp, grind =] theorem genArndtCount_natCast (n : ℕ) (k : ℤ) :
    genArndtCount n k = #(genArndtFinset n k) := by simp [genArndtCount_def]
/-- For `n < 0`, the generalized Arndt composition count `genArndtCount n k` vanishes. -/
theorem genArndtCount_of_neg {n : ℤ} (hn : n < 0) (k : ℤ) : genArndtCount n k = 0 := by
  simp [genArndtCount_def, not_le.mpr hn]

/-! ### Parity-restricted composition classes $C_{\mathrm{odd}}^{2k}(n)$ and
$C_{\mathrm{even}}^{2k+1}(n)$ -/

/-- A composition `c : Composition n` belongs to $C_{\mathrm{odd}}^{2k}(n)$ if every block is
either odd or an even integer at most `2 * k`. -/
def HasOddOrBoundedEvenParts {n : ℕ} (c : Composition n) (k : ℕ) : Prop :=
  ∀ x ∈ c.blocks, Odd x ∨ (Even x ∧ x ≤ 2 * k)

theorem hasOddOrBoundedEvenParts_def {n : ℕ} (c : Composition n) (k : ℕ) :
    HasOddOrBoundedEvenParts c k ↔ ∀ x ∈ c.blocks, Odd x ∨ (Even x ∧ x ≤ 2 * k) := by rfl

/-- Decidability of `HasOddOrBoundedEvenParts`. -/
instance instDecidablePredHasOddOrBoundedEvenParts (n k : ℕ) :
    DecidablePred (fun c : Composition n ↦ HasOddOrBoundedEvenParts c k) :=
  fun c ↦ decidable_of_iff (∀ x ∈ c.blocks, Odd x ∨ (Even x ∧ x ≤ 2 * k))
    (hasOddOrBoundedEvenParts_def c k).symm

@[simp, grind =] theorem hasOddOrBoundedEvenParts_zero_iff {n : ℕ} {c : Composition n} :
    HasOddOrBoundedEvenParts c 0 ↔ HasOddParts c := by
  simp only [hasOddOrBoundedEvenParts_def, hasOddParts_def, mul_zero, nonpos_iff_eq_zero]
  exact forall₂_congr fun x hx ↦ by simp [Nat.ne_of_gt (c.blocks_pos hx)]

/-- The finite set $C_{\mathrm{odd}}^{2k}(n)$ of compositions of `n` whose parts are odd or even
and at most `2 * k`. -/
def oddBoundedEvenFinset (n k : ℕ) : Finset (Composition n) :=
  {c : Composition n | HasOddOrBoundedEvenParts c k}

theorem oddBoundedEvenFinset_def (n k : ℕ) :
    oddBoundedEvenFinset n k =
      ({c : Composition n | HasOddOrBoundedEvenParts c k} : Finset (Composition n)) := by rfl
@[simp, grind =] theorem mem_oddBoundedEvenFinset {n k : ℕ} {c : Composition n} :
    c ∈ oddBoundedEvenFinset n k ↔ HasOddOrBoundedEvenParts c k := by
  simp [oddBoundedEvenFinset_def]
@[simp, grind =] theorem oddBoundedEvenFinset_zero (n : ℕ) :
    oddBoundedEvenFinset n 0 = oddPartsFinset n := by ext c; simp

/-- Integer-indexed count $c_{\mathrm{odd}}^{2k}(n)$, equal to `#(oddBoundedEvenFinset n.toNat k)`
for `0 ≤ n` and `0` for `n < 0`. -/
def oddBoundedEvenCount (n : ℤ) (k : ℕ) : ℤ :=
  if 0 ≤ n then (#(oddBoundedEvenFinset n.toNat k) : ℤ) else 0

theorem oddBoundedEvenCount_def (n : ℤ) (k : ℕ) :
    oddBoundedEvenCount n k =
      if 0 ≤ n then (#(oddBoundedEvenFinset n.toNat k) : ℤ) else 0 := by rfl
@[simp, grind =] theorem oddBoundedEvenCount_natCast (n k : ℕ) :
    oddBoundedEvenCount n k = #(oddBoundedEvenFinset n k) := by simp [oddBoundedEvenCount_def]
/-- For `n < 0`, `oddBoundedEvenCount n k` vanishes. -/
theorem oddBoundedEvenCount_of_neg {n : ℤ} (hn : n < 0) (k : ℕ) :
    oddBoundedEvenCount n k = 0 := by simp [oddBoundedEvenCount_def, not_le.mpr hn]

/-- When `n ≤ 2 * k`, every composition of `n` lies in $C_{\mathrm{odd}}^{2k}(n)$. -/
theorem oddBoundedEvenFinset_eq_univ_of_le {n k : ℕ} (h : n ≤ 2 * k) :
    oddBoundedEvenFinset n k = Finset.univ := by
  ext c
  simp only [mem_oddBoundedEvenFinset, Finset.mem_univ, iff_true, hasOddOrBoundedEvenParts_def]
  exact fun x hx ↦
    (Nat.even_or_odd x).elim (fun he ↦ Or.inr ⟨he, le_trans (c.blocks_le hx) h⟩) Or.inl

/-- A composition `c : Composition n` belongs to $C_{\mathrm{even}}^{2k+1}(n)$ if every block is
either even or an odd integer at most `2 * k + 1`. -/
def HasEvenOrBoundedOddParts {n : ℕ} (c : Composition n) (k : ℕ) : Prop :=
  ∀ x ∈ c.blocks, Even x ∨ (Odd x ∧ x ≤ 2 * k + 1)

theorem hasEvenOrBoundedOddParts_def {n : ℕ} (c : Composition n) (k : ℕ) :
    HasEvenOrBoundedOddParts c k ↔ ∀ x ∈ c.blocks, Even x ∨ (Odd x ∧ x ≤ 2 * k + 1) := by rfl

/-- Decidability of `HasEvenOrBoundedOddParts`. -/
instance instDecidablePredHasEvenOrBoundedOddParts (n k : ℕ) :
    DecidablePred (fun c : Composition n ↦ HasEvenOrBoundedOddParts c k) :=
  fun c ↦ decidable_of_iff (∀ x ∈ c.blocks, Even x ∨ (Odd x ∧ x ≤ 2 * k + 1))
    (hasEvenOrBoundedOddParts_def c k).symm

/-- The finite set $C_{\mathrm{even}}^{2k+1}(n)$ of compositions of `n` whose parts are even or odd
and at most `2 * k + 1`. -/
def evenBoundedOddFinset (n k : ℕ) : Finset (Composition n) :=
  {c : Composition n | HasEvenOrBoundedOddParts c k}

theorem evenBoundedOddFinset_def (n k : ℕ) :
    evenBoundedOddFinset n k =
      ({c : Composition n | HasEvenOrBoundedOddParts c k} : Finset (Composition n)) := by rfl
@[simp, grind =] theorem mem_evenBoundedOddFinset {n k : ℕ} {c : Composition n} :
    c ∈ evenBoundedOddFinset n k ↔ HasEvenOrBoundedOddParts c k := by
  simp [evenBoundedOddFinset_def]

/-- Integer-indexed count $c_{\mathrm{even}}^{2k+1}(n)$, equal to
`#(evenBoundedOddFinset n.toNat k)` for `0 ≤ n` and `0` for `n < 0`. -/
def evenBoundedOddCount (n : ℤ) (k : ℕ) : ℤ :=
  if 0 ≤ n then (#(evenBoundedOddFinset n.toNat k) : ℤ) else 0

theorem evenBoundedOddCount_def (n : ℤ) (k : ℕ) :
    evenBoundedOddCount n k =
      if 0 ≤ n then (#(evenBoundedOddFinset n.toNat k) : ℤ) else 0 := by rfl
@[simp, grind =] theorem evenBoundedOddCount_natCast (n k : ℕ) :
    evenBoundedOddCount n k = #(evenBoundedOddFinset n k) := by simp [evenBoundedOddCount_def]
/-- For `n < 0`, `evenBoundedOddCount n k` vanishes. -/
theorem evenBoundedOddCount_of_neg {n : ℤ} (hn : n < 0) (k : ℕ) :
    evenBoundedOddCount n k = 0 := by simp [evenBoundedOddCount_def, not_le.mpr hn]

/-- When `n ≤ 2 * k + 1`, every composition of `n` lies in $C_{\mathrm{even}}^{2k+1}(n)$. -/
theorem evenBoundedOddFinset_eq_univ_of_le {n k : ℕ} (h : n ≤ 2 * k + 1) :
    evenBoundedOddFinset n k = Finset.univ := by
  ext c
  simp only [mem_evenBoundedOddFinset, Finset.mem_univ, iff_true, hasEvenOrBoundedOddParts_def]
  exact fun x hx ↦
    (Nat.even_or_odd x).elim Or.inl (fun ho ↦ Or.inr ⟨ho, le_trans (c.blocks_le hx) h⟩)

end Papers.arxiv_2307_12434
