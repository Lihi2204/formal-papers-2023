module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yining Hu, "Algebraic automatic continued
   fractions in characteristic $2$ II", arXiv:2301.09958 (v1), https://arxiv.org/abs/2301.09958.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.AutomaticSequence.PeriodDoubling
public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Periodic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FinCases

/-!
# Automatic Word Families $\mathcal{P}$ and $\mathcal{G}$ and Iterated Prefix Sums

This module formalizes under standard Lean axioms the combinatorial word families $\mathcal{P}$
and $\mathcal{G}$, the binary prefix-sum operator $\sigma$ and its difference inverse $\sigma^{-1}$,
their specializations to the period-doubling sequence $\mathbf{p}$ and the Thue–Morse sequence
$\mathbf{t}$, and the closure of iterated binary prefix sums of $\mathcal{P}$ inside $\mathcal{G}$
from Yining Hu, *Algebraic automatic continued fractions in characteristic $2$ II*
(`arXiv:2301.09958v1`).

## Main declarations

- `Papers.«arxiv-2301.09958».wordP`, `Papers.«arxiv-2301.09958».seqP`,
  `Papers.«arxiv-2301.09958».familyP`: finite word iterates $W_{n+1} = W_n, \varepsilon_n, W_n$,
  their infinite limit sequence $\mathcal{P}(W_0, \varepsilon)$, prefix-evaluation and
  functoriality laws, and the periodic family $\mathcal{P}$.
- `Papers.«arxiv-2301.09958».wordGPair`, `Papers.«arxiv-2301.09958».wordGU`,
  `Papers.«arxiv-2301.09958».wordGV`, `Papers.«arxiv-2301.09958».wordGPairList`,
  `Papers.«arxiv-2301.09958».seqG`, `Papers.«arxiv-2301.09958».familyG`: coupled binary-controlled
  word iterates $(u_n, v_n)$, finite control-word action, infinite limit sequence
  $\mathcal{G}(u_0, v_0, \Upsilon)$, and the family $\mathcal{G}$.
- `Papers.«arxiv-2301.09958».seqG_eq_all_false_or_exists_shift_true`: reduction of any sequence in
  $\mathcal{G}$ with $k$-periodic control $\Upsilon$ having an even number of $1$'s per period to
  either the purely periodic $\Upsilon = 0^\infty$ case or a shifted presentation beginning with
  $\Upsilon'_0 = 1$ whose period block $s = \Upsilon'_1 \cdots \Upsilon'_k$ ends with $1$ and has
  even Hamming weight.
- `Papers.«arxiv-2301.09958».sigmaSeq`, `Papers.«arxiv-2301.09958».diffSeq`,
  `Papers.«arxiv-2301.09958».sigmaWord`, `Papers.«arxiv-2301.09958».negWord`: modulo-$2$ prefix-sum
  operator $\sigma$, forward-difference inverse $\sigma^{-1}$, finite-word prefix sums, and bitwise
  negation over `ZMod 2`.
- `Papers.«arxiv-2301.09958».huPeriodDoubling`,
  `Papers.«arxiv-2301.09958».huPeriodDoubling_two_mul_and_add_one`,
  `Papers.«arxiv-2301.09958».huThueMorse`: the paper's binary period-doubling sequence $\mathbf{p}$
  in $\mathcal{P}$ (characterized as the fixed point of $1 \mapsto 10$, $0 \mapsto 11$) and
  Thue–Morse sequence $\mathbf{t}$ in $\mathcal{G}$, bridged to `TauCeti.periodDoubling` and
  `TauCeti.thueMorse` and satisfying $\sigma(\mathbf{p}) = \mathbf{t}$,
  $\sigma^{-1}(\mathbf{t}) = \mathbf{p}$, and $\sigma^{-1}(\mathbf{p})_n =
  \mathbf{p}_{\lfloor n / 2 \rfloor}$.
- `Papers.«arxiv-2301.09958».sigmaSeq_seqP`, `Papers.«arxiv-2301.09958».sigmaSeq_seqG`,
  `Papers.«arxiv-2301.09958».prop_sumg_literal_counterexample`,
  `Papers.«arxiv-2301.09958».exists_seqG_eq_iterate_sigmaSeq_seqP`: prefix-sum transition from
  $\mathcal{P}$ into $\mathcal{G}$, prefix-sum stability of $\mathcal{G}$, standing-assumption
  counterexample to the unshifted initial-word typo in Proposition 3.7, and membership of all
  iterated prefix sums $\sigma^k(\mathbf{u})$ ($k \ge 1$, $\mathbf{u} \in \mathcal{P}$) in the
  even-weight periodic subfamily of $\mathcal{G}$.

## Source correspondence

In `article3.tex` (`arXiv:2301.09958v1`):

- Section 1 (`article3.tex` lines 132–190, 275–299): definitions of $\sigma$, $\mathbf{p}$
  (including the fixed-point characterization under $1 \mapsto 10$, $0 \mapsto 11$ at line 136),
  $\mathbf{t}$, $\mathcal{P}$, $\mathcal{G}$, Remarks 1.1–1.2, and the combinatorial core of
  Corollary 1.3 (`\label{thm:coro}`).
- Section 3.1–3.2 (`article3.tex` lines 505–509, 627–632, 801–805, 943): Example 1 (Thue–Morse in
  $\mathcal{G}$) and reduction of periodic even-weight $\Upsilon$ to $\Upsilon_0 = 1$ with period
  word $s = \Upsilon_1 \cdots \Upsilon_k$ ending in $1$.
- Section 3.3 (`\label{ssec:pattern}`, `article3.tex` lines 1026–1095): Proposition 3.6
  (`\label{prop:sump}`), Proposition 3.7 (`\label{prop:sumg}`), and iterated prefix sums of
  sequences in $\mathcal{P}$.
-/

public section

namespace Papers.arxiv_2301_09958

private theorem getElem_of_isPrefix {A : Type*} {u v : List A} (h : u <+: v) {m : ℕ}
    (hm : m < u.length) : v[m]'(hm.trans_le h.length_le) = u[m] := by
  rcases h with ⟨t, rfl⟩; exact List.getElem_append_left hm

private theorem zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

/-! ### The word family $\mathcal{P}$ -/

/-- Finite word iterates $W_n$ defining the family $\mathcal{P}$, starting from $W_0$ and
concatenating $W_{n+1} = W_n ++ [\varepsilon_n] ++ W_n$. -/
def wordP {A : Type*} (W₀ : List A) (ε : ℕ → A) : ℕ → List A
  | 0 => W₀
  | n + 1 => wordP W₀ ε n ++ [ε n] ++ wordP W₀ ε n

/-- Structural recursion equation for `wordP`. -/
theorem wordP_def {A : Type*} (W₀ : List A) (ε : ℕ → A) (n : ℕ) :
    wordP W₀ ε n = match n with | 0 => W₀ | k + 1 => wordP W₀ ε k ++ [ε k] ++ wordP W₀ ε k := by
  cases n <;> rfl

/-- At step `0`, `wordP` equals the initial word `W₀`. -/
@[simp, grind =]
theorem wordP_zero {A : Type*} (W₀ : List A) (ε : ℕ → A) : wordP W₀ ε 0 = W₀ := by rfl

/-- Step recurrence `wordP W₀ ε (n + 1) = wordP W₀ ε n ++ [ε n] ++ wordP W₀ ε n`. -/
@[simp, grind =]
theorem wordP_succ {A : Type*} (W₀ : List A) (ε : ℕ → A) (n : ℕ) :
    wordP W₀ ε (n + 1) = wordP W₀ ε n ++ [ε n] ++ wordP W₀ ε n := by rfl

/-- Exact length formula `(wordP W₀ ε n).length = 2 ^ n * (W₀.length + 1) - 1`. -/
@[simp, grind =]
theorem length_wordP {A : Type*} (W₀ : List A) (ε : ℕ → A) (n : ℕ) :
    (wordP W₀ ε n).length = 2 ^ n * (W₀.length + 1) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : 1 ≤ 2 ^ n * (W₀.length + 1) := Nat.mul_pos (Nat.two_pow_pos n) (Nat.succ_pos _)
    simp only [wordP_succ, List.length_append, List.length_singleton, ih, pow_succ', two_mul,
      add_mul]
    omega

/-- Explicit length lower bound `m < (wordP W₀ ε (m + 1)).length` for all `m : ℕ`. -/
theorem lt_length_wordP_succ {A : Type*} (W₀ : List A) (ε : ℕ → A) (m : ℕ) :
    m < (wordP W₀ ε (m + 1)).length := by
  rw [length_wordP]
  have hpow : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
  have hmul : 2 ^ (m + 1) ≤ 2 ^ (m + 1) * (W₀.length + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  omega

/-- Every index `m : ℕ` is strictly bounded by the length of some `wordP` iterate. -/
theorem lt_length_wordP {A : Type*} (W₀ : List A) (ε : ℕ → A) (m : ℕ) :
    ∃ n, m < (wordP W₀ ε n).length :=
  ⟨m + 1, lt_length_wordP_succ W₀ ε m⟩

/-- Each `wordP` iterate is a prefix of the next iterate. -/
theorem wordP_isPrefix {A : Type*} (W₀ : List A) (ε : ℕ → A) (n : ℕ) :
    wordP W₀ ε n <+: wordP W₀ ε (n + 1) := by
  rw [wordP_succ, List.append_assoc]; exact List.prefix_append _ _

/-- Monotonicity of `wordP` with respect to the prefix order `<+:`. -/
theorem wordP_isPrefix_of_le {A : Type*} (W₀ : List A) (ε : ℕ → A) {m n : ℕ} (h : m ≤ n) :
    wordP W₀ ε m <+: wordP W₀ ε n := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (wordP_isPrefix W₀ ε _)

/-- Shifting the starting word to `wordP W₀ ε m` and shifting `ε` by `m` advances `wordP` by `m`. -/
theorem wordP_shift {A : Type*} (W₀ : List A) (ε : ℕ → A) (m n : ℕ) :
    wordP (wordP W₀ ε m) (fun k ↦ ε (m + k)) n = wordP W₀ ε (m + n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [wordP_succ, Nat.add_succ, wordP_succ, ih]

/-- Mapping an alphabet function `f` commutes with `wordP`. -/
@[simp, grind =]
theorem map_wordP {A B : Type*} (f : A → B) (W₀ : List A) (ε : ℕ → A) (n : ℕ) :
    (wordP W₀ ε n).map f = wordP (W₀.map f) (f ∘ ε) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

/-- The infinite sequence $\mathcal{P}(W_0, \varepsilon) = \lim_n W_n$ generated by `W₀` and `ε`. -/
def seqP {A : Type*} (W₀ : List A) (ε : ℕ → A) (m : ℕ) : A :=
  (wordP W₀ ε (m + 1))[m]'(lt_length_wordP_succ W₀ ε m)

/-- Explicit definition of `seqP` via the `(m + 1)`-st word iterate. -/
theorem seqP_def {A : Type*} (W₀ : List A) (ε : ℕ → A) (m : ℕ) :
    seqP W₀ ε m = (wordP W₀ ε (m + 1))[m]'(lt_length_wordP_succ W₀ ε m) := by rfl

/-- Whenever `m < (wordP W₀ ε n).length`, `seqP W₀ ε m` agrees with `(wordP W₀ ε n)[m]`. -/
theorem seqP_eq_getElem_wordP {A : Type*} (W₀ : List A) (ε : ℕ → A) {m n : ℕ}
    (hm : m < (wordP W₀ ε n).length) : seqP W₀ ε m = (wordP W₀ ε n)[m] := by
  rw [seqP_def]
  rcases le_total n (m + 1) with hle | hle
  · exact getElem_of_isPrefix (wordP_isPrefix_of_le W₀ ε hle) hm
  · exact (getElem_of_isPrefix (wordP_isPrefix_of_le W₀ ε hle)
      (lt_length_wordP_succ W₀ ε m)).symm

/-- Prefix of `seqP W₀ ε` of length `(wordP W₀ ε n).length` recovers `wordP W₀ ε n`. -/
theorem map_range_seqP {A : Type*} (W₀ : List A) (ε : ℕ → A) (n : ℕ) :
    (List.range (wordP W₀ ε n).length).map (seqP W₀ ε) = wordP W₀ ε n := by
  refine List.ext_getElem (by simp) fun i _ hi₂ ↦ ?_
  simp [seqP_eq_getElem_wordP W₀ ε hi₂]

/-- Absorbing the first `m` steps into `W₀` leaves the limit sequence `seqP` unchanged. -/
theorem seqP_shift {A : Type*} (W₀ : List A) (ε : ℕ → A) (m : ℕ) :
    seqP (wordP W₀ ε m) (fun k ↦ ε (m + k)) = seqP W₀ ε := by
  funext i
  have hi : i < (wordP W₀ ε (m + (i + 1))).length := by
    simpa [Nat.add_assoc] using
      (Nat.lt_of_le_of_lt (Nat.le_add_left i m) (lt_length_wordP_succ W₀ ε (m + i)))
  rw [seqP_def, seqP_eq_getElem_wordP W₀ ε hi]
  simp only [wordP_shift]

/-- Functoriality of `seqP` under alphabet maps `f : A → B`. -/
theorem comp_seqP {A B : Type*} (f : A → B) (W₀ : List A) (ε : ℕ → A) :
    f ∘ seqP W₀ ε = seqP (W₀.map f) (f ∘ ε) := by
  funext m
  rw [Function.comp_apply, seqP_def, seqP_def]
  have h := congrArg (fun l : List B ↦ l[m]?) (map_wordP f W₀ ε (m + 1))
  rw [List.getElem?_map, List.getElem?_eq_getElem (lt_length_wordP_succ _ _ m),
    List.getElem?_eq_getElem (lt_length_wordP_succ _ _ m)] at h
  exact Option.some.inj (by simpa using h)

/-- The family $\mathcal{P}$ of sequences $\mathcal{P}(W_0, \varepsilon)$ with `ε` periodic of some
positive period `n`. -/
def familyP (A : Type*) : Set (ℕ → A) :=
  {u | ∃ (W₀ : List A) (ε : ℕ → A) (n : ℕ), 0 < n ∧ Function.Periodic ε n ∧ u = seqP W₀ ε}

/-- Set-builder formula for `familyP`. -/
theorem familyP_def (A : Type*) :
    familyP A =
      {u | ∃ (W₀ : List A) (ε : ℕ → A) (n : ℕ), 0 < n ∧ Function.Periodic ε n ∧ u = seqP W₀ ε} := by
  rfl

/-- Membership characterization for `familyP`. -/
@[simp, grind =]
theorem mem_familyP {A : Type*} {u : ℕ → A} :
    u ∈ familyP A ↔
      ∃ (W₀ : List A) (ε : ℕ → A) (n : ℕ), 0 < n ∧ Function.Periodic ε n ∧ u = seqP W₀ ε :=
  Iff.rfl

/-! ### The word family $\mathcal{G}$ and shift-to-initial-`true` reduction -/

private def wordGPairStep {A : Type*} (p : List A × List A) (b : Bool) : List A × List A :=
  if b then (p.1 ++ p.2, p.2 ++ p.1) else (p.1 ++ p.1, p.2 ++ p.2)

/-- Coupled word iterates `(u_n, v_n)` defining the family $\mathcal{G}$ under binary control
`Υ : ℕ → Bool`. -/
def wordGPair {A : Type*} (u₀ v₀ : List A) (Υ : ℕ → Bool) : ℕ → List A × List A
  | 0 => (u₀, v₀)
  | n + 1 => wordGPairStep (wordGPair u₀ v₀ Υ n) (Υ n)

/-- First component $u_n$ of `wordGPair u₀ v₀ Υ n`. -/
def wordGU {A : Type*} (u₀ v₀ : List A) (Υ : ℕ → Bool) (n : ℕ) : List A :=
  (wordGPair u₀ v₀ Υ n).1

/-- Second component $v_n$ of `wordGPair u₀ v₀ Υ n`. -/
def wordGV {A : Type*} (u₀ v₀ : List A) (Υ : ℕ → Bool) (n : ℕ) : List A :=
  (wordGPair u₀ v₀ Υ n).2

/-- Projection definition of `wordGU`. -/
theorem wordGU_def {A : Type*} (u₀ v₀ : List A) (Υ : ℕ → Bool) (n : ℕ) :
    wordGU u₀ v₀ Υ n = (wordGPair u₀ v₀ Υ n).1 := by rfl

/-- Projection definition of `wordGV`. -/
theorem wordGV_def {A : Type*} (u₀ v₀ : List A) (Υ : ℕ → Bool) (n : ℕ) :
    wordGV u₀ v₀ Υ n = (wordGPair u₀ v₀ Υ n).2 := by rfl

/-- Projection decomposition of `wordGPair` into `(wordGU, wordGV)`. -/
theorem wordGPair_def {A : Type*} (u₀ v₀ : List A) (Υ : ℕ → Bool) (n : ℕ) :
    wordGPair u₀ v₀ Υ n = (wordGU u₀ v₀ Υ n, wordGV u₀ v₀ Υ n) := by rfl

/-- At step `0`, `wordGPair` equals `(u₀, v₀)`. -/
@[simp, grind =]
theorem wordGPair_zero {A : Type*} (u₀ v₀ : List A) (Υ : ℕ → Bool) :
    wordGPair u₀ v₀ Υ 0 = (u₀, v₀) := by rfl

private theorem wordGPair_succ {A : Type*} (u₀ v₀ : List A) (Υ : ℕ → Bool) (n : ℕ) :
    wordGPair u₀ v₀ Υ (n + 1) = wordGPairStep (wordGPair u₀ v₀ Υ n) (Υ n) := by rfl

/-- At step `0`, `wordGU` equals `u₀`. -/
@[simp, grind =]
theorem wordGU_zero {A : Type*} (u₀ v₀ : List A) (Υ : ℕ → Bool) : wordGU u₀ v₀ Υ 0 = u₀ := by rfl

/-- At step `0`, `wordGV` equals `v₀`. -/
@[simp, grind =]
theorem wordGV_zero {A : Type*} (u₀ v₀ : List A) (Υ : ℕ → Bool) : wordGV u₀ v₀ Υ 0 = v₀ := by rfl

/-- Step recurrence for `wordGU`. -/
@[simp, grind =]
theorem wordGU_succ {A : Type*} (u₀ v₀ : List A) (Υ : ℕ → Bool) (n : ℕ) :
    wordGU u₀ v₀ Υ (n + 1) =
      if Υ n then wordGU u₀ v₀ Υ n ++ wordGV u₀ v₀ Υ n
      else wordGU u₀ v₀ Υ n ++ wordGU u₀ v₀ Υ n := by
  simp only [wordGU, wordGV, wordGPair, wordGPairStep]; cases Υ n <;> rfl

/-- Step recurrence for `wordGV`. -/
@[simp, grind =]
theorem wordGV_succ {A : Type*} (u₀ v₀ : List A) (Υ : ℕ → Bool) (n : ℕ) :
    wordGV u₀ v₀ Υ (n + 1) =
      if Υ n then wordGV u₀ v₀ Υ n ++ wordGU u₀ v₀ Υ n
      else wordGV u₀ v₀ Υ n ++ wordGV u₀ v₀ Υ n := by
  simp only [wordGU, wordGV, wordGPair, wordGPairStep]; cases Υ n <;> rfl

private theorem wordGPair_swap {A : Type*} (u₀ v₀ : List A) (Υ : ℕ → Bool) (n : ℕ) :
    wordGPair v₀ u₀ Υ n = (wordGPair u₀ v₀ Υ n).swap := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wordGPair_succ, wordGPair_succ, ih]; cases Υ n <;> rfl

private theorem wordGU_swap {A : Type*} (u₀ v₀ : List A) (Υ : ℕ → Bool) (n : ℕ) :
    wordGU v₀ u₀ Υ n = wordGV u₀ v₀ Υ n :=
  congrArg Prod.fst (wordGPair_swap u₀ v₀ Υ n)

/-- Each `wordGU` iterate is a prefix of the next iterate. -/
theorem wordGU_isPrefix {A : Type*} (u₀ v₀ : List A) (Υ : ℕ → Bool) (n : ℕ) :
    wordGU u₀ v₀ Υ n <+: wordGU u₀ v₀ Υ (n + 1) := by
  rw [wordGU_succ]; split_ifs <;> exact List.prefix_append _ _

/-- Each `wordGV` iterate is a prefix of the next iterate. -/
theorem wordGV_isPrefix {A : Type*} (u₀ v₀ : List A) (Υ : ℕ → Bool) (n : ℕ) :
    wordGV u₀ v₀ Υ n <+: wordGV u₀ v₀ Υ (n + 1) := by
  rw [← wordGU_swap, ← wordGU_swap]; exact wordGU_isPrefix v₀ u₀ Υ n

/-- Prefix monotonicity of `wordGU`. -/
theorem wordGU_isPrefix_of_le {A : Type*} (u₀ v₀ : List A) (Υ : ℕ → Bool) {m n : ℕ}
    (h : m ≤ n) : wordGU u₀ v₀ Υ m <+: wordGU u₀ v₀ Υ n := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (wordGU_isPrefix u₀ v₀ Υ _)

/-- Prefix monotonicity of `wordGV`. -/
theorem wordGV_isPrefix_of_le {A : Type*} (u₀ v₀ : List A) (Υ : ℕ → Bool) {m n : ℕ}
    (h : m ≤ n) : wordGV u₀ v₀ Υ m <+: wordGV u₀ v₀ Υ n := by
  rw [← wordGU_swap, ← wordGU_swap]; exact wordGU_isPrefix_of_le v₀ u₀ Υ h

private theorem two_pow_le_length_wordGPair {A : Type*} {u₀ v₀ : List A} (Υ : ℕ → Bool)
    (hu₀ : u₀ ≠ []) (hv₀ : v₀ ≠ []) (n : ℕ) :
    2 ^ n ≤ (wordGU u₀ v₀ Υ n).length ∧ 2 ^ n ≤ (wordGV u₀ v₀ Υ n).length := by
  induction n with
  | zero => exact ⟨List.length_pos_iff.mpr hu₀, List.length_pos_iff.mpr hv₀⟩
  | succ n ih =>
    rcases ih with ⟨h1, h2⟩
    rw [wordGU_succ, wordGV_succ, pow_succ', two_mul]
    split_ifs <;> simp only [List.length_append] <;> omega

/-- Exponential length lower bound `2 ^ n ≤ (wordGU u₀ v₀ Υ n).length` when `u₀, v₀` are
non-empty. -/
theorem two_pow_le_length_wordGU {A : Type*} {u₀ v₀ : List A} (Υ : ℕ → Bool) (hu₀ : u₀ ≠ [])
    (hv₀ : v₀ ≠ []) (n : ℕ) : 2 ^ n ≤ (wordGU u₀ v₀ Υ n).length :=
  (two_pow_le_length_wordGPair Υ hu₀ hv₀ n).1

/-- Exponential length lower bound `2 ^ n ≤ (wordGV u₀ v₀ Υ n).length` when `u₀, v₀` are
non-empty. -/
theorem two_pow_le_length_wordGV {A : Type*} {u₀ v₀ : List A} (Υ : ℕ → Bool) (hu₀ : u₀ ≠ [])
    (hv₀ : v₀ ≠ []) (n : ℕ) : 2 ^ n ≤ (wordGV u₀ v₀ Υ n).length :=
  (two_pow_le_length_wordGPair Υ hu₀ hv₀ n).2

/-- Non-emptiness of `wordGU u₀ v₀ Υ n` when `u₀ ≠ []` and `v₀ ≠ []`. -/
theorem wordGU_ne_nil {A : Type*} {u₀ v₀ : List A} (Υ : ℕ → Bool) (hu₀ : u₀ ≠ [])
    (hv₀ : v₀ ≠ []) (n : ℕ) : wordGU u₀ v₀ Υ n ≠ [] :=
  List.length_pos_iff.mp ((Nat.two_pow_pos n).trans_le (two_pow_le_length_wordGU Υ hu₀ hv₀ n))

/-- Non-emptiness of `wordGV u₀ v₀ Υ n` when `u₀ ≠ []` and `v₀ ≠ []`. -/
theorem wordGV_ne_nil {A : Type*} {u₀ v₀ : List A} (Υ : ℕ → Bool) (hu₀ : u₀ ≠ [])
    (hv₀ : v₀ ≠ []) (n : ℕ) : wordGV u₀ v₀ Υ n ≠ [] :=
  List.length_pos_iff.mp ((Nat.two_pow_pos n).trans_le (two_pow_le_length_wordGV Υ hu₀ hv₀ n))

/-- Explicit strict index bound `m < (wordGU u₀ v₀ Υ (m + 1)).length` for non-empty `u₀, v₀`. -/
theorem lt_length_wordGU_succ {A : Type*} {u₀ v₀ : List A} (Υ : ℕ → Bool) (hu₀ : u₀ ≠ [])
    (hv₀ : v₀ ≠ []) (m : ℕ) : m < (wordGU u₀ v₀ Υ (m + 1)).length :=
  (Nat.lt_succ_self m).trans
    (Nat.lt_two_pow_self.trans_le (two_pow_le_length_wordGU Υ hu₀ hv₀ (m + 1)))

private theorem wordGPair_shift {A : Type*} (u₀ v₀ : List A) (Υ : ℕ → Bool) (m n : ℕ) :
    wordGPair (wordGU u₀ v₀ Υ m) (wordGV u₀ v₀ Υ m) (fun k ↦ Υ (m + k)) n =
      wordGPair u₀ v₀ Υ (m + n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wordGPair_succ, Nat.add_succ, wordGPair_succ, ih]

/-- Shift law for `wordGU`. -/
theorem wordGU_shift {A : Type*} (u₀ v₀ : List A) (Υ : ℕ → Bool) (m n : ℕ) :
    wordGU (wordGU u₀ v₀ Υ m) (wordGV u₀ v₀ Υ m) (fun k ↦ Υ (m + k)) n =
      wordGU u₀ v₀ Υ (m + n) :=
  congrArg Prod.fst (wordGPair_shift u₀ v₀ Υ m n)

/-- Shift law for `wordGV`. -/
theorem wordGV_shift {A : Type*} (u₀ v₀ : List A) (Υ : ℕ → Bool) (m n : ℕ) :
    wordGV (wordGU u₀ v₀ Υ m) (wordGV u₀ v₀ Υ m) (fun k ↦ Υ (m + k)) n =
      wordGV u₀ v₀ Υ (m + n) :=
  congrArg Prod.snd (wordGPair_shift u₀ v₀ Υ m n)

private theorem map_wordGPair {A B : Type*} (f : A → B) (u₀ v₀ : List A) (Υ : ℕ → Bool) (n : ℕ) :
    (wordGU u₀ v₀ Υ n).map f = wordGU (u₀.map f) (v₀.map f) Υ n ∧
      (wordGV u₀ v₀ Υ n).map f = wordGV (u₀.map f) (v₀.map f) Υ n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rcases ih with ⟨h1, h2⟩
    rw [wordGU_succ, wordGV_succ, wordGU_succ, wordGV_succ]; cases Υ n <;> simp [h1, h2]

/-- Mapping an alphabet function `f` commutes with `wordGU`. -/
@[simp, grind =]
theorem map_wordGU {A B : Type*} (f : A → B) (u₀ v₀ : List A) (Υ : ℕ → Bool) (n : ℕ) :
    (wordGU u₀ v₀ Υ n).map f = wordGU (u₀.map f) (v₀.map f) Υ n :=
  (map_wordGPair f u₀ v₀ Υ n).1

/-- Mapping an alphabet function `f` commutes with `wordGV`. -/
@[simp, grind =]
theorem map_wordGV {A B : Type*} (f : A → B) (u₀ v₀ : List A) (Υ : ℕ → Bool) (n : ℕ) :
    (wordGV u₀ v₀ Υ n).map f = wordGV (u₀.map f) (v₀.map f) Υ n :=
  (map_wordGPair f u₀ v₀ Υ n).2

/-- Iterated action of a finite control word `w : List Bool` on `(u₀, v₀)`. -/
def wordGPairList {A : Type*} (u₀ v₀ : List A) (w : List Bool) : List A × List A :=
  w.foldl wordGPairStep (u₀, v₀)

/-- Explicit `List.foldl` formula for `wordGPairList`. -/
theorem wordGPairList_def {A : Type*} (u₀ v₀ : List A) (w : List Bool) :
    wordGPairList u₀ v₀ w =
      w.foldl (fun p b ↦ if b then (p.1 ++ p.2, p.2 ++ p.1) else (p.1 ++ p.1, p.2 ++ p.2))
        (u₀, v₀) := by rfl

/-- Empty control word acts trivially on `(u₀, v₀)`. -/
@[simp, grind =]
theorem wordGPairList_nil {A : Type*} (u₀ v₀ : List A) : wordGPairList u₀ v₀ [] = (u₀, v₀) := by
  rfl

/-- Cons step equation for `wordGPairList` on an arbitrary head bit `b : Bool`. -/
theorem wordGPairList_cons {A : Type*} (u₀ v₀ : List A) (b : Bool) (w : List Bool) :
    wordGPairList u₀ v₀ (b :: w) =
      if b then wordGPairList (u₀ ++ v₀) (v₀ ++ u₀) w
      else wordGPairList (u₀ ++ u₀) (v₀ ++ v₀) w := by
  cases b <;> rfl

/-- Prepending `true` cross-concatenates `(u₀ ++ v₀, v₀ ++ u₀)` before applying `w`. -/
@[simp, grind =]
theorem wordGPairList_cons_true {A : Type*} (u₀ v₀ : List A) (w : List Bool) :
    wordGPairList u₀ v₀ (true :: w) = wordGPairList (u₀ ++ v₀) (v₀ ++ u₀) w := by rfl

/-- Prepending `false` self-concatenates `(u₀ ++ u₀, v₀ ++ v₀)` before applying `w`. -/
@[simp, grind =]
theorem wordGPairList_cons_false {A : Type*} (u₀ v₀ : List A) (w : List Bool) :
    wordGPairList u₀ v₀ (false :: w) = wordGPairList (u₀ ++ u₀) (v₀ ++ v₀) w := by rfl

/-- Concatenating control words composes `wordGPairList` sequentially. -/
@[simp, grind =]
theorem wordGPairList_append {A : Type*} (u₀ v₀ : List A) (w₁ w₂ : List Bool) :
    wordGPairList u₀ v₀ (w₁ ++ w₂) =
      wordGPairList (wordGPairList u₀ v₀ w₁).1 (wordGPairList u₀ v₀ w₁).2 w₂ := by
  simp [wordGPairList]

/-- `wordGPair u₀ v₀ Υ n` equals `wordGPairList` applied to the length-`n` prefix word of `Υ`. -/
theorem wordGPair_eq_wordGPairList_map_range {A : Type*} (u₀ v₀ : List A) (Υ : ℕ → Bool)
    (n : ℕ) : wordGPair u₀ v₀ Υ n = wordGPairList u₀ v₀ ((List.range n).map Υ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, wordGPairList_append, ← ih,
      wordGPair_succ]
    rfl

/-- The infinite sequence $\mathcal{G}(u_0, v_0, \Upsilon) = \lim_n u_n$ generated by non-empty
initial words `u₀`, `v₀` and binary control sequence `Υ`. -/
def seqG {A : Type*} (u₀ v₀ : List A) (Υ : ℕ → Bool) (hu₀ : u₀ ≠ []) (hv₀ : v₀ ≠ []) (m : ℕ) :
    A :=
  (wordGU u₀ v₀ Υ (m + 1))[m]'(lt_length_wordGU_succ Υ hu₀ hv₀ m)

/-- Explicit definition of `seqG` via the `(m + 1)`-st `wordGU` iterate. -/
theorem seqG_def {A : Type*} (u₀ v₀ : List A) (Υ : ℕ → Bool) (hu₀ : u₀ ≠ []) (hv₀ : v₀ ≠ [])
    (m : ℕ) :
    seqG u₀ v₀ Υ hu₀ hv₀ m = (wordGU u₀ v₀ Υ (m + 1))[m]'(lt_length_wordGU_succ Υ hu₀ hv₀ m) := by
  rfl

/-- Whenever `m < (wordGU u₀ v₀ Υ n).length`, `seqG` agrees with `(wordGU u₀ v₀ Υ n)[m]`. -/
theorem seqG_eq_getElem_wordGU {A : Type*} {u₀ v₀ : List A} (Υ : ℕ → Bool) (hu₀ : u₀ ≠ [])
    (hv₀ : v₀ ≠ []) {m n : ℕ} (hm : m < (wordGU u₀ v₀ Υ n).length) :
    seqG u₀ v₀ Υ hu₀ hv₀ m = (wordGU u₀ v₀ Υ n)[m] := by
  rw [seqG_def]
  rcases le_total n (m + 1) with hle | hle
  · exact getElem_of_isPrefix (wordGU_isPrefix_of_le u₀ v₀ Υ hle) hm
  · exact (getElem_of_isPrefix (wordGU_isPrefix_of_le u₀ v₀ Υ hle)
      (lt_length_wordGU_succ Υ hu₀ hv₀ m)).symm

/-- Prefix of `seqG u₀ v₀ Υ hu₀ hv₀` of length `(wordGU u₀ v₀ Υ n).length` recovers
`wordGU u₀ v₀ Υ n`. -/
@[simp, grind =]
theorem map_range_seqG {A : Type*} {u₀ v₀ : List A} (Υ : ℕ → Bool) (hu₀ : u₀ ≠ [])
    (hv₀ : v₀ ≠ []) (n : ℕ) :
    (List.range (wordGU u₀ v₀ Υ n).length).map (seqG u₀ v₀ Υ hu₀ hv₀) = wordGU u₀ v₀ Υ n := by
  refine List.ext_getElem (by simp) fun i _ hi₂ ↦ ?_
  simp [seqG_eq_getElem_wordGU Υ hu₀ hv₀ hi₂]

/-- Shifting `(u₀, v₀)` to `(wordGU u₀ v₀ Υ m, wordGV u₀ v₀ Υ m)` and shifting `Υ` by `m`
preserves the limit sequence `seqG`. -/
theorem seqG_shift {A : Type*} {u₀ v₀ : List A} (Υ : ℕ → Bool) (hu₀ : u₀ ≠ []) (hv₀ : v₀ ≠ [])
    (m : ℕ) :
    seqG (wordGU u₀ v₀ Υ m) (wordGV u₀ v₀ Υ m) (fun k ↦ Υ (m + k)) (wordGU_ne_nil Υ hu₀ hv₀ m)
        (wordGV_ne_nil Υ hu₀ hv₀ m) =
      seqG u₀ v₀ Υ hu₀ hv₀ := by
  funext i
  have hi : i < (wordGU u₀ v₀ Υ (m + (i + 1))).length := by
    simpa [Nat.add_assoc] using
      (Nat.lt_of_le_of_lt (Nat.le_add_left i m) (lt_length_wordGU_succ Υ hu₀ hv₀ (m + i)))
  rw [seqG_def, seqG_eq_getElem_wordGU Υ hu₀ hv₀ hi]
  simp only [wordGU_shift]

/-- Functoriality of `seqG` under alphabet maps `f : A → B`. -/
theorem comp_seqG {A B : Type*} (f : A → B) {u₀ v₀ : List A} (Υ : ℕ → Bool) (hu₀ : u₀ ≠ [])
    (hv₀ : v₀ ≠ []) :
    f ∘ seqG u₀ v₀ Υ hu₀ hv₀ =
      seqG (u₀.map f) (v₀.map f) Υ (by simp [hu₀]) (by simp [hv₀]) := by
  funext m
  rw [Function.comp_apply, seqG_def, seqG_def]
  have h := congrArg (fun l : List B ↦ l[m]?) (map_wordGU f u₀ v₀ Υ (m + 1))
  rw [List.getElem?_map, List.getElem?_eq_getElem (lt_length_wordGU_succ _ hu₀ hv₀ m),
    List.getElem?_eq_getElem (lt_length_wordGU_succ _ (by simp [hu₀]) (by simp [hv₀]) m)] at h
  exact Option.some.inj h

/-- The family $\mathcal{G}$ of sequences $\mathcal{G}(u_0, v_0, \Upsilon)$ generated by non-empty
finite words `u₀, v₀` and periodic binary control sequences `Υ` of positive period. -/
def familyG (A : Type*) : Set (ℕ → A) :=
  {u | ∃ (u₀ v₀ : List A) (hu₀ : u₀ ≠ []) (hv₀ : v₀ ≠ []) (Υ : ℕ → Bool) (k : ℕ),
    0 < k ∧ Function.Periodic Υ k ∧ u = seqG u₀ v₀ Υ hu₀ hv₀}

/-- Set-builder formula for `familyG`. -/
theorem familyG_def (A : Type*) :
    familyG A =
      {u | ∃ (u₀ v₀ : List A) (hu₀ : u₀ ≠ []) (hv₀ : v₀ ≠ []) (Υ : ℕ → Bool) (k : ℕ),
        0 < k ∧ Function.Periodic Υ k ∧ u = seqG u₀ v₀ Υ hu₀ hv₀} := by rfl

/-- Membership characterization for `familyG`. -/
@[simp, grind =]
theorem mem_familyG {A : Type*} {u : ℕ → A} :
    u ∈ familyG A ↔
      ∃ (u₀ v₀ : List A) (hu₀ : u₀ ≠ []) (hv₀ : v₀ ≠ []) (Υ : ℕ → Bool) (k : ℕ),
        0 < k ∧ Function.Periodic Υ k ∧ u = seqG u₀ v₀ Υ hu₀ hv₀ :=
  Iff.rfl

/-- Shifting a `k`-periodic Boolean sequence by `m` preserves the number of `true` entries in
`Finset.range k`. -/
theorem card_filter_range_periodic_shift {Υ : ℕ → Bool} {k : ℕ} (hper : Function.Periodic Υ k)
    (m : ℕ) :
    ((Finset.range k).filter (fun i ↦ Υ (m + i))).card =
      ((Finset.range k).filter (fun i ↦ Υ i)).card := by
  have hstep : ∀ f : ℕ → Bool, Function.Periodic f k →
      ((Finset.range k).filter (fun i ↦ f (1 + i))).card =
        ((Finset.range k).filter (fun i ↦ f i)).card := by
    intro f hf
    let g : ℕ → ℕ := fun i ↦ if f i then 1 else 0
    have hg0 : g k = g 0 := by
      have hfk : f k = f 0 := by simpa using hf 0
      simp [g, hfk]
    have hsum1 := Finset.sum_range_succ g k
    have hsum2 := Finset.sum_range_succ' g k
    have heq : ∑ i ∈ Finset.range k, g (i + 1) = ∑ i ∈ Finset.range k, g i := by omega
    simpa [g, Finset.card_filter, Nat.add_comm] using heq
  induction m with
  | zero => simp
  | succ m ih =>
    have hper' : Function.Periodic (fun i ↦ Υ (m + i)) k := fun i ↦ by
      simpa [Nat.add_assoc] using hper (m + i)
    simpa [Nat.add_assoc, Nat.add_comm 1 m] using (hstep (fun i ↦ Υ (m + i)) hper').trans ih

private theorem wordGU_of_forall_false {A : Type*} (u₀ v₀ : List A) {Υ : ℕ → Bool}
    (hΥ : ∀ i, Υ i = false) (n : ℕ) :
    wordGU u₀ v₀ Υ n = (List.replicate (2 ^ n) u₀).flatten := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [wordGU_succ, hΥ, ih, pow_succ', two_mul, List.replicate_add, List.flatten_append]; rfl

private theorem getElem_flatten_replicate {A : Type*} {u₀ : List A} (hu₀ : u₀ ≠ []) (r m : ℕ)
    (hm : m < (List.replicate r u₀).flatten.length) :
    ((List.replicate r u₀).flatten)[m] =
      u₀[m % u₀.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hu₀)) := by
  induction r generalizing m with
  | zero => simp at hm
  | succ r ih =>
    simp only [List.replicate_succ, List.flatten_cons] at hm ⊢
    by_cases hlt : m < u₀.length
    · rw [List.getElem_append_left hlt]; simp [Nat.mod_eq_of_lt hlt]
    · push Not at hlt
      have hm' : m - u₀.length < (List.replicate r u₀).flatten.length := by
        rw [List.length_append] at hm; omega
      rw [List.getElem_append_right hlt, ih (m - u₀.length) hm']
      congr 1; exact (Nat.mod_eq_sub_mod hlt).symm

/-- When `Υ` is identically `false`, `seqG u₀ v₀ Υ hu₀ hv₀` repeats `u₀` periodically via
`m ↦ u₀[m % u₀.length]`. -/
theorem seqG_apply_of_forall_false {A : Type*} {u₀ v₀ : List A} {Υ : ℕ → Bool}
    (hu₀ : u₀ ≠ []) (hv₀ : v₀ ≠ []) (hΥ : ∀ i, Υ i = false) (m : ℕ) :
    seqG u₀ v₀ Υ hu₀ hv₀ m =
      u₀[m % u₀.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hu₀)) := by
  rw [seqG_def]
  have hm : m < (List.replicate (2 ^ (m + 1)) u₀).flatten.length := by
    rw [← wordGU_of_forall_false u₀ v₀ hΥ (m + 1)]
    exact lt_length_wordGU_succ Υ hu₀ hv₀ m
  simp only [wordGU_of_forall_false u₀ v₀ hΥ (m + 1)]
  exact getElem_flatten_replicate hu₀ (2 ^ (m + 1)) m hm

/-- In the $\Upsilon = 0^\infty$ case, `seqG u₀ v₀ Υ hu₀ hv₀` is purely periodic of period
`u₀.length`. -/
theorem periodic_seqG_of_forall_false {A : Type*} {u₀ v₀ : List A} {Υ : ℕ → Bool}
    (hu₀ : u₀ ≠ []) (hv₀ : v₀ ≠ []) (hΥ : ∀ i, Υ i = false) :
    Function.Periodic (seqG u₀ v₀ Υ hu₀ hv₀) u₀.length := fun m ↦ by
  simp [seqG_apply_of_forall_false hu₀ hv₀ hΥ]

/-- At steps `1 + q * k`, `wordGPair` under a `k`-periodic control `Υ'` with `Υ' 0 = true` is
driven by `true :: s^q` where `s = (List.range k).map (fun j ↦ Υ' (j + 1))`. -/
theorem wordGPair_one_add_mul_period {A : Type*} (u₀ v₀ : List A) {Υ' : ℕ → Bool} {k : ℕ}
    (h0 : Υ' 0 = true) (hper : Function.Periodic Υ' k) (q : ℕ) :
    wordGPair u₀ v₀ Υ' (1 + q * k) =
      wordGPairList u₀ v₀
        (true :: (List.replicate q ((List.range k).map (fun j ↦ Υ' (j + 1)))).flatten) := by
  have hmul : ∀ a x : ℕ, Υ' (a * k + x) = Υ' x := fun a x ↦ by
    induction a with
    | zero => simp
    | succ a ih =>
      calc
        Υ' ((a + 1) * k + x) = Υ' (a * k + x + k) := by ring_nf
        _ = Υ' (a * k + x) := hper _
        _ = Υ' x := ih
  have hmap : (List.range (1 + q * k)).map Υ' =
      true :: (List.replicate q ((List.range k).map (fun j ↦ Υ' (j + 1)))).flatten := by
    induction q with
    | zero => simp [h0]
    | succ q ih =>
      have hlen : 1 + (q + 1) * k = (1 + q * k) + k := by ring
      rw [hlen, List.range_add, List.map_append, ih, List.replicate_succ', List.flatten_append,
        List.flatten_singleton, List.cons_append]
      congr 2; rw [List.map_map]
      refine List.map_congr_left fun j _ ↦ ?_
      calc
        (Υ' ∘ fun x ↦ 1 + q * k + x) j = Υ' (q * k + (j + 1)) := by
          simp only [Function.comp_apply]; ring_nf
        _ = Υ' (j + 1) := hmul q (j + 1)
  rw [wordGPair_eq_wordGPairList_map_range, hmap]

/-- At steps `1 + q * k`, `wordGU` under a `k`-periodic control `Υ'` with `Υ' 0 = true` is driven
by `true :: s^q` where `s = (List.range k).map (fun j ↦ Υ' (j + 1))`. -/
theorem wordGU_one_add_mul_period {A : Type*} (u₀ v₀ : List A) {Υ' : ℕ → Bool} {k : ℕ}
    (h0 : Υ' 0 = true) (hper : Function.Periodic Υ' k) (q : ℕ) :
    wordGU u₀ v₀ Υ' (1 + q * k) =
      (wordGPairList u₀ v₀
        (true :: (List.replicate q ((List.range k).map (fun j ↦ Υ' (j + 1)))).flatten)).1 :=
  congrArg Prod.fst (wordGPair_one_add_mul_period u₀ v₀ h0 hper q)

private theorem countP_range_eq_card_filter (p : ℕ → Bool) (k : ℕ) :
    (List.range k).countP p = ((Finset.range k).filter (fun j ↦ p j)).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.countP_append, List.countP_singleton, ih, Finset.range_add_one,
      Finset.filter_insert]
    split_ifs with h <;> simp [h, Nat.add_comm]

/-- Shift-to-initial-`true` reduction for $\mathcal{G}$: given `0 < k`, `Function.Periodic Υ k`,
and an even number of `true` values in `Finset.range k`, either `Υ` is identically `false` (so
`seqG` is purely periodic of period `u₀.length`), or there exists a shift `m < k` such that
`Υ' j = Υ (m + j)` starts with `Υ' 0 = true`, remains `k`-periodic with an even number of `true`s
per period, preserves `seqG` after replacing `(u₀, v₀)` by `(wordGU u₀ v₀ Υ m, wordGV u₀ v₀ Υ m)`,
and has period word `s = (List.range k).map (fun j ↦ Υ' (j + 1))` of length `k` ending in `true`
with `Even (s.count true)` driving `wordGU` at steps `1 + q * k`. -/
theorem seqG_eq_all_false_or_exists_shift_true {A : Type*} {u₀ v₀ : List A} (hu₀ : u₀ ≠ [])
    (hv₀ : v₀ ≠ []) {Υ : ℕ → Bool} {k : ℕ} (hk : 0 < k) (hper : Function.Periodic Υ k)
    (heven : Even ((Finset.range k).filter (fun i ↦ Υ i)).card) :
    (∀ i, Υ i = false) ∧
        (∀ i, seqG u₀ v₀ Υ hu₀ hv₀ i =
          u₀[i % u₀.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hu₀))) ∨
      ∃ m < k,
        let Υ' : ℕ → Bool := fun j ↦ Υ (m + j)
        let s : List Bool := (List.range k).map (fun j ↦ Υ' (j + 1))
        Υ' 0 = true ∧
          Function.Periodic Υ' k ∧
          Even ((Finset.range k).filter (fun i ↦ Υ' i)).card ∧
          seqG u₀ v₀ Υ hu₀ hv₀ =
            seqG (wordGU u₀ v₀ Υ m) (wordGV u₀ v₀ Υ m) Υ'
              (wordGU_ne_nil Υ hu₀ hv₀ m) (wordGV_ne_nil Υ hu₀ hv₀ m) ∧
          s.length = k ∧
          s.getLast? = some true ∧
          Even (s.count true) ∧
          ∀ q : ℕ,
            wordGU (wordGU u₀ v₀ Υ m) (wordGV u₀ v₀ Υ m) Υ' (1 + q * k) =
              (wordGPairList (wordGU u₀ v₀ Υ m) (wordGV u₀ v₀ Υ m)
                (true :: (List.replicate q s).flatten)).1 := by
  by_cases hall : ∀ m < k, Υ m = false
  · left
    have hΥ : ∀ i, Υ i = false := fun i ↦ by
      rw [← hper.map_mod_nat i]; exact hall (i % k) (Nat.mod_lt i hk)
    exact ⟨hΥ, seqG_apply_of_forall_false hu₀ hv₀ hΥ⟩
  · right
    push Not at hall
    rcases hall with ⟨m, hmk, hmtrue⟩
    have hm_true : Υ m = true := by
      cases h : Υ m
      · exact False.elim (hmtrue h)
      · rfl
    refine ⟨m, hmk, ?_⟩
    dsimp only
    let Υ' : ℕ → Bool := fun j ↦ Υ (m + j)
    let s : List Bool := (List.range k).map (fun j ↦ Υ' (j + 1))
    have h0 : Υ' 0 = true := by simpa [Υ'] using hm_true
    have hper' : Function.Periodic Υ' k := fun j ↦ by
      simpa [Υ', Nat.add_assoc] using hper (m + j)
    have heven' : Even ((Finset.range k).filter (fun i ↦ Υ' i)).card :=
      (card_filter_range_periodic_shift hper m).symm ▸ heven
    have hslast : s.getLast? = some true := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have hk1 : Υ' (k' + 1) = true := by simpa [h0] using hper' 0
      simp [s, List.range_succ, hk1]
    have hscount : s.count true = ((Finset.range k).filter (fun i ↦ Υ' i)).card := by
      calc
        s.count true = (List.range k).countP (fun j ↦ Υ' (j + 1)) := by
          simp [s, List.count_eq_countP, List.countP_map, Function.comp_def]
        _ = ((Finset.range k).filter (fun j ↦ Υ' (1 + j))).card := by
          simpa [Nat.add_comm] using countP_range_eq_card_filter (fun j ↦ Υ' (j + 1)) k
        _ = ((Finset.range k).filter (fun i ↦ Υ' i)).card :=
          card_filter_range_periodic_shift hper' 1
    refine ⟨h0, hper', heven', (seqG_shift Υ hu₀ hv₀ m).symm, by simp, hslast,
      hscount ▸ heven', fun q ↦ wordGU_one_add_mul_period _ _ h0 hper' q⟩

/-! ### Prefix-sum operator $\sigma$, difference inverse $\sigma^{-1}$, $\mathbf{p}$, and
$\mathbf{t}$ -/

/-- The modulo-`2` prefix-sum operator $\sigma(\mathbf{u})_n = \sum_{j=0}^{n-1} u_j$ on binary
sequences `ℕ → ZMod 2`. -/
def sigmaSeq (u : ℕ → ZMod 2) (n : ℕ) : ZMod 2 := ∑ j ∈ Finset.range n, u j

/-- Explicit `Finset.range` sum formula for `sigmaSeq`. -/
theorem sigmaSeq_def (u : ℕ → ZMod 2) (n : ℕ) : sigmaSeq u n = ∑ j ∈ Finset.range n, u j := by rfl

/-- At `0`, `sigmaSeq u 0 = 0`. -/
@[simp, grind =]
theorem sigmaSeq_zero (u : ℕ → ZMod 2) : sigmaSeq u 0 = 0 := by simp [sigmaSeq]

/-- Step formula `sigmaSeq u (n + 1) = sigmaSeq u n + u n`. -/
@[simp, grind =]
theorem sigmaSeq_succ (u : ℕ → ZMod 2) (n : ℕ) : sigmaSeq u (n + 1) = sigmaSeq u n + u n :=
  Finset.sum_range_succ u n

/-- Forward-difference operator $\sigma^{-1}(\mathbf{u})_n = u_{n+1} - u_n$ on `ℕ → ZMod 2`. -/
def diffSeq (u : ℕ → ZMod 2) (n : ℕ) : ZMod 2 := u (n + 1) - u n

/-- Explicit definition of `diffSeq`. -/
theorem diffSeq_def (u : ℕ → ZMod 2) (n : ℕ) : diffSeq u n = u (n + 1) - u n := by rfl

/-- `diffSeq` is a left inverse to `sigmaSeq`. -/
@[simp, grind =]
theorem diffSeq_sigmaSeq (u : ℕ → ZMod 2) : diffSeq (sigmaSeq u) = u := by
  funext n; simp [diffSeq]

/-- Telescoping identity `sigmaSeq (diffSeq u) n = u n - u 0`. -/
@[simp, grind =]
theorem sigmaSeq_diffSeq (u : ℕ → ZMod 2) (n : ℕ) : sigmaSeq (diffSeq u) n = u n - u 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sigmaSeq_succ, ih, diffSeq_def]; ring

/-- Finite-word prefix-sum operator $\sigma(w)$ of length `w.length + 1`, whose `i`-th entry is the
sum `(w.take i).sum` in `ZMod 2`. -/
def sigmaWord (w : List (ZMod 2)) : List (ZMod 2) :=
  List.ofFn fun i : Fin (w.length + 1) ↦ (w.take i.1).sum

/-- Explicit `List.ofFn` formula for `sigmaWord`. -/
theorem sigmaWord_def (w : List (ZMod 2)) :
    sigmaWord w = List.ofFn fun i : Fin (w.length + 1) ↦ (w.take i.1).sum := by rfl

/-- `sigmaWord w` has length `w.length + 1`. -/
@[simp, grind =]
theorem length_sigmaWord (w : List (ZMod 2)) : (sigmaWord w).length = w.length + 1 := by
  simp [sigmaWord]

/-- `sigmaWord w` is always non-empty. -/
theorem sigmaWord_ne_nil (w : List (ZMod 2)) : sigmaWord w ≠ [] := by
  simp [← List.length_pos_iff]

/-- Indexing into `sigmaWord w` at `i < w.length + 1` gives `(w.take i).sum`. -/
@[simp, grind =]
theorem getElem_sigmaWord (w : List (ZMod 2)) (i : ℕ) (hi : i < (sigmaWord w).length) :
    (sigmaWord w)[i] = (w.take i).sum := by
  simp only [sigmaWord, List.getElem_ofFn]

/-- The last entry of `sigmaWord w` equals the total sum `w.sum`. -/
@[simp, grind =]
theorem getLast_sigmaWord (w : List (ZMod 2)) :
    (sigmaWord w).getLast (sigmaWord_ne_nil w) = w.sum := by
  rw [List.getLast_eq_getElem]; simp

/-- Deleting the last entry of `sigmaWord w` produces a word of length `w.length`. -/
theorem length_dropLast_sigmaWord (w : List (ZMod 2)) :
    (sigmaWord w).dropLast.length = w.length := by simp

/-- Indexing into `(sigmaWord w).dropLast` at `i < w.length` gives `(w.take i).sum`. -/
theorem getElem_dropLast_sigmaWord (w : List (ZMod 2)) (i : ℕ)
    (hi : i < (sigmaWord w).dropLast.length) :
    ((sigmaWord w).dropLast)[i] = (w.take i).sum := by
  rw [List.getElem_dropLast]; simp

/-- `(sigmaWord w).dropLast` is non-empty whenever `w` is non-empty. -/
theorem dropLast_sigmaWord_ne_nil {w : List (ZMod 2)} (hw : w ≠ []) :
    (sigmaWord w).dropLast ≠ [] := by
  simpa [← List.length_pos_iff] using List.length_pos_iff.mpr hw

/-- Bitwise negation $\overline{w}$ of a binary word over `ZMod 2`, adding `1` to each entry. -/
def negWord (w : List (ZMod 2)) : List (ZMod 2) := w.map (· + 1)

/-- Explicit `List.map` formula for `negWord`. -/
theorem negWord_def (w : List (ZMod 2)) : negWord w = w.map (· + 1) := by rfl

/-- `negWord` distributes over word concatenation `++`. -/
@[simp, grind =]
theorem negWord_append (a b : List (ZMod 2)) : negWord (a ++ b) = negWord a ++ negWord b := by
  simp [negWord]

/-- `negWord` preserves word length. -/
@[simp, grind =]
theorem length_negWord (w : List (ZMod 2)) : (negWord w).length = w.length := by simp [negWord]

/-- `negWord w` is empty if and only if `w` is empty. -/
@[simp, grind =]
theorem negWord_eq_nil_iff {w : List (ZMod 2)} : negWord w = [] ↔ w = [] := by simp [negWord]

/-- Indexing into `negWord w` adds `1` to `w[i]`. -/
@[simp, grind =]
theorem getElem_negWord (w : List (ZMod 2)) (i : ℕ) (hi : i < (negWord w).length) :
    (negWord w)[i] = w[i]'(by simpa using hi) + 1 := by simp [negWord]

/-- Bitwise negation over `ZMod 2` is an involution. -/
@[simp, grind =]
theorem negWord_negWord (w : List (ZMod 2)) : negWord (negWord w) = w := by
  have h11 : ∀ x : ZMod 2, x + 1 + 1 = x := fun x ↦ by
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  simp [negWord, List.map_map, Function.comp_def, h11]

/-- `negWord` commutes with `List.dropLast`. -/
@[simp, grind =]
theorem dropLast_negWord (w : List (ZMod 2)) : (negWord w).dropLast = negWord w.dropLast := by
  refine List.ext_getElem (by simp) fun i _ _ ↦ ?_; simp [List.getElem_dropLast]

/-- The binary period-doubling sequence $\mathbf{p} = 1, 0, 1, 1, 1, 0, 1, 0, \ldots$ in `ZMod 2`,
generated as $\mathcal{P}(\varepsilon_{\text{empty}}, (10)^\infty)$. -/
def huPeriodDoubling : ℕ → ZMod 2 := seqP [] (fun n ↦ if n % 2 = 0 then 1 else 0)

/-- Explicit `seqP` presentation of `huPeriodDoubling`. -/
theorem huPeriodDoubling_def :
    huPeriodDoubling = seqP [] (fun n ↦ if n % 2 = 0 then 1 else 0) := by rfl

/-- Membership of `huPeriodDoubling` in `familyP (ZMod 2)`. -/
theorem huPeriodDoubling_mem_familyP : huPeriodDoubling ∈ familyP (ZMod 2) :=
  ⟨[], fun n ↦ if n % 2 = 0 then 1 else 0, 2, by decide,
    fun n ↦ by dsimp only [Function.Periodic]; rw [Nat.add_mod_right], by rfl⟩

private theorem wordP_huPeriodDoubling_eq_map_range (n : ℕ) :
    wordP ([] : List (ZMod 2)) (fun k ↦ if k % 2 = 0 then 1 else 0) n =
      (List.range (2 ^ n - 1)).map (fun i ↦ if TauCeti.periodDoubling i then 0 else 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hlen : 2 ^ (n + 1) - 1 = (2 ^ n - 1) + 1 + (2 ^ n - 1) := by
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [pow_succ', two_mul]; omega
    rw [wordP_succ, ih, hlen, List.range_add, List.range_add, List.map_append, List.map_append]
    congr 1
    · congr 1
      simp only [List.range_one, List.map_singleton, Nat.add_zero]
      congr 1; rw [TauCeti.periodDoubling_two_pow_sub_one]
      rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;> simp [hn]
    · rw [List.map_map]
      have hshift : (2 ^ n - 1) + 1 = 2 ^ n := Nat.sub_add_cancel Nat.one_le_two_pow
      refine List.map_congr_left fun r hr ↦ ?_
      have hr' : r < 2 ^ n - 1 := List.mem_range.mp hr
      simp only [Function.comp_apply, hshift, TauCeti.periodDoubling_two_pow_add hr']

/-- Bridge between `huPeriodDoubling` and `TauCeti.periodDoubling`:
`huPeriodDoubling n = if TauCeti.periodDoubling n then 0 else 1`. -/
@[simp, grind =]
theorem huPeriodDoubling_eq_ite_periodDoubling (n : ℕ) :
    huPeriodDoubling n = if TauCeti.periodDoubling n then 0 else 1 := by
  have hn : n < 2 ^ (n + 1) - 1 := by
    have h := Nat.lt_two_pow_self (n := n + 1); omega
  rw [huPeriodDoubling_def, seqP_def]
  have hget :=
    congrArg (fun l : List (ZMod 2) ↦ l[n]?) (wordP_huPeriodDoubling_eq_map_range (n + 1))
  rw [List.getElem?_eq_getElem (lt_length_wordP_succ _ _ n),
    List.getElem?_eq_getElem (by simpa using hn)] at hget
  simpa using Option.some.inj hget

/-- Fixed-point characterization of `huPeriodDoubling` under the binary substitution
$1 \mapsto 10$, $0 \mapsto 11$: for every $n \in \mathbb{N}$, $\mathbf{p}_{2n} = 1$ and
$\mathbf{p}_{2n+1} = 1 - \mathbf{p}_n$. -/
theorem huPeriodDoubling_two_mul_and_add_one (n : ℕ) :
    huPeriodDoubling (2 * n) = 1 ∧ huPeriodDoubling (2 * n + 1) = 1 - huPeriodDoubling n := by
  simp only [huPeriodDoubling_eq_ite_periodDoubling, TauCeti.periodDoubling_two_mul,
    TauCeti.periodDoubling_two_mul_add_one]
  cases TauCeti.periodDoubling n <;> decide

/-- `huPeriodDoubling` is not eventually periodic. -/
theorem not_eventually_periodic_huPeriodDoubling :
    ¬ ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n → huPeriodDoubling (n + p) = huPeriodDoubling n := by
  rintro ⟨N, p, hp, hper⟩
  refine TauCeti.not_eventually_periodic_periodDoubling ⟨N, p, hp, fun n hn ↦ ?_⟩
  have h := hper n hn
  simp only [huPeriodDoubling_eq_ite_periodDoubling] at h
  cases h1 : TauCeti.periodDoubling (n + p) <;> cases h2 : TauCeti.periodDoubling n <;>
    simp [h1, h2] at h ⊢

/-- In particular, `huPeriodDoubling` has no positive period. -/
theorem not_periodic_huPeriodDoubling : ¬ ∃ p > 0, Function.Periodic huPeriodDoubling p :=
  fun ⟨p, hp, hper⟩ ↦ not_eventually_periodic_huPeriodDoubling ⟨0, p, hp, fun n _ ↦ hper n⟩

/-- The binary Thue–Morse sequence $\mathbf{t} = 0, 1, 1, 0, 1, 0, 0, 1, \ldots$ in `ZMod 2`,
generated as $\mathcal{G}([0], [1], 1^\infty)$. -/
def huThueMorse : ℕ → ZMod 2 := seqG [0] [1] (fun _ ↦ true) (by simp) (by simp)

/-- Explicit `seqG` presentation of `huThueMorse`. -/
theorem huThueMorse_def : huThueMorse = seqG [0] [1] (fun _ ↦ true) (by simp) (by simp) := by rfl

/-- Membership of `huThueMorse` in `familyG (ZMod 2)`. -/
theorem huThueMorse_mem_familyG : huThueMorse ∈ familyG (ZMod 2) :=
  ⟨[0], [1], by simp, by simp, fun _ ↦ true, 2, by decide, fun _ ↦ rfl, by rfl⟩

/-- Under constant `true` control, `wordGU u₀ v₀ (fun _ ↦ true) n` substitutes `u₀` for `false` and
`v₀` for `true` across the length-`2 ^ n` prefix of `TauCeti.thueMorse`. -/
theorem wordGU_const_true_eq_thueMorse_subst {A : Type*} (u₀ v₀ : List A) (n : ℕ) :
    wordGU u₀ v₀ (fun _ ↦ true) n =
      ((List.range (2 ^ n)).map (fun i ↦ if TauCeti.thueMorse i then v₀ else u₀)).flatten ∧
      wordGV u₀ v₀ (fun _ ↦ true) n =
        ((List.range (2 ^ n)).map (fun i ↦ if TauCeti.thueMorse i then u₀ else v₀)).flatten := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨hu, hv⟩
    rw [wordGU_succ, wordGV_succ, pow_succ', two_mul, List.range_add, List.map_append,
      List.map_append, List.flatten_append, List.flatten_append]
    simp only [↓reduceIte, hu, hv, List.map_map]
    refine ⟨congrArg₂ (· ++ ·) rfl (congrArg List.flatten ?_),
      congrArg₂ (· ++ ·) rfl (congrArg List.flatten ?_)⟩ <;>
      · refine List.map_congr_left fun r hr ↦ ?_
        simp only [Function.comp_apply, TauCeti.thueMorse_two_pow_add (List.mem_range.mp hr)]
        cases TauCeti.thueMorse r <;> rfl

private theorem flatten_map_singleton {A B : Type*} (g : A → B) (l : List A) :
    (l.map (fun x ↦ [g x])).flatten = l.map g := by
  induction l with | nil => rfl | cons a l ih => simp [ih]

/-- Bridge between `huThueMorse` and `TauCeti.thueMorse`:
`huThueMorse n = if TauCeti.thueMorse n then 1 else 0`. -/
@[simp, grind =]
theorem huThueMorse_eq_ite_thueMorse (n : ℕ) :
    huThueMorse n = if TauCeti.thueMorse n then 1 else 0 := by
  have hn : n < 2 ^ (n + 1) := (Nat.lt_succ_self n).trans Nat.lt_two_pow_self
  have hword : wordGU ([0] : List (ZMod 2)) [1] (fun _ ↦ true) (n + 1) =
      (List.range (2 ^ (n + 1))).map (fun i ↦ if TauCeti.thueMorse i then 1 else 0) := by
    rw [(wordGU_const_true_eq_thueMorse_subst ([0] : List (ZMod 2)) [1] (n + 1)).1]
    have hmap : (fun i : ℕ ↦ if TauCeti.thueMorse i then ([1] : List (ZMod 2)) else [0]) =
        fun i ↦ [if TauCeti.thueMorse i then (1 : ZMod 2) else 0] := by
      funext i; cases TauCeti.thueMorse i <;> rfl
    rw [hmap, flatten_map_singleton]
  rw [huThueMorse_def, seqG_def]
  have hget := congrArg (fun l : List (ZMod 2) ↦ l[n]?) hword
  rw [List.getElem?_eq_getElem (lt_length_wordGU_succ _ (by simp) (by simp) n),
    List.getElem?_eq_getElem (by simpa using hn)] at hget
  simpa using Option.some.inj hget

/-- `huThueMorse` is not eventually periodic. -/
theorem not_eventually_periodic_huThueMorse :
    ¬ ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n → huThueMorse (n + p) = huThueMorse n := by
  rintro ⟨N, p, hp, hper⟩
  refine TauCeti.not_eventually_periodic_thueMorse ⟨N, p, hp, fun n hn ↦ ?_⟩
  have h := hper n hn
  simp only [huThueMorse_eq_ite_thueMorse] at h
  cases h1 : TauCeti.thueMorse (n + p) <;> cases h2 : TauCeti.thueMorse n <;> simp [h1, h2] at h ⊢

/-- In particular, `huThueMorse` has no positive period. -/
theorem not_periodic_huThueMorse : ¬ ∃ p > 0, Function.Periodic huThueMorse p :=
  fun ⟨p, hp, hper⟩ ↦ not_eventually_periodic_huThueMorse ⟨0, p, hp, fun n _ ↦ hper n⟩

/-- Applying $\sigma^{-1}$ to the period-doubling sequence $\mathbf{p}$ duplicates each symbol of
$\mathbf{p}$: `diffSeq huPeriodDoubling n = huPeriodDoubling (n / 2)`. -/
theorem diffSeq_huPeriodDoubling (n : ℕ) :
    diffSeq huPeriodDoubling n = huPeriodDoubling (n / 2) := by
  have hdiv : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
  rw [diffSeq_def]
  rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
  · have hn0 : n = 2 * (n / 2) := by omega
    rw [hn0, huPeriodDoubling_eq_ite_periodDoubling, huPeriodDoubling_eq_ite_periodDoubling,
      show (2 * (n / 2)) / 2 = n / 2 by omega, huPeriodDoubling_eq_ite_periodDoubling,
      TauCeti.periodDoubling_two_mul, TauCeti.periodDoubling_two_mul_add_one]
    cases TauCeti.periodDoubling (n / 2) <;> decide
  · have hn1 : n = 2 * (n / 2) + 1 := by omega
    have hn2 : 2 * (n / 2) + 1 + 1 = 2 * (n / 2 + 1) := by omega
    rw [hn1, hn2, huPeriodDoubling_eq_ite_periodDoubling, huPeriodDoubling_eq_ite_periodDoubling,
      show (2 * (n / 2) + 1) / 2 = n / 2 by omega, huPeriodDoubling_eq_ite_periodDoubling,
      TauCeti.periodDoubling_two_mul, TauCeti.periodDoubling_two_mul_add_one]
    cases TauCeti.periodDoubling (n / 2) <;> decide

/-! ### Prefix sums of sequences in $\mathcal{P}$ and $\mathcal{G}$ and iterated sums -/

/-- Prefix-sum decomposition of `a ++ [x] ++ b`: `sigmaWord (a ++ [x] ++ b)` concatenates
`sigmaWord a` with `sigmaWord b` when `a.sum = x` and with `negWord (sigmaWord b)` otherwise. -/
theorem sigmaWord_append_singleton_append (a b : List (ZMod 2)) (x : ZMod 2) :
    sigmaWord (a ++ [x] ++ b) =
      sigmaWord a ++ (if a.sum = x then sigmaWord b else negWord (sigmaWord b)) := by
  have hlen :
      (sigmaWord (a ++ [x] ++ b)).length =
        (sigmaWord a ++ (if a.sum = x then sigmaWord b else negWord (sigmaWord b))).length := by
    split_ifs <;> simp <;> omega
  refine List.ext_getElem hlen fun i hi₁ _ ↦ ?_
  rw [getElem_sigmaWord]
  by_cases hia : i < a.length + 1
  · have hia' : i < (sigmaWord a).length := by simpa using hia
    rw [List.getElem_append_left hia', getElem_sigmaWord, List.append_assoc,
      List.take_append_of_le_length (Nat.le_of_lt_succ hia)]
  · push Not at hia
    have hia' : (sigmaWord a).length ≤ i := by simpa using hia
    rw [List.getElem_append_right hia']
    let j := i - (a.length + 1)
    have hij : i = (a.length + 1) + j := by omega
    have hj : j < b.length + 1 := by
      simp only [length_sigmaWord, List.length_append, List.length_singleton] at hi₁; omega
    have htake : (a ++ [x] ++ b).take i = (a ++ [x]) ++ b.take j := by
      rw [hij, List.take_append, List.take_of_length_le (by simp),
        show a.length + 1 + j - (a ++ [x]).length = j by simp]
    have hsum : ((a ++ [x] ++ b).take i).sum = (a.sum + x) + (b.take j).sum := by
      rw [htake, List.sum_append, List.sum_append, List.sum_singleton]
    rw [hsum]
    split_ifs with heq
    · have h0 : a.sum + x = 0 := by rw [heq, CharTwo.add_self_eq_zero]
      have hj' : i - (sigmaWord a).length < (sigmaWord b).length := by simpa [j] using hj
      rw [getElem_sigmaWord b _ hj', h0, zero_add]; simp [j]
    · have h1 : a.sum + x = 1 := by
        rcases zmod_two_eq_zero_or_one a.sum with ha | ha <;>
          rcases zmod_two_eq_zero_or_one x with hx | hx
        · exfalso; exact heq (ha.trans hx.symm)
        · rw [ha, hx]; rfl
        · rw [ha, hx]; rfl
        · exfalso; exact heq (ha.trans hx.symm)
      have hj' : i - (sigmaWord a).length < (negWord (sigmaWord b)).length := by simpa [j] using hj
      rw [getElem_negWord _ _ hj', getElem_sigmaWord b _ (by simpa [j] using hj), h1, add_comm]
      simp [j]

/-- In `ZMod 2`, the sum of entries of `wordP W₀ ε (k + 1)` equals `ε k`. -/
theorem sum_wordP_succ (W₀ : List (ZMod 2)) (ε : ℕ → ZMod 2) (k : ℕ) :
    (wordP W₀ ε (k + 1)).sum = ε k := by
  rw [wordP_succ, List.sum_append, List.sum_append, List.sum_singleton]
  have h : (wordP W₀ ε k).sum + ε k + (wordP W₀ ε k).sum =
      ((wordP W₀ ε k).sum + (wordP W₀ ε k).sum) + ε k := by ring
  rw [h, CharTwo.add_self_eq_zero, zero_add]

private theorem wordGPair_sigmaWord_wordP (W₀ : List (ZMod 2)) (ε : ℕ → ZMod 2) (k : ℕ) :
    wordGU (sigmaWord (wordP W₀ ε 1)) (negWord (sigmaWord (wordP W₀ ε 1)))
        (fun j ↦ decide (ε j ≠ ε (j + 1))) k =
      sigmaWord (wordP W₀ ε (k + 1)) ∧
      wordGV (sigmaWord (wordP W₀ ε 1)) (negWord (sigmaWord (wordP W₀ ε 1)))
          (fun j ↦ decide (ε j ≠ ε (j + 1))) k =
        negWord (sigmaWord (wordP W₀ ε (k + 1))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨hu, hv⟩
    rw [wordGU_succ, wordGV_succ, hu, hv, wordP_succ W₀ ε (k + 1),
      sigmaWord_append_singleton_append, sum_wordP_succ]
    by_cases heq : ε k = ε (k + 1) <;> simp [heq]

private theorem sum_take_eq_sigmaSeq {u : ℕ → ZMod 2} {w : List (ZMod 2)} {m : ℕ}
    (hm : m ≤ w.length) (hw : ∀ j (hj : j < m), w[j]'(hj.trans_le hm) = u j) :
    (w.take m).sum = sigmaSeq u m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : m < w.length := Nat.lt_of_succ_le hm
    rw [List.take_add_one, List.getElem?_eq_getElem hm', Option.toList_some, List.sum_append,
      List.sum_singleton, ih hm'.le (fun j hj ↦ hw j (Nat.lt_succ_of_lt hj)),
      hw m (Nat.lt_succ_self m), sigmaSeq_succ]

/-- For every binary sequence $\mathbf{s} = \mathcal{P}(W_0, \varepsilon)$, its modulo-$2$ prefix
sum satisfies $\sigma(\mathbf{s}) = \mathcal{G}(u_0, v_0, (\mathbf{1}_{\varepsilon_k \neq
\varepsilon_{k+1}})_k)$ with $u_0 = \sigma(W_1)$ and $v_0 = \overline{u_0}$. -/
theorem sigmaSeq_seqP (W₀ : List (ZMod 2)) (ε : ℕ → ZMod 2) :
    sigmaSeq (seqP W₀ ε) =
      seqG (sigmaWord (wordP W₀ ε 1)) (negWord (sigmaWord (wordP W₀ ε 1)))
        (fun k ↦ decide (ε k ≠ ε (k + 1))) (sigmaWord_ne_nil _)
        (by simp [sigmaWord_ne_nil]) := by
  funext m
  let u₀ := sigmaWord (wordP W₀ ε 1)
  let v₀ := negWord u₀
  let Υ : ℕ → Bool := fun k ↦ decide (ε k ≠ ε (k + 1))
  have hmP : m < (wordP W₀ ε (m + 1)).length := lt_length_wordP_succ W₀ ε m
  have hmU : m < (wordGU u₀ v₀ Υ m).length := by
    rw [(wordGPair_sigmaWord_wordP W₀ ε m).1, length_sigmaWord]; exact Nat.lt_succ_of_lt hmP
  rw [seqG_eq_getElem_wordGU Υ _ _ hmU]
  have hget : (wordGU u₀ v₀ Υ m)[m] = ((wordP W₀ ε (m + 1)).take m).sum := by
    have h := congrArg (fun l : List (ZMod 2) ↦ l[m]?) (wordGPair_sigmaWord_wordP W₀ ε m).1
    rw [List.getElem?_eq_getElem hmU,
      List.getElem?_eq_getElem (by rw [length_sigmaWord]; exact Nat.lt_succ_of_lt hmP)] at h
    simpa using Option.some.inj h
  rw [hget]
  exact (sum_take_eq_sigmaSeq hmP.le fun j hj ↦
    (seqP_eq_getElem_wordP W₀ ε (hj.trans hmP)).symm).symm

/-- The modulo-`2` prefix sum of the period-doubling sequence equals the Thue–Morse sequence:
$\sigma(\mathbf{p}) = \mathbf{t}$. -/
@[simp, grind =]
theorem sigmaSeq_huPeriodDoubling : sigmaSeq huPeriodDoubling = huThueMorse := by
  rw [huPeriodDoubling_def, sigmaSeq_seqP, huThueMorse_def]
  have hΥ : (fun k : ℕ ↦
      decide ((if k % 2 = 0 then (1 : ZMod 2) else 0) ≠
        (if (k + 1) % 2 = 0 then 1 else 0))) = fun _ ↦ true := by
    funext k; rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [Nat.add_mod, hk]
  have hu1 : sigmaWord (wordP ([] : List (ZMod 2)) (fun n ↦ if n % 2 = 0 then 1 else 0) 1) =
      wordGU ([0] : List (ZMod 2)) [1] (fun _ ↦ true) 1 := by decide
  have hshift := seqG_shift (u₀ := ([0] : List (ZMod 2))) (v₀ := [1]) (fun _ ↦ true)
    (by simp) (by simp) 1
  funext m
  have hm := congrFun hshift m
  simp only [hu1, hΥ]
  exact hm

/-- Forward difference of the Thue–Morse sequence recovers the period-doubling sequence:
$\sigma^{-1}(\mathbf{t}) = \mathbf{p}$. -/
@[simp, grind =]
theorem diffSeq_huThueMorse : diffSeq huThueMorse = huPeriodDoubling := by
  rw [← sigmaSeq_huPeriodDoubling, diffSeq_sigmaSeq]

/-- Truncated prefix-sum concatenation law: for all binary words `a, b : List (ZMod 2)`,
`(sigmaWord (a ++ b)).dropLast` concatenates `(sigmaWord a).dropLast` with `(sigmaWord b).dropLast`
if `a.sum = 0`, and with `negWord (sigmaWord b).dropLast` otherwise. -/
theorem dropLast_sigmaWord_append (a b : List (ZMod 2)) :
    (sigmaWord (a ++ b)).dropLast =
      (sigmaWord a).dropLast ++
        (if a.sum = 0 then (sigmaWord b).dropLast else negWord (sigmaWord b).dropLast) := by
  have hlen :
      (sigmaWord (a ++ b)).dropLast.length =
        ((sigmaWord a).dropLast ++
          (if a.sum = 0 then (sigmaWord b).dropLast
          else negWord (sigmaWord b).dropLast)).length := by
    split_ifs <;> simp
  refine List.ext_getElem hlen fun i hi₁ _ ↦ ?_
  rw [getElem_dropLast_sigmaWord]
  by_cases hia : i < a.length
  · have hia' : i < (sigmaWord a).dropLast.length := by simpa using hia
    rw [List.getElem_append_left hia', getElem_dropLast_sigmaWord,
      List.take_append_of_le_length hia.le]
  · push Not at hia
    have hia' : (sigmaWord a).dropLast.length ≤ i := by simpa using hia
    rw [List.getElem_append_right hia']
    let j := i - a.length
    have hij : i = a.length + j := by omega
    have hj : j < b.length := by
      simp only [length_dropLast_sigmaWord, List.length_append] at hi₁; omega
    have hsum : ((a ++ b).take i).sum = a.sum + (b.take j).sum := by
      rw [hij, List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.sum_append]
    rw [hsum]
    split_ifs with ha0
    · have hj' : i - (sigmaWord a).dropLast.length < (sigmaWord b).dropLast.length := by
        simpa [j] using hj
      rw [getElem_dropLast_sigmaWord b _ hj', ha0, zero_add]; simp [j]
    · have ha1 : a.sum = 1 := by
        rcases zmod_two_eq_zero_or_one a.sum with h | h
        · exact False.elim (ha0 h)
        · exact h
      have hj' : i - (sigmaWord a).dropLast.length < (negWord (sigmaWord b).dropLast).length := by
        simpa [j] using hj
      rw [getElem_negWord _ _ hj', getElem_dropLast_sigmaWord b _ (by simpa [j] using hj), ha1,
        add_comm]
      simp [j]

/-- At step `2`, `wordGU u₀ v₀ Υ 2` always has an even number of `1`s (`sum = 0` in `ZMod 2`). -/
theorem sum_wordGU_two (u₀ v₀ : List (ZMod 2)) (Υ : ℕ → Bool) :
    (wordGU u₀ v₀ Υ 2).sum = 0 := by
  rw [wordGU_succ, wordGU_succ, wordGV_succ]
  cases Υ 0 <;> cases Υ 1 <;>
    simp only [↓reduceIte, Bool.false_eq_true, List.sum_append, wordGU_zero, wordGV_zero,
      CharTwo.add_self_eq_zero]
  have h : u₀.sum + v₀.sum + (v₀.sum + u₀.sum) = (u₀.sum + u₀.sum) + (v₀.sum + v₀.sum) := by ring
  rw [h, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, zero_add]

/-- At step `2`, `wordGV u₀ v₀ Υ 2` always has an even number of `1`s (`sum = 0` in `ZMod 2`). -/
theorem sum_wordGV_two (u₀ v₀ : List (ZMod 2)) (Υ : ℕ → Bool) :
    (wordGV u₀ v₀ Υ 2).sum = 0 := by
  rw [← wordGU_swap]; exact sum_wordGU_two v₀ u₀ Υ

private theorem sum_wordGPair_two_add (u₀ v₀ : List (ZMod 2)) (Υ : ℕ → Bool) (k : ℕ) :
    (wordGU u₀ v₀ Υ (2 + k)).sum = 0 ∧ (wordGV u₀ v₀ Υ (2 + k)).sum = 0 := by
  induction k with
  | zero => exact ⟨sum_wordGU_two u₀ v₀ Υ, sum_wordGV_two u₀ v₀ Υ⟩
  | succ k ih =>
    rcases ih with ⟨hu, hv⟩
    rw [Nat.add_succ, wordGU_succ, wordGV_succ]; cases Υ (2 + k) <;> simp [hu, hv]

/-- For every `k : ℕ`, `wordGU u₀ v₀ Υ (2 + k)` has sum `0` in `ZMod 2`. -/
@[simp, grind =]
theorem sum_wordGU_two_add (u₀ v₀ : List (ZMod 2)) (Υ : ℕ → Bool) (k : ℕ) :
    (wordGU u₀ v₀ Υ (2 + k)).sum = 0 :=
  (sum_wordGPair_two_add u₀ v₀ Υ k).1

/-- For every `k : ℕ`, `wordGV u₀ v₀ Υ (2 + k)` has sum `0` in `ZMod 2`. -/
@[simp, grind =]
theorem sum_wordGV_two_add (u₀ v₀ : List (ZMod 2)) (Υ : ℕ → Bool) (k : ℕ) :
    (wordGV u₀ v₀ Υ (2 + k)).sum = 0 :=
  (sum_wordGPair_two_add u₀ v₀ Υ k).2

private theorem wordGPair_dropLast_sigmaWord (u₀ v₀ : List (ZMod 2)) (Υ : ℕ → Bool) (k : ℕ) :
    wordGU (sigmaWord (wordGU u₀ v₀ Υ 2)).dropLast (sigmaWord (wordGV u₀ v₀ Υ 2)).dropLast
        (fun j ↦ Υ (2 + j)) k =
      (sigmaWord (wordGU u₀ v₀ Υ (2 + k))).dropLast ∧
      wordGV (sigmaWord (wordGU u₀ v₀ Υ 2)).dropLast (sigmaWord (wordGV u₀ v₀ Υ 2)).dropLast
          (fun j ↦ Υ (2 + j)) k =
        (sigmaWord (wordGV u₀ v₀ Υ (2 + k))).dropLast := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨hu, hv⟩
    have hsu := sum_wordGU_two_add u₀ v₀ Υ k
    have hsv := sum_wordGV_two_add u₀ v₀ Υ k
    rw [wordGU_succ _ _ _ k, wordGV_succ _ _ _ k, hu, hv, Nat.add_succ,
      wordGU_succ _ _ _ (2 + k), wordGV_succ _ _ _ (2 + k)]
    cases Υ (2 + k) <;> simp [dropLast_sigmaWord_append, hsu, hsv]

/-- Repaired prefix-sum closure for $\mathcal{G}$: for any non-empty binary words `u₀, v₀` and
control sequence `Υ`, setting `u'₀ = (sigmaWord (wordGU u₀ v₀ Υ 2)).dropLast` and
`v'₀ = (sigmaWord (wordGV u₀ v₀ Υ 2)).dropLast` gives
`sigmaSeq (seqG u₀ v₀ Υ hu₀ hv₀) = seqG u'₀ v'₀ (fun k ↦ Υ (2 + k)) hu'₀ hv'₀`. -/
theorem sigmaSeq_seqG {u₀ v₀ : List (ZMod 2)} (Υ : ℕ → Bool) (hu₀ : u₀ ≠ []) (hv₀ : v₀ ≠ []) :
    sigmaSeq (seqG u₀ v₀ Υ hu₀ hv₀) =
      seqG (sigmaWord (wordGU u₀ v₀ Υ 2)).dropLast (sigmaWord (wordGV u₀ v₀ Υ 2)).dropLast
        (fun k ↦ Υ (2 + k)) (dropLast_sigmaWord_ne_nil (wordGU_ne_nil Υ hu₀ hv₀ 2))
        (dropLast_sigmaWord_ne_nil (wordGV_ne_nil Υ hu₀ hv₀ 2)) := by
  funext m
  let u'₀ := (sigmaWord (wordGU u₀ v₀ Υ 2)).dropLast
  let v'₀ := (sigmaWord (wordGV u₀ v₀ Υ 2)).dropLast
  let Υ' : ℕ → Bool := fun k ↦ Υ (2 + k)
  have hmG : m < (wordGU u₀ v₀ Υ (2 + (m + 1))).length := by
    simpa [Nat.add_assoc] using
      (Nat.lt_of_le_of_lt (Nat.le_add_left m 2) (lt_length_wordGU_succ Υ hu₀ hv₀ (2 + m)))
  have hmU' : m < (wordGU u'₀ v'₀ Υ' (m + 1)).length := by
    rw [(wordGPair_dropLast_sigmaWord u₀ v₀ Υ (m + 1)).1, length_dropLast_sigmaWord]; exact hmG
  rw [seqG_eq_getElem_wordGU Υ' _ _ hmU']
  have hget : (wordGU u'₀ v'₀ Υ' (m + 1))[m] = ((wordGU u₀ v₀ Υ (2 + (m + 1))).take m).sum := by
    have h := congrArg (fun l : List (ZMod 2) ↦ l[m]?)
      (wordGPair_dropLast_sigmaWord u₀ v₀ Υ (m + 1)).1
    rw [List.getElem?_eq_getElem hmU', List.getElem?_eq_getElem (by simpa using hmG)] at h
    simpa using Option.some.inj h
  rw [hget]
  exact (sum_take_eq_sigmaSeq hmG.le fun j hj ↦
    (seqG_eq_getElem_wordGU Υ hu₀ hv₀ (hj.trans hmG)).symm).symm

/-- Standing-assumption counterexample to the literal unshifted initial-word formula
$\mathcal{G}(u_2, v_2, (\Upsilon_{2+k})_k)$: for the Thue–Morse parameters `u₀ = [0]`,
`v₀ = [1]`, and `Υ = fun _ ↦ true` (periodic of period `2` with `2` `true` values per period),
all standing hypotheses hold, yet `sigmaSeq (seqG u₀ v₀ Υ ...)` disagrees with
`seqG (wordGU u₀ v₀ Υ 2) (wordGV u₀ v₀ Υ 2) (fun k ↦ Υ (2 + k)) ...` at index `1`. -/
theorem prop_sumg_literal_counterexample :
    let u₀ : List (ZMod 2) := [0]
    let v₀ : List (ZMod 2) := [1]
    let Υ : ℕ → Bool := fun _ ↦ true
    ∃ (hu₀ : u₀ ≠ []) (hv₀ : v₀ ≠ []),
      0 < 2 ∧
        Function.Periodic Υ 2 ∧
        Even ((Finset.range 2).filter (fun i ↦ Υ i)).card ∧
        sigmaSeq (seqG u₀ v₀ Υ hu₀ hv₀) ≠
          seqG (wordGU u₀ v₀ Υ 2) (wordGV u₀ v₀ Υ 2) (fun k ↦ Υ (2 + k))
            (wordGU_ne_nil Υ hu₀ hv₀ 2) (wordGV_ne_nil Υ hu₀ hv₀ 2) := by
  refine ⟨by simp, by simp, by decide, fun _ ↦ rfl, by decide, fun h ↦ ?_⟩
  have h1 := congrFun h 1
  have hlhs :
      sigmaSeq (seqG ([0] : List (ZMod 2)) [1] (fun _ ↦ true) (by simp) (by simp)) 1 = 0 := by
    have h0 : seqG ([0] : List (ZMod 2)) [1] (fun _ ↦ true) (by simp) (by simp) 0 = 0 := by
      rw [seqG_eq_getElem_wordGU _ _ _ (n := 0) (by simp)]; rfl
    simp [sigmaSeq, h0]
  have hrhs :
      seqG (wordGU ([0] : List (ZMod 2)) [1] (fun _ ↦ true) 2)
          (wordGV ([0] : List (ZMod 2)) [1] (fun _ ↦ true) 2) (fun _ ↦ true)
          (wordGU_ne_nil _ (by simp) (by simp) 2)
          (wordGV_ne_nil _ (by simp) (by simp) 2) 1 = 1 := by
    rw [seqG_eq_getElem_wordGU _ _ _ (n := 0) (by decide)]; decide
  rw [hlhs] at h1
  exact zero_ne_one (h1.trans hrhs)

/-- Telescoping parity lemma: for any `n`-periodic binary sequence `ε : ℕ → ZMod 2`, the number of
transitions `j < n` where `ε j ≠ ε (j + 1)` is even. -/
theorem even_card_filter_ne_succ_of_periodic {ε : ℕ → ZMod 2} {n : ℕ}
    (hper : Function.Periodic ε n) :
    Even ((Finset.range n).filter (fun j ↦ decide (ε j ≠ ε (j + 1)))).card := by
  rw [← ZMod.natCast_eq_zero_iff_even]
  have htel : ∀ m : ℕ,
      (((Finset.range m).filter (fun j ↦ decide (ε j ≠ ε (j + 1)))).card : ZMod 2) =
        ε m - ε 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hne : ε m ≠ ε (m + 1)
      · have hdiff : ε (m + 1) - ε m = 1 := by
          rcases zmod_two_eq_zero_or_one (ε m) with h1 | h1 <;>
            rcases zmod_two_eq_zero_or_one (ε (m + 1)) with h2 | h2
          · exfalso; exact hne (h1.trans h2.symm)
          · rw [h1, h2]; decide
          · rw [h1, h2]; decide
          · exfalso; exact hne (h1.trans h2.symm)
        have hnotMem : m ∉ (Finset.range m).filter (fun j ↦ decide (ε j ≠ ε (j + 1))) := by simp
        simp only [decide_eq_true hne, ↓reduceIte, Finset.card_insert_of_notMem hnotMem,
          Nat.cast_add, Nat.cast_one, ih, ← hdiff]
        ring
      · push Not at hne
        have hf : decide (ε m ≠ ε (m + 1)) = false := by simp [hne]
        simp only [hf, Bool.false_eq_true, ↓reduceIte]; rw [ih, hne]
  have hn0 : ε n = ε 0 := by simpa using hper 0
  rw [htel n, sub_eq_zero.mpr hn0]

/-- Iterating `sigmaSeq` `m` times on any sequence in $\mathcal{G}$ yields a sequence in
$\mathcal{G}$ controlled by `fun j ↦ Υ (2 * m + j)`. -/
theorem iterate_sigmaSeq_seqG {u₀ v₀ : List (ZMod 2)} (Υ : ℕ → Bool) (hu₀ : u₀ ≠ [])
    (hv₀ : v₀ ≠ []) (m : ℕ) :
    ∃ (u'₀ v'₀ : List (ZMod 2)) (hu'₀ : u'₀ ≠ []) (hv'₀ : v'₀ ≠ []),
      (sigmaSeq^[m]) (seqG u₀ v₀ Υ hu₀ hv₀) =
        seqG u'₀ v'₀ (fun j ↦ Υ (2 * m + j)) hu'₀ hv'₀ := by
  induction m with
  | zero => exact ⟨u₀, v₀, hu₀, hv₀, by simp⟩
  | succ m ih =>
    rcases ih with ⟨u'₀, v'₀, hu'₀, hv'₀, hm⟩
    let Υm : ℕ → Bool := fun j ↦ Υ (2 * m + j)
    have hshift : (fun k ↦ Υm (2 + k)) = fun j ↦ Υ (2 * (m + 1) + j) := by
      funext j; dsimp only [Υm]; ring_nf
    refine ⟨(sigmaWord (wordGU u'₀ v'₀ Υm 2)).dropLast,
      (sigmaWord (wordGV u'₀ v'₀ Υm 2)).dropLast,
      dropLast_sigmaWord_ne_nil (wordGU_ne_nil Υm hu'₀ hv'₀ 2),
      dropLast_sigmaWord_ne_nil (wordGV_ne_nil Υm hu'₀ hv'₀ 2), ?_⟩
    rw [Function.iterate_succ_apply', hm, sigmaSeq_seqG Υm hu'₀ hv'₀]
    funext i; simp only [hshift]

/-- Iterated-sum membership theorem: for every `W₀ : List (ZMod 2)`, every `n`-periodic sequence
`ε : ℕ → ZMod 2`, and every `k ≥ 1`, `(sigmaSeq^[k]) (seqP W₀ ε)` belongs to $\mathcal{G}$ with
`n`-periodic control `Υ` having an even number of `true` entries in `Finset.range n`. -/
theorem exists_seqG_eq_iterate_sigmaSeq_seqP (W₀ : List (ZMod 2)) {ε : ℕ → ZMod 2} {n : ℕ}
    (hper : Function.Periodic ε n) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (u₀ v₀ : List (ZMod 2)) (hu₀ : u₀ ≠ []) (hv₀ : v₀ ≠ []) (Υ : ℕ → Bool),
      Function.Periodic Υ n ∧
        Even ((Finset.range n).filter (fun i ↦ Υ i)).card ∧
        (sigmaSeq^[k]) (seqP W₀ ε) = seqG u₀ v₀ Υ hu₀ hv₀ := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  let Υ₀ : ℕ → Bool := fun j ↦ decide (ε j ≠ ε (j + 1))
  have hper₀ : Function.Periodic Υ₀ n := fun j ↦ by
    have hj1 : ε (j + 1 + n) = ε (j + 1) := hper (j + 1)
    simp only [Υ₀, hper j]; rw [show j + n + 1 = j + 1 + n by omega, hj1]
  have heven₀ : Even ((Finset.range n).filter (fun i ↦ Υ₀ i)).card :=
    even_card_filter_ne_succ_of_periodic hper
  have hne2 : negWord (sigmaWord (wordP W₀ ε 1)) ≠ [] := by simp [sigmaWord_ne_nil]
  have hstep1 : (sigmaSeq^[m + 1]) (seqP W₀ ε) =
      (sigmaSeq^[m])
        (seqG (sigmaWord (wordP W₀ ε 1)) (negWord (sigmaWord (wordP W₀ ε 1))) Υ₀
          (sigmaWord_ne_nil _) hne2) := by
    rw [Function.iterate_succ_apply, sigmaSeq_seqP]
  rcases iterate_sigmaSeq_seqG Υ₀ (sigmaWord_ne_nil (wordP W₀ ε 1)) hne2 m with
    ⟨u'₀, v'₀, hu'₀, hv'₀, hm⟩
  refine ⟨u'₀, v'₀, hu'₀, hv'₀, fun j ↦ Υ₀ (2 * m + j), fun j ↦ ?_, ?_, hstep1.trans hm⟩
  · simpa [Nat.add_assoc] using hper₀ (2 * m + j)
  · rw [card_filter_range_periodic_shift hper₀ (2 * m)]; exact heven₀

/-- For every binary sequence $\mathbf{u} \in \mathcal{P}$ and every $k \ge 1$, the iterated
modulo-$2$ prefix sum $\sigma^k(\mathbf{u})$ belongs to $\mathcal{G}$. -/
theorem iterate_sigmaSeq_mem_familyG_of_mem_familyP {u : ℕ → ZMod 2} (hu : u ∈ familyP (ZMod 2))
    {k : ℕ} (hk : 1 ≤ k) : (sigmaSeq^[k]) u ∈ familyG (ZMod 2) := by
  rcases hu with ⟨W₀, ε, n, hn, hper, rfl⟩
  rcases exists_seqG_eq_iterate_sigmaSeq_seqP W₀ hper hk with
    ⟨u₀, v₀, hu₀, hv₀, Υ, hperΥ, _, heq⟩
  exact ⟨u₀, v₀, hu₀, hv₀, Υ, n, hn, hperΥ, heq⟩

end Papers.arxiv_2301_09958
