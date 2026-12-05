module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, Anatoly Zavyalov,
   "Transduction of Automatic Sequences and Applications", arXiv:2303.15203 (v1),
   https://arxiv.org/abs/2303.15203v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.AutomaticSequence.Transducer
public import PaperLib.Data.Nat.Zeckendorf
public import Mathlib.Data.Nat.Digits.Defs
public import TauCeti.Computability.DFAO

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Digits.Lemmas
import Papers.arxiv_2303_15203.Dekking
import TauCeti.Computability.AutomaticSequence.ReadingDirection
import TauCeti.Data.Nat.Digits

/-!
# Partial DFAOs, Generalized Numeration Systems, and Fibonacci-Thue-Morse Transduction

This module formalizes Section 6.1 (and Appendix `XOR.txt`) of Jeffrey Shallit and Anatoly
Zavyalov, *Transduction of Automatic Sequences and Applications* (`arXiv:2303.15203v1`), under
standard Lean axioms:

- **Partial DFAOs & completion**: `PartialDFAO`, its dead-state completion `extendPartialDFAO`
  (`M'`), and the padded transducer extension `extendTransducer` (`T'`).
- **Generalized numeration systems & padding theorems**: `NumerationSystem`,
  `thm_sequencePadMatches` (`thm:sequencePadMatches`), `lem_yIsXWithPad` (`lem:yIsXWithPad`),
  `thm_transducedSequencePadMatches` (`thm:transducedSequencePadMatches`), and the generalized
  automaticity closure corollary `cor_isNumAutomatic_transduce` via `thm_automaticTransduce` and
  dead-state trimming `trimPartialDFAO`.
- **Fibonacci-Thue-Morse & XOR example**: `zeckendorfNumeration`, `ftm`, `ftmPartialDFAO`
  (`FTM`), `ftmDetDFAO` (`FTMdet`), `xorTransducer` (`XOR`), `xorDetTransducer` (`XORdet`),
  `ftmXorPartialDFAO` (`FTMXOR`), full correctness for all `n, m : ℕ`, and verification of the
  table for `m = 0, ..., 16`.
-/

@[expose] public section

namespace Nat

/-- Number of `1`-bits (summands) in the Zeckendorf representation of `n`. -/
def zeckendorfDigitSum (n : ℕ) : ℕ := n.zeckendorf.length

/-- Definitional unfolding of `Nat.zeckendorfDigitSum`. -/
theorem zeckendorfDigitSum_def (n : ℕ) : Nat.zeckendorfDigitSum n = n.zeckendorf.length := rfl

@[simp] private theorem zeckendorfDigitSum_zero : Nat.zeckendorfDigitSum 0 = 0 := by
  simp [zeckendorfDigitSum_def]

/-- Digit sum of a valid Zeckendorf sum equals the length of its index list. -/
theorem zeckendorfDigitSum_sum_fib_of_isZeckendorfRep {l : List ℕ} (hl : l.IsZeckendorfRep) :
    Nat.zeckendorfDigitSum (l.map Nat.fib).sum = l.length := by
  rw [zeckendorfDigitSum_def, Nat.zeckendorf_sum_fib hl]

/-- `k`-th Zeckendorf digit of `n`: `1` if `k ∈ n.zeckendorf` and `0` otherwise. -/
def zeckendorfDigit (n k : ℕ) : ℕ := if k ∈ n.zeckendorf then 1 else 0

/-- Definitional unfolding of `Nat.zeckendorfDigit`. -/
theorem zeckendorfDigit_def (n k : ℕ) :
    Nat.zeckendorfDigit n k = if k ∈ n.zeckendorf then 1 else 0 := rfl

/-- Every Zeckendorf digit is `0` or `1`. -/
theorem zeckendorfDigit_eq_zero_or_one (n k : ℕ) :
    Nat.zeckendorfDigit n k = 0 ∨ Nat.zeckendorfDigit n k = 1 := by
  rw [zeckendorfDigit_def]; split_ifs <;> simp

/-- Every Zeckendorf digit is `< 2`. -/
theorem zeckendorfDigit_lt_two (n k : ℕ) : Nat.zeckendorfDigit n k < 2 := by
  rw [zeckendorfDigit_def]; split_ifs <;> decide

/-- `Nat.zeckendorfDigit n k = 1 ↔ k ∈ n.zeckendorf`. -/
theorem zeckendorfDigit_eq_one_iff {n k : ℕ} :
    Nat.zeckendorfDigit n k = 1 ↔ k ∈ n.zeckendorf := by
  rw [zeckendorfDigit_def]; split_ifs <;> simp_all

/-- `Nat.zeckendorfDigit n k = 0 ↔ k ∉ n.zeckendorf`. -/
theorem zeckendorfDigit_eq_zero_iff {n k : ℕ} :
    Nat.zeckendorfDigit n k = 0 ↔ k ∉ n.zeckendorf := by
  rw [zeckendorfDigit_def]; split_ifs <;> simp_all

/-- Zeckendorf digit of a valid Zeckendorf sum `(l.map Nat.fib).sum`. -/
theorem zeckendorfDigit_sum_fib_of_isZeckendorfRep {l : List ℕ} (hl : l.IsZeckendorfRep) (k : ℕ) :
    Nat.zeckendorfDigit (l.map Nat.fib).sum k = if k ∈ l then 1 else 0 := by
  rw [zeckendorfDigit_def, Nat.zeckendorf_sum_fib hl]

end Nat

namespace Papers.arxiv_2303_15203

open PaperLib TauCeti Computability

/-! ### Partial DFAOs, completions, and transducer extensions -/

section PartialAutomata

/-- A partial deterministic finite automaton with output (DFAO), where each state-input pair
has at most one outgoing transition (`step : σ → α → Option σ`). -/
@[ext]
structure PartialDFAO (α : Type*) (σ : Type*) (Δ : Type*) where
  /-- Partial transition function (`none` indicates an undefined transition). -/
  step : σ → α → Option σ
  /-- Initial state of the automaton. -/
  start : σ
  /-- Output symbol attached to each state. -/
  output : σ → Δ

namespace PartialDFAO

variable {α σ Δ : Type*}

/-- State reached by running `M` from `s` on `w`, returning `none` if any step is undefined. -/
def evalFrom (M : PartialDFAO α σ Δ) (s : σ) : List α → Option σ
  | [] => some s
  | a :: w => (M.step s a).bind fun s' ↦ M.evalFrom s' w

/-- Evaluating `M` from `s` on `[]` returns `some s`. -/
@[simp, grind =]
theorem evalFrom_nil (M : PartialDFAO α σ Δ) (s : σ) : M.evalFrom s [] = some s := rfl

/-- Evaluating `M` from `s` on `a :: w` steps on `a` and continues on `w`. -/
@[simp, grind =]
theorem evalFrom_cons (M : PartialDFAO α σ Δ) (s : σ) (a : α) (w : List α) :
    M.evalFrom s (a :: w) = (M.step s a).bind fun s' ↦ M.evalFrom s' w := rfl

/-- Evaluating `M` from `s` on `[a]` equals `M.step s a`. -/
theorem evalFrom_singleton (M : PartialDFAO α σ Δ) (s : σ) (a : α) :
    M.evalFrom s [a] = M.step s a := by
  rw [evalFrom_cons]; cases M.step s a <;> rfl

/-- Evaluating `M` from `s` on `u ++ v` composes `evalFrom s u` with `evalFrom · v`. -/
@[simp, grind =]
theorem evalFrom_append (M : PartialDFAO α σ Δ) (s : σ) (u v : List α) :
    M.evalFrom s (u ++ v) = (M.evalFrom s u).bind fun s' ↦ M.evalFrom s' v := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih =>
    simp only [List.cons_append, evalFrom_cons]
    cases M.step s a with | none => rfl | some s' => exact ih s'

/-- State reached by running `M` from `M.start` on `w`. -/
def eval (M : PartialDFAO α σ Δ) (w : List α) : Option σ := M.evalFrom M.start w

/-- Definitional unfolding of `PartialDFAO.eval`. -/
theorem eval_def (M : PartialDFAO α σ Δ) (w : List α) : M.eval w = M.evalFrom M.start w := rfl

/-- Evaluating `M` on `[]` returns `some M.start`. -/
@[simp, grind =]
theorem eval_nil (M : PartialDFAO α σ Δ) : M.eval [] = some M.start := rfl

/-- Evaluating `M` on `u ++ v` factors through `M.eval u`. -/
@[simp, grind =]
theorem eval_append (M : PartialDFAO α σ Δ) (u v : List α) :
    M.eval (u ++ v) = (M.eval u).bind fun s' ↦ M.evalFrom s' v :=
  M.evalFrom_append M.start u v

/-- Evaluating `M` on `u ++ [a]` steps after `M.eval u`. -/
theorem eval_append_singleton (M : PartialDFAO α σ Δ) (u : List α) (a : α) :
    M.eval (u ++ [a]) = (M.eval u).bind fun s' ↦ M.step s' a := by simp

/-- If `M.eval (u ++ v)` is defined, then `M.eval u` is also defined. -/
theorem eval_prefix_isSome (M : PartialDFAO α σ Δ) {u v : List α}
    (h : (M.eval (u ++ v)).isSome) : (M.eval u).isSome := by
  rw [eval_append] at h; cases hu : M.eval u <;> simp_all

/-- Partial output of `M` on `w` (`none` if `M.eval w = none`). -/
def computeOpt (M : PartialDFAO α σ Δ) (w : List α) : Option Δ := (M.eval w).map M.output

/-- Definitional unfolding of `PartialDFAO.computeOpt`. -/
theorem computeOpt_def (M : PartialDFAO α σ Δ) (w : List α) :
    M.computeOpt w = (M.eval w).map M.output := rfl

end PartialDFAO

/-- Completion `M'` of `M`, adding dead state `none` (`q_#`) with output `none` (`#`) for all
undefined transitions (`arxiv2.tex`, L1000–1013). -/
def extendPartialDFAO {α σ Δ : Type*} (M : PartialDFAO α σ Δ) :
    DFAO α (Option σ) (Option Δ) where
  step q? a := q?.bind (M.step · a)
  start := some M.start
  output q? := q?.map M.output

/-- Evaluating `extendPartialDFAO M` from the dead state `none` always returns `none`. -/
@[simp, grind =]
theorem evalFrom_extendPartialDFAO_none {α σ Δ : Type*} (M : PartialDFAO α σ Δ)
    (w : List α) : (extendPartialDFAO M).evalFrom none w = none := by
  induction w with
  | nil => simp [DFAO.evalFrom_nil]
  | cons a w ih => rw [DFAO.evalFrom_cons]; exact ih

/-- Evaluating `extendPartialDFAO M` from `some q` coincides with `M.evalFrom q`. -/
@[simp, grind =]
theorem evalFrom_extendPartialDFAO_some {α σ Δ : Type*} (M : PartialDFAO α σ Δ)
    (q : σ) (w : List α) : (extendPartialDFAO M).evalFrom (some q) w = M.evalFrom q w := by
  induction w generalizing q with
  | nil => simp [DFAO.evalFrom_nil]
  | cons a w ih =>
    rw [DFAO.evalFrom_cons, PartialDFAO.evalFrom_cons]
    change (extendPartialDFAO M).evalFrom (M.step q a) w = _
    cases M.step q a with | none => simp | some q' => exact ih q'

/-- Evaluating `extendPartialDFAO M` on `w` coincides with `M.eval w`. -/
@[simp, grind =]
theorem eval_extendPartialDFAO {α σ Δ : Type*} (M : PartialDFAO α σ Δ) (w : List α) :
    (extendPartialDFAO M).eval w = M.eval w := by
  rw [DFAO.eval_eq_evalFrom]; exact evalFrom_extendPartialDFAO_some M M.start w

/-- Output of `extendPartialDFAO M` on `w` equals `M.computeOpt w`. -/
theorem output_eval_extendPartialDFAO {α σ Δ : Type*} (M : PartialDFAO α σ Δ) (w : List α) :
    (extendPartialDFAO M).output ((extendPartialDFAO M).eval w) = M.computeOpt w := by
  rw [eval_extendPartialDFAO]; rfl

/-- Extension `T'` of a `1`-uniform transducer `T` to `Option Δ → Option Γ`, idling and
emitting `none` (`#`) on `none` (`arxiv2.tex`, L1053–1066). -/
def extendTransducer {V Δ Γ : Type*} (T : UniformTransducer V Δ Γ) :
    UniformTransducer V (Option Δ) (Option Γ) where
  step v | none => v | some a => T.step v a
  start := T.start
  output v | none => none | some a => some (T.output v a)

/-- Running `extendTransducer T` on `w : List (Option Δ)` equals `T.evalFrom v (w.filterMap id)`.
-/
@[simp]
theorem evalFrom_extendTransducer_eq_evalFrom_filterMap {V Δ Γ : Type*}
    (T : UniformTransducer V Δ Γ) (v : V) (w : List (Option Δ)) :
    (extendTransducer T).evalFrom v w = T.evalFrom v (w.filterMap id) := by
  induction w generalizing v with
  | nil => rfl
  | cons a? w ih =>
    cases a? <;> rw [UniformTransducer.evalFrom_cons, List.filterMap_cons] <;> exact ih _

/-- Running `extendTransducer T` from `T.start` on `w` equals `T.eval (w.filterMap id)`. -/
@[simp]
theorem eval_extendTransducer_eq_eval_filterMap {V Δ Γ : Type*}
    (T : UniformTransducer V Δ Γ) (w : List (Option Δ)) :
    (extendTransducer T).eval w = T.eval (w.filterMap id) :=
  evalFrom_extendTransducer_eq_evalFrom_filterMap T T.start w

end PartialAutomata

/-! ### Generalized numeration systems and padding theorems -/

section GeneralizedNumeration

/-- Canonical most-significant-digit-first base-`k` digit list of `n` (`[]` for `0`). -/
def baseMsdDigits (k : ℕ) [NeZero k] (n : ℕ) : List (Fin k) :=
  ((Nat.digits k n).map (Fin.ofNat k)).reverse

/-- Definitional unfolding of `baseMsdDigits`. -/
theorem baseMsdDigits_def (k : ℕ) [NeZero k] (n : ℕ) :
    baseMsdDigits k n = ((Nat.digits k n).map (Fin.ofNat k)).reverse := rfl

/-- Base-`k` msd representation of `0` is empty. -/
@[simp, grind =]
theorem baseMsdDigits_zero (k : ℕ) [NeZero k] : baseMsdDigits k 0 = [] := by
  simp [baseMsdDigits_def]

/-- Evaluating `baseMsdDigits k n` in base `k` (`2 ≤ k`) recovers `n`. -/
@[simp]
theorem ofDigits_baseMsdDigits_reverse {k : ℕ} [NeZero k] (hk : 2 ≤ k) (n : ℕ) :
    Nat.ofDigits k ((baseMsdDigits k n).map Fin.val).reverse = n := by
  rw [baseMsdDigits_def, ← List.map_reverse, List.reverse_reverse,
    Nat.map_val_map_ofNat_digits hk, Nat.ofDigits_digits]

/-- For `2 ≤ k` and `m ≠ 0`, `baseMsdDigits k m` has a nonzero leading digit. -/
theorem baseMsdDigits_head?_ne_zero {k m : ℕ} [NeZero k] (hk : 2 ≤ k) (hm : m ≠ 0) :
    (baseMsdDigits k m).head? ≠ some 0 := by
  have hne : Nat.digits k m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm
  have hget := Nat.getLast_digit_ne_zero k hm
  rw [baseMsdDigits_def]
  cases hrev : ((Nat.digits k m).map (Fin.ofNat k)).reverse with
  | nil => have := congrArg List.length hrev; simp [Nat.digits_eq_nil_iff_eq_zero, hm] at this
  | cons d tl =>
    have h0 : ((Nat.digits k m).map (Fin.ofNat k)).reverse.head? = some d := by rw [hrev]; rfl
    rw [List.head?_reverse, List.getLast?_eq_some_getLast (by simp [hne]), List.getLast_map] at h0
    intro hd0
    have hval := congrArg Fin.val ((Option.some.inj hd0).symm.trans (Option.some.inj h0).symm)
    simp only [Fin.val_zero, Fin.val_ofNat,
      Nat.mod_eq_of_lt (Nat.digits_lt_base hk (List.getLast_mem hne))] at hval
    exact hget hval.symm

/-- Any word `w : List (Fin k)` that is empty or has nonzero leading digit equals
`baseMsdDigits k (Nat.ofDigits k (w.map Fin.val).reverse)`. -/
theorem baseMsdDigits_ofDigits_reverse_eq {k : ℕ} [NeZero k] (hk : 2 ≤ k) {w : List (Fin k)}
    (hw : w = [] ∨ w.head? ≠ some 0) :
    baseMsdDigits k (Nat.ofDigits k (w.map Fin.val).reverse) = w := by
  rcases eq_or_ne w [] with rfl | hne
  · simp
  · have hrev_ne : (w.map Fin.val).reverse ≠ [] := by simpa using hne
    have hlast : (w.map Fin.val).reverse.getLast hrev_ne ≠ 0 := by
      have hhead : w.head hne ≠ 0 := fun h0 ↦ hw.resolve_left hne (by
        rw [List.head?_eq_some_head hne, h0])
      have hgetLast : (w.map Fin.val).reverse.getLast hrev_ne = (w.head hne).val := by
        cases w with | nil => contradiction | cons d tl => simp
      exact hgetLast ▸ Fin.val_ne_of_ne hhead
    have hlt : ∀ d ∈ (w.map Fin.val).reverse, d < k := fun d hd ↦ by
      rw [List.mem_reverse, List.mem_map] at hd; obtain ⟨x, _, rfl⟩ := hd; exact x.isLt
    rw [baseMsdDigits_def, Nat.digits_ofDigits k (by omega) _ hlt (fun _ ↦ hlast),
      List.map_reverse, List.reverse_reverse, List.map_map]
    conv_rhs => rw [← List.map_id w]
    exact List.map_congr_left fun x _ ↦
      (Fin.ofNat_eq_cast k x.val).trans (Fin.cast_val_eq_self x)

/-- An abstract most-significant-digit-first numeration system `𝒩` over `{0, ..., k - 1}`. -/
structure NumerationSystem (k : ℕ) [NeZero k] where
  /-- Canonical msd representation `[n]_𝒩` over `Fin k`. -/
  repr : ℕ → List (Fin k)
  /-- Zero is represented by the empty word. -/
  repr_zero : repr 0 = []
  /-- Positive integers have no leading zero digit. -/
  head?_ne_zero : ∀ {n : ℕ}, 0 < n → (repr n).head? ≠ some 0
  /-- Interpreting `[n]_𝒩` in base `k` is strictly increasing in `n`. -/
  baseVal_strictMono : StrictMono (fun n ↦ Nat.ofDigits k ((repr n).map Fin.val).reverse)

namespace NumerationSystem

/-- Base-`k` value obtained by reading `[n]_𝒩` as an integer in base `k`. -/
def baseVal {k : ℕ} [NeZero k] (𝒩 : NumerationSystem k) (n : ℕ) : ℕ :=
  Nat.ofDigits k ((𝒩.repr n).map Fin.val).reverse

/-- Base-`k` value of `[0]_𝒩` is `0`. -/
@[simp, grind =]
theorem baseVal_zero {k : ℕ} [NeZero k] (𝒩 : NumerationSystem k) : 𝒩.baseVal 0 = 0 := by
  simp [baseVal, 𝒩.repr_zero]

/-- Injectivity of `𝒩.baseVal`. -/
theorem baseVal_injective {k : ℕ} [NeZero k] (𝒩 : NumerationSystem k) :
    Function.Injective 𝒩.baseVal := 𝒩.baseVal_strictMono.injective

/-- Order equivalence for `𝒩.baseVal`. -/
@[simp]
theorem baseVal_lt_iff {k : ℕ} [NeZero k] (𝒩 : NumerationSystem k) {a b : ℕ} :
    𝒩.baseVal a < 𝒩.baseVal b ↔ a < b := 𝒩.baseVal_strictMono.lt_iff_lt

/-- Every numeration system `𝒩 : NumerationSystem k` has radix `2 ≤ k`. -/
theorem two_le_base {k : ℕ} [NeZero k] (𝒩 : NumerationSystem k) : 2 ≤ k := by
  have h01 : 𝒩.baseVal 0 < 𝒩.baseVal 1 := 𝒩.baseVal_strictMono Nat.zero_lt_one
  rw [𝒩.baseVal_zero] at h01
  cases hr : 𝒩.repr 1 with
  | nil => simp [baseVal, hr] at h01
  | cons d tl =>
    have hd0 : d ≠ 0 := fun h0 ↦ 𝒩.head?_ne_zero Nat.zero_lt_one (by simp [hr, h0])
    have := Fin.val_ne_of_ne hd0; have := d.isLt; omega

/-- Equivalence `[n]_𝒩 = [m]_k ↔ 𝒩.baseVal n = m`. -/
theorem repr_eq_baseMsdDigits_iff {k : ℕ} [NeZero k] (𝒩 : NumerationSystem k) (n m : ℕ) :
    𝒩.repr n = baseMsdDigits k m ↔ 𝒩.baseVal n = m := by
  have hk := 𝒩.two_le_base
  constructor
  · intro h; rw [baseVal, h, ofDigits_baseMsdDigits_reverse hk]
  · intro h; subst h; rw [baseVal]
    refine (baseMsdDigits_ofDigits_reverse_eq hk ?_).symm
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Or.inl 𝒩.repr_zero
    · exact Or.inr (𝒩.head?_ne_zero hn)

/-- `[n]_𝒩` equals `baseMsdDigits k (𝒩.baseVal n)`. -/
theorem repr_eq_baseMsdDigits_baseVal {k : ℕ} [NeZero k] (𝒩 : NumerationSystem k) (n : ℕ) :
    𝒩.repr n = baseMsdDigits k (𝒩.baseVal n) :=
  (𝒩.repr_eq_baseMsdDigits_iff n (𝒩.baseVal n)).mpr rfl

end NumerationSystem

/-- A partial DFAO `M` computes `x` in `𝒩` when `M.computeOpt (𝒩.repr n) = some (x n)` for
all `n` and `M.eval (baseMsdDigits k m) = none` whenever `m` is not a `𝒩.baseVal n`. -/
def PartialDFAO.Computes {k : ℕ} [NeZero k] {σ Δ : Type*} (M : PartialDFAO (Fin k) σ Δ)
    (𝒩 : NumerationSystem k) (x : ℕ → Δ) : Prop :=
  (∀ n : ℕ, M.computeOpt (𝒩.repr n) = some (x n)) ∧
    (∀ m : ℕ, (¬ ∃ n : ℕ, 𝒩.baseVal n = m) → M.eval (baseMsdDigits k m) = none)

/-- Sequence `y : ℕ → Option Δ` computed in base `k` by `extendPartialDFAO M`. -/
def extendedSeq {k : ℕ} [NeZero k] {σ Δ : Type*} (M : PartialDFAO (Fin k) σ Δ) (m : ℕ) :
    Option Δ :=
  (extendPartialDFAO M).output ((extendPartialDFAO M).eval (baseMsdDigits k m))

/-- `extendedSeq M m` simplifies to `M.computeOpt (baseMsdDigits k m)`. -/
@[simp]
theorem extendedSeq_eq_computeOpt {k : ℕ} [NeZero k] {σ Δ : Type*}
    (M : PartialDFAO (Fin k) σ Δ) (m : ℕ) :
    extendedSeq M m = M.computeOpt (baseMsdDigits k m) :=
  output_eval_extendPartialDFAO M (baseMsdDigits k m)

/-- When `M` is finite-state, `extendedSeq M` is `k`-automatic. -/
theorem isAutomatic_extendedSeq {k : ℕ} [NeZero k] {σ : Type*} [Finite σ] {Δ : Type*}
    (M : PartialDFAO (Fin k) σ Δ) : TauCeti.IsAutomatic k (extendedSeq M) := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Option σ)
  exact TauCeti.isAutomatic_iff_exists_dfao_reverse.mpr
    ⟨Fin m, inferInstance, DFAO.reindex e (extendPartialDFAO M), fun n ↦ by
      simp [extendedSeq, baseMsdDigits_def]⟩

/-- **Theorem (`thm:sequencePadMatches`, valid case)**: if `[n]_𝒩 = [m]_k`, `y_m = some (x_n)`. -/
theorem thm_sequencePadMatches_eq_some {k : ℕ} [NeZero k] {σ Δ : Type*}
    {M : PartialDFAO (Fin k) σ Δ} {𝒩 : NumerationSystem k} {x : ℕ → Δ}
    (hM : M.Computes 𝒩 x) {n m : ℕ} (hnm : 𝒩.repr n = baseMsdDigits k m) :
    extendedSeq M m = some (x n) := by
  rw [extendedSeq_eq_computeOpt, ← hnm]; exact hM.1 n

/-- **Theorem (`thm:sequencePadMatches`, invalid case)**: if no `n` has `[n]_𝒩 = [m]_k`,
`y_m = none` (`#`). -/
theorem thm_sequencePadMatches_eq_none {k : ℕ} [NeZero k] {σ Δ : Type*}
    {M : PartialDFAO (Fin k) σ Δ} {𝒩 : NumerationSystem k} {x : ℕ → Δ}
    (hM : M.Computes 𝒩 x) {m : ℕ} (hm : ¬ ∃ n : ℕ, 𝒩.repr n = baseMsdDigits k m) :
    extendedSeq M m = none := by
  have hm' : ¬ ∃ n : ℕ, 𝒩.baseVal n = m := fun ⟨n, hn⟩ ↦
    hm ⟨n, (𝒩.repr_eq_baseMsdDigits_iff n m).mpr hn⟩
  rw [extendedSeq_eq_computeOpt, PartialDFAO.computeOpt_def, hM.2 m hm', Option.map_none]

/-- **Theorem (`thm:sequencePadMatches`)**: `y_m = some (x_n)` if `[n]_𝒩 = [m]_k`, and `none`
otherwise. -/
theorem thm_sequencePadMatches {k : ℕ} [NeZero k] {σ Δ : Type*} {M : PartialDFAO (Fin k) σ Δ}
    {𝒩 : NumerationSystem k} {x : ℕ → Δ} (hM : M.Computes 𝒩 x) (m : ℕ) :
    (∀ n : ℕ, 𝒩.repr n = baseMsdDigits k m → extendedSeq M m = some (x n)) ∧
      ((¬ ∃ n : ℕ, 𝒩.repr n = baseMsdDigits k m) → extendedSeq M m = none) :=
  ⟨fun _ hnm ↦ thm_sequencePadMatches_eq_some hM hnm,
    fun hm ↦ thm_sequencePadMatches_eq_none hM hm⟩

private theorem map_range_prefix_yIsXWithPad {k : ℕ} [NeZero k] {σ Δ : Type*}
    {M : PartialDFAO (Fin k) σ Δ} {𝒩 : NumerationSystem k} {x : ℕ → Δ}
    (hM : M.Computes 𝒩 x) (n : ℕ) :
    let s : ℕ → List (Option Δ) :=
      fun i ↦ if i = 0 then [] else List.replicate (𝒩.baseVal i - 𝒩.baseVal (i - 1) - 1) none
    (∀ i, ∀ a ∈ s i, a = none) ∧
      (List.range (𝒩.baseVal n)).map (extendedSeq M) =
        ((List.range n).flatMap fun i ↦ s i ++ [some (x i)]) ++ s n := by
  let s : ℕ → List (Option Δ) :=
    fun i ↦ if i = 0 then [] else List.replicate (𝒩.baseVal i - 𝒩.baseVal (i - 1) - 1) none
  refine ⟨fun i a ha ↦ ?_, ?_⟩
  · dsimp [s] at ha; split_ifs at ha
    · cases ha
    · exact List.eq_of_mem_replicate ha
  · induction n with
    | zero => simp
    | succ n ih =>
      have hlt : 𝒩.baseVal n < 𝒩.baseVal (n + 1) := 𝒩.baseVal_strictMono (Nat.lt_succ_self n)
      have hsplit : List.range (𝒩.baseVal (n + 1)) = List.range (𝒩.baseVal n) ++
          (List.range (𝒩.baseVal (n + 1) - 𝒩.baseVal n)).map (𝒩.baseVal n + ·) := by
        rw [← Nat.add_sub_cancel' hlt.le, List.range_add]; simp
      have hblock : ((List.range (𝒩.baseVal (n + 1) - 𝒩.baseVal n)).map (𝒩.baseVal n + ·)).map
            (extendedSeq M) = some (x n) :: s (n + 1) := by
        rw [show 𝒩.baseVal (n + 1) - 𝒩.baseVal n = 1 + (𝒩.baseVal (n + 1) - 𝒩.baseVal n - 1)
          by omega, List.range_add]
        simp only [List.range_one, Nat.add_zero, List.singleton_append, List.map_cons]
        congr 1
        · exact thm_sequencePadMatches_eq_some hM (𝒩.repr_eq_baseMsdDigits_baseVal n)
        · rw [show s (n + 1) = List.replicate (𝒩.baseVal (n + 1) - 𝒩.baseVal n - 1) none by
            simp [s]]
          refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
          have hj' : j < 𝒩.baseVal (n + 1) - 𝒩.baseVal n - 1 := by simpa using hj
          simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
          refine thm_sequencePadMatches_eq_none hM fun ⟨r, hr⟩ ↦ ?_
          rw [𝒩.repr_eq_baseMsdDigits_iff] at hr
          have h1 : 𝒩.baseVal n < 𝒩.baseVal r := by omega
          have h2 : 𝒩.baseVal r < 𝒩.baseVal (n + 1) := by omega
          rw [𝒩.baseVal_lt_iff] at h1 h2; omega
      rw [hsplit, List.map_append, ih, hblock, List.range_succ, List.flatMap_append,
        List.flatMap_singleton]
      simp only [s, Nat.add_sub_cancel, List.append_assoc, List.cons_append, List.nil_append]

/-- **Lemma (`lem:yIsXWithPad`)**: if `[n]_𝒩 = [m]_k`, then `y_0 ⋯ y_m` decomposes as
`s_0 x_0 s_1 ⋯ s_{n-1} x_{n-1} s_n x_n` where each `s_i` consists exclusively of `none` (`#`). -/
theorem lem_yIsXWithPad {k : ℕ} [NeZero k] {σ Δ : Type*} {M : PartialDFAO (Fin k) σ Δ}
    {𝒩 : NumerationSystem k} {x : ℕ → Δ} (hM : M.Computes 𝒩 x) {n m : ℕ}
    (hnm : 𝒩.repr n = baseMsdDigits k m) :
    ∃ s : ℕ → List (Option Δ),
      (∀ i ≤ n, ∀ a ∈ s i, a = none) ∧
        (List.range (m + 1)).map (extendedSeq M) =
          (List.range (n + 1)).flatMap fun i ↦ s i ++ [some (x i)] := by
  have hm : 𝒩.baseVal n = m := (𝒩.repr_eq_baseMsdDigits_iff n m).mp hnm
  subst hm
  obtain ⟨hs, hpre⟩ := map_range_prefix_yIsXWithPad hM n
  refine ⟨_, fun i _ ↦ hs i, ?_⟩
  rw [List.range_succ, List.map_append, List.map_singleton, hpre,
    thm_sequencePadMatches_eq_some hM (𝒩.repr_eq_baseMsdDigits_baseVal n),
    List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]

/-- Filtering `none` (`#`) out of `y_0 ⋯ y_{m-1}` recovers `x_0 ⋯ x_{n-1}` when
`[n]_𝒩 = [m]_k`. -/
theorem filterMap_map_range_extendedSeq {k : ℕ} [NeZero k] {σ Δ : Type*}
    {M : PartialDFAO (Fin k) σ Δ} {𝒩 : NumerationSystem k} {x : ℕ → Δ}
    (hM : M.Computes 𝒩 x) {n m : ℕ} (hnm : 𝒩.repr n = baseMsdDigits k m) :
    ((List.range m).map (extendedSeq M)).filterMap id = (List.range n).map x := by
  obtain ⟨s, hs, hpad⟩ := lem_yIsXWithPad hM hnm
  have hfn : ∀ l : List (Option Δ), (∀ a ∈ l, a = none) → l.filterMap id = [] := fun l hl ↦ by
    induction l with
    | nil => rfl
    | cons a t ih =>
      obtain rfl : a = none := hl a List.mem_cons_self
      exact ih fun b hb ↦ hl b (List.mem_cons_of_mem _ hb)
  have hflat : ∀ r ≤ n + 1,
      ((List.range r).flatMap fun i ↦ s i ++ [some (x i)]).filterMap id = (List.range r).map x :=
    fun r ↦ by
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.filterMap_append,
          List.filterMap_append, List.map_append, List.map_singleton, ih (by omega),
          hfn _ (hs r (by omega))]
        simp
  have hcon := congrArg (List.filterMap id) hpad
  rw [List.range_succ, List.map_append, List.map_singleton, List.filterMap_append,
    thm_sequencePadMatches_eq_some hM hnm, hflat (n + 1) le_rfl, List.range_succ, List.map_append,
    List.map_singleton] at hcon
  exact List.append_cancel_right hcon

/-- **Theorem (`thm:transducedSequencePadMatches`)**: if `[n]_𝒩 = [m]_k`, then
`T'(y)_m = some (T(x)_n)`. -/
theorem thm_transducedSequencePadMatches {k : ℕ} [NeZero k] {σ V Δ Γ : Type*}
    {M : PartialDFAO (Fin k) σ Δ} {𝒩 : NumerationSystem k} {x : ℕ → Δ}
    (hM : M.Computes 𝒩 x) (T : UniformTransducer V Δ Γ) {n m : ℕ}
    (hnm : 𝒩.repr n = baseMsdDigits k m) :
    (extendTransducer T).transduce (extendedSeq M) m = some (T.transduce x n) := by
  rw [UniformTransducer.transduce_eq_output_eval, eval_extendTransducer_eq_eval_filterMap,
    filterMap_map_range_extendedSeq hM hnm, thm_sequencePadMatches_eq_some hM hnm,
    extendTransducer, UniformTransducer.transduce_eq_output_eval]

/-- **Theorem (`thm:transducedSequencePadMatches`, invalid case)**: if `[m]_k` is not any
`[n]_𝒩`, then `T'(y)_m = none` (`#`). -/
theorem thm_transducedSequencePadMatches_eq_none {k : ℕ} [NeZero k] {σ V Δ Γ : Type*}
    {M : PartialDFAO (Fin k) σ Δ} {𝒩 : NumerationSystem k} {x : ℕ → Δ}
    (hM : M.Computes 𝒩 x) (T : UniformTransducer V Δ Γ) {m : ℕ}
    (hm : ¬ ∃ n : ℕ, 𝒩.repr n = baseMsdDigits k m) :
    (extendTransducer T).transduce (extendedSeq M) m = none := by
  rw [UniformTransducer.transduce_eq_output_eval, thm_sequencePadMatches_eq_none hM hm]; rfl

/-- A sequence `a : ℕ → Δ` is generalized automatic over `𝒩` when some finite-state
`PartialDFAO` computes `a` over `𝒩`. -/
def IsNumAutomatic {k : ℕ} [NeZero k] (𝒩 : NumerationSystem k) {Δ : Type*} (a : ℕ → Δ) :
    Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (M : PartialDFAO (Fin k) σ Δ), M.Computes 𝒩 a

/-- Trimming states with output `none` (`#`) from `D : DFAO α τ (Option Γ)` whose start state
has a defined output (`arxiv2.tex`, L1144). -/
def trimPartialDFAO {α τ Γ : Type*} (D : DFAO α τ (Option Γ))
    (hstart : (D.output D.start).isSome) :
    PartialDFAO α {q : τ // (D.output q).isSome} Γ where
  step q a :=
    if h : (D.output (D.step q.1 a)).isSome then some ⟨D.step q.1 a, h⟩ else none
  start := ⟨D.start, hstart⟩
  output q := (D.output q.1).get q.2

private theorem evalFrom_trimPartialDFAO_of {α τ Γ : Type*}
    (D : DFAO α τ (Option Γ)) (hstart : (D.output D.start).isSome)
    (q : {s : τ // (D.output s).isSome}) (w : List α)
    (hw : ∀ u v : List α, u ++ v = w → (D.output (D.evalFrom q.1 u)).isSome) :
    (trimPartialDFAO D hstart).evalFrom q w =
      some ⟨D.evalFrom q.1 w, hw w [] (List.append_nil w)⟩ := by
  induction w generalizing q with
  | nil => rw [PartialDFAO.evalFrom_nil]; congr 1; exact Subtype.ext (DFAO.evalFrom_nil D q.1).symm
  | cons a w ih =>
    have hstep : (D.output (D.step q.1 a)).isSome := by
      simpa [DFAO.evalFrom_cons, DFAO.evalFrom_nil] using hw [a] w rfl
    have hw' : ∀ u v : List α, u ++ v = w →
        (D.output (D.evalFrom (D.step q.1 a) u)).isSome := fun u v huv ↦ by
      simpa [DFAO.evalFrom_cons] using hw (a :: u) v (by simp [huv])
    rw [PartialDFAO.evalFrom_cons]
    change (if h : (D.output (D.step q.1 a)).isSome then some ⟨D.step q.1 a, h⟩ else none).bind
        (fun s' ↦ (trimPartialDFAO D hstart).evalFrom s' w) = _
    split_ifs
    rw [Option.bind_some, ih ⟨D.step q.1 a, hstep⟩ hw']
    exact congrArg some (Subtype.ext (DFAO.evalFrom_cons D q.1 a w).symm)

private theorem evalFrom_trimPartialDFAO_some {α τ Γ : Type*}
    (D : DFAO α τ (Option Γ)) (hstart : (D.output D.start).isSome)
    {q q' : {s : τ // (D.output s).isSome}} {w : List α}
    (h : (trimPartialDFAO D hstart).evalFrom q w = some q') : q'.1 = D.evalFrom q.1 w := by
  induction w generalizing q with
  | nil =>
    simp only [PartialDFAO.evalFrom_nil, Option.some.injEq] at h; subst h; rw [DFAO.evalFrom_nil]
  | cons a w ih =>
    rw [PartialDFAO.evalFrom_cons] at h
    change (if h' : (D.output (D.step q.1 a)).isSome then some ⟨D.step q.1 a, h'⟩ else none).bind
        (fun s' ↦ (trimPartialDFAO D hstart).evalFrom s' w) = some q' at h
    split_ifs at h with hstep
    · rw [Option.bind_some] at h; simpa [DFAO.evalFrom_cons] using ih h
    · cases h

/-- Removing `none`-output states from a DFAO computing `T'(y)` recovers a `PartialDFAO`
computing `T(a)` over `𝒩`. -/
theorem computes_trimPartialDFAO {k : ℕ} [NeZero k] {σ τ V Δ Γ : Type*}
    {M : PartialDFAO (Fin k) σ Δ} {𝒩 : NumerationSystem k} {a : ℕ → Δ}
    (hM : M.Computes 𝒩 a) (T : UniformTransducer V Δ Γ) (D : DFAO (Fin k) τ (Option Γ))
    (hD : ∀ m : ℕ, D.output (D.eval (baseMsdDigits k m)) =
      (extendTransducer T).transduce (extendedSeq M) m)
    (hstart : (D.output D.start).isSome) :
    (trimPartialDFAO D hstart).Computes 𝒩 (T.transduce a) := by
  have hk := 𝒩.two_le_base
  refine ⟨fun n ↦ ?_, fun m hm ↦ ?_⟩
  · have hpref : ∀ u v : List (Fin k), u ++ v = 𝒩.repr n →
        (D.output (D.evalFrom D.start u)).isSome := fun u v huv ↦ by
      rw [← DFAO.eval_eq_evalFrom]
      have hMu : (M.eval u).isSome := by
        refine M.eval_prefix_isSome (v := v) ?_
        rw [huv]; obtain ⟨q, hq, _⟩ := Option.map_eq_some_iff.mp (hM.1 n); simp [hq]
      have hu_msd : u = [] ∨ u.head? ≠ some 0 := by
        cases hu : u with
        | nil => exact Or.inl rfl
        | cons d tl =>
          refine Or.inr ?_
          have hnpos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
            have : 𝒩.repr n = [] := by rw [h0, 𝒩.repr_zero]
            rw [this] at huv; simp [hu] at huv
          have hhead := 𝒩.head?_ne_zero hnpos
          rw [← huv, hu, List.cons_append, List.head?_cons] at hhead; simpa using hhead
      let m' := Nat.ofDigits k (u.map Fin.val).reverse
      have hm'_eq : baseMsdDigits k m' = u := baseMsdDigits_ofDigits_reverse_eq hk hu_msd
      have hex : ∃ n' : ℕ, 𝒩.baseVal n' = m' := by
        by_contra hnot; have := hM.2 m' hnot; rw [hm'_eq] at this; simp [this] at hMu
      obtain ⟨n', hn'⟩ := hex
      rw [← hm'_eq, hD m',
        thm_transducedSequencePadMatches hM T ((𝒩.repr_eq_baseMsdDigits_iff n' m').mpr hn')]
      rfl
    have heval := evalFrom_trimPartialDFAO_of D hstart ⟨D.start, hstart⟩ (𝒩.repr n) hpref
    change (trimPartialDFAO D hstart).eval (𝒩.repr n) = _ at heval
    rw [PartialDFAO.computeOpt_def, heval, Option.map_some]
    have hval := hD (𝒩.baseVal n)
    rw [← 𝒩.repr_eq_baseMsdDigits_baseVal,
      thm_transducedSequencePadMatches hM T (𝒩.repr_eq_baseMsdDigits_baseVal n)] at hval
    have hev : D.evalFrom D.start (𝒩.repr n) = D.eval (𝒩.repr n) :=
      (DFAO.eval_eq_evalFrom D (𝒩.repr n)).symm
    change Option.some ((D.output (D.evalFrom D.start (𝒩.repr n))).get _) =
      some (T.transduce a n)
    simp [hev, hval]
  · by_contra hne
    obtain ⟨q', hq'⟩ := Option.ne_none_iff_exists'.mp hne
    have hq1 : q'.1 = D.eval (baseMsdDigits k m) := by
      rw [DFAO.eval_eq_evalFrom]; exact evalFrom_trimPartialDFAO_some D hstart hq'
    have hsome : (D.output (D.eval (baseMsdDigits k m))).isSome := hq1 ▸ q'.2
    have hnone : (extendTransducer T).transduce (extendedSeq M) m = none :=
      thm_transducedSequencePadMatches_eq_none hM T fun ⟨n, hn⟩ ↦
        hm ⟨n, (𝒩.repr_eq_baseMsdDigits_iff n m).mp hn⟩
    rw [hD m, hnone] at hsome; cases hsome

/-- **Generalized Automaticity Corollary (`arxiv2.tex`, L1087–1092)**: if `a` is
`𝒩`-automatic and `T` is a finite-state `1`-uniform transducer, then `T.transduce a` is also
`𝒩`-automatic. -/
theorem cor_isNumAutomatic_transduce {k : ℕ} [NeZero k] (𝒩 : NumerationSystem k) {V Δ Γ : Type*}
    [Finite V] (T : UniformTransducer V Δ Γ) {a : ℕ → Δ} (ha : IsNumAutomatic 𝒩 a) :
    IsNumAutomatic 𝒩 (T.transduce a) := by
  obtain ⟨σ, _, M, hM⟩ := ha
  have hz : TauCeti.IsAutomatic k ((extendTransducer T).transduce (extendedSeq M)) :=
    thm_automaticTransduce (extendTransducer T) (isAutomatic_extendedSeq M)
  obtain ⟨τ, _, D, hD⟩ := TauCeti.isAutomatic_iff_exists_dfao_reverse.mp hz
  have hD' : ∀ m : ℕ, D.output (D.eval (baseMsdDigits k m)) =
      (extendTransducer T).transduce (extendedSeq M) m := fun m ↦ by
    simpa [baseMsdDigits_def] using (hD m).symm
  have hstart : (D.output D.start).isSome := by
    have h0 := hD' 0
    have hrep0 : 𝒩.repr 0 = baseMsdDigits k 0 := by rw [𝒩.repr_zero, baseMsdDigits_zero]
    rw [baseMsdDigits_zero, DFAO.eval_nil, thm_transducedSequencePadMatches hM T hrep0] at h0
    simp [h0]
  exact ⟨{q : τ // (D.output q).isSome}, inferInstance, trimPartialDFAO D hstart,
    computes_trimPartialDFAO hM T D hD' hstart⟩

end GeneralizedNumeration

/-! ### Fibonacci-Thue-Morse and XOR transducer application (Example `exm:ftm` & Table L1122–1142)
-/

section FibonacciThueMorse

private local instance instIsTransGapTwo : IsTrans ℕ fun a b ↦ b + 2 ≤ a :=
  ⟨fun _ _ _ _ _ ↦ by omega⟩

/-- Canonical msd Fibonacci (Zeckendorf) representation of `n` over `Fin 2`. -/
def zeckendorfRepr (n : ℕ) : List (Fin 2) :=
  if n = 0 then [] else
    ((List.range (Nat.greatestFib n - 1)).reverse).map
      (fun j ↦ if j + 2 ∈ n.zeckendorf then 1 else 0)

/-- `zeckendorfRepr 0 = []`. -/
@[simp, grind =]
theorem zeckendorfRepr_zero : zeckendorfRepr 0 = [] := rfl

private theorem mem_zeck_lt_gf1 {n i : ℕ} (hi : i ∈ n.zeckendorf) :
    i < Nat.greatestFib n + 1 := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hi
  rw [Nat.zeckendorf_of_pos hn0, List.mem_cons] at hi
  rcases hi with rfl | hi'
  · exact Nat.lt_succ_self _
  · have hpair := (Nat.isZeckendorfRep_zeckendorf n).pairwise_gt
    rw [Nat.zeckendorf_of_pos hn0, List.pairwise_cons] at hpair
    exact (hpair.1 i hi').trans (Nat.lt_succ_self _)

/-- Positive integers have leading digit `1` in `zeckendorfRepr`. -/
theorem zeckendorfRepr_head?_of_pos {n : ℕ} (hn : 0 < n) :
    (zeckendorfRepr n).head? = some 1 := by
  have hg2 : 2 ≤ Nat.greatestFib n := Nat.le_greatestFib.mpr (by rw [Nat.fib_two]; omega)
  have hmem : Nat.greatestFib n ∈ n.zeckendorf := by
    rw [Nat.zeckendorf_of_pos hn]; exact List.mem_cons_self
  rw [zeckendorfRepr, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hn.ne']
  rw [show Nat.greatestFib n - 1 = (Nat.greatestFib n - 2) + 1 by omega, List.range_succ,
    List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
    List.head?_cons, show Nat.greatestFib n - 2 + 2 = Nat.greatestFib n by omega,
    ite_eq_left_iff.mpr fun hnot ↦ absurd hmem hnot]

private theorem zeck_filter_perm (n : ℕ) :
    (((List.range (Nat.greatestFib n - 1)).filter
        (fun j ↦ decide (j + 2 ∈ n.zeckendorf))).map (· + 2)).Perm n.zeckendorf := by
  refine (List.perm_ext_iff_of_nodup ((List.nodup_range.filter _).map fun _ _ h ↦ by omega)
    (Nat.isZeckendorfRep_zeckendorf n).nodup).mpr fun a ↦ ?_
  simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  refine ⟨fun ⟨j, ⟨_, hj⟩, hja⟩ ↦ hja ▸ hj, fun ha ↦ ?_⟩
  have ha2 : 2 ≤ a := (Nat.isZeckendorfRep_zeckendorf n).two_le_of_mem ha
  have hlt := mem_zeck_lt_gf1 ha
  exact ⟨a - 2, ⟨by omega, by simpa [Nat.sub_add_cancel ha2] using ha⟩, Nat.sub_add_cancel ha2⟩

/-- Counting `1`s in `zeckendorfRepr n` recovers `Nat.zeckendorfDigitSum n`. -/
theorem count_one_zeckendorfRepr (n : ℕ) :
    (zeckendorfRepr n).count 1 = Nat.zeckendorfDigitSum n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [zeckendorfRepr, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hn.ne',
      List.map_reverse, List.count_reverse, List.count_eq_countP, List.countP_map,
      List.countP_eq_length_filter, Nat.zeckendorfDigitSum_def]
    have hfilt : (List.range (Nat.greatestFib n - 1)).filter
          ((· == (1 : Fin 2)) ∘ fun j ↦ if j + 2 ∈ n.zeckendorf then 1 else 0) =
        (List.range (Nat.greatestFib n - 1)).filter (fun j ↦ decide (j + 2 ∈ n.zeckendorf)) := by
      refine List.filter_congr fun j _ ↦ ?_
      simp only [Function.comp_def]; split_ifs with hmem <;> simp [hmem]
    rw [hfilt, ← List.length_map (· + 2)]
    exact (zeck_filter_perm n).length_eq

private theorem sum_mapIdx_range_ind (N : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (List.mapIdx (fun j a ↦ a * 2 ^ j)
        ((List.range N).map (fun j ↦ if p j then 1 else 0))).sum =
      (((List.range N).filter (fun j ↦ decide (p j))).map (2 ^ ·)).sum := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.mapIdx_append,
      List.sum_append, List.mapIdx_singleton, List.filter_append, List.filter_cons,
      List.filter_nil, List.map_append, List.sum_append, ih, List.length_map, List.length_range]
    by_cases hp : p N <;> simp [hp]

private theorem ofDigits_zeckendorfRepr (n : ℕ) :
    Nat.ofDigits 2 ((zeckendorfRepr n).map Fin.val).reverse =
      (n.zeckendorf.map fun i ↦ 2 ^ (i - 2)).sum := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [zeckendorfRepr, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hn.ne', List.map_map,
      List.map_reverse, List.reverse_reverse, Nat.ofDigits_eq_sum_mapIdx]
    have hmap : (List.range (Nat.greatestFib n - 1)).map
          (Fin.val ∘ fun j ↦ if j + 2 ∈ n.zeckendorf then (1 : Fin 2) else 0) =
        (List.range (Nat.greatestFib n - 1)).map
          (fun j ↦ if j + 2 ∈ n.zeckendorf then 1 else 0) :=
      List.map_congr_left fun j _ ↦ by simp only [Function.comp_def]; split_ifs <;> rfl
    rw [hmap, sum_mapIdx_range_ind]
    have hsum := ((zeck_filter_perm n).map (fun a ↦ 2 ^ (a - 2))).sum_eq
    have heq : (fun a ↦ 2 ^ (a - 2)) ∘ (· + 2) = (2 ^ ·) := by funext x; simp
    rwa [List.map_map, heq] at hsum

private theorem binSum_lt_two_pow {l : List ℕ} {b : ℕ}
    (hl : l.Pairwise (· > ·)) (hl2 : ∀ x ∈ l, 2 ≤ x) (hb : 2 ≤ b) (hlt : ∀ x ∈ l, x < b) :
    (l.map fun i ↦ 2 ^ (i - 2)).sum < 2 ^ (b - 2) := by
  induction l generalizing b with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons] at hl
    have ha2 : 2 ≤ a := hl2 a List.mem_cons_self
    have hab : a < b := hlt a List.mem_cons_self
    have ht := ih hl.2 (fun x hx ↦ hl2 x (List.mem_cons_of_mem _ hx)) ha2 hl.1
    have hpow : 2 ^ (a - 2) + 2 ^ (a - 2) ≤ 2 ^ (b - 2) := by
      rw [← two_mul, ← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by omega)
    simp only [List.map_cons, List.sum_cons]; omega

private theorem binSum_strictMono_lex {l₁ l₂ : List ℕ}
    (h1 : l₁.Pairwise (· > ·)) (h2 : l₂.Pairwise (· > ·))
    (h12 : ∀ x ∈ l₁, 2 ≤ x) (h22 : ∀ x ∈ l₂, 2 ≤ x) (hlex : List.Lex (· < ·) l₁ l₂) :
    (l₁.map fun i ↦ 2 ^ (i - 2)).sum < (l₂.map fun i ↦ 2 ^ (i - 2)).sum := by
  induction hlex with
  | nil =>
    rename_i b _
    have hb2 : 2 ≤ b := h22 b List.mem_cons_self
    have : 0 < 2 ^ (b - 2) := by positivity
    simp only [List.map_nil, List.sum_nil, List.map_cons, List.sum_cons]; omega
  | rel hab =>
    rename_i a t₁ b t₂
    have hb2 : 2 ≤ b := h22 b List.mem_cons_self
    rw [List.pairwise_cons] at h1
    have hsum := binSum_lt_two_pow (List.pairwise_cons.mpr h1) h12 hb2 fun x hx ↦
      (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hab) fun ht ↦ (h1.1 x ht).trans hab
    simp only [List.map_cons, List.sum_cons] at hsum ⊢; omega
  | cons _ ih =>
    rw [List.pairwise_cons] at h1 h2
    have := ih h1.2 h2.2 (fun x hx ↦ h12 x (List.mem_cons_of_mem _ hx))
      (fun x hx ↦ h22 x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons]; omega

/-- The canonical Fibonacci (Zeckendorf) numeration system in base `2`
(`arxiv2.tex`, L147, L968–984). -/
def zeckendorfNumeration : NumerationSystem 2 where
  repr := zeckendorfRepr
  repr_zero := zeckendorfRepr_zero
  head?_ne_zero hn := by rw [zeckendorfRepr_head?_of_pos hn]; decide
  baseVal_strictMono a b hab := by
    dsimp only; rw [ofDigits_zeckendorfRepr, ofDigits_zeckendorfRepr]
    exact binSum_strictMono_lex
      (Nat.isZeckendorfRep_zeckendorf a).pairwise_gt
      (Nat.isZeckendorfRep_zeckendorf b).pairwise_gt
      (fun x hx ↦ (Nat.isZeckendorfRep_zeckendorf a).two_le_of_mem hx)
      (fun x hx ↦ (Nat.isZeckendorfRep_zeckendorf b).two_le_of_mem hx)
      (Nat.zeckendorf_lex_iff_lt.mpr hab)

/-- Base-`2` value of `[n]_F` equals `∑_{i ∈ n.zeckendorf} 2^(i - 2)`. -/
theorem zeckendorfNumeration_baseVal (n : ℕ) :
    zeckendorfNumeration.baseVal n = (n.zeckendorf.map fun i ↦ 2 ^ (i - 2)).sum :=
  ofDigits_zeckendorfRepr n

/-- The Fibonacci-Thue-Morse sequence `ftm[n] = (s_Z(n) % 2 == 1)` (`arxiv2.tex`, L971–974). -/
def ftm (n : ℕ) : Bool := decide (Nat.zeckendorfDigitSum n % 2 = 1)

/-- The `4`-state partial DFAO `FTM` (`arxiv2.tex`, Figure `nfac7` / `FTM.pdf`). -/
def ftmPartialDFAO : PartialDFAO (Fin 2) (Fin 4) Bool where
  step q a := match q, a with
    | 0, 0 => some 0 | 0, 1 => some 1 | 1, 0 => some 2 | 1, 1 => none
    | 2, 0 => some 2 | 2, 1 => some 3 | 3, 0 => some 0 | 3, 1 => none
  start := 0
  output | 0 => false | 1 => true | 2 => true | 3 => false

/-- The `5`-state extended DFAO `FTMdet` (`arxiv2.tex`, Figure `nfac9` / `FTMdet.pdf`). -/
def ftmDetDFAO : DFAO (Fin 2) (Option (Fin 4)) (Option Bool) where
  step q? a := match q?, a with
    | none, _ => none | some 0, 0 => some 0 | some 0, 1 => some 1
    | some 1, 0 => some 2 | some 1, 1 => none | some 2, 0 => some 2
    | some 2, 1 => some 3 | some 3, 0 => some 0 | some 3, 1 => none
  start := some 0
  output := fun
    | none => none | some 0 => some false | some 1 => some true
    | some 2 => some true | some 3 => some false

/-- `ftmDetDFAO` equals `extendPartialDFAO ftmPartialDFAO`. -/
theorem ftmDetDFAO_eq_extendPartialDFAO :
    ftmDetDFAO = extendPartialDFAO ftmPartialDFAO := by
  ext q? a
  · rcases q? with _ | q <;> fin_cases a <;> first | rfl | (fin_cases q <;> rfl)
  · rfl
  · rcases q? with _ | q <;> first | rfl | (fin_cases q <;> rfl)

/-- The `3`-state transducer `XOR` (`arxiv2.tex`, Figure `nfac8` / `XOR.pdf` and `XOR.txt`). -/
def xorTransducer : UniformTransducer (Fin 3) Bool Bool where
  step _ a := if a then 2 else 1
  start := 0
  output v a := match v, a with | 0, _ => false | 1, a => a | 2, a => !a

/-- The extended `3`-state transducer `XORdet` (`arxiv2.tex`, Figure `XORdet.pdf`). -/
def xorDetTransducer : UniformTransducer (Fin 3) (Option Bool) (Option Bool) where
  step v | none => v | some a => if a then 2 else 1
  start := 0
  output v a? := match v, a? with
    | _, none => none | 0, some _ => some false
    | 1, some a => some a | 2, some a => some !a

/-- `xorDetTransducer` equals `extendTransducer xorTransducer`. -/
theorem xorDetTransducer_eq_extendTransducer :
    xorDetTransducer = extendTransducer xorTransducer := by
  ext v a?
  · rcases a? with _ | a <;> rfl
  · rfl
  · rcases a? with _ | a
    · rfl
    · fin_cases v <;> cases a <;> rfl

/-- The `6`-state partial DFAO `FTMXOR` (`arxiv2.tex`, Figure `fig:FTMXOR` / `FTMXOR.pdf`). -/
def ftmXorPartialDFAO : PartialDFAO (Fin 2) (Fin 6) Bool where
  step q a := match q, a with
    | 0, 0 => some 0 | 0, 1 => some 1 | 1, 0 => some 2 | 1, 1 => none
    | 2, 0 => some 3 | 2, 1 => some 1 | 3, 0 => some 4 | 3, 1 => some 1
    | 4, 0 => some 5 | 4, 1 => some 1 | 5, 0 => some 2 | 5, 1 => some 1
  start := 0
  output | 0 => false | 1 => true | 2 => false | 3 => false | 4 => true | 5 => true

private def noConsecOnes : List (Fin 2) → Bool
  | 1 :: 1 :: _ => false
  | _ :: w => noConsecOnes w
  | [] => true

private theorem noConsecOnes_iff (w : List (Fin 2)) :
    noConsecOnes w = true ↔ ∀ i : ℕ, ¬ (w[i]? = some 1 ∧ w[i + 1]? = some 1) := by
  induction w with
  | nil => simp [noConsecOnes]
  | cons a w ih =>
    cases w with
    | nil =>
      simp only [noConsecOnes, true_iff]; intro i ⟨_, h1⟩; cases i <;> simp at h1
    | cons b t =>
      have hstep :
          (∀ i : ℕ, ¬ ((a :: b :: t)[i]? = some 1 ∧ (a :: b :: t)[i + 1]? = some 1)) ↔
            ¬ (a = 1 ∧ b = 1) ∧
              ∀ i : ℕ, ¬ ((b :: t)[i]? = some 1 ∧ (b :: t)[i + 1]? = some 1) := by
        refine ⟨fun h ↦ ⟨fun ⟨ha, hb⟩ ↦ h 0 (by simp [ha, hb]),
            fun i hi ↦ h (i + 1) (by simpa using hi)⟩,
          fun ⟨hab, ht⟩ i ↦ ?_⟩
        cases i with | zero => simpa using hab | succ i => simpa using ht i
      rw [hstep]
      rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl <;>
        rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl <;>
        first
        | exact ⟨fun h ↦ ⟨by decide, ih.mp h⟩, fun ⟨_, ht⟩ ↦ ih.mpr ht⟩
        | exact ⟨fun h ↦ False.elim (Bool.false_ne_true h), fun ⟨h, _⟩ ↦ absurd ⟨rfl, rfl⟩ h⟩

private theorem noConsecOnes_concat_zero (w : List (Fin 2)) :
    noConsecOnes (w ++ [0]) = noConsecOnes w := by
  refine Bool.eq_iff_iff.mpr ?_; rw [noConsecOnes_iff, noConsecOnes_iff]
  have hget : ∀ k : ℕ, (w ++ [0])[k]? = some 1 ↔ w[k]? = some 1 := fun k ↦ by
    rcases lt_trichotomy k w.length with hlt | rfl | hgt
    · rw [List.getElem?_append_left hlt]
    · rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_eq_none le_rfl]
      exact ⟨fun h ↦ absurd (Option.some.inj h) (by decide), fun h ↦ by cases h⟩
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
  simp only [hget]

private theorem noConsecOnes_concat_one (w : List (Fin 2)) :
    noConsecOnes (w ++ [1]) = (noConsecOnes w && (w.getLast? != some 1)) := by
  have hlast_idx : ∀ u : List (Fin 2), 1 ≤ u.length → u[u.length - 1]? = u.getLast? := fun u _ ↦ by
    cases u using List.reverseRecOn <;> simp_all
  refine Bool.eq_iff_iff.mpr ?_
  rw [Bool.and_eq_true, bne_iff_ne, ne_eq, noConsecOnes_iff, noConsecOnes_iff]
  constructor
  · intro h
    refine ⟨fun i ⟨h1, h2⟩ ↦ h i ?_, fun hlast ↦ ?_⟩
    · have hi : i + 1 < w.length := by
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at h2; cases h2
      rw [List.getElem?_append_left (by omega), List.getElem?_append_left hi]
      exact ⟨h1, h2⟩
    · have hlen : 1 ≤ w.length := by
        cases w with | nil => simp at hlast | cons _ _ => simp
      refine h (w.length - 1) ⟨?_, ?_⟩
      · rw [List.getElem?_append_left (by omega), hlast_idx w hlen]; exact hlast
      · rw [List.getElem?_append_right (by omega), show w.length - 1 + 1 - w.length = 0 by omega]
        rfl
  · rintro ⟨hw, hlast⟩ i ⟨h1, h2⟩
    have hi : i + 1 ≤ w.length := by
      by_contra hgt; rw [List.getElem?_eq_none (by simp; omega)] at h2; cases h2
    rcases lt_or_eq_of_le hi with hlt | heq
    · rw [List.getElem?_append_left (by omega : i < w.length)] at h1
      rw [List.getElem?_append_left hlt] at h2
      exact hw i ⟨h1, h2⟩
    · have hlen : 1 ≤ w.length := by
        cases w with | nil => simp at heq | cons _ _ => simp
      rw [show i = w.length - 1 by omega, List.getElem?_append_left (by omega),
        hlast_idx w hlen] at h1
      exact hlast h1

private theorem noConsecOnes_reverse (w : List (Fin 2)) :
    noConsecOnes w.reverse = noConsecOnes w := by
  refine Bool.eq_iff_iff.mpr ?_; rw [noConsecOnes_iff, noConsecOnes_iff]
  have hrev : ∀ u : List (Fin 2),
      (∀ i : ℕ, ¬ (u[i]? = some 1 ∧ u[i + 1]? = some 1)) →
      (∀ i : ℕ, ¬ (u.reverse[i]? = some 1 ∧ u.reverse[i + 1]? = some 1)) := fun u hu i ⟨h1, h2⟩ ↦ by
    have hi : i + 1 < u.length := by
      by_contra hge; rw [List.getElem?_eq_none (by simp; omega)] at h2; cases h2
    rw [List.getElem?_reverse (by omega : i < u.length)] at h1
    rw [List.getElem?_reverse hi] at h2
    exact hu (u.length - 1 - (i + 1)) ⟨h2, by
      rwa [show u.length - 1 - (i + 1) + 1 = u.length - 1 - i by omega]⟩
  exact ⟨fun hr ↦ by simpa using hrev w.reverse hr, hrev w⟩

private theorem noConsecOnes_zeckendorfRepr (n : ℕ) :
    noConsecOnes (zeckendorfRepr n) = true := by
  rw [noConsecOnes_iff]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro i ⟨h1, _⟩; simp at h1
  · intro i ⟨h1, h2⟩
    rw [zeckendorfRepr, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hn.ne'] at h1 h2
    have hi : i + 1 < Nat.greatestFib n - 1 := by
      by_contra hge
      rw [List.getElem?_eq_none (by simp; omega)] at h2; cases h2
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_map,
      List.getElem_reverse, List.getElem_range] at h1 h2
    have hm1 : (Nat.greatestFib n - 1 - 1 - i) + 2 ∈ n.zeckendorf := by
      by_contra hn1; simp [hn1] at h1
    have hm2 : (Nat.greatestFib n - 1 - 1 - (i + 1)) + 2 ∈ n.zeckendorf := by
      by_contra hn2; simp [hn2] at h2
    have hp := List.pairwise_iff_getElem.mp (Nat.isZeckendorfRep_zeckendorf n).pairwise_add_two_le
    obtain ⟨p, hpi, hp_eq⟩ := List.getElem_of_mem hm1
    obtain ⟨q, hqi, hq_eq⟩ := List.getElem_of_mem hm2
    rcases lt_trichotomy p q with hlt | rfl | hgt
    · have := hp p q hpi hqi hlt; omega
    · omega
    · have := hp q p hqi hpi hgt; omega

private def ftmState (oddOnes lastOne : Bool) : Fin 4 :=
  match oddOnes, lastOne with
  | false, false => 0 | true, true => 1 | true, false => 2 | false, true => 3

private theorem eval_ftmPartialDFAO_spec (w : List (Fin 2)) :
    (noConsecOnes w = true →
      ftmPartialDFAO.eval w =
        some (ftmState (decide (w.count 1 % 2 = 1)) (w.getLast? == some 1))) ∧
    (noConsecOnes w = false → ftmPartialDFAO.eval w = none) := by
  induction w using List.reverseRecOn with
  | nil => simp [ftmPartialDFAO, ftmState, noConsecOnes]
  | append_singleton w d ih =>
    rw [PartialDFAO.eval_append_singleton]
    rcases Fin.exists_fin_two.mp ⟨d, rfl⟩ with rfl | rfl
    · rw [noConsecOnes_concat_zero]
      refine ⟨fun hw ↦ ?_, fun hw ↦ by rw [ih.2 hw, Option.bind_none]⟩
      rw [ih.1 hw, Option.bind_some, List.count_append, List.count_singleton]
      simp only [beq_iff_eq, show ((0 : Fin 2) = 1) ↔ False by decide, ↓reduceIte, add_zero,
        List.getLast?_concat]
      cases decide (w.count 1 % 2 = 1) <;> cases (w.getLast? == some 1) <;> rfl
    · rw [noConsecOnes_concat_one]
      constructor
      · intro hw
        have hw1 : noConsecOnes w = true ∧ w.getLast? ≠ some 1 := by
          simpa [Bool.and_eq_true, bne_iff_ne] using hw
        rw [ih.1 hw1.1, Option.bind_some, List.count_append, List.count_singleton]
        have hnot1 : (w.getLast? == some 1) = false := by
          simp [beq_eq_false_iff_ne, hw1.2]
        rw [hnot1, show (1 == (1 : Fin 2)) = true by rfl, ite_eq_left_iff.mpr (by simp)]
        have hodd : decide ((w.count 1 + 1) % 2 = 1) = !decide (w.count 1 % 2 = 1) := by
          rcases Nat.mod_two_eq_zero_or_one (w.count 1) with h | h <;> simp [Nat.add_mod, h]
        rw [hodd, List.getLast?_concat]
        cases decide (w.count 1 % 2 = 1) <;> rfl
      · intro hbad
        by_cases hw : noConsecOnes w = true
        · have hlast : w.getLast? = some 1 := by by_contra hn; simp [hw, hn] at hbad
          rw [ih.1 hw, Option.bind_some, show (w.getLast? == some 1) = true by simp [hlast]]
          cases decide (w.count 1 % 2 = 1) <;> rfl
        · rw [ih.2 (Bool.eq_false_iff.mpr hw), Option.bind_none]

private theorem exists_zeckendorf_of_noConsecOnes {w : List (Fin 2)}
    (hc : noConsecOnes w = true) (hw : w = [] ∨ w.head? ≠ some 0) :
    ∃ n : ℕ, zeckendorfNumeration.repr n = w := by
  rcases eq_or_ne w [] with rfl | hne
  · exact ⟨0, zeckendorfRepr_zero⟩
  · have hhead : w.head hne = 1 := by
      have h0 : w.head? ≠ some 0 := hw.resolve_left hne
      rw [List.head?_eq_some_head hne] at h0
      rcases Fin.exists_fin_two.mp ⟨w.head hne, rfl⟩ with h | h
      · exact absurd (congrArg some h) h0
      · exact h
    let L : List ℕ :=
      (((List.range w.length).filter fun j ↦ decide (w.reverse[j]? = some 1)).map (· + 2)).reverse
    have hmem_L : ∀ a, a ∈ L ↔ ∃ j < w.length, w.reverse[j]? = some 1 ∧ j + 2 = a := by
      intro a
      simp [L, List.mem_reverse, List.mem_map, List.mem_filter, List.mem_range, and_assoc]
    have hrev_idx := (noConsecOnes_iff w.reverse).mp ((noConsecOnes_reverse w).trans hc)
    have hL_gt : L.Pairwise (· > ·) := by
      rw [List.pairwise_reverse, List.pairwise_map]
      exact (List.pairwise_lt_range.filter _).imp fun h ↦ by omega
    have hL_rep : L.IsZeckendorfRep := by
      rw [List.IsZeckendorfRep, List.isChain_iff_pairwise, List.pairwise_append]
      refine ⟨hL_gt.imp_of_mem fun {a b} ha hb hab ↦ ?_, List.pairwise_singleton _ _,
        fun a ha c hc ↦ ?_⟩
      · obtain ⟨j₁, _, h1, rfl⟩ := (hmem_L a).mp ha
        obtain ⟨j₂, _, h2, rfl⟩ := (hmem_L b).mp hb
        by_contra hcon
        have hj : j₁ = j₂ + 1 := by omega
        exact hrev_idx j₂ ⟨h2, hj ▸ h1⟩
      · obtain ⟨j, _, _, rfl⟩ := (hmem_L a).mp ha
        rcases List.mem_singleton.mp hc with rfl; omega
    let n := (L.map Nat.fib).sum
    have hn_zeck : n.zeckendorf = L := Nat.zeckendorf_sum_fib hL_rep
    have hlen1 : 1 ≤ w.length := List.length_pos_iff_ne_nil.mpr hne
    have hmem_top : w.length + 1 ∈ L := by
      refine (hmem_L _).mpr ⟨w.length - 1, by omega, ?_, by omega⟩
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_reverse]
      simpa [Nat.sub_sub_self hlen1, List.head_eq_getElem] using congrArg some hhead
    have hn_pos : 0 < n := by
      have hle : Nat.fib (w.length + 1) ≤ n := List.le_sum_of_mem (List.mem_map_of_mem hmem_top)
      have hf : 0 < Nat.fib (w.length + 1) := Nat.fib_pos.mpr (by omega)
      omega
    have hgf : Nat.greatestFib n = w.length + 1 := by
      have hmem_gf : Nat.greatestFib n ∈ L := by
        rw [← hn_zeck, Nat.zeckendorf_of_pos hn_pos]; exact List.mem_cons_self
      obtain ⟨j, hj, _, hjeq⟩ := (hmem_L _).mp hmem_gf
      have hwl_le := mem_zeck_lt_gf1 (hn_zeck ▸ hmem_top)
      omega
    refine ⟨n, ?_⟩
    change zeckendorfRepr n = w
    rw [zeckendorfRepr, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hn_pos.ne',
      show Nat.greatestFib n - 1 = w.length by omega]
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    simp only [List.length_map, List.length_reverse, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range]
    have hmem_iff : (w.length - 1 - i) + 2 ∈ n.zeckendorf ↔ w[i] = 1 := by
      rw [hn_zeck, hmem_L]
      refine ⟨fun ⟨j, hj, hj1, hjeq⟩ ↦ ?_, fun hi1 ↦ ?_⟩
      · have hj_eq : j = w.length - 1 - i := by omega
        rw [hj_eq, List.getElem?_eq_getElem (by simp; omega), List.getElem_reverse] at hj1
        have hidx : w.length - 1 - (w.length - 1 - i) = i := by omega
        simpa [hidx] using hj1
      · refine ⟨w.length - 1 - i, by omega, ?_, rfl⟩
        rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_reverse]
        have hidx : w.length - 1 - (w.length - 1 - i) = i := by omega
        simpa [hidx] using congrArg some hi1
    split_ifs with hmem
    · exact (hmem_iff.mp hmem).symm
    · rcases Fin.exists_fin_two.mp ⟨w[i], rfl⟩ with h0 | h1
      · exact h0.symm
      · exact absurd (hmem_iff.mpr h1) hmem

/-- `ftmPartialDFAO` computes `ftm` in the Fibonacci (Zeckendorf) numeration system. -/
theorem ftmPartialDFAO_computes : ftmPartialDFAO.Computes zeckendorfNumeration ftm := by
  refine ⟨fun n ↦ ?_, fun m hm ↦ ?_⟩
  · rw [PartialDFAO.computeOpt_def, zeckendorfNumeration,
      (eval_ftmPartialDFAO_spec (zeckendorfRepr n)).1 (noConsecOnes_zeckendorfRepr n),
      Option.map_some, count_one_zeckendorfRepr, ftm]
    cases decide (Nat.zeckendorfDigitSum n % 2 = 1) <;>
      cases ((zeckendorfRepr n).getLast? == some 1) <;> rfl
  · refine (eval_ftmPartialDFAO_spec (baseMsdDigits 2 m)).2 (Bool.eq_false_iff.mpr fun hc ↦ ?_)
    have hw : baseMsdDigits 2 m = [] ∨ (baseMsdDigits 2 m).head? ≠ some 0 := by
      rcases eq_or_ne m 0 with rfl | hm0
      · exact Or.inl (baseMsdDigits_zero 2)
      · exact Or.inr (baseMsdDigits_head?_ne_zero (by omega) hm0)
    obtain ⟨n, hn⟩ := exists_zeckendorf_of_noConsecOnes hc hw
    exact hm ⟨n, (zeckendorfNumeration.repr_eq_baseMsdDigits_iff n m).mp hn⟩

/-- `ftm` is Fibonacci-automatic (`zeckendorfNumeration`-automatic). -/
theorem isNumAutomatic_ftm : IsNumAutomatic zeckendorfNumeration ftm :=
  ⟨Fin 4, inferInstance, ftmPartialDFAO, ftmPartialDFAO_computes⟩

/-- `ftmPartialDFAO` is reversal-invariant on all binary words (both definedness and output). -/
theorem ftmPartialDFAO_computeOpt_reverse (w : List (Fin 2)) :
    ftmPartialDFAO.computeOpt w.reverse = ftmPartialDFAO.computeOpt w := by
  rw [PartialDFAO.computeOpt_def, PartialDFAO.computeOpt_def]
  cases hc : noConsecOnes w with
  | false =>
    rw [(eval_ftmPartialDFAO_spec w).2 hc,
      (eval_ftmPartialDFAO_spec w.reverse).2 ((noConsecOnes_reverse w).trans hc)]
  | true =>
    rw [(eval_ftmPartialDFAO_spec w).1 hc,
      (eval_ftmPartialDFAO_spec w.reverse).1 ((noConsecOnes_reverse w).trans hc),
      Option.map_some, Option.map_some, List.count_reverse]
    cases decide (w.count 1 % 2 = 1) <;> cases (w.reverse.getLast? == some 1) <;>
      cases (w.getLast? == some 1) <;> rfl

private theorem xorTransducer_transduce_eq (x : ℕ → Bool) :
    (xorTransducer.transduce x 0 = false) ∧
      ∀ n : ℕ, xorTransducer.transduce x (n + 1) = xor (x n) (x (n + 1)) := by
  have hst : ∀ m : ℕ, xorTransducer.stateAt x (m + 1) = if x m then 2 else 1 := fun m ↦ by
    rw [UniformTransducer.stateAt_succ]; rfl
  refine ⟨rfl, fun n ↦ ?_⟩
  rw [UniformTransducer.transduce_apply, hst n]
  cases x n <;> cases x (n + 1) <;> rfl

private def fibPredIndices : ℕ → List ℕ
  | 0 => []
  | 1 => [2]
  | k + 2 => (k + 3) :: fibPredIndices k

private theorem fibPredIndices_props :
    ∀ k : ℕ, (fibPredIndices k).IsZeckendorfRep ∧
      ((fibPredIndices k).map Nat.fib).sum = Nat.fib (k + 2) - 1 ∧
      (fibPredIndices k).length = (k + 1) / 2 ∧
      ∀ a ∈ fibPredIndices k, 2 ≤ a ∧ a ≤ k + 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp [fibPredIndices, Nat.fib_two]
    · simp [fibPredIndices, Nat.fib_add_two]
    · obtain ⟨hrep, hsum, hlen, hbd⟩ := ih k (by omega)
      have hfib_pos : 1 ≤ Nat.fib (k + 2) := Nat.fib_pos.mpr (by omega)
      have hhead : ∀ b ∈ (fibPredIndices k).head?, b + 2 ≤ k + 3 := fun b hb ↦ by
        have := (hbd b (List.mem_of_mem_head? hb)).2; omega
      refine ⟨List.isZeckendorfRep_cons_iff.mpr ⟨by omega, hhead, hrep⟩, ?_, ?_, ?_⟩
      · simp only [fibPredIndices, List.map_cons, List.sum_cons, hsum]
        conv_rhs => rw [show k + 2 + 2 = (k + 2) + 2 from rfl, Nat.fib_add_two,
          show k + 2 + 1 = k + 3 from rfl]
        omega
      · simp only [fibPredIndices, List.length_cons, hlen]; omega
      · intro a ha; rcases List.mem_cons.mp ha with rfl | hat
        · omega
        · have := hbd a hat; omega

private theorem zeckendorfDigitSum_pred_of_pos {n : ℕ} (hne : n.zeckendorf ≠ []) :
    Nat.zeckendorfDigitSum (n - 1) =
      (n.zeckendorf.length - 1) + (n.zeckendorf.getLast hne - 2 + 1) / 2 := by
  set k := n.zeckendorf.getLast hne - 2
  have hsplit : n.zeckendorf = n.zeckendorf.dropLast ++ [n.zeckendorf.getLast hne] :=
    (List.dropLast_append_getLast hne).symm
  have hrep := Nat.isZeckendorfRep_zeckendorf n
  have hpair := hrep.pairwise_add_two_le
  have hk2 : 2 ≤ n.zeckendorf.getLast hne := hrep.two_le_of_mem (List.getLast_mem hne)
  have hk_eq : n.zeckendorf.getLast hne = k + 2 := by omega
  have hdrop_pair : n.zeckendorf.dropLast.Pairwise (fun a b ↦ b + 2 ≤ a) := by
    rw [hsplit, List.pairwise_append] at hpair; exact hpair.1
  have hdrop_ge : ∀ a ∈ n.zeckendorf.dropLast, k + 4 ≤ a := fun a ha ↦ by
    rw [hsplit, List.pairwise_append] at hpair
    have := hpair.2.2 a ha (n.zeckendorf.getLast hne) List.mem_cons_self; omega
  obtain ⟨hf_rep, hf_sum, hf_len, hf_bd⟩ := fibPredIndices_props k
  have hcat_rep : (n.zeckendorf.dropLast ++ fibPredIndices k).IsZeckendorfRep := by
    rw [List.IsZeckendorfRep, List.isChain_iff_pairwise, List.append_assoc, List.pairwise_append]
    refine ⟨hdrop_pair, List.isChain_iff_pairwise.mp hf_rep, fun a ha b hb ↦ ?_⟩
    have ha_ge := hdrop_ge a ha
    rcases List.mem_append.mp hb with hb' | hb0
    · have := (hf_bd b hb').2; omega
    · rcases List.mem_singleton.mp hb0 with rfl; omega
  have hsum_n : n = (n.zeckendorf.dropLast.map Nat.fib).sum + Nat.fib (k + 2) := by
    conv_lhs => rw [← Nat.sum_zeckendorf_fib n, hsplit, List.map_append, List.sum_append]
    simp [hk_eq]
  have hfib_pos : 1 ≤ Nat.fib (k + 2) := Nat.fib_pos.mpr (by omega)
  have hsum_pred : ((n.zeckendorf.dropLast ++ fibPredIndices k).map Nat.fib).sum = n - 1 := by
    rw [List.map_append, List.sum_append, hf_sum]
    conv_rhs => rw [hsum_n]
    omega
  rw [Nat.zeckendorfDigitSum_def, ← hsum_pred, Nat.zeckendorf_sum_fib hcat_rep,
    List.length_append, List.length_dropLast, hf_len]

private def trailingZeros (w : List (Fin 2)) : ℕ := (w.reverse.takeWhile (· == 0)).length

private theorem trailingZeros_concat_zero (w : List (Fin 2)) :
    trailingZeros (w ++ [0]) = trailingZeros w + 1 := by simp [trailingZeros]

private theorem trailingZeros_concat_one (w : List (Fin 2)) :
    trailingZeros (w ++ [1]) = 0 := by simp [trailingZeros]

private def xorLoopState (tz : ℕ) : Fin 6 := ⟨2 + (tz - 1) % 4, by omega⟩

private theorem eval_ftmXorPartialDFAO_spec (w : List (Fin 2)) :
    (noConsecOnes w = false → ftmXorPartialDFAO.eval w = none) ∧
    (noConsecOnes w = true → (1 : Fin 2) ∉ w → ftmXorPartialDFAO.eval w = some 0) ∧
    (noConsecOnes w = true → (1 : Fin 2) ∈ w → trailingZeros w = 0 →
      ftmXorPartialDFAO.eval w = some 1) ∧
    (noConsecOnes w = true → (1 : Fin 2) ∈ w → 1 ≤ trailingZeros w →
      ftmXorPartialDFAO.eval w = some (xorLoopState (trailingZeros w))) := by
  have htz_iff : ∀ u : List (Fin 2), (1 : Fin 2) ∈ u →
      (trailingZeros u = 0 ↔ u.getLast? = some 1) := fun u hu ↦ by
    cases u using List.reverseRecOn with
    | nil => simp at hu
    | append_singleton u' b =>
      rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl <;>
        simp [trailingZeros_concat_zero, trailingZeros_concat_one]
  induction w using List.reverseRecOn with
  | nil => simp [ftmXorPartialDFAO, trailingZeros, noConsecOnes]
  | append_singleton w d ih =>
    rw [PartialDFAO.eval_append_singleton]
    rcases Fin.exists_fin_two.mp ⟨d, rfl⟩ with rfl | rfl
    · rw [noConsecOnes_concat_zero, trailingZeros_concat_zero]
      refine ⟨fun hw ↦ by rw [ih.1 hw, Option.bind_none],
        fun hw h1 ↦ by rw [ih.2.1 hw (fun h ↦ h1 (by simp [h])), Option.bind_some]; rfl,
        fun _ _ htz ↦ by omega, fun hw h1 _ ↦ ?_⟩
      have h1w : (1 : Fin 2) ∈ w := (List.mem_append.mp h1).resolve_right (by decide)
      rcases Nat.eq_zero_or_pos (trailingZeros w) with h0 | hpos
      · rw [ih.2.2.1 hw h1w h0, Option.bind_some, h0]; rfl
      · rw [ih.2.2.2 hw h1w hpos, Option.bind_some]
        have hstep : ∀ m : Fin 4, ftmXorPartialDFAO.step ⟨2 + m.1, by omega⟩ 0 =
            some ⟨2 + (m.1 + 1) % 4, by omega⟩ := fun m ↦ by fin_cases m <;> rfl
        have hsub : trailingZeros w + 1 - 1 = (trailingZeros w - 1) + 1 := by omega
        have heq : xorLoopState (trailingZeros w + 1) =
            ⟨2 + ((trailingZeros w - 1) % 4 + 1) % 4, by omega⟩ := by
          ext; simp [xorLoopState, hsub, Nat.add_mod]
        rw [heq]; exact hstep ⟨(trailingZeros w - 1) % 4, Nat.mod_lt _ (by omega)⟩
    · rw [noConsecOnes_concat_one, trailingZeros_concat_one]
      refine ⟨fun hbad ↦ ?_, fun _ h1 ↦ absurd (by simp) h1, fun hw _ _ ↦ ?_, fun _ _ h ↦ by omega⟩
      · by_cases hw : noConsecOnes w = true
        · have hlast : w.getLast? = some 1 := by by_contra hn; simp [hw, hn] at hbad
          have h1w : (1 : Fin 2) ∈ w := List.mem_of_mem_getLast? hlast
          rw [ih.2.2.1 hw h1w ((htz_iff w h1w).mpr hlast), Option.bind_some]; rfl
        · rw [ih.1 (Bool.eq_false_iff.mpr hw), Option.bind_none]
      · have hw' : noConsecOnes w = true ∧ w.getLast? ≠ some 1 := by
          simpa [Bool.and_eq_true, bne_iff_ne] using hw
        by_cases h1w : (1 : Fin 2) ∈ w
        · have htz_pos : 1 ≤ trailingZeros w :=
            Nat.pos_of_ne_zero fun h0 ↦ hw'.2 ((htz_iff w h1w).mp h0)
          rw [ih.2.2.2 hw'.1 h1w htz_pos, Option.bind_some]
          have hstep : ∀ m : Fin 4, ftmXorPartialDFAO.step ⟨2 + m.1, by omega⟩ 1 = some 1 :=
            fun m ↦ by fin_cases m <;> rfl
          exact hstep ⟨(trailingZeros w - 1) % 4, Nat.mod_lt _ (by omega)⟩
        · rw [ih.2.1 hw'.1 h1w, Option.bind_some]; rfl

private theorem takeWhile_zero_replicate (k : ℕ) :
    (List.replicate k (0 : Fin 2)).takeWhile (· == 0) = List.replicate k 0 := by
  induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, ih]

private theorem trailingZeros_zeckendorfRepr {n : ℕ} (hn : 0 < n) (hne : n.zeckendorf ≠ []) :
    trailingZeros (zeckendorfRepr n) = n.zeckendorf.getLast hne - 2 := by
  have hrep := Nat.isZeckendorfRep_zeckendorf n
  have hk2 : 2 ≤ n.zeckendorf.getLast hne := hrep.two_le_of_mem (List.getLast_mem hne)
  have hkl : n.zeckendorf.getLast hne ≤ Nat.greatestFib n := by
    have := mem_zeck_lt_gf1 (List.getLast_mem hne); omega
  have hsplit : n.zeckendorf = n.zeckendorf.dropLast ++ [n.zeckendorf.getLast hne] :=
    (List.dropLast_append_getLast hne).symm
  have hle_all : ∀ a ∈ n.zeckendorf, n.zeckendorf.getLast hne ≤ a := fun a ha ↦ by
    rw [hsplit, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · have hpair := hrep.pairwise_gt; rw [hsplit, List.pairwise_append] at hpair
      exact (hpair.2.2 a ha (n.zeckendorf.getLast hne) List.mem_cons_self).le
    · rfl
  set k := n.zeckendorf.getLast hne - 2
  have hrev_eq : (zeckendorfRepr n).reverse = (List.range (Nat.greatestFib n - 1)).map
      (fun j ↦ if j + 2 ∈ n.zeckendorf then (1 : Fin 2) else 0) := by
    rw [zeckendorfRepr, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hn.ne',
      List.map_reverse, List.reverse_reverse]
  have hzeros : (List.range k).map
      (fun j ↦ if j + 2 ∈ n.zeckendorf then (1 : Fin 2) else 0) = List.replicate k 0 := by
    refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
    have hj' : j < k := by simpa using hj
    have hnot : j + 2 ∉ n.zeckendorf := fun hmem ↦ by have := hle_all (j + 2) hmem; omega
    simp [hnot]
  have hmem : k + 2 ∈ n.zeckendorf := by
    have := List.getLast_mem hne; rwa [show n.zeckendorf.getLast hne = k + 2 by omega] at this
  rw [trailingZeros, hrev_eq,
    show Nat.greatestFib n - 1 = k + (Nat.greatestFib n - 1 - k) by omega,
    List.range_add, List.map_append, List.takeWhile_append, hzeros, takeWhile_zero_replicate]
  conv_lhs => rw [show Nat.greatestFib n - 1 - k = 1 + (Nat.greatestFib n - 1 - k - 1) by omega,
    List.range_add]
  simp [hmem]

/-- `ftmXorPartialDFAO` computes `xorTransducer.transduce ftm` over `zeckendorfNumeration`
(`arxiv2.tex`, Figure `fig:FTMXOR`). -/
theorem ftmXorPartialDFAO_computes :
    ftmXorPartialDFAO.Computes zeckendorfNumeration (xorTransducer.transduce ftm) := by
  refine ⟨fun n ↦ ?_, fun m hm ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [PartialDFAO.computeOpt_def, zeckendorfNumeration.repr_zero, PartialDFAO.eval_nil,
        Option.map_some, (xorTransducer_transduce_eq ftm).1]; rfl
    · have hchain := noConsecOnes_zeckendorfRepr n
      have h1mem : (1 : Fin 2) ∈ zeckendorfRepr n := by
        have hhead := zeckendorfRepr_head?_of_pos hn
        cases hr : zeckendorfRepr n with
        | nil => simp [hr] at hhead
        | cons d _ =>
          simp only [hr, List.head?_cons, Option.some.injEq] at hhead; simp [hhead]
      have hne : n.zeckendorf ≠ [] := fun h ↦ by
        have := Nat.sum_zeckendorf_fib n; rw [h] at this; simp at this; omega
      have htz := trailingZeros_zeckendorfRepr hn hne
      have hpred := zeckendorfDigitSum_pred_of_pos hne
      set k := n.zeckendorf.getLast hne - 2
      have hxor : xorTransducer.transduce ftm n = xor (ftm (n - 1)) (ftm n) := by
        simpa [Nat.sub_add_cancel hn] using (xorTransducer_transduce_eq ftm).2 (n - 1)
      have hftm_n : ftm n = decide (n.zeckendorf.length % 2 = 1) := by
        rw [ftm, Nat.zeckendorfDigitSum_def]
      have hftm_p : ftm (n - 1) = decide (((n.zeckendorf.length - 1) + (k + 1) / 2) % 2 = 1) := by
        rw [ftm, hpred]
      have hlen_pos : 1 ≤ n.zeckendorf.length := List.length_pos_iff_ne_nil.mpr hne
      rw [PartialDFAO.computeOpt_def, zeckendorfNumeration]
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · rw [(eval_ftmXorPartialDFAO_spec (zeckendorfRepr n)).2.2.1 hchain h1mem (htz.trans hk0),
          Option.map_some, hxor, hftm_n, hftm_p, hk0]
        change some true = some (xor (decide (((n.zeckendorf.length - 1) + 0) % 2 = 1))
          (decide (n.zeckendorf.length % 2 = 1)))
        set q := n.zeckendorf.length - 1
        have hlen_q : n.zeckendorf.length = q + 1 := by omega
        rcases Nat.mod_two_eq_zero_or_one q with hq | hq
        · have h1 : (q + 0) % 2 = 0 := by omega
          have h2 : (q + 1) % 2 = 1 := by omega
          rw [hlen_q, h1, h2]; decide
        · have h1 : (q + 0) % 2 = 1 := by omega
          have h2 : (q + 1) % 2 = 0 := by omega
          rw [hlen_q, h1, h2]; decide
      · rw [(eval_ftmXorPartialDFAO_spec (zeckendorfRepr n)).2.2.2 hchain h1mem (htz ▸ hkpos),
          Option.map_some, hxor, hftm_n, hftm_p, htz]
        set r := (k - 1) % 4
        have hr : r < 4 := Nat.mod_lt _ (by omega)
        have hout : ftmXorPartialDFAO.output (xorLoopState k) = decide (2 ≤ r) := by
          dsimp [xorLoopState]; change ftmXorPartialDFAO.output ⟨2 + r, by omega⟩ = decide (2 ≤ r)
          rcases show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega with h | h | h | h <;>
            simp [h, ftmXorPartialDFAO]
        have hhalf : decide (2 ≤ r) =
            xor (decide (((n.zeckendorf.length - 1) + (k + 1) / 2) % 2 = 1))
              (decide (n.zeckendorf.length % 2 = 1)) := by
          have hdiv : (k + 1) / 2 = 2 * ((k - 1) / 4) + (r + 2) / 2 := by omega
          rw [hdiv]
          set q := n.zeckendorf.length - 1
          have hlen_q : n.zeckendorf.length = q + 1 := by omega
          rcases Nat.mod_two_eq_zero_or_one q with hq | hq
          · have hl : n.zeckendorf.length % 2 = 1 := by omega
            have hm2 : (q + (2 * ((k - 1) / 4) + (r + 2) / 2)) % 2 = ((r + 2) / 2) % 2 := by
              omega
            rw [hl, hm2]
            rcases show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega with h | h | h | h <;>
              simp [h]
          · have hl : n.zeckendorf.length % 2 = 0 := by omega
            have hm2 : (q + (2 * ((k - 1) / 4) + (r + 2) / 2)) % 2 = (1 + (r + 2) / 2) % 2 := by
              omega
            rw [hl, hm2]
            rcases show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega with h | h | h | h <;>
              simp [h]
        exact congrArg some (hout.trans hhalf)
  · refine (eval_ftmXorPartialDFAO_spec (baseMsdDigits 2 m)).1 (Bool.eq_false_iff.mpr fun hc ↦ ?_)
    have hw : baseMsdDigits 2 m = [] ∨ (baseMsdDigits 2 m).head? ≠ some 0 := by
      rcases eq_or_ne m 0 with rfl | hm0
      · exact Or.inl (baseMsdDigits_zero 2)
      · exact Or.inr (baseMsdDigits_head?_ne_zero (by omega) hm0)
    obtain ⟨n, hn⟩ := exists_zeckendorf_of_noConsecOnes hc hw
    exact hm ⟨n, (zeckendorfNumeration.repr_eq_baseMsdDigits_iff n m).mp hn⟩

/-- `ftmXorPartialDFAO` matches `xorDetTransducer.transduce (extendedSeq ftmPartialDFAO)` on
every base-`2` input `m : ℕ` (`arxiv2.tex`, L1144–1155). -/
theorem ftmXorPartialDFAO_computeOpt_eq_xorDet_transduce (m : ℕ) :
    ftmXorPartialDFAO.computeOpt (baseMsdDigits 2 m) =
      xorDetTransducer.transduce (extendedSeq ftmPartialDFAO) m := by
  rw [xorDetTransducer_eq_extendTransducer]
  by_cases hex : ∃ n : ℕ, zeckendorfNumeration.repr n = baseMsdDigits 2 m
  · obtain ⟨n, hn⟩ := hex
    rw [thm_transducedSequencePadMatches ftmPartialDFAO_computes xorTransducer hn, ← hn]
    exact ftmXorPartialDFAO_computes.1 n
  · rw [thm_transducedSequencePadMatches_eq_none ftmPartialDFAO_computes xorTransducer hex]
    have hm' : ¬ ∃ n : ℕ, zeckendorfNumeration.baseVal n = m := fun ⟨n, hn⟩ ↦
      hex ⟨n, (zeckendorfNumeration.repr_eq_baseMsdDigits_iff n m).mpr hn⟩
    rw [PartialDFAO.computeOpt_def, ftmXorPartialDFAO_computes.2 m hm', Option.map_none]

/-- `xorTransducer.transduce ftm` is Fibonacci-automatic (`zeckendorfNumeration`-automatic). -/
theorem isNumAutomatic_xor_ftm :
    IsNumAutomatic zeckendorfNumeration (xorTransducer.transduce ftm) :=
  ⟨Fin 6, inferInstance, ftmXorPartialDFAO, ftmXorPartialDFAO_computes⟩

private theorem ftm_of_zeck {n : ℕ} {l : List ℕ} (hl : l.IsZeckendorfRep)
    (hs : (l.map Nat.fib).sum = n) : ftm n = decide (l.length % 2 = 1) := by
  rw [ftm, ← hs, Nat.zeckendorfDigitSum_sum_fib_of_isZeckendorfRep hl]

/-- Verification of the initial 20 terms of `ftm` (`arxiv2.tex`, L973) and `T(ftm)` (`L1107`). -/
theorem ftm_and_xor_initial_twenty :
    (List.range 20).map ftm =
      [false, true, true, true, false, true, false, false, true, false,
        false, false, true, true, false, false, false, true, false, true] ∧
    (List.range 20).map (xorTransducer.transduce ftm) =
      [false, true, false, false, true, true, true, false, true, true,
        false, false, true, false, true, false, false, true, true, true] := by
  let reps : List (List ℕ) :=
    [[], [2], [3], [4], [4, 2], [5], [5, 2], [5, 3], [6], [6, 2], [6, 3], [6, 4],
      [6, 4, 2], [7], [7, 2], [7, 3], [7, 4], [7, 4, 2], [7, 5], [7, 5, 2]]
  have hrange : List.range 20 = reps.map (fun l ↦ (l.map Nat.fib).sum) := by
    simp [reps, Nat.fib_add_two, List.range_succ]
  have hrep : ∀ l ∈ reps, l.IsZeckendorfRep := by simp [reps, List.IsZeckendorfRep]
  have hftm : (List.range 20).map ftm =
      [false, true, true, true, false, true, false, false, true, false,
        false, false, true, true, false, false, false, true, false, true] := by
    rw [hrange, List.map_map]
    trans reps.map (fun l ↦ decide (l.length % 2 = 1))
    · exact List.map_congr_left fun l hl ↦ ftm_of_zeck (hrep l hl) rfl
    · decide
  refine ⟨hftm, ?_⟩
  have hlist : (List.range 20).map (xorTransducer.transduce ftm) =
      xorTransducer.transduceList ((List.range 20).map ftm) := by
    refine List.ext_getElem (by simp [UniformTransducer.length_transduceList]) fun i hi _ ↦ ?_
    have hi20 : i < 20 := by simpa using hi
    simp only [List.getElem_map, List.getElem_range]
    exact UniformTransducer.transduce_eq_transduceList_getElem xorTransducer ftm hi20
  rw [hlist, hftm]; decide

/-- Verification of all 17 rows (`m = 0, ..., 16`) of the Fibonacci/base-`2` padding table
(`arxiv2.tex`, L1122–1142). -/
theorem ftm_xor_table_zero_to_sixteen :
    (List.range 17).map (fun m ↦ ftmDetDFAO.output (ftmDetDFAO.eval (baseMsdDigits 2 m))) =
      [some false, some true, some true, none, some true, some false, none, none,
        some true, some false, some false, none, none, none, none, none, some true] ∧
    (List.range 17).map (xorDetTransducer.transduce (extendedSeq ftmPartialDFAO)) =
      [some false, some true, some false, none, some false, some true, none, none,
        some true, some true, some false, none, none, none, none, none, some true] ∧
    (List.range 17).map (fun m ↦ ftmXorPartialDFAO.computeOpt (baseMsdDigits 2 m)) =
      (List.range 17).map (xorDetTransducer.transduce (extendedSeq ftmPartialDFAO)) := by
  let bits : List (List (Fin 2)) :=
    [[], [1], [1, 0], [1, 1], [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1], [1, 0, 0, 0],
      [1, 0, 0, 1], [1, 0, 1, 0], [1, 0, 1, 1], [1, 1, 0, 0], [1, 1, 0, 1], [1, 1, 1, 0],
      [1, 1, 1, 1], [1, 0, 0, 0, 0]]
  have hrange : List.range 17 = bits.map (fun w ↦ Nat.ofDigits 2 (w.map Fin.val).reverse) := by
    decide
  have hvalid : ∀ w ∈ bits, w = [] ∨ w.head? ≠ some 0 := by decide
  refine ⟨?_, ?_, List.map_congr_left fun m _ ↦ ftmXorPartialDFAO_computeOpt_eq_xorDet_transduce m⟩
  · rw [hrange, List.map_map]
    trans bits.map ftmPartialDFAO.computeOpt
    · refine List.map_congr_left fun w hw ↦ ?_
      dsimp only [Function.comp_def]
      rw [ftmDetDFAO_eq_extendPartialDFAO,
        baseMsdDigits_ofDigits_reverse_eq (by omega) (hvalid w hw), output_eval_extendPartialDFAO]
    · decide
  · rw [List.map_congr_left fun m _ ↦ (ftmXorPartialDFAO_computeOpt_eq_xorDet_transduce m).symm,
      hrange, List.map_map]
    trans bits.map ftmXorPartialDFAO.computeOpt
    · refine List.map_congr_left fun w hw ↦ ?_
      dsimp only [Function.comp_def]
      rw [baseMsdDigits_ofDigits_reverse_eq (by omega) (hvalid w hw)]
    · decide

end FibonacciThueMorse

end Papers.arxiv_2303_15203
