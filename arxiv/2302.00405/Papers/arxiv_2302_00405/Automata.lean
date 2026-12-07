module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Narad Rampersad, Jeffrey Shallit,
   "Rudin-Shapiro Sums Via Automata Theory and Logic", arXiv:2302.00405 (v3),
   https://arxiv.org/abs/2302.00405. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.SignedDigit.Basic
public import PaperLib.Computability.AutomaticSequence.Basic
public import Mathlib.Data.Fintype.Option
public import Papers.arxiv_2302_00405.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Computability.AutomaticSequence.PowerBase

/-!
# Base-`4` Rudin–Shapiro DFAO and `(4, 2)`-Synchronized Automata for `s(n)` and `t(n)`

This module formalizes Section 3 (*Automata and logic*) of Narad Rampersad and Jeffrey Shallit,
*Rudin-Shapiro Sums Via Automata Theory and Logic* (`arXiv:2302.00405v3`), under standard Lean
axioms:

1. **Base-$4$ Rudin–Shapiro DFAO** (`rssums3.tex:217-239`, Figure 1):
   explicit $4$-state `rs4DFAO` over `Bool × Fin 2`, exact numbered $4$-state `fig1Rs4DFAO` over
   `Fin 4` matching `rs4.pdf`, leading-zero invariance, full state reachability, and
   $4$-automaticity `isAutomatic_four_rudinShapiroSign`.
2. **`(b₁, b₂)`-synchronized functions** (`rssums3.tex:242-255`): parallel evaluation
   `msdPairValues`, canonical equal-length representation `msdPairWord`, leading-`(0, 0)`
   decomposition `eq_replicate_zero_append_msdPairWord`, `IsSynchronizedBy`, and `IsSynchronized`.
3. **Synchronized automata and Theorem 1** (`rssums3.tex:250-360, 440-465`, Remarks 1–4, Figures
2–4): discrepancy DFAs
   `rssDFA`/`rstDFA`, the exact Myhill–Nerode minimized figure automata `synch1DFA` ($7$ live
   states `0..6`) and `synch2DFA` ($8$ live states `0..7` matching `tt.pdf`), the signed-binary
   automaton `bm2DFA` of Figure 4 (`bm2.pdf`) over `Real.SignedDigit`, induced relations
   `rssRel`/`rstRel`, unique output existence (`test5`, `test6` in Remark 2), functions
   `rssFun`/`rstFun`, step implications (`test1`–`test4`), inductive equality with
   `rudinShapiroS`/`rudinShapiroT`, and $(4, 2)$-synchronization.

## Main declarations

- `Papers.arxiv_2302_00405.rs4DFAO`, `Papers.arxiv_2302_00405.fig1Rs4DFAO`,
  `Papers.arxiv_2302_00405.rs4DFAO_output_eval`,
  `Papers.arxiv_2302_00405.fig1Rs4DFAO_eval_zero_cons`,
  `Papers.arxiv_2302_00405.fig1Rs4DFAO_output_eval`,
  `Papers.arxiv_2302_00405.isAutomatic_four_rudinShapiroSign`.
- `Papers.arxiv_2302_00405.msdPairValues`, `Papers.arxiv_2302_00405.msdPairWord`,
  `Papers.arxiv_2302_00405.IsSynchronizedBy`, `Papers.arxiv_2302_00405.IsSynchronized`.
- `Papers.arxiv_2302_00405.rssDFA`, `Papers.arxiv_2302_00405.rstDFA`,
  `Papers.arxiv_2302_00405.synch1DFA`, `Papers.arxiv_2302_00405.synch2DFA`,
  `Papers.arxiv_2302_00405.signedMsdValue`, `Papers.arxiv_2302_00405.bm2DFA`,
  `Papers.arxiv_2302_00405.bm2DFA_accepts_sound`,
  `Papers.arxiv_2302_00405.existsUnique_bm2DFA_accepts_msdDigits`.
- `Papers.arxiv_2302_00405.rssRel`, `Papers.arxiv_2302_00405.rstRel`,
  `Papers.arxiv_2302_00405.existsUnique_rssRel`, `Papers.arxiv_2302_00405.existsUnique_rstRel`,
  `Papers.arxiv_2302_00405.rssFun`, `Papers.arxiv_2302_00405.rstFun`.
- `Papers.arxiv_2302_00405.rssDFA_accepts_iff`, `Papers.arxiv_2302_00405.rstDFA_accepts_iff`,
  `Papers.arxiv_2302_00405.synch1DFA_accepts_iff`,
  `Papers.arxiv_2302_00405.synch2DFA_accepts_iff`,
  `Papers.arxiv_2302_00405.isSynchronized_rudinShapiroS`,
  `Papers.arxiv_2302_00405.isSynchronized_rudinShapiroT`.

## Source correspondence

- `rssums3.tex:217-239` (`\label{rudin4-aut}`, Figure 1): `rs4Step`, `rs4DFAO`, `fig1Rs4DFAO`,
  `rs4DFAO_eval_invariant`, `rs4DFAO_eval_zero_cons`, `rs4DFAO_output_eval`,
  `rs4DFAO_output_eval_msdDigits`, `fig1Rs4DFAO_eval_zero_cons`, `fig1Rs4DFAO_output_eval`,
  `fig1Rs4DFAO_output_eval_msdDigits`, `rs4DFAO_reachable`, `isAutomatic_four_rudinShapiro`,
  `isAutomatic_four_rudinShapiroSign`.
- `rssums3.tex:242-255`: `msdPairValues`, `msdPairWord`, `IsSynchronizedBy`, `IsSynchronized`.
- `rssums3.tex:250-278` (`\label{synch1}`, Figures 2–3): `rssShift`, `rstShift`,
  `discrepancyDFA`, `rssDFA`, `rstDFA`, `synch1DFA`, `synch2DFA`, `synch1DFA_accepts_eq_rssDFA`,
  `synch2DFA_accepts_eq_rstDFA`.
- `rssums3.tex:440-465` (`\label{remark5}`, Figure 4, Remark 4):
  `signedMsdValue`, `bm2Step`, `bm2DFA`, `bm2DFA_eval_invariant`, `bm2DFA_accepts_sound`,
  `exists_bm2DFA_accepts`, `existsUnique_bm2DFA_accepts_msdDigits`.
- `rssums3.tex:280-317` (Theorem 1, `test1`–`test4`): `rssFun_zero`, `rstFun_zero`,
  `rssRel_succ_of_rs4_eq_one`, `rssRel_succ_of_rs4_eq_neg_one`, `rstRel_succ_add_one`,
  `rstRel_succ_sub_one`, `rssFun_succ`, `rstFun_succ`, `rssFun_eq_rudinShapiroS`,
  `rstFun_eq_rudinShapiroT`, `rssDFA_accepts_iff`, `rstDFA_accepts_iff`, `synch1DFA_accepts_iff`,
  `synch2DFA_accepts_iff`, `isSynchronizedBy_synch1DFA`, `isSynchronizedBy_synch2DFA`,
  `isSynchronized_rudinShapiroS`, `isSynchronized_rudinShapiroT`.
- `rssums3.tex:332-349` (Remark 2, `test5`, `test6`): `existsUnique_rssRel`,
  `existsUnique_rstRel`, `rudinShapiroT_nonneg_of_rstDFA`.
-/

public section

namespace Papers.arxiv_2302_00405

open PaperLib

/-! ### Base-`4` Rudin–Shapiro DFAO (`rs4DFAO`) -/

/-- Transition function of the $4$-state base-$4$ Rudin–Shapiro DFAO on `Bool × Fin 2`, tracking
the Boolean Rudin–Shapiro parity and the least-significant bit of the input read so far. -/
def rs4Step (q : Bool × Fin 2) (d : Fin 4) : Bool × Fin 2 :=
  match d.val with
  | 0 => (q.1, 0)
  | 1 => (q.1, 1)
  | 2 => (if q.2 = 1 then !q.1 else q.1, 0)
  | _ => (if q.2 = 1 then q.1 else !q.1, 1)

/-- Explicit $4$-state base-$4$ deterministic finite automaton with output computing the
Rudin–Shapiro sign $a(n) \in \{-1, 1\}$ from most-significant-digit base-$4$ words. -/
def rs4DFAO : TauCeti.DFAO (Fin 4) (Bool × Fin 2) ℤ where
  step := rs4Step
  start := (false, 0)
  output q := if q.1 then -1 else 1

/-- Unfolded structure equality for `rs4DFAO`. -/
theorem rs4DFAO_def :
    rs4DFAO =
      { step := rs4Step, start := (false, 0), output := fun q ↦ if q.1 then -1 else 1 } := by rfl

/-- Transition function projection for `rs4DFAO`. -/
@[simp]
theorem rs4DFAO_step (q : Bool × Fin 2) (d : Fin 4) : rs4DFAO.step q d = rs4Step q d := by rfl

/-- Initial state `(false, 0)` of `rs4DFAO`. -/
@[simp]
theorem rs4DFAO_start : rs4DFAO.start = (false, 0) := by rfl

/-- Output sign projection `if q.1 then -1 else 1` of `rs4DFAO`. -/
@[simp]
theorem rs4DFAO_output (q : Bool × Fin 2) : rs4DFAO.output q = if q.1 then -1 else 1 := by rfl

/-- Single-digit step invariant for `rs4Step`: reading base-$4$ digit $d$ updates the state from
$n$ to $4n + d$. -/
theorem rs4Step_invariant (n : ℕ) (d : Fin 4) :
    rs4Step (TauCeti.rudinShapiro n, Fin.ofNat 2 n) d =
      (TauCeti.rudinShapiro (4 * n + d.val), Fin.ofNat 2 (4 * n + d.val)) := by
  have h42 : TauCeti.rudinShapiro (4 * n + 2) =
      if n % 2 = 1 then !TauCeti.rudinShapiro n else TauCeti.rudinShapiro n := by
    rw [show 4 * n + 2 = 2 * (2 * n + 1) by ring, TauCeti.rudinShapiro_two_mul,
      TauCeti.rudinShapiro_two_mul_add_one]
  have hsnd : ∀ q : Bool × Fin 2, (rs4Step q d).2 = Fin.ofNat 2 (4 * n + d.val) := fun q ↦ by
    fin_cases d <;> apply Fin.ext <;>
      (dsimp only [rs4Step]; simp only [Fin.val_ofNat, Fin.val_zero, Fin.val_one]; omega)
  refine Prod.ext ?_ (hsnd _)
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · rw [show Fin.ofNat 2 n = 0 from Fin.ext hn]
    fin_cases d <;> simp [rs4Step, h42, TauCeti.rudinShapiro_four_mul_add_three,
      TauCeti.rudinShapiro_two_mul_add_one, hn]
  · rw [show Fin.ofNat 2 n = 1 from Fin.ext hn]
    fin_cases d <;> simp [rs4Step, h42, TauCeti.rudinShapiro_four_mul_add_three,
      TauCeti.rudinShapiro_two_mul_add_one, hn]

/-- Exact state invariant of `rs4DFAO`: on any base-$4$ word $w$, `rs4DFAO.eval w` records
`TauCeti.rudinShapiro [w]_4` and `[w]_4 mod 2`. -/
theorem rs4DFAO_eval_invariant (w : List (Fin 4)) :
    rs4DFAO.eval w = (TauCeti.rudinShapiro (msdValue 4 w), Fin.ofNat 2 (msdValue 4 w)) := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton xs d ih =>
    rw [TauCeti.DFAO.eval_append_singleton, rs4DFAO_step, ih, msdValue_snoc,
      mul_comm (msdValue 4 xs) 4, rs4Step_invariant]

/-- Prepending a leading zero to a base-$4$ word does not change the state reached by `rs4DFAO`. -/
theorem rs4DFAO_eval_zero_cons (w : List (Fin 4)) :
    rs4DFAO.eval ((0 : Fin 4) :: w) = rs4DFAO.eval w := by
  rw [rs4DFAO_eval_invariant, rs4DFAO_eval_invariant, msdValue_zero_cons]

/-- On every base-$4$ word $w$ (including words with leading zeros), `rs4DFAO` outputs the
Rudin–Shapiro sign $a([w]_4)$. -/
theorem rs4DFAO_output_eval (w : List (Fin 4)) :
    rs4DFAO.output (rs4DFAO.eval w) = TauCeti.rudinShapiroSign (msdValue 4 w) := by
  rw [rs4DFAO_eval_invariant, rs4DFAO_output, TauCeti.rudinShapiroSign_def]

/-- Evaluating `rs4DFAO` on the canonical base-$4$ expansion $(n)_4$ yields $a(n)$. -/
theorem rs4DFAO_output_eval_msdDigits (n : ℕ) :
    rs4DFAO.output (rs4DFAO.eval (msdDigits 4 n)) = TauCeti.rudinShapiroSign n := by
  rw [rs4DFAO_output_eval, msdValue_msdDigits (by decide)]

/-- Every state in `Bool × Fin 2` is reachable in `rs4DFAO` (witnessed by $n = 0, 1, 6, 3$). -/
theorem rs4DFAO_reachable : rs4DFAO.reachable = Set.univ := by
  ext ⟨b, par⟩; simp only [Set.mem_univ, iff_true, TauCeti.DFAO.mem_reachable_iff]
  cases b <;> fin_cases par
  · exact ⟨[], by simp⟩
  · exact ⟨[1], by simp [rs4Step]⟩
  · exact ⟨[1, 2], by simp [rs4Step]⟩
  · exact ⟨[3], by simp [rs4Step]⟩

/-- The Boolean Rudin–Shapiro sequence is $4$-automatic by Cobham's power-base theorem. -/
theorem isAutomatic_four_rudinShapiro : TauCeti.IsAutomatic 4 TauCeti.rudinShapiro := by
  change TauCeti.IsAutomatic (2 ^ 2) TauCeti.rudinShapiro
  exact (TauCeti.isAutomatic_pow_iff (by decide) (by decide)).mpr TauCeti.isAutomatic_rudinShapiro

/-- The $\pm 1$-valued Rudin–Shapiro sign sequence $a(n)$ is $4$-automatic. -/
theorem isAutomatic_four_rudinShapiroSign : TauCeti.IsAutomatic 4 TauCeti.rudinShapiroSign := by
  change TauCeti.IsAutomatic (2 ^ 2) TauCeti.rudinShapiroSign
  exact (TauCeti.isAutomatic_pow_iff (by decide) (by decide)).mpr
    TauCeti.isAutomatic_rudinShapiroSign

/-! ### `(b₁, b₂)`-Synchronized Relations and Functions -/

/-- Parallel most-significant-digit base-$(b_1, b_2)$ numerical evaluation of a word over
`Fin b₁ × Fin b₂`. -/
def msdPairValues (b₁ b₂ : ℕ) (w : List (Fin b₁ × Fin b₂)) : ℕ × ℕ :=
  (msdValue b₁ (w.map Prod.fst), msdValue b₂ (w.map Prod.snd))

/-- Unfolded pair formula for `msdPairValues`. -/
theorem msdPairValues_def (b₁ b₂ : ℕ) (w : List (Fin b₁ × Fin b₂)) :
    msdPairValues b₁ b₂ w = (msdValue b₁ (w.map Prod.fst), msdValue b₂ (w.map Prod.snd)) := by rfl

/-- Evaluating the empty parallel word yields `(0, 0)`. -/
@[simp]
theorem msdPairValues_nil (b₁ b₂ : ℕ) : msdPairValues b₁ b₂ [] = (0, 0) := by
  simp [msdPairValues_def]

/-- Prepending a leading `(0, 0)` pair preserves `msdPairValues`. -/
@[simp]
theorem msdPairValues_zero_cons (b₁ b₂ : ℕ) [NeZero b₁] [NeZero b₂]
    (w : List (Fin b₁ × Fin b₂)) :
    msdPairValues b₁ b₂ ((0, 0) :: w) = msdPairValues b₁ b₂ w := by simp [msdPairValues_def]

private lemma msdValue_replicate_zero_append (b : ℕ) [NeZero b] (k : ℕ) (u : List (Fin b)) :
    msdValue b (List.replicate k (0 : Fin b) ++ u) = msdValue b u := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.cons_append, msdValue_zero_cons, ih]

/-- Canonical equal-length parallel base-$(b_1, b_2)$ representation of $(n, y) \in \mathbb{N}^2$,
obtained by left-padding the shorter of $(n)_{b_1}$ and $(y)_{b_2}$ with leading zeros. -/
def msdPairWord (b₁ b₂ : ℕ) [NeZero b₁] [NeZero b₂] (n y : ℕ) : List (Fin b₁ × Fin b₂) :=
  let L := max (msdDigits b₁ n).length (msdDigits b₂ y).length
  List.zip (List.replicate (L - (msdDigits b₁ n).length) 0 ++ msdDigits b₁ n)
    (List.replicate (L - (msdDigits b₂ y).length) 0 ++ msdDigits b₂ y)

/-- Unfolded formula for `msdPairWord`. -/
theorem msdPairWord_def (b₁ b₂ : ℕ) [NeZero b₁] [NeZero b₂] (n y : ℕ) :
    msdPairWord b₁ b₂ n y =
      let L := max (msdDigits b₁ n).length (msdDigits b₂ y).length
      List.zip (List.replicate (L - (msdDigits b₁ n).length) 0 ++ msdDigits b₁ n)
        (List.replicate (L - (msdDigits b₂ y).length) 0 ++ msdDigits b₂ y) := by rfl

/-- Evaluating `msdPairWord b₁ b₂ n y` recovers `(n, y)` whenever $b_1 \ge 2$ and $b_2 \ge 2$. -/
@[simp]
theorem msdPairValues_msdPairWord {b₁ b₂ : ℕ} [NeZero b₁] [NeZero b₂] (hb₁ : 2 ≤ b₁)
    (hb₂ : 2 ≤ b₂) (n y : ℕ) :
    msdPairValues b₁ b₂ (msdPairWord b₁ b₂ n y) = (n, y) := by
  let L := max (msdDigits b₁ n).length (msdDigits b₂ y).length
  have hL : L = max (msdDigits b₁ n).length (msdDigits b₂ y).length := rfl
  have hlen : (List.replicate (L - (msdDigits b₁ n).length) (0 : Fin b₁) ++ msdDigits b₁ n).length =
      (List.replicate (L - (msdDigits b₂ y).length) (0 : Fin b₂) ++ msdDigits b₂ y).length := by
    simp only [List.length_append, List.length_replicate]; omega
  rw [msdPairValues_def, msdPairWord, List.map_fst_zip (le_of_eq hlen),
    List.map_snd_zip (le_of_eq hlen.symm), msdValue_replicate_zero_append,
    msdValue_replicate_zero_append, msdValue_msdDigits hb₁, msdValue_msdDigits hb₂]

private lemma eq_replicate_zero_append_msdDigits {b : ℕ} [NeZero b] (hb : 2 ≤ b)
    (u : List (Fin b)) :
    (msdDigits b (msdValue b u)).length ≤ u.length ∧
      u = List.replicate (u.length - (msdDigits b (msdValue b u)).length) 0 ++
        msdDigits b (msdValue b u) := by
  induction u with
  | nil => simp
  | cons d xs ih =>
    rcases eq_or_ne d 0 with rfl | hd
    · rw [msdValue_zero_cons]; obtain ⟨hlen, heq⟩ := ih; simp only [List.length_cons]
      refine ⟨by omega, ?_⟩
      rw [show xs.length + 1 - (msdDigits b (msdValue b xs)).length =
        (xs.length - (msdDigits b (msdValue b xs)).length) + 1 by omega,
        List.replicate_succ, List.cons_append, ← heq]
    · rw [← eq_msdDigits_of_msdValue_eq (x := d :: xs) hb rfl (fun _ ↦ hd)]; simp

/-- Every parallel base-$(b_1, b_2)$ word $w$ decomposes into a prefix of `(0, 0)` padding symbols
followed by `msdPairWord b₁ b₂ [w₁]_{b₁} [w₂]_{b₂}`. -/
theorem eq_replicate_zero_append_msdPairWord {b₁ b₂ : ℕ} [NeZero b₁] [NeZero b₂] (hb₁ : 2 ≤ b₁)
    (hb₂ : 2 ≤ b₂) (w : List (Fin b₁ × Fin b₂)) :
    w = List.replicate
      (w.length -
        (msdPairWord b₁ b₂ (msdValue b₁ (w.map Prod.fst)) (msdValue b₂ (w.map Prod.snd))).length)
      (0, 0) ++
      msdPairWord b₁ b₂ (msdValue b₁ (w.map Prod.fst)) (msdValue b₂ (w.map Prod.snd)) := by
  obtain ⟨hl₁, hu₁⟩ := eq_replicate_zero_append_msdDigits hb₁ (w.map Prod.fst)
  obtain ⟨hl₂, hu₂⟩ := eq_replicate_zero_append_msdDigits hb₂ (w.map Prod.snd)
  rw [List.length_map] at hl₁ hl₂ hu₁ hu₂
  set n := msdValue b₁ (w.map Prod.fst)
  set y := msdValue b₂ (w.map Prod.snd)
  let L := max (msdDigits b₁ n).length (msdDigits b₂ y).length
  have hL : L = max (msdDigits b₁ n).length (msdDigits b₂ y).length := rfl
  have hplen : (msdPairWord b₁ b₂ n y).length = L := by
    simp only [msdPairWord, List.length_zip, List.length_append, List.length_replicate]; omega
  have h12 : (List.replicate (L - (msdDigits b₁ n).length) (0 : Fin b₁) ++ msdDigits b₁ n).length =
      (List.replicate (L - (msdDigits b₂ y).length) (0 : Fin b₂) ++ msdDigits b₂ y).length := by
    simp only [List.length_append, List.length_replicate]; omega
  rw [hplen]
  set rhs := List.replicate (w.length - L) ((0 : Fin b₁), (0 : Fin b₂)) ++ msdPairWord b₁ b₂ n y
  have hzip : ∀ l : List (Fin b₁ × Fin b₂), List.zip (l.map Prod.fst) (l.map Prod.snd) = l := by
    intro l; induction l with | nil => rfl | cons x xs ih => simp [ih]
  rw [← hzip w, ← hzip rhs]; congr 1
  · rw [List.map_append, List.map_replicate, msdPairWord, List.map_fst_zip (le_of_eq h12),
      ← List.append_assoc, ← List.replicate_add,
      ← show w.length - (msdDigits b₁ n).length =
        w.length - L + (L - (msdDigits b₁ n).length) by omega, ← hu₁]
  · rw [List.map_append, List.map_replicate, msdPairWord, List.map_snd_zip (le_of_eq h12.symm),
      ← List.append_assoc, ← List.replicate_add,
      ← show w.length - (msdDigits b₂ y).length =
        w.length - L + (L - (msdDigits b₂ y).length) by omega, ← hu₂]

/-- A deterministic finite automaton `M` over `Fin b₁ × Fin b₂` synchronizes a binary relation
`R : ℕ → ℕ → Prop` when `M` accepts a parallel digit word $w$ if and only if
$R([w_1]_{b_1}, [w_2]_{b_2})$ holds. -/
def IsSynchronizedBy {b₁ b₂ : ℕ} {Q : Type*} (M : DFA (Fin b₁ × Fin b₂) Q)
    (R : ℕ → ℕ → Prop) : Prop :=
  ∀ w : List (Fin b₁ × Fin b₂),
    w ∈ M.accepts ↔ R (msdValue b₁ (w.map Prod.fst)) (msdValue b₂ (w.map Prod.snd))

/-- Unfolded universal formula for `IsSynchronizedBy`. -/
theorem isSynchronizedBy_iff {b₁ b₂ : ℕ} {Q : Type*} {M : DFA (Fin b₁ × Fin b₂) Q}
    {R : ℕ → ℕ → Prop} :
    IsSynchronizedBy M R ↔
      ∀ w : List (Fin b₁ × Fin b₂),
        w ∈ M.accepts ↔ R (msdValue b₁ (w.map Prod.fst)) (msdValue b₂ (w.map Prod.snd)) := by rfl

/-- Acceptance in any synchronized DFA is invariant under prepending leading `(0, 0)` pairs. -/
theorem IsSynchronizedBy.zero_cons_mem_accepts_iff {b₁ b₂ : ℕ} [NeZero b₁] [NeZero b₂] {Q : Type*}
    {M : DFA (Fin b₁ × Fin b₂) Q} {R : ℕ → ℕ → Prop} (hM : IsSynchronizedBy M R)
    (w : List (Fin b₁ × Fin b₂)) :
    ((0, 0) :: w) ∈ M.accepts ↔ w ∈ M.accepts := by rw [hM ((0, 0) :: w), hM w]; simp

private lemma dfa_eval_replicate_zero_append {b₁ b₂ : ℕ} [NeZero b₁] [NeZero b₂] {Q : Type*}
    (M : DFA (Fin b₁ × Fin b₂) Q) (h0 : M.step M.start (0, 0) = M.start) (k : ℕ)
    (w : List (Fin b₁ × Fin b₂)) :
    M.eval (List.replicate k (0, 0) ++ w) = M.eval w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    change M.evalFrom (M.step M.start (0, 0)) (List.replicate k (0, 0) ++ w) = M.eval w
    rw [h0]; exact ih

/-- A DFA whose start state is fixed by `(0, 0)` synchronizes `R` if and only if it agrees with `R`
on every canonical equal-length word `msdPairWord b₁ b₂ n y`. -/
theorem isSynchronizedBy_iff_msdPairWord {b₁ b₂ : ℕ} [NeZero b₁] [NeZero b₂] (hb₁ : 2 ≤ b₁)
    (hb₂ : 2 ≤ b₂) {Q : Type*} (M : DFA (Fin b₁ × Fin b₂) Q)
    (h0 : M.step M.start (0, 0) = M.start) (R : ℕ → ℕ → Prop) :
    IsSynchronizedBy M R ↔ ∀ n y : ℕ, msdPairWord b₁ b₂ n y ∈ M.accepts ↔ R n y := by
  constructor
  · intro hM n y
    have hw := hM (msdPairWord b₁ b₂ n y)
    have hval := msdPairValues_msdPairWord (b₁ := b₁) (b₂ := b₂) hb₁ hb₂ n y
    rw [msdPairValues_def, Prod.mk.injEq] at hval; rw [hval.1, hval.2] at hw; exact hw
  · intro hpair w
    conv_lhs => rw [eq_replicate_zero_append_msdPairWord hb₁ hb₂ w, DFA.mem_accepts,
      dfa_eval_replicate_zero_append M h0, ← DFA.mem_accepts]
    exact hpair _ _

/-- A function $f : \mathbb{N} \to \mathbb{N}$ is $(b_1, b_2)$-synchronized if its graph
$\{(n, x) \mid f(n) = x\}$ is synchronized by a finite-state deterministic automaton over
`Fin b₁ × Fin b₂`. -/
def IsSynchronized (b₁ b₂ : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (M : DFA (Fin b₁ × Fin b₂) Q),
    IsSynchronizedBy M (fun n x ↦ f n = x)

/-- Unfolded existential formula for `IsSynchronized`. -/
theorem isSynchronized_iff {b₁ b₂ : ℕ} {f : ℕ → ℕ} :
    IsSynchronized b₁ b₂ f ↔
      ∃ (Q : Type) (_ : Fintype Q) (M : DFA (Fin b₁ × Fin b₂) Q),
        IsSynchronizedBy M (fun n x ↦ f n = x) := by rfl

/-- Constructor packaging a finite-state `DFA` witness into `IsSynchronized`. -/
theorem IsSynchronized.of_dfa {b₁ b₂ : ℕ} {Q : Type} [Finite Q] (M : DFA (Fin b₁ × Fin b₂) Q)
    {f : ℕ → ℕ} (hM : IsSynchronizedBy M (fun n x ↦ f n = x)) :
    IsSynchronized b₁ b₂ f := by
  have hfin : Fintype Q := Fintype.ofFinite Q
  exact ⟨Q, hfin, M, hM⟩

/-! ### Explicit `(4, 2)`-Synchronized Automata `rssDFA` and `rstDFA` -/

/-- Encodes a discrepancy $\delta \in [-(B - 1), B]$ together with `(b, par)` into
`Option (Fin (2 * B) × Bool × Fin 2)`, sending out-of-window discrepancies to `none`. -/
def discrepancyEncode (B : ℕ) (δ : ℤ) (b : Bool) (par : Fin 2) :
    Option (Fin (2 * B) × Bool × Fin 2) :=
  let off : ℤ := (B : ℤ) - 1
  if h : 0 ≤ δ + off ∧ δ + off < 2 * (B : ℤ) then
    some (⟨(δ + off).toNat, by omega⟩, b, par)
  else none

/-- Bounded-discrepancy $(4, 2)$-synchronized DFA parameterized by shift bound $B \ge 1$ and
base-$4$ step increment `shift`. -/
def discrepancyDFA (B : ℕ) (hB : 1 ≤ B) (shift : Bool → Fin 2 → Fin 4 → ℤ) :
    DFA (Fin 4 × Fin 2) (Option (Fin (2 * B) × Bool × Fin 2)) where
  step q d :=
    match q with
    | none => none
    | some (k, b, par) =>
      let q' := rs4Step (b, par) d.1
      discrepancyEncode B (2 * ((k.val : ℤ) - ((B : ℤ) - 1)) + shift b par d.1 - (d.2.val : ℤ))
        q'.1 q'.2
  start := some (⟨B, by omega⟩, false, 0)
  accept := {q | (match q with | some (k, _, _) => k == ⟨B - 1, by omega⟩ | none => false) = true}

private lemma discrepancyDFA_eval_eq {B : ℕ} (hB : 1 ≤ B) (shift : Bool → Fin 2 → Fin 4 → ℤ)
    (F : ℕ → ℤ) (hF0 : F 0 = 1)
    (hrec : ∀ n (d₄ : Fin 4), F (4 * n + d₄.val) =
      2 * F n + shift (TauCeti.rudinShapiro n) (Fin.ofNat 2 n) d₄)
    (hbnd : ∀ b par d₄, -(B : ℤ) ≤ shift b par d₄ ∧ shift b par d₄ ≤ (B : ℤ))
    (w : List (Fin 4 × Fin 2)) :
    (discrepancyDFA B hB shift).eval w =
      discrepancyEncode B (F (msdValue 4 (w.map Prod.fst)) - (msdValue 2 (w.map Prod.snd) : ℤ))
        (TauCeti.rudinShapiro (msdValue 4 (w.map Prod.fst)))
        (Fin.ofNat 2 (msdValue 4 (w.map Prod.fst))) := by
  induction w using List.reverseRecOn with
  | nil =>
    simp only [DFA.eval_nil, List.map_nil, msdValue_nil, hF0, Nat.cast_zero,
      TauCeti.rudinShapiro_zero, discrepancyDFA, discrepancyEncode]
    have hwin : 0 ≤ 1 - 0 + ((B : ℤ) - 1) ∧ 1 - 0 + ((B : ℤ) - 1) < 2 * (B : ℤ) := by omega
    rw [dite_eq_left_of_eq_true (eq_true hwin)]
    congr 2; apply Fin.ext; dsimp only; omega
  | append_singleton xs d ih =>
    rw [DFA.eval_append_singleton, ih]
    set n := msdValue 4 (xs.map Prod.fst)
    set y := msdValue 2 (xs.map Prod.snd)
    let b := TauCeti.rudinShapiro n
    let par := Fin.ofNat 2 n
    set δ := F n - (y : ℤ)
    have hsh := hbnd b par d.1
    have hd2 : d.2.val < 2 := d.2.isLt
    have hstep_enc : (discrepancyDFA B hB shift).step (discrepancyEncode B δ b par) d =
        discrepancyEncode B (2 * δ + shift b par d.1 - (d.2.val : ℤ))
          (rs4Step (b, par) d.1).1 (rs4Step (b, par) d.1).2 := by
      by_cases hδ : 0 ≤ δ + ((B : ℤ) - 1) ∧ δ + ((B : ℤ) - 1) < 2 * (B : ℤ)
      · have henc : discrepancyEncode B δ b par =
            some (⟨(δ + ((B : ℤ) - 1)).toNat, by omega⟩, b, par) := by simp [discrepancyEncode, hδ]
        have hk : ((⟨(δ + ((B : ℤ) - 1)).toNat, by omega⟩ : Fin (2 * B)).val : ℤ) -
            ((B : ℤ) - 1) = δ := by
          have := Int.toNat_of_nonneg hδ.1; dsimp only; omega
        rw [henc]; dsimp only [discrepancyDFA]; rw [hk]
      · have henc1 : discrepancyEncode B δ b par = none := by simp [discrepancyEncode, hδ]
        have hout : ¬(0 ≤ (2 * δ + shift b par d.1 - (d.2.val : ℤ)) + ((B : ℤ) - 1) ∧
            (2 * δ + shift b par d.1 - (d.2.val : ℤ)) + ((B : ℤ) - 1) < 2 * (B : ℤ)) := by omega
        rw [henc1]; dsimp only [discrepancyDFA]
        rw [discrepancyEncode, dite_eq_right_of_eq_false (eq_false hout)]
    rw [hstep_enc, rs4Step_invariant n d.1, List.map_append, List.map_singleton, msdValue_snoc,
      mul_comm n 4, List.map_append, List.map_singleton, msdValue_snoc, mul_comm y 2, hrec]
    congr 1; push_cast; ring

private lemma discrepancyEncode_mem_accept_iff {B : ℕ} (hB : 1 ≤ B)
    (shift : Bool → Fin 2 → Fin 4 → ℤ) (δ : ℤ) (b : Bool) (par : Fin 2) :
    discrepancyEncode B δ b par ∈ (discrepancyDFA B hB shift).accept ↔ δ = 0 := by
  by_cases h : 0 ≤ δ + ((B : ℤ) - 1) ∧ δ + ((B : ℤ) - 1) < 2 * (B : ℤ)
  · have henc : discrepancyEncode B δ b par =
        some (⟨(δ + ((B : ℤ) - 1)).toNat, by omega⟩, b, par) := by simp [discrepancyEncode, h]
    rw [henc]
    change ((⟨(δ + ((B : ℤ) - 1)).toNat, _⟩ : Fin (2 * B)) == ⟨B - 1, _⟩) = true ↔ δ = 0
    rw [beq_iff_eq, Fin.ext_iff]; dsimp only; omega
  · have henc : discrepancyEncode B δ b par = none := by simp [discrepancyEncode, h]
    rw [henc]; change false = true ↔ δ = 0
    exact ⟨Bool.noConfusion, fun h0 ↦ False.elim (h ⟨by omega, by omega⟩)⟩

private lemma parity_sign_eq (n : ℕ) :
    (if Fin.ofNat 2 n = 1 then -TauCeti.rudinShapiroSign n else TauCeti.rudinShapiroSign n) =
      (-1 : ℤ) ^ n * TauCeti.rudinShapiroSign n := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [show Fin.ofNat 2 (2 * m) = 0 from Fin.ext (by simp), (even_two_mul m).neg_one_pow, one_mul]
    rfl
  · rw [show Fin.ofNat 2 (2 * m + 1) = 1 from
      Fin.ext (by simp only [Fin.val_ofNat, Fin.val_one]; omega),
      (odd_two_mul_add_one m).neg_one_pow, neg_one_mul]
    rfl

/-- Base-$4$ step increment $s(4n + d_4) - 2 s(n) \in \{-1, 0, 1\}$. -/
def rssShift (b : Bool) (par : Fin 2) (d₄ : Fin 4) : ℤ :=
  let sign : ℤ := if b then -1 else 1
  match d₄.val with
  | 0 => -sign
  | 2 => if par = 1 then -sign else sign
  | _ => 0

/-- Base-$4$ step increment $t(4n + d_4) - 2 t(n) \in \{-3, -2, -1, 0, 1, 2, 3\}$. -/
def rstShift (b : Bool) (par : Fin 2) (d₄ : Fin 4) : ℤ :=
  let sign : ℤ := if b then -1 else 1
  let pSign : ℤ := if par = 1 then -sign else sign
  match d₄.val with
  | 0 => sign - 2 * pSign
  | 1 => -2 * pSign
  | 2 => -pSign
  | _ => 0

/-- Explicit $9$-state $(4, 2)$-synchronized DFA computing $s(n)$. -/
def rssDFA : DFA (Fin 4 × Fin 2) (Option (Fin 2 × Bool × Fin 2)) :=
  discrepancyDFA 1 (by decide) rssShift

/-- Explicit $25$-state $(4, 2)$-synchronized DFA computing $t(n)$. -/
def rstDFA : DFA (Fin 4 × Fin 2) (Option (Fin 6 × Bool × Fin 2)) :=
  discrepancyDFA 3 (by decide) rstShift

/-- Exact state evaluation invariant of `rssDFA` on every parallel base-$(4, 2)$ word $w$. -/
theorem rssDFA_eval_eq (w : List (Fin 4 × Fin 2)) :
    rssDFA.eval w =
      discrepancyEncode 1
        (rudinShapiroS (msdValue 4 (w.map Prod.fst)) - (msdValue 2 (w.map Prod.snd) : ℤ))
        (TauCeti.rudinShapiro (msdValue 4 (w.map Prod.fst)))
        (Fin.ofNat 2 (msdValue 4 (w.map Prod.fst))) := by
  refine discrepancyDFA_eval_eq (by decide) rssShift rudinShapiroS rudinShapiroS_zero ?_ ?_ w
  · intro n d₄; fin_cases d₄
    · change rudinShapiroS (4 * n + 0) = _; rw [add_zero, rudinShapiroS_four_mul]
      simp only [rssShift, ← TauCeti.rudinShapiroSign_def]; ring
    · simp [rudinShapiroS_four_mul_add_one, rssShift]
    · change rudinShapiroS (4 * n + 2) = _; rw [rudinShapiroS_four_mul_add_two]
      simp only [rssShift, ← TauCeti.rudinShapiroSign_def, parity_sign_eq]
    · simp [rudinShapiroS_four_mul_add_three, rssShift]
  · intro b par d₄; cases b <;> fin_cases par <;> fin_cases d₄ <;> decide

/-- Exact state evaluation invariant of `rstDFA` on every parallel base-$(4, 2)$ word $w$. -/
theorem rstDFA_eval_eq (w : List (Fin 4 × Fin 2)) :
    rstDFA.eval w =
      discrepancyEncode 3
        (rudinShapiroT (msdValue 4 (w.map Prod.fst)) - (msdValue 2 (w.map Prod.snd) : ℤ))
        (TauCeti.rudinShapiro (msdValue 4 (w.map Prod.fst)))
        (Fin.ofNat 2 (msdValue 4 (w.map Prod.fst))) := by
  refine discrepancyDFA_eval_eq (by decide) rstShift rudinShapiroT rudinShapiroT_zero ?_ ?_ w
  · intro n d₄; obtain ⟨h0, h1, h2⟩ := rudinShapiroT_four_mul_uniform n; fin_cases d₄
    · change rudinShapiroT (4 * n + 0) = _; rw [add_zero, h0]
      simp only [rstShift, ← TauCeti.rudinShapiroSign_def, parity_sign_eq]; ring
    · change rudinShapiroT (4 * n + 1) = _; rw [h1]
      simp only [rstShift, ← TauCeti.rudinShapiroSign_def, parity_sign_eq]; ring
    · change rudinShapiroT (4 * n + 2) = _; rw [h2]
      simp only [rstShift, ← TauCeti.rudinShapiroSign_def, parity_sign_eq]; ring
    · simp [rudinShapiroT_four_mul_add_three, rstShift]
  · intro b par d₄; cases b <;> fin_cases par <;> fin_cases d₄ <;> decide

/-! ### Relations `rssRel`, `rstRel`, Functionality, Inductive Verification, and Synchronization -/

/-- Binary relation on $\mathbb{N} \times \mathbb{N}$ recognized by `rssDFA`. -/
def rssRel (n y : ℕ) : Prop :=
  ∃ w : List (Fin 4 × Fin 2), msdPairValues 4 2 w = (n, y) ∧ w ∈ rssDFA.accepts

/-- Unfolded existential definition of `rssRel`. -/
theorem rssRel_def (n y : ℕ) :
    rssRel n y ↔ ∃ w : List (Fin 4 × Fin 2), msdPairValues 4 2 w = (n, y) ∧ w ∈ rssDFA.accepts := by
  rfl

/-- Binary relation on $\mathbb{N} \times \mathbb{N}$ recognized by `rstDFA`. -/
def rstRel (n y : ℕ) : Prop :=
  ∃ w : List (Fin 4 × Fin 2), msdPairValues 4 2 w = (n, y) ∧ w ∈ rstDFA.accepts

/-- Unfolded existential definition of `rstRel`. -/
theorem rstRel_def (n y : ℕ) :
    rstRel n y ↔ ∃ w : List (Fin 4 × Fin 2), msdPairValues 4 2 w = (n, y) ∧ w ∈ rstDFA.accepts := by
  rfl

private lemma syncRel_iff_msdPairWord {Q : Type*} (M : DFA (Fin 4 × Fin 2) Q)
    (h0 : M.step M.start (0, 0) = M.start) (n y : ℕ) :
    (∃ w : List (Fin 4 × Fin 2), msdPairValues 4 2 w = (n, y) ∧ w ∈ M.accepts) ↔
      msdPairWord 4 2 n y ∈ M.accepts := by
  refine ⟨?_, fun hw ↦ ⟨_, msdPairValues_msdPairWord (by decide) (by decide) n y, hw⟩⟩
  rintro ⟨w, hval, hw⟩
  rw [msdPairValues_def, Prod.mk.injEq] at hval
  rwa [eq_replicate_zero_append_msdPairWord (by decide) (by decide) w, hval.1, hval.2,
    DFA.mem_accepts, dfa_eval_replicate_zero_append M h0, ← DFA.mem_accepts] at hw

/-- Leading-`(0, 0)` invariance ensures `rssRel n y` holds if and only if `rssDFA` accepts
`msdPairWord 4 2 n y`. -/
theorem rssRel_iff_msdPairWord (n y : ℕ) :
    rssRel n y ↔ msdPairWord 4 2 n y ∈ rssDFA.accepts := by
  exact syncRel_iff_msdPairWord rssDFA (by decide) n y

/-- Leading-`(0, 0)` invariance ensures `rstRel n y` holds if and only if `rstDFA` accepts
`msdPairWord 4 2 n y`. -/
theorem rstRel_iff_msdPairWord (n y : ℕ) :
    rstRel n y ↔ msdPairWord 4 2 n y ∈ rstDFA.accepts := by
  exact syncRel_iff_msdPairWord rstDFA (by decide) n y

/-- `rssDFA` synchronizes its induced numerical relation `rssRel` across all words. -/
theorem isSynchronizedBy_rssDFA_rssRel : IsSynchronizedBy rssDFA rssRel := by
  rw [isSynchronizedBy_iff_msdPairWord (by decide) (by decide) rssDFA (by decide)]
  exact fun n y ↦ (rssRel_iff_msdPairWord n y).symm

/-- `rstDFA` synchronizes its induced numerical relation `rstRel` across all words. -/
theorem isSynchronizedBy_rstDFA_rstRel : IsSynchronizedBy rstDFA rstRel := by
  rw [isSynchronizedBy_iff_msdPairWord (by decide) (by decide) rstDFA (by decide)]
  exact fun n y ↦ (rstRel_iff_msdPairWord n y).symm

private lemma rssRel_iff_eq_rudinShapiroS (n y : ℕ) :
    rssRel n y ↔ rudinShapiroS n = (y : ℤ) := by
  rw [rssRel_iff_msdPairWord, DFA.mem_accepts, rssDFA_eval_eq]
  refine (discrepancyEncode_mem_accept_iff (by decide) rssShift _ _ _).trans ?_
  have hval := msdPairValues_msdPairWord (b₁ := 4) (b₂ := 2) (by decide) (by decide) n y
  rw [msdPairValues_def, Prod.mk.injEq] at hval; rw [hval.1, hval.2, sub_eq_zero]

private lemma rstRel_iff_eq_rudinShapiroT (n y : ℕ) :
    rstRel n y ↔ rudinShapiroT n = (y : ℤ) := by
  rw [rstRel_iff_msdPairWord, DFA.mem_accepts, rstDFA_eval_eq]
  refine (discrepancyEncode_mem_accept_iff (by decide) rstShift _ _ _).trans ?_
  have hval := msdPairValues_msdPairWord (b₁ := 4) (b₂ := 2) (by decide) (by decide) n y
  rw [msdPairValues_def, Prod.mk.injEq] at hval; rw [hval.1, hval.2, sub_eq_zero]

/-- For every $n \in \mathbb{N}$, there exists a unique natural number $y$ such that `rssRel n y`
holds. -/
theorem existsUnique_rssRel (n : ℕ) : ∃! y : ℕ, rssRel n y := by
  have hpos : 0 ≤ rudinShapiroS n := le_trans (by decide) (one_le_rudinShapiroS n)
  refine ⟨(rudinShapiroS n).toNat, ?_, fun y hy ↦ ?_⟩
  · dsimp only; rw [rssRel_iff_eq_rudinShapiroS, Int.toNat_of_nonneg hpos]
  · dsimp only at hy; rw [rssRel_iff_eq_rudinShapiroS] at hy; omega

/-- For every $n \in \mathbb{N}$, there exists a unique natural number $y$ such that `rstRel n y`
holds. -/
theorem existsUnique_rstRel (n : ℕ) : ∃! y : ℕ, rstRel n y := by
  have hnn : 0 ≤ rudinShapiroT n := rudinShapiroT_nonneg n
  refine ⟨(rudinShapiroT n).toNat, ?_, fun y hy ↦ ?_⟩
  · dsimp only; rw [rstRel_iff_eq_rudinShapiroT, Int.toNat_of_nonneg hnn]
  · dsimp only at hy; rw [rstRel_iff_eq_rudinShapiroT] at hy; omega

/-- The natural-number function $s_1 : \mathbb{N} \to \mathbb{N}$ computed by `rssDFA`. -/
noncomputable def rssFun (n : ℕ) : ℕ := (existsUnique_rssRel n).choose

/-- The natural-number function $t_1 : \mathbb{N} \to \mathbb{N}$ computed by `rstDFA`. -/
noncomputable def rstFun (n : ℕ) : ℕ := (existsUnique_rstRel n).choose

/-- Defining relation specification `rssRel n (rssFun n)`. -/
theorem rssFun_spec (n : ℕ) : rssRel n (rssFun n) := by exact (existsUnique_rssRel n).choose_spec.1

/-- Uniqueness equivalence `rssFun n = y ↔ rssRel n y`. -/
theorem rssFun_eq_iff {n y : ℕ} : rssFun n = y ↔ rssRel n y := by
  exact ⟨fun h ↦ h ▸ rssFun_spec n, fun hy ↦ ((existsUnique_rssRel n).choose_spec.2 y hy).symm⟩

/-- Defining relation specification `rstRel n (rstFun n)`. -/
theorem rstFun_spec (n : ℕ) : rstRel n (rstFun n) := by exact (existsUnique_rstRel n).choose_spec.1

/-- Uniqueness equivalence `rstFun n = y ↔ rstRel n y`. -/
theorem rstFun_eq_iff {n y : ℕ} : rstFun n = y ↔ rstRel n y := by
  exact ⟨fun h ↦ h ▸ rstFun_spec n, fun hy ↦ ((existsUnique_rstRel n).choose_spec.2 y hy).symm⟩

/-- Initial value $s_1(0) = 1$ inspected directly on `rssDFA` at `[(0, 1)]`. -/
@[simp]
theorem rssFun_zero : rssFun 0 = 1 := by
  apply rssFun_eq_iff.mpr; refine ⟨[(0, 1)], by simp [msdPairValues_def], ?_⟩
  rw [DFA.mem_accepts, DFA.eval_singleton]
  simp only [rssDFA, discrepancyDFA, Set.mem_ofPred_eq]; decide

/-- Initial value $t_1(0) = 1$ inspected directly on `rstDFA` at `[(0, 1)]`. -/
@[simp]
theorem rstFun_zero : rstFun 0 = 1 := by
  apply rstFun_eq_iff.mpr; refine ⟨[(0, 1)], by simp [msdPairValues_def], ?_⟩
  rw [DFA.mem_accepts, DFA.eval_singleton]
  simp only [rstDFA, discrepancyDFA, Set.mem_ofPred_eq]; decide

/-- Positive step verification for `rssDFA`: if `rssRel n y` holds and `rs4DFAO` outputs $1$ on
$(n + 1)_4$, then `rssRel (n + 1) (y + 1)` holds. -/
theorem rssRel_succ_of_rs4_eq_one {n y : ℕ} (hrel : rssRel n y)
    (ha : rs4DFAO.output (rs4DFAO.eval (msdDigits 4 (n + 1))) = 1) :
    rssRel (n + 1) (y + 1) := by
  rw [rs4DFAO_output_eval_msdDigits] at ha; rw [rssRel_iff_eq_rudinShapiroS] at hrel ⊢
  rw [rudinShapiroS_succ, hrel, ha]; push_cast; ring

/-- Negative step verification for `rssDFA`: if `rssRel n y` holds and `rs4DFAO` outputs $-1$ on
$(n + 1)_4$, then $y \ge 1$ and `rssRel (n + 1) (y - 1)` holds. -/
theorem rssRel_succ_of_rs4_eq_neg_one {n y : ℕ} (hrel : rssRel n y)
    (ha : rs4DFAO.output (rs4DFAO.eval (msdDigits 4 (n + 1))) = -1) :
    1 ≤ y ∧ rssRel (n + 1) (y - 1) := by
  rw [rs4DFAO_output_eval_msdDigits] at ha; rw [rssRel_iff_eq_rudinShapiroS] at hrel
  have hs1 := one_le_rudinShapiroS (n + 1); have hstep := rudinShapiroS_succ n
  exact ⟨by omega, (rssRel_iff_eq_rudinShapiroS _ _).mpr (by omega)⟩

/-- Positive step verification for `rstDFA`: when $(-1)^{n+1} a(n + 1) = 1$, `rstRel n y` implies
`rstRel (n + 1) (y + 1)`. -/
theorem rstRel_succ_add_one {n y : ℕ} (hrel : rstRel n y)
    (ha : (rs4DFAO.output (rs4DFAO.eval (msdDigits 4 (n + 1))) = 1 ∧ Even (n + 1)) ∨
      (rs4DFAO.output (rs4DFAO.eval (msdDigits 4 (n + 1))) = -1 ∧ Odd (n + 1))) :
    rstRel (n + 1) (y + 1) := by
  rw [rs4DFAO_output_eval_msdDigits] at ha; rw [rstRel_iff_eq_rudinShapiroT] at hrel ⊢
  rw [rudinShapiroT_succ, hrel]
  rcases ha with ⟨h1, hev⟩ | ⟨hm1, hodd⟩
  · rw [hev.neg_one_pow, h1]; push_cast; ring
  · rw [hodd.neg_one_pow, hm1]; push_cast; ring

/-- Negative step verification for `rstDFA`: when $(-1)^{n+1} a(n + 1) = -1$, `rstRel n y` implies
$y \ge 1$ and `rstRel (n + 1) (y - 1)`. -/
theorem rstRel_succ_sub_one {n y : ℕ} (hrel : rstRel n y)
    (ha : (rs4DFAO.output (rs4DFAO.eval (msdDigits 4 (n + 1))) = -1 ∧ Even (n + 1)) ∨
      (rs4DFAO.output (rs4DFAO.eval (msdDigits 4 (n + 1))) = 1 ∧ Odd (n + 1))) :
    1 ≤ y ∧ rstRel (n + 1) (y - 1) := by
  rw [rs4DFAO_output_eval_msdDigits] at ha; rw [rstRel_iff_eq_rudinShapiroT] at hrel
  have hnn := rudinShapiroT_nonneg (n + 1); have hstep := rudinShapiroT_succ n
  have hterm : (-1 : ℤ) ^ (n + 1) * TauCeti.rudinShapiroSign (n + 1) = -1 := by
    rcases ha with ⟨hm1, hev⟩ | ⟨h1, hodd⟩
    · rw [hev.neg_one_pow, hm1]; ring
    · rw [hodd.neg_one_pow, h1]; ring
  exact ⟨by omega, (rstRel_iff_eq_rudinShapiroT _ _).mpr (by omega)⟩

/-- Recurrence $s_1(n + 1) = s_1(n) + a(n + 1)$ deduced from `rssRel_succ_of_rs4_eq_one` and
`rssRel_succ_of_rs4_eq_neg_one`. -/
theorem rssFun_succ (n : ℕ) :
    (rssFun (n + 1) : ℤ) = (rssFun n : ℤ) + TauCeti.rudinShapiroSign (n + 1) := by
  rcases rudinShapiroSign_eq_one_or_neg_one (n + 1) with ha | ha
  · have h1 := rssFun_eq_iff.mpr (rssRel_succ_of_rs4_eq_one (rssFun_spec n)
      (by rw [rs4DFAO_output_eval_msdDigits, ha]))
    rw [h1, ha]; push_cast; ring
  · obtain ⟨hy1, hrel'⟩ := rssRel_succ_of_rs4_eq_neg_one (rssFun_spec n)
      (by rw [rs4DFAO_output_eval_msdDigits, ha])
    rw [rssFun_eq_iff.mpr hrel', ha]; omega

/-- Recurrence $t_1(n + 1) = t_1(n) + (-1)^{n + 1} a(n + 1)$ deduced from `rstRel_succ_add_one`
and `rstRel_succ_sub_one`. -/
theorem rstFun_succ (n : ℕ) :
    (rstFun (n + 1) : ℤ) =
      (rstFun n : ℤ) + (-1 : ℤ) ^ (n + 1) * TauCeti.rudinShapiroSign (n + 1) := by
  rcases Nat.even_or_odd (n + 1) with hev | hodd <;>
    rcases rudinShapiroSign_eq_one_or_neg_one (n + 1) with ha | ha
  · have h1 := rstFun_eq_iff.mpr (rstRel_succ_add_one (rstFun_spec n)
      (Or.inl ⟨by rw [rs4DFAO_output_eval_msdDigits, ha], hev⟩))
    rw [h1, hev.neg_one_pow, ha]; push_cast; ring
  · obtain ⟨hy1, hrel'⟩ := rstRel_succ_sub_one (rstFun_spec n)
      (Or.inl ⟨by rw [rs4DFAO_output_eval_msdDigits, ha], hev⟩)
    rw [rstFun_eq_iff.mpr hrel', hev.neg_one_pow, ha]; omega
  · obtain ⟨hy1, hrel'⟩ := rstRel_succ_sub_one (rstFun_spec n)
      (Or.inr ⟨by rw [rs4DFAO_output_eval_msdDigits, ha], hodd⟩)
    rw [rstFun_eq_iff.mpr hrel', hodd.neg_one_pow, ha]; omega
  · have h1 := rstFun_eq_iff.mpr (rstRel_succ_add_one (rstFun_spec n)
      (Or.inr ⟨by rw [rs4DFAO_output_eval_msdDigits, ha], hodd⟩))
    rw [h1, hodd.neg_one_pow, ha]; push_cast; ring

/-- Inductive proof that $s_1(n) = s(n)$ for every $n \in \mathbb{N}$. -/
theorem rssFun_eq_rudinShapiroS (n : ℕ) : (rssFun n : ℤ) = rudinShapiroS n := by
  induction n with
  | zero => simp
  | succ m ih => rw [rssFun_succ, ih, rudinShapiroS_succ]

/-- Inductive proof that $t_1(n) = t(n)$ for every $n \in \mathbb{N}$. -/
theorem rstFun_eq_rudinShapiroT (n : ℕ) : (rstFun n : ℤ) = rudinShapiroT n := by
  induction n with
  | zero => simp
  | succ m ih => rw [rstFun_succ, ih, rudinShapiroT_succ]

/-- Exact characterization of the language accepted by `rssDFA`: a parallel base-$(4, 2)$ word $w$
is accepted if and only if $s([w_1]_4) = [w_2]_2$. -/
theorem rssDFA_accepts_iff (w : List (Fin 4 × Fin 2)) :
    w ∈ rssDFA.accepts ↔
      rudinShapiroS (msdValue 4 (w.map Prod.fst)) = (msdValue 2 (w.map Prod.snd) : ℤ) := by
  rw [isSynchronizedBy_rssDFA_rssRel w, ← rssFun_eq_iff, ← rssFun_eq_rudinShapiroS]; omega

/-- Exact characterization of the language accepted by `rstDFA`: a parallel base-$(4, 2)$ word $w$
is accepted if and only if $t([w_1]_4) = [w_2]_2$. -/
theorem rstDFA_accepts_iff (w : List (Fin 4 × Fin 2)) :
    w ∈ rstDFA.accepts ↔
      rudinShapiroT (msdValue 4 (w.map Prod.fst)) = (msdValue 2 (w.map Prod.snd) : ℤ) := by
  rw [isSynchronizedBy_rstDFA_rstRel w, ← rstFun_eq_iff, ← rstFun_eq_rudinShapiroT]; omega

/-- Nonnegativity $t(n) \ge 0$ deduced directly from the functionality of `rstDFA` on
$\mathbb{N} \times \mathbb{N}$. -/
theorem rudinShapiroT_nonneg_of_rstDFA (n : ℕ) : 0 ≤ rudinShapiroT n := by
  rw [← rstFun_eq_rudinShapiroT]; exact Int.natCast_nonneg (rstFun n)

/-- `rssDFA` synchronizes $n \mapsto s(n)$ in base $(4, 2)$. -/
theorem isSynchronizedBy_rssDFA :
    IsSynchronizedBy rssDFA (fun n x ↦ (rudinShapiroS n).toNat = x) := by
  intro w; rw [rssDFA_accepts_iff]
  have hpos : 0 ≤ rudinShapiroS (msdValue 4 (w.map Prod.fst)) :=
    le_trans (by decide) (one_le_rudinShapiroS _)
  omega

/-- `rstDFA` synchronizes $n \mapsto t(n)$ in base $(4, 2)$. -/
theorem isSynchronizedBy_rstDFA :
    IsSynchronizedBy rstDFA (fun n x ↦ (rudinShapiroT n).toNat = x) := by
  intro w; rw [rstDFA_accepts_iff]
  have hnn : 0 ≤ rudinShapiroT (msdValue 4 (w.map Prod.fst)) := rudinShapiroT_nonneg _
  omega

/-- The Rudin–Shapiro summatory function $s(n)$ is $(4, 2)$-synchronized. -/
theorem isSynchronized_rudinShapiroS :
    IsSynchronized 4 2 (fun n ↦ (rudinShapiroS n).toNat) := by
  exact IsSynchronized.of_dfa rssDFA isSynchronizedBy_rssDFA

/-- The alternating Rudin–Shapiro summatory function $t(n)$ is $(4, 2)$-synchronized. -/
theorem isSynchronized_rudinShapiroT :
    IsSynchronized 4 2 (fun n ↦ (rudinShapiroT n).toNat) := by
  exact IsSynchronized.of_dfa rstDFA isSynchronizedBy_rstDFA

/-- Concrete positive and negative benchmark checks for `rs4DFAO`, `rssDFA`, and `rstDFA`
(including an accepting path of `rstDFA` at $(n, y) = (4, 3)$ passing through negative
intermediate discrepancy $\delta = -1$). -/
theorem automata_benchmark_checks :
    rs4DFAO.output (rs4DFAO.eval [2, 2, 3]) = -1 ∧
      ([(0, 1), (1, 0)] : List (Fin 4 × Fin 2)) ∈ rssDFA.accepts ∧
      ([(1, 0)] : List (Fin 4 × Fin 2)) ∉ rssDFA.accepts ∧
      ([(1, 1), (0, 1)] : List (Fin 4 × Fin 2)) ∈ rstDFA.accepts ∧
      ([(1, 1), (0, 0)] : List (Fin 4 × Fin 2)) ∉ rstDFA.accepts := by
  have hev : ∀ {Q} (M : DFA (Fin 4 × Fin 2) Q) (a b : Fin 4 × Fin 2),
      M.eval [a, b] = M.step (M.step M.start a) b := fun M a b ↦ by
    rw [show [a, b] = [a] ++ [b] from rfl, DFA.eval_append_singleton, DFA.eval_singleton]
  refine ⟨by simp [rs4Step], ?_, ?_, ?_, ?_⟩
  · rw [DFA.mem_accepts, hev]; simp only [rssDFA, discrepancyDFA, Set.mem_ofPred_eq]; decide
  · rw [DFA.mem_accepts, DFA.eval_singleton]
    simp only [rssDFA, discrepancyDFA, Set.mem_ofPred_eq]; decide
  · rw [DFA.mem_accepts, hev]; simp only [rstDFA, discrepancyDFA, Set.mem_ofPred_eq]; decide
  · rw [DFA.mem_accepts, hev]; simp only [rstDFA, discrepancyDFA, Set.mem_ofPred_eq]; decide

/-! ### Exact Numbered State Tables (`Fin 4`, `Option (Fin 7)`, `Option (Fin 8)`, and Figure 4) -/

/-- Exact $4$-state base-$4$ Rudin–Shapiro DFAO on `Fin 4` of Figure 1 (`rs4.pdf`), with
numbered states `0, 1, 2, 3`, start state `0`, and outputs
`+1, +1, -1, -1`. -/
def fig1Rs4DFAO : TauCeti.DFAO (Fin 4) (Fin 4) ℤ where
  step q d :=
    match q.val, d.val with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 0 | 0, _ => 2
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 3 | 1, _ => 1
    | 2, 0 => 3 | 2, 1 => 2 | 2, 2 => 0 | 2, _ => 2
    | _, 0 => 3 | _, 1 => 2 | _, 2 => 3 | _, _ => 1
  start := 0
  output q := if q.val < 2 then 1 else -1

private def rs4ToFin4 : Bool × Fin 2 → Fin 4
  | (false, 0) => 0
  | (false, 1) => 1
  | (true, 1) => 2
  | (true, 0) => 3

private lemma fig1Rs4DFAO_eval_eq (w : List (Fin 4)) :
    fig1Rs4DFAO.eval w = rs4ToFin4 (rs4DFAO.eval w) := by
  induction w using List.reverseRecOn with
  | nil => simp [fig1Rs4DFAO, rs4ToFin4]
  | append_singleton xs d ih =>
    rw [TauCeti.DFAO.eval_append_singleton, TauCeti.DFAO.eval_append_singleton, ih]
    revert d
    rcases rs4DFAO.eval xs with ⟨b, par⟩
    cases b <;> fin_cases par <;> decide

/-- Prepending a leading zero to a base-$4$ word does not change the state reached by
`fig1Rs4DFAO`. -/
theorem fig1Rs4DFAO_eval_zero_cons (w : List (Fin 4)) :
    fig1Rs4DFAO.eval ((0 : Fin 4) :: w) = fig1Rs4DFAO.eval w := by
  rw [fig1Rs4DFAO_eval_eq, fig1Rs4DFAO_eval_eq, rs4DFAO_eval_zero_cons]

/-- Evaluating `fig1Rs4DFAO` on any base-$4$ word $w$ outputs the Rudin–Shapiro sign
$a([w]_4)$. -/
theorem fig1Rs4DFAO_output_eval (w : List (Fin 4)) :
    fig1Rs4DFAO.output (fig1Rs4DFAO.eval w) = TauCeti.rudinShapiroSign (msdValue 4 w) := by
  rw [fig1Rs4DFAO_eval_eq, ← rs4DFAO_output_eval]
  rcases rs4DFAO.eval w with ⟨b, par⟩
  cases b <;> fin_cases par <;> rfl

/-- Evaluating `fig1Rs4DFAO` on the canonical base-$4$ expansion $(n)_4$ yields $a(n)$. -/
theorem fig1Rs4DFAO_output_eval_msdDigits (n : ℕ) :
    fig1Rs4DFAO.output (fig1Rs4DFAO.eval (msdDigits 4 n)) = TauCeti.rudinShapiroSign n := by
  rw [fig1Rs4DFAO_output_eval, msdValue_msdDigits (by decide)]

/-- Transition table on live states `0..6` of the Myhill–Nerode minimized $(4, 2)$-synchronized
DFA for $s(n)$ (Figure 2, `ss.pdf`), returning `none` on omitted transitions. -/
def synch1Step (q : Fin 7) (a : Fin 4 × Fin 2) : Option (Fin 7) :=
  match q.val, a.1.val, a.2.val with
  | 0, 0, 0 => some 0 | 0, 0, 1 => some 1 | 0, 1, 1 => some 2
  | 1, 1, 0 => some 3 | 1, 2, 0 => some 0 | 1, 2, 1 => some 1 | 1, 3, 0 => some 4
  | 2, 0, 0 => some 0 | 2, 0, 1 => some 1 | 2, 1, 1 => some 2 | 2, 2, 0 => some 5
  | 2, 2, 1 => some 6 | 2, 3, 1 => some 2
  | 3, 1, 0 => some 3 | 3, 3, 0 => some 3
  | 4, 0, 0 => some 5 | 4, 0, 1 => some 6 | 4, 1, 0 => some 4 | 4, 2, 0 => some 0
  | 4, 2, 1 => some 1 | 4, 3, 0 => some 4
  | 5, 2, 0 => some 5 | 5, 2, 1 => some 6 | 5, 3, 1 => some 2
  | 6, 0, 0 => some 5 | 6, 0, 1 => some 6 | 6, 1, 0 => some 4 | 6, 3, 0 => some 3
  | _, _, _ => none

/-- Exact Myhill–Nerode minimized $(4, 2)$-synchronized DFA on $7$ live states `0..6` (plus sink
state `none`) with start state `some 0` and accepting states `{1, 3, 4, 6}` computing $s(n)$. -/
def synch1DFA : DFA (Fin 4 × Fin 2) (Option (Fin 7)) where
  step q a := q.bind fun s ↦ synch1Step s a
  start := some 0
  accept := {q | (q == some 1 || q == some 3 || q == some 4 || q == some 6) = true}

private def rssToSynch1 : Option (Fin 2 × Bool × Fin 2) → Option (Fin 7)
  | some (1, false, 0) => some 0
  | some (0, false, 0) => some 1
  | some (1, false, 1) => some 2
  | some (0, false, 1) => some 3
  | some (0, true, 1) => some 4
  | some (1, true, 0) => some 5
  | some (0, true, 0) => some 6
  | _ => none

private lemma synch1DFA_eval_eq (w : List (Fin 4 × Fin 2)) :
    synch1DFA.eval w = rssToSynch1 (rssDFA.eval w) := by
  have hstep : ∀ q a, synch1DFA.step (rssToSynch1 q) a = rssToSynch1 (rssDFA.step q a) := by decide
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs a ih =>
    rw [DFA.eval_append_singleton, DFA.eval_append_singleton, ih, hstep]

/-- `synch1DFA` accepts the exact same language over `Fin 4 × Fin 2` as `rssDFA`. -/
theorem synch1DFA_accepts_eq_rssDFA : synch1DFA.accepts = rssDFA.accepts := by
  have hacc : ∀ q, rssToSynch1 q ∈ synch1DFA.accept ↔ q ∈ rssDFA.accept := by
    intro q; simp only [synch1DFA, rssDFA, discrepancyDFA, Set.mem_ofPred_eq]; revert q; decide
  ext w
  rw [DFA.mem_accepts, DFA.mem_accepts, synch1DFA_eval_eq, hacc]

/-- Exact characterization of the language accepted by `synch1DFA`: a parallel base-$(4, 2)$ word
$w$ is accepted if and only if $s([w_1]_4) = [w_2]_2$. -/
theorem synch1DFA_accepts_iff (w : List (Fin 4 × Fin 2)) :
    w ∈ synch1DFA.accepts ↔
      rudinShapiroS (msdValue 4 (w.map Prod.fst)) = (msdValue 2 (w.map Prod.snd) : ℤ) := by
  rw [synch1DFA_accepts_eq_rssDFA, rssDFA_accepts_iff]

/-- The $7$-live-state minimized automaton `synch1DFA` synchronizes $s(n)$ in base $(4, 2)$. -/
theorem isSynchronizedBy_synch1DFA :
    IsSynchronizedBy synch1DFA (fun n x ↦ (rudinShapiroS n).toNat = x) := by
  intro w; rw [synch1DFA_accepts_eq_rssDFA]; exact isSynchronizedBy_rssDFA w

/-- Transition table on live states `0..7` of the Myhill–Nerode minimized $(4, 2)$-synchronized
DFA for $t(n)$ (Figure 3, `tt.pdf`), returning `none` on omitted transitions. -/
def synch2Step (q : Fin 8) (a : Fin 4 × Fin 2) : Option (Fin 8) :=
  match q.val, a.1.val, a.2.val with
  | 0, 0, 0 => some 0 | 0, 0, 1 => some 3 | 0, 1, 0 => some 1 | 0, 1, 1 => some 4
  | 0, 2, 0 => some 0 | 0, 2, 1 => some 3 | 0, 3, 0 => some 2 | 0, 3, 1 => some 5
  | 1, 2, 1 => some 6 | 1, 3, 0 => some 1 | 1, 3, 1 => some 4
  | 2, 0, 1 => some 6 | 2, 1, 0 => some 2 | 2, 1, 1 => some 5
  | 3, 3, 0 => some 3
  | 4, 0, 0 => some 0 | 4, 0, 1 => some 3 | 4, 1, 0 => some 1 | 4, 1, 1 => some 4
  | 4, 2, 0 => some 7
  | 5, 0, 0 => some 7 | 5, 1, 0 => some 3 | 5, 2, 0 => some 0 | 5, 2, 1 => some 3
  | 5, 3, 0 => some 2 | 5, 3, 1 => some 5
  | 6, 0, 1 => some 6 | 6, 1, 0 => some 2 | 6, 1, 1 => some 5 | 6, 2, 1 => some 6
  | 6, 3, 0 => some 1 | 6, 3, 1 => some 4
  | 7, 0, 0 => some 7 | 7, 1, 0 => some 3 | 7, 2, 0 => some 7
  | _, _, _ => none

/-- Exact Myhill–Nerode minimized $(4, 2)$-synchronized DFA on $8$ live states `0..7` (plus sink
state `none`) with start state `some 0` and accepting states `{1, 3, 6}` computing $t(n)$. -/
def synch2DFA : DFA (Fin 4 × Fin 2) (Option (Fin 8)) where
  step q a := q.bind fun s ↦ synch2Step s a
  start := some 0
  accept := {q | (q == some 1 || q == some 3 || q == some 6) = true}

private def rstToSynch2 : Option (Fin 6 × Bool × Fin 2) → Option (Fin 8)
  | some (3, false, 0) => some 0
  | some (2, false, 1) => some 1
  | some (4, true, 1) => some 2
  | some (2, false, 0) => some 3
  | some (2, true, 1) => some 3
  | some (1, false, 1) => some 4
  | some (3, true, 1) => some 5
  | some (2, true, 0) => some 6
  | some (1, true, 0) => some 7
  | _ => none

private lemma synch2DFA_eval_eq (w : List (Fin 4 × Fin 2)) :
    synch2DFA.eval w = rstToSynch2 (rstDFA.eval w) := by
  have hstep : ∀ q a, synch2DFA.step (rstToSynch2 q) a = rstToSynch2 (rstDFA.step q a) := by decide
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs a ih =>
    rw [DFA.eval_append_singleton, DFA.eval_append_singleton, ih, hstep]

/-- `synch2DFA` accepts the exact same language over `Fin 4 × Fin 2` as `rstDFA`. -/
theorem synch2DFA_accepts_eq_rstDFA : synch2DFA.accepts = rstDFA.accepts := by
  have hacc : ∀ q, rstToSynch2 q ∈ synch2DFA.accept ↔ q ∈ rstDFA.accept := by
    intro q; simp only [synch2DFA, rstDFA, discrepancyDFA, Set.mem_ofPred_eq]; revert q; decide
  ext w
  rw [DFA.mem_accepts, DFA.mem_accepts, synch2DFA_eval_eq, hacc]

/-- Exact characterization of the language accepted by `synch2DFA`: a parallel base-$(4, 2)$ word
$w$ is accepted if and only if $t([w_1]_4) = [w_2]_2$. -/
theorem synch2DFA_accepts_iff (w : List (Fin 4 × Fin 2)) :
    w ∈ synch2DFA.accepts ↔
      rudinShapiroT (msdValue 4 (w.map Prod.fst)) = (msdValue 2 (w.map Prod.snd) : ℤ) := by
  rw [synch2DFA_accepts_eq_rstDFA, rstDFA_accepts_iff]

/-- The $8$-live-state minimized automaton `synch2DFA` synchronizes $t(n)$ in base $(4, 2)$. -/
theorem isSynchronizedBy_synch2DFA :
    IsSynchronizedBy synch2DFA (fun n x ↦ (rudinShapiroT n).toNat = x) := by
  intro w; rw [synch2DFA_accepts_eq_rstDFA]; exact isSynchronizedBy_rstDFA w

/-! ### Signed-Digit Automaton Implementing Lemma 3 (Figure 4, `bm2.pdf`, Remark 4) -/

/-- Most-significant-digit value in $\mathbb{Z}$ of a signed-digit word over
`Real.SignedDigit` ($\{-1, 0, 1\}$) in base $b$. -/
def signedMsdValue (b : ℤ) (w : List Real.SignedDigit) : ℤ :=
  w.foldl (fun acc d ↦ b * acc + d.toInt) 0

/-- Evaluating the empty signed-digit word yields `0`. -/
@[simp]
theorem signedMsdValue_nil (b : ℤ) : signedMsdValue b [] = 0 := by rfl

/-- Appending a least-significant signed digit multiplies the accumulated value by $b$. -/
theorem signedMsdValue_snoc (b : ℤ) (w : List Real.SignedDigit) (d : Real.SignedDigit) :
    signedMsdValue b (w ++ [d]) = b * signedMsdValue b w + d.toInt := by
  simp [signedMsdValue]

/-- Transition function of Figure 4 (`bm2.pdf`, Remark 4) on the unlabeled start
state `some none`, the four accepting states `some (some (b, par))` (representing `(±1, par)` for
$(a(n), n \bmod 2)$), and the implicit dead sink `none`. -/
def bm2Step (q : Option (Option (Bool × Fin 2))) (a : Fin 4 × Real.SignedDigit) :
    Option (Option (Bool × Fin 2)) :=
  match q, a.1.val, a.2 with
  | some none, 0, .zero => some none
  | some none, 0, .one => some (some (false, 0))
  | some (some (false, 0)), 0, .negOne => some (some (false, 0))
  | some (some (false, 0)), 1, .zero => some (some (false, 1))
  | some (some (false, 0)), 2, .one => some (some (false, 0))
  | some (some (false, 0)), 3, .zero => some (some (true, 1))
  | some (some (false, 1)), 0, .negOne => some (some (false, 0))
  | some (some (false, 1)), 1, .zero => some (some (false, 1))
  | some (some (false, 1)), 2, .negOne => some (some (true, 0))
  | some (some (false, 1)), 3, .zero => some (some (false, 1))
  | some (some (true, 0)), 0, .one => some (some (true, 0))
  | some (some (true, 0)), 1, .zero => some (some (true, 1))
  | some (some (true, 0)), 2, .negOne => some (some (true, 0))
  | some (some (true, 0)), 3, .zero => some (some (false, 1))
  | some (some (true, 1)), 0, .one => some (some (true, 0))
  | some (some (true, 1)), 1, .zero => some (some (true, 1))
  | some (some (true, 1)), 2, .one => some (some (false, 0))
  | some (some (true, 1)), 3, .zero => some (some (true, 1))
  | _, _, _ => none

/-- Exact $5$-live-state signed-digit synchronized DFA of Figure 4 (`bm2.pdf`,
Remark 4) tracking $(a(n), n \bmod 2)$ and $s(n)$ in signed base $2$ over `Real.SignedDigit`. -/
def bm2DFA : DFA (Fin 4 × Real.SignedDigit) (Option (Option (Bool × Fin 2))) where
  step := bm2Step
  start := some none
  accept := {q | (match q with | some (some _) => true | _ => false) = true}

private def shiftToSignedDigit (q : Bool × Fin 2) (d : Fin 4) : Real.SignedDigit :=
  match q.1, q.2.val, d.val with
  | false, _, 0 => .negOne
  | true, _, 0 => .one
  | _, 0, 2 => if q.1 then .negOne else .one
  | _, _, 2 => if q.1 then .one else .negOne
  | _, _, _ => .zero

private lemma bm2Step_start_eq (d : Fin 4) (e : Real.SignedDigit) :
    bm2Step (some none) (d, e) =
      if d = 0 ∧ e = .zero then some none
      else if d = 0 ∧ e = .one then some (some (false, 0))
      else none := by
  fin_cases d <;> cases e <;> rfl

private lemma bm2Step_active_eq (q : Bool × Fin 2) (d : Fin 4) (e : Real.SignedDigit) :
    bm2Step (some (some q)) (d, e) =
      if e = shiftToSignedDigit q d then some (some (rs4Step q d)) else none := by
  rcases q with ⟨b, par⟩
  cases b <;> fin_cases par <;> fin_cases d <;> cases e <;> rfl

private lemma shiftToSignedDigit_toInt (q : Bool × Fin 2) (d : Fin 4) :
    (shiftToSignedDigit q d).toInt = rssShift q.1 q.2 d := by
  rcases q with ⟨b, par⟩
  cases b <;> fin_cases par <;> fin_cases d <;> rfl

private lemma rudinShapiroS_four_mul_add_eq_rssShift (n : ℕ) (d : Fin 4) :
    rudinShapiroS (4 * n + d.val) =
      2 * rudinShapiroS n + rssShift (TauCeti.rudinShapiro n) (Fin.ofNat 2 n) d := by
  fin_cases d
  · change rudinShapiroS (4 * n + 0) = _
    rw [add_zero, rudinShapiroS_four_mul]
    simp only [rssShift, ← TauCeti.rudinShapiroSign_def]; ring
  · simp [rudinShapiroS_four_mul_add_one, rssShift]
  · change rudinShapiroS (4 * n + 2) = _
    rw [rudinShapiroS_four_mul_add_two]
    simp only [rssShift, ← TauCeti.rudinShapiroSign_def, parity_sign_eq]
  · simp [rudinShapiroS_four_mul_add_three, rssShift]

/-- State and value invariant of `bm2DFA` (Figure 4, Remark 4): staying in the unlabeled start state
keeps both inputs at `0`, while reaching any accepting state `(±1, par)` encodes `(a(n), n mod 2)`
and signed base-$2$ sum `s(n)`. -/
theorem bm2DFA_eval_invariant (w : List (Fin 4 × Real.SignedDigit)) :
    (bm2DFA.eval w = some none →
      msdValue 4 (w.map Prod.fst) = 0 ∧ signedMsdValue 2 (w.map Prod.snd) = 0) ∧
      (∀ q, bm2DFA.eval w = some (some q) →
        q = (TauCeti.rudinShapiro (msdValue 4 (w.map Prod.fst)),
            Fin.ofNat 2 (msdValue 4 (w.map Prod.fst))) ∧
          signedMsdValue 2 (w.map Prod.snd) =
            rudinShapiroS (msdValue 4 (w.map Prod.fst))) := by
  induction w using List.reverseRecOn with
  | nil =>
    simp [bm2DFA]
  | append_singleton xs a ih =>
    rcases a with ⟨d, e⟩
    rw [DFA.eval_append_singleton, List.map_append, List.map_singleton, msdValue_snoc,
      mul_comm _ 4, List.map_append, List.map_singleton, signedMsdValue_snoc]
    set n := msdValue 4 (xs.map Prod.fst)
    set y := signedMsdValue 2 (xs.map Prod.snd)
    change (bm2Step (bm2DFA.eval xs) (d, e) = some none → _) ∧
      (∀ q', bm2Step (bm2DFA.eval xs) (d, e) = some (some q') → _)
    rcases hst : bm2DFA.eval xs with _ | _ | q
    · exact ⟨(fun h ↦ by cases h), (fun _ h ↦ by cases h)⟩
    · obtain ⟨hn0, hy0⟩ := ih.1 hst
      rw [bm2Step_start_eq]
      by_cases h0z : d = 0 ∧ e = .zero
      · rw [ite_eq_left h0z]
        exact ⟨fun _ ↦ ⟨by simp [hn0, h0z.1], by simp [hy0, h0z.2]⟩, (fun _ h ↦ by cases h)⟩
      · rw [ite_eq_right h0z]
        by_cases h0o : d = 0 ∧ e = .one
        · rw [ite_eq_left h0o]
          refine ⟨(fun h ↦ by cases h), fun q' hq' ↦ ?_⟩
          cases hq'
          exact ⟨by simp [hn0, h0o.1, TauCeti.rudinShapiro_zero],
            by simp [hn0, hy0, h0o.1, h0o.2, rudinShapiroS_zero]⟩
        · rw [ite_eq_right h0o]
          exact ⟨(fun h ↦ by cases h), (fun _ h ↦ by cases h)⟩
    · obtain ⟨hq, hy⟩ := ih.2 q hst
      rw [bm2Step_active_eq]
      by_cases he : e = shiftToSignedDigit q d
      · rw [ite_eq_left he]
        refine ⟨(fun h ↦ by cases h), fun q' hq' ↦ ?_⟩
        cases hq'
        refine ⟨by rw [hq, rs4Step_invariant], ?_⟩
        rw [hy, he, shiftToSignedDigit_toInt, hq, rudinShapiroS_four_mul_add_eq_rssShift]
      · rw [ite_eq_right he]
        exact ⟨(fun h ↦ by cases h), (fun _ h ↦ by cases h)⟩

/-- Soundness of `bm2DFA`: every parallel word accepted by `bm2DFA` evaluates in signed binary
to $s([w_1]_4)$. -/
theorem bm2DFA_accepts_sound {w : List (Fin 4 × Real.SignedDigit)} (hw : w ∈ bm2DFA.accepts) :
    signedMsdValue 2 (w.map Prod.snd) = rudinShapiroS (msdValue 4 (w.map Prod.fst)) := by
  rw [DFA.mem_accepts] at hw
  rcases h : bm2DFA.eval w with _ | _ | q
  · rw [h] at hw; simp [bm2DFA] at hw
  · rw [h] at hw; simp [bm2DFA] at hw
  · exact ((bm2DFA_eval_invariant w).2 q h).2

/-- Every base-$4$ word $u$ padded with a leading `0` admits a signed binary representation
accepted by `bm2DFA` that evaluates to $s([u]_4)$. -/
theorem exists_bm2DFA_accepts (u : List (Fin 4)) :
    ∃ v : List Real.SignedDigit,
      v.length = u.length + 1 ∧
        List.zip (0 :: u) v ∈ bm2DFA.accepts ∧
        signedMsdValue 2 v = rudinShapiroS (msdValue 4 u) := by
  induction u using List.reverseRecOn with
  | nil =>
    refine ⟨[.one], rfl, ?_, by simp [signedMsdValue, rudinShapiroS_zero]⟩
    rw [DFA.mem_accepts]; simp only [bm2DFA, Set.mem_ofPred_eq]; decide
  | append_singleton xs d ih =>
    obtain ⟨v', hvlen, hacc, _⟩ := ih
    let e := shiftToSignedDigit
      (TauCeti.rudinShapiro (msdValue 4 xs), Fin.ofNat 2 (msdValue 4 xs)) d
    have hzip : List.zip (0 :: (xs ++ [d])) (v' ++ [e]) ∈ bm2DFA.accepts := by
      rw [← List.cons_append, List.zip_append (by simp [hvlen]), List.zip_cons_cons,
        List.zip_nil_right, DFA.mem_accepts, DFA.eval_append_singleton]
      rw [DFA.mem_accepts] at hacc
      rcases hq : bm2DFA.eval (List.zip (0 :: xs) v') with _ | _ | q
      · rw [hq] at hacc; simp [bm2DFA] at hacc
      · rw [hq] at hacc; simp [bm2DFA] at hacc
      · have hinv := ((bm2DFA_eval_invariant (List.zip (0 :: xs) v')).2 q hq).1
        have hfst : (List.zip (0 :: xs) v').map Prod.fst = 0 :: xs :=
          List.map_fst_zip (by simp [hvlen])
        rw [hfst, msdValue_zero_cons] at hinv
        change bm2Step (some (some q)) (d, e) ∈ bm2DFA.accept
        rw [bm2Step_active_eq, ite_eq_left (by simp [e, hinv])]
        simp [bm2DFA]
    refine ⟨v' ++ [e], by simp [hvlen], hzip, ?_⟩
    have hsnd := bm2DFA_accepts_sound hzip
    have hlen2 : (0 :: (xs ++ [d])).length = (v' ++ [e]).length := by simp [hvlen]
    rw [List.map_snd_zip (Nat.le_of_eq hlen2.symm), List.map_fst_zip (Nat.le_of_eq hlen2),
      msdValue_zero_cons] at hsnd
    exact hsnd

private lemma msdValue_ne_zero_of_head_ne_zero {b : ℕ} [NeZero b] (u : List (Fin b))
    (hne : u ≠ []) (hhead : u.head hne ≠ 0) : msdValue b u ≠ 0 := by
  cases u with
  | nil => contradiction
  | cons c rest =>
    have hc : 1 ≤ c.val := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_zero_iff.mpr hhead)
    have hpow : 1 ≤ b ^ rest.length := Nat.one_le_pow rest.length b (NeZero.pos b)
    rw [msdValue_cons]
    nlinarith

private lemma existsUnique_bm2DFA_accepts_of_head_ne_zero (u : List (Fin 4))
    (hhead : ∀ h : u ≠ [], u.head h ≠ 0) :
    ∃! v : List Real.SignedDigit,
      v.length = u.length + 1 ∧ List.zip (0 :: u) v ∈ bm2DFA.accepts := by
  induction u using List.reverseRecOn with
  | nil =>
    refine ⟨[.one], ⟨rfl, ?_⟩, ?_⟩
    · rw [DFA.mem_accepts]; simp only [bm2DFA, Set.mem_ofPred_eq]; decide
    · rintro v ⟨hvlen, hacc⟩
      rcases v with _ | ⟨e, _ | _⟩ <;> simp at hvlen
      rw [DFA.mem_accepts] at hacc
      cases e
      · simp [bm2DFA, bm2Step] at hacc
      · simp [bm2DFA, bm2Step] at hacc
      · rfl
  | append_singleton xs d ih =>
    have hhead_xs : ∀ h : xs ≠ [], xs.head h ≠ 0 := by
      intro hxs
      have hne : xs ++ [d] ≠ [] := by simp
      have hheq : (xs ++ [d]).head hne = xs.head hxs := by
        cases xs with | nil => contradiction | cons _ _ => rfl
      rw [← hheq]; exact hhead hne
    obtain ⟨v0, ⟨hv0len, hv0acc⟩, hv0uniq⟩ := ih hhead_xs
    let q0 := (TauCeti.rudinShapiro (msdValue 4 xs), Fin.ofNat 2 (msdValue 4 xs))
    let e0 := shiftToSignedDigit q0 d
    refine ⟨v0 ++ [e0], ⟨by simp [hv0len], ?_⟩, ?_⟩
    · rw [← List.cons_append, List.zip_append (by simp [hv0len]), List.zip_cons_cons,
        List.zip_nil_right, DFA.mem_accepts, DFA.eval_append_singleton]
      rw [DFA.mem_accepts] at hv0acc
      rcases hq : bm2DFA.eval (List.zip (0 :: xs) v0) with _ | _ | q
      · rw [hq] at hv0acc; simp [bm2DFA] at hv0acc
      · rw [hq] at hv0acc; simp [bm2DFA] at hv0acc
      · have hinv := ((bm2DFA_eval_invariant (List.zip (0 :: xs) v0)).2 q hq).1
        have hfst : (List.zip (0 :: xs) v0).map Prod.fst = 0 :: xs :=
          List.map_fst_zip (by simp [hv0len])
        rw [hfst, msdValue_zero_cons] at hinv
        change bm2Step (some (some q)) (d, e0) ∈ bm2DFA.accept
        rw [bm2Step_active_eq, ite_eq_left (by simp [e0, q0, hinv])]
        simp [bm2DFA]
    · rintro v ⟨hvlen, hacc⟩
      have hvne : v ≠ [] := by intro h; subst h; simp at hvlen
      have hsplit : v = v.dropLast ++ [v.getLast hvne] := (List.dropLast_append_getLast hvne).symm
      set v' := v.dropLast
      set e := v.getLast hvne
      have hv'len : v'.length = xs.length + 1 := by simp [v', hvlen]
      rw [hsplit, ← List.cons_append, List.zip_append (by simp [hv'len]), List.zip_cons_cons,
        List.zip_nil_right, DFA.mem_accepts, DFA.eval_append_singleton] at hacc
      rcases hq : bm2DFA.eval (List.zip (0 :: xs) v') with _ | _ | q
      · rw [hq] at hacc; simp [bm2DFA, bm2Step] at hacc
      · exfalso
        have hinv := (bm2DFA_eval_invariant (List.zip (0 :: xs) v')).1 hq
        have hfst : (List.zip (0 :: xs) v').map Prod.fst = 0 :: xs :=
          List.map_fst_zip (by simp [hv'len])
        rw [hfst, msdValue_zero_cons] at hinv
        cases xs with
        | nil =>
          have hd0 : d ≠ 0 := hhead (by simp)
          rw [hq] at hacc
          change bm2Step (some none) (d, e) ∈ bm2DFA.accept at hacc
          rw [bm2Step_start_eq, ite_eq_right (fun h ↦ hd0 h.1),
            ite_eq_right (fun h ↦ hd0 h.1)] at hacc
          simp [bm2DFA] at hacc
        | cons c rest =>
          have hnz : msdValue 4 (c :: rest) ≠ 0 :=
            msdValue_ne_zero_of_head_ne_zero (c :: rest) (by simp) (hhead_xs (by simp))
          exact hnz hinv.1
      · have hv'acc : List.zip (0 :: xs) v' ∈ bm2DFA.accepts := by
          rw [DFA.mem_accepts, hq]; simp [bm2DFA]
        have hv'eq : v' = v0 := hv0uniq v' ⟨hv'len, hv'acc⟩
        have hinv := ((bm2DFA_eval_invariant (List.zip (0 :: xs) v')).2 q hq).1
        have hfst : (List.zip (0 :: xs) v').map Prod.fst = 0 :: xs :=
          List.map_fst_zip (by simp [hv'len])
        rw [hfst, msdValue_zero_cons] at hinv
        rw [hq] at hacc
        change bm2Step (some (some q)) (d, e) ∈ bm2DFA.accept at hacc
        rw [bm2Step_active_eq] at hacc
        by_cases he : e = shiftToSignedDigit q d
        · rw [hsplit, hv'eq, he, hinv]
        · rw [ite_eq_right he] at hacc; simp [bm2DFA] at hacc

/-- For every $n \in \mathbb{N}$, there is a unique signed binary word $v$ of length
$|(n)_4| + 1$ accepted in parallel with `0 :: (n)_4` by `bm2DFA` (Figure 4), and it evaluates
to $s(n)$. -/
theorem existsUnique_bm2DFA_accepts_msdDigits (n : ℕ) :
    ∃! v : List Real.SignedDigit,
      v.length = (msdDigits 4 n).length + 1 ∧
        List.zip (0 :: msdDigits 4 n) v ∈ bm2DFA.accepts ∧
        signedMsdValue 2 v = rudinShapiroS n := by
  have hhead : ∀ h : msdDigits 4 n ≠ [], (msdDigits 4 n).head h ≠ 0 := by
    intro hne
    have hn0 : n ≠ 0 := by intro h0; subst h0; simp at hne
    exact head_msdDigits_ne_zero (by decide) hn0 hne
  obtain ⟨v, ⟨hvlen, hacc⟩, hvuniq⟩ := existsUnique_bm2DFA_accepts_of_head_ne_zero _ hhead
  have hsnd : signedMsdValue 2 v = rudinShapiroS n := by
    have h := bm2DFA_accepts_sound hacc
    have hzip : (0 :: msdDigits 4 n).length = v.length := by simp [hvlen]
    rw [List.map_snd_zip (Nat.le_of_eq hzip.symm), List.map_fst_zip (Nat.le_of_eq hzip),
      msdValue_zero_cons, msdValue_msdDigits (by decide)] at h
    exact h
  exact ⟨v, ⟨hvlen, hacc, hsnd⟩, fun w ⟨hwlen, hwacc, _⟩ ↦ hvuniq w ⟨hwlen, hwacc⟩⟩

/-- Concrete acceptance check for `bm2DFA` on $n = 15 = [3, 3]_4$ ($s(15) = 4 = [1, 0, 0]_{2,\pm}$)
and $n = 5 = [1, 1]_4$ ($s(5) = 4$). -/
theorem bm2DFA_benchmark_checks :
    ([(0, .one), (3, .zero), (3, .zero)] : List (Fin 4 × Real.SignedDigit)) ∈ bm2DFA.accepts ∧
      ([(0, .one), (1, .zero), (1, .zero)] : List (Fin 4 × Real.SignedDigit)) ∈ bm2DFA.accepts ∧
      signedMsdValue 2 [.one, .zero, .zero] = rudinShapiroS 15 := by
  have hacc1 : ([(0, .one), (3, .zero), (3, .zero)] : List (Fin 4 × Real.SignedDigit)) ∈
      bm2DFA.accepts := by
    rw [DFA.mem_accepts]; simp only [bm2DFA, Set.mem_ofPred_eq]; decide
  have hacc2 : ([(0, .one), (1, .zero), (1, .zero)] : List (Fin 4 × Real.SignedDigit)) ∈
      bm2DFA.accepts := by
    rw [DFA.mem_accepts]; simp only [bm2DFA, Set.mem_ofPred_eq]; decide
  refine ⟨hacc1, hacc2, ?_⟩
  simpa using bm2DFA_accepts_sound hacc1

end Papers.arxiv_2302_00405

