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

public import PaperLib.Combinatorics.Words.CyclicComplexity
public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import TauCeti.Computability.AutomaticSequence
public import TauCeti.Computability.DFAO

import Mathlib.Data.Nat.Digits.Lemmas
import TauCeti.Computability.AutomaticSequence.ReadingDirection

/-!
# Shared Definitions for Shallit's Proof of the Krawchuk–Rampersad Conjecture

This module defines the paper's core objects inside `namespace Papers.«arxiv-2301.11473»`:
* `c`: the cyclic complexity `InfiniteWord.cyclicComplexity TauCeti.thueMorse` of the Thue–Morse
  sequence;
 * `powTwoSet` (`P₂`), `setA` (`A`), `setB` (`B`), `setD` (`D`), and `setJ` (`J`): the paper's
   power-of-two and exceptional index sets;
 * `aut0`, `aut1`, `aut3` and `a₀`, `a₁`, `a₃`: the three `2`-automatic difference sequences and
   their explicit MSB-first DFAOs from Figures 1–3, together with fast kernel-reducible state
   evaluators `st0`, `st1`, `st3` and proofs of `TauCeti.IsAutomatic 2`;
 * `pRec`, `dRec`, `seEoRec`, `cRec`, `isPow4Mul6`, `isPow4Mul3`, `StateTuple`, `evenTupleStep`,
   `oddTupleStep`, `stateTupleAt`, and `closedTupleList`: computable 2-step recurrences and the
   closed 16-tuple invariant used to establish Lemma 2.

## Main declarations

* `Papers.«arxiv-2301.11473».c`, `c_def`
* `Papers.«arxiv-2301.11473».powTwoSet`, `setA`, `setB`, `setD`, `setJ`
* `Papers.«arxiv-2301.11473».aut0`, `aut1`, `aut3`, `a₀`, `a₁`, `a₃`
* `Papers.«arxiv-2301.11473».a₀_isAutomatic`, `a₁_isAutomatic`, `a₃_isAutomatic`
* `Papers.«arxiv-2301.11473».pRec`, `dRec`, `seEoRec`, `cRec`, `closedTupleList`

## Source correspondence

Corresponds to notation and definitions in `kraw4.tex`
(`arXiv:2301.11473`):
* Section 2 (`kraw4.tex:160`): `c`
* Lemma 2 & Figures 1–3 (`kraw4.tex:195-215, 301-339`): `aut0`, `aut1`, `aut3`, `a₀`, `a₁`, `a₃`
* Section 3 (`kraw4.tex:357`): `powTwoSet` (`P₂`)
* Section 4 (`kraw4.tex:481-487`): `setA` (`A`), `setB` (`B`), `setD` (`D`), `setJ` (`J`)
-/

public section

namespace Papers.arxiv_2301_11473

/-! ### Cyclic complexity of Thue–Morse and exceptional index sets -/

/-- The cyclic complexity function `c(n) = c_t(n)` of the Thue–Morse word `TauCeti.thueMorse`. -/
noncomputable def c (n : ℕ) : ℕ :=
  InfiniteWord.cyclicComplexity TauCeti.thueMorse n

/-- Defining equation for `c`. -/
theorem c_def (n : ℕ) : c n = InfiniteWord.cyclicComplexity TauCeti.thueMorse n := by
  rfl

/-- The set `P₂ = {2 ^ i | i ≥ 0}` of powers of `2`. -/
def powTwoSet : Set ℕ :=
  {n | ∃ i : ℕ, n = 2 ^ i}

/-- Defining equation for `powTwoSet`. -/
theorem powTwoSet_def : powTwoSet = {n | ∃ i : ℕ, n = 2 ^ i} := by
  rfl

/-- Membership characterization for `powTwoSet`. -/
@[simp]
theorem mem_powTwoSet_iff {n : ℕ} : n ∈ powTwoSet ↔ ∃ i : ℕ, n = 2 ^ i := by
  rfl

/-- The exceptional set `A = {2 ^ k - 1 | k ≥ 1}`. -/
def setA : Set ℕ :=
  {n | ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k - 1}

/-- Defining equation for `setA`. -/
theorem setA_def : setA = {n | ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k - 1} := by
  rfl

/-- Membership characterization for `setA`. -/
@[simp]
theorem mem_setA_iff {n : ℕ} : n ∈ setA ↔ ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k - 1 := by
  rfl

/-- The exceptional set `B = {2 ^ k + 1 | k ≥ 2}`. -/
def setB : Set ℕ :=
  {n | ∃ k : ℕ, 2 ≤ k ∧ n = 2 ^ k + 1}

/-- Defining equation for `setB`. -/
theorem setB_def : setB = {n | ∃ k : ℕ, 2 ≤ k ∧ n = 2 ^ k + 1} := by
  rfl

/-- Membership characterization for `setB`. -/
@[simp]
theorem mem_setB_iff {n : ℕ} : n ∈ setB ↔ ∃ k : ℕ, 2 ≤ k ∧ n = 2 ^ k + 1 := by
  rfl

/-- The exceptional set `D = {12 * 2 ^ k - 3 | k ≥ 0}`. -/
def setD : Set ℕ :=
  {n | ∃ k : ℕ, n = 12 * 2 ^ k - 3}

/-- Defining equation for `setD`. -/
theorem setD_def : setD = {n | ∃ k : ℕ, n = 12 * 2 ^ k - 3} := by
  rfl

/-- Membership characterization for `setD`. -/
@[simp]
theorem mem_setD_iff {n : ℕ} : n ∈ setD ↔ ∃ k : ℕ, n = 12 * 2 ^ k - 3 := by
  rfl

/-- The exceptional set `J = {(2 ^ (2 * i + 1) + 1) * 2 ^ j | i ≥ 1, j ≥ 0}`. -/
def setJ : Set ℕ :=
  {n | ∃ i j : ℕ, 1 ≤ i ∧ n = (2 ^ (2 * i + 1) + 1) * 2 ^ j}

/-- Defining equation for `setJ`. -/
theorem setJ_def : setJ = {n | ∃ i j : ℕ, 1 ≤ i ∧ n = (2 ^ (2 * i + 1) + 1) * 2 ^ j} := by
  rfl

/-- Membership characterization for `setJ`. -/
@[simp]
theorem mem_setJ_iff {n : ℕ} :
    n ∈ setJ ↔ ∃ i j : ℕ, 1 ≤ i ∧ n = (2 ^ (2 * i + 1) + 1) * 2 ^ j := by
  rfl

/-! ### Explicit DFAOs for `a₀`, `a₁`, `a₃` (Figures 1–3) -/

/-- Transition function for `aut0` (`kraw4.tex`, Figure 1). -/
@[expose] def step0 (s : Fin 8) (b : Bool) : Fin 8 :=
  match s.1, b with
  | 0, false => 0 | 0, true => 1
  | 1, false => 2 | 1, true => 3
  | 2, _ => 4
  | 3, false => 5 | 3, true => 6
  | 4, _ => 4
  | 5, false => 3 | 5, true => 7
  | 6, _ => 6
  | 7, false => 7 | 7, true => 6
  | _, _ => 0

/-- Output table for `aut0` (`kraw4.tex`, Figure 1). -/
@[expose] def out0 (s : Fin 8) : ℤ :=
  match s.1 with
  | 0 => -1 | 1 => -1 | 2 => -2 | 3 => 2 | 4 => 4 | 5 => 2 | 6 => 2 | 7 => 6 | _ => 0

/-- Explicit 8-state MSB-first DFAO for `a₀` (Figure 1). -/
def aut0 : TauCeti.DFAO (Fin 2) (Fin 8) ℤ where
  step s a := step0 s (a.1 == 1)
  start := 0
  output := out0

/-- Transition function for `aut1` (`kraw4.tex`, Figure 2). -/
@[expose] def step1 (s : Fin 10) (b : Bool) : Fin 10 :=
  match s.1, b with
  | 0, false => 0 | 0, true => 1
  | 1, false => 2 | 1, true => 3
  | 2, false => 4 | 2, true => 2
  | 3, false => 5 | 3, true => 6
  | 4, _ => 4
  | 5, false => 7 | 5, true => 8
  | 6, false => 8 | 6, true => 6
  | 7, false => 5 | 7, true => 9
  | 8, _ => 8
  | 9, false => 8 | 9, true => 9
  | _, _ => 0

/-- Output table for `aut1` (`kraw4.tex`, Figure 2). -/
@[expose] def out1 (s : Fin 10) : ℤ :=
  match s.1 with
  | 0 => -4 | 1 => -4 | 2 => 0 | 3 => 2 | 4 => 4
  | 5 => 6 | 6 => 6 | 7 => 6 | 8 => 2 | 9 => 10 | _ => 0

/-- Explicit 10-state MSB-first DFAO for `a₁` (Figure 2). -/
def aut1 : TauCeti.DFAO (Fin 2) (Fin 10) ℤ where
  step s a := step1 s (a.1 == 1)
  start := 0
  output := out1

/-- Transition function for `aut3` (`kraw4.tex`, Figure 3). -/
@[expose] def step3 (s : Fin 16) (b : Bool) : Fin 16 :=
  match s.1, b with
  | 0, false => 0 | 0, true => 1
  | 1, false => 2 | 1, true => 3
  | 2, false => 4 | 2, true => 5
  | 3, false => 6 | 3, true => 7
  | 4, _ => 8
  | 5, false => 4 | 5, true => 9
  | 6, false => 10 | 6, true => 11
  | 7, false => 12 | 7, true => 7
  | 8, _ => 8
  | 9, false => 4 | 9, true => 5
  | 10, false => 13 | 10, true => 14
  | 11, false => 11 | 11, true => 8
  | 12, _ => 8
  | 13, false => 10 | 13, true => 11
  | 14, false => 15 | 14, true => 14
  | 15, _ => 8
  | _, _ => 0

/-- Output table for `aut3` (`kraw4.tex`, Figure 3). -/
@[expose] def out3 (s : Fin 16) : ℚ :=
  match s.1 with
  | 0 => -5 / 2 | 1 => -1 / 2 | 2 => 0 | 3 => 1 | 4 => -1 | 5 => 3 | 6 => 1 | 7 => 1
  | 8 => 0 | 9 => 1 | 10 => 0 | 11 => 2 | 12 => 1 | 13 => 2 | 14 => 0 | 15 => 2 | _ => 0

/-- Explicit 16-state MSB-first DFAO for `a₃` (Figure 3). -/
def aut3 : TauCeti.DFAO (Fin 2) (Fin 16) ℚ where
  step s a := step3 s (a.1 == 1)
  start := 0
  output := out3

/-- Structural-fuel evaluator for arbitrary binary step functions. -/
@[expose] def stAux {σ : Type*} (init : σ) (step : σ → Bool → σ) : ℕ → ℕ → σ
  | 0, _ => init
  | f + 1, n => if n = 0 then init else step (stAux init step f (n / 2)) (n % 2 == 1)

private lemma stAux_congr {σ : Type*} (init : σ) (step : σ → Bool → σ) :
    ∀ {f g n : ℕ}, n ≤ f → n ≤ g → stAux init step (f + 1) n = stAux init step (g + 1) n
  | 0, _, n, hf, _ => by
    have : n = 0 := by omega
    subst this; cases ‹_› <;> rfl
  | f + 1, 0, n, _, hg => by
    have : n = 0 := by omega
    subst this; rfl
  | f + 1, g + 1, n, hf, hg => by
    by_cases hn : n = 0
    · subst hn; rfl
    · simp only [stAux, hn, ↓reduceIte]
      exact congrArg (fun x ↦ step x (n % 2 == 1)) (stAux_congr init step (by omega) (by omega))

/-- Fast kernel-reducible state evaluator for `aut0`. -/
@[expose] def st0 (n : ℕ) : Fin 8 :=
  stAux 0 step0 (n + 1) n

/-- Fast kernel-reducible state evaluator for `aut1`. -/
@[expose] def st1 (n : ℕ) : Fin 10 :=
  stAux 0 step1 (n + 1) n

/-- Fast kernel-reducible state evaluator for `aut3`. -/
@[expose] def st3 (n : ℕ) : Fin 16 :=
  stAux 0 step3 (n + 1) n

private lemma stAux_step {σ : Type*} (init : σ) (step : σ → Bool → σ) {n : ℕ} (hn : n ≠ 0) :
    stAux init step (n + 1) n =
      step (stAux init step (n / 2 + 1) (n / 2)) (n % 2 == 1) := by
  have hcon := stAux_congr init step (f := n) (g := n + 1) (n := n) le_rfl (by omega)
  rw [hcon]
  simp only [stAux, hn, ↓reduceIte]
  exact congrArg (fun x ↦ step x (n % 2 == 1)) (stAux_congr init step (by omega) le_rfl)

private lemma digits_two_reverse_eval {σ Δ : Type*} (M : TauCeti.DFAO (Fin 2) σ Δ)
    (stepB : σ → Bool → σ) (stB : ℕ → σ)
    (hstep : ∀ s (a : Fin 2), M.step s a = stepB s (a.1 == 1))
    (hst0 : stB 0 = M.start)
    (hst_rec : ∀ n ≠ 0, stB n = stepB (stB (n / 2)) (n % 2 == 1)) (n : ℕ) :
    M.eval (((Nat.digits 2 n).map (Fin.ofNat 2)).reverse) = stB n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hst0]
    · have hdig : Nat.digits 2 n = n % 2 :: Nat.digits 2 (n / 2) := by
        rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hn)]
      have hdiv_lt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      rw [hdig, List.map_cons, List.reverse_cons, TauCeti.DFAO.eval_append_singleton,
        ih _ hdiv_lt, hstep, hst_rec n hn]
      have hmod_lt : n % 2 < 2 := Nat.mod_lt n (by decide)
      have hof : (Fin.ofNat 2 (n % 2)).1 = n % 2 := by
        simp [Fin.ofNat, Nat.mod_eq_of_lt hmod_lt]
      rw [hof]

private lemma st0_rec {n : ℕ} (hn : n ≠ 0) : st0 n = step0 (st0 (n / 2)) (n % 2 == 1) :=
  stAux_step (0 : Fin 8) step0 hn

private lemma st1_rec {n : ℕ} (hn : n ≠ 0) : st1 n = step1 (st1 (n / 2)) (n % 2 == 1) :=
  stAux_step (0 : Fin 10) step1 hn

private lemma st3_rec {n : ℕ} (hn : n ≠ 0) : st3 n = step3 (st3 (n / 2)) (n % 2 == 1) :=
  stAux_step (0 : Fin 16) step3 hn

/-- `a₀ : ℕ → ℤ`, the 2-automatic sequence specified by `aut0`. -/
def a₀ (n : ℕ) : ℤ :=
  aut0.output (aut0.eval (((Nat.digits 2 n).map (Fin.ofNat 2)).reverse))

/-- Defining equation for `a₀`. -/
theorem a₀_def (n : ℕ) :
    a₀ n = aut0.output (aut0.eval (((Nat.digits 2 n).map (Fin.ofNat 2)).reverse)) := by
  rfl

/-- `a₁ : ℕ → ℤ`, the 2-automatic sequence specified by `aut1`. -/
def a₁ (n : ℕ) : ℤ :=
  aut1.output (aut1.eval (((Nat.digits 2 n).map (Fin.ofNat 2)).reverse))

/-- Defining equation for `a₁`. -/
theorem a₁_def (n : ℕ) :
    a₁ n = aut1.output (aut1.eval (((Nat.digits 2 n).map (Fin.ofNat 2)).reverse)) := by
  rfl

/-- `a₃ : ℕ → ℚ`, the 2-automatic sequence specified by `aut3`. -/
def a₃ (n : ℕ) : ℚ :=
  aut3.output (aut3.eval (((Nat.digits 2 n).map (Fin.ofNat 2)).reverse))

/-- Defining equation for `a₃`. -/
theorem a₃_def (n : ℕ) :
    a₃ n = aut3.output (aut3.eval (((Nat.digits 2 n).map (Fin.ofNat 2)).reverse)) := by
  rfl

/-- Fast evaluation formula `a₀ n = out0 (st0 n)`. -/
theorem a₀_eq_out0 (n : ℕ) : a₀ n = out0 (st0 n) := by
  rw [a₀_def]
  have hev := digits_two_reverse_eval aut0 step0 st0 (fun _ _ ↦ rfl) (by decide)
    (fun _ hk ↦ st0_rec hk) n
  rw [hev]
  rfl

/-- Fast evaluation formula `a₁ n = out1 (st1 n)`. -/
theorem a₁_eq_out1 (n : ℕ) : a₁ n = out1 (st1 n) := by
  rw [a₁_def]
  have hev := digits_two_reverse_eval aut1 step1 st1 (fun _ _ ↦ rfl) (by decide)
    (fun _ hk ↦ st1_rec hk) n
  rw [hev]
  rfl

/-- Fast evaluation formula `a₃ n = out3 (st3 n)`. -/
theorem a₃_eq_out3 (n : ℕ) : a₃ n = out3 (st3 n) := by
  rw [a₃_def]
  have hev := digits_two_reverse_eval aut3 step3 st3 (fun _ _ ↦ rfl) (by decide)
    (fun _ hk ↦ st3_rec hk) n
  rw [hev]
  rfl

/-- `st0 (2 * n) = step0 (st0 n) false`. -/
@[simp]
theorem st0_two_mul (n : ℕ) : st0 (2 * n) = step0 (st0 n) false := by
  rcases eq_or_ne n 0 with rfl | hn
  · decide
  · rw [st0_rec (by omega)]; simp

/-- `st0 (2 * n + 1) = step0 (st0 n) true`. -/
@[simp]
theorem st0_two_mul_add_one (n : ℕ) : st0 (2 * n + 1) = step0 (st0 n) true := by
  rw [st0_rec (by omega)]
  have hdiv : (2 * n + 1) / 2 = n := by omega
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  simp [hdiv, hmod]

/-- `st1 (2 * n) = step1 (st1 n) false`. -/
@[simp]
theorem st1_two_mul (n : ℕ) : st1 (2 * n) = step1 (st1 n) false := by
  rcases eq_or_ne n 0 with rfl | hn
  · decide
  · rw [st1_rec (by omega)]; simp

/-- `st1 (2 * n + 1) = step1 (st1 n) true`. -/
@[simp]
theorem st1_two_mul_add_one (n : ℕ) : st1 (2 * n + 1) = step1 (st1 n) true := by
  rw [st1_rec (by omega)]
  have hdiv : (2 * n + 1) / 2 = n := by omega
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  simp [hdiv, hmod]

/-- `st3 (2 * n) = step3 (st3 n) false`. -/
@[simp]
theorem st3_two_mul (n : ℕ) : st3 (2 * n) = step3 (st3 n) false := by
  rcases eq_or_ne n 0 with rfl | hn
  · decide
  · rw [st3_rec (by omega)]; simp

/-- `st3 (2 * n + 1) = step3 (st3 n) true`. -/
@[simp]
theorem st3_two_mul_add_one (n : ℕ) : st3 (2 * n + 1) = step3 (st3 n) true := by
  rw [st3_rec (by omega)]
  have hdiv : (2 * n + 1) / 2 = n := by omega
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  simp [hdiv, hmod]

/-- `a₀` is `2`-automatic. -/
theorem a₀_isAutomatic : TauCeti.IsAutomatic 2 a₀ :=
  TauCeti.isAutomatic_iff_exists_dfao_reverse.mpr ⟨Fin 8, inferInstance, aut0, fun _ ↦ rfl⟩

/-- `a₁` is `2`-automatic. -/
theorem a₁_isAutomatic : TauCeti.IsAutomatic 2 a₁ :=
  TauCeti.isAutomatic_iff_exists_dfao_reverse.mpr ⟨Fin 10, inferInstance, aut1, fun _ ↦ rfl⟩

/-- `a₃` is `2`-automatic. -/
theorem a₃_isAutomatic : TauCeti.IsAutomatic 2 a₃ :=
  TauCeti.isAutomatic_iff_exists_dfao_reverse.mpr ⟨Fin 16, inferInstance, aut3, fun _ ↦ rfl⟩

/-! ### Explicit 2-step recurrences and closed 16-tuple automaton invariant -/

/-- Structural-fuel helper for `pRec`. -/
@[expose] def pRecAux : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1 | _ + 1, 1 => 2 | _ + 1, 2 => 4 | _ + 1, 3 => 6
  | f + 1, n + 4 =>
    let k := n + 4
    if k % 2 = 0 then pRecAux f (k / 2) + pRecAux f (k / 2 + 1)
    else 2 * pRecAux f (k / 2 + 1)

/-- Explicit 2-step recurrence for Thue–Morse subword complexity `p(n)`. -/
@[expose] def pRec (n : ℕ) : ℕ :=
  pRecAux (n + 1) n

/-- Structural-fuel helper for `dRec`. -/
@[expose] def dRecAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0 | _ + 1, 1 => 2 | _ + 1, 2 => 4 | _ + 1, 3 => 4
  | f + 1, n + 4 =>
    let k := n + 4
    if k % 2 = 0 then 2 * dRecAux f (k / 2)
    else pRec (k / 2 + 1) + pRec (k / 2 + 2) - dRecAux f (k / 2) - dRecAux f (k / 2 + 1)

/-- Explicit 2-step recurrence for mismatch count `d(n) = #{u ∈ L_{n+1}(t) : u[0] ≠ u[n]}`. -/
@[expose] def dRec (n : ℕ) : ℕ :=
  dRecAux (n + 1) n

/-- Structural-fuel helper for `seEoRec`. -/
@[expose] def seEoRecAux : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (2, 2)
  | _ + 1, 0 => (2, 2) | _ + 1, 1 => (4, 4) | _ + 1, 2 => (6, 4) | _ + 1, 3 => (8, 8)
  | f + 1, n + 4 =>
    let k := n + 4
    if k % 2 = 0 then
      ((seEoRecAux f (k / 2)).2 + dRec (k / 2),
        (seEoRecAux f (k / 2)).1 + pRec (k / 2 + 1) - dRec (k / 2))
    else
      (2 * (pRec (k / 2 + 2) - dRec (k / 2 + 1)), 2 * dRec (k / 2 + 1))

/-- Explicit joint 2-step recurrence returning `(se(n), eo(n))`. -/
@[expose] def seEoRec (n : ℕ) : ℕ × ℕ :=
  seEoRecAux (n + 1) n

/-- Structural-fuel helper for `cRec`. -/
@[expose] def cRecAux : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1 | _ + 1, 1 => 2 | _ + 1, 2 => 3 | _ + 1, 3 => 2
  | _ + 1, 4 => 4 | _ + 1, 5 => 4 | _ + 1, 6 => 6 | _ + 1, 7 => 8
  | f + 1, n + 8 =>
    let k := n + 8
    if k % 2 = 0 then cRecAux f (k / 2) + dRec (k / 2)
    else 2 * pRec (k / 2 + 1) - (seEoRec (k / 2)).2 - dRec (k / 2)

/-- Explicit 2-step recurrence computing `c(n)` via `pRec`, `dRec`, and `seEoRec`. -/
@[expose] def cRec (n : ℕ) : ℕ :=
  cRecAux (n + 1) n

/-- Structural-fuel helper for `isPow4Mul6`. -/
@[expose] def isPow4Mul6Aux : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, n =>
    if n = 0 then false
    else if n % 4 = 0 then isPow4Mul6Aux f (n / 4) else n == 6

/-- Predicate testing `n = 6 * 4 ^ k` (`k ≥ 0`). -/
@[expose] def isPow4Mul6 (n : ℕ) : Bool :=
  isPow4Mul6Aux (n + 1) n

/-- Structural-fuel helper for `isPow4Mul3`. -/
@[expose] def isPow4Mul3Aux : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, n =>
    if n = 0 then false
    else if n % 4 = 0 then isPow4Mul3Aux f (n / 4) else n == 3

/-- Predicate testing `n = 3 * 4 ^ k` (`k ≥ 0`). -/
@[expose] def isPow4Mul3 (n : ℕ) : Bool :=
  isPow4Mul3Aux (n + 1) n

/-- Boolean correction `δ(n) = 4` if `n = 6 * 4 ^ k`, else `0`. -/
@[expose] def deltaRec (n : ℕ) : ℕ :=
  if isPow4Mul6 n then 4 else 0

/-- Joint 11-component state tuple tracking `(aut0(n..n+2), dp(n..n+1), is6/is3(n..n+1),
aut1(n), aut3(n))`. -/
abbrev StateTuple : Type :=
  Fin 8 × Fin 8 × Fin 8 × ℕ × ℕ × Bool × Bool × Bool × Bool × Fin 10 × Fin 16

/-- State tuple at index `n`. -/
@[expose] def stateTupleAt (n : ℕ) : StateTuple :=
  (st0 n, st0 (n + 1), st0 (n + 2), pRec (n + 1) - pRec n, pRec (n + 2) - pRec (n + 1),
    isPow4Mul6 n, isPow4Mul3 n, isPow4Mul6 (n + 1), isPow4Mul3 (n + 1), st1 n, st3 n)

/-- Transition map on `StateTuple` corresponding to `n ↦ 2 * n`. -/
@[expose] def evenTupleStep (t : StateTuple) : StateTuple :=
  let (s0, s1, _, d0, d1, i60, i30, _, _, s1a, s3a) := t
  (step0 s0 false, step0 s0 true, step0 s1 false, d0, d1, i30, i60, false, false,
    step1 s1a false, step3 s3a false)

/-- Transition map on `StateTuple` corresponding to `n ↦ 2 * n + 1`. -/
@[expose] def oddTupleStep (t : StateTuple) : StateTuple :=
  let (s0, s1, _, _, d1, _, _, i61, i31, s1a, s3a) := t
  (step0 s0 true, step0 s1 false, step0 s1 true, d1, d1, false, false, i31, i61,
    step1 s1a true, step3 s3a true)

/-- Helper closing a finite list under `evenTupleStep` and `oddTupleStep` in one step. -/
@[expose] def closeTupleStep (xs : List StateTuple) : List StateTuple :=
  (xs ++ xs.map evenTupleStep ++ xs.map oddTupleStep).eraseDups

/-- The exact 16-element closed invariant set generated from `stateTupleAt 4..15`. -/
@[expose] def closedTupleList : List StateTuple :=
  Nat.iterate closeTupleStep 6 ((List.range 12).map fun i ↦ stateTupleAt (i + 4))

end Papers.arxiv_2301_11473
