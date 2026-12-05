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

public import PaperLib.Computability.AutomaticSequence.Decimation
public import PaperLib.Computability.AutomaticSequence.PeriodDoubling
public import PaperLib.Computability.AutomaticSequence.RudinShapiro
public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import PaperLib.Computability.AutomaticSequence.Transducer
public import PaperLib.Computability.AutomaticSequence.UniformMorphism
public import Mathlib.Data.Nat.Fib.Zeckendorf
public import Mathlib.Data.Nat.MaxPowDiv

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.PadicValNat
import Mathlib.Data.ZMod.Basic
import TauCeti.Computability.AutomaticSequence.ReadingDirection
import TauCeti.Data.Nat.Digits

/-!
# Preliminaries, Numeration Bridges, and Running-Sum Transduction Examples

Section 2 (and appendix `RUNSUM2`) of Jeffrey Shallit and Anatoly Zavyalov, *Transduction of
Automatic Sequences and Applications*, under standard Lean axioms: prolongable morphisms and
base-`k`/Zeckendorf representations, Cobham's DFAO–morphism correspondence, `runSum2Transducer`
and `runningSumMod 2`, and Examples 1–3 (alternating paperfolding to Rudin–Shapiro, Thue–Morse
running sums with the misprinted 16th digit `1` vs. true `0` and `iterRunSum2`, and
period-doubling to shifted Thue–Morse).
-/

@[expose] public section

namespace Papers.arxiv_2303_15203

open PaperLib Computability TauCeti

/-! ### Words, prolongable morphisms, and numeration systems -/

section WordsAndNumeration

/-- Prolongability of a `k`-uniform morphism (`2 ≤ k`) at `a` holds iff `wordBlock a` begins
with `a` followed by a tail `x` whose iterates never vanish. -/
theorem isProlongable_iff_wordBlock_eq_cons {k : ℕ} [NeZero k] {Q : Type*} (hk : 2 ≤ k)
    (h : UniformMorphism k Q) (a : Q) :
    h.IsProlongable a ↔
      ∃ x : List Q, h.wordBlock a = a :: x ∧ ∀ n : ℕ, h.expandWord^[n] x ≠ [] := by
  constructor
  · intro ha
    have hlen : (h.wordBlock a).length = k := h.length_wordBlock a
    cases hw : h.wordBlock a with
    | nil => rw [hw] at hlen; simp at hlen; omega
    | cons b x =>
      have h0 := h.getElem_wordBlock a 0 (by omega)
      simp only [hw, List.getElem_cons_zero] at h0
      have hba : b = a := h0.trans ha.block_zero; subst hba
      have hxlen : 1 ≤ x.length := by rw [hw, List.length_cons] at hlen; omega
      have hitlen : ∀ m, (h.expandWord^[m] x).length = k ^ m * x.length := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Function.iterate_succ_apply', h.length_expandWord, ih, pow_succ', mul_assoc]
      refine ⟨x, rfl, fun n hnil ↦ ?_⟩
      have hpos : 0 < k ^ n * x.length := Nat.mul_pos (pow_pos (by omega) n) hxlen
      have hlen_n := hitlen n; rw [hnil, List.length_nil] at hlen_n; omega
  · rintro ⟨x, hx, _⟩
    have h0 := h.getElem_wordBlock a 0 (by simp [h.length_wordBlock]; omega)
    simp only [hx, List.getElem_cons_zero] at h0
    exact (UniformMorphism.isProlongable_iff h a).mpr h0.symm

/-- Morphic sequence `n ↦ lam (h.fixedPoint a n)` obtained by coding the fixed point of `h`. -/
def morphicSeq {k : ℕ} [NeZero k] {Q Δ : Type*} (h : UniformMorphism k Q) (a : Q)
    (lam : Q → Δ) (n : ℕ) : Δ := lam (h.fixedPoint a n)

/-- Unfolded formula for `morphicSeq`. -/
theorem morphicSeq_def {k : ℕ} [NeZero k] {Q Δ : Type*} (h : UniformMorphism k Q) (a : Q)
    (lam : Q → Δ) : morphicSeq h a lam = fun n ↦ lam (h.fixedPoint a n) := rfl

/-- Pointwise evaluation of `morphicSeq`. -/
@[simp, grind =] theorem morphicSeq_apply {k : ℕ} [NeZero k] {Q Δ : Type*}
    (h : UniformMorphism k Q) (a : Q) (lam : Q → Δ) (n : ℕ) :
    morphicSeq h a lam n = lam (h.fixedPoint a n) := rfl

/-- Over a finite alphabet `Q`, any `morphicSeq` of a `k`-uniform morphism is `k`-automatic. -/
theorem isAutomatic_morphicSeq {k : ℕ} [NeZero k] {Q Δ : Type*} [Finite Q]
    (h : UniformMorphism k Q) (a : Q) (lam : Q → Δ) : IsAutomatic k (morphicSeq h a lam) :=
  h.isAutomatic_map_fixedPoint a lam

/-- Least-significant-digit-first base-`k` representation of `n` over `Fin k`. -/
def lsdDigits (k : ℕ) [NeZero k] (n : ℕ) : List (Fin k) := (Nat.digits k n).map (Fin.ofNat k)

/-- Unfolded definition of `lsdDigits`. -/
theorem lsdDigits_def (k : ℕ) [NeZero k] (n : ℕ) :
    lsdDigits k n = (Nat.digits k n).map (Fin.ofNat k) := rfl

/-- Most-significant-digit-first base-`k` representation of `n` over `Fin k`. -/
def msdDigits (k : ℕ) [NeZero k] (n : ℕ) : List (Fin k) := (lsdDigits k n).reverse

/-- Unfolded definition of `msdDigits`. -/
theorem msdDigits_def (k : ℕ) [NeZero k] (n : ℕ) :
    msdDigits k n = ((Nat.digits k n).map (Fin.ofNat k)).reverse := rfl

/-- The lsd-`k` representation of `0` is empty. -/
@[simp, grind =] theorem lsdDigits_zero (k : ℕ) [NeZero k] : lsdDigits k 0 = [] := by
  simp [lsdDigits_def]
/-- The msd-`k` representation of `0` is empty. -/
@[simp, grind =] theorem msdDigits_zero (k : ℕ) [NeZero k] : msdDigits k 0 = [] := by
  simp [msdDigits_def]
/-- Reversing `msdDigits k n` recovers `lsdDigits k n`. -/
@[simp, grind =] theorem msdDigits_reverse (k : ℕ) [NeZero k] (n : ℕ) :
    (msdDigits k n).reverse = lsdDigits k n := by simp [msdDigits_def, lsdDigits_def]
/-- Reversing `lsdDigits k n` recovers `msdDigits k n`. -/
@[simp, grind =] theorem lsdDigits_reverse (k : ℕ) [NeZero k] (n : ℕ) :
    (lsdDigits k n).reverse = msdDigits k n := rfl
/-- Evaluating `lsdDigits k n` in base `k` (`2 ≤ k`) recovers `n`. -/
@[simp, grind =] theorem ofDigits_lsdDigits {k : ℕ} [NeZero k] (hk : 2 ≤ k) (n : ℕ) :
    Nat.ofDigits k ((lsdDigits k n).map Fin.val) = n := by
  rw [lsdDigits_def, Nat.map_val_map_ofNat_digits hk, Nat.ofDigits_digits]
/-- Reversing `msdDigits k n` and evaluating in base `k` (`2 ≤ k`) recovers `n`. -/
@[simp, grind =] theorem ofDigits_msdDigits_reverse {k : ℕ} [NeZero k] (hk : 2 ≤ k) (n : ℕ) :
    Nat.ofDigits k ((msdDigits k n).map Fin.val).reverse = n := by
  rw [← List.map_reverse, msdDigits_reverse, ofDigits_lsdDigits hk]

/-- For `2 ≤ k` and `n ≠ 0`, `msdDigits k n` has a nonzero leading digit. -/
theorem msdDigits_head?_ne_zero {k : ℕ} [NeZero k] (hk : 2 ≤ k) {n : ℕ} (hn : n ≠ 0) :
    (msdDigits k n).head? ≠ some 0 := by
  have hne : Nat.digits k n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
  have hhead : (msdDigits k n).head? = some (Fin.ofNat k ((Nat.digits k n).getLast hne)) := by
    rw [msdDigits_def]; conv_lhs =>
      rw [(List.dropLast_append_getLast hne).symm, List.map_append, List.map_singleton,
        List.reverse_append]
    rfl
  rw [hhead]; intro heq
  have hval := congrArg Fin.val (Option.some.inj heq)
  simp only [Fin.val_ofNat, Fin.val_zero,
    Nat.mod_eq_of_lt (Nat.digits_lt_base hk (List.getLast_mem hne))] at hval
  exact Nat.getLast_digit_ne_zero k hn hval

/-- The msd-`2` representation of `13` is `1101` and the lsd-`2` representation is `1011`. -/
theorem msdDigits_lsdDigits_two_thirteen :
    msdDigits 2 13 = [1, 1, 0, 1] ∧ lsdDigits 2 13 = [1, 0, 1, 1] := by decide

/-- Zeckendorf decomposition of `14`: `F_7 + F_2 = 13 + 1` (msd Fibonacci word `100001`). -/
theorem zeckendorf_fourteen : Nat.zeckendorf 14 = [7, 2] := by
  have hrep : ([7, 2] : List ℕ).IsZeckendorfRep := by simp [List.IsZeckendorfRep]
  rw [← (by decide : (([7, 2] : List ℕ).map Nat.fib).sum = 14)]
  exact Nat.zeckendorf_sum_fib hrep

end WordsAndNumeration

/-! ### DFAOs and Cobham's DFAO–morphism correspondence -/

section DFAOAndMorphismBridge

/-- Sequence computed by a DFAO `M` over `Fin k` reading `msdDigits k n` from `M.start`. -/
def dfaoComputeMsd {k : ℕ} [NeZero k] {Q Δ : Type*} (M : DFAO (Fin k) Q Δ) (n : ℕ) : Δ :=
  M.output (M.eval (msdDigits k n))
/-- Unfolded formula for `dfaoComputeMsd`. -/
theorem dfaoComputeMsd_def {k : ℕ} [NeZero k] {Q Δ : Type*} (M : DFAO (Fin k) Q Δ) :
    dfaoComputeMsd M = fun n ↦ M.output (M.eval (msdDigits k n)) := rfl
/-- Pointwise evaluation of `dfaoComputeMsd`. -/
@[simp, grind =] theorem dfaoComputeMsd_apply {k : ℕ} [NeZero k] {Q Δ : Type*}
    (M : DFAO (Fin k) Q Δ) (n : ℕ) :
    dfaoComputeMsd M n = M.output (M.eval (msdDigits k n)) := rfl

/-- A sequence is `k`-automatic iff some finite-state DFAO computes it in msd-`k` mode. -/
theorem isAutomatic_iff_exists_dfao_msd {k : ℕ} [NeZero k] {Δ : Type*} {x : ℕ → Δ} :
    IsAutomatic k x ↔
      ∃ (Q : Type) (_ : Fintype Q) (M : DFAO (Fin k) Q Δ), ∀ n, x n = dfaoComputeMsd M n :=
  isAutomatic_iff_exists_dfao_reverse

/-- Cobham's `k`-uniform morphism associated with a DFAO `M` over `Fin k`. -/
def dfaoToMorphism {k : ℕ} {Q Δ : Type*} (M : DFAO (Fin k) Q Δ) : UniformMorphism k Q where
  block := M.step
/-- Unfolded formula for `dfaoToMorphism`. -/
theorem dfaoToMorphism_def {k : ℕ} {Q Δ : Type*} (M : DFAO (Fin k) Q Δ) :
    dfaoToMorphism M = ⟨M.step⟩ := rfl
/-- On each state `q`, the `k`-letter block of `dfaoToMorphism M` lists `M.step q d`. -/
@[simp, grind =] theorem dfaoToMorphism_wordBlock {k : ℕ} {Q Δ : Type*} (M : DFAO (Fin k) Q Δ)
    (q : Q) : (dfaoToMorphism M).wordBlock q = (List.finRange k).map (M.step q) := by
  rw [UniformMorphism.wordBlock_def]; rfl
/-- `dfaoToMorphism M` is prolongable at `M.start` iff `M.step M.start 0 = M.start`. -/
@[grind =] theorem isProlongable_dfaoToMorphism_iff {k : ℕ} [NeZero k] {Q Δ : Type*}
    (M : DFAO (Fin k) Q Δ) :
    (dfaoToMorphism M).IsProlongable M.start ↔ M.step M.start 0 = M.start := by
  rw [UniformMorphism.isProlongable_iff]; rfl
/-- Converting `dfaoToMorphism M` back to a DFAO with `M.start` and `M.output` recovers `M`. -/
@[simp, grind =] theorem toDFAO_dfaoToMorphism {k : ℕ} {Q Δ : Type*} (M : DFAO (Fin k) Q Δ) :
    (dfaoToMorphism M).toDFAO M.start M.output = M := by
  rw [UniformMorphism.toDFAO_def]; rfl

/-- State evaluation of `M` on `msdDigits k n` equals `(dfaoToMorphism M).fixedPoint`. -/
theorem eval_msdDigits_eq_fixedPoint_dfaoToMorphism {k : ℕ} [NeZero k] {Q Δ : Type*}
    (M : DFAO (Fin k) Q Δ) (n : ℕ) :
    M.eval (msdDigits k n) = (dfaoToMorphism M).fixedPoint M.start n := by
  conv_lhs =>
    rw [← toDFAO_dfaoToMorphism M, UniformMorphism.toDFAO_eq_mapOutput, DFAO.eval_mapOutput]
  rw [UniformMorphism.fixedPoint_def, msdDigits_def]

/-- Output of `M` in msd-`k` mode equals `morphicSeq (dfaoToMorphism M) M.start M.output`. -/
theorem dfaoComputeMsd_eq_morphicSeq {k : ℕ} [NeZero k] {Q Δ : Type*} (M : DFAO (Fin k) Q Δ)
    (n : ℕ) : dfaoComputeMsd M n = morphicSeq (dfaoToMorphism M) M.start M.output n := by
  rw [dfaoComputeMsd_apply, morphicSeq_apply, eval_msdDigits_eq_fixedPoint_dfaoToMorphism]

/-- When `2 ≤ k` and `M.step M.start 0 = M.start`, `dfaoToMorphism M` is prolongable at
`M.start`, leading-zero invariant, and every iterated prefix word matches `dfaoComputeMsd M`. -/
theorem dfaoToMorphism_prolongable_properties {k : ℕ} [NeZero k] {Q Δ : Type*} (hk : 2 ≤ k)
    (M : DFAO (Fin k) Q Δ) (h0 : M.step M.start 0 = M.start) :
    (dfaoToMorphism M).IsProlongable M.start ∧
      (∀ n (d : Fin k), (dfaoToMorphism M).fixedPoint M.start (k * n + d) =
        M.step ((dfaoToMorphism M).fixedPoint M.start n) d) ∧
      (∀ r n, M.compute (List.replicate r 0 ++ msdDigits k n) = dfaoComputeMsd M n) ∧
      (∀ m n (hn : n < ((dfaoToMorphism M).iterWord M.start m).length),
        M.output (((dfaoToMorphism M).iterWord M.start m)[n]'hn) = dfaoComputeMsd M n) := by
  have hprog := (isProlongable_dfaoToMorphism_iff M).mpr h0
  refine ⟨hprog, fun n d ↦ hprog.fixedPoint_mul_add hk d n,
    fun r n ↦ M.compute_replicate_append_of_step_start_eq h0 r (msdDigits k n), fun m n hn ↦ ?_⟩
  rw [hprog.getElem_iterWord hk m hn, ← eval_msdDigits_eq_fixedPoint_dfaoToMorphism,
    dfaoComputeMsd_apply]

/-- Adjoining a fresh initial state via `UniformMorphism.ofDFAO M` recovers `dfaoComputeMsd M`
without assuming `M.step M.start 0 = M.start`. -/
theorem dfaoComputeMsd_eq_ofDFAO {k : ℕ} [NeZero k] {Q Δ : Type*} (hk : 2 ≤ k)
    (M : DFAO (Fin k) Q Δ) (n : ℕ) :
    dfaoComputeMsd M n =
      M.output (((UniformMorphism.ofDFAO M).fixedPoint none n).getD M.start) := by
  rw [dfaoComputeMsd_apply]
  exact congrArg M.output (UniformMorphism.getD_fixedPoint_ofDFAO hk M n).symm

/-- Converse morphism-to-DFAO construction: `(h.toDFAO q₀ lam).step q d = (h.wordBlock q)[d]`
and `h.toDFAO q₀ lam` computes `morphicSeq h q₀ lam` in msd-`k` mode. -/
theorem dfaoComputeMsd_toDFAO {k : ℕ} [NeZero k] {Q Δ : Type*} (h : UniformMorphism k Q)
    (q₀ : Q) (lam : Q → Δ) :
    (∀ (q : Q) (d : Fin k), (h.toDFAO q₀ lam).step q d =
      (h.wordBlock q)[(d : ℕ)]'(by rw [h.length_wordBlock]; exact d.isLt)) ∧
      (∀ n : ℕ, dfaoComputeMsd (h.toDFAO q₀ lam) n = morphicSeq h q₀ lam n) := by
  refine ⟨fun q d ↦ ?_, fun n ↦ ?_⟩
  · rw [UniformMorphism.toDFAO_step, h.getElem_wordBlock q d.1 (by simp)]
  · rw [dfaoComputeMsd_apply, UniformMorphism.toDFAO_output, msdDigits_def,
      UniformMorphism.eval_toDFAO_digits_reverse, morphicSeq_apply]

end DFAOAndMorphismBridge

/-! ### 1-uniform transducers and `RUNSUM2` -/

section RunningSumTransducer

/-- Two-state `1`-uniform transducer computing the running sum modulo `2` over `Bool`
(`false = 0`, `true = 1`): initial state `false`, transition/output `xor s a`. -/
def runSum2Transducer : UniformTransducer Bool Bool Bool where
  step := xor
  start := false
  output := xor
/-- Unfolded constructor formula for `runSum2Transducer`. -/
theorem runSum2Transducer_def : runSum2Transducer = ⟨xor, false, xor⟩ := rfl
/-- Transition function of `runSum2Transducer`. -/
@[simp, grind =] theorem runSum2Transducer_step (s a : Bool) :
    runSum2Transducer.step s a = xor s a := rfl
/-- Initial state of `runSum2Transducer`. -/
@[simp, grind =] theorem runSum2Transducer_start : runSum2Transducer.start = false := rfl
/-- Output function of `runSum2Transducer`. -/
@[simp, grind =] theorem runSum2Transducer_output (s a : Bool) :
    runSum2Transducer.output s a = xor s a := rfl

/-- Explicit transition and output equations of `runSum2Transducer` on `false` and `true`. -/
theorem runSum2Transducer_equations :
    (runSum2Transducer.step false false = false ∧ runSum2Transducer.step false true = true ∧
      runSum2Transducer.step true false = true ∧ runSum2Transducer.step true true = false) ∧
    (runSum2Transducer.output false false = false ∧ runSum2Transducer.output false true = true ∧
      runSum2Transducer.output true false = true ∧
      runSum2Transducer.output true true = false) := by decide

/-- Canonical `ℕ`-valued running-sum-modulo-`2` transducer `UniformTransducer.runningSumMod 2`. -/
def runSum2NatTransducer : UniformTransducer (ZMod 2) ℕ ℕ := UniformTransducer.runningSumMod 2

/-- Pointwise evaluation of `runSum2NatTransducer` returns the partial sum modulo `2`. -/
@[simp, grind =] theorem transduce_runSum2NatTransducer (x : ℕ → ℕ) (n : ℕ) :
    runSum2NatTransducer.transduce x n = (∑ i ∈ Finset.range (n + 1), x i) % 2 :=
  UniformTransducer.transduce_runningSumMod 2 x n

private lemma toNat_xor_eq_add_mod_two (a b : Bool) :
    (xor a b).toNat = (a.toNat + b.toNat) % 2 := by cases a <;> cases b <;> rfl

/-- State of `runSum2Transducer` before index `n` tracks `(∑ i < n, (x i).toNat) % 2`. -/
theorem stateAt_runSum2Transducer_toNat (x : ℕ → Bool) (n : ℕ) :
    (runSum2Transducer.stateAt x n).toNat = (∑ i ∈ Finset.range n, (x i).toNat) % 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [UniformTransducer.stateAt_succ, runSum2Transducer_step, toNat_xor_eq_add_mod_two, ih,
      Finset.sum_range_succ, Nat.mod_add_mod]

/-- Transducing `x : ℕ → Bool` by `runSum2Transducer` computes `(∑ i ≤ n, (x i).toNat) % 2`. -/
theorem transduce_runSum2Transducer_toNat (x : ℕ → Bool) (n : ℕ) :
    (runSum2Transducer.transduce x n).toNat = (∑ i ∈ Finset.range (n + 1), (x i).toNat) % 2 := by
  rw [UniformTransducer.transduce_apply, runSum2Transducer_output, toNat_xor_eq_add_mod_two,
    stateAt_runSum2Transducer_toNat, Finset.sum_range_succ, Nat.mod_add_mod]

/-- Equivalence between `runSum2Transducer` over `Bool` and `runSum2NatTransducer` over `ℕ`. -/
theorem transduce_runSum2Transducer_eq_runSum2NatTransducer (x : ℕ → Bool) (n : ℕ) :
    (runSum2Transducer.transduce x n).toNat =
      runSum2NatTransducer.transduce (fun i ↦ (x i).toNat) n := by
  rw [transduce_runSum2Transducer_toNat, transduce_runSum2NatTransducer]

/-- Boolean equivalence between `runSum2Transducer` and `runSum2NatTransducer = 1`. -/
theorem runSum2Transducer_transduce_eq_decide_nat (x : ℕ → Bool) (n : ℕ) :
    runSum2Transducer.transduce x n =
      decide (runSum2NatTransducer.transduce (fun i ↦ (x i).toNat) n = 1) := by
  rw [← transduce_runSum2Transducer_eq_runSum2NatTransducer]
  cases runSum2Transducer.transduce x n <;> rfl

/-- At `n = 0`, `runSum2Transducer.transduce x` emits `x 0`. -/
@[simp, grind =] theorem runSum2Transducer_transduce_zero (x : ℕ → Bool) :
    runSum2Transducer.transduce x 0 = x 0 := by simp [UniformTransducer.transduce_zero]

/-- Recurrence of `runSum2Transducer.transduce`: `y (n + 1) = xor (y n) (x (n + 1))`. -/
theorem runSum2Transducer_transduce_succ (x : ℕ → Bool) (n : ℕ) :
    runSum2Transducer.transduce x (n + 1) = xor (runSum2Transducer.transduce x n) (x (n + 1)) :=
  rfl

/-- Consecutive `xor` differences of `runSum2Transducer.transduce x` recover `x (n + 1)`. -/
theorem xor_runSum2Transducer_transduce_succ (x : ℕ → Bool) (n : ℕ) :
    xor (runSum2Transducer.transduce x (n + 1)) (runSum2Transducer.transduce x n) =
      x (n + 1) := by
  rw [runSum2Transducer_transduce_succ]
  cases runSum2Transducer.transduce x n <;> cases x (n + 1) <;> rfl

/-- Unique characterization of `runSum2Transducer.transduce x` by initial value and consecutive
`xor` differences. -/
theorem eq_runSum2Transducer_transduce_iff {x y : ℕ → Bool} :
    y = runSum2Transducer.transduce x ↔
      y 0 = x 0 ∧ ∀ n : ℕ, xor (y (n + 1)) (y n) = x (n + 1) := by
  constructor
  · rintro rfl; exact ⟨runSum2Transducer_transduce_zero x, xor_runSum2Transducer_transduce_succ x⟩
  · rintro ⟨h0, hstep⟩; funext n
    induction n with
    | zero => rw [h0, runSum2Transducer_transduce_zero]
    | succ n ih =>
      rw [runSum2Transducer_transduce_succ, ← ih, ← hstep n]
      cases y n <;> cases y (n + 1) <;> rfl

end RunningSumTransducer

/-! ### Generalized paperfolding, alternating paperfolding, and Rudin–Shapiro -/

section PaperfoldingToRudinShapiro

/-- Coding from `Bool` (`0, 1`) to `±1` (`1, -1`) for paperfolding unfolding instructions. -/
def unfoldSign (b : Bool) : ℤ := if b then -1 else 1

/-- Generalized paperfolding sequence (`0`-indexed, position `n + 1 = 2 ^ e * (2 * j + 1)`)
generated by unfolding instruction sequence `u : ℕ → Bool` (`false = 1`, `true = -1`). -/
def genPaperfolding (u : ℕ → Bool) (n : ℕ) : Bool :=
  let p := Nat.maxPowDvdDiv 2 (n + 1)
  xor (u p.1) (decide ((p.2 / 2) % 2 = 1))

/-- Unfolded definition of `genPaperfolding`. -/
theorem genPaperfolding_def (u : ℕ → Bool) (n : ℕ) :
    genPaperfolding u n =
      let p := Nat.maxPowDvdDiv 2 (n + 1)
      xor (u p.1) (decide ((p.2 / 2) % 2 = 1)) := rfl

/-- Evaluation of `genPaperfolding u` at `2 ^ e * (2 * j + 1) - 1`. -/
@[simp, grind =]
theorem genPaperfolding_two_pow_mul_two_mul_add_one (u : ℕ → Bool) (e j : ℕ) :
    genPaperfolding u (2 ^ e * (2 * j + 1) - 1) = xor (u e) (decide (j % 2 = 1)) := by
  have hpos : 0 < 2 ^ e * (2 * j + 1) := Nat.mul_pos (pow_pos two_pos e) (by omega)
  have hp := Nat.maxPowDvdDiv_of_pow_mul_eq (p := 2) hpos.ne' rfl (by omega)
  rw [genPaperfolding_def, Nat.sub_add_cancel hpos, hp]
  dsimp only; rw [show (2 * j + 1) / 2 = j by omega]

private lemma exists_eq_two_pow_mul_two_mul_add_one {m : ℕ} (hm : 0 < m) :
    ∃ e j : ℕ, m = 2 ^ e * (2 * j + 1) := by
  have hmul : (Nat.maxPowDvdDiv 2 m).2 * 2 ^ (Nat.maxPowDvdDiv 2 m).1 = m :=
    Nat.divMaxPow_mul_pow_padicValNat 2 m
  have hnodvd : ¬ 2 ∣ (Nat.maxPowDvdDiv 2 m).2 := Nat.not_dvd_divMaxPow one_lt_two hm.ne'
  refine ⟨(Nat.maxPowDvdDiv 2 m).1, (Nat.maxPowDvdDiv 2 m).2 / 2, ?_⟩
  rw [mul_comm, show 2 * ((Nat.maxPowDvdDiv 2 m).2 / 2) + 1 = (Nat.maxPowDvdDiv 2 m).2 by omega]
  exact hmul.symm

/-- Constant-`false` (`+1`) unfolding instructions produce `TauCeti.paperfolding`. -/
theorem genPaperfolding_const_false : genPaperfolding (fun _ ↦ false) = TauCeti.paperfolding := by
  funext n
  obtain ⟨e, j, h⟩ := exists_eq_two_pow_mul_two_mul_add_one (Nat.succ_pos n)
  have hn : n = 2 ^ e * (2 * j + 1) - 1 := by omega
  have hn' : n = 2 ^ e * (2 * j) + (2 ^ e - 1) := by
    have hpow : 1 ≤ 2 ^ e := Nat.one_le_two_pow; rw [Nat.mul_add_one] at hn; omega
  rw [hn, genPaperfolding_two_pow_mul_two_mul_add_one, Bool.false_xor]
  conv_rhs => rw [← hn, hn', paperfolding_two_pow_mul_add_pred, paperfolding_two_mul]

/-- Alternating unfolding instruction sequence `1, 1, -1, 1, -1, ...` encoded in `Bool`
(`false` at `0` and odd `e`, `true` at positive even `e`). -/
def altUnfoldInstr (e : ℕ) : Bool := if e = 0 then false else decide (e % 2 = 0)
/-- Value of `altUnfoldInstr` at `0`. -/
@[simp, grind =] theorem altUnfoldInstr_zero : altUnfoldInstr 0 = false := rfl
/-- Value of `altUnfoldInstr` at `e + 1`. -/
@[simp, grind =] theorem altUnfoldInstr_succ (e : ℕ) :
    altUnfoldInstr (e + 1) = decide ((e + 1) % 2 = 0) := rfl

/-- First seven unfolding instructions in `±1` form: `1, 1, -1, 1, -1, 1, -1`. -/
theorem altUnfoldInstr_prefix_7 :
    (List.range 7).map (fun e ↦ unfoldSign (altUnfoldInstr e)) = [1, 1, -1, 1, -1, 1, -1] := by
  decide

/-- Alternating paperfolding sequence (`0`-indexed) generated by `altUnfoldInstr`. -/
def altPaperfolding : ℕ → Bool := genPaperfolding altUnfoldInstr
/-- Pointwise evaluation of `altPaperfolding`. -/
@[simp, grind =] theorem altPaperfolding_apply (n : ℕ) :
    altPaperfolding n = genPaperfolding altUnfoldInstr n := rfl

/-- First seven terms of `altPaperfolding` in `{1, -1}` (`1, 1, -1, -1, 1, -1, -1`) and in
`{0, 1}` (`0, 0, 1, 1, 0, 1, 1`). -/
theorem altPaperfolding_prefix_7 :
    (List.range 7).map (fun n ↦ unfoldSign (altPaperfolding n)) =
        [1, 1, -1, -1, 1, -1, -1] ∧
      (List.range 7).map altPaperfolding = [false, false, true, true, false, true, true] := by
  have h := genPaperfolding_two_pow_mul_two_mul_add_one altUnfoldInstr
  rw [show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide]
  simp only [List.map_cons, List.map_nil, show altPaperfolding 0 = false by simpa using h 0 0,
    show altPaperfolding 1 = false by simpa using h 1 0,
    show altPaperfolding 2 = true by simpa using h 0 1,
    show altPaperfolding 3 = true by simpa using h 2 0,
    show altPaperfolding 4 = false by simpa using h 0 2,
    show altPaperfolding 5 = true by simpa using h 1 1,
    show altPaperfolding 6 = true by simpa using h 0 3]
  decide

/-- Alternating paperfolding word with `0` (`false`) prepended at index `0`. -/
def altPaperfoldingPrepended : ℕ → Bool := shiftRightPad 1 false altPaperfolding
/-- Unfolded definition of `altPaperfoldingPrepended`. -/
theorem altPaperfoldingPrepended_def :
    altPaperfoldingPrepended = shiftRightPad 1 false altPaperfolding := rfl
/-- Value of `altPaperfoldingPrepended` at `0` is `false`. -/
@[simp, grind =] theorem altPaperfoldingPrepended_zero : altPaperfoldingPrepended 0 = false := by
  rw [altPaperfoldingPrepended_def, shiftRightPad_of_lt (by decide)]
/-- Value of `altPaperfoldingPrepended` at `n + 1` is `altPaperfolding n`. -/
@[simp, grind =] theorem altPaperfoldingPrepended_succ (n : ℕ) :
    altPaperfoldingPrepended (n + 1) = altPaperfolding n :=
  shiftRightPad_add_right 1 false altPaperfolding n

/-- Evaluation of `altPaperfoldingPrepended` at `2 ^ e * (2 * j + 1)`. -/
theorem altPaperfoldingPrepended_two_pow_mul_two_mul_add_one (e j : ℕ) :
    altPaperfoldingPrepended (2 ^ e * (2 * j + 1)) =
      xor (altUnfoldInstr e) (decide (j % 2 = 1)) := by
  have hpos : 0 < 2 ^ e * (2 * j + 1) := Nat.mul_pos (pow_pos two_pos e) (by omega)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [hm, altPaperfoldingPrepended_succ, altPaperfolding_apply,
    show m = 2 ^ e * (2 * j + 1) - 1 by omega, genPaperfolding_two_pow_mul_two_mul_add_one]

private lemma rudinShapiro_two_pow_mul (e x : ℕ) :
    rudinShapiro (2 ^ e * x) = rudinShapiro x := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ', mul_assoc, rudinShapiro_two_mul, ih]

private lemma rudinShapiro_two_pow_succ_mul_two_add_pred (k j : ℕ) :
    rudinShapiro (2 ^ (k + 1) * (2 * j) + (2 ^ (k + 1) - 1)) =
      xor (decide ((k + 1) % 2 = 0)) (rudinShapiro j) := by
  induction k with
  | zero =>
    rw [show 2 ^ 1 * (2 * j) + (2 ^ 1 - 1) = 4 * j + 1 by ring, rudinShapiro_four_mul_add_one]
    simp
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have h0 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    let m : ℕ := 2 ^ (k + 1) * (2 * j) + (2 ^ (k + 1) - 1)
    have hm_eq : 2 ^ (k + 2) * (2 * j) + (2 ^ (k + 2) - 1) = 2 * m + 1 := by
      dsimp [m]; rw [pow_succ' 2 (k + 1), mul_assoc 2]
      generalize 2 ^ (k + 1) = a at h1 ⊢; generalize a * (2 * j) = t; omega
    have hm_mod : m % 2 = 1 := by
      dsimp [m]; rw [pow_succ' 2 k, mul_assoc 2]
      generalize 2 ^ k = a at h0 ⊢; generalize a * (2 * j) = t; omega
    rw [hm_eq, rudinShapiro_two_mul_add_one, ih]; simp only [hm_mod, ↓reduceIte]
    rcases Nat.mod_two_eq_zero_or_one (k + 1) with h | h <;>
      cases rudinShapiro j <;> simp [Nat.add_mod, h]

private lemma xor_rudinShapiro_two_pow_mul_two_mul_add_one (e j : ℕ) :
    xor (rudinShapiro (2 ^ e * (2 * j + 1))) (rudinShapiro (2 ^ e * (2 * j + 1) - 1)) =
      xor (altUnfoldInstr e) (decide (j % 2 = 1)) := by
  have hleft :
      rudinShapiro (2 ^ e * (2 * j + 1)) = xor (decide (j % 2 = 1)) (rudinShapiro j) := by
    rw [rudinShapiro_two_pow_mul, rudinShapiro_two_mul_add_one]
    by_cases hj : j % 2 = 1 <;> simp [hj]
  rw [hleft]; cases e with
  | zero =>
    simp only [pow_zero, one_mul, Nat.add_sub_cancel, rudinShapiro_two_mul, altUnfoldInstr_zero]
    cases decide (j % 2 = 1) <;> cases rudinShapiro j <;> rfl
  | succ k =>
    have hpow : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have hpred : 2 ^ (k + 1) * (2 * j + 1) - 1 = 2 ^ (k + 1) * (2 * j) + (2 ^ (k + 1) - 1) := by
      generalize 2 ^ (k + 1) = a at hpow ⊢; rw [Nat.mul_add_one]; omega
    rw [hpred, rudinShapiro_two_pow_succ_mul_two_add_pred, altUnfoldInstr_succ]
    cases decide (j % 2 = 1) <;> cases decide ((k + 1) % 2 = 0) <;> cases rudinShapiro j <;> rfl

/-- Transducing the prepended alternating paperfolding sequence with `runSum2Transducer` yields
`TauCeti.rudinShapiro`. -/
theorem runSum2Transducer_transduce_altPaperfoldingPrepended :
    runSum2Transducer.transduce altPaperfoldingPrepended = rudinShapiro := by
  symm; rw [eq_runSum2Transducer_transduce_iff]
  refine ⟨by simp, fun n ↦ ?_⟩
  obtain ⟨e, j, h⟩ := exists_eq_two_pow_mul_two_mul_add_one (Nat.succ_pos n)
  have h' : n + 1 = 2 ^ e * (2 * j + 1) := h
  rw [h', show n = 2 ^ e * (2 * j + 1) - 1 by omega, xor_rudinShapiro_two_pow_mul_two_mul_add_one,
    ← altPaperfoldingPrepended_two_pow_mul_two_mul_add_one]

/-- `altPaperfolding` is `2`-automatic. -/
theorem isAutomatic_altPaperfolding : IsAutomatic 2 altPaperfolding := by
  have heq : altPaperfolding = fun n ↦ xor (rudinShapiro (n + 1)) (rudinShapiro n) := by
    funext n
    have hstep := xor_runSum2Transducer_transduce_succ altPaperfoldingPrepended n
    rw [runSum2Transducer_transduce_altPaperfoldingPrepended,
      altPaperfoldingPrepended_succ] at hstep
    exact hstep.symm
  rw [heq]
  exact ((isAutomatic_rudinShapiro.comp_add_one).prodMk isAutomatic_rudinShapiro).map
    fun p ↦ xor p.1 p.2

/-- `altPaperfoldingPrepended` is `2`-automatic. -/
theorem isAutomatic_altPaperfoldingPrepended : IsAutomatic 2 altPaperfoldingPrepended :=
  isAutomatic_altPaperfolding.shiftRightPad 1 false

end PaperfoldingToRudinShapiro

/-! ### Thue–Morse running sum and iterated running sums -/

section ThueMorseRunningSumExample

private def tmEvalAux : ℕ → ℕ → Bool
  | _, 0 => false
  | 0, _ + 1 => false
  | f + 1, n + 1 =>
    if (n + 1) % 2 = 0 then tmEvalAux f ((n + 1) / 2) else !tmEvalAux f ((n + 1) / 2)

private lemma thueMorse_eq_tmEvalAux (f n : ℕ) (h : n < 2 ^ f) :
    thueMorse n = tmEvalAux f n := by
  induction f generalizing n with
  | zero => rw [show n = 0 by omega]; exact thueMorse_zero
  | succ f ih =>
    rcases n with _ | n
    · exact thueMorse_zero
    · rw [pow_succ'] at h
      rcases Nat.even_or_odd (n + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
      · simp only [tmEvalAux, show (n + 1) % 2 = 0 by omega, ↓reduceIte,
          show (n + 1) / 2 = k by omega]
        rw [show n + 1 = 2 * k by omega, thueMorse_two_mul, ih k (by omega)]
      · simp only [tmEvalAux, show (n + 1) % 2 ≠ 0 by omega, ↓reduceIte,
          show (n + 1) / 2 = k by omega]
        rw [hk, thueMorse_two_mul_add_one, ih k (by omega)]

/-- First 16 terms of `TauCeti.thueMorse` match `0110100110010110`. -/
theorem thueMorse_prefix_16 :
    (List.range 16).map thueMorse =
      [false, true, true, false, true, false, false, true,
       true, false, false, true, false, true, true, false] := by
  rw [List.map_congr_left (g := tmEvalAux 5) fun i hi ↦
    thueMorse_eq_tmEvalAux 5 i (by simp only [List.mem_range] at hi; omega)]
  decide

/-- First running sum modulo `2` of the Thue–Morse sequence. -/
def thueMorseRunSum : ℕ → Bool := runSum2Transducer.transduce thueMorse
/-- Unfolded definition of `thueMorseRunSum`. -/
theorem thueMorseRunSum_def : thueMorseRunSum = runSum2Transducer.transduce thueMorse := rfl
/-- Pointwise evaluation of `thueMorseRunSum`. -/
@[simp, grind =] theorem thueMorseRunSum_apply (n : ℕ) :
    thueMorseRunSum n = runSum2Transducer.transduce thueMorse n := rfl

private def tmrsEval : ℕ → Bool
  | 0 => false
  | n + 1 => xor (tmrsEval n) (tmEvalAux 5 (n + 1))

private lemma thueMorseRunSum_eq_tmrsEval {n : ℕ} (hn : n < 32) :
    thueMorseRunSum n = tmrsEval n := by
  induction n with
  | zero => simp [thueMorse_zero]; rfl
  | succ n ih =>
    rw [thueMorseRunSum_apply, runSum2Transducer_transduce_succ, ← thueMorseRunSum_apply,
      ih (by omega), thueMorse_eq_tmEvalAux 5 (n + 1) hn, tmrsEval]

/-- First 16 terms of `thueMorseRunSum` match `0100111011100100` (with index `16` equal to `1`),
and index `15` equals `false` rather than `true`. -/
theorem thueMorseRunSum_prefixes :
    (List.range 16).map thueMorseRunSum =
        [false, true, false, false, true, true, true, false,
         true, true, true, false, false, true, false, false] ∧
      (List.range 17).map thueMorseRunSum =
        [false, true, false, false, true, true, true, false,
         true, true, true, false, false, true, false, false, true] ∧
      thueMorseRunSum 15 = false := by
  rw [List.map_congr_left (g := tmrsEval) fun i hi ↦
      thueMorseRunSum_eq_tmrsEval (by simp only [List.mem_range] at hi; omega),
    List.map_congr_left (g := tmrsEval) fun i hi ↦
      thueMorseRunSum_eq_tmrsEval (by simp only [List.mem_range] at hi; omega),
    thueMorseRunSum_eq_tmrsEval (by decide)]
  decide

/-- `m`-fold iterated running sum modulo `2` applied to a Boolean sequence `x`. -/
def iterRunSum2 (m : ℕ) (x : ℕ → Bool) : ℕ → Bool :=
  Nat.rec x (fun _ y ↦ runSum2Transducer.transduce y) m
/-- Unfolded definition of `iterRunSum2`. -/
theorem iterRunSum2_def (m : ℕ) (x : ℕ → Bool) :
    iterRunSum2 m x = Nat.rec x (fun _ y ↦ runSum2Transducer.transduce y) m := rfl
/-- Applying `iterRunSum2` zero times leaves `x` unchanged. -/
@[simp, grind =] theorem iterRunSum2_zero (x : ℕ → Bool) : iterRunSum2 0 x = x := rfl
/-- `iterRunSum2 (m + 1) x` applies `runSum2Transducer.transduce` to `iterRunSum2 m x`. -/
@[simp, grind =] theorem iterRunSum2_succ (m : ℕ) (x : ℕ → Bool) :
    iterRunSum2 (m + 1) x = runSum2Transducer.transduce (iterRunSum2 m x) := rfl
/-- Applying `iterRunSum2 1` to `TauCeti.thueMorse` gives `thueMorseRunSum`. -/
theorem iterRunSum2_one_thueMorse : iterRunSum2 1 thueMorse = thueMorseRunSum := rfl

/-- Iterated running sums compose additively in the iteration count. -/
theorem iterRunSum2_add (m k : ℕ) (x : ℕ → Bool) :
    iterRunSum2 (m + k) x = iterRunSum2 m (iterRunSum2 k x) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, iterRunSum2_succ, ih, iterRunSum2_succ]

/-- Iterated running sum equals `Function.iterate` of `runSum2Transducer.transduce`. -/
theorem iterRunSum2_eq_iterate (m : ℕ) (x : ℕ → Bool) :
    iterRunSum2 m x = (runSum2Transducer.transduce)^[m] x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterRunSum2_succ, ih, Function.iterate_succ_apply']

/-- At index `0`, every iterated running sum preserves `x 0`. -/
@[simp, grind =] theorem iterRunSum2_apply_zero (m : ℕ) (x : ℕ → Bool) :
    iterRunSum2 m x 0 = x 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterRunSum2_succ, runSum2Transducer_transduce_zero, ih]

/-- Pascal-type recurrence for `iterRunSum2`. -/
theorem iterRunSum2_succ_apply_succ (m : ℕ) (x : ℕ → Bool) (n : ℕ) :
    iterRunSum2 (m + 1) x (n + 1) = xor (iterRunSum2 (m + 1) x n) (iterRunSum2 m x (n + 1)) :=
  runSum2Transducer_transduce_succ (iterRunSum2 m x) n

end ThueMorseRunningSumExample

/-! ### Period-doubling sequence and shifted Thue–Morse -/

section PeriodDoublingExample

/-- Period-doubling sequence (`10111010...`), complementary to `TauCeti.periodDoubling`. -/
def shallitPeriodDoubling (n : ℕ) : Bool := !periodDoubling n
/-- Pointwise evaluation of `shallitPeriodDoubling`. -/
@[simp, grind =] theorem shallitPeriodDoubling_apply (n : ℕ) :
    shallitPeriodDoubling n = !periodDoubling n := rfl
/-- Value of `shallitPeriodDoubling` at `0` is `true` (`1`). -/
@[grind =] theorem shallitPeriodDoubling_zero : shallitPeriodDoubling 0 = true := by simp
/-- Value of `shallitPeriodDoubling` at `2 * n` is `true` (`1`). -/
@[grind =] theorem shallitPeriodDoubling_two_mul (n : ℕ) :
    shallitPeriodDoubling (2 * n) = true := by simp
/-- Value of `shallitPeriodDoubling` at `2 * n + 1` is `!shallitPeriodDoubling n`. -/
@[grind =] theorem shallitPeriodDoubling_two_mul_add_one (n : ℕ) :
    shallitPeriodDoubling (2 * n + 1) = !shallitPeriodDoubling n := by simp

/-- First eight terms of `shallitPeriodDoubling` match `10111010`. -/
theorem shallitPeriodDoubling_prefix_8 :
    (List.range 8).map shallitPeriodDoubling =
      [true, false, true, true, true, false, true, false] := by
  have h0 := shallitPeriodDoubling_zero
  have h1 : shallitPeriodDoubling 1 = false := by
    rw [show (1 : ℕ) = 2 * 0 + 1 by rfl, shallitPeriodDoubling_two_mul_add_one, h0]; rfl
  have h2 := shallitPeriodDoubling_two_mul 1
  have h3 : shallitPeriodDoubling 3 = true := by
    rw [show (3 : ℕ) = 2 * 1 + 1 by rfl, shallitPeriodDoubling_two_mul_add_one, h1]; rfl
  have h4 := shallitPeriodDoubling_two_mul 2
  have h5 : shallitPeriodDoubling 5 = false := by
    rw [show (5 : ℕ) = 2 * 2 + 1 by rfl, shallitPeriodDoubling_two_mul_add_one, h2]; rfl
  have h6 := shallitPeriodDoubling_two_mul 3
  have h7 : shallitPeriodDoubling 7 = false := by
    rw [show (7 : ℕ) = 2 * 3 + 1 by rfl, shallitPeriodDoubling_two_mul_add_one, h3]; rfl
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide]
  simp only [List.map_cons, List.map_nil, h0, h1, h2, h3, h4, h5, h6, h7]

/-- Two-uniform morphism generating `shallitPeriodDoubling` from `true` (`1`): `1 ↦ 10`,
`0 ↦ 11`. -/
def shallitPeriodDoublingMorphism : UniformMorphism 2 Bool where
  block b d := if (d : ℕ) = 0 then true else !b
/-- Block evaluation of `shallitPeriodDoublingMorphism` at `true` (`1 ↦ 10`). -/
@[simp, grind =] theorem shallitPeriodDoublingMorphism_wordBlock_true :
    shallitPeriodDoublingMorphism.wordBlock true = [true, false] := by
  rw [UniformMorphism.wordBlock_def]; decide
/-- Block evaluation of `shallitPeriodDoublingMorphism` at `false` (`0 ↦ 11`). -/
@[simp, grind =] theorem shallitPeriodDoublingMorphism_wordBlock_false :
    shallitPeriodDoublingMorphism.wordBlock false = [true, true] := by
  rw [UniformMorphism.wordBlock_def]; decide
/-- `shallitPeriodDoublingMorphism` is prolongable at `true`. -/
theorem isProlongable_shallitPeriodDoublingMorphism :
    shallitPeriodDoublingMorphism.IsProlongable true := by
  rw [UniformMorphism.isProlongable_iff]; rfl

/-- Fixed point of `shallitPeriodDoublingMorphism` starting at `true` equals
`shallitPeriodDoubling`. -/
@[simp, grind =] theorem fixedPoint_shallitPeriodDoublingMorphism :
    shallitPeriodDoublingMorphism.fixedPoint true = shallitPeriodDoubling := by
  symm
  refine (isProlongable_shallitPeriodDoublingMorphism.eq_fixedPoint_iff (by decide : 2 ≤ 2)).mpr
    ⟨shallitPeriodDoubling_zero, fun n ↦ Fin.forall_fin_two.mpr
      ⟨by simp [shallitPeriodDoublingMorphism], by simp [shallitPeriodDoublingMorphism]⟩⟩

/-- `shallitPeriodDoubling` is `2`-automatic. -/
theorem isAutomatic_shallitPeriodDoubling : IsAutomatic 2 shallitPeriodDoubling :=
  isAutomatic_periodDoubling.map Bool.not

/-- Adjacent `xor` difference of `TauCeti.thueMorse` equals `shallitPeriodDoubling`. -/
theorem xor_thueMorse_succ_eq_shallitPeriodDoubling (m : ℕ) :
    xor (thueMorse (m + 1)) (thueMorse m) = shallitPeriodDoubling m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul, thueMorse_two_mul_add_one, thueMorse_two_mul, shallitPeriodDoubling_two_mul]
      cases thueMorse k <;> rfl
    · have hklt : k < 2 * k + 1 := by omega
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, thueMorse_two_mul,
        thueMorse_two_mul_add_one, shallitPeriodDoubling_two_mul_add_one, ← ih k hklt]
      cases thueMorse (k + 1) <;> cases thueMorse k <;> rfl

/-- Transducing `shallitPeriodDoubling` with `runSum2Transducer` gives the left-shifted
Thue–Morse sequence `n ↦ TauCeti.thueMorse (n + 1)` (`11010011...`). -/
theorem runSum2Transducer_transduce_shallitPeriodDoubling :
    runSum2Transducer.transduce shallitPeriodDoubling = fun n ↦ thueMorse (n + 1) := by
  symm; rw [eq_runSum2Transducer_transduce_iff]
  refine ⟨by simp [thueMorse_one], fun n ↦ xor_thueMorse_succ_eq_shallitPeriodDoubling (n + 1)⟩

/-- First eight terms of `runSum2Transducer.transduce shallitPeriodDoubling` match `11010011`. -/
theorem runSum2Transducer_transduce_shallitPeriodDoubling_prefix_8 :
    (List.range 8).map (runSum2Transducer.transduce shallitPeriodDoubling) =
      [true, true, false, true, false, false, true, true] := by
  rw [runSum2Transducer_transduce_shallitPeriodDoubling,
    List.map_congr_left (g := fun i ↦ tmEvalAux 5 (i + 1)) fun i hi ↦
      thueMorse_eq_tmEvalAux 5 (i + 1) (by simp only [List.mem_range] at hi; omega)]
  decide

end PeriodDoublingExample

end Papers.arxiv_2303_15203
