module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuomas Laakkonen, Konstantinos
   Meichanetzidis, John van de Wetering, "Picturing Counting Reductions with the ZH-Calculus",
   arXiv:2304.02524, https://arxiv.org/abs/2304.02524, DOI: https://doi.org/10.4204/EPTCS.384.6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02524.MonotoneSAT

import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.ModEq

/-!
# Appendix B.1 (Part 1): Fibonacci Identities, `fibFast`, and `toCubicDeclaredCNF` Structure

Formalizes Lemmas 9–12 (`qpl_paper.tex:605–647`), polynomial-time Fibonacci evaluation
(`computableInPolyTime_fib_unary`), and the polynomial-time compiler `toCubicDeclaredCNF` together
with its syntactic preservation properties (`WellFormed`, `IsThreeDegCNF`, `IsKSAT`,
`IsPositiveCNF`, `IsMonotoneCNF`, `IsBipartiteCNF`).
-/

public section

namespace Papers.arxiv_2304_02524

open Cslib.Complexity Cslib.Logic.PL PaperLib PaperLib.Complexity PaperLib.SimpleGraph
  Turing.MultiTapeTM
open scoped BigOperators

/-! ### 1. Fibonacci Identities (Lemmas 9–12) and Polynomial-Time Evaluation -/

/-- **Lemma 9 (, `qpl_paper.tex:608`)**: consecutive Fibonacci numbers `F_k` and
`F_{k - 1}` (`k > 1`) are coprime. -/
theorem lemma9_fib_coprime (k : ℕ) (hk : 1 < k) :
    Nat.Coprime (Nat.fib k) (Nat.fib (k - 1)) :=
  fib_coprime_prev k hk

/-- **Lemma 10 (, `qpl_paper.tex:613`)**: for every `M ≥ 1`, there exists `k ≥ 1`
such that `M ∣ F_k`. -/
theorem lemma10_exists_fib_dvd (M : ℕ) (hM : 1 ≤ M) :
    ∃ k ≥ 1, M ∣ Nat.fib k := by
  obtain ⟨k, hk0, _, hdvd⟩ := exists_fib_dvd M hM
  exact ⟨k, hk0, hdvd⟩

/-- **Lemma 11 (, `qpl_paper.tex:620`)**: rounded Binet formula
`F_k = ⌊φ^k / √5 + 1 / 2⌋₊` for `k ≥ 2`. -/
theorem lemma11_fib_closed_form (k : ℕ) (_hk : 2 ≤ k) :
    Nat.fib k = ⌊Real.goldenRatio ^ k / Real.sqrt 5 + 1 / 2⌋₊ := by
  have hgr : 0 ≤ Real.goldenRatio := by
    rw [Real.goldenRatio]; linarith [Real.sqrt_nonneg 5]
  have h0 : 0 ≤ Real.goldenRatio ^ k / Real.sqrt 5 + 1 / 2 :=
    add_nonneg (div_nonneg (pow_nonneg hgr k) (Real.sqrt_nonneg 5)) (by norm_num)
  have hreal : (Nat.fib k : ℝ) = ((⌊Real.goldenRatio ^ k / Real.sqrt 5 + 1 / 2⌋₊ : ℤ) : ℝ) := by
    rw [Int.natCast_floor_eq_floor h0, fib_eq_floor_goldenRatio k]
  exact_mod_cast hreal

/-- **Lemma 12 (, `qpl_paper.tex:634`)**: modular evaluation of a
positive `2-SAT` chain of length `k ≥ 1` modulo any `M ∣ F_k`, with `gcd(F_{k - 1}, M) = 1`. -/
theorem lemma12_posChain_mod (k M : ℕ) (hk : 1 ≤ k) (hM : M ∣ Nat.fib k) (a b : Bool) :
    posChainCount k a b ≡ (if a = b then Nat.fib (k - 1) else 0) [MOD M] ∧
      Nat.Coprime (Nat.fib (k - 1)) M :=
  posChainCount_mod_eq k M hk hM a b

/-- Addition identity `F_{a + b + 1} = F_a F_b + F_{a + 1} F_{b + 1}`. -/
theorem fib_shift_add (a : ℕ) : ∀ b : ℕ,
    Nat.fib (a + b + 1) = Nat.fib a * Nat.fib b + Nat.fib (a + 1) * Nat.fib (b + 1)
  | 0 => by simp
  | 1 => by rw [Nat.fib_add_two]; simp
  | b + 2 => by
    have ih0 := fib_shift_add a b
    have ih1 := fib_shift_add a (b + 1)
    have hstep : Nat.fib (a + (b + 2) + 1) =
        Nat.fib (a + b + 1) + Nat.fib (a + (b + 1) + 1) := by
      rw [show a + (b + 2) + 1 = (a + b + 1) + 2 by omega, Nat.fib_add_two]
      congr 2
    have hb2 : Nat.fib (b + 2) = Nat.fib b + Nat.fib (b + 1) := Nat.fib_add_two
    have hb3 : Nat.fib (b + 2 + 1) = Nat.fib (b + 1) + Nat.fib (b + 2) := Nat.fib_add_two
    rw [hstep, ih0, ih1, hb3, hb2]
    ring

/-- Every Fibonacci number `F_k` divides `F_{2 k}`. -/
theorem fib_dvd_two_mul (k : ℕ) : Nat.fib k ∣ Nat.fib (2 * k) := by
  rcases k with _ | m
  · simp
  · rw [show 2 * (m + 1) = m + (m + 1) + 1 by omega, fib_shift_add]
    exact ⟨Nat.fib m + Nat.fib (m + 2), by ring⟩

/-- Even-index Cassini identity in `ℕ`: `F_{2 m - 1}^2 = F_{2 m} F_{2 m - 2} + 1` for `m ≥ 1`. -/
theorem fib_two_mul_pred_sq : ∀ m : ℕ, 1 ≤ m →
    Nat.fib (2 * m - 1) ^ 2 = Nat.fib (2 * m) * Nat.fib (2 * m - 2) + 1
  | 0, hm => by omega
  | 1, _ => by decide
  | r + 2, _ => by
    have ih := fib_two_mul_pred_sq (r + 1) (by omega)
    change Nat.fib (2 * r + 1) ^ 2 = Nat.fib (2 * r + 2) * Nat.fib (2 * r) + 1 at ih
    change Nat.fib (2 * r + 3) ^ 2 = Nat.fib (2 * r + 4) * Nat.fib (2 * r + 2) + 1
    have h1 : Nat.fib (2 * r + 2) = Nat.fib (2 * r) + Nat.fib (2 * r + 1) := Nat.fib_add_two
    have h2 : Nat.fib (2 * r + 3) = Nat.fib (2 * r + 1) + Nat.fib (2 * r + 2) := Nat.fib_add_two
    have h3 : Nat.fib (2 * r + 4) = Nat.fib (2 * r + 2) + Nat.fib (2 * r + 3) := Nat.fib_add_two
    rw [h1] at ih
    rw [h3, h2, h1]
    set x := Nat.fib (2 * r)
    set y := Nat.fib (2 * r + 1)
    calc (y + (x + y)) ^ 2
        = x ^ 2 + 4 * x * y + 3 * y ^ 2 + y ^ 2 := by ring
      _ = x ^ 2 + 4 * x * y + 3 * y ^ 2 + ((x + y) * x + 1) := by rw [ih]
      _ = ((x + y) + (y + (x + y))) * (x + y) + 1 := by ring

/-- When `M ∣ F_{2 m}` (`m ≥ 1`), `F_{2 m - 1}^2 ≡ 1 [MOD M]`. -/
theorem fib_two_mul_pred_sq_modEq_one {m M : ℕ} (hm : 1 ≤ m) (hdvd : M ∣ Nat.fib (2 * m)) :
    Nat.fib (2 * m - 1) ^ 2 ≡ 1 [MOD M] := by
  obtain ⟨q, hq⟩ := hdvd
  rw [fib_two_mul_pred_sq m hm, hq]
  change (M * q * Nat.fib (2 * m - 2) + 1) % M = 1 % M
  rw [mul_assoc, Nat.mul_add_mod_self_left]

/-- Exponential growth bound `2 ^ n < F_{2 (n + 3)}` for all `n : ℕ`. -/
theorem two_pow_lt_fib_even (n : ℕ) : 2 ^ n < Nat.fib (2 * (n + 3)) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h1 : Nat.fib (2 * (n + 3) + 2) =
        Nat.fib (2 * (n + 3)) + Nat.fib (2 * (n + 3) + 1) := Nat.fib_add_two
    have h2 : Nat.fib (2 * (n + 3) + 1) =
        Nat.fib (2 * (n + 3) - 1) + Nat.fib (2 * (n + 3)) := by
      have : 2 * (n + 3) + 1 = (2 * (n + 3) - 1) + 2 := by omega
      rw [this, Nat.fib_add_two, show 2 * (n + 3) - 1 + 1 = 2 * (n + 3) by omega]
    rw [show 2 * (n + 1 + 3) = 2 * (n + 3) + 2 by omega, h1, h2, Nat.pow_succ]
    omega

private lemma fib_lt_two_pow : ∀ n : ℕ, Nat.fib n < 2 ^ n
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    have ih0 := fib_lt_two_pow n
    have ih1 := fib_lt_two_pow (n + 1)
    rw [Nat.fib_add_two]
    have hp : 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by ring
    have hle : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ n)
    omega

private def fibPolyEval (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => B * fibPolyEval B m + Nat.fib (m + 1)

private lemma fibPolyEval_spec {B : ℕ} (hB : 2 ≤ B) : ∀ k : ℕ,
    B ^ (k + 1) = (B * B - B - 1) * fibPolyEval B k + (Nat.fib (k + 1) * B + Nat.fib k)
  | 0 => by simp [fibPolyEval]
  | k + 1 => by
    have hBB : B * B = (B * B - B - 1) + B + 1 := by
      have : B + 1 < B * B := by nlinarith
      omega
    calc B ^ (k + 2)
        = B ^ (k + 1) * B := by ring
      _ = ((B * B - B - 1) * fibPolyEval B k + (Nat.fib (k + 1) * B + Nat.fib k)) * B := by
          rw [fibPolyEval_spec hB k]
      _ = (B * B - B - 1) * (B * fibPolyEval B k) + Nat.fib (k + 1) * (B * B) +
            Nat.fib k * B := by ring
      _ = (B * B - B - 1) * (B * fibPolyEval B k) +
            Nat.fib (k + 1) * ((B * B - B - 1) + B + 1) + Nat.fib k * B := by
          rw [← hBB]
      _ = (B * B - B - 1) * (B * fibPolyEval B k + Nat.fib (k + 1)) +
            ((Nat.fib k + Nat.fib (k + 1)) * B + Nat.fib (k + 1)) := by ring
      _ = (B * B - B - 1) * fibPolyEval B (k + 1) +
            (Nat.fib (k + 2) * B + Nat.fib (k + 1)) := by
          rw [← Nat.fib_add_two]; rfl

/-- Kronecker generating-function evaluation of `Nat.fib k` using binary shifts, multiplication,
subtraction, and Euclidean remainder. -/
def fibFast (k : ℕ) : ℕ :=
  if decide (k < 1) then 0
  else
    let B := 2 ^ (k + 2)
    ((2 ^ ((k + 2) * (k + 1))) % (B * B - B - 1)) % B

theorem fibFast_eq_fib (k : ℕ) : fibFast k = Nat.fib k := by
  dsimp only [fibFast]
  rcases eq_or_ne k 0 with rfl | hk0
  · rfl
  · have hk1 : ¬ (k < 1) := by omega
    rw [ite_eq_right (by simp [hk1])]
    set B := 2 ^ (k + 2)
    have hpow : 2 ^ ((k + 2) * (k + 1)) = B ^ (k + 1) := by
      dsimp only [B]; rw [← Nat.pow_mul]
    have hk_pow : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have hB_eq : B = 4 * 2 ^ k := by dsimp only [B]; ring
    have hB2 : 2 ≤ B := by omega
    have hfk : Nat.fib k < B := (fib_lt_two_pow k).trans_le (by omega)
    have hfk1 : Nat.fib (k + 1) < 2 * 2 ^ k := by
      simpa [Nat.pow_succ, mul_comm] using fib_lt_two_pow (k + 1)
    have hrem_lt : Nat.fib (k + 1) * B + Nat.fib k < B * B - B - 1 := by
      have hle1 : Nat.fib (k + 1) * B ≤ (2 * 2 ^ k - 1) * B :=
        Nat.mul_le_mul_right B (by omega)
      have h1B : 1 * B ≤ 2 * 2 ^ k * B := Nat.mul_le_mul_right B (by omega)
      have hsub : (2 * 2 ^ k - 1) * B + B = 2 * 2 ^ k * B := by
        rw [Nat.sub_mul]; omega
      have hgt : 2 * 2 ^ k * B + B ≤ B * B := by nlinarith [hB_eq, hk_pow]
      have hgt2 : 2 * 2 ^ k * B + 2 * B ≤ B * B := by nlinarith [hB_eq, hk_pow]
      omega
    rw [hpow, fibPolyEval_spec hB2 k, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hrem_lt,
      Nat.mul_comm (Nat.fib (k + 1)) B, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hfk]

/-- `Nat.fib` is computable in polynomial time from a unary index `k` to binary `encNat`. -/
theorem computableInPolyTime_fib_unary :
    ComputableInPolyTime Nat.fib encUnary encNat := by
  suffices h : ComputableInPolyTime fibFast encUnary encNat by
    exact h.of_enc_eq fun k ↦ by rw [fibFast_eq_fib]
  have hcond : ComputableInPolyTime (fun k : ℕ ↦ decide (k < 1)) encUnary encBool :=
    ComputableInPolyTime.binary_lt' ComputableInPolyTime.unary_to_binary
      (ComputableInPolyTime.const 1)
  have hB : ComputableInPolyTime (fun k : ℕ ↦ 2 ^ (k + 2)) encUnary encNat :=
    ComputableInPolyTime.binary_two_pow.comp (by fun_prop)
  have hexp : ComputableInPolyTime (fun k : ℕ ↦ (k + 2) * (k + 1)) encUnary encUnary :=
    computableInPolyTime_unary_mul (by fun_prop) (by fun_prop)
  have hnum : ComputableInPolyTime (fun k : ℕ ↦ 2 ^ ((k + 2) * (k + 1))) encUnary encNat :=
    ComputableInPolyTime.binary_two_pow.comp hexp
  have hBB := ComputableInPolyTime.binary_mul' hB hB
  have hsub1 := ComputableInPolyTime.binary_sub' hBB hB
  have hden := ComputableInPolyTime.binary_sub' hsub1 (ComputableInPolyTime.const 1)
  have hmod1 := ComputableInPolyTime.binary_mod' hnum hden
  have hmod2 := ComputableInPolyTime.binary_mod' hmod1 hB
  exact hcond.ite (ComputableInPolyTime.const 0) hmod2

/-! ### 2. Degree-Reduction Compiler `toCubicDeclaredCNF` (Lemma 13a) -/

/-- Prefix literal count `(Cs.take j).flatten.length` before clause `j`. -/
@[expose]
def litPrefixLen (Cs : CNF ℕ) (j : ℕ) : ℕ :=
  ((List.range j).flatMap fun j' ↦ Cs.getD j' []).length

lemma litPrefixLen_zero (Cs : CNF ℕ) : litPrefixLen Cs 0 = 0 := by
  simp [litPrefixLen]

lemma litPrefixLen_succ (Cs : CNF ℕ) (j : ℕ) :
    litPrefixLen Cs (j + 1) = litPrefixLen Cs j + (Cs.getD j []).length := by
  simp [litPrefixLen, List.range_succ]

/-- Flattened literal list `((List.range Cs.length).flatMap fun j ↦ Cs.getD j [])`. -/
@[expose]
def flatLits (Cs : CNF ℕ) : List (Literal ℕ) :=
  (List.range Cs.length).flatMap fun j ↦ Cs.getD j []

lemma flatLits_length (Cs : CNF ℕ) :
    (flatLits Cs).length = litPrefixLen Cs Cs.length := rfl

private lemma flatLits_eq_prefix_append (Cs : CNF ℕ) {j : ℕ} (hj : j < Cs.length) :
    flatLits Cs = ((List.range j).flatMap fun j' ↦ Cs.getD j' []) ++ Cs[j] ++
      (((List.range (Cs.length - (j + 1))).map (j + 1 + ·)).flatMap fun j' ↦ Cs.getD j' []) := by
  dsimp only [flatLits]
  have hsplit : List.range Cs.length =
      List.range j ++ [j] ++ (List.range (Cs.length - (j + 1))).map (j + 1 + ·) := by
    have h1 : List.range (j + 1) = List.range j ++ [j] := List.range_succ
    have h2 : List.range Cs.length =
        List.range (j + 1) ++ (List.range (Cs.length - (j + 1))).map (j + 1 + ·) := by
      simpa [Nat.add_sub_of_le (Nat.succ_le_of_lt hj)] using
        (@List.range_add (j + 1) (Cs.length - (j + 1)))
    rw [h2, h1, List.append_assoc]
  rw [hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
    List.getD_eq_getElem _ _ hj]

theorem litPrefixLen_lt_add (Cs : CNF ℕ) {j i : ℕ} (hj : j < Cs.length)
    (hi : i < Cs[j].length) :
    litPrefixLen Cs j + i < (flatLits Cs).length := by
  rw [flatLits_eq_prefix_append Cs hj, List.length_append, List.length_append]
  dsimp only [litPrefixLen]; omega

theorem getElem_flatLits_add (Cs : CNF ℕ) {j i : ℕ} (hj : j < Cs.length)
    (hi : i < Cs[j].length) :
    have he : litPrefixLen Cs j + i < (flatLits Cs).length := litPrefixLen_lt_add Cs hj hi
    (flatLits Cs)[litPrefixLen Cs j + i] = Cs[j][i] := by
  intro he
  have heq := flatLits_eq_prefix_append Cs hj
  have h1 : litPrefixLen Cs j + i <
      (((List.range j).flatMap fun j' ↦ Cs.getD j' []) ++ Cs[j]).length := by
    rw [List.length_append]; dsimp only [litPrefixLen]; omega
  have h2 : ((List.range j).flatMap fun j' ↦ Cs.getD j' []).length ≤ litPrefixLen Cs j + i := by
    dsimp only [litPrefixLen]; omega
  have hget := congrArg (fun l : List (Literal ℕ) ↦ l[litPrefixLen Cs j + i]?) heq
  rw [List.getElem?_eq_getElem he, List.getElem?_append_left h1,
    List.getElem?_append_right h2] at hget
  dsimp only [litPrefixLen] at hget
  rw [Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi] at hget
  exact Option.some.inj hget

/-- Previous occurrence indices `< e` sharing the same variable as `e`. -/
@[expose]
def prevSameOccs (lits : List (Literal ℕ)) (e : ℕ) : List ℕ :=
  (List.range e).filter fun e' ↦ decide ((lits.getD e' (0, false)).1 = (lits.getD e (0, false)).1)

/-- Left endpoint of chain `e`: either `n + e_prev` for the immediately preceding occurrence
`e_prev < e` of the same variable, or the original variable `(lits.getD e (0, false)).1 < n` if `e`
is the first occurrence of its variable. -/
@[expose]
def prevAnchor (n : ℕ) (lits : List (Literal ℕ)) (e : ℕ) : ℕ :=
  (((prevSameOccs lits e).map (n + ·)).reverse).headD (lits.getD e (0, false)).1

theorem prevAnchor_eq_headD (n : ℕ) (lits : List (Literal ℕ)) (e : ℕ) :
    prevAnchor n lits e =
      (((prevSameOccs lits e).map (n + ·)).reverse).headD (lits.getD e (0, false)).1 := rfl

/-- Step `t < 2 * k` of the positive double-chain for occurrence `e`. -/
@[expose]
def cubicChainClause (n L k : ℕ) (lits : List (Literal ℕ)) (e t : ℕ) : Clause ℕ :=
  let base := n + L + e * (2 * k - 1)
  let uL := if decide (t = 0) then prevAnchor n lits e else base + (t - 1)
  let uR := if decide (t + 1 = 2 * k) then n + e else base + t
  [(uL, true), (uR, true)]

theorem cubicChainClause_eq_pair (n L k : ℕ) (lits : List (Literal ℕ)) (e t : ℕ) :
    cubicChainClause n L k lits e t =
      let base := n + L + e * (2 * k - 1)
      [(if decide (t = 0) then prevAnchor n lits e else base + (t - 1), true),
       (if decide (t + 1 = 2 * k) then n + e else base + t, true)] := rfl

/-- Degree-reduction compiler (`Lemma 13a`, `toCubicDeclaredCNF k φ`). -/
@[expose]
def toCubicDeclaredCNF (k : ℕ) (φ : DeclaredCNF) : DeclaredCNF :=
  if !φ.wellFormed || decide (k = 0) then ⟨0, [[]]⟩
  else
    let n := φ.numVars
    let Cs := normCNF n φ.formula
    let lits := flatLits Cs
    let L := lits.length
    let mainClauses : CNF ℕ :=
      (List.range Cs.length).map fun j ↦
        (List.range (Cs.getD j []).length).map fun i ↦
          (n + litPrefixLen Cs j + i, ((Cs.getD j []).getD i (0, false)).2)
    let chainClauses : CNF ℕ :=
      (List.range L).flatMap fun e ↦
        (List.range (2 * k)).map fun t ↦ cubicChainClause n L k lits e t
    ⟨n + L + L * (2 * k - 1), mainClauses ++ chainClauses⟩

theorem toCubicDeclaredCNF_of_wellFormed {k : ℕ} (hk : k ≠ 0) {φ : DeclaredCNF}
    (hwf : φ.wellFormed = true) :
    toCubicDeclaredCNF k φ =
      let n := φ.numVars
      let Cs := normCNF n φ.formula
      let lits := flatLits Cs
      let L := lits.length
      ⟨n + L + L * (2 * k - 1),
       ((List.range Cs.length).map fun j ↦
         (List.range (Cs.getD j []).length).map fun i ↦
           (n + litPrefixLen Cs j + i, ((Cs.getD j []).getD i (0, false)).2)) ++
       ((List.range L).flatMap fun e ↦
         (List.range (2 * k)).map fun t ↦ cubicChainClause n L k lits e t)⟩ := by
  simp [toCubicDeclaredCNF, hwf, hk]

theorem toCubicDeclaredCNF_of_not_wellFormed (k : ℕ) {φ : DeclaredCNF}
    (hwff : φ.wellFormed = false) :
    toCubicDeclaredCNF k φ = ⟨0, [[]]⟩ := by
  simp [toCubicDeclaredCNF, hwff]

/-- Polynomial-time computability of `(k, φ) ↦ toCubicDeclaredCNF k φ` for unary `k`. -/
theorem computableInPolyTime_toCubicDeclaredCNF_pair :
    ComputableInPolyTime (fun p : ℕ × DeclaredCNF ↦ toCubicDeclaredCNF p.1 p.2)
      (encPair encUnary encUnaryDeclaredCNF) encUnaryDeclaredCNF := by
  let kOf (p : ℕ × DeclaredCNF) : ℕ := p.1
  let nOf (p : ℕ × DeclaredCNF) : ℕ := p.2.numVars
  let CsOf (p : ℕ × DeclaredCNF) : CNF ℕ := normCNF p.2.numVars p.2.formula
  let mOf (p : ℕ × DeclaredCNF) : ℕ := (CsOf p).length
  let litsOf (p : ℕ × DeclaredCNF) : List (Literal ℕ) := flatLits (CsOf p)
  let LOf (p : ℕ × DeclaredCNF) : ℕ := (litsOf p).length
  have hk := ComputableInPolyTime.fst encUnary encUnaryDeclaredCNF
  have hphi := ComputableInPolyTime.snd encUnary encUnaryDeclaredCNF
  have hn : ComputableInPolyTime nOf (encPair encUnary encUnaryDeclaredCNF) encUnary :=
    computableInPolyTime_declaredNumVars.comp hphi
  have hCs : ComputableInPolyTime CsOf (encPair encUnary encUnaryDeclaredCNF) encCNF :=
    computableInPolyTime_normCNF.comp hphi
  have hm : ComputableInPolyTime mOf (encPair encUnary encUnaryDeclaredCNF) encUnary :=
    CNF.computableInPolyTime_length hCs
  have hlits : ComputableInPolyTime litsOf (encPair encUnary encUnaryDeclaredCNF)
      (encClause encNat) := by
    have hrngM : ComputableInPolyTime (fun p ↦ List.range (mOf p))
        (encPair encUnary encUnaryDeclaredCNF) (encList encUnary) :=
      ComputableInPolyTime.range.comp hm
    refine ComputableInPolyTime.flatMapWithInput hrngM ?_
    exact ComputableInPolyTime.listGetDWithInput
      (hCs.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _) []
  have hL : ComputableInPolyTime LOf (encPair encUnary encUnaryDeclaredCNF) encUnary :=
    (ComputableInPolyTime.length_list (encPair encNat encBool)).comp hlits
  have h2k_sub : ComputableInPolyTime (fun p : ℕ × DeclaredCNF ↦ 2 * kOf p - 1)
      (encPair encUnary encUnaryDeclaredCNF) encUnary := by
    have h2k := ComputableInPolyTime.unary_add' hk hk
    have h1 := ComputableInPolyTime.unary_sub' h2k (ComputableInPolyTime.const 1)
    exact h1.of_enc_eq fun p ↦ by dsimp only [kOf]; congr 1; omega
  have hLmul := computableInPolyTime_unary_mul hL h2k_sub
  have hN' : ComputableInPolyTime
      (fun p : ℕ × DeclaredCNF ↦ nOf p + LOf p + LOf p * (2 * kOf p - 1))
      (encPair encUnary encUnaryDeclaredCNF) encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hn hL) hLmul
  have hpref : ComputableInPolyTime (fun q : (ℕ × DeclaredCNF) × ℕ ↦ litPrefixLen (CsOf q.1) q.2)
      (encPair (encPair encUnary encUnaryDeclaredCNF) encUnary) encUnary := by
    have hrngJ : ComputableInPolyTime (fun q : (ℕ × DeclaredCNF) × ℕ ↦ List.range q.2)
        (encPair (encPair encUnary encUnaryDeclaredCNF) encUnary) (encList encUnary) :=
      ComputableInPolyTime.range.comp (ComputableInPolyTime.snd _ _)
    have hfl : ComputableInPolyTime
        (fun q : (ℕ × DeclaredCNF) × ℕ ↦ (List.range q.2).flatMap fun j' ↦ (CsOf q.1).getD j' [])
        (encPair (encPair encUnary encUnaryDeclaredCNF) encUnary) (encClause encNat) := by
      refine ComputableInPolyTime.flatMapWithInput hrngJ ?_
      have hs1 := ComputableInPolyTime.fst
        (encPair (encPair encUnary encUnaryDeclaredCNF) encUnary) encUnary
      have hq1 := ComputableInPolyTime.fst (encPair encUnary encUnaryDeclaredCNF) encUnary
      exact ComputableInPolyTime.listGetDWithInput
        (hCs.comp (hq1.comp hs1))
        (ComputableInPolyTime.snd _ _) []
    exact (ComputableInPolyTime.length_list (encPair encNat encBool)).comp hfl
  have hmain : ComputableInPolyTime
      (fun p : ℕ × DeclaredCNF ↦
        (List.range (mOf p)).map fun j ↦
          (List.range ((CsOf p).getD j []).length).map fun i ↦
            (nOf p + litPrefixLen (CsOf p) j + i, (((CsOf p).getD j []).getD i (0, false)).2))
      (encPair encUnary encUnaryDeclaredCNF) encCNF := by
    have hrngM := ComputableInPolyTime.range.comp hm
    refine ComputableInPolyTime.mapWithInput hrngM ?_
    have hq1 := ComputableInPolyTime.fst (encPair encUnary encUnaryDeclaredCNF) encUnary
    have hj := ComputableInPolyTime.snd (encPair encUnary encUnaryDeclaredCNF) encUnary
    have hc_get := ComputableInPolyTime.listGetDWithInput (hCs.comp hq1) hj []
    have hclen := (ComputableInPolyTime.length_list (encPair encNat encBool)).comp hc_get
    have hrngI := ComputableInPolyTime.range.comp hclen
    refine ComputableInPolyTime.mapWithInput hrngI ?_
    have hs1 := ComputableInPolyTime.fst
      (encPair (encPair encUnary encUnaryDeclaredCNF) encUnary) encUnary
    have hi := ComputableInPolyTime.snd
      (encPair (encPair encUnary encUnaryDeclaredCNF) encUnary) encUnary
    have hidxU : ComputableInPolyTime
        (fun s : ((ℕ × DeclaredCNF) × ℕ) × ℕ ↦ nOf s.1.1 + litPrefixLen (CsOf s.1.1) s.1.2 + s.2)
        (encPair (encPair (encPair encUnary encUnaryDeclaredCNF) encUnary) encUnary) encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' ((hn.comp hq1).comp hs1) (hpref.comp hs1)) hi
    have hidxB := ComputableInPolyTime.unary_to_binary.comp hidxU
    have hlit_get := ComputableInPolyTime.listGetDWithInput (hc_get.comp hs1) hi (0, false)
    have hpol := (ComputableInPolyTime.snd encNat encBool).comp hlit_get
    exact hidxB.prod hpol
  have hprev : ComputableInPolyTime
      (fun q : (ℕ × DeclaredCNF) × ℕ ↦ prevAnchor (nOf q.1) (litsOf q.1) q.2)
      (encPair (encPair encUnary encUnaryDeclaredCNF) encUnary) encNat := by
    have hq1 := ComputableInPolyTime.fst (encPair encUnary encUnaryDeclaredCNF) encUnary
    have he := ComputableInPolyTime.snd (encPair encUnary encUnaryDeclaredCNF) encUnary
    have hrngE := ComputableInPolyTime.range.comp he
    have hlits_q := hlits.comp hq1
    have hcur := ComputableInPolyTime.listGetDWithInput hlits_q he (0, false)
    have hcur_v := (ComputableInPolyTime.fst encNat encBool).comp hcur
    have hfilt : ComputableInPolyTime
        (fun q : (ℕ × DeclaredCNF) × ℕ ↦ prevSameOccs (litsOf q.1) q.2)
        (encPair (encPair encUnary encUnaryDeclaredCNF) encUnary) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput
        (test := fun (q : (ℕ × DeclaredCNF) × ℕ) (e' : ℕ) ↦
          decide (((litsOf q.1).getD e' (0, false)).1 = ((litsOf q.1).getD q.2 (0, false)).1))
        hrngE ?_
      have hs1 := ComputableInPolyTime.fst
        (encPair (encPair encUnary encUnaryDeclaredCNF) encUnary) encUnary
      have he' := ComputableInPolyTime.snd
        (encPair (encPair encUnary encUnaryDeclaredCNF) encUnary) encUnary
      have he'_v := (ComputableInPolyTime.fst encNat encBool).comp
        (ComputableInPolyTime.listGetDWithInput (hlits_q.comp hs1) he' (0, false))
      exact (ComputableInPolyTime.decide_eq' he'_v (hcur_v.comp hs1)).of_enc_eq fun _ ↦ rfl
    have hmapN : ComputableInPolyTime
        (fun q : (ℕ × DeclaredCNF) × ℕ ↦ (prevSameOccs (litsOf q.1) q.2).map (nOf q.1 + ·))
        (encPair (encPair encUnary encUnaryDeclaredCNF) encUnary) (encList encNat) := by
      refine ComputableInPolyTime.mapWithInput hfilt ?_
      have hs1 := ComputableInPolyTime.fst
        (encPair (encPair encUnary encUnaryDeclaredCNF) encUnary) encUnary
      have he' := ComputableInPolyTime.snd
        (encPair (encPair encUnary encUnaryDeclaredCNF) encUnary) encUnary
      exact ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' ((hn.comp hq1).comp hs1) he')
    have hrev : ComputableInPolyTime
        (fun q : (ℕ × DeclaredCNF) × ℕ ↦
          ((prevSameOccs (litsOf q.1) q.2).map (nOf q.1 + ·)).reverse)
        (encPair (encPair encUnary encUnaryDeclaredCNF) encUnary) (encList encNat) :=
      (by fun_prop : ComputableInPolyTime (List.reverse : List ℕ → List ℕ)
        (encList encNat) (encList encNat)).comp hmapN
    have hhd : ComputableInPolyTime
        (fun r : List ℕ × ℕ ↦ r.1.headD r.2)
        (encPair (encList encNat) encNat) encNat := by
      have hlen0 : ComputableInPolyTime (fun r : List ℕ × ℕ ↦ r.1.isEmpty)
          (encPair (encList encNat) encNat) encBool :=
        (ComputableInPolyTime.binary_lt'
          (ComputableInPolyTime.unary_to_binary.comp
            ((ComputableInPolyTime.length_list encNat).comp
              (ComputableInPolyTime.fst (encList encNat) encNat)))
          (ComputableInPolyTime.const 1)).of_enc_eq fun r ↦ by
            rcases r with ⟨_ | ⟨_, _⟩, _⟩ <;> rfl
      have h0 := (ComputableInPolyTime.headD (encA := encNat) 0).comp
        (ComputableInPolyTime.fst (encList encNat) encNat)
      exact (hlen0.ite (ComputableInPolyTime.snd (encList encNat) encNat) h0).of_enc_eq fun r ↦ by
        rcases r with ⟨_ | ⟨a, tl⟩, d⟩ <;> rfl
    exact hhd.comp (hrev.prod hcur_v)
  have htwoClause : ComputableInPolyTime
      (fun q : (ℕ × ℕ) ↦ ([(q.1, true), (q.2, true)] : Clause ℕ))
      (encPair encNat encNat) (encClause encNat) := by fun_prop
  have hchain : ComputableInPolyTime
      (fun p : ℕ × DeclaredCNF ↦
        (List.range (LOf p)).flatMap fun e ↦
          (List.range (2 * kOf p)).map fun t ↦
            cubicChainClause (nOf p) (LOf p) (kOf p) (litsOf p) e t)
      (encPair encUnary encUnaryDeclaredCNF) encCNF := by
    have hrngL := ComputableInPolyTime.range.comp hL
    refine ComputableInPolyTime.flatMapWithInput hrngL ?_
    have hq1 := ComputableInPolyTime.fst (encPair encUnary encUnaryDeclaredCNF) encUnary
    have he := ComputableInPolyTime.snd (encPair encUnary encUnaryDeclaredCNF) encUnary
    have h2k_q : ComputableInPolyTime (fun q : (ℕ × DeclaredCNF) × ℕ ↦ 2 * kOf q.1)
        (encPair (encPair encUnary encUnaryDeclaredCNF) encUnary) encUnary :=
      (ComputableInPolyTime.unary_add' (hk.comp hq1) (hk.comp hq1)).of_enc_eq
        fun ⟨⟨k', _⟩, _⟩ ↦ by dsimp only [kOf, Function.comp_apply]; congr 1; omega
    have hrngT := ComputableInPolyTime.range.comp h2k_q
    refine ComputableInPolyTime.mapWithInput hrngT ?_
    have hs1 := ComputableInPolyTime.fst
      (encPair (encPair encUnary encUnaryDeclaredCNF) encUnary) encUnary
    have ht := ComputableInPolyTime.snd
      (encPair (encPair encUnary encUnaryDeclaredCNF) encUnary) encUnary
    have hbaseU : ComputableInPolyTime
        (fun s : ((ℕ × DeclaredCNF) × ℕ) × ℕ ↦
          nOf s.1.1 + LOf s.1.1 + s.1.2 * (2 * kOf s.1.1 - 1))
        (encPair (encPair (encPair encUnary encUnaryDeclaredCNF) encUnary) encUnary) encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' ((hn.comp hq1).comp hs1) ((hL.comp hq1).comp hs1))
        (computableInPolyTime_unary_mul (he.comp hs1) ((h2k_sub.comp hq1).comp hs1))
    have huL : ComputableInPolyTime
        (fun s : ((ℕ × DeclaredCNF) × ℕ) × ℕ ↦
          if decide (s.2 = 0) then prevAnchor (nOf s.1.1) (litsOf s.1.1) s.1.2
          else nOf s.1.1 + LOf s.1.1 + s.1.2 * (2 * kOf s.1.1 - 1) + (s.2 - 1))
        (encPair (encPair (encPair encUnary encUnaryDeclaredCNF) encUnary) encUnary) encNat := by
      have ht0 : ComputableInPolyTime
          (fun s : ((ℕ × DeclaredCNF) × ℕ) × ℕ ↦ decide (s.2 = 0))
          (encPair (encPair (encPair encUnary encUnaryDeclaredCNF) encUnary) encUnary) encBool :=
        (ComputableInPolyTime.binary_lt'
          (ComputableInPolyTime.unary_to_binary.comp ht)
          (ComputableInPolyTime.const 1)).of_enc_eq fun ⟨_, t'⟩ ↦ by
            rcases t' with _ | _ <;> rfl
      have helseU := ComputableInPolyTime.unary_add' hbaseU
        (ComputableInPolyTime.unary_sub' ht (ComputableInPolyTime.const 1))
      exact ht0.ite (hprev.comp hs1) (ComputableInPolyTime.unary_to_binary.comp helseU)
    have huR : ComputableInPolyTime
        (fun s : ((ℕ × DeclaredCNF) × ℕ) × ℕ ↦
          if decide (s.2 + 1 = 2 * kOf s.1.1) then nOf s.1.1 + s.1.2
          else nOf s.1.1 + LOf s.1.1 + s.1.2 * (2 * kOf s.1.1 - 1) + s.2)
        (encPair (encPair (encPair encUnary encUnaryDeclaredCNF) encUnary) encUnary) encNat := by
      have ht1B := ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' ht (ComputableInPolyTime.const 1))
      have h2kB := ComputableInPolyTime.unary_to_binary.comp (h2k_q.comp hs1)
      have htLast := ComputableInPolyTime.decide_eq' ht1B h2kB
      have hneU := ComputableInPolyTime.unary_add' ((hn.comp hq1).comp hs1) (he.comp hs1)
      have helseU := ComputableInPolyTime.unary_add' hbaseU ht
      exact htLast.ite (ComputableInPolyTime.unary_to_binary.comp hneU)
        (ComputableInPolyTime.unary_to_binary.comp helseU)
    exact (htwoClause.comp (huL.prod huR)).of_enc_eq fun _ ↦ rfl
  have hguard : ComputableInPolyTime
      (fun p : ℕ × DeclaredCNF ↦ !p.2.wellFormed || decide (p.1 = 0))
      (encPair encUnary encUnaryDeclaredCNF) encBool := by
    have hwf := computableInPolyTime_declaredWellFormed.comp hphi
    have hk0 : ComputableInPolyTime (fun p : ℕ × DeclaredCNF ↦ decide (p.1 = 0))
        (encPair encUnary encUnaryDeclaredCNF) encBool :=
      (ComputableInPolyTime.binary_lt'
        (ComputableInPolyTime.unary_to_binary.comp hk)
        (ComputableInPolyTime.const 1)).of_enc_eq fun ⟨k', _⟩ ↦ by
          rcases k' with _ | _ <;> rfl
    exact (ComputableInPolyTime.of_finite (encOut := encBool)
      (fun q : Bool × Bool ↦ !q.1 || q.2)).comp (hwf.prod hk0)
  have hbody : ComputableInPolyTime
      (fun p : ℕ × DeclaredCNF ↦
        DeclaredCNF.mk (nOf p + LOf p + LOf p * (2 * kOf p - 1))
          (((List.range (mOf p)).map fun j ↦
              (List.range ((CsOf p).getD j []).length).map fun i ↦
                (nOf p + litPrefixLen (CsOf p) j +
                  i, (((CsOf p).getD j []).getD i (0, false)).2)) ++
            ((List.range (LOf p)).flatMap fun e ↦
              (List.range (2 * kOf p)).map fun t ↦
                cubicChainClause (nOf p) (LOf p) (kOf p) (litsOf p) e t)))
      (encPair encUnary encUnaryDeclaredCNF) encUnaryDeclaredCNF :=
    computableInPolyTime_declaredCNFMk hN'
      ((ComputableInPolyTime.listAppend (encClause encNat)).comp (hmain.prod hchain))
  exact (hguard.ite (ComputableInPolyTime.const (DeclaredCNF.mk 0 [[]])) hbody).of_enc_eq
    fun ⟨k, φ⟩ ↦ by dsimp only [toCubicDeclaredCNF, kOf, nOf, CsOf, mOf, litsOf, LOf]

theorem computableInPolyTime_toCubicDeclaredCNF (k : ℕ) :
    ComputableInPolyTime (toCubicDeclaredCNF k) encUnaryDeclaredCNF encUnaryDeclaredCNF :=
  (computableInPolyTime_toCubicDeclaredCNF_pair.comp
    ((ComputableInPolyTime.const (encOut := encUnary) k).prod
      (ComputableInPolyTime.id' (encIn := encUnaryDeclaredCNF)))).of_enc_eq fun _ ↦ rfl

/-! ### 3. Structural Preservation (`WellFormed`, `IsThreeDegCNF`, `IsKSAT`, `MON`, `BI`) -/

theorem prevAnchor_cases (n : ℕ) (lits : List (Literal ℕ)) (e : ℕ) :
    (prevSameOccs lits e = [] ∧ prevAnchor n lits e = (lits.getD e (0, false)).1) ∨
      ∃ e_prev, (prevSameOccs lits e).getLast? = some e_prev ∧ e_prev < e ∧
        (lits.getD e_prev (0, false)).1 = (lits.getD e (0, false)).1 ∧
        prevAnchor n lits e = n + e_prev := by
  dsimp only [prevAnchor]
  rcases hps : prevSameOccs lits e with _ | ⟨hd, tl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · right
    have hne : (hd :: tl) ≠ [] := List.cons_ne_nil hd tl
    let ep := (hd :: tl).getLast hne
    have hlast : (hd :: tl).getLast? = some ep := List.getLast?_eq_some_getLast hne
    have hmem : ep ∈ prevSameOccs lits e := hps ▸ List.getLast_mem hne
    have hf := List.mem_filter.mp hmem
    refine ⟨ep, hlast, List.mem_range.mp hf.1, of_decide_eq_true hf.2, ?_⟩
    have hrev_eq : ((hd :: tl).map (n + ·)).reverse =
        (n + ep) :: ((hd :: tl).dropLast.map (n + ·)).reverse := by
      conv_lhs => rw [← List.dropLast_append_getLast hne]
      simp [ep]
    rw [hrev_eq]
    rfl

private lemma prevSameOccs_getLast_inj (lits : List (Literal ℕ)) {e₁ e₂ ep : ℕ}
    (h1 : (prevSameOccs lits e₁).getLast? = some ep)
    (h2 : (prevSameOccs lits e₂).getLast? = some ep) : e₁ = e₂ := by
  by_contra hne
  have step : ∀ {a b : ℕ}, a < b →
      (prevSameOccs lits a).getLast? = some ep →
      (prevSameOccs lits b).getLast? = some ep → False := by
    intro a b hab ha hb
    have hmem_a : ep ∈ prevSameOccs lits a := List.mem_of_getLast? ha
    have hfa := List.mem_filter.mp hmem_a
    have hep_lt_a : ep < a := List.mem_range.mp hfa.1
    have hvar_a : (lits.getD ep (0, false)).1 = (lits.getD a (0, false)).1 :=
      of_decide_eq_true hfa.2
    have hmem_b : ep ∈ prevSameOccs lits b := List.mem_of_getLast? hb
    have hfb := List.mem_filter.mp hmem_b
    have hvar_b : (lits.getD ep (0, false)).1 = (lits.getD b (0, false)).1 :=
      of_decide_eq_true hfb.2
    have ha_in_b : a ∈ prevSameOccs lits b :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hab, decide_eq_true (hvar_a.symm.trans hvar_b)⟩
    have hne_b : prevSameOccs lits b ≠ [] := List.ne_nil_of_mem ha_in_b
    have hgl_eq : (prevSameOccs lits b).getLast hne_b = ep :=
      Option.some.inj ((List.getLast?_eq_some_getLast hne_b).symm.trans hb)
    have hpw : (prevSameOccs lits b).Pairwise (· < ·) :=
      List.Pairwise.filter _ List.pairwise_lt_range
    rw [← List.dropLast_append_getLast hne_b, hgl_eq] at ha_in_b hpw
    rcases List.mem_append.mp ha_in_b with hdrop | hsingleton
    · have hlt := (List.pairwise_append.mp hpw).2.2 a hdrop ep (List.mem_singleton_self ep)
      omega
    · rw [List.mem_singleton] at hsingleton
      omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact step hlt h1 h2
  · exact step hgt h2 h1

private lemma firstOcc_inj (lits : List (Literal ℕ)) {e₁ e₂ : ℕ}
    (h1 : prevSameOccs lits e₁ = []) (h2 : prevSameOccs lits e₂ = [])
    (hv : (lits.getD e₁ (0, false)).1 = (lits.getD e₂ (0, false)).1) : e₁ = e₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : e₁ ∈ prevSameOccs lits e₂ :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hlt, decide_eq_true hv⟩
    rw [h2] at hmem; exact List.not_mem_nil hmem
  · have hmem : e₂ ∈ prevSameOccs lits e₁ :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hgt, decide_eq_true hv.symm⟩
    rw [h1] at hmem; exact List.not_mem_nil hmem

theorem flatLits_vars_lt {n : ℕ} {f : CNF ℕ} :
    ∀ l ∈ flatLits (normCNF n f), l.1 < n := by
  intro l hl
  dsimp only [flatLits] at hl
  obtain ⟨j, hjR, hlj⟩ := List.mem_flatMap.mp hl
  have hj : j < (normCNF n f).length := List.mem_range.mp hjR
  rw [List.getD_eq_getElem _ _ hj] at hlj
  exact Finset.mem_range.mp (vars_normCNF_subset n f
    (List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨_, List.getElem_mem hj, l.2, hlj⟩)))

theorem toCubicDeclaredCNF_wellFormed (k : ℕ) (φ : DeclaredCNF) :
    (toCubicDeclaredCNF k φ).WellFormed := by
  dsimp only [toCubicDeclaredCNF]
  by_cases hg : (!φ.wellFormed || decide (k = 0)) = true
  · rw [ite_eq_left hg]
    intro v hv; simp [CNF.vars] at hv
  · rw [ite_eq_right hg]
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or,
      Bool.not_eq_false] at hg
    obtain ⟨_, hk0⟩ := hg
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    set n := φ.numVars
    set Cs := normCNF n φ.formula
    set lits := flatLits Cs
    set L := lits.length
    intro v hv
    obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hv
    rcases List.mem_append.mp hc with hmain | hchain
    · obtain ⟨j, hjR, rfl⟩ := List.mem_map.mp hmain
      obtain ⟨i, hiR, heq⟩ := List.mem_map.mp hb
      have hj : j < Cs.length := List.mem_range.mp hjR
      have hi : i < Cs[j].length := by
        have hi0 := List.mem_range.mp hiR
        rwa [List.getD_eq_getElem _ _ hj] at hi0
      have hlt := litPrefixLen_lt_add Cs hj hi
      rcases Prod.mk.inj heq with ⟨rfl, _⟩
      dsimp only [L, lits]; omega
    · obtain ⟨e, heR, hc'⟩ := List.mem_flatMap.mp hchain
      obtain ⟨t, htR, rfl⟩ := List.mem_map.mp hc'
      have he : e < L := List.mem_range.mp heR
      have ht : t < 2 * k := List.mem_range.mp htR
      have hprev_lt : prevAnchor n lits e < n + L := by
        rcases prevAnchor_cases n lits e with ⟨_, hpa⟩ | ⟨ep, _, hep_lt, _, hpa⟩
        · rw [hpa, List.getD_eq_getElem _ _ he]
          have := flatLits_vars_lt lits[e] (List.getElem_mem he)
          omega
        · rw [hpa]; omega
      have he_mul : e * (2 * k - 1) + (2 * k - 1) ≤ L * (2 * k - 1) := by
        calc e * (2 * k - 1) + (2 * k - 1) = (e + 1) * (2 * k - 1) := by ring
          _ ≤ L * (2 * k - 1) := Nat.mul_le_mul_right _ he
      dsimp only [cubicChainClause] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
      rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · by_cases ht0 : t = 0
        · simp only [ht0, decide_true, ↓reduceIte]; omega
        · simp only [ht0, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
      · by_cases htl : t + 1 = 2 * k
        · simp only [htl, decide_true, ↓reduceIte]; omega
        · simp only [htl, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

private lemma nodup_count_le_one {α : Type*} [BEq α] [LawfulBEq α] {l : List α}
    (hnd : l.Nodup) (x : α) : l.count x ≤ 1 := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, htl⟩
    rw [List.count_cons]
    by_cases hax : a = x
    · subst hax; simp [List.count_eq_zero.mpr ha]
    · have := ih htl; simp [beq_eq_false_iff_ne.mpr hax]; omega

private lemma cnf_vars_append (f₁ f₂ : CNF ℕ) :
    CNF.vars (f₁ ++ f₂) = CNF.vars f₁ ++ CNF.vars f₂ := by
  simp [CNF.vars]

private lemma mainClauses_vars_eq (n : ℕ) (Cs : CNF ℕ) :
    CNF.vars ((List.range Cs.length).map fun j ↦
      (List.range (Cs.getD j []).length).map fun i ↦
        (n + litPrefixLen Cs j + i, (((Cs.getD j []).getD i (0, false)).2))) =
    (List.range (flatLits Cs).length).map (n + ·) := by
  have hgen : ∀ m ≤ Cs.length,
      CNF.vars ((List.range m).map fun j ↦
        (List.range (Cs.getD j []).length).map fun i ↦
          (n + litPrefixLen Cs j + i, (((Cs.getD j []).getD i (0, false)).2))) =
      (List.range (litPrefixLen Cs m)).map (n + ·) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [CNF.vars, litPrefixLen]
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.map_append, List.map_singleton, cnf_vars_append,
        ih (Nat.le_of_succ_le hm), litPrefixLen_succ, List.range_add, List.map_append]
      congr 1
      simp only [CNF.vars, List.flatten_cons, List.flatten_nil, List.append_nil, List.map_map]
      refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
      simp only [List.length_map, List.length_range] at h1
      simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
      omega
  simpa [flatLits, litPrefixLen] using hgen Cs.length le_rfl

/-- Every output of `toCubicDeclaredCNF k φ` satisfies `IsThreeDegCNF` (every variable occurs at
most `3` times across the entire formula, hence appears in at most `3` clauses). -/
theorem toCubicDeclaredCNF_isThreeDeg (k : ℕ) (φ : DeclaredCNF) :
    IsThreeDegCNF (toCubicDeclaredCNF k φ) := by
  refine isThreeDegCNF_of_vars_count_le_three (toCubicDeclaredCNF_wellFormed k φ) ?_
  dsimp only [toCubicDeclaredCNF]
  by_cases hg : (!φ.wellFormed || decide (k = 0)) = true
  · rw [ite_eq_left hg]
    intro v _; simp [CNF.vars]
  · rw [ite_eq_right hg]
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or,
      Bool.not_eq_false] at hg
    obtain ⟨_, hk0⟩ := hg
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    set n := φ.numVars
    set Cs := normCNF n φ.formula
    set lits := flatLits Cs
    set L := lits.length
    intro w _
    rw [cnf_vars_append, List.count_append, mainClauses_vars_eq]
    have hmain_cnt : ((List.range (flatLits Cs).length).map (n + ·)).count w ≤ 1 :=
      nodup_count_le_one (List.nodup_range.map fun _ _ h ↦ by omega) w
    let leftVars : List ℕ :=
      (List.range L).flatMap fun e ↦
        (List.range (2 * k)).map fun t ↦
          if decide (t = 0) then prevAnchor n lits e else n + L + e * (2 * k - 1) + (t - 1)
    let rightVars : List ℕ :=
      (List.range L).flatMap fun e ↦
        (List.range (2 * k)).map fun t ↦
          if decide (t + 1 = 2 * k) then n + e else n + L + e * (2 * k - 1) + t
    have hchain_eq :
        (CNF.vars ((List.range L).flatMap fun e ↦
          (List.range (2 * k)).map fun t ↦ cubicChainClause n L k lits e t)).count w =
        leftVars.count w + rightVars.count w := by
      have hpair : ∀ l : List (ℕ × ℕ),
          (CNF.vars (l.map fun p ↦ ([(p.1, true), (p.2, true)] : Clause ℕ))).count w =
            (l.map Prod.fst).count w + (l.map Prod.snd).count w := by
        intro l
        induction l with
        | nil => simp [CNF.vars]
        | cons p tl ih =>
          change (p.1 :: p.2 :: CNF.vars (tl.map fun q ↦ [(q.1, true), (q.2, true)])).count w =
            (p.1 :: tl.map Prod.fst).count w + (p.2 :: tl.map Prod.snd).count w
          simp only [List.count_cons, ih]
          omega
      let pairs : List (ℕ × ℕ) :=
        (List.range L).flatMap fun e ↦
          (List.range (2 * k)).map fun t ↦
            (if decide (t = 0) then prevAnchor n lits e else n + L + e * (2 * k - 1) + (t - 1),
             if decide (t + 1 = 2 * k) then n + e else n + L + e * (2 * k - 1) + t)
      have hmap_p : ((List.range L).flatMap fun e ↦
          (List.range (2 * k)).map fun t ↦ cubicChainClause n L k lits e t) =
          pairs.map (fun p ↦ [(p.1, true), (p.2, true)]) := by
        dsimp only [pairs, cubicChainClause]
        rw [List.map_flatMap]
        refine List.flatMap_congr fun e _ ↦ ?_
        rw [List.map_map]; rfl
      have hfst : pairs.map Prod.fst = leftVars := by
        simp [pairs, leftVars, List.map_flatMap, List.map_map, Function.comp_def]
      have hsnd : pairs.map Prod.snd = rightVars := by
        simp [pairs, rightVars, List.map_flatMap, List.map_map, Function.comp_def]
      rw [hmap_p, hpair, hfst, hsnd]
    have hleft_nd : leftVars.Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun e heR ↦ ?_, ?_⟩
      · have he : e < L := List.mem_range.mp heR
        have hpa_lt : prevAnchor n lits e < n + L := by
          rcases prevAnchor_cases n lits e with ⟨_, hpa⟩ | ⟨ep, _, hep, _, hpa⟩
          · rw [hpa, List.getD_eq_getElem _ _ he]
            have := flatLits_vars_lt lits[e] (List.getElem_mem he); omega
          · rw [hpa]; omega
        rw [List.nodup_iff_injective_getElem]
        intro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ heq
        simp only [List.length_map, List.length_range] at ht₁ ht₂
        simp only [List.getElem_map, List.getElem_range] at heq
        by_cases h10 : t₁ = 0 <;> by_cases h20 : t₂ = 0 <;>
          simp only [h10, h20, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at heq
        · exact Fin.ext (by dsimp only; omega)
        · omega
        · omega
        · exact Fin.ext (by dsimp only; omega)
      · refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
        intro e₁ e₂ he₁R he₂R hlt x hx₁ hx₂
        have he₁ : e₁ < L := List.mem_range.mp he₁R
        have he₂ : e₂ < L := List.mem_range.mp he₂R
        obtain ⟨t₁, ht₁R, hx₁_eq⟩ := List.mem_map.mp hx₁
        obtain ⟨t₂, ht₂R, hx₂_eq⟩ := List.mem_map.mp hx₂
        have ht₁ : t₁ < 2 * k := List.mem_range.mp ht₁R
        have ht₂ : t₂ < 2 * k := List.mem_range.mp ht₂R
        have hpa₁_lt : prevAnchor n lits e₁ < n + L := by
          rcases prevAnchor_cases n lits e₁ with ⟨_, hpa⟩ | ⟨ep, _, hep, _, hpa⟩
          · rw [hpa, List.getD_eq_getElem _ _ he₁]
            have := flatLits_vars_lt lits[e₁] (List.getElem_mem he₁); omega
          · rw [hpa]; omega
        have hpa₂_lt : prevAnchor n lits e₂ < n + L := by
          rcases prevAnchor_cases n lits e₂ with ⟨_, hpa⟩ | ⟨ep, _, hep, _, hpa⟩
          · rw [hpa, List.getD_eq_getElem _ _ he₂]
            have := flatLits_vars_lt lits[e₂] (List.getElem_mem he₂); omega
          · rw [hpa]; omega
        by_cases h10 : t₁ = 0 <;> by_cases h20 : t₂ = 0 <;>
          simp only [h10, h20, decide_true, decide_false, Bool.false_eq_true,
            ↓reduceIte] at hx₁_eq hx₂_eq
        · have hpa_eq : prevAnchor n lits e₁ = prevAnchor n lits e₂ := hx₁_eq.trans hx₂_eq.symm
          rcases prevAnchor_cases n lits e₁ with ⟨hps₁, hpa₁⟩ | ⟨ep₁, hgl₁, _, _, hpa₁⟩ <;>
            rcases prevAnchor_cases n lits e₂ with ⟨hps₂, hpa₂⟩ | ⟨ep₂, hgl₂, _, _, hpa₂⟩
          · rw [hpa₁, hpa₂] at hpa_eq
            exact absurd (firstOcc_inj lits hps₁ hps₂ hpa_eq) (by omega)
          · rw [hpa₁, hpa₂, List.getD_eq_getElem _ _ he₁] at hpa_eq
            have := flatLits_vars_lt lits[e₁] (List.getElem_mem he₁); omega
          · rw [hpa₁, hpa₂, List.getD_eq_getElem _ _ he₂] at hpa_eq
            have := flatLits_vars_lt lits[e₂] (List.getElem_mem he₂); omega
          · rw [hpa₁, hpa₂] at hpa_eq
            have hep_eq : ep₁ = ep₂ := by omega
            subst hep_eq
            exact absurd (prevSameOccs_getLast_inj lits hgl₁ hgl₂) (by omega)
        · omega
        · omega
        · have hle_sep : e₁ * (2 * k - 1) + (t₁ - 1) < e₂ * (2 * k - 1) := by
            calc e₁ * (2 * k - 1) + (t₁ - 1) < e₁ * (2 * k - 1) + (2 * k - 1) := by omega
              _ = (e₁ + 1) * (2 * k - 1) := by ring
              _ ≤ e₂ * (2 * k - 1) := Nat.mul_le_mul_right _ hlt
          omega
    have hright_nd : rightVars.Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun e heR ↦ ?_, ?_⟩
      · have he : e < L := List.mem_range.mp heR
        rw [List.nodup_iff_injective_getElem]
        intro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ heq
        simp only [List.length_map, List.length_range] at ht₁ ht₂
        simp only [List.getElem_map, List.getElem_range] at heq
        by_cases h1L : t₁ + 1 = 2 * k <;> by_cases h2L : t₂ + 1 = 2 * k <;>
          simp only [h1L, h2L, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at heq
        · exact Fin.ext (by dsimp only; omega)
        · omega
        · omega
        · exact Fin.ext (by dsimp only; omega)
      · refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
        intro e₁ e₂ he₁R he₂R hlt x hx₁ hx₂
        have he₁ : e₁ < L := List.mem_range.mp he₁R
        have he₂ : e₂ < L := List.mem_range.mp he₂R
        obtain ⟨t₁, ht₁R, hx₁_eq⟩ := List.mem_map.mp hx₁
        obtain ⟨t₂, ht₂R, hx₂_eq⟩ := List.mem_map.mp hx₂
        have ht₁ : t₁ < 2 * k := List.mem_range.mp ht₁R
        have ht₂ : t₂ < 2 * k := List.mem_range.mp ht₂R
        by_cases h1L : t₁ + 1 = 2 * k <;> by_cases h2L : t₂ + 1 = 2 * k <;>
          simp only [h1L, h2L, decide_true, decide_false, Bool.false_eq_true,
            ↓reduceIte] at hx₁_eq hx₂_eq
        · omega
        · omega
        · omega
        · have hle_sep : e₁ * (2 * k - 1) + t₁ < e₂ * (2 * k - 1) := by
            calc e₁ * (2 * k - 1) + t₁ < e₁ * (2 * k - 1) + (2 * k - 1) := by omega
              _ = (e₁ + 1) * (2 * k - 1) := by ring
              _ ≤ e₂ * (2 * k - 1) := Nat.mul_le_mul_right _ hlt
          omega
    have hL_cnt := nodup_count_le_one hleft_nd w
    have hR_cnt := nodup_count_le_one hright_nd w
    rw [hchain_eq]
    omega

theorem toCubicDeclaredCNF_isKSAT {w : ℕ} (hw : 2 ≤ w) (k : ℕ) {φ : DeclaredCNF}
    (hφ : IsKSAT w φ) :
    IsKSAT w (toCubicDeclaredCNF k φ) := by
  refine ⟨toCubicDeclaredCNF_wellFormed k φ, fun c hc ↦ ?_⟩
  dsimp only [toCubicDeclaredCNF] at hc
  by_cases hg : (!φ.wellFormed || decide (k = 0)) = true
  · rw [ite_eq_left hg] at hc
    simp only [List.mem_singleton] at hc
    subst hc; simp
  · rw [ite_eq_right hg] at hc
    rcases List.mem_append.mp hc with hmain | hchain
    · obtain ⟨j, hjR, rfl⟩ := List.mem_map.mp hmain
      have hj : j < (normCNF φ.numVars φ.formula).length := List.mem_range.mp hjR
      rw [List.length_map, List.length_range, List.getD_eq_getElem _ _ hj]
      have hclean := cleanDeclaredCNF_isKSAT hφ
      have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr hφ.1
      have hmem_cl : (normCNF φ.numVars φ.formula)[j] ∈ (cleanDeclaredCNF φ).formula := by
        simp [cleanDeclaredCNF_of_wellFormed hwft]
      exact hclean.2 _ hmem_cl
    · obtain ⟨e, _, hc'⟩ := List.mem_flatMap.mp hchain
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hc'
      simpa [cubicChainClause] using hw

theorem toCubicDeclaredCNF_isPositive (k : ℕ) {φ : DeclaredCNF} (hφ : IsPositiveCNF φ) :
    IsPositiveCNF (toCubicDeclaredCNF k φ) := by
  refine ⟨toCubicDeclaredCNF_wellFormed k φ, fun c hc l hl ↦ ?_⟩
  dsimp only [toCubicDeclaredCNF] at hc
  by_cases hg : (!φ.wellFormed || decide (k = 0)) = true
  · rw [ite_eq_left hg] at hc
    simp only [List.mem_singleton] at hc; subst hc; simp at hl
  · rw [ite_eq_right hg] at hc
    rcases List.mem_append.mp hc with hmain | hchain
    · obtain ⟨j, hjR, rfl⟩ := List.mem_map.mp hmain
      obtain ⟨i, hiR, rfl⟩ := List.mem_map.mp hl
      have hj : j < (normCNF φ.numVars φ.formula).length := List.mem_range.mp hjR
      have hi : i < (normCNF φ.numVars φ.formula)[j].length := by
        have hi0 := List.mem_range.mp hiR
        rwa [List.getD_eq_getElem _ _ hj] at hi0
      simp only [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hi]
      have hclean := cleanDeclaredCNF_isPositive hφ
      have hwft : φ.wellFormed = true := φ.wellFormed_eq_true_iff.mpr hφ.1
      have hmem_cl : (normCNF φ.numVars φ.formula)[j] ∈ (cleanDeclaredCNF φ).formula := by
        simp [cleanDeclaredCNF_of_wellFormed hwft]
      exact hclean.2 _ hmem_cl _ (List.getElem_mem hi)
    · obtain ⟨e, _, hc'⟩ := List.mem_flatMap.mp hchain
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hc'
      simp only [cubicChainClause, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> rfl

theorem toCubicDeclaredCNF_isMonotone (k : ℕ) {φ : DeclaredCNF} (hφ : IsPositiveCNF φ) :
    IsMonotoneCNF (toCubicDeclaredCNF k φ) :=
  (toCubicDeclaredCNF_isPositive k hφ).isMonotoneCNF

private lemma isBipartiteCNF_emptyFallback : IsBipartiteCNF ⟨0, [[]]⟩ := by
  have hwf : (⟨0, [[]]⟩ : DeclaredCNF).WellFormed := fun v hv ↦ by simp [CNF.vars] at hv
  have hcol : (primalSimpleGraph ⟨0, [[]]⟩).Colorable 2 :=
    (SimpleGraph.Coloring.mk (G := primalSimpleGraph ⟨0, [[]]⟩) (α := Fin 2)
      (fun i : Fin 0 ↦ i.elim0) (fun {i} ↦ i.elim0)).colorable
  refine ⟨hwf, hcol, fun i : Fin 0 ↦ Fin.elim0 i, fun c hc ↦ ?_⟩
  simp only [List.mem_singleton] at hc
  subst hc
  simp

theorem toCubicDeclaredCNF_isBipartite (k : ℕ) {φ : DeclaredCNF} (hφ : IsBipartiteCNF φ) :
    IsBipartiteCNF (toCubicDeclaredCNF k φ) := by
  dsimp only [toCubicDeclaredCNF]
  by_cases hg : (!φ.wellFormed || decide (k = 0)) = true
  · rw [ite_eq_left hg]; exact isBipartiteCNF_emptyFallback
  · rw [ite_eq_right hg]
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or,
      Bool.not_eq_false] at hg
    obtain ⟨_, hk0⟩ := hg
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    obtain ⟨hwf, _, part, hpart⟩ := hφ
    let n := φ.numVars
    let Cs := normCNF n φ.formula
    let lits := flatLits Cs
    let L := lits.length
    let N' := n + L + L * (2 * k - 1)
    have hlits_v : ∀ e (he : e < L), (lits[e]'he).1 < n :=
      fun e he ↦ flatLits_vars_lt (lits[e]'he) (List.getElem_mem he)
    let part' (u : Fin N') : Bool :=
      if hu0 : u.1 < n then part ⟨u.1, hu0⟩
      else if hu1 : u.1 < n + L then
        part ⟨(lits[u.1 - n]'(by omega)).1, hlits_v (u.1 - n) (by omega)⟩
      else
        let rem := u.1 - (n + L)
        let e := rem / (2 * k - 1)
        let s := rem % (2 * k - 1)
        have he_lt : e < L := by
          have : rem < L * (2 * k - 1) := by have := u.2; dsimp only [N'] at this; omega
          exact (Nat.div_lt_iff_lt_mul (by omega)).mpr this
        let baseCol := part ⟨(lits[e]'he_lt).1, hlits_v e he_lt⟩
        if s % 2 = 0 then !baseCol else baseCol
    have hpart'_orig : ∀ v (hv : v < n),
        part' ⟨v, by dsimp only [N']; omega⟩ = part ⟨v, hv⟩ := fun v hv ↦ by
      simp [part', hv]
    have hpart'_occ : ∀ e (he : e < L),
        part' ⟨n + e, by dsimp only [N']; omega⟩ = part ⟨(lits[e]'he).1, hlits_v e he⟩ :=
      fun e he ↦ by
        have hnot : ¬ (n + e < n) := by omega
        have hlt1 : n + e < n + L := by omega
        dsimp only [part']
        rw [dite_eq_right hnot, dite_eq_left hlt1]
        congr 1; ext; dsimp only; simp
    have hpart'_chain : ∀ e (he : e < L) s (hs : s < 2 * k - 1),
        part' ⟨n + L + e * (2 * k - 1) + s, by
          have : e * (2 * k - 1) + s < L * (2 * k - 1) := by
            calc e * (2 * k - 1) + s < e * (2 * k - 1) + (2 * k - 1) := by omega
              _ = (e + 1) * (2 * k - 1) := by ring
              _ ≤ L * (2 * k - 1) := Nat.mul_le_mul_right _ he
          dsimp only [N']; omega⟩ =
        (if s % 2 = 0 then !(part ⟨(lits[e]'he).1, hlits_v e he⟩)
         else part ⟨(lits[e]'he).1, hlits_v e he⟩) := by
      intro e he s hs
      have hnot0 : ¬ (n + L + e * (2 * k - 1) + s < n) := by omega
      have hnot1 : ¬ (n + L + e * (2 * k - 1) + s < n + L) := by omega
      dsimp only [part']
      rw [dite_eq_right hnot0, dite_eq_right hnot1]
      have hrem : n + L + e * (2 * k - 1) + s - (n + L) = s + (2 * k - 1) * e := by
        calc n + L + e * (2 * k - 1) + s - (n + L) = e * (2 * k - 1) + s := by omega
          _ = s + (2 * k - 1) * e := by ring
      have hdiv : (n + L + e * (2 * k - 1) + s - (n + L)) / (2 * k - 1) = e := by
        rw [hrem, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_zero_iff.mpr (Or.inr hs),
          zero_add]
      have hmod : (n + L + e * (2 * k - 1) + s - (n + L)) % (2 * k - 1) = s := by
        rw [hrem, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
      have hcol_div : ∀ (hd : (n + L + e * (2 * k - 1) + s - (n + L)) / (2 * k - 1) < L)
          (hv : (lits[(n + L + e * (2 * k - 1) + s - (n + L)) / (2 * k - 1)]'hd).1 < n),
          part ⟨(lits[(n + L + e * (2 * k - 1) + s - (n + L)) / (2 * k - 1)]'hd).1, hv⟩ =
            part ⟨(lits[e]'he).1, hlits_v e he⟩ :=
        fun _ _ ↦ congrArg part (Fin.ext (by simp [hdiv]))
      simp only [hmod]
      rw [hcol_div]
    have hwf' : (toCubicDeclaredCNF k φ).WellFormed := toCubicDeclaredCNF_wellFormed k φ
    dsimp only [toCubicDeclaredCNF] at hwf'
    rw [ite_eq_right (by
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or, Bool.not_eq_false]
      exact ⟨φ.wellFormed_eq_true_iff.mpr hwf, hk0⟩)] at hwf'
    have hclauses : ∀ c ∈ (((List.range Cs.length).map fun j ↦
          (List.range (Cs.getD j []).length).map fun i ↦
            (n + litPrefixLen Cs j + i, ((Cs.getD j []).getD i (0, false)).2)) ++
        ((List.range L).flatMap fun e ↦
          (List.range (2 * k)).map fun t ↦ cubicChainClause n L k lits e t)),
        ((clauseVars c).filter fun v ↦ ∃ hv : v < N', part' ⟨v, hv⟩ = false).Nodup ∧
        ((clauseVars c).filter fun v ↦ ∃ hv : v < N', part' ⟨v, hv⟩ = false).length ≤ 1 ∧
        ((clauseVars c).filter fun v ↦ ∃ hv : v < N', part' ⟨v, hv⟩ = true).Nodup ∧
        ((clauseVars c).filter fun v ↦ ∃ hv : v < N', part' ⟨v, hv⟩ = true).length ≤ 1 := by
      intro c hc
      rcases List.mem_append.mp hc with hmain | hchain
      · obtain ⟨j, hjR, rfl⟩ := List.mem_map.mp hmain
        have hj : j < Cs.length := List.mem_range.mp hjR
        rw [List.getD_eq_getElem _ _ hj]
        have hcv_nd : (clauseVars ((List.range Cs[j].length).map fun i ↦
            (n + litPrefixLen Cs j + i, (Cs[j].getD i (0, false)).2))).Nodup := by
          rw [clauseVars_eq_map, List.map_map]
          exact List.nodup_range.map fun i₁ i₂ h ↦ by dsimp only [Function.comp_apply] at h; omega
        have hc_mem_Cs : Cs[j] ∈ Cs := List.getElem_mem hj
        obtain ⟨c₀, hc₀, ht, hcj_eq⟩ := mem_normCNF_iff.mp hc_mem_Cs
        have hc₀_vars : ∀ l ∈ c₀, l.1 < n :=
          fun l hl ↦ hwf l.1 (CNF.mem_vars.mpr ⟨c₀, hc₀, l.2, hl⟩)
        have hp₀ := hpart c₀ hc₀
        have hlen_col : ∀ b : Bool,
            ((clauseVars ((List.range Cs[j].length).map fun i ↦
              (n + litPrefixLen Cs j + i, (Cs[j].getD i (0, false)).2))).filter
                fun v ↦ ∃ hv : v < N', part' ⟨v, hv⟩ = b).length ≤ 1 := by
          intro b
          have hsub_nd : (((clauseVars ((List.range Cs[j].length).map fun i ↦
              (n + litPrefixLen Cs j + i, (Cs[j].getD i (0, false)).2))).filter
                fun v ↦ ∃ hv : v < N', part' ⟨v, hv⟩ = b).map
              (fun w ↦ (lits.getD (w - n) (0, false)).1)).Nodup := by
            have h1 : ((List.range Cs[j].length).map fun i ↦
                (lits.getD (litPrefixLen Cs j + i) (0, false)).1) = clauseVars Cs[j] := by
              refine List.ext_getElem (by simp [clauseVars_eq_map]) fun i hi _ ↦ ?_
              simp only [List.length_map, List.length_range] at hi
              have he := litPrefixLen_lt_add Cs hj hi
              simp only [List.getElem_map, List.getElem_range, clauseVars_eq_map]
              rw [List.getD_eq_getElem _ _ he]
              exact congrArg Prod.fst (getElem_flatLits_add Cs hj hi)
            have hnd_csj : (clauseVars Cs[j]).Nodup := by
              rw [← hcj_eq]; exact nodup_clauseVars_normClause n c₀
            have hmap_all : (clauseVars ((List.range Cs[j].length).map fun i ↦
                (n + litPrefixLen Cs j + i, (Cs[j].getD i (0, false)).2))).map
                  (fun w ↦ (lits.getD (w - n) (0, false)).1) = clauseVars Cs[j] := by
              rw [← h1, clauseVars_eq_map, List.map_map, List.map_map]
              refine List.map_congr_left fun i _ ↦ ?_
              dsimp only [Function.comp_apply]
              congr 2; omega
            rw [← hmap_all] at hnd_csj
            exact ((List.filter_sublist).map _).nodup hnd_csj
          let S_new := (((clauseVars ((List.range Cs[j].length).map fun i ↦
              (n + litPrefixLen Cs j + i, (Cs[j].getD i (0, false)).2))).filter
                fun v ↦ ∃ hv : v < N', part' ⟨v, hv⟩ = b).map
              (fun w ↦ (lits.getD (w - n) (0, false)).1))
          let S_old := (clauseVars c₀).filter fun v ↦ ∃ hv : v < n, part ⟨v, hv⟩ = b
          have hsub_mem : ∀ x ∈ S_new, x ∈ S_old := by
            intro x hx
            obtain ⟨w, hw_f, rfl⟩ := List.mem_map.mp hx
            have hw_cv := (List.mem_filter.mp hw_f).1
            have hw_col : ∃ hv : w < N', part' ⟨w, hv⟩ = b :=
              of_decide_eq_true (List.mem_filter.mp hw_f).2
            rw [clauseVars_eq_map, List.map_map] at hw_cv
            obtain ⟨i, hiR, hw_eq⟩ := List.mem_map.mp hw_cv
            dsimp only [Function.comp_apply] at hw_eq
            have hi : i < Cs[j].length := List.mem_range.mp hiR
            have he : litPrefixLen Cs j + i < L := litPrefixLen_lt_add Cs hj hi
            have hw_sub : w - n = litPrefixLen Cs j + i := by omega
            have hget_lit : lits[litPrefixLen Cs j + i]'he = Cs[j][i] :=
              getElem_flatLits_add Cs hj hi
            have hw_n : w = n + (litPrefixLen Cs j + i) := by omega
            obtain ⟨_, hp_eq⟩ := hw_col
            have hp_occ : part ⟨(lits[litPrefixLen Cs j + i]'he).1, hlits_v _ he⟩ = b := by
              have h1 := hpart'_occ (litPrefixLen Cs j + i) he
              subst hw_n
              exact h1.symm.trans hp_eq
            rw [hw_sub, List.getD_eq_getElem _ _ he, hget_lit]
            have hcs_lt : Cs[j][i].1 < n := by rw [← hget_lit]; exact hlits_v _ he
            have hp_csj : part ⟨Cs[j][i].1, hcs_lt⟩ = b := by
              rw [← hp_occ]; congr 1; ext; dsimp only; rw [hget_lit]
            have hmem_csj : Cs[j][i] ∈ normClause n c₀ :=
              Eq.mp (congrArg (Cs[j][i] ∈ ·) hcj_eq.symm) (List.getElem_mem hi)
            have hmem_c0 := (mem_normClause_iff hc₀_vars ht Cs[j][i]).mp hmem_csj
            exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨Cs[j][i], hmem_c0, rfl⟩,
              decide_eq_true ⟨_, hp_csj⟩⟩
          have hcard_le : S_new.length ≤ S_old.length := by
            have h1 : S_new.toFinset ⊆ S_old.toFinset := fun x hx ↦
              List.mem_toFinset.mpr (hsub_mem x (List.mem_toFinset.mp hx))
            calc S_new.length = S_new.toFinset.card := (List.toFinset_card_of_nodup hsub_nd).symm
              _ ≤ S_old.toFinset.card := Finset.card_le_card h1
              _ ≤ S_old.length := List.toFinset_card_le S_old
          rw [← List.length_map (f := fun w ↦ (lits.getD (w - n) (0, false)).1)]
          refine hcard_le.trans ?_
          dsimp only [S_old, n]
          cases b
          · exact hp₀.2.1
          · exact hp₀.2.2.2
        exact ⟨hcv_nd.filter _, hlen_col false, hcv_nd.filter _, hlen_col true⟩
      · obtain ⟨e, heR, hc'⟩ := List.mem_flatMap.mp hchain
        obtain ⟨t, htR, rfl⟩ := List.mem_map.mp hc'
        have he : e < L := List.mem_range.mp heR
        have ht : t < 2 * k := List.mem_range.mp htR
        dsimp only [cubicChainClause]
        set uL := if decide (t = 0) then prevAnchor n lits e else n + L + e * (2 * k - 1) + (t - 1)
        set uR := if decide (t + 1 = 2 * k) then n + e else n + L + e * (2 * k - 1) + t
        have huL_lt : uL < N' := hwf' uL (CNF.mem_vars.mpr ⟨[(uL, true), (uR, true)],
          List.mem_append.mpr (Or.inr hchain), true, List.mem_cons_self ..⟩)
        have huR_lt : uR < N' := hwf' uR (CNF.mem_vars.mpr ⟨[(uL, true), (uR, true)],
          List.mem_append.mpr (Or.inr hchain), true,
          List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩)
        have hcol_opp : part' ⟨uL, huL_lt⟩ ≠ part' ⟨uR, huR_lt⟩ := by
          have hpa_col : ∀ (hpa_lt : prevAnchor n lits e < N'),
              part' ⟨prevAnchor n lits e, hpa_lt⟩ = part ⟨(lits[e]'he).1, hlits_v e he⟩ := by
            intro hpa_lt
            rcases prevAnchor_cases n lits e with ⟨_, hpa⟩ | ⟨ep, _, hep_lt, hvar_eq, hpa⟩
            · have hv_lt : (lits.getD e (0, false)).1 < n := by
                rw [List.getD_eq_getElem _ _ he]; exact hlits_v e he
              have h1 := hpart'_orig (lits.getD e (0, false)).1 hv_lt
              have heq_fin : (⟨prevAnchor n lits e, hpa_lt⟩ : Fin N') =
                  ⟨(lits.getD e (0, false)).1, by dsimp only [N']; omega⟩ := Fin.ext hpa
              rw [heq_fin, h1]
              congr 1; ext; dsimp only
              rw [List.getD_eq_getElem _ _ he]
            · have hep_L : ep < L := by omega
              have h1 := hpart'_occ ep hep_L
              have heq_fin : (⟨prevAnchor n lits e, hpa_lt⟩ : Fin N') =
                  ⟨n + ep, by dsimp only [N']; omega⟩ := Fin.ext hpa
              rw [heq_fin, h1]
              congr 1; ext; dsimp only
              rw [← List.getD_eq_getElem lits (0, false) hep_L,
                ← List.getD_eq_getElem lits (0, false) he]
              exact hvar_eq
          by_cases ht0 : t = 0
          · have h1_ne : ¬ (1 = 2 * k) := by omega
            have huL_eq : (⟨uL, huL_lt⟩ : Fin N') = ⟨prevAnchor n lits e, by
              dsimp only [uL] at huL_lt; simpa [ht0] using huL_lt⟩ := Fin.ext (by simp [uL, ht0])
            have huR_eq : (⟨uR, huR_lt⟩ : Fin N') = ⟨n + L + e * (2 * k - 1) + 0, by
              dsimp only [uR] at huR_lt; simpa [ht0, h1_ne] using huR_lt⟩ :=
              Fin.ext (by simp [uR, ht0, h1_ne])
            rw [huL_eq, hpa_col, huR_eq, hpart'_chain e he 0 (by omega), ite_eq_left rfl]
            simp
          · by_cases htl : t + 1 = 2 * k
            · have huL_eq : (⟨uL, huL_lt⟩ : Fin N') = ⟨n + L + e * (2 * k - 1) + (2 * k - 2), by
                dsimp only [uL] at huL_lt
                simpa [ht0, show t - 1 = 2 * k - 2 by omega] using huL_lt⟩ :=
                Fin.ext (by dsimp only [uL]; simp [ht0]; omega)
              have huR_eq : (⟨uR, huR_lt⟩ : Fin N') = ⟨n + e, by
                dsimp only [uR] at huR_lt; simpa [htl] using huR_lt⟩ := Fin.ext (by simp [uR, htl])
              rw [huL_eq, hpart'_chain e he (2 * k - 2) (by omega), huR_eq, hpart'_occ e he]
              have heven : (2 * k - 2) % 2 = 0 := by omega
              rw [ite_eq_left heven]
              simp
            · have huL_eq : (⟨uL, huL_lt⟩ : Fin N') = ⟨n + L + e * (2 * k - 1) + (t - 1), by
                dsimp only [uL] at huL_lt; simpa [ht0] using huL_lt⟩ := Fin.ext (by simp [uL, ht0])
              have huR_eq : (⟨uR, huR_lt⟩ : Fin N') = ⟨n + L + e * (2 * k - 1) + t, by
                dsimp only [uR] at huR_lt; simpa [htl] using huR_lt⟩ := Fin.ext (by simp [uR, htl])
              rw [huL_eq, hpart'_chain e he (t - 1) (by omega), huR_eq,
                hpart'_chain e he t (by omega)]
              have hpar_ne : ((t - 1) % 2 = 0) ↔ ¬ (t % 2 = 0) := by omega
              by_cases hp1 : (t - 1) % 2 = 0
              · have hp2 : ¬ (t % 2 = 0) := hpar_ne.mp hp1
                rw [ite_eq_left hp1, ite_eq_right hp2]
                simp
              · have hp2 : t % 2 = 0 := Classical.not_not.mp (mt hpar_ne.mpr hp1)
                rw [ite_eq_right hp1, ite_eq_left hp2]
                simp
        have hp_iff : ∀ (w : Fin N') (b : Bool),
            decide (∃ hw : w.1 < N', part' ⟨w.1, hw⟩ = b) = decide (part' w = b) :=
          fun w b ↦ decide_eq_decide.mpr ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨w.2, h⟩⟩
        simp only [clauseVars_cons, clauseVars_nil, List.filter_cons, List.filter_nil,
          hp_iff ⟨uL, huL_lt⟩, hp_iff ⟨uR, huR_lt⟩]
        cases h1 : part' ⟨uL, huL_lt⟩ <;> cases h2 : part' ⟨uR, huR_lt⟩
        · exact (hcol_opp (h1.trans h2.symm)).elim
        · simp
        · simp
        · exact (hcol_opp (h1.trans h2.symm)).elim
    refine ⟨hwf', ?_, part', hclauses⟩
    refine ⟨SimpleGraph.Coloring.mk (fun u : Fin N' ↦ if part' u then (1 : Fin 2) else 0) ?_⟩
    intro u₁ u₂ ⟨hne, c, hc, hm₁, hm₂⟩
    have hcl := hclauses c hc
    by_contra hsame
    have hp_eq : part' u₁ = part' u₂ := by
      cases h1 : part' u₁ <;> cases h2 : part' u₂ <;> simp_all
    let b := part' u₁
    have hu1_f : u₁.1 ∈ (clauseVars c).filter (fun v ↦ ∃ hv : v < N', part' ⟨v, hv⟩ = b) :=
      List.mem_filter.mpr ⟨hm₁, decide_eq_true ⟨u₁.2, rfl⟩⟩
    have hu2_f : u₂.1 ∈ (clauseVars c).filter (fun v ↦ ∃ hv : v < N', part' ⟨v, hv⟩ = b) :=
      List.mem_filter.mpr ⟨hm₂, decide_eq_true ⟨u₂.2, hp_eq.symm⟩⟩
    have hnd_len : ((clauseVars c).filter (fun v ↦ ∃ hv : v < N', part' ⟨v, hv⟩ = b)).Nodup ∧
        ((clauseVars c).filter (fun v ↦ ∃ hv : v < N', part' ⟨v, hv⟩ = b)).length ≤ 1 := by
      cases b; exacts [⟨hcl.1, hcl.2.1⟩, ⟨hcl.2.2.1, hcl.2.2.2⟩]
    rcases hfl : (clauseVars c).filter (fun v ↦ ∃ hv : v < N', part' ⟨v, hv⟩ = b) with
        _ | ⟨x, _ | ⟨y, tl⟩⟩
    · rw [hfl] at hu1_f; exact List.not_mem_nil hu1_f
    · rw [hfl, List.mem_singleton] at hu1_f hu2_f
      exact hne (Fin.ext (hu1_f.trans hu2_f.symm))
    · have := hnd_len.2; rw [hfl] at this; simp at this

/-- Number of literal occurrences `L(φ)` in `normCNF φ.numVars φ.formula`. -/
@[expose]
def cubicChainNumOccs (φ : DeclaredCNF) : ℕ :=
  if φ.wellFormed then (flatLits (normCNF φ.numVars φ.formula)).length else 0

theorem cubicChainNumOccs_of_wellFormed {φ : DeclaredCNF} (hwf : φ.wellFormed = true) :
    cubicChainNumOccs φ = (flatLits (normCNF φ.numVars φ.formula)).length := by
  simp [cubicChainNumOccs, hwf]

theorem computableInPolyTime_cubicChainNumOccs :
    ComputableInPolyTime cubicChainNumOccs encUnaryDeclaredCNF encUnary := by
  have hCs := computableInPolyTime_normCNF
  have hrngM : ComputableInPolyTime
      (fun φ : DeclaredCNF ↦ List.range (normCNF φ.numVars φ.formula).length)
      encUnaryDeclaredCNF (encList encUnary) := by
    have hm := CNF.computableInPolyTime_length hCs
    fun_prop
  have hlits : ComputableInPolyTime
      (fun φ : DeclaredCNF ↦ flatLits (normCNF φ.numVars φ.formula))
      encUnaryDeclaredCNF (encClause encNat) := by
    dsimp only [flatLits]
    refine ComputableInPolyTime.flatMapWithInput hrngM ?_
    exact ComputableInPolyTime.listGetDWithInput
      (hCs.comp (ComputableInPolyTime.fst encUnaryDeclaredCNF encUnary))
      (ComputableInPolyTime.snd encUnaryDeclaredCNF encUnary) []
  have hlen := (ComputableInPolyTime.length_list (encPair encNat encBool)).comp hlits
  exact computableInPolyTime_declaredWellFormed.ite hlen (ComputableInPolyTime.const 0)

end Papers.arxiv_2304_02524

end
