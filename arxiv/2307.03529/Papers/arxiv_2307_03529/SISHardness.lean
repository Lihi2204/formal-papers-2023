module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Feng, David P. Woodruff, "Improved
   Algorithms for White-Box Adversarial Streams", arXiv:2307.03529,
   https://arxiv.org/abs/2307.03529. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Crypto.Computational.SIS.Ajtai
public import CslibFrontier.Crypto.Computational.SIS.Ell2
public import Papers.arxiv_2307_03529.Defs

import CslibFrontier.Computability.GenericRAM.Native.BooleanSearch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ExtendTapes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.OutputPrefix
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SIS Collision-Avoidance Lemmas (Lemmas 2.4, 2.5, 4.9, and 4.13)

This module proves all four cryptographic SIS collision-avoidance lemmas of Feng and Woodruff
(`arXiv:2307.03529`) unconditionally from `ExponentialSISHardness` (Assumption 2.3, `asm:strong`)
on genuine halting multi-tape probabilistic Turing machines (`Cslib.Probability.ComputesInTimeOn`),
using `Cslib.GenericRAM.BooleanSearch.exists_computableInO` to realize the brute-force search over
candidate bit-encodings in time `o(2^n)`.

## Main results

- `sis_no_encoded_collision`: master reduction ruling out collisions between an `o(2^n)`-time
  adversary's bounded output `x` and any candidate family admitting an `o(n)`-bit polynomial-time
  encoding.
- `lem_vec` (Lemma 2.4, `lem:vec`): no `k`-sparse collision for `k ∈ o(n / log n)`.
- `lem_mat` (Lemma 2.5, `lem:mat`): no rank-`≤ k` matrix collision for `k ∈ o(n / (√m log n))`,
  proved via exact prime-modulus rank factorization (`exists_factor_mod_prime_of_matRank_le`).
- `lem_rpca` (Lemma 4.9, `lem:rpca`): no rank-`≤ k` plus `r`-sparse collision under
  `r + k √m ∈ o(n / log n)`, together with `lem_rpca_hyp_clarification`.
- `lem_tensor` (Lemma 4.13, `lem:tensor`): no CP-rank-`≤ k` tensor collision for
  `k ∈ o(n / ((n₁ + ⋯ + n_d) log n))`.
-/

public section

namespace Papers.arxiv_2307_03529

open Cslib Cslib.Crypto Cslib.GenericRAM Cslib.Probability
open Filter Turing Turing.MultiTapeTM
open scoped Matrix NNReal

/-! ### Part 1: Explicit-Time Input Capture and Asymptotic Growth Helpers -/

/-- Retaining the input alongside an explicit-time halting probabilistic computation incurs only a
polynomial preparation overhead `c * (|input a| + 1)^d`. -/
theorem computesInTimeOn_keep_input {α β : Type} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {t : α → ℕ} {program : α → ProbComp β}
    (h : ComputesInTimeOn input output t program) :
    ∃ c d : ℕ, ComputesInTimeOn input (encPair input output)
      (fun a ↦ c * ((input a).length + 1) ^ d + t a)
      (fun a ↦ (fun b ↦ (a, b)) <$> program a) := by
  have hframe : ComputableInPolyTime (fun a : α ↦ frame (input a)) input encBits :=
    ComputableInPolyTime.bitsFrame input
  obtain ⟨c, d, k₁, S₁, hfin₁, tm₁, htm₁⟩ := Internal.NormalForm.polyTime hframe
  obtain ⟨k₂, S₂, hfin₂, ptm₂, hptm₂⟩ := h
  let k := max k₁ k₂
  let e₁ : Fin k₁ ↪ Fin k := Fin.castLEEmb (le_max_left k₁ k₂)
  let e₂ : Fin k₂ ↪ Fin k := Fin.castLEEmb (le_max_right k₁ k₂)
  let tm₁' : MultiTapeTM k Bool S₁ := tm₁.extendTapes e₁
  let ptm₂' : MultiTapePTM k Bool S₂ := ptm₂.extendTapes e₂
  refine ⟨c, d, k, _, inferInstance, (MultiTapePTM.ofDeterministic tm₁').seq ptm₂', fun a ↦ ?_⟩
  have hprep : tm₁'.runFrom (tm₁'.initCfg (input a)) (c * ((input a).length + 1) ^ d) =
      wordsCfg (input a) none (fun _ ↦ []) (frame (input a)) := by
    simpa only [tm₁', encBits_apply] using ((htm₁ a).extendTapes e₁).runFrom_initCfg_eq
  have hhalt₂ : ∀ final ∈ (ProbComp.eval
      (ptm₂'.runClosedConfigFrom (t a) (ptm₂'.initialConfig (input a)))).support,
      final.tapes.state = none := by
    intro final hfinal
    rw [MultiTapePTM.runClosedConfigFrom,
      MultiTapeMachine.initialConfig_extendTapes, MultiTapePTM.runConfigFrom_embed,
      ProbComp.eval_map] at hfinal
    obtain ⟨orig, horig, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hfinal
    exact (hptm₂ a).2 orig horig
  have hseq := MultiTapePTM.eval_seq_prependOutput tm₁' ptm₂' (input a)
    (frame (input a)) (c * ((input a).length + 1) ^ d) (t a) hprep hhalt₂
  have hseq_halt := MultiTapePTM.seq_prependOutput_halted tm₁' ptm₂' (input a)
    (frame (input a)) (c * ((input a).length + 1) ^ d) (t a) hprep hhalt₂
  refine ⟨?_, hseq_halt⟩
  rw [hseq, MultiTapePTM.runClosed_extendTapes, ← (hptm₂ a).1, ProbComp.eval_map,
    PMF.map_comp, PMF.map_comp]
  rfl

/-- If `width(n) = o(n)` and `poly(n)` is polynomially bounded, then
`(2 ^ width n + 1) * poly n = o(2^n)`. -/
theorem isSubexpStep_two_pow_mul_poly {width poly : ℕ → ℕ}
    (hw : IsLittleOOf width id) (hp : PolynomiallyBounded poly) :
    IsSubexpStep (fun n ↦ (2 ^ width n + 1) * poly n) := by
  obtain ⟨C, d, hC⟩ := polynomiallyBounded_iff_le.mp hp
  have htend : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) ^ d) / ((2 : ℝ) ^ ((3 : ℝ) / 4 * n))) atTop
      (nhds 0) := by
    have hbase : (1 : ℝ) < (2 : ℝ) ^ ((3 : ℝ) / 4) := by
      have : (0 : ℝ) < (3 : ℝ) / 4 := by norm_num
      exact Real.one_lt_rpow one_lt_two this
    have ht1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ d) / (((2 : ℝ) ^ ((3 : ℝ) / 4)) ^ n)) atTop
        (nhds 0) := tendsto_pow_const_div_const_pow_of_one_lt d hbase
    have ht2 := (ht1.comp (tendsto_add_atTop_nat 1)).const_mul ((2 : ℝ) ^ ((3 : ℝ) / 4))
    rw [mul_zero] at ht2
    refine ht2.congr' (Eventually.of_forall fun n ↦ ?_)
    have hrpow : ((2 : ℝ) ^ ((3 : ℝ) / 4)) ^ (n + 1) =
        (2 : ℝ) ^ ((3 : ℝ) / 4) * (2 : ℝ) ^ ((3 : ℝ) / 4 * (n : ℝ)) := by
      rw [pow_succ', ← Real.rpow_natCast ((2 : ℝ) ^ ((3 : ℝ) / 4)) n,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    rw [hrpow]
    have hpos : (2 : ℝ) ^ ((3 : ℝ) / 4) ≠ 0 := by positivity
    field_simp [hpos]
  intro ε hε
  have hw4 := hw (1 / 4) (by norm_num)
  have hsmall : ∀ᶠ n : ℕ in atTop,
      ((n + 1 : ℝ) ^ d) / ((2 : ℝ) ^ ((3 : ℝ) / 4 * n)) ≤ ε / (2 * (C + 1)) := by
    have hpos : 0 < ε / (2 * (C + 1)) := by positivity
    have hmem := (tendsto_order.mp htend).2 _ hpos
    filter_upwards [hmem] with n hn using hn.le
  filter_upwards [hw4, hsmall] with n hwn hsn
  have hw_le : (width n : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) := by simpa using hwn
  have h2w : ((2 ^ width n + 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ ((1 : ℝ) / 4 * (n : ℝ)) := by
    have hpow_le : (2 : ℝ) ^ (width n) ≤ (2 : ℝ) ^ ((1 : ℝ) / 4 * (n : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) (width n)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hw_le
    have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 4 * (n : ℝ)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    push_cast
    linarith
  have hp_le : (poly n : ℝ) ≤ (C + 1 : ℝ) * ((n + 1 : ℝ) ^ d) := by
    have h := hC n
    have h' : (poly n : ℝ) ≤ (C : ℝ) * ((n + 1 : ℝ) ^ d) := by exact_mod_cast h
    have hnn : (0 : ℝ) ≤ (n + 1 : ℝ) ^ d := by positivity
    nlinarith
  have hsplit : (2 : ℝ) ^ ((1 : ℝ) / 4 * (n : ℝ)) * (2 : ℝ) ^ ((3 : ℝ) / 4 * (n : ℝ)) =
      (2 : ℝ) ^ n := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← add_mul]
    norm_num
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ ((3 : ℝ) / 4 * (n : ℝ)) := by positivity
  have hnum_le : ((n + 1 : ℝ) ^ d) ≤
      (ε / (2 * (C + 1))) * (2 : ℝ) ^ ((3 : ℝ) / 4 * (n : ℝ)) :=
    (div_le_iff₀ hden_pos).mp hsn
  have hprod : ((2 ^ width n + 1 : ℕ) : ℝ) * (poly n : ℝ) ≤
      (2 * (2 : ℝ) ^ ((1 : ℝ) / 4 * (n : ℝ))) * ((C + 1 : ℝ) * ((n + 1 : ℝ) ^ d)) :=
    mul_le_mul h2w hp_le (by positivity) (by positivity)
  have hC1 : (0 : ℝ) < (C + 1 : ℝ) := by positivity
  calc (((2 ^ width n + 1) * poly n : ℕ) : ℝ)
      = ((2 ^ width n + 1 : ℕ) : ℝ) * (poly n : ℝ) := by push_cast; rfl
    _ ≤ (2 * (2 : ℝ) ^ ((1 : ℝ) / 4 * (n : ℝ))) * ((C + 1 : ℝ) * ((n + 1 : ℝ) ^ d)) := hprod
    _ ≤ (2 * (2 : ℝ) ^ ((1 : ℝ) / 4 * (n : ℝ))) *
          ((C + 1 : ℝ) * ((ε / (2 * (C + 1))) * (2 : ℝ) ^ ((3 : ℝ) / 4 * (n : ℝ)))) := by
        gcongr
    _ = ε * ((2 : ℝ) ^ ((1 : ℝ) / 4 * (n : ℝ)) * (2 : ℝ) ^ ((3 : ℝ) / 4 * (n : ℝ))) := by
        field_simp [hC1.ne']
    _ = ε * ((2 ^ n : ℕ) : ℝ) := by rw [hsplit]; push_cast; rfl

/-- If `f(n) * log n = o(n)` and `g` is polynomially bounded, then
`f(n) * (Nat.clog 2 (g n + 2) + K) = o(n)` for any constant `K`. -/
theorem isLittleOOf_id_of_mul_log {f g : ℕ → ℕ} (K : ℕ)
    (hf : ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, (f n : ℝ) * Real.log n ≤ c * (n : ℝ))
    (hg : PolynomiallyBounded g) :
    IsLittleOOf (fun n ↦ f n * (Nat.clog 2 (g n + 2) + K)) id := by
  obtain ⟨C, d, hC⟩ := polynomiallyBounded_iff_le.mp hg
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  let M : ℝ := ((2 * d : ℕ) : ℝ) / Real.log 2 +
    (Real.log (C + 3 : ℝ) + (K + 2 : ℝ) * Real.log 2) / (Real.log 2 ^ 2) + 1
  have hM : 0 < M := by
    have hlogC : (0 : ℝ) ≤ Real.log (C + 3 : ℝ) := Real.log_nonneg (by linarith)
    positivity
  intro ε hε
  filter_upwards [eventually_ge_atTop 3, hf (ε / M) (div_pos hε hM)] with n hn hfn
  have hlog_ge : Real.log 2 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ n by omega))
  have hgn : g n + 2 ≤ (C + 3) * n ^ (2 * d) := by
    have h1 := hC n
    have hpow : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (Nat.succ_pos n)
    have h2 : n + 1 ≤ n ^ 2 := by nlinarith
    have h3 : (n + 1) ^ d ≤ n ^ (2 * d) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left h2 d
    have h4 : g n + 2 ≤ (C + 3) * (n + 1) ^ d := by nlinarith
    exact h4.trans (Nat.mul_le_mul_left (C + 3) h3)
  have hclog_le : (Nat.clog 2 (g n + 2) : ℝ) ≤
      (Real.log (C + 3 : ℝ) + ((2 * d : ℕ) : ℝ) * Real.log n) / Real.log 2 + 1 := by
    by_cases h0 : Nat.clog 2 (g n + 2) = 0
    · rw [h0]; simp only [Nat.cast_zero]
      have hlogC : (0 : ℝ) ≤ Real.log (C + 3 : ℝ) := Real.log_nonneg (by linarith)
      have hlogn : (0 : ℝ) ≤ Real.log n := hlog2.le.trans hlog_ge
      positivity
    · have hpos : 1 ≤ Nat.clog 2 (g n + 2) := Nat.pos_of_ne_zero h0
      have hlt : 2 ^ (Nat.clog 2 (g n + 2) - 1) < g n + 2 := by
        by_contra hle
        push Not at hle
        have := (Nat.clog_le_iff_le_pow one_lt_two).mpr hle
        omega
      have hlt2 : 2 ^ (Nat.clog 2 (g n + 2) - 1) < (C + 3) * n ^ (2 * d) :=
        lt_of_lt_of_le hlt hgn
      have hltR : (2 : ℝ) ^ (Nat.clog 2 (g n + 2) - 1) < (C + 3 : ℝ) * (n : ℝ) ^ (2 * d) := by
        exact_mod_cast hlt2
      have hloglt := Real.log_lt_log (by positivity) hltR
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hloglt
      have hcast : ((Nat.clog 2 (g n + 2) - 1 : ℕ) : ℝ) =
          (Nat.clog 2 (g n + 2) : ℝ) - 1 := by
        rw [Nat.cast_sub hpos, Nat.cast_one]
      rw [hcast] at hloglt
      have hdiv := (div_lt_div_iff_of_pos_right hlog2).mpr hloglt
      rw [mul_div_cancel_right₀ _ hlog2.ne'] at hdiv
      linarith
  have hfactor : ((Nat.clog 2 (g n + 2) + K : ℕ) : ℝ) ≤ M * Real.log n := by
    have hlogC : (0 : ℝ) ≤ Real.log (C + 3 : ℝ) := Real.log_nonneg (by linarith)
    have hconst : Real.log (C + 3 : ℝ) / Real.log 2 + (K + 1 : ℝ) ≤
        (Real.log (C + 3 : ℝ) + (K + 2 : ℝ) * Real.log 2) / (Real.log 2 ^ 2) * Real.log n := by
      have h1 : (Real.log (C + 3 : ℝ) + (K + 2 : ℝ) * Real.log 2) / Real.log 2 ≤
          (Real.log (C + 3 : ℝ) + (K + 2 : ℝ) * Real.log 2) / (Real.log 2 ^ 2) * Real.log n := by
        have : (Real.log (C + 3 : ℝ) + (K + 2 : ℝ) * Real.log 2) / Real.log 2 =
            (Real.log (C + 3 : ℝ) + (K + 2 : ℝ) * Real.log 2) / (Real.log 2 ^ 2) * Real.log 2 := by
          field_simp [hlog2.ne']
        rw [this]
        gcongr
      have h2 : Real.log (C + 3 : ℝ) / Real.log 2 + (K + 1 : ℝ) ≤
          (Real.log (C + 3 : ℝ) + (K + 2 : ℝ) * Real.log 2) / Real.log 2 := by
        rw [add_div, mul_div_cancel_right₀ _ hlog2.ne']
        linarith
      exact h2.trans h1
    have hsplit : (Real.log (C + 3 : ℝ) + ((2 * d : ℕ) : ℝ) * Real.log n) / Real.log 2 =
        Real.log (C + 3 : ℝ) / Real.log 2 + ((2 * d : ℕ) : ℝ) / Real.log 2 * Real.log n := by
      ring
    have hlogn_nn : (0 : ℝ) ≤ Real.log n := hlog2.le.trans hlog_ge
    push_cast
    dsimp only [M]
    nlinarith [hclog_le, hconst, hsplit]
  calc ((f n * (Nat.clog 2 (g n + 2) + K) : ℕ) : ℝ)
      = (f n : ℝ) * ((Nat.clog 2 (g n + 2) + K : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (f n : ℝ) * (M * Real.log n) :=
        mul_le_mul_of_nonneg_left hfactor (Nat.cast_nonneg _)
    _ = M * ((f n : ℝ) * Real.log n) := by ring
    _ ≤ M * (ε / M * (n : ℝ)) := mul_le_mul_of_nonneg_left hfn hM.le
    _ = ε * (id n : ℝ) := by field_simp [hM.ne']; rfl

/-! ### Part 2: Master `BooleanSearch` SIS Collision-Avoidance Engine -/

section MasterEngine

variable (P : SISParams)

private def matRows (inp : P.Input) : List (List ℕ) :=
  List.ofFn fun i ↦ List.ofFn fun j ↦ (inp.matrix i j).val

private def diffList (m : ℕ) (xList yList : List ℤ) : List ℤ :=
  (List.range m).map fun j ↦ xList.getD j 0 - yList.getD j 0

private def isNonzeroList (z : List ℤ) : Bool :=
  z.any fun v ↦ !decide (v = 0)

private def sumSqLe (z : List ℤ) (β : ℕ) : Bool :=
  decide ((z.map fun v ↦ v * v).sum ≤ (β : ℤ) * (β : ℤ))

private def inKernelList (rows : List (List ℕ)) (z : List ℤ) (q : ℕ) : Bool :=
  rows.all fun row ↦
    decide (((((row.zip z).map fun p ↦ (p.1 : ℤ) * p.2).sum % (q : ℤ)).toNat) = 0)

private def sisCandTest (decode : P.Input × List Bool → List ℤ)
    (p : (P.Input × List ℤ) × List Bool) : Bool :=
  let inp := p.1.1
  let xList := p.1.2
  let yList := decode (inp, p.2)
  let z := diffList (P.m inp.secParam) xList yList
  isNonzeroList z && sumSqLe z (P.β inp.secParam) &&
    inKernelList (matRows P inp) z (P.q inp.secParam)

private theorem diffList_ofFn {m : ℕ} (x : Fin m → ℤ) (yList : List ℤ) :
    diffList m (List.ofFn x) yList = List.ofFn fun j : Fin m ↦ x j - yList.getD j.val 0 := by
  apply List.ext_getElem (by simp [diffList])
  intro i hi₁ hi₂
  simp only [diffList, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  have him : i < m := by simpa using hi₂
  simp [List.getD_eq_getElem?_getD, him]

private theorem isNonzeroList_ofFn {m : ℕ} (z : Fin m → ℤ) :
    isNonzeroList (List.ofFn z) = true ↔ z ≠ 0 := by
  simp only [isNonzeroList, List.any_eq_true, List.mem_ofFn, Bool.not_eq_true',
    decide_eq_false_iff_not, ne_eq]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, hi⟩ hz
    exact hi (congrFun hz i)
  · intro hz
    by_contra hall
    push Not at hall
    apply hz
    funext i
    exact hall (z i) ⟨i, rfl⟩

private theorem sumSqLe_ofFn {m : ℕ} (z : Fin m → ℤ) (β : ℕ) :
    sumSqLe (List.ofFn z) β = true ↔ ∑ i : Fin m, z i ^ 2 ≤ (β : ℤ) ^ 2 := by
  simp only [sumSqLe, decide_eq_true_eq, List.map_ofFn, List.sum_ofFn, Function.comp_def, sq]

private theorem inKernelList_ofFn {inp : P.Input} (z : Fin (P.m inp.secParam) → ℤ) :
    inKernelList (matRows P inp) (List.ofFn z) (P.q inp.secParam) = true ↔
      InKernelLattice inp.matrix z := by
  have hq : 0 < P.q inp.secParam := NeZero.pos (P.q inp.secParam)
  have hqZ : (0 : ℤ) < (P.q inp.secParam : ℤ) := Nat.cast_pos.mpr hq
  simp only [inKernelList, matRows, List.all_eq_true, List.mem_ofFn, decide_eq_true_eq]
  constructor
  · intro hall
    ext i
    have hi := hall _ ⟨i, rfl⟩
    have hzip : ((List.ofFn fun j : Fin (P.m inp.secParam) ↦ (inp.matrix i j).val).zip
        (List.ofFn z)).map (fun p ↦ (p.1 : ℤ) * p.2) =
        List.ofFn fun j : Fin (P.m inp.secParam) ↦ ((inp.matrix i j).val : ℤ) * z j := by
      apply List.ext_getElem (by simp)
      intro j hj₁ hj₂
      simp
    rw [hzip, List.sum_ofFn] at hi
    have hmod0 : (∑ j : Fin (P.m inp.secParam), ((inp.matrix i j).val : ℤ) * z j) %
        (P.q inp.secParam : ℤ) = 0 := by
      have hnn : 0 ≤ (∑ j : Fin (P.m inp.secParam), ((inp.matrix i j).val : ℤ) * z j) %
          (P.q inp.secParam : ℤ) := Int.emod_nonneg _ hqZ.ne'
      omega
    have hdvd : (P.q inp.secParam : ℤ) ∣
        ∑ j : Fin (P.m inp.secParam), ((inp.matrix i j).val : ℤ) * z j :=
      Int.dvd_of_emod_eq_zero hmod0
    have hcast : ((∑ j : Fin (P.m inp.secParam), ((inp.matrix i j).val : ℤ) * z j : ℤ) :
        ZMod (P.q inp.secParam)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    simpa [Matrix.mulVec, dotProduct, ZMod.natCast_zmod_val] using hcast
  · intro hker row hrow
    rcases hrow with ⟨i, rfl⟩
    have hzip : ((List.ofFn fun j : Fin (P.m inp.secParam) ↦ (inp.matrix i j).val).zip
        (List.ofFn z)).map (fun p ↦ (p.1 : ℤ) * p.2) =
        List.ofFn fun j : Fin (P.m inp.secParam) ↦ ((inp.matrix i j).val : ℤ) * z j := by
      apply List.ext_getElem (by simp)
      intro j hj₁ hj₂
      simp
    rw [hzip, List.sum_ofFn]
    have hi : (inp.matrix *ᵥ (Int.cast ∘ z)) i = 0 := congrFun hker i
    have hcast : ((∑ j : Fin (P.m inp.secParam), ((inp.matrix i j).val : ℤ) * z j : ℤ) :
        ZMod (P.q inp.secParam)) = 0 := by
      simpa [Matrix.mulVec, dotProduct, ZMod.natCast_zmod_val] using hi
    have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
    rw [Int.emod_eq_zero_of_dvd hdvd]
    rfl

private theorem sisCandTest_iff {decode : P.Input × List Bool → List ℤ}
    (inp : P.Input) (x : Fin (P.m inp.secParam) → ℤ) (w : List Bool) :
    sisCandTest P decode ((inp, List.ofFn x), w) = true ↔
      SIS.IsEll2Solution inp.matrix (P.β inp.secParam : ℝ)
        (x - fun j : Fin (P.m inp.secParam) ↦ (decode (inp, w)).getD j.val 0) := by
  rw [SIS.isEll2Solution_nat_iff]
  simp only [sisCandTest, Bool.and_eq_true, diffList_ofFn, isNonzeroList_ofFn, sumSqLe_ofFn,
    inKernelList_ofFn]
  have hsub : (fun j : Fin (P.m inp.secParam) ↦ x j - (decode (inp, w)).getD j.val 0) =
      x - fun j : Fin (P.m inp.secParam) ↦ (decode (inp, w)).getD j.val 0 := rfl
  rw [hsub, and_assoc]
  simp only [Pi.sub_apply]

private theorem computableInPolyTime_matRows :
    ComputableInPolyTime (matRows P) P.encInput (encList (encList encNat)) := by
  refine (ComputableInPolyTime.snd encUnary (encList (encList encNat))).comp
    (ComputableInPolyTime.of_eq
      (f := fun x : P.Input ↦ (x.secParam, matRows P x))
      (encIn := P.encInput)
      (encOut := encPair encUnary (encList (encList encNat))) fun x ↦ ?_)
  simp [SISParams.encInput, SISParams.Input.words, SIS.encodeMatrix, matRows, encPair, encBits]

private theorem computableInPolyTime_diffList :
    ComputableInPolyTime (fun p : ℕ × List ℤ × List ℤ ↦ diffList p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair (encList encIntBin) (encList encIntBin))) (encList encIntBin) := by
  unfold diffList
  have hrange : ComputableInPolyTime (fun p : ℕ × List ℤ × List ℤ ↦ List.range p.1)
      (encPair encUnary (encPair (encList encIntBin) (encList encIntBin))) (encList encUnary) :=
    ComputableInPolyTime.range.comp (ComputableInPolyTime.fst _ _)
  have hbody : ComputableInPolyTime
      (fun q : (ℕ × List ℤ × List ℤ) × ℕ ↦ q.1.2.1.getD q.2 0 - q.1.2.2.getD q.2 0)
      (encPair (encPair encUnary (encPair (encList encIntBin) (encList encIntBin))) encUnary)
      encIntBin := by
    have hp := ComputableInPolyTime.id'
      (encIn := encPair (encPair encUnary (encPair (encList encIntBin) (encList encIntBin)))
        encUnary)
    have hx := ComputableInPolyTime.listGetDWithInput hp.fst'.snd'.fst' hp.snd' (0 : ℤ)
    have hy := ComputableInPolyTime.listGetDWithInput hp.fst'.snd'.snd' hp.snd' (0 : ℤ)
    exact ComputableInPolyTime.intBin_sub' hx hy
  exact ComputableInPolyTime.mapWithInput hrange hbody

private theorem computableInPolyTime_isNonzeroList :
    ComputableInPolyTime isNonzeroList (encList encIntBin) encBool := by
  unfold isNonzeroList
  have htest : ComputableInPolyTime (fun p : List ℤ × ℤ ↦ !decide (p.2 = 0))
      (encPair (encList encIntBin) encIntBin) encBool := by
    have h0 := ComputableInPolyTime.intBin_isZero.comp
      (ComputableInPolyTime.snd (encList encIntBin) encIntBin)
    have hnot := ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool) Bool.not
    exact hnot.comp h0
  exact ComputableInPolyTime.anyWithInput (ComputableInPolyTime.id' (encIn := encList encIntBin))
    htest

private theorem computableInPolyTime_sumSqLe :
    ComputableInPolyTime (fun p : List ℤ × ℕ ↦ sumSqLe p.1 p.2)
      (encPair (encList encIntBin) encNat) encBool := by
  unfold sumSqLe
  have hp := ComputableInPolyTime.id' (encIn := encPair (encList encIntBin) encNat)
  have hsq : ComputableInPolyTime (fun p : List ℤ × ℕ ↦ p.1.map fun v ↦ v * v)
      (encPair (encList encIntBin) encNat) (encList encIntBin) := by
    have hmul : ComputableInPolyTime (fun v : ℤ ↦ v * v) encIntBin encIntBin :=
      ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.id' (encIn := encIntBin))
        (ComputableInPolyTime.id' (encIn := encIntBin))
    exact (ComputableInPolyTime.map hmul).comp hp.fst'
  have hsum : ComputableInPolyTime (fun p : List ℤ × ℕ ↦ (p.1.map fun v ↦ v * v).sum)
      (encPair (encList encIntBin) encNat) encIntBin :=
    ComputableInPolyTime.intBin_sum.comp hsq
  have hβz : ComputableInPolyTime (fun p : List ℤ × ℕ ↦ (p.2 : ℤ))
      (encPair (encList encIntBin) encNat) encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp hp.snd'
  have hβsq : ComputableInPolyTime (fun p : List ℤ × ℕ ↦ (p.2 : ℤ) * (p.2 : ℤ))
      (encPair (encList encIntBin) encNat) encIntBin :=
    ComputableInPolyTime.intBin_mul' hβz hβz
  exact ComputableInPolyTime.intBin_le' hsum hβsq

private theorem computableInPolyTime_inKernelList :
    ComputableInPolyTime (fun p : List (List ℕ) × List ℤ × ℕ ↦ inKernelList p.1 p.2.1 p.2.2)
      (encPair (encList (encList encNat)) (encPair (encList encIntBin) encNat)) encBool := by
  unfold inKernelList
  have hrow : ComputableInPolyTime
      (fun q : (List (List ℕ) × List ℤ × ℕ) × List ℕ ↦
        decide (((((q.2.zip q.1.2.1).map fun p ↦ (p.1 : ℤ) * p.2).sum %
          (q.1.2.2 : ℤ)).toNat) = 0))
      (encPair (encPair (encList (encList encNat)) (encPair (encList encIntBin) encNat))
        (encList encNat)) encBool := by
    have hq := ComputableInPolyTime.id'
      (encIn := encPair (encPair (encList (encList encNat)) (encPair (encList encIntBin) encNat))
        (encList encNat))
    have hzip : ComputableInPolyTime
        (fun q : (List (List ℕ) × List ℤ × ℕ) × List ℕ ↦ q.2.zip q.1.2.1)
        (encPair (encPair (encList (encList encNat)) (encPair (encList encIntBin) encNat))
          (encList encNat))
        (encList (encPair encNat encIntBin)) :=
      (ComputableInPolyTime.zip encNat encIntBin).comp (hq.snd'.prod hq.fst'.snd'.fst')
    have hprod : ComputableInPolyTime (fun p : ℕ × ℤ ↦ (p.1 : ℤ) * p.2)
        (encPair encNat encIntBin) encIntBin :=
      ComputableInPolyTime.intBin_mul'
        (ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _)
    have hsum : ComputableInPolyTime
        (fun q : (List (List ℕ) × List ℤ × ℕ) × List ℕ ↦
          ((q.2.zip q.1.2.1).map fun p ↦ (p.1 : ℤ) * p.2).sum)
        (encPair (encPair (encList (encList encNat)) (encPair (encList encIntBin) encNat))
          (encList encNat)) encIntBin :=
      ComputableInPolyTime.intBin_sum.comp ((ComputableInPolyTime.map hprod).comp hzip)
    have hmod : ComputableInPolyTime
        (fun q : (List (List ℕ) × List ℤ × ℕ) × List ℕ ↦
          (((q.2.zip q.1.2.1).map fun p ↦ (p.1 : ℤ) * p.2).sum % (q.1.2.2 : ℤ)).toNat)
        (encPair (encPair (encList (encList encNat)) (encPair (encList encIntBin) encNat))
          (encList encNat)) encNat :=
      ComputableInPolyTime.intBin_emodNat' hsum hq.fst'.snd'.snd'
    have hmodZ := ComputableInPolyTime.intBin_natCast.comp hmod
    exact (ComputableInPolyTime.intBin_isZero.comp hmodZ).of_enc_eq fun q ↦ by
      simp [Function.comp_def]
  exact ComputableInPolyTime.allWithInput
    (ComputableInPolyTime.fst (encList (encList encNat)) (encPair (encList encIntBin) encNat)) hrow

private theorem computableInPolyTime_sisCandTest
    (hm : ComputableInPolyTime P.m encUnary encUnary)
    (hq : ComputableInPolyTime P.q encUnary encNat)
    (hβ : ComputableInPolyTime P.β encUnary encNat)
    {decode : P.Input × List Bool → List ℤ}
    (hdec : ComputableInPolyTime decode (encPair P.encInput (encList encBool))
      (encList encIntBin)) :
    ComputableInPolyTime (sisCandTest P decode)
      (BooleanSearch.encTestInput (encPair P.encInput (encList encIntBin))) encBool := by
  have hp := ComputableInPolyTime.id'
    (encIn := BooleanSearch.encTestInput (encPair P.encInput (encList encIntBin)))
  have hinp := hp.fst'.fst'
  have hx := hp.fst'.snd'
  have hw := hp.snd'
  have hsec := SISParams.computableInPolyTime_secParam.comp hinp
  have hy := hdec.comp (hinp.prod hw)
  have hz := (computableInPolyTime_diffList).comp ((hm.comp hsec).prod (hx.prod hy))
  have h1 := computableInPolyTime_isNonzeroList.comp hz
  have h2 := computableInPolyTime_sumSqLe.comp (hz.prod (hβ.comp hsec))
  have h3 := computableInPolyTime_inKernelList.comp
    ((computableInPolyTime_matRows P).comp hinp |>.prod (hz.prod (hq.comp hsec)))
  have hand : ComputableInPolyTime (fun p : Bool × Bool ↦ p.1 && p.2)
      (encPair encBool encBool) encBool := ComputableInPolyTime.of_finite _
  exact hand.comp ((hand.comp (h1.prod h2)).prod h3)

private theorem length_encList_le {α : Type} (enc : α ↪ List Bool) (B : ℕ) (l : List α)
    (hl : ∀ a ∈ l, (enc a).length ≤ B) :
    (encList enc l).length ≤ l.length * (2 * B + 2) := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a as ih =>
    have ha := hl a (by simp)
    have has := ih fun b hb ↦ hl b (by simp [hb])
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith

private theorem length_encInput_poly (hP : IsPolySISParams P) :
    ∃ B : ℕ → ℕ, PolynomiallyBounded B ∧
      ∀ inp : P.Input, (P.encInput inp).length ≤ B inp.secParam := by
  let B : ℕ → ℕ := fun n ↦
    2 * n + 2 + P.n n * (2 * (P.m n * (2 * (P.q n + 1) + 2)) + 2) + 4
  refine ⟨B, ?_, ?_⟩
  · have hn : PolynomiallyBounded P.n := by
      have h : P.n = id := funext hP.n_eq
      rw [h]
      exact PolynomiallyBounded.id
    have hq1 : PolynomiallyBounded (fun n ↦ 2 * (P.q n + 1) + 2) :=
      ((PolynomiallyBounded.const 2).mul (hP.q_poly.add (.const 1))).add (.const 2)
    have hrow : PolynomiallyBounded (fun n ↦ 2 * (P.m n * (2 * (P.q n + 1) + 2)) + 2) :=
      ((PolynomiallyBounded.const 2).mul (hP.m_poly.mul hq1)).add (.const 2)
    exact (((PolynomiallyBounded.const 2).mul PolynomiallyBounded.id |>.add (.const 2)).add
      (hn.mul hrow)).add (.const 4)
  · intro inp
    have hval_len : ∀ (i : Fin (P.n inp.secParam)) (j : Fin (P.m inp.secParam)),
        (encNat (inp.matrix i j).val).length ≤ P.q inp.secParam + 1 := by
      intro i j
      have hlt : (inp.matrix i j).val < P.q inp.secParam := ZMod.val_lt (inp.matrix i j)
      have hsz : (inp.matrix i j).val.size ≤ (inp.matrix i j).val := Nat.size_le_self _
      simp only [encNat_apply, Nat.size_eq_bits_len] at hsz ⊢
      omega
    have hrow_len : ∀ i : Fin (P.n inp.secParam),
        (encList encNat (List.ofFn fun j ↦ (inp.matrix i j).val)).length ≤
          P.m inp.secParam * (2 * (P.q inp.secParam + 1) + 2) := by
      intro i
      simpa only [List.length_ofFn] using
        length_encList_le encNat (P.q inp.secParam + 1)
          (List.ofFn fun j ↦ (inp.matrix i j).val) (by
            intro v hv
            rcases List.mem_ofFn.mp hv with ⟨j, rfl⟩
            exact hval_len i j)
    have hmat_len : (SIS.encodeMatrix inp.matrix).length ≤
        P.n inp.secParam * (2 * (P.m inp.secParam * (2 * (P.q inp.secParam + 1) + 2)) + 2) := by
      unfold SIS.encodeMatrix
      simpa only [List.length_ofFn] using
        length_encList_le (encList encNat)
          (P.m inp.secParam * (2 * (P.q inp.secParam + 1) + 2))
          (List.ofFn fun i ↦ List.ofFn fun j ↦ (inp.matrix i j).val) (by
            intro r hr
            rcases List.mem_ofFn.mp hr with ⟨i, rfl⟩
            exact hrow_len i)
    rw [SISParams.encInput_apply, List.length_append, length_frame, encUnary_apply,
      List.length_replicate]
    dsimp only [B]
    omega

private theorem length_encVec_poly {β_in : ℕ → ℕ}
    (hm : PolynomiallyBounded P.m) (hβ : PolynomiallyBounded β_in) :
    ∃ B : ℕ → ℕ, PolynomiallyBounded B ∧
      ∀ n (x : Fin (P.m n) → ℤ), InEntryBound (β_in n) x →
        (encList encIntBin (List.ofFn x)).length ≤ B n := by
  let B : ℕ → ℕ := fun n ↦ P.m n * (2 * (β_in n + 2) + 2)
  refine ⟨B, hm.mul (((PolynomiallyBounded.const 2).mul (hβ.add (.const 2))).add (.const 2)), ?_⟩
  intro n x hx
  have hel : ∀ v ∈ List.ofFn x, (encIntBin v).length ≤ β_in n + 2 := by
    intro v hv
    rcases List.mem_ofFn.mp hv with ⟨i, rfl⟩
    have hi : (x i).natAbs ≤ β_in n := by
      have := hx i
      rw [Int.abs_eq_natAbs] at this
      exact_mod_cast this
    have hsz : (x i).natAbs.size ≤ (x i).natAbs := Nat.size_le_self _
    have hlen : (encIntBin (x i)).length ≤ (x i).natAbs.size + 1 := by
      simp only [encIntBin_apply, List.length_cons, Nat.size_eq_bits_len]
      omega
    omega
  simpa only [List.length_ofFn, B] using length_encList_le encIntBin (β_in n + 2) (List.ofFn x) hel

/-- **Master `BooleanSearch` SIS collision-avoidance engine**: under `ExponentialSISHardness P`,
no `o(2^n)`-time adversary producing bounded vectors `x ∈ [-β_in, β_in]^m` can cause a colliding
candidate `y ∈ Cand n` (`x ≠ y mod q`, `A x = A y mod q`) to exist with non-negligible probability,
provided every candidate in `Cand n` admits an `o(n)`-bit polynomial-time encoding whose difference
from `x` satisfies `‖x - y‖₂ ≤ P.β n`. -/
theorem sis_no_encoded_collision
    (hP : IsPolySISParams P)
    (hSIS : ExponentialSISHardness P)
    (hm_comp : ComputableInPolyTime P.m encUnary encUnary)
    (hq_comp : ComputableInPolyTime P.q encUnary encNat)
    (hβ_comp : ComputableInPolyTime P.β encUnary encNat)
    {β_in : ℕ → ℕ} (hβ_in_poly : PolynomiallyBounded β_in)
    (Gen : (n : ℕ) → Matrix (Fin (P.n n)) (Fin (P.m n)) (ZMod (P.q n)) →
      ProbComp (Fin (P.m n) → ℤ))
    (hGen_bound : ∀ n A x, x ∈ (ProbComp.eval (Gen n A)).support → InEntryBound (β_in n) x)
    {t_adv : ℕ → ℕ} (ht_adv : IsSubexpStep t_adv)
    (hGen_time : ComputesInTimeOn P.encInput encBits (fun x ↦ t_adv x.secParam)
      (fun x ↦ SIS.encodeVec <$> Gen x.secParam x.matrix))
    (Cand : (n : ℕ) → Set (Fin (P.m n) → ℤ))
    (width : ℕ → ℕ)
    (hwidth_comp : ComputableInPolyTime width encUnary encUnary)
    (hwidth_o : IsLittleOOf width id)
    (decode : P.Input × List Bool → List ℤ)
    (hdec_comp : ComputableInPolyTime decode (encPair P.encInput (encList encBool))
      (encList encIntBin))
    (hCand_enc : ∀ (n : ℕ) (A : Matrix (Fin (P.n n)) (Fin (P.m n)) (ZMod (P.q n)))
      (y : Fin (P.m n) → ℤ), y ∈ Cand n →
      ∃ w : List Bool, w.length = width n ∧
        ∀ j : Fin (P.m n), (decode (⟨n, A⟩, w)).getD j.val 0 = y j)
    (hCand_norm : ∀ (n : ℕ) (x y : Fin (P.m n) → ℤ),
      InEntryBound (β_in n) x → y ∈ Cand n →
      ∑ j : Fin (P.m n), (x j - y j) ^ 2 ≤ (P.β n : ℤ) ^ 2) :
    Negligible fun n ↦ Game.succProbability (ProbComp.eval do
      let A ← ProbComp.uniform (Matrix (Fin (P.n n)) (Fin (P.m n)) (ZMod (P.q n)))
      let x ← Gen n A
      return @decide (∃ y ∈ Cand n,
        (Int.cast ∘ x : Fin (P.m n) → ZMod (P.q n)) ≠ Int.cast ∘ y ∧
        ajtaiHash A x = ajtaiHash A y) (Classical.propDecidable _)) := by
  let C := P.Input × List ℤ
  let encC : C ↪ List Bool := encPair P.encInput (encList encIntBin)
  have htest_poly : ComputableInPolyTime (sisCandTest P decode)
      (BooleanSearch.encTestInput encC) encBool :=
    computableInPolyTime_sisCandTest P hm_comp hq_comp hβ_comp hdec_comp
  obtain ⟨Tt, St, hTt, hSt, htestO⟩ := htest_poly.exists_computableInO
  let ct : NativeCertificate (sisCandTest P decode) (BooleanSearch.encTestInput encC) encBool :=
    ⟨Tt, St, htestO⟩
  have hct_poly : ct.IsPolynomial := ⟨hTt, hSt⟩
  obtain ⟨overhead, workspace, hover_poly, hwork_poly, hsearchO⟩ :=
    BooleanSearch.exists_computableInO ct hct_poly
  let searchFn : C → Option (List Bool) := fun ctx ↦
    BooleanSearch.run (sisCandTest P decode) (ctx, width ctx.1.secParam)
  let postFn : C × Option (List Bool) → List ℤ := fun q ↦
    match q.2 with
    | some w => diffList (P.m q.1.1.secParam) q.1.2 (decode (q.1.1, w))
    | none => List.replicate (P.m q.1.1.secParam) 0
  let extractFn : C → List ℤ := fun ctx ↦ postFn (ctx, searchFn ctx)
  have hprep_search : ComputableInPolyTime (fun ctx : C ↦ (ctx, width ctx.1.secParam))
      encC (encPair encC encUnary) :=
    (ComputableInPolyTime.id' (encIn := encC)).prod
      (hwidth_comp.comp (SISParams.computableInPolyTime_secParam.comp
        (ComputableInPolyTime.fst _ _)))
  have hpost_poly : ComputableInPolyTime postFn (encPair encC BooleanSearch.encResult)
      (encList encIntBin) := by
    have hq := ComputableInPolyTime.id' (encIn := encPair encC BooleanSearch.encResult)
    have hnone : ComputableInPolyTime
        (fun q : C × Option (List Bool) ↦ List.replicate (P.m q.1.1.secParam) (0 : ℤ))
        (encPair encC BooleanSearch.encResult) (encList encIntBin) :=
      ComputableInPolyTime.replicate
        (hm_comp.comp (SISParams.computableInPolyTime_secParam.comp hq.fst'.fst'))
        (ComputableInPolyTime.const (0 : ℤ))
    have hsome : ComputableInPolyTime
        (fun r : (C × Option (List Bool)) × List Bool ↦
          diffList (P.m r.1.1.1.secParam) r.1.1.2 (decode (r.1.1.1, r.2)))
        (encPair (encPair encC BooleanSearch.encResult) (encList encBool)) (encList encIntBin) := by
      have hr := ComputableInPolyTime.id'
        (encIn := encPair (encPair encC BooleanSearch.encResult) (encList encBool))
      have hinp := hr.fst'.fst'.fst'
      have hx := hr.fst'.fst'.snd'
      have hw := hr.snd'
      have hsec := SISParams.computableInPolyTime_secParam.comp hinp
      exact computableInPolyTime_diffList.comp ((hm_comp.comp hsec).prod (hx.prod
        (hdec_comp.comp (hinp.prod hw))))
    have helim := ComputableInPolyTime.optionElimWithInput
      (body := fun (q : C × Option (List Bool)) (w : List Bool) ↦
        diffList (P.m q.1.1.secParam) q.1.2 (decode (q.1.1, w)))
      hq.snd' hnone hsome
    refine helim.of_enc_eq fun r ↦ ?_
    rcases r with ⟨c, o⟩
    cases o <;> rfl
  obtain ⟨Tprep, Sprep, hTprep, hSprep, hprepO⟩ := hprep_search.exists_computableInO
  obtain ⟨Tpost, Spost, hTpost, hSpost, hpostO⟩ := hpost_poly.exists_computableInO
  have hsearch_comp := hsearchO.comp hprepO
  have hidO : ComputableInO (fun ctx : C ↦ ctx) encC encC
      (fun ctx ↦ (encC ctx).length) (fun ctx ↦ (encC ctx).length) :=
    ComputableInO.of_eq fun _ ↦ rfl
  have hpairO := hidO.prod hsearch_comp
  have hextractO := hpostO.comp hpairO
  obtain ⟨c_ext, hextract_ts, _⟩ := hextractO
  obtain ⟨B_in, hB_in_poly, hB_in⟩ := length_encInput_poly P hP
  obtain ⟨B_vec, hB_vec_poly, hB_vec⟩ := length_encVec_poly P hP.m_poly hβ_in_poly
  have hwidth_poly : PolynomiallyBounded width := by
    obtain ⟨cw, dw, hcw⟩ := hwidth_comp.polyBounded_length.exists_le
    refine polynomiallyBounded_iff_le.mpr ⟨cw * 2 ^ dw + 1, dw, fun n ↦ ?_⟩
    have h1 := hcw n
    simp only [encUnary_apply, List.length_replicate] at h1
    have h2 : cw * (n + 1) ^ dw ≤ (cw * 2 ^ dw + 1) * (n + 1) ^ dw := by
      have : cw ≤ cw * 2 ^ dw + 1 := by
        have : 1 ≤ 2 ^ dw := Nat.one_le_pow dw 2 (by omega)
        nlinarith
      exact Nat.mul_le_mul_right _ this
    exact h1.trans h2
  have hC_len : ∀ (inp : P.Input) (x : Fin (P.m inp.secParam) → ℤ),
      InEntryBound (β_in inp.secParam) x →
      (encC (inp, List.ofFn x)).length ≤ 2 * B_in inp.secParam + 2 + B_vec inp.secParam := by
    intro inp x hx
    dsimp only [encC]
    rw [encPair_apply, List.length_append, length_frame]
    dsimp only
    have h1 := hB_in inp
    have h2 := hB_vec inp.secParam x hx
    omega
  let B_ctx : ℕ → ℕ := fun n ↦ 2 * B_in n + 2 + B_vec n
  have hB_ctx_poly : PolynomiallyBounded B_ctx :=
    (((PolynomiallyBounded.const 2).mul hB_in_poly).add (.const 2)).add hB_vec_poly
  have hB_pair_len : ∀ (inp : P.Input) (x : Fin (P.m inp.secParam) → ℤ),
      InEntryBound (β_in inp.secParam) x →
      (encPair encC encUnary ((inp, List.ofFn x), width inp.secParam)).length ≤
        2 * B_ctx inp.secParam + 2 + width inp.secParam := by
    intro inp x hx
    rw [encPair_apply, List.length_append, length_frame, encUnary_apply, List.length_replicate]
    have h1 := hC_len inp x hx
    dsimp only [B_ctx]
    omega
  have hB_res_len : ∀ (ctx : C),
      (BooleanSearch.encResult (searchFn ctx)).length ≤ 3 * width ctx.1.secParam + 2 := by
    intro ctx
    cases h : searchFn ctx with
    | none => simp [BooleanSearch.encResult, encOption]
    | some w =>
      have hwlen : w.length = width ctx.1.secParam := (BooleanSearch.run_some _ _ h).1
      simp only [BooleanSearch.encResult, encOption_some, List.length_cons]
      rw [length_encList]
      have hlen3 : ∀ l : List Bool,
          (l.map fun a ↦ 2 * (encBool a).length + 1).sum = 3 * l.length := by
        intro l
        induction l with
        | nil => simp
        | cons b bs ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
          have h1 : (encBool b).length = 1 := rfl
          omega
      rw [hlen3 w, hwlen]
      omega
  have hB_post_len : ∀ (inp : P.Input) (x : Fin (P.m inp.secParam) → ℤ),
      InEntryBound (β_in inp.secParam) x →
      (encPair encC BooleanSearch.encResult
          ((inp, List.ofFn x), searchFn (inp, List.ofFn x))).length ≤
        2 * B_ctx inp.secParam + 2 + (3 * width inp.secParam + 2) := by
    intro inp x hx
    rw [encPair_apply, List.length_append, length_frame]
    have h1 := hC_len inp x hx
    have h2 := hB_res_len (inp, List.ofFn x)
    dsimp only [B_ctx] at h2 ⊢
    omega
  obtain ⟨c1, d1, hTprep_le⟩ := hTprep.exists_le
  obtain ⟨c2, d2, hover_le⟩ := hover_poly.exists_le
  obtain ⟨c3, d3, hTpost_le⟩ := hTpost.exists_le
  let B_search_in : ℕ → ℕ := fun n ↦ 2 * B_ctx n + 2 + width n
  let B_post_in : ℕ → ℕ := fun n ↦ 2 * B_ctx n + 2 + (3 * width n + 2)
  let poly_ext : ℕ → ℕ := fun n ↦
    c_ext * (B_ctx n + c1 * (B_ctx n + 1) ^ d1 + c2 * (B_search_in n + 1) ^ d2 +
      c3 * (B_post_in n + 1) ^ d3 + 10)
  have hpoly_ext : PolynomiallyBounded poly_ext := by
    have hBs : PolynomiallyBounded B_search_in :=
      (((PolynomiallyBounded.const 2).mul hB_ctx_poly).add (.const 2)).add hwidth_poly
    have hBp : PolynomiallyBounded B_post_in :=
      (((PolynomiallyBounded.const 2).mul hB_ctx_poly).add (.const 2)).add
        (((PolynomiallyBounded.const 3).mul hwidth_poly).add (.const 2))
    have h1 : PolynomiallyBounded (fun n ↦ c1 * (B_ctx n + 1) ^ d1) :=
      (PolynomiallyBounded.const c1).mul ((hB_ctx_poly.add (.const 1)).pow d1)
    have h2 : PolynomiallyBounded (fun n ↦ c2 * (B_search_in n + 1) ^ d2) :=
      (PolynomiallyBounded.const c2).mul ((hBs.add (.const 1)).pow d2)
    have h3 : PolynomiallyBounded (fun n ↦ c3 * (B_post_in n + 1) ^ d3) :=
      (PolynomiallyBounded.const c3).mul ((hBp.add (.const 1)).pow d3)
    exact (PolynomiallyBounded.const c_ext).mul
      ((((hB_ctx_poly.add h1).add h2).add h3).add (.const 10))
  -- Build the SIS solver `solver : P.Solver`
  let solver : P.Solver := fun n A ↦ do
    let x ← Gen n A
    let diffL := extractFn (⟨n, A⟩, List.ofFn x)
    return fun j : Fin (P.m n) ↦ diffL.getD j.val 0
  have hGen_list : ComputesInTimeOn P.encInput (encList encIntBin)
      (fun x ↦ t_adv x.secParam) (fun x ↦ List.ofFn <$> Gen x.secParam x.matrix) := by
    rw [computesInTimeOn_iff_encoded]
    simp only [Functor.map_map]
    exact hGen_time
  obtain ⟨ck, dk, hkeep⟩ := computesInTimeOn_keep_input hGen_list
  have hsolver_subexp : SISSubexpSolver P solver := by
    have hmap := hkeep.map hextract_ts
      (tf' := fun inp ↦ (2 ^ width inp.secParam + 1) * poly_ext inp.secParam) (by
        intro inp ctx hctx
        rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hctx
        rcases hctx with ⟨xList, hxList, rfl⟩
        rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hxList
        rcases hxList with ⟨x, hx, rfl⟩
        have hxb : InEntryBound (β_in inp.secParam) x := hGen_bound inp.secParam inp.matrix x hx
        have hc_le : (encC (inp, List.ofFn x)).length ≤ B_ctx inp.secParam := hC_len inp x hxb
        have hs_le : (encPair encC encUnary ((inp, List.ofFn x), width inp.secParam)).length ≤
            B_search_in inp.secParam := hB_pair_len inp x hxb
        have hp_le : (encPair encC BooleanSearch.encResult
            ((inp, List.ofFn x), searchFn (inp, List.ofFn x))).length ≤
            B_post_in inp.secParam := hB_post_len inp x hxb
        have h1 : Tprep (inp, List.ofFn x) ≤ c1 * (B_ctx inp.secParam + 1) ^ d1 :=
          (hTprep_le _).trans (Nat.mul_le_mul_left c1 (Nat.pow_le_pow_left (by omega) d1))
        have h2 : overhead ((inp, List.ofFn x), width inp.secParam) ≤
            c2 * (B_search_in inp.secParam + 1) ^ d2 :=
          (hover_le _).trans (Nat.mul_le_mul_left c2 (Nat.pow_le_pow_left (by omega) d2))
        have h3 : Tpost ((inp, List.ofFn x), searchFn (inp, List.ofFn x)) ≤
            c3 * (B_post_in inp.secParam + 1) ^ d3 :=
          (hTpost_le _).trans (Nat.mul_le_mul_left c3 (Nat.pow_le_pow_left (by omega) d3))
        have hpow1 : 1 ≤ 2 ^ width inp.secParam + 1 := Nat.succ_pos _
        dsimp only [poly_ext]
        have hmul_le : ∀ a b, a ≤ b → c_ext * a ≤ (2 ^ width inp.secParam + 1) * (c_ext * b) := by
          intro a b hab
          calc c_ext * a ≤ c_ext * b := Nat.mul_le_mul_left c_ext hab
            _ = 1 * (c_ext * b) := (Nat.one_mul _).symm
            _ ≤ (2 ^ width inp.secParam + 1) * (c_ext * b) := Nat.mul_le_mul_right _ hpow1
        have hinner :
            (encC (inp, List.ofFn x)).length +
              (Tprep (inp, List.ofFn x) +
                (2 ^ width inp.secParam + 1) * overhead ((inp, List.ofFn x), width inp.secParam)) +
              Tpost ((inp, List.ofFn x), searchFn (inp, List.ofFn x)) + 1 ≤
            (2 ^ width inp.secParam + 1) *
              (B_ctx inp.secParam + c1 * (B_ctx inp.secParam + 1) ^ d1 +
                c2 * (B_search_in inp.secParam + 1) ^ d2 +
                c3 * (B_post_in inp.secParam + 1) ^ d3 + 10) := by
          have ha : (encC (inp, List.ofFn x)).length + Tprep (inp, List.ofFn x) +
              Tpost ((inp, List.ofFn x), searchFn (inp, List.ofFn x)) + 1 ≤
              (2 ^ width inp.secParam + 1) *
                (B_ctx inp.secParam + c1 * (B_ctx inp.secParam + 1) ^ d1 +
                  c3 * (B_post_in inp.secParam + 1) ^ d3 + 10) := by
            have hsum : (encC (inp, List.ofFn x)).length + Tprep (inp, List.ofFn x) +
                Tpost ((inp, List.ofFn x), searchFn (inp, List.ofFn x)) + 1 ≤
                B_ctx inp.secParam + c1 * (B_ctx inp.secParam + 1) ^ d1 +
                  c3 * (B_post_in inp.secParam + 1) ^ d3 + 10 := by omega
            calc _ ≤ 1 * (B_ctx inp.secParam + c1 * (B_ctx inp.secParam + 1) ^ d1 +
                    c3 * (B_post_in inp.secParam + 1) ^ d3 + 10) := by simpa using hsum
              _ ≤ _ := Nat.mul_le_mul_right _ hpow1
          have hb : (2 ^ width inp.secParam + 1) *
                overhead ((inp, List.ofFn x), width inp.secParam) ≤
              (2 ^ width inp.secParam + 1) * (c2 * (B_search_in inp.secParam + 1) ^ d2) :=
            Nat.mul_le_mul_left _ h2
          nlinarith
        calc c_ext * ((encC (inp, List.ofFn x)).length +
              (Tprep (inp, List.ofFn x) +
                (2 ^ width inp.secParam + 1) * overhead ((inp, List.ofFn x), width inp.secParam)) +
              Tpost ((inp, List.ofFn x), searchFn (inp, List.ofFn x)) + 1)
            ≤ c_ext * ((2 ^ width inp.secParam + 1) *
                (B_ctx inp.secParam + c1 * (B_ctx inp.secParam + 1) ^ d1 +
                  c2 * (B_search_in inp.secParam + 1) ^ d2 +
                  c3 * (B_post_in inp.secParam + 1) ^ d3 + 10)) :=
              Nat.mul_le_mul_left c_ext hinner
          _ = (2 ^ width inp.secParam + 1) *
                (c_ext * (B_ctx inp.secParam + c1 * (B_ctx inp.secParam + 1) ^ d1 +
                  c2 * (B_search_in inp.secParam + 1) ^ d2 +
                  c3 * (B_post_in inp.secParam + 1) ^ d3 + 10)) := by ring)
    let t_total : ℕ → ℕ := fun n ↦
      2 * (ck * (B_in n + 1) ^ dk + t_adv n) + (2 ^ width n + 1) * poly_ext n + 4
    have ht_total : IsSubexpStep t_total := by
      have hpoly1 : IsSubexpStep (fun n ↦ ck * (B_in n + 1) ^ dk) := by
        have hpb : PolynomiallyBounded (fun n ↦ ck * (B_in n + 1) ^ dk) :=
          (PolynomiallyBounded.const ck).mul ((hB_in_poly.add (.const 1)).pow dk)
        have h0 : IsLittleOOf (fun _ ↦ 0) id := fun c hc ↦
          Eventually.of_forall fun n ↦ by simp only [CharP.cast_eq_zero]; positivity
        refine isLittleOOf_mono (Eventually.of_forall fun n ↦ ?_)
          (isSubexpStep_two_pow_mul_poly h0 hpb)
        simp
        omega
      have hpart1 := isLittleOOf_const_mul 2 (isLittleOOf_add hpoly1 ht_adv)
      have hpart2 := isSubexpStep_two_pow_mul_poly hwidth_o hpoly_ext
      have h2tend : Tendsto (fun n : ℕ ↦ ((2 ^ n : ℕ) : ℝ)) atTop atTop := by
        simpa using tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)
      exact isLittleOOf_const_add 4 h2tend (isLittleOOf_add hpart1 hpart2)
    refine ⟨t_total, ht_total, ?_⟩
    have hmono : ComputesInTimeOn P.encInput (encList encIntBin) (fun inp ↦ t_total inp.secParam)
        (fun a ↦ extractFn <$> (fun b ↦ (a, b)) <$> List.ofFn <$> Gen a.secParam a.matrix) :=
      hmap.mono fun inp ↦ by
        have hlen := hB_in inp
        have hpow : (P.encInput inp).length + 1 ≤ B_in inp.secParam + 1 := by omega
        have h1 : ck * ((P.encInput inp).length + 1) ^ dk ≤ ck * (B_in inp.secParam + 1) ^ dk :=
          Nat.mul_le_mul_left ck (Nat.pow_le_pow_left hpow dk)
        dsimp only [t_total]
        omega
    rw [computesInTimeOn_iff_encoded] at hmono
    refine hmono.congr fun inp ↦ ?_
    simp only [solver, SIS.encodeVec, bind_pure_comp, Functor.map_map, ProbComp.eval_map]
    congr 1
    funext x
    congr 1
    have hlen_ext : (extractFn (inp, List.ofFn x)).length = P.m inp.secParam := by
      dsimp only [extractFn, postFn]
      cases h : searchFn (inp, List.ofFn x) <;> simp [diffList]
    apply List.ext_getElem (by simp [hlen_ext])
    intro i hi₁ hi₂
    simp only [List.getElem_ofFn]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  -- Bound collision probability by `sisEll2Advantage` of `solver`
  refine negligible_of_le (hSIS solver hsolver_subexp) fun n ↦ ?_
  refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
  simp only [sisEll2Experiment, solver, bind_assoc, ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_apply_mono_on_support _ _ fun A _ ↦
    PMF.bind_apply_mono_on_support _ _ fun x hx ↦ ?_
  by_cases hcoll : ∃ y ∈ Cand n,
      (Int.cast ∘ x : Fin (P.m n) → ZMod (P.q n)) ≠ Int.cast ∘ y ∧
      ajtaiHash A x = ajtaiHash A y
  · rcases hcoll with ⟨y, hyCand, hneMod, hhash⟩
    have hxb : InEntryBound (β_in n) x := hGen_bound n A x hx
    obtain ⟨w, hwlen, hwdec⟩ := hCand_enc n A y hyCand
    have hne : x ≠ y := fun hxy ↦ hneMod (by rw [hxy])
    have hker : InKernelLattice A (x - y) := by
      change ajtaiHash A (x - y) = 0
      rw [ajtaiHash_sub, hhash, sub_self]
    have hnorm : ∑ j : Fin (P.m n), (x j - y j) ^ 2 ≤ (P.β n : ℤ) ^ 2 :=
      hCand_norm n x y hxb hyCand
    have htest_true : sisCandTest P decode ((⟨n, A⟩, List.ofFn x), w) = true := by
      rw [sisCandTest_iff]
      have hfn : (fun j : Fin (P.m n) ↦ (decode (⟨n, A⟩, w)).getD j.val 0) = y :=
        funext hwdec
      rw [hfn, SIS.isEll2Solution_nat_iff]
      exact ⟨sub_ne_zero.mpr hne, hnorm, hker⟩
    have hne_none : searchFn (⟨n, A⟩, List.ofFn x) ≠ none :=
      (BooleanSearch.run_ne_none_iff _ _).mpr ⟨w, hwlen, htest_true⟩
    obtain ⟨w', hw'⟩ := Option.ne_none_iff_exists'.mp hne_none
    have hw'_test : sisCandTest P decode ((⟨n, A⟩, List.ofFn x), w') = true :=
      (BooleanSearch.run_some _ _ hw').2
    have hsol : SIS.IsEll2Solution A (P.β n : ℝ)
        (fun j : Fin (P.m n) ↦ (extractFn (⟨n, A⟩, List.ofFn x)).getD j.val 0) := by
      have hsol' := (sisCandTest_iff P ⟨n, A⟩ x w').mp hw'_test
      have heq : (fun j : Fin (P.m n) ↦ (extractFn (⟨n, A⟩, List.ofFn x)).getD j.val 0) =
          x - fun j : Fin (P.m n) ↦ (decode (⟨n, A⟩, w')).getD j.val 0 := by
        funext j
        dsimp only [extractFn, postFn]
        rw [hw']
        dsimp only
        rw [diffList_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        simp [j.isLt]
      rwa [heq]
    simp only [PMF.pure_bind, PMF.pure_apply]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      exact h2 (by symm; simp only [decide_eq_true_eq]; exact hsol)
    · exact zero_le
    · exact le_rfl
  · simp [hcoll]

end MasterEngine

end Papers.arxiv_2307_03529

