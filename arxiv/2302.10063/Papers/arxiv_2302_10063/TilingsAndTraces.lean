/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryn Davies, Lorenzo Morini, "Super band
   gaps and periodic approximants of generalised Fibonacci tilings", arXiv:2302.10063 (v1),
   https://arxiv.org/abs/2302.10063. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Trace.UnimodularTrace.ChebyshevPower
public import PaperLib.LinearAlgebra.Trace.UnimodularTrace.TraceMap
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Generalised Fibonacci Tilings, Floquet–Bloch Dispersion, and Trace Maps

Formalization of Section 2 of Bryn Davies and Lorenzo Morini,
*Super band gaps and periodic approximants of generalised Fibonacci tilings*
(`arXiv:2302.10063v1`, `main.tex`), under standard Lean axioms:

1. **Substitution words, generalised Fibonacci numbers, and limiting ratios**: reuses
   `List.genFibSubst`, `List.genFibWord`, `Nat.genFib`, `Nat.genFibLimitRatio`, and
   `Nat.tendsto_genFib_div_atTop` from `PaperLib.LinearAlgebra.UnimodularTrace.TraceMap`,
   recording the explicit third-step word `genFibWord_three_eq` and the classical golden, silver,
   bronze, copper, and nickel mean limiting ratios.
2. **Frequency-dependent transfer matrices and state propagation**: defines `transferCell`,
   `traceSeq`, and `auxTraceSeq` for frequency-dependent `SL(2, ℝ)` generators `T_A, T_B`,
   together with word propagation `propagateWord` and its unit-cell transfer realization
   `propagateWord_genFibWord`.
3. **Floquet–Bloch dispersion relation**: embeds `SL(2, ℝ)` into `Matrix (Fin 2) (Fin 2) ℂ` via
   `complexTransfer`, proves the characteristic determinant formula
   `det_complexTransfer_sub_smul_one`, the dispersion equivalence `blochMode_dispersion_iff`,
   and the sharp trace-dichotomy theorems `exists_real_blochMode_iff_abs_trace_le_two` and
   `bandGap_iff_no_real_blochMode`.
4. **Super band gaps, estimator `H_n`, and coupled trace map**: defines `superBandGap`
   (`\mathcal{S}_N`) and `superBandGapEstimator` (`H_n`), exposes the coupled Kolář–Ali trace
   map and its precious, silver, golden, and metal mean specializations in
   `Polynomial.Chebyshev.S` (`d_k`) indexing, and supplies the concrete `SL(2, ℝ)`
   dispersion-and-gap witness `sl2_dispersion_gap_witness`.

## Main declarations

* **Section 2.1**: `Papers.arxiv_2302_10063.genFibWord_three_eq`,
  `Papers.arxiv_2302_10063.goldenRatio_value`, `Papers.arxiv_2302_10063.silverRatio_value`,
  `Papers.arxiv_2302_10063.bronzeRatio_value`, `Papers.arxiv_2302_10063.copperRatio_value`,
  `Papers.arxiv_2302_10063.nickelRatio_value`.
* **Section 2.2**: `Papers.arxiv_2302_10063.transferCell`,
  `Papers.arxiv_2302_10063.transferCell_def`, `Papers.arxiv_2302_10063.transferCell_zero`,
  `Papers.arxiv_2302_10063.transferCell_one`, `Papers.arxiv_2302_10063.transferCell_add_two`,
  `Papers.arxiv_2302_10063.traceSeq`, `Papers.arxiv_2302_10063.traceSeq_def`,
  `Papers.arxiv_2302_10063.traceSeq_eq_trace_transferCell`,
  `Papers.arxiv_2302_10063.traceSeq_zero`, `Papers.arxiv_2302_10063.traceSeq_one`,
  `Papers.arxiv_2302_10063.auxTraceSeq`, `Papers.arxiv_2302_10063.auxTraceSeq_def`,
  `Papers.arxiv_2302_10063.auxTraceSeq_add_two`, `Papers.arxiv_2302_10063.auxTraceSeq_two`,
  `Papers.arxiv_2302_10063.propagateWord`, `Papers.arxiv_2302_10063.propagateWord_def`,
  `Papers.arxiv_2302_10063.propagateWord_nil`, `Papers.arxiv_2302_10063.propagateWord_cons`,
  `Papers.arxiv_2302_10063.propagateWord_append`,
  `Papers.arxiv_2302_10063.propagateWord_eq_evalTransferWord`,
  `Papers.arxiv_2302_10063.propagateWord_genFibWord`.
* **Section 2.3**: `Papers.arxiv_2302_10063.complexTransfer`,
  `Papers.arxiv_2302_10063.complexTransfer_def`,
  `Papers.arxiv_2302_10063.complexTransfer_apply`,
  `Papers.arxiv_2302_10063.trace_complexTransfer`,
  `Papers.arxiv_2302_10063.det_complexTransfer`,
  `Papers.arxiv_2302_10063.det_complexTransfer_sub_smul_one`,
  `Papers.arxiv_2302_10063.blochMode_dispersion_iff`,
  `Papers.arxiv_2302_10063.exists_real_blochMode_iff_abs_trace_le_two`,
  `Papers.arxiv_2302_10063.bandGap_iff_no_real_blochMode`.
* **Section 2.4**: `Papers.arxiv_2302_10063.superBandGap`,
  `Papers.arxiv_2302_10063.superBandGap_def`,
  `Papers.arxiv_2302_10063.mem_superBandGap_iff`,
  `Papers.arxiv_2302_10063.superBandGap_mono`,
  `Papers.arxiv_2302_10063.superBandGapEstimator`,
  `Papers.arxiv_2302_10063.superBandGapEstimator_def`,
  `Papers.arxiv_2302_10063.superBandGapEstimator_nonneg`,
  `Papers.arxiv_2302_10063.traceSeq_add_two`,
  `Papers.arxiv_2302_10063.auxTraceSeq_add_three`,
  `Papers.arxiv_2302_10063.traceSeq_precious_add_two`,
  `Papers.arxiv_2302_10063.auxTraceSeq_precious_add_three`,
  `Papers.arxiv_2302_10063.auxTraceSeq_precious_add_three_eq`,
  `Papers.arxiv_2302_10063.traceSeq_silver_add_two`,
  `Papers.arxiv_2302_10063.auxTraceSeq_silver_add_three`,
  `Papers.arxiv_2302_10063.auxTraceSeq_golden_eq_trace`,
  `Papers.arxiv_2302_10063.traceSeq_golden_add_three`,
  `Papers.arxiv_2302_10063.traceSeq_metal_add_three`,
  `Papers.arxiv_2302_10063.sl2_dispersion_gap_witness`.

## Source correspondence

Corresponds to `main.tex`, Section `\label{gentheory}` (L96–162):
* `\eqref{eq:tiling}` (L100–103): `List.genFibSubst`, `List.genFibWord`,
  `List.genFibWord_add_two`, `Papers.arxiv_2302_10063.genFibWord_three_eq`.
* `\eqref{eq:Fibonaccinumbers}` (L104–106): `Nat.genFib`, `Nat.genFib_add_two`,
  `List.length_genFibWord`.
* `\eqref{def:sigma}` (L107–111): `Nat.genFibLimitRatio`, `Nat.tendsto_genFib_div_atTop`,
  `Papers.arxiv_2302_10063.goldenRatio_value`, `Papers.arxiv_2302_10063.silverRatio_value`,
  `Papers.arxiv_2302_10063.bronzeRatio_value`, `Papers.arxiv_2302_10063.copperRatio_value`,
  `Papers.arxiv_2302_10063.nickelRatio_value`.
* `\eqref{uFngen}` (L114–123): `Papers.arxiv_2302_10063.transferCell`,
  `Papers.arxiv_2302_10063.transferCell_add_two`, `Papers.arxiv_2302_10063.propagateWord`,
  `Papers.arxiv_2302_10063.propagateWord_eq_evalTransferWord`,
  `Papers.arxiv_2302_10063.propagateWord_genFibWord`.
* `\eqref{dispersion}` (L124–128): `Papers.arxiv_2302_10063.complexTransfer`,
  `Papers.arxiv_2302_10063.det_complexTransfer_sub_smul_one`,
  `Papers.arxiv_2302_10063.blochMode_dispersion_iff`,
  `Papers.arxiv_2302_10063.exists_real_blochMode_iff_abs_trace_le_two`,
  `Papers.arxiv_2302_10063.bandGap_iff_no_real_blochMode`,
  `Papers.arxiv_2302_10063.sl2_dispersion_gap_witness`.
* `\eqref{eq:S_N}` (L130–137): `Papers.arxiv_2302_10063.traceSeq`,
  `Papers.arxiv_2302_10063.superBandGap`, `Papers.arxiv_2302_10063.superBandGap_mono`.
* `\eqref{defn:tn}`, `\eqref{defn:dk}`, `\eqref{rec:general}` (L140–155):
  `Papers.arxiv_2302_10063.auxTraceSeq`, `Polynomial.Chebyshev.S`,
  `Papers.arxiv_2302_10063.traceSeq_add_two`,
  `Papers.arxiv_2302_10063.auxTraceSeq_add_three`,
  `Papers.arxiv_2302_10063.traceSeq_precious_add_two`,
  `Papers.arxiv_2302_10063.auxTraceSeq_precious_add_three`,
  `Papers.arxiv_2302_10063.auxTraceSeq_precious_add_three_eq`,
  `Papers.arxiv_2302_10063.traceSeq_silver_add_two`,
  `Papers.arxiv_2302_10063.auxTraceSeq_silver_add_three`,
  `Papers.arxiv_2302_10063.auxTraceSeq_golden_eq_trace`,
  `Papers.arxiv_2302_10063.traceSeq_golden_add_three`,
  `Papers.arxiv_2302_10063.traceSeq_metal_add_three`.
* `\eqref{eq:Hdefn}` (L157–160): `Papers.arxiv_2302_10063.superBandGapEstimator`,
  `Papers.arxiv_2302_10063.superBandGapEstimator_nonneg`.

## Formalization Notes

None.
-/

@[expose] public section

/-- Compatibility alias for `PaperLib.Matrix.IsPosCheckerboard` supporting dot notation. -/
abbrev _root_.Matrix.IsPosCheckerboard {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (A : Matrix (Fin 2) (Fin 2) R) : Prop :=
  PaperLib.Matrix.IsPosCheckerboard A

/-- Compatibility alias for `PaperLib.Matrix.IsNegCheckerboard` supporting dot notation. -/
abbrev _root_.Matrix.IsNegCheckerboard {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (A : Matrix (Fin 2) (Fin 2) R) : Prop :=
  PaperLib.Matrix.IsNegCheckerboard A

namespace Papers.arxiv_2302_10063

open PaperLib
open scoped Matrix MatrixGroups

/-! ### 1. Substitution Words, Generalised Fibonacci Numbers, and Limiting Ratios -/

section WordsAndRatios

/-- Explicit expansion of the third generalised Fibonacci word `(A^m B^l)^m A^l`. -/
theorem genFibWord_three_eq (m l : ℕ) :
    List.genFibWord m l 3 =
      (List.replicate m (List.replicate m true ++ List.replicate l false)).flatten ++
        List.replicate l true := by
  rw [List.genFibWord_add_two m l 1, List.genFibWord_two, List.genFibWord_one,
    List.flatten_replicate_singleton]

/-- The golden mean limiting ratio `σ(1, 1) = (1 + √5) / 2`. -/
theorem goldenRatio_value : Nat.genFibLimitRatio 1 1 = (1 + Real.sqrt 5) / 2 := by
  rw [Nat.genFibLimitRatio_def]
  norm_num

/-- The silver mean limiting ratio `σ(2, 1) = 1 + √2`. -/
theorem silverRatio_value : Nat.genFibLimitRatio 2 1 = 1 + Real.sqrt 2 := by
  rw [Nat.genFibLimitRatio_def]
  norm_num
  rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]
  ring

/-- The bronze mean limiting ratio `σ(3, 1) = (3 + √13) / 2`. -/
theorem bronzeRatio_value : Nat.genFibLimitRatio 3 1 = (3 + Real.sqrt 13) / 2 := by
  rw [Nat.genFibLimitRatio_def]
  norm_num

/-- The copper mean limiting ratio `σ(1, 2) = 2`. -/
theorem copperRatio_value : Nat.genFibLimitRatio 1 2 = 2 := by
  rw [Nat.genFibLimitRatio_def]
  rw [show ((1 : ℕ) : ℝ) ^ 2 + 4 * ((2 : ℕ) : ℝ) = 3 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- The nickel mean limiting ratio `σ(1, 3) = (1 + √13) / 2`. -/
theorem nickelRatio_value : Nat.genFibLimitRatio 1 3 = (1 + Real.sqrt 13) / 2 := by
  rw [Nat.genFibLimitRatio_def]
  norm_num

end WordsAndRatios

/-! ### 2. Frequency-Dependent Transfer Matrices and State Propagation -/

section TransferAndPropagation

/-- Frequency-dependent `SL(2, ℝ)` transfer matrix `T_n(ω)` associated with the `n`-th
generalised Fibonacci tiling `List.genFibWord m l n`. -/
def transferCell (m l : ℕ) (T_A T_B : ℝ → SL(2, ℝ)) (n : ℕ) (ω : ℝ) : SL(2, ℝ) :=
  Matrix.SpecialLinearGroup.genFibTransfer m l (T_A ω) (T_B ω) n

/-- Definitional expansion of `transferCell`. -/
theorem transferCell_def (m l : ℕ) (T_A T_B : ℝ → SL(2, ℝ)) (n : ℕ) (ω : ℝ) :
    transferCell m l T_A T_B n ω =
      Matrix.SpecialLinearGroup.genFibTransfer m l (T_A ω) (T_B ω) n :=
  rfl

/-- At `n = 0`, `transferCell m l T_A T_B 0 ω = T_B ω`. -/
@[simp, grind =]
theorem transferCell_zero (m l : ℕ) (T_A T_B : ℝ → SL(2, ℝ)) (ω : ℝ) :
    transferCell m l T_A T_B 0 ω = T_B ω := by
  rw [transferCell_def, Matrix.SpecialLinearGroup.genFibTransfer_zero]

/-- At `n = 1`, `transferCell m l T_A T_B 1 ω = T_A ω`. -/
@[simp, grind =]
theorem transferCell_one (m l : ℕ) (T_A T_B : ℝ → SL(2, ℝ)) (ω : ℝ) :
    transferCell m l T_A T_B 1 ω = T_A ω := by
  rw [transferCell_def, Matrix.SpecialLinearGroup.genFibTransfer_one]

/-- Contravariant matrix recurrence `T_{n+2}(ω) = T_n(ω)^l * T_{n+1}(ω)^m`. -/
theorem transferCell_add_two (m l : ℕ) (T_A T_B : ℝ → SL(2, ℝ)) (n : ℕ) (ω : ℝ) :
    transferCell m l T_A T_B (n + 2) ω =
      transferCell m l T_A T_B n ω ^ l * transferCell m l T_A T_B (n + 1) ω ^ m := by
  rw [transferCell_def, Matrix.SpecialLinearGroup.genFibTransfer_add_two]
  rfl

/-- Frequency-dependent trace sequence `x_n(ω) = \mathrm{tr}(T_n(ω))`. -/
def traceSeq (m l : ℕ) (T_A T_B : ℝ → SL(2, ℝ)) (n : ℕ) (ω : ℝ) : ℝ :=
  Matrix.SpecialLinearGroup.genFibTrace m l (T_A ω) (T_B ω) n

/-- Definitional expansion of `traceSeq`. -/
theorem traceSeq_def (m l : ℕ) (T_A T_B : ℝ → SL(2, ℝ)) (n : ℕ) (ω : ℝ) :
    traceSeq m l T_A T_B n ω =
      Matrix.SpecialLinearGroup.genFibTrace m l (T_A ω) (T_B ω) n :=
  rfl

/-- Characterization of `traceSeq` as the trace of `transferCell`. -/
theorem traceSeq_eq_trace_transferCell (m l : ℕ) (T_A T_B : ℝ → SL(2, ℝ)) (n : ℕ) (ω : ℝ) :
    traceSeq m l T_A T_B n ω =
      ((transferCell m l T_A T_B n ω : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace := by
  rw [traceSeq_def, transferCell_def, Matrix.SpecialLinearGroup.genFibTrace_def]

/-- At `n = 0`, `traceSeq m l T_A T_B 0 ω = \mathrm{tr}(T_B ω)`. -/
@[simp, grind =]
theorem traceSeq_zero (m l : ℕ) (T_A T_B : ℝ → SL(2, ℝ)) (ω : ℝ) :
    traceSeq m l T_A T_B 0 ω = ((T_B ω : Matrix (Fin 2) (Fin 2) ℝ)).trace := by
  rw [traceSeq_def, Matrix.SpecialLinearGroup.genFibTrace_zero]

/-- At `n = 1`, `traceSeq m l T_A T_B 1 ω = \mathrm{tr}(T_A ω)`. -/
@[simp, grind =]
theorem traceSeq_one (m l : ℕ) (T_A T_B : ℝ → SL(2, ℝ)) (ω : ℝ) :
    traceSeq m l T_A T_B 1 ω = ((T_A ω : Matrix (Fin 2) (Fin 2) ℝ)).trace := by
  rw [traceSeq_def, Matrix.SpecialLinearGroup.genFibTrace_one]

/-- Frequency-dependent auxiliary trace sequence `t_n(ω) = \mathrm{tr}(T_{n-2}(ω) T_{n-1}(ω))`,
intended for `2 ≤ n` (values at `n < 2` inherit totalized index defaults). -/
def auxTraceSeq (m l : ℕ) (T_A T_B : ℝ → SL(2, ℝ)) (n : ℕ) (ω : ℝ) : ℝ :=
  Matrix.SpecialLinearGroup.genFibAuxTrace m l (T_A ω) (T_B ω) n

/-- Definitional expansion of `auxTraceSeq`. -/
theorem auxTraceSeq_def (m l : ℕ) (T_A T_B : ℝ → SL(2, ℝ)) (n : ℕ) (ω : ℝ) :
    auxTraceSeq m l T_A T_B n ω =
      Matrix.SpecialLinearGroup.genFibAuxTrace m l (T_A ω) (T_B ω) n :=
  rfl

/-- Un-truncated formula for `auxTraceSeq` at `n + 2`: `\mathrm{tr}(T_n(ω) T_{n+1}(ω))`. -/
theorem auxTraceSeq_add_two (m l : ℕ) (T_A T_B : ℝ → SL(2, ℝ)) (n : ℕ) (ω : ℝ) :
    auxTraceSeq m l T_A T_B (n + 2) ω =
      ((transferCell m l T_A T_B n ω *
          transferCell m l T_A T_B (n + 1) ω : SL(2, ℝ)) :
        Matrix (Fin 2) (Fin 2) ℝ).trace := by
  rw [auxTraceSeq_def, Matrix.SpecialLinearGroup.genFibAuxTrace_add_two]
  rfl

/-- At `n = 2`, `auxTraceSeq m l T_A T_B 2 ω = \mathrm{tr}(T_B ω * T_A ω)`. -/
@[simp, grind =]
theorem auxTraceSeq_two (m l : ℕ) (T_A T_B : ℝ → SL(2, ℝ)) (ω : ℝ) :
    auxTraceSeq m l T_A T_B 2 ω =
      ((T_B ω * T_A ω : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace := by
  rw [auxTraceSeq_def, Matrix.SpecialLinearGroup.genFibAuxTrace_two]

/-- Propagate an initial state vector `u₀ : Fin 2 → ℝ` along a binary word `w : List Bool`
(`true` = `A`, `false` = `B`) by left multiplication by `T_A` or `T_B` at each letter. -/
def propagateWord (T_A T_B : Matrix (Fin 2) (Fin 2) ℝ) (w : List Bool)
    (u₀ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  w.foldl (fun u b ↦ (if b then T_A else T_B) *ᵥ u) u₀

/-- Definitional expansion of `propagateWord`. -/
theorem propagateWord_def (T_A T_B : Matrix (Fin 2) (Fin 2) ℝ) (w : List Bool)
    (u₀ : Fin 2 → ℝ) :
    propagateWord T_A T_B w u₀ =
      w.foldl (fun u b ↦ (if b then T_A else T_B) *ᵥ u) u₀ :=
  rfl

/-- Propagating along the empty word leaves the state vector unchanged. -/
@[simp, grind =]
theorem propagateWord_nil (T_A T_B : Matrix (Fin 2) (Fin 2) ℝ) (u₀ : Fin 2 → ℝ) :
    propagateWord T_A T_B [] u₀ = u₀ :=
  rfl

/-- Propagating along `b :: w` applies the step matrix for `b` and then propagates along `w`. -/
@[simp, grind =]
theorem propagateWord_cons (T_A T_B : Matrix (Fin 2) (Fin 2) ℝ) (b : Bool)
    (w : List Bool) (u₀ : Fin 2 → ℝ) :
    propagateWord T_A T_B (b :: w) u₀ =
      propagateWord T_A T_B w ((if b then T_A else T_B) *ᵥ u₀) :=
  rfl

/-- Propagating along `u ++ v` composes propagation along `u` followed by `v`. -/
@[simp, grind =]
theorem propagateWord_append (T_A T_B : Matrix (Fin 2) (Fin 2) ℝ)
    (u v : List Bool) (u₀ : Fin 2 → ℝ) :
    propagateWord T_A T_B (u ++ v) u₀ =
      propagateWord T_A T_B v (propagateWord T_A T_B u u₀) := by
  simp [propagateWord_def, List.foldl_append]

/-- Word propagation coincides with multiplication by the contravariant word transfer matrix
`evalTransferWord T_A T_B w`. -/
theorem propagateWord_eq_evalTransferWord (T_A T_B : SL(2, ℝ)) (w : List Bool)
    (u₀ : Fin 2 → ℝ) :
    propagateWord (T_A : Matrix (Fin 2) (Fin 2) ℝ) (T_B : Matrix (Fin 2) (Fin 2) ℝ) w u₀ =
      (Matrix.SpecialLinearGroup.evalTransferWord T_A T_B w :
        Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u₀ := by
  induction w generalizing u₀ with
  | nil => simp
  | cons b w ih =>
    rw [propagateWord_cons, ih, Matrix.mulVec_mulVec]
    have hcons : b :: w = [b] ++ w := rfl
    rw [hcons, Matrix.SpecialLinearGroup.evalTransferWord_append,
      Matrix.SpecialLinearGroup.coe_mul]
    cases b <;> simp

/-- State propagation across the `n`-th generalised Fibonacci unit cell (`u_{F_n} = T_n(ω) u_0`). -/
theorem propagateWord_genFibWord (m l : ℕ) (T_A T_B : ℝ → SL(2, ℝ))
    (n : ℕ) (ω : ℝ) (u₀ : Fin 2 → ℝ) :
    propagateWord (T_A ω : Matrix (Fin 2) (Fin 2) ℝ) (T_B ω : Matrix (Fin 2) (Fin 2) ℝ)
        (List.genFibWord m l n) u₀ =
      (transferCell m l T_A T_B n ω : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u₀ := by
  rw [propagateWord_eq_evalTransferWord, transferCell_def,
    Matrix.SpecialLinearGroup.genFibTransfer_def]

end TransferAndPropagation

/-! ### 3. Floquet–Bloch Dispersion Relation -/

section DispersionRelation

/-- Complexification of a real `SL(2, ℝ)` transfer matrix via `Complex.ofRealHom`. -/
def complexTransfer (T : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℂ :=
  (T : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofRealHom

/-- Definitional expansion of `complexTransfer`. -/
theorem complexTransfer_def (T : SL(2, ℝ)) :
    complexTransfer T = (T : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofRealHom :=
  rfl

/-- Entries of `complexTransfer T` are the coerced real entries of `T`. -/
@[simp, grind =]
theorem complexTransfer_apply (T : SL(2, ℝ)) (i j : Fin 2) :
    complexTransfer T i j = ((T : Matrix (Fin 2) (Fin 2) ℝ) i j : ℂ) :=
  rfl

/-- The trace of `complexTransfer T` equals the coerced real trace of `T`. -/
@[simp, grind =]
theorem trace_complexTransfer (T : SL(2, ℝ)) :
    (complexTransfer T).trace = ((T : Matrix (Fin 2) (Fin 2) ℝ).trace : ℂ) := by
  rw [complexTransfer_def]
  exact (AddMonoidHom.map_trace Complex.ofRealHom (T : Matrix (Fin 2) (Fin 2) ℝ)).symm

/-- Every complexified `SL(2, ℝ)` transfer matrix has determinant `1`. -/
@[simp, grind =]
theorem det_complexTransfer (T : SL(2, ℝ)) :
    (complexTransfer T).det = 1 := by
  rw [complexTransfer_def]
  have h := Complex.ofRealHom.map_det (T : Matrix (Fin 2) (Fin 2) ℝ)
  rw [T.det_coe, map_one] at h
  exact h.symm

/-- Characteristic determinant identity `\det(T - z I) = z^2 - \mathrm{tr}(T) z + 1` for a
complexified `SL(2, ℝ)` transfer matrix. -/
theorem det_complexTransfer_sub_smul_one (T : SL(2, ℝ)) (z : ℂ) :
    (complexTransfer T - z • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      z ^ 2 - ((T : Matrix (Fin 2) (Fin 2) ℝ).trace : ℂ) * z + 1 := by
  rw [Matrix.det_fin_two]
  have hdet := det_complexTransfer T
  have htr := trace_complexTransfer T
  rw [Matrix.det_fin_two] at hdet
  rw [Matrix.trace_fin_two] at htr
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne,
    ne_eq, Fin.isValue, zero_ne_one, not_false_eq_true, one_ne_zero, smul_eq_mul,
    mul_one, mul_zero, sub_zero]
  linear_combination hdet - z * htr

/-- **Floquet–Bloch dispersion relation**: a nonzero complex Bloch mode `T u = \exp(i K L) u`
exists at wavenumber `K` and cell length `L` if and only if
`\cos(K L) = \frac{1}{2} \mathrm{tr}(T)`. -/
theorem blochMode_dispersion_iff (T : SL(2, ℝ)) (L K : ℝ) :
    (∃ u : Fin 2 → ℂ, u ≠ 0 ∧
        complexTransfer T *ᵥ u = Complex.exp (Complex.I * K * L) • u) ↔
      Real.cos (K * L) = (1 / 2 : ℝ) * (T : Matrix (Fin 2) (Fin 2) ℝ).trace := by
  set z : ℂ := Complex.exp (Complex.I * K * L)
  have hmode :
      (∃ u : Fin 2 → ℂ, u ≠ 0 ∧ complexTransfer T *ᵥ u = z • u) ↔
        (complexTransfer T - z • 1).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
  rw [hmode, det_complexTransfer_sub_smul_one]
  have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
  have hsum : z + Complex.exp (-(Complex.I * K * L)) = ((2 * Real.cos (K * L) : ℝ) : ℂ) := by
    have h1 : Complex.I * (K : ℂ) * (L : ℂ) = ((K * L : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : -(((K * L : ℝ) : ℂ) * Complex.I) = (((-(K * L) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    dsimp only [z]
    rw [h1, h2, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hinv : z * Complex.exp (-(Complex.I * K * L)) = 1 := by
    dsimp only [z]
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  constructor
  · intro hdet
    have hmul : (z + Complex.exp (-(Complex.I * K * L)) -
        ((T : Matrix (Fin 2) (Fin 2) ℝ).trace : ℂ)) * z = 0 := by
      linear_combination hdet + hinv
    have hcz : ((2 * Real.cos (K * L) : ℝ) : ℂ) =
        ((T : Matrix (Fin 2) (Fin 2) ℝ).trace : ℂ) := by
      have hsub := (mul_eq_zero.mp hmul).resolve_right hz_ne
      rw [← hsum]
      exact sub_eq_zero.mp hsub
    have hr : 2 * Real.cos (K * L) = (T : Matrix (Fin 2) (Fin 2) ℝ).trace :=
      Complex.ofReal_inj.mp hcz
    linarith
  · intro hcos
    have hcz : ((2 * Real.cos (K * L) : ℝ) : ℂ) =
        ((T : Matrix (Fin 2) (Fin 2) ℝ).trace : ℂ) := by
      exact_mod_cast (show 2 * Real.cos (K * L) = (T : Matrix (Fin 2) (Fin 2) ℝ).trace by linarith)
    rw [← hsum] at hcz
    linear_combination -z * hcz.symm - hinv

/-- **Pass-band criterion**: for any nonzero cell length `L ≠ 0`, `T ∈ SL(2, ℝ)` admits a real
Floquet–Bloch mode if and only if `|\mathrm{tr}(T)| ≤ 2`. -/
theorem exists_real_blochMode_iff_abs_trace_le_two {T : SL(2, ℝ)} {L : ℝ} (hL : L ≠ 0) :
    (∃ K : ℝ, ∃ u : Fin 2 → ℂ, u ≠ 0 ∧
        complexTransfer T *ᵥ u = Complex.exp (Complex.I * K * L) • u) ↔
      |(T : Matrix (Fin 2) (Fin 2) ℝ).trace| ≤ 2 := by
  simp_rw [blochMode_dispersion_iff]
  constructor
  · rintro ⟨K, hK⟩
    have hcos : |Real.cos (K * L)| ≤ 1 := Real.abs_cos_le_one (K * L)
    rw [hK, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hcos
    linarith
  · intro htr
    obtain ⟨hlo, hhi⟩ := abs_le.mp htr
    refine ⟨Real.arccos ((1 / 2 : ℝ) * (T : Matrix (Fin 2) (Fin 2) ℝ).trace) / L, ?_⟩
    rw [div_mul_cancel₀ _ hL]
    exact Real.cos_arccos (by linarith) (by linarith)

/-- **Band-gap criterion**: for any nonzero cell length `L ≠ 0`, `2 < |\mathrm{tr}(T)|` holds
if and only if `T` admits no real Floquet–Bloch mode. -/
theorem bandGap_iff_no_real_blochMode {T : SL(2, ℝ)} {L : ℝ} (hL : L ≠ 0) :
    2 < |(T : Matrix (Fin 2) (Fin 2) ℝ).trace| ↔
      ¬ ∃ K : ℝ, ∃ u : Fin 2 → ℂ, u ≠ 0 ∧
        complexTransfer T *ᵥ u = Complex.exp (Complex.I * K * L) • u := by
  rw [← not_le, ← exists_real_blochMode_iff_abs_trace_le_two hL]

end DispersionRelation

/-! ### 4. Super Band Gaps, Estimator `H_n`, and Coupled Trace Map -/

section SuperBandGaps

/-- The `N`-th super band gap `\mathcal{S}_N` of a frequency-dependent trace sequence `x`: all
frequencies `ω : ℝ` satisfying `2 < |x n ω|` for every `n ≥ N`. -/
def superBandGap (x : ℕ → ℝ → ℝ) (N : ℕ) : Set ℝ :=
  {ω : ℝ | ∀ n, N ≤ n → 2 < |x n ω|}

/-- Definitional expansion of `superBandGap`. -/
theorem superBandGap_def (x : ℕ → ℝ → ℝ) (N : ℕ) :
    superBandGap x N = {ω : ℝ | ∀ n, N ≤ n → 2 < |x n ω|} :=
  rfl

/-- Membership characterization for `superBandGap`. -/
@[simp, grind =]
theorem mem_superBandGap_iff (x : ℕ → ℝ → ℝ) (N : ℕ) (ω : ℝ) :
    ω ∈ superBandGap x N ↔ ∀ n, N ≤ n → 2 < |x n ω| :=
  Iff.rfl

/-- Monotonicity of super band gaps: `N₁ ≤ N₂` implies `\mathcal{S}_{N₁} ⊆ \mathcal{S}_{N₂}`. -/
theorem superBandGap_mono {x : ℕ → ℝ → ℝ} {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    superBandGap x N₁ ⊆ superBandGap x N₂ :=
  fun _ hω n hn ↦ hω n (hN.trans hn)

/-- The Morini–Gei super-band-gap estimator
`H_n(ω) = |\mathrm{tr}(T_n(ω)) \mathrm{tr}(T_{n+1}(ω))|`. -/
def superBandGapEstimator (m l : ℕ) (T_A T_B : ℝ → SL(2, ℝ)) (n : ℕ) (ω : ℝ) : ℝ :=
  |traceSeq m l T_A T_B n ω * traceSeq m l T_A T_B (n + 1) ω|

/-- Definitional expansion of `superBandGapEstimator`. -/
theorem superBandGapEstimator_def (m l : ℕ) (T_A T_B : ℝ → SL(2, ℝ)) (n : ℕ) (ω : ℝ) :
    superBandGapEstimator m l T_A T_B n ω =
      |traceSeq m l T_A T_B n ω * traceSeq m l T_A T_B (n + 1) ω| :=
  rfl

/-- `superBandGapEstimator` is everywhere nonnegative. -/
theorem superBandGapEstimator_nonneg (m l : ℕ) (T_A T_B : ℝ → SL(2, ℝ)) (n : ℕ) (ω : ℝ) :
    0 ≤ superBandGapEstimator m l T_A T_B n ω :=
  abs_nonneg _

/-- **Coupled Kolář–Ali trace map (first equation)** in `d_k = S_{k-1}` indexing:
`x_{n+2}(ω) = d_m(x_{n+1}) (d_l(x_n) t_{n+2} - d_{l-1}(x_n) x_{n+1}) -`
`d_{m-1}(x_{n+1}) (d_{l+1}(x_n) - d_{l-1}(x_n))`. -/
theorem traceSeq_add_two (m l : ℕ) (T_A T_B : ℝ → SL(2, ℝ)) (n : ℕ) (ω : ℝ) :
    traceSeq m l T_A T_B (n + 2) ω =
      (Polynomial.Chebyshev.S ℝ ((m : ℤ) - 1)).eval (traceSeq m l T_A T_B (n + 1) ω) *
          ((Polynomial.Chebyshev.S ℝ ((l : ℤ) - 1)).eval (traceSeq m l T_A T_B n ω) *
              auxTraceSeq m l T_A T_B (n + 2) ω -
            (Polynomial.Chebyshev.S ℝ ((l : ℤ) - 2)).eval (traceSeq m l T_A T_B n ω) *
              traceSeq m l T_A T_B (n + 1) ω) -
        (Polynomial.Chebyshev.S ℝ ((m : ℤ) - 2)).eval (traceSeq m l T_A T_B (n + 1) ω) *
          ((Polynomial.Chebyshev.S ℝ (l : ℤ)).eval (traceSeq m l T_A T_B n ω) -
            (Polynomial.Chebyshev.S ℝ ((l : ℤ) - 2)).eval (traceSeq m l T_A T_B n ω)) := by
  simp only [traceSeq_def, auxTraceSeq_def]
  exact Matrix.SpecialLinearGroup.genFibTrace_add_two m l (T_A ω) (T_B ω) n

/-- **Coupled Kolář–Ali trace map (second equation)** in `d_k = S_{k-1}` indexing:
`t_{n+3}(ω) = d_{m+1}(x_{n+1}) (d_l(x_n) t_{n+2} - d_{l-1}(x_n) x_{n+1}) -`
`d_m(x_{n+1}) (d_{l+1}(x_n) - d_{l-1}(x_n))`. -/
theorem auxTraceSeq_add_three (m l : ℕ) (T_A T_B : ℝ → SL(2, ℝ)) (n : ℕ) (ω : ℝ) :
    auxTraceSeq m l T_A T_B (n + 3) ω =
      (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval (traceSeq m l T_A T_B (n + 1) ω) *
          ((Polynomial.Chebyshev.S ℝ ((l : ℤ) - 1)).eval (traceSeq m l T_A T_B n ω) *
              auxTraceSeq m l T_A T_B (n + 2) ω -
            (Polynomial.Chebyshev.S ℝ ((l : ℤ) - 2)).eval (traceSeq m l T_A T_B n ω) *
              traceSeq m l T_A T_B (n + 1) ω) -
        (Polynomial.Chebyshev.S ℝ ((m : ℤ) - 1)).eval (traceSeq m l T_A T_B (n + 1) ω) *
          ((Polynomial.Chebyshev.S ℝ (l : ℤ)).eval (traceSeq m l T_A T_B n ω) -
            (Polynomial.Chebyshev.S ℝ ((l : ℤ) - 2)).eval (traceSeq m l T_A T_B n ω)) := by
  simp only [traceSeq_def, auxTraceSeq_def]
  exact Matrix.SpecialLinearGroup.genFibAuxTrace_add_three m l (T_A ω) (T_B ω) n

/-- **Precious means (`l = 1`), first trace equation**:
`x_{n+2}(ω) = d_m(x_{n+1}(ω)) t_{n+2}(ω) - d_{m-1}(x_{n+1}(ω)) x_n(ω)`. -/
theorem traceSeq_precious_add_two (m : ℕ) (T_A T_B : ℝ → SL(2, ℝ)) (n : ℕ) (ω : ℝ) :
    traceSeq m 1 T_A T_B (n + 2) ω =
      (Polynomial.Chebyshev.S ℝ ((m : ℤ) - 1)).eval (traceSeq m 1 T_A T_B (n + 1) ω) *
          auxTraceSeq m 1 T_A T_B (n + 2) ω -
        (Polynomial.Chebyshev.S ℝ ((m : ℤ) - 2)).eval (traceSeq m 1 T_A T_B (n + 1) ω) *
          traceSeq m 1 T_A T_B n ω := by
  simp only [traceSeq_def, auxTraceSeq_def]
  exact Matrix.SpecialLinearGroup.genFibTrace_precious_add_two m (T_A ω) (T_B ω) n

/-- **Precious means (`l = 1`), second trace equation**:
`t_{n+3}(ω) = d_{m+1}(x_{n+1}(ω)) t_{n+2}(ω) - d_m(x_{n+1}(ω)) x_n(ω)`. -/
theorem auxTraceSeq_precious_add_three (m : ℕ) (T_A T_B : ℝ → SL(2, ℝ)) (n : ℕ) (ω : ℝ) :
    auxTraceSeq m 1 T_A T_B (n + 3) ω =
      (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval (traceSeq m 1 T_A T_B (n + 1) ω) *
          auxTraceSeq m 1 T_A T_B (n + 2) ω -
        (Polynomial.Chebyshev.S ℝ ((m : ℤ) - 1)).eval (traceSeq m 1 T_A T_B (n + 1) ω) *
          traceSeq m 1 T_A T_B n ω := by
  simp only [traceSeq_def, auxTraceSeq_def]
  exact Matrix.SpecialLinearGroup.genFibAuxTrace_precious_add_three m (T_A ω) (T_B ω) n

/-- **Precious means (`l = 1`), rearranged auxiliary trace identity**:
`t_{n+3}(ω) = x_{n+1}(ω) x_{n+2}(ω) + d_{m-2}(x_{n+1}(ω)) x_n(ω) -`
`d_{m-1}(x_{n+1}(ω)) t_{n+2}(ω)`. -/
theorem auxTraceSeq_precious_add_three_eq (m : ℕ) (T_A T_B : ℝ → SL(2, ℝ)) (n : ℕ) (ω : ℝ) :
    auxTraceSeq m 1 T_A T_B (n + 3) ω =
      traceSeq m 1 T_A T_B (n + 1) ω * traceSeq m 1 T_A T_B (n + 2) ω +
        (Polynomial.Chebyshev.S ℝ ((m : ℤ) - 3)).eval (traceSeq m 1 T_A T_B (n + 1) ω) *
          traceSeq m 1 T_A T_B n ω -
        (Polynomial.Chebyshev.S ℝ ((m : ℤ) - 2)).eval (traceSeq m 1 T_A T_B (n + 1) ω) *
          auxTraceSeq m 1 T_A T_B (n + 2) ω := by
  simp only [traceSeq_def, auxTraceSeq_def]
  exact Matrix.SpecialLinearGroup.genFibAuxTrace_precious_add_three_eq m (T_A ω) (T_B ω) n

/-- **Silver mean (`m = 2, l = 1`), first trace equation**:
`x_{n+2}(ω) = x_{n+1}(ω) t_{n+2}(ω) - x_n(ω)`. -/
theorem traceSeq_silver_add_two (T_A T_B : ℝ → SL(2, ℝ)) (n : ℕ) (ω : ℝ) :
    traceSeq 2 1 T_A T_B (n + 2) ω =
      traceSeq 2 1 T_A T_B (n + 1) ω * auxTraceSeq 2 1 T_A T_B (n + 2) ω -
        traceSeq 2 1 T_A T_B n ω := by
  simp only [traceSeq_def, auxTraceSeq_def]
  exact Matrix.SpecialLinearGroup.genFibTrace_silver_add_two (T_A ω) (T_B ω) n

/-- **Silver mean (`m = 2, l = 1`), second trace equation**:
`t_{n+3}(ω) = x_{n+2}(ω) x_{n+1}(ω) - t_{n+2}(ω)`. -/
theorem auxTraceSeq_silver_add_three (T_A T_B : ℝ → SL(2, ℝ)) (n : ℕ) (ω : ℝ) :
    auxTraceSeq 2 1 T_A T_B (n + 3) ω =
      traceSeq 2 1 T_A T_B (n + 2) ω * traceSeq 2 1 T_A T_B (n + 1) ω -
        auxTraceSeq 2 1 T_A T_B (n + 2) ω := by
  simp only [traceSeq_def, auxTraceSeq_def]
  exact Matrix.SpecialLinearGroup.genFibAuxTrace_silver_add_three (T_A ω) (T_B ω) n

/-- **Golden mean (`m = 1, l = 1`), auxiliary trace collapse**:
`auxTraceSeq 1 1 T_A T_B (n + 2) ω = traceSeq 1 1 T_A T_B (n + 2) ω`. -/
theorem auxTraceSeq_golden_eq_trace (T_A T_B : ℝ → SL(2, ℝ)) (n : ℕ) (ω : ℝ) :
    auxTraceSeq 1 1 T_A T_B (n + 2) ω = traceSeq 1 1 T_A T_B (n + 2) ω := by
  simp only [traceSeq_def, auxTraceSeq_def]
  exact Matrix.SpecialLinearGroup.genFibAuxTrace_golden_eq_trace (T_A ω) (T_B ω) n

/-- **Golden mean (`m = 1, l = 1`), scalar trace recurrence**:
`x_{n+3}(ω) = x_{n+2}(ω) x_{n+1}(ω) - x_n(ω)`. -/
theorem traceSeq_golden_add_three (T_A T_B : ℝ → SL(2, ℝ)) (n : ℕ) (ω : ℝ) :
    traceSeq 1 1 T_A T_B (n + 3) ω =
      traceSeq 1 1 T_A T_B (n + 2) ω * traceSeq 1 1 T_A T_B (n + 1) ω -
        traceSeq 1 1 T_A T_B n ω := by
  simp only [traceSeq_def]
  exact Matrix.SpecialLinearGroup.genFibTrace_golden_add_three (T_A ω) (T_B ω) n

/-- **Metal means (`m = 1`), decoupled scalar trace recurrence**:
`x_{n+3}(ω) = d_l(x_{n+1}(ω)) (x_{n+2}(ω) x_{n+1}(ω) - d_{l+1}(x_n(ω)) + d_{l-1}(x_n(ω))) -`
`x_{n+2}(ω) d_{l-1}(x_{n+1}(ω))`. -/
theorem traceSeq_metal_add_three (l : ℕ) (T_A T_B : ℝ → SL(2, ℝ)) (n : ℕ) (ω : ℝ) :
    traceSeq 1 l T_A T_B (n + 3) ω =
      (Polynomial.Chebyshev.S ℝ ((l : ℤ) - 1)).eval (traceSeq 1 l T_A T_B (n + 1) ω) *
          (traceSeq 1 l T_A T_B (n + 2) ω * traceSeq 1 l T_A T_B (n + 1) ω -
            (Polynomial.Chebyshev.S ℝ (l : ℤ)).eval (traceSeq 1 l T_A T_B n ω) +
            (Polynomial.Chebyshev.S ℝ ((l : ℤ) - 2)).eval (traceSeq 1 l T_A T_B n ω)) -
        traceSeq 1 l T_A T_B (n + 2) ω *
          (Polynomial.Chebyshev.S ℝ ((l : ℤ) - 2)).eval (traceSeq 1 l T_A T_B (n + 1) ω) := by
  simp only [traceSeq_def]
  exact Matrix.SpecialLinearGroup.genFibTrace_metal_add_three l (T_A ω) (T_B ω) n

/-- Concrete non-trivial `SL(2, ℝ)` dispersion-and-gap witness:
`T₁ = Matrix.of ![![1, 1], ![-1, 0]]` has trace `1` (`|1| ≤ 2`) and admits a real Floquet–Bloch
mode at `L = 1`, whereas `T₂ = Matrix.of ![![2, 1], ![1, 1]]` has trace `3` (`2 < |3|`) and admits
no real Bloch mode. -/
theorem sl2_dispersion_gap_witness :
    ∃ T₁ T₂ : SL(2, ℝ),
      (T₁ : Matrix (Fin 2) (Fin 2) ℝ).trace = 1 ∧
      |(T₁ : Matrix (Fin 2) (Fin 2) ℝ).trace| ≤ 2 ∧
      (∃ K : ℝ, ∃ u : Fin 2 → ℂ, u ≠ 0 ∧
        complexTransfer T₁ *ᵥ u = Complex.exp (Complex.I * K * 1) • u) ∧
      (T₂ : Matrix (Fin 2) (Fin 2) ℝ).trace = 3 ∧
      2 < |(T₂ : Matrix (Fin 2) (Fin 2) ℝ).trace| ∧
      ¬ ∃ K : ℝ, ∃ u : Fin 2 → ℂ, u ≠ 0 ∧
        complexTransfer T₂ *ᵥ u = Complex.exp (Complex.I * K * 1) • u := by
  let M₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![-1, 0]]
  let M₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 1]]
  let T₁ : SL(2, ℝ) := ⟨M₁, by rw [Matrix.det_fin_two]; norm_num [M₁]⟩
  let T₂ : SL(2, ℝ) := ⟨M₂, by rw [Matrix.det_fin_two]; norm_num [M₂]⟩
  have htr₁ : (T₁ : Matrix (Fin 2) (Fin 2) ℝ).trace = 1 := by
    rw [Matrix.trace_fin_two]; norm_num [T₁, M₁]
  have htr₂ : (T₂ : Matrix (Fin 2) (Fin 2) ℝ).trace = 3 := by
    rw [Matrix.trace_fin_two]; norm_num [T₂, M₂]
  have habs₁ : |(T₁ : Matrix (Fin 2) (Fin 2) ℝ).trace| ≤ 2 := by rw [htr₁]; norm_num
  have habs₂ : 2 < |(T₂ : Matrix (Fin 2) (Fin 2) ℝ).trace| := by rw [htr₂]; norm_num
  refine ⟨T₁, T₂, htr₁, habs₁, ?_, htr₂, habs₂, ?_⟩
  · exact (exists_real_blochMode_iff_abs_trace_le_two (T := T₁) one_ne_zero).mpr habs₁
  · exact (bandGap_iff_no_real_blochMode (T := T₂) one_ne_zero).mp habs₂

end SuperBandGaps

end Papers.arxiv_2302_10063
