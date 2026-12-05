module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Robert Ganian, Sebastian
   Röder, Florian Schager, "Fixed-Parameter Algorithms for Computing RAC Drawings of Graphs",
   arXiv:2308.10600, https://arxiv.org/abs/2308.10600. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10600.RealFeasibilityEnc

import CslibFrontier.Computability.Complexity.RealAlgebraic.RootIsolation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Charpoly.TraceExponential
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential-Time Multi-Tape Turing-Machine Complexity of Real Feasibility

Proves that the explicit pure-power quotient real-feasibility decider `decideRealZero` runs in
deterministic time `2 ^ O(n) + poly(|enc|)` on multi-tape Turing machines, by certifying
`decideRealZeroPadded_computableInPolyTime` via `foldlWith_spec` and lifting through `expPad`.

## Main definitions

* `decideRealZeroPadded`: guarded polynomial-time implementation of `decideRealZero`.

## Main results

* `decideRealZeroPadded_eq_decideRealZero`: exact agreement with `decideRealZero` on valid inputs.
* `decideRealZeroPadded_eq_true_iff`: exact soundness and completeness on valid nonnegative inputs.
* `decideRealZeroPadded_computableInPolyTime`: unconditional `ComputableInPolyTime` certificate
  for `decideRealZeroPadded`.
* `decideRealZero_computableInO`: `2 ^ (C * n) + (|enc| + 1) ^ d` deterministic time bound
  for real feasibility of degree-`≤ 4` sparse integer polynomials.
-/

public section

namespace Papers.arxiv_2308_10600

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open MvPolynomial MvPolynomial.PurePower MvPolynomial.CriticalSystem
open Cslib.Complexity Cslib.Complexity.RealAlgebraic

/-! ### 1. Polynomial Bounds on Critical Exponents `H` and `s` -/

private theorem id_le_five_pow (n : ℕ) : n ≤ 5 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h1 : 1 ≤ 5 ^ n := Nat.one_le_pow _ _ (by decide)
    rw [pow_succ]; omega

private theorem nat_size_le_self (n : ℕ) : n.size ≤ n :=
  Nat.size_le.mpr Nat.lt_two_pow_self

private theorem criticalSystemCoeffNormExponent_le (n b : ℕ) :
    criticalSystemCoeffNormExponent n 5 b ≤ 33 * n + b + 4 := by
  unfold criticalSystemCoeffNormExponent
  have h1 : (3 * n + 1).size ≤ 3 * n + 1 := nat_size_le_self _
  have h6 : (5 + 1).size = 3 := by decide
  have h20 : (4 * 5).size = 5 := by decide
  rw [h6, h20]
  omega

private theorem parametricValueCoeffNormExponent_le (n b : ℕ) :
    parametricValueCoeffNormExponent n 5 b ≤ 500 * (5 ^ n + b + 1) ^ 3 := by
  unfold parametricValueCoeffNormExponent multiplicationMatrixCharpolyCoeffNormExponent
  dsimp only
  set D := 5 ^ n
  set R := criticalSystemCoeffNormExponent n 5 b
  set B := D * (5 + 1) + n * (5 - 1)
  have hnD : n ≤ D := id_le_five_pow n
  have hR : R ≤ 33 * D + b + 4 := (criticalSystemCoeffNormExponent_le n b).trans (by omega)
  have hB : B ≤ 10 * D := by dsimp only [B]; omega
  have hD1 : (D + 1).size ≤ D + 1 := nat_size_le_self _
  have hB1 : (B + 1).size ≤ 10 * D + 1 := (nat_size_le_self _).trans (by omega)
  have hns : n.size ≤ D := (nat_size_le_self _).trans hnD
  have h5s : (5 : ℕ).size = 3 := by decide
  rw [h5s]
  have hinner : (B + 1).size * n + (n.size + 3 + (R + 1)) * n + R * B + R ≤
      499 * (D + b + 1) ^ 2 := by
    have h1 : (B + 1).size * n ≤ (10 * D + 1) * D := Nat.mul_le_mul hB1 hnD
    have h2 : (n.size + 3 + (R + 1)) * n ≤ (34 * D + b + 8) * D :=
      Nat.mul_le_mul (by omega) hnD
    have h3 : R * B ≤ (33 * D + b + 4) * (10 * D) := Nat.mul_le_mul hR hB
    nlinarith
  have hmul : ((B + 1).size * n + (n.size + 3 + (R + 1)) * n + R * B + R) * D ≤
      499 * (D + b + 1) ^ 3 := by
    calc _ ≤ 499 * (D + b + 1) ^ 2 * (D + b + 1) := Nat.mul_le_mul hinner (by omega)
      _ = 499 * (D + b + 1) ^ 3 := by ring
  have hD3 : D + 1 ≤ (D + b + 1) ^ 3 := by
    have : D + b + 1 ≤ (D + b + 1) ^ 3 := Nat.le_self_pow (by decide) _
    omega
  omega

private theorem criticalParameterExponent_le (n b : ℕ) :
    criticalParameterExponent n 5 b ≤ 2000 * (5 ^ n + b + 1) ^ 4 := by
  unfold criticalParameterExponent Polynomial.parameterExclusionExponent
  set D := 5 ^ n
  set H := parametricValueCoeffNormExponent n 5 b
  set M := D + b + 1
  have hM1 : 1 ≤ M := Nat.succ_pos _
  have hDM : D ≤ M := by omega
  have hM2 : M ^ 2 ≤ M ^ 4 := Nat.pow_le_pow_right hM1 (by decide)
  have hM3 : M ^ 3 ≤ M ^ 4 := Nat.pow_le_pow_right hM1 (by decide)
  have hM4 : 1 ≤ M ^ 4 := Nat.one_le_pow 4 M hM1
  have hH : H ≤ 500 * M ^ 3 := parametricValueCoeffNormExponent_le n b
  have h2D : (2 * D).size ≤ 2 * D := nat_size_le_self _
  have hDs : D.size ≤ D := nat_size_le_self _
  have hD2 : D ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hDM 2
  have hleft : (2 * D).size * (2 * D) + (D.size + H) * (2 * D) ≤ 1999 * M ^ 4 := by
    have h1 : (2 * D).size * (2 * D) ≤ 4 * D ^ 2 := by nlinarith
    have h2 : (D.size + H) * (2 * D) ≤ (M + 500 * M ^ 3) * (2 * M) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h3 : (M + 500 * M ^ 3) * (2 * M) = 2 * M ^ 2 + 1000 * M ^ 4 := by ring
    omega
  have hright : H + (H + 1) * D ≤ 1999 * M ^ 4 := by
    have h1 : (H + 1) * D ≤ (500 * M ^ 3 + 1) * M := Nat.mul_le_mul (by omega) hDM
    have h2 : (500 * M ^ 3 + 1) * M = 500 * M ^ 4 + M := by ring
    have h3 : M ≤ M ^ 4 := Nat.le_self_pow (by decide) M
    omega
  have hmax : max ((2 * D).size * (2 * D) + (D.size + H) * (2 * D)) (H + (H + 1) * D) ≤
      1999 * M ^ 4 := max_le hleft hright
  omega

/-! ### 2. Guarded Padded Implementation of `decideRealZero` -/

private def paddedDim (x : RealZeroInput) : ℕ :=
  min x.2.2.length (5 ^ x.1.1)

private def paddedH (x : RealZeroInput) : ℕ :=
  min (500 * (paddedDim x + x.1.2 + 1) ^ 3) (parametricValueCoeffNormExponent x.1.1 5 x.1.2)

private def paddedS (x : RealZeroInput) : ℕ :=
  min (2000 * (paddedDim x + x.1.2 + 1) ^ 4) (criticalParameterExponent x.1.1 5 x.1.2)

private def paddedU (x : RealZeroInput) : ℤ :=
  ((2 ^ paddedS x : ℕ) : ℤ)

private def paddedMulMats (x : RealZeroInput) : List IntMat :=
  let D := paddedDim x
  let lowers := (List.range x.1.1).map fun k => sparseCriticalLower x.2.1 (paddedU x) k
  let init := List.replicate x.1.1 (matZero D)
  let steps := if validRealZeroInput x then List.range (4 * x.1.1 + 1) else []
  steps.foldl (dpStepCapped x.1.1 D lowers) init

private def paddedDeformedMat (x : RealZeroInput) : IntMat :=
  buildDeformedMat4 x.1.1 (paddedDim x) x.2.1 (paddedU x) (paddedMulMats x)

private def paddedTraceList (x : RealZeroInput) : List ℤ :=
  let D := paddedDim x
  let M := paddedDeformedMat x
  let steps := if validRealZeroInput x then List.range D else []
  (steps.foldl
    (fun (st : IntMat × List ℤ) (_ : ℕ) =>
      let nxt := matMul D st.1 M
      (nxt, st.2 ++ [matTrace D nxt]))
    (matId D, [])).2

private def paddedCharpolyRev (x : RealZeroInput) : List ℤ :=
  let D := paddedDim x
  let trs := paddedTraceList x
  let steps := if validRealZeroInput x then List.range D else []
  steps.foldl
    (fun (cs : List ℤ) (k : ℕ) =>
      let s := -((List.range (k + 1)).map fun j => cs.getD (k - j) 0 * trs.getD j 0).sum
      cs ++ [intDivNat s (k + 1)])
    [(1 : ℤ)]

/-- Guarded polynomial-time padded implementation of `decideRealZero`. -/
def decideRealZeroPadded (x : RealZeroInput) : Bool :=
  let cs := (paddedCharpolyRev x).reverse.map fun z : ℤ => (z : ℚ)
  let seq := Cslib.RealRoot.sturmSeqList cs
  let lo : ℚ := -((Cslib.RealRoot.cauchyBoundNat cs : ℕ) : ℚ)
  let hi : ℚ := ((2 ^ (paddedH x + 1) : ℕ) : ℚ)
  decide (Cslib.RealRoot.sturmVariationsList seq hi < Cslib.RealRoot.sturmVariationsList seq lo)

private theorem padded_params_eq {x : RealZeroInput} (hv : validRealZeroInput x = true) :
    paddedDim x = 5 ^ x.1.1 ∧
      paddedH x = parametricValueCoeffNormExponent x.1.1 5 x.1.2 ∧
      paddedS x = criticalParameterExponent x.1.1 5 x.1.2 ∧
      paddedU x = ((2 ^ criticalParameterExponent x.1.1 5 x.1.2 : ℕ) : ℤ) := by
  have hspec := validRealZeroInput_spec hv
  have hD : paddedDim x = 5 ^ x.1.1 := Nat.min_eq_right hspec.1
  have hH : paddedH x = parametricValueCoeffNormExponent x.1.1 5 x.1.2 := by
    unfold paddedH; rw [hD]
    exact Nat.min_eq_right (parametricValueCoeffNormExponent_le x.1.1 x.1.2)
  have hS : paddedS x = criticalParameterExponent x.1.1 5 x.1.2 := by
    unfold paddedS; rw [hD]
    exact Nat.min_eq_right (criticalParameterExponent_le x.1.1 x.1.2)
  exact ⟨hD, hH, hS, by unfold paddedU; rw [hS]⟩

private theorem paddedMulMats_eq {x : RealZeroInput} (hv : validRealZeroInput x = true) :
    paddedMulMats x = buildMulMats x.1.1 x.2.1 (paddedU x) := by
  have hspec := validRealZeroInput_spec hv
  have hD := (padded_params_eq hv).1
  have hlow : ∀ k < x.1.1,
      ∀ t ∈ (((List.range x.1.1).map fun j => sparseCriticalLower x.2.1 (paddedU x) j).getD k []),
        t.2.length ≤ 3 := by
    intro k hk t ht
    rw [getD_map_range _ _ _ _ hk, mem_sparseCriticalLower_iff] at ht
    rcases ht with rfl | ⟨t₀, ht₀, rfl⟩
    · simp
    · rw [mem_sparsePDeriv_iff] at ht₀
      obtain ⟨t₁, ht₁, ht₀'⟩ := ht₀
      obtain ⟨_, hlen0, _⟩ := sparsePDerivTerm_mem ht₀'
      have h1 := hspec.2.2.1 t₁ ht₁
      change t₀.2.length ≤ 3
      omega
  unfold paddedMulMats
  rw [buildMulMats_eq_foldl]
  simp only [hv, ↓reduceIte, hD]
  have hfold : ∀ (L : List ℕ) (acc : List IntMat),
      L.foldl (dpStepCapped x.1.1 (5 ^ x.1.1)
        ((List.range x.1.1).map fun k => sparseCriticalLower x.2.1 (paddedU x) k)) acc =
      L.foldl (dpStep x.1.1 (5 ^ x.1.1)
        ((List.range x.1.1).map fun k => sparseCriticalLower x.2.1 (paddedU x) k)) acc := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons d L ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [dpStepCapped_eq_dpStep hlow acc d, ih]
  exact hfold _ _

/-- On valid inputs, `decideRealZeroPadded` agrees identically with `decideRealZero`. -/
theorem decideRealZeroPadded_eq_decideRealZero {x : RealZeroInput}
    (hv : validRealZeroInput x = true) :
    decideRealZeroPadded x = decideRealZero x.1.1 x.1.2 x.2.1 := by
  obtain ⟨hD, hH, _, hU⟩ := padded_params_eq hv
  have hspec := validRealZeroInput_spec hv
  have hmats := paddedMulMats_eq hv
  have hM : paddedDeformedMat x =
      buildDeformedMat x.1.1 x.2.1 ((2 ^ criticalParameterExponent x.1.1 5 x.1.2 : ℕ) : ℤ)
        (buildMulMats x.1.1 x.2.1 ((2 ^ criticalParameterExponent x.1.1 5 x.1.2 : ℕ) : ℤ)) := by
    unfold paddedDeformedMat
    rw [hD, hmats, hU, buildDeformedMat4_eq_buildDeformedMat hspec.2.2.1]
  have htr : paddedTraceList x = traceList (5 ^ x.1.1) (paddedDeformedMat x) := by
    unfold paddedTraceList
    rw [traceList_eq_foldl]
    simp only [hv, ↓reduceIte, hD]
  have hrev : paddedCharpolyRev x =
      newtonCharpolyRev (5 ^ x.1.1) (traceList (5 ^ x.1.1) (paddedDeformedMat x)) := by
    unfold paddedCharpolyRev
    rw [newtonCharpolyRev_eq_foldl]
    simp only [hv, ↓reduceIte, hD, htr]
  unfold decideRealZeroPadded
  rw [decideRealZero_eq_decide]
  dsimp only
  rw [charpolyCoeffsRat_eq_map, hrev, hM, hH]

/-- Soundness and completeness of `decideRealZeroPadded` on valid nonnegative inputs. -/
theorem decideRealZeroPadded_eq_true_iff {x : RealZeroInput}
    (hv : validRealZeroInput x = true)
    (hnonneg : ∀ y : Fin x.1.1 → ℝ,
      0 ≤ MvPolynomial.eval y ((sparseToMvPoly x.1.1 x.2.1).map (Int.castRingHom ℝ))) :
    decideRealZeroPadded x = true ↔
      ∃ y : Fin x.1.1 → ℝ,
        MvPolynomial.eval y ((sparseToMvPoly x.1.1 x.2.1).map (Int.castRingHom ℝ)) = 0 := by
  have hspec := validRealZeroInput_spec hv
  rw [decideRealZeroPadded_eq_decideRealZero hv]
  exact decideRealZero_eq_true_iff hspec.2.2.2 hspec.2.2.1 hspec.2.1 hnonneg

/-! ### 3. Unconditional `ComputableInPolyTime` Certificate for `decideRealZeroPadded` -/

private theorem length_encIntVec_le {v : List ℤ} {B : ℕ}
    (h : ∀ z ∈ v, z.natAbs.size ≤ B) :
    (encIntVec v).length ≤ v.length * (2 * (B + 1) + 1) :=
  length_encList_le encIntBin v fun z hz => by
    rw [length_encIntBin]; have := h z hz; omega

private theorem length_encIntMat_le {A : IntMat} {D B : ℕ}
    (hA : A.length ≤ D) (hcol : ∀ col ∈ A, col.length ≤ D)
    (hz : ∀ col ∈ A, ∀ z ∈ col, z.natAbs.size ≤ B) :
    (encIntMat A).length ≤ D * (2 * (D * (2 * (B + 1) + 1)) + 1) := by
  refine (length_encList_le encIntVec A (b := D * (2 * (B + 1) + 1)) fun col hmem => ?_).trans
    (Nat.mul_le_mul_right _ hA)
  exact (length_encIntVec_le fun z hzm => hz col hmem z hzm).trans
    (Nat.mul_le_mul_right _ (hcol col hmem))

private theorem size_of_mem_encIntMat {A : IntMat} {col : List ℤ} {z : ℤ}
    (hcol : col ∈ A) (hz : z ∈ col) :
    z.natAbs.size ≤ (encIntMat A).length := by
  have h1 : (encIntBin z).length ≤ (encIntVec col).length :=
    SizedListEncoding.length_elem_le (encA := encIntBin) col z hz
  have h2 : (encIntVec col).length ≤ (encIntMat A).length :=
    SizedListEncoding.length_elem_le (encA := encIntVec) A col hcol
  rw [length_encIntBin] at h1
  omega

private theorem prefix_range_eq {consumed : List ℕ} {m : ℕ}
    (hpref : consumed <+: List.range m) :
    consumed = List.range consumed.length := by
  obtain ⟨t, ht⟩ := hpref
  have hlen : consumed.length ≤ m := by
    have := congrArg List.length ht
    simp only [List.length_append, List.length_range] at this
    omega
  have htake := congrArg (List.take consumed.length) ht
  simpa only [List.take_left, List.take_range, Nat.min_eq_left hlen] using htake

private theorem length_input_bounds (x : RealZeroInput) :
    x.1.1 ≤ (encRealZeroInput x).length ∧
      x.1.2 ≤ (encRealZeroInput x).length ∧
      paddedDim x ≤ (encRealZeroInput x).length := by
  have hlen : (encRealZeroInput x).length =
      2 * (encPair encUnary encUnary x.1).length +
        (encPair encSparsePoly encBits x.2).length + 1 := by
    rw [length_encPair]; ring
  have h1 : (encPair encUnary encUnary x.1).length = 2 * x.1.1 + x.1.2 + 1 := by
    have hu1 : (encUnary x.1.1).length = x.1.1 := by rw [encUnary_apply, List.length_replicate]
    have hu2 : (encUnary x.1.2).length = x.1.2 := by rw [encUnary_apply, List.length_replicate]
    rw [length_encPair, hu1, hu2]; ring
  have h2 : (encPair encSparsePoly encBits x.2).length =
      2 * (encSparsePoly x.2.1).length + x.2.2.length + 1 := by
    rw [length_encPair, encBits_apply]; ring
  have hD : paddedDim x ≤ x.2.2.length := Nat.min_le_left _ _
  omega

section FoldProofs

attribute [local fun_prop]
  unary_sum_polyTime listGetElem?_getD_comp listGetD_comp
  base5Digit_polyTime base5Deg_polyTime vecZero_polyTime vecUnit_polyTime
  vecAdd_polyTime vecScale_polyTime matApply_polyTime matZero_polyTime matId_polyTime
  matAdd_polyTime matScale_polyTime matMul_polyTime matPow6_polyTime matTrace_polyTime
  matListSum_polyTime sparsePDerivTerm_polyTime sparsePDeriv_polyTime
  sparseCriticalLower_polyTime applyTerm3_polyTime applySparse3_polyTime
  dpStepCapped_polyTime evalTermMat4_polyTime buildDeformedMat4_polyTime
  intDivNat_polyTime validRealZeroInput_polyTime

private theorem paddedParams_polyTime :
    ComputableInPolyTime paddedDim encRealZeroInput encUnary ∧
      ComputableInPolyTime paddedH encRealZeroInput encUnary ∧
      ComputableInPolyTime paddedS encRealZeroInput encUnary ∧
      ComputableInPolyTime paddedU encRealZeroInput encIntBin := by
  have hn : ComputableInPolyTime (fun x : RealZeroInput => x.1.1) encRealZeroInput encUnary := by
    fun_prop
  have hb : ComputableInPolyTime (fun x : RealZeroInput => x.1.2) encRealZeroInput encUnary := by
    fun_prop
  have hpadLen : ComputableInPolyTime (fun x : RealZeroInput => x.2.2.length)
      encRealZeroInput encUnary := by
    fun_prop
  have hD : ComputableInPolyTime paddedDim encRealZeroInput encUnary :=
    binary_min_unary' hpadLen (binary_pow' (const 5) hn)
  have hnB := unary_to_binary.comp hn
  have hbB := unary_to_binary.comp hb
  have hR : ComputableInPolyTime
      (fun x : RealZeroInput => criticalSystemCoeffNormExponent x.1.1 5 x.1.2)
      encRealZeroInput encNat := by
    have h1 := unary_to_binary.comp (binary_size.comp
      (binary_add' (binary_mul' (const 3) hnB) (const 1)))
    have h2 := binary_max_polyTime
      (binary_mul' (const 6) (binary_mul' hnB (const (4 * 5).size))) hbB
    exact (binary_add' h1 (binary_add' (const (5 + 1).size) h2)).of_enc_eq fun _ => rfl
  have hH_bin : ComputableInPolyTime
      (fun x : RealZeroInput => parametricValueCoeffNormExponent x.1.1 5 x.1.2)
      encRealZeroInput encNat := by
    have hDB := binary_pow' (const 5) hn
    have hBB := binary_add' (binary_mul' hDB (const (5 + 1))) (binary_mul' hnB (const (5 - 1)))
    have hD1s := unary_to_binary.comp (binary_size.comp (binary_add' hDB (const 1)))
    have hB1s := unary_to_binary.comp (binary_size.comp (binary_add' hBB (const 1)))
    have hns := unary_to_binary.comp (binary_size.comp hnB)
    have ht1 := binary_mul' hB1s hnB
    have ht2 := binary_mul'
      (binary_add' (binary_add' hns (const (5 : ℕ).size)) (binary_add' hR (const 1))) hnB
    have ht3 := binary_mul' hR hBB
    have hinner := binary_add' (binary_add' (binary_add' ht1 ht2) ht3) hR
    exact (binary_add' hD1s (binary_mul' hinner hDB)).of_enc_eq fun _ => rfl
  have hS_bin : ComputableInPolyTime
      (fun x : RealZeroInput => criticalParameterExponent x.1.1 5 x.1.2)
      encRealZeroInput encNat := by
    have hDB := binary_pow' (const 5) hn
    have h2D := binary_mul' (const 2) hDB
    have h2Ds := unary_to_binary.comp (binary_size.comp h2D)
    have hDs := unary_to_binary.comp (binary_size.comp hDB)
    have hl := binary_add' (binary_mul' h2Ds h2D) (binary_mul' (binary_add' hDs hH_bin) h2D)
    have hr := binary_add' hH_bin (binary_mul' (binary_add' hH_bin (const 1)) hDB)
    exact (binary_add' (binary_max_polyTime hl hr) (const 1)).of_enc_eq fun _ => rfl
  have hbase := unary_add' (unary_add' hD hb) (const 1)
  have hHcap := unary_mul' (const 500) ((unary_pow 3).comp hbase)
  have hScap := unary_mul' (const 2000) ((unary_pow 4).comp hbase)
  have hH : ComputableInPolyTime paddedH encRealZeroInput encUnary :=
    binary_min_unary' hHcap hH_bin
  have hS : ComputableInPolyTime paddedS encRealZeroInput encUnary :=
    binary_min_unary' hScap hS_bin
  have hU : ComputableInPolyTime paddedU encRealZeroInput encIntBin :=
    (intBin_natCast.comp (binary_two_pow.comp hS)).of_enc_eq fun _ => rfl
  exact ⟨hD, hH, hS, hU⟩

private theorem paddedMulMats_polyTime :
    ComputableInPolyTime paddedMulMats encRealZeroInput (encList encIntMat) := by
  obtain ⟨hD, _, _, hU⟩ := paddedParams_polyTime
  let parFn : RealZeroInput → (ℕ × ℕ) × List SparsePoly := fun x =>
    ((x.1.1, paddedDim x), (List.range x.1.1).map fun k => sparseCriticalLower x.2.1 (paddedU x) k)
  let initFn : RealZeroInput → List IntMat := fun x => List.replicate x.1.1 (matZero (paddedDim x))
  let stepFn : ((ℕ × ℕ) × List SparsePoly) → List IntMat → ℕ → List IntMat :=
    fun p mats d => dpStepCapped p.1.1 p.1.2 p.2 mats d
  have hpar : ComputableInPolyTime parFn encRealZeroInput
      (encPair (encPair encUnary encUnary) (encList encSparsePoly)) := by
    polytime [parFn]
  have hlist : ComputableInPolyTime
      (fun x : RealZeroInput => if validRealZeroInput x then List.range (4 * x.1.1 + 1) else [])
      encRealZeroInput (encList encUnary) := by
    polytime
  have hinit : ComputableInPolyTime initFn encRealZeroInput (encList encIntMat) := by
    polytime [initFn]
  have hstep : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List SparsePoly) × List IntMat) × ℕ => stepFn p.1.1 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encUnary encUnary) (encList encSparsePoly))
        (encList encIntMat)) encUnary)
      (encList encIntMat) := by
    polytime [stepFn]
  let Bfn : RealZeroInput → ℕ := fun x =>
    let L := (encRealZeroInput x).length + 1
    (33 * L + L + 4 + 2000 * (2 * L + 1) ^ 4) * (4 * L + 1) + 1
  let sizeFn : RealZeroInput → ℕ := fun x =>
    let L := (encRealZeroInput x).length + 1
    L * (2 * (L * (2 * (L * (2 * (Bfn x + 1) + 1)) + 1)) + 1)
  have hsize : PolyBounded (fun x => (encRealZeroInput x).length) sizeFn := by
    refine DegreeBounded.polyBounded (d := 9) ⟨50000000, fun x => ?_⟩
    set L := (encRealZeroInput x).length + 1
    have hL : 1 ≤ L := Nat.succ_pos _
    have hB : Bfn x ≤ 1000000 * L ^ 5 := by
      change (33 * L + L + 4 + 2000 * (2 * L + 1) ^ 4) * (4 * L + 1) + 1 ≤ 1000000 * L ^ 5
      have h1 : (2 * L + 1) ^ 4 ≤ (3 * L) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      have h2 : (3 * L) ^ 4 = 81 * L ^ 4 := by ring
      have hL4 : L ≤ L ^ 4 := Nat.le_self_pow (by decide) L
      have h1L4 : 1 ≤ L ^ 4 := Nat.one_le_pow 4 L hL
      have h3 : 33 * L + L + 4 + 2000 * (2 * L + 1) ^ 4 ≤ 163000 * L ^ 4 := by omega
      have h4 : 4 * L + 1 ≤ 5 * L := by omega
      have h5 : (33 * L + L + 4 + 2000 * (2 * L + 1) ^ 4) * (4 * L + 1) ≤
          (163000 * L ^ 4) * (5 * L) := Nat.mul_le_mul h3 h4
      have h6 : (163000 * L ^ 4) * (5 * L) = 815000 * L ^ 5 := by ring
      have h1L5 : 1 ≤ L ^ 5 := Nat.one_le_pow 5 L hL
      omega
    change L * (2 * (L * (2 * (L * (2 * (Bfn x + 1) + 1)) + 1)) + 1) ≤ 50000000 * L ^ 9
    have h1L5 : 1 ≤ L ^ 5 := Nat.one_le_pow 5 L hL
    have hL9 : L ^ 8 ≤ L ^ 9 := Nat.pow_le_pow_right hL (by decide)
    have hstep1 : 2 * (Bfn x + 1) + 1 ≤ 3000000 * L ^ 5 := by omega
    have hstep2 : L * (2 * (Bfn x + 1) + 1) ≤ 3000000 * L ^ 6 := by
      calc _ ≤ L * (3000000 * L ^ 5) := Nat.mul_le_mul_left L hstep1
        _ = 3000000 * L ^ 6 := by ring
    have hstep3 : 2 * (L * (2 * (Bfn x + 1) + 1)) + 1 ≤ 7000000 * L ^ 6 := by
      have : 1 ≤ L ^ 6 := Nat.one_le_pow 6 L hL; omega
    have hstep4 : L * (2 * (L * (2 * (Bfn x + 1) + 1)) + 1) ≤ 7000000 * L ^ 7 := by
      calc _ ≤ L * (7000000 * L ^ 6) := Nat.mul_le_mul_left L hstep3
        _ = 7000000 * L ^ 7 := by ring
    have hstep5 : 2 * (L * (2 * (L * (2 * (Bfn x + 1) + 1)) + 1)) + 1 ≤ 15000000 * L ^ 7 := by
      have : 1 ≤ L ^ 7 := Nat.one_le_pow 7 L hL; omega
    have hstep6 : L * (2 * (L * (2 * (L * (2 * (Bfn x + 1) + 1)) + 1)) + 1) ≤ 15000000 * L ^ 8 := by
      calc _ ≤ L * (15000000 * L ^ 7) := Nat.mul_le_mul_left L hstep5
        _ = 15000000 * L ^ 8 := by ring
    omega
  have hlow_deg : ∀ x : RealZeroInput, validRealZeroInput x = true → ∀ k < x.1.1,
      ∀ t ∈ (((List.range x.1.1).map fun j => sparseCriticalLower x.2.1 (paddedU x) j).getD k []),
        t.2.length ≤ 3 := by
    intro x hv k hk t ht
    have hspec := validRealZeroInput_spec hv
    rw [getD_map_range _ _ _ _ hk, mem_sparseCriticalLower_iff] at ht
    rcases ht with rfl | ⟨t₀, ht₀, rfl⟩
    · simp
    · rw [mem_sparsePDeriv_iff] at ht₀
      obtain ⟨t₁, ht₁, ht₀'⟩ := ht₀
      obtain ⟨_, hlen0, _⟩ := sparsePDerivTerm_mem ht₀'
      have h1 := hspec.2.2.1 t₁ ht₁
      change t₀.2.length ≤ 3
      omega
  let inv : RealZeroInput → List ℕ → List IntMat → Prop := fun x consumed st =>
    st = consumed.foldl (stepFn (parFn x)) (initFn x)
  have hres := foldlWith_spec (step := stepFn) hpar hlist hinit hstep inv
    (fun _ => rfl)
    (fun _ _ _ _ _ hst => by
      dsimp only [inv] at hst ⊢
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hst])
    hsize
    (fun x consumed st hpref hst => by
      subst hst
      have hlen_x := length_input_bounds x
      by_cases hv : validRealZeroInput x = true
      · simp only [hv, ↓reduceIte] at hpref
        have hspec := validRealZeroInput_spec hv
        obtain ⟨hD_eq, _, _, hU_eq⟩ := padded_params_eq hv
        have hd_le : consumed.length ≤ 4 * x.1.1 + 1 := by
          have := hpref.length_le; simpa using this
        have hcons_eq : consumed = List.range consumed.length := prefix_range_eq hpref
        have hfold_eq : consumed.foldl (stepFn (parFn x)) (initFn x) =
            (List.range consumed.length).foldl
              (dpStep x.1.1 (5 ^ x.1.1)
                ((List.range x.1.1).map fun k =>
                  sparseCriticalLower x.2.1
                    ((2 ^ criticalParameterExponent x.1.1 5 x.1.2 : ℕ) : ℤ) k))
              (List.replicate x.1.1 (matZero (5 ^ x.1.1))) := by
          have heq_step : ∀ (L : List ℕ) (acc : List IntMat),
              L.foldl (stepFn (parFn x)) acc =
              L.foldl (dpStep x.1.1 (5 ^ x.1.1)
                ((List.range x.1.1).map fun k =>
                  sparseCriticalLower x.2.1
                    ((2 ^ criticalParameterExponent x.1.1 5 x.1.2 : ℕ) : ℤ) k)) acc := by
            intro L
            induction L with
            | nil => intro _; rfl
            | cons d L ih =>
              intro acc
              simp only [List.foldl_cons]
              have h1 : stepFn (parFn x) acc d =
                  dpStep x.1.1 (5 ^ x.1.1)
                    ((List.range x.1.1).map fun k => sparseCriticalLower x.2.1 (paddedU x) k)
                    acc d := by
                dsimp only [stepFn, parFn]; rw [hD_eq]
                exact dpStepCapped_eq_dpStep (hlow_deg x hv) acc d
              rw [h1, hU_eq, ih]
          conv_lhs => rw [hcons_eq, heq_step]
          dsimp only [initFn]; rw [hD_eq]
        rw [hfold_eq]
        have hbm := (buildMulMats_spec (s := criticalParameterExponent x.1.1 5 x.1.2)
          hspec.2.2.2 hspec.2.2.1 hspec.2.1).2.2 consumed.length hd_le
        have hR_le := criticalSystemCoeffNormExponent_le x.1.1 x.1.2
        have hS_le := criticalParameterExponent_le x.1.1 x.1.2
        have hbound_e : (criticalSystemCoeffNormExponent x.1.1 5 x.1.2 +
            criticalParameterExponent x.1.1 5 x.1.2) * (4 * x.1.1 + 1) + 1 ≤ Bfn x := by
          dsimp only [Bfn]
          have h1 : (5 ^ x.1.1 + x.1.2 + 1) ^ 4 ≤
              (2 * ((encRealZeroInput x).length + 1) + 1) ^ 4 :=
            Nat.pow_le_pow_left (by omega) 4
          have h2 : criticalSystemCoeffNormExponent x.1.1 5 x.1.2 +
              criticalParameterExponent x.1.1 5 x.1.2 ≤
              33 * ((encRealZeroInput x).length + 1) + ((encRealZeroInput x).length + 1) + 4 +
                2000 * (2 * ((encRealZeroInput x).length + 1) + 1) ^ 4 := by
            omega
          exact Nat.add_le_add_right (Nat.mul_le_mul h2 (by omega)) 1
        refine (length_encList_le encIntMat _
          (b := ((encRealZeroInput x).length + 1) *
            (2 * (((encRealZeroInput x).length + 1) * (2 * (Bfn x + 1) + 1)) + 1))
          fun A hA => length_encIntMat_le
            (by have := (hbm.1.2.1 A hA).1; omega)
            (fun col hcol => by have := (hbm.1.2.1 A hA).2 col hcol; omega)
            (fun col hcol z hz => by
              have hz_le := hbm.2 A hA col hcol z hz
              rw [← pow_mul] at hz_le
              have hs_le : z.natAbs.size ≤
                  (criticalSystemCoeffNormExponent x.1.1 5 x.1.2 +
                    criticalParameterExponent x.1.1 5 x.1.2) * (4 * x.1.1 + 1) + 1 :=
                Nat.size_le.mpr (hz_le.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
              omega)).trans ?_
        exact Nat.mul_le_mul_right _ (by have := hbm.1.1; omega)
      · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hpref
        have hnil : consumed = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hpref.length_le)
        subst hnil
        simp only [List.foldl_nil]
        refine (length_encList_le encIntMat (initFn x)
          (b := ((encRealZeroInput x).length + 1) *
            (2 * (((encRealZeroInput x).length + 1) * (2 * (Bfn x + 1) + 1)) + 1))
          fun A hA => ?_).trans (by
            have : (initFn x).length = x.1.1 := by simp [initFn]
            exact Nat.mul_le_mul_right _ (by omega))
        simp only [initFn, List.mem_replicate] at hA
        rw [hA.2]
        refine length_encIntMat_le (by rw [matZero_length]; omega)
          (fun col hcol => by
            rw [mem_matZero_iff] at hcol
            rw [hcol.2, vecZero_length]; omega)
          (fun col hcol z hz => by
            rw [mem_matZero_iff] at hcol
            rw [hcol.2, mem_vecZero_iff] at hz
            rw [hz.2]; simp))
  exact hres.1.of_enc_eq fun _ => rfl

private theorem paddedDeformedMat_polyTime :
    ComputableInPolyTime paddedDeformedMat encRealZeroInput encIntMat := by
  obtain ⟨hD, _, _, hU⟩ := paddedParams_polyTime
  have hM := paddedMulMats_polyTime
  exact buildDeformedMat4_polyTime (by fun_prop) hD (by fun_prop) hU hM

private theorem matMul_entry_bound {D B₁ B₂ : ℕ} {A B : IntMat}
    (hA : ∀ col ∈ A, ∀ z ∈ col, z.natAbs ≤ B₁)
    (hB : ∀ col ∈ B, ∀ z ∈ col, z.natAbs ≤ B₂) :
    (matMul D A B).length = D ∧
      (∀ col ∈ matMul D A B, col.length = D) ∧
      ∀ col ∈ matMul D A B, ∀ z ∈ col, z.natAbs ≤ D * (B₁ * B₂) := by
  have hgetA : ∀ j i : ℕ, ((A.getD j []).getD i 0).natAbs ≤ B₁ := by
    intro j i
    by_cases hj : j < A.length
    · rw [List.getD_eq_getElem _ _ hj]
      by_cases hi : i < A[j].length
      · rw [List.getD_eq_getElem _ _ hi]
        exact hA _ (List.getElem_mem hj) _ (List.getElem_mem hi)
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]; simp
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]; simp
  have hgetB : ∀ j i : ℕ, ((B.getD j []).getD i 0).natAbs ≤ B₂ := by
    intro j i
    by_cases hj : j < B.length
    · rw [List.getD_eq_getElem _ _ hj]
      by_cases hi : i < B[j].length
      · rw [List.getD_eq_getElem _ _ hi]
        exact hB _ (List.getElem_mem hj) _ (List.getElem_mem hi)
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]; simp
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]; simp
  have hsum_le : ∀ (L : List ℕ) (f : ℕ → ℤ) (C : ℕ), (∀ k ∈ L, (f k).natAbs ≤ C) →
      (L.map f).sum.natAbs ≤ L.length * C := by
    intro L f C hf
    induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
      exact ((Int.natAbs_add_le _ _).trans
        (Nat.add_le_add (hf a List.mem_cons_self)
          (ih fun k hk => hf k (List.mem_cons_of_mem a hk)))).trans (by omega)
  refine ⟨matMul_length _ _ _, fun col hcol => ?_, fun col hcol z hz => ?_⟩
  · rw [mem_matMul_iff] at hcol
    obtain ⟨j, _, rfl⟩ := hcol; exact matApply_length _ _ _
  · rw [mem_matMul_iff] at hcol
    obtain ⟨j, _, rfl⟩ := hcol
    rw [mem_matApply_iff] at hz
    obtain ⟨i, _, rfl⟩ := hz
    refine (hsum_le (List.range D) _ (B₁ * B₂) fun k _ => ?_).trans (by simp)
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (hgetA k i) (hgetB j k)

private theorem paddedTraceList_polyTime :
    ComputableInPolyTime paddedTraceList encRealZeroInput encIntVec := by
  obtain ⟨hD, _, _, _⟩ := paddedParams_polyTime
  have hM := paddedDeformedMat_polyTime
  obtain ⟨dM, eM, hdM⟩ := hM.exists_degree
  obtain ⟨cM, hcM⟩ := hdM.2
  let stepFn : (ℕ × IntMat) → (IntMat × List ℤ) → ℕ → IntMat × List ℤ :=
    fun p st _ =>
      let nxt := matMul p.1 st.1 p.2
      (nxt, st.2 ++ [matTrace p.1 nxt])
  have hpar := hD.prod hM
  have hlist : ComputableInPolyTime
      (fun x : RealZeroInput => if validRealZeroInput x then List.range (paddedDim x) else [])
      encRealZeroInput (encList encUnary) := by
    polytime
  have hinit : ComputableInPolyTime
      (fun x : RealZeroInput => (matId (paddedDim x), ([] : List ℤ)))
      encRealZeroInput (encPair encIntMat encIntVec) := by
    polytime
  have hstep : ComputableInPolyTime
      (fun p : ((ℕ × IntMat) × (IntMat × List ℤ)) × ℕ => stepFn p.1.1 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encIntMat) (encPair encIntMat encIntVec)) encUnary)
      (encPair encIntMat encIntVec) := by
    polytime [stepFn]
  let bitsM : RealZeroInput → ℕ := fun x => cM * ((encRealZeroInput x).length + 1) ^ eM
  let entryBits : RealZeroInput → ℕ := fun x =>
    paddedDim x * (paddedDim x + bitsM x) + paddedDim x + 2
  let sizeFn : RealZeroInput → ℕ := fun x =>
    let L := (encRealZeroInput x).length + 1
    let mS := L * (2 * (L * (2 * (entryBits x + 1) + 1)) + 1)
    let tS := L * (2 * (entryBits x + 1) + 1)
    3 * mS + tS + 2
  have hsize : PolyBounded (fun x => (encRealZeroInput x).length) sizeFn := by
    refine DegreeBounded.polyBounded (d := eM + 4) ⟨100 * (cM + 10), fun x => ?_⟩
    set L := (encRealZeroInput x).length + 1
    have hL : 1 ≤ L := Nat.succ_pos _
    have hD_le : paddedDim x ≤ L := by have := (length_input_bounds x).2.2; omega
    have hLe : 1 ≤ L ^ eM := Nat.one_le_pow _ _ hL
    have heb : entryBits x ≤ (cM + 4) * L ^ (eM + 2) := by
      change paddedDim x * (paddedDim x + cM * L ^ eM) + paddedDim x + 2 ≤ (cM + 4) * L ^ (eM + 2)
      have h1 : paddedDim x + cM * L ^ eM ≤ (cM + 1) * L ^ (eM + 1) := by
        have : L ≤ L ^ (eM + 1) := Nat.le_self_pow (by omega) L
        have : L ^ eM ≤ L ^ (eM + 1) := Nat.pow_le_pow_right hL (Nat.le_succ _)
        nlinarith
      have h2 : paddedDim x * (paddedDim x + cM * L ^ eM) ≤ (cM + 1) * L ^ (eM + 2) := by
        calc paddedDim x * (paddedDim x + cM * L ^ eM)
            ≤ L * ((cM + 1) * L ^ (eM + 1)) := Nat.mul_le_mul hD_le h1
          _ = (cM + 1) * L ^ (eM + 2) := by rw [pow_succ]; ring
      have h3 : paddedDim x + 2 ≤ 3 * L ^ (eM + 2) := by
        have : L ≤ L ^ (eM + 2) := Nat.le_self_pow (by omega) L
        have : 1 ≤ L ^ (eM + 2) := Nat.one_le_pow _ _ hL
        omega
      have hexp : (cM + 4) * L ^ (eM + 2) = (cM + 1) * L ^ (eM + 2) + 3 * L ^ (eM + 2) := by ring
      omega
    change 3 * (L * (2 * (L * (2 * (entryBits x + 1) + 1)) + 1)) +
        L * (2 * (entryBits x + 1) + 1) + 2 ≤ 100 * (cM + 10) * L ^ (eM + 4)
    have h1 : 2 * (entryBits x + 1) + 1 ≤ 3 * (cM + 5) * L ^ (eM + 2) := by
      have : 1 ≤ L ^ (eM + 2) := Nat.one_le_pow _ _ hL; nlinarith
    have h2 : L * (2 * (entryBits x + 1) + 1) ≤ 3 * (cM + 5) * L ^ (eM + 3) := by
      calc _ ≤ L * (3 * (cM + 5) * L ^ (eM + 2)) := Nat.mul_le_mul_left L h1
        _ = 3 * (cM + 5) * L ^ (eM + 3) := by rw [pow_succ]; ring
    have h3 : 2 * (L * (2 * (entryBits x + 1) + 1)) + 1 ≤ 7 * (cM + 5) * L ^ (eM + 3) := by
      have : 1 ≤ L ^ (eM + 3) := Nat.one_le_pow _ _ hL; nlinarith
    have h4 : L * (2 * (L * (2 * (entryBits x + 1) + 1)) + 1) ≤ 7 * (cM + 5) * L ^ (eM + 4) := by
      calc _ ≤ L * (7 * (cM + 5) * L ^ (eM + 3)) := Nat.mul_le_mul_left L h3
        _ = 7 * (cM + 5) * L ^ (eM + 4) := by rw [pow_succ]; ring
    have h5 : L ^ (eM + 3) ≤ L ^ (eM + 4) := Nat.pow_le_pow_right hL (Nat.le_succ _)
    have h6 : 1 ≤ L ^ (eM + 4) := Nat.one_le_pow _ _ hL
    nlinarith
  let inv : RealZeroInput → List ℕ → IntMat × List ℤ → Prop := fun x consumed st =>
    st.1.length = paddedDim x ∧
      (∀ col ∈ st.1, col.length = paddedDim x) ∧
      (∀ col ∈ st.1, ∀ z ∈ col,
        z.natAbs ≤ (paddedDim x * 2 ^ bitsM x) ^ consumed.length) ∧
      st.2.length = consumed.length ∧
      ∀ z ∈ st.2, z.natAbs ≤ paddedDim x * (paddedDim x * 2 ^ bitsM x) ^ consumed.length
  have hM_bound : ∀ x col z, col ∈ paddedDeformedMat x → z ∈ col → z.natAbs ≤ 2 ^ bitsM x := by
    intro x col z hcol hz
    have hs := size_of_mem_encIntMat hcol hz
    have hlen : (encIntMat (paddedDeformedMat x)).length ≤ bitsM x := hcM x
    exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hres := foldlWith_spec (step := stepFn) hpar hlist hinit hstep inv
    (fun x => by
      refine ⟨matId_length _, fun col hcol => ?_, fun col hcol z hz => ?_, rfl, fun _ h => by
        simp at h⟩
      · rw [mem_matId_iff] at hcol
        obtain ⟨j, _, rfl⟩ := hcol; exact vecUnit_length _ _
      · rw [mem_matId_iff] at hcol
        obtain ⟨j, _, rfl⟩ := hcol
        rw [mem_vecUnit_iff] at hz
        obtain ⟨i, _, rfl⟩ := hz
        split_ifs <;> simp)
    (fun x consumed st v _ hinv => by
      dsimp only [inv, stepFn] at hinv ⊢
      have hmul := matMul_entry_bound (D := paddedDim x) hinv.2.2.1 (fun col hcol z hz =>
        hM_bound x col z hcol hz)
      have hpow_eq : paddedDim x * ((paddedDim x * 2 ^ bitsM x) ^ consumed.length * 2 ^ bitsM x) =
          (paddedDim x * 2 ^ bitsM x) ^ (consumed.length + 1) := by
        rw [pow_succ]; ring
      have hnxt_b : ∀ col ∈ matMul (paddedDim x) st.1 (paddedDeformedMat x), ∀ z ∈ col,
          z.natAbs ≤ (paddedDim x * 2 ^ bitsM x) ^ (consumed.length + 1) := fun col hcol z hz =>
        (hmul.2.2 col hcol z hz).trans_eq hpow_eq
      have htr_le :
          (matTrace (paddedDim x) (matMul (paddedDim x) st.1 (paddedDeformedMat x))).natAbs ≤
            paddedDim x * (paddedDim x * 2 ^ bitsM x) ^ (consumed.length + 1) := by
        have hsum_le : ∀ (L : List ℕ) (f : ℕ → ℤ) (C : ℕ), (∀ k ∈ L, (f k).natAbs ≤ C) →
            (L.map f).sum.natAbs ≤ L.length * C := by
          intro L f C hf
          induction L with
          | nil => simp
          | cons a L ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
            exact ((Int.natAbs_add_le _ _).trans
              (Nat.add_le_add (hf a List.mem_cons_self)
                (ih fun k hk => hf k (List.mem_cons_of_mem a hk)))).trans (by omega)
        refine (hsum_le (List.range (paddedDim x)) _
          ((paddedDim x * 2 ^ bitsM x) ^ (consumed.length + 1)) fun i hi => ?_).trans (by simp)
        have hi' : i < paddedDim x := List.mem_range.mp hi
        set nxt := matMul (paddedDim x) st.1 (paddedDeformedMat x)
        have hlen1 : i < nxt.length := hmul.1.symm ▸ hi'
        rw [List.getD_eq_getElem _ _ hlen1]
        have hlen2 : i < nxt[i].length := (hmul.2.1 _ (List.getElem_mem hlen1)).symm ▸ hi'
        rw [List.getD_eq_getElem _ _ hlen2]
        exact hnxt_b _ (List.getElem_mem hlen1) _ (List.getElem_mem hlen2)
      refine ⟨hmul.1, hmul.2.1, fun col hcol z hz => by
        simpa [List.length_append] using hnxt_b col hcol z hz,
        by simp [hinv.2.2.2.1], fun z hz => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · have hprev := hinv.2.2.2.2 z hz
        rcases Nat.eq_zero_or_pos (paddedDim x) with h0 | hpos
        · simpa [h0] using hprev
        · have hstep_le : (paddedDim x * 2 ^ bitsM x) ^ consumed.length ≤
              (paddedDim x * 2 ^ bitsM x) ^ (consumed.length + 1) :=
            Nat.pow_le_pow_right (Nat.mul_pos hpos (Nat.two_pow_pos _)) (Nat.le_succ _)
          simpa [List.length_append] using hprev.trans (Nat.mul_le_mul_left _ hstep_le)
      · simpa [List.length_append] using htr_le)
    hsize
    (fun x consumed st hpref hinv => by
      have hlen_x := length_input_bounds x
      have hlen_list :
          (if validRealZeroInput x then List.range (paddedDim x) else []).length ≤ paddedDim x := by
        split_ifs <;> simp
      have hc_le : consumed.length ≤ paddedDim x := hpref.length_le.trans hlen_list
      have hD_le_pow : paddedDim x ≤ 2 ^ paddedDim x := by
        have : paddedDim x < 2 ^ paddedDim x := Nat.lt_two_pow_self
        omega
      have hpow_le : (paddedDim x * 2 ^ bitsM x) ^ consumed.length ≤
          2 ^ (paddedDim x * (paddedDim x + bitsM x)) := by
        calc (paddedDim x * 2 ^ bitsM x) ^ consumed.length
            ≤ (2 ^ paddedDim x * 2 ^ bitsM x) ^ consumed.length :=
              Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hD_le_pow) _
          _ = (2 ^ (paddedDim x + bitsM x)) ^ consumed.length := by rw [← pow_add]
          _ = 2 ^ ((paddedDim x + bitsM x) * consumed.length) := by rw [← pow_mul]
          _ ≤ 2 ^ (paddedDim x * (paddedDim x + bitsM x)) :=
              Nat.pow_le_pow_right (by decide)
                (by rw [mul_comm]; exact Nat.mul_le_mul_right _ hc_le)
      have h1 : (encIntMat st.1).length ≤
          ((encRealZeroInput x).length + 1) *
            (2 * (((encRealZeroInput x).length + 1) * (2 * (entryBits x + 1) + 1)) + 1) :=
        length_encIntMat_le (by omega) (fun col hcol => by have := hinv.2.1 col hcol; omega)
          (fun col hcol z hz => by
            have hz1 := (hinv.2.2.1 col hcol z hz).trans hpow_le
            exact Nat.size_le.mpr (hz1.trans_lt (Nat.pow_lt_pow_right (by decide) (by
              dsimp only [entryBits]; omega))))
      have h2 : (encIntVec st.2).length ≤
          ((encRealZeroInput x).length + 1) * (2 * (entryBits x + 1) + 1) :=
        (length_encIntVec_le fun z hz => by
          have hz1 := (hinv.2.2.2.2 z hz).trans (Nat.mul_le_mul hD_le_pow hpow_le)
          rw [← pow_add] at hz1
          exact Nat.size_le.mpr (hz1.trans_lt (Nat.pow_lt_pow_right (by decide) (by
            dsimp only [entryBits]; omega)))).trans
          (Nat.mul_le_mul_right _ (by omega))
      rw [length_encPair]
      dsimp only [sizeFn]
      omega)
  exact hres.1.snd'.of_enc_eq fun _ => rfl

private theorem paddedCharpolyRev_polyTime :
    ComputableInPolyTime paddedCharpolyRev encRealZeroInput encIntVec := by
  obtain ⟨hD, _, _, _⟩ := paddedParams_polyTime
  let stepFn : List ℤ → List ℤ → ℕ → List ℤ := fun trs cs k =>
    let s := -((List.range (k + 1)).map fun j => cs.getD (k - j) 0 * trs.getD j 0).sum
    cs ++ [intDivNat s (k + 1)]
  have hpar := paddedTraceList_polyTime
  have hlist : ComputableInPolyTime
      (fun x : RealZeroInput => if validRealZeroInput x then List.range (paddedDim x) else [])
      encRealZeroInput (encList encUnary) := by
    polytime
  have hinit : ComputableInPolyTime (fun _ : RealZeroInput => [(1 : ℤ)])
      encRealZeroInput encIntVec := const [(1 : ℤ)]
  have hstep : ComputableInPolyTime
      (fun p : (List ℤ × List ℤ) × ℕ => stepFn p.1.1 p.1.2 p.2)
      (encPair (encPair encIntVec encIntVec) encUnary) encIntVec := by
    polytime [stepFn]
  let Bfn : RealZeroInput → ℕ := fun x =>
    let L := (encRealZeroInput x).length + 1
    500 * (2 * L + 1) ^ 3 + 2000 * (2 * L + 1) ^ 4 * (L * (7 + 5 * L)) + 2
  let sizeFn : RealZeroInput → ℕ := fun x =>
    let L := (encRealZeroInput x).length + 1
    (L + 1) * (2 * (Bfn x + 1) + 1)
  have hsize : PolyBounded (fun x => (encRealZeroInput x).length) sizeFn := by
    refine DegreeBounded.polyBounded (d := 7) ⟨50000000, fun x => ?_⟩
    set L := (encRealZeroInput x).length + 1
    have hL : 1 ≤ L := Nat.succ_pos _
    have hB : Bfn x ≤ 2000000 * L ^ 6 := by
      change 500 * (2 * L + 1) ^ 3 + 2000 * (2 * L + 1) ^ 4 * (L * (7 + 5 * L)) + 2 ≤
        2000000 * L ^ 6
      have h1 : (2 * L + 1) ^ 3 ≤ (3 * L) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have h2 : (2 * L + 1) ^ 4 ≤ (3 * L) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      have h3 : (3 * L) ^ 3 = 27 * L ^ 3 := by ring
      have h4 : (3 * L) ^ 4 = 81 * L ^ 4 := by ring
      have h5 : L ^ 3 ≤ L ^ 6 := Nat.pow_le_pow_right hL (by decide)
      have h6 : L * (7 + 5 * L) ≤ 12 * L ^ 2 := by nlinarith
      have h7 : (2 * L + 1) ^ 4 * (L * (7 + 5 * L)) ≤ (81 * L ^ 4) * (12 * L ^ 2) :=
        Nat.mul_le_mul (by omega) h6
      have h8 : (81 * L ^ 4) * (12 * L ^ 2) = 972 * L ^ 6 := by ring
      have h7' : 2000 * (2 * L + 1) ^ 4 * (L * (7 + 5 * L)) ≤ 2000 * (972 * L ^ 6) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left 2000 (h7.trans_eq h8)
      have h1L6 : 1 ≤ L ^ 6 := Nat.one_le_pow 6 L hL
      omega
    change (L + 1) * (2 * (Bfn x + 1) + 1) ≤ 50000000 * L ^ 7
    have h1L6 : 1 ≤ L ^ 6 := Nat.one_le_pow 6 L hL
    have hstep1 : 2 * (Bfn x + 1) + 1 ≤ 5000000 * L ^ 6 := by omega
    have hstep2 : (L + 1) * (2 * (Bfn x + 1) + 1) ≤ (2 * L) * (5000000 * L ^ 6) :=
      Nat.mul_le_mul (by omega) hstep1
    have hstep3 : (2 * L) * (5000000 * L ^ 6) = 10000000 * L ^ 7 := by ring
    omega
  let inv : RealZeroInput → List ℕ → List ℤ → Prop := fun x consumed st =>
    st = consumed.foldl (stepFn (paddedTraceList x)) [(1 : ℤ)]
  have hres := foldlWith_spec (step := stepFn) hpar hlist hinit hstep inv
    (fun _ => rfl)
    (fun _ _ _ _ _ hst => by
      dsimp only [inv] at hst ⊢
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hst])
    hsize
    (fun x consumed st hpref hst => by
      subst hst
      have hlen_x := length_input_bounds x
      by_cases hv : validRealZeroInput x = true
      · simp only [hv, ↓reduceIte] at hpref
        have hspec := validRealZeroInput_spec hv
        obtain ⟨hD_eq, hH_eq, hS_eq, hU_eq⟩ := padded_params_eq hv
        have ht_le : consumed.length ≤ 5 ^ x.1.1 := by
          have := hpref.length_le; rw [List.length_range, hD_eq] at this; exact this
        have hcons_eq : consumed = List.range consumed.length := prefix_range_eq hpref
        rw [hcons_eq]
        have hF5 : (sparseToMvPoly x.1.1 x.2.1).totalDegree ≤ 5 :=
          (totalDegree_sparseToMvPoly_le hspec.2.2.1).trans (by decide)
        set s := criticalParameterExponent x.1.1 5 x.1.2
        set u : ℤ := ((2 ^ s : ℕ) : ℤ)
        have hu_eq : u = (2 : ℤ) ^ s := by simp [u]
        have hbm := (buildMulMats_spec (s := s) hspec.2.2.2 hspec.2.2.1 hspec.2.1).2.1
        have hMrep := buildDeformedMat_represents (u := u) hspec.2.2.2 hbm
        have hM_eq : paddedDeformedMat x =
            buildDeformedMat x.1.1 x.2.1 u (buildMulMats x.1.1 x.2.1 u) := by
          unfold paddedDeformedMat
          rw [hD_eq, paddedMulMats_eq hv, hU_eq,
            buildDeformedMat4_eq_buildDeformedMat hspec.2.2.1]
        have htr_eq : paddedTraceList x = traceList (5 ^ x.1.1) (paddedDeformedMat x) := by
          unfold paddedTraceList; rw [traceList_eq_foldl]; simp only [hv, ↓reduceIte, hD_eq]
        set r := criticalLower 5 (fun i : Fin x.1.1 => (separatedCenters 5 i : ℤ)) u
          (sparseToMvPoly x.1.1 x.2.1)
        set hr := criticalLower_degree 5 (by omega) _ _ _ hF5
        set v := deformedPolynomial 5 (fun i : Fin x.1.1 => (separatedCenters 5 i : ℤ)) u
          (sparseToMvPoly x.1.1 x.2.1)
        set M₂ := multiplicationMatrix (by omega : 1 ≤ 5) r hr v
        have htrs : ∀ j < 5 ^ x.1.1, (paddedTraceList x).getD j 0 = (M₂ ^ (j + 1)).trace := by
          intro j hj
          rw [htr_eq, hM_eq]
          exact ((traceList_prefix_spec hMrep (5 ^ x.1.1)).2.2 j hj).trans
            (ourMulMat_trace_pow_eq r hr v (j + 1))
        have hnewt := newtonCharpolyRev_prefix_spec M₂ htrs consumed.length ht_le
        have hlen_n :
            ((List.range consumed.length).foldl (stepFn (paddedTraceList x)) [1]).length =
              consumed.length + 1 := hnewt.1
        have hq_norm := coeffNorm1_valuePolynomial_at_pow_two_le (ell := 5) (by decide)
          (sparseToMvPoly x.1.1 x.2.1) hF5 hspec.2.1 s
        have hM2_charpoly : M₂.charpoly =
            valuePolynomial (by omega : 1 ≤ 5) (fun i => (separatedCenters 5 i : ℤ)) (2 ^ s)
              (sparseToMvPoly x.1.1 x.2.1) hF5 := by
          unfold valuePolynomial; simp only [M₂, r, v, hu_eq]
        have hcard : Fintype.card (NormalIndex x.1.1 5) = 5 ^ x.1.1 := by simp [NormalIndex]
        have hB_le : parametricValueCoeffNormExponent x.1.1 5 x.1.2 +
            s * (5 ^ x.1.1 * (5 + 2 + x.1.1 * 5)) + 1 ≤ Bfn x := by
          dsimp only [Bfn]
          have hH1 := parametricValueCoeffNormExponent_le x.1.1 x.1.2
          have hS1 := criticalParameterExponent_le x.1.1 x.1.2
          have hD1 : 5 ^ x.1.1 ≤ (encRealZeroInput x).length + 1 := by omega
          have hP3 : (5 ^ x.1.1 + x.1.2 + 1) ^ 3 ≤
              (2 * ((encRealZeroInput x).length + 1) + 1) ^ 3 :=
            Nat.pow_le_pow_left (by omega) 3
          have hP4 : (5 ^ x.1.1 + x.1.2 + 1) ^ 4 ≤
              (2 * ((encRealZeroInput x).length + 1) + 1) ^ 4 :=
            Nat.pow_le_pow_left (by omega) 4
          have hm1 : 5 ^ x.1.1 * (5 + 2 + x.1.1 * 5) ≤
              ((encRealZeroInput x).length + 1) * (7 + 5 * ((encRealZeroInput x).length + 1)) :=
            Nat.mul_le_mul hD1 (by omega)
          have hm2 : s * (5 ^ x.1.1 * (5 + 2 + x.1.1 * 5)) ≤
              2000 * (2 * ((encRealZeroInput x).length + 1) + 1) ^ 4 *
                (((encRealZeroInput x).length + 1) *
                  (7 + 5 * ((encRealZeroInput x).length + 1))) :=
            Nat.mul_le_mul (hS1.trans (Nat.mul_le_mul_left _ hP4)) hm1
          omega
        refine (length_encIntVec_le (B := Bfn x) fun z hz => ?_).trans
          (Nat.mul_le_mul_right _ (by omega))
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
        have hkle : k ≤ consumed.length := by omega
        have hget : ((List.range consumed.length).foldl (stepFn (paddedTraceList x)) [1])[k] =
            M₂.charpolyRev.coeff k := by
          rw [← List.getD_eq_getElem _ 0 hk]
          exact hnewt.2 k hkle
        have hk_card : k ≤ Fintype.card (NormalIndex x.1.1 5) := by omega
        rw [hget, show k = Fintype.card (NormalIndex x.1.1 5) -
            (Fintype.card (NormalIndex x.1.1 5) - k) by omega,
          Matrix.coeff_charpolyRev_card_sub M₂ _ (by omega), hM2_charpoly]
        have hz_le := (Polynomial.natAbs_coeff_le_coeffNorm1
          (valuePolynomial (by omega : 1 ≤ 5) (fun i => (separatedCenters 5 i : ℤ)) (2 ^ s)
            (sparseToMvPoly x.1.1 x.2.1) hF5)
          (Fintype.card (NormalIndex x.1.1 5) - k)).trans hq_norm
        have hs_le : ((valuePolynomial (by omega : 1 ≤ 5)
            (fun i => (separatedCenters 5 i : ℤ)) (2 ^ s)
            (sparseToMvPoly x.1.1 x.2.1) hF5).coeff
              (Fintype.card (NormalIndex x.1.1 5) - k)).natAbs.size ≤
            parametricValueCoeffNormExponent x.1.1 5 x.1.2 +
              s * (5 ^ x.1.1 * (5 + 2 + x.1.1 * 5)) + 1 :=
          Nat.size_le.mpr (hz_le.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
        omega
      · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hpref
        have hnil : consumed = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hpref.length_le)
        subst hnil
        simp only [List.foldl_nil]
        refine (length_encIntVec_le (B := Bfn x) fun z hz => ?_).trans
          (Nat.mul_le_mul_right _ (by simp))
        simp only [List.mem_singleton] at hz; subst hz
        have h1s : (1 : ℤ).natAbs.size = 1 := by decide
        rw [h1s]; dsimp only [Bfn]; omega)
  exact hres.1.of_enc_eq fun _ => rfl

end FoldProofs

/-- `decideRealZeroPadded` is unconditionally computable in polynomial time on multi-tape Turing
machines. -/
theorem decideRealZeroPadded_computableInPolyTime :
    ComputableInPolyTime decideRealZeroPadded encRealZeroInput encBool := by
  obtain ⟨_, hH, _, _⟩ := paddedParams_polyTime
  have hcs : ComputableInPolyTime
      (fun x : RealZeroInput => (paddedCharpolyRev x).reverse.map fun z : ℤ => (z : ℚ))
      encRealZeroInput encRatPoly :=
    (map rat_intCast).comp ((listReverse encIntBin).comp paddedCharpolyRev_polyTime)
  have hseq := sturmSeqList_computableInPolyTime.comp hcs
  have hlo : ComputableInPolyTime
      (fun x : RealZeroInput =>
        -((Cslib.RealRoot.cauchyBoundNat ((paddedCharpolyRev x).reverse.map fun z : ℤ => (z : ℚ)) :
          ℕ) : ℚ))
      encRealZeroInput encRat :=
    rat_neg.comp (rat_natCast.comp (cauchyBoundNat_computableInPolyTime.comp hcs))
  have hhi : ComputableInPolyTime
      (fun x : RealZeroInput => ((2 ^ (paddedH x + 1) : ℕ) : ℚ))
      encRealZeroInput encRat :=
    rat_natCast.comp (binary_two_pow.comp (unary_add' hH (const 1)))
  have hv_hi := sturmVariationsList_computableInPolyTime.comp (hseq.prod hhi)
  have hv_lo := sturmVariationsList_computableInPolyTime.comp (hseq.prod hlo)
  exact (unary_lt' hv_hi hv_lo).of_enc_eq fun _ => rfl

/-- End-to-end deterministic exponential-time complexity of `decideRealZero`:
there is a computable decider running in `O(2 ^ (C * n) + (|enc(n, b, F)| + 1) ^ d)` time that
agrees with `decideRealZero n b F` on every valid degree-`≤ 4` bounded sparse polynomial. -/
theorem decideRealZero_computableInO :
    ∃ (C d : ℕ) (dec : (ℕ × ℕ) × SparsePoly → Bool), 1 ≤ C ∧
      ComputableInO dec (encPair (encPair encUnary encUnary) encSparsePoly) encBool
        (fun p => 2 ^ (C * p.1.1) +
          ((encPair (encPair encUnary encUnary) encSparsePoly p).length + 1) ^ d)
        (fun p => 2 ^ (C * p.1.1) +
          ((encPair (encPair encUnary encUnary) encSparsePoly p).length + 1) ^ d) ∧
      ∀ p : (ℕ × ℕ) × SparsePoly,
        (p.2.map fun t => t.1.natAbs).sum ≤ 2 ^ p.1.2 →
        (∀ t ∈ p.2, t.2.length ≤ 4) →
        (∀ t ∈ p.2, ∀ v ∈ t.2, v < p.1.1) →
        dec p = decideRealZero p.1.1 p.1.2 p.2 := by
  let encP := encPair (encPair encUnary encUnary) encSparsePoly
  have hreassoc : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × SparsePoly) × List Bool => (q.1.1, (q.1.2, q.2)))
      (encPair encP encBits) encRealZeroInput :=
    ((fst encP encBits).fst').prod (((fst encP encBits).snd').prod (snd encP encBits))
  have hf := decideRealZeroPadded_computableInPolyTime.comp hreassoc
  have hk : ComputableInPolyTime (fun p : (ℕ × ℕ) × SparsePoly => 3 * p.1.1) encP encNat :=
    binary_mul' (const 3) (unary_to_binary.comp ((fst _ _).fst'))
  obtain ⟨C, d, hC, hcomp⟩ := computableInO_of_polyTime_with_expPad hf hk
  refine ⟨3 * C, d, fun p => decideRealZeroPadded (p.1, (p.2, expPad (3 * p.1.1))), by omega,
    ?_, fun p hsum hdeg hvars => ?_⟩
  · refine hcomp.mono 1 (fun p => ?_) (fun p => ?_)
    all_goals
      dsimp only [encP]
      simp only [show C * (3 * p.1.1) = 3 * C * p.1.1 by ring, one_mul]
      omega
  · have h5le : 5 ^ p.1.1 ≤ (expPad (3 * p.1.1)).length := by
      rw [expPad_length, show 2 ^ (3 * p.1.1) = 8 ^ p.1.1 by rw [pow_mul]; rfl]
      exact Nat.pow_le_pow_left (by decide) p.1.1
    have hv : validRealZeroInput (p.1, (p.2, expPad (3 * p.1.1))) = true :=
      (validRealZeroInput_eq_true_iff _).mpr
        ⟨⟨h5le, hsum⟩, fun t ht => ⟨hdeg t ht, fun v hv => hvars t ht v hv⟩⟩
    exact decideRealZeroPadded_eq_decideRealZero hv

end Papers.arxiv_2308_10600
