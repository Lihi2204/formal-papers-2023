module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prayaag Venkat, "Efficient Algorithms for
   Certifying Lower Bounds on the Discrepancy of Random Matrices", lipics-itcs-2023-98, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.98. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_98.StackedBridge
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Certification Theorems (Theorems 1–4)

This module proves the four headline certification theorems of `lipics-itcs-2023-98` ("Efficient
Algorithms for Certifying Lower Bounds on the Discrepancy of Random Matrices", LIPIcs ITCS 2023):

* **Theorem 1** (`gaussianDetCertifier`, `gaussianDetCertifier_computableInPolyTime`,
  `gaussianDetCertifier_sound`, `theorem1_gaussian_det_certification`): deterministic
  polynomial-time algorithm certifying `disc(A) > exp(-10 n^2 / m)` w.h.p. on i.i.d. `N(0, 1)`
  matrices `A ∈ ℝ^{m × n}` (`1 ≤ m ≤ n`).
* **Theorem 2** (`gaussianNondetVerifier`, `gaussianNondetVerifier_computableInPolyTime`,
  `gaussianNondetVerifier_sound_exp`, `theorem2_gaussian_nondet_certification`): polynomial-time
  verifiable polynomial-length certificates certifying `disc(A) ≥ exp(-38 n log n / m)` w.h.p.
  on i.i.d. `N(0, 1)` matrices `A ∈ ℝ^{m × n}` (`1 ≤ m ≤ n`).
* **Theorem 3** (`intPartDetCertifier`, `intPartDetCertifier_computableInPolyTime`,
  `intPartDetCertifier_sound`, `theorem3_intPart_det_certification`): deterministic
  polynomial-time algorithm certifying `¬ HasPerfectPartition a` w.h.p. on `n` uniform `b`-bit
  integers when `b ≥ 8 n^2` (`α = O(n)`).
* **Theorem 4** (`intPartNondetVerifier`, `intPartNondetVerifier_computableInPolyTime`,
  `intPartNondetVerifier_sound`, `theorem4_intPart_nondet_certification`): polynomial-time
  verifiable polynomial-length certificates certifying `¬ HasPerfectPartition a` w.h.p. on `n`
  uniform `b`-bit integers when `b ≥ 12 n (⌊log₂ n⌋ + 2)` (`α = O(log n)`).
* Concrete non-degenerate joint non-vacuity witnesses (`n = 2`) verifying strict positive
  certification for both the integer partitioning and Gaussian certifiers.
-/

public section

namespace Papers.lipics_itcs_2023_98

open Filter MeasureTheory ProbabilityTheory Topology
open Turing.MultiTapeTM ComputableInPolyTime Cslib.LinearAlgebra Cslib.Algorithms.LatticeReduction
open scoped IntTable RatTable BigOperators RealInnerProductSpace

/-! ### Theorem 1: Deterministic Gaussian Discrepancy Certification -/

/-- Precision parameter `b = 8 n^3` for Theorem 1 (`paper.md:223`). -/
@[expose] def thm1Bits (n : ℕ) : ℕ := 8 * n ^ 3

/-- Exponent parameter `d = 8 n^2 / m + 1` for Theorem 1. -/
@[expose] def thm1Exp (m n : ℕ) : ℕ := 8 * n ^ 2 / m + 1

/-- Deterministic polynomial-time discrepancy certification algorithm for Theorem 1: given the
`8 n^3`-bit truncated integer matrix table `A_int`, runs LLL-based `GapSVP` on the scaled stacked
lattice and outputs `2^{-(d+1)}` when certified (or `0` otherwise). -/
def gaussianDetCertifier (A_int : IntTable) : ℚ :=
  let m := A_int.numRows
  let n := A_int.numCols
  let b := thm1Bits n
  let d := thm1Exp m n
  if decide (1 ≤ m) && decide (m ≤ n) && decide (d + n + 1 ≤ b) then
    let s := b - d
    if !lllGapSVPIntDecider (stackedIntBasisTable A_int s, intCertRadius n s) then
      (1 / 2 : ℚ) ^ (d + 1)
    else 0
  else 0

/-- `gaussianDetCertifier` is computable in deterministic polynomial time. -/
theorem gaussianDetCertifier_computableInPolyTime :
    ComputableInPolyTime gaussianDetCertifier IntTable.enc encRat := by
  have hm : ComputableInPolyTime (fun A : IntTable => A.numRows) IntTable.enc encUnary := by
    fun_prop
  have hn : ComputableInPolyTime (fun A : IntTable => A.numCols) IntTable.enc encUnary := by
    fun_prop
  have hb : ComputableInPolyTime (fun A : IntTable => 8 * A.numCols ^ 3) IntTable.enc encUnary :=
    unary_mul' (const 8) ((unary_pow 3).comp hn)
  have hd : ComputableInPolyTime (fun A : IntTable => 8 * A.numCols ^ 2 / A.numRows + 1)
      IntTable.enc encUnary :=
    unary_add' (unary_div' (unary_mul' (const 8) ((unary_pow 2).comp hn)) hm) (const 1)
  have hs : ComputableInPolyTime
      (fun A : IntTable => 8 * A.numCols ^ 3 - (8 * A.numCols ^ 2 / A.numRows + 1))
      IntTable.enc encUnary :=
    unary_sub' hb hd
  have hcond : ComputableInPolyTime
      (fun A : IntTable =>
        decide (1 ≤ A.numRows) && decide (A.numRows ≤ A.numCols) &&
          decide ((8 * A.numCols ^ 2 / A.numRows + 1) + A.numCols + 1 ≤ 8 * A.numCols ^ 3))
      IntTable.enc encBool :=
    bool_and' (bool_and' (unary_le' (const 1) hm) (unary_le' hm hn))
      (unary_le' (unary_add' (unary_add' hd hn) (const 1)) hb)
  have harg := (stackedIntBasisTable_computableInPolyTime.comp (id'.prod hs)).prod
    (intCertRadius_computableInPolyTime.comp (hn.prod hs))
  have hdec := bool_not.comp (lllGapSVPIntDecider_computableInPolyTime.comp harg)
  have hval : ComputableInPolyTime
      (fun A : IntTable => (1 / 2 : ℚ) ^ ((8 * A.numCols ^ 2 / A.numRows + 1) + 1))
      IntTable.enc encRat :=
    rat_pow' (const (1 / 2 : ℚ)) (unary_add' hd (const 1))
  exact (hcond.ite (hdec.ite hval (const 0)) (const 0)).of_enc_eq fun _ => rfl

/-- Universal strict soundness of `gaussianDetCertifier`: whenever it outputs a positive value on
the `8 n^3`-bit truncation of `A`, that value is strictly smaller than `disc(A)`. -/
theorem gaussianDetCertifier_strict_sound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hpos : 0 < gaussianDetCertifier (truncIntTable (thm1Bits n) A)) :
    (gaussianDetCertifier (truncIntTable (thm1Bits n) A) : ℝ) < matrixDiscrepancy A := by
  unfold gaussianDetCertifier at hpos ⊢
  dsimp only at hpos ⊢
  simp only [numRows_truncIntTable, numCols_truncIntTable] at hpos ⊢
  split_ifs at hpos ⊢ with hcond hdec
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨⟨hm1, hmn⟩, hbd⟩ := hcond
    simp only [Bool.not_eq_true'] at hdec
    rw [truncIntTable_eq, stackedIntBasisTable_ofMatrix_eq] at hdec
    have hgt := lll_stacked_sound (by omega) hmn (by omega) (truncIntMatrix (thm1Bits n) A) hdec
    rw [← truncMatrix_eq_div_truncIntMatrix] at hgt
    have hreal := disc_real_gt_of_trunc_gt hbd A hgt
    simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hreal
  · simp at hpos
  · simp at hpos

/-- Universal soundness of `gaussianDetCertifier` (`paper.md:95`): for EVERY real matrix `A`,
`gaussianDetCertifier (truncIntTable (thm1Bits n) A) ≤ disc(A)`. -/
theorem gaussianDetCertifier_sound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (gaussianDetCertifier (truncIntTable (thm1Bits n) A) : ℝ) ≤ matrixDiscrepancy A := by
  by_cases hpos : 0 < gaussianDetCertifier (truncIntTable (thm1Bits n) A)
  · exact (gaussianDetCertifier_strict_sound A hpos).le
  · have hnonneg : 0 ≤ gaussianDetCertifier (truncIntTable (thm1Bits n) A) := by
      unfold gaussianDetCertifier
      dsimp only
      split_ifs <;> positivity
    have h0 : gaussianDetCertifier (truncIntTable (thm1Bits n) A) = 0 :=
      le_antisymm (not_lt.1 hpos) hnonneg
    rw [h0, Rat.cast_zero]
    exact matrixDiscrepancy_nonneg A

/-- **Theorem 1** (`paper.md:46`, `paper.md:220-228`): `gaussianDetCertifier` is a deterministic
polynomial-time algorithm that unconditionally lower-bounds `disc(A)` and, for i.i.d. standard
Gaussian `A ∈ ℝ^{m × n}` with `1 ≤ m ≤ n`, certifies `disc(A) > exp(-10 n^2 / m)` with high
probability as `n → ∞`. -/
theorem theorem1_gaussian_det_certification (m : ℕ → ℕ)
    (hm1 : ∀ᶠ n in atTop, 1 ≤ m n) (hmn : ∀ᶠ n in atTop, m n ≤ n) :
    Tendsto (fun n => (matrixMeasure (m n) n (gaussianReal 0 1)).real
      {A | (gaussianDetCertifier (truncIntTable (thm1Bits n) (Matrix.of A)) : ℝ) ≤
        Real.exp (-10 * (n : ℝ) ^ 2 / m n)}) atTop (𝓝 0) := by
  let α : ℕ → ℝ := fun n => (2 : ℝ) ^ n
  let δ : ℕ → ℝ := fun n => 1 / (2 : ℝ) ^ (thm1Exp (m n) n)
  let M : ℕ → ℝ := fun n => 4 * (n : ℝ)
  have hbad : Tendsto (fun n => (matrixMeasure (m n) n (gaussianReal 0 1)).real
      (badLatticeEvent (m n) n (truncFixed (thm1Bits n)) (α n) (δ n))) atTop (𝓝 0) := by
    refine lemma9_whp hasBoundedDensity_gaussianReal_zero_one m thm1Bits
      (fun n => truncFixed (thm1Bits n)) α δ M hm1 hmn
      (Eventually.of_forall fun n => by dsimp only [α]; exact one_le_pow₀ (by norm_num))
      (Eventually.of_forall fun n => by dsimp only [δ]; positivity)
      (by filter_upwards [eventually_ge_atTop 1] with n hn; dsimp only [M]; positivity)
      (by filter_upwards [eventually_ge_atTop 1] with n hn
          exact isBitTruncation_truncFixed (by
            dsimp only [M]; exact_mod_cast (by omega : 1 ≤ 4 * n)))
      ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop 3, hm1] with n hn3 hm1'
      dsimp only [α, δ, thm1Exp]
      have h2a : 2 * (2 : ℝ) ^ n * Real.sqrt n ≤ (2 : ℝ) ^ (2 * n) := by
        calc 2 * (2 : ℝ) ^ n * Real.sqrt n
            = (2 : ℝ) ^ n * (2 * Real.sqrt n) := by ring
          _ ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ n :=
              mul_le_mul_of_nonneg_left (two_mul_sqrt_le_two_pow hn3) (by positivity)
          _ = (2 : ℝ) ^ (2 * n) := by rw [← pow_add, two_mul]
      have hlog : Real.log (2 * (2 : ℝ) ^ n * Real.sqrt n) ≤ 2 * (n : ℝ) * Real.log 2 := by
        have h := Real.log_le_log (by positivity) h2a
        rw [Real.log_pow] at h
        push_cast at h
        linarith
      have hdiv_nat : (8 * (n : ℝ) ^ 2) / m n ≤ ((8 * n ^ 2 / m n + 1 : ℕ) : ℝ) := by
        have hlt : 8 * n ^ 2 < (8 * n ^ 2 / m n + 1) * m n := by
          have := Nat.lt_div_mul_add (a := 8 * n ^ 2) (b := m n) (by omega)
          linarith
        have hltR : (8 * (n : ℝ) ^ 2) < ((8 * n ^ 2 / m n + 1 : ℕ) : ℝ) * (m n : ℝ) := by
          exact_mod_cast hlt
        exact (div_le_iff₀ (Nat.cast_pos.2 (by omega))).2 hltR.le
      rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine Real.exp_le_exp.2 ?_
      have hmpos : (0 : ℝ) < m n := Nat.cast_pos.2 (by omega)
      have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have hstep : 4 * (n : ℝ) * Real.log (2 * (2 : ℝ) ^ n * Real.sqrt n) / m n ≤
          (8 * (n : ℝ) ^ 2 / m n) * Real.log 2 := by
        rw [div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ hmpos.le
        nlinarith
      have hstep2 : (8 * (n : ℝ) ^ 2 / m n) * Real.log 2 ≤
          ((8 * n ^ 2 / m n + 1 : ℕ) : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hdiv_nat hlog2pos.le
      have hlhs : Real.log 2 * -((8 * n ^ 2 / m n + 1 : ℕ) : ℝ) =
          -(((8 * n ^ 2 / m n + 1 : ℕ) : ℝ) * Real.log 2) := by ring
      have hrhs : -4 * (n : ℝ) * Real.log (2 * (2 : ℝ) ^ n * Real.sqrt n) / m n =
          -(4 * (n : ℝ) * Real.log (2 * (2 : ℝ) ^ n * Real.sqrt n) / m n) := by ring
      rw [hlhs, hrhs]
      linarith
    · exact tendsto_gaussian_tail_product m hm1 α
        (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall fun _ => le_rfl)
    · filter_upwards [eventually_ge_atTop 4, hm1] with n hn4 hm1'
      exact gaussian_bits_cond hn4 hm1' (by positivity) le_rfl
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hbad
  filter_upwards [eventually_ge_atTop 4, hm1, hmn] with n hn4 hm1' hmn'
  refine measureReal_mono fun A hA => ?_
  by_contra hnot
  have hdisj := no_short_int_of_not_mem_badLatticeEvent hnot
  rw [truncMatrix_eq_div_truncIntMatrix] at hdisj
  have hbd : thm1Exp (m n) n + n + 1 ≤ thm1Bits n := by
    unfold thm1Exp thm1Bits
    have hdiv : 8 * n ^ 2 / m n ≤ 8 * n ^ 2 := Nat.div_le_self _ _
    have h3 : 8 * n ^ 2 + n + 2 ≤ 8 * n ^ 3 := by
      have hle1 : 8 * n ^ 2 * 4 ≤ 8 * n ^ 3 := by
        calc 8 * n ^ 2 * 4 = 32 * n ^ 2 := by ring
          _ ≤ 8 * n * n ^ 2 := Nat.mul_le_mul_right _ (by omega)
          _ = 8 * n ^ 3 := by ring
      nlinarith
    omega
  have hfalse := lll_stacked_complete (by omega) hmn' (by omega)
    (truncIntMatrix (thm1Bits n) (Matrix.of A)) hdisj
  have hval : (gaussianDetCertifier (truncIntTable (thm1Bits n) (Matrix.of A)) : ℝ) =
      (1 / 2 : ℝ) ^ (thm1Exp (m n) n + 1) := by
    unfold gaussianDetCertifier
    dsimp only
    rw [numRows_truncIntTable, numCols_truncIntTable, truncIntTable_eq,
      stackedIntBasisTable_ofMatrix_eq]
    simp only [hm1', hmn', hbd, decide_true, Bool.and_self, ↓reduceIte,
      hfalse, Bool.not_false, Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  have hexp_lt : Real.exp (-10 * (n : ℝ) ^ 2 / m n) < (1 / 2 : ℝ) ^ (thm1Exp (m n) n + 1) := by
    rw [one_div_pow, one_div, ← Real.rpow_natCast (2 : ℝ),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine Real.exp_lt_exp.2 ?_
    have hmpos : (0 : ℝ) < m n := Nat.cast_pos.2 (by omega)
    have hd_le : ((thm1Exp (m n) n + 1 : ℕ) : ℝ) ≤ 10 * (n : ℝ) ^ 2 / m n := by
      unfold thm1Exp
      have h1 : ((8 * n ^ 2 / m n : ℕ) : ℝ) ≤ 8 * (n : ℝ) ^ 2 / m n := by
        rw [le_div_iff₀ hmpos]
        exact_mod_cast Nat.div_mul_le_self (8 * n ^ 2) (m n)
      have h2 : (2 : ℝ) ≤ 2 * (n : ℝ) ^ 2 / m n := by
        rw [le_div_iff₀ hmpos]
        have : m n ≤ n ^ 2 := by rw [sq]; exact hmn'.trans (Nat.le_mul_self n)
        have : (m n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast this
        linarith
      have hsum : 8 * (n : ℝ) ^ 2 / m n + 2 * (n : ℝ) ^ 2 / m n = 10 * (n : ℝ) ^ 2 / m n := by
        ring
      push_cast
      linarith
    have hpos_rhs : (0 : ℝ) < 10 * (n : ℝ) ^ 2 / m n := by positivity
    have hlt1 : ((thm1Exp (m n) n + 1 : ℕ) : ℝ) * Real.log 2 < 10 * (n : ℝ) ^ 2 / m n := by
      calc ((thm1Exp (m n) n + 1 : ℕ) : ℝ) * Real.log 2
          ≤ (10 * (n : ℝ) ^ 2 / m n) * Real.log 2 :=
            mul_le_mul_of_nonneg_right hd_le (Real.log_pos (by norm_num)).le
        _ < (10 * (n : ℝ) ^ 2 / m n) * 1 := mul_lt_mul_of_pos_left log_two_lt_one hpos_rhs
        _ = 10 * (n : ℝ) ^ 2 / m n := mul_one _
    have hlhs : -10 * (n : ℝ) ^ 2 / m n = -(10 * (n : ℝ) ^ 2 / m n) := by ring
    have hrhs : Real.log 2 * -((thm1Exp (m n) n + 1 : ℕ) : ℝ) =
        -(((thm1Exp (m n) n + 1 : ℕ) : ℝ) * Real.log 2) := by ring
    rw [hlhs, hrhs]
    linarith
  change (gaussianDetCertifier (truncIntTable (thm1Bits n) (Matrix.of A)) : ℝ) ≤
    Real.exp (-10 * (n : ℝ) ^ 2 / m n) at hA
  linarith

/-! ### Theorem 2: Non-Deterministic Gaussian Discrepancy Certification -/

/-- Precision parameter `b = 8 n^3` for Theorem 2. -/
@[expose] def thm2Bits (n : ℕ) : ℕ := 8 * n ^ 3

/-- Exponent parameter `d = 12 n (⌊log₂ n⌋ + 2) / m + 1` for Theorem 2. -/
@[expose] def thm2Exp (m n : ℕ) : ℕ := 12 * n * (Nat.log 2 n + 2) / m + 1

/-- Reduction from the `8 n^3`-bit truncated matrix `A_int` to the Theorem 2 `GapSVP` instance. -/
def gaussianNondetInstance (A_int : IntTable) : IntTable × ℚ :=
  let m := A_int.numRows
  let n := A_int.numCols
  let s := thm2Bits n - thm2Exp m n
  (stackedIntBasisTable A_int s, intCertRadius n s)

/-- Polynomial-time verifier for Theorem 2 certificates on `A_int` (`paper.md:58`). -/
def gaussianNondetVerifier (inp : IntTable × List Bool) : Bool :=
  let A_int := inp.1
  let m := A_int.numRows
  let n := A_int.numCols
  let b := thm2Bits n
  let d := thm2Exp m n
  decide (1 ≤ m) && decide (m ≤ n) && decide (d + n + 1 ≤ b) &&
    dualBasisVerifierInt (gaussianNondetInstance A_int, inp.2)

private theorem thm2Shift_poly :
    ComputableInPolyTime (fun A : IntTable => thm2Bits A.numCols - thm2Exp A.numRows A.numCols)
      IntTable.enc encUnary := by
  unfold thm2Bits thm2Exp
  have hm : ComputableInPolyTime (fun A : IntTable => A.numRows) IntTable.enc encUnary := by
    fun_prop
  have hn : ComputableInPolyTime (fun A : IntTable => A.numCols) IntTable.enc encUnary := by
    fun_prop
  have hb : ComputableInPolyTime (fun A : IntTable => 8 * A.numCols ^ 3) IntTable.enc encUnary :=
    unary_mul' (const 8) ((unary_pow 3).comp hn)
  have hlog : ComputableInPolyTime (fun A : IntTable => Nat.log 2 A.numCols + 2)
      IntTable.enc encUnary :=
    unary_add' (unary_log_two.comp hn) (const 2)
  have hd : ComputableInPolyTime
      (fun A : IntTable => 12 * A.numCols * (Nat.log 2 A.numCols + 2) / A.numRows + 1)
      IntTable.enc encUnary :=
    unary_add' (unary_div' (unary_mul' (unary_mul' (const 12) hn) hlog) hm) (const 1)
  exact unary_sub' hb hd

/-- `gaussianNondetInstance` is computable in polynomial time. -/
theorem gaussianNondetInstance_computableInPolyTime :
    ComputableInPolyTime gaussianNondetInstance IntTable.enc (encPair IntTable.enc encRat) := by
  have hn : ComputableInPolyTime (fun A : IntTable => A.numCols) IntTable.enc encUnary := by
    fun_prop
  have h := (stackedIntBasisTable_computableInPolyTime.comp (id'.prod thm2Shift_poly)).prod
    (intCertRadius_computableInPolyTime.comp (hn.prod thm2Shift_poly))
  exact h.of_enc_eq fun _ => rfl

/-- `gaussianNondetVerifier` is computable in deterministic polynomial time. -/
theorem gaussianNondetVerifier_computableInPolyTime :
    ComputableInPolyTime gaussianNondetVerifier (encPair IntTable.enc encBits) encBool := by
  have hm : ComputableInPolyTime (fun p : IntTable × List Bool => p.1.numRows)
      (encPair IntTable.enc encBits) encUnary :=
    (show ComputableInPolyTime (fun A : IntTable => A.numRows) IntTable.enc encUnary by
      fun_prop).comp (fst _ _)
  have hn : ComputableInPolyTime (fun p : IntTable × List Bool => p.1.numCols)
      (encPair IntTable.enc encBits) encUnary :=
    (show ComputableInPolyTime (fun A : IntTable => A.numCols) IntTable.enc encUnary by
      fun_prop).comp (fst _ _)
  have hb : ComputableInPolyTime (fun p : IntTable × List Bool => 8 * p.1.numCols ^ 3)
      (encPair IntTable.enc encBits) encUnary :=
    unary_mul' (const 8) ((unary_pow 3).comp hn)
  have hlog : ComputableInPolyTime (fun p : IntTable × List Bool => Nat.log 2 p.1.numCols + 2)
      (encPair IntTable.enc encBits) encUnary :=
    unary_add' (unary_log_two.comp hn) (const 2)
  have hd : ComputableInPolyTime
      (fun p : IntTable × List Bool =>
        12 * p.1.numCols * (Nat.log 2 p.1.numCols + 2) / p.1.numRows + 1)
      (encPair IntTable.enc encBits) encUnary :=
    unary_add' (unary_div' (unary_mul' (unary_mul' (const 12) hn) hlog) hm) (const 1)
  have hcond : ComputableInPolyTime
      (fun p : IntTable × List Bool =>
        decide (1 ≤ p.1.numRows) && decide (p.1.numRows ≤ p.1.numCols) &&
          decide ((12 * p.1.numCols * (Nat.log 2 p.1.numCols + 2) / p.1.numRows + 1) +
            p.1.numCols + 1 ≤ 8 * p.1.numCols ^ 3))
      (encPair IntTable.enc encBits) encBool :=
    bool_and' (bool_and' (unary_le' (const 1) hm) (unary_le' hm hn))
      (unary_le' (unary_add' (unary_add' hd hn) (const 1)) hb)
  have hver : ComputableInPolyTime
      (fun p : IntTable × List Bool =>
        dualBasisVerifierInt (gaussianNondetInstance p.1, p.2))
      (encPair IntTable.enc encBits) encBool :=
    dualBasisVerifierInt_computableInPolyTime.comp
      ((gaussianNondetInstance_computableInPolyTime.comp (fst _ _)).prod (snd _ _))
  exact (bool_and' hcond hver).of_enc_eq fun _ => rfl

/-- Universal soundness of `gaussianNondetVerifier` (exact dyadic bound): if any certificate `w`
is accepted on `truncIntTable (thm2Bits n) A`, then `2^{-(thm2Exp m n + 1)} < disc(A)`. -/
theorem gaussianNondetVerifier_sound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : List Bool)
    (hacc : gaussianNondetVerifier (truncIntTable (thm2Bits n) A, w) = true) :
    (1 / 2 : ℝ) ^ (thm2Exp m n + 1) < matrixDiscrepancy A := by
  unfold gaussianNondetVerifier gaussianNondetInstance at hacc
  dsimp only at hacc
  simp only [numRows_truncIntTable, numCols_truncIntTable,
    Bool.and_eq_true, decide_eq_true_eq] at hacc
  obtain ⟨⟨⟨hm1, hmn⟩, hbd⟩, hdual⟩ := hacc
  rw [truncIntTable_eq, stackedIntBasisTable_ofMatrix_eq] at hdual
  have hgt := dual_stacked_sound (by omega) hmn (by omega) (truncIntMatrix (thm2Bits n) A) w hdual
  rw [← truncMatrix_eq_div_truncIntMatrix] at hgt
  exact disc_real_gt_of_trunc_gt hbd A hgt

/-- Universal soundness of `gaussianNondetVerifier` in exponential form (`paper.md:58`):
for `n ≥ 3`, acceptance of any certificate `w` certifies `disc(A) ≥ exp(-38 n log n / m)`. -/
theorem gaussianNondetVerifier_sound_exp {m n : ℕ} (hn3 : 3 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (w : List Bool)
    (hacc : gaussianNondetVerifier (truncIntTable (thm2Bits n) A, w) = true) :
    Real.exp (-38 * (n : ℝ) * Real.log n / m) ≤ matrixDiscrepancy A := by
  have hdyad := gaussianNondetVerifier_sound A w hacc
  have hcond : 1 ≤ m ∧ m ≤ n := by
    unfold gaussianNondetVerifier at hacc
    dsimp only at hacc
    simp only [numRows_truncIntTable, numCols_truncIntTable,
      Bool.and_eq_true, decide_eq_true_eq] at hacc
    exact hacc.1.1
  refine le_trans ?_ hdyad.le
  rw [one_div_pow, one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine Real.exp_le_exp.2 ?_
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n))
  have hnatlog : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at this
  have hdiv : ((thm2Exp m n + 1 : ℕ) : ℝ) ≤
      12 * (n : ℝ) * ((Nat.log 2 n : ℝ) + 2) / m + 2 := by
    unfold thm2Exp
    have h1 : ((12 * n * (Nat.log 2 n + 2) / m : ℕ) : ℝ) ≤
        12 * (n : ℝ) * ((Nat.log 2 n : ℝ) + 2) / m := by
      rw [le_div_iff₀ hmpos]
      exact_mod_cast Nat.div_mul_le_self (12 * n * (Nat.log 2 n + 2)) m
    push_cast
    linarith
  have h2m : (2 : ℝ) ≤ 2 * (n : ℝ) / m := by
    rw [le_div_iff₀ hmpos]
    have : (m : ℝ) ≤ n := by exact_mod_cast hcond.2
    linarith
  have hbound : ((thm2Exp m n + 1 : ℕ) : ℝ) * Real.log 2 ≤ 38 * (n : ℝ) * Real.log n / m := by
    calc ((thm2Exp m n + 1 : ℕ) : ℝ) * Real.log 2
        ≤ (12 * (n : ℝ) * ((Nat.log 2 n : ℝ) + 2) / m + 2 * (n : ℝ) / m) * Real.log 2 :=
          mul_le_mul_of_nonneg_right (by linarith) hlog2pos.le
      _ = (12 * (n : ℝ) * ((Nat.log 2 n : ℝ) * Real.log 2) +
            26 * (n : ℝ) * Real.log 2) / m := by ring
      _ ≤ (12 * (n : ℝ) * Real.log n + 26 * (n : ℝ) * Real.log n) / m := by
          refine div_le_div_of_nonneg_right ?_ hmpos.le
          have h1 := mul_le_mul_of_nonneg_left hnatlog (by positivity : (0 : ℝ) ≤ 12 * n)
          have h2 := mul_le_mul_of_nonneg_left hlog2_le (by positivity : (0 : ℝ) ≤ 26 * n)
          linarith
      _ = 38 * (n : ℝ) * Real.log n / m := by ring
  have hlhs : -38 * (n : ℝ) * Real.log n / m = -(38 * (n : ℝ) * Real.log n / m) := by ring
  have hrhs : Real.log 2 * -((thm2Exp m n + 1 : ℕ) : ℝ) =
      -(((thm2Exp m n + 1 : ℕ) : ℝ) * Real.log 2) := by ring
  rw [hlhs, hrhs]
  linarith

/-- **Theorem 2** (`paper.md:58`, `paper.md:218`): there exists a universal polynomial `p` such
that for every sequence `m : ℕ → ℕ` with `1 ≤ m n ≤ n`, under i.i.d. standard Gaussian
`A ∈ ℝ^{m n × n}`, a certificate of binary length at most `p(input_length)` accepted by the
polynomial-time verifier `gaussianNondetVerifier` (which unconditionally certifies
`disc(A) ≥ exp(-38 n log n / m)`) exists with high probability as `n → ∞`. -/
theorem theorem2_gaussian_nondet_certification :
    ∃ p : Polynomial ℕ, ∀ (m : ℕ → ℕ),
      (∀ᶠ n in atTop, 1 ≤ m n) → (∀ᶠ n in atTop, m n ≤ n) →
      Tendsto (fun n => (matrixMeasure (m n) n (gaussianReal 0 1)).real
        {A | ¬ ∃ w : List Bool,
          w.length ≤ p.eval (IntTable.enc (truncIntTable (thm2Bits n) (Matrix.of A))).length ∧
          gaussianNondetVerifier (truncIntTable (thm2Bits n) (Matrix.of A), w) = true})
        atTop (𝓝 0) := by
  obtain ⟨p, hp⟩ := exists_poly_comp_of_polyTime gaussianNondetInstance_computableInPolyTime
  refine ⟨p, fun m hm1 hmn => ?_⟩
  let α : ℕ → ℝ := fun n => 4 * (n : ℝ)
  let δ : ℕ → ℝ := fun n => 1 / (2 : ℝ) ^ (thm2Exp (m n) n)
  let M : ℕ → ℝ := fun n => 4 * (n : ℝ)
  have h4n_le : ∀ᶠ n : ℕ in atTop, 4 * (n : ℝ) ≤ (2 : ℝ) ^ n := by
    have hnat : ∀ n : ℕ, 4 ≤ n → 4 * n ≤ 2 ^ n := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
        by_cases hk : 4 ≤ k
        · have := ih hk; rw [Nat.pow_succ]; omega
        · have hk3 : k = 3 := by omega
          subst hk3; decide
    filter_upwards [eventually_ge_atTop 4] with n hn4
    exact_mod_cast hnat n hn4
  have hbad : Tendsto (fun n => (matrixMeasure (m n) n (gaussianReal 0 1)).real
      (badLatticeEvent (m n) n (truncFixed (thm2Bits n)) (α n) (δ n))) atTop (𝓝 0) := by
    refine lemma9_whp hasBoundedDensity_gaussianReal_zero_one m thm2Bits
      (fun n => truncFixed (thm2Bits n)) α δ M hm1 hmn
      (by filter_upwards [eventually_ge_atTop 1] with n hn
          dsimp only [α]; exact_mod_cast (by omega : 1 ≤ 4 * n))
      (Eventually.of_forall fun n => by dsimp only [δ]; positivity)
      (by filter_upwards [eventually_ge_atTop 1] with n hn; dsimp only [M]; positivity)
      (by filter_upwards [eventually_ge_atTop 1] with n hn
          exact isBitTruncation_truncFixed (by
            dsimp only [M]; exact_mod_cast (by omega : 1 ≤ 4 * n)))
      ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop 3, hm1] with n hn3 hm1'
      dsimp only [α, δ, thm2Exp]
      have hlog : Real.log (2 * (4 * (n : ℝ)) * Real.sqrt n) ≤
          3 * ((Nat.log 2 n + 2 : ℕ) : ℝ) * Real.log 2 := by
        have h := Real.log_le_log (by positivity) (eight_mul_n_sqrt_le_two_pow_log (by omega))
        rw [Real.log_pow] at h
        push_cast at h ⊢
        linarith
      have hdiv_nat : (12 * (n : ℝ) * ((Nat.log 2 n + 2 : ℕ) : ℝ)) / m n ≤
          ((12 * n * (Nat.log 2 n + 2) / m n + 1 : ℕ) : ℝ) := by
        have hlt : 12 * n * (Nat.log 2 n + 2) <
            (12 * n * (Nat.log 2 n + 2) / m n + 1) * m n := by
          have := Nat.lt_div_mul_add (a := 12 * n * (Nat.log 2 n + 2)) (b := m n) (by omega)
          linarith
        have hltR : (12 * (n : ℝ) * ((Nat.log 2 n + 2 : ℕ) : ℝ)) <
            ((12 * n * (Nat.log 2 n + 2) / m n + 1 : ℕ) : ℝ) * (m n : ℝ) := by
          exact_mod_cast hlt
        exact (div_le_iff₀ (Nat.cast_pos.2 (by omega))).2 hltR.le
      rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine Real.exp_le_exp.2 ?_
      have hmpos : (0 : ℝ) < m n := Nat.cast_pos.2 (by omega)
      have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have hstep : 4 * (n : ℝ) * Real.log (2 * (4 * (n : ℝ)) * Real.sqrt n) / m n ≤
          (12 * (n : ℝ) * ((Nat.log 2 n + 2 : ℕ) : ℝ) / m n) * Real.log 2 := by
        rw [div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ hmpos.le
        nlinarith
      have hstep2 : (12 * (n : ℝ) * ((Nat.log 2 n + 2 : ℕ) : ℝ) / m n) * Real.log 2 ≤
          ((12 * n * (Nat.log 2 n + 2) / m n + 1 : ℕ) : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hdiv_nat hlog2pos.le
      have hlhs : Real.log 2 * -((12 * n * (Nat.log 2 n + 2) / m n + 1 : ℕ) : ℝ) =
          -(((12 * n * (Nat.log 2 n + 2) / m n + 1 : ℕ) : ℝ) * Real.log 2) := by ring
      have hrhs : -4 * (n : ℝ) * Real.log (2 * (4 * (n : ℝ)) * Real.sqrt n) / m n =
          -(4 * (n : ℝ) * Real.log (2 * (4 * (n : ℝ)) * Real.sqrt n) / m n) := by ring
      rw [hlhs, hrhs]
      linarith
    · exact tendsto_gaussian_tail_product m hm1 α
        (Eventually.of_forall fun _ => by positivity) h4n_le
    · filter_upwards [eventually_ge_atTop 4, hm1, h4n_le] with n hn4 hm1' h4le
      exact gaussian_bits_cond hn4 hm1' (by positivity) h4le
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hbad
  filter_upwards [eventually_ge_atTop 4, hm1, hmn] with n hn4 hm1' hmn'
  refine measureReal_mono fun A hA => ?_
  by_contra hnot
  have hdisj := no_short_int_of_not_mem_badLatticeEvent hnot
  rw [truncMatrix_eq_div_truncIntMatrix] at hdisj
  have hbd : thm2Exp (m n) n + n + 1 ≤ thm2Bits n := by
    unfold thm2Exp thm2Bits
    have hlog_le : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
    have hdiv : 12 * n * (Nat.log 2 n + 2) / m n ≤ 12 * n * (n + 2) :=
      (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (by omega))
    have hcube : 12 * n * (n + 2) + n + 2 ≤ 8 * n ^ 3 := by
      have h1 : 12 * n * (n + 2) + n + 2 ≤ 27 * n ^ 2 := by
        have hsq1 : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_self n
        have hsq2 : 2 ≤ n ^ 2 := by nlinarith
        nlinarith
      have h2 : 27 * n ^ 2 ≤ 8 * n ^ 3 := by
        calc 27 * n ^ 2 ≤ (8 * n) * n ^ 2 := Nat.mul_le_mul_right _ (by omega)
          _ = 8 * n ^ 3 := by ring
      omega
    omega
  obtain ⟨w, hwlen, hwacc⟩ := dual_stacked_complete (by omega) hmn' (by omega)
    (truncIntMatrix (thm2Bits n) (Matrix.of A)) hdisj
  have hinst : gaussianNondetInstance (truncIntTable (thm2Bits n) (Matrix.of A)) =
      (vecToIntTable (stackedIntBasisVec (truncIntMatrix (thm2Bits n) (Matrix.of A))
        (thm2Bits n - thm2Exp (m n) n)),
       intCertRadius n (thm2Bits n - thm2Exp (m n) n)) := by
    unfold gaussianNondetInstance
    dsimp only
    rw [numRows_truncIntTable, numCols_truncIntTable, truncIntTable_eq,
      stackedIntBasisTable_ofMatrix_eq]
  have hwlen' : w.length ≤
      p.eval (IntTable.enc (truncIntTable (thm2Bits n) (Matrix.of A))).length := by
    rw [← hinst] at hwlen
    exact hwlen.trans (hp (truncIntTable (thm2Bits n) (Matrix.of A)))
  have hver : gaussianNondetVerifier (truncIntTable (thm2Bits n) (Matrix.of A), w) = true := by
    unfold gaussianNondetVerifier
    dsimp only
    rw [hinst, numRows_truncIntTable, numCols_truncIntTable]
    simp only [hm1', hmn', hbd, decide_true, Bool.and_self, hwacc]
  exact hA ⟨w, hwlen', hver⟩

/-! ### Theorems 3 & 4: Integer Partitioning Certification -/

/-- Build the `n × (1 + n)` integer lattice basis table for integer partitioning instance
`a = [a₁, ..., aₙ]`: row `j` is `(a_j, e_j)`. -/
def intPartBasisTable (a : List ℕ) : IntTable :=
  Cslib.RowTable.tabulate a.length (1 + a.length) fun j c =>
    if c = 0 then (a.getD j 0 : ℤ)
    else if c - 1 = j then 1
    else 0

/-- Reduction from integer partitioning input `a : List ℕ` to the `GapSVP` instance. -/
def intPartInstance (a : List ℕ) : IntTable × ℚ :=
  (intPartBasisTable a, intCertRadius a.length 0)

/-- Deterministic polynomial-time algorithm certifying non-existence of a perfect partition
(Theorem 3, `paper.md:70`, `paper.md:230-236`). -/
def intPartDetCertifier (a : List ℕ) : Bool :=
  decide (0 < a.length) && !lllGapSVPIntDecider (intPartInstance a)

/-- Non-deterministic polynomial-time verifier certifying non-existence of a perfect partition
(Theorem 4, `paper.md:71`). -/
def intPartNondetVerifier (inp : List ℕ × List Bool) : Bool :=
  decide (0 < inp.1.length) && dualBasisVerifierInt (intPartInstance inp.1, inp.2)

/-- `intPartBasisTable` is computable in polynomial time. -/
@[fun_prop]
theorem intPartBasisTable_computableInPolyTime :
    ComputableInPolyTime intPartBasisTable (encList encNat) IntTable.enc := by
  unfold intPartBasisTable Cslib.RowTable.tabulate
  have hcell : ComputableInPolyTime
      (fun q : (List ℕ × ℕ) × ℕ =>
        if q.2 = 0 then (q.1.1.getD q.1.2 0 : ℤ)
        else if q.2 - 1 = q.1.2 then 1
        else 0)
      (encPair (encPair (encList encNat) encUnary) encUnary) encIntBin := by
    have hget : ComputableInPolyTime
        (fun q : (List ℕ × ℕ) × ℕ => (q.1.1.getD q.1.2 0 : ℤ))
        (encPair (encPair (encList encNat) encUnary) encUnary) encIntBin :=
      intBin_natCast.comp (by fun_prop)
    have hc1 : ComputableInPolyTime
        (fun q : (List ℕ × ℕ) × ℕ => decide (q.2 = 0))
        (encPair (encPair (encList encNat) encUnary) encUnary) encBool := by fun_prop
    have hc2 : ComputableInPolyTime
        (fun q : (List ℕ × ℕ) × ℕ => decide (q.2 - 1 = q.1.2))
        (encPair (encPair (encList encNat) encUnary) encUnary) encBool := by fun_prop
    exact (hc1.ite hget (hc2.ite (const 1) (const 0))).of_enc_eq fun _ => by simp
  have hlen : ComputableInPolyTime (fun a : List ℕ => a.length) (encList encNat) encUnary :=
    length_list encNat
  have hrows : ComputableInPolyTime
      (fun a : List ℕ =>
        (List.range a.length).map fun j =>
          (List.range (1 + a.length)).map fun c =>
            if c = 0 then (a.getD j 0 : ℤ)
            else if c - 1 = j then 1
            else 0)
      (encList encNat) Cslib.encIntTable := by
    refine mapWithInput (unary_range' hlen) ?_
    exact mapWithInput (unary_range' (unary_add' (const 1) (hlen.comp (fst _ _)))) hcell
  have hres : ComputableInPolyTime
      (fun a : List ℕ =>
        Cslib.RowTable.mk a.length (1 + a.length)
          ((List.range a.length).map fun j =>
            (List.range (1 + a.length)).map fun c =>
              if c = 0 then (a.getD j 0 : ℤ)
              else if c - 1 = j then 1
              else 0))
      (encList encNat) IntTable.enc := by fun_prop
  exact hres.of_enc_eq fun _ => rfl

/-- `intPartInstance` is computable in polynomial time. -/
theorem intPartInstance_computableInPolyTime :
    ComputableInPolyTime intPartInstance (encList encNat) (encPair IntTable.enc encRat) := by
  have hlen : ComputableInPolyTime (fun a : List ℕ => a.length) (encList encNat) encUnary :=
    length_list encNat
  have h := intPartBasisTable_computableInPolyTime.prod
    (intCertRadius_computableInPolyTime.comp (hlen.prod (const 0)))
  exact h.of_enc_eq fun _ => rfl

/-- `intPartDetCertifier` is computable in deterministic polynomial time. -/
theorem intPartDetCertifier_computableInPolyTime :
    ComputableInPolyTime intPartDetCertifier (encList encNat) encBool := by
  have hpos : ComputableInPolyTime (fun a : List ℕ => decide (0 < a.length))
      (encList encNat) encBool :=
    (unary_le' (const 1) (length_list encNat)).of_enc_eq fun _ => rfl
  have h := bool_and' hpos
    (bool_not.comp
      (lllGapSVPIntDecider_computableInPolyTime.comp intPartInstance_computableInPolyTime))
  exact h.of_enc_eq fun _ => rfl

/-- `intPartNondetVerifier` is computable in deterministic polynomial time. -/
theorem intPartNondetVerifier_computableInPolyTime :
    ComputableInPolyTime intPartNondetVerifier (encPair (encList encNat) encBits) encBool := by
  have hpos : ComputableInPolyTime (fun p : List ℕ × List Bool => decide (0 < p.1.length))
      (encPair (encList encNat) encBits) encBool := by
    have hlen : ComputableInPolyTime (fun p : List ℕ × List Bool => p.1.length)
        (encPair (encList encNat) encBits) encUnary :=
      (length_list encNat).comp (fst (encList encNat) encBits)
    exact (unary_le' (const 1) hlen).of_enc_eq fun _ => rfl
  have h := bool_and' hpos
    (dualBasisVerifierInt_computableInPolyTime.comp
      ((intPartInstance_computableInPolyTime.comp (fst (encList encNat) encBits)).prod
        (snd (encList encNat) encBits)))
  exact h.of_enc_eq fun _ => rfl

/-- `intPartBasisTable (List.ofFn a)` agrees with `stackedIntBasisVec` on the single-row matrix
`[a₁, ..., aₙ]` with shift `s = 0`. -/
theorem intPartBasisTable_ofFn_eq {n : ℕ} (a : Fin n → ℕ) :
    intPartBasisTable (List.ofFn a) =
      vecToIntTable (stackedIntBasisVec (Matrix.of fun (_ : Fin 1) j => (a j : ℤ)) 0) := by
  have hwf1 : (intPartBasisTable (List.ofFn a)).WellFormed := by
    unfold intPartBasisTable; exact Cslib.RowTable.wellFormed_tabulate _ _ _
  refine Cslib.RowTable.eq_of_wellFormed_of_entry_eq hwf1 (wellFormed_vecToIntTable _)
    (by simp [intPartBasisTable])
    (by simp [intPartBasisTable]) ?_
  intro j hj c hc
  simp only [intPartBasisTable, Cslib.RowTable.numRows_tabulate,
    Cslib.RowTable.numCols_tabulate, List.length_ofFn] at hj hc
  have h1 : (intPartBasisTable (List.ofFn a)).entry j c =
      if c = 0 then ((List.ofFn a).getD j 0 : ℤ)
      else if c - 1 = j then 1
      else 0 := by
    unfold intPartBasisTable
    simpa using Cslib.RowTable.entry_tabulate_of_lt _ hj hc
  rw [h1, entry_vecToIntTable _ hj hc, stackedIntBasisVec_getElem _ 0 hj hc]
  simp only [Matrix.of_apply]
  by_cases hc0 : c = 0
  · subst hc0
    simp [hj]
  · have hnot : ¬ c < 1 := by omega
    simp [hc0, hnot]

/-- Universal soundness of `intPartDetCertifier` (`paper.md:100`, `paper.md:232`): whenever
`intPartDetCertifier (List.ofFn a) = true`, `a` has no perfect partition. -/
theorem intPartDetCertifier_sound {n : ℕ} (a : Fin n → ℕ)
    (hcert : intPartDetCertifier (List.ofFn a) = true) :
    ¬ HasPerfectPartition a := by
  unfold intPartDetCertifier intPartInstance at hcert
  simp only [List.length_ofFn, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcert
  obtain ⟨hn, hfalse⟩ := hcert
  rw [intPartBasisTable_ofFn_eq] at hfalse
  have hgt := lll_stacked_sound hn hn (le_refl 0)
    (Matrix.of fun (_ : Fin 1) j => (a j : ℤ)) hfalse
  rw [not_hasPerfectPartition_iff_discrepancy_gt 0 a, rowMatrix_eq]
  simpa using hgt

/-- Universal soundness of `intPartNondetVerifier` (`paper.md:71`, `paper.md:100`): whenever any
certificate `w` is accepted on `List.ofFn a`, `a` has no perfect partition. -/
theorem intPartNondetVerifier_sound {n : ℕ} (a : Fin n → ℕ) (w : List Bool)
    (hacc : intPartNondetVerifier (List.ofFn a, w) = true) :
    ¬ HasPerfectPartition a := by
  unfold intPartNondetVerifier intPartInstance at hacc
  simp only [List.length_ofFn, Bool.and_eq_true, decide_eq_true_eq] at hacc
  obtain ⟨hn, hdual⟩ := hacc
  rw [intPartBasisTable_ofFn_eq] at hdual
  have hgt := dual_stacked_sound hn hn (le_refl 0)
    (Matrix.of fun (_ : Fin 1) j => (a j : ℤ)) w hdual
  rw [not_hasPerfectPartition_iff_discrepancy_gt 0 a, rowMatrix_eq]
  simpa using hgt

/-- Measure bridge from uniform `Fin n → Fin (2 ^ b)` to `matrixMeasure 1 n uniformUnit`. -/
private lemma uniformFin_measureReal_le_badLatticeEvent {n b : ℕ} {α : ℝ}
    {E : Set (Fin n → Fin (2 ^ b))}
    (hsub : ∀ A : Fin 1 → Fin n → ℝ,
      (∀ j : Fin n, truncFixed b (A 0 j) = ((floorBitsFin b (A 0 j) : ℕ) : ℝ) / (2 : ℝ) ^ b) →
      (fun j => floorBitsFin b (A 0 j)) ∈ E →
      A ∈ badLatticeEvent 1 n (truncFixed b) α (1 / (2 : ℝ) ^ b)) :
    ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Fin (2 ^ b))).toMeasure).real E ≤
      (matrixMeasure 1 n uniformUnit).real
        (badLatticeEvent 1 n (truncFixed b) α (1 / (2 : ℝ) ^ b)) := by
  let φ : (Fin 1 → Fin n → ℝ) → (Fin n → Fin (2 ^ b)) :=
    fun A j => floorBitsFin b (A 0 j)
  have hmeas_φ : Measurable φ :=
    Measurable.of_eval fun j => (measurable_floorBitsFin b).comp
      ((measurable_pi_apply j).comp (measurable_pi_apply 0))
  have hmp0 : MeasurePreserving (fun A : Fin 1 → Fin n → ℝ => A 0)
      (matrixMeasure 1 n uniformUnit) (rowMeasure n uniformUnit) := by
    rw [matrixMeasure_eq_pi]
    exact measurePreserving_eval (fun _ : Fin 1 => rowMeasure n uniformUnit) 0
  have hmap : (matrixMeasure 1 n uniformUnit).map φ =
      (Cslib.Probability.PMF.uniformOfFintype (Fin n → Fin (2 ^ b))).toMeasure := by
    have hcomp : φ = (fun v : Fin n → ℝ => fun j => floorBitsFin b (v j)) ∘
        (fun A : Fin 1 → Fin n → ℝ => A 0) := rfl
    have hmeas1 : Measurable (fun v : Fin n → ℝ => fun j => floorBitsFin b (v j)) :=
      Measurable.of_eval fun j => (measurable_floorBitsFin b).comp (measurable_pi_apply j)
    rw [hcomp, ← Measure.map_map hmeas1 (measurable_pi_apply 0), hmp0.map_eq,
      rowMeasure_uniformUnit_map_floorBitsFin]
  have hae : ∀ᵐ A ∂matrixMeasure 1 n uniformUnit,
      ∀ j : Fin n, truncFixed b (A 0 j) = ((floorBitsFin b (A 0 j) : ℕ) : ℝ) / (2 : ℝ) ^ b :=
    hmp0.quasiMeasurePreserving.ae (ae_truncFixed_eq_floorBitsFin_div n b)
  rw [← hmap, Measure.real, Measure.map_apply hmeas_φ MeasurableSet.of_discrete]
  change (matrixMeasure 1 n uniformUnit).real (φ ⁻¹' E) ≤ _
  have hmono : matrixMeasure 1 n uniformUnit (φ ⁻¹' E) ≤
      matrixMeasure 1 n uniformUnit
        (badLatticeEvent 1 n (truncFixed b) α (1 / (2 : ℝ) ^ b)) := by
    refine measure_mono_ae ?_
    filter_upwards [hae] with A hA hmem
    exact hsub A hA hmem
  exact ENNReal.toReal_mono (measure_ne_top _ _) hmono

/-- **Theorem 3** (`paper.md:70`, `paper.md:230-236`): `intPartDetCertifier` is a deterministic
polynomial-time algorithm that never reports the absence of a perfect partition when one exists,
and certifies `¬ HasPerfectPartition a` with high probability on `n` uniform `b`-bit integers
whenever `b ≥ 8 n^2` (`α = O(n)`). -/
theorem theorem3_intPart_det_certification (b : ℕ → ℕ)
    (hb : ∀ᶠ n in atTop, 8 * n ^ 2 ≤ b n) :
    Tendsto (fun n => ((Cslib.Probability.PMF.uniformOfFintype
      (Fin n → Fin (2 ^ b n))).toMeasure).real
        {a | intPartDetCertifier (List.ofFn fun j => (a j : ℕ)) = false}) atTop (𝓝 0) := by
  let α : ℕ → ℝ := fun n => (2 : ℝ) ^ n
  let δ : ℕ → ℝ := fun n => 1 / (2 : ℝ) ^ (b n)
  let M : ℕ → ℝ := fun _ => 1
  have hbad : Tendsto (fun n => (matrixMeasure 1 n uniformUnit).real
      (badLatticeEvent 1 n (truncFixed (b n)) (α n) (δ n))) atTop (𝓝 0) := by
    refine lemma9_whp hasBoundedDensity_uniformUnit (fun _ => 1) b
      (fun n => truncFixed (b n)) α δ M
      (Eventually.of_forall fun _ => le_rfl)
      (eventually_ge_atTop 1)
      (Eventually.of_forall fun _ => by dsimp only [α]; exact one_le_pow₀ (by norm_num))
      (Eventually.of_forall fun _ => by dsimp only [δ]; positivity)
      (Eventually.of_forall fun _ => by dsimp only [M]; norm_num)
      (Eventually.of_forall fun n => isBitTruncation_truncFixed (M := 1) le_rfl)
      ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop 3, hb] with n hn3 hbn
      dsimp only [α, δ]
      have h2a : 2 * (2 : ℝ) ^ n * Real.sqrt n ≤ (2 : ℝ) ^ (2 * n) := by
        calc 2 * (2 : ℝ) ^ n * Real.sqrt n
            = (2 : ℝ) ^ n * (2 * Real.sqrt n) := by ring
          _ ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ n :=
              mul_le_mul_of_nonneg_left (two_mul_sqrt_le_two_pow hn3) (by positivity)
          _ = (2 : ℝ) ^ (2 * n) := by rw [← pow_add, two_mul]
      have hlog : Real.log (2 * (2 : ℝ) ^ n * Real.sqrt n) ≤ 2 * (n : ℝ) * Real.log 2 := by
        have h := Real.log_le_log (by positivity) h2a
        rw [Real.log_pow] at h
        push_cast at h
        linarith
      rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine Real.exp_le_exp.2 ?_
      have hbnR : 8 * (n : ℝ) ^ 2 ≤ (b n : ℝ) := by exact_mod_cast hbn
      have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      simp only [Nat.cast_one, div_one]
      nlinarith
    · convert (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)) using 1
      funext n
      simp [M, tailFunc_uniformUnit_one]
    · filter_upwards [eventually_ge_atTop 4, hb] with n hn4 hbn
      dsimp only [α, M]
      simp only [one_mul, Nat.cast_one, div_one]
      have h1 : (2 : ℝ) ^ n * (n : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by
        have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
        calc (2 : ℝ) ^ n * (n : ℝ) ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ n :=
              mul_le_mul_of_nonneg_left hn2 (by positivity)
          _ = (2 : ℝ) ^ (2 * n) := by rw [← pow_add, two_mul]
      have hlog1 : Real.logb 2 ((2 : ℝ) ^ n * (n : ℝ)) ≤ 2 * (n : ℝ) := by
        have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h
        exact_mod_cast h
      have h2 : 2 * (2 : ℝ) ^ n * Real.sqrt n + 1 ≤ (2 : ℝ) ^ (2 * n + 1) := by
        have ha : 2 * (2 : ℝ) ^ n * Real.sqrt n ≤ (2 : ℝ) ^ (2 * n) := by
          calc 2 * (2 : ℝ) ^ n * Real.sqrt n
              = (2 : ℝ) ^ n * (2 * Real.sqrt n) := by ring
            _ ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ n :=
                mul_le_mul_of_nonneg_left (two_mul_sqrt_le_two_pow (by omega)) (by positivity)
            _ = (2 : ℝ) ^ (2 * n) := by rw [← pow_add, two_mul]
        have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * n) := one_le_pow₀ (by norm_num)
        rw [pow_succ]
        linarith
      have hlog2 : Real.logb 2 (2 * (2 : ℝ) ^ n * Real.sqrt n + 1) ≤ 2 * (n : ℝ) + 1 := by
        have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h2
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h
        push_cast at h
        exact h
      have hbnR : 8 * (n : ℝ) ^ 2 ≤ (b n : ℝ) := by exact_mod_cast hbn
      have hn4R : (4 : ℝ) ≤ n := by exact_mod_cast hn4
      nlinarith
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hbad
  filter_upwards [eventually_ge_atTop 1] with n hn1
  refine uniformFin_measureReal_le_badLatticeEvent fun A htrunc hfail => ?_
  by_contra hnot
  have hdisj := no_short_int_of_not_mem_badLatticeEvent hnot
  let a : Fin n → ℕ := fun j => (floorBitsFin (b n) (A 0 j) : ℕ)
  have hmat : truncMatrix (truncFixed (b n)) (Matrix.of A) =
      Matrix.of fun (_ : Fin 1) j => ((a j : ℤ) : ℝ) / (2 : ℝ) ^ (b n) := by
    ext i j
    fin_cases i
    rw [truncMatrix_apply]
    simpa [a] using htrunc j
  rw [hmat] at hdisj
  have hfalse := lll_stacked_complete hn1 hn1 (le_refl (b n))
    (Matrix.of fun (_ : Fin 1) j => (a j : ℤ)) hdisj
  simp only [Nat.sub_self] at hfalse
  have htrue : intPartDetCertifier (List.ofFn a) = true := by
    unfold intPartDetCertifier intPartInstance
    have h0n : 0 < n := by omega
    simp only [List.length_ofFn, h0n, decide_true, Bool.true_and, intPartBasisTable_ofFn_eq,
      hfalse, Bool.not_false]
  change intPartDetCertifier (List.ofFn a) = false at hfail
  rw [htrue] at hfail
  exact Bool.false_ne_true hfail.symm

/-- **Theorem 4** (`paper.md:71`, `paper.md:218`): there exists a universal polynomial `p` such
that for every sequence `b : ℕ → ℕ` with `b n ≥ 12 n (⌊log₂ n⌋ + 2)` (`α = O(log n)`), on `n`
uniform `b`-bit integers `a₁, ..., aₙ`, a certificate of binary length at most `p(input_length)`
accepted by the polynomial-time verifier `intPartNondetVerifier` (which unconditionally certifies
`¬ HasPerfectPartition a`) exists with high probability as `n → ∞`. -/
theorem theorem4_intPart_nondet_certification :
    ∃ p : Polynomial ℕ, ∀ (b : ℕ → ℕ),
      (∀ᶠ n in atTop, 12 * n * (Nat.log 2 n + 2) ≤ b n) →
      Tendsto (fun n => ((Cslib.Probability.PMF.uniformOfFintype
        (Fin n → Fin (2 ^ b n))).toMeasure).real
          {a | ¬ ∃ w : List Bool,
            w.length ≤ p.eval (encList encNat (List.ofFn fun j => (a j : ℕ))).length ∧
            intPartNondetVerifier (List.ofFn fun j => (a j : ℕ), w) = true}) atTop (𝓝 0) := by
  obtain ⟨p, hp⟩ := exists_poly_comp_of_polyTime intPartInstance_computableInPolyTime
  refine ⟨p, fun b hb => ?_⟩
  let α : ℕ → ℝ := fun n => 4 * (n : ℝ)
  let δ : ℕ → ℝ := fun n => 1 / (2 : ℝ) ^ (b n)
  let M : ℕ → ℝ := fun _ => 1
  have hbad : Tendsto (fun n => (matrixMeasure 1 n uniformUnit).real
      (badLatticeEvent 1 n (truncFixed (b n)) (α n) (δ n))) atTop (𝓝 0) := by
    refine lemma9_whp hasBoundedDensity_uniformUnit (fun _ => 1) b
      (fun n => truncFixed (b n)) α δ M
      (Eventually.of_forall fun _ => le_rfl)
      (eventually_ge_atTop 1)
      (by filter_upwards [eventually_ge_atTop 1] with n hn
          dsimp only [α]; exact_mod_cast (by omega : 1 ≤ 4 * n))
      (Eventually.of_forall fun _ => by dsimp only [δ]; positivity)
      (Eventually.of_forall fun _ => by dsimp only [M]; norm_num)
      (Eventually.of_forall fun n => isBitTruncation_truncFixed (M := 1) le_rfl)
      ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop 3, hb] with n hn3 hbn
      dsimp only [α, δ]
      have hlog : Real.log (2 * (4 * (n : ℝ)) * Real.sqrt n) ≤
          3 * ((Nat.log 2 n + 2 : ℕ) : ℝ) * Real.log 2 := by
        have h := Real.log_le_log (by positivity) (eight_mul_n_sqrt_le_two_pow_log (by omega))
        rw [Real.log_pow] at h
        push_cast at h ⊢
        linarith
      rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine Real.exp_le_exp.2 ?_
      have hbnR : 12 * (n : ℝ) * ((Nat.log 2 n + 2 : ℕ) : ℝ) ≤ (b n : ℝ) := by exact_mod_cast hbn
      have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      simp only [Nat.cast_one, div_one]
      nlinarith
    · convert (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)) using 1
      funext n
      simp [M, tailFunc_uniformUnit_one]
    · filter_upwards [eventually_ge_atTop 3, hb] with n hn3 hbn
      dsimp only [α, M]
      simp only [one_mul, Nat.cast_one, div_one]
      have hlt : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self (by omega) n
      have h1 : 4 * (n : ℝ) * (n : ℝ) ≤ (2 : ℝ) ^ (2 * (Nat.log 2 n + 2)) := by
        calc 4 * (n : ℝ) * (n : ℝ)
            = 4 * (n : ℝ) ^ 2 := by ring
          _ ≤ 4 * ((2 : ℝ) ^ (Nat.log 2 n + 1)) ^ 2 :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (Nat.cast_nonneg n) hlt.le 2) (by norm_num)
          _ = (2 : ℝ) ^ (2 * (Nat.log 2 n + 2)) := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_add]
              congr 1; omega
      have hlog1 : Real.logb 2 (4 * (n : ℝ) * (n : ℝ)) ≤ 2 * ((Nat.log 2 n + 2 : ℕ) : ℝ) := by
        have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h
        push_cast at h ⊢
        exact h
      have h2 : 2 * (4 * (n : ℝ)) * Real.sqrt n + 1 ≤ (2 : ℝ) ^ (4 * (Nat.log 2 n + 2)) := by
        have ha := eight_mul_n_sqrt_le_two_pow_log (by omega : 1 ≤ n)
        have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * (Nat.log 2 n + 2)) := one_le_pow₀ (by norm_num)
        have hstep : 2 * (2 : ℝ) ^ (3 * (Nat.log 2 n + 2)) ≤ (2 : ℝ) ^ (4 * (Nat.log 2 n + 2)) := by
          rw [show 2 * (2 : ℝ) ^ (3 * (Nat.log 2 n + 2)) =
              (2 : ℝ) ^ (3 * (Nat.log 2 n + 2) + 1) by rw [pow_succ, mul_comm]]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      have hlog2 : Real.logb 2 (2 * (4 * (n : ℝ)) * Real.sqrt n + 1) ≤
          4 * ((Nat.log 2 n + 2 : ℕ) : ℝ) := by
        have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h2
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h
        push_cast at h ⊢
        exact h
      have hbnR : 12 * (n : ℝ) * ((Nat.log 2 n + 2 : ℕ) : ℝ) ≤ (b n : ℝ) := by exact_mod_cast hbn
      have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have hLpos : (0 : ℝ) ≤ ((Nat.log 2 n + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hbad
  filter_upwards [eventually_ge_atTop 1] with n hn1
  refine uniformFin_measureReal_le_badLatticeEvent fun A htrunc hfail => ?_
  by_contra hnot
  have hdisj := no_short_int_of_not_mem_badLatticeEvent hnot
  let a : Fin n → ℕ := fun j => (floorBitsFin (b n) (A 0 j) : ℕ)
  have hmat : truncMatrix (truncFixed (b n)) (Matrix.of A) =
      Matrix.of fun (_ : Fin 1) j => ((a j : ℤ) : ℝ) / (2 : ℝ) ^ (b n) := by
    ext i j
    fin_cases i
    rw [truncMatrix_apply]
    simpa [a] using htrunc j
  rw [hmat] at hdisj
  obtain ⟨w, hwlen, hwacc⟩ := dual_stacked_complete hn1 hn1 (le_refl (b n))
    (Matrix.of fun (_ : Fin 1) j => (a j : ℤ)) hdisj
  simp only [Nat.sub_self] at hwlen hwacc
  have hinst : intPartInstance (List.ofFn a) =
      (vecToIntTable (stackedIntBasisVec (Matrix.of fun (_ : Fin 1) j => (a j : ℤ)) 0),
       intCertRadius n 0) := by
    unfold intPartInstance
    simp [intPartBasisTable_ofFn_eq]
  have hwlen' : w.length ≤ p.eval (encList encNat (List.ofFn a)).length := by
    rw [← hinst] at hwlen
    exact hwlen.trans (hp (List.ofFn a))
  have hver : intPartNondetVerifier (List.ofFn a, w) = true := by
    unfold intPartNondetVerifier
    have h0n : 0 < n := by omega
    simp only [List.length_ofFn, h0n, decide_true, Bool.true_and, hinst, hwacc]
  exact hfail ⟨w, hwlen', hver⟩

/-! ### Concrete Non-Degenerate Joint Non-Vacuity Witnesses -/

/-- Non-degenerate `n = 2` integer partitioning instance `a = ![30, 900]` where no nonzero short
integer vector exists: both `intPartDetCertifier` and `intPartNondetVerifier` strictly certify
`¬ HasPerfectPartition ![30, 900]`. -/
theorem witness_intPart_nonvacuous :
    intPartDetCertifier (List.ofFn (![30, 900] : Fin 2 → ℕ)) = true ∧
    (∃ w : List Bool, intPartNondetVerifier (List.ofFn (![30, 900] : Fin 2 → ℕ), w) = true) ∧
    ¬ HasPerfectPartition (![30, 900] : Fin 2 → ℕ) := by
  let a : Fin 2 → ℕ := ![30, 900]
  let K : Matrix (Fin 1) (Fin 2) ℤ := Matrix.of fun _ j => (a j : ℤ)
  have hdisj : ∀ z : Fin 2 → ℤ, z ≠ 0 →
      (∃ i : Fin 1, 2 * (4 * (2 : ℝ)) * Real.sqrt 2 * (1 / (2 : ℝ) ^ 0) <
        |dotProduct ((Matrix.of fun r c => (K r c : ℝ) / (2 : ℝ) ^ 0) i)
          (fun j => (z j : ℝ))|) ∨
        (∃ j : Fin 2, 2 * (4 * (2 : ℝ)) * Real.sqrt 2 < |(z j : ℝ)|) := by
    intro z hz0
    have hsqrt2 : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    by_cases hdot0 : 30 * z 0 + 900 * z 1 = 0
    · right
      have hz1_ne : z 1 ≠ 0 := by
        intro h1
        have h0 : z 0 = 0 := by omega
        exact hz0 (by ext j; fin_cases j <;> assumption)
      have hbig : (30 : ℤ) ≤ |z 0| := by rw [le_abs]; omega
      refine ⟨0, ?_⟩
      have h30 : (30 : ℝ) ≤ |(z 0 : ℝ)| := by exact_mod_cast hbig
      linarith
    · left
      refine ⟨0, ?_⟩
      simp only [Matrix.of_apply, K, a, pow_zero, div_one, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat, Int.cast_ofNat]
      have hge30 : (30 : ℤ) ≤ |30 * z 0 + 900 * z 1| := by rw [le_abs]; omega
      have hge30R : (30 : ℝ) ≤ |30 * (z 0 : ℝ) + 900 * (z 1 : ℝ)| := by exact_mod_cast hge30
      linarith
  have hlll := lll_stacked_complete (by omega) (by omega) (le_refl 0) K (by
    intro z hz
    rcases hdisj z hz with ⟨i, hi⟩ | ⟨j, hj⟩
    · left
      refine ⟨i, lt_of_le_of_lt (by norm_num) hi⟩
    · right
      refine ⟨j, lt_of_le_of_lt (by norm_num) hj⟩)
  obtain ⟨w, -, hwacc⟩ := dual_stacked_complete (by omega) (by omega) (le_refl 0) K hdisj
  have hdet : intPartDetCertifier (List.ofFn a) = true := by
    unfold intPartDetCertifier intPartInstance
    rw [intPartBasisTable_ofFn_eq]
    simpa [K] using hlll
  have hnd : intPartNondetVerifier (List.ofFn a, w) = true := by
    unfold intPartNondetVerifier intPartInstance
    rw [intPartBasisTable_ofFn_eq]
    simpa [K] using hwacc
  exact ⟨hdet, ⟨w, hnd⟩, intPartDetCertifier_sound a hdet⟩

/-- Non-degenerate `m = 1, n = 2` real matrix witness where `gaussianDetCertifier` strictly
certifies a positive lower bound on `disc(A)`. -/
theorem witness_gaussian_nonvacuous :
    ∃ A : Matrix (Fin 1) (Fin 2) ℝ,
      0 < (gaussianDetCertifier (truncIntTable (thm1Bits 2) A) : ℝ) ∧
      (gaussianDetCertifier (truncIntTable (thm1Bits 2) A) : ℝ) < matrixDiscrepancy A := by
  let A : Matrix (Fin 1) (Fin 2) ℝ :=
    Matrix.of fun _ j => ((![30, 900] : Fin 2 → ℕ) j : ℝ) / (2 : ℝ) ^ (thm1Exp 1 2)
  have hposQ : 0 < gaussianDetCertifier (truncIntTable (thm1Bits 2) A) := by
    have hK : truncIntMatrix (thm1Bits 2) A =
        Matrix.of fun (_ : Fin 1) j => ((![30, 900] : Fin 2 → ℕ) j : ℤ) * (2 : ℤ) ^ 31 := by
      ext i j
      fin_cases i
      rw [truncIntMatrix_apply]
      have hexp : thm1Exp 1 2 = 33 := by decide
      have hbits : thm1Bits 2 = 64 := by decide
      simp only [Matrix.of_apply, A, hexp, hbits]
      have hmul : (2 : ℝ) ^ 64 * (((![30, 900] : Fin 2 → ℕ) j : ℝ) / (2 : ℝ) ^ 33) =
          ((((![30, 900] : Fin 2 → ℕ) j : ℤ) * (2 : ℤ) ^ 31 : ℤ) : ℝ) := by
        push_cast; ring
      rw [hmul, Int.floor_intCast]
    have hdisj : ∀ z : Fin 2 → ℤ, z ≠ 0 →
        (∃ i : Fin 1, 2 * (2 : ℝ) ^ 2 * Real.sqrt 2 * (1 / (2 : ℝ) ^ (thm1Exp 1 2)) <
          |dotProduct ((Matrix.of fun r c =>
            ((truncIntMatrix (thm1Bits 2) A r c : ℤ) : ℝ) / (2 : ℝ) ^ (thm1Bits 2)) i)
            (fun j => (z j : ℝ))|) ∨
          (∃ j : Fin 2, 2 * (2 : ℝ) ^ 2 * Real.sqrt 2 < |(z j : ℝ)|) := by
      intro z hz0
      have hsqrt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hexp : thm1Exp 1 2 = 33 := by decide
      have hbits : thm1Bits 2 = 64 := by decide
      by_cases hdot0 : 30 * z 0 + 900 * z 1 = 0
      · right
        have hz1_ne : z 1 ≠ 0 := by
          intro h1
          have h0 : z 0 = 0 := by omega
          exact hz0 (by ext j; fin_cases j <;> assumption)
        have hbig : (30 : ℤ) ≤ |z 0| := by rw [le_abs]; omega
        refine ⟨0, ?_⟩
        have h30 : (30 : ℝ) ≤ |(z 0 : ℝ)| := by exact_mod_cast hbig
        nlinarith
      · left
        refine ⟨0, ?_⟩
        rw [hK, hexp, hbits]
        simp only [Matrix.of_apply, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Nat.cast_ofNat,
          Int.cast_ofNat]
        have hfac : ((30 : ℝ) * 2 ^ 31 / 2 ^ 64) * (z 0 : ℝ) +
            ((900 : ℝ) * 2 ^ 31 / 2 ^ 64) * (z 1 : ℝ) =
            ((30 * z 0 + 900 * z 1 : ℤ) : ℝ) / (2 : ℝ) ^ 33 := by
          push_cast; ring
        rw [hfac, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 33)]
        have hge30 : (30 : ℤ) ≤ |30 * z 0 + 900 * z 1| := by rw [le_abs]; omega
        have hge30R : (30 : ℝ) ≤ |((30 * z 0 + 900 * z 1 : ℤ) : ℝ)| := by exact_mod_cast hge30
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ 33 := by positivity
        rw [one_div, ← div_eq_mul_inv, div_lt_div_iff_of_pos_right h2pos]
        nlinarith
    have hfalse := lll_stacked_complete (by omega) (by omega)
      (by decide : thm1Exp 1 2 ≤ thm1Bits 2) (truncIntMatrix (thm1Bits 2) A) hdisj
    have hval : gaussianDetCertifier (truncIntTable (thm1Bits 2) A) =
        (1 / 2 : ℚ) ^ (thm1Exp 1 2 + 1) := by
      unfold gaussianDetCertifier
      dsimp only
      rw [numRows_truncIntTable, numCols_truncIntTable, truncIntTable_eq,
        stackedIntBasisTable_ofMatrix_eq, hfalse]
      have hcond : thm1Exp 1 2 + 2 + 1 ≤ thm1Bits 2 := by decide
      simp [hcond]
    rw [hval]
    positivity
  exact ⟨A, by exact_mod_cast hposQ, gaussianDetCertifier_strict_sound A hposQ⟩

end Papers.lipics_itcs_2023_98
