module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrey Osipov, "Miura-like transformations between Bogoyavlensky lattices and inverse spectral
problems for band operators", arXiv:2307.00288, https://arxiv.org/abs/2307.00288. Original paper
copyright (c) 2023 Andrey Osipov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2307_00288.FiniteMiura

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Worked `p = 2` Example: Finite Lattices `\eqref{prob4}` (`N = 4`) and `\eqref{sumb3}` (`N = 3`)

Complete formalization under standard Lean axioms of the worked `p = 2` example from Section 4
(`lines 1228–1340`) of Andrey Osipov, *Miura-like transformations between Bogoyavlensky lattices
and inverse spectral problems for band operators* (`arXiv:2307.00288v1`).

## Main declarations

- **Componentwise Lattice ODEs**: `probFinRhs_two_four_zero`–`probFinRhs_two_four_four`,
  `sumbFinRhs_two_three_zero`–`sumbFinRhs_two_three_three`, `sumbFinRhs_two_three_sum_eq_zero`,
  `sumbFinRhs_two_three_printed_line1245_ne_sum_zero`.
- **Characteristic Polynomials, Trace, Rank `6`, and FRC**: `charpoly_matL1Fin_two_four`,
  `trace_matL1Fin_two_four_pow_three_div_three`, `charpoly_matL2Fin_two_three`,
  `det_matL1Fin_two_four`, `det_matL2Fin_two_three`, `rank_matL1Fin_two_four`,
  `rank_matL2Fin_two_three`, `rank_hankelSubmatrix_momentSeqL1Fin_two_four`,
  `rank_hankelSubmatrix_momentSeqL2Fin_two_three`, `frcC_two_four_eq`,
  `frcC_two_four_zero`–`frcC_two_four_five`, `frcCTilde_two_three_eq`,
  `frcCTilde_two_three_zero`–`frcCTilde_two_three_five`, `frcCTilde_two_three_miuraForwardFin`.
- **Moment Recurrences (`\eqref{s31}`, `\eqref{ds}`, `\eqref{tds}`)**:
  `momentL1Fin_two_four_col_recurrence`, `frcD_two_four_eq`,
  `momentL1Fin_two_four_row1_recurrence`, `momentL1Fin_two_four_three_zero`,
  `momentL1Fin_two_four_row2_counterexample`, `momentL2Fin_two_three_col_recurrence`,
  `frcDTilde_two_three_eq`, `momentL2Fin_two_three_row1_recurrence`,
  `momentL2Fin_two_three_three_zero`.
- **First Integrals `{I_1, I_2, J_1, J_2}` and `\tilde D_2` Non-Conservation**:
  `prob4I1`–`prob4J2`, `hasDerivWithinAt_prob4I1_zero`–`prob4J2_const`, `sumb3I1`–`sumb3J1`,
  `hasDerivWithinAt_sumb3I1_zero`–`sumb3J1_const`,
  `sumb3I1_miuraForwardFin`–`sumb3J1_miuraForwardFin`, `sumb3DTilde2`,
  `hasDerivWithinAt_sumb3DTilde2`, `sumb3DTilde2_not_const_witness`.

## Source correspondence

Corresponds to `main.tex` (`lines 1228–1340`):
- `\eqref{prob4}` and `\eqref{sumb3}` (`lines 1230–1249`): `probFinRhs_two_four_*`,
  `sumbFinRhs_two_three_*`.
- Rank `6`, moment recurrences, and `\eqref{s31}` (`lines 1250–1268`): `rank_*`,
  `momentL1Fin_two_four_*`.
- `C`, `P_{L1_4}(\gamma)`, trace identity, `\tilde C` (`\eqref{tilc3}`), and `P_{L2_3}(\gamma)`
  (`lines 1269–1302`): `frcC_two_four_*`, `charpoly_matL1Fin_two_four`,
  `trace_matL1Fin_two_four_pow_three_div_three`, `frcCTilde_two_three_*`,
  `charpoly_matL2Fin_two_three`.
- First integrals `{I_1, I_2, J_1, J_2}` and `\tilde D_2` (`lines 1303–1339`):
  `prob4I1`–`prob4J2`, `sumb3I1`–`sumb3J1`, `momentL2Fin_two_three_three_zero`, `sumb3DTilde2_*`.

## Formalization Notes

- On line 1245 of `main.tex`, the second equation of `\eqref{sumb3}`
  is printed as `\overset \cdot b_1 = b_1 (b_2 + b_3 - b_1)` instead of `b_1 (b_2 + b_3 - b_0)`,
  breaking conservation of `b_0 + b_1 + b_2 + b_3`
  (`sumbFinRhs_two_three_printed_line1245_ne_sum_zero`).
- On line 1259 of `main.tex` (specializing `\eqref{ds}`), the row-6
  finite-rank coefficients `{a_1 + a_3, -a_0 a_3}` from `l = 1` are also written for `l = 2`, where
  `S_{3+k}^2` (row 7 of the `(2, 1)`-Hankel matrix) violates that relation at `k = 1`
  (`momentL1Fin_two_four_row2_counterexample`).
-/

namespace Papers.arxiv_2307_00288

public section

noncomputable section

open scoped Matrix Topology

/-! ### Componentwise ODEs for `\eqref{prob4}` and `\eqref{sumb3}` -/

section ComponentwiseODEs

/-- Component `i = 0` of `\eqref{prob4}` (`p = 2, N = 4`): `\dot a_0 = a_0 a_1 a_2`. -/
theorem probFinRhs_two_four_zero (a : Fin 5 → ℂ) : probFinRhs 2 4 a 0 = a 0 * a 1 * a 2 := by
  simp [probFinRhs_apply, Fin.prod_univ_two]; ring

/-- Component `i = 1` of `\eqref{prob4}` (`p = 2, N = 4`): `\dot a_1 = a_1 a_2 a_3`. -/
theorem probFinRhs_two_four_one (a : Fin 5 → ℂ) : probFinRhs 2 4 a 1 = a 1 * a 2 * a 3 := by
  simp [probFinRhs_apply, Fin.prod_univ_two]; ring

/-- Component `i = 2` of `\eqref{prob4}` (`p = 2, N = 4`): `\dot a_2 = a_2 a_3 a_4 - a_2 a_1 a_0`.
-/
theorem probFinRhs_two_four_two (a : Fin 5 → ℂ) :
    probFinRhs 2 4 a 2 = a 2 * a 3 * a 4 - a 2 * a 1 * a 0 := by
  simp [probFinRhs_apply, Fin.prod_univ_two]; ring

/-- Component `i = 3` of `\eqref{prob4}` (`p = 2, N = 4`): `\dot a_3 = -a_3 a_2 a_1`. -/
theorem probFinRhs_two_four_three (a : Fin 5 → ℂ) : probFinRhs 2 4 a 3 = -(a 3 * a 2 * a 1) := by
  simp [probFinRhs_apply, Fin.prod_univ_two]; ring

/-- Component `i = 4` of `\eqref{prob4}` (`p = 2, N = 4`): `\dot a_4 = -a_4 a_3 a_2`. -/
theorem probFinRhs_two_four_four (a : Fin 5 → ℂ) : probFinRhs 2 4 a 4 = -(a 4 * a 3 * a 2) := by
  simp [probFinRhs_apply, Fin.prod_univ_two]; ring

/-- Component `i = 0` of `\eqref{sumb3}` (`p = 2, N = 3`): `\dot b_0 = b_0 (b_1 + b_2)`. -/
theorem sumbFinRhs_two_three_zero (b : Fin 4 → ℂ) : sumbFinRhs 2 3 b 0 = b 0 * (b 1 + b 2) := by
  rw [sumbFinRhs_apply, Finset.sum_fin_eq_sum_range, Finset.sum_fin_eq_sum_range]
  simp [Finset.sum_range_succ]

/-- Component `i = 1` of `\eqref{sumb3}` (`p = 2, N = 3`): `\dot b_1 = b_1 (b_2 + b_3 - b_0)`. -/
theorem sumbFinRhs_two_three_one (b : Fin 4 → ℂ) :
    sumbFinRhs 2 3 b 1 = b 1 * (b 2 + b 3 - b 0) := by
  rw [sumbFinRhs_apply, Finset.sum_fin_eq_sum_range, Finset.sum_fin_eq_sum_range]
  simp [Finset.sum_range_succ]

/-- Component `i = 2` of `\eqref{sumb3}` (`p = 2, N = 3`): `\dot b_2 = b_2 (b_3 - b 1 - b 0)`. -/
theorem sumbFinRhs_two_three_two (b : Fin 4 → ℂ) :
    sumbFinRhs 2 3 b 2 = b 2 * (b 3 - b 1 - b 0) := by
  suffices b 2 * (b 3 - (b 1 + b 0)) = b 2 * (b 3 - b 1 - b 0) by
    rw [sumbFinRhs_apply, Finset.sum_fin_eq_sum_range, Finset.sum_fin_eq_sum_range]
    simpa [Finset.sum_range_succ] using this
  ring

/-- Component `i = 3` of `\eqref{sumb3}` (`p = 2, N = 3`): `\dot b_3 = b_3 (-b_2 - b 1)`. -/
theorem sumbFinRhs_two_three_three (b : Fin 4 → ℂ) : sumbFinRhs 2 3 b 3 = b 3 * (-b 2 - b 1) := by
  suffices b 3 * (0 - (b 2 + b 1)) = b 3 * (-b 2 - b 1) by
    rw [sumbFinRhs_apply, Finset.sum_fin_eq_sum_range, Finset.sum_fin_eq_sum_range]
    simpa [Finset.sum_range_succ] using this
  ring

/-- Sum of right-hand sides of `\eqref{sumb3}` vanishes identically (`I_1` conservation). -/
theorem sumbFinRhs_two_three_sum_eq_zero (b : Fin 4 → ℂ) : ∑ i : Fin 4, sumbFinRhs 2 3 b i = 0 := by
  rw [Fin.sum_univ_four, sumbFinRhs_two_three_zero, sumbFinRhs_two_three_one,
    sumbFinRhs_two_three_two, sumbFinRhs_two_three_three]; ring

/-- Erratum witness for `\eqref{sumb3}`: replacing `b_1 (b_2 + b_3 - b_0)` by the printed
`b_1 (b_2 + b_3 - b_1)` breaks conservation of `b_0 + b_1 + b_2 + b_3` on `![1, 2, 1, 1]`. -/
theorem sumbFinRhs_two_three_printed_line1245_ne_sum_zero :
    let b : Fin 4 → ℂ := ![1, 2, 1, 1]
    (∀ i, b i ≠ 0) ∧ b 0 * (b 1 + b 2) + b 1 * (b 2 + b 3 - b 1) +
      b 2 * (b 3 - b 1 - b 0) + b 3 * (-b 2 - b 1) ≠ 0 := by
  intro b; refine ⟨fun i ↦ by fin_cases i <;> norm_num [b], ?_⟩; norm_num [b]

end ComponentwiseODEs

/-! ### Low-Order Matrix Powers, FRC, Characteristic Polynomials, Trace, and Rank `6` -/

section SpectralAndFRC

private lemma matL1Fin_two_four_pow_col0 (a : Fin 5 → ℂ) :
    ∀ k ≤ 8, ∀ i : Fin 6,
      (matL1Fin 2 4 a ^ k) i 0 =
        match k, i.1 with
        | 0, 0 => 1 | 1, 1 => a 0 | 2, 2 => a 0 * a 1 | 3, 0 => a 0 * a 1
        | 3, 3 => a 0 * a 1 * a 2 | 4, 1 => a 0 * a 1 * (a 0 + a 2)
        | 4, 4 => a 0 * a 1 * a 2 * a 3 | 5, 2 => a 0 * a 1 * (a 0 * a 1 + a 1 * a 2 + a 2 * a 3)
        | 5, 5 => a 0 * a 1 * a 2 * a 3 * a 4
        | 6, 0 => a 0 * a 1 * (a 0 * a 1 + a 1 * a 2 + a 2 * a 3)
        | 6, 3 => a 0 * a 1 * a 2 * (a 0 * a 1 + a 1 * a 2 + a 2 * a 3 + a 3 * a 4)
        | 7, 1 => a 0 * a 1 * a 2 * (a 0 * a 1 + a 1 * a 2 + a 2 * a 3 + a 3 * a 4) +
            a 0 ^ 2 * a 1 * (a 0 * a 1 + a 1 * a 2 + a 2 * a 3)
        | 7, 4 => a 0 * a 1 * a 2 * a 3 * (a 0 * a 1 + a 1 * a 2 + a 2 * a 3 + a 3 * a 4)
        | 8, 2 => (a 0 * a 1 ^ 2 * a 2 + a 0 * a 1 * a 2 * a 3) *
              (a 0 * a 1 + a 1 * a 2 + a 2 * a 3 + a 3 * a 4) +
            a 0 ^ 2 * a 1 ^ 2 * (a 0 * a 1 + a 1 * a 2 + a 2 * a 3)
        | 8, 5 => a 0 * a 1 * a 2 * a 3 * a 4 * (a 0 * a 1 + a 1 * a 2 + a 2 * a 3 + a 3 * a 4)
        | _, _ => 0 := by
  intro k hk; induction k with
  | zero => intro i; fin_cases i <;> simp
  | succ k ih =>
    have hk8 : k ≤ 8 := by omega
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
    all_goals first | omega |
      (intro i; rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_six]; simp only [ih hk8];
        fin_cases i <;> (simp only [Fin.reduceFinMk, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          matL1Fin_apply, Nat.reduceAdd, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod,
          Nat.reduceMod, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, OfNat.ofNat_ne_one,
          Nat.reduceEqDiff, Nat.succ_ne_self, zero_add, add_zero, mul_zero, zero_mul,
          one_mul, mul_one, ↓reduceIte, ↓reduceDIte]; first | done | ring))

private lemma matL2Fin_two_three_pow_row0 (b : Fin 4 → ℂ) :
    ∀ k ≤ 8, ∀ j : Fin 6,
      (matL2Fin 2 3 b ^ k) 0 j =
        match k, j.1 with
        | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1 | 3, 0 => b 0 | 3, 3 => 1
        | 4, 1 => b 0 + b 1 | 4, 4 => 1 | 5, 2 => b 0 + b 1 + b 2 | 5, 5 => 1
        | 6, 0 => b 0 * (b 0 + b 1 + b 2) | 6, 3 => b 0 + b 1 + b 2 + b 3
        | 7, 1 => b 0 * (b 0 + b 1 + b 2) + b 1 * (b 0 + b 1 + b 2 + b 3)
        | 7, 4 => b 0 + b 1 + b 2 + b 3
        | 8, 2 => b 0 * (b 0 + b 1 + b 2) + (b 1 + b 2) * (b 0 + b 1 + b 2 + b 3)
        | 8, 5 => b 0 + b 1 + b 2 + b 3 | _, _ => 0 := by
  intro k hk; induction k with
  | zero => intro j; fin_cases j <;> simp
  | succ k ih =>
    have hk8 : k ≤ 8 := by omega
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
    all_goals first | omega |
      (intro j; rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_six]; simp only [ih hk8];
        fin_cases j <;> (simp only [Fin.reduceFinMk, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          matL2Fin_apply, Nat.reduceAdd, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod,
          Nat.reduceMod, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, OfNat.ofNat_ne_one,
          Nat.reduceEqDiff, Nat.succ_ne_self, zero_add, add_zero, mul_zero, zero_mul,
          one_mul, mul_one, ↓reduceIte, ↓reduceDIte]; first | done | ring))

/-- Explicit column-`6` finite-rank coefficients `frcC 2 4 a` of `L1_4`. -/
theorem frcC_two_four_eq {a : Fin 5 → ℂ} (ha : ∀ i, a i ≠ 0) :
    frcC 2 4 a = ![0, 0, a 0 * a 1 + a 1 * a 2 + a 2 * a 3 + a 3 * a 4,
      0, 0, -(a 0 * a 1 * a 3 * a 4)] := by
  symm; refine eq_frcC_of_recurrence (p := 2) (N := 4) (by decide) (by decide) ha fun i ↦ ?_
  simp only [BandOperator.hankelEntry_def, Nat.div_one, Nat.mod_one, momentSeqL1Fin_apply,
    ← momentL1Fin_def]
  rw [Fin.sum_univ_six]; dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  fin_cases i <;> simp [momentL1Fin_of_lt, matL1Fin_two_four_pow_col0] <;> ring

/-- Coefficient `C_0 = 0` for `L1_4`. -/
theorem frcC_two_four_zero {a : Fin 5 → ℂ} (ha : ∀ i, a i ≠ 0) : frcC 2 4 a 0 = 0 := by
  simp [frcC_two_four_eq ha]
/-- Coefficient `C_1 = 0` for `L1_4`. -/
theorem frcC_two_four_one {a : Fin 5 → ℂ} (ha : ∀ i, a i ≠ 0) : frcC 2 4 a 1 = 0 := by
  simp [frcC_two_four_eq ha]
/-- Nonzero coefficient `C_2 = a_0 a_1 + a_1 a_2 + a_2 a_3 + a_3 a_4` for `L1_4`. -/
theorem frcC_two_four_two {a : Fin 5 → ℂ} (ha : ∀ i, a i ≠ 0) :
    frcC 2 4 a 2 = a 0 * a 1 + a 1 * a 2 + a 2 * a 3 + a 3 * a 4 := by simp [frcC_two_four_eq ha]
/-- Coefficient `C_3 = 0` for `L1_4`. -/
theorem frcC_two_four_three {a : Fin 5 → ℂ} (ha : ∀ i, a i ≠ 0) : frcC 2 4 a 3 = 0 := by
  simp [frcC_two_four_eq ha]
/-- Coefficient `C_4 = 0` for `L1_4`. -/
theorem frcC_two_four_four {a : Fin 5 → ℂ} (ha : ∀ i, a i ≠ 0) : frcC 2 4 a 4 = 0 := by
  simp [frcC_two_four_eq ha]
/-- Nonzero coefficient `C_5 = -a_0 a_1 a_3 a_4` for `L1_4`. -/
theorem frcC_two_four_five {a : Fin 5 → ℂ} (ha : ∀ i, a i ≠ 0) :
    frcC 2 4 a 5 = -(a 0 * a 1 * a 3 * a 4) := by simp [frcC_two_four_eq ha]

/-- Explicit row-`6` finite-rank coefficients `frcCTilde 2 3 b` of `L2_3`. -/
theorem frcCTilde_two_three_eq {b : Fin 4 → ℂ} (hb : ∀ i, b i ≠ 0) :
    frcCTilde 2 3 b = ![0, 0, b 0 + b 1 + b 2 + b 3, 0, 0, -(b 0 * b 3)] := by
  symm; refine eq_frcCTilde_of_recurrence (p := 2) (N := 3) (by decide) hb fun j ↦ ?_
  simp only [BandOperator.hankelEntry_def, Nat.div_one, Nat.mod_one, momentSeqL2Fin_apply,
    ← momentL2Fin_def]
  rw [Fin.sum_univ_six]; dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  fin_cases j <;> simp [momentL2Fin_of_lt, matL2Fin_two_three_pow_row0] <;> ring

/-- Coefficient `\tilde C_0 = 0` for `L2_3`. -/
theorem frcCTilde_two_three_zero {b : Fin 4 → ℂ} (hb : ∀ i, b i ≠ 0) : frcCTilde 2 3 b 0 = 0 := by
  simp [frcCTilde_two_three_eq hb]
/-- Coefficient `\tilde C_1 = 0` for `L2_3`. -/
theorem frcCTilde_two_three_one {b : Fin 4 → ℂ} (hb : ∀ i, b i ≠ 0) : frcCTilde 2 3 b 1 = 0 := by
  simp [frcCTilde_two_three_eq hb]
/-- Nonzero coefficient `\tilde C_2 = b_0 + b_1 + b_2 + b_3` for `L2_3`. -/
theorem frcCTilde_two_three_two {b : Fin 4 → ℂ} (hb : ∀ i, b i ≠ 0) :
    frcCTilde 2 3 b 2 = b 0 + b 1 + b 2 + b 3 := by simp [frcCTilde_two_three_eq hb]
/-- Coefficient `\tilde C_3 = 0` for `L2_3`. -/
theorem frcCTilde_two_three_three {b : Fin 4 → ℂ} (hb : ∀ i, b i ≠ 0) : frcCTilde 2 3 b 3 = 0 := by
  simp [frcCTilde_two_three_eq hb]
/-- Coefficient `\tilde C_4 = 0` for `L2_3`. -/
theorem frcCTilde_two_three_four {b : Fin 4 → ℂ} (hb : ∀ i, b i ≠ 0) : frcCTilde 2 3 b 4 = 0 := by
  simp [frcCTilde_two_three_eq hb]
/-- Nonzero coefficient `\tilde C_5 = -b_0 b_3` for `L2_3`. -/
theorem frcCTilde_two_three_five {b : Fin 4 → ℂ} (hb : ∀ i, b i ≠ 0) :
    frcCTilde 2 3 b 5 = -(b 0 * b 3) := by simp [frcCTilde_two_three_eq hb]

/-- Coincidence `\tilde C = C` (`\eqref{tilc3}`) for `L2_3` and `L1_4` under `miuraForwardFin 2 3`.
-/
theorem frcCTilde_two_three_miuraForwardFin {a : Fin 5 → ℂ} (ha : ∀ i, a i ≠ 0) (v : Fin 6) :
    frcCTilde 2 3 (miuraForwardFin 2 3 a) v = frcC 2 4 a v := by
  simpa using frcCTilde_eq_frcC_miura (p := 2) (n₀ := 3) (by decide) (by decide) ha v

private lemma continuous_ite_zero {α : Type*} [TopologicalSpace α]
    (P : Prop) [Decidable P] {f : α → ℂ} (hf : Continuous f) :
    Continuous fun x ↦ if P then f x else 0 := by
  split_ifs; exacts [hf, continuous_const]

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_poly_prod_coeff {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (Q : ι → α → Polynomial ℂ)
    (hQ : ∀ i r, Continuous fun x ↦ (Q i x).coeff r) (r : ℕ) :
    Continuous fun x ↦ (∏ i ∈ s, Q i x).coeff r := by
  classical
  induction s using Finset.induction_on generalizing r with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha, Polynomial.coeff_mul]
    exact continuous_finset_sum' _ _ fun ij _ ↦ (hQ a ij.1).mul (ih ij.2)

private lemma continuous_charpoly_coeff {α : Type*} [TopologicalSpace α]
    (M : α → Matrix (Fin 6) (Fin 6) ℂ) (hM : ∀ i j, Continuous fun x ↦ M x i j) (d : ℕ) :
    Continuous fun x ↦ (M x).charpoly.coeff d := by
  have heq : (fun x ↦ (M x).charpoly.coeff d) =
      fun x ↦ ∑ σ : Equiv.Perm (Fin 6),
        (Equiv.Perm.sign σ : ℤ) • (∏ i : Fin 6, (M x).charmatrix (σ i) i).coeff d := by
    ext x; simp [Matrix.charpoly, Matrix.det_apply, Units.smul_def]
  rw [heq]
  refine continuous_finset_sum' Finset.univ _ fun σ _ ↦ Continuous.const_smul ?_ _
  refine continuous_poly_prod_coeff Finset.univ
    (fun i x ↦ (M x).charmatrix (σ i) i) (fun i r ↦ ?_) d
  by_cases h : σ i = i
  · have hcoeff : ∀ x, ((M x).charmatrix (σ i) i).coeff r =
        (if r = 1 then 1 else 0) - if r = 0 then M x i i else 0 := fun x ↦ by
      simp [h, Polynomial.coeff_X, Polynomial.coeff_C, eq_comm]
    simp_rw [hcoeff]
    exact continuous_const.sub (continuous_ite_zero _ (hM _ _))
  · have hcoeff : ∀ x, ((M x).charmatrix (σ i) i).coeff r =
        if r = 0 then -M x (σ i) i else 0 := fun x ↦ by
      by_cases hr : r = 0 <;> simp [h, hr, Polynomial.coeff_C]
    simp_rw [hcoeff]
    exact continuous_ite_zero _ (hM _ _).neg

private lemma eq_of_eq_on_ne_zero {N : ℕ} {f g : (Fin N → ℂ) → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ x, (∀ i, x i ≠ 0) → f x = g x) (x : Fin N → ℂ) : f x = g x := by
  let u : ℕ → Fin N → ℂ := fun n i ↦ x i + (((n : ℝ) + 1)⁻¹ : ℝ)
  have hu_tend : Filter.Tendsto u Filter.atTop (𝓝 x) := by
    rw [tendsto_pi_nhds]; intro i
    have h0 : Filter.Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ : ℝ)) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [u] using tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).comp h0)
  have hu_ne : ∀ᶠ n in Filter.atTop, ∀ i, u n i ≠ 0 := by
    rw [Filter.eventually_all]; intro i
    have hfin : ({n : ℕ | u n i = 0} : Set ℕ).Finite := by
      refine Set.Finite.of_finite_image (f := fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ : ℂ)) ?_ ?_
      · refine (Set.finite_singleton (-x i)).subset fun z hz ↦ ?_
        rcases hz with ⟨n, hn, rfl⟩; simp only [u, Set.mem_ofPred_eq] at hn
        rw [Set.mem_singleton_iff]; push_cast at hn; linear_combination hn
      · intro m _ n _ hmn; exact Nat.cast_injective (add_right_cancel (inv_injective hmn))
    exact Filter.eventually_of_mem (Nat.cofinite_eq_atTop ▸ hfin.compl_mem_cofinite) fun _ hn ↦ hn
  exact tendsto_nhds_unique (hf.continuousAt.tendsto.comp hu_tend)
    ((hg.continuousAt.tendsto.comp hu_tend).congr' (hu_ne.mono fun n hn ↦ (hfg _ hn).symm))

private lemma charpoly_eq_of_neg_coeffs {M : Matrix (Fin 6) (Fin 6) ℂ} {c₂ c₅ : ℂ}
    (h0 : 0 = -(M.charpoly.coeff 5)) (h1 : 0 = -(M.charpoly.coeff 4))
    (h2 : c₂ = -(M.charpoly.coeff 3)) (h3 : 0 = -(M.charpoly.coeff 2))
    (h4 : 0 = -(M.charpoly.coeff 1)) (h5 : -c₅ = -(M.charpoly.coeff 0)) :
    M.charpoly = Polynomial.X ^ 6 - Polynomial.C c₂ * Polynomial.X ^ 3 + Polynomial.C c₅ := by
  have hdeg : M.charpoly.natDegree = 6 := by simp [Matrix.charpoly_natDegree_eq_dim]
  have h6 : M.charpoly.coeff 6 = 1 := by
    have hmon := M.charpoly_monic; rwa [Polynomial.Monic, Polynomial.leadingCoeff, hdeg] at hmon
  ext d; simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_C]
  rcases d with _ | _ | _ | _ | _ | _ | _ | d
  · simp [neg_inj.mp h5.symm]
  · simp [neg_eq_zero.mp h4.symm]
  · simp [neg_eq_zero.mp h3.symm]
  · simp [neg_eq_iff_eq_neg.mp h2.symm]
  · simp [neg_eq_zero.mp h1.symm]
  · simp [neg_eq_zero.mp h0.symm]
  · simp [h6]
  · have hlt : M.charpoly.natDegree < d + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]

private lemma charpoly_cubic_of_ne_zero {N : ℕ} (M : (Fin N → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (c₂ c₅ : (Fin N → ℂ) → ℂ) (hM : ∀ i j, Continuous fun x ↦ M x i j)
    (hc₂ : Continuous c₂) (hc₅ : Continuous c₅)
    (hne : ∀ x, (∀ i, x i ≠ 0) →
      (M x).charpoly =
        Polynomial.X ^ 6 - Polynomial.C (c₂ x) * Polynomial.X ^ 3 + Polynomial.C (c₅ x))
    (x : Fin N → ℂ) :
    (M x).charpoly =
      Polynomial.X ^ 6 - Polynomial.C (c₂ x) * Polynomial.X ^ 3 + Polynomial.C (c₅ x) := by
  ext d
  refine eq_of_eq_on_ne_zero (continuous_charpoly_coeff M hM d) ?_ (fun y hy ↦ by rw [hne y hy]) x
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_C]
  exact ((continuous_ite_zero _ continuous_const).sub
    (hc₂.mul (continuous_ite_zero _ continuous_const))).add (continuous_ite_zero _ hc₅)

/-- Characteristic polynomial `P_{L1_4}(\gamma)` of `L1_4 = matL1Fin 2 4 a`. -/
theorem charpoly_matL1Fin_two_four (a : Fin 5 → ℂ) :
    (matL1Fin 2 4 a).charpoly =
      Polynomial.X ^ 6 -
        Polynomial.C (a 0 * a 1 + a 1 * a 2 + a 2 * a 3 + a 3 * a 4) * Polynomial.X ^ 3 +
        Polynomial.C (a 0 * a 1 * a 3 * a 4) := by
  refine charpoly_cubic_of_ne_zero (matL1Fin 2 4)
    (fun x ↦ x 0 * x 1 + x 1 * x 2 + x 2 * x 3 + x 3 * x 4) (fun x ↦ x 0 * x 1 * x 3 * x 4)
    (fun i j ↦ by simp only [matL1Fin_apply]; split_ifs <;> [exact continuous_const;
      exact continuous_apply _; exact continuous_const])
    (by fun_prop) (by fun_prop) (fun x hx ↦ ?_) a
  have h := proposition_frcC_eq_neg_charpoly_coeff (p := 2) (N := 4) (by decide) (by decide) hx
  apply charpoly_eq_of_neg_coeffs
  · rw [← frcC_two_four_zero hx]; convert h 0
  · rw [← frcC_two_four_one hx]; convert h 1; decide
  · rw [← frcC_two_four_two hx]; convert h 2; decide
  · rw [← frcC_two_four_three hx]; convert h 3; decide
  · rw [← frcC_two_four_four hx]; convert h 4; decide
  · rw [← frcC_two_four_five hx]; convert h 5; decide

private lemma fin6_sum (f : Fin 6 → ℂ) :
    (∑ i : Fin 6, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [Fin.sum_univ_six]

/-- Trace identity `\mathrm{Tr}(L1_4^3) / 3 = \sum_{i=0}^3 a_i a_{i+1}`. -/
theorem trace_matL1Fin_two_four_pow_three_div_three (a : Fin 5 → ℂ) :
    Matrix.trace (matL1Fin 2 4 a ^ 3) / 3 =
      a 0 * a 1 + a 1 * a 2 + a 2 * a 3 + a 3 * a 4 := by
  rw [pow_three]; dsimp only [Matrix.trace, Matrix.diag]
  simp only [Matrix.mul_apply, fin6_sum, Fin.isValue, Fin.coe_ofNat_eq_mod, matL1Fin_apply,
    Nat.reduceAdd, Nat.zero_mod, Nat.one_mod, Nat.reduceMod, zero_add, add_zero,
    OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, OfNat.ofNat_ne_one, Nat.reduceEqDiff,
    Nat.succ_ne_self, mul_zero, zero_mul, one_mul, mul_one, ↓reduceIte, ↓reduceDIte]
  have h0 : a ⟨0, by decide⟩ = a 0 := rfl
  have h1 : a ⟨1, by decide⟩ = a 1 := rfl
  have h2 : a ⟨2, by decide⟩ = a 2 := rfl
  have h3 : a ⟨3, by decide⟩ = a 3 := rfl
  have h4 : a ⟨4, by decide⟩ = a 4 := rfl
  simp only [h0, h1, h2, h3, h4]; ring

/-- Characteristic polynomial `P_{L2_3}(\gamma)` of `L2_3 = matL2Fin 2 3 b`. -/
theorem charpoly_matL2Fin_two_three (b : Fin 4 → ℂ) :
    (matL2Fin 2 3 b).charpoly =
      Polynomial.X ^ 6 -
        Polynomial.C (b 0 + b 1 + b 2 + b 3) * Polynomial.X ^ 3 +
        Polynomial.C (b 0 * b 3) := by
  refine charpoly_cubic_of_ne_zero (matL2Fin 2 3)
    (fun x ↦ x 0 + x 1 + x 2 + x 3) (fun x ↦ x 0 * x 3)
    (fun i j ↦ by simp only [matL2Fin_apply]; split_ifs <;> [exact continuous_const;
      exact continuous_apply _; exact continuous_const])
    (by fun_prop) (by fun_prop) (fun x hx ↦ ?_) b
  have h := proposition_frcCTilde_eq_neg_charpoly_coeff (p := 2) (N := 3) (by decide) hx
  apply charpoly_eq_of_neg_coeffs
  · rw [← frcCTilde_two_three_zero hx]; convert h 0
  · rw [← frcCTilde_two_three_one hx]; convert h 1; decide
  · rw [← frcCTilde_two_three_two hx]; convert h 2; decide
  · rw [← frcCTilde_two_three_three hx]; convert h 3; decide
  · rw [← frcCTilde_two_three_four hx]; convert h 4; decide
  · rw [← frcCTilde_two_three_five hx]; convert h 5; decide

private lemma det_eq_charpoly_eval_zero (M : Matrix (Fin 6) (Fin 6) ℂ) :
    M.det = M.charpoly.eval 0 := by
  have h0 : (Polynomial.evalRingHom (0 : ℂ)).mapMatrix (Matrix.charmatrix M) = -M := by
    ext i j; by_cases hij : i = j <;>
      simp [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom, hij]
  conv_lhs => rw [← neg_neg M, ← h0]
  rw [Matrix.det_neg, ← RingHom.map_det]
  simp only [Matrix.charpoly, Polynomial.coe_evalRingHom, Fintype.card_fin]; ring

/-- Determinant of `L1_4 = matL1Fin 2 4 a`: `\det(L1_4) = a_0 a_1 a_3 a_4`. -/
theorem det_matL1Fin_two_four (a : Fin 5 → ℂ) :
    (matL1Fin 2 4 a).det = a 0 * a 1 * a 3 * a 4 := by
  rw [det_eq_charpoly_eval_zero, charpoly_matL1Fin_two_four]; simp

/-- Determinant of `L2_3 = matL2Fin 2 3 b`: `\det(L2_3) = b_0 b_3`. -/
theorem det_matL2Fin_two_three (b : Fin 4 → ℂ) :
    (matL2Fin 2 3 b).det = b 0 * b 3 := by
  rw [det_eq_charpoly_eval_zero, charpoly_matL2Fin_two_three]; simp

private lemma rank_eq_six_of_det_ne_zero {M : Matrix (Fin 6) (Fin 6) ℂ} (hM : M.det ≠ 0) :
    M.rank = 6 := by
  have h1 : (1 : Matrix (Fin 6) (Fin 6) ℂ).rank ≤ M.rank := by
    calc (1 : Matrix (Fin 6) (Fin 6) ℂ).rank = (M * M⁻¹).rank := by
          rw [Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM)]
      _ ≤ M.rank := Matrix.rank_mul_le_left M M⁻¹
  have h2 : M.rank ≤ 6 := by simpa using Matrix.rank_le_card_height M
  rw [Matrix.rank_one] at h1; simp only [Fintype.card_fin] at h1; omega

/-- Rank `6` of `L1_4 = matL1Fin 2 4 a` for nowhere-vanishing `a`. -/
theorem rank_matL1Fin_two_four {a : Fin 5 → ℂ} (ha : ∀ i, a i ≠ 0) :
    (matL1Fin 2 4 a).rank = 6 := by
  refine rank_eq_six_of_det_ne_zero ?_; rw [det_matL1Fin_two_four]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (ha 0) (ha 1)) (ha 3)) (ha 4)

/-- Rank `6` of `L2_3 = matL2Fin 2 3 b` for nowhere-vanishing `b`. -/
theorem rank_matL2Fin_two_three {b : Fin 4 → ℂ} (hb : ∀ i, b i ≠ 0) :
    (matL2Fin 2 3 b).rank = 6 := by
  refine rank_eq_six_of_det_ne_zero ?_; rw [det_matL2Fin_two_three]; exact mul_ne_zero (hb 0) (hb 3)

/-- Exact rank `6` of every leading `M × M` (`M ≥ 6`) generalized `(2, 1)`-Hankel submatrix of
`momentSeqL1Fin 2 4 a`. -/
theorem rank_hankelSubmatrix_momentSeqL1Fin_two_four {a : Fin 5 → ℂ} (ha : ∀ i, a i ≠ 0)
    {M : ℕ} (hM : 6 ≤ M) :
    ((BandOperator.hankelMatrix 2 1 (momentSeqL1Fin 2 4 a)).submatrix
      (fun i : Fin M ↦ i.1) (fun j : Fin M ↦ j.1)).rank = 6 :=
  rank_leadingSubmatrix_hankelMatrix_momentSeqL1Fin (by decide) (by decide) ha hM

/-- Exact rank `6` of every leading `M × M` (`M ≥ 6`) generalized `(1, 2)`-Hankel submatrix of
`momentSeqL2Fin 2 3 b`. -/
theorem rank_hankelSubmatrix_momentSeqL2Fin_two_three {b : Fin 4 → ℂ} (hb : ∀ i, b i ≠ 0)
    {M : ℕ} (hM : 6 ≤ M) :
    ((BandOperator.hankelMatrix 1 2 (momentSeqL2Fin 2 3 b)).submatrix
      (fun i : Fin M ↦ i.1) (fun j : Fin M ↦ j.1)).rank = 6 :=
  rank_leadingSubmatrix_hankelMatrix_momentSeqL2Fin (by decide) hb hM

end SpectralAndFRC

/-! ### Explicit Moment Recurrences and Line-1259 Erratum Counterexample -/

section MomentRecurrences

/-- Column moment recurrence for `L1_4` (`k ≥ 6`, `m < 2`). -/
theorem momentL1Fin_two_four_col_recurrence {a : Fin 5 → ℂ} (ha : ∀ i, a i ≠ 0)
    {k m : ℕ} (hk : 6 ≤ k) (hm : m < 2) :
    momentL1Fin 2 4 a k m =
      (a 0 * a 1 + a 1 * a 2 + a 2 * a 3 + a 3 * a 4) * momentL1Fin 2 4 a (k - 3) m -
        (a 0 * a 1 * a 3 * a 4) * momentL1Fin 2 4 a (k - 6) m := by
  rw [momentL1Fin_eq_sum_frcC (by decide) (by decide) ha hk hm, Fin.sum_univ_six,
    frcC_two_four_zero ha, frcC_two_four_one ha, frcC_two_four_two ha,
    frcC_two_four_three ha, frcC_two_four_four ha, frcC_two_four_five ha]
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  have h3 : k - 2 - 1 = k - 3 := by omega
  have h6 : k - (5 : Fin 6).1 - 1 = k - 6 := by change k - 5 - 1 = k - 6; omega
  rw [h3, h6]; ring

/-- Explicit row-`6` (`l = 1`) finite-rank coefficients `frcD 2 4 a` of `L1_4`. -/
theorem frcD_two_four_eq {a : Fin 5 → ℂ} (ha : ∀ i, a i ≠ 0) :
    frcD 2 4 a = ![0, 0, a 1 + a 3, 0, 0, -(a 0 * a 3)] := by
  ext v; simp only [frcD_apply]; revert v; rw [← funext_iff]; symm
  refine eq_frcDAt_of_recurrence (p := 2) (N := 4) (by decide) (by decide) ha fun j ↦ ?_
  simp only [BandOperator.hankelEntry_def, Nat.div_one, Nat.mod_one, momentSeqL1Fin_apply,
    ← momentL1Fin_def]
  rw [Fin.sum_univ_six]; dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  fin_cases j <;> simp [momentL1Fin_of_lt, matL1Fin_two_four_pow_col0] <;> ring

/-- Row-`6` (`l = 1`) moment recurrence for `L1_4`:
`S_{3+k}^1 = (a_1 + a_3) S_{1+k}^2 - (a_0 a_3) S_k^1` for all `k : ℕ`. -/
theorem momentL1Fin_two_four_row1_recurrence {a : Fin 5 → ℂ} (ha : ∀ i, a i ≠ 0) (k : ℕ) :
    momentL1Fin 2 4 a (3 + k) 0 =
      (a 1 + a 3) * momentL1Fin 2 4 a (1 + k) 1 - (a 0 * a 3) * momentL1Fin 2 4 a k 0 := by
  have h := momentL1Fin_eq_sum_frcD (p := 2) (N := 4) (by decide) (by decide) ha k
  rw [frcD_two_four_eq ha, Fin.sum_univ_six] at h; simpa [sub_eq_add_neg] using h

/-- Equation `\eqref{s31}`: `S_3^1 = (a_1 + a_3) S_1^2 - (a_0 a_3) S_0^1`. -/
theorem momentL1Fin_two_four_three_zero {a : Fin 5 → ℂ} (ha : ∀ i, a i ≠ 0) :
    momentL1Fin 2 4 a 3 0 =
      (a 1 + a 3) * momentL1Fin 2 4 a 1 1 - (a 0 * a 3) * momentL1Fin 2 4 a 0 0 := by
  simpa using momentL1Fin_two_four_row1_recurrence ha 0

/-- Erratum counterexample for `\eqref{ds}` at `l = 2`: the printed formula
`S_{3+k}^2 = (a_1 + a_3) S_{2+k}^1 - (a_0 a_3) S_k^2` fails at `k = 1` on `![1, 1, 2, 1, 1]`. -/
theorem momentL1Fin_two_four_row2_counterexample :
    let a : Fin 5 → ℂ := ![1, 1, 2, 1, 1]
    (∀ i, a i ≠ 0) ∧ momentL1Fin 2 4 a (3 + 1) 1 ≠
      (a 1 + a 3) * momentL1Fin 2 4 a (2 + 1) 0 - (a 0 * a 3) * momentL1Fin 2 4 a 1 1 := by
  intro a; refine ⟨fun i ↦ by fin_cases i <;> norm_num [a], ?_⟩
  simp [momentL1Fin_of_lt, matL1Fin_two_four_pow_col0, a]

/-- Column moment recurrence for `L2_3` (`k ≥ 6`, `n < 2`). -/
theorem momentL2Fin_two_three_col_recurrence {b : Fin 4 → ℂ} (hb : ∀ i, b i ≠ 0)
    {k n : ℕ} (hk : 6 ≤ k) (hn : n < 2) :
    momentL2Fin 2 3 b k n =
      (b 0 + b 1 + b 2 + b 3) * momentL2Fin 2 3 b (k - 3) n -
        (b 0 * b 3) * momentL2Fin 2 3 b (k - 6) n := by
  rw [momentL2Fin_eq_sum_frcCTilde (by decide) hb hk hn, Fin.sum_univ_six,
    frcCTilde_two_three_zero hb, frcCTilde_two_three_one hb, frcCTilde_two_three_two hb,
    frcCTilde_two_three_three hb, frcCTilde_two_three_four hb, frcCTilde_two_three_five hb]
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  have h3 : k - 2 - 1 = k - 3 := by omega
  have h6 : k - (5 : Fin 6).1 - 1 = k - 6 := by change k - 5 - 1 = k - 6; omega
  rw [h3, h6]; ring

/-- Explicit column-`6` (`l = 1`) finite-rank coefficients `frcDTilde 2 3 b` of `L2_3`. -/
theorem frcDTilde_two_three_eq {b : Fin 4 → ℂ} (hb : ∀ i, b i ≠ 0) :
    frcDTilde 2 3 b = ![0, 0, b 0 + b 0 * b 2 / b 1, 0, 0, -(b 0 * b 2 / b 1)] := by
  ext v; simp only [frcDTilde_apply]; revert v; rw [← funext_iff]; symm
  refine eq_frcDTildeAt_of_recurrence (p := 2) (N := 3) (by decide) hb fun i ↦ ?_
  have hb1 : b 1 ≠ 0 := hb 1
  simp only [BandOperator.hankelEntry_def, Nat.div_one, Nat.mod_one, momentSeqL2Fin_apply,
    ← momentL2Fin_def]
  rw [Fin.sum_univ_six]; dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  fin_cases i
  · simp [momentL2Fin_of_lt, matL2Fin_two_three_pow_row0]
  · simp [momentL2Fin_of_lt, matL2Fin_two_three_pow_row0]
  · simp [momentL2Fin_of_lt, matL2Fin_two_three_pow_row0]
  · suffices b 0 * (b 0 + b 1 + b 2) =
        (b 0 + b 0 * b 2 / b 1) * (b 0 + b 1) + -(b 0 * b 2 / b 1 * b 0) by
      simpa [momentL2Fin_of_lt, matL2Fin_two_three_pow_row0] using this
    field_simp [hb1]; ring
  · simp [momentL2Fin_of_lt, matL2Fin_two_three_pow_row0]
  · simp [momentL2Fin_of_lt, matL2Fin_two_three_pow_row0]

/-- Column-`6` (`l = 1`) moment recurrence for `L2_3`:
`\tilde S_{3+k}^1 = (b_0 + b_0 b_2 / b_1) \tilde S_{1+k}^2 - (b_0 b_2 / b_1) \tilde S_k^1`. -/
theorem momentL2Fin_two_three_row1_recurrence {b : Fin 4 → ℂ} (hb : ∀ i, b i ≠ 0) (k : ℕ) :
    momentL2Fin 2 3 b (3 + k) 0 =
      (b 0 + b 0 * b 2 / b 1) * momentL2Fin 2 3 b (1 + k) 1 -
        (b 0 * b 2 / b 1) * momentL2Fin 2 3 b k 0 := by
  have h := momentL2Fin_eq_sum_frcDTilde (p := 2) (N := 3) (by decide) hb k
  rw [frcDTilde_two_three_eq hb, Fin.sum_univ_six] at h; simpa [sub_eq_add_neg, add_comm] using h

/-- Equation `\tilde S_3^1 = \tilde D_2 \tilde S_1^2 + \tilde D_5 \tilde S_0^1` (`k = 0`). -/
theorem momentL2Fin_two_three_three_zero {b : Fin 4 → ℂ} (hb : ∀ i, b i ≠ 0) :
    momentL2Fin 2 3 b 3 0 =
      (b 0 + b 0 * b 2 / b 1) * momentL2Fin 2 3 b 1 1 -
        (b 0 * b 2 / b 1) * momentL2Fin 2 3 b 0 0 := by
  simpa using momentL2Fin_two_three_row1_recurrence hb 0

end MomentRecurrences

/-! ### Four First Integrals `{I_1, I_2, J_1, J_2}` and Non-Conservation of `\tilde D_2` -/

section FirstIntegralsAndDTilde2

private lemma eq_of_hasDerivWithinAt_zero_convex {f : ℝ → ℂ} {s : Set ℝ} (hs : Convex ℝ s)
    (hf : ∀ t ∈ s, HasDerivWithinAt f 0 s t) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    f t₁ = f t₂ := by
  have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun _ ↦ (0 : ℂ)) (C := 0)
    hf (fun _ _ ↦ by simp) hs ht₂ ht₁
  rw [zero_mul] at hle; exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

private lemma hasDerivWithinAt_intervalIntegral_Icc {a b t : ℝ} (ht : t ∈ Set.Icc a b)
    {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc a b))
    (hint : IntervalIntegrable f MeasureTheory.volume 0 t) :
    HasDerivWithinAt (fun τ ↦ ∫ u in (0 : ℝ)..τ, f u) (f t) (Set.Icc a b) t := by
  have : Fact (t ∈ Set.Icc a b) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right hint
    (hf.stronglyMeasurableAtFilter_nhdsWithin (μ := MeasureTheory.volume) measurableSet_Icc t)
    (hf t ht)

/-- First integral `I_1(a) = a_0 a_1 + a_1 a_2 + a_2 a_3 + a_3 a_4` of `\eqref{prob4}`. -/
@[expose] def prob4I1 (a : Fin 5 → ℂ) : ℂ := a 0 * a 1 + a 1 * a 2 + a 2 * a 3 + a 3 * a 4
theorem prob4I1_def (a : Fin 5 → ℂ) :
    prob4I1 a = a 0 * a 1 + a 1 * a 2 + a 2 * a 3 + a 3 * a 4 := rfl
@[simp, grind =] theorem prob4I1_apply (a : Fin 5 → ℂ) :
    prob4I1 a = a 0 * a 1 + a 1 * a 2 + a 2 * a 3 + a 3 * a 4 := rfl

/-- First integral `I_2(a) = -a_0 a_1 a_3 a_4` of `\eqref{prob4}`. -/
@[expose] def prob4I2 (a : Fin 5 → ℂ) : ℂ := -(a 0 * a 1 * a 3 * a 4)
theorem prob4I2_def (a : Fin 5 → ℂ) : prob4I2 a = -(a 0 * a 1 * a 3 * a 4) := rfl
@[simp, grind =] theorem prob4I2_apply (a : Fin 5 → ℂ) : prob4I2 a = -(a 0 * a 1 * a 3 * a 4) := rfl

/-- Non-standard first integral `J_1(a) = a_1 + a_3` of `\eqref{prob4}`. -/
@[expose] def prob4J1 (a : Fin 5 → ℂ) : ℂ := a 1 + a 3
theorem prob4J1_def (a : Fin 5 → ℂ) : prob4J1 a = a 1 + a 3 := rfl
@[simp, grind =] theorem prob4J1_apply (a : Fin 5 → ℂ) : prob4J1 a = a 1 + a 3 := rfl

/-- Non-standard first integral `J_2(a) = -a_0 a_3` of `\eqref{prob4}`. -/
@[expose] def prob4J2 (a : Fin 5 → ℂ) : ℂ := -(a 0 * a 3)
theorem prob4J2_def (a : Fin 5 → ℂ) : prob4J2 a = -(a 0 * a 3) := rfl
@[simp, grind =] theorem prob4J2_apply (a : Fin 5 → ℂ) : prob4J2 a = -(a 0 * a 3) := rfl

/-- Time derivative of `prob4I1` vanishes along any solution of `\eqref{prob4}`. -/
theorem hasDerivWithinAt_prob4I1_zero {a : ℝ → Fin 5 → ℂ} {s : Set ℝ}
    (ha : IsProbFinSol 2 4 a s) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun τ ↦ prob4I1 (a τ)) 0 s t := by
  have hd0 := ha.hasDerivWithinAt ht 0; have hd1 := ha.hasDerivWithinAt ht 1
  have hd2 := ha.hasDerivWithinAt ht 2; have hd3 := ha.hasDerivWithinAt ht 3
  have hd4 := ha.hasDerivWithinAt ht 4
  simp only [probFinRhs_two_four_zero, probFinRhs_two_four_one, probFinRhs_two_four_two,
    probFinRhs_two_four_three, probFinRhs_two_four_four] at hd0 hd1 hd2 hd3 hd4
  exact ((((hd0.mul hd1).add (hd1.mul hd2)).add (hd2.mul hd3)).add (hd3.mul hd4)).congr_deriv
    (by ring) |>.congr (fun _ _ ↦ rfl) rfl

/-- Conservation of `prob4I1` along any solution of `\eqref{prob4}` on a convex time set. -/
theorem prob4I1_const {a : ℝ → Fin 5 → ℂ} {s : Set ℝ} (hs : Convex ℝ s)
    (ha : IsProbFinSol 2 4 a s) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    prob4I1 (a t₁) = prob4I1 (a t₂) :=
  eq_of_hasDerivWithinAt_zero_convex hs (fun _ ht ↦ hasDerivWithinAt_prob4I1_zero ha ht) ht₁ ht₂

/-- Time derivative of `prob4I2` vanishes along any solution of `\eqref{prob4}`. -/
theorem hasDerivWithinAt_prob4I2_zero {a : ℝ → Fin 5 → ℂ} {s : Set ℝ}
    (ha : IsProbFinSol 2 4 a s) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun τ ↦ prob4I2 (a τ)) 0 s t := by
  have hd0 := ha.hasDerivWithinAt ht 0; have hd1 := ha.hasDerivWithinAt ht 1
  have hd3 := ha.hasDerivWithinAt ht 3; have hd4 := ha.hasDerivWithinAt ht 4
  simp only [probFinRhs_two_four_zero, probFinRhs_two_four_one, probFinRhs_two_four_three,
    probFinRhs_two_four_four] at hd0 hd1 hd3 hd4
  refine (((hd0.mul hd1).mul hd3).mul hd4).neg.congr_deriv ?_ |>.congr (fun _ _ ↦ rfl) rfl
  simp only [Pi.mul_apply]; ring

/-- Conservation of `prob4I2` along any solution of `\eqref{prob4}` on a convex time set. -/
theorem prob4I2_const {a : ℝ → Fin 5 → ℂ} {s : Set ℝ} (hs : Convex ℝ s)
    (ha : IsProbFinSol 2 4 a s) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    prob4I2 (a t₁) = prob4I2 (a t₂) :=
  eq_of_hasDerivWithinAt_zero_convex hs (fun _ ht ↦ hasDerivWithinAt_prob4I2_zero ha ht) ht₁ ht₂

/-- Time derivative of `prob4J1` vanishes along any solution of `\eqref{prob4}`. -/
theorem hasDerivWithinAt_prob4J1_zero {a : ℝ → Fin 5 → ℂ} {s : Set ℝ}
    (ha : IsProbFinSol 2 4 a s) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun τ ↦ prob4J1 (a τ)) 0 s t := by
  have hd1 := ha.hasDerivWithinAt ht 1; have hd3 := ha.hasDerivWithinAt ht 3
  simp only [probFinRhs_two_four_one, probFinRhs_two_four_three] at hd1 hd3
  exact (hd1.add hd3).congr_deriv (by ring) |>.congr (fun _ _ ↦ rfl) rfl

/-- Conservation of `prob4J1` along any solution of `\eqref{prob4}` on a convex time set. -/
theorem prob4J1_const {a : ℝ → Fin 5 → ℂ} {s : Set ℝ} (hs : Convex ℝ s)
    (ha : IsProbFinSol 2 4 a s) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    prob4J1 (a t₁) = prob4J1 (a t₂) :=
  eq_of_hasDerivWithinAt_zero_convex hs (fun _ ht ↦ hasDerivWithinAt_prob4J1_zero ha ht) ht₁ ht₂

/-- Time derivative of `prob4J2` vanishes along any solution of `\eqref{prob4}`. -/
theorem hasDerivWithinAt_prob4J2_zero {a : ℝ → Fin 5 → ℂ} {s : Set ℝ}
    (ha : IsProbFinSol 2 4 a s) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun τ ↦ prob4J2 (a τ)) 0 s t := by
  have hd0 := ha.hasDerivWithinAt ht 0; have hd3 := ha.hasDerivWithinAt ht 3
  simp only [probFinRhs_two_four_zero, probFinRhs_two_four_three] at hd0 hd3
  exact (hd0.mul hd3).neg.congr_deriv (by ring) |>.congr (fun _ _ ↦ rfl) rfl

/-- Conservation of `prob4J2` along any solution of `\eqref{prob4}` on a convex time set. -/
theorem prob4J2_const {a : ℝ → Fin 5 → ℂ} {s : Set ℝ} (hs : Convex ℝ s)
    (ha : IsProbFinSol 2 4 a s) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    prob4J2 (a t₁) = prob4J2 (a t₂) :=
  eq_of_hasDerivWithinAt_zero_convex hs (fun _ ht ↦ hasDerivWithinAt_prob4J2_zero ha ht) ht₁ ht₂

/-- Standard first integral `I_1(b) = b_0 + b_1 + b_2 + b_3` of `\eqref{sumb3}`. -/
@[expose] def sumb3I1 (b : Fin 4 → ℂ) : ℂ := b 0 + b 1 + b 2 + b 3
theorem sumb3I1_def (b : Fin 4 → ℂ) : sumb3I1 b = b 0 + b 1 + b 2 + b 3 := rfl
@[simp, grind =] theorem sumb3I1_apply (b : Fin 4 → ℂ) : sumb3I1 b = b 0 + b 1 + b 2 + b 3 := rfl

/-- Standard first integral `I_2(b) = -b_0 b_3` of `\eqref{sumb3}`. -/
@[expose] def sumb3I2 (b : Fin 4 → ℂ) : ℂ := -(b 0 * b 3)
theorem sumb3I2_def (b : Fin 4 → ℂ) : sumb3I2 b = -(b 0 * b 3) := rfl
@[simp, grind =] theorem sumb3I2_apply (b : Fin 4 → ℂ) : sumb3I2 b = -(b 0 * b 3) := rfl

/-- Non-standard first integral `J_2(b) = -(b_0 b_2 / b_1)` of `\eqref{sumb3}`. -/
@[expose] def sumb3J2 (b : Fin 4 → ℂ) : ℂ := -(b 0 * b 2 / b 1)
theorem sumb3J2_def (b : Fin 4 → ℂ) : sumb3J2 b = -(b 0 * b 2 / b 1) := rfl
@[simp, grind =] theorem sumb3J2_apply (b : Fin 4 → ℂ) : sumb3J2 b = -(b 0 * b 2 / b 1) := rfl

/-- Non-standard first integral `J_1` of `\eqref{sumb3}` parameterized by `a_0(0) ≠ 0`:
`J_1(t) = b_0(t) (b_1(t) + b_2(t)) / (b_1(t) a_0(0) \exp(\int_0^t b_1(\tau)\,d\tau))`. -/
@[expose] def sumb3J1 (b : ℝ → Fin 4 → ℂ) (a₀ : ℂ) (t : ℝ) : ℂ :=
  b t 0 * (b t 1 + b t 2) / (b t 1 * a₀ * Complex.exp (∫ τ in (0 : ℝ)..t, b τ 1))
theorem sumb3J1_def (b : ℝ → Fin 4 → ℂ) (a₀ : ℂ) (t : ℝ) :
    sumb3J1 b a₀ t =
      b t 0 * (b t 1 + b t 2) / (b t 1 * a₀ * Complex.exp (∫ τ in (0 : ℝ)..t, b τ 1)) := rfl
@[simp, grind =] theorem sumb3J1_apply (b : ℝ → Fin 4 → ℂ) (a₀ : ℂ) (t : ℝ) :
    sumb3J1 b a₀ t =
      b t 0 * (b t 1 + b t 2) / (b t 1 * a₀ * Complex.exp (∫ τ in (0 : ℝ)..t, b τ 1)) := rfl

/-- Miura pullback of `sumb3I1` equals `prob4I1`. -/
theorem sumb3I1_miuraForwardFin (a : Fin 5 → ℂ) : sumb3I1 (miuraForwardFin 2 3 a) = prob4I1 a := by
  simp [sumb3I1_apply, prob4I1_apply, miuraForwardFin_apply, Fin.prod_univ_two]

/-- Miura pullback of `sumb3I2` equals `prob4I2`. -/
theorem sumb3I2_miuraForwardFin (a : Fin 5 → ℂ) : sumb3I2 (miuraForwardFin 2 3 a) = prob4I2 a := by
  simp [sumb3I2_apply, prob4I2_apply, miuraForwardFin_apply, Fin.prod_univ_two]; ring

/-- Miura pullback of `sumb3J2` equals `prob4J2` when `a_1 ≠ 0` and `a_2 ≠ 0`. -/
theorem sumb3J2_miuraForwardFin {a : Fin 5 → ℂ} (ha1 : a 1 ≠ 0) (ha2 : a 2 ≠ 0) :
    sumb3J2 (miuraForwardFin 2 3 a) = prob4J2 a := by
  simp [sumb3J2_apply, prob4J2_apply, miuraForwardFin_apply, Fin.prod_univ_two]
  field_simp [ha1, ha2]

/-- Miura pullback of `sumb3J1` along any solution `a` of `\eqref{prob4}` with `a₀ = a 0 0`
equals `prob4J1 (a t)`. -/
theorem sumb3J1_miuraForwardFin {a : ℝ → Fin 5 → ℂ} {s : Set ℝ} (hs : Convex ℝ s)
    (h0 : (0 : ℝ) ∈ s) (ha : IsProbFinSol 2 4 a s) {t : ℝ} (ht : t ∈ s) :
    sumb3J1 (fun τ ↦ miuraForwardFin 2 3 (a τ)) (a 0 0) t = prob4J1 (a t) := by
  let b : ℝ → Fin 4 → ℂ := fun τ ↦ miuraForwardFin 2 3 (a τ)
  have hb1 : ∀ τ, b τ 1 = a τ 1 * a τ 2 := fun τ ↦ by
    simp [b, miuraForwardFin_apply, Fin.prod_univ_two]
  have hcont : ContinuousOn (fun τ ↦ b τ 1) s := fun τ hτ ↦
    ((ha.hasDerivWithinAt hτ 1).continuousWithinAt.mul
      (ha.hasDerivWithinAt hτ 2).continuousWithinAt).congr
      (fun u _ ↦ by simp only [Pi.mul_apply]; exact hb1 u)
      (by simp only [Pi.mul_apply]; exact hb1 τ)
  let g : ℝ → ℂ := fun τ ↦ a τ 0 * Complex.exp (-(∫ u in (0 : ℝ)..τ, b u 1))
  have hg_const : g t = g 0 := by
    have hsub : Set.Icc (min 0 t) (max 0 t) ⊆ s := by
      simpa [Set.uIcc] using hs.ordConnected.uIcc_subset h0 ht
    refine eq_of_hasDerivWithinAt_zero_convex (convex_Icc _ _) (fun τ hτ ↦ ?_)
      (Set.mem_Icc.mpr ⟨min_le_right _ _, le_max_right _ _⟩)
      (Set.mem_Icc.mpr ⟨min_le_left _ _, le_max_left _ _⟩)
    have hd0 := (ha.hasDerivWithinAt (hsub hτ) 0).mono hsub
    rw [probFinRhs_two_four_zero] at hd0
    have hint : IntervalIntegrable (fun u ↦ b u 1) MeasureTheory.volume 0 τ :=
      (hcont.mono (hs.ordConnected.uIcc_subset h0 (hsub hτ))).intervalIntegrable
    have hI := (hasDerivWithinAt_intervalIntegral_Icc hτ (hcont.mono hsub) hint).neg.cexp
    refine (hd0.mul hI).congr_deriv (by rw [hb1 τ]; ring) |>.congr (fun _ _ ↦ rfl) rfl
  have ha0 : a t 0 = a 0 0 * Complex.exp (∫ u in (0 : ℝ)..t, b u 1) := by
    have h0' : g 0 = a 0 0 := by simp [g]
    rw [h0'] at hg_const
    calc a t 0 = g t * Complex.exp (∫ u in (0 : ℝ)..t, b u 1) := by
          simp only [g, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = a 0 0 * Complex.exp (∫ u in (0 : ℝ)..t, b u 1) := by rw [hg_const]
  have hb0 : miuraForwardFin 2 3 (a t) 0 = a t 0 * a t 1 := by
    simp [miuraForwardFin_apply, Fin.prod_univ_two]
  have hb2 : miuraForwardFin 2 3 (a t) 2 = a t 2 * a t 3 := by
    simp [miuraForwardFin_apply, Fin.prod_univ_two]
  simp only [sumb3J1_apply, prob4J1_apply, hb0, hb2]
  have hb1t : miuraForwardFin 2 3 (a t) 1 = b t 1 := rfl
  rw [hb1t, mul_assoc (b t 1), ← ha0, hb1 t]
  field_simp [ha.ne_zero ht 0, ha.ne_zero ht 1, ha.ne_zero ht 2]

/-- Time derivative of `sumb3I1` vanishes along any solution of `\eqref{sumb3}`. -/
theorem hasDerivWithinAt_sumb3I1_zero {b : ℝ → Fin 4 → ℂ} {s : Set ℝ}
    (hb : IsSumbFinSol 2 3 b s) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun τ ↦ sumb3I1 (b τ)) 0 s t := by
  have hd0 := hb.hasDerivWithinAt ht 0; have hd1 := hb.hasDerivWithinAt ht 1
  have hd2 := hb.hasDerivWithinAt ht 2; have hd3 := hb.hasDerivWithinAt ht 3
  simp only [sumbFinRhs_two_three_zero, sumbFinRhs_two_three_one, sumbFinRhs_two_three_two,
    sumbFinRhs_two_three_three] at hd0 hd1 hd2 hd3
  exact (((hd0.add hd1).add hd2).add hd3).congr_deriv (by ring) |>.congr (fun _ _ ↦ rfl) rfl

/-- Conservation of `sumb3I1` along any solution of `\eqref{sumb3}` on a convex time set. -/
theorem sumb3I1_const {b : ℝ → Fin 4 → ℂ} {s : Set ℝ} (hs : Convex ℝ s)
    (hb : IsSumbFinSol 2 3 b s) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    sumb3I1 (b t₁) = sumb3I1 (b t₂) :=
  eq_of_hasDerivWithinAt_zero_convex hs (fun _ ht ↦ hasDerivWithinAt_sumb3I1_zero hb ht) ht₁ ht₂

/-- Time derivative of `sumb3I2` vanishes along any solution of `\eqref{sumb3}`. -/
theorem hasDerivWithinAt_sumb3I2_zero {b : ℝ → Fin 4 → ℂ} {s : Set ℝ}
    (hb : IsSumbFinSol 2 3 b s) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun τ ↦ sumb3I2 (b τ)) 0 s t := by
  have hd0 := hb.hasDerivWithinAt ht 0; have hd3 := hb.hasDerivWithinAt ht 3
  simp only [sumbFinRhs_two_three_zero, sumbFinRhs_two_three_three] at hd0 hd3
  exact (hd0.mul hd3).neg.congr_deriv (by ring) |>.congr (fun _ _ ↦ rfl) rfl

/-- Conservation of `sumb3I2` along any solution of `\eqref{sumb3}` on a convex time set. -/
theorem sumb3I2_const {b : ℝ → Fin 4 → ℂ} {s : Set ℝ} (hs : Convex ℝ s)
    (hb : IsSumbFinSol 2 3 b s) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    sumb3I2 (b t₁) = sumb3I2 (b t₂) :=
  eq_of_hasDerivWithinAt_zero_convex hs (fun _ ht ↦ hasDerivWithinAt_sumb3I2_zero hb ht) ht₁ ht₂

/-- Time derivative of `sumb3J2` vanishes along any solution of `\eqref{sumb3}`. -/
theorem hasDerivWithinAt_sumb3J2_zero {b : ℝ → Fin 4 → ℂ} {s : Set ℝ}
    (hb : IsSumbFinSol 2 3 b s) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun τ ↦ sumb3J2 (b τ)) 0 s t := by
  have hd0 := hb.hasDerivWithinAt ht 0; have hd1 := hb.hasDerivWithinAt ht 1
  have hd2 := hb.hasDerivWithinAt ht 2
  simp only [sumbFinRhs_two_three_zero, sumbFinRhs_two_three_one,
    sumbFinRhs_two_three_two] at hd0 hd1 hd2
  have hb1 : b t 1 ≠ 0 := hb.ne_zero ht 1
  refine (((hd0.mul hd2).div hd1 hb1).neg.congr_deriv ?_).congr (fun _ _ ↦ rfl) rfl
  simp only [Pi.mul_apply]; field_simp [hb1]; ring

/-- Conservation of `sumb3J2` along any solution of `\eqref{sumb3}` on a convex time set. -/
theorem sumb3J2_const {b : ℝ → Fin 4 → ℂ} {s : Set ℝ} (hs : Convex ℝ s)
    (hb : IsSumbFinSol 2 3 b s) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    sumb3J2 (b t₁) = sumb3J2 (b t₂) :=
  eq_of_hasDerivWithinAt_zero_convex hs (fun _ ht ↦ hasDerivWithinAt_sumb3J2_zero hb ht) ht₁ ht₂

/-- Time derivative of `sumb3J1` vanishes along any solution of `\eqref{sumb3}` on a convex time
set containing `0` (`a₀ ≠ 0`). -/
theorem hasDerivWithinAt_sumb3J1_zero {b : ℝ → Fin 4 → ℂ} {a₀ : ℂ} {s : Set ℝ}
    (hs : Convex ℝ s) (h0 : (0 : ℝ) ∈ s) (hb : IsSumbFinSol 2 3 b s) (ha₀ : a₀ ≠ 0)
    {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun τ ↦ sumb3J1 b a₀ τ) 0 s t := by
  let aVec : Fin (2 - 1) → ℂ := fun _ ↦ a₀
  let a : ℝ → Fin 5 → ℂ := fun τ i ↦ miuraInverseFin 2 3 b aVec τ (i.cast (by omega))
  have ha : IsProbFinSol 2 4 a s :=
    isProbFinSol_miuraInverseFin (by decide) (by decide) hs h0 hb fun _ ↦ ha₀
  have ha0_init : a 0 0 = a₀ := by
    simpa [a, aVec] using miuraInverseFin_of_lt (p := 2) (n₀ := 3) (by decide) b aVec 0
      (i := ⟨0, by decide⟩) (by decide)
  have hcongr : ∀ τ ∈ s, sumb3J1 b a₀ τ = prob4J1 (a τ) := fun τ hτ ↦ by
    have hfwd : ∀ u ∈ Set.uIcc (0 : ℝ) τ, miuraForwardFin 2 3 (a u) = b u := fun u hu ↦
      miuraForwardFin_miuraInverseFin (p := 2) (n₀ := 3) (by decide) (by decide)
        (fun _ ↦ ha₀) (hb.ne_zero (hs.ordConnected.uIcc_subset h0 hτ hu))
    have hint : ∫ u in (0 : ℝ)..τ, miuraForwardFin 2 3 (a u) 1 = ∫ u in (0 : ℝ)..τ, b u 1 :=
      intervalIntegral.integral_congr fun u hu ↦ by rw [hfwd u hu]
    have hpull := sumb3J1_miuraForwardFin hs h0 ha hτ
    simpa only [sumb3J1_apply, hfwd τ Set.right_mem_uIcc, hint, ha0_init] using hpull
  exact (hasDerivWithinAt_prob4J1_zero ha ht).congr hcongr (hcongr t ht)

/-- Conservation of `sumb3J1` along any solution of `\eqref{sumb3}` on a convex time set
containing `0` (`a₀ ≠ 0`). -/
theorem sumb3J1_const {b : ℝ → Fin 4 → ℂ} {a₀ : ℂ} {s : Set ℝ} (hs : Convex ℝ s)
    (h0 : (0 : ℝ) ∈ s) (hb : IsSumbFinSol 2 3 b s) (ha₀ : a₀ ≠ 0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    sumb3J1 b a₀ t₁ = sumb3J1 b a₀ t₂ :=
  eq_of_hasDerivWithinAt_zero_convex hs
    (fun _ ht ↦ hasDerivWithinAt_sumb3J1_zero hs h0 hb ha₀ ht) ht₁ ht₂

/-- Coefficient `\tilde D_2(b) = b_0 + b_0 b_2 / b_1` from `\tilde S_3^1 = \tilde D_2 \tilde S_1^2 +
\tilde D_5 \tilde S_0^1`. -/
@[expose] def sumb3DTilde2 (b : Fin 4 → ℂ) : ℂ := b 0 + b 0 * b 2 / b 1
theorem sumb3DTilde2_def (b : Fin 4 → ℂ) : sumb3DTilde2 b = b 0 + b 0 * b 2 / b 1 := rfl
@[simp, grind =] theorem sumb3DTilde2_apply (b : Fin 4 → ℂ) :
    sumb3DTilde2 b = b 0 + b 0 * b 2 / b 1 := rfl

/-- Time derivative of `\tilde D_2(b)` along any solution of `\eqref{sumb3}` equals
`\dot b_0 = b_0 (b_1 + b_2)`. -/
theorem hasDerivWithinAt_sumb3DTilde2 {b : ℝ → Fin 4 → ℂ} {s : Set ℝ}
    (hb : IsSumbFinSol 2 3 b s) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun τ ↦ sumb3DTilde2 (b τ)) (b t 0 * (b t 1 + b t 2)) s t := by
  have hd0 := hb.hasDerivWithinAt ht 0
  rw [sumbFinRhs_two_three_zero] at hd0
  exact ((hd0.sub (hasDerivWithinAt_sumb3J2_zero hb ht)).congr
    (fun τ _ ↦ by simp only [sumb3DTilde2_apply, sumb3J2_apply, Pi.sub_apply]; ring)
    (by simp only [sumb3DTilde2_apply, sumb3J2_apply, Pi.sub_apply]; ring)).congr_deriv (by ring)

/-- Non-conservation witness for `\tilde D_2`: around `b(0) = ![1, 1, 1, 1]`, there exists a
genuine solution `b` of `\eqref{sumb3}` on `(-ε, ε)` along which `\tilde D_2(b(t))` is not
constant. -/
theorem sumb3DTilde2_not_const_witness :
    ∃ (b : ℝ → Fin 4 → ℂ) (ε : ℝ),
      0 < ε ∧ b 0 = ![1, 1, 1, 1] ∧ IsSumbFinSol 2 3 b (Set.Ioo (-ε) ε) ∧
        ∃ t ∈ Set.Ioo (-ε) ε, sumb3DTilde2 (b t) ≠ sumb3DTilde2 (b 0) := by
  let proj : Fin 4 → ((Fin 4 → ℂ) →L[ℝ] ℂ) :=
    fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℂ) i
  have hcd : ContDiff ℝ 1 (sumbFinRhs 2 3) := by
    refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i
    · change ContDiff ℝ 1 fun x : Fin 4 → ℂ ↦ sumbFinRhs 2 3 x 0
      simp_rw [sumbFinRhs_two_three_zero]; fun_prop
    · change ContDiff ℝ 1 fun x : Fin 4 → ℂ ↦ sumbFinRhs 2 3 x 1
      simp_rw [sumbFinRhs_two_three_one]; fun_prop
    · change ContDiff ℝ 1 fun x : Fin 4 → ℂ ↦ sumbFinRhs 2 3 x 2
      simp_rw [sumbFinRhs_two_three_two]; fun_prop
    · change ContDiff ℝ 1 fun x : Fin 4 → ℂ ↦ sumbFinRhs 2 3 x 3
      simp_rw [sumbFinRhs_two_three_three]; fun_prop
  obtain ⟨b, hb0, ε₁, hε₁, hb_ode⟩ :=
    hcd.contDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀
      (x₀ := (![1, 1, 1, 1] : Fin 4 → ℂ)) 0
  have hb_cont := (hb_ode 0 (Set.mem_Ioo.mpr ⟨by linarith, by linarith⟩)).continuousAt
  have hne0 : ∀ i : Fin 4, ∀ᶠ t in 𝓝 (0 : ℝ), b t i ≠ 0 := fun i ↦
    ((continuous_apply i).continuousAt.comp hb_cont).eventually_ne
      (by dsimp only [Function.comp_apply]; rw [hb0]; fin_cases i <;> norm_num)
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.mp (Filter.eventually_all.mpr hne0)
  let ε : ℝ := min ε₁ δ
  have hε : 0 < ε := lt_min hε₁ hδ
  have hsol : IsSumbFinSol 2 3 b (Set.Ioo (-ε) ε) := by
    refine isSumbFinSol_iff.mpr ⟨fun t ht i ↦ hδ_sub (y := t) ?_ i, fun t ht i ↦ ?_⟩
    · rw [Real.dist_eq, sub_zero, abs_lt]; rw [Set.mem_Ioo] at ht
      have : ε ≤ δ := min_le_right _ _; constructor <;> linarith
    · have ht1 : t ∈ Set.Ioo (0 - ε₁) (0 + ε₁) := by
        rw [Set.mem_Ioo] at ht ⊢; have : ε ≤ ε₁ := min_le_left _ _; constructor <;> linarith
      exact ((proj i).hasFDerivAt.comp_hasDerivAt t (hb_ode t ht1)).hasDerivWithinAt
  refine ⟨b, ε, hε, hb0, hsol, ?_⟩
  by_contra hconst; push Not at hconst
  have h0mem : (0 : ℝ) ∈ Set.Ioo (-ε) ε := Set.mem_Ioo.mpr ⟨by linarith, hε⟩
  have hd_true : HasDerivWithinAt (fun τ ↦ sumb3DTilde2 (b τ)) 2 (Set.Ioo (-ε) ε) 0 := by
    have hd := hasDerivWithinAt_sumb3DTilde2 hsol h0mem
    have hval : b 0 0 * (b 0 1 + b 0 2) = 2 := by rw [hb0]; norm_num
    rwa [hval] at hd
  have hd_zero : HasDerivWithinAt (fun τ ↦ sumb3DTilde2 (b τ)) 0 (Set.Ioo (-ε) ε) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Set.Ioo (-ε) ε) (sumb3DTilde2 (b 0))).congr
      (fun τ hτ ↦ hconst τ hτ) rfl
  have h2eq0 : (2 : ℂ) = 0 :=
    (hd_true.hasDerivAt (isOpen_Ioo.mem_nhds h0mem)).unique
      (hd_zero.hasDerivAt (isOpen_Ioo.mem_nhds h0mem))
  norm_num at h2eq0

end FirstIntegralsAndDTilde2

end

end

end Papers.arxiv_2307_00288
