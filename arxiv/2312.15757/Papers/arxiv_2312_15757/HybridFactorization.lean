module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhang, Yuanwei Liu, Zhaolin Wang,
   Jian Chen, Tony Q. S. Quek, "Dynamic MIMO Architecture Design for Near-Field Communications",
   arXiv:2312.15757 (v1), https://arxiv.org/abs/2312.15757. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Papers.arxiv_2312_15757.SignalModel

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed-Form Hybrid Beamforming Factorization and Equivalence of `(P1)` and `(P2)`

This module formalizes Section 3.A (`Proposition 1`, Eqs. `(17)`–`(18)`), Appendix A
(Eqs. `(A-1)`–`(A-5)`), and the exact equivalence between the continuous-phase dynamic hybrid
beamforming problem `(P1)` (Eqs. `(16a)`–`(16d)`) and the reduced fully-digital problem `(P2)`
(Eqs. `(19a)`–`(19c)`) from Zhang–Liu–Wang–Chen–Quek, *"Dynamic MIMO Architecture Design for
Near-Field Communications"* (`arXiv:2312.15757v1`), proved under standard Lean axioms.

## Main declarations

- **Column-peak modulus & diagonal rescaling (Appendix A, Eqs. `(A-1)`–`(A-3)`)**:
  `colMaxMod`, `rescalingDiag`, `scaledAnalogMatrix`,
  `scaledAnalogMatrix_mul_rescalingDiag`, `norm_scaledAnalogMatrix_apply_le_two`,
  `exists_double_qr_rescaling`.
- **Closed-form double-phase decomposition (Section 3.A, Proposition 1, Eqs. `(17)`–`(18)`)**:
  `firstPhaseMatrix`, `secondPhaseMatrix`, `firstPhaseMatrix_mem_continuousPhaseSet`,
  `secondPhaseMatrix_mem_continuousPhaseSet`, `eq_firstPhaseMatrix_add_secondPhaseMatrix`,
  `proposition1_hybrid_factorization`, `ofReal_mul_I_eq_exp_arcsin_add_exp`.
- **Equivalence `(P1) ↔ (P2)` (Section 3.A, Eqs. `(16a)`–`(16d)` vs. `(19a)`–`(19c)`)**:
  `DigitalBeamformerFeasible`, `hybridFeasible_to_digital`, `digitalFeasible_to_hybrid`.

## Source correspondence

- `NF_MIIMO.tex` (`arXiv:2312.15757v1`):
  - Section 3.A, Proposition 1, Eqs. `(17)`–`(18)` (`L232`–`244`):
    `firstPhaseMatrix`, `secondPhaseMatrix`, `proposition1_hybrid_factorization`.
  - Section 3.A, problem `(P2)`, Eqs. `(19a)`–`(19c)` (`L249`–`256`):
    `DigitalBeamformerFeasible`, `hybridFeasible_to_digital`, `digitalFeasible_to_hybrid`.
  - Appendix A, double QR factorization, column-peak rescaling, and Euler decompositions,
    Eqs. `(A-1)`–`(A-5)` (`L719`–`743`): `exists_double_qr_rescaling`, `colMaxMod`,
    `rescalingDiag`, `scaledAnalogMatrix`, `ofReal_mul_I_eq_exp_arcsin_add_exp`.

## Source notes and errata

- In Appendix A (`L720`–`724`), `L720` introduces `\bar{W} ∈ ℂ^{M_t × K M_r}` while `L724`
  assumes the `M_t × T_s` active beamforming submatrix `Wact` (`T_s = activeStreamCount sel ≤ M_t`),
  so the first thin QR factor `\tilde{V}_1 ∈ ℂ^{M_t × T_s}` has orthonormal columns
  (`\tilde{V}_1^H \tilde{V}_1 = I_{T_s}`), and the second QR factorization of
  `\tilde{V}_1^H ∈ ℂ^{T_s × M_t}` produces a square unitary `\tilde{W}_2 ∈ U(T_s)` and an
  upper-trapezoidal `\tilde{P} ∈ ℂ^{T_s × M_t}` whose conjugate transpose `\tilde{P}^H` has
  orthonormal columns.
- In Eq. `(A-3)` (`L730`), `\Xi^{[i,i]} = \lceil \tilde{p}_i \rceil / 2` rescales column `i` of
  `\tilde{P}^H` by half its maximum entry modulus (guarded by `1` when a column is zero).
- In Eq. `(A-5)` (`L741`), the second exponent has a typographical minus sign
  `e^{-j(\pi - \sin^{-1}(z/2))}` in the source; the intended identity from `L740` is
  `j z = e^{j \sin^{-1}(z/2)} + e^{j(\pi - \sin^{-1}(z/2))}`.
-/

public section

noncomputable section

open Complex Matrix Real
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2312_15757

/-! ### 1. Double QR Factorization and Column-Peak Rescaling (Appendix A, Eqs. `(A-1)`–`(A-3)`) -/

section DoubleQRRescaling

/-- Column peak modulus `⌈a_i⌉ = max_m ‖A_{m,i}‖` of column `i` of
`A : Matrix (Fin mt) (Fin Ts) ℂ`, matching Eq. `(A-3)` of Appendix A. -/
@[nolint defsWithUnderscore]
def colMaxMod {mt Ts : ℕ} (A : Matrix (Fin mt) (Fin Ts) ℂ) (i : Fin Ts) : ℝ :=
  ((Finset.univ.sup fun m : Fin mt ↦ ‖A m i‖₊ : NNReal) : ℝ)

theorem colMaxMod_def {mt Ts : ℕ} (A : Matrix (Fin mt) (Fin Ts) ℂ) (i : Fin Ts) :
    colMaxMod A i = ((Finset.univ.sup fun m : Fin mt ↦ ‖A m i‖₊ : NNReal) : ℝ) := by rfl

theorem colMaxMod_nonneg {mt Ts : ℕ} (A : Matrix (Fin mt) (Fin Ts) ℂ) (i : Fin Ts) :
    0 ≤ colMaxMod A i :=
  NNReal.coe_nonneg _

theorem norm_apply_le_colMaxMod {mt Ts : ℕ} (A : Matrix (Fin mt) (Fin Ts) ℂ)
    (m : Fin mt) (i : Fin Ts) : ‖A m i‖ ≤ colMaxMod A i := by
  rw [colMaxMod_def, ← coe_nnNorm]
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun k : Fin mt ↦ ‖A k i‖₊) (Finset.mem_univ m))

theorem apply_eq_zero_of_colMaxMod_eq_zero {mt Ts : ℕ} {A : Matrix (Fin mt) (Fin Ts) ℂ}
    {i : Fin Ts} (hi : colMaxMod A i = 0) (m : Fin mt) : A m i = 0 := by
  have hle : ‖A m i‖ ≤ 0 := hi ▸ norm_apply_le_colMaxMod A m i
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

/-- Positive real column-rescaling factor `ξ_i = ⌈u_i⌉ / 2` (guarded by `1` when column `i` is
zero) for Eq. `(A-3)`. -/
@[nolint defsWithUnderscore]
def rescalingFactor {mt Ts : ℕ} (U : Matrix (Fin mt) (Fin Ts) ℂ) (i : Fin Ts) : ℝ :=
  if colMaxMod U i = 0 then 1 else colMaxMod U i / 2

theorem rescalingFactor_def {mt Ts : ℕ} (U : Matrix (Fin mt) (Fin Ts) ℂ) (i : Fin Ts) :
    rescalingFactor U i = if colMaxMod U i = 0 then 1 else colMaxMod U i / 2 := by rfl

theorem rescalingFactor_pos {mt Ts : ℕ} (U : Matrix (Fin mt) (Fin Ts) ℂ) (i : Fin Ts) :
    0 < rescalingFactor U i := by
  rw [rescalingFactor_def]
  split_ifs with h0
  · exact zero_lt_one
  · have hpos : 0 < colMaxMod U i :=
      lt_of_le_of_ne (colMaxMod_nonneg U i) (Ne.symm h0)
    linarith

/-- Diagonal rescaling matrix `Ξ ∈ ℂ^{T_s × T_s}` with `Ξ^{[i,i]} = rescalingFactor U i`,
matching Eq. `(A-3)`. -/
@[nolint defsWithUnderscore]
def rescalingDiag {mt Ts : ℕ} (U : Matrix (Fin mt) (Fin Ts) ℂ) :
    Matrix (Fin Ts) (Fin Ts) ℂ :=
  Matrix.diagonal fun i ↦ ((rescalingFactor U i : ℝ) : ℂ)

theorem rescalingDiag_def {mt Ts : ℕ} (U : Matrix (Fin mt) (Fin Ts) ℂ) :
    rescalingDiag U = Matrix.diagonal fun i ↦ ((rescalingFactor U i : ℝ) : ℂ) := by rfl

@[simp]
theorem rescalingDiag_apply_same {mt Ts : ℕ} (U : Matrix (Fin mt) (Fin Ts) ℂ) (i : Fin Ts) :
    rescalingDiag U i i = ((rescalingFactor U i : ℝ) : ℂ) := by
  simp [rescalingDiag_def]

@[simp]
theorem rescalingDiag_apply_ne {mt Ts : ℕ} (U : Matrix (Fin mt) (Fin Ts) ℂ)
    {i j : Fin Ts} (hij : i ≠ j) :
    rescalingDiag U i j = 0 := by
  simp [rescalingDiag_def, hij]

/-- Column-rescaled analog matrix `P` with `P_{m,i} = U_{m,i} / Ξ^{[i,i]}` so that
`U = P * Ξ`, matching Appendix A (`L728`–`732`). -/
@[nolint defsWithUnderscore]
def scaledAnalogMatrix {mt Ts : ℕ} (U : Matrix (Fin mt) (Fin Ts) ℂ) :
    Matrix (Fin mt) (Fin Ts) ℂ :=
  Matrix.of fun m i ↦ U m i / ((rescalingFactor U i : ℝ) : ℂ)

theorem scaledAnalogMatrix_def {mt Ts : ℕ} (U : Matrix (Fin mt) (Fin Ts) ℂ) :
    scaledAnalogMatrix U =
      Matrix.of fun m i ↦ U m i / ((rescalingFactor U i : ℝ) : ℂ) := by rfl

@[simp]
theorem scaledAnalogMatrix_apply {mt Ts : ℕ} (U : Matrix (Fin mt) (Fin Ts) ℂ)
    (m : Fin mt) (i : Fin Ts) :
    scaledAnalogMatrix U m i = U m i / ((rescalingFactor U i : ℝ) : ℂ) := by rfl

/-- Exact factorization `U = scaledAnalogMatrix U * rescalingDiag U`, matching `\tilde{P}^H = P Ξ`
in Appendix A (`L728`). -/
theorem scaledAnalogMatrix_mul_rescalingDiag {mt Ts : ℕ} (U : Matrix (Fin mt) (Fin Ts) ℂ) :
    scaledAnalogMatrix U * rescalingDiag U = U := by
  ext m i
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp only [scaledAnalogMatrix_apply, rescalingDiag_apply_same]
    have hne : ((rescalingFactor U i : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (rescalingFactor_pos U i).ne'
    exact div_mul_cancel₀ _ hne
  · intro j _ hji
    rw [rescalingDiag_apply_ne U hji, mul_zero]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Every entry of `scaledAnalogMatrix U` has modulus at most `2` (`‖P_{m,i}‖ ≤ 2`). -/
theorem norm_scaledAnalogMatrix_apply_le_two {mt Ts : ℕ} (U : Matrix (Fin mt) (Fin Ts) ℂ)
    (m : Fin mt) (i : Fin Ts) :
    ‖scaledAnalogMatrix U m i‖ ≤ 2 := by
  rw [scaledAnalogMatrix_apply, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (rescalingFactor_pos U i).le]
  by_cases h0 : colMaxMod U i = 0
  · rw [apply_eq_zero_of_colMaxMod_eq_zero h0 m, norm_zero, zero_div]
    norm_num
  · have hpos : 0 < colMaxMod U i := lt_of_le_of_ne (colMaxMod_nonneg U i) (Ne.symm h0)
    have hfac : rescalingFactor U i = colMaxMod U i / 2 := by simp [rescalingFactor_def, h0]
    rw [hfac]
    have hle : ‖U m i‖ ≤ colMaxMod U i := norm_apply_le_colMaxMod U m i
    calc ‖U m i‖ / (colMaxMod U i / 2)
        ≤ colMaxMod U i / (colMaxMod U i / 2) :=
          div_le_div_of_nonneg_right hle (by linarith)
      _ = 2 := by field_simp [hpos.ne']

private lemma isUnitaryCols_conjTranspose_of_qr {mt Ts : ℕ}
    {Vtilde1 : Matrix (Fin mt) (Fin Ts) ℂ} (hV1 : Vtilde1.IsUnitaryCols)
    {Wtilde2 : Matrix (Fin Ts) (Fin Ts) ℂ} {Ptilde : Matrix (Fin Ts) (Fin mt) ℂ}
    (hW2 : Wtilde2.IsUnitaryCols) (hEq2 : Vtilde1ᴴ = Wtilde2 * Ptilde) :
    (Ptildeᴴ).IsUnitaryCols := by
  have hPt : Ptilde = Wtilde2ᴴ * Vtilde1ᴴ := by
    calc Ptilde = 1 * Ptilde := (Matrix.one_mul Ptilde).symm
      _ = (Wtilde2ᴴ * Wtilde2) * Ptilde := by rw [Matrix.isUnitaryCols_iff.mp hW2]
      _ = Wtilde2ᴴ * (Wtilde2 * Ptilde) := Matrix.mul_assoc _ _ _
      _ = Wtilde2ᴴ * Vtilde1ᴴ := by rw [← hEq2]
  rw [Matrix.isUnitaryCols_iff, conjTranspose_conjTranspose]
  calc Ptilde * Ptildeᴴ
      = (Wtilde2ᴴ * Vtilde1ᴴ) * (Wtilde2ᴴ * Vtilde1ᴴ)ᴴ := by rw [hPt]
    _ = Wtilde2ᴴ * (Vtilde1ᴴ * Vtilde1) * Wtilde2 := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = Wtilde2ᴴ * Wtilde2 := by rw [Matrix.isUnitaryCols_iff.mp hV1, Matrix.mul_one]
    _ = 1 := Matrix.isUnitaryCols_iff.mp hW2

private lemma norm_apply_le_one_of_isUnitaryCols {mt Ts : ℕ}
    {U : Matrix (Fin mt) (Fin Ts) ℂ} (hU : U.IsUnitaryCols)
    (m : Fin mt) (i : Fin Ts) : ‖U m i‖ ≤ 1 := by
  have hii : ((Uᴴ * U) i i).re = ((1 : Matrix (Fin Ts) (Fin Ts) ℂ) i i).re :=
    congrArg Complex.re (congrFun (congrFun (Matrix.isUnitaryCols_iff.mp hU) i) i)
  have hsum : ∑ k : Fin mt, ‖U k i‖ ^ 2 = 1 := by
    have hsumC : ∑ k : Fin mt, star (U k i) * U k i = ((∑ k : Fin mt, ‖U k i‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← starRingEnd_apply, Complex.conj_mul']
    simpa only [Matrix.mul_apply, conjTranspose_apply, hsumC, Complex.ofReal_re,
      Matrix.one_apply_eq, Complex.one_re] using hii
  have hsq : ‖U m i‖ ^ 2 ≤ 1 := by
    calc ‖U m i‖ ^ 2 ≤ ∑ k : Fin mt, ‖U k i‖ ^ 2 :=
          Finset.single_le_sum (f := fun k : Fin mt ↦ ‖U k i‖ ^ 2)
            (fun k _ ↦ sq_nonneg _) (Finset.mem_univ m)
      _ = 1 := hsum
  nlinarith [norm_nonneg (U m i)]

/-- **Appendix A Double QR and Column-Peak Rescaling (Eqs. `(A-1)`–`(A-3)`)**:
given `Wbar : Matrix (Fin mt) (Fin Ts) ℂ` with `Ts ≤ mt`, a thin QR factorization
`Wbar = Vtilde1 * Wtilde1` followed by a rectangular QR factorization
`Vtilde1ᴴ = Wtilde2 * Ptilde` produces `Wbar = Ptildeᴴ * Wtilde2ᴴ * Wtilde1` with
`(Ptildeᴴ).IsUnitaryCols` and `‖Ptildeᴴ m i‖ ≤ 1`, and diagonal rescaling
`Ξ = rescalingDiag Ptildeᴴ` yields `P = scaledAnalogMatrix Ptildeᴴ` and
`W_BB = Ξ * Wtilde2ᴴ * Wtilde1` satisfying `Wbar = P * W_BB` and `‖P m i‖ ≤ 2`. -/
theorem exists_double_qr_rescaling {mt Ts : ℕ} (hTs : Ts ≤ mt)
    (Wbar : Matrix (Fin mt) (Fin Ts) ℂ) :
    ∃ (Vtilde1 : Matrix (Fin mt) (Fin Ts) ℂ)
      (Wtilde1 Wtilde2 : Matrix (Fin Ts) (Fin Ts) ℂ)
      (Ptilde : Matrix (Fin Ts) (Fin mt) ℂ)
      (P : Matrix (Fin mt) (Fin Ts) ℂ) (W_BB : Matrix (Fin Ts) (Fin Ts) ℂ),
      Vtilde1.IsUnitaryCols ∧
      Wtilde1.IsUpperTriangular ∧
      Wtilde2.IsUnitaryCols ∧
      Ptilde.IsUpperTrapezoidal ∧
      (Ptildeᴴ).IsUnitaryCols ∧
      (∀ m i, ‖Ptildeᴴ m i‖ ≤ 1) ∧
      Wbar = Vtilde1 * Wtilde1 ∧
      Wbar = Ptildeᴴ * Wtilde2ᴴ * Wtilde1 ∧
      P = scaledAnalogMatrix Ptildeᴴ ∧
      W_BB = rescalingDiag Ptildeᴴ * Wtilde2ᴴ * Wtilde1 ∧
      Wbar = P * W_BB ∧
      (∀ m i, ‖P m i‖ ≤ 2) := by
  obtain ⟨Vtilde1, Wtilde1, hV1, hW1_tri, _, hEq1, _⟩ :=
    Matrix.exists_thin_qr_factorization hTs Wbar
  obtain ⟨Wtilde2, hW2_mem, Ptilde, hP_trap, _, hEq2⟩ :=
    Matrix.exists_qr_factorization Vtilde1ᴴ
  have hW2 : Wtilde2.IsUnitaryCols := Matrix.IsUnitaryCols.of_mem_unitaryGroup hW2_mem
  have hPt_cols : (Ptildeᴴ).IsUnitaryCols := isUnitaryCols_conjTranspose_of_qr hV1 hW2 hEq2
  have hV1_eq : Vtilde1 = Ptildeᴴ * Wtilde2ᴴ := by
    calc Vtilde1 = (Vtilde1ᴴ)ᴴ := (conjTranspose_conjTranspose Vtilde1).symm
      _ = (Wtilde2 * Ptilde)ᴴ := by rw [hEq2]
      _ = Ptildeᴴ * Wtilde2ᴴ := conjTranspose_mul Wtilde2 Ptilde
  have hEq_double : Wbar = Ptildeᴴ * Wtilde2ᴴ * Wtilde1 := by
    rw [hEq1, hV1_eq]
  let P : Matrix (Fin mt) (Fin Ts) ℂ := scaledAnalogMatrix Ptildeᴴ
  let W_BB : Matrix (Fin Ts) (Fin Ts) ℂ := rescalingDiag Ptildeᴴ * Wtilde2ᴴ * Wtilde1
  have hEq_final : Wbar = P * W_BB := by
    calc Wbar = Ptildeᴴ * Wtilde2ᴴ * Wtilde1 := hEq_double
      _ = (P * rescalingDiag Ptildeᴴ) * Wtilde2ᴴ * Wtilde1 := by
          rw [scaledAnalogMatrix_mul_rescalingDiag Ptildeᴴ]
      _ = P * W_BB := by simp only [W_BB, Matrix.mul_assoc]
  exact ⟨Vtilde1, Wtilde1, Wtilde2, Ptilde, P, W_BB,
    hV1, hW1_tri, hW2, hP_trap, hPt_cols, norm_apply_le_one_of_isUnitaryCols hPt_cols,
    hEq1, hEq_double, rfl, rfl, hEq_final, norm_scaledAnalogMatrix_apply_le_two Ptildeᴴ⟩

end DoubleQRRescaling

/-! ### 2. Proposition 1: Closed-Form Double Phase-Shifter Factorization (Eqs. `(17)`–`(18)`) -/

section Proposition1

/-- First unit-modulus phase-shifter matrix `P_1` in Eq. `(18)` of Proposition 1:
`P_1^{[m,i]} = exp(j (arccos(‖P_{m,i}‖ / 2) + arg(P_{m,i})))`. -/
@[nolint defsWithUnderscore]
def firstPhaseMatrix {mt Ts : ℕ} (P : Matrix (Fin mt) (Fin Ts) ℂ) :
    Matrix (Fin mt) (Fin Ts) ℂ :=
  Matrix.of fun m i ↦
    Complex.exp (((Real.arccos (‖P m i‖ / 2) + Complex.arg (P m i) : ℝ) : ℂ) * Complex.I)

theorem firstPhaseMatrix_def {mt Ts : ℕ} (P : Matrix (Fin mt) (Fin Ts) ℂ) :
    firstPhaseMatrix P = Matrix.of fun m i ↦
      Complex.exp (((Real.arccos (‖P m i‖ / 2) + Complex.arg (P m i) : ℝ) : ℂ) * Complex.I) :=
  by rfl

@[simp]
theorem firstPhaseMatrix_apply {mt Ts : ℕ} (P : Matrix (Fin mt) (Fin Ts) ℂ)
    (m : Fin mt) (i : Fin Ts) :
    firstPhaseMatrix P m i =
      Complex.exp (((Real.arccos (‖P m i‖ / 2) + Complex.arg (P m i) : ℝ) : ℂ) * Complex.I) :=
  by rfl

/-- Second unit-modulus phase-shifter matrix `P_2` in Eq. `(18)` of Proposition 1:
`P_2^{[m,i]} = exp(-j (arccos(‖P_{m,i}‖ / 2) - arg(P_{m,i})))`. -/
@[nolint defsWithUnderscore]
def secondPhaseMatrix {mt Ts : ℕ} (P : Matrix (Fin mt) (Fin Ts) ℂ) :
    Matrix (Fin mt) (Fin Ts) ℂ :=
  Matrix.of fun m i ↦
    Complex.exp (((-(Real.arccos (‖P m i‖ / 2) - Complex.arg (P m i)) : ℝ) : ℂ) * Complex.I)

theorem secondPhaseMatrix_def {mt Ts : ℕ} (P : Matrix (Fin mt) (Fin Ts) ℂ) :
    secondPhaseMatrix P = Matrix.of fun m i ↦
      Complex.exp
        (((-(Real.arccos (‖P m i‖ / 2) - Complex.arg (P m i)) : ℝ) : ℂ) * Complex.I) := by rfl

@[simp]
theorem secondPhaseMatrix_apply {mt Ts : ℕ} (P : Matrix (Fin mt) (Fin Ts) ℂ)
    (m : Fin mt) (i : Fin Ts) :
    secondPhaseMatrix P m i =
      Complex.exp
        (((-(Real.arccos (‖P m i‖ / 2) - Complex.arg (P m i)) : ℝ) : ℂ) * Complex.I) := by rfl

theorem firstPhaseMatrix_mem_continuousPhaseSet {mt Ts : ℕ}
    (P : Matrix (Fin mt) (Fin Ts) ℂ) (m : Fin mt) (i : Fin Ts) :
    firstPhaseMatrix P m i ∈ continuousPhaseSet := by
  rw [mem_continuousPhaseSet_iff, firstPhaseMatrix_apply]
  exact Complex.norm_exp_ofReal_mul_I _

theorem secondPhaseMatrix_mem_continuousPhaseSet {mt Ts : ℕ}
    (P : Matrix (Fin mt) (Fin Ts) ℂ) (m : Fin mt) (i : Fin Ts) :
    secondPhaseMatrix P m i ∈ continuousPhaseSet := by
  rw [mem_continuousPhaseSet_iff, secondPhaseMatrix_apply]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Entrywise verification of Eq. `(18)`: when `∀ m i, ‖P m i‖ ≤ 2`, `P = P_1 + P_2` with
`P_1, P_2` having unit-modulus entries in `continuousPhaseSet`. -/
theorem eq_firstPhaseMatrix_add_secondPhaseMatrix {mt Ts : ℕ}
    {P : Matrix (Fin mt) (Fin Ts) ℂ} (hP : ∀ m i, ‖P m i‖ ≤ 2) :
    P = firstPhaseMatrix P + secondPhaseMatrix P := by
  ext m i
  exact eq_exp_arccos_add_exp_of_norm_le_two (hP m i)

/-- Imaginary-axis Euler splitting `j z = exp(j arcsin(z/2)) + exp(j(π - arcsin(z/2)))` for
`-2 ≤ z ≤ 2`, matching Eq. `(A-5)` of Appendix A. -/
theorem ofReal_mul_I_eq_exp_arcsin_add_exp {z : ℝ} (hz0 : -2 ≤ z) (hz2 : z ≤ 2) :
    (z : ℂ) * Complex.I =
      Complex.exp ((Real.arcsin (z / 2) : ℂ) * Complex.I) +
        Complex.exp (((Real.pi - Real.arcsin (z / 2) : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.exp_ofReal_mul_I (Real.arcsin (z / 2)),
    Complex.exp_ofReal_mul_I (Real.pi - Real.arcsin (z / 2))]
  have hsin : Real.sin (Real.arcsin (z / 2)) = z / 2 :=
    Real.sin_arcsin (by linarith) (by linarith)
  apply Complex.ext
  · simp
  · simp [hsin]

/-- **Proposition 1 (`proposition1_hybrid_factorization`, Section 3.A, Eqs. `(17)`–`(18)`)**:
for any `M_t × T_s` complex beamforming matrix `Wbar` with `T_s ≤ M_t`, there exist unit-modulus
phase-shifter matrices `P_1, P_2 ∈ Φ_1^{M_t × T_s}` (given explicitly by Eq. `(18)`) and a
baseband matrix `W_BB ∈ ℂ^{T_s × T_s}` such that `P = P_1 + P_2` satisfies
`Wbar = (P_1 + P_2) W_BB`. -/
theorem proposition1_hybrid_factorization {mt Ts : ℕ} (hTs : Ts ≤ mt)
    (Wbar : Matrix (Fin mt) (Fin Ts) ℂ) :
    ∃ (P P₁ P₂ : Matrix (Fin mt) (Fin Ts) ℂ) (W_BB : Matrix (Fin Ts) (Fin Ts) ℂ),
      (∀ m i, P₁ m i ∈ continuousPhaseSet) ∧
      (∀ m i, P₂ m i ∈ continuousPhaseSet) ∧
      IsContinuousDoublePhase P ∧
      P₁ = firstPhaseMatrix P ∧
      P₂ = secondPhaseMatrix P ∧
      P = P₁ + P₂ ∧
      Wbar = P * W_BB ∧
      Wbar = (P₁ + P₂) * W_BB := by
  obtain ⟨_, _, _, _, P, W_BB, _, _, _, _, _, _, _, _, _, _, hWbar, hP_bound⟩ :=
    exists_double_qr_rescaling hTs Wbar
  let P₁ := firstPhaseMatrix P
  let P₂ := secondPhaseMatrix P
  have hP1 : ∀ m i, P₁ m i ∈ continuousPhaseSet := firstPhaseMatrix_mem_continuousPhaseSet P
  have hP2 : ∀ m i, P₂ m i ∈ continuousPhaseSet := secondPhaseMatrix_mem_continuousPhaseSet P
  have hP_sum : P = P₁ + P₂ := eq_firstPhaseMatrix_add_secondPhaseMatrix hP_bound
  have hP_cont : IsContinuousDoublePhase P :=
    (isContinuousDoublePhase_def P).mpr ⟨P₁, P₂, hP1, hP2, hP_sum⟩
  exact ⟨P, P₁, P₂, W_BB, hP1, hP2, hP_cont, rfl, rfl, hP_sum, hWbar, hP_sum ▸ hWbar⟩

end Proposition1

/-! ### 3. Equivalence Between `(P1)` and `(P2)` (Section 3.A, Eqs. `(16)` and `(19)`) -/

section ProblemEquivalence

/-- Feasibility of a fully-digital beamformer and binary stream-selection profile `(sel, Wbar)`
for problem `(P2)` (Eqs. `(19b)`–`(19c)`) with activated RF-chain budget
`T_s = activeStreamCount sel ≤ M_t^{RF}`. -/
@[nolint defsWithUnderscore]
def DigitalBeamformerFeasible {K mt mr : ℕ} (mtRF : ℕ) (pMax : ℝ)
    (sel : Fin K → Fin mr → Fin 2)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ) : Prop :=
  activeStreamCount sel ≤ mtRF ∧
    totalTransmitPower (fun k ↦ Wbar k * binaryDiagMatrix (sel k)) ≤ pMax

theorem digitalBeamformerFeasible_def {K mt mr : ℕ} (mtRF : ℕ) (pMax : ℝ)
    (sel : Fin K → Fin mr → Fin 2)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ) :
    DigitalBeamformerFeasible mtRF pMax sel Wbar ↔
      activeStreamCount sel ≤ mtRF ∧
        totalTransmitPower (fun k ↦ Wbar k * binaryDiagMatrix (sel k)) ≤ pMax :=
  Iff.rfl

@[simp]
theorem digitalBeamformerFeasible_iff {K mt mr : ℕ} (mtRF : ℕ) (pMax : ℝ)
    (sel : Fin K → Fin mr → Fin 2)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ) :
    DigitalBeamformerFeasible mtRF pMax sel Wbar ↔
      activeStreamCount sel ≤ mtRF ∧
        totalTransmitPower (fun k ↦ Wbar k * binaryDiagMatrix (sel k)) ≤ pMax :=
  Iff.rfl

/-- **Forward direction `(P1) → (P2)`**: any continuous-phase feasible hybrid tuple `(sel, P, W)`
induces a `(P2)`-feasible fully-digital beamformer `Wbar k = (P_1 + P_2) W_k` achieving the exact
same user rates, hardware power, and tradeoff objective. -/
theorem hybridFeasible_to_digital {K mt mr : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    {mtRF D : ℕ} {pMax σSq β pRF pA : ℝ}
    {sel : Fin K → Fin mr → Fin 2}
    {P : Matrix (Fin mt) (Fin (activeStreamCount sel)) ℂ}
    {W : Fin K → Matrix (Fin (activeStreamCount sel)) (Fin mr) ℂ}
    (hfeas : HybridFeasible mtRF pMax false D sel P W) :
    ∃ (P₁ P₂ : Matrix (Fin mt) (Fin (activeStreamCount sel)) ℂ)
      (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ),
      (∀ m i, P₁ m i ∈ continuousPhaseSet) ∧
      (∀ m i, P₂ m i ∈ continuousPhaseSet) ∧
      P = P₁ + P₂ ∧
      (∀ k, Wbar k = (P₁ + P₂) * W k) ∧
      DigitalBeamformerFeasible mtRF pMax sel Wbar ∧
      (∀ k, achievableRate H (fun k ↦ (P₁ + P₂) * W k * binaryDiagMatrix (sel k)) σSq k =
        achievableRate H (fun k ↦ Wbar k * binaryDiagMatrix (sel k)) σSq k) ∧
      hybridObjective H (fun k ↦ (P₁ + P₂) * W k * binaryDiagMatrix (sel k)) σSq β pRF pA
          (activeStreamCount sel) =
        hybridObjective H (fun k ↦ Wbar k * binaryDiagMatrix (sel k)) σSq β pRF pA
          (activeStreamCount sel) := by
  rw [hybridFeasible_def] at hfeas
  rcases hfeas with ⟨hTs_rf, hpow, hP⟩
  simp only [Bool.false_eq_true, ↓reduceIte, isContinuousDoublePhase_def] at hP
  rcases hP with ⟨P₁, P₂, hP1, hP2, hP_eq⟩
  let Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ := fun k ↦ (P₁ + P₂) * W k
  have hpow_dig : totalTransmitPower (fun k ↦ Wbar k * binaryDiagMatrix (sel k)) ≤ pMax := by
    have hfun : (fun k ↦ Wbar k * binaryDiagMatrix (sel k)) =
        (fun k ↦ P * W k * binaryDiagMatrix (sel k)) := by
      funext k
      simp only [Wbar, hP_eq]
    rw [hfun]
    exact hpow
  exact ⟨P₁, P₂, Wbar, hP1, hP2, hP_eq, fun _ ↦ rfl, ⟨hTs_rf, hpow_dig⟩,
    fun _ ↦ rfl, rfl⟩

private def activePairSet {K mr : ℕ} (sel : Fin K → Fin mr → Fin 2) :
    Finset (Fin K × Fin mr) :=
  Finset.univ.filter fun p : Fin K × Fin mr ↦ sel p.1 p.2 = 1

private lemma card_activePairSet {K mr : ℕ} (sel : Fin K → Fin mr → Fin 2) :
    (activePairSet sel).card = activeStreamCount sel := by
  rw [activePairSet, Finset.card_filter, activeStreamCount_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  generalize hx : sel k j = x
  fin_cases x <;> rfl

private lemma mul_binaryDiagMatrix_apply {mt mr : ℕ} (A : Matrix (Fin mt) (Fin mr) ℂ)
    (sel : Fin mr → Fin 2) (m : Fin mt) (j : Fin mr) :
    (A * binaryDiagMatrix sel) m j = A m j * ((sel j : ℕ) : ℂ) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [binaryDiagMatrix_apply_same]
  · intro c _ hcj
    rw [binaryDiagMatrix_apply_ne sel hcj, mul_zero]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- **Converse direction `(P2) → (P1)`**: any `(P2)`-feasible fully-digital beamformer
`(sel, Wbar)` with `T_s = activeStreamCount sel ≤ M_t` admits an exact continuous double-phase
factorization `P = P_1 + P_2` (`P_1, P_2 ∈ Φ_1`) and baseband matrices `W_k` satisfying
`(P_1 + P_2) W_k T_k = Wbar_k T_k` for every user `k`, hence `(P1)`-feasible with identical user
rates, hardware power, and tradeoff objective. -/
theorem digitalFeasible_to_hybrid {K mt mr : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    {mtRF : ℕ} (D : ℕ) {pMax σSq β pRF pA : ℝ}
    {sel : Fin K → Fin mr → Fin 2}
    {Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ}
    (hfeas : DigitalBeamformerFeasible mtRF pMax sel Wbar)
    (hTs_mt : activeStreamCount sel ≤ mt) :
    ∃ (P₁ P₂ : Matrix (Fin mt) (Fin (activeStreamCount sel)) ℂ)
      (W : Fin K → Matrix (Fin (activeStreamCount sel)) (Fin mr) ℂ),
      (∀ m i, P₁ m i ∈ continuousPhaseSet) ∧
      (∀ m i, P₂ m i ∈ continuousPhaseSet) ∧
      HybridFeasible mtRF pMax false D sel (P₁ + P₂) W ∧
      (∀ k, (P₁ + P₂) * W k * binaryDiagMatrix (sel k) = Wbar k * binaryDiagMatrix (sel k)) ∧
      (∀ k, achievableRate H (fun k ↦ (P₁ + P₂) * W k * binaryDiagMatrix (sel k)) σSq k =
        achievableRate H (fun k ↦ Wbar k * binaryDiagMatrix (sel k)) σSq k) ∧
      hybridObjective H (fun k ↦ (P₁ + P₂) * W k * binaryDiagMatrix (sel k)) σSq β pRF pA
          (activeStreamCount sel) =
        hybridObjective H (fun k ↦ Wbar k * binaryDiagMatrix (sel k)) σSq β pRF pA
          (activeStreamCount sel) := by
  rcases hfeas with ⟨hTs_rf, hpow⟩
  let e : activePairSet sel ≃ Fin (activeStreamCount sel) :=
    (activePairSet sel).equivFin.trans (finCongr (card_activePairSet sel))
  let Wact : Matrix (Fin mt) (Fin (activeStreamCount sel)) ℂ :=
    Matrix.of fun m i ↦ Wbar (e.symm i).1.1 m (e.symm i).1.2
  obtain ⟨P, P₁, P₂, W_BB, hP1, hP2, hP_cont, _, _, hP_eq, _, hWact_eq⟩ :=
    proposition1_hybrid_factorization hTs_mt Wact
  let W : Fin K → Matrix (Fin (activeStreamCount sel)) (Fin mr) ℂ :=
    fun k ↦ Matrix.of fun r j ↦
      if hkj : sel k j = 1 then
        W_BB r (e ⟨(k, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj⟩⟩)
      else 0
  have heff : ∀ k,
      (P₁ + P₂) * W k * binaryDiagMatrix (sel k) = Wbar k * binaryDiagMatrix (sel k) := by
    intro k
    ext m j
    rw [mul_binaryDiagMatrix_apply, mul_binaryDiagMatrix_apply]
    generalize hx : sel k j = x
    fin_cases x
    · simp
    · have hkj : sel k j = 1 := hx
      let idx : Fin (activeStreamCount sel) :=
        e ⟨(k, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj⟩⟩
      have hcol : ((P₁ + P₂) * W k) m j = Wbar k m j := by
        calc ((P₁ + P₂) * W k) m j
            = ∑ r : Fin (activeStreamCount sel), (P₁ + P₂) m r * W k r j :=
              Matrix.mul_apply
          _ = ∑ r : Fin (activeStreamCount sel), (P₁ + P₂) m r * W_BB r idx := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              simp only [W, Matrix.of_apply, hkj, ↓reduceDIte, idx]
          _ = ((P₁ + P₂) * W_BB) m idx := Matrix.mul_apply.symm
          _ = Wact m idx := congrFun (congrFun hWact_eq.symm m) idx
          _ = Wbar (e.symm idx).1.1 m (e.symm idx).1.2 := by rfl
          _ = Wbar k m j := by
              have hsymm : (e.symm idx).1 = (k, j) :=
                congrArg Subtype.val (e.symm_apply_apply _)
              rw [hsymm]
      rw [hcol]
  have hpow_hyb :
      totalTransmitPower (fun k ↦ (P₁ + P₂) * W k * binaryDiagMatrix (sel k)) ≤ pMax := by
    have hfun : (fun k ↦ (P₁ + P₂) * W k * binaryDiagMatrix (sel k)) =
        (fun k ↦ Wbar k * binaryDiagMatrix (sel k)) := funext heff
    rw [hfun]
    exact hpow
  have hP_sum_cont : IsContinuousDoublePhase (P₁ + P₂) := hP_eq ▸ hP_cont
  have hhyb : HybridFeasible mtRF pMax false D sel (P₁ + P₂) W :=
    (hybridFeasible_def mtRF pMax false D sel (P₁ + P₂) W).mpr
      ⟨hTs_rf, hpow_hyb, by simpa using hP_sum_cont⟩
  have hfun_eff : (fun k ↦ (P₁ + P₂) * W k * binaryDiagMatrix (sel k)) =
      (fun k ↦ Wbar k * binaryDiagMatrix (sel k)) := funext heff
  exact ⟨P₁, P₂, W, hP1, hP2, hhyb, heff,
    fun k ↦ by rw [hfun_eff], by rw [hfun_eff]⟩

end ProblemEquivalence

end Papers.arxiv_2312_15757
