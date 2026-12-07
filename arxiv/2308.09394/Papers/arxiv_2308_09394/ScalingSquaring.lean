module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Becker, Katharina Rauthmann, Lutz
   Pauli, Philipp Knechtges, "An Eigenvalue-Free Implementation of the Log-Conformation
   Formulation", arXiv:2308.09394 (v2), https://arxiv.org/abs/2308.09394, DOI:
   https://doi.org/10.1016/j.jnnfm.2023.105133. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Log
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2308_09394.AdjointCalculus
public import Papers.arxiv_2308_09394.Algorithm3D
public import Papers.arxiv_2308_09394.PoiseuilleAndSIMPLEC
public import Papers.arxiv_2308_09394.ScalarFunctions
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Scaling and Squaring, Matrix Error Analysis, and Kramers Stress Link

This module formalizes the scaling-and-squaring identities for the matrix exponential, the
eigenvalue-free Algorithm 2 (`alg:hx`) for evaluating $h(\mathbf{X})$ with SPD well-posedness
and Frobenius-norm error analysis (including the exact `j₀ = 4` `std::ilogb` truncating-division
error proof matching $10^{-16}$), its end-to-end error composition with Algorithm 1 (`alg:fopad`),
the Appendix A Kramers polymeric stress identities, and the Algorithm 2 joint non-vacuity witness
from `main.tex` (arXiv:2308.09394v2), using standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2308_09394.exp_eq_exp_half_sq`,
  `Papers.arxiv_2308_09394.exp_eq_exp_div_two_pow_pow`: matrix exponential scaling-and-squaring
  identities (`main.tex:401-410`).
* `Papers.arxiv_2308_09394.hornerH4Mat`, `Papers.arxiv_2308_09394.algHxStep`,
  `Papers.arxiv_2308_09394.algHxLoop`, `Papers.arxiv_2308_09394.algHx`,
  `Papers.arxiv_2308_09394.algHxScaleSteps`,
  `Papers.arxiv_2308_09394.algHx_scaleSteps_four_error`,
  `Papers.arxiv_2308_09394.scalar_algHx_scaleSteps_four_error`: matrix Horner initialization,
  doubling iteration, exactness on `PosSemidef` matrices, intermediate positive definiteness,
  quantitative Frobenius norm error bounds, and `j₀ = 4` `Int.tdiv` `10⁻¹⁶` error proof
  (`main.tex:551-585`).
* `Papers.arxiv_2308_09394.algFopAdWith_algHx_sub_exact_norm_le`,
  `Papers.arxiv_2308_09394.algFopAdWith_algHx_scaleSteps_error`: end-to-end Euclidean error
  bounds for Algorithm 1 driven by Algorithm 2 at `X4 = (1 / 4) • matX3 Ψ`
  (`main.tex:487-499, 551-585`).
* `Papers.arxiv_2308_09394.kramersStress_poiseuilleLogConf`,
  `Papers.arxiv_2308_09394.poiseuilleConf_eq_one_add_smul_kramersStress`: Appendix A Kramers
  polymeric stress and conformation identities (`main.tex:1045-1059`).
* `Papers.arxiv_2308_09394.algHx_joint_nonvacuity`: nontrivial joint non-vacuity witness for
  Algorithm 2 (`j₀ = 4`).

## Source correspondence

* `main.tex` (Section 3, lines 401–410): `exp_eq_exp_half_sq`,
  `exp_eq_exp_div_two_pow_pow`.
* `main.tex` (Section 3, lines 487–499, 551–585): `hornerH4Mat`,
  `hornerH4Mat_eq_aeval`, `hornerH4Mat_eq_cfc`, `algHxStep`, `algHxLoop`, `algHx`,
  `one_add_cfc_scalarH_mul_eq_cfc_scalarG`, `one_add_cfc_scalarH_mul_posDef`, `algHxLoop_exact`,
  `algHx_exact_input`, `algHx_intermediate_posDef`, `algHx_intermediate_posDef_of_inv_64`,
  `eigenvalues_posSemidef_le_frobNorm`, `algHx_frobNorm_sub_cfc_le`, `algHxScaleSteps`,
  `algHxScaleSteps_frobNorm_lt`, `algHx_scaleSteps_four_error`,
  `scalar_algHx_scaleSteps_four_error`, `algFopAdWith_algHx_sub_exact_norm_le`,
  `algFopAdWith_algHx_scaleSteps_error`.
* `main.tex` (Appendix A, lines 1045–1059):
  `kramersStress_poiseuilleLogConf`, `poiseuilleConf_eq_one_add_smul_kramersStress`.
-/

public section

namespace Papers.arxiv_2308_09394

open Matrix Unitary

/-! ### 1. Matrix Exponential Scaling and Squaring -/

section ExpScalingSquaring

/-- One-step scaling-and-squaring identity `exp Ψ = exp((1 / 2) • Ψ) ^ 2`. -/
theorem exp_eq_exp_half_sq {n : Type*} [Fintype n] [DecidableEq n] (Psi : Matrix n n ℝ) :
    NormedSpace.exp Psi = NormedSpace.exp ((1 / 2 : ℝ) • Psi) ^ 2 := by
  rw [sq]
  exact Matrix.exp_eq_mul_exp_half Psi

/-- Iterated scaling-and-squaring identity `exp Ψ = exp(2⁻ʲ • Ψ) ^ (2 ^ j)`. -/
theorem exp_eq_exp_div_two_pow_pow {n : Type*} [Fintype n] [DecidableEq n]
    (Psi : Matrix n n ℝ) (j : ℕ) :
    NormedSpace.exp Psi = (NormedSpace.exp ((2⁻¹ : ℝ) ^ j • Psi)) ^ (2 ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ih, exp_eq_exp_half_sq ((2⁻¹ : ℝ) ^ j • Psi), smul_smul, one_div, ← pow_succ',
      ← pow_mul, mul_comm 2 (2 ^ j), ← pow_succ]

end ExpScalingSquaring

/-! ### 2. Matrix Doubling Iteration for `h(X)`, Exactness, and Error Analysis -/

section HornerAndExact

/-- Degree-4 matrix Horner polynomial initialization for `h(L)` on real square matrices. -/
noncomputable def hornerH4Mat {n : Type*} [Fintype n] [DecidableEq n]
    (L : Matrix n n ℝ) : Matrix n n ℝ :=
  ((((((5 / 66 : ℝ) * (4 ^ 5 / 3628800)) • L - ((1 / 30 : ℝ) * (4 ^ 4 / 40320)) • 1) * L +
    ((1 / 42 : ℝ) * (4 ^ 3 / 720)) • 1) * L - ((1 / 30 : ℝ) * (4 ^ 2 / 24)) • 1) * L +
    ((1 / 6 : ℝ) * (4 / 2)) • 1)

/-- Unapplied definitional unfolding of `hornerH4Mat`. -/
theorem hornerH4Mat_def {n : Type*} [Fintype n] [DecidableEq n] :
    (hornerH4Mat : Matrix n n ℝ → Matrix n n ℝ) = fun L ↦
      ((((((5 / 66 : ℝ) * (4 ^ 5 / 3628800)) • L - ((1 / 30 : ℝ) * (4 ^ 4 / 40320)) • 1) * L +
        ((1 / 42 : ℝ) * (4 ^ 3 / 720)) • 1) * L - ((1 / 30 : ℝ) * (4 ^ 2 / 24)) • 1) * L +
        ((1 / 6 : ℝ) * (4 / 2)) • 1) := by
  rfl

/-- Pointwise formula for `hornerH4Mat`. -/
@[simp]
theorem hornerH4Mat_apply {n : Type*} [Fintype n] [DecidableEq n] (L : Matrix n n ℝ) :
    hornerH4Mat L =
      ((((((5 / 66 : ℝ) * (4 ^ 5 / 3628800)) • L - ((1 / 30 : ℝ) * (4 ^ 4 / 40320)) • 1) * L +
        ((1 / 42 : ℝ) * (4 ^ 3 / 720)) • 1) * L - ((1 / 30 : ℝ) * (4 ^ 2 / 24)) • 1) * L +
        ((1 / 6 : ℝ) * (4 / 2)) • 1) := by
  rfl

private noncomputable def hornerH4Poly : Polynomial ℝ :=
  let c4 := Polynomial.C ((5 / 66 : ℝ) * (4 ^ 5 / 3628800))
  let c3 := Polynomial.C ((1 / 30 : ℝ) * (4 ^ 4 / 40320))
  let c2 := Polynomial.C ((1 / 42 : ℝ) * (4 ^ 3 / 720))
  let c1 := Polynomial.C ((1 / 30 : ℝ) * (4 ^ 2 / 24))
  let c0 := Polynomial.C ((1 / 6 : ℝ) * (4 / 2))
  ((((c4 * Polynomial.X - c3) * Polynomial.X + c2) * Polynomial.X - c1) * Polynomial.X + c0)

private lemma hornerH4Poly_eq_taylorH4Poly : hornerH4Poly = taylorH4Poly := by
  apply Polynomial.funext
  intro x
  rw [← hornerH4_eq_eval_taylorH4Poly x, hornerH4_apply]
  simp [hornerH4Poly]

/-- Exact equality `hornerH4Mat L = Polynomial.aeval L taylorH4Poly`. -/
theorem hornerH4Mat_eq_aeval {n : Type*} [Fintype n] [DecidableEq n] (L : Matrix n n ℝ) :
    hornerH4Mat L = Polynomial.aeval L taylorH4Poly := by
  rw [← hornerH4Poly_eq_taylorH4Poly, hornerH4Poly]
  simp only [map_add, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul, hornerH4Mat_apply]

/-- Functional calculus representation `hornerH4Mat L = cfc hornerH4 L` for symmetric `L`. -/
theorem hornerH4Mat_eq_cfc {n : Type*} [Fintype n] [DecidableEq n]
    {L : Matrix n n ℝ} (hL : L.IsSymm) :
    hornerH4Mat L = cfc hornerH4 L := by
  have hL' : IsSelfAdjoint L := Matrix.isHermitian_iff_isSymm.mpr hL
  have hfun : hornerH4 = fun x ↦ taylorH4Poly.eval x := funext hornerH4_eq_eval_taylorH4Poly
  rw [hornerH4Mat_eq_aeval, hfun, ← cfc_polynomial taylorH4Poly L hL']

/-- One doubling update step `(1 / 4) • (H + (1 + H * L)⁻¹)` of the matrix iteration. -/
noncomputable def algHxStep {n : Type*} [Fintype n] [DecidableEq n]
    (H L : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 / 4 : ℝ) • (H + (1 + H * L)⁻¹)

/-- Unapplied definitional unfolding of `algHxStep`. -/
theorem algHxStep_def {n : Type*} [Fintype n] [DecidableEq n] :
    (algHxStep : Matrix n n ℝ → Matrix n n ℝ → Matrix n n ℝ) =
      fun H L ↦ (1 / 4 : ℝ) • (H + (1 + H * L)⁻¹) := by
  rfl

/-- Pointwise formula for `algHxStep`. -/
@[simp]
theorem algHxStep_apply {n : Type*} [Fintype n] [DecidableEq n] (H L : Matrix n n ℝ) :
    algHxStep H L = (1 / 4 : ℝ) • (H + (1 + H * L)⁻¹) := by
  rfl

/-- Tail-recursive doubling loop iterating `(H, L) ↦ (algHxStep H L, 4 • L)`. -/
noncomputable def algHxLoop {n : Type*} [Fintype n] [DecidableEq n] :
    Matrix n n ℝ → Matrix n n ℝ → ℕ → Matrix n n ℝ
  | H, _, 0 => H
  | H, L, k + 1 => algHxLoop (algHxStep H L) ((4 : ℝ) • L) k

/-- Unapplied definitional unfolding of `algHxLoop`. -/
theorem algHxLoop_def {n : Type*} [Fintype n] [DecidableEq n] :
    (algHxLoop : Matrix n n ℝ → Matrix n n ℝ → ℕ → Matrix n n ℝ) = fun H L k ↦
      match k with
      | 0 => H
      | m + 1 => algHxLoop (algHxStep H L) ((4 : ℝ) • L) m := by
  ext H L k
  cases k <;> rfl

/-- Zero-step unfolding of `algHxLoop`. -/
@[simp]
theorem algHxLoop_zero {n : Type*} [Fintype n] [DecidableEq n] (H L : Matrix n n ℝ) :
    algHxLoop H L 0 = H := by
  rfl

/-- Successor unfolding of `algHxLoop`. -/
@[simp]
theorem algHxLoop_succ {n : Type*} [Fintype n] [DecidableEq n]
    (H L : Matrix n n ℝ) (k : ℕ) :
    algHxLoop H L (k + 1) = algHxLoop (algHxStep H L) ((4 : ℝ) • L) k := by
  rfl

/-- Forward-step recurrence `algHxLoop H L (m + 1) = algHxStep (algHxLoop H L m) (4 ^ m • L)`. -/
theorem algHxLoop_succ_right {n : Type*} [Fintype n] [DecidableEq n]
    (H L : Matrix n n ℝ) (m : ℕ) :
    algHxLoop H L (m + 1) = algHxStep (algHxLoop H L m) ((4 ^ m : ℝ) • L) := by
  induction m generalizing H L with
  | zero => simp
  | succ m ih =>
    rw [algHxLoop_succ, ih (algHxStep H L) ((4 : ℝ) • L), algHxLoop_succ, smul_smul, pow_succ]

/-- Scaling-and-squaring approximation of `h(X)` using `j` doubling steps from `4⁻ʲ • X`. -/
noncomputable def algHx {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) (j : ℕ) : Matrix n n ℝ :=
  let L := ((4⁻¹ : ℝ) ^ j) • X
  algHxLoop (hornerH4Mat L) L j

/-- Unapplied definitional unfolding of `algHx`. -/
theorem algHx_def {n : Type*} [Fintype n] [DecidableEq n] :
    (algHx : Matrix n n ℝ → ℕ → Matrix n n ℝ) = fun X j ↦
      let L := ((4⁻¹ : ℝ) ^ j) • X
      algHxLoop (hornerH4Mat L) L j := by
  rfl

/-- Pointwise formula for `algHx`. -/
@[simp]
theorem algHx_apply {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℝ) (j : ℕ) :
    algHx X j = algHxLoop (hornerH4Mat (((4⁻¹ : ℝ) ^ j) • X)) (((4⁻¹ : ℝ) ^ j) • X) j := by
  rfl

private lemma contOn_spectrum {n : Type*} [Fintype n] [DecidableEq n]
    (L : Matrix n n ℝ) (φ : ℝ → ℝ) : ContinuousOn φ (spectrum ℝ L) :=
  Set.Finite.continuousOn (Matrix.finite_real_spectrum (A := L)) φ

private lemma cfc_posDef_of_pos {n : Type*} [Fintype n] [DecidableEq n]
    {L : Matrix n n ℝ} (hL : L.IsHermitian) {φ : ℝ → ℝ}
    (hφ : ∀ i : n, 0 < φ (hL.eigenvalues i)) : (cfc φ L).PosDef := by
  rw [hL.cfc_eq φ, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hU : IsUnit (hL.eigenvectorUnitary : Matrix n n ℝ) :=
    ⟨⟨hL.eigenvectorUnitary, star hL.eigenvectorUnitary,
      Unitary.coe_mul_star_self _, Unitary.coe_star_mul_self _⟩, rfl⟩
  rw [Matrix.IsUnit.posDef_star_right_conjugate_iff hU, Matrix.posDef_diagonal_iff]
  intro i
  simpa using hφ i

private lemma cfc_inv_of_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {L : Matrix n n ℝ} (hL : L.IsHermitian) (φ : ℝ → ℝ)
    (hφ : ∀ i : n, φ (hL.eigenvalues i) ≠ 0) :
    (cfc φ L)⁻¹ = cfc (fun x ↦ (φ x)⁻¹) L := by
  have hsp : ∀ x ∈ spectrum ℝ L, φ x ≠ 0 := by
    intro x hx
    rw [hL.spectrum_real_eq_range_eigenvalues] at hx
    rcases hx with ⟨i, rfl⟩
    exact hφ i
  rw [Matrix.nonsing_inv_eq_ringInverse]
  exact (cfc_inv φ L hsp (contOn_spectrum L φ) hL.isSelfAdjoint).symm

/-- Factorization `1 + cfc scalarH L * L = cfc scalarG L` for symmetric `L`. -/
theorem one_add_cfc_scalarH_mul_eq_cfc_scalarG {n : Type*} [Fintype n] [DecidableEq n]
    {L : Matrix n n ℝ} (hL : L.IsSymm) :
    1 + cfc scalarH L * L = cfc scalarG L := by
  have hL' : IsSelfAdjoint L := Matrix.isHermitian_iff_isSymm.mpr hL
  have hid : cfc (fun x : ℝ ↦ x) L = L := cfc_id' ℝ L hL'
  have hmul : cfc scalarH L * L = cfc (fun x ↦ scalarH x * x) L := by
    nth_rw 2 [← hid]
    exact (cfc_mul scalarH (fun x : ℝ ↦ x) L (contOn_spectrum L _) (contOn_spectrum L _)).symm
  have hadd : (1 : Matrix n n ℝ) + cfc (fun x ↦ scalarH x * x) L =
      cfc (fun x ↦ 1 + scalarH x * x) L := by
    rw [← cfc_const_one ℝ L hL']
    exact (cfc_add (a := L) (fun _ : ℝ ↦ 1) (fun x ↦ scalarH x * x)
      (contOn_spectrum L _) (contOn_spectrum L _)).symm
  rw [hmul, hadd]
  exact cfc_congr fun x _ ↦ by rw [mul_comm, one_add_mul_scalarH]

/-- Positive definiteness of `1 + cfc scalarH L * L` for positive semidefinite `L`. -/
theorem one_add_cfc_scalarH_mul_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {L : Matrix n n ℝ} (hL : L.PosSemidef) :
    (1 + cfc scalarH L * L).PosDef := by
  rw [one_add_cfc_scalarH_mul_eq_cfc_scalarG (Matrix.isHermitian_iff_isSymm.mp hL.isHermitian)]
  exact cfc_posDef_of_pos hL.isHermitian fun i ↦ scalarG_pos_of_nonneg (hL.eigenvalues_nonneg i)

/-- Exact invariance of `algHxLoop` on `cfc scalarH L` for positive semidefinite `L`. -/
theorem algHxLoop_exact {n : Type*} [Fintype n] [DecidableEq n]
    {L : Matrix n n ℝ} (hL : L.PosSemidef) (k : ℕ) :
    algHxLoop (cfc scalarH L) L k = cfc scalarH ((4 ^ k : ℝ) • L) := by
  induction k generalizing L with
  | zero => simp
  | succ k ih =>
    have hL' : L.IsHermitian := hL.isHermitian
    have hSym : L.IsSymm := Matrix.isHermitian_iff_isSymm.mp hL'
    have hG_inv : (1 + cfc scalarH L * L)⁻¹ = cfc (fun x ↦ (scalarG x)⁻¹) L := by
      rw [one_add_cfc_scalarH_mul_eq_cfc_scalarG hSym]
      exact cfc_inv_of_ne_zero hL' scalarG fun i ↦
        (scalarG_pos_of_nonneg (hL.eigenvalues_nonneg i)).ne'
    have hstep : algHxStep (cfc scalarH L) L = cfc scalarH ((4 : ℝ) • L) := by
      rw [algHxStep_apply, hG_inv,
        ← cfc_add (a := L) scalarH (fun x ↦ (scalarG x)⁻¹)
          (contOn_spectrum L _) (contOn_spectrum L _),
        ← cfc_const_mul (1 / 4 : ℝ) (fun x ↦ scalarH x + (scalarG x)⁻¹) L (contOn_spectrum L _)]
      have hcongr : cfc (fun x ↦ (1 / 4 : ℝ) * (scalarH x + (scalarG x)⁻¹)) L =
          cfc (fun x ↦ scalarH (4 * x)) L := by
        refine cfc_congr fun x hx ↦ ?_
        rw [hL'.spectrum_real_eq_range_eigenvalues] at hx
        rcases hx with ⟨i, rfl⟩
        have hx0 : 0 ≤ 4 * hL'.eigenvalues i := by linarith [hL.eigenvalues_nonneg i]
        simpa [mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0)] using (scalarH_double hx0).symm
      rw [hcongr]
      exact cfc_comp_const_mul 4 scalarH L
        (hf := Set.Finite.continuousOn (Matrix.finite_real_spectrum.image _) scalarH)
        (ha := hL'.isSelfAdjoint)
    rw [algHxLoop_succ, hstep, ih (hL.smul (by norm_num)), smul_smul, pow_succ', mul_comm]

/-- Exact recovery `algHxLoop (cfc scalarH (4⁻ʲ • X)) (4⁻ʲ • X) j = cfc scalarH X`. -/
theorem algHx_exact_input {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.PosSemidef) (j : ℕ) :
    let L := ((4⁻¹ : ℝ) ^ j) • X
    algHxLoop (cfc scalarH L) L j = cfc scalarH X := by
  intro L
  rw [algHxLoop_exact (hX.smul (by positivity)) j]
  congr 1
  rw [smul_smul, ← mul_pow, mul_inv_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), one_pow, one_smul]

private noncomputable def scalarHxStep (h x : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (h + (1 + h * x)⁻¹)

private noncomputable def scalarHxLoop : ℝ → ℝ → ℕ → ℝ
  | h, _, 0 => h
  | h, x, k + 1 => scalarHxLoop (scalarHxStep h x) (4 * x) k

private lemma scalarHxLoop_succ_right (h x : ℝ) (m : ℕ) :
    scalarHxLoop h x (m + 1) = scalarHxStep (scalarHxLoop h x m) (4 ^ m * x) := by
  induction m generalizing h x with
  | zero => simp [scalarHxLoop]
  | succ m ih =>
    change scalarHxLoop (scalarHxStep h x) (4 * x) (m + 1) =
      scalarHxStep (scalarHxLoop (scalarHxStep h x) (4 * x) m) (4 ^ (m + 1) * x)
    rw [ih (scalarHxStep h x) (4 * x), pow_succ']
    ring_nf

private lemma sq_le_scalarG_sq {x : ℝ} (hx : 0 ≤ x) : x ≤ scalarG x ^ 2 := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · have hu_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    have hsh_lt_ch : Real.sinh (Real.sqrt x) < Real.cosh (Real.sqrt x) := by
      have hexp : 0 < Real.exp (-Real.sqrt x) := Real.exp_pos _
      rw [← Real.cosh_sub_sinh] at hexp
      linarith
    have hch_pos : 0 < Real.cosh (Real.sqrt x) := Real.cosh_pos _
    have htanh_pos : 0 < Real.tanh (Real.sqrt x) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr hu_pos) hch_pos
    have htanh_lt_one : Real.tanh (Real.sqrt x) < 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_lt_one hch_pos]
      exact hsh_lt_ch
    have hsqrt_le : Real.sqrt x ≤ scalarG x := by
      rw [scalarG_of_pos hx_pos]
      exact (le_div_iff₀ htanh_pos).mpr (mul_le_of_le_one_right hu_pos.le htanh_lt_one.le)
    simpa [Real.sq_sqrt hx] using pow_le_pow_left₀ hu_pos.le hsqrt_le 2

private lemma abs_scalarHxLoop_sub_scalarH_le {r ε₀ x₀ : ℝ}
    (hrε : r * ε₀ ≤ 1 / 2) (hx₀ : 0 ≤ x₀) (hx₀_le : x₀ ≤ r)
    (hinit : |hornerH4 x₀ - scalarH x₀| ≤ ε₀) (k : ℕ) :
    |scalarHxLoop (hornerH4 x₀) x₀ k - scalarH (4 ^ k * x₀)| ≤ (1 / 4 : ℝ) ^ k * ε₀ := by
  have hε0 : 0 ≤ ε₀ := (abs_nonneg _).trans hinit
  induction k with
  | zero => simpa [scalarHxLoop] using hinit
  | succ k ih =>
    let xk : ℝ := 4 ^ k * x₀
    let hk : ℝ := scalarHxLoop (hornerH4 x₀) x₀ k
    let hstar : ℝ := scalarH xk
    let gk : ℝ := 1 + hk * xk
    let gstar : ℝ := scalarG xk
    have hxk_nonneg : 0 ≤ xk := by positivity
    have hgstar_ge_one : 1 ≤ gstar := one_le_scalarG_of_nonneg hxk_nonneg
    have hgstar_pos : 0 < gstar := lt_of_lt_of_le zero_lt_one hgstar_ge_one
    have hg_eq : gstar = 1 + hstar * xk := by
      dsimp only [gstar, hstar]
      rw [← one_add_mul_scalarH xk, mul_comm]
    have hg_diff : |gk - gstar| ≤ 1 / 2 := by
      have hdiff_eq : gk - gstar = xk * (hk - hstar) := by
        dsimp only [gk]
        rw [hg_eq]
        ring
      rw [hdiff_eq, abs_mul, abs_of_nonneg hxk_nonneg]
      calc
        xk * |hk - hstar| ≤ (4 ^ k * x₀) * ((1 / 4 : ℝ) ^ k * ε₀) := by gcongr
        _ = ((4 : ℝ) ^ k * (1 / 4 : ℝ) ^ k) * (x₀ * ε₀) := by ring
        _ = x₀ * ε₀ := by
            rw [← mul_pow, mul_one_div_cancel (by norm_num : (4 : ℝ) ≠ 0), one_pow, one_mul]
        _ ≤ r * ε₀ := by gcongr
        _ ≤ 1 / 2 := hrε
    have hgk_ge_half_gstar : (1 / 2 : ℝ) * gstar ≤ gk := by
      have h1 : gstar - gk ≤ 1 / 2 :=
        (le_abs_self _).trans (by simpa [abs_sub_comm] using hg_diff)
      linarith
    have hgk_pos : 0 < gk := lt_of_lt_of_le (by positivity) hgk_ge_half_gstar
    have hratio_nonneg : 0 ≤ xk / (gk * gstar) := by positivity
    have hratio_le_two : xk / (gk * gstar) ≤ 2 := by
      have hden_ge : (1 / 2 : ℝ) * gstar ^ 2 ≤ gk * gstar := by
        nlinarith [hgk_ge_half_gstar, hgstar_pos]
      have hsq_le : xk ≤ gstar ^ 2 := sq_le_scalarG_sq hxk_nonneg
      rw [div_le_iff₀ (mul_pos hgk_pos hgstar_pos)]
      linarith
    have hfactor : |1 - xk / (gk * gstar)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hnext_star : scalarH (4 ^ (k + 1) * x₀) = (1 / 4 : ℝ) * (hstar + gstar⁻¹) := by
      rw [show (4 : ℝ) ^ (k + 1) * x₀ = 4 * xk by simp only [xk, pow_succ']; ring]
      simpa [mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0)] using
        scalarH_double (by positivity : 0 ≤ 4 * xk)
    have hdiff_step : scalarHxLoop (hornerH4 x₀) x₀ (k + 1) - scalarH (4 ^ (k + 1) * x₀) =
        (1 / 4 : ℝ) * (1 - xk / (gk * gstar)) * (hk - hstar) := by
      rw [scalarHxLoop_succ_right, scalarHxStep, hnext_star]
      change (1 / 4 : ℝ) * (hk + gk⁻¹) - (1 / 4 : ℝ) * (hstar + gstar⁻¹) = _
      have hg_diff2 : gstar - gk = -(xk * (hk - hstar)) := by
        dsimp only [gk]
        rw [hg_eq]
        ring
      rw [show (1 / 4 : ℝ) * (hk + gk⁻¹) - (1 / 4 : ℝ) * (hstar + gstar⁻¹) =
        (1 / 4 : ℝ) * ((hk - hstar) + (gstar - gk) / (gk * gstar)) by
          field_simp [hgk_pos.ne', hgstar_pos.ne']; ring, hg_diff2]
      field_simp [hgk_pos.ne', hgstar_pos.ne']
      ring
    rw [hdiff_step, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 4)]
    calc
      (1 / 4 : ℝ) * |1 - xk / (gk * gstar)| * |hk - hstar|
          ≤ (1 / 4 : ℝ) * 1 * ((1 / 4 : ℝ) ^ k * ε₀) := by gcongr
      _ = (1 / 4 : ℝ) ^ (k + 1) * ε₀ := by rw [mul_one, ← mul_assoc, ← pow_succ']

private lemma half_le_one_add_scalarHxLoop_mul {r ε₀ x₀ : ℝ}
    (hrε : r * ε₀ ≤ 1 / 2) (hx₀ : 0 ≤ x₀) (hx₀_le : x₀ ≤ r)
    (hinit : |hornerH4 x₀ - scalarH x₀| ≤ ε₀) (k : ℕ) :
    (1 / 2 : ℝ) ≤ 1 + scalarHxLoop (hornerH4 x₀) x₀ k * (4 ^ k * x₀) := by
  have hε0 : 0 ≤ ε₀ := (abs_nonneg _).trans hinit
  have h1 := abs_scalarHxLoop_sub_scalarH_le hrε hx₀ hx₀_le hinit k
  have hxk_nonneg : 0 ≤ 4 ^ k * x₀ := by positivity
  have hg_ge_one : 1 ≤ scalarG (4 ^ k * x₀) := one_le_scalarG_of_nonneg hxk_nonneg
  have hg_eq : scalarG (4 ^ k * x₀) = 1 + scalarH (4 ^ k * x₀) * (4 ^ k * x₀) := by
    rw [← one_add_mul_scalarH (4 ^ k * x₀), mul_comm]
  have hdiff : scalarG (4 ^ k * x₀) - (1 + scalarHxLoop (hornerH4 x₀) x₀ k * (4 ^ k * x₀)) =
      (4 ^ k * x₀) * (scalarH (4 ^ k * x₀) - scalarHxLoop (hornerH4 x₀) x₀ k) := by
    rw [hg_eq]
    ring
  have hle : scalarG (4 ^ k * x₀) - (1 + scalarHxLoop (hornerH4 x₀) x₀ k * (4 ^ k * x₀)) ≤
      1 / 2 := by
    rw [hdiff]
    calc
      (4 ^ k * x₀) * (scalarH (4 ^ k * x₀) - scalarHxLoop (hornerH4 x₀) x₀ k)
          ≤ (4 ^ k * x₀) * |scalarH (4 ^ k * x₀) - scalarHxLoop (hornerH4 x₀) x₀ k| := by
            gcongr; exact le_abs_self _
      _ ≤ (4 ^ k * x₀) * ((1 / 4 : ℝ) ^ k * ε₀) := by
            gcongr; simpa [abs_sub_comm] using h1
      _ = ((4 : ℝ) ^ k * (1 / 4 : ℝ) ^ k) * (x₀ * ε₀) := by ring
      _ = x₀ * ε₀ := by
            rw [← mul_pow, mul_one_div_cancel (by norm_num : (4 : ℝ) ≠ 0), one_pow, one_mul]
      _ ≤ r * ε₀ := by gcongr
      _ ≤ 1 / 2 := hrε
  linarith

private lemma algHxLoop_cfc_eq {n : Type*} [Fintype n] [DecidableEq n]
    {L : Matrix n n ℝ} (hL : L.IsHermitian) :
    ∀ (k : ℕ) (φ : ℝ → ℝ) (c : ℝ),
      (∀ m < k, ∀ i : n,
        1 + scalarHxLoop (φ (hL.eigenvalues i)) (c * hL.eigenvalues i) m *
          (4 ^ m * (c * hL.eigenvalues i)) ≠ 0) →
      algHxLoop (cfc φ L) (c • L) k = cfc (fun x ↦ scalarHxLoop (φ x) (c * x) k) L := by
  intro k
  induction k with
  | zero => intro φ c _; simp [scalarHxLoop]
  | succ k ih =>
    intro φ c hne
    have hstep_ne : ∀ i : n, 1 + φ (hL.eigenvalues i) * (c * hL.eigenvalues i) ≠ 0 := fun i ↦ by
      simpa [scalarHxLoop] using hne 0 (Nat.zero_lt_succ k) i
    have hcL : c • L = cfc (fun x ↦ c * x) L :=
      (cfc_const_mul_id c L (ha := hL.isSelfAdjoint)).symm
    have hmul : 1 + cfc φ L * (c • L) = cfc (fun x ↦ 1 + φ x * (c * x)) L := by
      conv_lhs =>
        rw [hcL, ← cfc_const_one ℝ L hL.isSelfAdjoint,
          ← cfc_mul φ (fun x ↦ c * x) L (contOn_spectrum L _) (contOn_spectrum L _),
          ← cfc_add (a := L) (fun _ : ℝ ↦ 1) (fun x ↦ φ x * (c * x))
            (contOn_spectrum L _) (contOn_spectrum L _)]
    have hinv : (1 + cfc φ L * (c • L))⁻¹ = cfc (fun x ↦ (1 + φ x * (c * x))⁻¹) L := by
      rw [hmul]
      exact cfc_inv_of_ne_zero hL (fun x ↦ 1 + φ x * (c * x)) hstep_ne
    have hstep_cfc : algHxStep (cfc φ L) (c • L) =
        cfc (fun x ↦ scalarHxStep (φ x) (c * x)) L := by
      rw [algHxStep_apply, hinv,
        ← cfc_add (a := L) φ (fun x ↦ (1 + φ x * (c * x))⁻¹)
          (contOn_spectrum L _) (contOn_spectrum L _),
        ← cfc_const_mul (1 / 4 : ℝ) (fun x ↦ φ x + (1 + φ x * (c * x))⁻¹) L (contOn_spectrum L _)]
      rfl
    have hrec : algHxLoop (cfc (fun x ↦ scalarHxStep (φ x) (c * x)) L) ((4 * c) • L) k =
        cfc (fun x ↦ scalarHxLoop (scalarHxStep (φ x) (c * x)) (4 * (c * x)) k) L := by
      have hne' : ∀ m < k, ∀ i : n,
          1 + scalarHxLoop (scalarHxStep (φ (hL.eigenvalues i)) (c * hL.eigenvalues i))
              (4 * c * hL.eigenvalues i) m * (4 ^ m * (4 * c * hL.eigenvalues i)) ≠ 0 := by
        intro m hm i
        simpa [scalarHxLoop, pow_succ', mul_assoc, mul_left_comm] using
          hne (m + 1) (Nat.succ_lt_succ hm) i
      simpa [mul_assoc] using ih (fun x ↦ scalarHxStep (φ x) (c * x)) (4 * c) hne'
    rw [algHxLoop_succ, hstep_cfc, smul_smul, hrec]
    rfl

private lemma algHxLoop_horner_cfc_eq {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.PosSemidef) (j : ℕ) {r ε₀ : ℝ} (hrε : r * ε₀ ≤ 1 / 2)
    (hbound : ∀ i : n, hX.1.eigenvalues i / 4 ^ j ≤ r)
    (hinit : ∀ i : n,
      |hornerH4 (((4⁻¹ : ℝ) ^ j) * hX.1.eigenvalues i) -
        scalarH (((4⁻¹ : ℝ) ^ j) * hX.1.eigenvalues i)| ≤ ε₀)
    (m : ℕ) :
    let c := (4⁻¹ : ℝ) ^ j
    algHxLoop (hornerH4Mat (c • X)) (c • X) m =
      cfc (fun x ↦ scalarHxLoop (hornerH4 (c * x)) (c * x) m) X := by
  intro c
  have hX' : X.IsHermitian := hX.isHermitian
  have hinit_mat : hornerH4Mat (c • X) = cfc (fun x ↦ hornerH4 (c * x)) X := by
    rw [hornerH4Mat_eq_cfc ((Matrix.isHermitian_iff_isSymm.mp hX').smul c)]
    exact (cfc_comp_const_mul c hornerH4 X
      (hf := Set.Finite.continuousOn (Matrix.finite_real_spectrum.image _) hornerH4)
      (ha := hX'.isSelfAdjoint)).symm
  rw [hinit_mat]
  refine algHxLoop_cfc_eq hX' m (fun x ↦ hornerH4 (c * x)) c fun s _ i ↦ ?_
  have hx0_le : c * hX'.eigenvalues i ≤ r := by
    simpa [c, div_eq_mul_inv, inv_pow, mul_comm] using hbound i
  linarith [half_le_one_add_scalarHxLoop_mul hrε
    (mul_nonneg (by positivity) (hX.eigenvalues_nonneg i)) hx0_le (hinit i) s]

private lemma algHx_intermediate_posDef_aux {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.PosSemidef) (j : ℕ) {r ε₀ : ℝ} (hrε : r * ε₀ ≤ 1 / 2)
    (hbound : ∀ i : n, hX.1.eigenvalues i / 4 ^ j ≤ r)
    (hinit : ∀ i : n,
      |hornerH4 (((4⁻¹ : ℝ) ^ j) * hX.1.eigenvalues i) -
        scalarH (((4⁻¹ : ℝ) ^ j) * hX.1.eigenvalues i)| ≤ ε₀)
    (m : ℕ) :
    let L := ((4⁻¹ : ℝ) ^ j) • X
    (1 + algHxLoop (hornerH4Mat L) L m * ((4 ^ m : ℝ) • L)).PosDef := by
  intro L
  let c : ℝ := (4⁻¹ : ℝ) ^ j
  have hX' : X.IsHermitian := hX.isHermitian
  have hH := algHxLoop_horner_cfc_eq hX j hrε hbound hinit m
  have hL_cfc : (4 ^ m : ℝ) • L = cfc (fun x ↦ 4 ^ m * (c * x)) X := by
    change (4 ^ m : ℝ) • (c • X) = _
    rw [smul_smul, ← cfc_const_mul_id (4 ^ m * c) X (ha := hX'.isSelfAdjoint)]
    exact cfc_congr fun x _ ↦ by ring
  have hG : 1 + algHxLoop (hornerH4Mat L) L m * ((4 ^ m : ℝ) • L) =
      cfc (fun x ↦ 1 + scalarHxLoop (hornerH4 (c * x)) (c * x) m * (4 ^ m * (c * x))) X := by
    rw [hH, hL_cfc, ← cfc_const_one ℝ X hX'.isSelfAdjoint,
      ← cfc_mul (fun x ↦ scalarHxLoop (hornerH4 (c * x)) (c * x) m)
        (fun x ↦ 4 ^ m * (c * x)) X (contOn_spectrum X _) (contOn_spectrum X _),
      ← cfc_add (a := X) (fun _ : ℝ ↦ 1) _ (contOn_spectrum X _) (contOn_spectrum X _)]
  rw [hG]
  refine cfc_posDef_of_pos hX' fun i ↦ ?_
  have hx0_le : c * hX'.eigenvalues i ≤ r := by
    simpa [c, div_eq_mul_inv, inv_pow, mul_comm] using hbound i
  linarith [half_le_one_add_scalarHxLoop_mul hrε
    (mul_nonneg (by positivity) (hX.eigenvalues_nonneg i)) hx0_le (hinit i) m]

/-- Every intermediate matrix `1 + H_m * L_m` in `algHx X j` is positive definite when all
scaled eigenvalues satisfy `λ_i / 4^j ≤ 1 / 64`. -/
theorem algHx_intermediate_posDef_of_inv_64 {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.PosSemidef) (j : ℕ)
    (hbound : ∀ i : n, hX.1.eigenvalues i / 4 ^ j ≤ 1 / 64) (m : ℕ) :
    let L := ((4⁻¹ : ℝ) ^ j) • X
    (1 + algHxLoop (hornerH4Mat L) L m * ((4 ^ m : ℝ) • L)).PosDef := by
  refine algHx_intermediate_posDef_aux hX j (r := 1 / 64) (ε₀ := 1 / 10 ^ 14)
    (by norm_num) hbound (fun i ↦ ?_) m
  have hx_abs : |((4⁻¹ : ℝ) ^ j) * hX.1.eigenvalues i| ≤ 1 / 64 := by
    rw [abs_of_nonneg (mul_nonneg (by positivity) (hX.eigenvalues_nonneg i))]
    simpa [div_eq_mul_inv, inv_pow, mul_comm] using hbound i
  simpa [abs_sub_comm] using abs_scalarH_sub_hornerH4_le_of_abs_le_inv_64 hx_abs

/-- Every intermediate matrix `1 + H_m * L_m` in `algHx X j` is positive definite when all
scaled eigenvalues satisfy `λ_i / 4^j ≤ 1 / 256`. -/
theorem algHx_intermediate_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.PosSemidef) (j : ℕ)
    (hbound : ∀ i : n, hX.1.eigenvalues i / 4 ^ j ≤ 1 / 256) (m : ℕ) :
    let L := ((4⁻¹ : ℝ) ^ j) • X
    (1 + algHxLoop (hornerH4Mat L) L m * ((4 ^ m : ℝ) • L)).PosDef :=
  algHx_intermediate_posDef_of_inv_64 hX j (fun i ↦ (hbound i).trans (by norm_num)) m

end HornerAndExact

/-! ### 3. Frobenius-Norm Error Analysis and `std::ilogb` Scaling Threshold -/

section FrobeniusAnalysis

open scoped Matrix.Norms.Frobenius

private lemma frobNorm_sq_cfc {n : Type*} [Fintype n] [DecidableEq n]
    {L : Matrix n n ℝ} (hL : L.IsHermitian) (φ : ℝ → ℝ) :
    ‖cfc φ L‖ ^ 2 = ∑ i : n, φ (hL.eigenvalues i) ^ 2 := by
  let M : Matrix n n ℝ := cfc φ L
  let U : Matrix n n ℝ := hL.eigenvectorUnitary
  let D : Matrix n n ℝ := Matrix.diagonal (fun i ↦ φ (hL.eigenvalues i))
  have hM_eq : M = U * D * Uᵀ := by
    change cfc φ L = _
    rw [hL.cfc_eq φ, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    rfl
  have hUtU : Uᵀ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hL.eigenvectorUnitary
  have hMT : Mᵀ = M := by
    rw [hM_eq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hM_sq : Mᵀ * M = U * (D * D) * Uᵀ := by
    rw [hMT, hM_eq]
    calc
      (U * D * Uᵀ) * (U * D * Uᵀ)
          = U * D * ((Uᵀ * U) * D) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * Uᵀ := by rw [hUtU, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, hM_sq,
    Matrix.trace_mul_comm (U * (D * D)) Uᵀ, ← Matrix.mul_assoc Uᵀ U, hUtU, Matrix.one_mul,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [sq]

/-- Each squared eigenvalue of a symmetric matrix is bounded by its squared Frobenius norm. -/
theorem sq_eigenvalues_le_frobNorm_sq {n : Type*} [Fintype n] [DecidableEq n]
    {L : Matrix n n ℝ} (hL : L.IsSymm) (i : n) :
    (Matrix.isHermitian_iff_isSymm.mpr hL).eigenvalues i ^ 2 ≤ ‖L‖ ^ 2 := by
  have hL' : L.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hL
  have hnorm := frobNorm_sq_cfc hL' (fun x : ℝ ↦ x)
  rw [cfc_id' ℝ L hL'.isSelfAdjoint] at hnorm
  rw [hnorm]
  exact Finset.single_le_sum (f := fun j ↦ hL'.eigenvalues j ^ 2)
    (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-- Every eigenvalue of a symmetric (in particular positive semidefinite) matrix is bounded in
absolute value by the Frobenius norm `‖L‖`. -/
theorem eigenvalues_posSemidef_le_frobNorm {n : Type*} [Fintype n] [DecidableEq n]
    {L : Matrix n n ℝ} (hL : L.IsSymm) (i : n) :
    |(Matrix.isHermitian_iff_isSymm.mpr hL).eigenvalues i| ≤ ‖L‖ := by
  have hsq := sq_eigenvalues_le_frobNorm_sq hL i
  rw [← sq_abs] at hsq
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg L)).mp hsq

private lemma algHx_frobNorm_sub_cfc_le_aux {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.PosSemidef) (j : ℕ) {r ε₀ : ℝ}
    (hε0 : 0 ≤ ε₀) (hrε : r * ε₀ ≤ 1 / 2)
    (hnorm : ‖((4⁻¹ : ℝ) ^ j) • X‖ ≤ r)
    (hinit : ∀ x : ℝ, |x| ≤ r → |hornerH4 x - scalarH x| ≤ ε₀) :
    ‖algHx X j - cfc scalarH X‖ ≤
      Real.sqrt (Fintype.card n) * ((1 / 4 : ℝ) ^ j * ε₀) := by
  let c : ℝ := (4⁻¹ : ℝ) ^ j
  have hX' : X.IsHermitian := hX.isHermitian
  have hSym : X.IsSymm := Matrix.isHermitian_iff_isSymm.mp hX'
  have hbound : ∀ i : n, hX'.eigenvalues i / 4 ^ j ≤ r := fun i ↦ by
    have hsmul : ‖c • X‖ = c * ‖X‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      hX'.eigenvalues i / 4 ^ j = c * hX'.eigenvalues i := by
          simp [c, div_eq_mul_inv, inv_pow, mul_comm]
      _ ≤ c * ‖X‖ := by
          gcongr
          exact (le_abs_self _).trans (eigenvalues_posSemidef_le_frobNorm hSym i)
      _ = ‖c • X‖ := hsmul.symm
      _ ≤ r := hnorm
  have hinit_eig : ∀ i : n, |hornerH4 (c * hX'.eigenvalues i) -
      scalarH (c * hX'.eigenvalues i)| ≤ ε₀ := fun i ↦ by
    apply hinit
    rw [abs_of_nonneg (mul_nonneg (by positivity) (hX.eigenvalues_nonneg i))]
    simpa [c, div_eq_mul_inv, inv_pow, mul_comm] using hbound i
  have hsub : algHx X j - cfc scalarH X =
      cfc (fun x ↦ scalarHxLoop (hornerH4 (c * x)) (c * x) j - scalarH x) X := by
    rw [algHx_apply, algHxLoop_horner_cfc_eq hX j hrε hbound hinit_eig j,
      ← cfc_sub (fun x ↦ scalarHxLoop (hornerH4 (c * x)) (c * x) j) scalarH X
        (contOn_spectrum X _) (contOn_spectrum X _)]
  have hnorm_sq : ‖algHx X j - cfc scalarH X‖ ^ 2 ≤
      (Fintype.card n : ℝ) * ((1 / 4 : ℝ) ^ j * ε₀) ^ 2 := by
    rw [hsub, frobNorm_sq_cfc hX']
    calc
      ∑ i : n, (scalarHxLoop (hornerH4 (c * hX'.eigenvalues i))
            (c * hX'.eigenvalues i) j - scalarH (hX'.eigenvalues i)) ^ 2
          ≤ ∑ _i : n, ((1 / 4 : ℝ) ^ j * ε₀) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hx0_le : c * hX'.eigenvalues i ≤ r := by
              simpa [c, div_eq_mul_inv, inv_pow, mul_comm] using hbound i
            have herr := abs_scalarHxLoop_sub_scalarH_le hrε
              (mul_nonneg (by positivity) (hX.eigenvalues_nonneg i)) hx0_le (hinit_eig i) j
            have h4 : 4 ^ j * (c * hX'.eigenvalues i) = hX'.eigenvalues i := by
              simp only [c]
              rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (4 : ℝ) ≠ 0),
                one_pow, one_mul]
            rw [h4] at herr
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) herr 2
      _ = (Fintype.card n : ℝ) * ((1 / 4 : ℝ) ^ j * ε₀) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
  calc
    ‖algHx X j - cfc scalarH X‖ = Real.sqrt (‖algHx X j - cfc scalarH X‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((Fintype.card n : ℝ) * ((1 / 4 : ℝ) ^ j * ε₀) ^ 2) :=
        Real.sqrt_le_sqrt hnorm_sq
    _ = Real.sqrt (Fintype.card n) * ((1 / 4 : ℝ) ^ j * ε₀) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)]

/-- Frobenius-norm error bound for `algHx X j` on positive semidefinite matrices once
`‖4⁻ʲ • X‖ ≤ 1 / 256`. -/
theorem algHx_frobNorm_sub_cfc_le {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.PosSemidef) (j : ℕ)
    (hnorm : ‖((4⁻¹ : ℝ) ^ j) • X‖ ≤ 1 / 256) :
    ‖algHx X j - cfc scalarH X‖ ≤
      Real.sqrt (Fintype.card n) * ((1 / 4 : ℝ) ^ j * (1 / 10 ^ 16)) :=
  algHx_frobNorm_sub_cfc_le_aux hX j (by positivity) (by norm_num) hnorm fun _ hx ↦ by
    simpa [abs_sub_comm] using abs_scalarH_sub_hornerH4_le_of_abs_le_inv_256 hx

/-- Frobenius-norm error bound for `algHx X j` on positive semidefinite matrices once
`‖4⁻ʲ • X‖ ≤ 1 / 64`. -/
theorem algHx_frobNorm_sub_cfc_le_of_inv_64 {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.PosSemidef) (j : ℕ)
    (hnorm : ‖((4⁻¹ : ℝ) ^ j) • X‖ ≤ 1 / 64) :
    ‖algHx X j - cfc scalarH X‖ ≤
      Real.sqrt (Fintype.card n) * ((1 / 4 : ℝ) ^ j * (1 / 10 ^ 14)) :=
  algHx_frobNorm_sub_cfc_le_aux hX j (by positivity) (by norm_num) hnorm fun _ hx ↦ by
    simpa [abs_sub_comm] using abs_scalarH_sub_hornerH4_le_of_abs_le_inv_64 hx

/-- Scaling step count `max(0, j₀ + std::ilogb(‖X‖_F^2) / 4)` using C++ truncating integer
division (`Int.tdiv`, `main.tex:556`). -/
noncomputable def algHxScaleSteps {n : Type*} [Fintype n] (j₀ : ℤ) (X : Matrix n n ℝ) : ℕ :=
  if ‖X‖ = 0 then 0 else Int.toNat (max 0 (j₀ + (Int.log 2 (‖X‖ ^ 2)).tdiv 4))

/-- Unapplied definitional unfolding of `algHxScaleSteps`. -/
theorem algHxScaleSteps_def {n : Type*} [Fintype n] :
    (algHxScaleSteps : ℤ → Matrix n n ℝ → ℕ) = fun j₀ X ↦
      if ‖X‖ = 0 then 0 else Int.toNat (max 0 (j₀ + (Int.log 2 (‖X‖ ^ 2)).tdiv 4)) := by
  rfl

/-- Pointwise formula for `algHxScaleSteps`. -/
@[simp]
theorem algHxScaleSteps_apply {n : Type*} [Fintype n] (j₀ : ℤ) (X : Matrix n n ℝ) :
    algHxScaleSteps j₀ X =
      if ‖X‖ = 0 then 0 else Int.toNat (max 0 (j₀ + (Int.log 2 (‖X‖ ^ 2)).tdiv 4)) := by
  rfl

/-- Zero matrix requires zero scaling steps. -/
theorem algHxScaleSteps_zero {n : Type*} [Fintype n] (j₀ : ℤ) :
    algHxScaleSteps j₀ (0 : Matrix n n ℝ) = 0 := by
  simp [algHxScaleSteps_apply]

private lemma frobNorm_scaled_sq_lt_zpow {n : Type*} [Fintype n]
    {X : Matrix n n ℝ} (hX : ‖X‖ ≠ 0) (j : ℕ) {e : ℤ}
    (he : Int.log 2 (‖X‖ ^ 2) + 1 - 4 * (j : ℤ) ≤ e) :
    ‖((4⁻¹ : ℝ) ^ j) • X‖ ^ 2 < ((2 : ℝ) ^ e) := by
  have hX_pos : 0 < ‖X‖ := lt_of_le_of_ne (norm_nonneg X) (Ne.symm hX)
  have hk_lt : ‖X‖ ^ 2 < (2 : ℝ) ^ (Int.log 2 (‖X‖ ^ 2) + 1) :=
    Int.lt_zpow_succ_log_self (R := ℝ) (by decide : 1 < 2) (‖X‖ ^ 2)
  have hsmul : ‖((4⁻¹ : ℝ) ^ j) • X‖ ^ 2 = (2 : ℝ) ^ (-(4 * (j : ℤ))) * ‖X‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow, ← pow_mul,
      mul_comm j 2]
    have h4inv : ((4⁻¹ : ℝ) ^ (2 * j)) = (2 : ℝ) ^ (-(4 * (j : ℤ))) := by
      rw [inv_pow, ← zpow_natCast, ← _root_.zpow_neg,
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← _root_.zpow_mul]
      congr 1
      push_cast
      ring
    rw [h4inv]
  rw [hsmul]
  calc
    (2 : ℝ) ^ (-(4 * (j : ℤ))) * ‖X‖ ^ 2
        < (2 : ℝ) ^ (-(4 * (j : ℤ))) * (2 : ℝ) ^ (Int.log 2 (‖X‖ ^ 2) + 1) := by gcongr
    _ = (2 : ℝ) ^ (Int.log 2 (‖X‖ ^ 2) + 1 - 4 * (j : ℤ)) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1
          ring
    _ ≤ (2 : ℝ) ^ e := _root_.zpow_le_zpow_right₀ (by norm_num) he

/-- General Frobenius norm contraction for `algHxScaleSteps j₀ X` on nonzero `X`. -/
theorem algHxScaleSteps_frobNorm_lt_zpow {n : Type*} [Fintype n] (j₀ : ℤ)
    {X : Matrix n n ℝ} (hX : ‖X‖ ≠ 0) :
    let j := algHxScaleSteps j₀ X
    ‖((4⁻¹ : ℝ) ^ j) • X‖ < (2 : ℝ) ^ (2 - 2 * j₀) := by
  intro j
  set k : ℤ := Int.log 2 (‖X‖ ^ 2)
  have hk_ub : k ≤ 4 * (k.tdiv 4) + 3 := by
    rw [Int.tdiv_eq_ediv, show (4 : ℤ).sign = 1 by rfl]
    split_ifs <;> omega
  have hj_eq : j = Int.toNat (max 0 (j₀ + k.tdiv 4)) := by
    simp [j, algHxScaleSteps_apply, hX, k]
  have h4j_ge : k + 1 - 4 * (j : ℤ) ≤ 4 - 4 * j₀ := by
    rw [hj_eq]
    rcases le_total 0 (j₀ + k.tdiv 4) with hpos | hneg
    · rw [max_eq_right hpos, Int.toNat_of_nonneg hpos]
      omega
    · rw [max_eq_left hneg]
      simp only [Int.toNat_zero, Int.ofNat_zero, mul_zero, sub_zero]
      omega
  have hrhs : ((2 : ℝ) ^ (2 - 2 * j₀)) ^ 2 = (2 : ℝ) ^ (4 - 4 * j₀) := by
    rw [← zpow_natCast, ← _root_.zpow_mul]
    congr 1
    ring
  have hsq_lt : ‖((4⁻¹ : ℝ) ^ j) • X‖ ^ 2 < ((2 : ℝ) ^ (2 - 2 * j₀)) ^ 2 :=
    (frobNorm_scaled_sq_lt_zpow hX j h4j_ge).trans_eq hrhs.symm
  exact (sq_lt_sq₀ (norm_nonneg _) (_root_.zpow_pos (by norm_num) _).le).mp hsq_lt

/-- For `j = algHxScaleSteps 4 X` on nonzero `X`, `‖4⁻ʲ • X‖ < 1 / 64` (and `‖4⁻ʲ • X‖ < 3 / 512`
whenever `j < 4`). -/
theorem algHxScaleSteps_frobNorm_lt {n : Type*} [Fintype n]
    {X : Matrix n n ℝ} (hX : ‖X‖ ≠ 0) :
    let j := algHxScaleSteps 4 X
    ‖((4⁻¹ : ℝ) ^ j) • X‖ < 1 / 64 ∧ (j < 4 → ‖((4⁻¹ : ℝ) ^ j) • X‖ < 3 / 512) := by
  intro j
  refine ⟨(algHxScaleSteps_frobNorm_lt_zpow 4 hX).trans_eq (by norm_num), fun hj_lt ↦ ?_⟩
  set k : ℤ := Int.log 2 (‖X‖ ^ 2)
  have hj_eq : j = Int.toNat (max 0 (4 + k.tdiv 4)) := by
    simp [j, algHxScaleSteps_apply, hX, k]
  have hk_neg_lb : k.tdiv 4 < 0 → k ≤ 4 * (k.tdiv 4) := by
    rw [Int.tdiv_eq_ediv, show (4 : ℤ).sign = 1 by rfl]
    split_ifs <;> omega
  have h4j_ge : k + 1 - 4 * (j : ℤ) ≤ -15 := by
    rw [hj_eq] at hj_lt ⊢
    have hmax_lt : max 0 (4 + k.tdiv 4) < 4 := by omega
    have ht_neg : k.tdiv 4 < 0 := by omega
    have hk_le := hk_neg_lb ht_neg
    rcases le_total 0 (4 + k.tdiv 4) with hpos | hneg
    · rw [max_eq_right hpos, Int.toNat_of_nonneg hpos]
      omega
    · rw [max_eq_left hneg]
      simp only [Int.toNat_zero, Int.ofNat_zero, mul_zero, sub_zero]
      omega
  have hsq_lt : ‖((4⁻¹ : ℝ) ^ j) • X‖ ^ 2 < (3 / 512 : ℝ) ^ 2 :=
    lt_trans (frobNorm_scaled_sq_lt_zpow hX j h4j_ge) (by norm_num)
  exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp hsq_lt

/-- Exact Algorithm 2 well-posedness and `10⁻¹⁶` Frobenius-norm error bound at `j₀ = 4`
(`j = algHxScaleSteps 4 X`) for every positive semidefinite matrix `X` (`main.tex:556, 585`):
for `j < 4`, `‖4⁻ʲ • X‖ < 3/512` gives `≤ 10⁻¹⁶` directly; for `4 ≤ j`, `‖4⁻ʲ • X‖ < 1/64`
gives initial error `≤ 10⁻¹⁴` and `j` squarings contract by `(1 / 4)^j ≤ (1 / 4)^4 / 10¹⁴ < 10⁻¹⁶`.
-/
theorem algHx_scaleSteps_four_error {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.PosSemidef) :
    let j := algHxScaleSteps 4 X
    (∀ m : ℕ, (1 + algHxLoop (hornerH4Mat (((4⁻¹ : ℝ) ^ j) • X))
        (((4⁻¹ : ℝ) ^ j) • X) m * ((4 ^ m : ℝ) • (((4⁻¹ : ℝ) ^ j) • X))).PosDef) ∧
      ‖algHx X j - cfc scalarH X‖ ≤
        Real.sqrt (Fintype.card n) * ((1 / 4 : ℝ) ^ (j - 4) * (1 / 10 ^ 16)) := by
  intro j
  have hnorm_64 : ‖((4⁻¹ : ℝ) ^ j) • X‖ ≤ 1 / 64 := by
    by_cases hX0 : ‖X‖ = 0
    · rw [norm_eq_zero.mp hX0, smul_zero, norm_zero]
      norm_num
    · exact (algHxScaleSteps_frobNorm_lt hX0).1.le
  have hSym : X.IsSymm := Matrix.isHermitian_iff_isSymm.mp hX.isHermitian
  have heig : ∀ i : n, hX.1.eigenvalues i / 4 ^ j ≤ 1 / 64 := fun i ↦ by
    have hsmul : ‖((4⁻¹ : ℝ) ^ j) • X‖ = ((4⁻¹ : ℝ) ^ j) * ‖X‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      hX.1.eigenvalues i / 4 ^ j = ((4⁻¹ : ℝ) ^ j) * hX.1.eigenvalues i := by
          simp [div_eq_mul_inv, inv_pow, mul_comm]
      _ ≤ ((4⁻¹ : ℝ) ^ j) * ‖X‖ := by
          gcongr
          exact (le_abs_self _).trans (eigenvalues_posSemidef_le_frobNorm hSym i)
      _ = ‖((4⁻¹ : ℝ) ^ j) • X‖ := hsmul.symm
      _ ≤ 1 / 64 := hnorm_64
  refine ⟨fun m ↦ algHx_intermediate_posDef_of_inv_64 hX j heig m, ?_⟩
  by_cases hj4 : j < 4
  · have hnorm_3 : ‖((4⁻¹ : ℝ) ^ j) • X‖ ≤ 3 / 512 := by
      by_cases hX0 : ‖X‖ = 0
      · rw [norm_eq_zero.mp hX0, smul_zero, norm_zero]
        norm_num
      · exact ((algHxScaleSteps_frobNorm_lt hX0).2 hj4).le
    have herr := algHx_frobNorm_sub_cfc_le_aux hX j (r := 3 / 512) (ε₀ := 1 / 10 ^ 16)
      (by positivity) (by norm_num) hnorm_3 fun _ hx ↦ by
        simpa [abs_sub_comm] using abs_scalarH_sub_hornerH4_le_of_abs_le_three_div_512 hx
    have hj_sub : j - 4 = 0 := Nat.sub_eq_zero_of_le hj4.le
    rw [hj_sub, pow_zero, one_mul]
    calc
      ‖algHx X j - cfc scalarH X‖ ≤
          Real.sqrt (Fintype.card n) * ((1 / 4 : ℝ) ^ j * (1 / 10 ^ 16)) := herr
      _ ≤ Real.sqrt (Fintype.card n) * (1 / 10 ^ 16) := by
        gcongr
        exact mul_le_of_le_one_left (by positivity)
          (pow_le_one₀ (by positivity) (by norm_num))
  · have hj_ge : 4 ≤ j := Nat.le_of_not_lt hj4
    have herr := algHx_frobNorm_sub_cfc_le_of_inv_64 hX j hnorm_64
    have hpow_eq : (1 / 4 : ℝ) ^ j = (1 / 4 : ℝ) ^ (j - 4) * (1 / 4 : ℝ) ^ 4 := by
      rw [← pow_add, Nat.sub_add_cancel hj_ge]
    calc
      ‖algHx X j - cfc scalarH X‖ ≤
          Real.sqrt (Fintype.card n) * ((1 / 4 : ℝ) ^ j * (1 / 10 ^ 14)) := herr
      _ = Real.sqrt (Fintype.card n) *
            ((1 / 4 : ℝ) ^ (j - 4) * ((1 / 4 : ℝ) ^ 4 * (1 / 10 ^ 14))) := by
          rw [hpow_eq]; ring
      _ ≤ Real.sqrt (Fintype.card n) * ((1 / 4 : ℝ) ^ (j - 4) * (1 / 10 ^ 16)) := by
          gcongr
          norm_num

private lemma abs_entry_le_frobNorm (M : Matrix (Fin 1) (Fin 1) ℝ) : |M 0 0| ≤ ‖M‖ := by
  have hsq : |M 0 0| ^ 2 ≤ ‖M‖ ^ 2 := by
    rw [sq_abs, ← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace]
    simp [Matrix.mul_apply, sq]
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq

/-- Scalar specialization of `algHx_scaleSteps_four_error` (`main.tex:585`): for any `x ≥ 0` on
`Fin 1`, Algorithm 2 with `j₀ = 4` achieves absolute error `≤ 10⁻¹⁶`. -/
theorem scalar_algHx_scaleSteps_four_error {x : ℝ} (hx : 0 ≤ x) :
    let X : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ ↦ x)
    let j : ℕ := algHxScaleSteps 4 X
    |algHx X j 0 0 - scalarH x| ≤ 1 / 10 ^ 16 := by
  intro X j
  have hX : X.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun _ ↦ hx
  have hcfc : cfc scalarH X = Matrix.diagonal (fun _ ↦ scalarH x) := by
    have hX_alg : X = algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℝ) x := by
      ext i j'
      fin_cases i
      fin_cases j'
      simp [X, Algebra.algebraMap_eq_smul_one]
    rw [hX_alg, cfc_algebraMap]
    ext i j'
    fin_cases i
    fin_cases j'
    simp [Algebra.algebraMap_eq_smul_one]
  have herr := (algHx_scaleSteps_four_error hX).2
  have hentry : |algHx X j 0 0 - scalarH x| ≤ ‖algHx X j - cfc scalarH X‖ := by
    have h00 : (algHx X j - cfc scalarH X) 0 0 = algHx X j 0 0 - scalarH x := by
      simp [hcfc]
    rw [← h00]
    exact abs_entry_le_frobNorm _
  calc
    |algHx X j 0 0 - scalarH x| ≤ ‖algHx X j - cfc scalarH X‖ := hentry
    _ ≤ Real.sqrt (Fintype.card (Fin 1)) * ((1 / 4 : ℝ) ^ (j - 4) * (1 / 10 ^ 16)) := herr
    _ ≤ 1 * (1 * (1 / 10 ^ 16)) := by
      gcongr
      · simp
      · exact pow_le_one₀ (by positivity) (by norm_num)
    _ = 1 / 10 ^ 16 := by ring

private lemma l2Norm_mulVec_le {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (v : n → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ ‖A‖ * ‖WithLp.toLp 2 v‖ := by
  have hsq : ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 ≤ (‖A‖ * ‖WithLp.toLp 2 v‖) ^ 2 := by
    have hrow : ∀ i : m, ((A *ᵥ v) i) ^ 2 ≤ (∑ j : n, A i j ^ 2) * ∑ j : n, v j ^ 2 :=
      fun i ↦ by
        simpa [Matrix.mulVec, dotProduct] using
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ v j)
    have hsum : ∑ i : m, ((A *ᵥ v) i) ^ 2 ≤
        (∑ i : m, ∑ j : n, A i j ^ 2) * ∑ j : n, v j ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ ↦ hrow i
    have hL : ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 = ∑ i : m, ((A *ᵥ v) i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs]
    have hV : ‖WithLp.toLp 2 v‖ ^ 2 = ∑ j : n, v j ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs]
    have hA : ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hL, mul_pow, hA, hV]
    exact hsum
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

private lemma algFopAdWith_algHx_sub_exact_norm_le_of_bound {Ψ eps : Matrix (Fin 3) (Fin 3) ℝ}
    (hPsi : Ψ.IsSymm) (heps : eps.IsSymm) (j : ℕ) {εZ : ℝ}
    (hZ : ‖algHx ((1 / 4 : ℝ) • matX3 Ψ) j - cfc scalarH ((1 / 4 : ℝ) • matX3 Ψ)‖ ≤ εZ) :
    ‖WithLp.toLp 2 (algFopAdWith (algHx ((1 / 4 : ℝ) • matX3 Ψ) j) Ψ eps -
        packSymm3 (fOpAd Ψ hPsi eps))‖ ≤
      (1 / 4 : ℝ) * ‖matY63 Ψ‖ * εZ * ‖WithLp.toLp 2 (vecV3 Ψ eps)‖ := by
  let X4 : Matrix (Fin 3) (Fin 3) ℝ := (1 / 4 : ℝ) • matX3 Ψ
  let Z : Matrix (Fin 3) (Fin 3) ℝ := algHx X4 j
  let Zstar : Matrix (Fin 3) (Fin 3) ℝ := cfc scalarH X4
  have hdiff : algFopAdWith Z Ψ eps - packSymm3 (fOpAd Ψ hPsi eps) =
      (1 / 4 : ℝ) • (matY63 Ψ *ᵥ ((Z - Zstar) *ᵥ vecV3 Ψ eps)) := by
    rw [← algFopAdExact_eq_packSymm3_fOpAd hPsi heps, algFopAdExact_apply, algFopAdWith_apply,
      algFopAdWith_apply, Matrix.sub_mulVec, Matrix.mulVec_sub, smul_sub]
    abel
  have hnorm_diff :
      WithLp.toLp 2 (algFopAdWith Z Ψ eps - packSymm3 (fOpAd Ψ hPsi eps)) =
        (1 / 4 : ℝ) • WithLp.toLp 2 (matY63 Ψ *ᵥ ((Z - Zstar) *ᵥ vecV3 Ψ eps)) := by
    rw [hdiff]
    ext k
    rfl
  rw [show algFopAdWith (algHx ((1 / 4 : ℝ) • matX3 Ψ) j) Ψ eps = algFopAdWith Z Ψ eps from rfl,
    hnorm_diff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  calc
    (1 / 4 : ℝ) * ‖WithLp.toLp 2 (matY63 Ψ *ᵥ ((Z - Zstar) *ᵥ vecV3 Ψ eps))‖
        ≤ (1 / 4 : ℝ) * (‖matY63 Ψ‖ * ‖WithLp.toLp 2 ((Z - Zstar) *ᵥ vecV3 Ψ eps)‖) := by
          gcongr; exact l2Norm_mulVec_le _ _
    _ ≤ (1 / 4 : ℝ) * (‖matY63 Ψ‖ * (‖Z - Zstar‖ * ‖WithLp.toLp 2 (vecV3 Ψ eps)‖)) := by
          gcongr; exact l2Norm_mulVec_le _ _
    _ ≤ (1 / 4 : ℝ) * (‖matY63 Ψ‖ * (εZ * ‖WithLp.toLp 2 (vecV3 Ψ eps)‖)) := by gcongr
    _ = (1 / 4 : ℝ) * ‖matY63 Ψ‖ * εZ * ‖WithLp.toLp 2 (vecV3 Ψ eps)‖ := by ring

/-- End-to-end Euclidean error bound for Algorithm 1 (`algFopAdWith`) using Algorithm 2 (`algHx`)
whenever `‖4⁻ʲ • ((1 / 4) • X)‖ ≤ 1 / 256`. -/
theorem algFopAdWith_algHx_sub_exact_norm_le {Ψ eps : Matrix (Fin 3) (Fin 3) ℝ}
    (hPsi : Ψ.IsSymm) (heps : eps.IsSymm) (j : ℕ)
    (hnorm : ‖((4⁻¹ : ℝ) ^ j) • ((1 / 4 : ℝ) • matX3 Ψ)‖ ≤ 1 / 256) :
    ‖WithLp.toLp 2 (algFopAdWith (algHx ((1 / 4 : ℝ) • matX3 Ψ) j) Ψ eps -
        packSymm3 (fOpAd Ψ hPsi eps))‖ ≤
      (1 / 4 : ℝ) * ‖matY63 Ψ‖ * (Real.sqrt 3 * ((1 / 4 : ℝ) ^ j * (1 / 10 ^ 16))) *
        ‖WithLp.toLp 2 (vecV3 Ψ eps)‖ := by
  have hZ := algHx_frobNorm_sub_cfc_le (matX3_quarter_posSemidef hPsi) j hnorm
  rw [Fintype.card_fin] at hZ
  exact algFopAdWith_algHx_sub_exact_norm_le_of_bound hPsi heps j hZ

/-- Unconditional Algorithm 1 + Algorithm 2 well-posedness and Euclidean error bound at the
`j₀ = 4` `std::ilogb` step count `j = algHxScaleSteps 4 X4` (`main.tex:496, 556, 585`) for all
real symmetric $3 \times 3$ matrices `Ψ` and `eps`. -/
theorem algFopAdWith_algHx_scaleSteps_error {Ψ eps : Matrix (Fin 3) (Fin 3) ℝ}
    (hPsi : Ψ.IsSymm) (heps : eps.IsSymm) :
    let X4 : Matrix (Fin 3) (Fin 3) ℝ := (1 / 4 : ℝ) • matX3 Ψ
    let j : ℕ := algHxScaleSteps 4 X4
    (∀ m : ℕ, (1 + algHxLoop (hornerH4Mat (((4⁻¹ : ℝ) ^ j) • X4))
        (((4⁻¹ : ℝ) ^ j) • X4) m * ((4 ^ m : ℝ) • (((4⁻¹ : ℝ) ^ j) • X4))).PosDef) ∧
    ‖WithLp.toLp 2 (algFopAdWith (algHx X4 j) Ψ eps -
        packSymm3 (fOpAd Ψ hPsi eps))‖ ≤
      (1 / 4 : ℝ) * ‖matY63 Ψ‖ * (Real.sqrt 3 * ((1 / 4 : ℝ) ^ (j - 4) * (1 / 10 ^ 16))) *
        ‖WithLp.toLp 2 (vecV3 Ψ eps)‖ := by
  intro X4 j
  have herr := algHx_scaleSteps_four_error (matX3_quarter_posSemidef hPsi)
  have hZ := herr.2
  rw [Fintype.card_fin] at hZ
  exact ⟨herr.1, algFopAdWith_algHx_sub_exact_norm_le_of_bound hPsi heps j hZ⟩

end FrobeniusAnalysis

/-! ### 4. Appendix A Kramers Polymeric Stress and Conformation Link -/

section AppendixAKramers

/-- Explicit Kramers stress matrix for Poiseuille log-conformation inflow when `λ ≠ 0`. -/
theorem kramersStress_poiseuilleLogConf {lam : ℝ} (hlam : lam ≠ 0) (muP g : ℝ) :
    kramersStress muP lam (poiseuilleLogConf (lam * g)) =
      !![2 * lam * muP * g ^ 2, muP * g; muP * g, 0] := by
  rw [kramersStress_def, exp_poiseuilleLogConf, poiseuilleConf_def]
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.smul_apply, Matrix.sub_apply, of_apply,
      cons_val', cons_val_zero, cons_val_fin_one, one_apply_eq, add_sub_cancel_left, smul_eq_mul]
    field_simp [hlam]
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.smul_apply, Matrix.sub_apply,
      of_apply, cons_val', cons_val_one, cons_val_fin_one, cons_val_zero, Nat.reduceAdd, ne_eq,
      zero_ne_one, not_false_eq_true, one_apply_ne, sub_zero, smul_eq_mul]
    field_simp [hlam]
  · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, Matrix.smul_apply, Matrix.sub_apply,
      of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one, Nat.reduceAdd, ne_eq,
      one_ne_zero, not_false_eq_true, one_apply_ne, sub_zero, smul_eq_mul]
    field_simp [hlam]
  · simp

/-- Inverse recovery `C(λ g) = 1 + (λ / μ_P) • τ(Ψ(λ g))` for `λ ≠ 0` and `μ_P ≠ 0`. -/
theorem poiseuilleConf_eq_one_add_smul_kramersStress {lam muP : ℝ}
    (hlam : lam ≠ 0) (hmuP : muP ≠ 0) (g : ℝ) :
    poiseuilleConf (lam * g) =
      1 + (lam / muP) • kramersStress muP lam (poiseuilleLogConf (lam * g)) := by
  rw [kramersStress_def, exp_poiseuilleLogConf, smul_smul]
  have hcoef : (lam / muP) * (muP / lam) = 1 := by field_simp [hlam, hmuP]
  rw [hcoef, one_smul, add_sub_cancel]

end AppendixAKramers

/-! ### 5. Joint Non-Vacuity Witness -/

section AlgHxWitness

open scoped Matrix.Norms.Frobenius

/-- Joint non-vacuity witness instantiating `algHxScaleSteps`, `algHx_intermediate_posDef`,
`algHx_frobNorm_sub_cfc_le`, and `algHx_scaleSteps_four_error` with `j₀ = 4` on the symmetric
non-diagonal `3 × 3` SPD matrix `!![2, 1, 0; 1, 2, 1; 0, 1, 2]`. -/
theorem algHx_joint_nonvacuity :
    ∃ (X₀ : Matrix (Fin 3) (Fin 3) ℝ),
      X₀.PosDef ∧ X₀.PosSemidef ∧ X₀ 0 1 ≠ 0 ∧ algHxScaleSteps 4 X₀ = 5 ∧
      (∀ m : ℕ, (1 + algHxLoop (hornerH4Mat (((4⁻¹ : ℝ) ^ 5) • X₀))
          (((4⁻¹ : ℝ) ^ 5) • X₀) m *
          ((4 ^ m : ℝ) • (((4⁻¹ : ℝ) ^ 5) • X₀))).PosDef) ∧
      ‖algHx X₀ 5 - cfc scalarH X₀‖ ≤
        Real.sqrt (Fintype.card (Fin 3)) * ((1 / 4 : ℝ) ^ 5 * (1 / 10 ^ 16)) := by
  let X₀ : Matrix (Fin 3) (Fin 3) ℝ := !![2, 1, 0; 1, 2, 1; 0, 1, 2]
  have hSymm : X₀.IsSymm :=
    Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  have hPosDef : X₀.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr hSymm) fun x hx ↦ ?_
    have hid : star x ⬝ᵥ (X₀ *ᵥ x) =
        x 0 ^ 2 + (x 0 + x 1) ^ 2 + (x 1 + x 2) ^ 2 + x 2 ^ 2 := by
      simp [X₀, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      ring
    rw [hid]
    have hne : ¬ (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0) := fun ⟨h0, h1, h2⟩ ↦
      hx (funext fun i ↦ by fin_cases i <;> simp [h0, h1, h2])
    rcases ne_or_eq (x 0) 0 with h0 | h0
    · linarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 + x 1), sq_nonneg (x 1 + x 2),
        sq_nonneg (x 2)]
    · rcases ne_or_eq (x 2) 0 with h2 | h2
      · linarith [sq_nonneg (x 0), sq_nonneg (x 0 + x 1), sq_nonneg (x 1 + x 2),
          sq_pos_of_ne_zero h2]
      · have h1 : x 1 ≠ 0 := fun h1 ↦ hne ⟨h0, h1, h2⟩
        have hsq1 : 0 < (x 0 + x 1) ^ 2 := by
          rw [h0, zero_add]
          exact sq_pos_of_ne_zero h1
        linarith [sq_nonneg (x 0), hsq1, sq_nonneg (x 1 + x 2), sq_nonneg (x 2)]
  have hPSD : X₀.PosSemidef := hPosDef.posSemidef
  have hnorm_sq : ‖X₀‖ ^ 2 = 16 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [X₀, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  have hnorm : ‖X₀‖ = 4 := by nlinarith [norm_nonneg X₀]
  have hsteps : algHxScaleSteps 4 X₀ = 5 := by
    have hlog : Int.log 2 ((4 : ℝ) ^ 2) = 4 := by
      rw [show (4 : ℝ) ^ 2 = ((2 : ℕ) : ℝ) ^ (4 : ℤ) by norm_num,
        Int.log_zpow (R := ℝ) (by decide : 1 < 2)]
    rw [algHxScaleSteps_apply, hnorm, hlog]
    norm_num
  have hscaled_norm : ‖((4⁻¹ : ℝ) ^ 5) • X₀‖ ≤ 1 / 256 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), hnorm]
    norm_num
  have heig_bound : ∀ i : Fin 3, hPSD.1.eigenvalues i / 4 ^ 5 ≤ 1 / 256 := fun i ↦ by
    have h4 : |hPSD.1.eigenvalues i| ≤ 4 := by
      simpa [hnorm] using eigenvalues_posSemidef_le_frobNorm hSymm i
    linarith [(le_abs_self _).trans h4]
  refine ⟨X₀, hPosDef, hPSD, by norm_num [X₀], hsteps, ?_, ?_⟩
  · exact algHx_intermediate_posDef hPSD 5 heig_bound
  · exact algHx_frobNorm_sub_cfc_le hPSD 5 hscaled_norm

end AlgHxWitness

end Papers.arxiv_2308_09394
