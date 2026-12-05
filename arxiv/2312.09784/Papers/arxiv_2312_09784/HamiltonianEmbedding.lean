module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Brearley, Sylvain Laizet, "Quantum
   Algorithm for Solving the Advection Equation using Hamiltonian Simulation", arXiv:2312.09784,
   https://arxiv.org/abs/2312.09784, DOI: https://doi.org/10.1103/PhysRevA.110.012430. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Papers.arxiv_2312_09784.Defs

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hamiltonian Embedding, Block Exponential, and Quantum Evolution

This module establishes the general block-encoded Hamiltonian embedding, unitary evolution,
functional-calculus block formulas, unconditional stability, and ancilla-postselection theory from
Section II and Section III.B of Peter Brearley and Sylvain Laizet,
*"Quantum Algorithm for Solving the Advection Equation using Hamiltonian Simulation"*
(`arXiv:2312.09784`, Phys. Rev. A 110, 012430 (2024)).

## Main results

* `hamiltonianEmbedding_isHermitian`, `omegaOperator_eq_exp_fromBlocks`, and
  `omegaOperator_mem_unitaryGroup`: Hermiticity of `H` and unitarity of `Ω = exp(-i H θ)`
  (Eqs. (6)-(7), `main.tex:153-169`).
* `exp_fromBlocks_offDiag_toBlocks₁₁`, `exp_fromBlocks_offDiag_toBlocks₁₂`,
  `exp_fromBlocks_offDiag_toBlocks₂₁`, `exp_fromBlocks_offDiag_toBlocks₂₂`: exact block power
  series of `exp [[0, X], [Y, 0]]` (Eq. (8), `main.tex:172-176`).
* `approxILeft_eq_cfc`, `approxI_eq_cfc`, `approxA_eq_mul_cfc`,
  `omegaOperator_toBlocks₂₁_eq_cfc`: functional-calculus characterization of all four blocks of
  `Ω` (Eq. (8), `main.tex:178-181`).
* `approxILeft_eq_approxI_of_normal` and `approxILeft_ne_approxI_counterexample`: equality of
  top-left and bottom-right blocks for normal `A` and an explicit 2x2 non-normal counterexample
  clarifying Eqs. (8)-(9) (`main.tex:182-193`).
* `approxA_conjTranspose_mul_self_eq_cfc`, `approxA_l2_opNorm_le_one`,
  `approxA_pow_l2_opNorm_le_one`, `approxA_of_unitary`, `approxI_of_unitary`: singular-value
  characterization, unconditional quantum stability `‖Ã^k‖₂ ≤ 1`, and unitary specialization
  (`main.tex:182`).
* `evolveState_condState_zero`, `evolveState_condState_one`, `evolveState_norm`,
  `evolveState_measure_zero`, `evolveState_measure_one`, `stepSuccessProb_add_failureProb`,
  `minSuccessProb_le_stepSuccessProb`, `exists_unit_stepSuccessProb_eq_minSuccessProb`:
  bipartite quantum state evolution, Born-rule postselection probabilities, and attainment of
  `P_min = 1 - ‖Ĩ‖₂²` (Eq. (9) and Section III.B, `main.tex:184-200, 260`).
-/

public section

namespace Papers.arxiv_2312_09784

open scoped Matrix ComplexOrder InnerProductSpace

section Hermiticity

/-- The block-encoded Hamiltonian `H = [[0, i A], [-i A†, 0]]` is Hermitian for every matrix `A`
(Eq. (6), `main.tex:153-159`). -/
theorem hamiltonianEmbedding_isHermitian {n : Type*} (A : Matrix n n ℂ) :
    (hamiltonianEmbedding A).IsHermitian := by
  rw [Matrix.IsHermitian, hamiltonianEmbedding_eq_fromBlocks, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_zero, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_conjTranspose]
  simp

end Hermiticity

section BlockExponentialAndUnitarity

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Entrywise characterization of `HasSum` on complex matrices. -/
private lemma matrix_hasSum_of_entries {m₁ m₂ : Type*} {f : ℕ → Matrix m₁ m₂ ℂ}
    {S : Matrix m₁ m₂ ℂ} (h : ∀ i j, HasSum (fun k ↦ f k i j) (S i j)) : HasSum f S := by
  have h' : Filter.Tendsto (fun s : Finset ℕ ↦ fun i j ↦ (∑ k ∈ s, f k) i j)
      (SummationFilter.unconditional ℕ).filter (nhds fun i j ↦ S i j) := by
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_pi_nhds]
    intro j
    refine (h i j).congr fun s ↦ ?_
    rw [Matrix.sum_apply]
  exact h'

/-- Equivalent form of Eq. (7) (`main.tex:163-168`):
`Ω = exp(-i H θ) = exp [[0, θ A], [-θ A†, 0]]`. -/
theorem omegaOperator_eq_exp_fromBlocks (A : Matrix n n ℂ) (θ : ℝ) :
    omegaOperator A θ =
      NormedSpace.exp (Matrix.fromBlocks 0 ((θ : ℂ) • A) (-(θ : ℂ) • Aᴴ) 0) := by
  rw [omegaOperator_eq_exp, hamiltonianEmbedding_eq_fromBlocks, Matrix.fromBlocks_smul,
    smul_zero, smul_smul, smul_smul]
  have h1 : -Complex.I * (θ : ℂ) * Complex.I = (θ : ℂ) := by
    calc -Complex.I * (θ : ℂ) * Complex.I = -(Complex.I * Complex.I) * (θ : ℂ) := by ring
      _ = (θ : ℂ) := by rw [Complex.I_mul_I]; ring
  have h2 : -Complex.I * (θ : ℂ) * (-Complex.I) = -(θ : ℂ) := by
    calc -Complex.I * (θ : ℂ) * (-Complex.I) = (Complex.I * Complex.I) * (θ : ℂ) := by ring
      _ = -(θ : ℂ) := by rw [Complex.I_mul_I]; ring
  rw [h1, h2]

/-- The time-evolution operator `Ω = exp(-i H θ)` is unitary for every matrix `A` and real
parameter `θ` (Eq. (7), `main.tex:160-169`). -/
theorem omegaOperator_mem_unitaryGroup (A : Matrix n n ℂ) (θ : ℝ) :
    omegaOperator A θ ∈ Matrix.unitaryGroup (n ⊕ n) ℂ := by
  rw [omegaOperator_eq_exp, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    ← Matrix.exp_conjTranspose]
  have hskew : ((-Complex.I * (θ : ℂ)) • hamiltonianEmbedding A)ᴴ =
      -((-Complex.I * (θ : ℂ)) • hamiltonianEmbedding A) := by
    rw [Matrix.conjTranspose_smul, (hamiltonianEmbedding_isHermitian A).eq, star_mul',
      star_neg, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    simp [mul_comm, neg_smul]
  rw [hskew, Matrix.exp_neg]
  exact Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp (Matrix.isUnit_exp _))

/-- Even powers of an off-diagonal block matrix `[[0, X], [Y, 0]]`. -/
private lemma fromBlocks_offDiag_pow_even (X Y : Matrix n n ℂ) (k : ℕ) :
    (Matrix.fromBlocks (0 : Matrix n n ℂ) X Y 0) ^ (2 * k) =
      Matrix.fromBlocks ((X * Y) ^ k) 0 0 ((Y * X) ^ k) := by
  induction k with
  | zero =>
    simp [Matrix.fromBlocks_one]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_succ, pow_succ, ih]
    simp [Matrix.fromBlocks_multiply, pow_succ, Matrix.mul_assoc]

/-- Odd powers of an off-diagonal block matrix `[[0, X], [Y, 0]]`. -/
private lemma fromBlocks_offDiag_pow_odd (X Y : Matrix n n ℂ) (k : ℕ) :
    (Matrix.fromBlocks (0 : Matrix n n ℂ) X Y 0) ^ (2 * k + 1) =
      Matrix.fromBlocks 0 (X * (Y * X) ^ k) (Y * (X * Y) ^ k) 0 := by
  rw [pow_succ', fromBlocks_offDiag_pow_even]
  simp [Matrix.fromBlocks_multiply]

/-- Helper: splitting a `HasSum` over `ℕ` into even terms when all odd terms vanish. -/
private lemma hasSum_even_of_odd_zero {f : ℕ → ℂ} {S : ℂ} (hf : HasSum f S)
    (hodd : ∀ k, f (2 * k + 1) = 0) : HasSum (fun k ↦ f (2 * k)) S := by
  have h1 := (Nat.divModEquiv 2).symm.hasSum_iff.mpr hf
  have h2 := h1.prod_fiberwise fun k ↦ by
    have hfin := hasSum_fintype (fun j : Fin 2 ↦ f (2 * k + j.val))
    convert hfin using 1
    ext j
    simp [Function.comp_apply, Nat.divModEquiv_symm_apply, mul_comm]
  convert h2 using 1
  ext k
  rw [Fin.sum_univ_two]
  simp [hodd k]

/-- Helper: splitting a `HasSum` over `ℕ` into odd terms when all even terms vanish. -/
private lemma hasSum_odd_of_even_zero {f : ℕ → ℂ} {S : ℂ} (hf : HasSum f S)
    (heven : ∀ k, f (2 * k) = 0) : HasSum (fun k ↦ f (2 * k + 1)) S := by
  have h1 := (Nat.divModEquiv 2).symm.hasSum_iff.mpr hf
  have h2 := h1.prod_fiberwise fun k ↦ by
    have hfin := hasSum_fintype (fun j : Fin 2 ↦ f (2 * k + j.val))
    convert hfin using 1
    ext j
    simp [Function.comp_apply, Nat.divModEquiv_symm_apply, mul_comm]
  convert h2 using 1
  ext k
  rw [Fin.sum_univ_two]
  simp [heven k]

section L2OpHelpers

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_one_le {m : Type*} [Fintype m] [DecidableEq m] :
    ‖(1 : Matrix m m ℂ)‖ ≤ 1 := by
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix m m ℂ)‖ ≤ 1
  rw [map_one]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp

/-- Entrywise `HasSum` for `NormedSpace.exp M` on complex matrices. -/
private lemma hasSum_matrix_exp_apply {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℂ) (i j : m) :
    HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ * (M ^ k) i j)) (NormedSpace.exp M i j) := by
  have hexp : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) • M ^ k) (NormedSpace.exp M) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℂ) M).hasSum
  have hproj : Continuous (fun A : Matrix m m ℂ ↦ A i j) :=
    (continuous_apply j).comp (continuous_apply i)
  let eHom : Matrix m m ℂ →+ ℂ :=
    { toFun := fun A ↦ A i j
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hlin : HasSum (fun k : ℕ ↦ (((k.factorial : ℂ)⁻¹) • M ^ k) i j) (NormedSpace.exp M i j) :=
    hexp.map eHom hproj
  simpa [Matrix.smul_apply, smul_eq_mul] using hlin

/-- Summability of the odd-factorial matrix power series `∑ (1/(2k+1)!) M^k`. -/
private lemma summable_odd_factorial_pow (M : Matrix n n ℂ) :
    Summable (fun k : ℕ ↦ (((2 * k + 1).factorial : ℂ)⁻¹) • M ^ k) := by
  have hle : ∀ k : ℕ, ‖(((2 * k + 1).factorial : ℂ)⁻¹) • M ^ k‖ ≤
      ((k.factorial : ℝ)⁻¹) * ‖M‖ ^ k := by
    intro k
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hfac : k.factorial ≤ (2 * k + 1).factorial := Nat.factorial_le (by omega)
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    have hinv : ((2 * k + 1).factorial : ℝ)⁻¹ ≤ (k.factorial : ℝ)⁻¹ :=
      inv_anti₀ hfac_pos (by exact_mod_cast hfac)
    calc ((2 * k + 1).factorial : ℝ)⁻¹ * ‖M ^ k‖
        ≤ (k.factorial : ℝ)⁻¹ * ‖M ^ k‖ :=
          mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
      _ ≤ (k.factorial : ℝ)⁻¹ * ‖M‖ ^ k :=
          mul_le_mul_of_nonneg_left (by
            cases k with
            | zero => simpa using l2_opNorm_one_le (m := n)
            | succ k => exact norm_pow_le' M (Nat.succ_pos k)) (by positivity)
  exact Summable.of_norm_bounded
    (by simpa [div_eq_inv_mul] using (Real.summable_pow_div_factorial ‖M‖)) hle

end L2OpHelpers

/-- Top-left block of `exp [[0, X], [Y, 0]]` equals the even power series
`∑' k, (1/(2k)!) (X Y)^k`, i.e., `cosh(√(X Y))` (Eq. (8), `main.tex:172-176`). -/
theorem exp_fromBlocks_offDiag_toBlocks₁₁ (X Y : Matrix n n ℂ) :
    (NormedSpace.exp (Matrix.fromBlocks (0 : Matrix n n ℂ) X Y 0)).toBlocks₁₁ =
      ∑' k : ℕ, (((2 * k).factorial : ℂ)⁻¹) • (X * Y) ^ k := by
  have hmat : HasSum (fun k : ℕ ↦ (((2 * k).factorial : ℂ)⁻¹) • (X * Y) ^ k)
      (NormedSpace.exp (Matrix.fromBlocks (0 : Matrix n n ℂ) X Y 0)).toBlocks₁₁ := by
    refine matrix_hasSum_of_entries fun i j ↦ ?_
    have h0 := hasSum_matrix_exp_apply (Matrix.fromBlocks (0 : Matrix n n ℂ) X Y 0)
      (Sum.inl i) (Sum.inl j)
    have h1 := hasSum_even_of_odd_zero h0 (fun k ↦ by
      rw [fromBlocks_offDiag_pow_odd]; simp)
    simpa [fromBlocks_offDiag_pow_even, Matrix.toBlocks₁₁, Matrix.smul_apply, smul_eq_mul] using h1
  exact hmat.tsum_eq.symm

/-- Bottom-right block of `exp [[0, X], [Y, 0]]` equals the even power series
`∑' k, (1/(2k)!) (Y X)^k`, i.e., `cosh(√(Y X))` (Eq. (8), `main.tex:172-176`). -/
theorem exp_fromBlocks_offDiag_toBlocks₂₂ (X Y : Matrix n n ℂ) :
    (NormedSpace.exp (Matrix.fromBlocks (0 : Matrix n n ℂ) X Y 0)).toBlocks₂₂ =
      ∑' k : ℕ, (((2 * k).factorial : ℂ)⁻¹) • (Y * X) ^ k := by
  have hmat : HasSum (fun k : ℕ ↦ (((2 * k).factorial : ℂ)⁻¹) • (Y * X) ^ k)
      (NormedSpace.exp (Matrix.fromBlocks (0 : Matrix n n ℂ) X Y 0)).toBlocks₂₂ := by
    refine matrix_hasSum_of_entries fun i j ↦ ?_
    have h0 := hasSum_matrix_exp_apply (Matrix.fromBlocks (0 : Matrix n n ℂ) X Y 0)
      (Sum.inr i) (Sum.inr j)
    have h1 := hasSum_even_of_odd_zero h0 (fun k ↦ by
      rw [fromBlocks_offDiag_pow_odd]; simp)
    simpa [fromBlocks_offDiag_pow_even, Matrix.toBlocks₂₂, Matrix.smul_apply, smul_eq_mul] using h1
  exact hmat.tsum_eq.symm

/-- Top-right block of `exp [[0, X], [Y, 0]]` equals `X * ∑' k, (1/(2k+1)!) (Y X)^k`,
i.e., `X sinh(√(Y X)) / √(Y X)` (Eq. (8), `main.tex:172-176`). -/
theorem exp_fromBlocks_offDiag_toBlocks₁₂ (X Y : Matrix n n ℂ) :
    (NormedSpace.exp (Matrix.fromBlocks (0 : Matrix n n ℂ) X Y 0)).toBlocks₁₂ =
      X * ∑' k : ℕ, (((2 * k + 1).factorial : ℂ)⁻¹) • (Y * X) ^ k := by
  have hsum_odd := summable_odd_factorial_pow (Y * X)
  have hmul_sum : HasSum (fun k : ℕ ↦ (((2 * k + 1).factorial : ℂ)⁻¹) • (X * (Y * X) ^ k))
      (X * ∑' k : ℕ, (((2 * k + 1).factorial : ℂ)⁻¹) • (Y * X) ^ k) := by
    let L : Matrix n n ℂ →+ Matrix n n ℂ :=
      { toFun := fun M ↦ X * M
        map_zero' := Matrix.mul_zero X
        map_add' := fun M₁ M₂ ↦ Matrix.mul_add X M₁ M₂ }
    have hcont : Continuous L := continuous_const.matrix_mul continuous_id
    have h := hsum_odd.hasSum.map L hcont
    convert h using 1
    ext k
    simp [L]
  have hmat : HasSum (fun k : ℕ ↦ (((2 * k + 1).factorial : ℂ)⁻¹) • (X * (Y * X) ^ k))
      (NormedSpace.exp (Matrix.fromBlocks (0 : Matrix n n ℂ) X Y 0)).toBlocks₁₂ := by
    refine matrix_hasSum_of_entries fun i j ↦ ?_
    have h0 := hasSum_matrix_exp_apply (Matrix.fromBlocks (0 : Matrix n n ℂ) X Y 0)
      (Sum.inl i) (Sum.inr j)
    have h1 := hasSum_odd_of_even_zero h0 (fun k ↦ by
      rw [fromBlocks_offDiag_pow_even]; simp)
    simpa [fromBlocks_offDiag_pow_odd, Matrix.toBlocks₁₂, Matrix.smul_apply, smul_eq_mul] using h1
  exact hmat.unique hmul_sum

/-- Bottom-left block of `exp [[0, X], [Y, 0]]` equals `Y * ∑' k, (1/(2k+1)!) (X Y)^k`,
i.e., `Y sinh(√(X Y)) / √(X Y)` (Eq. (8), `main.tex:172-176`). -/
theorem exp_fromBlocks_offDiag_toBlocks₂₁ (X Y : Matrix n n ℂ) :
    (NormedSpace.exp (Matrix.fromBlocks (0 : Matrix n n ℂ) X Y 0)).toBlocks₂₁ =
      Y * ∑' k : ℕ, (((2 * k + 1).factorial : ℂ)⁻¹) • (X * Y) ^ k := by
  have hsum_odd := summable_odd_factorial_pow (X * Y)
  have hmul_sum : HasSum (fun k : ℕ ↦ (((2 * k + 1).factorial : ℂ)⁻¹) • (Y * (X * Y) ^ k))
      (Y * ∑' k : ℕ, (((2 * k + 1).factorial : ℂ)⁻¹) • (X * Y) ^ k) := by
    let L : Matrix n n ℂ →+ Matrix n n ℂ :=
      { toFun := fun M ↦ Y * M
        map_zero' := Matrix.mul_zero Y
        map_add' := fun M₁ M₂ ↦ Matrix.mul_add Y M₁ M₂ }
    have hcont : Continuous L := continuous_const.matrix_mul continuous_id
    have h := hsum_odd.hasSum.map L hcont
    convert h using 1
    ext k
    simp [L]
  have hmat : HasSum (fun k : ℕ ↦ (((2 * k + 1).factorial : ℂ)⁻¹) • (Y * (X * Y) ^ k))
      (NormedSpace.exp (Matrix.fromBlocks (0 : Matrix n n ℂ) X Y 0)).toBlocks₂₁ := by
    refine matrix_hasSum_of_entries fun i j ↦ ?_
    have h0 := hasSum_matrix_exp_apply (Matrix.fromBlocks (0 : Matrix n n ℂ) X Y 0)
      (Sum.inr i) (Sum.inl j)
    have h1 := hasSum_odd_of_even_zero h0 (fun k ↦ by
      rw [fromBlocks_offDiag_pow_even]; simp)
    simpa [fromBlocks_offDiag_pow_odd, Matrix.toBlocks₂₁, Matrix.smul_apply, smul_eq_mul] using h1
  exact hmat.unique hmul_sum

/-- Scalar power-series identity for `cos(θ √λ)` when `0 ≤ λ`. -/
private lemma hasSum_cos_mul_sqrt (θ : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    HasSum (fun k : ℕ ↦ (((2 * k).factorial : ℂ)⁻¹) * ((-(θ ^ 2 : ℂ)) * (lam : ℂ)) ^ k)
      ((Real.cos (θ * Real.sqrt lam) : ℝ) : ℂ) := by
  have h := (Real.hasSum_cos (θ * Real.sqrt lam)).map Complex.ofRealHom.toAddMonoidHom
    Complex.continuous_ofReal
  convert h using 1
  ext k
  change (((2 * k).factorial : ℂ)⁻¹) * ((-(θ ^ 2 : ℂ)) * (lam : ℂ)) ^ k =
    ((((-1 : ℝ) ^ k * (θ * Real.sqrt lam) ^ (2 * k) / ((2 * k).factorial : ℝ)) : ℝ) : ℂ)
  push_cast
  rw [mul_pow, pow_mul, mul_pow, show ((Real.sqrt lam : ℂ) ^ 2) = (lam : ℂ) from
    by exact_mod_cast Real.sq_sqrt hlam]
  ring

/-- Scalar power-series identity for `θ · sinc(θ √λ)` when `0 ≤ λ`. -/
private lemma hasSum_theta_mul_sinc_mul_sqrt (θ : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    HasSum
      (fun k : ℕ ↦
        (θ : ℂ) * (((2 * k + 1).factorial : ℂ)⁻¹ * ((-(θ ^ 2 : ℂ)) * (lam : ℂ)) ^ k))
      ((θ * Real.sinc (θ * Real.sqrt lam) : ℝ) : ℂ) := by
  by_cases h0 : θ * Real.sqrt lam = 0
  · have hmul : (-(θ ^ 2 : ℂ)) * (lam : ℂ) = 0 := by
      have hsq : θ ^ 2 * lam = 0 := by
        calc θ ^ 2 * lam = (θ * Real.sqrt lam) ^ 2 := by rw [mul_pow, Real.sq_sqrt hlam]
          _ = 0 := by rw [h0]; ring
      have : ((θ ^ 2 * lam : ℝ) : ℂ) = 0 := by exact_mod_cast hsq
      push_cast at this
      linear_combination -this
    rw [h0, Real.sinc_zero, mul_one]
    have hterm : (fun k : ℕ ↦
        (θ : ℂ) * (((2 * k + 1).factorial : ℂ)⁻¹ * ((-(θ ^ 2 : ℂ)) * (lam : ℂ)) ^ k)) =
        fun k ↦ if k = 0 then (θ : ℂ) else 0 := by
      ext k
      cases k with
      | zero => simp
      | succ k => simp [hmul, zero_pow (Nat.succ_ne_zero k)]
    rw [hterm]
    exact hasSum_ite_eq 0 (θ : ℂ)
  · have hs : Real.sqrt lam ≠ 0 := by
      intro h; exact h0 (by rw [h, mul_zero])
    have hθ : θ ≠ 0 := by
      intro h; exact h0 (by rw [h, zero_mul])
    have hsin := (Real.hasSum_sin (θ * Real.sqrt lam)).div_const (Real.sqrt lam)
    have hsinC := hsin.map Complex.ofRealHom.toAddMonoidHom Complex.continuous_ofReal
    have htarget : (Real.sin (θ * Real.sqrt lam) / Real.sqrt lam : ℝ) =
        θ * Real.sinc (θ * Real.sqrt lam) := by
      rw [Real.sinc_of_ne_zero h0]
      field_simp [hs, hθ]
    rw [htarget] at hsinC
    convert hsinC using 1
    ext k
    change (θ : ℂ) * (((2 * k + 1).factorial : ℂ)⁻¹ * ((-(θ ^ 2 : ℂ)) * (lam : ℂ)) ^ k) =
      ((((-1 : ℝ) ^ k * (θ * Real.sqrt lam) ^ (2 * k + 1) /
          ((2 * k + 1).factorial : ℝ) / Real.sqrt lam) : ℝ) : ℂ)
    push_cast
    have hsq : ((Real.sqrt lam : ℂ) ^ 2) = (lam : ℂ) := by exact_mod_cast Real.sq_sqrt hlam
    have hsC : (Real.sqrt lam : ℂ) ≠ 0 := by exact_mod_cast hs
    have hrhs : ((θ : ℂ) * (Real.sqrt lam : ℂ)) ^ (2 * k + 1) =
        ((θ : ℂ) ^ 2 * (lam : ℂ)) ^ k * ((θ : ℂ) * (Real.sqrt lam : ℂ)) := by
      rw [pow_succ, pow_mul, mul_pow, hsq]
    rw [hrhs]
    field_simp [hsC]
    ring

/-- Power-series evaluation via continuous functional calculus on a positive semidefinite matrix:
`∑' k, c_k • (a • P)^k = cfc f P` whenever `∑' k, c_k * (a * λ)^k = f λ` for all `λ ≥ 0`. -/
private lemma tsum_smul_pow_eq_cfc {P : Matrix n n ℂ} (hP : P.PosSemidef)
    (c : ℕ → ℂ) (a : ℂ) (f : ℝ → ℝ)
    (hf : ∀ lam : ℝ, 0 ≤ lam → HasSum (fun k : ℕ ↦ c k * (a * (lam : ℂ)) ^ k) (f lam : ℂ)) :
    ∑' k : ℕ, c k • (a • P) ^ k = cfc f P := by
  have hH : P.IsHermitian := hP.1
  rw [Matrix.IsHermitian.cfc_eq hH f, Matrix.IsHermitian.cfc]
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  have hU_mul : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hP_pow : ∀ k : ℕ, (a • P) ^ k =
      U * Matrix.diagonal (fun i ↦ (a * (hH.eigenvalues i : ℂ)) ^ k) * star U := by
    intro k
    induction k with
    | zero => simp [U]
    | succ k ih =>
      have hP_spec : P = U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * star U := by
        simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hH.spectral_theorem
      rw [pow_succ, ih]
      calc U * Matrix.diagonal (fun i ↦ (a * ↑(hH.eigenvalues i)) ^ k) * star U * (a • P)
          = U * Matrix.diagonal (fun i ↦ (a * ↑(hH.eigenvalues i)) ^ k) * star U *
              (a • (U * Matrix.diagonal (fun i ↦ ↑(hH.eigenvalues i)) * star U)) := by
            conv_lhs => arg 2; arg 2; rw [hP_spec]
        _ = U * (Matrix.diagonal (fun i ↦ (a * ↑(hH.eigenvalues i)) ^ k) *
              (star U * U) *
              Matrix.diagonal (fun i ↦ a * ↑(hH.eigenvalues i))) * star U := by
            have ha : a • (U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * star U) =
                U * Matrix.diagonal (fun i ↦ a * (hH.eigenvalues i : ℂ)) * star U := by
              rw [← Matrix.smul_mul, ← Matrix.mul_smul]
              congr 2; ext i j
              by_cases hij : i = j <;> simp [hij]
            rw [ha]
            simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i ↦ (a * ↑(hH.eigenvalues i)) ^ (k + 1)) * star U := by
            rw [hU_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            simp only [pow_succ]
  have hdiag : HasSum
      (fun k : ℕ ↦ c k • Matrix.diagonal (fun i : n ↦ (a * (hH.eigenvalues i : ℂ)) ^ k))
      (Matrix.diagonal (fun i : n ↦ (f (hH.eigenvalues i) : ℂ))) := by
    refine matrix_hasSum_of_entries fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simpa [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq] using
        hf (hH.eigenvalues i) (hP.eigenvalues_nonneg i)
    · simp [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_ne _ hij]
  have hconj : HasSum
      (fun k : ℕ ↦
        U * (c k • Matrix.diagonal (fun i : n ↦ (a * (hH.eigenvalues i : ℂ)) ^ k)) * star U)
      (U * Matrix.diagonal (fun i : n ↦ (f (hH.eigenvalues i) : ℂ)) * star U) := by
    let L : Matrix n n ℂ →+ Matrix n n ℂ :=
      { toFun := fun M ↦ U * M * star U
        map_zero' := by simp
        map_add' := fun M₁ M₂ ↦ by rw [Matrix.mul_add, Matrix.add_mul] }
    have hcont : Continuous L :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    exact hdiag.map L hcont
  have heq : (fun k : ℕ ↦ c k • (a • P) ^ k) =
      fun k : ℕ ↦
        U * (c k • Matrix.diagonal (fun i : n ↦ (a * (hH.eigenvalues i : ℂ)) ^ k)) * star U := by
    ext k
    rw [hP_pow k, Matrix.mul_smul, Matrix.smul_mul]
  rw [heq]
  simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hconj.tsum_eq

/-- Top-left block of `Ω = exp(-i H θ)` equals `cos(θ √(A A†))` via continuous functional calculus
(Eq. (8), `main.tex:178-181`). -/
theorem approxILeft_eq_cfc (A : Matrix n n ℂ) (θ : ℝ) :
    approxILeft A θ = cfc (fun lam : ℝ ↦ Real.cos (θ * Real.sqrt lam)) (A * Aᴴ) := by
  rw [approxILeft_eq_toBlocks₁₁, omegaOperator_eq_exp_fromBlocks, exp_fromBlocks_offDiag_toBlocks₁₁]
  have hmul : ((θ : ℂ) • A) * (-(θ : ℂ) • Aᴴ) = (-(θ ^ 2 : ℂ)) • (A * Aᴴ) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring
  rw [hmul]
  exact tsum_smul_pow_eq_cfc (Matrix.posSemidef_self_mul_conjTranspose A)
    (fun k ↦ (((2 * k).factorial : ℂ)⁻¹)) (-(θ ^ 2 : ℂ))
    (fun lam ↦ Real.cos (θ * Real.sqrt lam)) (fun _ hlam ↦ hasSum_cos_mul_sqrt θ hlam)

/-- Bottom-right block `Ĩ = Ω₁₁` of `Ω = exp(-i H θ)` equals `cos(θ √(A† A))` via continuous
functional calculus (Eqs. (8)-(9), `main.tex:178-193`). -/
theorem approxI_eq_cfc (A : Matrix n n ℂ) (θ : ℝ) :
    approxI A θ = cfc (fun lam : ℝ ↦ Real.cos (θ * Real.sqrt lam)) (Aᴴ * A) := by
  rw [approxI_eq_toBlocks₂₂, omegaOperator_eq_exp_fromBlocks, exp_fromBlocks_offDiag_toBlocks₂₂]
  have hmul : (-(θ : ℂ) • Aᴴ) * ((θ : ℂ) • A) = (-(θ ^ 2 : ℂ)) • (Aᴴ * A) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring
  rw [hmul]
  exact tsum_smul_pow_eq_cfc (Matrix.posSemidef_conjTranspose_mul_self A)
    (fun k ↦ (((2 * k).factorial : ℂ)⁻¹)) (-(θ ^ 2 : ℂ))
    (fun lam ↦ Real.cos (θ * Real.sqrt lam)) (fun _ hlam ↦ hasSum_cos_mul_sqrt θ hlam)

/-- Top-right block `Ã = Ω₀₁` of `Ω = exp(-i H θ)` equals `A · cfc(λ ↦ θ sinc(θ √λ), A† A)`,
the analytic extension of `A sin(θ √(A† A)) / √(A† A)` (Eq. (8), `main.tex:178-181`). -/
theorem approxA_eq_mul_cfc (A : Matrix n n ℂ) (θ : ℝ) :
    approxA A θ = A * cfc (fun lam : ℝ ↦ θ * Real.sinc (θ * Real.sqrt lam)) (Aᴴ * A) := by
  rw [approxA_eq_toBlocks₁₂, omegaOperator_eq_exp_fromBlocks, exp_fromBlocks_offDiag_toBlocks₁₂]
  have hmul : (-(θ : ℂ) • Aᴴ) * ((θ : ℂ) • A) = (-(θ ^ 2 : ℂ)) • (Aᴴ * A) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring
  rw [hmul, Matrix.smul_mul, ← Matrix.mul_smul]
  congr 1
  have hpull : (θ : ℂ) • ∑' k : ℕ, (((2 * k + 1).factorial : ℂ)⁻¹) •
      ((-(θ ^ 2 : ℂ)) • (Aᴴ * A)) ^ k =
      ∑' k : ℕ, ((θ : ℂ) * (((2 * k + 1).factorial : ℂ)⁻¹)) •
        ((-(θ ^ 2 : ℂ)) • (Aᴴ * A)) ^ k := by
    have hsum := summable_odd_factorial_pow ((-(θ ^ 2 : ℂ)) • (Aᴴ * A))
    have h := hsum.hasSum.const_smul (θ : ℂ)
    simpa [smul_smul] using h.tsum_eq.symm
  rw [hpull]
  exact tsum_smul_pow_eq_cfc (Matrix.posSemidef_conjTranspose_mul_self A)
    (fun k ↦ (θ : ℂ) * (((2 * k + 1).factorial : ℂ)⁻¹)) (-(θ ^ 2 : ℂ))
    (fun lam ↦ θ * Real.sinc (θ * Real.sqrt lam))
    (fun _ hlam ↦ by simpa [mul_assoc] using hasSum_theta_mul_sinc_mul_sqrt θ hlam)

/-- Bottom-left block `Ω₁₀` of `Ω = exp(-i H θ)` equals
`-A† · cfc(λ ↦ θ sinc(θ √λ), A A†)` (Eq. (8), `main.tex:178-181`). -/
theorem omegaOperator_toBlocks₂₁_eq_cfc (A : Matrix n n ℂ) (θ : ℝ) :
    (omegaOperator A θ).toBlocks₂₁ =
      -(Aᴴ * cfc (fun lam : ℝ ↦ θ * Real.sinc (θ * Real.sqrt lam)) (A * Aᴴ)) := by
  rw [omegaOperator_eq_exp_fromBlocks, exp_fromBlocks_offDiag_toBlocks₂₁]
  have hmul : ((θ : ℂ) • A) * (-(θ : ℂ) • Aᴴ) = (-(θ ^ 2 : ℂ)) • (A * Aᴴ) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring
  rw [hmul, neg_smul, Matrix.neg_mul, Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  have hpull : (θ : ℂ) • ∑' k : ℕ, (((2 * k + 1).factorial : ℂ)⁻¹) •
      ((-(θ ^ 2 : ℂ)) • (A * Aᴴ)) ^ k =
      ∑' k : ℕ, ((θ : ℂ) * (((2 * k + 1).factorial : ℂ)⁻¹)) •
        ((-(θ ^ 2 : ℂ)) • (A * Aᴴ)) ^ k := by
    have hsum := summable_odd_factorial_pow ((-(θ ^ 2 : ℂ)) • (A * Aᴴ))
    have h := hsum.hasSum.const_smul (θ : ℂ)
    simpa [smul_smul] using h.tsum_eq.symm
  rw [hpull]
  exact tsum_smul_pow_eq_cfc (Matrix.posSemidef_self_mul_conjTranspose A)
    (fun k ↦ (θ : ℂ) * (((2 * k + 1).factorial : ℂ)⁻¹)) (-(θ ^ 2 : ℂ))
    (fun lam ↦ θ * Real.sinc (θ * Real.sqrt lam))
    (fun _ hlam ↦ by simpa [mul_assoc] using hasSum_theta_mul_sinc_mul_sqrt θ hlam)

/-- Whenever `A` is normal (`A A† = A† A`), the top-left block `Ω₀₀` and bottom-right block `Ω₁₁`
of `Ω = exp(-i H θ)` coincide (Eqs. (8)-(9), `main.tex:182-193`). -/
theorem approxILeft_eq_approxI_of_normal {A : Matrix n n ℂ} (hA : A * Aᴴ = Aᴴ * A) (θ : ℝ) :
    approxILeft A θ = approxI A θ := by
  rw [approxILeft_eq_cfc, approxI_eq_cfc, hA]

/-- Explicit 2x2 non-normal counterexample (`A = [[1, 1], [0, 0]]`, `θ = π / √2`) showing that
for general non-normal `A`, the top-left block `Ω₀₀ = cos(θ √(A A†))` differs from the
bottom-right block `Ω₁₁ = cos(θ √(A† A))` acting on `|φ_t⟩` in Eq. (9)
(`main.tex:182-193`). -/
theorem approxILeft_ne_approxI_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℂ) else 0
    let θ : ℝ := Real.pi / Real.sqrt 2
    approxILeft A θ ≠ approxI A θ := by
  intro A θ
  set J : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
    Matrix.fromBlocks 0 ((θ : ℂ) • A) (-(θ : ℂ) • Aᴴ) 0
  have hQ : A * Aᴴ = Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (2 : ℂ) else 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply]
  have hP : Aᴴ * A = Matrix.of fun _ _ : Fin 2 ↦ (1 : ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply]
  have hQ_pow : ∀ m : ℕ, (A * Aᴴ) ^ (m + 1) =
      ((2 : ℂ) ^ (m + 1)) • (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ℂ) else 0) := by
    intro m
    induction m with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [hQ]
    | succ m ih =>
      rw [pow_succ, ih, hQ]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, pow_succ]
  have hP_pow : ∀ m : ℕ, (Aᴴ * A) ^ (m + 1) =
      ((2 : ℂ) ^ m) • (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℂ)) := by
    intro m
    induction m with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [hP]
    | succ m ih =>
      rw [pow_succ, ih, hP]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, pow_succ] <;> ring
  have hL01 : approxILeft A θ 0 1 = 0 := by
    have h0 := hasSum_matrix_exp_apply J (Sum.inl 0) (Sum.inl 1)
    have h1 := hasSum_even_of_odd_zero h0 (fun k ↦ by
      simp only [J, fromBlocks_offDiag_pow_odd]; simp)
    have hzero : ∀ k : ℕ, ((2 * k).factorial : ℂ)⁻¹ * (J ^ (2 * k)) (Sum.inl 0) (Sum.inl 1) = 0
        := by
      intro k
      simp only [J, fromBlocks_offDiag_pow_even, Matrix.fromBlocks_apply₁₁]
      have hmul : ((θ : ℂ) • A) * (-(θ : ℂ) • Aᴴ) = (-(θ ^ 2 : ℂ)) • (A * Aᴴ) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring
      rw [hmul, smul_pow]
      cases k with
      | zero => simp
      | succ k => rw [hQ_pow k]; simp
    simp_rw [hzero] at h1
    have heq : NormedSpace.exp J (Sum.inl 0) (Sum.inl 1) = approxILeft A θ 0 1 := by
      rw [approxILeft_eq_toBlocks₁₁, omegaOperator_eq_exp_fromBlocks]; rfl
    rw [heq] at h1
    exact h1.unique hasSum_zero
  have hR01 : approxI A θ 0 1 = -1 := by
    have h0 := hasSum_matrix_exp_apply J (Sum.inr 0) (Sum.inr 1)
    have h1 := hasSum_even_of_odd_zero h0 (fun k ↦ by
      simp only [J, fromBlocks_offDiag_pow_odd]; simp)
    have heq : NormedSpace.exp J (Sum.inr 0) (Sum.inr 1) = approxI A θ 0 1 := by
      rw [approxI_eq_toBlocks₂₂, omegaOperator_eq_exp_fromBlocks]; rfl
    rw [heq] at h1
    have hcos : HasSum
        (fun k : ℕ ↦ (1 / 2 : ℂ) * ((((2 * k).factorial : ℂ)⁻¹) * ((-(θ ^ 2 : ℂ)) * 2) ^ k))
        ((1 / 2 : ℂ) * ((Real.cos (θ * Real.sqrt 2) : ℝ) : ℂ)) :=
      (hasSum_cos_mul_sqrt θ (by norm_num : (0 : ℝ) ≤ 2)).mul_left (1 / 2 : ℂ)
    have h0term : HasSum (fun k : ℕ ↦ if k = 0 then (1 / 2 : ℂ) else 0) (1 / 2 : ℂ) :=
      hasSum_ite_eq 0 (1 / 2 : ℂ)
    have hsub := hcos.sub h0term
    have hmatch : ∀ k : ℕ,
        ((2 * k).factorial : ℂ)⁻¹ * (J ^ (2 * k)) (Sum.inr 0) (Sum.inr 1) =
          (1 / 2 : ℂ) * ((((2 * k).factorial : ℂ)⁻¹) * ((-(θ ^ 2 : ℂ)) * 2) ^ k) -
            (if k = 0 then (1 / 2 : ℂ) else 0) := by
      intro k
      simp only [J, fromBlocks_offDiag_pow_even, Matrix.fromBlocks_apply₂₂]
      have hmul : (-(θ : ℂ) • Aᴴ) * ((θ : ℂ) • A) = (-(θ ^ 2 : ℂ)) • (Aᴴ * A) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring
      rw [hmul, smul_pow]
      cases k with
      | zero => simp
      | succ k =>
        rw [hP_pow k]
        simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero, Matrix.smul_apply, Matrix.of_apply,
          smul_eq_mul, mul_one, mul_pow, pow_succ]
        ring
    simp_rw [hmatch] at h1
    have hval := h1.unique hsub
    have harg : θ * Real.sqrt 2 = Real.pi :=
      div_mul_cancel₀ Real.pi (Real.sqrt_ne_zero'.mpr (by norm_num))
    rw [harg, Real.cos_pi] at hval
    rw [hval]
    push_cast
    ring
  intro heq
  have h := congr_fun (congr_fun heq 0) 1
  rw [hL01, hR01] at h
  norm_num at h

end BlockExponentialAndUnitarity

section StabilityAndQuantumEvolution

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_toEuclideanCLM {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ = ‖A‖ :=
  rfl

private lemma isHermitian_l2_opNorm_eq_norm_eigenvalues {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    ‖A‖ = ‖hA.eigenvalues‖ := by
  set U : Matrix m m ℂ := (hA.eigenvectorUnitary : Matrix m m ℂ)
  have hU : U ∈ Matrix.unitaryGroup m ℂ := hA.eigenvectorUnitary.2
  have hnorm_U : ‖U‖ ≤ 1 := by
    have h1 : ‖U‖ * ‖U‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.star_eq_conjTranspose,
        Matrix.mem_unitaryGroup_iff'.mp hU]
      exact l2_opNorm_one_le
    nlinarith [norm_nonneg U]
  have hnorm_sU : ‖star U‖ ≤ 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.l2_opNorm_conjTranspose] using hnorm_U
  set D : Matrix m m ℂ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  have hspec : A = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hD_norm : ‖D‖ = ‖hA.eigenvalues‖ := by
    rw [Matrix.l2_opNorm_diagonal]
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      simpa [Function.comp_apply, RCLike.norm_ofReal] using norm_le_pi_norm hA.eigenvalues i
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      simpa [Function.comp_apply, RCLike.norm_ofReal] using
        norm_le_pi_norm (RCLike.ofReal ∘ hA.eigenvalues : m → ℂ) i
  rw [← hD_norm]
  apply le_antisymm
  · rw [hspec]
    calc ‖U * D * star U‖
        ≤ ‖U * D‖ * ‖star U‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖U‖ * ‖D‖) * 1 :=
          mul_le_mul (Matrix.l2_opNorm_mul _ _) hnorm_sU (norm_nonneg _) (by positivity)
      _ ≤ (1 * ‖D‖) * 1 := by nlinarith [norm_nonneg D]
      _ = ‖D‖ := by ring
  · have hD_eq : D = star U * A * U := by
      have hU_mul : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
      calc D = 1 * D * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (star U * U) * D * (star U * U) := by rw [hU_mul]
        _ = star U * (U * D * star U) * U := by simp only [Matrix.mul_assoc]
        _ = star U * A * U := by rw [← hspec]
    rw [hD_eq]
    calc ‖star U * A * U‖
        ≤ ‖star U * A‖ * ‖U‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖star U‖ * ‖A‖) * 1 :=
          mul_le_mul (Matrix.l2_opNorm_mul _ _) hnorm_U (norm_nonneg _) (by positivity)
      _ ≤ (1 * ‖A‖) * 1 := by nlinarith [norm_nonneg A]
      _ = ‖A‖ := by ring

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Unitarity identity `Ã† Ã + Ĩ† Ĩ = I` (from the bottom-right block of `Ω† Ω = I`). -/
theorem approxA_conjTranspose_mul_self_add_approxI (A : Matrix n n ℂ) (θ : ℝ) :
    (approxA A θ)ᴴ * approxA A θ + (approxI A θ)ᴴ * approxI A θ = 1 := by
  have hU : (omegaOperator A θ)ᴴ * omegaOperator A θ = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (omegaOperator_mem_unitaryGroup A θ)
  have hdecomp : omegaOperator A θ = Matrix.fromBlocks
      (omegaOperator A θ).toBlocks₁₁ (omegaOperator A θ).toBlocks₁₂
      (omegaOperator A θ).toBlocks₂₁ (omegaOperator A θ).toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks _).symm
  have h22 := congr_arg Matrix.toBlocks₂₂ hU
  conv_lhs at h22 =>
    rw [hdecomp, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      Matrix.toBlocks_fromBlocks₂₂]
  have hone : (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ).toBlocks₂₂ = 1 := by
    ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply]
  rw [hone] at h22
  simpa [approxA_eq_toBlocks₁₂, approxI_eq_toBlocks₂₂] using h22

/-- `Ĩ = cos(θ √(A† A))` is Hermitian for every `A` and `θ`. -/
theorem approxI_isHermitian (A : Matrix n n ℂ) (θ : ℝ) : (approxI A θ).IsHermitian := by
  rw [approxI_eq_cfc]
  exact IsSelfAdjoint.cfc

/-- Exact Gram matrix of `Ã`: `Ã† Ã = cfc(λ ↦ sin²(θ √λ), A† A)`, showing that the singular
values of `Ã` are `|sin(θ σ_i(A))|` (Section II, `main.tex:182`). -/
theorem approxA_conjTranspose_mul_self_eq_cfc (A : Matrix n n ℂ) (θ : ℝ) :
    (approxA A θ)ᴴ * approxA A θ =
      cfc (fun lam : ℝ ↦ Real.sin (θ * Real.sqrt lam) ^ 2) (Aᴴ * A) := by
  have hadd := approxA_conjTranspose_mul_self_add_approxI A θ
  have hI_herm : (approxI A θ)ᴴ = approxI A θ := (approxI_isHermitian A θ).eq
  have hsub : (approxA A θ)ᴴ * approxA A θ = 1 - approxI A θ * approxI A θ := by
    rw [hI_herm] at hadd
    exact eq_sub_of_add_eq hadd
  rw [hsub, approxI_eq_cfc]
  have hP : (Aᴴ * A).IsHermitian := (Matrix.posSemidef_conjTranspose_mul_self A).1
  rw [Matrix.IsHermitian.cfc_eq hP, Matrix.IsHermitian.cfc_eq hP,
    Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc]
  have h1 : (1 : Matrix n n ℂ) =
      Unitary.conjStarAlgAut ℂ _ hP.eigenvectorUnitary (Matrix.diagonal fun _ ↦ (1 : ℂ)) := by
    simp [Unitary.conjStarAlgAut_apply, Matrix.diagonal_one]
  conv_lhs => rw [h1]
  rw [← map_mul, ← map_sub, Matrix.diagonal_mul_diagonal, Matrix.diagonal_sub]
  congr 2; ext i
  change (1 : ℂ) - ((Real.cos (θ * Real.sqrt (hP.eigenvalues i)) : ℝ) : ℂ) *
      ((Real.cos (θ * Real.sqrt (hP.eigenvalues i)) : ℝ) : ℂ) =
    ((Real.sin (θ * Real.sqrt (hP.eigenvalues i)) ^ 2 : ℝ) : ℂ)
  norm_cast
  linarith [Real.sin_sq_add_cos_sq (θ * Real.sqrt (hP.eigenvalues i))]

/-- Unconditional stability of the embedded step operator: `‖Ã‖₂ ≤ 1` for every matrix `A`
and evolution parameter `θ`, regardless of the finite-difference stencil (Section II,
`main.tex:182`). -/
theorem approxA_l2_opNorm_le_one (A : Matrix n n ℂ) (θ : ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (approxA A θ)‖ ≤ 1 := by
  rw [l2_opNorm_toEuclideanCLM]
  have hsq : ‖approxA A θ‖ * ‖approxA A θ‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, approxA_conjTranspose_mul_self_eq_cfc]
    have hP : (Aᴴ * A).IsHermitian := (Matrix.posSemidef_conjTranspose_mul_self A).1
    rw [Matrix.IsHermitian.cfc_eq hP, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    have hU : (hP.eigenvectorUnitary : Matrix n n ℂ) ∈ Matrix.unitaryGroup n ℂ :=
      hP.eigenvectorUnitary.2
    have hnorm_U : ‖(hP.eigenvectorUnitary : Matrix n n ℂ)‖ ≤ 1 := by
      have h1 : ‖(hP.eigenvectorUnitary : Matrix n n ℂ)‖ *
          ‖(hP.eigenvectorUnitary : Matrix n n ℂ)‖ ≤ 1 := by
        rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.star_eq_conjTranspose,
          Matrix.mem_unitaryGroup_iff'.mp hU]
        exact l2_opNorm_one_le
      nlinarith [norm_nonneg (hP.eigenvectorUnitary : Matrix n n ℂ)]
    have hnorm_sU : ‖star (hP.eigenvectorUnitary : Matrix n n ℂ)‖ ≤ 1 := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.l2_opNorm_conjTranspose] using hnorm_U
    have hdiag_le : ‖Matrix.diagonal (RCLike.ofReal ∘
        (fun lam : ℝ ↦ Real.sin (θ * Real.sqrt lam) ^ 2) ∘ hP.eigenvalues : n → ℂ)‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Function.comp_apply, Function.comp_apply, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg _)]
      exact Real.sin_sq_le_one _
    calc ‖(hP.eigenvectorUnitary : Matrix n n ℂ) *
            Matrix.diagonal (RCLike.ofReal ∘
              (fun lam : ℝ ↦ Real.sin (θ * Real.sqrt lam) ^ 2) ∘ hP.eigenvalues : n → ℂ) *
            star (hP.eigenvectorUnitary : Matrix n n ℂ)‖
        ≤ ‖(hP.eigenvectorUnitary : Matrix n n ℂ) *
            Matrix.diagonal (RCLike.ofReal ∘
              (fun lam : ℝ ↦ Real.sin (θ * Real.sqrt lam) ^ 2) ∘ hP.eigenvalues : n → ℂ)‖ *
            ‖star (hP.eigenvectorUnitary : Matrix n n ℂ)‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖(hP.eigenvectorUnitary : Matrix n n ℂ)‖ *
            ‖Matrix.diagonal (RCLike.ofReal ∘
              (fun lam : ℝ ↦ Real.sin (θ * Real.sqrt lam) ^ 2) ∘ hP.eigenvalues : n → ℂ)‖) * 1 :=
          mul_le_mul (Matrix.l2_opNorm_mul _ _) hnorm_sU (norm_nonneg _) (by positivity)
      _ ≤ (1 * 1) * 1 := by
          have := mul_le_mul hnorm_U hdiag_le (norm_nonneg _) zero_le_one
          linarith
      _ = 1 := by ring
  nlinarith [norm_nonneg (approxA A θ)]

/-- Unconditional multi-step stability: `‖Ã^k‖₂ ≤ 1` for every `k : ℕ`, `A`, and `θ`
(Section II, `main.tex:125, 182`). -/
theorem approxA_pow_l2_opNorm_le_one (A : Matrix n n ℂ) (θ : ℝ) (k : ℕ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (approxA A θ ^ k)‖ ≤ 1 := by
  rw [l2_opNorm_toEuclideanCLM]
  cases k with
  | zero => simpa using l2_opNorm_one_le (m := n)
  | succ k =>
    calc ‖approxA A θ ^ (k + 1)‖
        ≤ ‖approxA A θ‖ ^ (k + 1) := norm_pow_le' _ (Nat.succ_pos k)
      _ ≤ 1 ^ (k + 1) :=
          pow_le_pow_left₀ (norm_nonneg _)
            (by simpa [l2_opNorm_toEuclideanCLM] using approxA_l2_opNorm_le_one A θ) _
      _ = 1 := one_pow _

/-- Unitary specialization of `Ã`: when `A ∈ U(n)`, `Ã = sin(θ) • A`
(Section II, `main.tex:182`). -/
theorem approxA_of_unitary {A : Matrix n n ℂ} (hA : A ∈ Matrix.unitaryGroup n ℂ) (θ : ℝ) :
    approxA A θ = (Real.sin θ : ℂ) • A := by
  rw [approxA_eq_mul_cfc, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hA,
    ← map_one (algebraMap ℝ (Matrix n n ℂ)), cfc_algebraMap]
  simp only [Real.sqrt_one, mul_one, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul]
  have hsmul : (θ * Real.sinc θ : ℝ) • A = ((θ * Real.sinc θ : ℝ) : ℂ) • A := by
    ext i j; simp [Complex.real_smul]
  rw [hsmul]
  congr 1
  by_cases hθ : θ = 0
  · subst hθ; simp
  · rw [Real.sinc_of_ne_zero hθ]
    norm_cast
    field_simp [hθ]

/-- Unitary specialization of `Ĩ`: when `A ∈ U(n)`, `Ĩ = cos(θ) • I`
(Section II, `main.tex:182`). -/
theorem approxI_of_unitary {A : Matrix n n ℂ} (hA : A ∈ Matrix.unitaryGroup n ℂ) (θ : ℝ) :
    approxI A θ = (Real.cos θ : ℂ) • (1 : Matrix n n ℂ) := by
  rw [approxI_eq_cfc, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hA,
    ← map_one (algebraMap ℝ (Matrix n n ℂ)), cfc_algebraMap]
  simp only [Real.sqrt_one, mul_one, Algebra.algebraMap_eq_smul_one]
  ext i j
  simp [Complex.real_smul]

/-- Postselecting ancilla `|0⟩` after evolving `Ω (|1⟩ ⊗ |φ⟩)` produces the unnormalized state
`Ã |φ⟩` (Eq. (9), `main.tex:184-200`). -/
theorem evolveState_condState_zero (A : Matrix n n ℂ) (θ : ℝ) (φ : EuclideanSpace ℂ n) :
    Cslib.Quantum.condState (0 : Fin 2) (evolveState A θ φ) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (approxA A θ) φ := by
  apply (EuclideanSpace.equiv n ℂ).injective
  ext i
  change (Cslib.Quantum.condState (0 : Fin 2) (evolveState A θ φ)).ofLp i =
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (approxA A θ) φ).ofLp i
  rw [Cslib.Quantum.condState_apply, evolveState_eq_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM,
    Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply, Fin.zero_ne_one, ↓reduceIte,
    zero_mul, mul_zero, Finset.sum_const_zero, zero_add, one_mul, omegaBipartite_eq_reindex,
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, ancillaEquiv_zero,
    ancillaEquiv_one, approxA_eq_toBlocks₁₂, Matrix.toBlocks₁₂, Matrix.of_apply]

/-- Postselecting ancilla `|1⟩` after evolving `Ω (|1⟩ ⊗ |φ⟩)` produces the unnormalized state
`Ĩ |φ⟩` (Eq. (9), `main.tex:184-200`). -/
theorem evolveState_condState_one (A : Matrix n n ℂ) (θ : ℝ) (φ : EuclideanSpace ℂ n) :
    Cslib.Quantum.condState (1 : Fin 2) (evolveState A θ φ) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (approxI A θ) φ := by
  apply (EuclideanSpace.equiv n ℂ).injective
  ext i
  change (Cslib.Quantum.condState (1 : Fin 2) (evolveState A θ φ)).ofLp i =
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (approxI A θ) φ).ofLp i
  rw [Cslib.Quantum.condState_apply, evolveState_eq_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM,
    Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply, Fin.zero_ne_one, ↓reduceIte,
    zero_mul, mul_zero, Finset.sum_const_zero, zero_add, one_mul, omegaBipartite_eq_reindex,
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, ancillaEquiv_one,
    approxI_eq_toBlocks₂₂, Matrix.toBlocks₂₂, Matrix.of_apply]

/-- The reindexed operator `omegaBipartite A θ` is unitary. -/
theorem omegaBipartite_mem_unitaryGroup (A : Matrix n n ℂ) (θ : ℝ) :
    omegaBipartite A θ ∈ Matrix.unitaryGroup (Fin 2 × n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, omegaBipartite_eq_reindex]
  have hU : (omegaOperator A θ)ᴴ * omegaOperator A θ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp (omegaOperator_mem_unitaryGroup A θ)
  ext p q
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm]
  rw [Equiv.sum_comp (ancillaEquiv n) (fun s ↦ star (omegaOperator A θ s (ancillaEquiv n p)) *
    omegaOperator A θ s (ancillaEquiv n q))]
  have hmul : ∑ s : n ⊕ n, star (omegaOperator A θ s (ancillaEquiv n p)) *
      omegaOperator A θ s (ancillaEquiv n q) =
      ((omegaOperator A θ)ᴴ * omegaOperator A θ) (ancillaEquiv n p) (ancillaEquiv n q) := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hmul, hU, Matrix.one_apply, Matrix.one_apply]
  simp

/-- Unitary evolution preserves norm: `‖Ω (|1⟩ ⊗ |φ⟩)‖ = ‖φ‖`. -/
theorem evolveState_norm (A : Matrix n n ℂ) (θ : ℝ) (φ : EuclideanSpace ℂ n) :
    ‖evolveState A θ φ‖ = ‖φ‖ := by
  let ψ := Cslib.Quantum.prodState (Cslib.Quantum.ket (1 : Fin 2)) φ
  have hψ_norm : ‖ψ‖ = ‖φ‖ := by
    rw [Cslib.Quantum.norm_prodState, Cslib.Quantum.norm_ket, one_mul]
  rw [evolveState_eq_toEuclideanCLM, ← hψ_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hU := omegaBipartite_mem_unitaryGroup A θ
  have hinner : ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) (omegaBipartite A θ) ψ,
      Matrix.toEuclideanCLM (𝕜 := ℂ) (omegaBipartite A θ) ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
    have hadj := ContinuousLinearMap.adjoint_inner_left
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (omegaBipartite A θ)) ψ
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (omegaBipartite A θ) ψ)
    rw [← hadj, ← ContinuousLinearMap.comp_apply]
    have hstar : (Matrix.toEuclideanCLM (𝕜 := ℂ) (omegaBipartite A θ)).adjoint =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (omegaBipartite A θ)ᴴ := by
      rw [← ContinuousLinearMap.star_eq_adjoint,
        ← map_star (Matrix.toEuclideanCLM (𝕜 := ℂ)) (omegaBipartite A θ),
        Matrix.star_eq_conjTranspose]
    rw [hstar, ← ContinuousLinearMap.mul_def, ← map_mul, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff'.mp hU, map_one]
    rfl
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
  exact_mod_cast hinner

/-- Born-rule probability of measuring ancilla `|0⟩` (successful time step) equals
`stepSuccessProb A θ φ = ‖Ã |φ⟩‖²` (Section III.B, `main.tex:260`). -/
theorem evolveState_measure_zero (A : Matrix n n ℂ) (θ : ℝ) (φ : EuclideanSpace ℂ n)
    (hφ : ‖φ‖ = 1) :
    (Cslib.Quantum.measure (evolveState A θ φ) (by rw [evolveState_norm, hφ])).map Prod.fst 0 =
      ENNReal.ofReal (stepSuccessProb A θ φ) := by
  rw [Cslib.Quantum.measure_map_fst_apply, evolveState_condState_zero, stepSuccessProb_eq_norm_sq]

/-- Born-rule probability of measuring ancilla `|1⟩` (failed postselection) equals `‖Ĩ |φ⟩‖²`
(Section III.B, `main.tex:260`). -/
theorem evolveState_measure_one (A : Matrix n n ℂ) (θ : ℝ) (φ : EuclideanSpace ℂ n)
    (hφ : ‖φ‖ = 1) :
    (Cslib.Quantum.measure (evolveState A θ φ) (by rw [evolveState_norm, hφ])).map Prod.fst 1 =
      ENNReal.ofReal (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (approxI A θ) φ‖ ^ 2) := by
  rw [Cslib.Quantum.measure_map_fst_apply, evolveState_condState_one]

/-- Conservation of probability across ancilla outcomes:
`‖Ã |φ⟩‖² + ‖Ĩ |φ⟩‖² = ‖φ‖²` (Section III.B, `main.tex:260`). -/
theorem stepSuccessProb_add_failureProb (A : Matrix n n ℂ) (θ : ℝ) (φ : EuclideanSpace ℂ n) :
    stepSuccessProb A θ φ + ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (approxI A θ) φ‖ ^ 2 = ‖φ‖ ^ 2 := by
  rw [stepSuccessProb_eq_norm_sq, ← evolveState_condState_zero, ← evolveState_condState_one,
    ← evolveState_norm A θ φ]
  simp only [EuclideanSpace.norm_sq_eq, Cslib.Quantum.condState_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two]

/-- Worst-case probability bound: `P_min = 1 - ‖Ĩ‖₂² ≤ P(φ) = ‖Ã |φ⟩‖²` for every unit state `φ`
(Section III.B, `main.tex:260`). -/
theorem minSuccessProb_le_stepSuccessProb (A : Matrix n n ℂ) (θ : ℝ) {φ : EuclideanSpace ℂ n}
    (hφ : ‖φ‖ = 1) :
    minSuccessProb A θ ≤ stepSuccessProb A θ φ := by
  rw [minSuccessProb_eq_one_sub_norm_sq]
  have hcons := stepSuccessProb_add_failureProb A θ φ
  rw [hφ, one_pow] at hcons
  have hle : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (approxI A θ) φ‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (approxI A θ)‖ := by
    simpa [hφ] using ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) (approxI A θ)) φ
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (approxI A θ) φ‖ ^ 2 ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (approxI A θ)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  linarith

/-- Sharpness of `P_min`: on any nonempty state space, there exists a unit vector `φ` attaining
`P(φ) = P_min = 1 - ‖Ĩ‖₂²` (Section III.B, `main.tex:260`). -/
theorem exists_unit_stepSuccessProb_eq_minSuccessProb [Nonempty n] (A : Matrix n n ℂ) (θ : ℝ) :
    ∃ φ : EuclideanSpace ℂ n, ‖φ‖ = 1 ∧ stepSuccessProb A θ φ = minSuccessProb A θ := by
  have hH : (approxI A θ).IsHermitian := approxI_isHermitian A θ
  have hnorm_eq : ‖approxI A θ‖ = ‖hH.eigenvalues‖ :=
    isHermitian_l2_opNorm_eq_norm_eigenvalues hH
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : n ↦ ‖hH.eigenvalues i‖)
    Finset.univ_nonempty
  refine ⟨hH.eigenvectorBasis i₀, hH.eigenvectorBasis.orthonormal.1 i₀, ?_⟩
  have hcons := stepSuccessProb_add_failureProb A θ (hH.eigenvectorBasis i₀)
  rw [hH.eigenvectorBasis.orthonormal.1 i₀, one_pow] at hcons
  have heig_act : Matrix.toEuclideanCLM (𝕜 := ℂ) (approxI A θ) (hH.eigenvectorBasis i₀) =
      (hH.eigenvalues i₀ : ℂ) • hH.eigenvectorBasis i₀ := by
    apply (EuclideanSpace.equiv n ℂ).injective
    change (Matrix.toEuclideanCLM (𝕜 := ℂ) (approxI A θ) (hH.eigenvectorBasis i₀)).ofLp = _
    rw [Matrix.ofLp_toEuclideanCLM]
    exact hH.mulVec_eigenvectorBasis i₀
  have hI_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (approxI A θ) (hH.eigenvectorBasis i₀)‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (approxI A θ)‖ := by
    rw [heig_act, norm_smul, hH.eigenvectorBasis.orthonormal.1 i₀, mul_one,
      Complex.norm_real, l2_opNorm_toEuclideanCLM, hnorm_eq]
    apply le_antisymm
    · exact norm_le_pi_norm hH.eigenvalues i₀
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro j
      exact hi₀ j (Finset.mem_univ j)
  rw [minSuccessProb_eq_one_sub_norm_sq, ← hI_norm]
  linarith

end StabilityAndQuantumEvolution

end Papers.arxiv_2312_09784
