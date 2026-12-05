module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedict Bauer, Stefan Gerhold, "The
   Fan-Taussky-Todd inequalities and the Lumer-Phillips theorem", arXiv:2305.14015,
   https://arxiv.org/abs/2305.14015. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import Papers.arxiv_2305_14015.JordanDissipative

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2305_14015.StrictLumerPhillips
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Matrix Semigroup Generalizations of the Fan-Taussky-Todd Inequalities

This module formalizes Sections 3 and 4 (matrix-inequality applications) of Bauer and Gerhold,
`arXiv:2305.14015v1`, under standard Lean axioms.

By the finite-dimensional Lumer-Phillips theorem (`lumer_phillips_matrix`), contractivity of the
Euclidean semigroup `x ↦ exp (x • Q)` for `x ≥ 0` is equivalent to dissipativity of `Q`.
Evaluating the matrix exponentials of the dissipative upper Jordan block `J_n(α)` at
`α = -cos(π / (n + 1))` and of the corner-perturbed upper Jordan block `J̃_n(α)` at
`α = -cos(2π / (2n + 1))` yields one-parameter semigroup generalizations of the first and second
Fan-Taussky-Todd inequalities, a Bessel partial-sum estimate connected to `Real.besselI 0 (2 * x)`,
and strict generalized inequalities from strict dissipativity.

## Main declarations

* `Papers.arxiv_2305_14015.lumer_phillips_matrix`,
  `Papers.arxiv_2305_14015.lumer_phillips_matrix_toEuclideanCLM`: equivalence between semigroup
  contractivity `‖exp (x • Q)‖ ≤ 1` for all `x ≥ 0` and matrix dissipativity `Q.IsDissipative`.
* `Papers.arxiv_2305_14015.exp_smul_superdiagonalShift_apply`,
  `Papers.arxiv_2305_14015.exp_smul_upperJordanBlock_apply`,
  `Papers.arxiv_2305_14015.norm_sq_exp_smul_upperJordanBlock_toEuclideanLin`: exact entrywise
  matrix exponentials of scaled shift matrices and upper Jordan blocks, together with the Euclidean
  squared-norm expansion.
* `Papers.arxiv_2305_14015.generalized_fan_taussky_todd_first`,
  `Papers.arxiv_2305_14015.generalized_fan_taussky_todd_first_fin`,
  `Papers.arxiv_2305_14015.deriv_generalized_ftt_at_zero_yields_ftt_first`: generalized first
  Fan-Taussky-Todd inequality and its explicit derivative-at-zero recovery of the classical
  inequality.
* `Papers.arxiv_2305_14015.sum_bessel_partial_le_exp_cos`,
  `Papers.arxiv_2305_14015.hasSum_besselI_zero_two_mul`,
  `Papers.arxiv_2305_14015.tsum_bessel_partial_eq_besselI_zero_two_mul`: partial-sum bound for
  the series of `I_0(2x)` and its series identification with `Real.besselI 0 (2 * x)`.
* `Papers.arxiv_2305_14015.perturbedTailCoeff`,
  `Papers.arxiv_2305_14015.hasSum_perturbedTailCoeff`,
  `Papers.arxiv_2305_14015.perturbedJordanBlock_zero_pow_apply`,
  `Papers.arxiv_2305_14015.exp_smul_perturbedJordanBlock_apply`: exact powers and matrix
  exponential of the corner-perturbed Jordan block `J̃_n(α)`.
* `Papers.arxiv_2305_14015.generalized_fan_taussky_todd_second_repaired`,
  `Papers.arxiv_2305_14015.generalized_fan_taussky_todd_second_of_last_eq_zero`,
  `Papers.arxiv_2305_14015.generalized_fan_taussky_todd_second_of_eq_one`,
  `Papers.arxiv_2305_14015.sum_sq_perturbedTailCoeff_le_exp_cos`: repaired generalized second
  inequality, exact boundary cases where the printed inequality holds, and repaired Bessel-type
  specialization.
* `Papers.arxiv_2305_14015.strict_generalized_fan_taussky_todd_first`,
  `Papers.arxiv_2305_14015.strict_generalized_fan_taussky_todd_first_fin`,
  `Papers.arxiv_2305_14015.strict_generalized_fan_taussky_todd_second_repaired`: strict
  generalized Fan-Taussky-Todd inequalities for `x > 0` and parameters strictly exceeding the
  dissipativity thresholds.

## Source correspondence

Corresponds to Section 3 and Section 4 of Bauer and
Gerhold, `arXiv:2305.14015v1`:
* `\label{thm:lp}`: `lumer_phillips_matrix`, `lumer_phillips_matrix_toEuclideanCLM`.
* `\label{thm:gftt}`: `exp_smul_superdiagonalShift_apply`, `exp_smul_upperJordanBlock_apply`,
  `norm_sq_exp_smul_upperJordanBlock_toEuclideanLin`, `generalized_fan_taussky_todd_first`,
  `generalized_fan_taussky_todd_first_fin`.
* Derivative-at-zero remark following `\label{thm:gftt}`:
  `hasDerivAt_lhs_generalized_fan_taussky_todd_first`,
  `hasDerivAt_rhs_generalized_fan_taussky_todd_first`,
  `deriv_generalized_ftt_at_zero_yields_ftt_first`.
* `\label{eq:bessel1}`: `sum_bessel_partial_le_exp_cos`, `hasSum_besselI_zero_two_mul`,
  `tsum_bessel_partial_eq_besselI_zero_two_mul`.
* `\label{thm:gftt2}`: `perturbedTailCoeff`, `hasSum_perturbedTailCoeff`,
  `perturbedJordanBlock_zero_pow_apply`, `exp_smul_perturbedJordanBlock_apply`,
  `generalized_fan_taussky_todd_second_repaired`,
  `generalized_fan_taussky_todd_second_of_last_eq_zero`,
  `generalized_fan_taussky_todd_second_of_eq_one`.
* `\label{eq:bessel2}`: `sum_sq_perturbedTailCoeff_le_exp_cos`.
* Section 4 (`ftt_ineq_04.tex`, lines 459–468): `strict_generalized_fan_taussky_todd_first`,
  `strict_generalized_fan_taussky_todd_first_fin`,
  `strict_generalized_fan_taussky_todd_second_repaired`.

## Formalization notes

In `arXiv:2305.14015v1`, Section 3 (`\label{thm:gftt2}` and `\label{eq:bessel2}`), the matrix
`\tilde{J}_n(0)` has `-1 / 2` in the bottom-right `(n - 1, n - 1)` entry. Consequently, the last
column `j = n - 1` of `\exp(x \tilde{J}_n(\alpha))` has `(i, n - 1)` entry
`\exp(\alpha x) * perturbedTailCoeff (n - 1 - i) x` rather than `\exp(\alpha x) x^{n - 1 - i} /
(n - 1 - i)!`, where
`perturbedTailCoeff j x = (-2)^j (\exp(-x / 2) - \sum_{m=0}^{j-1} (-x / 2)^m / m!)`.
Replacing the `k = j` term `(x^j / j!) a_n` in `\label{thm:gftt2}` by `perturbedTailCoeff j x * a_n`
yields `generalized_fan_taussky_todd_second_repaired` and the repaired specialization
`sum_sq_perturbedTailCoeff_le_exp_cos` for `\label{eq:bessel2}`. The literal printed inequality of
`\label{thm:gftt2}` holds verbatim whenever `a_n = 0`
(`generalized_fan_taussky_todd_second_of_last_eq_zero`) or `n = 1`
(`generalized_fan_taussky_todd_second_of_eq_one`), while `Papers.arxiv_2305_14015.Errata` provides
counterexamples at `n = 2`, `x = 2`, and `a = (0, 1)` to both printed formulas.
-/

public section

noncomputable section

open Filter NormedSpace Set
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2305_14015

/-! ### 1. Lumer-Phillips Matrix Semigroup Characterization -/

section LumerPhillips

open scoped Matrix.Norms.L2Operator in
/-- A real `n × n` matrix `Q` generates a contractive Euclidean semigroup `‖exp (x • Q)‖ ≤ 1`
for all `x ≥ 0` if and only if `Q` is dissipative. -/
theorem lumer_phillips_matrix {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    (∀ x : ℝ, 0 ≤ x → ‖NormedSpace.exp (x • Q)‖ ≤ 1) ↔ Q.IsDissipative :=
  Matrix.isDissipative_iff_forall_nonneg_l2_opNorm_exp_le_one.symm

/-- Continuous-linear-map form of the matrix Lumer-Phillips characterization: `Q` is dissipative
if and only if `‖toEuclideanCLM (exp (x • Q))‖ ≤ 1` for all `x ≥ 0`. -/
theorem lumer_phillips_matrix_toEuclideanCLM {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    (∀ x : ℝ, 0 ≤ x → ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (x • Q))‖ ≤ 1) ↔
      Q.IsDissipative :=
  Matrix.isDissipative_iff_forall_nonneg_norm_exp_le_one.symm

end LumerPhillips

/-! ### 2. Matrix Exponential of `J_n(α)` and Generalized First Inequality -/

section GeneralizedFirst

/-- Entrywise formula for the matrix exponential of `x • TauCeti.superdiagonalShift n`:
the `(i, j)` entry is `x^(j - i) / (j - i)!` when `i ≤ j`, and `0` below the diagonal. -/
theorem exp_smul_superdiagonalShift_apply (n : ℕ) (x : ℝ) (i j : Fin n) :
    NormedSpace.exp (x • (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) ℝ)) i j =
      if (i : ℕ) ≤ j then x ^ ((j : ℕ) - i) / (((j : ℕ) - i).factorial : ℝ) else 0 := by
  have hsum := Matrix.exp_series_hasSum_exp_apply
    (x • (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) ℝ)) i j
  have hterm : ∀ k : ℕ,
      (k.factorial⁻¹ : ℚ) •
          ((x • (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) ℝ)) ^ k) i j =
        if (i : ℕ) + k = j then x ^ k / (k.factorial : ℝ) else 0 := by
    intro k
    rw [PaperLib.Matrix.smul_superdiagonalShift_pow, Matrix.smul_apply,
      PaperLib.Matrix.superdiagonalShift_pow_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]
    by_cases h : (i : ℕ) + k = j
    · simp only [h, ↓reduceIte]
      ring
    · simp [h]
  simp_rw [hterm] at hsum
  split_ifs with hij
  · refine hsum.unique ?_
    refine (hasSum_ite_eq ((j : ℕ) - i)
      (x ^ ((j : ℕ) - i) / (((j : ℕ) - i).factorial : ℝ))).congr_fun fun k ↦ ?_
    by_cases hk : k = (j : ℕ) - i
    · subst hk
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.add_sub_cancel' hij) h,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · have hne : (i : ℕ) + k ≠ j := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne,
        ite_eq_right_iff.mpr fun h ↦ absurd h hk]
  · refine hsum.unique ?_
    have hzero : ∀ k : ℕ,
        (if (i : ℕ) + k = (j : ℕ) then x ^ k / (k.factorial : ℝ) else 0) = 0 := fun k ↦ by
      have hne : (i : ℕ) + k ≠ j := by omega
      simp [hne]
    simpa only [hzero] using hasSum_zero

private lemma exp_smul_one_matrix (n : ℕ) (c : ℝ) :
    NormedSpace.exp (c • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      Real.exp c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hdiag : c • (1 : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun _ ↦ c) := by
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [hdiag, Matrix.exp_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Real.exp_eq_exp_ℝ]
  · simp [hij]

/-- Entrywise formula for the matrix exponential of a scaled upper Jordan block
`x • Matrix.upperJordanBlock n α`:
the `(i, j)` entry equals `Real.exp (α * x) * (x^(j - i) / (j - i)!)` when `i ≤ j`, and `0` below
the diagonal. -/
theorem exp_smul_upperJordanBlock_apply (n : ℕ) (α x : ℝ) (i j : Fin n) :
    NormedSpace.exp (x • Matrix.upperJordanBlock n α) i j =
      if (i : ℕ) ≤ j then
        Real.exp (α * x) * (x ^ ((j : ℕ) - i) / (((j : ℕ) - i).factorial : ℝ))
      else 0 := by
  let T : Matrix (Fin n) (Fin n) ℝ := TauCeti.superdiagonalShift n
  have hsplit : x • Matrix.upperJordanBlock n α =
      (α * x) • (1 : Matrix (Fin n) (Fin n) ℝ) + x • T := by
    rw [Matrix.upperJordanBlock_def, smul_add]
    congr 1
    ext u v
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, mul_comm]
  have hcomm : Commute ((α * x) • (1 : Matrix (Fin n) (Fin n) ℝ)) (x • T) :=
    (Commute.one_left (x • T)).smul_left (α * x)
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, exp_smul_one_matrix, smul_mul_assoc,
    one_mul, Matrix.smul_apply, smul_eq_mul, exp_smul_superdiagonalShift_apply]
  split_ifs <;> simp

private lemma sum_Ici_fin_eq_ite {n : ℕ} (m : Fin n) (g : Fin n → ℝ) :
    ∑ k ∈ Finset.Ici m, g k = ∑ k : Fin n, if m ≤ k then g k else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp

private lemma sum_ite_le_range_eq {n : ℕ} (m : Fin n) (g : ℕ → ℕ → ℝ) :
    (∑ k : Fin n, if m ≤ k then g (k : ℕ) ((k : ℕ) + 1) else 0) =
      ∑ r ∈ Finset.range (n - 1 - (m : ℕ) + 1), g ((m : ℕ) + r) ((m : ℕ) + r + 1) := by
  have h1 :
      (∑ k : Fin n, if m ≤ k then g (k : ℕ) ((k : ℕ) + 1) else 0) =
        ∑ col ∈ Finset.range n, if (m : ℕ) ≤ col then g col (col + 1) else 0 := by
    simpa using Fin.sum_univ_eq_sum_range
      (fun col : ℕ ↦ if (m : ℕ) ≤ col then g col (col + 1) else 0) n
  have hsplit := Finset.sum_range_add
    (fun col : ℕ ↦ if (m : ℕ) ≤ col then g col (col + 1) else 0)
    (m : ℕ) (n - 1 - (m : ℕ) + 1)
  have hlen : (m : ℕ) + (n - 1 - (m : ℕ) + 1) = n := by have := m.2; omega
  rw [hlen] at hsplit
  rw [h1, hsplit]
  have hpre :
      (∑ col ∈ Finset.range (m : ℕ), if (m : ℕ) ≤ col then g col (col + 1) else 0) = 0 := by
    refine Finset.sum_eq_zero fun col hcol ↦ ?_
    rw [Finset.mem_range] at hcol
    simp [show ¬ ((m : ℕ) ≤ col) by omega]
  rw [hpre, zero_add]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.le_add_right (m : ℕ) r) h)]

/-- Exact squared Euclidean norm of `(exp (x • Matrix.upperJordanBlock n α)).toEuclideanLin v`. -/
theorem norm_sq_exp_smul_upperJordanBlock_toEuclideanLin (n : ℕ) (α x : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖(NormedSpace.exp (x • Matrix.upperJordanBlock n α)).toEuclideanLin v‖ ^ 2 =
      Real.exp (2 * α * x) *
        ∑ m : Fin n,
          (∑ k ∈ Finset.Ici m,
            x ^ ((k : ℕ) - m) / (((k : ℕ) - m).factorial : ℝ) * v k) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hcoord :
      ((NormedSpace.exp (x • Matrix.upperJordanBlock n α)).toEuclideanLin v) m =
        Real.exp (α * x) *
          ∑ k ∈ Finset.Ici m, x ^ ((k : ℕ) - m) / (((k : ℕ) - m).factorial : ℝ) * v k := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      exp_smul_upperJordanBlock_apply]
    have hite :
        (∑ k : Fin n,
            (if (m : ℕ) ≤ k then
              Real.exp (α * x) * (x ^ ((k : ℕ) - m) / (((k : ℕ) - m).factorial : ℝ))
            else 0) * v k) =
          Real.exp (α * x) *
            ∑ k : Fin n,
              if m ≤ k then x ^ ((k : ℕ) - m) / (((k : ℕ) - m).factorial : ℝ) * v k else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change (if (m : ℕ) ≤ k then _ else 0) * v k =
        Real.exp (α * x) * (if (m : ℕ) ≤ k then _ else 0)
      split_ifs <;> ring
    rw [hite, sum_Ici_fin_eq_ite]
  rw [Real.norm_eq_abs, sq_abs, hcoord, mul_pow, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring_nf

private lemma sum_fin_Ici_upperJordan_eq_range (n : ℕ) (x : ℝ) (a : ℕ → ℝ) :
    ∑ m : Fin n,
        (∑ k ∈ Finset.Ici m,
          x ^ ((k : ℕ) - m) / (((k : ℕ) - m).factorial : ℝ) * a ((k : ℕ) + 1)) ^ 2 =
      ∑ j ∈ Finset.range n,
        (∑ k ∈ Finset.range (j + 1), x ^ k / (k.factorial : ℝ) * a (n - j + k)) ^ 2 := by
  have hrow : ∀ m : Fin n,
      (∑ k ∈ Finset.Ici m,
          x ^ ((k : ℕ) - m) / (((k : ℕ) - m).factorial : ℝ) * a ((k : ℕ) + 1)) =
        ∑ k ∈ Finset.range (n - 1 - (m : ℕ) + 1),
          x ^ k / (k.factorial : ℝ) * a (n - (n - 1 - (m : ℕ)) + k) := fun m ↦ by
    rw [sum_Ici_fin_eq_ite, sum_ite_le_range_eq m (fun c c1 ↦
      x ^ (c - m) / ((c - m).factorial : ℝ) * a c1)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hidx : (m : ℕ) + k + 1 = n - (n - 1 - (m : ℕ)) + k := by have := m.2; omega
    rw [Nat.add_sub_cancel_left, hidx]
  simp_rw [hrow]
  rw [Fin.sum_univ_eq_sum_range
    (fun m ↦ (∑ k ∈ Finset.range (n - 1 - m + 1),
      x ^ k / (k.factorial : ℝ) * a (n - (n - 1 - m) + k)) ^ 2) n]
  exact Finset.sum_range_reflect
    (fun j ↦ (∑ k ∈ Finset.range (j + 1), x ^ k / (k.factorial : ℝ) * a (n - j + k)) ^ 2) n

private lemma sum_Icc_eq_sum_fin_sq (n : ℕ) (a : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 1 n, (a j) ^ 2 = ∑ j : Fin n, (a ((j : ℕ) + 1)) ^ 2 := by
  have hIco : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIco, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel,
    Fin.sum_univ_eq_sum_range (fun k ↦ (a (k + 1)) ^ 2) n]
  simp [add_comm]

private lemma norm_sq_exp_smul_upperJordanBlock_seq (n : ℕ) (α x : ℝ) (a : ℕ → ℝ) :
    ‖(NormedSpace.exp (x • Matrix.upperJordanBlock n α)).toEuclideanLin
        (WithLp.toLp 2 fun i : Fin n ↦ a ((i : ℕ) + 1))‖ ^ 2 =
      Real.exp (2 * α * x) *
        ∑ j ∈ Finset.range n,
          (∑ k ∈ Finset.range (j + 1), x ^ k / (k.factorial : ℝ) * a (n - j + k)) ^ 2 := by
  rw [norm_sq_exp_smul_upperJordanBlock_toEuclideanLin]
  congr 1
  exact sum_fin_Ici_upperJordan_eq_range n x a

private lemma exp_cancel_mul_le {c x L R : ℝ} (h : Real.exp (2 * (-c) * x) * L ≤ R) :
    L ≤ Real.exp (2 * c * x) * R := by
  have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos (2 * c * x)).le
  have hexp : Real.exp (2 * c * x) * Real.exp (2 * (-c) * x) = 1 := by
    rw [← Real.exp_add, show 2 * c * x + 2 * (-c) * x = 0 by ring, Real.exp_zero]
  rwa [← mul_assoc, hexp, one_mul] at hmul

private lemma exp_cancel_mul_lt {c x L R : ℝ} (h : Real.exp (2 * (-c) * x) * L < R) :
    L < Real.exp (2 * c * x) * R := by
  have hmul := mul_lt_mul_of_pos_left h (Real.exp_pos (2 * c * x))
  have hexp : Real.exp (2 * c * x) * Real.exp (2 * (-c) * x) = 1 := by
    rw [← Real.exp_add, show 2 * c * x + 2 * (-c) * x = 0 by ring, Real.exp_zero]
  rwa [← mul_assoc, hexp, one_mul] at hmul

/-- Generalized first Fan-Taussky-Todd inequality: for every `n : ℕ`, `a : ℕ → ℝ`, and `x ≥ 0`,
`∑_{j=0}^{n-1} (∑_{k=0}^j (x^k / k!) a_{n-j+k})^2 ≤ exp(2x cos(π / (n + 1))) ∑_{j=1}^n a_j^2`.
-/
theorem generalized_fan_taussky_todd_first (n : ℕ) (a : ℕ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ j ∈ Finset.range n,
        (∑ k ∈ Finset.range (j + 1), x ^ k / (k.factorial : ℝ) * a (n - j + k)) ^ 2 ≤
      Real.exp (2 * x * Real.cos (Real.pi / ((n : ℝ) + 1))) *
        (∑ j ∈ Finset.Icc 1 n, (a j) ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · let c : ℝ := Real.cos (Real.pi / ((n : ℝ) + 1))
    have hdiss : (Matrix.upperJordanBlock n (-c)).IsDissipative :=
      (isDissipative_upperJordanBlock_iff hn (-c)).mpr le_rfl
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ a ((i : ℕ) + 1))
    have hsq : ‖(NormedSpace.exp (x • Matrix.upperJordanBlock n (-c))).toEuclideanLin v‖ ^ 2 ≤
        ‖v‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hdiss.norm_exp_smul_toEuclideanLin_le hx v) 2
    rw [norm_sq_exp_smul_upperJordanBlock_seq, EuclideanSpace.norm_sq_eq] at hsq
    have hv : (∑ i : Fin n, ‖v i‖ ^ 2) = ∑ j ∈ Finset.Icc 1 n, (a j) ^ 2 := by
      rw [sum_Icc_eq_sum_fin_sq]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [v]
    rw [hv] at hsq
    have hle := exp_cancel_mul_le hsq
    rwa [show 2 * c * x = 2 * x * Real.cos (Real.pi / ((n : ℝ) + 1)) by
      dsimp [c]; ring] at hle

/-- Unconstrained `Fin n → ℝ` form of the generalized first Fan-Taussky-Todd inequality. -/
theorem generalized_fan_taussky_todd_first_fin (n : ℕ) (v : Fin n → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ m : Fin n,
        (∑ k ∈ Finset.Ici m,
          x ^ ((k : ℕ) - m) / (((k : ℕ) - m).factorial : ℝ) * v k) ^ 2 ≤
      Real.exp (2 * x * Real.cos (Real.pi / ((n : ℝ) + 1))) * (∑ k : Fin n, (v k) ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · let c : ℝ := Real.cos (Real.pi / ((n : ℝ) + 1))
    have hdiss : (Matrix.upperJordanBlock n (-c)).IsDissipative :=
      (isDissipative_upperJordanBlock_iff hn (-c)).mpr le_rfl
    let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    have hsq : ‖(NormedSpace.exp (x • Matrix.upperJordanBlock n (-c))).toEuclideanLin w‖ ^ 2 ≤
        ‖w‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hdiss.norm_exp_smul_toEuclideanLin_le hx w) 2
    rw [norm_sq_exp_smul_upperJordanBlock_toEuclideanLin, EuclideanSpace.norm_sq_eq] at hsq
    have hw : (∑ k : Fin n, ‖w k‖ ^ 2) = ∑ k : Fin n, (v k) ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by simp [w]
    rw [hw] at hsq
    have hle := exp_cancel_mul_le hsq
    change _ ≤ Real.exp (2 * c * x) * (∑ k : Fin n, (v k) ^ 2) at hle
    rwa [show 2 * c * x = 2 * x * Real.cos (Real.pi / ((n : ℝ) + 1)) by
      dsimp [c]; ring] at hle

/-- At `x = 0`, the left-hand side of the generalized first Fan-Taussky-Todd inequality reduces to
`∑_{j=1}^n a_j^2`, matching the right-hand side. -/
theorem generalized_fan_taussky_todd_first_eq_at_zero (n : ℕ) (a : ℕ → ℝ) :
    ∑ j ∈ Finset.range n,
        (∑ k ∈ Finset.range (j + 1), (0 : ℝ) ^ k / (k.factorial : ℝ) * a (n - j + k)) ^ 2 =
      Real.exp (2 * 0 * Real.cos (Real.pi / ((n : ℝ) + 1))) *
        (∑ j ∈ Finset.Icc 1 n, (a j) ^ 2) := by
  have hinner : ∀ j : ℕ,
      (∑ k ∈ Finset.range (j + 1), (0 : ℝ) ^ k / (k.factorial : ℝ) * a (n - j + k)) =
        a (n - j) := fun j ↦ by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [hk]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos j)) h0
  simp_rw [hinner, mul_zero, zero_mul, Real.exp_zero, one_mul]
  have hcon :
      (∑ j ∈ Finset.range n, (a (n - j)) ^ 2) =
        ∑ j ∈ Finset.range n, (a (1 + (n - 1 - j))) ^ 2 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [show 1 + (n - 1 - j) = n - j by omega]
  have hIco : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hcon, Finset.sum_range_reflect (fun r ↦ (a (1 + r)) ^ 2) n,
    hIco, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]

/-- Derivative at `x = 0` of the left-hand side of the generalized first Fan-Taussky-Todd
inequality. -/
theorem hasDerivAt_lhs_generalized_fan_taussky_todd_first (n : ℕ) (a : ℕ → ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ ∑ j ∈ Finset.range n,
        (∑ k ∈ Finset.range (j + 1), x ^ k / (k.factorial : ℝ) * a (n - j + k)) ^ 2)
      (2 * ∑ k ∈ Finset.Ico 1 n, a k * a (k + 1)) 0 := by
  let g : ℕ → ℝ → ℝ := fun j x ↦
    ∑ k ∈ Finset.range (j + 1), x ^ k / (k.factorial : ℝ) * a (n - j + k)
  have hg0 : ∀ j : ℕ, g j 0 = a (n - j) := fun j ↦ by
    dsimp [g]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [hk]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos j)) h0
  have hgd : ∀ j : ℕ,
      HasDerivAt (g j) (if 1 ≤ j then a (n - j + 1) else 0) 0 := fun j ↦ by
    have hterm : ∀ k ∈ Finset.range (j + 1),
        HasDerivAt (fun x : ℝ ↦ x ^ k / (k.factorial : ℝ) * a (n - j + k))
          (if k = 1 then a (n - j + 1) else 0) 0 := fun k _ ↦ by
      have hd := ((hasDerivAt_pow k (0 : ℝ)).div_const (k.factorial : ℝ)).mul_const
        (a (n - j + k))
      refine hd.congr_deriv ?_
      rcases k with _ | _ | k
      · simp
      · simp
      · simp [pow_succ]
    have hsum :
        HasDerivAt (g j) (∑ k ∈ Finset.range (j + 1), if k = 1 then a (n - j + 1) else 0) 0 :=
      (HasDerivAt.sum hterm).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦
          (Finset.sum_apply x (Finset.range (j + 1))
            (fun k y ↦ y ^ k / (k.factorial : ℝ) * a (n - j + k))).symm)
    refine hsum.congr_deriv ?_
    split_ifs with hj
    · rw [Finset.sum_eq_single 1]
      · simp
      · intro k _ hk; simp [hk]
      · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1
    · refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      simp [show k ≠ 1 by omega]
  have hsq : ∀ j ∈ Finset.range n,
      HasDerivAt (fun x : ℝ ↦ (g j x) ^ 2)
        (2 * (if 1 ≤ j then a (n - j) * a (n - j + 1) else 0)) 0 := fun j _ ↦ by
    have hd := (hgd j).pow 2
    refine hd.congr_deriv ?_
    rw [hg0 j]
    split_ifs <;> simp
    ring
  have htot :
      HasDerivAt
        (fun x : ℝ ↦ ∑ j ∈ Finset.range n,
          (∑ k ∈ Finset.range (j + 1), x ^ k / (k.factorial : ℝ) * a (n - j + k)) ^ 2)
        (∑ j ∈ Finset.range n, 2 * (if 1 ≤ j then a (n - j) * a (n - j + 1) else 0)) 0 :=
    (HasDerivAt.sum hsq).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦
        (Finset.sum_apply x (Finset.range n) (fun j y ↦ (g j y) ^ 2)).symm)
  refine htot.congr_deriv ?_
  rw [← Finset.mul_sum]
  congr 1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Finset.sum_range_succ']
    simp only [show ¬ (1 ≤ (0 : ℕ)) by decide, ↓reduceIte, add_zero]
    rw [Finset.sum_Ico_eq_sum_range]
    have hshift :
        (∑ j ∈ Finset.range m,
            if 1 ≤ j + 1 then a (m + 1 - (j + 1)) * a (m + 1 - (j + 1) + 1) else 0) =
          ∑ j ∈ Finset.range m, a (m - j) * a (m - j + 1) :=
      Finset.sum_congr rfl fun j _ ↦ by simp
    rw [hshift]
    have hcon :
        (∑ j ∈ Finset.range m, a (m - j) * a (m - j + 1)) =
          ∑ j ∈ Finset.range m, a (1 + (m - 1 - j)) * a (1 + (m - 1 - j) + 1) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [show 1 + (m - 1 - j) = m - j by omega]
    rw [hcon]
    simpa [Nat.add_sub_cancel] using
      Finset.sum_range_reflect (fun r ↦ a (1 + r) * a (1 + r + 1)) m

/-- Derivative at `x = 0` of the right-hand side of the generalized first Fan-Taussky-Todd
inequality. -/
theorem hasDerivAt_rhs_generalized_fan_taussky_todd_first (n : ℕ) (a : ℕ → ℝ) :
    HasDerivAt
      (fun x : ℝ ↦
        Real.exp (2 * x * Real.cos (Real.pi / ((n : ℝ) + 1))) *
          (∑ j ∈ Finset.Icc 1 n, (a j) ^ 2))
      (2 * Real.cos (Real.pi / ((n : ℝ) + 1)) * (∑ j ∈ Finset.Icc 1 n, (a j) ^ 2)) 0 := by
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x * Real.cos (Real.pi / ((n : ℝ) + 1)))
      (2 * Real.cos (Real.pi / ((n : ℝ) + 1))) 0 := by
    have hid := ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const
      (Real.cos (Real.pi / ((n : ℝ) + 1)))
    simpa [mul_assoc] using hid
  have hexp := ((Real.hasDerivAt_exp _).comp 0 hlin).mul_const (∑ j ∈ Finset.Icc 1 n, (a j) ^ 2)
  refine hexp.congr_deriv ?_
  simp [mul_assoc]

/-- First-order recovery remark: differentiating both sides of the generalized first
Fan-Taussky-Todd inequality at `x = 0` yields the classical first Fan-Taussky-Todd inequality. -/
theorem deriv_generalized_ftt_at_zero_yields_ftt_first (n : ℕ) (a : ℕ → ℝ)
    (ha₀ : a 0 = 0) (haₙ : a (n + 1) = 0) :
    2 * (1 - Real.cos (Real.pi / ((n : ℝ) + 1))) * (∑ k ∈ Finset.Icc 1 n, (a k) ^ 2) ≤
      ∑ k ∈ Finset.Icc 1 (n + 1), (a k - a (k - 1)) ^ 2 := by
  let L : ℝ → ℝ := fun x ↦
    ∑ j ∈ Finset.range n,
      (∑ k ∈ Finset.range (j + 1), x ^ k / (k.factorial : ℝ) * a (n - j + k)) ^ 2
  let R : ℝ → ℝ := fun x ↦
    Real.exp (2 * x * Real.cos (Real.pi / ((n : ℝ) + 1))) *
      (∑ j ∈ Finset.Icc 1 n, (a j) ^ 2)
  have hL0 : L 0 = R 0 := generalized_fan_taussky_todd_first_eq_at_zero n a
  have hdL := hasDerivAt_lhs_generalized_fan_taussky_todd_first n a
  have hdR := hasDerivAt_rhs_generalized_fan_taussky_todd_first n a
  have hslopeL : Tendsto (slope L 0) (𝓝[>] (0 : ℝ))
      (𝓝 (2 * ∑ k ∈ Finset.Ico 1 n, a k * a (k + 1))) :=
    (hasDerivAt_iff_tendsto_slope.mp hdL).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ hy ↦ ne_of_gt hy)
  have hslopeR : Tendsto (slope R 0) (𝓝[>] (0 : ℝ))
      (𝓝 (2 * Real.cos (Real.pi / ((n : ℝ) + 1)) * (∑ j ∈ Finset.Icc 1 n, (a j) ^ 2))) :=
    (hasDerivAt_iff_tendsto_slope.mp hdR).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ hy ↦ ne_of_gt hy)
  have hle_slope : ∀ᶠ x in 𝓝[>] (0 : ℝ), slope L 0 x ≤ slope R 0 x := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [slope_def_field, slope_def_field, sub_zero, hL0]
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (generalized_fan_taussky_todd_first n a hx.le) (R 0)) hx.le
  have hd_le := le_of_tendsto_of_tendsto hslopeL hslopeR hle_slope
  have hquad :
      ∑ k ∈ Finset.Icc 1 (n + 1), (a k - a (k - 1)) ^ 2 =
        2 * (∑ k ∈ Finset.Icc 1 n, (a k) ^ 2) - 2 * (∑ k ∈ Finset.Ico 1 n, a k * a (k + 1)) := by
    have hexp : ∀ k ∈ Finset.Icc 1 (n + 1),
        (a k - a (k - 1)) ^ 2 = (a k) ^ 2 + (a (k - 1)) ^ 2 - 2 * (a (k - 1) * a k) := fun _ _ ↦ by
      ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    have h1 : ∑ k ∈ Finset.Icc 1 (n + 1), (a k) ^ 2 = ∑ k ∈ Finset.Icc 1 n, (a k) ^ 2 := by
      have hI : Finset.Icc 1 (n + 1) = Insert.insert (n + 1) (Finset.Icc 1 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp), haₙ, sq, mul_zero, zero_add]
    have h2 : ∑ k ∈ Finset.Icc 1 (n + 1), (a (k - 1)) ^ 2 = ∑ k ∈ Finset.Icc 1 n, (a k) ^ 2 := by
      have hIco1 : Finset.Icc 1 (n + 1) = Finset.Ico 1 (n + 2) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      have hIco2 : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hIco1, Finset.sum_Ico_eq_sum_range, show n + 2 - 1 = n + 1 by omega,
        Finset.sum_range_succ']
      simp only [Nat.sub_self, ha₀, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero]
      rw [hIco2, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [add_comm]
    have h3 : ∑ k ∈ Finset.Icc 1 (n + 1), a (k - 1) * a k =
        ∑ k ∈ Finset.Ico 1 n, a k * a (k + 1) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [ha₀]
      · have hI : Finset.Icc 1 (n + 1) = Insert.insert (n + 1) (Finset.Icc 1 n) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp), Nat.add_sub_cancel, haₙ, mul_zero, zero_add]
        have hI1 : Finset.Icc 1 n = Insert.insert 1 (Finset.Ico 2 (n + 1)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hI1, Finset.sum_insert (by simp), Nat.sub_self, ha₀, zero_mul, zero_add]
        rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range,
          show n + 1 - 2 = n - 1 by omega]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show 2 + k - 1 = 1 + k by omega, show 2 + k = 1 + k + 1 by omega]
    rw [h1, h2, h3]
    ring
  rw [hquad]
  linarith

end GeneralizedFirst

/-! ### 3. Modified Bessel Partial-Sum Estimate -/

section BesselPartial

/-- Partial-sum upper bound for `I_0(2x)`: for every `n : ℕ` and `x ≥ 0`,
`∑_{j=0}^{n-1} x^{2j} / (j!)^2 ≤ exp(2x cos(π / (n + 1)))`. -/
theorem sum_bessel_partial_le_exp_cos (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ j ∈ Finset.range n, x ^ (2 * j) / ((j.factorial : ℝ) ^ 2) ≤
      Real.exp (2 * x * Real.cos (Real.pi / ((n : ℝ) + 1))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Real.exp_nonneg]
  · let a : ℕ → ℝ := fun k ↦ if k = n then 1 else 0
    have hg := generalized_fan_taussky_todd_first n a hx
    have hL :
        (∑ j ∈ Finset.range n,
            (∑ k ∈ Finset.range (j + 1), x ^ k / (k.factorial : ℝ) * a (n - j + k)) ^ 2) =
          ∑ j ∈ Finset.range n, x ^ (2 * j) / ((j.factorial : ℝ) ^ 2) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hinner :
          (∑ k ∈ Finset.range (j + 1), x ^ k / (k.factorial : ℝ) * a (n - j + k)) =
            x ^ j / (j.factorial : ℝ) := by
        rw [Finset.sum_eq_single j]
        · have hidx : n - j + j = n := Nat.sub_add_cancel hj.le
          simp [a, hidx]
        · intro k hk hne
          rw [Finset.mem_range] at hk
          have hidx : n - j + k ≠ n := by omega
          simp [a, hidx]
        · intro hmem
          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self j)) hmem
      rw [hinner, div_pow, ← pow_mul, mul_comm j 2]
    have hR : ∑ j ∈ Finset.Icc 1 n, (a j) ^ 2 = 1 := by
      rw [Finset.sum_eq_single n]
      · simp [a]
      · intro k _ hne; simp [a, hne]
      · intro hmem; exact absurd (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩) hmem
    rw [hL, hR, mul_one] at hg
    exact hg

/-- Exact series identification of the Bessel partial-sum terms with `Real.besselI 0 (2 * x)`:
`∑_{j=0}^∞ x^{2j} / (j!)^2 = I_0(2x)`. -/
theorem hasSum_besselI_zero_two_mul (x : ℝ) :
    HasSum (fun j : ℕ ↦ x ^ (2 * j) / ((j.factorial : ℝ) ^ 2)) (Real.besselI 0 (2 * x)) := by
  have hc : HasSum (fun j : ℕ ↦
      (((2 * x : ℝ) : ℂ) / 2) ^ (2 * (j : ℂ) + 0) /
        (j.factorial * Complex.Gamma (j + 0 + 1)))
      (Complex.besselI ((0 : ℝ) : ℂ) ((2 * x : ℝ) : ℂ)) := by
    simpa using Complex.hasSum_besselI 0 ((2 * x : ℝ) : ℂ)
  have hre := hc.map Complex.reCLM.toAddMonoidHom Complex.reCLM.continuous
  have hb : ((Complex.reCLM : ℂ →L[ℝ] ℝ).toAddMonoidHom
      (Complex.besselI ((0 : ℝ) : ℂ) ((2 * x : ℝ) : ℂ))) = Real.besselI 0 (2 * x) := by
    simpa [Complex.reCLM_apply] using Complex.besselI_ofReal_re 0 (2 * x)
  rw [hb] at hre
  refine hre.congr_fun fun j ↦ ?_
  have hdiv : ((2 * x : ℝ) : ℂ) / 2 = (x : ℂ) := by push_cast; ring
  have hpow : (x : ℂ) ^ (2 * (j : ℂ) + 0) = ((x ^ (2 * j) : ℝ) : ℂ) := by
    rw [add_zero, show (2 : ℂ) * (j : ℂ) = ((2 * j : ℕ) : ℂ) by push_cast; ring,
      Complex.cpow_natCast, Complex.ofReal_pow]
  have hgam : Complex.Gamma ((j : ℂ) + 0 + 1) = (j.factorial : ℂ) := by
    rw [add_zero, Complex.Gamma_nat_eq_factorial]
  have hterm :
      (((2 * x : ℝ) : ℂ) / 2) ^ (2 * (j : ℂ) + 0) /
          (j.factorial * Complex.Gamma (j + 0 + 1)) =
        (((x ^ (2 * j) / ((j.factorial : ℝ) ^ 2) : ℝ) : ℂ)) := by
    rw [hdiv, hpow, hgam]
    push_cast
    ring
  dsimp only [Function.comp_apply]
  rw [hterm]
  exact (Complex.ofReal_re _).symm

/-- `tsum` identification of `∑' j : ℕ, x ^ (2 * j) / (j!)^2` with `Real.besselI 0 (2 * x)`. -/
theorem tsum_bessel_partial_eq_besselI_zero_two_mul (x : ℝ) :
    ∑' j : ℕ, x ^ (2 * j) / ((j.factorial : ℝ) ^ 2) = Real.besselI 0 (2 * x) :=
  (hasSum_besselI_zero_two_mul x).tsum_eq

end BesselPartial

/-! ### 4. Matrix Exponential of `J̃_n(α)` and Repaired Second Generalized Inequality -/

section PerturbedGeneralization

/-- Tail coefficient appearing in the last column `j = n - 1` of `exp(x • J̃_n(0))`:
`perturbedTailCoeff j x = (-2)^j * (exp(-x / 2) - ∑_{m < j} (-x / 2)^m / m!)`. -/
def perturbedTailCoeff (j : ℕ) (x : ℝ) : ℝ :=
  (-2 : ℝ) ^ j * (Real.exp (-x / 2) - ∑ m ∈ Finset.range j, (-x / 2) ^ m / (m.factorial : ℝ))

/-- Definitional expansion of `perturbedTailCoeff`. -/
theorem perturbedTailCoeff_def (j : ℕ) (x : ℝ) :
    perturbedTailCoeff j x =
      (-2 : ℝ) ^ j *
        (Real.exp (-x / 2) - ∑ m ∈ Finset.range j, (-x / 2) ^ m / (m.factorial : ℝ)) := by
  rfl

/-- Base value `perturbedTailCoeff 0 x = Real.exp (-x / 2)`. -/
@[simp, grind =]
theorem perturbedTailCoeff_zero (x : ℝ) : perturbedTailCoeff 0 x = Real.exp (-x / 2) := by
  simp [perturbedTailCoeff_def]

/-- Evaluation at `x = 0`: `perturbedTailCoeff j 0 = if j = 0 then 1 else 0`. -/
@[simp]
theorem perturbedTailCoeff_at_zero (j : ℕ) : perturbedTailCoeff j 0 = if j = 0 then 1 else 0 := by
  rcases j with _ | j
  · simp
  · rw [perturbedTailCoeff_def]
    simp only [Nat.succ_ne_zero, ↓reduceIte, neg_zero, zero_div, Real.exp_zero]
    rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    have hzero : (∑ m ∈ Finset.range j, (0 : ℝ) ^ (m + 1) / (((m + 1).factorial : ℕ) : ℝ)) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by simp [pow_succ]
    rw [hzero, zero_add, sub_self, mul_zero]

/-- Recurrence relation:
`perturbedTailCoeff (j + 1) x = -2 * perturbedTailCoeff j x + 2 * (x ^ j / j!)`. -/
theorem perturbedTailCoeff_succ (j : ℕ) (x : ℝ) :
    perturbedTailCoeff (j + 1) x =
      -2 * perturbedTailCoeff j x + 2 * (x ^ j / (j.factorial : ℝ)) := by
  rw [perturbedTailCoeff_def, perturbedTailCoeff_def, Finset.sum_range_succ, pow_succ']
  have hpow : (-2 : ℝ) ^ j * (-x / 2) ^ j = x ^ j := by
    rw [← mul_pow]
    congr 1
    ring
  calc
    (-2 : ℝ) * (-2 : ℝ) ^ j *
        (Real.exp (-x / 2) -
          (∑ m ∈ Finset.range j, (-x / 2) ^ m / (m.factorial : ℝ) +
            (-x / 2) ^ j / (j.factorial : ℝ)))
      = -2 * ((-2 : ℝ) ^ j *
          (Real.exp (-x / 2) - ∑ m ∈ Finset.range j, (-x / 2) ^ m / (m.factorial : ℝ))) +
        2 * (((-2 : ℝ) ^ j * (-x / 2) ^ j) / (j.factorial : ℝ)) := by ring
    _ = -2 * ((-2 : ℝ) ^ j *
          (Real.exp (-x / 2) - ∑ m ∈ Finset.range j, (-x / 2) ^ m / (m.factorial : ℝ))) +
        2 * (x ^ j / (j.factorial : ℝ)) := by rw [hpow]

/-- Alternative recurrence form
`perturbedTailCoeff j x = x ^ j / j! - (1 / 2) * perturbedTailCoeff (j + 1) x`. -/
theorem perturbedTailCoeff_eq_sub_half_succ (j : ℕ) (x : ℝ) :
    perturbedTailCoeff j x =
      x ^ j / (j.factorial : ℝ) - (1 / 2 : ℝ) * perturbedTailCoeff (j + 1) x := by
  linarith [perturbedTailCoeff_succ j x]

/-- Power-series representation of `perturbedTailCoeff j x`:
`∑_{m=0}^∞ (-1 / 2)^m * x^{j + m} / (j + m)! = perturbedTailCoeff j x`. -/
theorem hasSum_perturbedTailCoeff (j : ℕ) (x : ℝ) :
    HasSum (fun m : ℕ ↦ (-1 / 2 : ℝ) ^ m * (x ^ (j + m) / (((j + m).factorial : ℝ))))
      (perturbedTailCoeff j x) := by
  induction j with
  | zero =>
    rw [perturbedTailCoeff_zero]
    have hexp : HasSum (fun m : ℕ ↦ (m.factorial⁻¹ : ℝ) * (-x / 2) ^ m) (Real.exp (-x / 2)) := by
      simpa only [smul_eq_mul, Real.exp_eq_exp_ℝ] using
        NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (-x / 2)
    refine hexp.congr_fun fun m ↦ ?_
    rw [zero_add, show (-x / 2 : ℝ) = (-1 / 2 : ℝ) * x by ring, mul_pow]
    ring
  | succ j ih =>
    have hshift := (hasSum_nat_add_iff' 1).mpr ih
    simp only [Finset.sum_range_one, pow_zero, one_mul, add_zero] at hshift
    have hmul := hshift.mul_left (-2 : ℝ)
    rw [show (-2 : ℝ) * (perturbedTailCoeff j x - x ^ j / (j.factorial : ℝ)) =
        perturbedTailCoeff (j + 1) x by rw [perturbedTailCoeff_succ]; ring] at hmul
    refine hmul.congr_fun fun m ↦ ?_
    rw [pow_succ', show j + (m + 1) = j + 1 + m by omega]
    ring

/-- Exact entrywise power formula for `(perturbedJordanBlock n 0) ^ k`. -/
theorem perturbedJordanBlock_zero_pow_apply {n : ℕ} (k : ℕ) (i j : Fin n) :
    ((perturbedJordanBlock n 0) ^ k) i j =
      if (j : ℕ) + 1 < n then
        if (i : ℕ) + k = j then 1 else 0
      else
        if n - 1 - (i : ℕ) ≤ k then (-1 / 2 : ℝ) ^ (k - (n - 1 - (i : ℕ))) else 0 := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hjn : (i : ℕ) + 1 < n
      · simp [hjn]
      · have hle : n - 1 - (i : ℕ) ≤ 0 := by have := i.2; omega
        simp [hjn, hle]
    · have hne : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
      by_cases hjn : (j : ℕ) + 1 < n
      · simp [hij, hjn, hne]
      · have hnot : ¬ (n - 1 - (i : ℕ) ≤ 0) := by have := i.2; have := j.2; omega
        simp [hij, hjn, hnot]
  | succ k ih =>
    by_cases hjn : (j : ℕ) + 1 < n
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjn h), pow_succ, Matrix.mul_apply]
      rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
      · have hzero :
            (∑ l : Fin n,
                ((perturbedJordanBlock n 0) ^ k) i l * perturbedJordanBlock n 0 l j) = 0 := by
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          by_cases hlj : l = j
          · subst hlj
            rw [perturbedJordanBlock_apply_diag_of_lt 0 hjn, mul_zero]
          · rw [perturbedJordanBlock_apply_of_ne 0 hlj (by omega), mul_zero]
        rw [hzero, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
      · let l₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
        have hl₀_lt : (l₀ : ℕ) + 1 < n := by dsimp [l₀]; omega
        rw [Finset.sum_eq_single l₀]
        · rw [perturbedJordanBlock_apply_superdiag 0 (by dsimp [l₀]; omega), mul_one, ih i l₀,
            ite_eq_left_iff.mpr (fun h ↦ absurd hl₀_lt h)]
          have hiff : (i : ℕ) + k = (l₀ : ℕ) ↔ (i : ℕ) + (k + 1) = (j : ℕ) := by
            dsimp [l₀]; omega
          simp [hiff]
        · intro l _ hne
          by_cases hlj : l = j
          · subst hlj
            rw [perturbedJordanBlock_apply_diag_of_lt 0 hjn, mul_zero]
          · have hneq : (j : ℕ) ≠ (l : ℕ) + 1 := fun h ↦
              hne (Fin.ext (by dsimp [l₀]; omega))
            rw [perturbedJordanBlock_apply_of_ne 0 hlj hneq, mul_zero]
        · intro hmem
          exact absurd (Finset.mem_univ l₀) hmem
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjn), pow_succ', Matrix.mul_apply]
      have hjlast : (j : ℕ) + 1 = n := by have := j.2; omega
      by_cases hilast : (i : ℕ) + 1 = n
      · rw [Finset.sum_eq_single i]
        · have hdiag : perturbedJordanBlock n 0 i i = -1 / 2 := by
            rw [perturbedJordanBlock_apply_corner 0 hilast]; ring
          rw [hdiag, ih i j, ite_eq_right_iff.mpr (fun h ↦ absurd h hjn)]
          have hle0 : n - 1 - (i : ℕ) ≤ k := by omega
          have hle1 : n - 1 - (i : ℕ) ≤ k + 1 := by omega
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle0 h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hle1 h),
            show k - (n - 1 - (i : ℕ)) = k by omega,
            show k + 1 - (n - 1 - (i : ℕ)) = k + 1 by omega, pow_succ']
        · intro l _ hne
          have hsup : (l : ℕ) ≠ (i : ℕ) + 1 := by have := l.2; omega
          rw [perturbedJordanBlock_apply_of_ne 0 hne.symm hsup, zero_mul]
        · intro hmem
          exact absurd (Finset.mem_univ i) hmem
      · have hilt : (i : ℕ) + 1 < n := by have := i.2; omega
        let l₀ : Fin n := ⟨(i : ℕ) + 1, hilt⟩
        rw [Finset.sum_eq_single l₀]
        · rw [perturbedJordanBlock_apply_superdiag 0 (by dsimp [l₀]), one_mul, ih l₀ j,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hjn)]
          have hle_iff : n - 1 - (l₀ : ℕ) ≤ k ↔ n - 1 - (i : ℕ) ≤ k + 1 := by
            dsimp [l₀]; omega
          by_cases hle : n - 1 - (i : ℕ) ≤ k + 1
          · have hle' : n - 1 - (l₀ : ℕ) ≤ k := hle_iff.mpr hle
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle' h),
              ite_eq_left_iff.mpr (fun h ↦ absurd hle h),
              show k - (n - 1 - (l₀ : ℕ)) = k + 1 - (n - 1 - (i : ℕ)) by dsimp [l₀]; omega]
          · have hle' : ¬ (n - 1 - (l₀ : ℕ) ≤ k) := fun h ↦ hle (hle_iff.mp h)
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle'),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hle)]
        · intro l _ hne
          by_cases hileq : i = l
          · subst hileq
            rw [perturbedJordanBlock_apply_diag_of_lt 0 hilt, zero_mul]
          · have hsup : (l : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ hne (Fin.ext (by dsimp [l₀]; exact h))
            rw [perturbedJordanBlock_apply_of_ne 0 hileq hsup, zero_mul]
        · intro hmem
          exact absurd (Finset.mem_univ l₀) hmem

private lemma exp_smul_perturbedJordanBlock_zero_apply {n : ℕ} (x : ℝ)
    (i j : Fin n) :
    NormedSpace.exp (x • perturbedJordanBlock n 0) i j =
      if (j : ℕ) < i then 0
      else if (j : ℕ) + 1 < n then x ^ ((j : ℕ) - i) / (((j : ℕ) - i).factorial : ℝ)
      else perturbedTailCoeff (n - 1 - i) x := by
  have hsum := Matrix.exp_series_hasSum_exp_apply (x • perturbedJordanBlock n 0) i j
  have hpow : ∀ k : ℕ,
      (k.factorial⁻¹ : ℚ) • ((x • perturbedJordanBlock n 0) ^ k) i j =
        (k.factorial : ℝ)⁻¹ * (x ^ k * ((perturbedJordanBlock n 0) ^ k) i j) := fun k ↦ by
    rw [smul_pow, Matrix.smul_apply, smul_eq_mul, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]
  simp_rw [hpow, perturbedJordanBlock_zero_pow_apply] at hsum
  by_cases hji : (j : ℕ) < i
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hji h)]
    have hj_lt : (j : ℕ) + 1 < n := by have := i.2; omega
    refine hsum.unique ?_
    have hzero : ∀ k : ℕ,
        (k.factorial : ℝ)⁻¹ * (x ^ k *
          if (j : ℕ) + 1 < n then (if (i : ℕ) + k = j then 1 else 0)
          else (if n - 1 - (i : ℕ) ≤ k then (-1 / 2 : ℝ) ^ (k - (n - 1 - (i : ℕ))) else 0)) =
          0 := fun k ↦ by
      have hne : (i : ℕ) + k ≠ j := by omega
      simp [hj_lt, hne]
    simpa only [hzero] using hasSum_zero
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hji)]
    have hij : (i : ℕ) ≤ j := Nat.not_lt.mp hji
    by_cases hjn : (j : ℕ) + 1 < n
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjn h)]
      refine hsum.unique ?_
      refine (hasSum_ite_eq ((j : ℕ) - i)
        (x ^ ((j : ℕ) - i) / (((j : ℕ) - i).factorial : ℝ))).congr_fun fun k ↦ ?_
      simp only [hjn, ↓reduceIte]
      by_cases hk : k = (j : ℕ) - i
      · subst hk
        have hadd : (i : ℕ) + ((j : ℕ) - i) = j := Nat.add_sub_cancel' hij
        simp [hadd, div_eq_inv_mul]
      · have hne : (i : ℕ) + k ≠ j := by omega
        simp [hk, hne]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjn)]
      refine hsum.unique ?_
      let d : ℕ := n - 1 - (i : ℕ)
      have htail := hasSum_perturbedTailCoeff d x
      have hshift :
          HasSum (fun k : ℕ ↦
              if d ≤ k then
                (-1 / 2 : ℝ) ^ (k - d) * (x ^ k / (k.factorial : ℝ))
              else 0)
            (perturbedTailCoeff d x) := by
        rw [← hasSum_nat_add_iff' d]
        have hpre :
            (∑ k ∈ Finset.range d,
                if d ≤ k then
                  (-1 / 2 : ℝ) ^ (k - d) * (x ^ k / (k.factorial : ℝ))
                else 0) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          simp [show ¬ (d ≤ k) by omega]
        rw [hpre, sub_zero]
        refine htail.congr_fun fun m ↦ ?_
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.le_add_left d m) h),
          add_comm m d, Nat.add_sub_cancel_left]
      refine hshift.congr_fun fun k ↦ ?_
      simp only [hjn, ↓reduceIte]
      split_ifs with hk <;> ring

/-- Exact entrywise formula for the matrix exponential of a scaled corner-perturbed Jordan block
`x • perturbedJordanBlock n α`:
* `0` strictly below the main diagonal (`j < i`),
* `Real.exp (α * x) * (x^(j - i) / (j - i)!)` above the diagonal outside the last column
  (`j + 1 < n`),
* `Real.exp (α * x) * perturbedTailCoeff (n - 1 - i) x` in the last column (`j + 1 = n`). -/
theorem exp_smul_perturbedJordanBlock_apply {n : ℕ} (α x : ℝ) (i j : Fin n) :
    NormedSpace.exp (x • perturbedJordanBlock n α) i j =
      if (j : ℕ) < i then 0
      else if (j : ℕ) + 1 < n then
        Real.exp (α * x) * (x ^ ((j : ℕ) - i) / (((j : ℕ) - i).factorial : ℝ))
      else Real.exp (α * x) * perturbedTailCoeff (n - 1 - i) x := by
  have hshift : perturbedJordanBlock n α =
      perturbedJordanBlock n 0 + α • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    simpa [zero_add] using perturbedJordanBlock_add_eq_add_smul_one n 0 α
  have hsplit : x • perturbedJordanBlock n α =
      (α * x) • (1 : Matrix (Fin n) (Fin n) ℝ) + x • perturbedJordanBlock n 0 := by
    rw [hshift, smul_add, smul_smul, add_comm]
    congr 1
    rw [mul_comm]
  have hcomm : Commute ((α * x) • (1 : Matrix (Fin n) (Fin n) ℝ)) (x • perturbedJordanBlock n 0) :=
    (Commute.one_left _).smul_left (α * x)
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, exp_smul_one_matrix, smul_mul_assoc,
    one_mul, Matrix.smul_apply, smul_eq_mul, exp_smul_perturbedJordanBlock_zero_apply]
  split_ifs <;> simp

private lemma norm_sq_exp_smul_perturbedJordanBlock_seq {n : ℕ} (hn : 1 ≤ n) (α x : ℝ)
    (a : ℕ → ℝ) :
    ‖(NormedSpace.exp (x • perturbedJordanBlock n α)).toEuclideanLin
        (WithLp.toLp 2 fun i : Fin n ↦ a ((i : ℕ) + 1))‖ ^ 2 =
      Real.exp (2 * α * x) *
        (∑ j ∈ Finset.Ico 1 n,
          (∑ k ∈ Finset.range j, x ^ k / (k.factorial : ℝ) * a (n - j + k) +
            perturbedTailCoeff j x * a n) ^ 2 +
          Real.exp (-x) * (a n) ^ 2) := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  let v : EuclideanSpace ℝ (Fin (p + 1)) :=
    WithLp.toLp 2 fun i : Fin (p + 1) ↦ a ((i : ℕ) + 1)
  have hv : ∀ i : Fin (p + 1), v i = a ((i : ℕ) + 1) := fun _ ↦ rfl
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  have hlast_coord :
      ((NormedSpace.exp (x • perturbedJordanBlock (p + 1) α)).toEuclideanLin v) (Fin.last p) =
        Real.exp (α * x) * (Real.exp (-x / 2) * a (p + 1)) := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      exp_smul_perturbedJordanBlock_apply, Fin.val_last]
    rw [Finset.sum_eq_single (Fin.last p)]
    · simp [hv, perturbedTailCoeff_zero, mul_assoc]
    · intro k _ hk
      have hklt : (k : ℕ) < p :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.2) fun h ↦ hk (Fin.ext h)
      simp [hklt]
    · intro hmem
      exact absurd (Finset.mem_univ (Fin.last p)) hmem
  have hlast_sq :
      ‖((NormedSpace.exp (x • perturbedJordanBlock (p + 1) α)).toEuclideanLin v)
          (Fin.last p)‖ ^ 2 =
        Real.exp (2 * α * x) * (Real.exp (-x) * (a (p + 1)) ^ 2) := by
    rw [Real.norm_eq_abs, sq_abs, hlast_coord, mul_pow, mul_pow, ← Real.exp_nat_mul,
      ← Real.exp_nat_mul]
    push_cast
    ring_nf
  have hinit_coord : ∀ m : Fin p,
      ((NormedSpace.exp (x • perturbedJordanBlock (p + 1) α)).toEuclideanLin v) m.castSucc =
        Real.exp (α * x) *
          (∑ k ∈ Finset.range (p - (m : ℕ)),
            x ^ k / (k.factorial : ℝ) * a ((p + 1) - (p - (m : ℕ)) + k) +
            perturbedTailCoeff (p - (m : ℕ)) x * a (p + 1)) := fun m ↦ by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      exp_smul_perturbedJordanBlock_apply, Fin.val_castSucc]
    rw [Fin.sum_univ_castSucc]
    have hm_lt : (m : ℕ) < p := m.2
    have htail :
        (if (Fin.last p : ℕ) < (m : ℕ) then 0
        else if (Fin.last p : ℕ) + 1 < p + 1 then
          Real.exp (α * x) *
            (x ^ ((Fin.last p : ℕ) - (m : ℕ)) /
              ((((Fin.last p : ℕ) - (m : ℕ)).factorial : ℕ) : ℝ))
        else Real.exp (α * x) * perturbedTailCoeff (p + 1 - 1 - (m : ℕ)) x) *
          v (Fin.last p) =
          Real.exp (α * x) * (perturbedTailCoeff (p - (m : ℕ)) x * a (p + 1)) := by
      simp only [Fin.val_last, Nat.add_sub_cancel, hv]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.lt_irrefl _))]
      ring
    have hhead :
        (∑ k : Fin p,
            (if (k.castSucc : ℕ) < (m : ℕ) then 0
            else if (k.castSucc : ℕ) + 1 < p + 1 then
              Real.exp (α * x) *
                (x ^ ((k.castSucc : ℕ) - (m : ℕ)) /
                  ((((k.castSucc : ℕ) - (m : ℕ)).factorial : ℕ) : ℝ))
            else Real.exp (α * x) * perturbedTailCoeff (p + 1 - 1 - (m : ℕ)) x) *
              v k.castSucc) =
          Real.exp (α * x) *
            ∑ k ∈ Finset.range (p - (m : ℕ)),
              x ^ k / (k.factorial : ℝ) * a ((p + 1) - (p - (m : ℕ)) + k) := by
      have hterm_k : ∀ k : Fin p,
          (if (k.castSucc : ℕ) < (m : ℕ) then 0
          else if (k.castSucc : ℕ) + 1 < p + 1 then
            Real.exp (α * x) *
              (x ^ ((k.castSucc : ℕ) - (m : ℕ)) /
                ((((k.castSucc : ℕ) - (m : ℕ)).factorial : ℕ) : ℝ))
          else Real.exp (α * x) * perturbedTailCoeff (p + 1 - 1 - (m : ℕ)) x) *
            v k.castSucc =
            Real.exp (α * x) *
              (if m ≤ k then
                x ^ ((k : ℕ) - (m : ℕ)) / ((((k : ℕ) - (m : ℕ)).factorial : ℕ) : ℝ) *
                  a ((k : ℕ) + 1)
              else 0) := fun k ↦ by
        have hklt : (k : ℕ) + 1 < p + 1 := Nat.succ_lt_succ k.2
        simp only [Fin.val_castSucc, hklt, ↓reduceIte, hv]
        by_cases hmk : m ≤ k
        · have hnot : ¬ ((k : ℕ) < (m : ℕ)) := Nat.not_lt.mpr hmk
          simp [hmk, hnot, mul_assoc]
        · have hlt : (k : ℕ) < (m : ℕ) := Nat.lt_of_not_ge hmk
          simp [hmk, hlt]
      simp_rw [hterm_k, ← Finset.mul_sum]
      congr 1
      rw [sum_ite_le_range_eq m (fun c c1 ↦
        x ^ (c - (m : ℕ)) / (((c - (m : ℕ)).factorial : ℕ) : ℝ) * a c1)]
      have hlen : p - 1 - (m : ℕ) + 1 = p - (m : ℕ) := by omega
      rw [hlen]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.add_sub_cancel_left, show (m : ℕ) + k + 1 = (p + 1) - (p - (m : ℕ)) + k by omega]
    rw [hhead, htail, ← mul_add]
  have hinit_sum :
      (∑ m : Fin p,
          ‖((NormedSpace.exp (x • perturbedJordanBlock (p + 1) α)).toEuclideanLin v)
              m.castSucc‖ ^ 2) =
        Real.exp (2 * α * x) *
          ∑ j ∈ Finset.Ico 1 (p + 1),
            (∑ k ∈ Finset.range j, x ^ k / (k.factorial : ℝ) * a ((p + 1) - j + k) +
              perturbedTailCoeff j x * a (p + 1)) ^ 2 := by
    have hterm_m : ∀ m : Fin p,
        ‖((NormedSpace.exp (x • perturbedJordanBlock (p + 1) α)).toEuclideanLin v)
            m.castSucc‖ ^ 2 =
          Real.exp (2 * α * x) *
            (∑ k ∈ Finset.range (p - (m : ℕ)),
              x ^ k / (k.factorial : ℝ) * a ((p + 1) - (p - (m : ℕ)) + k) +
              perturbedTailCoeff (p - (m : ℕ)) x * a (p + 1)) ^ 2 := fun m ↦ by
      rw [Real.norm_eq_abs, sq_abs, hinit_coord m, mul_pow, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring_nf
    simp_rw [hterm_m, ← Finset.mul_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range
      (fun m ↦
        (∑ k ∈ Finset.range (p - m),
          x ^ k / (k.factorial : ℝ) * a ((p + 1) - (p - m) + k) +
          perturbedTailCoeff (p - m) x * a (p + 1)) ^ 2) p,
      Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    have hcon :
        (∑ m ∈ Finset.range p,
            (∑ k ∈ Finset.range (p - m),
              x ^ k / (k.factorial : ℝ) * a ((p + 1) - (p - m) + k) +
              perturbedTailCoeff (p - m) x * a (p + 1)) ^ 2) =
          ∑ m ∈ Finset.range p,
            (∑ k ∈ Finset.range (1 + (p - 1 - m)),
              x ^ k / (k.factorial : ℝ) * a ((p + 1) - (1 + (p - 1 - m)) + k) +
              perturbedTailCoeff (1 + (p - 1 - m)) x * a (p + 1)) ^ 2 := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_range] at hm
      rw [show 1 + (p - 1 - m) = p - m by omega]
    rw [hcon]
    exact Finset.sum_range_reflect
      (fun r ↦
        (∑ k ∈ Finset.range (1 + r),
          x ^ k / (k.factorial : ℝ) * a ((p + 1) - (1 + r) + k) +
          perturbedTailCoeff (1 + r) x * a (p + 1)) ^ 2) p
  rw [hinit_sum, hlast_sq, ← mul_add]

/-- Repaired generalized second Fan-Taussky-Todd inequality: for `1 ≤ n`, `a : ℕ → ℝ`, and
`x ≥ 0`,
`∑_{j=1}^{n-1} (∑_{k=0}^{j-1} (x^k / k!) a_{n-j+k} + perturbedTailCoeff j x * a_n)^2 +`
`e^{-x} a_n^2 ≤ exp(2x cos(2π / (2n + 1))) ∑_{j=1}^n a_j^2`. -/
theorem generalized_fan_taussky_todd_second_repaired {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℝ)
    {x : ℝ} (hx : 0 ≤ x) :
    ∑ j ∈ Finset.Ico 1 n,
        (∑ k ∈ Finset.range j, x ^ k / (k.factorial : ℝ) * a (n - j + k) +
          perturbedTailCoeff j x * a n) ^ 2 +
        Real.exp (-x) * (a n) ^ 2 ≤
      Real.exp (2 * x * Real.cos (2 * Real.pi / (2 * (n : ℝ) + 1))) *
        (∑ j ∈ Finset.Icc 1 n, (a j) ^ 2) := by
  let c : ℝ := Real.cos (2 * Real.pi / (2 * (n : ℝ) + 1))
  have hdiss : (perturbedJordanBlock n (-c)).IsDissipative :=
    (isDissipative_perturbedJordanBlock_iff hn (-c)).mpr le_rfl
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ a ((i : ℕ) + 1))
  have hsq : ‖(NormedSpace.exp (x • perturbedJordanBlock n (-c))).toEuclideanLin v‖ ^ 2 ≤
      ‖v‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hdiss.norm_exp_smul_toEuclideanLin_le hx v) 2
  rw [norm_sq_exp_smul_perturbedJordanBlock_seq hn, EuclideanSpace.norm_sq_eq] at hsq
  have hv : (∑ i : Fin n, ‖v i‖ ^ 2) = ∑ j ∈ Finset.Icc 1 n, (a j) ^ 2 := by
    rw [sum_Icc_eq_sum_fin_sq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [v]
  rw [hv] at hsq
  have hle := exp_cancel_mul_le hsq
  rwa [show 2 * c * x = 2 * x * Real.cos (2 * Real.pi / (2 * (n : ℝ) + 1)) by
    dsimp [c]; ring] at hle

/-- When `a n = 0`, the literal printed second generalized inequality holds verbatim for all
`n : ℕ` and `x ≥ 0`. -/
theorem generalized_fan_taussky_todd_second_of_last_eq_zero (n : ℕ) (a : ℕ → ℝ) (han : a n = 0)
    {x : ℝ} (hx : 0 ≤ x) :
    ∑ j ∈ Finset.Ico 1 n,
        (∑ k ∈ Finset.range (j + 1), x ^ k / (k.factorial : ℝ) * a (n - j + k)) ^ 2 +
        Real.exp (-x) * (a n) ^ 2 ≤
      Real.exp (2 * x * Real.cos (2 * Real.pi / (2 * (n : ℝ) + 1))) *
        (∑ j ∈ Finset.Icc 1 n, (a j) ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [han]
  · have hrep := generalized_fan_taussky_todd_second_repaired hn a hx
    have hL :
        (∑ j ∈ Finset.Ico 1 n,
            (∑ k ∈ Finset.range (j + 1), x ^ k / (k.factorial : ℝ) * a (n - j + k)) ^ 2) =
          ∑ j ∈ Finset.Ico 1 n,
            (∑ k ∈ Finset.range j, x ^ k / (k.factorial : ℝ) * a (n - j + k) +
              perturbedTailCoeff j x * a n) ^ 2 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      simp only [Finset.sum_range_succ, Nat.sub_add_cancel hj.2.le, han, mul_zero, add_zero]
    rw [hL]
    exact hrep

/-- When `n = 1`, the literal printed second generalized inequality holds verbatim for every
`a : ℕ → ℝ` and `x ≥ 0`. -/
theorem generalized_fan_taussky_todd_second_of_eq_one (a : ℕ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ j ∈ Finset.Ico 1 1,
        (∑ k ∈ Finset.range (j + 1), x ^ k / (k.factorial : ℝ) * a (1 - j + k)) ^ 2 +
        Real.exp (-x) * (a 1) ^ 2 ≤
      Real.exp (2 * x * Real.cos (2 * Real.pi / (2 * (1 : ℝ) + 1))) *
        (∑ j ∈ Finset.Icc 1 1, (a j) ^ 2) := by
  simpa using generalized_fan_taussky_todd_second_repaired (n := 1) le_rfl a hx

/-- Repaired Bessel-type specialization at `a = (0, ..., 0, 1)` for `n : ℕ` and `x ≥ 0`:
`∑_{j=0}^{n-1} (perturbedTailCoeff j x)^2 ≤ exp(2x cos(2π / (2n + 1)))`. -/
theorem sum_sq_perturbedTailCoeff_le_exp_cos (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ j ∈ Finset.range n, (perturbedTailCoeff j x) ^ 2 ≤
      Real.exp (2 * x * Real.cos (2 * Real.pi / (2 * (n : ℝ) + 1))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Real.exp_nonneg]
  · let a : ℕ → ℝ := fun k ↦ if k = n then 1 else 0
    have hrep := generalized_fan_taussky_todd_second_repaired hn a hx
    have hIco :
        (∑ j ∈ Finset.Ico 1 n,
            (∑ k ∈ Finset.range j, x ^ k / (k.factorial : ℝ) * a (n - j + k) +
              perturbedTailCoeff j x * a n) ^ 2) =
          ∑ j ∈ Finset.Ico 1 n, (perturbedTailCoeff j x) ^ 2 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      have hpre : (∑ k ∈ Finset.range j, x ^ k / (k.factorial : ℝ) * a (n - j + k)) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        have hne : n - j + k ≠ n := by omega
        simp [a, hne]
      rw [hpre, zero_add]
      simp [a]
    have hR : ∑ j ∈ Finset.Icc 1 n, (a j) ^ 2 = 1 := by
      rw [Finset.sum_eq_single n]
      · simp [a]
      · intro k _ hne; simp [a, hne]
      · intro hmem; exact absurd (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩) hmem
    have hexp : Real.exp (-x) * (a n) ^ 2 = (perturbedTailCoeff 0 x) ^ 2 := by
      simp only [a, ↓reduceIte, one_pow, mul_one, perturbedTailCoeff_zero]
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hsplit : Finset.range n = Insert.insert 0 (Finset.Ico 1 n) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hIco, hR, mul_one, hexp] at hrep
    rw [hsplit, Finset.sum_insert (by simp), add_comm]
    exact hrep

end PerturbedGeneralization

/-! ### 5. Strict Generalized Fan-Taussky-Todd Inequalities -/

section StrictGeneralized

private lemma inner_upperJordanBlock_neg_lt_zero {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα : Real.cos (Real.pi / ((n : ℝ) + 1)) < α) :
    ∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 →
      ⟪(Matrix.upperJordanBlock n (-α)).toEuclideanLin u, u⟫_ℝ < 0 := by
  intro u hu
  let α₀ : ℝ := Real.cos (Real.pi / ((n : ℝ) + 1))
  have hdiss : (Matrix.upperJordanBlock n (-α₀)).IsDissipative :=
    (isDissipative_upperJordanBlock_iff hn (-α₀)).mpr le_rfl
  have h0 : ⟪(Matrix.upperJordanBlock n (-α₀)).toEuclideanLin u, u⟫_ℝ ≤ 0 :=
    isDissipative_iff_inner_left.mp hdiss u
  rw [inner_upperJordanBlock_toEuclideanLin] at h0 ⊢
  have hu_pos : 0 < ∑ k : Fin n, (u k) ^ 2 := by
    have hsq := EuclideanSpace.norm_sq_eq u
    have hpos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
    rw [hsq] at hpos
    simpa only [Real.norm_eq_abs, sq_abs] using hpos
  nlinarith

private lemma inner_perturbedJordanBlock_neg_lt_zero {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα : Real.cos (2 * Real.pi / (2 * (n : ℝ) + 1)) < α) :
    ∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 →
      ⟪(perturbedJordanBlock n (-α)).toEuclideanLin u, u⟫_ℝ < 0 := by
  intro u hu
  let α₀ : ℝ := Real.cos (2 * Real.pi / (2 * (n : ℝ) + 1))
  have hdiss : (perturbedJordanBlock n (-α₀)).IsDissipative :=
    (isDissipative_perturbedJordanBlock_iff hn (-α₀)).mpr le_rfl
  have h0 : ⟪(perturbedJordanBlock n (-α₀)).toEuclideanLin u, u⟫_ℝ ≤ 0 :=
    isDissipative_iff_inner_left.mp hdiss u
  rw [inner_perturbedJordanBlock_toEuclideanLin hn] at h0 ⊢
  have hu_pos : 0 < ∑ k : Fin n, (u k) ^ 2 := by
    have hsq := EuclideanSpace.norm_sq_eq u
    have hpos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
    rw [hsq] at hpos
    simpa only [Real.norm_eq_abs, sq_abs] using hpos
  nlinarith

private lemma norm_sq_exp_smul_lt_of_inner_lt_zero {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 → ⟪Q.toEuclideanLin u, u⟫_ℝ < 0)
    {x : ℝ} (hx : 0 < x) {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    ‖(NormedSpace.exp (x • Q)).toEuclideanLin v‖ ^ 2 < ‖v‖ ^ 2 := by
  have hop := norm_toEuclideanCLM_exp_smul_lt_one_of_inner_lt_zero Q hQ x hx
  have hle := (Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (x • Q))).le_opNorm v
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hlt : ‖(NormedSpace.exp (x • Q)).toEuclideanLin v‖ < ‖v‖ := by
    change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (x • Q)) v‖ < ‖v‖
    exact hle.trans_lt ((mul_lt_mul_iff_left₀ hv_pos).mpr hop |>.trans_eq (one_mul ‖v‖))
  exact pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num)

/-- Strict generalized first Fan-Taussky-Todd inequality: if `a_1, ..., a_n` are not all zero,
`x > 0`, and `cos(π / (n + 1)) < α`, then
`∑_{j=0}^{n-1} (∑_{k=0}^j (x^k / k!) a_{n-j+k})^2 < exp(2x α) ∑_{j=1}^n a_j^2`. -/
theorem strict_generalized_fan_taussky_todd_first (n : ℕ) (a : ℕ → ℝ)
    (ha : ∃ j ∈ Finset.Icc 1 n, a j ≠ 0) {x α : ℝ} (hx : 0 < x)
    (hα : Real.cos (Real.pi / ((n : ℝ) + 1)) < α) :
    ∑ j ∈ Finset.range n,
        (∑ k ∈ Finset.range (j + 1), x ^ k / (k.factorial : ℝ) * a (n - j + k)) ^ 2 <
      Real.exp (2 * x * α) * (∑ j ∈ Finset.Icc 1 n, (a j) ^ 2) := by
  rcases ha with ⟨j₀, hj₀, haj₀⟩
  rcases Finset.mem_Icc.mp hj₀ with ⟨hj₀_ge, hj₀_le⟩
  have hn : 1 ≤ n := hj₀_ge.trans hj₀_le
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ a ((i : ℕ) + 1))
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have hj_eq : v ⟨j₀ - 1, by omega⟩ = 0 := by rw [hv0]; rfl
    change a (j₀ - 1 + 1) = 0 at hj_eq
    rw [Nat.sub_add_cancel hj₀_ge] at hj_eq
    exact haj₀ hj_eq
  have hsq := norm_sq_exp_smul_lt_of_inner_lt_zero (Matrix.upperJordanBlock n (-α))
    (inner_upperJordanBlock_neg_lt_zero hn hα) hx hv_ne
  rw [norm_sq_exp_smul_upperJordanBlock_seq, EuclideanSpace.norm_sq_eq] at hsq
  have hv_sq : (∑ i : Fin n, ‖v i‖ ^ 2) = ∑ j ∈ Finset.Icc 1 n, (a j) ^ 2 := by
    rw [sum_Icc_eq_sum_fin_sq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [v]
  rw [hv_sq] at hsq
  simpa [mul_comm x α, mul_assoc] using exp_cancel_mul_lt hsq

/-- Unconstrained `Fin n → ℝ` form of the strict generalized first Fan-Taussky-Todd inequality. -/
theorem strict_generalized_fan_taussky_todd_first_fin (n : ℕ) (v : Fin n → ℝ) (hv : v ≠ 0)
    {x α : ℝ} (hx : 0 < x) (hα : Real.cos (Real.pi / ((n : ℝ) + 1)) < α) :
    ∑ m : Fin n,
        (∑ k ∈ Finset.Ici m,
          x ^ ((k : ℕ) - m) / (((k : ℕ) - m).factorial : ℝ) * v k) ^ 2 <
      Real.exp (2 * x * α) * (∑ k : Fin n, (v k) ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd (Subsingleton.elim v 0) hv
  · let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    have hw_ne : w ≠ 0 := fun hw0 ↦ hv (funext fun i ↦ by
      have hi := congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u i) hw0
      simpa [w] using hi)
    have hsq := norm_sq_exp_smul_lt_of_inner_lt_zero (Matrix.upperJordanBlock n (-α))
      (inner_upperJordanBlock_neg_lt_zero hn hα) hx hw_ne
    rw [norm_sq_exp_smul_upperJordanBlock_toEuclideanLin, EuclideanSpace.norm_sq_eq] at hsq
    have hw_sq : (∑ k : Fin n, ‖w k‖ ^ 2) = ∑ k : Fin n, (v k) ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by simp [w]
    rw [hw_sq] at hsq
    simpa [mul_comm x α, mul_assoc] using exp_cancel_mul_lt hsq

/-- Strict variant of the repaired generalized second Fan-Taussky-Todd inequality: if
`a_1, ..., a_n` are not all zero, `x > 0`, and `cos(2π / (2n + 1)) < α`, then
`∑_{j=1}^{n-1} (∑_{k=0}^{j-1} (x^k / k!) a_{n-j+k} + perturbedTailCoeff j x * a_n)^2 +`
`e^{-x} a_n^2 < exp(2x α) ∑_{j=1}^n a_j^2`. -/
theorem strict_generalized_fan_taussky_todd_second_repaired (n : ℕ) (a : ℕ → ℝ)
    (ha : ∃ j ∈ Finset.Icc 1 n, a j ≠ 0) {x α : ℝ} (hx : 0 < x)
    (hα : Real.cos (2 * Real.pi / (2 * (n : ℝ) + 1)) < α) :
    ∑ j ∈ Finset.Ico 1 n,
        (∑ k ∈ Finset.range j, x ^ k / (k.factorial : ℝ) * a (n - j + k) +
          perturbedTailCoeff j x * a n) ^ 2 +
        Real.exp (-x) * (a n) ^ 2 <
      Real.exp (2 * x * α) * (∑ j ∈ Finset.Icc 1 n, (a j) ^ 2) := by
  rcases ha with ⟨j₀, hj₀, haj₀⟩
  rcases Finset.mem_Icc.mp hj₀ with ⟨hj₀_ge, hj₀_le⟩
  have hn : 1 ≤ n := hj₀_ge.trans hj₀_le
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ a ((i : ℕ) + 1))
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have hj_eq : v ⟨j₀ - 1, by omega⟩ = 0 := by rw [hv0]; rfl
    change a (j₀ - 1 + 1) = 0 at hj_eq
    rw [Nat.sub_add_cancel hj₀_ge] at hj_eq
    exact haj₀ hj_eq
  have hsq := norm_sq_exp_smul_lt_of_inner_lt_zero (perturbedJordanBlock n (-α))
    (inner_perturbedJordanBlock_neg_lt_zero hn hα) hx hv_ne
  rw [norm_sq_exp_smul_perturbedJordanBlock_seq hn, EuclideanSpace.norm_sq_eq] at hsq
  have hv_sq : (∑ i : Fin n, ‖v i‖ ^ 2) = ∑ j ∈ Finset.Icc 1 n, (a j) ^ 2 := by
    rw [sum_Icc_eq_sum_fin_sq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [v]
  rw [hv_sq] at hsq
  simpa [mul_comm x α, mul_assoc] using exp_cancel_mul_lt hsq

end StrictGeneralized

end Papers.arxiv_2305_14015

end
