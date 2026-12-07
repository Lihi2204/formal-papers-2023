module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John Cao, Muhammad Umar B. Niazi, Matthieu Barreau, and Karl Henrik Johansson, "Sensor Fault
Detection and Isolation in Autonomous Nonlinear Systems Using Neural Network-Based Observers",
arXiv:2304.08837 (v2), https://arxiv.org/abs/2304.08837. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Analysis.ODE.HurwitzISS
public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import PaperLib.Analysis.Matrix.DissipativeExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Spectral Abscissa Decay Bounds and Variation-of-Constants Estimates

Exponential decay estimates for diagonalizable Hurwitz-stable real matrices in the Euclidean
operator norm (`Matrix.Norms.L2Operator`) together with variation-of-constants norm bounds for
Carathéodory linear error trajectories.

## Main declarations

1. **Spectral abscissa gap and diagonalizable Hurwitz spectra**:
   `Papers.arxiv_2304_08837.spectralAbscissaGap`,
   `Papers.arxiv_2304_08837.spectralAbscissaGap_def`,
   `Papers.arxiv_2304_08837.spectralAbscissaGap_le`,
   `Papers.arxiv_2304_08837.spectralAbscissaGap_nonneg`,
   `Papers.arxiv_2304_08837.spectralAbscissaGap_pos_of_forall_re_neg`,
   `Papers.arxiv_2304_08837.aeval_charpoly_eq_zero_iff_of_diag`,
   `Papers.arxiv_2304_08837.isHurwitzStable_iff_of_diag`, and
   `Papers.arxiv_2304_08837.spectralAbscissaGap_pos_of_isHurwitzStable`.
2. **Real/complex `L²` operator norm bridge and matrix exponential bounds**:
   `Papers.arxiv_2304_08837.l2_opNorm_map_ofReal_eq`,
   `Papers.arxiv_2304_08837.l2_opNorm_le_map_ofReal`,
   `Papers.arxiv_2304_08837.l2_opNorm_diagonal_le`,
   `Papers.arxiv_2304_08837.exp_smul_map_ofReal_eq_conj_diagonal`,
   `Papers.arxiv_2304_08837.norm_exp_smul_le_of_diag`,
   `Papers.arxiv_2304_08837.norm_exp_smul_toEuclideanCLM_le_of_diag`,
   `Papers.arxiv_2304_08837.norm_exp_smul_le_of_real_diag`,
   `Papers.arxiv_2304_08837.integral_norm_exp_smul_comp_le_of_diag`, and
   `Papers.arxiv_2304_08837.integral_norm_exp_smul_mul_le_of_diag`.
3. **Variation-of-constants integral inequalities**:
   `Papers.arxiv_2304_08837.norm_sol_le_variationOfConstants` and
   `Papers.arxiv_2304_08837.norm_sol_le_of_diag_of_ae_bound`.
4. **Concrete `2 × 2` witnesses**:
   `Papers.arxiv_2304_08837.exists_nonnormal_real_hurwitz_exp_decay_witness` and
   `Papers.arxiv_2304_08837.exists_complex_conj_hurwitz_exp_decay_witness`.

## Source correspondence

- Paper: John Cao, M. Umar B. Niazi, Matthieu Barreau, and Karl Henrik Johansson,
  "Sensor Fault Detection and Isolation in Autonomous Nonlinear Systems Using Neural Network-Based
  Observers", `arXiv:2304.08837v2`.
- `\label{eq:min_evalue}`: `spectralAbscissaGap`, `spectralAbscissaGap_pos_of_isHurwitzStable`.
- `\label{lemma:exp_ineq}`: `norm_exp_smul_le_of_diag`,
  `norm_exp_smul_toEuclideanCLM_le_of_diag`, `norm_exp_smul_le_of_real_diag`,
  `integral_norm_exp_smul_comp_le_of_diag`, `integral_norm_exp_smul_mul_le_of_diag`.
- `\label{eq:ineq_ztilde}` and `\label{eq:ineq_2}`: `norm_sol_le_variationOfConstants`,
  `norm_sol_le_of_diag_of_ae_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_08837

open MeasureTheory Polynomial Set
open scoped Matrix Matrix.Norms.L2Operator

/-! ## 1. Spectral Abscissa Gap and Diagonalizable Hurwitz Spectra -/

section SpectralAbscissa

/-- The **spectral abscissa gap** $c = \min_i |\mathrm{Re}(\lambda_i)|$ of a finite nonempty
eigenvalue family `lam : n → ℂ`. -/
def spectralAbscissaGap {n : Type*} [Fintype n] [Nonempty n] (lam : n → ℂ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |(lam i).re|)

theorem spectralAbscissaGap_def {n : Type*} [Fintype n] [Nonempty n] (lam : n → ℂ) :
    spectralAbscissaGap lam = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |(lam i).re|) := by
  unfold spectralAbscissaGap
  rfl

/-- The spectral abscissa gap is bounded above by $|\mathrm{Re}(\lambda_i)|$ for every mode `i`. -/
theorem spectralAbscissaGap_le {n : Type*} [Fintype n] [Nonempty n] (lam : n → ℂ) (i : n) :
    spectralAbscissaGap lam ≤ |(lam i).re| := by
  rw [spectralAbscissaGap_def]
  exact Finset.inf'_le (f := fun j ↦ |(lam j).re|) (Finset.mem_univ i)

/-- The spectral abscissa gap is always nonnegative. -/
theorem spectralAbscissaGap_nonneg {n : Type*} [Fintype n] [Nonempty n] (lam : n → ℂ) :
    0 ≤ spectralAbscissaGap lam := by
  rw [spectralAbscissaGap_def]
  exact (Finset.le_inf'_iff Finset.univ_nonempty (fun j ↦ |(lam j).re|)).mpr fun _ _ ↦ abs_nonneg _

/-- If every eigenvalue has strictly negative real part, then the spectral abscissa gap is
strictly positive. -/
theorem spectralAbscissaGap_pos_of_forall_re_neg {n : Type*} [Fintype n] [Nonempty n]
    {lam : n → ℂ} (hlam : ∀ i, (lam i).re < 0) :
    0 < spectralAbscissaGap lam := by
  rw [spectralAbscissaGap_def]
  exact (Finset.lt_inf'_iff Finset.univ_nonempty (f := fun j ↦ |(lam j).re|)).mpr fun i _ ↦
    abs_pos.mpr (hlam i).ne

/-- If every eigenvalue has strictly negative real part, then every mode satisfies
$\mathrm{Re}(\lambda_i) \le -c$. -/
theorem re_le_neg_spectralAbscissaGap {n : Type*} [Fintype n] [Nonempty n] {lam : n → ℂ}
    (hlam : ∀ i, (lam i).re < 0) (i : n) :
    (lam i).re ≤ -spectralAbscissaGap lam := by
  have hle : spectralAbscissaGap lam ≤ |(lam i).re| := spectralAbscissaGap_le lam i
  rw [abs_of_neg (hlam i)] at hle
  linarith

/-- For a real square matrix `A` with complex eigendecomposition
`A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹` (`IsUnit V.det`), a complex number `z` is
a root of `A.charpoly` if and only if `z = lam i` for some index `i`. -/
theorem aeval_charpoly_eq_zero_iff_of_diag {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {V : Matrix n n ℂ} {lam : n → ℂ} (hV : IsUnit V.det)
    (hdiag : A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹) (z : ℂ) :
    Polynomial.aeval z A.charpoly = 0 ↔ ∃ i, lam i = z := by
  have haeval : Polynomial.aeval z A.charpoly = (A.map (algebraMap ℝ ℂ)).charpoly.eval z := by
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  have hchar : (A.map (algebraMap ℝ ℂ)).charpoly = (Matrix.diagonal lam).charpoly := by
    rw [hdiag, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul V hV,
      Matrix.one_mul]
  have hsub : Matrix.scalar n z - Matrix.diagonal lam = Matrix.diagonal (fun i ↦ z - lam i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.scalar_apply]
    · simp [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij]
  rw [haeval, hchar, Matrix.eval_charpoly, hsub, Matrix.det_diagonal, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero, eq_comm]

/-- A real square matrix with complex eigendecomposition
`A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹` (`IsUnit V.det`) is Hurwitz stable if and
only if every diagonal eigenvalue `lam i` has strictly negative real part. -/
theorem isHurwitzStable_iff_of_diag {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {V : Matrix n n ℂ} {lam : n → ℂ} (hV : IsUnit V.det)
    (hdiag : A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹) :
    A.IsHurwitzStable ↔ ∀ i, (lam i).re < 0 := by
  rw [Matrix.isHurwitzStable_iff]
  simp_rw [aeval_charpoly_eq_zero_iff_of_diag hV hdiag]
  exact ⟨fun h i ↦ h (lam i) ⟨i, rfl⟩, fun h _ ⟨i, hi⟩ ↦ hi ▸ h i⟩

/-- Every Hurwitz-stable real matrix with a complex eigendecomposition on a nonempty finite index
type has strictly positive spectral abscissa gap. -/
theorem spectralAbscissaGap_pos_of_isHurwitzStable {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) {V : Matrix n n ℂ} {lam : n → ℂ}
    (hV : IsUnit V.det) (hdiag : A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹) :
    0 < spectralAbscissaGap lam :=
  spectralAbscissaGap_pos_of_forall_re_neg ((isHurwitzStable_iff_of_diag hV hdiag).mp hA)

end SpectralAbscissa

/-! ## 2. Real/Complex `L²` Operator Norm Bridge and Diagonal Exponential Bounds -/

section L2OperatorBridge

/-- Complexifying a real matrix preserves its Euclidean `L²` operator norm. -/
theorem l2_opNorm_map_ofReal_eq {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (M : Matrix n m ℝ) :
    ‖M.map (algebraMap ℝ ℂ)‖ = ‖M‖ := by
  let Tc := (Matrix.toEuclideanLin (𝕜 := ℂ) (M.map (algebraMap ℝ ℂ))).toContinuousLinearMap
  let Tr := (Matrix.toEuclideanLin (𝕜 := ℝ) M).toContinuousLinearMap
  change ‖Tc‖ = ‖Tr‖
  apply le_antisymm
  · refine Tc.opNorm_le_bound (norm_nonneg Tr) fun z ↦ ?_
    let x : EuclideanSpace ℝ m := WithLp.toLp 2 (fun j ↦ (z j).re)
    let y : EuclideanSpace ℝ m := WithLp.toLp 2 (fun j ↦ (z j).im)
    have hz_sq : ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [x, y, sq]
    have hT_sq : ‖Tc z‖ ^ 2 = ‖Tr x‖ ^ 2 + ‖Tr y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hre : (Tc z i).re = Tr x i := by
        change (∑ j : m, (M i j : ℂ) * z j).re = ∑ j : m, M i j * (z j).re
        simp [Complex.re_sum]
      have him : (Tc z i).im = Tr y i := by
        change (∑ j : m, (M i j : ℂ) * z j).im = ∑ j : m, M i j * (z j).im
        simp [Complex.im_sum]
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      simp [sq]
    have hx_le : ‖Tr x‖ ^ 2 ≤ (‖Tr‖ * ‖x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (Tr.le_opNorm x) 2
    have hy_le : ‖Tr y‖ ^ 2 ≤ (‖Tr‖ * ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (Tr.le_opNorm y) 2
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
    calc
      ‖Tc z‖ ^ 2 = ‖Tr x‖ ^ 2 + ‖Tr y‖ ^ 2 := hT_sq
      _ ≤ (‖Tr‖ * ‖x‖) ^ 2 + (‖Tr‖ * ‖y‖) ^ 2 := add_le_add hx_le hy_le
      _ = ‖Tr‖ ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by ring
      _ = (‖Tr‖ * ‖z‖) ^ 2 := by rw [← hz_sq]; ring
  · refine Tr.opNorm_le_bound (norm_nonneg Tc) fun x ↦ ?_
    let xc : EuclideanSpace ℂ m := WithLp.toLp 2 (fun j ↦ (x j : ℂ))
    have hxc_norm : ‖xc‖ = ‖x‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [xc]
    have hTc_norm : ‖Tc xc‖ = ‖Tr x‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : Tc xc i = ((Tr x i : ℝ) : ℂ) := by
        change (∑ j : m, (M i j : ℂ) * (x j : ℂ)) = ((∑ j : m, M i j * x j : ℝ) : ℂ)
        push_cast
        rfl
      rw [hi, Complex.norm_real]
    calc
      ‖Tr x‖ = ‖Tc xc‖ := hTc_norm.symm
      _ ≤ ‖Tc‖ * ‖xc‖ := Tc.le_opNorm xc
      _ = ‖Tc‖ * ‖x‖ := by rw [hxc_norm]

/-- The Euclidean `L²` operator norm of a real matrix is bounded above by that of its
complexification. -/
theorem l2_opNorm_le_map_ofReal {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (M : Matrix n m ℝ) :
    ‖M‖ ≤ ‖M.map (algebraMap ℝ ℂ)‖ :=
  (l2_opNorm_map_ofReal_eq M).ge

/-- The Euclidean `L²` operator norm of a diagonal matrix is bounded by any nonnegative uniform
bound on the norms of its diagonal entries. -/
theorem l2_opNorm_diagonal_le {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {d : n → 𝕜} {M : ℝ} (hM : 0 ≤ M) (hd : ∀ i, ‖d i‖ ≤ M) :
    ‖Matrix.diagonal d‖ ≤ M := by
  rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hM]
  exact hd

private lemma exp_map_ofReal {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    (NormedSpace.exp M).map (algebraMap ℝ ℂ) = NormedSpace.exp (M.map (algebraMap ℝ ℂ)) := by
  ext i j
  have h1 : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (M ^ k) i j) (NormedSpace.exp M i j) :=
    Matrix.exp_series_hasSum_exp_apply M i j
  have h2 := h1.map (algebraMap ℝ ℂ).toAddMonoidHom Complex.continuous_ofReal
  have h3 : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((M.map (algebraMap ℝ ℂ)) ^ k) i j)
      (NormedSpace.exp (M.map (algebraMap ℝ ℂ)) i j) :=
    Matrix.exp_series_hasSum_exp_apply (M.map (algebraMap ℝ ℂ)) i j
  refine (h2.congr_fun fun k ↦ ?_).unique h3
  have hpow : (M ^ k).map (algebraMap ℝ ℂ) = (M.map (algebraMap ℝ ℂ)) ^ k := by
    induction k with
    | zero => simp [Matrix.map_one]
    | succ k ih => rw [pow_succ, pow_succ, Matrix.map_mul, ih]
  have hij : algebraMap ℝ ℂ ((M ^ k) i j) = ((M.map (algebraMap ℝ ℂ)) ^ k) i j := by
    rw [← hpow, Matrix.map_apply]
  change (k.factorial⁻¹ : ℚ) • ((M.map (algebraMap ℝ ℂ)) ^ k) i j =
    algebraMap ℝ ℂ ((k.factorial⁻¹ : ℚ) • (M ^ k) i j)
  rw [Rat.smul_def, Rat.smul_def, map_mul, map_ratCast, hij]

/-- Under a complex eigendecomposition `A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹`
(`IsUnit V.det`), the complexified matrix exponential of `t • A` conjugates to the diagonal
exponential `Matrix.diagonal (fun i ↦ Complex.exp ((t : ℂ) * lam i))`. -/
theorem exp_smul_map_ofReal_eq_conj_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {V : Matrix n n ℂ} {lam : n → ℂ} (hV : IsUnit V.det)
    (hdiag : A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹) (t : ℝ) :
    (NormedSpace.exp (t • A)).map (algebraMap ℝ ℂ) =
      V * Matrix.diagonal (fun i ↦ Complex.exp ((t : ℂ) * lam i)) * V⁻¹ := by
  have hsmul : (t • A).map (algebraMap ℝ ℂ) =
      V * Matrix.diagonal (fun i ↦ (t : ℂ) * lam i) * V⁻¹ := by
    have hmap_smul : (t • A).map (algebraMap ℝ ℂ) = (t : ℂ) • A.map (algebraMap ℝ ℂ) := by
      ext i j; simp
    have hdiag_smul : (t : ℂ) • Matrix.diagonal lam =
        Matrix.diagonal (fun i ↦ (t : ℂ) * lam i) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.diagonal_apply_ne _ hij]
    rw [hmap_smul, hdiag, ← smul_mul_assoc, ← mul_smul_comm, hdiag_smul]
  have hunitV : IsUnit V := (Matrix.isUnit_iff_isUnit_det V).mpr hV
  rw [exp_map_ofReal, hsmul, Matrix.exp_conj V _ hunitV, Matrix.exp_diagonal]
  have hdiag_exp : NormedSpace.exp (fun i : n ↦ (t : ℂ) * lam i) =
      fun i : n ↦ Complex.exp ((t : ℂ) * lam i) := by
    ext i
    rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  rw [hdiag_exp]

/-- **Matrix exponential decay for diagonalizable Hurwitz matrices (`L²` operator norm).**
If `A : Matrix n n ℝ` is Hurwitz stable and `A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹`
with `IsUnit V.det`, then for every `t ≥ 0`,
$\|\exp(t A)\| \le \kappa(V) e^{-c t}$, where $c = \min_i |\mathrm{Re}(\lambda_i)|$. -/
theorem norm_exp_smul_le_of_diag {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) {V : Matrix n n ℂ} {lam : n → ℂ}
    (hV : IsUnit V.det) (hdiag : A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • A)‖ ≤ V.l2CondNumber * Real.exp (-spectralAbscissaGap lam * t) := by
  have hre : ∀ i, (lam i).re < 0 := (isHurwitzStable_iff_of_diag hV hdiag).mp hA
  let D : Matrix n n ℂ := Matrix.diagonal (fun i ↦ Complex.exp ((t : ℂ) * lam i))
  have hD_le : ‖D‖ ≤ Real.exp (-spectralAbscissaGap lam * t) := by
    refine l2_opNorm_diagonal_le (Real.exp_pos _).le fun i ↦ ?_
    rw [Complex.norm_exp]
    have hre_mul : ((t : ℂ) * lam i).re = t * (lam i).re := by simp
    rw [hre_mul]
    refine Real.exp_le_exp.mpr ?_
    have hgap : (lam i).re ≤ -spectralAbscissaGap lam := re_le_neg_spectralAbscissaGap hre i
    nlinarith
  calc
    ‖NormedSpace.exp (t • A)‖ ≤ ‖(NormedSpace.exp (t • A)).map (algebraMap ℝ ℂ)‖ :=
      l2_opNorm_le_map_ofReal _
    _ = ‖V * D * V⁻¹‖ := by rw [exp_smul_map_ofReal_eq_conj_diagonal hV hdiag t]
    _ ≤ ‖V * D‖ * ‖V⁻¹‖ := norm_mul_le _ _
    _ ≤ (‖V‖ * ‖D‖) * ‖V⁻¹‖ := mul_le_mul_of_nonneg_right (norm_mul_le V D) (norm_nonneg _)
    _ = V.l2CondNumber * ‖D‖ := by rw [Matrix.l2CondNumber_def]; ring
    _ ≤ V.l2CondNumber * Real.exp (-spectralAbscissaGap lam * t) :=
      mul_le_mul_of_nonneg_left hD_le (Matrix.l2CondNumber_nonneg V)

/-- **Operator exponential decay on `EuclideanSpace ℝ n` for diagonalizable Hurwitz matrices.**
Under the hypotheses of `norm_exp_smul_le_of_diag`, the continuous linear operator
`NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) A)` satisfies the same exponential bound
$\kappa(V) e^{-c t}$ for all $t \ge 0$. -/
theorem norm_exp_smul_toEuclideanCLM_le_of_diag {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) {V : Matrix n n ℂ} {lam : n → ℂ}
    (hV : IsUnit V.det) (hdiag : A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) A)‖ ≤
      V.l2CondNumber * Real.exp (-spectralAbscissaGap lam * t) := by
  rw [← Matrix.toEuclideanCLM_exp_smul, Matrix.l2_opNorm_toEuclideanCLM]
  exact norm_exp_smul_le_of_diag hA hV hdiag ht

/-- **Real-diagonalizable specialization of matrix exponential decay.**
If `A : Matrix n n ℝ` is Hurwitz stable and admits a real eigendecomposition
`A = V * Matrix.diagonal lam * V⁻¹` with `IsUnit V.det`, then for every `t ≥ 0`,
$\|\exp(t A)\| \le \kappa(V) e^{-c t}$. -/
theorem norm_exp_smul_le_of_real_diag {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A V : Matrix n n ℝ} {lam : n → ℝ} (hA : A.IsHurwitzStable) (hV : IsUnit V.det)
    (hdiag : A = V * Matrix.diagonal lam * V⁻¹) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • A)‖ ≤
      V.l2CondNumber * Real.exp (-spectralAbscissaGap (fun i ↦ (lam i : ℂ)) * t) := by
  let Vc : Matrix n n ℂ := V.map (algebraMap ℝ ℂ)
  have hVc_det : IsUnit Vc.det := by
    have hdet : Vc.det = algebraMap ℝ ℂ V.det := ((algebraMap ℝ ℂ).map_det V).symm
    rw [hdet]
    exact hV.map (algebraMap ℝ ℂ)
  have hVc_inv : Vc⁻¹ = V⁻¹.map (algebraMap ℝ ℂ) := by
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv V hV,
      Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)]
  have hdiag_c : A.map (algebraMap ℝ ℂ) =
      Vc * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Vc⁻¹ := by
    rw [hdiag, Matrix.map_mul, Matrix.map_mul, ← hVc_inv]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hcond : Vc.l2CondNumber = V.l2CondNumber := by
    rw [Matrix.l2CondNumber_def, Matrix.l2CondNumber_def, hVc_inv,
      l2_opNorm_map_ofReal_eq V, l2_opNorm_map_ofReal_eq V⁻¹]
  simpa only [hcond] using norm_exp_smul_le_of_diag hA hVc_det hdiag_c ht

private lemma intervalIntegral_exp_neg_mul {c t : ℝ} (hc : 0 < c) :
    ∫ τ in (0 : ℝ)..t, Real.exp (-c * τ) = (1 - Real.exp (-c * t)) / c := by
  let F : ℝ → ℝ := fun τ ↦ -Real.exp (-c * τ) / c
  have hF_deriv : ∀ τ ∈ uIcc (0 : ℝ) t, HasDerivAt F (Real.exp (-c * τ)) τ := by
    intro τ _
    have hlin : HasDerivAt (fun r : ℝ ↦ -c * r) (-c) τ := by
      simpa using (hasDerivAt_id τ).const_mul (-c)
    refine ((hlin.exp.neg).div_const c).congr_deriv ?_
    field_simp [hc.ne']
  have hcont : Continuous (fun τ : ℝ ↦ Real.exp (-c * τ)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hcont.intervalIntegrable 0 t)]
  dsimp only [F]
  rw [mul_zero, Real.exp_zero]
  ring

private lemma continuous_exp_smul_comp {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    Continuous (fun τ : ℝ ↦
      (NormedSpace.exp (τ • Matrix.toEuclideanCLM (𝕜 := ℝ) A)).comp
        B.toEuclideanLin.toContinuousLinearMap) := by
  have hexp : Continuous (fun τ : ℝ ↦ NormedSpace.exp (τ • Matrix.toEuclideanCLM (𝕜 := ℝ) A)) :=
    (differentiable_exp_smul_const ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) A)).continuous
  exact ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ m) (EuclideanSpace ℝ n)
    (EuclideanSpace ℝ n)).flip B.toEuclideanLin.toContinuousLinearMap).continuous.comp hexp

/-- **Integral exponential decay bound (operator composition form).**
For a diagonalizable Hurwitz matrix `A : Matrix n n ℝ` with
`A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹` (`IsUnit V.det`), any rectangular matrix
`B : Matrix n m ℝ`, and any `t ≥ 0`,
$\int_0^t \|\exp(\tau A) \circ B\|\,\mathrm{d}\tau \le \frac{\kappa(V)}{c} \|B\| (1 - e^{-c t})$. -/
theorem integral_norm_exp_smul_comp_le_of_diag {n m : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    {V : Matrix n n ℂ} {lam : n → ℂ} (hV : IsUnit V.det)
    (hdiag : A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹)
    (B : Matrix n m ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ τ in (0 : ℝ)..t,
        ‖(NormedSpace.exp (τ • Matrix.toEuclideanCLM (𝕜 := ℝ) A)).comp
          B.toEuclideanLin.toContinuousLinearMap‖ ≤
      (V.l2CondNumber / spectralAbscissaGap lam) *
        ‖B.toEuclideanLin.toContinuousLinearMap‖ *
        (1 - Real.exp (-spectralAbscissaGap lam * t)) := by
  set c : ℝ := spectralAbscissaGap lam
  have hc : 0 < c := spectralAbscissaGap_pos_of_isHurwitzStable hA hV hdiag
  let Bop := B.toEuclideanLin.toContinuousLinearMap
  have hlhs_int : IntervalIntegrable
      (fun τ : ℝ ↦ ‖(NormedSpace.exp (τ • Matrix.toEuclideanCLM (𝕜 := ℝ) A)).comp Bop‖)
      volume 0 t :=
    (continuous_exp_smul_comp A B).norm.intervalIntegrable 0 t
  have hrhs_int : IntervalIntegrable
      (fun τ : ℝ ↦ (V.l2CondNumber * Real.exp (-c * τ)) * ‖Bop‖) volume 0 t :=
    ((continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
      continuous_const).intervalIntegrable 0 t
  have hmono : ∀ τ ∈ Set.Icc (0 : ℝ) t,
      ‖(NormedSpace.exp (τ • Matrix.toEuclideanCLM (𝕜 := ℝ) A)).comp Bop‖ ≤
        (V.l2CondNumber * Real.exp (-c * τ)) * ‖Bop‖ := fun τ hτ ↦ by
    calc
      ‖(NormedSpace.exp (τ • Matrix.toEuclideanCLM (𝕜 := ℝ) A)).comp Bop‖
          ≤ ‖NormedSpace.exp (τ • Matrix.toEuclideanCLM (𝕜 := ℝ) A)‖ * ‖Bop‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (V.l2CondNumber * Real.exp (-c * τ)) * ‖Bop‖ :=
        mul_le_mul_of_nonneg_right
          (norm_exp_smul_toEuclideanCLM_le_of_diag hA hV hdiag hτ.1) (norm_nonneg _)
  have hint_rhs :
      ∫ τ in (0 : ℝ)..t, (V.l2CondNumber * Real.exp (-c * τ)) * ‖Bop‖ =
        (V.l2CondNumber / c) * ‖Bop‖ * (1 - Real.exp (-c * t)) := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      intervalIntegral_exp_neg_mul hc]
    ring
  calc
    ∫ τ in (0 : ℝ)..t,
        ‖(NormedSpace.exp (τ • Matrix.toEuclideanCLM (𝕜 := ℝ) A)).comp Bop‖
        ≤ ∫ τ in (0 : ℝ)..t, (V.l2CondNumber * Real.exp (-c * τ)) * ‖Bop‖ :=
      intervalIntegral.integral_mono_on ht hlhs_int hrhs_int hmono
    _ = (V.l2CondNumber / c) * ‖Bop‖ * (1 - Real.exp (-c * t)) := hint_rhs

/-- **Integral exponential decay bound (matrix `L²` operator norm form).**
Equivalent matrix-product statement of `integral_norm_exp_smul_comp_le_of_diag`:
$\int_0^t \|\exp(\tau A) B\|\,\mathrm{d}\tau \le \frac{\kappa(V)}{c} \|B\| (1 - e^{-c t})$. -/
theorem integral_norm_exp_smul_mul_le_of_diag {n m : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    {V : Matrix n n ℂ} {lam : n → ℂ} (hV : IsUnit V.det)
    (hdiag : A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹)
    (B : Matrix n m ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ τ in (0 : ℝ)..t, ‖NormedSpace.exp (τ • A) * B‖ ≤
      (V.l2CondNumber / spectralAbscissaGap lam) * ‖B‖ *
        (1 - Real.exp (-spectralAbscissaGap lam * t)) := by
  have hcongr : ∀ τ : ℝ, ‖NormedSpace.exp (τ • A) * B‖ =
      ‖(NormedSpace.exp (τ • Matrix.toEuclideanCLM (𝕜 := ℝ) A)).comp
        B.toEuclideanLin.toContinuousLinearMap‖ := fun τ ↦ by
    rw [Matrix.l2_opNorm_def]
    congr 1
    ext1 x
    have hlhs : ((Matrix.toEuclideanLin (𝕜 := ℝ) ≪≫ₗ LinearMap.toContinuousLinearMap)
        (NormedSpace.exp (τ • A) * B)) x =
        (NormedSpace.exp (τ • A) * B).toEuclideanLin x := rfl
    have hrhs : ((NormedSpace.exp (τ • Matrix.toEuclideanCLM (𝕜 := ℝ) A)).comp
        B.toEuclideanLin.toContinuousLinearMap) x =
        (NormedSpace.exp (τ • Matrix.toEuclideanCLM (𝕜 := ℝ) A)) (B.toEuclideanLin x) := rfl
    rw [hlhs, hrhs, ← Matrix.toEuclideanCLM_exp_smul, Matrix.toEuclideanCLM_apply]
    apply WithLp.ofLp_injective 2
    simp [Matrix.mulVec_mulVec]
  have hBnorm : ‖B‖ = ‖B.toEuclideanLin.toContinuousLinearMap‖ := rfl
  simp_rw [hcongr]
  rw [hBnorm]
  exact integral_norm_exp_smul_comp_le_of_diag hA hV hdiag B ht

end L2OperatorBridge

/-! ## 3. Variation-of-Constants Integral Inequalities -/

section VariationOfConstants

/-- **Variation-of-constants norm inequality.**
If `zTilde` is a Carathéodory solution of $\dot{\tilde{z}} = A \tilde{z} + B \sigma$ on
$[0, \infty)$, then for every $t \ge 0$,
$\|\tilde{z}(t)\| \le \|\exp(t A)\tilde{z}(0)\| +
\int_0^t \|\exp(\tau A) B \sigma(t - \tau)\|\,\mathrm{d}\tau$. -/
theorem norm_sol_le_variationOfConstants {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {σ : ℝ → EuclideanSpace ℝ m} {zTilde : ℝ → EuclideanSpace ℝ n}
    (hz : ODE.IsLinearCaratheodorySolFrom (Matrix.toEuclideanCLM (𝕜 := ℝ) A)
      (fun s ↦ B.toEuclideanLin (σ s)) 0 zTilde)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖zTilde t‖ ≤
      ‖NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) A) (zTilde 0)‖ +
        ∫ τ in (0 : ℝ)..t,
          ‖NormedSpace.exp (τ • Matrix.toEuclideanCLM (𝕜 := ℝ) A)
            (B.toEuclideanLin (σ (t - τ)))‖ := by
  have hv := hz.eq_variationOfConstants ht
  rw [sub_zero] at hv
  have hchg :
      (∫ s in (0 : ℝ)..t,
          NormedSpace.exp ((t - s) • Matrix.toEuclideanCLM (𝕜 := ℝ) A)
            (B.toEuclideanLin (σ s))) =
        ∫ τ in (0 : ℝ)..t,
          NormedSpace.exp (τ • Matrix.toEuclideanCLM (𝕜 := ℝ) A)
            (B.toEuclideanLin (σ (t - τ))) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun s : ℝ ↦
        NormedSpace.exp ((t - s) • Matrix.toEuclideanCLM (𝕜 := ℝ) A)
          (B.toEuclideanLin (σ s)))
      (a := (0 : ℝ)) (b := t) t
    simpa only [sub_self, sub_zero, sub_sub_cancel] using hsub.symm
  rw [hv, hchg]
  exact (norm_add_le _ _).trans
    (add_le_add_right (intervalIntegral.norm_integral_le_integral_norm ht) _)

/-- **Explicit error-norm bound for diagonalizable Hurwitz systems under an a.e. forcing bound.**
If `A` is Hurwitz stable with complex eigendecomposition
`A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹` (`IsUnit V.det`), `zTilde` is a
Carathéodory solution of $\dot{\tilde{z}} = A \tilde{z} + B \sigma$ on $[0, \infty)$, and
$\|\sigma(s)\| \le M$ for a.e. $s \in [0, t]$ with $M \ge 0$, then for every $t \ge 0$,
$\|\tilde{z}(t)\| \le \|\tilde{z}(0)\| \kappa(V) e^{-c t} +
\frac{\kappa(V)}{c} \|B\| (1 - e^{-c t}) M$. -/
theorem norm_sol_le_of_diag_of_ae_bound {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    {V : Matrix n n ℂ} {lam : n → ℂ} (hV : IsUnit V.det)
    (hdiag : A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹)
    {B : Matrix n m ℝ} {σ : ℝ → EuclideanSpace ℝ m} {zTilde : ℝ → EuclideanSpace ℝ n}
    (hz : ODE.IsLinearCaratheodorySolFrom (Matrix.toEuclideanCLM (𝕜 := ℝ) A)
      (fun s ↦ B.toEuclideanLin (σ s)) 0 zTilde)
    {t M : ℝ} (ht : 0 ≤ t) (hM : 0 ≤ M)
    (hσ : ∀ᵐ s ∂volume.restrict (Set.Icc 0 t), ‖σ s‖ ≤ M) :
    ‖zTilde t‖ ≤
      ‖zTilde 0‖ * V.l2CondNumber * Real.exp (-spectralAbscissaGap lam * t) +
        (V.l2CondNumber / spectralAbscissaGap lam) * ‖B‖ *
          (1 - Real.exp (-spectralAbscissaGap lam * t)) * M := by
  let Aop := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let Bop := B.toEuclideanLin.toContinuousLinearMap
  have hv := hz.eq_variationOfConstants ht
  rw [sub_zero] at hv
  have h1 : ‖NormedSpace.exp (t • Aop) (zTilde 0)‖ ≤
      ‖zTilde 0‖ * V.l2CondNumber * Real.exp (-spectralAbscissaGap lam * t) := by
    calc
      ‖NormedSpace.exp (t • Aop) (zTilde 0)‖
          ≤ ‖NormedSpace.exp (t • Aop)‖ * ‖zTilde 0‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (V.l2CondNumber * Real.exp (-spectralAbscissaGap lam * t)) * ‖zTilde 0‖ :=
        mul_le_mul_of_nonneg_right
          (norm_exp_smul_toEuclideanCLM_le_of_diag hA hV hdiag ht) (norm_nonneg _)
      _ = ‖zTilde 0‖ * V.l2CondNumber * Real.exp (-spectralAbscissaGap lam * t) := by ring
  have hpt : ∀ᵐ s, s ∈ Set.Ioc (0 : ℝ) t →
      ‖NormedSpace.exp ((t - s) • Aop) (B.toEuclideanLin (σ s))‖ ≤
        ‖(NormedSpace.exp ((t - s) • Aop)).comp Bop‖ * M := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hσ] with s hσs hs
    have hcomp : NormedSpace.exp ((t - s) • Aop) (B.toEuclideanLin (σ s)) =
        ((NormedSpace.exp ((t - s) • Aop)).comp Bop) (σ s) := rfl
    rw [hcomp]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left (hσs ⟨hs.1.le, hs.2⟩) (norm_nonneg _))
  have hdom_cont : Continuous (fun s : ℝ ↦ ‖(NormedSpace.exp ((t - s) • Aop)).comp Bop‖ * M) :=
    ((continuous_exp_smul_comp A B).comp (continuous_const.sub continuous_id)).norm.mul
      continuous_const
  have hdom_eq :
      (∫ s in (0 : ℝ)..t, ‖(NormedSpace.exp ((t - s) • Aop)).comp Bop‖ * M) =
        (∫ τ in (0 : ℝ)..t, ‖(NormedSpace.exp (τ • Aop)).comp Bop‖) * M := by
    rw [intervalIntegral.integral_mul_const]
    congr 1
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun τ : ℝ ↦ ‖(NormedSpace.exp (τ • Aop)).comp Bop‖)
      (a := (0 : ℝ)) (b := t) t
    simpa only [sub_self, sub_zero] using hsub
  have h2 :
      ‖∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • Aop) (B.toEuclideanLin (σ s))‖ ≤
        (V.l2CondNumber / spectralAbscissaGap lam) * ‖B‖ *
          (1 - Real.exp (-spectralAbscissaGap lam * t)) * M := by
    calc
      ‖∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • Aop) (B.toEuclideanLin (σ s))‖
          ≤ ∫ s in (0 : ℝ)..t, ‖(NormedSpace.exp ((t - s) • Aop)).comp Bop‖ * M :=
        intervalIntegral.norm_integral_le_of_norm_le ht hpt (hdom_cont.intervalIntegrable 0 t)
      _ = (∫ τ in (0 : ℝ)..t, ‖(NormedSpace.exp (τ • Aop)).comp Bop‖) * M := hdom_eq
      _ ≤ (V.l2CondNumber / spectralAbscissaGap lam) * ‖Bop‖ *
            (1 - Real.exp (-spectralAbscissaGap lam * t)) * M :=
        mul_le_mul_of_nonneg_right
          (integral_norm_exp_smul_comp_le_of_diag hA hV hdiag B ht) hM
      _ = (V.l2CondNumber / spectralAbscissaGap lam) * ‖B‖ *
            (1 - Real.exp (-spectralAbscissaGap lam * t)) * M := by
        rw [Matrix.l2_opNorm_def]; rfl
  rw [hv]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

end VariationOfConstants

/-! ## 4. Concrete `2 × 2` Witnesses -/

section Witnesses

/-- **Witness 1 (non-normal real Hurwitz diagonalizable matrix).**
The upper-triangular matrix `A = [[-1, 1], [0, -2]]` is Hurwitz stable with real eigendecomposition
`A = V * diag(-1, -2) * V⁻¹` for `V = [[1, 1], [0, -1]]`, spectral abscissa gap `c = 1`, condition
number `κ(V) > 1`, and satisfies `‖exp(t A)‖ ≤ κ(V) e^{-t}` for all `t ≥ 0`. -/
theorem exists_nonnormal_real_hurwitz_exp_decay_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 1], ![0, -2]]
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, -1]]
    let lam : Fin 2 → ℝ := ![-1, -2]
    A.IsHurwitzStable ∧ IsUnit V.det ∧ A = V * Matrix.diagonal lam * V⁻¹ ∧
      spectralAbscissaGap (fun i ↦ (lam i : ℂ)) = 1 ∧ 1 < V.l2CondNumber ∧
      ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ V.l2CondNumber * Real.exp (-t) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 1], ![0, -2]]
  set V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, -1]]
  set lam : Fin 2 → ℝ := ![-1, -2]
  have hV_det : V.det = -1 := by
    rw [Matrix.det_fin_two]
    norm_num [V]
  have hV_unit : IsUnit V.det := by
    rw [hV_det]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hVV : V * V = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_two]
  have hV_inv : V⁻¹ = V := Matrix.inv_eq_right_inv hVV
  have hdiag : A = V * Matrix.diagonal lam * V⁻¹ := by
    rw [hV_inv, Matrix.mul_assoc]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, V, lam, Matrix.mul_apply, Fin.sum_univ_two]
  let Vc : Matrix (Fin 2) (Fin 2) ℂ := V.map (algebraMap ℝ ℂ)
  have hVc_unit : IsUnit Vc.det := by
    have hdet : Vc.det = algebraMap ℝ ℂ V.det := ((algebraMap ℝ ℂ).map_det V).symm
    rw [hdet]
    exact hV_unit.map (algebraMap ℝ ℂ)
  have hVc_inv : Vc⁻¹ = V⁻¹.map (algebraMap ℝ ℂ) := by
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv V hV_unit,
      Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)]
  have hdiag_c : A.map (algebraMap ℝ ℂ) =
      Vc * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Vc⁻¹ := by
    rw [hdiag, Matrix.map_mul, Matrix.map_mul, ← hVc_inv]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hA : A.IsHurwitzStable := by
    rw [isHurwitzStable_iff_of_diag hVc_unit hdiag_c]
    intro i
    fin_cases i <;> norm_num [lam]
  have hgap : spectralAbscissaGap (fun i ↦ (lam i : ℂ)) = 1 := by
    rw [spectralAbscissaGap_def]
    apply le_antisymm
    · exact (Finset.inf'_le (f := fun i : Fin 2 ↦ |((lam i : ℂ)).re|)
        (Finset.mem_univ (0 : Fin 2))).trans (by norm_num [lam])
    · refine (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ ?_
      fin_cases i <;> norm_num [lam]
  have hcond_gt : 1 < V.l2CondNumber := by
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    have hx_sq : ‖x‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [x, Fin.sum_univ_two]
      norm_num
    have hVx_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) V x‖ ^ 2 = 5 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [V, x, Fin.sum_univ_two]
      norm_num
    have hle : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) V x‖ ^ 2 ≤
        (‖V‖ * ‖x‖) ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [← Matrix.l2_opNorm_toEuclideanCLM]
      exact (Matrix.toEuclideanCLM (𝕜 := ℝ) V).le_opNorm x
    rw [hVx_sq, mul_pow, hx_sq] at hle
    rw [Matrix.l2CondNumber_def, hV_inv, ← sq]
    linarith
  refine ⟨hA, hV_unit, hdiag, hgap, hcond_gt, fun t ht ↦ ?_⟩
  simpa [hgap] using norm_exp_smul_le_of_real_diag hA hV_unit hdiag ht

/-- **Witness 2 (complex-conjugate rotation-damping matrix).**
The normal Hurwitz matrix `A = [[-2, 1], [-1, -2]]` has complex-conjugate eigenvalues `-2 ± i`,
spectral abscissa gap `c = 2`, unitary eigenvector matrix `V` (`κ(V) = 1`), and satisfies
`‖exp(t A)‖ ≤ e^{-2 t}` for all `t ≥ 0`. -/
theorem exists_complex_conj_hurwitz_exp_decay_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-2, 1], ![-1, -2]]
    let s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    let V : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![s, s], ![s * Complex.I, -s * Complex.I]]
    let lam : Fin 2 → ℂ := ![-2 + Complex.I, -2 - Complex.I]
    A.IsHurwitzStable ∧ V ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ IsUnit V.det ∧
      A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹ ∧
      spectralAbscissaGap lam = 2 ∧ V.l2CondNumber = 1 ∧
      ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ Real.exp (-2 * t) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-2, 1], ![-1, -2]]
  set s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  set V : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![s, s], ![s * Complex.I, -s * Complex.I]]
  set lam : Fin 2 → ℂ := ![-2 + Complex.I, -2 - Complex.I]
  have hs_sq : s ^ 2 = (2 : ℂ)⁻¹ := by
    rw [sq]
    dsimp only [s]
    have hreal : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    calc
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
          = ((((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ)) : ℂ) := by push_cast; rfl
      _ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by rw [hreal]
      _ = (2 : ℂ)⁻¹ := by push_cast; rfl
  have hs_conj : (starRingEnd ℂ) s = s := Complex.conj_ofReal _
  have hVH_V : Vᴴ * V = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> rw [Matrix.mul_apply, Fin.sum_univ_two]
    · change (starRingEnd ℂ) s * s + (starRingEnd ℂ) (s * Complex.I) * (s * Complex.I) = 1
      rw [map_mul, hs_conj, Complex.conj_I]
      linear_combination 2 * hs_sq - s ^ 2 * Complex.I_sq
    · change (starRingEnd ℂ) s * s + (starRingEnd ℂ) (s * Complex.I) * (-s * Complex.I) = 0
      rw [map_mul, hs_conj, Complex.conj_I]
      linear_combination s ^ 2 * Complex.I_sq
    · change (starRingEnd ℂ) s * s + (starRingEnd ℂ) (-s * Complex.I) * (s * Complex.I) = 0
      rw [map_mul, map_neg, hs_conj, Complex.conj_I]
      linear_combination s ^ 2 * Complex.I_sq
    · change (starRingEnd ℂ) s * s + (starRingEnd ℂ) (-s * Complex.I) * (-s * Complex.I) = 1
      rw [map_mul, map_neg, hs_conj, Complex.conj_I]
      linear_combination 2 * hs_sq - s ^ 2 * Complex.I_sq
  have hV_mem : V ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    Matrix.mem_unitaryGroup_iff'.mpr hVH_V
  have hV_inv : V⁻¹ = Vᴴ := Matrix.inv_eq_left_inv hVH_V
  have hV_unit : IsUnit V.det := by
    have hprod : Vᴴ.det * V.det = 1 := by rw [← Matrix.det_mul, hVH_V, Matrix.det_one]
    exact isUnit_iff_exists_inv'.mpr ⟨Vᴴ.det, hprod⟩
  have hdiag : A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lam * V⁻¹ := by
    rw [hV_inv, Matrix.mul_assoc]
    ext i j
    fin_cases i <;> fin_cases j <;>
      rw [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_mul,
        Matrix.diagonal_mul]
    · change ((-2 : ℝ) : ℂ) =
        s * ((-2 + Complex.I) * (starRingEnd ℂ) s) + s * ((-2 - Complex.I) * (starRingEnd ℂ) s)
      rw [hs_conj, Complex.ofReal_neg, Complex.ofReal_ofNat]
      linear_combination 4 * hs_sq
    · change ((1 : ℝ) : ℂ) =
        s * ((-2 + Complex.I) * (starRingEnd ℂ) (s * Complex.I)) +
          s * ((-2 - Complex.I) * (starRingEnd ℂ) (-s * Complex.I))
      rw [map_mul, map_mul, map_neg, hs_conj, Complex.conj_I, Complex.ofReal_one]
      linear_combination -2 * hs_sq + 2 * s ^ 2 * Complex.I_sq
    · change ((-1 : ℝ) : ℂ) =
        (s * Complex.I) * ((-2 + Complex.I) * (starRingEnd ℂ) s) +
          (-s * Complex.I) * ((-2 - Complex.I) * (starRingEnd ℂ) s)
      rw [hs_conj, Complex.ofReal_neg, Complex.ofReal_one]
      linear_combination 2 * hs_sq - 2 * s ^ 2 * Complex.I_sq
    · change ((-2 : ℝ) : ℂ) =
        (s * Complex.I) * ((-2 + Complex.I) * (starRingEnd ℂ) (s * Complex.I)) +
          (-s * Complex.I) * ((-2 - Complex.I) * (starRingEnd ℂ) (-s * Complex.I))
      rw [map_mul, map_mul, map_neg, hs_conj, Complex.conj_I, Complex.ofReal_neg,
        Complex.ofReal_ofNat]
      linear_combination 4 * hs_sq - 4 * s ^ 2 * Complex.I_sq
  have hA : A.IsHurwitzStable := by
    rw [isHurwitzStable_iff_of_diag hV_unit hdiag]
    intro i
    fin_cases i <;> simp [lam]
  have hgap : spectralAbscissaGap lam = 2 := by
    rw [spectralAbscissaGap_def]
    apply le_antisymm
    · exact (Finset.inf'_le (f := fun i : Fin 2 ↦ |(lam i).re|)
        (Finset.mem_univ (0 : Fin 2))).trans (by simp [lam])
    · refine (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ ?_
      fin_cases i <;> simp [lam]
  have hcond : V.l2CondNumber = 1 :=
    Matrix.l2CondNumber_eq_one_of_mem_unitaryGroup hV_mem
  refine ⟨hA, hV_mem, hV_unit, hdiag, hgap, hcond, fun t ht ↦ ?_⟩
  simpa [hgap, hcond] using norm_exp_smul_le_of_diag hA hV_unit hdiag ht

end Witnesses

end Papers.arxiv_2304_08837
