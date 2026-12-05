module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João R. Cardoso, "Computing the
   Mittag-Leffler Function of a Matrix Argument", arXiv:2310.01896,
   https://arxiv.org/abs/2310.01896. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Matrix Mittag-Leffler Function and Taylor Series Foundations

Defines the two-parameter matrix Mittag-Leffler function
$E_{\alpha,\beta}(A) = \sum_{k=0}^\infty \Gamma(\alpha k + \beta)^{-1} A^k$,
its $m$-th Taylor partial sum, and its Taylor remainder for square complex matrices
$A \in \mathbb{C}^{n \times n}$, together with convergence, remainder series bounds, unitary
similarity invariance, block-diagonal compatibility, commutativity $E_{\alpha,\beta}(T) T =
T E_{\alpha,\beta}(T)$, and closed-form $1 \times 1$ and $2 \times 2$ upper-triangular
evaluations.

## Main declarations

- `Papers.«arxiv-2310.01896».matrixMittagLeffler`: the matrix Mittag-Leffler series
  $E_{\alpha,\beta}(A)$.
- `Papers.«arxiv-2310.01896».taylorPartialSum`: the truncated Taylor polynomial of degree $m$.
- `Papers.«arxiv-2310.01896».taylorRemainder`: the matrix Taylor truncation error
  $E_{\alpha,\beta}(A) - S_m(A)$.
- `Papers.«arxiv-2310.01896».IsSubordinateMatrixNorm`: subordinate matrix norm predicate,
  instantiated for Euclidean ($L^2$) and $\ell_\infty$ operator norms.
- `Papers.«arxiv-2310.01896».hasSum_matrixMittagLeffler`: unconditional convergence for
  $\alpha > 0$.
- `Papers.«arxiv-2310.01896».norm_taylorRemainder_le_tsum`: tail norm bound under any
  subordinate matrix norm.
- `Papers.«arxiv-2310.01896».matrixMittagLeffler_conj_unitary`,
  `Papers.«arxiv-2310.01896».matrixMittagLeffler_blockDiagonal`,
  `Papers.«arxiv-2310.01896».commute_matrixMittagLeffler_self`,
  `Papers.«arxiv-2310.01896».matrixMittagLeffler_finTwo_of_ne`: algebraic and block identities.

## Source correspondence

- `Cardoso_ML_function.tex` (`arXiv:2310.01896`):
  - Equation `\label{ml-function}`: `matrixMittagLeffler`.
  - Section 1 (`E_{1,1}(z) = e^z`, unitary similarity, block diagonal):
    `matrixMittagLeffler_one_one`, `matrixMittagLeffler_conj_unitary`,
    `matrixMittagLeffler_blockDiagonal`.
  - Equation `\label{err-taylor}`: `taylorPartialSum`, `taylorRemainder`,
    `norm_taylorRemainder_le_tsum`.
  - Section 5.1 (`FT = TF`): `commute_matrixMittagLeffler_self`.
  - Algorithm `\label{algorithm3}` (Steps 3(a)--3(b)): `matrixMittagLeffler_finOne_apply`,
    `matrixMittagLeffler_finTwo_of_ne`.

## Formalization notes

None in this module; see `README.md#formalization-notes` for discrepancies in downstream
sections.
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2310_01896

section Definitions

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Two-parameter matrix Mittag-Leffler function
$E_{\alpha,\beta}(A) = \sum_{k=0}^\infty \frac{A^k}{\Gamma(\alpha k + \beta)}$ for
$A \in \mathbb{C}^{n \times n}$ and real parameters $\alpha, \beta$. -/
@[expose] def matrixMittagLeffler (α β : ℝ) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑' k : ℕ, (Complex.Gamma ((α : ℂ) * (k : ℂ) + (β : ℂ)))⁻¹ • A ^ k

/-- Definitional unfolding of `matrixMittagLeffler`. -/
lemma matrixMittagLeffler_def (α β : ℝ) (A : Matrix n n ℂ) :
    matrixMittagLeffler α β A =
      ∑' k : ℕ, (Complex.Gamma ((α : ℂ) * (k : ℂ) + (β : ℂ)))⁻¹ • A ^ k :=
  rfl

/-- Degree-$m$ Taylor partial sum
$S_m(A) = \sum_{k=0}^m \frac{A^k}{\Gamma(\alpha k + \beta)}$ of the matrix Mittag-Leffler
function. -/
@[expose] def taylorPartialSum (α β : ℝ) (m : ℕ) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ k ∈ Finset.range (m + 1), (Complex.Gamma ((α : ℂ) * (k : ℂ) + (β : ℂ)))⁻¹ • A ^ k

/-- Definitional unfolding of `taylorPartialSum`. -/
lemma taylorPartialSum_def (α β : ℝ) (m : ℕ) (A : Matrix n n ℂ) :
    taylorPartialSum α β m A =
      ∑ k ∈ Finset.range (m + 1), (Complex.Gamma ((α : ℂ) * (k : ℂ) + (β : ℂ)))⁻¹ • A ^ k :=
  rfl

/-- Matrix-valued Taylor truncation error
$E_{\alpha,\beta}(A) - \sum_{k=0}^m \frac{A^k}{\Gamma(\alpha k + \beta)}$. -/
@[expose] def taylorRemainder (α β : ℝ) (m : ℕ) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  matrixMittagLeffler α β A - taylorPartialSum α β m A

/-- Definitional unfolding of `taylorRemainder`. -/
lemma taylorRemainder_def (α β : ℝ) (m : ℕ) (A : Matrix n n ℂ) :
    taylorRemainder α β m A = matrixMittagLeffler α β A - taylorPartialSum α β m A :=
  rfl

/-- Subordinate matrix norm on `Matrix n n ℂ` (covering induced operator norms such as
$\|\cdot\|_2$, $\|\cdot\|_\infty$, $\|\cdot\|_1$). -/
class IsSubordinateMatrixNorm (normFn : Matrix n n ℂ → ℝ) : Prop where
  /-- Nonnegativity of the matrix norm. -/
  nonneg : ∀ A : Matrix n n ℂ, 0 ≤ normFn A
  /-- Definiteness of the matrix norm. -/
  zero_iff : ∀ A : Matrix n n ℂ, normFn A = 0 ↔ A = 0
  /-- Identity normalization $\|I\| \le 1$. -/
  norm_one_le : normFn 1 ≤ 1
  /-- Subadditivity (triangle inequality). -/
  add_le : ∀ A B : Matrix n n ℂ, normFn (A + B) ≤ normFn A + normFn B
  /-- Absolute homogeneity under complex scalar multiplication. -/
  smul_eq : ∀ (c : ℂ) (A : Matrix n n ℂ), normFn (c • A) = ‖c‖ * normFn A
  /-- Submultiplicativity $\|AB\| \le \|A\|\,\|B\|$. -/
  mul_le : ∀ A B : Matrix n n ℂ, normFn (A * B) ≤ normFn A * normFn B

/-- The Euclidean ($L^2$) operator norm satisfies `IsSubordinateMatrixNorm`. -/
theorem isSubordinateMatrixNorm_l2Op :
    IsSubordinateMatrixNorm
      (fun A : Matrix n n ℂ ↦
        open scoped Matrix.Norms.L2Operator in ‖A‖) := by
  open scoped Matrix.Norms.L2Operator in
  exact
    { nonneg := fun A ↦ norm_nonneg A
      zero_iff := fun _ ↦ norm_eq_zero
      norm_one_le := Matrix.l2_opNorm_one_le
      add_le := fun A B ↦ norm_add_le A B
      smul_eq := fun c A ↦ norm_smul c A
      mul_le := fun A B ↦ norm_mul_le A B }

/-- The $\ell_\infty$ operator norm satisfies `IsSubordinateMatrixNorm`. -/
theorem isSubordinateMatrixNorm_linftyOp :
    IsSubordinateMatrixNorm
      (fun A : Matrix n n ℂ ↦
        open scoped Matrix.Norms.Operator in ‖A‖) := by
  open scoped Matrix.Norms.Operator in
  exact
    { nonneg := fun A ↦ norm_nonneg A
      zero_iff := fun _ ↦ norm_eq_zero
      norm_one_le := by
        rw [Matrix.linfty_opNorm_def]
        norm_cast
        exact Finset.sup_le fun i _ ↦ by simp [Matrix.one_apply, apply_ite nnNorm]
      add_le := fun A B ↦ norm_add_le A B
      smul_eq := fun c A ↦ norm_smul c A
      mul_le := fun A B ↦ norm_mul_le A B }

end Definitions

section Convergence

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Power submultiplicativity `normFn (A ^ k) ≤ normFn A ^ k` for every `k : ℕ`. -/
theorem IsSubordinateMatrixNorm.pow_le {normFn : Matrix n n ℂ → ℝ}
    (hN : IsSubordinateMatrixNorm normFn) (A : Matrix n n ℂ) (k : ℕ) :
    normFn (A ^ k) ≤ normFn A ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact hN.norm_one_le
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (hN.mul_le (A ^ k) A).trans
      (mul_le_mul_of_nonneg_right ih (hN.nonneg A))

private lemma subordinate_sum_le {normFn : Matrix n n ℂ → ℝ}
    [hN : IsSubordinateMatrixNorm normFn] {ι : Type*} (s : Finset ι)
    (f : ι → Matrix n n ℂ) :
    normFn (∑ i ∈ s, f i) ≤ ∑ i ∈ s, normFn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [(hN.zero_iff 0).mpr rfl]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hN.add_le (f a) (∑ i ∈ s, f i)).trans (add_le_add_right ih _)

private lemma continuous_subordinate (normFn : Matrix n n ℂ → ℝ)
    [hN : IsSubordinateMatrixNorm normFn] :
    Continuous normFn := by
  let _ : NormedAddCommGroup (Matrix n n ℂ) := Matrix.normedAddCommGroup
  let C : ℝ := ∑ i : n, ∑ j : n, normFn (Matrix.single i j 1)
  have hC : 0 ≤ C :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hN.nonneg _
  have hbound : ∀ M : Matrix n n ℂ, normFn M ≤ C * ‖M‖ := by
    intro M
    have hdecomp : M = ∑ i : n, ∑ j : n, M i j • Matrix.single i j (1 : ℂ) := by
      ext a b
      simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
    calc normFn M = normFn (∑ i : n, ∑ j : n, M i j • Matrix.single i j (1 : ℂ)) := by
          conv_lhs => rw [hdecomp]
      _ ≤ ∑ i : n, ∑ j : n, normFn (M i j • Matrix.single i j (1 : ℂ)) :=
          (subordinate_sum_le _ _).trans
            (Finset.sum_le_sum fun i _ ↦ subordinate_sum_le _ _)
      _ = ∑ i : n, ∑ j : n, ‖M i j‖ * normFn (Matrix.single i j (1 : ℂ)) := by
          simp_rw [hN.smul_eq]
      _ ≤ ∑ i : n, ∑ j : n, ‖M‖ * normFn (Matrix.single i j (1 : ℂ)) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_right (Matrix.norm_apply_le_norm M) (hN.nonneg _)
      _ = C * ‖M‖ := by
          simp only [C, ← Finset.mul_sum, mul_comm]
  have hneg : ∀ M : Matrix n n ℂ, normFn (-M) = normFn M := by
    intro M
    have h := hN.smul_eq (-1 : ℂ) M
    simpa using h
  refine Metric.continuous_iff.mpr fun M ε hε ↦ ?_
  refine ⟨ε / (C + 1), div_pos hε (by positivity), fun M' hdist ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 : normFn M' - normFn M ≤ normFn (M' - M) := sub_le_iff_le_add.mpr (by
    simpa [sub_add_cancel] using hN.add_le (M' - M) M)
  have h2 : normFn M - normFn M' ≤ normFn (M' - M) := by
    rw [← hneg (M' - M), neg_sub]
    exact sub_le_iff_le_add.mpr (by simpa [sub_add_cancel] using hN.add_le (M - M') M')
  have habs : |normFn M' - normFn M| ≤ normFn (M' - M) := abs_le.mpr ⟨by linarith, h1⟩
  calc |normFn M' - normFn M| ≤ normFn (M' - M) := habs
    _ ≤ C * ‖M' - M‖ := hbound (M' - M)
    _ ≤ (C + 1) * dist M' M := by
        rw [dist_eq_norm]
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (C + 1) * (ε / (C + 1)) :=
        mul_lt_mul_of_pos_left hdist (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Termwise norm summability of the matrix Mittag-Leffler series under any subordinate
matrix norm when $\alpha > 0$. -/
theorem summable_norm_matrixMittagLeffler_term (normFn : Matrix n n ℂ → ℝ)
    [hN : IsSubordinateMatrixNorm normFn] {α : ℝ} (hα : 0 < α) (β : ℝ) (A : Matrix n n ℂ) :
    Summable fun k : ℕ ↦
      normFn ((Complex.Gamma ((α : ℂ) * (k : ℂ) + (β : ℂ)))⁻¹ • A ^ k) := by
  have hsum : Summable fun k : ℕ ↦
      normFn A ^ k / ‖Complex.Gamma ((α : ℂ) * (k : ℂ) + (β : ℂ))‖ :=
    Complex.summable_pow_div_norm_Gamma (by exact_mod_cast hα) (β : ℂ) (hN.nonneg A)
  refine Summable.of_nonneg_of_le (fun _ ↦ hN.nonneg _) (fun k ↦ ?_) hsum
  calc normFn ((Complex.Gamma ((α : ℂ) * (k : ℂ) + (β : ℂ)))⁻¹ • A ^ k)
      = ‖(Complex.Gamma ((α : ℂ) * (k : ℂ) + (β : ℂ)))⁻¹‖ * normFn (A ^ k) := hN.smul_eq _ _
    _ ≤ ‖Complex.Gamma ((α : ℂ) * (k : ℂ) + (β : ℂ))‖⁻¹ * normFn A ^ k := by
        rw [norm_inv]
        exact mul_le_mul_of_nonneg_left (hN.pow_le A k) (by positivity)
    _ = normFn A ^ k / ‖Complex.Gamma ((α : ℂ) * (k : ℂ) + (β : ℂ))‖ := by
        rw [div_eq_mul_inv, mul_comm]

/-- Absolute convergence of the matrix Mittag-Leffler series for $\alpha > 0$. -/
theorem summable_matrixMittagLeffler_term {α : ℝ} (hα : 0 < α) (β : ℝ) (A : Matrix n n ℂ) :
    Summable fun k : ℕ ↦
      (Complex.Gamma ((α : ℂ) * (k : ℂ) + (β : ℂ)))⁻¹ • A ^ k := by
  open scoped Matrix.Norms.L2Operator in
  let normTwo : Matrix n n ℂ → ℝ := fun M ↦ ‖M‖
  have : IsSubordinateMatrixNorm normTwo := isSubordinateMatrixNorm_l2Op
  have hsum : Summable fun k : ℕ ↦
      normTwo ((Complex.Gamma ((α : ℂ) * (k : ℂ) + (β : ℂ)))⁻¹ • A ^ k) :=
    summable_norm_matrixMittagLeffler_term normTwo hα β A
  exact hsum.of_norm

/-- The matrix Mittag-Leffler series sums to `matrixMittagLeffler α β A` when $\alpha > 0$. -/
theorem hasSum_matrixMittagLeffler {α : ℝ} (hα : 0 < α) (β : ℝ) (A : Matrix n n ℂ) :
    HasSum (fun k : ℕ ↦ (Complex.Gamma ((α : ℂ) * (k : ℂ) + (β : ℂ)))⁻¹ • A ^ k)
      (matrixMittagLeffler α β A) :=
  (summable_matrixMittagLeffler_term hα β A).hasSum

/-- Tail series representation of `taylorRemainder α β m A` for $\alpha > 0$. -/
theorem taylorRemainder_eq_tsum {α : ℝ} (hα : 0 < α) (β : ℝ) (m : ℕ) (A : Matrix n n ℂ) :
    taylorRemainder α β m A =
      ∑' j : ℕ,
        (Complex.Gamma ((α : ℂ) * ((j + m + 1 : ℕ) : ℂ) + (β : ℂ)))⁻¹ •
          A ^ (j + m + 1) := by
  rw [taylorRemainder_def, matrixMittagLeffler_def, taylorPartialSum_def]
  have hsplit := (summable_matrixMittagLeffler_term hα β A).sum_add_tsum_nat_add (m + 1)
  rw [← hsplit, add_sub_cancel_left]
  refine tsum_congr fun j ↦ ?_
  have hidx : j + (m + 1) = j + m + 1 := by omega
  rw [hidx]

/-- Tail norm bound on `taylorRemainder α β m A` under any subordinate matrix norm when
$\alpha > 0$ and $\beta > 0$. -/
theorem norm_taylorRemainder_le_tsum (normFn : Matrix n n ℂ → ℝ)
    [hN : IsSubordinateMatrixNorm normFn] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (m : ℕ)
    (A : Matrix n n ℂ) :
    normFn (taylorRemainder α β m A) ≤
      ∑' j : ℕ, normFn (A ^ (j + m + 1)) / Real.Gamma (α * (j + m + 1 : ℕ) + β) := by
  rw [taylorRemainder_eq_tsum hα β m A]
  have hsum_f : Summable fun j : ℕ ↦
      (Complex.Gamma ((α : ℂ) * ((j + m + 1 : ℕ) : ℂ) + (β : ℂ)))⁻¹ • A ^ (j + m + 1) := by
    simpa [Nat.add_assoc] using
      (summable_nat_add_iff (m + 1)).mpr (summable_matrixMittagLeffler_term hα β A)
  have hsum_orig := summable_norm_matrixMittagLeffler_term normFn hα β A
  have hsum_shift : Summable fun j : ℕ ↦
      normFn ((Complex.Gamma ((α : ℂ) * ((j + m + 1 : ℕ) : ℂ) + (β : ℂ)))⁻¹ • A ^ (j + m + 1)) := by
    simpa [Nat.add_assoc] using (summable_nat_add_iff (m + 1)).mpr hsum_orig
  have hterm : ∀ j : ℕ,
      normFn ((Complex.Gamma ((α : ℂ) * ((j + m + 1 : ℕ) : ℂ) + (β : ℂ)))⁻¹ • A ^ (j + m + 1)) =
        normFn (A ^ (j + m + 1)) / Real.Gamma (α * (j + m + 1 : ℕ) + β) := by
    intro j
    have harg : 0 < α * (j + m + 1 : ℕ) + β := by positivity
    have harg_c : (α : ℂ) * ((j + m + 1 : ℕ) : ℂ) + (β : ℂ) =
        ((α * (j + m + 1 : ℕ) + β : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hN.smul_eq, harg_c, Complex.Gamma_ofReal, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.Gamma_pos_of_pos harg).le, div_eq_mul_inv, mul_comm]
  have hle : normFn (∑' j : ℕ,
      (Complex.Gamma ((α : ℂ) * ((j + m + 1 : ℕ) : ℂ) + (β : ℂ)))⁻¹ • A ^ (j + m + 1)) ≤
      ∑' j : ℕ, normFn ((Complex.Gamma ((α : ℂ) * ((j + m + 1 : ℕ) : ℂ) + (β : ℂ)))⁻¹ •
        A ^ (j + m + 1)) := by
    refine le_of_tendsto'
      (((continuous_subordinate normFn).tendsto _).comp hsum_f.hasSum) fun s ↦ ?_
    exact (subordinate_sum_le s _).trans (hsum_shift.sum_le_tsum s fun _ _ ↦ hN.nonneg _)
  exact hle.trans (le_of_eq (tsum_congr hterm))

end Convergence

section AlgebraicProperties

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Evaluation at the zero matrix: $E_{\alpha,\beta}(0) = \Gamma(\beta)^{-1} I$. -/
@[simp]
theorem matrixMittagLeffler_zero (α β : ℝ) :
    matrixMittagLeffler α β (0 : Matrix n n ℂ) =
      (Complex.Gamma (β : ℂ))⁻¹ • (1 : Matrix n n ℂ) := by
  rw [matrixMittagLeffler_def, tsum_eq_single 0]
  · simp
  · intro k hk
    simp [zero_pow hk]

/-- Reduction to the matrix exponential when $\alpha = \beta = 1$:
$E_{1,1}(A) = \exp(A)$. -/
theorem matrixMittagLeffler_one_one (A : Matrix n n ℂ) :
    matrixMittagLeffler 1 1 A = NormedSpace.exp A := by
  rw [matrixMittagLeffler_def, NormedSpace.exp_eq_tsum (𝕂 := ℚ)]
  refine tsum_congr fun k ↦ ?_
  have hG : Complex.Gamma ((1 : ℂ) * (k : ℂ) + 1) = (k.factorial : ℂ) := by
    simpa [add_comm] using Complex.Gamma_nat_eq_factorial k
  rw [Complex.ofReal_one, hG]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Rat.smul_def]
  push_cast
  rfl

/-- Unitary similarity invariance: for $U \in U(n)$,
$E_{\alpha,\beta}(U A U^*) = U E_{\alpha,\beta}(A) U^*$. -/
theorem matrixMittagLeffler_conj_unitary {α : ℝ} (hα : 0 < α) (β : ℝ)
    (U : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    matrixMittagLeffler α β ((U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)ᴴ) =
      (U : Matrix n n ℂ) * matrixMittagLeffler α β A * (U : Matrix n n ℂ)ᴴ := by
  let U₀ : Matrix n n ℂ := (U : Matrix n n ℂ)
  have hU_mul : U₀ᴴ * U₀ = 1 := Matrix.UnitaryGroup.star_mul_self U
  have hU_mul' : U₀ * U₀ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  have hpow : ∀ k : ℕ, (U₀ * A * U₀ᴴ) ^ k = U₀ * A ^ k * U₀ᴴ := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, mul_one]
      exact hU_mul'.symm
    | succ k ih =>
      calc (U₀ * A * U₀ᴴ) ^ (k + 1)
          = (U₀ * A * U₀ᴴ) ^ k * (U₀ * A * U₀ᴴ) := pow_succ _ k
        _ = (U₀ * A ^ k * U₀ᴴ) * (U₀ * A * U₀ᴴ) := by rw [ih]
        _ = U₀ * A ^ k * (U₀ᴴ * U₀) * A * U₀ᴴ := by simp only [Matrix.mul_assoc]
        _ = U₀ * (A ^ k * A) * U₀ᴴ := by rw [hU_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U₀ * A ^ (k + 1) * U₀ᴴ := by rw [← pow_succ]
  have hsum : HasSum (fun k : ℕ ↦ (Complex.Gamma ((α : ℂ) * (k : ℂ) + (β : ℂ)))⁻¹ • A ^ k)
      (matrixMittagLeffler α β A) :=
    hasSum_matrixMittagLeffler hα β A
  have hconj : HasSum (fun k : ℕ ↦
      U₀ * ((Complex.Gamma ((α : ℂ) * (k : ℂ) + (β : ℂ)))⁻¹ • A ^ k) * U₀ᴴ)
      (U₀ * matrixMittagLeffler α β A * U₀ᴴ) :=
    (hsum.mul_left U₀).mul_right U₀ᴴ
  rw [matrixMittagLeffler_def, ← hconj.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [hpow k]
  simp only [Matrix.smul_mul, Matrix.mul_smul]

/-- Commutativity of $E_{\alpha,\beta}(T)$ with $T$:
$E_{\alpha,\beta}(T) T = T E_{\alpha,\beta}(T)$. -/
theorem commute_matrixMittagLeffler_self {α : ℝ} (hα : 0 < α) (β : ℝ) (T : Matrix n n ℂ) :
    Commute (matrixMittagLeffler α β T) T := by
  rw [Commute, SemiconjBy]
  have hsum := hasSum_matrixMittagLeffler hα β T
  rw [← (hsum.mul_right T).tsum_eq, ← (hsum.mul_left T).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, ← pow_succ, ← pow_succ']

private lemma matrix_tsum_apply {m₁ m₂ : Type*} (f : ℕ → Matrix m₁ m₂ ℂ)
    (hf : Summable f) (i : m₁) (j : m₂) :
    (∑' k : ℕ, f k) i j = ∑' k : ℕ, f k i j := by
  have h1 : HasSum (fun k ↦ f k i) ((∑' k : ℕ, f k) i) := Pi.hasSum.mp hf.hasSum i
  have h2 : HasSum (fun k ↦ f k i j) ((∑' k : ℕ, f k) i j) := Pi.hasSum.mp h1 j
  exact h2.tsum_eq.symm

/-- Block-diagonal compatibility:
$E_{\alpha,\beta}(\mathrm{blockDiagonal}(T)) =
\mathrm{blockDiagonal}(i \mapsto E_{\alpha,\beta}(T_i))$. -/
theorem matrixMittagLeffler_blockDiagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ℝ} (hα : 0 < α) (β : ℝ) (T : ι → Matrix n n ℂ) :
    matrixMittagLeffler α β (Matrix.blockDiagonal T) =
      Matrix.blockDiagonal (fun r ↦ matrixMittagLeffler α β (T r)) := by
  ext ⟨i, p⟩ ⟨j, q⟩
  rw [matrixMittagLeffler_def,
    matrix_tsum_apply _ (summable_matrixMittagLeffler_term hα β _) (i, p) (j, q)]
  by_cases hpq : p = q
  · subst hpq
    simp only [Matrix.blockDiagonal_apply_eq, matrixMittagLeffler_def]
    rw [matrix_tsum_apply _ (summable_matrixMittagLeffler_term hα β (T p)) i j]
    refine tsum_congr fun k ↦ ?_
    rw [Matrix.smul_apply, Matrix.smul_apply, ← Matrix.blockDiagonal_pow]
    simp
  · simp only [Matrix.blockDiagonal_apply_ne _ _ _ hpq]
    have hzero : ∀ k : ℕ,
        (((Complex.Gamma ((α : ℂ) * (k : ℂ) + (β : ℂ)))⁻¹ •
          (Matrix.blockDiagonal T) ^ k) (i, p) (j, q)) = 0 := by
      intro k
      rw [Matrix.smul_apply, ← Matrix.blockDiagonal_pow]
      simp only [Matrix.blockDiagonal_apply_ne _ _ _ hpq, smul_zero]
    simp only [hzero, tsum_zero]

/-- For a $1 \times 1$ complex matrix, $E_{\alpha,\beta}(T)_{0,0}$ coincides with the scalar
Mittag-Leffler function $E_{\alpha,\beta}(T_{0,0})$. -/
theorem matrixMittagLeffler_finOne_apply {α : ℝ} (hα : 0 < α) (β : ℝ)
    (T : Matrix (Fin 1) (Fin 1) ℂ) :
    matrixMittagLeffler α β T 0 0 = Complex.mittagLeffler (α : ℂ) (β : ℂ) (T 0 0) := by
  rw [matrixMittagLeffler_def,
    matrix_tsum_apply _ (summable_matrixMittagLeffler_term hα β T) 0 0,
    Complex.mittagLeffler_def]
  refine tsum_congr fun k ↦ ?_
  have hpow : (T ^ k) 0 0 = (T 0 0) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih]
  simp [hpow, div_eq_inv_mul]

private def upperTwo (t₁₁ t₁₂ t₂₂ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then t₁₁
    else if i = 0 ∧ j = 1 then t₁₂
    else if i = 1 ∧ j = 1 then t₂₂
    else 0

private lemma upperTwo_pow (t₁₁ t₁₂ t₂₂ : ℂ) (k : ℕ) :
    upperTwo t₁₁ t₁₂ t₂₂ ^ k =
      upperTwo (t₁₁ ^ k)
        (t₁₂ * ∑ j ∈ Finset.range k, t₁₁ ^ j * t₂₂ ^ (k - 1 - j))
        (t₂₂ ^ k) := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upperTwo]
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j
    · simp [upperTwo, Matrix.mul_apply, pow_succ]
    · simp only [upperTwo, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, and_self, and_false, and_true,
        ↓reduceIte]
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      have hshift : ∑ x ∈ Finset.range k, t₁₁ ^ x * t₂₂ ^ (k - x) =
          (∑ x ∈ Finset.range k, t₁₁ ^ x * t₂₂ ^ (k - 1 - x)) * t₂₂ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxk : x < k := Finset.mem_range.mp hx
        have hexp : k - x = (k - 1 - x) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      rw [hshift]
      ring
    · simp [upperTwo, Matrix.mul_apply]
    · simp [upperTwo, Matrix.mul_apply, pow_succ]

/-- Closed-form evaluation of $E_{\alpha,\beta}(T)$ for a $2 \times 2$ upper-triangular complex
matrix $T = \begin{pmatrix} t_{11} & t_{12} \\ 0 & t_{22} \end{pmatrix}$ with distinct diagonal
entries $t_{11} \neq t_{22}$ (Algorithm 5.2, Step 3(b)). -/
theorem matrixMittagLeffler_finTwo_of_ne {α : ℝ} (hα : 0 < α) (β : ℝ)
    {T : Matrix (Fin 2) (Fin 2) ℂ} (hT21 : T 1 0 = 0) (hne : T 0 0 ≠ T 1 1) :
    matrixMittagLeffler α β T 0 0 = Complex.mittagLeffler (α : ℂ) (β : ℂ) (T 0 0) ∧
    matrixMittagLeffler α β T 1 1 = Complex.mittagLeffler (α : ℂ) (β : ℂ) (T 1 1) ∧
    matrixMittagLeffler α β T 0 1 =
      T 0 1 * (Complex.mittagLeffler (α : ℂ) (β : ℂ) (T 1 1) -
        Complex.mittagLeffler (α : ℂ) (β : ℂ) (T 0 0)) / (T 1 1 - T 0 0) ∧
    matrixMittagLeffler α β T 1 0 = 0 := by
  have hTeq : T = upperTwo (T 0 0) (T 0 1) (T 1 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upperTwo, hT21]
  have hsum := summable_matrixMittagLeffler_term hα β T
  have h00 : matrixMittagLeffler α β T 0 0 = Complex.mittagLeffler (α : ℂ) (β : ℂ) (T 0 0) := by
    rw [matrixMittagLeffler_def, matrix_tsum_apply _ hsum 0 0, Complex.mittagLeffler_def]
    refine tsum_congr fun k ↦ ?_
    rw [hTeq, upperTwo_pow]
    simp [upperTwo, div_eq_inv_mul]
  have h11 : matrixMittagLeffler α β T 1 1 = Complex.mittagLeffler (α : ℂ) (β : ℂ) (T 1 1) := by
    rw [matrixMittagLeffler_def, matrix_tsum_apply _ hsum 1 1, Complex.mittagLeffler_def]
    refine tsum_congr fun k ↦ ?_
    rw [hTeq, upperTwo_pow]
    simp [upperTwo, div_eq_inv_mul]
  have h10 : matrixMittagLeffler α β T 1 0 = 0 := by
    rw [matrixMittagLeffler_def, matrix_tsum_apply _ hsum 1 0]
    have hz : ∀ k : ℕ, (((Complex.Gamma ((α : ℂ) * (k : ℂ) + (β : ℂ)))⁻¹ • T ^ k) 1 0) = 0 := by
      intro k
      rw [hTeq, upperTwo_pow]
      simp [upperTwo]
    simp [hz]
  have hcomm := commute_matrixMittagLeffler_self hα β T
  have hentry := congr_fun (congr_fun hcomm 0) 1
  dsimp only [Matrix.mul_apply] at hentry
  rw [Fin.sum_univ_two, Fin.sum_univ_two, h00, h11] at hentry
  have hdiff : T 1 1 - T 0 0 ≠ 0 := sub_ne_zero.mpr hne.symm
  have h01 : matrixMittagLeffler α β T 0 1 =
      T 0 1 * (Complex.mittagLeffler (α : ℂ) (β : ℂ) (T 1 1) -
        Complex.mittagLeffler (α : ℂ) (β : ℂ) (T 0 0)) / (T 1 1 - T 0 0) := by
    rw [eq_div_iff hdiff]
    linear_combination hentry
  exact ⟨h00, h11, h01, h10⟩

end AlgebraicProperties

end Papers.arxiv_2310_01896
