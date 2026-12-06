module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenzheng Guo, Jing Zhao, "Two-step
   inertial Bregman proximal alternating linearized minimization algorithm for nonconvex and
   nonsmooth problems", arXiv:2306.07614 (v1), https://arxiv.org/abs/2306.07614v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Analysis.Matrix.KroneckerGradient
public import PaperLib.Optimization.SparseSphere.Basic
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2306_07614.Algorithm
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Sparse Nonnegative Matrix Factorization Model

This module formalizes Section 4.1 (`\subsection{Sparse nonnegative matrix factorization}`,
lines 769–785) of Chenzheng Guo and Jing Zhao, *"Two-step inertial Bregman proximal alternating
linearized minimization algorithm for nonconvex and nonsmooth problems"*, `arXiv:2306.07614v1`,
under standard Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

1. **Frobenius inner product and matrix-factorization coupling**: uses
   `Matrix.frobeniusInnerProductSpace` (`TauCeti.Analysis.Matrix.Frobenius`) and
   `Matrix.frobeniusInnerCLM` (`PaperLib.Analysis.Matrix.KroneckerGradient`) for
   `sparseNmfCoupling` (`Q(X, Y) = (λ / 2) ‖A - X Y‖_F^2`), `C^∞` smoothness, partial Fréchet
   derivatives and Hilbert gradients, partial Lipschitz moduli, and bounded-ball joint Lipschitz
   continuity `lipschitzOnWith_sparseNmfJointGrad`.
2. **Column-wise `ℓ₀` sparsity, nonnegativity indicators, and two-block conversion**: defines
   `colZeroNorm` via `EuclideanSpace.l0Norm`, lower semicontinuity, `nonnegMatrixReg`,
   constrained `(4.1)` conversion `isMinOn_sparseNmfConstrained_iff_twoBlockObj`, penalized
   `sparseNmfObj`, `sparseNmfQuadGen`, and `Algorithm.lean` integration (`blockGradX`, `blockGradY`,
   `HasBlockLipschitzGrad`, `exists_sparseNmf_tiBPALMSeq`, and a non-degenerate witness).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_07614

open Filter Matrix Set
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius NNReal Topology

/-! ### Matrix coupling and partial/joint gradient regularity (Section 4.1, lines 770–780) -/

private def matrixEntryCLM {m n : ℕ} (i : Fin m) (j : Fin n) : Matrix (Fin m) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖; rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm M i j

private lemma continuous_matrix_entry {m n : ℕ} (i : Fin m) (j : Fin n) :
    Continuous (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M i j) :=
  (matrixEntryCLM i j).continuous

private lemma isBoundedLinearMap_matrix_entry {m n : ℕ} (i : Fin m) (j : Fin n) :
    IsBoundedLinearMap ℝ (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M i j) :=
  { map_add := fun _ _ ↦ rfl, map_smul := fun _ _ ↦ rfl
    bound := ⟨1, one_pos, fun M ↦ by
      rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm M i j⟩ }

/-- The scaled Frobenius matrix-factorization coupling `(λ / 2) ∑ᵢ ∑ⱼ (Aᵢⱼ - (X Y)ᵢⱼ)^2`. -/
@[nolint defsWithUnderscore]
def sparseNmfCoupling {n r d : ℕ} (lam : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) (Y : Matrix (Fin r) (Fin d) ℝ) : ℝ :=
  (lam / 2) * ∑ i : Fin n, ∑ j : Fin d, (A i j - (X * Y) i j) ^ 2
theorem sparseNmfCoupling_def {n r d : ℕ} (lam : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) (Y : Matrix (Fin r) (Fin d) ℝ) :
    sparseNmfCoupling lam A X Y =
      (lam / 2) * ∑ i : Fin n, ∑ j : Fin d, (A i j - (X * Y) i j) ^ 2 := by rfl
@[simp, grind =] theorem sparseNmfCoupling_zero_lam {n r d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) (Y : Matrix (Fin r) (Fin d) ℝ) :
    sparseNmfCoupling 0 A X Y = 0 := by simp [sparseNmfCoupling_def]

/-- Frobenius-norm representation `sparseNmfCoupling λ A X Y = (λ / 2) ‖A - X * Y‖_F^2`. -/
theorem sparseNmfCoupling_eq_frobenius_norm_sq {n r d : ℕ} (lam : ℝ)
    (A : Matrix (Fin n) (Fin d) ℝ) (X : Matrix (Fin n) (Fin r) ℝ) (Y : Matrix (Fin r) (Fin d) ℝ) :
    sparseNmfCoupling lam A X Y = (lam / 2) * ‖A - X * Y‖ ^ 2 := by
  rw [sparseNmfCoupling_def, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [sq]

/-- For `0 ≤ λ`, the Frobenius matrix-factorization coupling is everywhere nonnegative. -/
theorem sparseNmfCoupling_nonneg {n r d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (A : Matrix (Fin n) (Fin d) ℝ) (X : Matrix (Fin n) (Fin r) ℝ) (Y : Matrix (Fin r) (Fin d) ℝ) :
    0 ≤ sparseNmfCoupling lam A X Y := by
  rw [sparseNmfCoupling_eq_frobenius_norm_sq]; positivity

/-- The Frobenius matrix-factorization coupling is `C^∞`-smooth jointly in `(X, Y)`. -/
theorem contDiff_sparseNmfCoupling {n r d : ℕ} (lam : ℝ) (A : Matrix (Fin n) (Fin d) ℝ) :
    ContDiff ℝ ∞ (fun p : Matrix (Fin n) (Fin r) ℝ × Matrix (Fin r) (Fin d) ℝ ↦
      sparseNmfCoupling lam A p.1 p.2) := by
  have entryX (i : Fin n) (k : Fin r) :
      ContDiff ℝ ∞ (fun p : Matrix (Fin n) (Fin r) ℝ × Matrix (Fin r) (Fin d) ℝ ↦ p.1 i k) :=
    ({ map_add := fun _ _ ↦ rfl, map_smul := fun _ _ ↦ rfl
       bound := ⟨1, one_pos, fun p ↦ by
         rw [one_mul]; exact (Matrix.norm_apply_le_frobenius_norm p.1 i k).trans
           (le_max_left ‖p.1‖ ‖p.2‖)⟩ } : IsBoundedLinearMap ℝ _).contDiff
  have entryY (k : Fin r) (j : Fin d) :
      ContDiff ℝ ∞ (fun p : Matrix (Fin n) (Fin r) ℝ × Matrix (Fin r) (Fin d) ℝ ↦ p.2 k j) :=
    ({ map_add := fun _ _ ↦ rfl, map_smul := fun _ _ ↦ rfl
       bound := ⟨1, one_pos, fun p ↦ by
         rw [one_mul]; exact (Matrix.norm_apply_le_frobenius_norm p.2 k j).trans
           (le_max_right ‖p.1‖ ‖p.2‖)⟩ } : IsBoundedLinearMap ℝ _).contDiff
  simp only [sparseNmfCoupling_def, Matrix.mul_apply]
  exact ContDiff.mul contDiff_const <| ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    (ContDiff.sub contDiff_const (ContDiff.sum fun k _ ↦ (entryX i k).mul (entryY k j))).pow 2

/-- Block Frobenius gradient `λ • ((X * Y - A) * Yᵀ)` of `sparseNmfCoupling` in `X`. -/
@[nolint defsWithUnderscore]
def sparseNmfGradX {n r d : ℕ} (lam : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) (Y : Matrix (Fin r) (Fin d) ℝ) : Matrix (Fin n) (Fin r) ℝ :=
  lam • ((X * Y - A) * Yᵀ)
theorem sparseNmfGradX_def {n r d : ℕ} (lam : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) (Y : Matrix (Fin r) (Fin d) ℝ) :
    sparseNmfGradX lam A X Y = lam • ((X * Y - A) * Yᵀ) := by rfl
@[simp, grind =] theorem sparseNmfGradX_apply {n r d : ℕ} (lam : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) (Y : Matrix (Fin r) (Fin d) ℝ) (i : Fin n) (k : Fin r) :
    sparseNmfGradX lam A X Y i k = lam * ∑ j : Fin d, (X * Y - A) i j * Y k j := by
  simp [sparseNmfGradX_def, Matrix.mul_apply]

/-- Block Frobenius gradient `λ • (Xᵀ * (X * Y - A))` of `sparseNmfCoupling` in `Y`. -/
@[nolint defsWithUnderscore]
def sparseNmfGradY {n r d : ℕ} (lam : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) (Y : Matrix (Fin r) (Fin d) ℝ) : Matrix (Fin r) (Fin d) ℝ :=
  lam • (Xᵀ * (X * Y - A))
theorem sparseNmfGradY_def {n r d : ℕ} (lam : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) (Y : Matrix (Fin r) (Fin d) ℝ) :
    sparseNmfGradY lam A X Y = lam • (Xᵀ * (X * Y - A)) := by rfl
@[simp, grind =] theorem sparseNmfGradY_apply {n r d : ℕ} (lam : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) (Y : Matrix (Fin r) (Fin d) ℝ) (k : Fin r) (j : Fin d) :
    sparseNmfGradY lam A X Y k j = lam * ∑ i : Fin n, X i k * (X * Y - A) i j := by
  simp [sparseNmfGradY_def, Matrix.mul_apply]

private lemma isLittleO_of_norm_le_sq {E : Type*} [SeminormedAddCommGroup E] {f : E → ℝ} (C : ℝ)
    (hf : ∀ h : E, |f h| ≤ C * ‖h‖ ^ 2) : f =o[𝓝 0] (fun h : E ↦ h) := by
  rw [Asymptotics.isLittleO_iff]; intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : E) (div_pos hε (by positivity : 0 < |C| + 1))]
    with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hle : |C| * ‖h‖ ≤ ε :=
    calc |C| * ‖h‖ ≤ (|C| + 1) * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)
      _ ≤ (|C| + 1) * (ε / (|C| + 1)) := mul_le_mul_of_nonneg_left hh.le (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  rw [Real.norm_eq_abs]
  exact (hf h).trans <| calc
    C * ‖h‖ ^ 2 ≤ |C| * (‖h‖ * ‖h‖) := by
      rw [← sq]; exact mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)
    _ = (|C| * ‖h‖) * ‖h‖ := by ring
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg h)

private lemma sum_sub_add_sq {n d : ℕ} (A U V : Matrix (Fin n) (Fin d) ℝ) :
    (∑ i : Fin n, ∑ j : Fin d, (A i j - (U i j + V i j)) ^ 2) =
      (∑ i : Fin n, ∑ j : Fin d, (A i j - U i j) ^ 2) +
        2 * (∑ i : Fin n, ∑ j : Fin d, (U i j - A i j) * V i j) +
        ∑ i : Fin n, ∑ j : Fin d, (V i j) ^ 2 := by
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact partial Fréchet derivative of `X ↦ sparseNmfCoupling λ A X Y` represented by
`Matrix.frobeniusInnerCLM (sparseNmfGradX λ A X Y)`. -/
theorem hasFDerivAt_sparseNmfCoupling_left {n r d : ℕ} (lam : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) (Y : Matrix (Fin r) (Fin d) ℝ) :
    HasFDerivAt (fun Z ↦ sparseNmfCoupling lam A Z Y)
      (Matrix.frobeniusInnerCLM (sparseNmfGradX lam A X Y)) X := by
  refine hasFDerivAt_iff_isLittleO_nhds_zero.2 <|
    isLittleO_of_norm_le_sq (|lam| / 2 * ‖Y‖ ^ 2) fun H ↦ ?_
  have hexp : sparseNmfCoupling lam A (X + H) Y - sparseNmfCoupling lam A X Y -
      Matrix.frobeniusInnerCLM (sparseNmfGradX lam A X Y) H = (lam / 2) * ‖H * Y‖ ^ 2 := by
    rw [sparseNmfCoupling_def, sparseNmfCoupling_def, Matrix.frobeniusInnerCLM_apply,
      Matrix.frobenius_real_inner_eq_sum_mul, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul]
    have hlin : ∑ i : Fin n, ∑ k : Fin r, sparseNmfGradX lam A X Y i k * H i k =
        lam * ∑ i : Fin n, ∑ j : Fin d, ((X * Y) i j - A i j) * (H * Y) i j := by
      simp_rw [sparseNmfGradX_apply, Matrix.sub_apply, mul_assoc, ← Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc ∑ k : Fin r, (∑ j : Fin d, ((X * Y) i j - A i j) * Y k j) * H i k
          = ∑ k : Fin r, ∑ j : Fin d, ((X * Y) i j - A i j) * (H i k * Y k j) :=
            Finset.sum_congr rfl fun _ _ ↦ by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ j : Fin d, ((X * Y) i j - A i j) * (H * Y) i j := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum, ← Matrix.mul_apply]
    rw [hlin]; simp_rw [Matrix.add_mul, Matrix.add_apply, ← sq]
    rw [sum_sub_add_sq A (X * Y) (H * Y)]
    ring
  refine (congrArg abs hexp).le.trans ?_
  rw [abs_mul, abs_div, abs_two, abs_of_nonneg (sq_nonneg ‖H * Y‖)]
  have hmul : ‖H * Y‖ ^ 2 ≤ ‖H‖ ^ 2 * ‖Y‖ ^ 2 := by
    nlinarith [Matrix.frobenius_norm_mul H Y, norm_nonneg (H * Y), norm_nonneg H, norm_nonneg Y]
  nlinarith [abs_nonneg lam]

/-- Exact Hilbert gradient `sparseNmfGradX λ A X Y` of `Z ↦ sparseNmfCoupling λ A Z Y`. -/
theorem hasGradientAt_sparseNmfCoupling_left {n r d : ℕ} (lam : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) (Y : Matrix (Fin r) (Fin d) ℝ) :
    HasGradientAt (fun Z ↦ sparseNmfCoupling lam A Z Y) (sparseNmfGradX lam A X Y) X :=
  Matrix.hasGradientAt_iff_hasFDerivAt_frobeniusInnerCLM.2
    (hasFDerivAt_sparseNmfCoupling_left lam A X Y)

/-- Exact partial Fréchet derivative of `Y ↦ sparseNmfCoupling λ A X Y` represented by
`Matrix.frobeniusInnerCLM (sparseNmfGradY λ A X Y)`. -/
theorem hasFDerivAt_sparseNmfCoupling_right {n r d : ℕ} (lam : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) (Y : Matrix (Fin r) (Fin d) ℝ) :
    HasFDerivAt (fun W ↦ sparseNmfCoupling lam A X W)
      (Matrix.frobeniusInnerCLM (sparseNmfGradY lam A X Y)) Y := by
  refine hasFDerivAt_iff_isLittleO_nhds_zero.2 <|
    isLittleO_of_norm_le_sq (|lam| / 2 * ‖X‖ ^ 2) fun K ↦ ?_
  have hexp : sparseNmfCoupling lam A X (Y + K) - sparseNmfCoupling lam A X Y -
      Matrix.frobeniusInnerCLM (sparseNmfGradY lam A X Y) K = (lam / 2) * ‖X * K‖ ^ 2 := by
    rw [sparseNmfCoupling_def, sparseNmfCoupling_def, Matrix.frobeniusInnerCLM_apply,
      Matrix.frobenius_real_inner_eq_sum_mul, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul]
    have hlin : ∑ k : Fin r, ∑ j : Fin d, sparseNmfGradY lam A X Y k j * K k j =
        lam * ∑ i : Fin n, ∑ j : Fin d, ((X * Y) i j - A i j) * (X * K) i j := by
      simp_rw [sparseNmfGradY_apply, Matrix.sub_apply, mul_assoc, ← Finset.mul_sum]; congr 1
      calc ∑ k : Fin r, ∑ j : Fin d, (∑ i : Fin n, X i k * ((X * Y) i j - A i j)) * K k j
          = ∑ k : Fin r, ∑ j : Fin d, ∑ i : Fin n, ((X * Y) i j - A i j) * (X i k * K k j) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ i : Fin n, ∑ j : Fin d, ((X * Y) i j - A i j) * (X * K) i j := by
            rw [Finset.sum_comm]
            refine ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans
              Finset.sum_comm).trans ?_
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
              rw [← Finset.mul_sum, ← Matrix.mul_apply]
    rw [hlin]; simp_rw [Matrix.mul_add, Matrix.add_apply, ← sq]
    rw [sum_sub_add_sq A (X * Y) (X * K)]
    ring
  refine (congrArg abs hexp).le.trans ?_
  rw [abs_mul, abs_div, abs_two, abs_of_nonneg (sq_nonneg ‖X * K‖)]
  have hmul : ‖X * K‖ ^ 2 ≤ ‖X‖ ^ 2 * ‖K‖ ^ 2 := by
    nlinarith [Matrix.frobenius_norm_mul X K, norm_nonneg (X * K), norm_nonneg X, norm_nonneg K]
  nlinarith [abs_nonneg lam]

/-- Exact Hilbert gradient `sparseNmfGradY λ A X Y` of `W ↦ sparseNmfCoupling λ A X W`. -/
theorem hasGradientAt_sparseNmfCoupling_right {n r d : ℕ} (lam : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) (Y : Matrix (Fin r) (Fin d) ℝ) :
    HasGradientAt (fun W ↦ sparseNmfCoupling lam A X W) (sparseNmfGradY lam A X Y) Y :=
  Matrix.hasGradientAt_iff_hasFDerivAt_frobeniusInnerCLM.2
    (hasFDerivAt_sparseNmfCoupling_right lam A X Y)

private lemma frob_triple_le {a b c e : ℕ} (U : Matrix (Fin a) (Fin b) ℝ)
    (V : Matrix (Fin b) (Fin c) ℝ) (W : Matrix (Fin c) (Fin e) ℝ) :
    ‖U * V * W‖ ≤ ‖U‖ * ‖V‖ * ‖W‖ :=
  (Matrix.frobenius_norm_mul (U * V) W).trans
    (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul U V) (norm_nonneg W))

private lemma frob_triple_bound {a b c e : ℕ} {U : Matrix (Fin a) (Fin b) ℝ}
    {V : Matrix (Fin b) (Fin c) ℝ} {W : Matrix (Fin c) (Fin e) ℝ} {B₁ B₂ B₃ : ℝ}
    (h₁ : ‖U‖ ≤ B₁) (h₂ : ‖V‖ ≤ B₂) (h₃ : ‖W‖ ≤ B₃) : ‖U * V * W‖ ≤ B₁ * B₂ * B₃ :=
  (frob_triple_le U V W).trans <| mul_le_mul
    (mul_le_mul h₁ h₂ (norm_nonneg V) ((norm_nonneg U).trans h₁)) h₃ (norm_nonneg W)
    (mul_nonneg ((norm_nonneg U).trans h₁) ((norm_nonneg V).trans h₂))

/-- Partial-gradient Lipschitz bound in `X` with modulus `|λ| ∑ₖ ∑ⱼ Yₖⱼ^2 = |λ| ‖Y‖_F^2`. -/
theorem norm_sparseNmfGradX_sub_le {n r d : ℕ} (lam : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (X₁ X₂ : Matrix (Fin n) (Fin r) ℝ) (Y : Matrix (Fin r) (Fin d) ℝ) :
    ‖sparseNmfGradX lam A X₁ Y - sparseNmfGradX lam A X₂ Y‖ ≤
      (|lam| * ∑ k : Fin r, ∑ j : Fin d, (Y k j) ^ 2) * ‖X₁ - X₂‖ := by
  have hsub : sparseNmfGradX lam A X₁ Y - sparseNmfGradX lam A X₂ Y =
      lam • (((X₁ - X₂) * Y) * Yᵀ) := by
    rw [sparseNmfGradX_def, sparseNmfGradX_def, ← smul_sub]
    congr 1; simp only [Matrix.sub_mul, Matrix.mul_assoc]; abel
  have hnorm_sq : ‖Y‖ ^ 2 = ∑ k : Fin r, ∑ j : Fin d, (Y k j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsub, norm_smul, Real.norm_eq_abs, ← hnorm_sq]
  have hle := frob_triple_bound le_rfl le_rfl (Matrix.frobenius_norm_transpose Y).le
    (U := X₁ - X₂) (V := Y) (W := Yᵀ)
  nlinarith [abs_nonneg lam]

/-- Partial-gradient Lipschitz bound in `Y` with modulus `|λ| ∑ᵢ ∑ₖ Xᵢₖ^2 = |λ| ‖X‖_F^2`. -/
theorem norm_sparseNmfGradY_sub_le {n r d : ℕ} (lam : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) (Y₁ Y₂ : Matrix (Fin r) (Fin d) ℝ) :
    ‖sparseNmfGradY lam A X Y₁ - sparseNmfGradY lam A X Y₂‖ ≤
      (|lam| * ∑ i : Fin n, ∑ k : Fin r, (X i k) ^ 2) * ‖Y₁ - Y₂‖ := by
  have hsub : sparseNmfGradY lam A X Y₁ - sparseNmfGradY lam A X Y₂ =
      lam • (Xᵀ * X * (Y₁ - Y₂)) := by
    rw [sparseNmfGradY_def, sparseNmfGradY_def, ← smul_sub]
    congr 1; simp only [Matrix.mul_sub, Matrix.mul_assoc]; abel
  have hnorm_sq : ‖X‖ ^ 2 = ∑ i : Fin n, ∑ k : Fin r, (X i k) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsub, norm_smul, Real.norm_eq_abs, ← hnorm_sq]
  have hle := frob_triple_bound (Matrix.frobenius_norm_transpose X).le le_rfl le_rfl
    (U := Xᵀ) (V := X) (W := Y₁ - Y₂)
  nlinarith [abs_nonneg lam]

/-- Joint gradient of `sparseNmfCoupling` is Lipschitz continuous on every closed Frobenius ball
`Metric.closedBall 0 R` (`0 ≤ R`). -/
theorem lipschitzOnWith_sparseNmfJointGrad {n r d : ℕ} (lam : ℝ)
    (A : Matrix (Fin n) (Fin d) ℝ) {R : ℝ} (hR : 0 ≤ R) :
    LipschitzOnWith (Real.toNNReal (|lam| * (3 * R ^ 2 + ‖A‖)))
      (fun p : Matrix (Fin n) (Fin r) ℝ × Matrix (Fin r) (Fin d) ℝ ↦
        (sparseNmfGradX lam A p.1 p.2, sparseNmfGradY lam A p.1 p.2))
      (Metric.closedBall 0 R) := by
  refine LipschitzOnWith.of_dist_le_mul fun p₁ hp₁ p₂ hp₂ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hp₁ hp₂
  have hX₁ : ‖p₁.1‖ ≤ R := (le_max_left _ _).trans hp₁
  have hY₁ : ‖p₁.2‖ ≤ R := (le_max_right _ _).trans hp₁
  have hX₂ : ‖p₂.1‖ ≤ R := (le_max_left _ _).trans hp₂
  have hY₂ : ‖p₂.2‖ ≤ R := (le_max_right _ _).trans hp₂
  rw [Real.coe_toNNReal _ (by positivity), Prod.dist_eq, Prod.dist_eq]; simp only [dist_eq_norm]
  set dM := max ‖p₁.1 - p₂.1‖ ‖p₁.2 - p₂.2‖
  have hdX : ‖p₁.1 - p₂.1‖ ≤ dM := le_max_left _ _
  have hdY : ‖p₁.2 - p₂.2‖ ≤ dM := le_max_right _ _
  have hres₂ : ‖p₂.1 * p₂.2 - A‖ ≤ R ^ 2 + ‖A‖ := by
    have hmul : ‖p₂.1 * p₂.2‖ ≤ R ^ 2 := by
      nlinarith [Matrix.frobenius_norm_mul p₂.1 p₂.2, norm_nonneg p₂.1, norm_nonneg p₂.2]
    linarith [norm_sub_le (p₂.1 * p₂.2) A]
  refine max_le ?_ ?_
  · have hdecompX : sparseNmfGradX lam A p₁.1 p₁.2 - sparseNmfGradX lam A p₂.1 p₂.2 =
        lam • ((p₁.1 - p₂.1) * p₁.2 * p₁.2ᵀ + p₂.1 * (p₁.2 - p₂.2) * p₁.2ᵀ +
          (p₂.1 * p₂.2 - A) * (p₁.2 - p₂.2)ᵀ) := by
      rw [sparseNmfGradX_def, sparseNmfGradX_def, ← smul_sub]; congr 1
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub, Matrix.mul_assoc]; abel
    rw [hdecompX, norm_smul, Real.norm_eq_abs]
    have ht1 := frob_triple_bound hdX hY₁ ((Matrix.frobenius_norm_transpose p₁.2).trans_le hY₁)
    have ht2 := frob_triple_bound hX₂ hdY ((Matrix.frobenius_norm_transpose p₁.2).trans_le hY₁)
    have ht3 : ‖(p₂.1 * p₂.2 - A) * (p₁.2 - p₂.2)ᵀ‖ ≤ (R ^ 2 + ‖A‖) * dM := by
      have h := Matrix.frobenius_norm_mul (p₂.1 * p₂.2 - A) (p₁.2 - p₂.2)ᵀ
      rw [Matrix.frobenius_norm_transpose] at h
      nlinarith [norm_nonneg (p₂.1 * p₂.2 - A), norm_nonneg (p₁.2 - p₂.2)]
    have hsum : ‖(p₁.1 - p₂.1) * p₁.2 * p₁.2ᵀ + p₂.1 * (p₁.2 - p₂.2) * p₁.2ᵀ +
        (p₂.1 * p₂.2 - A) * (p₁.2 - p₂.2)ᵀ‖ ≤ (3 * R ^ 2 + ‖A‖) * dM := by
      linarith [norm_add_le ((p₁.1 - p₂.1) * p₁.2 * p₁.2ᵀ + p₂.1 * (p₁.2 - p₂.2) * p₁.2ᵀ)
        ((p₂.1 * p₂.2 - A) * (p₁.2 - p₂.2)ᵀ),
        norm_add_le ((p₁.1 - p₂.1) * p₁.2 * p₁.2ᵀ) (p₂.1 * (p₁.2 - p₂.2) * p₁.2ᵀ)]
    nlinarith [abs_nonneg lam]
  · have hdecompY : sparseNmfGradY lam A p₁.1 p₁.2 - sparseNmfGradY lam A p₂.1 p₂.2 =
        lam • (p₁.1ᵀ * p₁.1 * (p₁.2 - p₂.2) + p₁.1ᵀ * (p₁.1 - p₂.1) * p₂.2 +
          (p₁.1 - p₂.1)ᵀ * (p₂.1 * p₂.2 - A)) := by
      rw [sparseNmfGradY_def, sparseNmfGradY_def, ← smul_sub]; congr 1
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub, Matrix.mul_assoc]; abel
    rw [hdecompY, norm_smul, Real.norm_eq_abs]
    have ht1 := frob_triple_bound ((Matrix.frobenius_norm_transpose p₁.1).trans_le hX₁) hX₁ hdY
    have ht2 := frob_triple_bound ((Matrix.frobenius_norm_transpose p₁.1).trans_le hX₁) hdX hY₂
    have ht3 : ‖(p₁.1 - p₂.1)ᵀ * (p₂.1 * p₂.2 - A)‖ ≤ (R ^ 2 + ‖A‖) * dM := by
      have h := Matrix.frobenius_norm_mul (p₁.1 - p₂.1)ᵀ (p₂.1 * p₂.2 - A)
      rw [Matrix.frobenius_norm_transpose] at h
      nlinarith [norm_nonneg (p₁.1 - p₂.1), norm_nonneg (p₂.1 * p₂.2 - A)]
    have hsum : ‖p₁.1ᵀ * p₁.1 * (p₁.2 - p₂.2) + p₁.1ᵀ * (p₁.1 - p₂.1) * p₂.2 +
        (p₁.1 - p₂.1)ᵀ * (p₂.1 * p₂.2 - A)‖ ≤ (3 * R ^ 2 + ‖A‖) * dM := by
      linarith [norm_add_le (p₁.1ᵀ * p₁.1 * (p₁.2 - p₂.2) + p₁.1ᵀ * (p₁.1 - p₂.1) * p₂.2)
        ((p₁.1 - p₂.1)ᵀ * (p₂.1 * p₂.2 - A)),
        norm_add_le (p₁.1ᵀ * p₁.1 * (p₁.2 - p₂.2)) (p₁.1ᵀ * (p₁.1 - p₂.1) * p₂.2)]
    nlinarith [abs_nonneg lam]

/-- Joint gradient of `sparseNmfCoupling` is Lipschitz continuous on every bounded subset of
`Matrix (Fin n) (Fin r) ℝ × Matrix (Fin r) (Fin d) ℝ`. -/
theorem exists_lipschitzOnWith_sparseNmfJointGrad_of_isBounded {n r d : ℕ} (lam : ℝ)
    (A : Matrix (Fin n) (Fin d) ℝ)
    {S : Set (Matrix (Fin n) (Fin r) ℝ × Matrix (Fin r) (Fin d) ℝ)} (hS : Bornology.IsBounded S) :
    ∃ K : ℝ≥0, LipschitzOnWith K
      (fun p : Matrix (Fin n) (Fin r) ℝ × Matrix (Fin r) (Fin d) ℝ ↦
        (sparseNmfGradX lam A p.1 p.2, sparseNmfGradY lam A p.1 p.2)) S := by
  obtain ⟨R, hsub⟩ := hS.subset_closedBall 0
  exact ⟨_, (lipschitzOnWith_sparseNmfJointGrad lam A (le_max_right R 0)).mono
    (hsub.trans (Metric.closedBall_subset_closedBall (le_max_left R 0)))⟩

/-! ### Column-wise `ℓ₀` sparsity, nonnegativity indicators, and two-block model conversion
(Eq. `(4.1)`, lines 771–780) -/

/-- Column-wise `ℓ₀` count `‖Xⱼ‖₀` defined via canonical `EuclideanSpace.l0Norm`. -/
@[nolint defsWithUnderscore]
def colZeroNorm {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) (j : Fin r) : ℕ :=
  EuclideanSpace.l0Norm (WithLp.toLp 2 fun i : Fin n ↦ X i j)
theorem colZeroNorm_def {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) (j : Fin r) :
    colZeroNorm X j = EuclideanSpace.l0Norm (WithLp.toLp 2 fun i : Fin n ↦ X i j) := by rfl
theorem colZeroNorm_eq_card_filter {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) (j : Fin r)
    [DecidablePred fun i : Fin n ↦ X i j ≠ 0] :
    colZeroNorm X j = (Finset.univ.filter fun i : Fin n ↦ X i j ≠ 0).card := by
  rw [colZeroNorm_def]; exact EuclideanSpace.l0Norm_def (WithLp.toLp 2 fun i : Fin n ↦ X i j)
@[simp, grind =] theorem colZeroNorm_zero {n r : ℕ} (j : Fin r) :
    colZeroNorm (0 : Matrix (Fin n) (Fin r) ℝ) j = 0 := by
  have hz : (WithLp.toLp 2 fun i : Fin n ↦ (0 : Matrix (Fin n) (Fin r) ℝ) i j) = 0 := rfl
  rw [colZeroNorm_def, hz, EuclideanSpace.l0Norm_zero]
@[simp, grind =] theorem colZeroNorm_neg {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) (j : Fin r) :
    colZeroNorm (-X) j = colZeroNorm X j := by
  have hneg : (WithLp.toLp 2 fun i : Fin n ↦ (-X) i j) =
      -(WithLp.toLp 2 fun i : Fin n ↦ X i j) := rfl
  rw [colZeroNorm_def, hneg, EuclideanSpace.l0Norm_neg, colZeroNorm_def]

/-- Column `j` has zero `colZeroNorm` if and only if every entry in column `j` vanishes. -/
theorem colZeroNorm_eq_zero_iff {n r : ℕ} {X : Matrix (Fin n) (Fin r) ℝ} {j : Fin r} :
    colZeroNorm X j = 0 ↔ ∀ i : Fin n, X i j = 0 := by
  rw [colZeroNorm_def, EuclideanSpace.l0Norm_eq_zero_iff]
  exact ⟨fun h i ↦ congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) h,
    fun h ↦ WithLp.ofLp_injective 2 (funext h)⟩

/-- Every column `ℓ₀` count of an `n × r` matrix is bounded above by the row count `n`. -/
theorem colZeroNorm_le_nrows {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) (j : Fin r) :
    colZeroNorm X j ≤ n := by
  simpa [colZeroNorm_def] using
    (EuclideanSpace.l0Norm_le_card (WithLp.toLp 2 fun i : Fin n ↦ X i j))

/-- Nonzero scalar multiplication preserves every column `ℓ₀` count. -/
theorem colZeroNorm_smul_of_ne_zero {n r : ℕ} {c : ℝ} (hc : c ≠ 0)
    (X : Matrix (Fin n) (Fin r) ℝ) (j : Fin r) :
    colZeroNorm (c • X) j = colZeroNorm X j := by
  have hsmul : (WithLp.toLp 2 fun i : Fin n ↦ (c • X) i j) =
      c • (WithLp.toLp 2 fun i : Fin n ↦ X i j) := rfl
  rw [colZeroNorm_def, hsmul, EuclideanSpace.l0Norm_smul_of_ne_zero hc, colZeroNorm_def]

/-- Subadditivity `colZeroNorm (X + Z) j ≤ colZeroNorm X j + colZeroNorm Z j`. -/
theorem colZeroNorm_add_le {n r : ℕ} (X Z : Matrix (Fin n) (Fin r) ℝ) (j : Fin r) :
    colZeroNorm (X + Z) j ≤ colZeroNorm X j + colZeroNorm Z j := by
  classical
  rw [colZeroNorm_eq_card_filter, colZeroNorm_eq_card_filter, colZeroNorm_eq_card_filter]
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro i hi; rw [Finset.mem_filter] at hi
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  by_contra h; push Not at h
  exact hi.2 (by simp [Matrix.add_apply, h.1 (Finset.mem_univ i), h.2 (Finset.mem_univ i)])

private lemma eventually_colZeroNorm_le {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) (j : Fin r) :
    ∀ᶠ Z : Matrix (Fin n) (Fin r) ℝ in 𝓝 X, colZeroNorm X j ≤ colZeroNorm Z j := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ X i j ≠ 0
  have hev : ∀ᶠ Z : Matrix (Fin n) (Fin r) ℝ in 𝓝 X, ∀ i ∈ S, Z i j ≠ 0 :=
    (Finset.eventually_all S).2 fun i hi ↦
      (isOpen_ne.preimage (continuous_matrix_entry i j)).mem_nhds (Finset.mem_filter.1 hi).2
  filter_upwards [hev] with Z hZ
  rw [colZeroNorm_eq_card_filter, colZeroNorm_eq_card_filter]
  exact Finset.card_le_card fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_univ i, hZ i hi⟩

private lemma lowerSemicontinuous_of_eventually_le {α β : Type*} [TopologicalSpace α]
    [Preorder β] {f : α → β} (hf : ∀ x, ∀ᶠ z in 𝓝 x, f x ≤ f z) : LowerSemicontinuous f :=
  fun x _ hy ↦ (hf x).mono fun _ hxz ↦ hy.trans_le hxz

/-- The real-valued column `ℓ₀` count `X ↦ (colZeroNorm X j : ℝ)` is lower semicontinuous. -/
theorem lowerSemicontinuous_colZeroNorm_real {n r : ℕ} (j : Fin r) :
    LowerSemicontinuous (fun X : Matrix (Fin n) (Fin r) ℝ ↦ (colZeroNorm X j : ℝ)) :=
  lowerSemicontinuous_of_eventually_le fun X ↦
    (eventually_colZeroNorm_le X j).mono fun _ hle ↦ Nat.cast_le.2 hle

/-- The total column-wise `ℓ₀` penalty `X ↦ ∑ j, (colZeroNorm X j : ℝ)` is lower
semicontinuous. -/
theorem lowerSemicontinuous_sum_colZeroNorm_real {n r : ℕ} :
    LowerSemicontinuous (fun X : Matrix (Fin n) (Fin r) ℝ ↦ ∑ j : Fin r, (colZeroNorm X j : ℝ)) :=
  lowerSemicontinuous_of_eventually_le fun X ↦
    ((Finset.eventually_all Finset.univ).2 fun j _ ↦ eventually_colZeroNorm_le X j).mono
      fun _ hle ↦ Finset.sum_le_sum fun j hj ↦ Nat.cast_le.2 (hle j hj)

/-- Extended-real indicator `ι_{M ≥ 0}(M)` of the entrywise nonnegative matrix orthant. -/
@[nolint defsWithUnderscore]
def nonnegMatrixReg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : EReal :=
  VariationalAnalysis.charIndicator {Z : Matrix (Fin m) (Fin n) ℝ | ∀ i j, 0 ≤ Z i j} M
theorem nonnegMatrixReg_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    nonnegMatrixReg M =
      VariationalAnalysis.charIndicator {Z : Matrix (Fin m) (Fin n) ℝ | ∀ i j, 0 ≤ Z i j} M := by
  rfl
theorem nonnegMatrixReg_of_nonneg {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) : nonnegMatrixReg M = 0 := VariationalAnalysis.charIndicator_of_mem hM
theorem nonnegMatrixReg_eq_zero_iff {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} :
    nonnegMatrixReg M = 0 ↔ ∀ i j, 0 ≤ M i j := VariationalAnalysis.charIndicator_eq_zero_iff
@[simp, grind =] theorem nonnegMatrixReg_zero {m n : ℕ} :
    nonnegMatrixReg (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := nonnegMatrixReg_of_nonneg fun _ _ ↦ le_rfl
theorem nonnegMatrixReg_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ nonnegMatrixReg M := VariationalAnalysis.charIndicator_nonneg _ M
theorem nonnegMatrixReg_ne_bot {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    nonnegMatrixReg M ≠ ⊥ := VariationalAnalysis.charIndicator_ne_bot _ M

/-- The entrywise nonnegative matrix orthant `{Z | ∀ i j, 0 ≤ Z i j}` is closed. -/
theorem isClosed_nonnegMatrixSet (m n : ℕ) :
    IsClosed {Z : Matrix (Fin m) (Fin n) ℝ | ∀ i j, 0 ≤ Z i j} := by
  have heq : {Z : Matrix (Fin m) (Fin n) ℝ | ∀ i j, 0 ≤ Z i j} =
      ⋂ i : Fin m, ⋂ j : Fin n, {Z : Matrix (Fin m) (Fin n) ℝ | 0 ≤ Z i j} := by ext Z; simp
  rw [heq]; exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_le continuous_const (continuous_matrix_entry i j)

theorem isProperPotential_nonnegMatrixReg (m n : ℕ) :
    VariationalAnalysis.IsProperPotential (nonnegMatrixReg : Matrix (Fin m) (Fin n) ℝ → EReal) :=
  VariationalAnalysis.isProperPotential_iff.2 ⟨nonnegMatrixReg_ne_bot, 0, by simp⟩
theorem lowerSemicontinuous_nonnegMatrixReg (m n : ℕ) :
    LowerSemicontinuous (nonnegMatrixReg : Matrix (Fin m) (Fin n) ℝ → EReal) :=
  VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 (isClosed_nonnegMatrixSet m n)
/-- `nonnegMatrixReg` is proper and lower semicontinuous. -/
theorem isProperPotential_and_lowerSemicontinuous_nonnegMatrixReg (m n : ℕ) :
    VariationalAnalysis.IsProperPotential (nonnegMatrixReg : Matrix (Fin m) (Fin n) ℝ → EReal) ∧
      LowerSemicontinuous (nonnegMatrixReg : Matrix (Fin m) (Fin n) ℝ → EReal) :=
  ⟨isProperPotential_nonnegMatrixReg m n, lowerSemicontinuous_nonnegMatrixReg m n⟩

/-- Indicator regularizer `ι_{X ≥ 0, ∀ j, ‖Xⱼ‖₀ ≤ s}(X)` for the column-sparsity-constrained
dictionary block. -/
@[nolint defsWithUnderscore]
def sparseNmfConstrainedRegX {n r : ℕ} (s : ℕ) (X : Matrix (Fin n) (Fin r) ℝ) : EReal :=
  VariationalAnalysis.charIndicator
    {Z : Matrix (Fin n) (Fin r) ℝ | (∀ i j, 0 ≤ Z i j) ∧ ∀ j : Fin r, colZeroNorm Z j ≤ s} X
theorem sparseNmfConstrainedRegX_def {n r : ℕ} (s : ℕ) (X : Matrix (Fin n) (Fin r) ℝ) :
    sparseNmfConstrainedRegX s X = VariationalAnalysis.charIndicator
      {Z : Matrix (Fin n) (Fin r) ℝ | (∀ i j, 0 ≤ Z i j) ∧ ∀ j : Fin r, colZeroNorm Z j ≤ s} X := by
  rfl
theorem sparseNmfConstrainedRegX_eq_zero_iff {n r : ℕ} {s : ℕ} {X : Matrix (Fin n) (Fin r) ℝ} :
    sparseNmfConstrainedRegX s X = 0 ↔
      (∀ i j, 0 ≤ X i j) ∧ ∀ j : Fin r, colZeroNorm X j ≤ s :=
  VariationalAnalysis.charIndicator_eq_zero_iff
@[simp, grind =] theorem sparseNmfConstrainedRegX_zero {n r : ℕ} (s : ℕ) :
    sparseNmfConstrainedRegX s (0 : Matrix (Fin n) (Fin r) ℝ) = 0 :=
  sparseNmfConstrainedRegX_eq_zero_iff.2 ⟨fun _ _ ↦ le_rfl, fun _ ↦ by simp⟩
theorem sparseNmfConstrainedRegX_nonneg {n r : ℕ} (s : ℕ) (X : Matrix (Fin n) (Fin r) ℝ) :
    0 ≤ sparseNmfConstrainedRegX s X := VariationalAnalysis.charIndicator_nonneg _ X
theorem sparseNmfConstrainedRegX_ne_bot {n r : ℕ} (s : ℕ) (X : Matrix (Fin n) (Fin r) ℝ) :
    sparseNmfConstrainedRegX s X ≠ ⊥ := VariationalAnalysis.charIndicator_ne_bot _ X

/-- The column-wise `ℓ₀`-constrained nonnegative set
`{Z | (∀ i j, 0 ≤ Z i j) ∧ ∀ j, colZeroNorm Z j ≤ s}` is closed. -/
theorem isClosed_sparseNmfConstrainedSet (n r s : ℕ) :
    IsClosed {Z : Matrix (Fin n) (Fin r) ℝ |
      (∀ i j, 0 ≤ Z i j) ∧ ∀ j : Fin r, colZeroNorm Z j ≤ s} := by
  have heq : {Z : Matrix (Fin n) (Fin r) ℝ |
      (∀ i j, 0 ≤ Z i j) ∧ ∀ j : Fin r, colZeroNorm Z j ≤ s} =
      {Z : Matrix (Fin n) (Fin r) ℝ | ∀ i j, 0 ≤ Z i j} ∩
        ⋂ j : Fin r, {Z : Matrix (Fin n) (Fin r) ℝ | (colZeroNorm Z j : ℝ) ≤ (s : ℝ)} := by
    ext Z; simp [Nat.cast_le]
  rw [heq]; exact (isClosed_nonnegMatrixSet n r).inter
    (isClosed_iInter fun j ↦ (lowerSemicontinuous_colZeroNorm_real j).isClosed_preimage (s : ℝ))

theorem isProperPotential_sparseNmfConstrainedRegX (n r s : ℕ) :
    VariationalAnalysis.IsProperPotential
      (sparseNmfConstrainedRegX s : Matrix (Fin n) (Fin r) ℝ → EReal) :=
  VariationalAnalysis.isProperPotential_iff.2 ⟨sparseNmfConstrainedRegX_ne_bot s, 0, by simp⟩
theorem lowerSemicontinuous_sparseNmfConstrainedRegX (n r s : ℕ) :
    LowerSemicontinuous (sparseNmfConstrainedRegX s : Matrix (Fin n) (Fin r) ℝ → EReal) :=
  VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2
    (isClosed_sparseNmfConstrainedSet n r s)
/-- `sparseNmfConstrainedRegX s` is proper and lower semicontinuous. -/
theorem isProperPotential_and_lowerSemicontinuous_sparseNmfConstrainedRegX (n r s : ℕ) :
    VariationalAnalysis.IsProperPotential
      (sparseNmfConstrainedRegX s : Matrix (Fin n) (Fin r) ℝ → EReal) ∧
      LowerSemicontinuous (sparseNmfConstrainedRegX s : Matrix (Fin n) (Fin r) ℝ → EReal) :=
  ⟨isProperPotential_sparseNmfConstrainedRegX n r s,
    lowerSemicontinuous_sparseNmfConstrainedRegX n r s⟩

/-- Equivalence between constrained minimization of `‖A - X * Y‖_F^2` over
`{X ≥ 0, ∀ j, ‖Xⱼ‖₀ ≤ s, Y ≥ 0}` and unconstrained `EReal` minimization with
`sparseNmfConstrainedRegX s` and `nonnegMatrixReg`. -/
theorem isMinOn_sparseNmfConstrained_iff_ereal {n r d s : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    {X : Matrix (Fin n) (Fin r) ℝ} {Y : Matrix (Fin r) (Fin d) ℝ}
    (hX_nn : ∀ i k, 0 ≤ X i k) (hX_sp : ∀ k : Fin r, colZeroNorm X k ≤ s)
    (hY_nn : ∀ k j, 0 ≤ Y k j) :
    IsMinOn (fun p : Matrix (Fin n) (Fin r) ℝ × Matrix (Fin r) (Fin d) ℝ ↦ ‖A - p.1 * p.2‖ ^ 2)
      {p | (∀ i k, 0 ≤ p.1 i k) ∧ (∀ k : Fin r, colZeroNorm p.1 k ≤ s) ∧ ∀ k j, 0 ≤ p.2 k j}
      (X, Y) ↔
    IsMinOn (fun p : Matrix (Fin n) (Fin r) ℝ × Matrix (Fin r) (Fin d) ℝ ↦
      sparseNmfConstrainedRegX s p.1 + ((‖A - p.1 * p.2‖ ^ 2 : ℝ) : EReal) + nonnegMatrixReg p.2)
      Set.univ (X, Y) := by
  rw [isMinOn_iff, isMinOn_iff]
  have hX0 := sparseNmfConstrainedRegX_eq_zero_iff.2 ⟨hX_nn, hX_sp⟩
  have hY0 := nonnegMatrixReg_of_nonneg hY_nn
  refine ⟨fun hmin ⟨X', Y'⟩ _ ↦ ?_, fun hmin ⟨X', Y'⟩ hfeas ↦ ?_⟩
  · simp only [hX0, hY0, zero_add, add_zero]
    by_cases hfeas :
        (∀ i k, 0 ≤ X' i k) ∧ (∀ k : Fin r, colZeroNorm X' k ≤ s) ∧ ∀ k j, 0 ≤ Y' k j
    · rw [sparseNmfConstrainedRegX_eq_zero_iff.2 ⟨hfeas.1, hfeas.2.1⟩,
        nonnegMatrixReg_of_nonneg hfeas.2.2, zero_add, add_zero, EReal.coe_le_coe_iff]
      exact hmin (X', Y') hfeas
    · by_cases hX' : (∀ i k, 0 ≤ X' i k) ∧ ∀ k : Fin r, colZeroNorm X' k ≤ s
      · have hY' : ¬ ∀ k j, 0 ≤ Y' k j := fun hy ↦ hfeas ⟨hX'.1, hX'.2, hy⟩
        rw [sparseNmfConstrainedRegX_eq_zero_iff.2 hX', zero_add, nonnegMatrixReg_def,
          VariationalAnalysis.charIndicator_of_notMem hY', EReal.coe_add_top]; exact le_top
      · rw [sparseNmfConstrainedRegX_def, VariationalAnalysis.charIndicator_of_notMem hX',
          EReal.top_add_coe, EReal.top_add_of_ne_bot (nonnegMatrixReg_ne_bot Y')]; exact le_top
  · simpa only [hX0, hY0, sparseNmfConstrainedRegX_eq_zero_iff.2 ⟨hfeas.1, hfeas.2.1⟩,
      nonnegMatrixReg_of_nonneg hfeas.2.2, zero_add, add_zero, EReal.coe_le_coe_iff] using
      hmin (X', Y') (mem_univ (X', Y'))

private lemma lowerSemicontinuous_ereal_add {α : Type*} [TopologicalSpace α] {f g : α → EReal}
    (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g)
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ x, g x ≠ ⊥) :
    LowerSemicontinuous (fun x ↦ f x + g x) := by
  intro x y hy; dsimp only at hy
  have hlt : ∀ z : EReal, z ≠ ⊥ → ∃ c : ℝ, (c : EReal) < z := fun z hz ↦ by
    cases z with
    | bot => exact absurd rfl hz
    | top => exact ⟨0, EReal.coe_lt_top 0⟩
    | coe v => exact ⟨v - 1, EReal.coe_lt_coe_iff.2 (by linarith)⟩
  cases y with
  | bot => exact Eventually.of_forall fun z ↦
      bot_lt_iff_ne_bot.2 (EReal.add_ne_bot_iff.2 ⟨hf_bot z, hg_bot z⟩)
  | top => exact absurd hy (not_lt_of_ge le_top)
  | coe r =>
    obtain ⟨a, b, ha, hb, hrab⟩ :
        ∃ a b : ℝ, (a : EReal) < f x ∧ (b : EReal) < g x ∧ r < a + b := by
      cases hfx : f x with
      | bot => exact absurd hfx (hf_bot x)
      | top => obtain ⟨b, hb⟩ := hlt (g x) (hg_bot x); exact ⟨r - b + 1, b, EReal.coe_lt_top _, hb,
          by linarith⟩
      | coe u =>
        cases hgx : g x with
        | bot => exact absurd hgx (hg_bot x)
        | top => exact ⟨u - 1, r - u + 2, EReal.coe_lt_coe_iff.2 (by linarith),
            EReal.coe_lt_top _, by linarith⟩
        | coe v =>
          have hruv := EReal.coe_lt_coe_iff.1 (by simpa only [hfx, hgx, ← EReal.coe_add] using hy)
          exact ⟨u - (u + v - r) / 3, v - (u + v - r) / 3, EReal.coe_lt_coe_iff.2 (by linarith),
            EReal.coe_lt_coe_iff.2 (by linarith), by linarith⟩
    filter_upwards [hf x (a : EReal) ha, hg x (b : EReal) hb] with z hfz hgz
    exact (EReal.coe_lt_coe_iff.2 hrab).trans_le
      (by rw [EReal.coe_add]; exact add_le_add hfz.le hgz.le)

/-- Penalized column-wise `ℓ₀` plus nonnegativity regularizer `f(X) = ∑ⱼ ‖Xⱼ‖₀ + ι_{X ≥ 0}(X)`. -/
@[nolint defsWithUnderscore]
def sparseNmfRegX {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) : EReal :=
  (((∑ j : Fin r, (colZeroNorm X j : ℝ)) : ℝ) : EReal) + nonnegMatrixReg X
theorem sparseNmfRegX_def {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) :
    sparseNmfRegX X =
      (((∑ j : Fin r, (colZeroNorm X j : ℝ)) : ℝ) : EReal) + nonnegMatrixReg X := by rfl
@[simp, grind =] theorem sparseNmfRegX_zero {n r : ℕ} :
    sparseNmfRegX (0 : Matrix (Fin n) (Fin r) ℝ) = 0 := by simp [sparseNmfRegX_def]
theorem sparseNmfRegX_of_nonneg {n r : ℕ} {X : Matrix (Fin n) (Fin r) ℝ}
    (hX : ∀ i j, 0 ≤ X i j) :
    sparseNmfRegX X = (((∑ j : Fin r, (colZeroNorm X j : ℝ)) : ℝ) : EReal) := by
  rw [sparseNmfRegX_def, nonnegMatrixReg_of_nonneg hX, add_zero]
theorem sparseNmfRegX_of_not_nonneg {n r : ℕ} {X : Matrix (Fin n) (Fin r) ℝ}
    (hX : ¬ ∀ i j, 0 ≤ X i j) : sparseNmfRegX X = ⊤ := by
  rw [sparseNmfRegX_def, nonnegMatrixReg_def, VariationalAnalysis.charIndicator_of_notMem hX,
    EReal.coe_add_top]

/-- `sparseNmfRegX` is everywhere nonnegative. -/
theorem sparseNmfRegX_nonneg {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) : 0 ≤ sparseNmfRegX X := by
  rw [sparseNmfRegX_def]
  exact add_nonneg (EReal.coe_nonneg.2 (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _))
    (nonnegMatrixReg_nonneg X)

theorem sparseNmfRegX_ne_bot {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) : sparseNmfRegX X ≠ ⊥ :=
  EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, nonnegMatrixReg_ne_bot X⟩
theorem isProperPotential_sparseNmfRegX (n r : ℕ) :
    VariationalAnalysis.IsProperPotential (sparseNmfRegX : Matrix (Fin n) (Fin r) ℝ → EReal) :=
  VariationalAnalysis.isProperPotential_iff.2 ⟨sparseNmfRegX_ne_bot, 0, by simp⟩
theorem lowerSemicontinuous_sparseNmfRegX (n r : ℕ) :
    LowerSemicontinuous (sparseNmfRegX : Matrix (Fin n) (Fin r) ℝ → EReal) := by
  have hlsc_sum : LowerSemicontinuous
      (fun X : Matrix (Fin n) (Fin r) ℝ ↦ (((∑ j : Fin r, (colZeroNorm X j : ℝ)) : ℝ) : EReal)) :=
    lowerSemicontinuous_of_eventually_le fun X ↦
      ((Finset.eventually_all Finset.univ).2 fun j _ ↦ eventually_colZeroNorm_le X j).mono
        fun _ hle ↦ EReal.coe_le_coe_iff.2 (Finset.sum_le_sum fun j hj ↦ Nat.cast_le.2 (hle j hj))
  exact lowerSemicontinuous_ereal_add hlsc_sum (lowerSemicontinuous_nonnegMatrixReg n r)
    (fun _ ↦ EReal.coe_ne_bot _) nonnegMatrixReg_ne_bot
/-- `sparseNmfRegX` is proper and lower semicontinuous. -/
theorem isProperPotential_and_lowerSemicontinuous_sparseNmfRegX (n r : ℕ) :
    VariationalAnalysis.IsProperPotential (sparseNmfRegX : Matrix (Fin n) (Fin r) ℝ → EReal) ∧
      LowerSemicontinuous (sparseNmfRegX : Matrix (Fin n) (Fin r) ℝ → EReal) :=
  ⟨isProperPotential_sparseNmfRegX n r, lowerSemicontinuous_sparseNmfRegX n r⟩

/-- Full two-block sparse-NMF objective
`L(X, Y) = sparseNmfRegX X + Q(X, Y) + nonnegMatrixReg Y`. -/
@[nolint defsWithUnderscore]
def sparseNmfObj {n r d : ℕ} (lam : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) (Y : Matrix (Fin r) (Fin d) ℝ) : EReal :=
  sparseNmfRegX X + (sparseNmfCoupling lam A X Y : EReal) + nonnegMatrixReg Y
theorem sparseNmfObj_def {n r d : ℕ} (lam : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) (Y : Matrix (Fin r) (Fin d) ℝ) :
    sparseNmfObj lam A X Y =
      sparseNmfRegX X + (sparseNmfCoupling lam A X Y : EReal) + nonnegMatrixReg Y := by rfl
theorem sparseNmfObj_ne_bot {n r d : ℕ} (lam : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) (Y : Matrix (Fin r) (Fin d) ℝ) :
    sparseNmfObj lam A X Y ≠ ⊥ :=
  EReal.add_ne_bot_iff.2
    ⟨EReal.add_ne_bot_iff.2 ⟨sparseNmfRegX_ne_bot X, EReal.coe_ne_bot _⟩, nonnegMatrixReg_ne_bot Y⟩

/-- For `0 ≤ λ`, the full two-block sparse-NMF objective is everywhere nonnegative. -/
theorem sparseNmfObj_nonneg {n r d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (A : Matrix (Fin n) (Fin d) ℝ) (X : Matrix (Fin n) (Fin r) ℝ) (Y : Matrix (Fin r) (Fin d) ℝ) :
    0 ≤ sparseNmfObj lam A X Y := by
  rw [sparseNmfObj_def]
  exact add_nonneg (add_nonneg (sparseNmfRegX_nonneg X)
    (EReal.coe_nonneg.2 (sparseNmfCoupling_nonneg hlam A X Y))) (nonnegMatrixReg_nonneg Y)

/-- For `0 ≤ λ`, the global infimum of `sparseNmfObj` over the product space is nonnegative. -/
theorem iInf_sparseNmfObj_nonneg {n r d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (A : Matrix (Fin n) (Fin d) ℝ) :
    (0 : EReal) ≤
      ⨅ p : Matrix (Fin n) (Fin r) ℝ × Matrix (Fin r) (Fin d) ℝ, sparseNmfObj lam A p.1 p.2 :=
  le_iInf fun p ↦ sparseNmfObj_nonneg hlam A p.1 p.2

theorem isProperPotential_sparseNmfObj {n r d : ℕ} (lam : ℝ) (A : Matrix (Fin n) (Fin d) ℝ) :
    VariationalAnalysis.IsProperPotential
      (fun p : Matrix (Fin n) (Fin r) ℝ × Matrix (Fin r) (Fin d) ℝ ↦ sparseNmfObj lam A p.1 p.2) :=
  VariationalAnalysis.isProperPotential_iff.2
    ⟨fun p ↦ sparseNmfObj_ne_bot lam A p.1 p.2, (0, 0), by simp [sparseNmfObj_def]⟩
theorem lowerSemicontinuous_sparseNmfObj {n r d : ℕ} (lam : ℝ) (A : Matrix (Fin n) (Fin d) ℝ) :
    LowerSemicontinuous
      (fun p : Matrix (Fin n) (Fin r) ℝ × Matrix (Fin r) (Fin d) ℝ ↦
        sparseNmfObj lam A p.1 p.2) := by
  have hlsc_X : LowerSemicontinuous
      (fun p : Matrix (Fin n) (Fin r) ℝ × Matrix (Fin r) (Fin d) ℝ ↦ sparseNmfRegX p.1) :=
    (lowerSemicontinuous_sparseNmfRegX n r).comp continuous_fst
  have hlsc_Q : LowerSemicontinuous
      (fun p : Matrix (Fin n) (Fin r) ℝ × Matrix (Fin r) (Fin d) ℝ ↦
        (sparseNmfCoupling lam A p.1 p.2 : EReal)) :=
    (EReal.continuous_coe_iff.2 (contDiff_sparseNmfCoupling lam A).continuous).lowerSemicontinuous
  have hlsc_Y : LowerSemicontinuous
      (fun p : Matrix (Fin n) (Fin r) ℝ × Matrix (Fin r) (Fin d) ℝ ↦ nonnegMatrixReg p.2) :=
    (lowerSemicontinuous_nonnegMatrixReg r d).comp continuous_snd
  exact lowerSemicontinuous_ereal_add
    (lowerSemicontinuous_ereal_add hlsc_X hlsc_Q
      (fun p ↦ sparseNmfRegX_ne_bot p.1) (fun _ ↦ EReal.coe_ne_bot _))
    hlsc_Y (fun p ↦ EReal.add_ne_bot_iff.2 ⟨sparseNmfRegX_ne_bot p.1, EReal.coe_ne_bot _⟩)
    (fun p ↦ nonnegMatrixReg_ne_bot p.2)
/-- Joint properness and lower semicontinuity of the two-block sparse-NMF objective. -/
theorem isProperPotential_and_lowerSemicontinuous_sparseNmfObj {n r d : ℕ} (lam : ℝ)
    (A : Matrix (Fin n) (Fin d) ℝ) :
    VariationalAnalysis.IsProperPotential
      (fun p : Matrix (Fin n) (Fin r) ℝ × Matrix (Fin r) (Fin d) ℝ ↦
        sparseNmfObj lam A p.1 p.2) ∧
      LowerSemicontinuous
        (fun p : Matrix (Fin n) (Fin r) ℝ × Matrix (Fin r) (Fin d) ℝ ↦
          sparseNmfObj lam A p.1 p.2) :=
  ⟨isProperPotential_sparseNmfObj lam A, lowerSemicontinuous_sparseNmfObj lam A⟩

/-! ### Isotropic quadratic Frobenius Bregman generator for the sparse-NMF blocks
(Section 4.1, line 780) -/

/-- Isotropic quadratic Frobenius Bregman generator `φ(M) = (μ / 2) ‖M‖_F^2`. -/
@[nolint defsWithUnderscore]
def sparseNmfQuadGen {m n : ℕ} (μ : ℝ) (M : Matrix (Fin m) (Fin n) ℝ) : ℝ := (μ / 2) * ‖M‖ ^ 2
theorem sparseNmfQuadGen_def {m n : ℕ} (μ : ℝ) (M : Matrix (Fin m) (Fin n) ℝ) :
    sparseNmfQuadGen μ M = (μ / 2) * ‖M‖ ^ 2 := by rfl
@[simp, grind =] theorem sparseNmfQuadGen_zero {m n : ℕ} (μ : ℝ) :
    sparseNmfQuadGen μ (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by simp [sparseNmfQuadGen_def]

/-- `sparseNmfQuadGen μ` is `C^∞`-smooth on `Matrix (Fin m) (Fin n) ℝ`. -/
theorem contDiff_sparseNmfQuadGen {m n : ℕ} (μ : ℝ) :
    ContDiff ℝ ∞ (sparseNmfQuadGen μ : Matrix (Fin m) (Fin n) ℝ → ℝ) := by
  have heq : (sparseNmfQuadGen μ : Matrix (Fin m) (Fin n) ℝ → ℝ) =
      fun M ↦ (μ / 2) * ∑ i : Fin m, ∑ j : Fin n, (M i j) ^ 2 := by
    ext M
    rw [sparseNmfQuadGen_def, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heq]; exact ContDiff.mul contDiff_const <| ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    ((isBoundedLinearMap_matrix_entry i j).contDiff).pow 2

/-- Exact Fréchet derivative `Matrix.frobeniusInnerCLM (μ • M)` of `sparseNmfQuadGen μ` at `M`. -/
theorem hasFDerivAt_sparseNmfQuadGen {m n : ℕ} (μ : ℝ) (M : Matrix (Fin m) (Fin n) ℝ) :
    HasFDerivAt (sparseNmfQuadGen μ) (Matrix.frobeniusInnerCLM (μ • M)) M := by
  have heq : sparseNmfQuadGen μ = fun Z : Matrix (Fin m) (Fin n) ℝ ↦
      sparseNmfCoupling μ 0 Z (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext Z; rw [sparseNmfQuadGen_def, sparseNmfCoupling_eq_frobenius_norm_sq, Matrix.mul_one,
      zero_sub, norm_neg]
  have hg : sparseNmfGradX μ (0 : Matrix (Fin m) (Fin n) ℝ) M 1 = μ • M := by
    rw [sparseNmfGradX_def, Matrix.mul_one, sub_zero, Matrix.transpose_one, Matrix.mul_one]
  rw [heq, ← hg]; exact hasFDerivAt_sparseNmfCoupling_left μ 0 M 1

/-- Exact Hilbert gradient `μ • M` of `sparseNmfQuadGen μ` at `M`. -/
theorem hasGradientAt_sparseNmfQuadGen {m n : ℕ} (μ : ℝ) (M : Matrix (Fin m) (Fin n) ℝ) :
    HasGradientAt (sparseNmfQuadGen μ) (μ • M) M :=
  Matrix.hasGradientAt_iff_hasFDerivAt_frobeniusInnerCLM.2 (hasFDerivAt_sparseNmfQuadGen μ M)

/-- Exact Bregman divergence `D_{sparseNmfQuadGen μ}(M₁, M₂) = (μ / 2) ‖M₁ - M₂‖_F^2`. -/
theorem bregmanDivergence_sparseNmfQuadGen {m n : ℕ} (μ : ℝ)
    (M₁ M₂ : Matrix (Fin m) (Fin n) ℝ) :
    bregmanDivergence (sparseNmfQuadGen μ) M₁ M₂ = (μ / 2) * ‖M₁ - M₂‖ ^ 2 := by
  have h1 := (hasFDerivAt_sparseNmfQuadGen μ M₂).bregmanDivergence_eq M₁
  have hclm : Matrix.frobeniusInnerCLM (μ • M₂) (M₁ - M₂) = ⟪μ • M₂, M₁ - M₂⟫_ℝ :=
    Matrix.frobeniusInnerCLM_apply _ _
  have heq_f : sparseNmfQuadGen μ M₁ - sparseNmfQuadGen μ M₂ -
      Matrix.frobeniusInnerCLM (μ • M₂) (M₁ - M₂) = (μ / 2) * ‖M₁ - M₂‖ ^ 2 := by
    rw [hclm, sparseNmfQuadGen_def, sparseNmfQuadGen_def, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
      Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  exact h1.trans heq_f

/-- `sparseNmfQuadGen μ` satisfies `StrongConvexOn Set.univ μ` with respect to the Frobenius
norm (with strong convexity when `0 < μ`). -/
theorem strongConvexOn_sparseNmfQuadGen {m n : ℕ} (μ : ℝ) :
    StrongConvexOn Set.univ μ (sparseNmfQuadGen μ : Matrix (Fin m) (Fin n) ℝ → ℝ) := by
  refine ⟨convex_univ, fun M₁ _ M₂ _ a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := by linarith
  have hnorm_sq : ∀ U : Matrix (Fin m) (Fin n) ℝ,
      ‖U‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, (U i j) ^ 2 := fun U ↦ by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [smul_eq_mul, sparseNmfQuadGen_def, hnorm_sq]
  have hid : ∑ i : Fin m, ∑ j : Fin n, ((a • M₁ + b • M₂) i j) ^ 2 =
      a * (∑ i : Fin m, ∑ j : Fin n, (M₁ i j) ^ 2) +
        b * (∑ i : Fin m, ∑ j : Fin n, (M₂ i j) ^ 2) -
        a * b * (∑ i : Fin m, ∑ j : Fin n, ((M₁ - M₂) i j) ^ 2) := by
    simp_rw [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, hb_eq]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hid]; linarith

/-! ### Integration with Algorithm 3.1 (`twoBlockObj`, `blockGradX/Y`, `IsTiBPALMSeq`) -/

private lemma contDiff_scaled_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : ℝ) : ContDiff ℝ 1 (fun z : E ↦ (μ / 2) * ‖z‖ ^ 2) :=
  (contDiff_const.mul (contDiff_id.norm_sq ℝ)).of_le le_top

private lemma strongConvexOn_scaled_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ : ℝ) :
    StrongConvexOn Set.univ μ (fun z : E ↦ (μ / 2) * ‖z‖ ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ a b _ _ hab ↦ ?_⟩
  simp only [smul_eq_mul, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm v u]
  have hb : b = 1 - a := by linarith
  rw [hb]
  exact le_of_eq (by ring)

private lemma bregmanDivergence_scaled_half_norm_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (μ : ℝ) (u v : E) :
    bregmanDivergence (fun z : E ↦ (μ / 2) * ‖z‖ ^ 2) u v = (μ / 2) * ‖u - v‖ ^ 2 := by
  have heq : (fun z : E ↦ (μ / 2) * ‖z‖ ^ 2) = fun z ↦ μ * ((1 / 2 : ℝ) * ‖z‖ ^ 2) := by
    ext z; ring
  rw [heq, bregmanDivergence_const_mul, bregmanDivergence_half_norm_sq]; ring

/-- Two-block product coupling `Q(X, Y) = (λ / 2) ‖A - X Y‖_F^2` on `TwoBlockSpace`. -/
@[nolint defsWithUnderscore]
def sparseNmfCouplingPair {n r d : ℕ} (lam : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (z : TwoBlockSpace (Matrix (Fin n) (Fin r) ℝ) (Matrix (Fin r) (Fin d) ℝ)) : ℝ :=
  sparseNmfCoupling lam A (twoBlockFst z) (twoBlockSnd z)

theorem sparseNmfCouplingPair_def {n r d : ℕ} (lam : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (z : TwoBlockSpace (Matrix (Fin n) (Fin r) ℝ) (Matrix (Fin r) (Fin d) ℝ)) :
    sparseNmfCouplingPair lam A z = sparseNmfCoupling lam A (twoBlockFst z) (twoBlockSnd z) := by
  rfl

@[simp, grind =] theorem sparseNmfCouplingPair_mk {n r d : ℕ} (lam : ℝ)
    (A : Matrix (Fin n) (Fin d) ℝ) (X : Matrix (Fin n) (Fin r) ℝ)
    (Y : Matrix (Fin r) (Fin d) ℝ) :
    sparseNmfCouplingPair lam A (twoBlockMk X Y) = sparseNmfCoupling lam A X Y := by
  rw [sparseNmfCouplingPair_def, twoBlockFst_mk, twoBlockSnd_mk]

/-- The penalized sparse-NMF objective `sparseNmfObj` equals `twoBlockObj` on `TwoBlockSpace`. -/
theorem twoBlockObj_sparseNmfObj {n r d : ℕ} (lam : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) (Y : Matrix (Fin r) (Fin d) ℝ) :
    twoBlockObj sparseNmfRegX (sparseNmfCouplingPair lam A) nonnegMatrixReg (twoBlockMk X Y) =
      sparseNmfObj lam A X Y := by
  rw [twoBlockObj_mk, sparseNmfCouplingPair_mk, sparseNmfObj_def]

/-- Exact `Algorithm 3.1` two-block equivalence for the hard-constrained sparse-NMF model `(4.1)`
when `0 < λ`. -/
theorem isMinOn_sparseNmfConstrained_iff_twoBlockObj {n r d s : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (A : Matrix (Fin n) (Fin d) ℝ) {X : Matrix (Fin n) (Fin r) ℝ} {Y : Matrix (Fin r) (Fin d) ℝ}
    (hX_nn : ∀ i k, 0 ≤ X i k) (hX_sp : ∀ k : Fin r, colZeroNorm X k ≤ s)
    (hY_nn : ∀ k j, 0 ≤ Y k j) :
    IsMinOn (fun p : Matrix (Fin n) (Fin r) ℝ × Matrix (Fin r) (Fin d) ℝ ↦ ‖A - p.1 * p.2‖ ^ 2)
      {p | (∀ i k, 0 ≤ p.1 i k) ∧ (∀ k : Fin r, colZeroNorm p.1 k ≤ s) ∧ ∀ k j, 0 ≤ p.2 k j}
      (X, Y) ↔
    IsMinOn
      (twoBlockObj (sparseNmfConstrainedRegX s) (sparseNmfCouplingPair lam A) nonnegMatrixReg)
      Set.univ (twoBlockMk X Y) := by
  have hlam2 : 0 < lam / 2 := half_pos hlam
  rw [isMinOn_iff, isMinOn_iff]
  constructor
  · intro hmin z _
    have hX0 := sparseNmfConstrainedRegX_eq_zero_iff.2 ⟨hX_nn, hX_sp⟩
    have hY0 := nonnegMatrixReg_of_nonneg hY_nn
    rw [twoBlockObj_mk, hX0, hY0, zero_add, add_zero, sparseNmfCouplingPair_mk,
      sparseNmfCoupling_eq_frobenius_norm_sq]
    rw [twoBlockObj_def, sparseNmfCouplingPair_def]
    by_cases hfeas : (∀ i k, 0 ≤ (twoBlockFst z) i k) ∧
        (∀ k : Fin r, colZeroNorm (twoBlockFst z) k ≤ s) ∧
        ∀ k j, 0 ≤ (twoBlockSnd z) k j
    · rw [sparseNmfConstrainedRegX_eq_zero_iff.2 ⟨hfeas.1, hfeas.2.1⟩,
        nonnegMatrixReg_of_nonneg hfeas.2.2, zero_add, add_zero,
        sparseNmfCoupling_eq_frobenius_norm_sq, EReal.coe_le_coe_iff]
      exact mul_le_mul_of_nonneg_left (hmin (twoBlockFst z, twoBlockSnd z) hfeas) hlam2.le
    · by_cases hX' : (∀ i k, 0 ≤ (twoBlockFst z) i k) ∧
          ∀ k : Fin r, colZeroNorm (twoBlockFst z) k ≤ s
      · have hY' : ¬ ∀ k j, 0 ≤ (twoBlockSnd z) k j := fun hy ↦ hfeas ⟨hX'.1, hX'.2, hy⟩
        rw [sparseNmfConstrainedRegX_eq_zero_iff.2 hX', zero_add, nonnegMatrixReg_def,
          VariationalAnalysis.charIndicator_of_notMem hY', EReal.coe_add_top]
        exact le_top
      · rw [sparseNmfConstrainedRegX_def, VariationalAnalysis.charIndicator_of_notMem hX',
          EReal.top_add_coe, EReal.top_add_of_ne_bot (nonnegMatrixReg_ne_bot _)]
        exact le_top
  · intro hmin ⟨X', Y'⟩ hfeas
    have hz := hmin (twoBlockMk X' Y') (mem_univ _)
    have hX0 := sparseNmfConstrainedRegX_eq_zero_iff.2 ⟨hX_nn, hX_sp⟩
    have hY0 := nonnegMatrixReg_of_nonneg hY_nn
    have hX'0 := sparseNmfConstrainedRegX_eq_zero_iff.2 ⟨hfeas.1, hfeas.2.1⟩
    have hY'0 := nonnegMatrixReg_of_nonneg hfeas.2.2
    rw [twoBlockObj_mk, twoBlockObj_mk, hX0, hY0, hX'0, hY'0, zero_add, add_zero,
      zero_add, add_zero, sparseNmfCouplingPair_mk, sparseNmfCouplingPair_mk,
      sparseNmfCoupling_eq_frobenius_norm_sq, sparseNmfCoupling_eq_frobenius_norm_sq,
      EReal.coe_le_coe_iff] at hz
    exact le_of_mul_le_mul_left hz hlam2

/-- `sparseNmfCouplingPair lam A` is `C^∞`-smooth on `TwoBlockSpace`. -/
theorem contDiff_sparseNmfCouplingPair {n r d : ℕ} (lam : ℝ) (A : Matrix (Fin n) (Fin d) ℝ) :
    ContDiff ℝ ∞
      (sparseNmfCouplingPair lam A :
        TwoBlockSpace (Matrix (Fin n) (Fin r) ℝ) (Matrix (Fin r) (Fin d) ℝ) → ℝ) := by
  have entryX (i : Fin n) (k : Fin r) :
      ContDiff ℝ ∞ (fun z :
          TwoBlockSpace (Matrix (Fin n) (Fin r) ℝ) (Matrix (Fin r) (Fin d) ℝ) ↦
        twoBlockFst z i k) :=
    ({ map_add := fun u v ↦ by rw [twoBlockFst_add]; rfl
       map_smul := fun c u ↦ by
         simp only [twoBlockFst_def, WithLp.ofLp_smul, Prod.smul_fst, Matrix.smul_apply]
       bound := ⟨1, one_pos, fun z ↦ by
         rw [one_mul]
         exact (Matrix.norm_apply_le_frobenius_norm (twoBlockFst z) i k).trans
           ((norm_le_norm_twoBlockMk (twoBlockFst z) (twoBlockSnd z)).1.trans_eq
             (congrArg norm (twoBlockMk_eta z)))⟩ } :
      IsBoundedLinearMap ℝ _).contDiff
  have entryY (k : Fin r) (j : Fin d) :
      ContDiff ℝ ∞ (fun z :
          TwoBlockSpace (Matrix (Fin n) (Fin r) ℝ) (Matrix (Fin r) (Fin d) ℝ) ↦
        twoBlockSnd z k j) :=
    ({ map_add := fun u v ↦ by rw [twoBlockSnd_add]; rfl
       map_smul := fun c u ↦ by
         simp only [twoBlockSnd_def, WithLp.ofLp_smul, Prod.smul_snd, Matrix.smul_apply]
       bound := ⟨1, one_pos, fun z ↦ by
         rw [one_mul]
         exact (Matrix.norm_apply_le_frobenius_norm (twoBlockSnd z) k j).trans
           ((norm_le_norm_twoBlockMk (twoBlockFst z) (twoBlockSnd z)).2.trans_eq
             (congrArg norm (twoBlockMk_eta z)))⟩ } :
      IsBoundedLinearMap ℝ _).contDiff
  have heq : (sparseNmfCouplingPair (n := n) (r := r) (d := d) lam A) =
      fun z : TwoBlockSpace (Matrix (Fin n) (Fin r) ℝ) (Matrix (Fin r) (Fin d) ℝ) ↦
        (lam / 2) * ∑ i : Fin n, ∑ j : Fin d,
          (A i j - ∑ k : Fin r, twoBlockFst z i k * twoBlockSnd z k j) ^ 2 := by
    ext z
    rw [sparseNmfCouplingPair_def, sparseNmfCoupling_def]
    simp_rw [Matrix.mul_apply]
  rw [heq]
  exact ContDiff.mul contDiff_const <| ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    (ContDiff.sub contDiff_const (ContDiff.sum fun k _ ↦ (entryX i k).mul (entryY k j))).pow 2

/-- `blockGradX` of `sparseNmfCouplingPair lam A` coincides with `sparseNmfGradX lam A`. -/
theorem blockGradX_sparseNmfCouplingPair {n r d : ℕ} (lam : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) (Y : Matrix (Fin r) (Fin d) ℝ) :
    blockGradX (sparseNmfCouplingPair lam A) X Y = sparseNmfGradX lam A X Y := by
  rw [blockGradX_apply]
  simpa only [sparseNmfCouplingPair_mk] using
    (hasGradientAt_sparseNmfCoupling_left lam A X Y).gradient

/-- `blockGradY` of `sparseNmfCouplingPair lam A` coincides with `sparseNmfGradY lam A`. -/
theorem blockGradY_sparseNmfCouplingPair {n r d : ℕ} (lam : ℝ) (A : Matrix (Fin n) (Fin d) ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) (Y : Matrix (Fin r) (Fin d) ℝ) :
    blockGradY (sparseNmfCouplingPair lam A) X Y = sparseNmfGradY lam A X Y := by
  rw [blockGradY_apply]
  simpa only [sparseNmfCouplingPair_mk] using
    (hasGradientAt_sparseNmfCoupling_right lam A X Y).gradient

/-- Global block-Lipschitz-gradient verification (`HasBlockLipschitzGrad`) for
`sparseNmfCouplingPair lam A`. -/
theorem hasBlockLipschitzGrad_sparseNmfCouplingPair {n r d : ℕ} (lam : ℝ)
    (A : Matrix (Fin n) (Fin d) ℝ) :
    HasBlockLipschitzGrad (sparseNmfCouplingPair (n := n) (r := r) (d := d) lam A)
      (fun Y ↦ max 1 (|lam| * ‖Y‖ ^ 2)) (fun X ↦ max 1 (|lam| * ‖X‖ ^ 2)) := by
  have hnorm_Y : ∀ Y : Matrix (Fin r) (Fin d) ℝ,
      ∑ k : Fin r, ∑ j : Fin d, (Y k j) ^ 2 = ‖Y‖ ^ 2 := fun Y ↦ by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hnorm_X : ∀ X : Matrix (Fin n) (Fin r) ℝ,
      ∑ i : Fin n, ∑ k : Fin r, (X i k) ^ 2 = ‖X‖ ^ 2 := fun X ↦ by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  refine hasBlockLipschitzGrad_iff.2 ⟨fun Y X₁ X₂ ↦ ?_, fun X Y₁ Y₂ ↦ ?_⟩
  · rw [blockGradX_sparseNmfCouplingPair, blockGradX_sparseNmfCouplingPair]
    refine (norm_sparseNmfGradX_sub_le lam A X₁ X₂ Y).trans ?_
    rw [hnorm_Y Y]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  · rw [blockGradY_sparseNmfCouplingPair, blockGradY_sparseNmfCouplingPair]
    refine (norm_sparseNmfGradY_sub_le lam A X Y₁ Y₂).trans ?_
    rw [hnorm_X X]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- Existence of a TiBPALM iterate sequence (`IsTiBPALMSeq`) for the penalized sparse-NMF
objective `sparseNmfObj` with Bregman generators `sparseNmfQuadGen μ₁`, `sparseNmfQuadGen μ₂`,
preserving entrywise nonnegativity along the entire trajectory. -/
theorem exists_sparseNmf_tiBPALMSeq {n r d : ℕ} {lam μ₁ μ₂ α₁ α₂ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    {α₁k β₁k α₂k β₂k : ℕ → ℝ}
    (hweights : ∀ k : ℕ, α₁k k ∈ Set.Icc 0 α₁ ∧ β₁k k ∈ Set.Icc 0 α₁ ∧
      α₂k k ∈ Set.Icc 0 α₂ ∧ β₂k k ∈ Set.Icc 0 α₂)
    (A : Matrix (Fin n) (Fin d) ℝ)
    {X₀ : Matrix (Fin n) (Fin r) ℝ} {Y₀ : Matrix (Fin r) (Fin d) ℝ}
    (hX₀ : ∀ i k, 0 ≤ X₀ i k) (hY₀ : ∀ k j, 0 ≤ Y₀ k j) :
    ∃ (X : ℕ → Matrix (Fin n) (Fin r) ℝ) (Y : ℕ → Matrix (Fin r) (Fin d) ℝ),
      X 0 = X₀ ∧ Y 0 = Y₀ ∧
      IsTiBPALMSeq sparseNmfRegX (sparseNmfCouplingPair lam A) nonnegMatrixReg
        (sparseNmfQuadGen μ₁) (sparseNmfQuadGen μ₂) α₁ α₂ α₁k β₁k α₂k β₂k X Y ∧
      (∀ k i j, 0 ≤ X k i j) ∧ (∀ k i j, 0 ≤ Y k i j) := by
  have hdom : twoBlockMk X₀ Y₀ ∈
      effectiveDom (twoBlockObj sparseNmfRegX (sparseNmfCouplingPair lam A) nonnegMatrixReg) := by
    rw [mem_effectiveDom_iff, twoBlockObj_sparseNmfObj, sparseNmfObj_def,
      sparseNmfRegX_of_nonneg hX₀, nonnegMatrixReg_of_nonneg hY₀, add_zero, ← EReal.coe_add]
    exact EReal.coe_lt_top _
  obtain ⟨X, Y, hX0_eq, hY0_eq, hseq⟩ := exists_tiBPALMSeq
    (isProperPotential_sparseNmfRegX n r) (lowerSemicontinuous_sparseNmfRegX n r)
    ⟨0, fun Z ↦ sparseNmfRegX_nonneg Z⟩
    (isProperPotential_nonnegMatrixReg r d) (lowerSemicontinuous_nonnegMatrixReg r d)
    ⟨0, fun W ↦ nonnegMatrixReg_nonneg W⟩
    hμ₁ (@strongConvexOn_scaled_norm_sq (Matrix (Fin n) (Fin r) ℝ) _
      Matrix.frobeniusInnerProductSpace μ₁)
    (@contDiff_scaled_norm_sq (Matrix (Fin n) (Fin r) ℝ) _ Matrix.frobeniusInnerProductSpace μ₁)
    hμ₂ (@strongConvexOn_scaled_norm_sq (Matrix (Fin r) (Fin d) ℝ) _
      Matrix.frobeniusInnerProductSpace μ₂)
    (@contDiff_scaled_norm_sq (Matrix (Fin r) (Fin d) ℝ) _ Matrix.frobeniusInnerProductSpace μ₂)
    hα₁ hα₂ hweights hdom
  rcases isTiBPALMSeq_iff.1 hseq with ⟨_, _, _, _, hxmin, hymin⟩
  have hX_nn : ∀ k i j, 0 ≤ X k i j := fun k ↦ by
    cases k with
    | zero => rw [hX0_eq]; exact hX₀
    | succ k =>
      by_contra hnot
      have hle : tiBPALMXSubObj sparseNmfRegX (sparseNmfCouplingPair lam A) (sparseNmfQuadGen μ₁)
          (α₁k k) (α₂k k) (X k) (seqExt (X 0) (X 0) X (k + 1)) (seqExt (X 0) (X 0) X k) (Y k)
          (X (k + 1)) ≤
          tiBPALMXSubObj sparseNmfRegX (sparseNmfCouplingPair lam A) (sparseNmfQuadGen μ₁)
            (α₁k k) (α₂k k) (X k) (seqExt (X 0) (X 0) X (k + 1)) (seqExt (X 0) (X 0) X k) (Y k)
            0 := hxmin k (mem_univ (0 : Matrix (Fin n) (Fin r) ℝ))
      rw [tiBPALMXSubObj_apply, tiBPALMXSubObj_apply, sparseNmfRegX_of_not_nonneg hnot,
        EReal.top_add_coe, sparseNmfRegX_zero, zero_add] at hle
      exact not_le_of_gt (EReal.coe_lt_top _) hle
  have hY_nn : ∀ k i j, 0 ≤ Y k i j := fun k ↦ by
    cases k with
    | zero => rw [hY0_eq]; exact hY₀
    | succ k =>
      by_contra hnot
      have hle : tiBPALMYSubObj nonnegMatrixReg (sparseNmfCouplingPair lam A) (sparseNmfQuadGen μ₂)
          (β₁k k) (β₂k k) (X (k + 1)) (Y k) (seqExt (Y 0) (Y 0) Y (k + 1))
          (seqExt (Y 0) (Y 0) Y k) (Y (k + 1)) ≤
          tiBPALMYSubObj nonnegMatrixReg (sparseNmfCouplingPair lam A) (sparseNmfQuadGen μ₂)
            (β₁k k) (β₂k k) (X (k + 1)) (Y k) (seqExt (Y 0) (Y 0) Y (k + 1))
            (seqExt (Y 0) (Y 0) Y k) 0 := hymin k (mem_univ (0 : Matrix (Fin r) (Fin d) ℝ))
      rw [tiBPALMYSubObj_apply, tiBPALMYSubObj_apply, nonnegMatrixReg_def, nonnegMatrixReg_def,
        VariationalAnalysis.charIndicator_of_notMem hnot, EReal.top_add_coe,
        VariationalAnalysis.charIndicator_of_mem (fun _ _ ↦ le_rfl), zero_add] at hle
      exact not_le_of_gt (EReal.coe_lt_top _) hle
  exact ⟨X, Y, hX0_eq, hY0_eq, hseq, hX_nn, hY_nn⟩

/-- Existence of a TiBPALM iterate sequence (`IsTiBPALMSeq`) for the constrained sparse-NMF
model `(4.1)`, preserving nonnegativity and column-wise `‖X_k[:, j]‖₀ ≤ s` along all iterates. -/
theorem exists_sparseNmfConstrained_tiBPALMSeq {n r d s : ℕ} {lam μ₁ μ₂ α₁ α₂ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    {α₁k β₁k α₂k β₂k : ℕ → ℝ}
    (hweights : ∀ k : ℕ, α₁k k ∈ Set.Icc 0 α₁ ∧ β₁k k ∈ Set.Icc 0 α₁ ∧
      α₂k k ∈ Set.Icc 0 α₂ ∧ β₂k k ∈ Set.Icc 0 α₂)
    (A : Matrix (Fin n) (Fin d) ℝ)
    {X₀ : Matrix (Fin n) (Fin r) ℝ} {Y₀ : Matrix (Fin r) (Fin d) ℝ}
    (hX₀_nn : ∀ i k, 0 ≤ X₀ i k) (hX₀_sp : ∀ k : Fin r, colZeroNorm X₀ k ≤ s)
    (hY₀ : ∀ k j, 0 ≤ Y₀ k j) :
    ∃ (X : ℕ → Matrix (Fin n) (Fin r) ℝ) (Y : ℕ → Matrix (Fin r) (Fin d) ℝ),
      X 0 = X₀ ∧ Y 0 = Y₀ ∧
      IsTiBPALMSeq (sparseNmfConstrainedRegX s) (sparseNmfCouplingPair lam A) nonnegMatrixReg
        (sparseNmfQuadGen μ₁) (sparseNmfQuadGen μ₂) α₁ α₂ α₁k β₁k α₂k β₂k X Y ∧
      (∀ k, (∀ i j, 0 ≤ X k i j) ∧ ∀ j : Fin r, colZeroNorm (X k) j ≤ s) ∧
      (∀ k i j, 0 ≤ Y k i j) := by
  have hdom : twoBlockMk X₀ Y₀ ∈ effectiveDom (twoBlockObj (sparseNmfConstrainedRegX s)
      (sparseNmfCouplingPair lam A) nonnegMatrixReg) := by
    rw [mem_effectiveDom_iff, twoBlockObj_mk,
      sparseNmfConstrainedRegX_eq_zero_iff.2 ⟨hX₀_nn, hX₀_sp⟩,
      nonnegMatrixReg_of_nonneg hY₀, zero_add, add_zero]
    exact EReal.coe_lt_top _
  obtain ⟨X, Y, hX0_eq, hY0_eq, hseq⟩ := exists_tiBPALMSeq
    (isProperPotential_sparseNmfConstrainedRegX n r s)
    (lowerSemicontinuous_sparseNmfConstrainedRegX n r s)
    ⟨0, fun Z ↦ sparseNmfConstrainedRegX_nonneg s Z⟩
    (isProperPotential_nonnegMatrixReg r d) (lowerSemicontinuous_nonnegMatrixReg r d)
    ⟨0, fun W ↦ nonnegMatrixReg_nonneg W⟩
    hμ₁ (@strongConvexOn_scaled_norm_sq (Matrix (Fin n) (Fin r) ℝ) _
      Matrix.frobeniusInnerProductSpace μ₁)
    (@contDiff_scaled_norm_sq (Matrix (Fin n) (Fin r) ℝ) _ Matrix.frobeniusInnerProductSpace μ₁)
    hμ₂ (@strongConvexOn_scaled_norm_sq (Matrix (Fin r) (Fin d) ℝ) _
      Matrix.frobeniusInnerProductSpace μ₂)
    (@contDiff_scaled_norm_sq (Matrix (Fin r) (Fin d) ℝ) _ Matrix.frobeniusInnerProductSpace μ₂)
    hα₁ hα₂ hweights hdom
  rcases isTiBPALMSeq_iff.1 hseq with ⟨_, _, _, _, hxmin, hymin⟩
  have hX_feas : ∀ k, (∀ i j, 0 ≤ X k i j) ∧ ∀ j : Fin r, colZeroNorm (X k) j ≤ s := fun k ↦ by
    cases k with
    | zero => rw [hX0_eq]; exact ⟨hX₀_nn, hX₀_sp⟩
    | succ k =>
      by_contra hnot
      have hle : tiBPALMXSubObj (sparseNmfConstrainedRegX s) (sparseNmfCouplingPair lam A)
          (sparseNmfQuadGen μ₁) (α₁k k) (α₂k k) (X k) (seqExt (X 0) (X 0) X (k + 1))
          (seqExt (X 0) (X 0) X k) (Y k) (X (k + 1)) ≤
          tiBPALMXSubObj (sparseNmfConstrainedRegX s) (sparseNmfCouplingPair lam A)
            (sparseNmfQuadGen μ₁) (α₁k k) (α₂k k) (X k) (seqExt (X 0) (X 0) X (k + 1))
            (seqExt (X 0) (X 0) X k) (Y k) 0 :=
        hxmin k (mem_univ (0 : Matrix (Fin n) (Fin r) ℝ))
      have h0 : (0 : Matrix (Fin n) (Fin r) ℝ) ∈ {Z : Matrix (Fin n) (Fin r) ℝ |
          (∀ i j, 0 ≤ Z i j) ∧ ∀ j : Fin r, colZeroNorm Z j ≤ s} :=
        ⟨fun _ _ ↦ le_rfl, fun _ ↦ by simp⟩
      rw [tiBPALMXSubObj_apply, tiBPALMXSubObj_apply, sparseNmfConstrainedRegX_def,
        sparseNmfConstrainedRegX_def, VariationalAnalysis.charIndicator_of_notMem hnot,
        EReal.top_add_coe, VariationalAnalysis.charIndicator_of_mem h0, zero_add] at hle
      exact not_le_of_gt (EReal.coe_lt_top _) hle
  have hY_nn : ∀ k i j, 0 ≤ Y k i j := fun k ↦ by
    cases k with
    | zero => rw [hY0_eq]; exact hY₀
    | succ k =>
      by_contra hnot
      have hle : tiBPALMYSubObj nonnegMatrixReg (sparseNmfCouplingPair lam A) (sparseNmfQuadGen μ₂)
          (β₁k k) (β₂k k) (X (k + 1)) (Y k) (seqExt (Y 0) (Y 0) Y (k + 1))
          (seqExt (Y 0) (Y 0) Y k) (Y (k + 1)) ≤
          tiBPALMYSubObj nonnegMatrixReg (sparseNmfCouplingPair lam A) (sparseNmfQuadGen μ₂)
            (β₁k k) (β₂k k) (X (k + 1)) (Y k) (seqExt (Y 0) (Y 0) Y (k + 1))
            (seqExt (Y 0) (Y 0) Y k) 0 := hymin k (mem_univ (0 : Matrix (Fin r) (Fin d) ℝ))
      rw [tiBPALMYSubObj_apply, tiBPALMYSubObj_apply, nonnegMatrixReg_def, nonnegMatrixReg_def,
        VariationalAnalysis.charIndicator_of_notMem hnot, EReal.top_add_coe,
        VariationalAnalysis.charIndicator_of_mem (fun _ _ ↦ le_rfl), zero_add] at hle
      exact not_le_of_gt (EReal.coe_lt_top _) hle
  exact ⟨X, Y, hX0_eq, hY0_eq, hseq, hX_feas, hY_nn⟩

/-- Non-degenerate witness for Section 4.1 (`λ = 0.5`, `α₁k = β₁k = 0.2`, `α₂k = β₂k = 0.3`):
`IsTiBPALMSeq` holds on `sparseNmfObj`, iterates stay nonnegative, partial gradients at `(X₀, Y₀)`
are nonzero, and `X 1 ≠ X₀`. -/
theorem exists_nondegenerate_sparseNmf_tiBPALM_witness :
    ∃ (A X₀ : Matrix (Fin 1) (Fin 1) ℝ) (Y₀ : Matrix (Fin 1) (Fin 1) ℝ)
      (X Y : ℕ → Matrix (Fin 1) (Fin 1) ℝ),
      X 0 = X₀ ∧ Y 0 = Y₀ ∧
      IsTiBPALMSeq sparseNmfRegX (sparseNmfCouplingPair (1 / 2) A) nonnegMatrixReg
        (sparseNmfQuadGen 1) (sparseNmfQuadGen 1) (1 / 5) (3 / 10)
        (fun _ ↦ 1 / 5) (fun _ ↦ 1 / 5) (fun _ ↦ 3 / 10) (fun _ ↦ 3 / 10) X Y ∧
      (∀ k i j, 0 ≤ X k i j) ∧ (∀ k i j, 0 ≤ Y k i j) ∧
      sparseNmfGradX (1 / 2) A X₀ Y₀ ≠ 0 ∧ sparseNmfGradY (1 / 2) A X₀ Y₀ ≠ 0 ∧
      X 1 ≠ X₀ := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
  let X₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
  let Y₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
  have hX₀ : ∀ i k : Fin 1, 0 ≤ X₀ i k := fun _ _ ↦ by norm_num [X₀]
  have hY₀ : ∀ k j : Fin 1, 0 ≤ Y₀ k j := fun _ _ ↦ by norm_num [Y₀]
  obtain ⟨X, Y, hX0_eq, hY0_eq, hseq, hX_nn, hY_nn⟩ := exists_sparseNmf_tiBPALMSeq
    (lam := 1 / 2) (μ₁ := 1) (μ₂ := 1) (α₁ := 1 / 5) (α₂ := 3 / 10)
    one_pos one_pos (by norm_num) (by norm_num)
    (fun _ ↦ ⟨⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩,
      ⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩⟩)
    A hX₀ hY₀
  have hgx : sparseNmfGradX (1 / 2) A X₀ Y₀ ≠ 0 := by
    intro h0
    have hval := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) h0
    simp [sparseNmfGradX_apply, A, X₀, Y₀] at hval
    norm_num at hval
  have hgy : sparseNmfGradY (1 / 2) A X₀ Y₀ ≠ 0 := by
    intro h0
    have hval := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) h0
    simp [sparseNmfGradY_apply, A, X₀, Y₀] at hval
    norm_num at hval
  have hne : X 1 ≠ X₀ := by
    intro hX1
    rcases isTiBPALMSeq_iff.1 hseq with ⟨_, _, _, _, hxmin, _⟩
    let Z : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![3 / 2]]
    have hle : tiBPALMXSubObj sparseNmfRegX (sparseNmfCouplingPair (1 / 2) A) (sparseNmfQuadGen 1)
        (1 / 5) (3 / 10) (X 0) (seqExt (X 0) (X 0) X (0 + 1)) (seqExt (X 0) (X 0) X 0) (Y 0)
        (X (0 + 1)) ≤
        tiBPALMXSubObj sparseNmfRegX (sparseNmfCouplingPair (1 / 2) A) (sparseNmfQuadGen 1)
          (1 / 5) (3 / 10) (X 0) (seqExt (X 0) (X 0) X (0 + 1)) (seqExt (X 0) (X 0) X 0) (Y 0)
          Z := hxmin 0 (mem_univ Z)
    have hZ_nn : ∀ i j : Fin 1, 0 ≤ Z i j := fun _ _ ↦ by norm_num [Z]
    have hu : (Finset.univ : Finset (Fin 1)) = {0} := by decide
    have hcolX₀ : colZeroNorm X₀ 0 = 1 := by
      have h1 : X₀ 0 0 ≠ 0 := by norm_num [X₀]
      rw [colZeroNorm_eq_card_filter, hu, Finset.filter_singleton]
      simp [h1]
    have hcolZ : colZeroNorm Z 0 = 1 := by
      have h1 : Z 0 0 ≠ 0 := by norm_num [Z]
      rw [colZeroNorm_eq_card_filter, hu, Finset.filter_singleton]
      simp [h1]
    rw [hX1, hX0_eq, hY0_eq, seqExt_zero, seqExt_one] at hle
    rw [tiBPALMXSubObj_apply, tiBPALMXSubObj_apply,
      sparseNmfRegX_of_nonneg hX₀, sparseNmfRegX_of_nonneg hZ_nn,
      Fin.sum_univ_one, Fin.sum_univ_one, hcolX₀, hcolZ,
      blockGradX_sparseNmfCouplingPair] at hle
    rw [show sparseNmfQuadGen (m := 1) (n := 1) 1 =
      fun W : Matrix (Fin 1) (Fin 1) ℝ ↦ ((1 : ℝ) / 2) * ‖W‖ ^ 2 from rfl] at hle
    rw [@bregmanDivergence_scaled_half_norm_sq (Matrix (Fin 1) (Fin 1) ℝ) _
        Matrix.frobeniusInnerProductSpace 1,
      @bregmanDivergence_scaled_half_norm_sq (Matrix (Fin 1) (Fin 1) ℝ) _
        Matrix.frobeniusInnerProductSpace 1,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    have hnorm0 : ‖X₀ - X₀‖ ^ 2 = 0 := by simp
    have hnormZ : ‖Z - X₀‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
        Fin.sum_univ_one, Fin.sum_univ_one]
      norm_num [Z, X₀]
    have hgxZ : ⟪Z, sparseNmfGradX (1 / 2) A X₀ Y₀⟫_ℝ = -3 / 4 := by
      rw [Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_one, Fin.sum_univ_one,
        sparseNmfGradX_apply]
      simp only [Fin.sum_univ_one, Matrix.sub_apply, Matrix.mul_apply]
      norm_num [Z, A, X₀, Y₀]
    have hgxX : ⟪X₀, sparseNmfGradX (1 / 2) A X₀ Y₀⟫_ℝ = -1 / 2 := by
      rw [Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_one, Fin.sum_univ_one,
        sparseNmfGradX_apply]
      simp only [Fin.sum_univ_one, Matrix.sub_apply, Matrix.mul_apply]
      norm_num [A, X₀, Y₀]
    have hxx0 : ⟪Z, X₀ - X₀⟫_ℝ = 0 := by simp
    have hxx1 : ⟪X₀, X₀ - X₀⟫_ℝ = 0 := by simp
    rw [hnorm0, hnormZ, hgxZ, hgxX, hxx0, hxx1] at hle
    norm_num at hle
  exact ⟨A, X₀, Y₀, X, Y, hX0_eq, hY0_eq, hseq, hX_nn, hY_nn, hgx, hgy, hne⟩

end Papers.arxiv_2306_07614
