module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladyslav Oles, "Computing the
   Gromov--Hausdorff distance using gradient methods", arXiv:2307.13660 (v1),
   https://arxiv.org/abs/2307.13660. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NuclearNorm
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2307_13660.Defs
public import TauCeti.Analysis.Matrix.Spectrum

import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Hessian Spectrum, Variational Non-Convexity Measure, and Asymptotics

This module formalizes the constant Hessian matrix $\mathbf{H} = \nabla^2\sigma_c$, its trace and
spectral decomposition, the normalized nuclear-norm non-convexity measure $\mathrm{nconv}(\sigma_c)
= \inf_{\mathbf{M} \in \mathcal{M}^+} \frac{\|\mathbf{H} - \mathbf{M}\|_*}{\|\mathbf{H}\|_*}
= \frac{\lambda^-}{\lambda^+ + \lambda^-}$, convexity at $c = 1$, Courant--Fischer lower bound,
and asymptotic convergence $\mathrm{nconv}(\sigma_c) \to 1/2$ as $c \to \infty$ from Section 3.3
of Vladyslav Oles, *Computing the Gromov--Hausdorff distance using gradient
methods* (`arXiv:2307.13660v1`).

## Main declarations

- `Papers.arxiv_2307_13660.relaxHessian`: constant Hessian matrix $\mathbf{H} = \nabla^2\sigma_c$
  of the quadratic relaxation objective $\sigma_c$, with symmetry (`isHermitian_relaxHessian`),
  gradient action (`mulVec_relaxHessian_eq_gradRelaxObj`), quadratic form identity
  (`quadForm_relaxHessian_eq_two_relaxObj`), and trace formula (`trace_relaxHessian`).
- `Papers.arxiv_2307_13660.posEigSum`, `Papers.arxiv_2307_13660.negEigSum`,
  `Papers.arxiv_2307_13660.nconv`: total positive and negative eigenvalue magnitudes
  $\lambda^+, \lambda^-$ and the normalized non-convexity measure
  $\mathrm{nconv}(\sigma_c) = \lambda^- / (\lambda^+ + \lambda^-)$, together with nuclear norm
  identification (`posEigSum_add_negEigSum_eq_nuclearNorm`), variational infimum over positive
  semidefinite matrices (`sInf_nuclearNorm_sub_posSemidef_div_eq_nconv`), convexity characterization
  (`nconv_eq_zero_iff_posSemidef`, `nconv_one_eq_zero`), Rayleigh lower bound
  (`exists_eigenvalue_ge_rayleigh`), asymptotic limit (`tendsto_posEigSum_atTop`,
  `tendsto_nconv_atTop`), and Frobenius eigenvalue sum (`sum_eigenvalues_sq_eq`).

## Source correspondence

In `sections/3_minimization.tex`:
- Section 3.3: `relaxHessian`, `isHermitian_relaxHessian`,
  `mulVec_relaxHessian_eq_gradRelaxObj`, `quadForm_relaxHessian_eq_two_relaxObj`,
  `trace_relaxHessian`, `posEigSum`, `negEigSum`, `nconv`, `posEigSum_sub_negEigSum`,
  `posEigSum_add_negEigSum_eq_nuclearNorm`, `sInf_nuclearNorm_sub_posSemidef_div_eq_nconv`,
  `nconv_eq_posEigSum`, `nconv_eq_negEigSum`, `nconv_mem_Ico`,
  `nconv_eq_zero_iff_posSemidef`, `nconv_one_eq_zero`, `exists_eigenvalue_ge_rayleigh`,
  `tendsto_posEigSum_atTop`, `tendsto_nconv_atTop`, `sum_eigenvalues_sq_eq`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set
open scoped Matrix InnerProductSpace Topology

namespace Papers.arxiv_2307_13660

/-! ### 1. Constant Hessian Matrix of the Quadratic Relaxation -/

section Hessian

variable {X : Type*} {Y : Type*}

/-- Constant Hessian matrix $\mathbf{H} = \nabla^2\sigma_c(\cdot) \in
\mathbb{R}^{((X \oplus Y) \times (Y \oplus X)) \times ((X \oplus Y) \times (Y \oplus X))}$ of the
quadratic relaxation objective $\sigma_c$. -/
@[nolint defsWithUnderscore, expose]
noncomputable def relaxHessian (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (c : ℝ) : Matrix ((X ⊕ Y) × (Y ⊕ X)) ((X ⊕ Y) × (Y ⊕ X)) ℝ :=
  Matrix.of fun p q ↦
    2 * (c ^ blockV X Y p.1 q.1 * c ^ (-blockU X Y p.2 q.2) +
         c ^ (-blockV X Y p.1 q.1) * c ^ blockU X Y p.2 q.2 +
         c ^ blockW X Y q.2 p.1 * c ^ (-blockW X Y p.2 q.1) +
         c ^ (-blockW X Y q.2 p.1) * c ^ blockW X Y p.2 q.1)

/-- Definitional formula for `relaxHessian`. -/
theorem relaxHessian_def (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] (c : ℝ) :
    relaxHessian X Y c =
      Matrix.of fun p q ↦
        2 * (c ^ blockV X Y p.1 q.1 * c ^ (-blockU X Y p.2 q.2) +
             c ^ (-blockV X Y p.1 q.1) * c ^ blockU X Y p.2 q.2 +
             c ^ blockW X Y q.2 p.1 * c ^ (-blockW X Y p.2 q.1) +
             c ^ (-blockW X Y q.2 p.1) * c ^ blockW X Y p.2 q.1) :=
  rfl

/-- Entry evaluation for `relaxHessian`. -/
@[simp]
theorem relaxHessian_apply (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] (c : ℝ)
    (p q : (X ⊕ Y) × (Y ⊕ X)) :
    relaxHessian X Y c p q =
      2 * (c ^ blockV X Y p.1 q.1 * c ^ (-blockU X Y p.2 q.2) +
           c ^ (-blockV X Y p.1 q.1) * c ^ blockU X Y p.2 q.2 +
           c ^ blockW X Y q.2 p.1 * c ^ (-blockW X Y p.2 q.1) +
           c ^ (-blockW X Y q.2 p.1) * c ^ blockW X Y p.2 q.1) :=
  rfl

/-- Symmetry (Hermitian property) of `relaxHessian X Y c`. -/
theorem isHermitian_relaxHessian (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (c : ℝ) : (relaxHessian X Y c).IsHermitian := by
  ext p q
  have hV : blockV X Y q.1 p.1 = blockV X Y p.1 q.1 := by
    simpa using congrFun (congrFun (blockV_transpose X Y) p.1) q.1
  have hU : blockU X Y q.2 p.2 = blockU X Y p.2 q.2 := by
    simpa using congrFun (congrFun (blockU_transpose X Y) p.2) q.2
  simp only [Matrix.conjTranspose_apply, star_trivial, relaxHessian_apply, hV, hU]
  ring

/-- Action of `relaxHessian X Y c` on a matrix $\mathbf{S}$ recovers $\nabla\sigma_c(\mathbf{S})$.
-/
theorem mulVec_relaxHessian_eq_gradRelaxObj [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (c : ℝ)
    (S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) (i : X ⊕ Y) (j : Y ⊕ X) :
    ∑ q : (X ⊕ Y) × (Y ⊕ X), relaxHessian X Y c (i, j) q * S q.1 q.2 =
      gradRelaxObj X Y c S i j := by
  have hU : ∀ b : Y ⊕ X, blockU X Y b j = blockU X Y j b := fun b ↦ by
    simpa using congrFun (congrFun (blockU_transpose X Y) j) b
  simp only [Fintype.sum_prod_type, relaxHessian_apply, gradRelaxObj_def, Matrix.smul_apply,
    Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, entrywisePow_apply, smul_eq_mul,
    hU]
  simp only [mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  have h1 :
      (∑ x : X ⊕ Y, ∑ y : Y ⊕ X,
        2 * (c ^ blockV X Y i x * c ^ (-blockU X Y j y)) * S x y) =
      ∑ y : Y ⊕ X, ∑ x : X ⊕ Y,
        2 * (c ^ blockV X Y i x * S x y * c ^ (-blockU X Y) y j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Matrix.neg_apply, hU y]
    ring
  have h2 :
      (∑ x : X ⊕ Y, ∑ y : Y ⊕ X,
        2 * (c ^ (-blockV X Y i x) * c ^ blockU X Y j y) * S x y) =
      ∑ y : Y ⊕ X, ∑ x : X ⊕ Y,
        2 * (c ^ (-blockV X Y) i x * S x y * c ^ blockU X Y j y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Matrix.neg_apply]
    ring
  have h3 :
      (∑ x : X ⊕ Y, ∑ y : Y ⊕ X,
        2 * (c ^ blockW X Y y i * c ^ (-blockW X Y j x)) * S x y) =
      ∑ y : Y ⊕ X, ∑ x : X ⊕ Y,
        2 * (c ^ (-blockW X Y) j x * S x y * c ^ blockW X Y y i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Matrix.neg_apply]
    ring
  have h4 :
      (∑ x : X ⊕ Y, ∑ y : Y ⊕ X,
        2 * (c ^ (-blockW X Y y i) * c ^ blockW X Y j x) * S x y) =
      ∑ y : Y ⊕ X, ∑ x : X ⊕ Y,
        2 * (c ^ blockW X Y j x * S x y * c ^ (-blockW X Y) y i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Matrix.neg_apply]
    ring
  rw [h1, h2, h3, h4]
  ring

/-- Quadratic form identity $\langle \mathbf{S}, \mathbf{H}\mathbf{S} \rangle =
2\sigma_c(\mathbf{S})$. -/
theorem quadForm_relaxHessian_eq_two_relaxObj [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (c : ℝ)
    (S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) :
    ∑ p : (X ⊕ Y) × (Y ⊕ X), ∑ q : (X ⊕ Y) × (Y ⊕ X),
      S p.1 p.2 * relaxHessian X Y c p q * S q.1 q.2 = 2 * relaxObj X Y c S := by
  have hrow : ∀ p : (X ⊕ Y) × (Y ⊕ X),
      (∑ q : (X ⊕ Y) × (Y ⊕ X), S p.1 p.2 * relaxHessian X Y c p q * S q.1 q.2) =
        S p.1 p.2 * gradRelaxObj X Y c S p.1 p.2 := by
    intro p
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [mulVec_relaxHessian_eq_gradRelaxObj]
  simp_rw [hrow]
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [← frobInner_def, relaxObj_eq_half_frobInner_grad]
  ring

private lemma blockV_diag_eq_zero [PseudoMetricSpace X] [PseudoMetricSpace Y] (i : X ⊕ Y) :
    blockV X Y i i = 0 := by
  cases i <;> simp

private lemma blockU_diag_eq_zero [PseudoMetricSpace X] [PseudoMetricSpace Y] (j : Y ⊕ X) :
    blockU X Y j j = 0 := by
  cases j <;> simp

/-- Trace identity $\mathrm{tr}(\mathbf{H}) = 8(n + m)^2$ for $c > 0$. -/
theorem trace_relaxHessian [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {c : ℝ} (hc : 0 < c) :
    (relaxHessian X Y c).trace = 8 * ((Fintype.card (X ⊕ Y) : ℝ) ^ 2) := by
  have h1 : ∀ a : ℝ, c ^ a * c ^ (-a) = 1 := fun a ↦ by
    rw [← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero]
  have h2 : ∀ a : ℝ, c ^ (-a) * c ^ a = 1 := fun a ↦ by
    rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero]
  simp only [Matrix.trace, Matrix.diag_apply, relaxHessian_apply, blockV_diag_eq_zero,
    blockU_diag_eq_zero, neg_zero, Real.rpow_zero, one_mul, h1, h2]
  norm_num [Finset.sum_const, Fintype.card_prod, Fintype.card_sum]
  ring

end Hessian

/-! ### 2. Positive/Negative Eigenvalue Sums, Variational Formula, and Asymptotics -/

section EigenvaluesAndNconv

variable {X : Type*} {Y : Type*}

/-- Sum of positive eigenvalues $\lambda^+ = \sum_i \max(\lambda_i, 0)$ of $\mathbf{H}$. -/
@[nolint defsWithUnderscore, expose]
noncomputable def posEigSum (X Y : Type*) [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [PseudoMetricSpace X] [PseudoMetricSpace Y] (c : ℝ) : ℝ :=
  ∑ r, max ((isHermitian_relaxHessian X Y c).eigenvalues r) 0

/-- Definitional formula for `posEigSum`. -/
theorem posEigSum_def (X Y : Type*) [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [PseudoMetricSpace X] [PseudoMetricSpace Y] (c : ℝ) :
    posEigSum X Y c = ∑ r, max ((isHermitian_relaxHessian X Y c).eigenvalues r) 0 :=
  rfl

/-- Nonnegativity of `posEigSum`. -/
theorem posEigSum_nonneg (X Y : Type*) [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [PseudoMetricSpace X] [PseudoMetricSpace Y] (c : ℝ) :
    0 ≤ posEigSum X Y c :=
  Finset.sum_nonneg fun _ _ ↦ le_max_right _ 0

/-- Sum of negative eigenvalue magnitudes $\lambda^- = \sum_i \max(-\lambda_i, 0)$ of
$\mathbf{H}$. -/
@[nolint defsWithUnderscore, expose]
noncomputable def negEigSum (X Y : Type*) [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [PseudoMetricSpace X] [PseudoMetricSpace Y] (c : ℝ) : ℝ :=
  ∑ r, max (-((isHermitian_relaxHessian X Y c).eigenvalues r)) 0

/-- Definitional formula for `negEigSum`. -/
theorem negEigSum_def (X Y : Type*) [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [PseudoMetricSpace X] [PseudoMetricSpace Y] (c : ℝ) :
    negEigSum X Y c = ∑ r, max (-((isHermitian_relaxHessian X Y c).eigenvalues r)) 0 :=
  rfl

/-- Nonnegativity of `negEigSum`. -/
theorem negEigSum_nonneg (X Y : Type*) [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [PseudoMetricSpace X] [PseudoMetricSpace Y] (c : ℝ) :
    0 ≤ negEigSum X Y c :=
  Finset.sum_nonneg fun _ _ ↦ le_max_right _ 0

/-- Normalized non-convexity measure $\mathrm{nconv}(\sigma_c) = \frac{\lambda^-}{\lambda^+ +
\lambda^-}$. -/
@[nolint defsWithUnderscore, expose]
noncomputable def nconv (X Y : Type*) [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [PseudoMetricSpace X] [PseudoMetricSpace Y] (c : ℝ) : ℝ :=
  negEigSum X Y c / (posEigSum X Y c + negEigSum X Y c)

/-- Definitional formula for `nconv`. -/
theorem nconv_def (X Y : Type*) [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [PseudoMetricSpace X] [PseudoMetricSpace Y] (c : ℝ) :
    nconv X Y c = negEigSum X Y c / (posEigSum X Y c + negEigSum X Y c) :=
  rfl

private lemma max_zero_sub_max_neg_zero (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]

private lemma max_zero_add_max_neg_zero (x : ℝ) : max x 0 + max (-x) 0 = |x| := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), add_zero, abs_of_nonneg hx]
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_add, abs_of_nonpos hx]

/-- Trace difference identity $\lambda^+ - \lambda^- = 8(n + m)^2$ for $c > 0$. -/
theorem posEigSum_sub_negEigSum [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {c : ℝ} (hc : 0 < c) :
    posEigSum X Y c - negEigSum X Y c = 8 * ((Fintype.card (X ⊕ Y) : ℝ) ^ 2) := by
  rw [posEigSum_def, negEigSum_def, ← Finset.sum_sub_distrib]
  simp_rw [max_zero_sub_max_neg_zero]
  have htr := (isHermitian_relaxHessian X Y c).trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id_eq] at htr
  rw [← htr, trace_relaxHessian hc]

/-- Nuclear norm identity $\lambda^+ + \lambda^- = \|\mathbf{H}\|_*$. -/
theorem posEigSum_add_negEigSum_eq_nuclearNorm [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [PseudoMetricSpace X] [PseudoMetricSpace Y] (c : ℝ) :
    posEigSum X Y c + negEigSum X Y c = Matrix.nuclearNorm (relaxHessian X Y c) := by
  rw [posEigSum_def, negEigSum_def, ← Finset.sum_add_distrib]
  simp_rw [max_zero_add_max_neg_zero]
  let hH := isHermitian_relaxHessian X Y c
  let U : Matrix ((X ⊕ Y) × (Y ⊕ X)) ((X ⊕ Y) × (Y ⊕ X)) ℝ := hH.eigenvectorUnitary
  have hU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : relaxHessian X Y c = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.comp_def,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hH.spectral_theorem
  conv_rhs => rw [hspec]
  rw [Matrix.nuclearNorm_mul_transpose_of_transpose_mul_self hU,
    Matrix.nuclearNorm_mul_left_of_transpose_mul_self hU, Matrix.nuclearNorm_diagonal]

/-- Variational nuclear-norm distance formula (Davydov et al. / Section 3.3):
$$\inf_{\mathbf{M} \in \mathcal{M}^+} \frac{\|\mathbf{H} - \mathbf{M}\|_*}{\|\mathbf{H}\|_*}
= \mathrm{nconv}(\sigma_c).$$ -/
theorem sInf_nuclearNorm_sub_posSemidef_div_eq_nconv [Fintype X] [Fintype Y] [Nonempty X]
    [DecidableEq X] [DecidableEq Y] [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {c : ℝ} (hc : 0 < c) :
    sInf {r : ℝ | ∃ M : Matrix ((X ⊕ Y) × (Y ⊕ X)) ((X ⊕ Y) × (Y ⊕ X)) ℝ,
      M.PosSemidef ∧
      r = Matrix.nuclearNorm (relaxHessian X Y c - M) / Matrix.nuclearNorm (relaxHessian X Y c)} =
      nconv X Y c := by
  classical
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  let hH := isHermitian_relaxHessian X Y c
  obtain ⟨ev, hev_eq⟩ : ∃ ev : (X ⊕ Y) × (Y ⊕ X) → ℝ, ev = hH.eigenvalues := ⟨_, rfl⟩
  let U : Matrix ((X ⊕ Y) × (Y ⊕ X)) ((X ⊕ Y) × (Y ⊕ X)) ℝ := hH.eigenvectorUnitary
  have hU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : relaxHessian X Y c = U * Matrix.diagonal ev * Uᵀ := by
    simpa [U, hev_eq, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.comp_def,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hH.spectral_theorem
  have hnn_eq : Matrix.nuclearNorm (relaxHessian X Y c) = posEigSum X Y c + negEigSum X Y c :=
    (posEigSum_add_negEigSum_eq_nuclearNorm c).symm
  have hnn_pos : 0 < Matrix.nuclearNorm (relaxHessian X Y c) := by
    have hN : (0 : ℝ) < Fintype.card (X ⊕ Y) := Nat.cast_pos.mpr Fintype.card_pos
    have hdiff := posEigSum_sub_negEigSum (X := X) (Y := Y) hc
    have hneg := negEigSum_nonneg X Y c
    rw [hnn_eq]
    nlinarith
  let S_set := {r : ℝ | ∃ M : Matrix ((X ⊕ Y) × (Y ⊕ X)) ((X ⊕ Y) × (Y ⊕ X)) ℝ,
    M.PosSemidef ∧
    r = Matrix.nuclearNorm (relaxHessian X Y c - M) / Matrix.nuclearNorm (relaxHessian X Y c)}
  have hmem : nconv X Y c ∈ S_set := by
    let M₀ := U * Matrix.diagonal (fun r ↦ max (ev r) 0) * Uᵀ
    refine ⟨M₀, ?_, ?_⟩
    · have hdiag : (Matrix.diagonal (fun r ↦ max (ev r) 0)).PosSemidef :=
        Matrix.PosSemidef.diagonal fun _ ↦ le_max_right _ 0
      simpa [M₀, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hdiag.mul_mul_conjTranspose_same U
    · have hsub : relaxHessian X Y c - M₀ =
          U * Matrix.diagonal (fun r ↦ ev r - max (ev r) 0) * Uᵀ := by
        rw [hspec]
        dsimp [M₀]
        rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
      have hnn_sub : Matrix.nuclearNorm (relaxHessian X Y c - M₀) = negEigSum X Y c := by
        rw [hsub, Matrix.nuclearNorm_mul_transpose_of_transpose_mul_self hU,
          Matrix.nuclearNorm_mul_left_of_transpose_mul_self hU, Matrix.nuclearNorm_diagonal,
          negEigSum_def, ← hev_eq]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rcases le_total 0 (ev r) with hr | hr
        · simp [max_eq_left hr, max_eq_right (neg_nonpos.mpr hr)]
        · rw [max_eq_right hr, sub_zero, abs_of_nonpos hr, max_eq_left (neg_nonneg.mpr hr)]
      rw [nconv_def, hnn_eq, hnn_sub]
  refine le_antisymm
    (csInf_le ⟨0, (by
      rintro _ ⟨M, _, rfl⟩
      exact div_nonneg (Matrix.nuclearNorm_nonneg _) hnn_pos.le)⟩ hmem)
    (le_csInf ⟨nconv X Y c, hmem⟩ ?_)
  rintro _ ⟨M, hM, rfl⟩
  rw [nconv_def, ← hnn_eq]
  refine div_le_div_of_nonneg_right ?_ hnn_pos.le
  let NegIdx := {r : (X ⊕ Y) × (Y ⊕ X) // ev r < 0}
  let Q : Matrix ((X ⊕ Y) × (Y ⊕ X)) NegIdx ℝ := Matrix.of fun p r ↦ U p r.1
  have hQ : Qᵀ * Q = 1 := by
    ext a b
    have hab := congrFun (congrFun hU a.1) b.1
    simpa [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ← Subtype.ext_iff] using
      hab
  let V : Matrix ((X ⊕ Y) × (Y ⊕ X)) ((X ⊕ Y) × (Y ⊕ X)) ℝ := -(Q * Qᵀ)
  open scoped Matrix.Norms.L2Operator in
  have hV_norm : ‖V‖ ≤ 1 := by
    rw [norm_neg]
    exact Matrix.l2_opNorm_mul_transpose_le_one_of_transpose_mul_self hQ hQ
  have htr_H : (Vᵀ * relaxHessian X Y c).trace = negEigSum X Y c := by
    have hV_tr : Vᵀ = -(Q * Qᵀ) := by
      simp [V, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hV_tr, hspec, Matrix.neg_mul, Matrix.trace_neg,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm (Q * Qᵀ * U * Matrix.diagonal ev) Uᵀ,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have hQU : Qᵀ * U = Matrix.of fun a r ↦ if a.1 = r then (1 : ℝ) else 0 := by
      ext a r
      have har := congrFun (congrFun hU a.1) r
      simpa [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using har
    have hUQ : Uᵀ * Q = Matrix.of fun r b ↦ if r = b.1 then (1 : ℝ) else 0 := by
      ext r b
      have hrb := congrFun (congrFun hU r) b.1
      simpa [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hrb
    rw [hUQ, Matrix.mul_assoc (Matrix.of fun r (b : NegIdx) ↦ if r = b.1 then (1 : ℝ) else 0),
      hQU]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, negEigSum_def, ← hev_eq]
    simp only [Finset.sum_mul, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_neg_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    have hrhs : (∑ x, max (-ev x) 0) =
        ∑ x ∈ Finset.univ.filter (fun x ↦ ev x < 0), -ev x := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs with hx
      · exact max_eq_left (neg_nonneg.mpr hx.le)
      · exact max_eq_right (neg_nonpos.mpr (not_lt.mp hx))
    rw [hrhs, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (M := ℝ) (s := Finset.univ)
      (t := Finset.univ.filter fun x ↦ ev x < 0)
      (fun (a : NegIdx) _ ↦ a.1)
      (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun r hr ↦ ⟨⟨r, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have htr_M : (Vᵀ * M).trace ≤ 0 := by
    have hV_tr : Vᵀ = -(Q * Qᵀ) := by
      simp [V, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hV_tr, Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc Q, Matrix.trace_mul_comm Q]
    have hpsd : (Qᵀ * M * Q).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hM.conjTranspose_mul_mul_same Q
    have htr_nonneg : 0 ≤ (Qᵀ * M * Q).trace := by
      simpa [Matrix.trace, Matrix.diag_apply] using
        Finset.sum_nonneg fun a _ ↦ hpsd.diag_nonneg
    linarith
  have htr_sub : negEigSum X Y c ≤ (Vᵀ * (relaxHessian X Y c - M)).trace := by
    rw [Matrix.mul_sub, Matrix.trace_sub, htr_H]
    linarith
  open scoped Matrix.Norms.L2Operator in
  calc negEigSum X Y c
      ≤ (Vᵀ * (relaxHessian X Y c - M)).trace := htr_sub
    _ ≤ |(Vᵀ * (relaxHessian X Y c - M)).trace| := le_abs_self _
    _ ≤ ‖V‖ * Matrix.nuclearNorm (relaxHessian X Y c - M) :=
        Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm V _
    _ ≤ 1 * Matrix.nuclearNorm (relaxHessian X Y c - M) :=
        mul_le_mul_of_nonneg_right hV_norm (Matrix.nuclearNorm_nonneg _)
    _ = Matrix.nuclearNorm (relaxHessian X Y c - M) := one_mul _

/-- Expression for $\mathrm{nconv}(\sigma_c)$ in terms of $\lambda^+$. -/
theorem nconv_eq_posEigSum [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {c : ℝ} (hc : 0 < c) :
    nconv X Y c =
      (posEigSum X Y c - 8 * ((Fintype.card (X ⊕ Y) : ℝ) ^ 2)) /
        (2 * posEigSum X Y c - 8 * ((Fintype.card (X ⊕ Y) : ℝ) ^ 2)) := by
  have hdiff := posEigSum_sub_negEigSum (X := X) (Y := Y) hc
  have hneg : negEigSum X Y c = posEigSum X Y c - 8 * ((Fintype.card (X ⊕ Y) : ℝ) ^ 2) := by
    linarith
  rw [nconv_def, hneg]
  ring

/-- Expression for $\mathrm{nconv}(\sigma_c)$ in terms of $\lambda^-$. -/
theorem nconv_eq_negEigSum [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {c : ℝ} (hc : 0 < c) :
    nconv X Y c =
      negEigSum X Y c / (2 * negEigSum X Y c + 8 * ((Fintype.card (X ⊕ Y) : ℝ) ^ 2)) := by
  have hdiff := posEigSum_sub_negEigSum (X := X) (Y := Y) hc
  have hpos : posEigSum X Y c = negEigSum X Y c + 8 * ((Fintype.card (X ⊕ Y) : ℝ) ^ 2) := by
    linarith
  rw [nconv_def, hpos]
  ring

/-- Bounds $\mathrm{nconv}(\sigma_c) \in [0, 1/2)$ whenever $X$ is nonempty and $c > 0$. -/
theorem nconv_mem_Ico [Fintype X] [Fintype Y] [Nonempty X]
    [DecidableEq X] [DecidableEq Y] [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {c : ℝ} (hc : 0 < c) :
    nconv X Y c ∈ Set.Ico (0 : ℝ) (1 / 2) := by
  have hN : (0 : ℝ) < Fintype.card (X ⊕ Y) := Nat.cast_pos.mpr Fintype.card_pos
  have hdiff := posEigSum_sub_negEigSum (X := X) (Y := Y) hc
  have hneg := negEigSum_nonneg X Y c
  have hsum_pos : 0 < posEigSum X Y c + negEigSum X Y c := by nlinarith
  rw [nconv_def]
  refine ⟨div_nonneg hneg hsum_pos.le, ?_⟩
  rw [div_lt_div_iff₀ hsum_pos zero_lt_two]
  nlinarith

/-- Convexity characterization: for $X \neq \emptyset$ and $c > 0$, $\mathrm{nconv}(\sigma_c) = 0$
if and only if the Hessian $\mathbf{H}$ is positive semidefinite. -/
theorem nconv_eq_zero_iff_posSemidef [Fintype X] [Fintype Y] [Nonempty X]
    [DecidableEq X] [DecidableEq Y] [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {c : ℝ} (hc : 0 < c) :
    nconv X Y c = 0 ↔ (relaxHessian X Y c).PosSemidef := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  have hN : (0 : ℝ) < Fintype.card (X ⊕ Y) := Nat.cast_pos.mpr Fintype.card_pos
  have hdiff := posEigSum_sub_negEigSum (X := X) (Y := Y) hc
  have hneg_nn := negEigSum_nonneg X Y c
  have hsum_pos : 0 < posEigSum X Y c + negEigSum X Y c := by nlinarith
  let hH := isHermitian_relaxHessian X Y c
  constructor
  · intro hnconv
    rw [nconv_def, div_eq_zero_iff] at hnconv
    have hneg0 : negEigSum X Y c = 0 := hnconv.resolve_right hsum_pos.ne'
    let ev : (X ⊕ Y) × (Y ⊕ X) → ℝ := hH.eigenvalues
    have heig_nn : ∀ r, 0 ≤ ev r := by
      intro r
      have hterm : max (-(ev r)) 0 = 0 := by
        have hle := Finset.single_le_sum (fun i _ ↦ le_max_right (-(ev i)) 0)
          (Finset.mem_univ r)
        rw [← negEigSum_def, hneg0] at hle
        exact le_antisymm hle (le_max_right _ 0)
      by_contra hlt
      push Not at hlt
      rw [max_eq_left (neg_nonneg.mpr hlt.le)] at hterm
      linarith
    let U : Matrix ((X ⊕ Y) × (Y ⊕ X)) ((X ⊕ Y) × (Y ⊕ X)) ℝ := hH.eigenvectorUnitary
    have hspec : relaxHessian X Y c = U * Matrix.diagonal ev * Uᵀ := by
      simpa [U, ev, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.comp_def,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hH.spectral_theorem
    clear_value ev
    rw [hspec]
    have hdiag : (Matrix.diagonal ev).PosSemidef :=
      Matrix.PosSemidef.diagonal heig_nn
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hdiag.mul_mul_conjTranspose_same U
  · intro hpsd
    have hneg0 : negEigSum X Y c = 0 := by
      rw [negEigSum_def]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have heig_nn : 0 ≤ hH.eigenvalues r := hpsd.eigenvalues_nonneg r
      exact max_eq_right (neg_nonpos.mpr heig_nn)
    rw [nconv_def, hneg0, zero_div]

/-- At $c = 1$, the Hessian is positive semidefinite and $\mathrm{nconv}(\sigma_1) = 0$. -/
theorem nconv_one_eq_zero [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    nconv X Y 1 = 0 := by
  let hH := isHermitian_relaxHessian X Y 1
  have heig_nonneg : ∀ r, 0 ≤ hH.eigenvalues r := by
    intro r
    let v : EuclideanSpace ℝ ((X ⊕ Y) × (Y ⊕ X)) := hH.eigenvectorBasis r
    have hinner :
        ⟪v, (relaxHessian X Y 1).toEuclideanLin v⟫_ℝ = hH.eigenvalues r := by
      dsimp [v]
      rw [hH.toEuclideanLin_eigenvectorBasis, inner_smul_right,
        real_inner_self_eq_norm_sq, hH.eigenvectorBasis.orthonormal.1 r, one_pow, mul_one]
      simp
    have hquad :
        ⟪v, (relaxHessian X Y 1).toEuclideanLin v⟫_ℝ = 8 * (∑ p, v.ofLp p) ^ 2 := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, relaxHessian_apply, Real.one_rpow, mul_one]
      have h8 : (2 : ℝ) * (1 + 1 + 1 + 1) = 8 := by norm_num
      simp only [h8, ← Finset.mul_sum]
      ring
    rw [← hinner, hquad]
    positivity
  have hneg : negEigSum X Y 1 = 0 := by
    rw [negEigSum_def]
    exact Finset.sum_eq_zero fun r _ ↦ max_eq_right (neg_nonpos.mpr (heig_nonneg r))
  rw [nconv_def, hneg, zero_div]

private lemma sum_mul_sum_eq_quad {α β γ δ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] (f : α → γ → ℝ) (g : β → δ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a c * g b d) =
      (∑ a : α, ∑ c : γ, f a c) * (∑ b : β, ∑ d : δ, g b d) := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext b
    rw [Finset.sum_comm]
    arg 2
    ext c
    rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext b
    rw [Finset.sum_comm]
    arg 2
    ext d
    rw [Finset.sum_comm]

private lemma sum_relaxHessian_eq [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {c : ℝ} (hc : 0 < c) :
    (∑ p : (X ⊕ Y) × (Y ⊕ X), ∑ q : (X ⊕ Y) × (Y ⊕ X), relaxHessian X Y c p q) =
      8 * entrywiseOneNorm (entrywisePow c (blockW X Y)) *
        entrywiseOneNorm (entrywisePow c (-blockW X Y)) := by
  have hpos_pow1 :
      entrywiseOneNorm (entrywisePow c (blockW X Y)) = ∑ a, ∑ b, c ^ blockW X Y a b := by
    simp only [entrywiseOneNorm_def, entrywisePow_apply]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    exact abs_of_pos (Real.rpow_pos_of_pos hc _)
  have hpos_pow2 :
      entrywiseOneNorm (entrywisePow c (-blockW X Y)) = ∑ a, ∑ b, c ^ (-blockW X Y a b) := by
    simp only [entrywiseOneNorm_def, entrywisePow_apply, Matrix.neg_apply]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    exact abs_of_pos (Real.rpow_pos_of_pos hc _)
  rw [hpos_pow1, hpos_pow2]
  have hV_eq_W : (∑ p₁ : X ⊕ Y, ∑ q₁ : X ⊕ Y, c ^ blockV X Y p₁ q₁) =
      ∑ y : Y ⊕ X, ∑ x : X ⊕ Y, c ^ blockW X Y y x := by
    simp only [Fintype.sum_sum_type, blockV_inl_inl, blockV_inl_inr, blockV_inr_inl,
      blockV_inr_inr, blockW_inl_inl, blockW_inl_inr, blockW_inr_inl, blockW_inr_inr,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hnegV_eq_negW : (∑ p₁ : X ⊕ Y, ∑ q₁ : X ⊕ Y, c ^ (-blockV X Y p₁ q₁)) =
      ∑ y : Y ⊕ X, ∑ x : X ⊕ Y, c ^ (-blockW X Y y x) := by
    simp only [Fintype.sum_sum_type, blockV_inl_inl, blockV_inl_inr,
      blockV_inr_inl, blockV_inr_inr, blockW_inl_inl, blockW_inl_inr, blockW_inr_inl,
      blockW_inr_inr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hU_eq_W : (∑ p₂ : Y ⊕ X, ∑ q₂ : Y ⊕ X, c ^ blockU X Y p₂ q₂) =
      ∑ y : Y ⊕ X, ∑ x : X ⊕ Y, c ^ blockW X Y y x := by
    simp only [Fintype.sum_sum_type, blockU_inl_inl, blockU_inl_inr, blockU_inr_inl,
      blockU_inr_inr, blockW_inl_inl, blockW_inl_inr, blockW_inr_inl, blockW_inr_inr,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_add_distrib]
    ring
  have hnegU_eq_negW : (∑ p₂ : Y ⊕ X, ∑ q₂ : Y ⊕ X, c ^ (-blockU X Y p₂ q₂)) =
      ∑ y : Y ⊕ X, ∑ x : X ⊕ Y, c ^ (-blockW X Y y x) := by
    simp only [Fintype.sum_sum_type, blockU_inl_inl, blockU_inl_inr,
      blockU_inr_inl, blockU_inr_inr, blockW_inl_inl, blockW_inl_inr, blockW_inr_inl,
      blockW_inr_inr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_add_distrib]
    ring
  have hpull2 : ∀ f : (X ⊕ Y) → (Y ⊕ X) → (X ⊕ Y) → (Y ⊕ X) → ℝ,
      (∑ p₁, ∑ p₂, ∑ q₁, ∑ q₂, 2 * f p₁ p₂ q₁ q₂) =
        2 * ∑ p₁, ∑ p₂, ∑ q₁, ∑ q₂, f p₁ p₂ q₁ q₂ := fun f ↦ by
    simp only [← Finset.mul_sum]
  simp only [Fintype.sum_prod_type, relaxHessian_apply, mul_add, Finset.sum_add_distrib]
  rw [hpull2, hpull2, hpull2, hpull2]
  have ht1 :
      (∑ p₁ : X ⊕ Y, ∑ p₂ : Y ⊕ X, ∑ q₁ : X ⊕ Y, ∑ q₂ : Y ⊕ X,
        c ^ blockV X Y p₁ q₁ * c ^ (-blockU X Y p₂ q₂)) =
      (∑ p₁ : X ⊕ Y, ∑ q₁ : X ⊕ Y, c ^ blockV X Y p₁ q₁) *
        (∑ p₂ : Y ⊕ X, ∑ q₂ : Y ⊕ X, c ^ (-blockU X Y p₂ q₂)) :=
    sum_mul_sum_eq_quad (fun p₁ q₁ ↦ c ^ blockV X Y p₁ q₁) (fun p₂ q₂ ↦ c ^ (-blockU X Y p₂ q₂))
  have ht2 :
      (∑ p₁ : X ⊕ Y, ∑ p₂ : Y ⊕ X, ∑ q₁ : X ⊕ Y, ∑ q₂ : Y ⊕ X,
        c ^ (-blockV X Y p₁ q₁) * c ^ blockU X Y p₂ q₂) =
      (∑ p₁ : X ⊕ Y, ∑ q₁ : X ⊕ Y, c ^ (-blockV X Y p₁ q₁)) *
        (∑ p₂ : Y ⊕ X, ∑ q₂ : Y ⊕ X, c ^ blockU X Y p₂ q₂) :=
    sum_mul_sum_eq_quad (fun p₁ q₁ ↦ c ^ (-blockV X Y p₁ q₁)) (fun p₂ q₂ ↦ c ^ blockU X Y p₂ q₂)
  have ht3 :
      (∑ p₁ : X ⊕ Y, ∑ p₂ : Y ⊕ X, ∑ q₁ : X ⊕ Y, ∑ q₂ : Y ⊕ X,
        c ^ blockW X Y q₂ p₁ * c ^ (-blockW X Y p₂ q₁)) =
      (∑ q₂ : Y ⊕ X, ∑ p₁ : X ⊕ Y, c ^ blockW X Y q₂ p₁) *
        (∑ p₂ : Y ⊕ X, ∑ q₁ : X ⊕ Y, c ^ (-blockW X Y p₂ q₁)) := by
    have h := sum_mul_sum_eq_quad
      (fun p₁ q₂ ↦ c ^ blockW X Y q₂ p₁) (fun p₂ q₁ ↦ c ^ (-blockW X Y p₂ q₁))
    conv_rhs at h => arg 1; rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext p₁
      arg 2
      ext p₂
      rw [Finset.sum_comm]
    exact h
  have ht4 :
      (∑ p₁ : X ⊕ Y, ∑ p₂ : Y ⊕ X, ∑ q₁ : X ⊕ Y, ∑ q₂ : Y ⊕ X,
        c ^ (-blockW X Y q₂ p₁) * c ^ blockW X Y p₂ q₁) =
      (∑ q₂ : Y ⊕ X, ∑ p₁ : X ⊕ Y, c ^ (-blockW X Y q₂ p₁)) *
        (∑ p₂ : Y ⊕ X, ∑ q₁ : X ⊕ Y, c ^ blockW X Y p₂ q₁) := by
    have h := sum_mul_sum_eq_quad
      (fun p₁ q₂ ↦ c ^ (-blockW X Y q₂ p₁)) (fun p₂ q₁ ↦ c ^ blockW X Y p₂ q₁)
    conv_rhs at h => arg 1; rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext p₁
      arg 2
      ext p₂
      rw [Finset.sum_comm]
    exact h
  rw [ht1, ht2, ht3, ht4, hV_eq_W, hnegV_eq_negW, hU_eq_W, hnegU_eq_negW]
  ring

/-- Rayleigh-quotient / Courant--Fischer lower bound on the dominant eigenvalue of $\mathbf{H}$.
-/
theorem exists_eigenvalue_ge_rayleigh [Fintype X] [Fintype Y] [Nonempty X]
    [DecidableEq X] [DecidableEq Y] [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {c : ℝ} (hc : 0 < c) :
    ∃ r₀,
      8 / ((Fintype.card (X ⊕ Y) : ℝ) ^ 2) *
        entrywiseOneNorm (entrywisePow c (blockW X Y)) *
        entrywiseOneNorm (entrywisePow c (-blockW X Y)) ≤
          (isHermitian_relaxHessian X Y c).eigenvalues r₀ := by
  let hH := isHermitian_relaxHessian X Y c
  let e : EuclideanSpace ℝ ((X ⊕ Y) × (Y ⊕ X)) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let coef : (X ⊕ Y) × (Y ⊕ X) → ℝ := fun r ↦ (hH.eigenvectorBasis.repr e).ofLp r
  have he_repr : e = ∑ r, coef r • hH.eigenvectorBasis r :=
    (hH.eigenvectorBasis.sum_repr e).symm
  have hnorm_e : ∑ r, ‖coef r‖ ^ 2 = (Fintype.card (X ⊕ Y) : ℝ) ^ 2 := by
    have hparseval : ‖e‖ ^ 2 = ∑ r, ‖coef r‖ ^ 2 := by
      have h1 : ⟪e, e⟫_ℝ = ∑ r, ‖coef r‖ ^ 2 := by
        conv_lhs => rw [he_repr]
        rw [hH.eigenvectorBasis.orthonormal.inner_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp [Real.norm_eq_abs, sq]
      rwa [real_inner_self_eq_norm_sq] at h1
    have he_sq : ‖e‖ ^ 2 = (Fintype.card (X ⊕ Y) : ℝ) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp [e, Fintype.card_prod, Fintype.card_sum]
      ring
    linarith
  have hquad_spec :
      ⟪e, (relaxHessian X Y c).toEuclideanLin e⟫_ℝ = ∑ r, hH.eigenvalues r * ‖coef r‖ ^ 2 := by
    conv_lhs => rw [he_repr]
    simpa using hH.inner_toEuclideanLin_sum_smul_eigenvectorBasis coef
  have hquad_sum :
      ⟪e, (relaxHessian X Y c).toEuclideanLin e⟫_ℝ =
        8 * entrywiseOneNorm (entrywisePow c (blockW X Y)) *
          entrywiseOneNorm (entrywisePow c (-blockW X Y)) := by
    rw [PiLp.inner_apply]
    simp only [e, RCLike.inner_apply, conj_trivial, WithLp.ofLp_toLp,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_one]
    exact sum_relaxHessian_eq hc
  by_contra! hlt
  have hN_pos : (0 : ℝ) < (Fintype.card (X ⊕ Y) : ℝ) ^ 2 := by
    have : (0 : ℝ) < Fintype.card (X ⊕ Y) := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  let B := 8 / ((Fintype.card (X ⊕ Y) : ℝ) ^ 2) *
    entrywiseOneNorm (entrywisePow c (blockW X Y)) *
    entrywiseOneNorm (entrywisePow c (-blockW X Y))
  have hsum_le : ∑ r, hH.eigenvalues r * ‖coef r‖ ^ 2 ≤ ∑ r, B * ‖coef r‖ ^ 2 :=
    Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (hlt r).le (sq_nonneg _)
  have hstrict :
      ∃ r, hH.eigenvalues r * ‖coef r‖ ^ 2 < B * ‖coef r‖ ^ 2 := by
    have hex : ∃ r, ‖coef r‖ ^ 2 ≠ 0 := by
      by_contra! hall
      have : ∑ r, ‖coef r‖ ^ 2 = 0 := Finset.sum_eq_zero fun r _ ↦ hall r
      linarith
    obtain ⟨r, hr⟩ := hex
    have hr_pos : 0 < ‖coef r‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) hr.symm
    exact ⟨r, mul_lt_mul_of_pos_right (hlt r) hr_pos⟩
  obtain ⟨r₁, hr₁⟩ := hstrict
  have hsum_lt : ∑ r, hH.eigenvalues r * ‖coef r‖ ^ 2 < ∑ r, B * ‖coef r‖ ^ 2 :=
    Finset.sum_lt_sum (fun r _ ↦ mul_le_mul_of_nonneg_right (hlt r).le (sq_nonneg _))
      ⟨r₁, Finset.mem_univ r₁, hr₁⟩
  rw [← Finset.mul_sum, hnorm_e] at hsum_lt
  have hB_eq : B * (Fintype.card (X ⊕ Y) : ℝ) ^ 2 =
      8 * entrywiseOneNorm (entrywisePow c (blockW X Y)) *
        entrywiseOneNorm (entrywisePow c (-blockW X Y)) := by
    dsimp [B]
    field_simp [hN_pos.ne']
  linarith

/-- Divergence of $\lambda^+(\sigma_c) \to +\infty$ as $c \to +\infty$ whenever
$\max\{\mathrm{diam}(X), \mathrm{diam}(Y)\} > 0$. -/
theorem tendsto_posEigSum_atTop [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [DecidableEq X] [DecidableEq Y] [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (hdmax : 0 < max (Metric.diam (Set.univ : Set X)) (Metric.diam (Set.univ : Set Y))) :
    Tendsto (posEigSum X Y) atTop atTop := by
  obtain ⟨i₀, j₀, hd₀_pos⟩ : ∃ (i₀ : Y ⊕ X) (j₀ : X ⊕ Y), 0 < blockW X Y i₀ j₀ := by
    rcases lt_max_iff.mp hdmax with hdX | hdY
    · have hex : ∃ x₁ x₂ : X, 0 < dist x₁ x₂ := by
        by_contra! hall
        linarith [Metric.diam_le_of_forall_dist_le (s := (Set.univ : Set X)) le_rfl
          (fun x₁ _ x₂ _ ↦ hall x₁ x₂)]
      obtain ⟨x₁, x₂, hx⟩ := hex
      exact ⟨Sum.inr x₁, Sum.inl x₂, by simpa [blockW_inr_inl] using hx⟩
    · have hex : ∃ y₁ y₂ : Y, 0 < dist y₁ y₂ := by
        by_contra! hall
        linarith [Metric.diam_le_of_forall_dist_le (s := (Set.univ : Set Y)) le_rfl
          (fun y₁ _ y₂ _ ↦ hall y₁ y₂)]
      obtain ⟨y₁, y₂, hy⟩ := hex
      exact ⟨Sum.inl y₁, Sum.inr y₂, by simpa [blockW_inl_inr] using hy⟩
  let d₀ := blockW X Y i₀ j₀
  let N : ℝ := Fintype.card (X ⊕ Y)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hbound : ∀ᶠ c : ℝ in atTop,
      (8 / N ^ 2) * c ^ d₀ ≤ posEigSum X Y c := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc
    have hc_pos : 0 < c := zero_lt_one.trans_le hc
    obtain ⟨r₀, hr₀⟩ := exists_eigenvalue_ge_rayleigh (X := X) (Y := Y) hc_pos
    have hle_pos : (isHermitian_relaxHessian X Y c).eigenvalues r₀ ≤ posEigSum X Y c := by
      refine (le_max_left _ 0).trans ?_
      rw [posEigSum_def]
      exact Finset.single_le_sum (fun r _ ↦ le_max_right _ 0) (Finset.mem_univ r₀)
    have hW1 : c ^ d₀ ≤ entrywiseOneNorm (entrywisePow c (blockW X Y)) := by
      rw [entrywiseOneNorm_def]
      have hterm := Finset.single_le_sum (s := Finset.univ)
        (fun j _ ↦ abs_nonneg (entrywisePow c (blockW X Y) i₀ j)) (Finset.mem_univ j₀)
      have hrow := Finset.single_le_sum (s := Finset.univ)
        (f := fun i : Y ⊕ X ↦ ∑ j : X ⊕ Y, |entrywisePow c (blockW X Y) i j|)
        (fun i _ ↦ Finset.sum_nonneg fun (j : X ⊕ Y) _ ↦
          abs_nonneg (entrywisePow c (blockW X Y) i j))
        (Finset.mem_univ i₀)
      have habs : |entrywisePow c (blockW X Y) i₀ j₀| = c ^ d₀ := by
        rw [entrywisePow_apply, abs_of_pos (Real.rpow_pos_of_pos hc_pos _)]
      linarith
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    have hW2 : 1 ≤ entrywiseOneNorm (entrywisePow c (-blockW X Y)) := by
      rw [entrywiseOneNorm_def]
      have hterm := Finset.single_le_sum (s := Finset.univ)
        (fun j _ ↦ abs_nonneg (entrywisePow c (-blockW X Y) (Sum.inl y₀) j))
        (Finset.mem_univ (Sum.inl x₀))
      have hrow := Finset.single_le_sum (s := Finset.univ)
        (f := fun i : Y ⊕ X ↦ ∑ j : X ⊕ Y, |entrywisePow c (-blockW X Y) i j|)
        (fun i _ ↦ Finset.sum_nonneg fun (j : X ⊕ Y) _ ↦
          abs_nonneg (entrywisePow c (-blockW X Y) i j))
        (Finset.mem_univ (Sum.inl y₀))
      have habs : |entrywisePow c (-blockW X Y) (Sum.inl y₀) (Sum.inl x₀)| = 1 := by
        simp [entrywisePow_apply, blockW_inl_inl]
      linarith
    have hmul : (8 / N ^ 2) * c ^ d₀ ≤
        8 / N ^ 2 * entrywiseOneNorm (entrywisePow c (blockW X Y)) *
          entrywiseOneNorm (entrywisePow c (-blockW X Y)) := by
      have h1 : (8 / N ^ 2) * c ^ d₀ ≤
          8 / N ^ 2 * entrywiseOneNorm (entrywisePow c (blockW X Y)) :=
        mul_le_mul_of_nonneg_left hW1 (by positivity)
      have h2 : 8 / N ^ 2 * entrywiseOneNorm (entrywisePow c (blockW X Y)) ≤
          8 / N ^ 2 * entrywiseOneNorm (entrywisePow c (blockW X Y)) *
            entrywiseOneNorm (entrywisePow c (-blockW X Y)) :=
        le_mul_of_one_le_right (mul_nonneg (by positivity) (entrywiseOneNorm_nonneg _)) hW2
      linarith
    exact hmul.trans (hr₀.trans hle_pos)
  exact tendsto_atTop_mono' atTop hbound
    ((tendsto_rpow_atTop hd₀_pos).const_mul_atTop (by positivity))

/-- Asymptotic non-convexity limit: $\lim_{c \to \infty} \mathrm{nconv}(\sigma_c) = 1 / 2$
whenever $\max\{\mathrm{diam}(X), \mathrm{diam}(Y)\} > 0$. -/
theorem tendsto_nconv_atTop [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [DecidableEq X] [DecidableEq Y] [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (hdmax : 0 < max (Metric.diam (Set.univ : Set X)) (Metric.diam (Set.univ : Set Y))) :
    Tendsto (nconv X Y) atTop (nhds (1 / 2)) := by
  let C : ℝ := 8 * ((Fintype.card (X ⊕ Y) : ℝ) ^ 2)
  have hpos_lim := tendsto_posEigSum_atTop (X := X) (Y := Y) hdmax
  have heq : ∀ᶠ c : ℝ in atTop,
      nconv X Y c = (1 - C / posEigSum X Y c) / (2 - C / posEigSum X Y c) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hpos_lim.eventually_gt_atTop 0] with c hc hpos
    rw [nconv_eq_posEigSum (X := X) (Y := Y) hc]
    dsimp [C]
    field_simp [hpos.ne']
  have hdiv0 : Tendsto (fun c : ℝ ↦ C / posEigSum X Y c) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hpos_lim
  have hnum : Tendsto (fun c : ℝ ↦ 1 - C / posEigSum X Y c) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hdiv0
  have hden : Tendsto (fun c : ℝ ↦ 2 - C / posEigSum X Y c) atTop (nhds 2) := by
    simpa using tendsto_const_nhds.sub hdiv0
  exact (hnum.div hden two_ne_zero).congr' (heq.mono fun _ h ↦ h.symm)

/-- Sum of squared eigenvalues equals $\|\mathbf{H}\|_2^2$. -/
theorem sum_eigenvalues_sq_eq [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (c : ℝ) :
    ∑ r, ((isHermitian_relaxHessian X Y c).eigenvalues r) ^ 2 =
      entrywiseFrobNormSq (relaxHessian X Y c) := by
  have htr := (isHermitian_relaxHessian X Y c).trace_pow_eq_sum_eigenvalues_pow 2
  simp only [RCLike.ofReal_real_eq_id, id_eq] at htr
  rw [← htr, sq, entrywiseFrobNormSq_def]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  have hsymm : relaxHessian X Y c q p = relaxHessian X Y c p q := by
    simpa using congrFun (congrFun (isHermitian_relaxHessian X Y c) p) q
  rw [hsymm, sq]

end EigenvaluesAndNconv

end Papers.arxiv_2307_13660

end
