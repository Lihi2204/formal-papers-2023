module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian Eamaz, Farhang Yeganegi, Deanna
   Needell, Mojtaba Soltanalian, "One-Bit Quadratic Compressed Sensing: From Sample Abundance to
   Linear Feasibility", arXiv:2303.09594 (v1), https://arxiv.org/abs/2303.09594. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2303_09594.BlockSKM
public import Papers.arxiv_2303_09594.GaussianMaximum
public import Papers.arxiv_2303_09594.QCSModel

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convergence Analysis of Gaussian-Sketched Block SKM and One-Bit QCS Bridges

This module formalizes the one-bit QCS block bridge (`\eqref{eq:90}` and Section IV-B), the
sketch-and-project / Gaussian-sketched Motzkin convergence analysis (Section IV-C,
`\eqref{neg_2}`–`\eqref{St_17}`), and the Section V normalized mean square error
(`\eqref{eq:4000}`) and principal-eigenvector recovery identity under standard Lean axioms.

## Main declarations

- **One-bit QCS block bridge, NMSE & signal eigenvector**: `oneBitQcsBlock`,
  `oneBitQcsStackedBlocks`, `oneBitQcsMatrix_eq_stacked`, `oneBitQcs_neg_polyhedron_iff`,
  `nmseMatrix`, `nmseVector`, `eigenvec_outerSelf`.
- **Sketch-and-project, coordinate & Gaussian sketches (`\eqref{neg_2}`–`\eqref{St_3}`)**:
  `coordSketchMatrix`, `coordSketchMatrix_transpose_mul`, `gaussianSketchMatrix`,
  `gaussianSketchMatrix_transpose_mul`, `gaussianSketchMatrix_transpose_mulVec`,
  `detMotzkinIndex`, `detMotzkinIndex_isMotzkin`, `measurable_detMotzkinIndex`,
  `sketchProjectStep_sub_self_le`, `distSetSq`, `distSetSq_le_of_mem`, `integral_distSetSq_le`.
- **Deterministic Pythagorean, `\eqref{St_100}`, and singular-value steps**:
  `sketchedMotzkinStep`, `sketchedMotzkinStep_sub_self_dotProduct_eq_of_eq`,
  `sketchedMotzkinStep_sub_self_dotProduct_le`, `st100_linfty_eq`,
  `minSingularValue_sq_mul_dotProduct_le`.
- **Expected contraction & $K$-step geometric rate (repaired `\eqref{St_13}`, `\eqref{St_16}`,
  `\eqref{St_17}`)**: `integral_div_ge_sq_integral_div_integral`, `gaussianContractionFactor`,
  `gaussianContractionFactor_nonneg`, `gaussianContractionFactor_lt_one`,
  `gaussianSketchStep_expected_contraction`, `gaussianSketchIterates`,
  `gaussianSketchIterates_contraction`.

## Source correspondence

`ISIT2023_version.tex`:
- `\eqref{eq:90}`, Section IV-B: `oneBitQcsBlock`, `oneBitQcsStackedBlocks`,
  `oneBitQcsMatrix_eq_stacked`, `oneBitQcs_neg_polyhedron_iff`.
- `\eqref{neg_2}`–`\eqref{St_3}`: `coordSketchMatrix`, `coordSketchMatrix_transpose_mul`,
  `gaussianSketchMatrix`, `gaussianSketchMatrix_transpose_mul`, `detMotzkinIndex`,
  `sketchProjectStep_sub_self_le`, `distSetSq_le_of_mem`, `integral_distSetSq_le`.
- `\eqref{St_10}`–`\eqref{St_17}`: `sketchedMotzkinStep`,
  `sketchedMotzkinStep_sub_self_dotProduct_eq_of_eq`, `st100_linfty_eq`,
  `integral_div_ge_sq_integral_div_integral`, `minSingularValue_sq_mul_dotProduct_le`,
  `gaussianContractionFactor`, `gaussianSketchStep_expected_contraction`,
  `gaussianSketchIterates_contraction`.
- `\eqref{eq:4000}`, Section V: `nmseMatrix`, `nmseVector`, `eigenvec_outerSelf`.

## Formalization Notes

See `Papers/arxiv_2303_09594/Errata.lean` and `README.md#formalization-notes` for all four
mathematical discrepancies and explicit counterexamples.
-/

public section

namespace Papers.arxiv_2303_09594

open MeasureTheory Matrix
open TauCeti.Probability (stdGaussianMatrix)
open scoped BigOperators

/-! ### 1. One-Bit QCS Block Structure, NMSE & Eigenvector (`\eqref{eq:90}`, `\eqref{eq:4000}`) -/

section OneBitQCSBlockAndNMSE

/-- Block partition `B_ℓ = diag(r^(ℓ)) * V` of the one-bit QCS sensing matrix `P`, matching
`\eqref{eq:90}` with experiment index `ℓ : Fin m₁` (repaired from the typographical `\Omega^{(m)}`
to `m₁`). -/
def oneBitQcsBlock {m n : ℕ} (rCol : Fin m → ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin m) (Fin n × Fin n) ℝ :=
  Matrix.diagonal rCol * sensingMatrix A

theorem oneBitQcsBlock_def {m n : ℕ} (rCol : Fin m → ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    oneBitQcsBlock rCol A = Matrix.diagonal rCol * sensingMatrix A := by rw [oneBitQcsBlock]

@[simp, grind =]
theorem oneBitQcsBlock_apply {m n : ℕ} (rCol : Fin m → ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (j : Fin m) (p : Fin n × Fin n) :
    oneBitQcsBlock rCol A j p = rCol j * sensingMatrix A j p := by
  rw [oneBitQcsBlock, Matrix.diagonal_mul]

/-- Vertical block decomposition `oneBitQcsStackedBlocks` of `oneBitQcsMatrix R A` across
experiment blocks `ℓ : Fin m₁`. -/
def oneBitQcsStackedBlocks {m m₁ n : ℕ} (R : Matrix (Fin m) (Fin m₁) ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) : Fin m₁ → Matrix (Fin m) (Fin n × Fin n) ℝ :=
  fun ℓ ↦ oneBitQcsBlock (fun j ↦ R j ℓ) A

theorem oneBitQcsStackedBlocks_def {m m₁ n : ℕ} (R : Matrix (Fin m) (Fin m₁) ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    oneBitQcsStackedBlocks R A = fun ℓ ↦ oneBitQcsBlock (fun j ↦ R j ℓ) A := by
  funext ℓ; rw [oneBitQcsStackedBlocks]

/-- `oneBitQcsMatrix R A` coincides entrywise with `stackedBlocks (oneBitQcsStackedBlocks R A)`. -/
theorem oneBitQcsMatrix_eq_stacked {m m₁ n : ℕ} (R : Matrix (Fin m) (Fin m₁) ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    oneBitQcsMatrix R A = stackedBlocks (oneBitQcsStackedBlocks R A) := by
  ext ⟨ℓ, j⟩ p
  simp [oneBitQcsMatrix_def, Matrix.mul_apply, stackedSignDiag_apply, stackedBlocks_apply,
    oneBitQcsStackedBlocks, oneBitQcsBlock_apply]

/-- Block SKM reformulation of the one-bit QCS polyhedron `\eqref{eq:8n}` as `B *ᵥ x ≤ b` with
`B = -oneBitQcsMatrix R A`, `x = Matrix.vecRow X`, and `b = -(R ⊙ Γ)` (Section IV-B). -/
theorem oneBitQcs_neg_polyhedron_iff {m m₁ n : ℕ} (R Γ : Matrix (Fin m) (Fin m₁) ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    X ∈ oneBitQcsPolyhedron R Γ A ↔
      (-oneBitQcsMatrix R A) *ᵥ Matrix.vecRow X ≤
        fun p : Fin m₁ × Fin m ↦ -(R p.2 p.1 * Γ p.2 p.1) := by
  rw [mem_oneBitQcsPolyhedron_iff]
  simp [Pi.le_def, Matrix.neg_mulVec]

/-- Matrix Normalized Mean Square Error `\mathrm{NMSE} = ‖X* - Xbar‖_F^2 / ‖X*‖_F^2`
(`\eqref{eq:4000}`). -/
noncomputable def nmseMatrix {m n : Type*} [Fintype m] [Fintype n]
    (XStar XBar : Matrix m n ℂ) : ℝ :=
  (∑ r : m, ∑ s : n, Complex.normSq (XStar r s - XBar r s)) /
    (∑ r : m, ∑ s : n, Complex.normSq (XStar r s))

theorem nmseMatrix_def {m n : Type*} [Fintype m] [Fintype n]
    (XStar XBar : Matrix m n ℂ) :
    nmseMatrix XStar XBar =
      (∑ r : m, ∑ s : n, Complex.normSq (XStar r s - XBar r s)) /
        (∑ r : m, ∑ s : n, Complex.normSq (XStar r s)) := by
  rw [nmseMatrix]

/-- `nmseMatrix` is nonnegative and vanishes when `XBar = XStar`. -/
theorem nmseMatrix_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (XStar XBar : Matrix m n ℂ) :
    0 ≤ nmseMatrix XStar XBar :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)

@[simp]
theorem nmseMatrix_self {m n : Type*} [Fintype m] [Fintype n]
    (XStar : Matrix m n ℂ) :
    nmseMatrix XStar XStar = 0 := by simp [nmseMatrix_def]

/-- Vector Normalized Mean Square Error `\mathrm{NMSE} = ‖x* - xbar‖_2^2 / ‖x*‖_2^2`
(Section V). -/
noncomputable def nmseVector {n : Type*} [Fintype n] (xStar xBar : n → ℝ) : ℝ :=
  ((xStar - xBar) ⬝ᵥ (xStar - xBar)) / (xStar ⬝ᵥ xStar)

theorem nmseVector_def {n : Type*} [Fintype n] (xStar xBar : n → ℝ) :
    nmseVector xStar xBar = ((xStar - xBar) ⬝ᵥ (xStar - xBar)) / (xStar ⬝ᵥ xStar) := by
  rw [nmseVector]

/-- `nmseVector` is nonnegative and vanishes at `xBar = xStar`. -/
theorem nmseVector_nonneg {n : Type*} [Fintype n] (xStar xBar : n → ℝ) :
    0 ≤ nmseVector xStar xBar :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

@[simp]
theorem nmseVector_self {n : Type*} [Fintype n] (xStar : n → ℝ) :
    nmseVector xStar xStar = 0 := by simp [nmseVector_def]

/-- Principal eigenvector recovery identity (Section V): `x` is an eigenvector of `outerSelf x`
with eigenvalue `‖x‖₂² = ∑ r, ‖x r‖²`, and `x` maximizes the Rayleigh quadratic form
`(star v ⬝ᵥ (outerSelf x *ᵥ v)).re ≤ (∑ r, ‖x r‖²) * (∑ r, ‖v r‖²)`. -/
theorem eigenvec_outerSelf {n : ℕ} (x : Fin n → ℂ) :
    outerSelf x *ᵥ x = ((∑ r : Fin n, Complex.normSq (x r) : ℝ) : ℂ) • x ∧
      ∀ v : Fin n → ℂ,
        (star v ⬝ᵥ (outerSelf x *ᵥ v)).re ≤
          (∑ r : Fin n, Complex.normSq (x r)) * (∑ r : Fin n, Complex.normSq (v r)) := by
  constructor
  · ext r
    simp only [Matrix.mulVec, dotProduct, outerSelf_apply, Pi.smul_apply, smul_eq_mul,
      RCLike.star_def, Complex.ofReal_sum]
    calc
      ∑ s : Fin n, (x r * starRingEnd ℂ (x s)) * x s
        = x r * ∑ s : Fin n, starRingEnd ℂ (x s) * x s := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ by ring
      _ = x r * ∑ s : Fin n, ((Complex.normSq (x s) : ℝ) : ℂ) := by
            congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [mul_comm, Complex.mul_conj]
      _ = (∑ s : Fin n, ((Complex.normSq (x s) : ℝ) : ℂ)) * x r := mul_comm _ _
  · intro v
    have hquad : star v ⬝ᵥ (outerSelf x *ᵥ v) =
        ((Complex.normSq (star x ⬝ᵥ v) : ℝ) : ℂ) := by
      have h1 : star v ⬝ᵥ (outerSelf x *ᵥ v) = (star v ⬝ᵥ x) * (star x ⬝ᵥ v) := by
        simp only [dotProduct, Matrix.mulVec, outerSelf_apply, Pi.star_apply, Finset.sum_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
      have h2 : star v ⬝ᵥ x = star (star x ⬝ᵥ v) := by simp [dotProduct, star_sum, mul_comm]
      rw [h1, h2, RCLike.star_def, mul_comm, Complex.mul_conj]
    rw [hquad, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin n))
      (WithLp.toLp 2 x) (WithLp.toLp 2 v)
    have hinn : @inner ℂ (EuclideanSpace ℂ (Fin n)) _ (WithLp.toLp 2 x) (WithLp.toLp 2 v) =
        star x ⬝ᵥ v := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
    have hnx : ‖WithLp.toLp 2 x‖ ^ 2 = ∑ r : Fin n, Complex.normSq (x r) := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun r _ ↦ by rw [← Complex.normSq_eq_norm_sq]
    have hnv : ‖WithLp.toLp 2 v‖ ^ 2 = ∑ r : Fin n, Complex.normSq (v r) := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun r _ ↦ by rw [← Complex.normSq_eq_norm_sq]
    rw [hinn] at hcs
    calc
      ‖star x ⬝ᵥ v‖ ^ 2 ≤ (‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hcs 2
      _ = ‖WithLp.toLp 2 x‖ ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 := by ring
      _ = (∑ r : Fin n, Complex.normSq (x r)) * (∑ r : Fin n, Complex.normSq (v r)) := by
        rw [hnx, hnv]

end OneBitQCSBlockAndNMSE

/-! ### 2. Sketch-and-Project, Coordinate & Gaussian Sketches (`\eqref{neg_2}`–`\eqref{St_3}`) -/

section SketchAndProject

/-- Block coordinate sketch matrix `S = [0_{k'×p} | I_{k'} | 0_{k'×(M - k' - p)}]ᵀ ∈ ℝ^{M × k'}`
(`\eqref{St_2}`). -/
def coordSketchMatrix (M k' p : ℕ) : Matrix (Fin M) (Fin k') ℝ :=
  Matrix.of fun r c ↦ if (r : ℕ) = p + (c : ℕ) then 1 else 0

theorem coordSketchMatrix_def (M k' p : ℕ) :
    coordSketchMatrix M k' p =
      Matrix.of fun (r : Fin M) (c : Fin k') ↦ if (r : ℕ) = p + (c : ℕ) then (1 : ℝ) else 0 := by
  rw [coordSketchMatrix]

@[simp, grind =]
theorem coordSketchMatrix_apply (M k' p : ℕ) (r : Fin M) (c : Fin k') :
    coordSketchMatrix M k' p r c = if (r : ℕ) = p + (c : ℕ) then 1 else 0 := by
  rw [coordSketchMatrix, Matrix.of_apply]

/-- Left multiplication by `(coordSketchMatrix M k' p)ᵀ` extracts the contiguous `k' × n`
submatrix `B_hat i c = B ⟨p + i, _⟩ c` whenever `p + k' ≤ M` (`\eqref{St_2}`). -/
theorem coordSketchMatrix_transpose_mul {M k' n : ℕ} (p : ℕ) (hpk : p + k' ≤ M)
    (B : Matrix (Fin M) (Fin n) ℝ) :
    (coordSketchMatrix M k' p)ᵀ * B =
      Matrix.of fun (i : Fin k') (c : Fin n) ↦ B ⟨p + i.val, by omega⟩ c := by
  ext j c
  simp only [Matrix.mul_apply, Matrix.transpose_apply, coordSketchMatrix_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single ⟨p + j.val, by omega⟩]
  · simp
  · intro x _ hx
    have hne : (x : ℕ) ≠ p + (j : ℕ) := fun hval ↦ hx (Fin.ext hval)
    simp [hne]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Gaussian block sketch matrix `S = [0_{k'×p} | G | 0_{k'×(M - k' - p)}]ᵀ ∈ ℝ^{M × k'}`
(`\eqref{St_3}`). -/
def gaussianSketchMatrix (M k' p : ℕ) (G : Matrix (Fin k') (Fin k') ℝ) :
    Matrix (Fin M) (Fin k') ℝ :=
  Matrix.of fun r c ↦
    if h : p ≤ (r : ℕ) ∧ (r : ℕ) - p < k' then G ⟨(r : ℕ) - p, h.2⟩ c else 0

theorem gaussianSketchMatrix_def (M k' p : ℕ) (G : Matrix (Fin k') (Fin k') ℝ) :
    gaussianSketchMatrix M k' p G = Matrix.of fun (r : Fin M) (c : Fin k') ↦
      if h : p ≤ (r : ℕ) ∧ (r : ℕ) - p < k' then G ⟨(r : ℕ) - p, h.2⟩ c else (0 : ℝ) := by
  rw [gaussianSketchMatrix]

@[simp, grind =]
theorem gaussianSketchMatrix_apply (M k' p : ℕ) (G : Matrix (Fin k') (Fin k') ℝ)
    (r : Fin M) (c : Fin k') :
    gaussianSketchMatrix M k' p G r c =
      if h : p ≤ (r : ℕ) ∧ (r : ℕ) - p < k' then G ⟨(r : ℕ) - p, h.2⟩ c else 0 := by
  rw [gaussianSketchMatrix, Matrix.of_apply]

/-- Left multiplication by `(gaussianSketchMatrix M k' p G)ᵀ` extracts `Gᵀ * B_hat` for the
contiguous `k' × n` submatrix `B_hat i c = B ⟨p + i, _⟩ c` whenever `p + k' ≤ M`. -/
theorem gaussianSketchMatrix_transpose_mul {M k' n : ℕ} (p : ℕ) (hpk : p + k' ≤ M)
    (G : Matrix (Fin k') (Fin k') ℝ) (B : Matrix (Fin M) (Fin n) ℝ) :
    (gaussianSketchMatrix M k' p G)ᵀ * B =
      Gᵀ * Matrix.of fun (i : Fin k') (c : Fin n) ↦ B ⟨p + i.val, by omega⟩ c := by
  ext j c
  simp only [Matrix.mul_apply, Matrix.transpose_apply, gaussianSketchMatrix_apply, Matrix.of_apply]
  have h0 : ∀ x : Fin M,
      (if h : p ≤ (x : ℕ) ∧ (x : ℕ) - p < k' then G ⟨(x : ℕ) - p, h.2⟩ j else 0) * B x c =
        ∑ i : Fin k', if x = ⟨p + i.val, by omega⟩ then G i j * B x c else 0 := by
    intro x
    by_cases hx : p ≤ (x : ℕ) ∧ (x : ℕ) - p < k'
    · let i₀ : Fin k' := ⟨(x : ℕ) - p, hx.2⟩
      have hx_eq : x = ⟨p + i₀.val, by omega⟩ := by ext; dsimp [i₀]; omega
      have hleft :
          (if h : p ≤ (x : ℕ) ∧ (x : ℕ) - p < k' then G ⟨(x : ℕ) - p, h.2⟩ j else 0) =
            G i₀ j := by
        simp [hx, i₀]
      rw [hleft, Finset.sum_eq_single i₀]
      · simp [hx_eq]
      · intro i _ hne
        have hne' : x ≠ ⟨p + i.val, by omega⟩ := by
          intro heq
          apply hne
          ext
          have hv := congrArg Fin.val heq
          dsimp [i₀] at hv ⊢
          omega
        simp [hne']
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · have hleft :
          (if h : p ≤ (x : ℕ) ∧ (x : ℕ) - p < k' then G ⟨(x : ℕ) - p, h.2⟩ j else 0) = 0 := by
        simp [hx]
      rw [hleft, zero_mul]; symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne' : x ≠ ⟨p + i.val, by omega⟩ := by
        intro heq; apply hx
        have hv := congrArg Fin.val heq; dsimp at hv; omega
      simp [hne']
  simp_rw [h0]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Left multiplication by `(gaussianSketchMatrix M k' p G)ᵀ` on a vector `b : Fin M → ℝ`
equals `Gᵀ *ᵥ b_hat` on the contiguous `k'`-subvector `b_hat i = b ⟨p + i, _⟩`. -/
theorem gaussianSketchMatrix_transpose_mulVec {M k' : ℕ} (p : ℕ) (hpk : p + k' ≤ M)
    (G : Matrix (Fin k') (Fin k') ℝ) (b : Fin M → ℝ) :
    (gaussianSketchMatrix M k' p G)ᵀ *ᵥ b =
      Gᵀ *ᵥ fun i : Fin k' ↦ b ⟨p + i.val, by omega⟩ := by
  let B : Matrix (Fin M) (Fin 1) ℝ := Matrix.of fun r _ ↦ b r
  have hmat := gaussianSketchMatrix_transpose_mul p hpk G B
  ext j
  have hj := congrFun (congrFun hmat j) 0
  simpa [B, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hj

/-- Canonical measurable Motzkin row selector `j*(S)` choosing the smallest index `j : Fin k'`
maximizing the positive residual `((Sᵀ * B) j ⬝ᵥ x - (Sᵀ *ᵥ b) j)⁺` (`\eqref{St_1}`). -/
noncomputable def detMotzkinIndex {k' : ℕ} (hk' : 0 < k') (res : Fin k' → ℝ) : Fin k' :=
  let hne : (Finset.univ : Finset (Fin k')).Nonempty := ⟨⟨0, hk'⟩, Finset.mem_univ _⟩
  let mx : ℝ := Finset.univ.sup' hne (fun j ↦ max (res j) 0)
  let hits : Finset (Fin k') := Finset.univ.filter fun j ↦ max (res j) 0 = mx
  have hhits : hits.Nonempty := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' hne (fun j ↦ max (res j) 0)
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm⟩⟩
  hits.min' hhits

/-- `detMotzkinIndex` achieves the maximum positive residual across all indices `j : Fin k'`. -/
theorem max_res_le_detMotzkinIndex {k' : ℕ} (hk' : 0 < k') (res : Fin k' → ℝ) (j : Fin k') :
    max (res j) 0 ≤ max (res (detMotzkinIndex hk' res)) 0 := by
  let hne : (Finset.univ : Finset (Fin k')).Nonempty := ⟨⟨0, hk'⟩, Finset.mem_univ _⟩
  let mx : ℝ := Finset.univ.sup' hne (fun t ↦ max (res t) 0)
  let hits : Finset (Fin k') := Finset.univ.filter fun t ↦ max (res t) 0 = mx
  have hhits : hits.Nonempty := by
    obtain ⟨t, _, ht⟩ := Finset.exists_mem_eq_sup' hne (fun t ↦ max (res t) 0)
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht.symm⟩⟩
  have hmem : detMotzkinIndex hk' res ∈ hits := Finset.min'_mem hits hhits
  have heq : max (res (detMotzkinIndex hk' res)) 0 = mx := (Finset.mem_filter.mp hmem).2
  rw [heq]
  exact Finset.le_sup' (fun t ↦ max (res t) 0) (Finset.mem_univ j)

/-- `max (res (detMotzkinIndex hk' res)) 0` equals `Finset.univ.sup' _ (fun j ↦ max (res j) 0)`. -/
theorem max_detMotzkinIndex_eq_sup' {k' : ℕ} (hk' : 0 < k') (res : Fin k' → ℝ) :
    max (res (detMotzkinIndex hk' res)) 0 =
      Finset.univ.sup' ⟨⟨0, hk'⟩, Finset.mem_univ _⟩ (fun j ↦ max (res j) 0) := by
  refine le_antisymm (Finset.le_sup' (fun j ↦ max (res j) 0) (Finset.mem_univ _)) ?_
  exact Finset.sup'_le _ _ fun j _ ↦ max_res_le_detMotzkinIndex hk' res j

/-- `detMotzkinIndex` satisfies `motzkinMaxResidual (Sᵀ * B) (Sᵀ *ᵥ b) Finset.univ x`. -/
theorem detMotzkinIndex_isMotzkin {M k' n : ℕ} (hk' : 0 < k')
    (S : Matrix (Fin M) (Fin k') ℝ) (B : Matrix (Fin M) (Fin n) ℝ)
    (b : Fin M → ℝ) (x : Fin n → ℝ) :
    motzkinMaxResidual (Sᵀ * B) (Sᵀ *ᵥ b) Finset.univ x
      (detMotzkinIndex hk' ((Sᵀ * B) *ᵥ x - Sᵀ *ᵥ b)) := by
  rw [motzkinMaxResidual_iff]
  exact ⟨Finset.mem_univ _, fun j _ ↦
    max_res_le_detMotzkinIndex hk' ((Sᵀ * B) *ᵥ x - Sᵀ *ᵥ b) j⟩

/-- Measurability of `detMotzkinIndex` for measurable residual maps `ω ↦ res ω`. -/
theorem measurable_detMotzkinIndex {Ω : Type*} [MeasurableSpace Ω] {k' : ℕ} (hk' : 0 < k')
    {res : Ω → Fin k' → ℝ} (hres : ∀ j : Fin k', Measurable fun ω ↦ res ω j) :
    Measurable fun ω ↦ detMotzkinIndex hk' (res ω) := by
  refine measurable_to_countable' fun j₀ ↦ ?_
  have hpre : (fun ω ↦ detMotzkinIndex hk' (res ω)) ⁻¹' {j₀} =
      (⋂ t : Fin k', {ω | max (res ω t) 0 ≤ max (res ω j₀) 0}) ∩
        (⋂ t : Fin k', ⋂ (_ : t < j₀), {ω | max (res ω t) 0 < max (res ω j₀) 0}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro rfl
      refine ⟨fun t ↦ max_res_le_detMotzkinIndex hk' (res ω) t, fun t hlt ↦ ?_⟩
      let hne : (Finset.univ : Finset (Fin k')).Nonempty := ⟨⟨0, hk'⟩, Finset.mem_univ _⟩
      let mx : ℝ := Finset.univ.sup' hne (fun s ↦ max (res ω s) 0)
      let hits : Finset (Fin k') := Finset.univ.filter fun s ↦ max (res ω s) 0 = mx
      have hhits : hits.Nonempty := by
        obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_sup' hne (fun s ↦ max (res ω s) 0)
        exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs.symm⟩⟩
      have hmem : detMotzkinIndex hk' (res ω) ∈ hits := Finset.min'_mem hits hhits
      have heq_min : max (res ω (detMotzkinIndex hk' (res ω))) 0 = mx :=
        (Finset.mem_filter.mp hmem).2
      have ht_le : max (res ω t) 0 ≤ mx :=
        Finset.le_sup' (fun s ↦ max (res ω s) 0) (Finset.mem_univ t)
      have ht_ne : max (res ω t) 0 ≠ mx := fun hteq ↦ absurd hlt
        (not_lt_of_ge (Finset.min'_le hits t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hteq⟩)))
      rw [heq_min]; exact lt_of_le_of_ne ht_le ht_ne
    · rintro ⟨hle, hlt⟩
      let hne : (Finset.univ : Finset (Fin k')).Nonempty := ⟨⟨0, hk'⟩, Finset.mem_univ _⟩
      let mx : ℝ := Finset.univ.sup' hne (fun s ↦ max (res ω s) 0)
      let hits : Finset (Fin k') := Finset.univ.filter fun s ↦ max (res ω s) 0 = mx
      have hhits : hits.Nonempty := by
        obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_sup' hne (fun s ↦ max (res ω s) 0)
        exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs.symm⟩⟩
      have hj₀_mx : max (res ω j₀) 0 = mx :=
        le_antisymm (Finset.le_sup' (fun s ↦ max (res ω s) 0) (Finset.mem_univ j₀))
          (Finset.sup'_le hne _ fun t _ ↦ hle t)
      have hj₀_mem : j₀ ∈ hits := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀_mx⟩
      have hle_j₀ := Finset.min'_le hits j₀ hj₀_mem
      have hj₀_le : j₀ ≤ hits.min' hhits := by
        by_contra hlt_m; push Not at hlt_m
        have hm_eq : max (res ω (hits.min' hhits)) 0 = mx :=
          (Finset.mem_filter.mp (Finset.min'_mem hits hhits)).2
        have hstrict := hlt (hits.min' hhits) hlt_m
        rw [hm_eq, hj₀_mx] at hstrict; exact lt_irrefl mx hstrict
      exact le_antisymm hle_j₀ hj₀_le
  rw [hpre]
  refine MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun t ↦
      measurableSet_le ((hres t).max measurable_const) ((hres j₀).max measurable_const)
  · exact MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt ((hres t).max measurable_const) ((hres j₀).max measurable_const)

/-- Contraction bound for sketch-and-project `\eqref{neg_2}`: if `xNext` is the Euclidean
projection of `x_i` onto the sketched halfspace polyhedron `{x | (Sᵀ * B) *ᵥ x ≤ Sᵀ *ᵥ b}`
containing `xStar`, then `‖xNext - xStar‖₂² ≤ ‖x_i - xStar‖₂² - ‖xNext - x_i‖₂²`. -/
theorem sketchProjectStep_sub_self_le {M k' n : ℕ}
    (S : Matrix (Fin M) (Fin k') ℝ) (B : Matrix (Fin M) (Fin n) ℝ)
    (b : Fin M → ℝ) (x_i xNext xStar : Fin n → ℝ)
    (hxNext_mem : (Sᵀ * B) *ᵥ xNext ≤ Sᵀ *ᵥ b)
    (hxNext_min : ∀ z : Fin n → ℝ, (Sᵀ * B) *ᵥ z ≤ Sᵀ *ᵥ b →
      (xNext - x_i) ⬝ᵥ (xNext - x_i) ≤ (z - x_i) ⬝ᵥ (z - x_i))
    (hxStar_mem : (Sᵀ * B) *ᵥ xStar ≤ Sᵀ *ᵥ b) :
    (xNext - xStar) ⬝ᵥ (xNext - xStar) ≤
      (x_i - xStar) ⬝ᵥ (x_i - xStar) - (xNext - x_i) ⬝ᵥ (xNext - x_i) := by
  have hconvex : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (Sᵀ * B) *ᵥ (xNext + t • (xStar - xNext)) ≤ Sᵀ *ᵥ b := by
    intro t ht0 ht1 j
    have hz : ((Sᵀ * B) *ᵥ (xNext + t • (xStar - xNext))) j =
        (1 - t) * ((Sᵀ * B) *ᵥ xNext) j + t * ((Sᵀ * B) *ᵥ xStar) j := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hz]
    have h1 := mul_le_mul_of_nonneg_left (hxNext_mem j) (sub_nonneg.mpr ht1)
    have h2 := mul_le_mul_of_nonneg_left (hxStar_mem j) ht0
    linarith
  have hobtuse : 0 ≤ (xNext - x_i) ⬝ᵥ (xStar - xNext) := by
    by_contra hlt; push Not at hlt
    set a : ℝ := (xNext - x_i) ⬝ᵥ (xStar - xNext)
    set c : ℝ := (xStar - xNext) ⬝ᵥ (xStar - xNext)
    have hc_pos : 0 < c := by
      by_contra hc0
      have hc_eq0 : c = 0 := le_antisymm (not_lt.mp hc0)
        (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      have hz : xStar - xNext = 0 := dotProduct_self_eq_zero.mp hc_eq0
      simp only [a, hz, dotProduct_zero, lt_self_iff_false] at hlt
    set t : ℝ := min 1 ((-a) / c)
    have ht_pos : 0 < t := lt_min one_pos (div_pos (neg_pos.mpr hlt) hc_pos)
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have hmin := hxNext_min (xNext + t • (xStar - xNext)) (hconvex t ht_pos.le ht_le1)
    have hexpand :
        ((xNext + t • (xStar - xNext)) - x_i) ⬝ᵥ ((xNext + t • (xStar - xNext)) - x_i) =
          (xNext - x_i) ⬝ᵥ (xNext - x_i) + 2 * t * a + t ^ 2 * c := by
      have hrewrite :
          (xNext + t • (xStar - xNext)) - x_i = (xNext - x_i) + t • (xStar - xNext) := by abel
      rw [hrewrite]
      simp only [add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        dotProduct_comm (xStar - xNext) (xNext - x_i), a, c]
      ring
    rw [hexpand] at hmin
    have hneg_t : 2 * a + t * c < 0 := by
      have htc : t * c ≤ -a := (le_div_iff₀ hc_pos).mp (min_le_right _ _)
      linarith
    nlinarith
  have hsplit : x_i - xStar = (x_i - xNext) + (xNext - xStar) := by abel
  have hpyth : (x_i - xStar) ⬝ᵥ (x_i - xStar) =
      (xNext - x_i) ⬝ᵥ (xNext - x_i) + 2 * ((xNext - x_i) ⬝ᵥ (xStar - xNext)) +
        (xNext - xStar) ⬝ᵥ (xNext - xStar) := by
    conv_lhs => rw [hsplit]
    rw [add_dotProduct, dotProduct_add, dotProduct_add]
    have h1 : (x_i - xNext) ⬝ᵥ (x_i - xNext) = (xNext - x_i) ⬝ᵥ (xNext - x_i) := by
      rw [show x_i - xNext = -(xNext - x_i) by abel, neg_dotProduct, dotProduct_neg, neg_neg]
    have h2 : (x_i - xNext) ⬝ᵥ (xNext - xStar) = (xNext - x_i) ⬝ᵥ (xStar - xNext) := by
      rw [show x_i - xNext = -(xNext - x_i) by abel,
        show xNext - xStar = -(xStar - xNext) by abel, neg_dotProduct, dotProduct_neg, neg_neg]
    rw [h1, dotProduct_comm (xNext - xStar) (x_i - xNext), h2]; ring
  linarith

/-- Squared Euclidean distance `inf_{z ∈ S} ‖x - z‖₂²` from `x` to a solution set `S`. -/
noncomputable def distSetSq {n : ℕ} (S : Set (Fin n → ℝ)) (x : Fin n → ℝ) : ℝ :=
  Metric.infDist (WithLp.toLp 2 x) (WithLp.toLp 2 '' S) ^ 2

theorem distSetSq_def {n : ℕ} (S : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    distSetSq S x = Metric.infDist (WithLp.toLp 2 x) (WithLp.toLp 2 '' S) ^ 2 := by
  rw [distSetSq]

/-- `distSetSq S x` is always nonnegative. -/
theorem distSetSq_nonneg {n : ℕ} (S : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    0 ≤ distSetSq S x := sq_nonneg _

/-- `distSetSq S` is continuous and hence measurable. -/
theorem measurable_distSetSq {n : ℕ} (S : Set (Fin n → ℝ)) :
    Measurable (distSetSq S) :=
  (((Metric.continuous_infDist_pt (WithLp.toLp 2 '' S)).comp
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ))).pow 2).measurable

/-- Pointwise set-distance bound (Section IV-C, line 345): for every `xStar ∈ S`,
`distSetSq S x ≤ (x - xStar) ⬝ᵥ (x - xStar)`. -/
theorem distSetSq_le_of_mem {n : ℕ} {S : Set (Fin n → ℝ)} {xStar : Fin n → ℝ} (hxStar : xStar ∈ S)
    (x : Fin n → ℝ) :
    distSetSq S x ≤ (x - xStar) ⬝ᵥ (x - xStar) := by
  rw [distSetSq_def]
  have hmem : WithLp.toLp 2 xStar ∈ WithLp.toLp 2 '' S := ⟨xStar, hxStar, rfl⟩
  have hinf : Metric.infDist (WithLp.toLp 2 x) (WithLp.toLp 2 '' S) ≤
      dist (WithLp.toLp 2 x) (WithLp.toLp 2 xStar) :=
    Metric.infDist_le_dist_of_mem hmem
  have hsq : Metric.infDist (WithLp.toLp 2 x) (WithLp.toLp 2 '' S) ^ 2 ≤
      dist (WithLp.toLp 2 x) (WithLp.toLp 2 xStar) ^ 2 :=
    pow_le_pow_left₀ Metric.infDist_nonneg hinf 2
  have hdist : dist (WithLp.toLp 2 x) (WithLp.toLp 2 xStar) ^ 2 = (x - xStar) ⬝ᵥ (x - xStar) := by
    rw [dist_eq_norm,
      show WithLp.toLp 2 x - WithLp.toLp 2 xStar = WithLp.toLp 2 (x - xStar) from rfl,
      ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rwa [hdist] at hsq

/-- Expected set-distance bound (Section IV-C, line 345):
`∫ ω, distSetSq S (X ω) ∂μ ≤ ∫ ω, (X ω - xStar) ⬝ᵥ (X ω - xStar) ∂μ`. -/
theorem integral_distSetSq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {S : Set (Fin n → ℝ)} {xStar : Fin n → ℝ} (hxStar : xStar ∈ S) {X : Ω → Fin n → ℝ}
    (hX_meas : Measurable X)
    (hInt : Integrable (fun ω ↦ (X ω - xStar) ⬝ᵥ (X ω - xStar)) μ) :
    ∫ ω, distSetSq S (X ω) ∂μ ≤ ∫ ω, (X ω - xStar) ⬝ᵥ (X ω - xStar) ∂μ := by
  refine integral_mono ?_ hInt fun ω ↦ distSetSq_le_of_mem hxStar (X ω)
  refine hInt.mono' ((measurable_distSetSq S).comp hX_meas).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (distSetSq_nonneg S (X ω))]
  exact distSetSq_le_of_mem hxStar (X ω)

end SketchAndProject

/-! ### 3. Repaired Convergence of Gaussian-Sketched Motzkin Step (`\eqref{St_10}`–`\eqref{St_17}`)
-/

section GaussianConvergence

/-- Single-row Motzkin sketched update step `x - lam * max (C j ⬝ᵥ x - d j) 0 / ‖C j‖₂² • C j`
along row `j = detMotzkinIndex hk' (C *ᵥ x - d)` of `C = Sᵀ * B`, `d = Sᵀ *ᵥ b`. -/
noncomputable def sketchedMotzkinStep {M k' n : ℕ} (hk' : 0 < k')
    (S : Matrix (Fin M) (Fin k') ℝ) (B : Matrix (Fin M) (Fin n) ℝ)
    (b : Fin M → ℝ) (lam : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  skmSingleStep (Sᵀ * B) (Sᵀ *ᵥ b) lam (detMotzkinIndex hk' ((Sᵀ * B) *ᵥ x - Sᵀ *ᵥ b)) x

theorem sketchedMotzkinStep_def {M k' n : ℕ} (hk' : 0 < k')
    (S : Matrix (Fin M) (Fin k') ℝ) (B : Matrix (Fin M) (Fin n) ℝ)
    (b : Fin M → ℝ) (lam : ℝ) (x : Fin n → ℝ) :
    sketchedMotzkinStep hk' S B b lam x =
      skmSingleStep (Sᵀ * B) (Sᵀ *ᵥ b) lam
        (detMotzkinIndex hk' ((Sᵀ * B) *ᵥ x - Sᵀ *ᵥ b)) x := by
  rw [sketchedMotzkinStep]

/-- Exact Pythagorean reduction (`\eqref{St_10}`) when `lam = 1`, `xStar` satisfies equality
`(Sᵀ * B) *ᵥ xStar = Sᵀ *ᵥ b`, and the selected row residual is nonnegative. -/
theorem sketchedMotzkinStep_sub_self_dotProduct_eq_of_eq {M k' n : ℕ} (hk' : 0 < k')
    (S : Matrix (Fin M) (Fin k') ℝ) (B : Matrix (Fin M) (Fin n) ℝ)
    (b : Fin M → ℝ) (x xStar : Fin n → ℝ)
    (hxStar : (Sᵀ * B) *ᵥ xStar = Sᵀ *ᵥ b)
    (hpos : 0 ≤ ((Sᵀ * B) *ᵥ x - Sᵀ *ᵥ b) (detMotzkinIndex hk' ((Sᵀ * B) *ᵥ x - Sᵀ *ᵥ b))) :
    let jStar := detMotzkinIndex hk' ((Sᵀ * B) *ᵥ x - Sᵀ *ᵥ b)
    let C := Sᵀ * B
    (sketchedMotzkinStep hk' S B b 1 x - xStar) ⬝ᵥ (sketchedMotzkinStep hk' S B b 1 x - xStar) =
      (x - xStar) ⬝ᵥ (x - xStar) -
        (Finset.univ.sup' ⟨⟨0, hk'⟩, Finset.mem_univ _⟩
          (fun j ↦ max ((C *ᵥ (x - xStar)) j) 0)) ^ 2 / (C jStar ⬝ᵥ C jStar) := by
  intro jStar C
  have hC_sub : C *ᵥ x - Sᵀ *ᵥ b = C *ᵥ (x - xStar) := by rw [Matrix.mulVec_sub, hxStar]
  have hmx :
      Finset.univ.sup' ⟨⟨0, hk'⟩, Finset.mem_univ _⟩ (fun j ↦ max ((C *ᵥ (x - xStar)) j) 0) =
        max ((C *ᵥ x - Sᵀ *ᵥ b) jStar) 0 := by
    rw [← hC_sub]; exact (max_detMotzkinIndex_eq_sup' hk' (C *ᵥ x - Sᵀ *ᵥ b)).symm
  have hstep : sketchedMotzkinStep hk' S B b 1 x =
      Matrix.kaczmarzStep (C jStar) ((Sᵀ *ᵥ b) jStar) x := by
    rw [sketchedMotzkinStep_def]
    exact skmSingleStep_one_eq_kaczmarzStep C (Sᵀ *ᵥ b) (sub_nonneg.mp hpos)
  by_cases hC0 : C jStar = 0
  · have hr0 : max ((C *ᵥ x - Sᵀ *ᵥ b) jStar) 0 = 0 := by
      have h0 : (C *ᵥ x - Sᵀ *ᵥ b) jStar = 0 := by rw [hC_sub, mulVec, dotProduct]; simp [hC0]
      simp [h0]
    simp [hstep, Matrix.kaczmarzStep_def, hC0, hmx]
  · have hsplit := Matrix.dotProduct_sub_self_eq_kaczmarzStep_add hC0
      (congrFun hxStar jStar) (x := x)
    dsimp only at hsplit
    have hres_eq : ((Sᵀ * B) *ᵥ x - Sᵀ *ᵥ b) jStar = C jStar ⬝ᵥ x - (Sᵀ *ᵥ b) jStar := rfl
    rw [hstep, hmx, max_eq_left hpos, hres_eq]
    change (Matrix.kaczmarzStep (C jStar) ((Sᵀ *ᵥ b) jStar) x - xStar) ⬝ᵥ
        (Matrix.kaczmarzStep (C jStar) ((Sᵀ *ᵥ b) jStar) x - xStar) = _
    linarith

/-- Unconditional single-step Pythagorean inequality for `sketchedMotzkinStep` with relaxation
`0 ≤ lam` and any feasible `xStar` satisfying `(Sᵀ * B) *ᵥ xStar ≤ Sᵀ *ᵥ b`:
`‖x_{i+1} - x*‖₂² ≤ ‖x_i - x*‖₂² - lam * (2 - lam) * (max_j ((C x_i - d)_j)^+)^2 / ‖C_{j*}‖₂²`. -/
theorem sketchedMotzkinStep_sub_self_dotProduct_le {M k' n : ℕ} (hk' : 0 < k')
    (S : Matrix (Fin M) (Fin k') ℝ) (B : Matrix (Fin M) (Fin n) ℝ)
    (b : Fin M → ℝ) {lam : ℝ} (hlam0 : 0 ≤ lam) (x xStar : Fin n → ℝ)
    (hxStar : (Sᵀ * B) *ᵥ xStar ≤ Sᵀ *ᵥ b) :
    let C := Sᵀ * B
    let jStar := detMotzkinIndex hk' (C *ᵥ x - Sᵀ *ᵥ b)
    (sketchedMotzkinStep hk' S B b lam x - xStar) ⬝ᵥ
        (sketchedMotzkinStep hk' S B b lam x - xStar) ≤
      (x - xStar) ⬝ᵥ (x - xStar) -
        lam * (2 - lam) * (max ((C *ᵥ x - Sᵀ *ᵥ b) jStar) 0) ^ 2 / (C jStar ⬝ᵥ C jStar) := by
  intro C jStar
  rw [sketchedMotzkinStep_def]
  set rPos : ℝ := max ((C *ᵥ x - Sᵀ *ᵥ b) jStar) 0
  by_cases hr0 : rPos ≤ 0
  · have hr_eq0 : rPos = 0 := le_antisymm hr0 (le_max_right _ 0)
    have hle : C jStar ⬝ᵥ x ≤ (Sᵀ *ᵥ b) jStar := by
      have h1 : (C *ᵥ x - Sᵀ *ᵥ b) jStar ≤ 0 := (le_max_left _ 0).trans hr0
      simpa [mulVec, sub_nonpos] using h1
    rw [skmSingleStep_of_le C (Sᵀ *ᵥ b) lam hle, hr_eq0]; simp
  · have hr_pos : 0 < rPos := lt_of_not_ge hr0
    have hgt : (Sᵀ *ᵥ b) jStar < C jStar ⬝ᵥ x := by
      have h1 : rPos = (C *ᵥ x - Sᵀ *ᵥ b) jStar := by
        rcases le_total ((C *ᵥ x - Sᵀ *ᵥ b) jStar) 0 with h | h
        · exfalso; dsimp only [rPos] at hr_pos; rw [max_eq_right h] at hr_pos
          exact lt_irrefl 0 hr_pos
        · exact max_eq_left h
      have h2 : 0 < (C *ᵥ x - Sᵀ *ᵥ b) jStar := h1 ▸ hr_pos
      simpa [mulVec, sub_pos] using h2
    have hC0 : C jStar ≠ 0 := by
      intro hzero
      have hz : (C jStar) ⬝ᵥ (x - xStar) = 0 := by rw [hzero, zero_dotProduct]
      have hpos_diff : 0 < C jStar ⬝ᵥ (x - xStar) := by
        rw [dotProduct_sub]; have hxs : C jStar ⬝ᵥ xStar ≤ (Sᵀ *ᵥ b) jStar := hxStar jStar; linarith
      exact hpos_diff.ne' hz
    have hcc_pos : 0 < C jStar ⬝ᵥ C jStar := by simpa using dotProduct_star_self_pos_iff.mpr hC0
    have hcc_ne : C jStar ⬝ᵥ C jStar ≠ 0 := hcc_pos.ne'
    set c : ℝ := lam * rPos / (C jStar ⬝ᵥ C jStar)
    have hdiff : skmSingleStep C (Sᵀ *ᵥ b) lam jStar x - xStar = (x - xStar) - c • C jStar := by
      have hdot : (C *ᵥ x - Sᵀ *ᵥ b) jStar = C jStar ⬝ᵥ x - (Sᵀ *ᵥ b) jStar := rfl
      rw [skmSingleStep_def, ← hdot]; dsimp only [rPos, c]; abel
    have hnorm :
        (skmSingleStep C (Sᵀ *ᵥ b) lam jStar x - xStar) ⬝ᵥ
            (skmSingleStep C (Sᵀ *ᵥ b) lam jStar x - xStar) =
          (x - xStar) ⬝ᵥ (x - xStar) - 2 * c * (C jStar ⬝ᵥ (x - xStar)) +
            c ^ 2 * (C jStar ⬝ᵥ C jStar) := by
      rw [hdiff, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_dotProduct,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        dotProduct_comm (C jStar) (x - xStar)]
      ring
    have hrPos_eq : rPos = C jStar ⬝ᵥ x - (Sᵀ *ᵥ b) jStar :=
      max_eq_left (sub_nonneg.mpr hgt.le)
    have hrPos_le : rPos ≤ C jStar ⬝ᵥ (x - xStar) := by
      rw [hrPos_eq, dotProduct_sub]; exact sub_le_sub_left (hxStar jStar) _
    have hc_nonneg : 0 ≤ c := div_nonneg (mul_nonneg hlam0 hr_pos.le) hcc_pos.le
    have h2c : 2 * c * rPos ≤ 2 * c * (C jStar ⬝ᵥ (x - xStar)) :=
      mul_le_mul_of_nonneg_left hrPos_le (mul_nonneg zero_le_two hc_nonneg)
    have halg : 2 * c * rPos - c ^ 2 * (C jStar ⬝ᵥ C jStar) =
        lam * (2 - lam) * rPos ^ 2 / (C jStar ⬝ᵥ C jStar) := by
      dsimp only [c]; field_simp [hcc_ne]
    rw [hnorm]; linarith

/-- Elementary Cauchy–Schwarz / expectation-ratio inequality (`\eqref{St_13}`): for integrable `X`
and nonnegative `Y` on a measure space with `0 < ∫ Y` and `Y ω = 0 → X ω = 0`,
`(∫ X)^2 / ∫ Y ≤ ∫ (fun ω ↦ X ω ^ 2 / Y ω)`. -/
theorem integral_div_ge_sq_integral_div_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ}
    (hY_nonneg : ∀ ω, 0 ≤ Y ω)
    (hY_zero : ∀ ω, Y ω = 0 → X ω = 0)
    (hX_int : Integrable X μ) (hY_int : Integrable Y μ)
    (hRatio_int : Integrable (fun ω ↦ X ω ^ 2 / Y ω) μ)
    (hY_pos : 0 < ∫ ω, Y ω ∂μ) :
    (∫ ω, X ω ∂μ) ^ 2 / (∫ ω, Y ω ∂μ) ≤ ∫ ω, X ω ^ 2 / Y ω ∂μ := by
  let c : ℝ := (∫ ω, X ω ∂μ) / (∫ ω, Y ω ∂μ)
  have hpoint : ∀ ω, 0 ≤ X ω ^ 2 / Y ω - 2 * c * X ω + c ^ 2 * Y ω := by
    intro ω
    rcases eq_or_lt_of_le (hY_nonneg ω) with h0 | hpos
    · have hx0 := hY_zero ω h0.symm
      simp [hx0, ← h0]
    · have heq : X ω ^ 2 / Y ω - 2 * c * X ω + c ^ 2 * Y ω = (X ω - c * Y ω) ^ 2 / Y ω := by
        field_simp [hpos.ne']; ring
      rw [heq]; exact div_nonneg (sq_nonneg _) hpos.le
  have hint_nn : 0 ≤ ∫ ω, (X ω ^ 2 / Y ω - 2 * c * X ω + c ^ 2 * Y ω) ∂μ :=
    integral_nonneg hpoint
  have hsub_int : Integrable (fun ω ↦ X ω ^ 2 / Y ω - 2 * c * X ω) μ :=
    hRatio_int.sub (hX_int.const_mul (2 * c))
  rw [integral_add hsub_int (hY_int.const_mul (c ^ 2)),
    integral_sub hRatio_int (hX_int.const_mul (2 * c)), integral_const_mul, integral_const_mul]
    at hint_nn
  have hc_def : c * ∫ ω, Y ω ∂μ = ∫ ω, X ω ∂μ := div_mul_cancel₀ _ hY_pos.ne'
  have hclean :
      (∫ ω, X ω ^ 2 / Y ω ∂μ) - 2 * c * ∫ ω, X ω ∂μ + c ^ 2 * ∫ ω, Y ω ∂μ =
        (∫ ω, X ω ^ 2 / Y ω ∂μ) - (∫ ω, X ω ∂μ) ^ 2 / ∫ ω, Y ω ∂μ := by
    calc
      (∫ ω, X ω ^ 2 / Y ω ∂μ) - 2 * c * ∫ ω, X ω ∂μ + c ^ 2 * ∫ ω, Y ω ∂μ =
          (∫ ω, X ω ^ 2 / Y ω ∂μ) - c * (∫ ω, X ω ∂μ) -
            c * ((∫ ω, X ω ∂μ) - c * ∫ ω, Y ω ∂μ) := by ring
      _ = (∫ ω, X ω ^ 2 / Y ω ∂μ) - (∫ ω, X ω ∂μ) ^ 2 / ∫ ω, Y ω ∂μ := by
          rw [hc_def, sub_self, mul_zero, sub_zero]; simp only [c]; ring
  linarith

/-- All-violated subproblem identity (`\eqref{St_100}`): when `Sᵀ *ᵥ b ≤ (Sᵀ * B) *ᵥ x` and
`(Sᵀ * B) *ᵥ xStar = Sᵀ *ᵥ b`, the numerator in `\eqref{St_10}` equals
`‖(Sᵀ * B) *ᵥ x - Sᵀ *ᵥ b‖_∞²`. -/
theorem st100_linfty_eq {M k' n : ℕ} (hk' : 0 < k')
    (S : Matrix (Fin M) (Fin k') ℝ) (B : Matrix (Fin M) (Fin n) ℝ)
    (b : Fin M → ℝ) (x xStar : Fin n → ℝ)
    (hxStar : (Sᵀ * B) *ᵥ xStar = Sᵀ *ᵥ b)
    (hx_ge : Sᵀ *ᵥ b ≤ (Sᵀ * B) *ᵥ x) :
    let jStar := detMotzkinIndex hk' ((Sᵀ * B) *ᵥ x - Sᵀ *ᵥ b)
    let C := Sᵀ * B
    (sketchedMotzkinStep hk' S B b 1 x - xStar) ⬝ᵥ
        (sketchedMotzkinStep hk' S B b 1 x - xStar) =
      (x - xStar) ⬝ᵥ (x - xStar) -
        (Finset.univ.sup' ⟨⟨0, hk'⟩, Finset.mem_univ _⟩
          (fun j ↦ |(C *ᵥ x - Sᵀ *ᵥ b) j|)) ^ 2 / (C jStar ⬝ᵥ C jStar) := by
  intro jStar C
  have hpos : 0 ≤ (C *ᵥ x - Sᵀ *ᵥ b) jStar := sub_nonneg.mpr (hx_ge jStar)
  have h1 := sketchedMotzkinStep_sub_self_dotProduct_eq_of_eq hk' S B b x xStar hxStar hpos
  dsimp only at h1
  rw [h1]
  congr 3
  refine Finset.sup'_congr _ rfl fun j _ ↦ ?_
  have hsub : C *ᵥ (x - xStar) = C *ᵥ x - Sᵀ *ᵥ b := by rw [Matrix.mulVec_sub, hxStar]
  have hj : 0 ≤ (C *ᵥ x - Sᵀ *ᵥ b) j := sub_nonneg.mpr (hx_ge j)
  rw [hsub, max_eq_left hj, abs_of_nonneg hj]

/-- Minimum singular value lower bound `\eqref{St_15}` (`σ_min(Bhat)^2 * ‖u‖₂² ≤ ‖Bhat *ᵥ u‖₂²`)
via `Matrix.sq_minSingularValue_mul_norm_sq_le`. -/
theorem minSingularValue_sq_mul_dotProduct_le {k' n : ℕ}
    (Bhat : Matrix (Fin k') (Fin n) ℝ) (u : Fin n → ℝ) :
    Bhat.minSingularValue ^ 2 * (u ⬝ᵥ u) ≤ (Bhat *ᵥ u) ⬝ᵥ (Bhat *ᵥ u) := by
  have h := Matrix.sq_minSingularValue_mul_norm_sq_le Bhat (WithLp.toLp 2 u)
  have hu : ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hBu : ‖Bhat.toEuclideanLin (WithLp.toLp 2 u)‖ ^ 2 = (Bhat *ᵥ u) ⬝ᵥ (Bhat *ᵥ u) := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]; rfl
  rwa [hu, hBu] at h

private lemma minSingularValue_sq_le_sum_sq {k' n : ℕ}
    (Bhat : Matrix (Fin k') (Fin n) ℝ) :
    Bhat.minSingularValue ^ 2 ≤ ∑ i₁ : Fin k', ∑ i₂ : Fin n, Bhat i₁ i₂ ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Matrix.minSingularValue_of_isEmpty]
  · let i₀ : Fin n := ⟨0, hn⟩
    let u : Fin n → ℝ := Pi.single i₀ 1
    have hu : u ⬝ᵥ u = 1 := by
      rw [dotProduct, Finset.sum_eq_single i₀]
      · simp [u]
      · intro b _ hb; simp [u, hb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hmul : Bhat *ᵥ u = fun i₁ : Fin k' ↦ Bhat i₁ i₀ := by
      ext i₁; simp [u, Matrix.mulVec_single]
    have hle := minSingularValue_sq_mul_dotProduct_le Bhat u
    rw [hu, mul_one, hmul] at hle
    have hdot : (fun i₁ : Fin k' ↦ Bhat i₁ i₀) ⬝ᵥ (fun i₁ : Fin k' ↦ Bhat i₁ i₀) =
        ∑ i₁ : Fin k', Bhat i₁ i₀ ^ 2 := by
      simp [dotProduct, sq]
    rw [hdot] at hle
    exact hle.trans (Finset.sum_le_sum fun i₁ _ ↦
      Finset.single_le_sum (fun i₂ _ ↦ sq_nonneg (Bhat i₁ i₂)) (Finset.mem_univ i₀))

/-- Repaired single-step contraction factor
`1 - lam * (2 - lam) * c² * (log k' / k') * (σ_min(Bhat)² / ‖Bhat‖_F²)` in `\eqref{St_16}` and
`\eqref{St_17}`. -/
noncomputable def gaussianContractionFactor {k' n : ℕ}
    (Bhat : Matrix (Fin k') (Fin n) ℝ) (lam c : ℝ) : ℝ :=
  1 - lam * (2 - lam) * c ^ 2 * Real.log k' * Bhat.minSingularValue ^ 2 /
    ((k' : ℝ) * ∑ i₁ : Fin k', ∑ i₂ : Fin n, Bhat i₁ i₂ ^ 2)

theorem gaussianContractionFactor_def {k' n : ℕ}
    (Bhat : Matrix (Fin k') (Fin n) ℝ) (lam c : ℝ) :
    gaussianContractionFactor Bhat lam c =
      1 - lam * (2 - lam) * c ^ 2 * Real.log k' * Bhat.minSingularValue ^ 2 /
        ((k' : ℝ) * ∑ i₁ : Fin k', ∑ i₂ : Fin n, Bhat i₁ i₂ ^ 2) := by
  rw [gaussianContractionFactor]

/-- For `0 ≤ c ≤ 1` and `1 ≤ k'`, `gaussianContractionFactor Bhat lam c` is nonnegative. -/
theorem gaussianContractionFactor_nonneg {k' n : ℕ} (hk' : 1 ≤ k')
    (Bhat : Matrix (Fin k') (Fin n) ℝ) (lam : ℝ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    0 ≤ gaussianContractionFactor Bhat lam c := by
  rw [gaussianContractionFactor_def, sub_nonneg]
  set denom : ℝ := (k' : ℝ) * ∑ i₁ : Fin k', ∑ i₂ : Fin n, Bhat i₁ i₂ ^ 2
  have hdenom_nonneg : 0 ≤ denom :=
    mul_nonneg (Nat.cast_nonneg k')
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rcases eq_or_lt_of_le hdenom_nonneg with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · rw [div_le_one hpos]
    have hc_le : c ^ 2 ≤ 1 := by nlinarith
    have hk'_pos : (0 : ℝ) < (k' : ℝ) := by exact_mod_cast hk'
    have hlog_nonneg : 0 ≤ Real.log k' := Real.log_nonneg (by exact_mod_cast hk')
    have hlog_le : Real.log k' ≤ (k' : ℝ) := by linarith [Real.log_le_sub_one_of_pos hk'_pos]
    have hsig_le : Bhat.minSingularValue ^ 2 ≤
        ∑ i₁ : Fin k', ∑ i₂ : Fin n, Bhat i₁ i₂ ^ 2 := minSingularValue_sq_le_sum_sq Bhat
    have hprod1 : lam * (2 - lam) * c ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (lam - 1), mul_nonneg (sq_nonneg (lam - 1)) (sq_nonneg c)]
    have hprod2 : lam * (2 - lam) * c ^ 2 * Real.log k' ≤ (k' : ℝ) := by
      have h1 : lam * (2 - lam) * c ^ 2 * Real.log k' ≤ 1 * Real.log k' :=
        mul_le_mul_of_nonneg_right hprod1 hlog_nonneg
      linarith
    exact mul_le_mul hprod2 hsig_le (sq_nonneg _) (Nat.cast_nonneg k')

/-- For `0 ≤ lam ≤ 2` and `1 ≤ k'`, `gaussianContractionFactor Bhat lam c ≤ 1`. -/
theorem gaussianContractionFactor_le_one {k' n : ℕ} (hk' : 1 ≤ k')
    (Bhat : Matrix (Fin k') (Fin n) ℝ) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam2 : lam ≤ 2) (c : ℝ) :
    gaussianContractionFactor Bhat lam c ≤ 1 := by
  rw [gaussianContractionFactor_def, sub_le_self_iff]
  have hlog_nonneg : 0 ≤ Real.log k' := Real.log_nonneg (by exact_mod_cast hk')
  have hnum : 0 ≤ lam * (2 - lam) * c ^ 2 * Real.log k' * Bhat.minSingularValue ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hlam0 (sub_nonneg.mpr hlam2)) (sq_nonneg c))
      hlog_nonneg) (sq_nonneg _)
  have hden : 0 ≤ (k' : ℝ) * ∑ i₁ : Fin k', ∑ i₂ : Fin n, Bhat i₁ i₂ ^ 2 :=
    mul_nonneg (Nat.cast_nonneg k')
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact div_nonneg hnum hden

/-- Under `0 < lam < 2`, `2 ≤ k'`, `c ≠ 0`, and `0 < Bhat.minSingularValue`,
`gaussianContractionFactor Bhat lam c < 1`. -/
theorem gaussianContractionFactor_lt_one {k' n : ℕ} (hk' : 2 ≤ k')
    (Bhat : Matrix (Fin k') (Fin n) ℝ) {lam c : ℝ}
    (hlam0 : 0 < lam) (hlam2 : lam < 2) (hc : c ≠ 0) (hσ : 0 < Bhat.minSingularValue) :
    gaussianContractionFactor Bhat lam c < 1 := by
  rw [gaussianContractionFactor_def, sub_lt_self_iff]
  have hk'_gt1 : (1 : ℝ) < (k' : ℝ) := by exact_mod_cast (by omega : 1 < k')
  have hlog_pos : 0 < Real.log k' := Real.log_pos hk'_gt1
  have hnum_pos : 0 < lam * (2 - lam) * c ^ 2 * Real.log k' * Bhat.minSingularValue ^ 2 :=
    mul_pos (mul_pos (mul_pos (mul_pos hlam0 (sub_pos.mpr hlam2)) (sq_pos_of_ne_zero hc))
      hlog_pos) (sq_pos_of_ne_zero hσ.ne')
  have hsum_pos : 0 < ∑ i₁ : Fin k', ∑ i₂ : Fin n, Bhat i₁ i₂ ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hσ.ne') (minSingularValue_sq_le_sum_sq Bhat)
  have hden_pos : 0 < (k' : ℝ) * ∑ i₁ : Fin k', ∑ i₂ : Fin n, Bhat i₁ i₂ ^ 2 :=
    mul_pos (by exact_mod_cast (by omega : 0 < k')) hsum_pos
  exact div_pos hnum_pos hden_pos

private lemma measurable_finset_sup' {Ω ι : Type*} [MeasurableSpace Ω] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ t ∈ s, Measurable (f t)) :
    Measurable (fun ω ↦ s.sup' hs (fun t ↦ f t ω)) := by
  induction s using Finset.cons_induction with
  | empty => simp at hs
  | cons a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa using hf a (Finset.mem_cons_self a ∅)
    · have heq : (fun ω ↦ (Finset.cons a s ha).sup' hs (fun t ↦ f t ω)) =
          fun ω ↦ max (f a ω) (s.sup' hs' (fun t ↦ f t ω)) := by
        ext ω; exact Finset.sup'_cons hs' _
      rw [heq]
      exact (hf a (Finset.mem_cons_self a s)).max
        (ih hs' fun t ht ↦ hf t (Finset.mem_cons_of_mem ht))

private lemma gaussianSketch_res_eq {k' n : ℕ} (Bhat : Matrix (Fin k') (Fin n) ℝ)
    (u : Fin n → ℝ) (G : Matrix (Fin k') (Fin k') ℝ) (t : Fin k') :
    ((Gᵀ * Bhat) *ᵥ u) t = ∑ i₁ : Fin k', G i₁ t * (Bhat *ᵥ u) i₁ := by
  simp only [← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, Matrix.vecMul, dotProduct]
  exact Finset.sum_congr rfl fun i₁ _ ↦ mul_comm _ _

private lemma gaussianSketch_measurable_res {k' n : ℕ} (Bhat : Matrix (Fin k') (Fin n) ℝ)
    (u : Fin n → ℝ) (t : Fin k') :
    Measurable (fun G : Matrix (Fin k') (Fin k') ℝ ↦ ((Gᵀ * Bhat) *ᵥ u) t) := by
  simp_rw [gaussianSketch_res_eq Bhat u _ t]
  exact Finset.measurable_sum Finset.univ fun i₁ _ ↦
    (Matrix.measurable_apply (i := i₁) (j := t)).mul_const _

private lemma gaussianSketch_measurable_entry {k' n : ℕ} (Bhat : Matrix (Fin k') (Fin n) ℝ)
    {jStar : Matrix (Fin k') (Fin k') ℝ → Fin k'} (hjStar : Measurable jStar) (i₂ : Fin n) :
    Measurable (fun G : Matrix (Fin k') (Fin k') ℝ ↦ (Gᵀ * Bhat) (jStar G) i₂) := by
  have hmat : ∀ (j : Fin k'),
      Measurable (fun G : Matrix (Fin k') (Fin k') ℝ ↦ (Gᵀ * Bhat) j i₂) := fun j ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.measurable_sum Finset.univ fun i₁ _ ↦
      (Matrix.measurable_apply (i := i₁) (j := j)).mul_const _
  have hrew : (fun G ↦ (Gᵀ * Bhat) (jStar G) i₂) =
      fun G ↦ ∑ t : Fin k', if jStar G = t then (Gᵀ * Bhat) t i₂ else 0 := by
    ext G; simp
  rw [hrew]
  exact Finset.measurable_sum Finset.univ fun t _ ↦
    Measurable.ite (hjStar (measurableSet_singleton t)) (hmat t) measurable_const

private lemma gaussianSketch_Y_int_and_pos {k' n : ℕ} (Bhat : Matrix (Fin k') (Fin n) ℝ)
    (hBhat_ne : Bhat ≠ 0) {jStar : Matrix (Fin k') (Fin k') ℝ → Fin k'}
    (hjStar : Measurable jStar) :
    let Y : Matrix (Fin k') (Fin k') ℝ → ℝ := fun G ↦ ∑ i₂ : Fin n, ((Gᵀ * Bhat) (jStar G) i₂) ^ 2
    Measurable Y ∧ Integrable Y (stdGaussianMatrix k' k') ∧
      0 < ∫ G, Y G ∂(stdGaussianMatrix k' k') := by
  intro Y
  have hY_meas : Measurable Y :=
    Finset.measurable_sum Finset.univ fun i₂ _ ↦
      (gaussianSketch_measurable_entry Bhat hjStar i₂).pow_const 2
  have hY_nonneg : ∀ G, 0 ≤ Y G := fun G ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hY_int : Integrable Y (stdGaussianMatrix k' k') := by
    have hH_int : Integrable (fun G : Matrix (Fin k') (Fin k') ℝ ↦
          ∑ t : Fin k', ∑ i₂ : Fin n, ((Gᵀ * Bhat) t i₂) ^ 2) (stdGaussianMatrix k' k') :=
      integrable_finsetSum _ fun t _ ↦
        integrable_finsetSum _ fun i₂ _ ↦ integrable_sketched_entry_sq Bhat t i₂
    refine hH_int.mono' hY_meas.aestronglyMeasurable (ae_of_all _ fun G ↦ ?_)
    rw [Real.norm_of_nonneg (hY_nonneg G)]
    exact Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ (jStar G))
  have hY_pos : 0 < ∫ G, Y G ∂(stdGaussianMatrix k' k') := by
    obtain ⟨i₁₀, i₂₀, hB0⟩ : ∃ i₁₀ i₂₀, Bhat i₁₀ i₂₀ ≠ 0 := by
      by_contra h; push Not at h; exact hBhat_ne (Matrix.ext h)
    let col₀ : Fin k' → ℝ := fun i₁ ↦ Bhat i₁ i₂₀
    have hcol₀ : col₀ ≠ 0 := fun hzero ↦ hB0 (congrFun hzero i₁₀)
    have hnull_union : stdGaussianMatrix k' k'
        (⋃ t : Fin k', {G : Matrix (Fin k') (Fin k') ℝ | (Gᵀ * Bhat) t i₂₀ = 0}) = 0 :=
      measure_iUnion_null fun t ↦ by
        simpa [Matrix.mul_apply, Matrix.transpose_apply, col₀] using
          measure_sketched_col_dot_eq_zero t hcol₀
    have hsub_null : {G : Matrix (Fin k') (Fin k') ℝ | Y G = 0} ⊆
        ⋃ t : Fin k', {G : Matrix (Fin k') (Fin k') ℝ | (Gᵀ * Bhat) t i₂₀ = 0} := by
      intro G hYG
      have hsq0 : ((Gᵀ * Bhat) (jStar G) i₂₀) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hYG i₂₀ (Finset.mem_univ _)
      exact Set.mem_iUnion.mpr ⟨jStar G, sq_eq_zero_iff.mp hsq0⟩
    have hnull_Y := measure_mono_null hsub_null hnull_union
    have hmeas_zero : MeasurableSet {G : Matrix (Fin k') (Fin k') ℝ | Y G = 0} :=
      hY_meas (measurableSet_singleton 0)
    have hsupp : stdGaussianMatrix k' k' (Function.support Y) ≠ 0 := by
      have hcompl : Function.support Y = {G : Matrix (Fin k') (Fin k') ℝ | Y G = 0}ᶜ := by
        ext G; simp [Function.mem_support]
      rw [hcompl, measure_compl hmeas_zero (measure_ne_top _ _), measure_univ, hnull_Y]
      simp
    exact (integral_pos_iff_support_of_nonneg hY_nonneg hY_int).mpr (pos_iff_ne_zero.mpr hsupp)
  exact ⟨hY_meas, hY_int, hY_pos⟩

private lemma gaussianSketch_res_abs_sum_int {k' n : ℕ}
    (Bhat : Matrix (Fin k') (Fin n) ℝ) (u : Fin n → ℝ) :
    Integrable (fun G : Matrix (Fin k') (Fin k') ℝ ↦ ∑ t : Fin k', |((Gᵀ * Bhat) *ᵥ u) t|)
      (stdGaussianMatrix k' k') := by
  refine integrable_finsetSum _ fun t _ ↦ ?_
  have hint_t : Integrable (fun G : Matrix (Fin k') (Fin k') ℝ ↦ ((Gᵀ * Bhat) *ᵥ u) t)
      (stdGaussianMatrix k' k') := by
    simp_rw [gaussianSketch_res_eq Bhat u _ t]
    exact integrable_finsetSum _ fun i₁ _ ↦ (integrable_entry_stdGaussianMatrix k' i₁ t).mul_const _
  exact hint_t.norm

private lemma gaussianSketch_sup_int {k' n : ℕ} (hk'_pos : 0 < k')
    (Bhat : Matrix (Fin k') (Fin n) ℝ) (u : Fin n → ℝ) :
    Measurable (fun G : Matrix (Fin k') (Fin k') ℝ ↦
        Finset.univ.sup' ⟨⟨0, hk'_pos⟩, Finset.mem_univ _⟩
          (fun t ↦ max (((Gᵀ * Bhat) *ᵥ u) t) 0)) ∧
      Integrable (fun G : Matrix (Fin k') (Fin k') ℝ ↦
          Finset.univ.sup' ⟨⟨0, hk'_pos⟩, Finset.mem_univ _⟩
            (fun t ↦ max (((Gᵀ * Bhat) *ᵥ u) t) 0))
        (stdGaussianMatrix k' k') ∧
      Integrable (fun G : Matrix (Fin k') (Fin k') ℝ ↦
          Finset.univ.sup' ⟨⟨0, hk'_pos⟩, Finset.mem_univ _⟩ (fun t ↦ ((Gᵀ * Bhat) *ᵥ u) t))
        (stdGaussianMatrix k' k') := by
  have hne : (Finset.univ : Finset (Fin k')).Nonempty := ⟨⟨0, hk'_pos⟩, Finset.mem_univ _⟩
  have hres_meas : ∀ t : Fin k',
      Measurable (fun G : Matrix (Fin k') (Fin k') ℝ ↦ ((Gᵀ * Bhat) *ᵥ u) t) :=
    gaussianSketch_measurable_res Bhat u
  have hX_meas : Measurable (fun G : Matrix (Fin k') (Fin k') ℝ ↦
      Finset.univ.sup' hne (fun t ↦ max (((Gᵀ * Bhat) *ᵥ u) t) 0)) :=
    measurable_finset_sup' hne fun t _ ↦ (hres_meas t).max measurable_const
  have hint_sum := gaussianSketch_res_abs_sum_int Bhat u
  have hX_int : Integrable (fun G : Matrix (Fin k') (Fin k') ℝ ↦
      Finset.univ.sup' hne (fun t ↦ max (((Gᵀ * Bhat) *ᵥ u) t) 0))
      (stdGaussianMatrix k' k') := by
    refine hint_sum.mono' hX_meas.aestronglyMeasurable (ae_of_all _ fun G ↦ ?_)
    have hX_nn : 0 ≤ Finset.univ.sup' hne (fun t ↦ max (((Gᵀ * Bhat) *ᵥ u) t) 0) :=
      (le_max_right _ 0).trans
        (Finset.le_sup' (fun t ↦ max (((Gᵀ * Bhat) *ᵥ u) t) 0) (Finset.mem_univ ⟨0, hk'_pos⟩))
    rw [Real.norm_of_nonneg hX_nn]
    exact Finset.sup'_le hne _ fun t _ ↦ (max_le (le_abs_self _) (abs_nonneg _)).trans
      (Finset.single_le_sum (f := fun t' ↦ |((Gᵀ * Bhat) *ᵥ u) t'|)
        (fun t' _ ↦ abs_nonneg _) (Finset.mem_univ t))
  have hX_raw_int : Integrable (fun G : Matrix (Fin k') (Fin k') ℝ ↦
      Finset.univ.sup' hne (fun t ↦ ((Gᵀ * Bhat) *ᵥ u) t)) (stdGaussianMatrix k' k') := by
    refine hint_sum.mono' (measurable_finset_sup' hne fun t _ ↦ hres_meas t).aestronglyMeasurable
      (ae_of_all _ fun G ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have h1 : -(((Gᵀ * Bhat) *ᵥ u) ⟨0, hk'_pos⟩) ≤ |((Gᵀ * Bhat) *ᵥ u) ⟨0, hk'_pos⟩| :=
        neg_le_abs _
      have h2 : |((Gᵀ * Bhat) *ᵥ u) ⟨0, hk'_pos⟩| ≤ ∑ t : Fin k', |((Gᵀ * Bhat) *ᵥ u) t| :=
        Finset.single_le_sum (f := fun t ↦ |((Gᵀ * Bhat) *ᵥ u) t|)
          (fun t _ ↦ abs_nonneg _) (Finset.mem_univ (⟨0, hk'_pos⟩ : Fin k'))
      have h3 : ((Gᵀ * Bhat) *ᵥ u) ⟨0, hk'_pos⟩ ≤
          Finset.univ.sup' hne (fun t ↦ ((Gᵀ * Bhat) *ᵥ u) t) :=
        Finset.le_sup' (fun t ↦ ((Gᵀ * Bhat) *ᵥ u) t) (Finset.mem_univ _)
      linarith
    · exact Finset.sup'_le hne _ fun t _ ↦ (le_abs_self _).trans
        (Finset.single_le_sum (f := fun t' ↦ |((Gᵀ * Bhat) *ᵥ u) t'|)
          (fun t' _ ↦ abs_nonneg _) (Finset.mem_univ t))
  exact ⟨hX_meas, hX_int, hX_raw_int⟩

private lemma gaussianSketchStep_expected_contraction_of_bhat {M k' n : ℕ} (hk' : 2 ≤ k')
    (p : ℕ) (hpk : p + k' ≤ M) (B : Matrix (Fin M) (Fin n) ℝ) (b : Fin M → ℝ)
    (Bhat : Matrix (Fin k') (Fin n) ℝ) (bhat : Fin k' → ℝ)
    (hBhat_eq : Bhat = Matrix.of fun (i : Fin k') (c : Fin n) ↦ B ⟨p + i.val, by omega⟩ c)
    (hbhat_eq : bhat = fun i : Fin k' ↦ b ⟨p + i.val, by omega⟩)
    {lam c₀ : ℝ} (hc₀_pos : 0 < c₀)
    (hc₀_bound : ∀ (k' : ℕ), 2 ≤ k' → ∀ (hne : (Finset.univ : Finset (Fin k')).Nonempty)
        (u : Fin k' → ℝ), c₀ * Real.sqrt (∑ i₁ : Fin k', u i₁ ^ 2) * Real.sqrt (Real.log k') ≤
      ∫ G : Matrix (Fin k') (Fin k') ℝ,
        Finset.univ.sup' hne (fun t : Fin k' ↦ ∑ i₁ : Fin k', G i₁ t * u i₁)
        ∂(stdGaussianMatrix k' k'))
    (hlam0 : 0 ≤ lam) (hlam2 : lam ≤ 2) (x xStar : Fin n → ℝ)
    (hBhat_ne : Bhat ≠ 0) (hxStar : Bhat *ᵥ xStar = bhat) :
    ∫ G : Matrix (Fin k') (Fin k') ℝ,
        (sketchedMotzkinStep (by omega : 0 < k') (gaussianSketchMatrix M k' p G) B b lam x -
            xStar) ⬝ᵥ
          (sketchedMotzkinStep (by omega : 0 < k') (gaussianSketchMatrix M k' p G) B b lam x -
            xStar)
        ∂(stdGaussianMatrix k' k') ≤
      gaussianContractionFactor Bhat lam (min c₀ 1) * ((x - xStar) ⬝ᵥ (x - xStar)) := by
  have hk'_pos : 0 < k' := by omega
  have hne : (Finset.univ : Finset (Fin k')).Nonempty := ⟨⟨0, hk'_pos⟩, Finset.mem_univ _⟩
  let S : Matrix (Fin k') (Fin k') ℝ → Matrix (Fin M) (Fin k') ℝ := gaussianSketchMatrix M k' p
  let u : Fin n → ℝ := x - xStar
  let Bu : Fin k' → ℝ := Bhat *ᵥ u
  let res : Matrix (Fin k') (Fin k') ℝ → Fin k' → ℝ := fun G ↦ (Gᵀ * Bhat) *ᵥ u
  let jStar : Matrix (Fin k') (Fin k') ℝ → Fin k' := fun G ↦ detMotzkinIndex hk'_pos (res G)
  let X : Matrix (Fin k') (Fin k') ℝ → ℝ := fun G ↦ Finset.univ.sup' hne (fun t ↦ max (res G t) 0)
  let Y : Matrix (Fin k') (Fin k') ℝ → ℝ :=
    fun G ↦ ∑ i₂ : Fin n, ((Gᵀ * Bhat) (jStar G) i₂) ^ 2
  let Z : Matrix (Fin k') (Fin k') ℝ → ℝ := fun G ↦
    (sketchedMotzkinStep hk'_pos (S G) B b lam x - xStar) ⬝ᵥ
      (sketchedMotzkinStep hk'_pos (S G) B b lam x - xStar)
  have hS_mul : ∀ G, (S G)ᵀ * B = Gᵀ * Bhat := fun G ↦ by
    rw [gaussianSketchMatrix_transpose_mul p hpk G B, ← hBhat_eq]
  have hS_mulVec : ∀ G, (S G)ᵀ *ᵥ b = Gᵀ *ᵥ bhat := fun G ↦ by
    rw [gaussianSketchMatrix_transpose_mulVec p hpk G b, ← hbhat_eq]
  have hres_eq : ∀ G, ((S G)ᵀ * B) *ᵥ x - (S G)ᵀ *ᵥ b = res G := fun G ↦ by
    rw [hS_mul G, hS_mulVec G, ← hxStar, Matrix.mulVec_mulVec, ← Matrix.mulVec_sub]
  have hjStar_eq : ∀ G, detMotzkinIndex hk'_pos (((S G)ᵀ * B) *ᵥ x - (S G)ᵀ *ᵥ b) = jStar G :=
    fun G ↦ by simp only [jStar, hres_eq G]
  have hX_eq : ∀ G, max ((((S G)ᵀ * B) *ᵥ x - (S G)ᵀ *ᵥ b) (jStar G)) 0 = X G := fun G ↦ by
    rw [hres_eq G]; exact max_detMotzkinIndex_eq_sup' hk'_pos (res G)
  have hZ_point : ∀ G, Z G ≤ u ⬝ᵥ u - lam * (2 - lam) * (X G ^ 2 / Y G) := by
    intro G
    have hxStar_sketch : ((S G)ᵀ * B) *ᵥ xStar ≤ (S G)ᵀ *ᵥ b := by
      rw [hS_mul G, hS_mulVec G, ← Matrix.mulVec_mulVec, hxStar]
    have hstep := sketchedMotzkinStep_sub_self_dotProduct_le hk'_pos (S G) B b hlam0 x xStar
      hxStar_sketch
    dsimp only at hstep
    rw [hjStar_eq G, hX_eq G] at hstep
    have hrow_eq : ((S G)ᵀ * B) (jStar G) ⬝ᵥ ((S G)ᵀ * B) (jStar G) = Y G := by
      rw [hS_mul G]; simp [Y, dotProduct, sq]
    rw [hrow_eq] at hstep
    simpa only [Z, u, mul_div_assoc'] using hstep
  have hjStar_meas : Measurable jStar :=
    measurable_detMotzkinIndex hk'_pos (gaussianSketch_measurable_res Bhat u)
  obtain ⟨hY_meas, hY_int, hY_pos⟩ := gaussianSketch_Y_int_and_pos Bhat hBhat_ne hjStar_meas
  obtain ⟨hX_meas_raw, hX_int_raw, hX_raw_int⟩ := gaussianSketch_sup_int hk'_pos Bhat u
  have hX_meas : Measurable X := hX_meas_raw
  have hX_int : Integrable X (stdGaussianMatrix k' k') := hX_int_raw
  have hY_zero : ∀ G, Y G = 0 → X G = 0 := by
    intro G hYG
    have hrow0 : ∀ i₂ : Fin n, (Gᵀ * Bhat) (jStar G) i₂ = 0 := fun i₂ ↦
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hYG i₂
        (Finset.mem_univ _))
    have hres0 : res G (jStar G) = 0 := by
      simp only [res, Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun i₂ _ ↦ by rw [hrow0 i₂, zero_mul]
    have hXj : X G = max (res G (jStar G)) 0 := (max_detMotzkinIndex_eq_sup' hk'_pos (res G)).symm
    rw [hXj, hres0, max_self]
  have hRatio_int : Integrable (fun G ↦ X G ^ 2 / Y G) (stdGaussianMatrix k' k') := by
    have hY_nonneg : ∀ G, 0 ≤ Y G := fun G ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hmeas : Measurable (fun G ↦ X G ^ 2 / Y G) := (hX_meas.pow_const 2).div hY_meas
    refine (integrable_const (u ⬝ᵥ u)).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun G ↦ ?_)
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hY_nonneg G))]
    rcases eq_or_lt_of_le (hY_nonneg G) with h0 | hpos
    · rw [← h0, hY_zero G h0.symm, zero_pow (by decide), zero_div]
      exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    · have hcs :=
        abs_real_inner_le_norm (WithLp.toLp 2 ((Gᵀ * Bhat) (jStar G))) (WithLp.toLp 2 u)
      have hn1 : ‖WithLp.toLp 2 ((Gᵀ * Bhat) (jStar G))‖ ^ 2 = Y G := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Y, Real.norm_eq_abs, sq_abs]
      have hn2 : ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := by
        rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq, Real.norm_eq_abs]
      have hinn : ((Gᵀ * Bhat) (jStar G) ⬝ᵥ u) ^ 2 =
          inner ℝ (WithLp.toLp 2 ((Gᵀ * Bhat) (jStar G))) (WithLp.toLp 2 u) ^ 2 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      have hcs_sq : ((Gᵀ * Bhat) (jStar G) ⬝ᵥ u) ^ 2 ≤ Y G * (u ⬝ᵥ u) := by
        rw [hinn]
        calc
          inner ℝ (WithLp.toLp 2 ((Gᵀ * Bhat) (jStar G))) (WithLp.toLp 2 u) ^ 2
            ≤ (‖WithLp.toLp 2 ((Gᵀ * Bhat) (jStar G))‖ * ‖WithLp.toLp 2 u‖) ^ 2 := by
                simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcs 2
          _ = ‖WithLp.toLp 2 ((Gᵀ * Bhat) (jStar G))‖ ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2 := by ring
          _ = Y G * (u ⬝ᵥ u) := by rw [hn1, hn2]
      have hX_sq : X G ^ 2 ≤ ((Gᵀ * Bhat) (jStar G) ⬝ᵥ u) ^ 2 := by
        have hXj : X G = max (res G (jStar G)) 0 :=
          (max_detMotzkinIndex_eq_sup' hk'_pos (res G)).symm
        have hdot : res G (jStar G) = (Gᵀ * Bhat) (jStar G) ⬝ᵥ u := rfl
        rw [hXj, hdot]
        rcases le_total ((Gᵀ * Bhat) (jStar G) ⬝ᵥ u) 0 with h | h
        · rw [max_eq_right h, sq, zero_mul]; exact sq_nonneg _
        · rw [max_eq_left h]
      exact (div_le_iff₀ hpos).mpr (hX_sq.trans (by linarith))
  have hZ_rew : ∀ G, Z G = ∑ i₂ : Fin n,
      ((x i₂ - (lam * X G / Y G) * (Gᵀ * Bhat) (jStar G) i₂) - xStar i₂) ^ 2 := by
    intro G
    dsimp only [Z]
    simp only [sketchedMotzkinStep_def, skmSingleStep_def]
    have hrow : ((S G)ᵀ * B) (jStar G) ⬝ᵥ ((S G)ᵀ * B) (jStar G) = Y G := by
      rw [hS_mul G]; simp [Y, dotProduct, sq]
    have hCij : ((S G)ᵀ * B) (jStar G) = (Gᵀ * Bhat) (jStar G) := by rw [hS_mul G]
    have hres_j : ((S G)ᵀ * B) (jStar G) ⬝ᵥ x - ((S G)ᵀ *ᵥ b) (jStar G) = res G (jStar G) := by
      rw [← hres_eq G]; rfl
    have hmax_res : max (res G (jStar G)) 0 = X G :=
      max_detMotzkinIndex_eq_sup' hk'_pos (res G)
    rw [hjStar_eq G, hres_j, hmax_res, hrow, hCij]
    simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sq]
  have hZ_meas : Measurable Z := by
    have hZ_fun : Z = fun G ↦ ∑ i₂ : Fin n,
        ((x i₂ - (lam * X G / Y G) * (Gᵀ * Bhat) (jStar G) i₂) - xStar i₂) ^ 2 :=
      funext hZ_rew
    rw [hZ_fun]
    refine Finset.measurable_sum Finset.univ fun i₂ _ ↦ ?_
    exact (((measurable_const.sub (((measurable_const.mul hX_meas).div hY_meas).mul
      (gaussianSketch_measurable_entry Bhat hjStar_meas i₂))).sub measurable_const)).pow_const 2
  have hZ_int : Integrable Z (stdGaussianMatrix k' k') := by
    refine (integrable_const (u ⬝ᵥ u)).mono' hZ_meas.aestronglyMeasurable (ae_of_all _ fun G ↦ ?_)
    have hZ_nn : 0 ≤ Z G := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    rw [Real.norm_of_nonneg hZ_nn]
    have hterm : 0 ≤ lam * (2 - lam) * (X G ^ 2 / Y G) :=
      mul_nonneg (mul_nonneg hlam0 (sub_nonneg.mpr hlam2))
        (div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    linarith [hZ_point G]
  have hInt_Z : ∫ G, Z G ∂(stdGaussianMatrix k' k') ≤
      u ⬝ᵥ u - lam * (2 - lam) * ∫ G, X G ^ 2 / Y G ∂(stdGaussianMatrix k' k') := by
    have hint_rhs :
        Integrable (fun G ↦ u ⬝ᵥ u - lam * (2 - lam) * (X G ^ 2 / Y G))
          (stdGaussianMatrix k' k') :=
      (integrable_const (u ⬝ᵥ u)).sub (hRatio_int.const_mul (lam * (2 - lam)))
    have h1 := integral_mono hZ_int hint_rhs hZ_point
    rw [integral_sub (integrable_const _) (hRatio_int.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul] at h1
    exact h1
  have hJensen := integral_div_ge_sq_integral_div_integral
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hY_zero hX_int hY_int hRatio_int hY_pos
  have hc_bound_u : min c₀ 1 * Real.sqrt (Bu ⬝ᵥ Bu) * Real.sqrt (Real.log k') ≤
      ∫ G, X G ∂(stdGaussianMatrix k' k') := by
    have hraw_le_X : ∫ G, Finset.univ.sup' hne (fun t ↦ res G t) ∂(stdGaussianMatrix k' k') ≤
        ∫ G, X G ∂(stdGaussianMatrix k' k') :=
      integral_mono hX_raw_int hX_int fun G ↦ Finset.sup'_le hne _ fun t _ ↦
        (le_max_left _ 0).trans (Finset.le_sup' (fun t' ↦ max (res G t') 0) (Finset.mem_univ t))
    have hdot_eq : (∑ i₁ : Fin k', Bu i₁ ^ 2) = Bu ⬝ᵥ Bu := by simp [dotProduct, sq]
    have hraw := hc₀_bound k' hk' hne Bu
    have hrew_raw : (fun G : Matrix (Fin k') (Fin k') ℝ ↦
        Finset.univ.sup' hne (fun t : Fin k' ↦ ∑ i₁ : Fin k', G i₁ t * Bu i₁)) =
        fun G ↦ Finset.univ.sup' hne (fun t ↦ res G t) := by
      ext G; exact Finset.sup'_congr _ rfl fun t _ ↦ (gaussianSketch_res_eq Bhat u G t).symm
    rw [hrew_raw, hdot_eq] at hraw
    have hc_le : min c₀ 1 * Real.sqrt (Bu ⬝ᵥ Bu) * Real.sqrt (Real.log k') ≤
        c₀ * Real.sqrt (Bu ⬝ᵥ Bu) * Real.sqrt (Real.log k') :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    exact hc_le.trans (hraw.trans hraw_le_X)
  have hX_sq_lb : (min c₀ 1) ^ 2 * Real.log k' * Bhat.minSingularValue ^ 2 * (u ⬝ᵥ u) ≤
      (∫ G, X G ∂(stdGaussianMatrix k' k')) ^ 2 := by
    have hsq := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (lt_min hc₀_pos one_pos).le
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) hc_bound_u 2
    have hBu_nn : 0 ≤ Bu ⬝ᵥ Bu := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hlog_nn : 0 ≤ Real.log k' := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k'))
    rw [mul_pow, mul_pow, Real.sq_sqrt hBu_nn, Real.sq_sqrt hlog_nn] at hsq
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (minSingularValue_sq_mul_dotProduct_le Bhat u)
        (sq_nonneg (min c₀ 1)))
      hlog_nn
    linarith
  have hY_ub := integral_sketched_random_row_norm_sq_le Bhat jStar
  have hdiv_le : ((min c₀ 1) ^ 2 * Real.log k' * Bhat.minSingularValue ^ 2 * (u ⬝ᵥ u)) /
        ((k' : ℝ) * ∑ i₁ : Fin k', ∑ i₂ : Fin n, Bhat i₁ i₂ ^ 2) ≤
      (∫ G, X G ∂(stdGaussianMatrix k' k')) ^ 2 /
        ∫ G, Y G ∂(stdGaussianMatrix k' k') :=
    div_le_div₀ (sq_nonneg _) hX_sq_lb hY_pos hY_ub
  have hcomb := mul_le_mul_of_nonneg_left (hdiv_le.trans hJensen)
    (mul_nonneg hlam0 (sub_nonneg.mpr hlam2))
  rw [gaussianContractionFactor_def, sub_mul, one_mul]
  have halg : lam * (2 - lam) *
        (((min c₀ 1) ^ 2 * Real.log k' * Bhat.minSingularValue ^ 2 * (u ⬝ᵥ u)) /
          ((k' : ℝ) * ∑ i₁ : Fin k', ∑ i₂ : Fin n, Bhat i₁ i₂ ^ 2)) =
      lam * (2 - lam) * (min c₀ 1) ^ 2 * Real.log k' * Bhat.minSingularValue ^ 2 /
        ((k' : ℝ) * ∑ i₁ : Fin k', ∑ i₂ : Fin n, Bhat i₁ i₂ ^ 2) * (u ⬝ᵥ u) := by ring
  rw [halg] at hcomb
  exact hInt_Z.trans (sub_le_sub_left hcomb (u ⬝ᵥ u))

/-- **Repaired single-step expected contraction theorem for Gaussian-sketched Block SKM
(`\eqref{St_16}`)**:
there exists an absolute constant `0 < c ≤ 1` such that for any block size `2 ≤ k'`, block offset
`p` with `p + k' ≤ M`, relaxation `0 ≤ lam ≤ 2`, target `xStar` satisfying active equality on the
selected `k' × n` submatrix `Bhat` (`Bhat *ᵥ xStar = bhat`), and nonzero `Bhat ≠ 0`, setting
`S(G) = gaussianSketchMatrix M k' p G`, the expected squared error after one Motzkin sketch step is
at most `gaussianContractionFactor Bhat lam c * ‖x - xStar‖₂²`. -/
theorem gaussianSketchStep_expected_contraction :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ {M k' n : ℕ} (hk' : 2 ≤ k') (p : ℕ) (hpk : p + k' ≤ M)
        (B : Matrix (Fin M) (Fin n) ℝ) (b : Fin M → ℝ)
        {lam : ℝ}, 0 ≤ lam → lam ≤ 2 → ∀ (x xStar : Fin n → ℝ),
        let Bhat : Matrix (Fin k') (Fin n) ℝ := Matrix.of fun i c ↦ B ⟨p + i.val, by omega⟩ c
        let bhat : Fin k' → ℝ := fun i ↦ b ⟨p + i.val, by omega⟩
        Bhat ≠ 0 → Bhat *ᵥ xStar = bhat →
        ∫ G : Matrix (Fin k') (Fin k') ℝ,
            (sketchedMotzkinStep (by omega : 0 < k')
              (gaussianSketchMatrix M k' p G) B b lam x - xStar) ⬝ᵥ
              (sketchedMotzkinStep (by omega : 0 < k')
                (gaussianSketchMatrix M k' p G) B b lam x - xStar)
            ∂(stdGaussianMatrix k' k') ≤
          gaussianContractionFactor Bhat lam c * ((x - xStar) ⬝ᵥ (x - xStar)) := by
  obtain ⟨c₀, hc₀_pos, hc₀_bound⟩ := exists_const_le_integral_sketched_linfty
  refine ⟨min c₀ 1, lt_min hc₀_pos one_pos, min_le_right _ _, ?_⟩
  intro M k' n hk' p hpk B b lam hlam0 hlam2 x xStar Bhat bhat hBhat_ne hxStar
  exact gaussianSketchStep_expected_contraction_of_bhat hk' p hpk B b Bhat bhat rfl rfl hc₀_pos
    hc₀_bound hlam0 hlam2 x xStar hBhat_ne hxStar

/-- Sequence of iterates produced by `K` successive Gaussian-sketched Motzkin steps
(`\eqref{St_17}`) starting from `x₀`, driven by `Gs : Fin K → Matrix (Fin k') (Fin k') ℝ`. -/
noncomputable def gaussianSketchIterates {M k' n : ℕ} (hk' : 0 < k') (p : ℕ)
    (B : Matrix (Fin M) (Fin n) ℝ) (b : Fin M → ℝ) (lam : ℝ) (x₀ : Fin n → ℝ) :
    (K : ℕ) → (Fin K → Matrix (Fin k') (Fin k') ℝ) → Fin n → ℝ
  | 0, _ => x₀
  | K + 1, Gs =>
    sketchedMotzkinStep hk' (gaussianSketchMatrix M k' p (Gs (Fin.last K))) B b lam
      (gaussianSketchIterates hk' p B b lam x₀ K (fun i ↦ Gs i.castSucc))

@[simp]
theorem gaussianSketchIterates_zero {M k' n : ℕ} (hk' : 0 < k') (p : ℕ)
    (B : Matrix (Fin M) (Fin n) ℝ) (b : Fin M → ℝ) (lam : ℝ) (x₀ : Fin n → ℝ)
    (Gs : Fin 0 → Matrix (Fin k') (Fin k') ℝ) :
    gaussianSketchIterates hk' p B b lam x₀ 0 Gs = x₀ := by
  rw [gaussianSketchIterates]

@[simp]
theorem gaussianSketchIterates_succ {M k' n : ℕ} (hk' : 0 < k') (p : ℕ)
    (B : Matrix (Fin M) (Fin n) ℝ) (b : Fin M → ℝ) (lam : ℝ) (x₀ : Fin n → ℝ)
    (K : ℕ) (Gs : Fin (K + 1) → Matrix (Fin k') (Fin k') ℝ) :
    gaussianSketchIterates hk' p B b lam x₀ (K + 1) Gs =
      sketchedMotzkinStep hk' (gaussianSketchMatrix M k' p (Gs (Fin.last K))) B b lam
        (gaussianSketchIterates hk' p B b lam x₀ K (fun i ↦ Gs i.castSucc)) := by
  rw [gaussianSketchIterates]

private lemma measurable_gaussianSketchIterates {M k' n : ℕ} (hk' : 0 < k') (p : ℕ)
    (hpk : p + k' ≤ M) (B : Matrix (Fin M) (Fin n) ℝ) (b : Fin M → ℝ) (lam : ℝ)
    (x₀ : Fin n → ℝ) : ∀ K : ℕ,
    Measurable (gaussianSketchIterates hk' p B b lam x₀ K)
  | 0 => by
    have h0 : gaussianSketchIterates hk' p B b lam x₀ 0 = fun _ ↦ x₀ :=
      funext (gaussianSketchIterates_zero hk' p B b lam x₀)
    rw [h0]; exact measurable_const
  | K + 1 => by
    have hIH := measurable_gaussianSketchIterates hk' p hpk B b lam x₀ K
    let xPrev : (Fin (K + 1) → Matrix (Fin k') (Fin k') ℝ) → Fin n → ℝ :=
      fun Gs ↦ gaussianSketchIterates hk' p B b lam x₀ K (fun i ↦ Gs i.castSucc)
    have hxPrev_meas : Measurable xPrev :=
      hIH.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc)
    let Bhat : Matrix (Fin k') (Fin n) ℝ := Matrix.of fun i c ↦ B ⟨p + i.val, by omega⟩ c
    let bhat : Fin k' → ℝ := fun i ↦ b ⟨p + i.val, by omega⟩
    let res : (Fin (K + 1) → Matrix (Fin k') (Fin k') ℝ) → Fin k' → ℝ :=
      fun Gs ↦ ((Gs (Fin.last K))ᵀ * Bhat) *ᵥ xPrev Gs - (Gs (Fin.last K))ᵀ *ᵥ bhat
    have hres_eq : ∀ (Gs : Fin (K + 1) → Matrix (Fin k') (Fin k') ℝ) (t : Fin k'),
        res Gs t = ∑ i₁ : Fin k', Gs (Fin.last K) i₁ t * ((Bhat *ᵥ xPrev Gs - bhat) i₁) := by
      intro Gs t
      dsimp only [res]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_sub]
      simp only [Matrix.mulVec_transpose, Matrix.vecMul, dotProduct]
      exact Finset.sum_congr rfl fun i₁ _ ↦ mul_comm _ _
    have hG_entry : ∀ a b : Fin k',
        Measurable (fun Gs : Fin (K + 1) → Matrix (Fin k') (Fin k') ℝ ↦ Gs (Fin.last K) a b) :=
      fun a b ↦ (Matrix.measurable_apply (i := a) (j := b)).comp (measurable_pi_apply (Fin.last K))
    have hres_meas : ∀ t : Fin k', Measurable (fun Gs ↦ res Gs t) := by
      intro t
      simp_rw [hres_eq _ t]
      refine Finset.measurable_sum Finset.univ fun i₁ _ ↦ (hG_entry i₁ t).mul ?_
      have hcoord : (fun Gs ↦ (Bhat *ᵥ xPrev Gs - bhat) i₁) =
          fun Gs ↦ (∑ i₂ : Fin n, Bhat i₁ i₂ * xPrev Gs i₂) - bhat i₁ := by
        ext Gs; simp [Matrix.mulVec, dotProduct]
      rw [hcoord]
      exact (Finset.measurable_sum Finset.univ fun i₂ _ ↦
        measurable_const.mul ((measurable_pi_apply i₂).comp hxPrev_meas)).sub measurable_const
    let jStar : (Fin (K + 1) → Matrix (Fin k') (Fin k') ℝ) → Fin k' :=
      fun Gs ↦ detMotzkinIndex hk' (res Gs)
    have hjStar_meas : Measurable jStar := measurable_detMotzkinIndex hk' hres_meas
    have hmat_entry : ∀ (j : Fin k') (i₂ : Fin n),
        Measurable (fun Gs : Fin (K + 1) → Matrix (Fin k') (Fin k') ℝ ↦
          ((Gs (Fin.last K))ᵀ * Bhat) j i₂) := by
      intro j i₂
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.measurable_sum Finset.univ fun i₁ _ ↦ (hG_entry i₁ j).mul_const _
    have hjMat_entry : ∀ i₂ : Fin n,
        Measurable (fun Gs : Fin (K + 1) → Matrix (Fin k') (Fin k') ℝ ↦
          ((Gs (Fin.last K))ᵀ * Bhat) (jStar Gs) i₂) := by
      intro i₂
      have hrew : (fun Gs ↦ ((Gs (Fin.last K))ᵀ * Bhat) (jStar Gs) i₂) =
          fun Gs ↦ ∑ t : Fin k', if jStar Gs = t then ((Gs (Fin.last K))ᵀ * Bhat) t i₂ else 0 := by
        ext Gs; simp
      rw [hrew]
      exact Finset.measurable_sum Finset.univ fun t _ ↦
        Measurable.ite (hjStar_meas (measurableSet_singleton t))
          (hmat_entry t i₂) measurable_const
    have hres_j : Measurable (fun Gs ↦ res Gs (jStar Gs)) := by
      have hrew : (fun Gs ↦ res Gs (jStar Gs)) =
          fun Gs ↦ ∑ t : Fin k', if jStar Gs = t then res Gs t else 0 := by
        ext Gs; simp
      rw [hrew]
      exact Finset.measurable_sum Finset.univ fun t _ ↦
        Measurable.ite (hjStar_meas (measurableSet_singleton t)) (hres_meas t) measurable_const
    have hnorm_j : Measurable (fun Gs : Fin (K + 1) → Matrix (Fin k') (Fin k') ℝ ↦
        ∑ i₂ : Fin n, (((Gs (Fin.last K))ᵀ * Bhat) (jStar Gs) i₂) ^ 2) :=
      Finset.measurable_sum Finset.univ fun i₂ _ ↦ (hjMat_entry i₂).pow_const 2
    refine measurable_pi_iff.mpr fun i₂ ↦ ?_
    have hcoord_step :
        (fun Gs : Fin (K + 1) → Matrix (Fin k') (Fin k') ℝ ↦
          gaussianSketchIterates hk' p B b lam x₀ (K + 1) Gs i₂) =
        fun Gs ↦ xPrev Gs i₂ -
          (lam * max (res Gs (jStar Gs)) 0 /
            ∑ c : Fin n, (((Gs (Fin.last K))ᵀ * Bhat) (jStar Gs) c) ^ 2) *
            ((Gs (Fin.last K))ᵀ * Bhat) (jStar Gs) i₂ := by
      ext Gs
      rw [gaussianSketchIterates_succ, sketchedMotzkinStep_def, skmSingleStep_def,
        gaussianSketchMatrix_transpose_mul p hpk _ B,
        gaussianSketchMatrix_transpose_mulVec p hpk _ b]
      have hdot_res : ((Gs (Fin.last K))ᵀ * Bhat) (jStar Gs) ⬝ᵥ xPrev Gs -
          ((Gs (Fin.last K))ᵀ *ᵥ bhat) (jStar Gs) = res Gs (jStar Gs) := rfl
      have hdot_norm : ((Gs (Fin.last K))ᵀ * Bhat) (jStar Gs) ⬝ᵥ
          ((Gs (Fin.last K))ᵀ * Bhat) (jStar Gs) =
          ∑ c : Fin n, (((Gs (Fin.last K))ᵀ * Bhat) (jStar Gs) c) ^ 2 := by
        simp [dotProduct, sq]
      change xPrev Gs i₂ - lam * max _ 0 / _ * _ = _
      rw [show detMotzkinIndex hk' (((Gs (Fin.last K))ᵀ * Bhat) *ᵥ xPrev Gs -
          (Gs (Fin.last K))ᵀ *ᵥ bhat) = jStar Gs from rfl, hdot_res, hdot_norm]
    rw [hcoord_step]
    exact ((measurable_pi_apply i₂).comp hxPrev_meas).sub
      (((measurable_const.mul (hres_j.max measurable_const)).div hnorm_j).mul (hjMat_entry i₂))

private lemma dotProduct_gaussianSketchIterates_le {M k' n : ℕ} (hk' : 0 < k') (p : ℕ)
    (hpk : p + k' ≤ M) (B : Matrix (Fin M) (Fin n) ℝ) (b : Fin M → ℝ)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam2 : lam ≤ 2) (x₀ xStar : Fin n → ℝ)
    (hxStar : (Matrix.of fun (i : Fin k') (c : Fin n) ↦ B ⟨p + i.val, by omega⟩ c) *ᵥ xStar =
      fun i : Fin k' ↦ b ⟨p + i.val, by omega⟩) :
    ∀ (K : ℕ) (Gs : Fin K → Matrix (Fin k') (Fin k') ℝ),
      (gaussianSketchIterates hk' p B b lam x₀ K Gs - xStar) ⬝ᵥ
          (gaussianSketchIterates hk' p B b lam x₀ K Gs - xStar) ≤
        (x₀ - xStar) ⬝ᵥ (x₀ - xStar)
  | 0, _ => by rw [gaussianSketchIterates_zero]
  | K + 1, Gs => by
    have hIH := dotProduct_gaussianSketchIterates_le hk' p hpk B b hlam0 hlam2 x₀ xStar hxStar K
      (fun i ↦ Gs i.castSucc)
    let S := gaussianSketchMatrix M k' p (Gs (Fin.last K))
    let prev := gaussianSketchIterates hk' p B b lam x₀ K (fun i ↦ Gs i.castSucc)
    have hxStar_sketch : (Sᵀ * B) *ᵥ xStar ≤ Sᵀ *ᵥ b := by
      rw [gaussianSketchMatrix_transpose_mul p hpk _ B,
        gaussianSketchMatrix_transpose_mulVec p hpk _ b, ← Matrix.mulVec_mulVec]
      have hsub : (Matrix.of fun (i : Fin k') (c : Fin n) ↦ B ⟨p + i.val, by omega⟩ c) *ᵥ xStar =
          fun i : Fin k' ↦ b ⟨p + i.val, by omega⟩ := hxStar
      rw [hsub]
    have hstep := sketchedMotzkinStep_sub_self_dotProduct_le hk' S B b hlam0 prev xStar
      hxStar_sketch
    dsimp only at hstep
    have hterm_nn : 0 ≤ lam * (2 - lam) *
        (max (((Sᵀ * B) *ᵥ prev - Sᵀ *ᵥ b) (detMotzkinIndex hk' ((Sᵀ * B) *ᵥ prev - Sᵀ *ᵥ b)))
          0) ^ 2 /
        ((Sᵀ * B) (detMotzkinIndex hk' ((Sᵀ * B) *ᵥ prev - Sᵀ *ᵥ b)) ⬝ᵥ
          (Sᵀ * B) (detMotzkinIndex hk' ((Sᵀ * B) *ᵥ prev - Sᵀ *ᵥ b))) :=
      div_nonneg (mul_nonneg (mul_nonneg hlam0 (sub_nonneg.mpr hlam2)) (sq_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    rw [gaussianSketchIterates_succ]
    exact (hstep.trans (sub_le_self _ hterm_nn)).trans hIH

/-- **Repaired $K$-step geometric convergence rate for Gaussian-sketched Block SKM
(`\eqref{St_17}`)**:
there exists `0 < c ≤ 1` such that for `K` i.i.d. Gaussian sketches under the product law of
`stdGaussianMatrix k' k'`,
`𝔼[‖x_K - x*‖₂²] ≤ (gaussianContractionFactor Bhat lam c) ^ K * ‖x₀ - x*‖₂²`. -/
theorem gaussianSketchIterates_contraction :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ {M k' n : ℕ} (hk' : 2 ≤ k') (p : ℕ) (hpk : p + k' ≤ M)
        (B : Matrix (Fin M) (Fin n) ℝ) (b : Fin M → ℝ)
        {lam : ℝ}, 0 ≤ lam → lam ≤ 2 → ∀ (x₀ xStar : Fin n → ℝ),
        let Bhat : Matrix (Fin k') (Fin n) ℝ := Matrix.of fun i c ↦ B ⟨p + i.val, by omega⟩ c
        let bhat : Fin k' → ℝ := fun i ↦ b ⟨p + i.val, by omega⟩
        Bhat ≠ 0 → Bhat *ᵥ xStar = bhat →
        ∀ K : ℕ,
          ∫ Gs : Fin K → Matrix (Fin k') (Fin k') ℝ,
              (gaussianSketchIterates (by omega : 0 < k') p B b lam x₀ K Gs - xStar) ⬝ᵥ
                (gaussianSketchIterates (by omega : 0 < k') p B b lam x₀ K Gs - xStar)
              ∂(Measure.pi fun _ : Fin K ↦ stdGaussianMatrix k' k') ≤
            gaussianContractionFactor Bhat lam c ^ K * ((x₀ - xStar) ⬝ᵥ (x₀ - xStar)) := by
  obtain ⟨c, hc0, hc1, hstep⟩ := gaussianSketchStep_expected_contraction
  refine ⟨c, hc0, hc1, ?_⟩
  intro M k' n hk' p hpk B b lam hlam0 hlam2 x₀ xStar Bhat bhat hBhat_ne hxStar K
  have hk'_pos : 0 < k' := by omega
  let μ : (K : ℕ) → Measure (Fin K → Matrix (Fin k') (Fin k') ℝ) :=
    fun K ↦ Measure.pi fun _ : Fin K ↦ stdGaussianMatrix k' k'
  let f : (K : ℕ) → (Fin K → Matrix (Fin k') (Fin k') ℝ) → ℝ := fun K Gs ↦
    (gaussianSketchIterates hk'_pos p B b lam x₀ K Gs - xStar) ⬝ᵥ
      (gaussianSketchIterates hk'_pos p B b lam x₀ K Gs - xStar)
  have hf_int : ∀ K : ℕ, Integrable (f K) (μ K) := by
    intro K
    have hf_meas : Measurable (f K) := by
      have hbase := measurable_gaussianSketchIterates hk'_pos p hpk B b lam x₀ K
      refine Finset.measurable_sum Finset.univ fun i₂ _ ↦ ?_
      have hi₂ := ((measurable_pi_apply i₂).comp hbase).sub (measurable_const (a := xStar i₂))
      exact hi₂.mul hi₂
    refine (integrable_const ((x₀ - xStar) ⬝ᵥ (x₀ - xStar))).mono' hf_meas.aestronglyMeasurable
      (ae_of_all _ fun Gs ↦ ?_)
    have hf_nn : 0 ≤ f K Gs := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    rw [Real.norm_of_nonneg hf_nn]
    exact dotProduct_gaussianSketchIterates_le hk'_pos p hpk B b hlam0 hlam2 x₀ xStar hxStar K Gs
  induction K with
  | zero =>
    change ∫ Gs, f 0 Gs ∂(μ 0) ≤ _
    have hf0 : f 0 = fun _ ↦ (x₀ - xStar) ⬝ᵥ (x₀ - xStar) := by ext Gs; simp [f]
    rw [hf0, integral_const, probReal_univ, one_smul, pow_zero, one_mul]
  | succ K ih =>
    let mp := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (K + 1) ↦ stdGaussianMatrix k' k') (Fin.last K)).symm
    let e := (MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (K + 1) ↦ Matrix (Fin k') (Fin k') ℝ) (Fin.last K)).symm
    have he_int : Integrable (f (K + 1) ∘ e) ((stdGaussianMatrix k' k').prod (μ K)) :=
      (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr (hf_int (K + 1))
    have hcomp_eq : ∫ Gs, f (K + 1) Gs ∂(μ (K + 1)) =
        ∫ prev, (∫ G, f (K + 1) (e (G, prev)) ∂(stdGaussianMatrix k' k')) ∂(μ K) := by
      rw [← mp.integral_comp']
      exact integral_prod_symm (f (K + 1) ∘ e) he_int
    have hstep_prev : ∀ prev : Fin K → Matrix (Fin k') (Fin k') ℝ,
        (∫ G, f (K + 1) (e (G, prev)) ∂(stdGaussianMatrix k' k')) ≤
          gaussianContractionFactor Bhat lam c * f K prev := by
      intro prev
      have he_eq : ∀ G : Matrix (Fin k') (Fin k') ℝ,
          f (K + 1) (e (G, prev)) =
            (sketchedMotzkinStep hk'_pos (gaussianSketchMatrix M k' p G) B b lam
              (gaussianSketchIterates hk'_pos p B b lam x₀ K prev) - xStar) ⬝ᵥ
              (sketchedMotzkinStep hk'_pos (gaussianSketchMatrix M k' p G) B b lam
                (gaussianSketchIterates hk'_pos p B b lam x₀ K prev) - xStar) := by
        intro G
        have hlast : e (G, prev) (Fin.last K) = G := by
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        have hcast : (fun i : Fin K ↦ e (G, prev) i.castSucc) = prev := by
          ext i; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        simp only [f, gaussianSketchIterates_succ, hlast, hcast]
      simp_rw [he_eq]
      exact hstep hk' p hpk B b hlam0 hlam2
        (gaussianSketchIterates hk'_pos p B b lam x₀ K prev) xStar hBhat_ne hxStar
    have houter_int : Integrable
        (fun prev ↦ ∫ G, f (K + 1) (e (G, prev)) ∂(stdGaussianMatrix k' k')) (μ K) :=
      he_int.integral_prod_right
    have hfac_nonneg : 0 ≤ gaussianContractionFactor Bhat lam c :=
      gaussianContractionFactor_nonneg (by omega : 1 ≤ k') Bhat lam hc0.le hc1
    calc
      ∫ Gs, f (K + 1) Gs ∂(μ (K + 1))
        = ∫ prev, (∫ G, f (K + 1) (e (G, prev)) ∂(stdGaussianMatrix k' k')) ∂(μ K) :=
            hcomp_eq
      _ ≤ ∫ prev, gaussianContractionFactor Bhat lam c * f K prev ∂(μ K) :=
            integral_mono houter_int ((hf_int K).const_mul _) hstep_prev
      _ = gaussianContractionFactor Bhat lam c * ∫ prev, f K prev ∂(μ K) :=
            integral_const_mul _ _
      _ ≤ gaussianContractionFactor Bhat lam c *
            (gaussianContractionFactor Bhat lam c ^ K * ((x₀ - xStar) ⬝ᵥ (x₀ - xStar))) :=
            mul_le_mul_of_nonneg_left ih hfac_nonneg
      _ = gaussianContractionFactor Bhat lam c ^ (K + 1) * ((x₀ - xStar) ⬝ᵥ (x₀ - xStar)) := by
            rw [pow_succ']; ring

end GaussianConvergence

end Papers.arxiv_2303_09594
