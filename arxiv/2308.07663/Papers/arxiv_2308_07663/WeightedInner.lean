module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Robert M. Polzin, Ilja Klebanov, Nikolas Nüsken, Péter Koltai,
"Coherent set identification via direct low rank maximum likelihood estimation",
arXiv:2308.07663 (v1), https://arxiv.org/abs/2308.07663.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Weighted Euclidean Geometry, Stochastic Matrices, and Discrete KL Divergence

This module formalizes the Section 2 foundational notation and algebraic bridges for
`arXiv:2308.07663v1` (*Coherent set identification via direct low rank maximum likelihood
estimation* by Robert M. Polzin, Ilja Klebanov, Nikolas Nüsken, and Péter Koltai) under
standard Lean axioms:

1. Componentwise vector operations `vecInv`, `vecSqrt`, `vecInvSqrt` and diagonal scaling
   matrices $D_w^{1/2}$, $D_w^{-1/2}$, $D_w^{-1}$.
2. The $w$-weighted inner product $\langle x, y \rangle_w$, squared norm, norm $\|x\|_w$,
   $w$-orthogonality, $w$-orthonormality, $w$-symmetry, Cauchy–Schwarz inequality, and
   isometric transport to `EuclideanSpace ℝ ι` under $D_w^{1/2}$ and $D_w^{-1/2}$.
3. The Frobenius inner product $\langle A, B \rangle_F = \mathrm{tr}(A^\top B)$ paired with
   the canonical Frobenius matrix norm (`Matrix.Norms.Frobenius`), including the binomial and
   Pythagorean identities.
4. Rectangular left stochastic matrices (`IsLeftStochastic`) bridged to `Matrix.colStochastic`,
   strictly positive probability distributions (`IsPosProbDist`) built on
   `ProbabilityTheory.IsProbDist` and `PMF`, subset indicator vectors (`indicatorVec`) bridged
   to `Set.indicator`, and extended discrete Kullback–Leibler divergence
   (`discreteKLDivENNReal`) built on `InformationTheory.discreteKLDiv` and bridged to
   `InformationTheory.klDiv`.

## Main declarations

- `Papers.arxiv_2308_07663.vecInv`, `Papers.arxiv_2308_07663.vecSqrt`,
  `Papers.arxiv_2308_07663.vecInvSqrt`, `Papers.arxiv_2308_07663.diagSqrt`,
  `Papers.arxiv_2308_07663.diagInvSqrt`, `Papers.arxiv_2308_07663.diagInv`
- `Papers.arxiv_2308_07663.weightedInner`, `Papers.arxiv_2308_07663.weightedNormSq`,
  `Papers.arxiv_2308_07663.weightedNorm`, `Papers.arxiv_2308_07663.IsWeightedOrthogonal`,
  `Papers.arxiv_2308_07663.IsWeightedOrthonormal`,
  `Papers.arxiv_2308_07663.IsWeightedSymmetric`
- `Papers.arxiv_2308_07663.frobInner`,
  `Papers.arxiv_2308_07663.frobInner_self_eq_frobenius_norm_sq`,
  `Papers.arxiv_2308_07663.frobenius_norm_sub_sq_of_frobInner_eq_zero`
- `Papers.arxiv_2308_07663.IsPosProbDist`, `Papers.arxiv_2308_07663.IsLeftStochastic`,
  `Papers.arxiv_2308_07663.isLeftStochastic_iff_mem_colStochastic`,
  `Papers.arxiv_2308_07663.indicatorVec`
- `Papers.arxiv_2308_07663.IsVecAbsCont`, `Papers.arxiv_2308_07663.discreteKLDivENNReal`,
  `Papers.arxiv_2308_07663.discreteKLDivENNReal_eq_klDiv_toMeasure`

## Source correspondence

- `\label{section:Setup_and_Notation}` (`bibliography.tex`, lines 274–298): all declarations in
  this module.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_07663

open Function Matrix MeasureTheory ProbabilityTheory InformationTheory Real BigOperators
open NNReal ENNReal
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Componentwise vector scalings and diagonal matrices -/

section Diagonal

variable {ι : Type*}

/-- Componentwise reciprocal vector $w^{-1} = (w_i^{-1})_i$. -/
noncomputable def vecInv (w : ι → ℝ) : ι → ℝ := fun i ↦ (w i)⁻¹

theorem vecInv_def (w : ι → ℝ) : vecInv w = fun i ↦ (w i)⁻¹ := by unfold vecInv; rfl

@[simp, grind =]
theorem vecInv_apply (w : ι → ℝ) (i : ι) : vecInv w i = (w i)⁻¹ := by unfold vecInv; rfl

/-- Componentwise square-root vector $w^{1/2} = (\sqrt{w_i})_i$. -/
noncomputable def vecSqrt (w : ι → ℝ) : ι → ℝ := fun i ↦ √(w i)

theorem vecSqrt_def (w : ι → ℝ) : vecSqrt w = fun i ↦ √(w i) := by unfold vecSqrt; rfl

@[simp, grind =]
theorem vecSqrt_apply (w : ι → ℝ) (i : ι) : vecSqrt w i = √(w i) := by unfold vecSqrt; rfl

/-- Componentwise inverse square-root vector $w^{-1/2} = (\sqrt{w_i}^{-1})_i$. -/
noncomputable def vecInvSqrt (w : ι → ℝ) : ι → ℝ := fun i ↦ (√(w i))⁻¹

theorem vecInvSqrt_def (w : ι → ℝ) : vecInvSqrt w = fun i ↦ (√(w i))⁻¹ := by unfold vecInvSqrt; rfl

@[simp, grind =]
theorem vecInvSqrt_apply (w : ι → ℝ) (i : ι) : vecInvSqrt w i = (√(w i))⁻¹ := by
  unfold vecInvSqrt; rfl

section Decidable

variable [DecidableEq ι]

/-- Diagonal square-root matrix $D_w^{1/2} = \mathrm{diag}(\sqrt{w})$. -/
noncomputable def diagSqrt (w : ι → ℝ) : Matrix ι ι ℝ := Matrix.diagonal (vecSqrt w)

theorem diagSqrt_def (w : ι → ℝ) : diagSqrt w = Matrix.diagonal (vecSqrt w) := by
  unfold diagSqrt; rfl

@[simp, grind =]
theorem diagSqrt_apply_self (w : ι → ℝ) (i : ι) : diagSqrt w i i = √(w i) := by
  simp [diagSqrt_def]

theorem diagSqrt_apply (w : ι → ℝ) (i j : ι) :
    diagSqrt w i j = if i = j then √(w i) else 0 := by
  simp [diagSqrt_def, Matrix.diagonal_apply]

/-- Diagonal inverse square-root matrix $D_w^{-1/2} = \mathrm{diag}(\sqrt{w}^{-1})$. -/
noncomputable def diagInvSqrt (w : ι → ℝ) : Matrix ι ι ℝ := Matrix.diagonal (vecInvSqrt w)

theorem diagInvSqrt_def (w : ι → ℝ) : diagInvSqrt w = Matrix.diagonal (vecInvSqrt w) := by
  unfold diagInvSqrt; rfl

@[simp, grind =]
theorem diagInvSqrt_apply_self (w : ι → ℝ) (i : ι) : diagInvSqrt w i i = (√(w i))⁻¹ := by
  simp [diagInvSqrt_def]

theorem diagInvSqrt_apply (w : ι → ℝ) (i j : ι) :
    diagInvSqrt w i j = if i = j then (√(w i))⁻¹ else 0 := by
  simp [diagInvSqrt_def, Matrix.diagonal_apply]

/-- Diagonal inverse matrix $D_w^{-1} = \mathrm{diag}(w^{-1})$. -/
noncomputable def diagInv (w : ι → ℝ) : Matrix ι ι ℝ := Matrix.diagonal (vecInv w)

theorem diagInv_def (w : ι → ℝ) : diagInv w = Matrix.diagonal (vecInv w) := by unfold diagInv; rfl

@[simp, grind =]
theorem diagInv_apply_self (w : ι → ℝ) (i : ι) : diagInv w i i = (w i)⁻¹ := by
  simp [diagInv_def]

theorem diagInv_apply (w : ι → ℝ) (i j : ι) :
    diagInv w i j = if i = j then (w i)⁻¹ else 0 := by
  simp [diagInv_def, Matrix.diagonal_apply]

/-- The diagonal square-root matrix $D_w^{1/2}$ is symmetric. -/
@[simp]
theorem diagSqrt_transpose (w : ι → ℝ) : (diagSqrt w)ᵀ = diagSqrt w := by
  rw [diagSqrt_def, Matrix.diagonal_transpose]

/-- The diagonal inverse square-root matrix $D_w^{-1/2}$ is symmetric. -/
@[simp]
theorem diagInvSqrt_transpose (w : ι → ℝ) : (diagInvSqrt w)ᵀ = diagInvSqrt w := by
  rw [diagInvSqrt_def, Matrix.diagonal_transpose]

/-- The diagonal inverse matrix $D_w^{-1}$ is symmetric. -/
@[simp]
theorem diagInv_transpose (w : ι → ℝ) : (diagInv w)ᵀ = diagInv w := by
  rw [diagInv_def, Matrix.diagonal_transpose]

end Decidable

section DiagonalMul

variable [Fintype ι] [DecidableEq ι]

/-- For a nonnegative weight vector $w$, $D_w^{1/2} D_w^{1/2} = D_w$. -/
theorem diagSqrt_mul_diagSqrt {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    diagSqrt w * diagSqrt w = Matrix.diagonal w := by
  rw [diagSqrt_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext i
  exact Real.mul_self_sqrt (hw i)

/-- For a strictly positive weight vector $w$, $D_w^{1/2} D_w^{-1/2} = I$. -/
theorem diagSqrt_mul_diagInvSqrt {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    diagSqrt w * diagInvSqrt w = 1 := by
  rw [diagSqrt_def, diagInvSqrt_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i
  exact mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hw i)))

/-- For a strictly positive weight vector $w$, $D_w^{-1/2} D_w^{1/2} = I$. -/
theorem diagInvSqrt_mul_diagSqrt {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    diagInvSqrt w * diagSqrt w = 1 := by
  rw [diagInvSqrt_def, diagSqrt_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i
  exact inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hw i)))

/-- For a strictly positive weight vector $w$, $D_w D_w^{-1} = I$. -/
theorem diagonal_mul_diagInv {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    Matrix.diagonal w * diagInv w = 1 := by
  rw [diagInv_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i
  exact mul_inv_cancel₀ (ne_of_gt (hw i))

/-- For a strictly positive weight vector $w$, $D_w^{-1} D_w = I$. -/
theorem diagInv_mul_diagonal {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    diagInv w * Matrix.diagonal w = 1 := by
  rw [diagInv_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i
  exact inv_mul_cancel₀ (ne_of_gt (hw i))

/-- For a strictly positive weight vector $w$, $D_w^{-1/2} D_w = D_w^{1/2}$. -/
theorem diagInvSqrt_mul_diagonal {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    diagInvSqrt w * Matrix.diagonal w = diagSqrt w := by
  rw [← diagSqrt_mul_diagSqrt (fun i ↦ le_of_lt (hw i)), ← Matrix.mul_assoc,
    diagInvSqrt_mul_diagSqrt hw, Matrix.one_mul]

/-- For a strictly positive weight vector $w$, $D_w D_w^{-1/2} = D_w^{1/2}$. -/
theorem diagonal_mul_diagInvSqrt {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    Matrix.diagonal w * diagInvSqrt w = diagSqrt w := by
  rw [← diagSqrt_mul_diagSqrt (fun i ↦ le_of_lt (hw i)), Matrix.mul_assoc,
    diagSqrt_mul_diagInvSqrt hw, Matrix.mul_one]

/-- For a strictly positive weight vector $w$, $D_w^{1/2} D_w^{-1} = D_w^{-1/2}$. -/
theorem diagSqrt_mul_diagInv {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    diagSqrt w * diagInv w = diagInvSqrt w := by
  rw [← diagInvSqrt_mul_diagonal hw, Matrix.mul_assoc, diagonal_mul_diagInv hw, Matrix.mul_one]

/-- For a strictly positive weight vector $w$, $D_w^{-1} D_w^{1/2} = D_w^{-1/2}$. -/
theorem diagInv_mul_diagSqrt {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    diagInv w * diagSqrt w = diagInvSqrt w := by
  rw [← diagonal_mul_diagInvSqrt hw, ← Matrix.mul_assoc, diagInv_mul_diagonal hw, Matrix.one_mul]

end DiagonalMul

end Diagonal

/-! ### 2. Weighted Euclidean inner product, norm, orthogonality, and Cauchy–Schwarz -/

section WeightedInner

variable {ι κ : Type*} [Fintype ι]

/-- The $w$-weighted inner product $\langle x, y \rangle_w = \sum_i w_i x_i y_i$. -/
def weightedInner (w x y : ι → ℝ) : ℝ := ∑ i, w i * x i * y i

theorem weightedInner_def (w x y : ι → ℝ) : weightedInner w x y = ∑ i, w i * x i * y i := by
  unfold weightedInner; rfl

/-- The squared $w$-weighted norm $\|x\|_w^2 = \langle x, x \rangle_w$. -/
def weightedNormSq (w x : ι → ℝ) : ℝ := weightedInner w x x

theorem weightedNormSq_def (w x : ι → ℝ) : weightedNormSq w x = weightedInner w x x := by
  unfold weightedNormSq; rfl

/-- The $w$-weighted norm $\|x\|_w = \sqrt{\langle x, x \rangle_w}$. -/
noncomputable def weightedNorm (w x : ι → ℝ) : ℝ := √(weightedNormSq w x)

theorem weightedNorm_def (w x : ι → ℝ) : weightedNorm w x = √(weightedNormSq w x) := by
  unfold weightedNorm; rfl

/-- Two vectors $x, y$ are $w$-orthogonal if $\langle x, y \rangle_w = 0$. -/
def IsWeightedOrthogonal (w x y : ι → ℝ) : Prop := weightedInner w x y = 0

@[simp, grind =]
theorem isWeightedOrthogonal_iff {w x y : ι → ℝ} :
    IsWeightedOrthogonal w x y ↔ weightedInner w x y = 0 := Iff.rfl

/-- A family of vectors $(e_k)_{k \in \kappa}$ is $w$-orthonormal if each vector has unit
$w$-norm and distinct vectors in the family are $w$-orthogonal. -/
def IsWeightedOrthonormal (w : ι → ℝ) (e : κ → ι → ℝ) : Prop :=
  (∀ k, weightedNorm w (e k) = 1) ∧ Pairwise fun k l ↦ IsWeightedOrthogonal w (e k) (e l)

@[simp, grind =]
theorem isWeightedOrthonormal_iff {w : ι → ℝ} {e : κ → ι → ℝ} :
    IsWeightedOrthonormal w e ↔
      (∀ k, weightedNorm w (e k) = 1) ∧ Pairwise fun k l ↦ IsWeightedOrthogonal w (e k) (e l) :=
  Iff.rfl

/-- A square matrix $A$ is $w$-symmetric if $\langle A x, y \rangle_w = \langle x, A y \rangle_w$
for all vectors $x, y$. -/
def IsWeightedSymmetric (w : ι → ℝ) (A : Matrix ι ι ℝ) : Prop :=
  ∀ x y, weightedInner w (A.mulVec x) y = weightedInner w x (A.mulVec y)

@[simp, grind =]
theorem isWeightedSymmetric_iff {w : ι → ℝ} {A : Matrix ι ι ℝ} :
    IsWeightedSymmetric w A ↔
      ∀ x y, weightedInner w (A.mulVec x) y = weightedInner w x (A.mulVec y) := Iff.rfl

/-- Symmetry of the $w$-weighted inner product. -/
theorem weightedInner_comm (w x y : ι → ℝ) : weightedInner w x y = weightedInner w y x :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Left additivity of the $w$-weighted inner product. -/
theorem weightedInner_add_left (w x₁ x₂ y : ι → ℝ) :
    weightedInner w (x₁ + x₂) y = weightedInner w x₁ y + weightedInner w x₂ y := by
  rw [weightedInner_def, weightedInner_def, weightedInner_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.add_apply]; ring

/-- Right additivity of the $w$-weighted inner product. -/
theorem weightedInner_add_right (w x y₁ y₂ : ι → ℝ) :
    weightedInner w x (y₁ + y₂) = weightedInner w x y₁ + weightedInner w x y₂ := by
  rw [weightedInner_comm, weightedInner_add_left, weightedInner_comm w x y₁,
    weightedInner_comm w x y₂]

/-- Left scalar linearity of the $w$-weighted inner product. -/
theorem weightedInner_smul_left (w : ι → ℝ) (c : ℝ) (x y : ι → ℝ) :
    weightedInner w (c • x) y = c * weightedInner w x y := by
  rw [weightedInner_def, weightedInner_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Right scalar linearity of the $w$-weighted inner product. -/
theorem weightedInner_smul_right (w : ι → ℝ) (c : ℝ) (x y : ι → ℝ) :
    weightedInner w x (c • y) = c * weightedInner w x y := by
  rw [weightedInner_comm, weightedInner_smul_left, weightedInner_comm]

/-- Representation of the $w$-weighted inner product via $D_w$:
$\langle x, y \rangle_w = x^\top D_w y$. -/
theorem weightedInner_eq_dotProduct_diagonal [DecidableEq ι] (w x y : ι → ℝ) :
    weightedInner w x y = x ⬝ᵥ (Matrix.diagonal w).mulVec y :=
  Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.mulVec_diagonal]; ring

/-- Representation of the $w$-weighted inner product via $D_w^{1/2}$ for nonnegative weights $w$:
$\langle x, y \rangle_w = \langle D_w^{1/2} x, D_w^{1/2} y \rangle_2$. -/
theorem weightedInner_eq_dotProduct_diagSqrt [DecidableEq ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (x y : ι → ℝ) :
    weightedInner w x y = (diagSqrt w).mulVec x ⬝ᵥ (diagSqrt w).mulVec y := by
  rw [weightedInner_def, diagSqrt_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mulVec_diagonal, vecSqrt_apply]
  calc
    w i * x i * y i = (√(w i) * √(w i)) * x i * y i := by rw [Real.mul_self_sqrt (hw i)]
    _ = √(w i) * x i * (√(w i) * y i) := by ring

/-- Explicit coordinate sum formula for the squared $w$-weighted norm. -/
theorem weightedNormSq_eq_sum (w x : ι → ℝ) : weightedNormSq w x = ∑ i, w i * (x i) ^ 2 :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Nonnegativity of `weightedNormSq` for nonnegative weights $w$. -/
theorem weightedNormSq_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (x : ι → ℝ) :
    0 ≤ weightedNormSq w x := by
  rw [weightedNormSq_eq_sum]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg (x i))

/-- Nonnegativity of the $w$-weighted norm. -/
theorem weightedNorm_nonneg (w x : ι → ℝ) : 0 ≤ weightedNorm w x := Real.sqrt_nonneg _

/-- Squaring `weightedNorm` recovers `weightedNormSq` when $w \ge 0$. -/
theorem sq_weightedNorm {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (x : ι → ℝ) :
    (weightedNorm w x) ^ 2 = weightedNormSq w x :=
  Real.sq_sqrt (weightedNormSq_nonneg hw x)

/-- Positive homogeneity of the $w$-weighted norm under scalar multiplication. -/
theorem weightedNorm_smul (w : ι → ℝ) (c : ℝ) (x : ι → ℝ) :
    weightedNorm w (c • x) = |c| * weightedNorm w x := by
  rw [weightedNorm_def, weightedNorm_def, weightedNormSq_def, weightedInner_smul_left,
    weightedInner_smul_right, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  rfl

/-- The Euclidean norm of `WithLp.toLp 2 v` equals $\sqrt{v \cdot v}$. -/
theorem norm_toLp_eq_sqrt_dotProduct (v : ι → ℝ) :
    ‖WithLp.toLp 2 v‖ = √(v ⬝ᵥ v) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [sq]

/-- Bridge from `weightedInner` to the `EuclideanSpace` inner product via $D_w^{1/2}$. -/
theorem weightedInner_eq_inner_toLp_diagSqrt [DecidableEq ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (x y : ι → ℝ) :
    weightedInner w x y =
      ⟪WithLp.toLp 2 ((diagSqrt w).mulVec x), WithLp.toLp 2 ((diagSqrt w).mulVec y)⟫_ℝ := by
  rw [weightedInner_eq_dotProduct_diagSqrt hw, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct_comm]

/-- Bridge from `weightedNorm` to the `EuclideanSpace` norm via $D_w^{1/2}$. -/
theorem weightedNorm_eq_norm_toLp_diagSqrt [DecidableEq ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (x : ι → ℝ) :
    weightedNorm w x = ‖WithLp.toLp 2 ((diagSqrt w).mulVec x)‖ := by
  rw [weightedNorm_def, weightedNormSq_def, weightedInner_eq_dotProduct_diagSqrt hw,
    norm_toLp_eq_sqrt_dotProduct]

/-- For $w > 0$, rescaling by $D_w^{-1/2}$ is an isometry from the Euclidean dot product to the
$w$-weighted inner product: $\langle D_w^{-1/2} x, D_w^{-1/2} y \rangle_w = x \cdot y$. -/
theorem weightedInner_diagInvSqrt_mulVec [DecidableEq ι] {w : ι → ℝ} (hw : ∀ j, 0 < w j)
    (x y : ι → ℝ) :
    weightedInner w ((diagInvSqrt w).mulVec x) ((diagInvSqrt w).mulVec y) = x ⬝ᵥ y := by
  rw [weightedInner_def, diagInvSqrt_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.mulVec_diagonal, vecInvSqrt_apply]
  have hsqrt : √(w j) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hw j))
  have hcancel : w j * (√(w j))⁻¹ * (√(w j))⁻¹ = 1 := by
    calc
      w j * (√(w j))⁻¹ * (√(w j))⁻¹ = (√(w j) * √(w j)) * (√(w j))⁻¹ * (√(w j))⁻¹ := by
        congr 2; exact (Real.mul_self_sqrt (le_of_lt (hw j))).symm
      _ = (√(w j) * (√(w j))⁻¹) * (√(w j) * (√(w j))⁻¹) := by ring
      _ = 1 := by simp [mul_inv_cancel₀ hsqrt]
  rw [show w j * ((√(w j))⁻¹ * x j) * ((√(w j))⁻¹ * y j) =
    (w j * (√(w j))⁻¹ * (√(w j))⁻¹) * (x j * y j) by ring, hcancel, one_mul]

/-- For $w > 0$, $\|D_w^{-1/2} x\|_w^2 = x \cdot x$. -/
theorem weightedNormSq_diagInvSqrt_mulVec [DecidableEq ι] {w : ι → ℝ} (hw : ∀ j, 0 < w j)
    (x : ι → ℝ) :
    weightedNormSq w ((diagInvSqrt w).mulVec x) = x ⬝ᵥ x := by
  rw [weightedNormSq_def, weightedInner_diagInvSqrt_mulVec hw]

/-- For $w > 0$, $\|D_w^{-1/2} x\|_w = \|x\|_2$. -/
theorem weightedNorm_diagInvSqrt_mulVec [DecidableEq ι] {w : ι → ℝ} (hw : ∀ j, 0 < w j)
    (x : ι → ℝ) :
    weightedNorm w ((diagInvSqrt w).mulVec x) = ‖WithLp.toLp 2 x‖ := by
  rw [weightedNorm_def, weightedNormSq_diagInvSqrt_mulVec hw, norm_toLp_eq_sqrt_dotProduct]

/-- For $w > 0$, a family $e_k = D_w^{-1/2} \tilde{e}_k$ is $w$-orthonormal if and only if
$(\tilde{e}_k)_k$ is orthonormal in `EuclideanSpace ℝ ι`. -/
theorem isWeightedOrthonormal_diagInvSqrt_iff [DecidableEq ι] {w : ι → ℝ} (hw : ∀ j, 0 < w j)
    (e : κ → EuclideanSpace ℝ ι) :
    IsWeightedOrthonormal w (fun k ↦ (diagInvSqrt w).mulVec (e k).ofLp) ↔ Orthonormal ℝ e := by
  classical
  rw [isWeightedOrthonormal_iff, orthonormal_iff_ite]
  constructor
  · rintro ⟨hnorm, horth⟩ i j
    split_ifs with hij
    · subst hij
      rw [real_inner_self_eq_norm_sq]
      have h1 := hnorm i
      rw [weightedNorm_diagInvSqrt_mulVec hw] at h1
      change ‖e i‖ = 1 at h1
      rw [h1, one_pow]
    · have h0 : IsWeightedOrthogonal w ((diagInvSqrt w).mulVec (e i).ofLp)
          ((diagInvSqrt w).mulVec (e j).ofLp) := horth hij
      rw [isWeightedOrthogonal_iff, weightedInner_diagInvSqrt_mulVec hw] at h0
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      exact h0
  · intro h
    refine ⟨fun k ↦ ?_, fun k l hkl ↦ ?_⟩
    · rw [weightedNorm_diagInvSqrt_mulVec hw]
      have hk := h k k
      simp only [↓reduceIte, real_inner_self_eq_norm_sq] at hk
      change ‖e k‖ = 1
      nlinarith [norm_nonneg (e k)]
    · change IsWeightedOrthogonal w ((diagInvSqrt w).mulVec (e k).ofLp)
        ((diagInvSqrt w).mulVec (e l).ofLp)
      rw [isWeightedOrthogonal_iff, weightedInner_diagInvSqrt_mulVec hw]
      have h0 := h k l
      simp only [hkl, ↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct_comm] at h0
      exact h0

/-- Cauchy–Schwarz inequality for the $w$-weighted inner product:
$|\langle x, y \rangle_w| \le \|x\|_w \|y\|_w$ for nonnegative weights $w$. -/
theorem abs_weightedInner_le_weightedNorm_mul_weightedNorm {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (x y : ι → ℝ) :
    |weightedInner w x y| ≤ weightedNorm w x * weightedNorm w y := by
  classical
  rw [weightedInner_eq_inner_toLp_diagSqrt hw, weightedNorm_eq_norm_toLp_diagSqrt hw,
    weightedNorm_eq_norm_toLp_diagSqrt hw]
  exact abs_real_inner_le_norm _ _

/-- One-sided Cauchy–Schwarz inequality for the $w$-weighted inner product. -/
theorem weightedInner_le_weightedNorm_mul_weightedNorm {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (x y : ι → ℝ) :
    weightedInner w x y ≤ weightedNorm w x * weightedNorm w y :=
  (le_abs_self _).trans (abs_weightedInner_le_weightedNorm_mul_weightedNorm hw x y)

/-- Normalizing $v$ with positive $w$-norm by $\|v\|_w^{-1}$ yields a unit vector in the
$w$-norm. -/
theorem weightedNorm_inv_smul_eq_one {w v : ι → ℝ} (hpos : 0 < weightedNorm w v) :
    weightedNorm w ((weightedNorm w v)⁻¹ • v) = 1 := by
  rw [weightedNorm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ (ne_of_gt hpos)]

/-- Pairing $v$ of positive $w$-norm against $\|v\|_w^{-1} v$ attains $\|v\|_w$. -/
theorem weightedInner_inv_smul_self {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {v : ι → ℝ}
    (hpos : 0 < weightedNorm w v) :
    weightedInner w ((weightedNorm w v)⁻¹ • v) v = weightedNorm w v := by
  rw [weightedInner_smul_left, ← weightedNormSq_def, ← sq_weightedNorm hw, sq,
    inv_mul_cancel_left₀ (ne_of_gt hpos)]

end WeightedInner

/-! ### 3. Frobenius inner product and canonical `Matrix.Norms.Frobenius` norm -/

section Frobenius

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The Frobenius inner product $\langle A, B \rangle_F = \mathrm{tr}(A^\top B)$ on real
$m \times n$ matrices. -/
def frobInner (A B : Matrix m n ℝ) : ℝ := Matrix.trace (Aᵀ * B)

theorem frobInner_def (A B : Matrix m n ℝ) : frobInner A B = Matrix.trace (Aᵀ * B) := by
  unfold frobInner; rfl

/-- Entrywise double-sum expression for the Frobenius inner product. -/
theorem frobInner_eq_sum (A B : Matrix m n ℝ) : frobInner A B = ∑ i, ∑ j, A i j * B i j := by
  rw [frobInner_def]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- Symmetry of the Frobenius inner product. -/
theorem frobInner_comm (A B : Matrix m n ℝ) : frobInner A B = frobInner B A := by
  rw [frobInner_eq_sum, frobInner_eq_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The squared canonical Frobenius norm (`Matrix.Norms.Frobenius`) equals the entrywise sum of
squares $\sum_{i, j} A_{ij}^2$. -/
theorem frobenius_norm_sq_eq_sum (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, (A i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnn : 0 ≤ ∑ i, ∑ j, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]
  have hexp : (1 / 2 : ℝ) * (2 : ℕ) = 1 := by norm_num
  rw [hexp, Real.rpow_one]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- The Frobenius inner product $\langle A, A \rangle_F$ equals the squared canonical Frobenius
norm `‖A‖ ^ 2`. -/
theorem frobInner_self_eq_frobenius_norm_sq (A : Matrix m n ℝ) :
    frobInner A A = ‖A‖ ^ 2 := by
  rw [frobInner_eq_sum, frobenius_norm_sq_eq_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Binomial expansion of the squared Frobenius norm of a difference:
$\|A - B\|_F^2 = \|A\|_F^2 + \|B\|_F^2 - 2 \langle A, B \rangle_F$. -/
theorem frobenius_norm_sub_sq_eq_add_sub_two_mul_frobInner (A B : Matrix m n ℝ) :
    ‖A - B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * frobInner A B := by
  simp only [frobenius_norm_sq_eq_sum, frobInner_eq_sum, Matrix.sub_apply]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Orthogonal decomposition of the squared Frobenius norm: if $\langle X, Y \rangle_F = 0$,
then $\|X + Y\|_F^2 = \|X\|_F^2 + \|Y\|_F^2$. -/
theorem frobenius_norm_add_sq_of_frobInner_eq_zero {X Y : Matrix m n ℝ}
    (h : frobInner X Y = 0) :
    ‖X + Y‖ ^ 2 = ‖X‖ ^ 2 + ‖Y‖ ^ 2 := by
  have hsub := frobenius_norm_sub_sq_eq_add_sub_two_mul_frobInner X (-Y)
  have hneg : frobInner X (-Y) = -frobInner X Y := by
    simp only [frobInner_eq_sum, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]
  rw [sub_neg_eq_add, norm_neg, hneg, h] at hsub
  linarith

/-- Pythagorean identity for the Frobenius norm: if $\langle A - B, B \rangle_F = 0$, then
$\|A - B\|_F^2 = \|A\|_F^2 - \|B\|_F^2$. -/
theorem frobenius_norm_sub_sq_of_frobInner_eq_zero {A B : Matrix m n ℝ}
    (h : frobInner (A - B) B = 0) :
    ‖A - B‖ ^ 2 = ‖A‖ ^ 2 - ‖B‖ ^ 2 := by
  have hadd := frobenius_norm_add_sq_of_frobInner_eq_zero h
  rw [sub_add_cancel] at hadd
  linarith

end Frobenius

/-! ### 4. Probability distributions, rectangular left stochastic matrices, indicators, and KL -/

section ProbabilityAndKL

variable {ι m n r : Type*}

/-- A vector $p \in \mathbb{R}^\iota$ is a strictly positive probability distribution if it
satisfies `ProbabilityTheory.IsProbDist p` and every coordinate is strictly positive. -/
def IsPosProbDist [Fintype ι] (p : ι → ℝ) : Prop :=
  IsProbDist p ∧ ∀ i, 0 < p i

@[simp, grind =]
theorem isPosProbDist_iff [Fintype ι] {p : ι → ℝ} :
    IsPosProbDist p ↔ IsProbDist p ∧ ∀ i, 0 < p i := Iff.rfl

theorem IsPosProbDist.isProbDist [Fintype ι] {p : ι → ℝ} (hp : IsPosProbDist p) : IsProbDist p :=
  hp.1

theorem IsPosProbDist.pos [Fintype ι] {p : ι → ℝ} (hp : IsPosProbDist p) (i : ι) : 0 < p i :=
  hp.2 i

theorem IsPosProbDist.nonneg [Fintype ι] {p : ι → ℝ} (hp : IsPosProbDist p) (i : ι) : 0 ≤ p i :=
  le_of_lt (hp.2 i)

theorem IsPosProbDist.sum_eq_one [Fintype ι] {p : ι → ℝ} (hp : IsPosProbDist p) : ∑ i, p i = 1 :=
  hp.1.sum_eq_one

theorem IsPosProbDist.ne_zero [Fintype ι] {p : ι → ℝ} (hp : IsPosProbDist p) (i : ι) : p i ≠ 0 :=
  ne_of_gt (hp.2 i)

/-- For any probability distribution $w$, the square-root vector $w^{1/2}$ has unit Euclidean
norm. -/
theorem norm_toLp_vecSqrt_eq_one [Fintype ι] {w : ι → ℝ} (hw : IsProbDist w) :
    ‖WithLp.toLp 2 (vecSqrt w)‖ = 1 := by
  rw [norm_toLp_eq_sqrt_dotProduct]
  have hdot : vecSqrt w ⬝ᵥ vecSqrt w = 1 := by
    rw [← hw.sum_eq_one]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [vecSqrt_apply, Real.mul_self_sqrt (hw.nonneg i)]
  rw [hdot, Real.sqrt_one]

/-- A rectangular matrix $A \in \mathbb{R}^{m \times n}$ is left stochastic (column stochastic) if
all entries are nonnegative and every column sums to $1$. -/
def IsLeftStochastic [Fintype m] (A : Matrix m n ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ ∀ j, ∑ i, A i j = 1

@[simp, grind =]
theorem isLeftStochastic_iff [Fintype m] {A : Matrix m n ℝ} :
    IsLeftStochastic A ↔ (∀ i j, 0 ≤ A i j) ∧ ∀ j, ∑ i, A i j = 1 := Iff.rfl

/-- Bridge to `Mathlib`: for square matrices, `IsLeftStochastic A` is equivalent to membership in
`Matrix.colStochastic ℝ n`. -/
theorem isLeftStochastic_iff_mem_colStochastic [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} :
    IsLeftStochastic A ↔ A ∈ Matrix.colStochastic ℝ n :=
  Matrix.mem_colStochastic_iff_sum.symm

theorem IsLeftStochastic.nonneg [Fintype m] {A : Matrix m n ℝ} (hA : IsLeftStochastic A)
    (i : m) (j : n) : 0 ≤ A i j := hA.1 i j

theorem IsLeftStochastic.col_sum [Fintype m] {A : Matrix m n ℝ} (hA : IsLeftStochastic A)
    (j : n) : ∑ i, A i j = 1 := hA.2 j

/-- Every column of a left stochastic matrix satisfies `ProbabilityTheory.IsProbDist`. -/
theorem IsLeftStochastic.col_isProbDist [Fintype m] {A : Matrix m n ℝ} (hA : IsLeftStochastic A)
    (j : n) : IsProbDist (fun i ↦ A i j) :=
  isProbDist_iff.mpr ⟨fun i ↦ hA.1 i j, hA.2 j⟩

/-- Every entry of a left stochastic matrix is at most $1$. -/
theorem IsLeftStochastic.entry_le_one [Fintype m] {A : Matrix m n ℝ} (hA : IsLeftStochastic A)
    (i : m) (j : n) : A i j ≤ 1 :=
  (hA.col_isProbDist j).le_one i

/-- The product of two rectangular left stochastic matrices is left stochastic. -/
theorem IsLeftStochastic.mul [Fintype m] [Fintype r] {A : Matrix m r ℝ} {B : Matrix r n ℝ}
    (hA : IsLeftStochastic A) (hB : IsLeftStochastic B) :
    IsLeftStochastic (A * B) := by
  refine ⟨fun i j ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (hA.1 i k) (hB.1 k j), fun j ↦ ?_⟩
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  calc
    ∑ k, ∑ i, A i k * B k j = ∑ k, (∑ i, A i k) * B k j :=
      Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_mul]
    _ = ∑ k, B k j := by simp [hA.2]
    _ = 1 := hB.2 j

/-- The identity matrix is left stochastic. -/
theorem IsLeftStochastic.one [Fintype m] [DecidableEq m] : IsLeftStochastic (1 : Matrix m m ℝ) :=
  isLeftStochastic_iff_mem_colStochastic.mpr (Submonoid.one_mem _)

/-- Left stochastic matrices map probability distributions to probability distributions. -/
theorem IsLeftStochastic.mulVec_isProbDist [Fintype m] [Fintype n] {A : Matrix m n ℝ} {p : n → ℝ}
    (hA : IsLeftStochastic A) (hp : IsProbDist p) :
    IsProbDist (A.mulVec p) := by
  rw [isProbDist_iff]
  refine ⟨fun i ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA.1 i j) (hp.nonneg j), ?_⟩
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  calc
    ∑ j, ∑ i, A i j * p j = ∑ j, (∑ i, A i j) * p j :=
      Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_mul]
    _ = ∑ j, p j := by simp [hA.2]
    _ = 1 := hp.sum_eq_one

/-- Subset indicator vector $\mathds{1}_E \in \mathbb{R}^\iota$, taking value $1$ on $E$ and $0$
outside $E$. -/
def indicatorVec [DecidableEq ι] (E : Finset ι) : ι → ℝ :=
  fun i ↦ if i ∈ E then 1 else 0

theorem indicatorVec_def [DecidableEq ι] (E : Finset ι) :
    indicatorVec E = fun i ↦ if i ∈ E then 1 else 0 := by unfold indicatorVec; rfl

@[simp, grind =]
theorem indicatorVec_apply [DecidableEq ι] (E : Finset ι) (i : ι) :
    indicatorVec E i = if i ∈ E then 1 else 0 := by unfold indicatorVec; rfl

/-- Bridge from `indicatorVec E` to `Set.indicator` of the constant-one function. -/
theorem indicatorVec_eq_setIndicator [DecidableEq ι] (E : Finset ι) :
    indicatorVec E = (E : Set ι).indicator 1 := by
  ext i
  simp [Set.indicator_apply]

/-- The $w$-weighted inner product of two indicator vectors equals the weight sum over
$E_1 \cap E_2$. -/
theorem weightedInner_indicatorVec [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (E₁ E₂ : Finset ι) :
    weightedInner w (indicatorVec E₁) (indicatorVec E₂) = ∑ i ∈ E₁ ∩ E₂, w i := by
  rw [weightedInner_def]
  trans ∑ i, if i ∈ E₁ ∩ E₂ then w i else 0
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h1 : i ∈ E₁ <;> by_cases h2 : i ∈ E₂ <;> simp [h1, h2]
  · rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- The squared $w$-weighted norm of $\mathds{1}_E$ equals $\sum_{i \in E} w_i$. -/
theorem weightedNormSq_indicatorVec [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (E : Finset ι) :
    weightedNormSq w (indicatorVec E) = ∑ i ∈ E, w i := by
  rw [weightedNormSq_def, weightedInner_indicatorVec, Finset.inter_self]

/-- Indicator vectors of disjoint subsets are $w$-orthogonal. -/
theorem isWeightedOrthogonal_indicatorVec_of_disjoint [Fintype ι] [DecidableEq ι] (w : ι → ℝ)
    {E₁ E₂ : Finset ι} (h : Disjoint E₁ E₂) :
    IsWeightedOrthogonal w (indicatorVec E₁) (indicatorVec E₂) := by
  rw [isWeightedOrthogonal_iff, weightedInner_indicatorVec,
    Finset.disjoint_iff_inter_eq_empty.mp h, Finset.sum_empty]

/-- Discrete absolute continuity $u \ll v$: $u_i \ne 0 \implies v_i \ne 0$ for all $i$. -/
def IsVecAbsCont (u v : m → ℝ) : Prop := ∀ i, u i ≠ 0 → v i ≠ 0

@[simp, grind =]
theorem isVecAbsCont_iff {u v : m → ℝ} : IsVecAbsCont u v ↔ ∀ i, u i ≠ 0 → v i ≠ 0 := Iff.rfl

/-- Extended nonnegative real Kullback–Leibler divergence $\mathrm{D_{KL}}(u \| v) \in [0, \infty]$
between discrete vectors, equal to `ENNReal.ofReal (InformationTheory.discreteKLDiv u v)` when
$u \ll v$ and $\infty$ otherwise. -/
noncomputable def discreteKLDivENNReal [Fintype m] (u v : m → ℝ) : ℝ≥0∞ := by
  classical
  exact if IsVecAbsCont u v then ENNReal.ofReal (discreteKLDiv u v) else ⊤

theorem discreteKLDivENNReal_def [Fintype m] (u v : m → ℝ) :
    discreteKLDivENNReal u v = by
      classical
      exact if IsVecAbsCont u v then ENNReal.ofReal (discreteKLDiv u v) else ⊤ := by
  unfold discreteKLDivENNReal; rfl

/-- When $u \ll v$, `discreteKLDivENNReal u v` agrees with
`ENNReal.ofReal (InformationTheory.discreteKLDiv u v)`. -/
theorem discreteKLDivENNReal_of_isVecAbsCont [Fintype m] {u v : m → ℝ} (h : IsVecAbsCont u v) :
    discreteKLDivENNReal u v = ENNReal.ofReal (discreteKLDiv u v) := by
  rw [discreteKLDivENNReal_def]; split_ifs; rfl

/-- When $u$ is not absolutely continuous with respect to $v$, `discreteKLDivENNReal u v = ⊤`. -/
theorem discreteKLDivENNReal_of_not_isVecAbsCont [Fintype m] {u v : m → ℝ}
    (h : ¬IsVecAbsCont u v) : discreteKLDivENNReal u v = ⊤ := by
  rw [discreteKLDivENNReal_def]; split_ifs; rfl

@[simp]
theorem discreteKLDivENNReal_self [Fintype m] (u : m → ℝ) : discreteKLDivENNReal u u = 0 := by
  rw [discreteKLDivENNReal_of_isVecAbsCont (fun _ h ↦ h), discreteKLDiv_self, ENNReal.ofReal_zero]

/-- Bridge to `InformationTheory.klDiv`: for probability distributions $u, v$, the extended
discrete Kullback–Leibler divergence `discreteKLDivENNReal u v` coincides with the measure-theoretic
Kullback–Leibler divergence `InformationTheory.klDiv` of the associated probability measures. -/
theorem discreteKLDivENNReal_eq_klDiv_toMeasure [Fintype m] [MeasurableSpace m]
    [MeasurableSingletonClass m] {u v : m → ℝ} (hu : IsProbDist u) (hv : IsProbDist v) :
    discreteKLDivENNReal u v = klDiv hu.toPMF.toMeasure hv.toPMF.toMeasure := by
  by_cases habs : IsVecAbsCont u v
  · rw [discreteKLDivENNReal_of_isVecAbsCont habs]
    have hsub : hu.toPMF.support ⊆ hv.toPMF.support := by
      intro i hi
      rw [PMF.mem_support_iff, IsProbDist.toPMF_apply, ne_eq, ENNReal.ofReal_eq_zero] at hi ⊢
      push Not at hi ⊢
      exact lt_of_le_of_ne (hv.nonneg i) (Ne.symm (habs i (ne_of_gt hi)))
    have hce := pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv hu.toPMF hv.toPMF
    rw [pmfCrossEntropy_fintype hsub, pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal] at hce
    have hsh_nn : 0 ≤ pmfShannonEntropyReal hu.toPMF := pmfShannonEntropyReal_nonneg hu.toPMF
    have hkl_nn : 0 ≤ discreteKLDiv u v :=
      discreteKLDiv_nonneg hu.nonneg hv.nonneg hu.sum_eq_one hv.sum_eq_one
        (fun x hvx ↦ by_contra fun hux ↦ habs x hux hvx)
    have hsum_eq : (∑ x : m, -(hu.toPMF x).toReal * Real.log (hv.toPMF x).toReal) =
        pmfShannonEntropyReal hu.toPMF + discreteKLDiv u v := by
      rw [pmfShannonEntropyReal_def, discreteKLDiv_eq_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [IsProbDist.toReal_toPMF_apply, Real.negMulLog]
      by_cases hui : u i = 0
      · simp [hui]
      · have hvi : v i ≠ 0 := habs i hui
        rw [Real.log_div hui hvi]
        ring
    rw [hsum_eq, ENNReal.ofReal_add hsh_nn hkl_nn] at hce
    exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp hce
  · rw [discreteKLDivENNReal_of_not_isVecAbsCont habs]
    symm
    apply klDiv_of_not_ac
    intro hac
    apply habs
    intro i hui hvi
    have hmeas_v : hv.toPMF.toMeasure {i} = 0 := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i),
        IsProbDist.toPMF_apply, hvi, ENNReal.ofReal_zero]
    have hmeas_u : hu.toPMF.toMeasure {i} = 0 := hac hmeas_v
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i),
      IsProbDist.toPMF_apply, ENNReal.ofReal_eq_zero] at hmeas_u
    exact hui (le_antisymm hmeas_u (hu.nonneg i))

end ProbabilityAndKL

end Papers.arxiv_2308_07663
