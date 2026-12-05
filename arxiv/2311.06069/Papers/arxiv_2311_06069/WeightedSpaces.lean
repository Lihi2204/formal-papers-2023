module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérémy Briant, Paul Mycek, Mayeul
   Destouches, Olivier Goux, Serge Gratton, Selime Gürol, Ehouarn Simon, Anthony T. Weaver, "A
   filtered multilevel Monte Carlo method for estimating the expectation of cell-centered
   discretized random fields", arXiv:2311.06069, https://arxiv.org/abs/2311.06069, DOI:
   https://doi.org/10.1615/Int.J.UncertaintyQuantification.2025057754. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.Probability.MonteCarlo.Multilevel.Hilbert
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Weighted Hilbert Spaces, Weighted Frobenius Norms, and Covariance Trace Identities

Discrete weighted Hilbert spaces `WeightedVec W` on $\mathbb{R}^n$, Cholesky factor isometries
to canonical Euclidean space, matrix-induced continuous linear operators, weighted vector and
Frobenius norms with orthogonal-projection invariance, and covariance-trace formulas used across
Sections 2–4 of Briant et al. (`arXiv:2311.06069`).

## Source correspondence

- `body-final.tex`:
  - Section 2.3: `weightedVecInner`, `weightedInner`,
    `WeightedVec`, `WeightedVec.instInnerProductSpace`,
    `exists_isUnit_mul_transpose_eq_of_posDef`, `weightedInner_eq_transpose_mulVec_dotProduct`,
    `WeightedVec.linearEquivEuclidean`, `WeightedVec.linearIsometryEquivEuclidean`,
    `WeightedVec.matrixCLM`, `WeightedVec.norm_matrixCLM_eq_of_transpose_mul_mul`.
  - Section 3.1: `weightedVecNormSq`, `weightedVecNorm`,
    `weightedFrobeniusNormSq`, `weightedFrobeniusNorm`, `weightedVecNormSq_orthog_proj`,
    `weightedFrobeniusNormSq_orthog_proj`, `centeredRV`, `secondMomentMatrix`, `covarianceMatrix`,
    `integral_weightedVecNormSq_mulVec_eq_trace`,
    `integral_weightedVecNormSq_mulVec_eq_weightedFrobeniusNormSq`, `weightedVecVariance`,
    `weightedVecVariance_eq_hilbertVariance`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_06069

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace RealInnerProductSpace MatrixOrder

section WeightedNormsAndFrobenius

/-- Weighted inner product `uᵀ * W * v` on coordinate vectors `ι → ℝ`. -/
def weightedVecInner {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ) (u v : ι → ℝ) : ℝ :=
  u ⬝ᵥ (W *ᵥ v)

theorem weightedVecInner_def {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ) (u v : ι → ℝ) :
    weightedVecInner W u v = u ⬝ᵥ (W *ᵥ v) := rfl

@[simp, grind =] theorem weightedVecInner_apply {ι : Type*} [Fintype ι]
    (W : Matrix ι ι ℝ) (u v : ι → ℝ) : weightedVecInner W u v = u ⬝ᵥ (W *ᵥ v) := rfl

/-- Squared `W`-weighted Euclidean vector norm `xᵀ * W * x` on `ι → ℝ`. -/
def weightedVecNormSq {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  x ⬝ᵥ (W *ᵥ x)

theorem weightedVecNormSq_def {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ) (x : ι → ℝ) :
    weightedVecNormSq W x = x ⬝ᵥ (W *ᵥ x) := rfl

@[simp, grind =] theorem weightedVecNormSq_apply {ι : Type*} [Fintype ι]
    (W : Matrix ι ι ℝ) (x : ι → ℝ) : weightedVecNormSq W x = x ⬝ᵥ (W *ᵥ x) := rfl

/-- `W`-weighted Euclidean vector norm `√(xᵀ * W * x)` on `ι → ℝ`. -/
noncomputable def weightedVecNorm {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  Real.sqrt (weightedVecNormSq W x)

theorem weightedVecNorm_def {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ) (x : ι → ℝ) :
    weightedVecNorm W x = Real.sqrt (weightedVecNormSq W x) := rfl

@[simp, grind =] theorem weightedVecNorm_apply {ι : Type*} [Fintype ι]
    (W : Matrix ι ι ℝ) (x : ι → ℝ) :
    weightedVecNorm W x = Real.sqrt (weightedVecNormSq W x) := rfl

theorem weightedVecNorm_eq_weightedNorm {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : weightedVecNorm W x = Matrix.weightedNorm W (WithLp.toLp 2 x) := by
  rw [weightedVecNorm_def, weightedVecNormSq_def, Matrix.weightedNorm_def]
  congr 1
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
    starRingEnd_apply, star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem weightedVecNormSq_eq_norm_toLp {n : ℕ} {V W : Matrix (Fin n) (Fin n) ℝ}
    (hW : V * Vᵀ = W) (x : Fin n → ℝ) :
    weightedVecNormSq W x = ‖WithLp.toLp 2 (Vᵀ *ᵥ x)‖ ^ 2 := by
  rw [weightedVecNormSq_def, ← hW, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, PiLp.norm_sq_eq_of_L2]
  simp [dotProduct, sq]

theorem weightedVecNormSq_mulVec_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix ι ι ℝ) (A : Matrix ι κ ℝ) (x : κ → ℝ) :
    weightedVecNormSq W (A *ᵥ x) = weightedVecNormSq (Aᵀ * W * A) x := by
  calc weightedVecNormSq W (A *ᵥ x)
      = (A *ᵥ x) ⬝ᵥ (W *ᵥ (A *ᵥ x)) := weightedVecNormSq_def W (A *ᵥ x)
    _ = (x ᵥ* Aᵀ) ⬝ᵥ (W *ᵥ (A *ᵥ x)) := by rw [Matrix.vecMul_transpose]
    _ = x ⬝ᵥ (Aᵀ *ᵥ (W *ᵥ (A *ᵥ x))) := (Matrix.dotProduct_mulVec _ _ _).symm
    _ = weightedVecNormSq (Aᵀ * W * A) x := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rfl

/-- Squared `W`-weighted Frobenius norm `tr(Fᵀ * W * F)` for `F : Matrix m n ℝ`. -/
def weightedFrobeniusNormSq {m n : Type*} [Fintype m] [Fintype n] (W : Matrix m m ℝ)
    (F : Matrix m n ℝ) : ℝ := (Fᵀ * W * F).trace

theorem weightedFrobeniusNormSq_def {m n : Type*} [Fintype m] [Fintype n]
    (W : Matrix m m ℝ) (F : Matrix m n ℝ) :
    weightedFrobeniusNormSq W F = (Fᵀ * W * F).trace := rfl

@[simp, grind =] theorem weightedFrobeniusNormSq_apply {m n : Type*} [Fintype m] [Fintype n]
    (W : Matrix m m ℝ) (F : Matrix m n ℝ) :
    weightedFrobeniusNormSq W F = (Fᵀ * W * F).trace := rfl

/-- `W`-weighted Frobenius norm `√tr(Fᵀ * W * F)` for `F : Matrix m n ℝ`. -/
noncomputable def weightedFrobeniusNorm {m n : Type*} [Fintype m] [Fintype n]
    (W : Matrix m m ℝ) (F : Matrix m n ℝ) : ℝ :=
  Real.sqrt (weightedFrobeniusNormSq W F)

theorem weightedFrobeniusNorm_def {m n : Type*} [Fintype m] [Fintype n]
    (W : Matrix m m ℝ) (F : Matrix m n ℝ) :
    weightedFrobeniusNorm W F = Real.sqrt (weightedFrobeniusNormSq W F) := rfl

@[simp, grind =] theorem weightedFrobeniusNorm_apply {m n : Type*} [Fintype m] [Fintype n]
    (W : Matrix m m ℝ) (F : Matrix m n ℝ) :
    weightedFrobeniusNorm W F = Real.sqrt (weightedFrobeniusNormSq W F) := rfl

theorem weightedFrobeniusNormSq_one_eq_frobenius_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (F : Matrix m n ℝ) :
    weightedFrobeniusNormSq (1 : Matrix m m ℝ) F = ‖F‖ ^ 2 := by
  rw [weightedFrobeniusNormSq_def, Matrix.mul_one,
    ← Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, real_inner_self_eq_norm_sq]

theorem weightedFrobeniusNorm_one_eq_frobenius_norm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (F : Matrix m n ℝ) :
    weightedFrobeniusNorm (1 : Matrix m m ℝ) F = ‖F‖ := by
  rw [weightedFrobeniusNorm_def, weightedFrobeniusNormSq_one_eq_frobenius_norm_sq,
    Real.sqrt_sq (norm_nonneg F)]

theorem weightedFrobeniusNormSq_eq_frobenius_mul {m k n : Type*} [Fintype m] [Fintype k]
    [Fintype n] {V : Matrix m k ℝ} {W : Matrix m m ℝ} (hW : V * Vᵀ = W) (F : Matrix m n ℝ) :
    weightedFrobeniusNormSq W F = ‖Vᵀ * F‖ ^ 2 := by
  rw [weightedFrobeniusNormSq_def, ← hW]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Fᵀ V (Vᵀ * F),
    ← show (Vᵀ * F)ᵀ = Fᵀ * V by simp [Matrix.transpose_mul],
    ← Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, real_inner_self_eq_norm_sq]

theorem weightedFrobeniusNormSq_nonneg_of_posSemidef {m n : Type*} [Fintype m] [Fintype n]
    {W : Matrix m m ℝ} (hW : W.PosSemidef) (F : Matrix m n ℝ) :
    0 ≤ weightedFrobeniusNormSq W F := by
  rw [weightedFrobeniusNormSq_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (hW.conjTranspose_mul_mul_same F).trace_nonneg

theorem weightedFrobeniusNormSq_smul_left {m n : Type*} [Fintype m] [Fintype n] (c : ℝ)
    (W : Matrix m m ℝ) (F : Matrix m n ℝ) :
    weightedFrobeniusNormSq (c • W) F = c * weightedFrobeniusNormSq W F := by
  rw [weightedFrobeniusNormSq_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]
  rfl

theorem weightedFrobeniusNormSq_mul_eq {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    (W : Matrix m m ℝ) (A : Matrix m k ℝ) (F : Matrix k n ℝ) :
    weightedFrobeniusNormSq W (A * F) = weightedFrobeniusNormSq (Aᵀ * W * A) F := by
  simp only [weightedFrobeniusNormSq_def, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Orthogonal invariance of the squared `W`-weighted vector norm under `W`-orthogonal `Q`. -/
theorem weightedVecNormSq_orthog_proj {n : ℕ} {V W Q : Matrix (Fin n) (Fin n) ℝ}
    (hW : V * Vᵀ = W) (hQ₁ : Q * W * Qᵀ = 1) (hQ₂ : Qᵀ * W * Q = 1) (x : Fin n → ℝ) :
    weightedVecNormSq W (Qᵀ *ᵥ (Vᵀ *ᵥ x)) = weightedVecNormSq W x ∧
      weightedVecNormSq W (Q *ᵥ (Vᵀ *ᵥ x)) = weightedVecNormSq W x ∧
      weightedVecNormSq W (Qᵀ *ᵥ x) = weightedVecNormSq 1 x ∧
      weightedVecNormSq W (Q *ᵥ x) = weightedVecNormSq 1 x :=
  ⟨by rw [weightedVecNormSq_mulVec_eq, Matrix.transpose_transpose, hQ₁,
      weightedVecNormSq_mulVec_eq, Matrix.transpose_transpose, Matrix.mul_one, hW],
   by rw [weightedVecNormSq_mulVec_eq, hQ₂, weightedVecNormSq_mulVec_eq,
      Matrix.transpose_transpose, Matrix.mul_one, hW],
   by rw [weightedVecNormSq_mulVec_eq, Matrix.transpose_transpose, hQ₁],
   by rw [weightedVecNormSq_mulVec_eq, hQ₂]⟩

/-- Orthogonal invariance of the `W`-weighted vector norm under `W`-orthogonal `Q`. -/
theorem weightedVecNorm_orthog_proj {n : ℕ} {V W Q : Matrix (Fin n) (Fin n) ℝ}
    (hW : V * Vᵀ = W) (hQ₁ : Q * W * Qᵀ = 1) (hQ₂ : Qᵀ * W * Q = 1) (x : Fin n → ℝ) :
    weightedVecNorm W (Qᵀ *ᵥ (Vᵀ *ᵥ x)) = weightedVecNorm W x ∧
      weightedVecNorm W (Q *ᵥ (Vᵀ *ᵥ x)) = weightedVecNorm W x ∧
      weightedVecNorm W (Qᵀ *ᵥ x) = weightedVecNorm 1 x ∧
      weightedVecNorm W (Q *ᵥ x) = weightedVecNorm 1 x := by
  simp only [weightedVecNorm_def, weightedVecNormSq_orthog_proj hW hQ₁ hQ₂ x, and_self]

/-- Orthogonal invariance of the squared `W`-weighted Frobenius norm under `W`-orthogonal `Q`. -/
theorem weightedFrobeniusNormSq_orthog_proj {n k : ℕ} {V W Q : Matrix (Fin n) (Fin n) ℝ}
    (hW : V * Vᵀ = W) (hQ₁ : Q * W * Qᵀ = 1) (hQ₂ : Qᵀ * W * Q = 1)
    (F : Matrix (Fin n) (Fin k) ℝ) :
    weightedFrobeniusNormSq W (Qᵀ * Vᵀ * F) = weightedFrobeniusNormSq W F ∧
      weightedFrobeniusNormSq W (Q * Vᵀ * F) = weightedFrobeniusNormSq W F ∧
      weightedFrobeniusNormSq W (Qᵀ * F) = weightedFrobeniusNormSq 1 F ∧
      weightedFrobeniusNormSq W (Q * F) = weightedFrobeniusNormSq 1 F :=
  ⟨by rw [Matrix.mul_assoc, weightedFrobeniusNormSq_mul_eq, Matrix.transpose_transpose, hQ₁,
      weightedFrobeniusNormSq_mul_eq, Matrix.transpose_transpose, Matrix.mul_one, hW],
   by rw [Matrix.mul_assoc, weightedFrobeniusNormSq_mul_eq, hQ₂,
      weightedFrobeniusNormSq_mul_eq, Matrix.transpose_transpose, Matrix.mul_one, hW],
   by rw [weightedFrobeniusNormSq_mul_eq, Matrix.transpose_transpose, hQ₁],
   by rw [weightedFrobeniusNormSq_mul_eq, hQ₂]⟩

/-- Orthogonal invariance of the `W`-weighted Frobenius norm under `W`-orthogonal `Q`. -/
theorem weightedFrobeniusNorm_orthog_proj {n k : ℕ} {V W Q : Matrix (Fin n) (Fin n) ℝ}
    (hW : V * Vᵀ = W) (hQ₁ : Q * W * Qᵀ = 1) (hQ₂ : Qᵀ * W * Q = 1)
    (F : Matrix (Fin n) (Fin k) ℝ) :
    weightedFrobeniusNorm W (Qᵀ * Vᵀ * F) = weightedFrobeniusNorm W F ∧
      weightedFrobeniusNorm W (Q * Vᵀ * F) = weightedFrobeniusNorm W F ∧
      weightedFrobeniusNorm W (Qᵀ * F) = weightedFrobeniusNorm 1 F ∧
      weightedFrobeniusNorm W (Q * F) = weightedFrobeniusNorm 1 F := by
  simp only [weightedFrobeniusNorm_def, weightedFrobeniusNormSq_orthog_proj hW hQ₁ hQ₂ F,
    and_self]

end WeightedNormsAndFrobenius

section DiscreteWeightedHilbert

/-- Weighted inner product $\langle \mathbf{u}, \mathbf{v} \rangle_{\mathbf{W}} =
\mathbf{u}^\top \mathbf{W} \mathbf{v}$ on `EuclideanSpace ℝ (Fin n)`. -/
def weightedInner {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : ℝ := u.ofLp ⬝ᵥ W *ᵥ v.ofLp

theorem weightedInner_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : weightedInner W u v = u.ofLp ⬝ᵥ W *ᵥ v.ofLp := rfl

@[simp, grind =] lemma weightedInner_apply {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : weightedInner W u v = u.ofLp ⬝ᵥ W *ᵥ v.ofLp := rfl

theorem weightedInner_eq_inner_toEuclideanLin {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : weightedInner W u v = ⟪u, W.toEuclideanLin v⟫_ℝ := by
  rw [weightedInner_apply, ← inner_toEuclideanCLM]; rfl

theorem weightedInner_self_eq_weightedNorm_sq {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosSemidef) (u : EuclideanSpace ℝ (Fin n)) :
    weightedInner W u u = Matrix.weightedNorm W u ^ 2 := by
  rw [weightedNorm_sq_of_posSemidef hW, weightedInner_eq_inner_toEuclideanLin]

@[grind =] theorem weightedInner_one {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    weightedInner (1 : Matrix (Fin n) (Fin n) ℝ) u v = ⟪u, v⟫_ℝ := by
  rw [weightedInner_eq_inner_toEuclideanLin]; simp [toEuclideanLin, toLpLin_one]

theorem weightedInner_comm_of_isSymm {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (u v : EuclideanSpace ℝ (Fin n)) : weightedInner W u v = weightedInner W v u := by
  rw [weightedInner_eq_inner_toEuclideanLin, inner_toEuclideanLin_comm_of_isSymm hW,
    ← weightedInner_eq_inner_toEuclideanLin]

/-- Existence of an invertible Cholesky factor `V` with `W = V * Vᵀ` for SPD `W`. -/
theorem exists_isUnit_mul_transpose_eq_of_posDef {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosDef) : ∃ V : Matrix (Fin n) (Fin n) ℝ, IsUnit V ∧ W = V * Vᵀ := by
  refine ⟨hW.posSemidef.choleskyLowerᵀ, ?_, ?_⟩
  · simpa only [isUnit_iff_isUnit_det, det_transpose] using
      (isUnit_iff_isUnit_det _).mp (isUnit_choleskyLower_of_posDef hW)
  · simpa only [transpose_transpose] using hW.posSemidef.eq_transpose_choleskyLower_mul_self

/-- Weighted inner product factored as $\langle V^\top u, V^\top v \rangle_{I_n}$ when
$W = V V^\top$. -/
theorem weightedInner_eq_transpose_mulVec_dotProduct {n : ℕ} {W V : Matrix (Fin n) (Fin n) ℝ}
    (hW : W = V * Vᵀ) (u v : EuclideanSpace ℝ (Fin n)) :
    weightedInner W u v = (Vᵀ *ᵥ u.ofLp) ⬝ᵥ (Vᵀ *ᵥ v.ofLp) ∧
      weightedInner W u v = ⟪Vᵀ.toEuclideanLin u, Vᵀ.toEuclideanLin v⟫_ℝ := by
  have h1 : weightedInner W u v = (Vᵀ *ᵥ u.ofLp) ⬝ᵥ (Vᵀ *ᵥ v.ofLp) := by
    rw [weightedInner_apply, hW, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  refine ⟨h1, ?_⟩
  rw [weightedInner_eq_inner_toEuclideanLin, hW, mul_toEuclideanLin_apply,
    inner_toEuclideanLin_eq_inner_transpose]

/-- Type synonym of $\mathbb{R}^n$ equipped with the $\mathbf{W}$-weighted inner product. -/
@[ext] structure WeightedVec {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) where
  /-- Underlying vector in standard Euclidean space `EuclideanSpace ℝ (Fin n)`. -/
  toEuclidean : EuclideanSpace ℝ (Fin n)

namespace WeightedVec

section ModuleStructure

variable {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}

instance instAddCommGroup : AddCommGroup (WeightedVec W) where
  zero := ⟨0⟩
  add u v := ⟨u.toEuclidean + v.toEuclidean⟩
  neg u := ⟨-u.toEuclidean⟩
  sub u v := ⟨u.toEuclidean - v.toEuclidean⟩
  nsmul k u := ⟨k • u.toEuclidean⟩
  zsmul k u := ⟨k • u.toEuclidean⟩
  add_assoc _ _ _ := by ext i; exact add_assoc _ _ _
  zero_add _ := by ext i; exact zero_add _
  add_zero _ := by ext i; exact add_zero _
  nsmul_zero _ := by ext i; exact zero_nsmul _
  nsmul_succ k u := by
    ext i; change ((k + 1) • u.toEuclidean).ofLp i = (k • u.toEuclidean + u.toEuclidean).ofLp i
    rw [succ_nsmul]
  neg_add_cancel _ := by ext i; exact neg_add_cancel _
  zsmul_zero' _ := by ext i; exact zero_zsmul _
  zsmul_succ' k u := by
    ext i; change ((k.succ : ℤ) • u.toEuclidean).ofLp i = (k • u.toEuclidean + u.toEuclidean).ofLp i
    rw [Nat.cast_succ, add_zsmul, one_zsmul, natCast_zsmul]
  zsmul_neg' k u := by
    ext i; change ((Int.negSucc k) • u.toEuclidean).ofLp i = (-(k.succ • u.toEuclidean)).ofLp i
    rw [negSucc_zsmul]
  add_comm _ _ := by ext i; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext i; exact sub_eq_add_neg _ _

instance instModule : Module ℝ (WeightedVec W) where
  smul c u := ⟨c • u.toEuclidean⟩
  one_smul _ := by ext i; exact one_smul ℝ _
  mul_smul a b _ := by ext i; exact mul_smul a b _
  smul_zero a := by ext i; exact smul_zero a
  smul_add a _ _ := by ext i; exact smul_add a _ _
  add_smul a b _ := by ext i; exact add_smul a b _
  zero_smul _ := by ext i; exact zero_smul ℝ _

@[simp] lemma zero_toEuclidean : (0 : WeightedVec W).toEuclidean = 0 := rfl
@[simp] lemma add_toEuclidean (u v : WeightedVec W) :
    (u + v).toEuclidean = u.toEuclidean + v.toEuclidean := rfl
@[simp] lemma neg_toEuclidean (u : WeightedVec W) : (-u).toEuclidean = -u.toEuclidean := rfl
@[simp] lemma sub_toEuclidean (u v : WeightedVec W) :
    (u - v).toEuclidean = u.toEuclidean - v.toEuclidean := rfl
@[simp] lemma smul_toEuclidean (c : ℝ) (u : WeightedVec W) :
    (c • u).toEuclidean = c • u.toEuclidean := rfl

/-- Underlying linear equivalence between `WeightedVec W` and `EuclideanSpace ℝ (Fin n)`. -/
def linearEquivEuclidean (W : Matrix (Fin n) (Fin n) ℝ) :
    WeightedVec W ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun := toEuclidean
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] lemma linearEquivEuclidean_apply (W : Matrix (Fin n) (Fin n) ℝ)
    (u : WeightedVec W) : linearEquivEuclidean W u = u.toEuclidean := rfl

@[simp, grind =] lemma linearEquivEuclidean_symm_apply (W : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : (linearEquivEuclidean W).symm y = ⟨y⟩ := rfl

instance instFiniteDimensional : FiniteDimensional ℝ (WeightedVec W) :=
  Module.Finite.equiv (linearEquivEuclidean W).symm

end ModuleStructure

section HilbertStructure

variable {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}

/-- Inner-product-space core inducing the `W`-weighted Hilbert norm for SPD `W`. -/
@[instance_reducible]
noncomputable def weightedInnerCore (hW : W.PosDef) : InnerProductSpace.Core ℝ (WeightedVec W) where
  inner u v := weightedInner W u.toEuclidean v.toEuclidean
  conj_inner_symm u v := by
    simpa only [conj_trivial] using
      (weightedInner_comm_of_isSymm hW.isHermitian.isSymm u.toEuclidean v.toEuclidean).symm
  re_inner_nonneg u := by
    simpa only [RCLike.re_to_real, weightedInner_apply, star_trivial] using
      hW.posSemidef.dotProduct_mulVec_nonneg u.toEuclidean.ofLp
  add_left u v w := by
    change (u.toEuclidean + v.toEuclidean).ofLp ⬝ᵥ W *ᵥ w.toEuclidean.ofLp =
      u.toEuclidean.ofLp ⬝ᵥ W *ᵥ w.toEuclidean.ofLp +
      v.toEuclidean.ofLp ⬝ᵥ W *ᵥ w.toEuclidean.ofLp
    rw [WithLp.ofLp_add, add_dotProduct]
  smul_left u v r := by
    simp only [weightedInner_apply, smul_toEuclidean, conj_trivial]
    change (r • u.toEuclidean.ofLp) ⬝ᵥ W *ᵥ v.toEuclidean.ofLp =
      r * (u.toEuclidean.ofLp ⬝ᵥ W *ᵥ v.toEuclidean.ofLp)
    rw [smul_dotProduct, smul_eq_mul]
  definite u hu := by
    by_contra hne
    have hofLp : u.toEuclidean.ofLp ≠ 0 := fun h ↦
      hne (WeightedVec.ext (WithLp.ofLp_injective 2 h))
    have hpos : 0 < weightedInner W u.toEuclidean u.toEuclidean := by
      simpa only [weightedInner_apply, star_trivial] using hW.dotProduct_mulVec_pos hofLp
    exact (hu ▸ hpos).false

noncomputable instance instNormedAddCommGroup [Fact W.PosDef] :
    NormedAddCommGroup (WeightedVec W) :=
  (weightedInnerCore (Fact.out : W.PosDef)).toNormedAddCommGroup

noncomputable instance instInnerProductSpace [Fact W.PosDef] :
    InnerProductSpace ℝ (WeightedVec W) :=
  InnerProductSpace.ofCore (weightedInnerCore (Fact.out : W.PosDef)).toCore

instance instCompleteSpace [Fact W.PosDef] : CompleteSpace (WeightedVec W) :=
  FiniteDimensional.completeSpace ℝ (WeightedVec W)

noncomputable instance instMeasurableSpace [Fact W.PosDef] : MeasurableSpace (WeightedVec W) :=
  borel (WeightedVec W)

instance instBorelSpace [Fact W.PosDef] : BorelSpace (WeightedVec W) := ⟨rfl⟩

@[simp, grind =] theorem inner_eq [Fact W.PosDef] (u v : WeightedVec W) :
    ⟪u, v⟫_ℝ = weightedInner W u.toEuclidean v.toEuclidean := rfl

theorem norm_eq_weightedNorm [Fact W.PosDef] (u : WeightedVec W) :
    ‖u‖ = Matrix.weightedNorm W u.toEuclidean := by
  have hsq : ‖u‖ ^ 2 = Matrix.weightedNorm W u.toEuclidean ^ 2 := by
    rw [← real_inner_self_eq_norm_sq u, inner_eq,
      weightedInner_self_eq_weightedNorm_sq (Fact.out : W.PosDef).posSemidef]
  exact (sq_eq_sq₀ (norm_nonneg u) (weightedNorm_nonneg W u.toEuclidean)).mp hsq

/-- Linear isometry equivalence $u \mapsto V^\top u$ from `WeightedVec W` to
`EuclideanSpace ℝ (Fin n)` when $W = V V^\top$ with invertible $V$. -/
noncomputable def linearIsometryEquivEuclidean [Fact W.PosDef] {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : IsUnit V) (hW : W = V * Vᵀ) : WeightedVec W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toLinearEquiv :=
    { toFun := fun u ↦ Vᵀ.toEuclideanLin u.toEuclidean
      invFun := fun y ↦ ⟨(Vᵀ)⁻¹.toEuclideanLin y⟩
      left_inv := fun u ↦ by
        apply WeightedVec.ext; dsimp only
        have hVT : IsUnit Vᵀ := by simpa only [isUnit_iff_isUnit_det, det_transpose] using hV
        rw [← mul_toEuclideanLin_apply, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hVT)]
        simp [toEuclideanLin, toLpLin_one]
      right_inv := fun y ↦ by
        dsimp only
        have hVT : IsUnit Vᵀ := by simpa only [isUnit_iff_isUnit_det, det_transpose] using hV
        rw [← mul_toEuclideanLin_apply, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hVT)]
        simp [toEuclideanLin, toLpLin_one]
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  norm_map' := fun u ↦ by
    have hnormSq : ‖Vᵀ.toEuclideanLin u.toEuclidean‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← (weightedInner_eq_transpose_mulVec_dotProduct hW _ _).2,
        ← inner_eq, real_inner_self_eq_norm_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnormSq

@[simp, grind =] theorem linearIsometryEquivEuclidean_apply [Fact W.PosDef]
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : IsUnit V) (hW : W = V * Vᵀ) (u : WeightedVec W) :
    linearIsometryEquivEuclidean hV hW u = Vᵀ.toEuclideanLin u.toEuclidean := rfl

theorem hilbertVariance_linearIsometryEquivEuclidean {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Fact W.PosDef] {V : Matrix (Fin n) (Fin n) ℝ} (hV : IsUnit V)
    (hW : W = V * Vᵀ) (Y : Ω → WeightedVec W) :
    hilbertVariance (fun ω ↦ linearIsometryEquivEuclidean hV hW (Y ω)) μ =
      hilbertVariance Y μ :=
  hilbertVariance_isometry_comp
    (linearIsometryEquivEuclidean hV hW).toLinearIsometry.toContinuousLinearMap
    (linearIsometryEquivEuclidean hV hW).norm_map Y μ

/-- Continuous linear map between weighted Hilbert spaces induced by a matrix `A`. -/
noncomputable def matrixCLM {m n : ℕ} {W₀ : Matrix (Fin n) (Fin n) ℝ}
    {W₁ : Matrix (Fin m) (Fin m) ℝ} [Fact W₀.PosDef] [Fact W₁.PosDef]
    (A : Matrix (Fin m) (Fin n) ℝ) : WeightedVec W₀ →L[ℝ] WeightedVec W₁ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ ⟨A.toEuclideanLin u.toEuclidean⟩
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp }

@[simp, grind =] theorem matrixCLM_apply {m n : ℕ} {W₀ : Matrix (Fin n) (Fin n) ℝ}
    {W₁ : Matrix (Fin m) (Fin m) ℝ} [Fact W₀.PosDef] [Fact W₁.PosDef]
    (A : Matrix (Fin m) (Fin n) ℝ) (u : WeightedVec W₀) :
    (matrixCLM (W₀ := W₀) (W₁ := W₁) A u).toEuclidean = A.toEuclideanLin u.toEuclidean := rfl

@[simp] lemma matrixCLM_ofLp {m n : ℕ} {W₀ : Matrix (Fin n) (Fin n) ℝ}
    {W₁ : Matrix (Fin m) (Fin m) ℝ} [Fact W₀.PosDef] [Fact W₁.PosDef]
    (A : Matrix (Fin m) (Fin n) ℝ) (u : WeightedVec W₀) :
    (matrixCLM (W₀ := W₀) (W₁ := W₁) A u).toEuclidean.ofLp = A *ᵥ u.toEuclidean.ofLp := rfl

/-- Prolongation norm preservation `‖P u‖_{W₁} = ‖u‖_{W₀}` when `Pᵀ * W₁ * P = W₀`. -/
theorem norm_matrixCLM_eq_of_transpose_mul_mul {m n : ℕ} {W₀ : Matrix (Fin n) (Fin n) ℝ}
    {W₁ : Matrix (Fin m) (Fin m) ℝ} [Fact W₀.PosDef] [Fact W₁.PosDef]
    {P : Matrix (Fin m) (Fin n) ℝ} (hP : Pᵀ * W₁ * P = W₀) (u : WeightedVec W₀) :
    ‖matrixCLM (W₀ := W₀) (W₁ := W₁) P u‖ = ‖u‖ := by
  have hsq : ‖matrixCLM (W₀ := W₀) (W₁ := W₁) P u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_eq, inner_eq,
      weightedInner_apply, weightedInner_apply, matrixCLM_apply]
    set x := u.toEuclidean.ofLp
    have hPmul : (P.toEuclideanLin u.toEuclidean).ofLp = P *ᵥ x := rfl
    rw [hPmul]
    calc P *ᵥ x ⬝ᵥ W₁ *ᵥ (P *ᵥ x)
        = (x ᵥ* Pᵀ) ⬝ᵥ W₁ *ᵥ (P *ᵥ x) := by rw [← vecMul_transpose]
      _ = x ⬝ᵥ (Pᵀ *ᵥ (W₁ *ᵥ (P *ᵥ x))) := (dotProduct_mulVec x Pᵀ _).symm
      _ = x ⬝ᵥ ((Pᵀ * W₁ * P) *ᵥ x) := by simp only [Matrix.mul_assoc, mulVec_mulVec]
      _ = x ⬝ᵥ W₀ *ᵥ x := by rw [hP]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end HilbertStructure

end WeightedVec

end DiscreteWeightedHilbert

section RandomVectorCovariance

/-- Centered random vector `X - E[X]` under measure `μ`. -/
noncomputable def centeredRV {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (X : Ω → ι → ℝ) (μ : Measure Ω) (ω : Ω) : ι → ℝ := X ω - ∫ ω', X ω' ∂μ

theorem centeredRV_def {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (X : Ω → ι → ℝ) (μ : Measure Ω) (ω : Ω) : centeredRV X μ ω = X ω - ∫ ω', X ω' ∂μ := rfl

@[simp, grind =] theorem centeredRV_apply {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (X : Ω → ι → ℝ) (μ : Measure Ω) (ω : Ω) (i : ι) :
    centeredRV X μ ω i = X ω i - (∫ ω', X ω' ∂μ) i := rfl

/-- Second-moment matrix `E[Xdot Xdotᵀ]` of a random vector `Xdot : Ω → ι → ℝ`. -/
noncomputable def secondMomentMatrix {Ω ι : Type*} [MeasurableSpace Ω]
    (Xdot : Ω → ι → ℝ) (μ : Measure Ω) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∫ ω, Xdot ω i * Xdot ω j ∂μ

@[simp, grind =] theorem secondMomentMatrix_apply {Ω ι : Type*} [MeasurableSpace Ω]
    (Xdot : Ω → ι → ℝ) (μ : Measure Ω) (i j : ι) :
    secondMomentMatrix Xdot μ i j = ∫ ω, Xdot ω i * Xdot ω j ∂μ := rfl

/-- Covariance matrix `E[(X - E[X]) (X - E[X])ᵀ]` of `X : Ω → ι → ℝ`. -/
noncomputable def covarianceMatrix {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (X : Ω → ι → ℝ) (μ : Measure Ω) : Matrix ι ι ℝ :=
  secondMomentMatrix (centeredRV X μ) μ

@[simp, grind =] theorem covarianceMatrix_apply {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (X : Ω → ι → ℝ) (μ : Measure Ω) (i j : ι) :
    covarianceMatrix X μ i j = ∫ ω, centeredRV X μ ω i * centeredRV X μ ω j ∂μ := rfl

private lemma memLp_coord {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    {X : Ω → ι → ℝ} (hX : MemLp X 2 μ) (i : ι) : MemLp (fun ω ↦ X ω i) 2 μ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp_memLp' hX

theorem posSemidef_secondMomentMatrix {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {Xdot : Ω → ι → ℝ} (hX : MemLp Xdot 2 μ) :
    (secondMomentMatrix Xdot μ).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨by
    ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, secondMomentMatrix_apply]
    congr 1; funext ω; ring, fun z ↦ ?_⟩
  have hc : ∀ i j : ι, Integrable (fun ω ↦ z i * z j * (Xdot ω i * Xdot ω j)) μ :=
    fun i j ↦ ((memLp_coord hX i).integrable_mul (memLp_coord hX j)).const_mul _
  rw [show star z ⬝ᵥ (secondMomentMatrix Xdot μ *ᵥ z) =
      ∫ ω, (∑ i : ι, z i * Xdot ω i) ^ 2 ∂μ by
    simp only [dotProduct, Matrix.mulVec, star_trivial, secondMomentMatrix_apply, Finset.mul_sum]
    rw [show (∑ i, ∑ j, z i * ((∫ ω, Xdot ω i * Xdot ω j ∂μ) * z j)) =
        ∑ i, ∑ j, ∫ ω, z i * z j * (Xdot ω i * Xdot ω j) ∂μ from
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        rw [mul_comm _ (z _), ← mul_assoc, ← integral_const_mul]]
    simp_rw [fun i ↦ (integral_finsetSum Finset.univ fun j _ ↦ hc i j).symm]
    rw [← integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hc i j]
    congr 1; funext ω; rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact integral_nonneg fun _ ↦ sq_nonneg _

theorem posSemidef_covarianceMatrix {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ι → ℝ} (hX : MemLp X 2 μ) :
    (covarianceMatrix X μ).PosSemidef :=
  posSemidef_secondMomentMatrix (hX.sub (memLp_const _))

/-- Random-matrix trace identity: `E[‖F *ᵥ Xdot‖_W^2] = tr(Fᵀ * W * F * E[Xdot Xdotᵀ])`. -/
theorem integral_weightedVecNormSq_mulVec_eq_trace {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] {μ : Measure Ω} (W : Matrix ι ι ℝ) (F : Matrix ι κ ℝ)
    {Xdot : Ω → κ → ℝ} (hX : MemLp Xdot 2 μ) :
    ∫ ω, weightedVecNormSq W (F *ᵥ Xdot ω) ∂μ =
      (Fᵀ * W * F * secondMomentMatrix Xdot μ).trace := by
  set A : Matrix κ κ ℝ := Fᵀ * W * F
  have hint : ∀ i j : κ, Integrable (fun ω ↦ A i j * (Xdot ω i * Xdot ω j)) μ :=
    fun i j ↦ ((memLp_coord hX i).integrable_mul (memLp_coord hX j)).const_mul _
  rw [show (fun ω ↦ weightedVecNormSq W (F *ᵥ Xdot ω)) =
      fun ω ↦ ∑ i : κ, ∑ j : κ, A i j * (Xdot ω i * Xdot ω j) by
    funext ω; rw [weightedVecNormSq_mulVec_eq]
    simp only [weightedVecNormSq_def, dotProduct, Matrix.mulVec, A, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
    integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, secondMomentMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (∫ a, ∑ j, A i j * (Xdot a i * Xdot a j) ∂μ) = _
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint i j]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul]; congr 2; funext ω; ring

/-- Weighted Frobenius reformulation: if `G_half * G_halfᵀ = secondMomentMatrix Xdot μ`, then
`E[‖F *ᵥ Xdot‖_W^2] = ‖F * G_half‖_{F, W}^2`. -/
theorem integral_weightedVecNormSq_mulVec_eq_weightedFrobeniusNormSq {Ω ι κ ρ : Type*}
    [MeasurableSpace Ω] [Fintype ι] [Fintype κ] [Fintype ρ] {μ : Measure Ω}
    (W : Matrix ι ι ℝ) (F : Matrix ι κ ℝ) {Xdot : Ω → κ → ℝ} (hX : MemLp Xdot 2 μ)
    {G_half : Matrix κ ρ ℝ} (hG : G_half * G_halfᵀ = secondMomentMatrix Xdot μ) :
    ∫ ω, weightedVecNormSq W (F *ᵥ Xdot ω) ∂μ = weightedFrobeniusNormSq W (F * G_half) := by
  rw [integral_weightedVecNormSq_mulVec_eq_trace W F hX, ← hG, ← Matrix.mul_assoc,
    Matrix.trace_mul_cycle, weightedFrobeniusNormSq_def, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Canonical square-root specialization with `G^{1/2} = CFC.sqrt (secondMomentMatrix Xdot μ)`. -/
theorem integral_weightedVecNormSq_mulVec_eq_weightedFrobeniusNormSq_sqrt {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {k : ℕ} {μ : Measure Ω} (W : Matrix ι ι ℝ)
    (F : Matrix ι (Fin k) ℝ) {Xdot : Ω → Fin k → ℝ} (hX : MemLp Xdot 2 μ) :
    ∫ ω, weightedVecNormSq W (F *ᵥ Xdot ω) ∂μ =
      weightedFrobeniusNormSq W (F * CFC.sqrt (secondMomentMatrix Xdot μ)) :=
  integral_weightedVecNormSq_mulVec_eq_weightedFrobeniusNormSq W F hX
    (posSemidef_secondMomentMatrix hX).sqrt_mul_transpose_sqrt

/-- `W`-weighted variance `E[‖Y - E[Y]‖_W^2]` of a random vector `Y : Ω → ι → ℝ`. -/
noncomputable def weightedVecVariance {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (W : Matrix ι ι ℝ) (Y : Ω → ι → ℝ) (μ : Measure Ω) : ℝ :=
  ∫ ω, weightedVecNormSq W (centeredRV Y μ ω) ∂μ

theorem weightedVecVariance_def {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (W : Matrix ι ι ℝ) (Y : Ω → ι → ℝ) (μ : Measure Ω) :
    weightedVecVariance W Y μ = ∫ ω, weightedVecNormSq W (centeredRV Y μ ω) ∂μ := rfl

@[simp, grind =] theorem weightedVecVariance_apply {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] (W : Matrix ι ι ℝ) (Y : Ω → ι → ℝ) (μ : Measure Ω) :
    weightedVecVariance W Y μ = ∫ ω, weightedVecNormSq W (centeredRV Y μ ω) ∂μ := rfl

private noncomputable def toEuclideanMulVecCLM {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : (n → ℝ) →L[ℝ] EuclideanSpace ℝ m :=
  ((WithLp.linearEquiv 2 ℝ (m → ℝ)).symm.toLinearMap.comp
    (Matrix.mulVecLin A)).toContinuousLinearMap

private lemma toEuclideanMulVecCLM_apply {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) : toEuclideanMulVecCLM A x = WithLp.toLp 2 (A *ᵥ x) := rfl

theorem weightedVecVariance_eq_hilbertVariance {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {V W : Matrix (Fin n) (Fin n) ℝ} (hW : V * Vᵀ = W) {μ : Measure Ω} {Y : Ω → Fin n → ℝ}
    (hY : Integrable Y μ) :
    weightedVecVariance W Y μ = hilbertVariance (fun ω ↦ WithLp.toLp 2 (Vᵀ *ᵥ Y ω)) μ := by
  let T := toEuclideanMulVecCLM Vᵀ
  have hint : ∫ ω', T (Y ω') ∂μ = T (∫ ω', Y ω' ∂μ) := T.integral_comp_comm hY
  rw [weightedVecVariance_def, hilbertVariance_apply]
  congr 1; funext ω
  change weightedVecNormSq W (Y ω - ∫ ω', Y ω' ∂μ) = ‖T (Y ω) - ∫ ω', T (Y ω') ∂μ‖ ^ 2
  rw [hint, ← map_sub, toEuclideanMulVecCLM_apply]
  exact weightedVecNormSq_eq_norm_toLp hW _

theorem weightedVecVariance_smul_one_eq_hilbertVariance {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} (c : ℝ) (Y : Ω → Fin n → ℝ) (hY : Integrable Y μ) :
    weightedVecVariance (c • (1 : Matrix (Fin n) (Fin n) ℝ)) Y μ =
      c * hilbertVariance (fun ω ↦ WithLp.toLp 2 (Y ω)) μ := by
  let e : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearMap
  have hnorm (ω : Ω) :
      weightedVecNormSq (c • (1 : Matrix (Fin n) (Fin n) ℝ)) (centeredRV Y μ ω) =
        c * ‖WithLp.toLp 2 (Y ω) - ∫ ω', WithLp.toLp 2 (Y ω') ∂μ‖ ^ 2 := by
    rw [show WithLp.toLp 2 (Y ω) - ∫ ω', WithLp.toLp 2 (Y ω') ∂μ =
        WithLp.toLp 2 (centeredRV Y μ ω) from by
      change e (Y ω) - ∫ ω', e (Y ω') ∂μ = e (Y ω - ∫ ω', Y ω' ∂μ)
      rw [e.integral_comp_comm hY, map_sub], PiLp.norm_sq_eq_of_L2]
    simp only [weightedVecNormSq_apply, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct,
      Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, _root_.sq_abs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [weightedVecVariance_apply, hnorm, integral_const_mul]; rfl

end RandomVectorCovariance

end Papers.arxiv_2311_06069
