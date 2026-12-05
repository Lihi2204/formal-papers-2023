module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Frangella, Pratik Rathore, Shipu
   Zhao, Madeleine Udell, "PROMISE: Preconditioned Stochastic Optimization Methods by
   Incorporating Scalable Curvature Estimates", arXiv:2309.02014,
   https://arxiv.org/abs/2309.02014. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Quadratic Regularity, Hessian Bridge, and Exact Quadratics for PROMISE

Coordinate Hessian bridge between `Optimization.hessianMatrix` and `TauCeti.hessianOperator`,
`quadNormSq`, upper/lower quadratic regularity (`def:QuadReg`), local/global Taylor
integral-remainder and Hessian-ratio bridges, Bregman co-coercivity (`lem:A-norm-smooth`,
`\ifpreprint`-only), and exact quadratics.

## Main declarations

* `Papers.arxiv_2309_02014.toEuclideanCLM_hessianMatrix_eq_adjoint`,
  `toEuclideanCLM_hessianMatrix`, `toEuclideanLin_hessianMatrix`,
  `isSymm_hessianMatrix_of_differentiableAt`, `norm_hessianMatrix`, `norm_hessianMatrix_sub`,
  `hessianMatrix_neg`, `hessianMatrix_avg_eq`
* `Papers.arxiv_2309_02014.quadNormSq`, `abs_quadNormSq_sub_le`, `quadNormSq_hessianMatrix`
* `Papers.arxiv_2309_02014.IsUpperQuadRegular`, `IsLowerQuadRegular`, `IsQuadRegular`,
  `quadRegRatio`, `gammaMax`, `gammaMin`, `precondSmoothConst`, `weightedQuadRegRatio`
* `Papers.arxiv_2309_02014.taylor_second_order_integral_remainder_on`,
  `taylor_second_order_integral_remainder`, `isQuadRegular_of_hessian_ratio_aux`,
  `isQuadRegular_of_hessian_ratio_on`, `isQuadRegular_of_hessian_ratio`,
  `bregman_ge_inv_quadNormSq_of_quad_upper_bound`, `quadraticObj`, `isQuadRegular_quadratic`
* `Papers.arxiv_2309_02014.exactQuadratic_witness_fin_two`

## Source correspondence

Formalized from the compiled (`\preprintfalse`) JMLR revision of `arXiv:2309.02014`
(dated `2023-09-05`; distinct from the longer preprint `arXiv:2309.02014v2` cited in
`main.tex:131`):

* `theory.tex` (compiled): `\label{def:QuadReg}`,
  `\label{prop:precond_grad_var}` (`precondSmoothConst`, `weightedQuadRegRatio`), and exact
  quadratics (`isQuadRegular_quadratic`).
* `proofs_appendix.tex` (`\ifpreprint`-only, disabled under
  `\preprintfalse`): `\label{lem:A-norm-smooth}` (line 57,
  `bregman_ge_inv_quadNormSq_of_quad_upper_bound`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2309_02014

/-! ### 1. Coordinate Hessian Matrix Bridge and Quadratic Form -/

section HessianAndQuadNorm

variable {p : ℕ}

/-- Unconditional adjoint bridge: `Matrix.toEuclideanCLM (𝕜 := ℝ) (Optimization.hessianMatrix F w)`
equals `(TauCeti.hessianOperator F w).adjoint`. -/
theorem toEuclideanCLM_hessianMatrix_eq_adjoint (F : EuclideanSpace ℝ (Fin p) → ℝ)
    (w : EuclideanSpace ℝ (Fin p)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (Optimization.hessianMatrix F w) =
      ContinuousLinearMap.adjoint (TauCeti.hessianOperator F w) := by
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℝ fun u ↦ ?_
  rw [Matrix.inner_toEuclideanCLM, ← Optimization.fderiv_fderiv_eq_dotProduct_mulVec,
    ← TauCeti.inner_hessianOperator_left, ContinuousLinearMap.adjoint_inner_right]

/-- Under differentiability of `F` near `w` and `gradient F` at `w`,
`Matrix.toEuclideanCLM (𝕜 := ℝ) (Optimization.hessianMatrix F w) = TauCeti.hessianOperator F w`. -/
theorem toEuclideanCLM_hessianMatrix {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {w : EuclideanSpace ℝ (Fin p)} (hf : ∀ᶠ y in 𝓝 w, DifferentiableAt ℝ F y)
    (hg : DifferentiableAt ℝ (gradient F) w) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (Optimization.hessianMatrix F w) =
      TauCeti.hessianOperator F w := by
  have hsym := PaperLib.Optimization.isSymmetric_hessianOperator_of_differentiableAt hf hg
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℝ fun u ↦ ?_
  rw [Matrix.inner_toEuclideanCLM, ← Optimization.fderiv_fderiv_eq_dotProduct_mulVec,
    ← TauCeti.inner_hessianOperator_left]
  exact hsym u v

/-- Under differentiability of `F` near `w` and `gradient F` at `w`,
`(Optimization.hessianMatrix F w).toEuclideanLin v = TauCeti.hessianOperator F w v`. -/
theorem toEuclideanLin_hessianMatrix {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {w : EuclideanSpace ℝ (Fin p)} (hf : ∀ᶠ y in 𝓝 w, DifferentiableAt ℝ F y)
    (hg : DifferentiableAt ℝ (gradient F) w) (v : EuclideanSpace ℝ (Fin p)) :
    (Optimization.hessianMatrix F w).toEuclideanLin v = TauCeti.hessianOperator F w v := by
  rw [← Matrix.toEuclideanCLM_apply, toEuclideanCLM_hessianMatrix hf hg]

/-- Linear-map equality `(Optimization.hessianMatrix F w).toEuclideanLin =
(TauCeti.hessianOperator F w).toLinearMap` when `F` is differentiable near `w` and `gradient F`
at `w`. -/
theorem toEuclideanLin_hessianMatrix_eq {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {w : EuclideanSpace ℝ (Fin p)} (hf : ∀ᶠ y in 𝓝 w, DifferentiableAt ℝ F y)
    (hg : DifferentiableAt ℝ (gradient F) w) :
    (Optimization.hessianMatrix F w).toEuclideanLin =
      (TauCeti.hessianOperator F w).toLinearMap :=
  LinearMap.ext fun v ↦ toEuclideanLin_hessianMatrix hf hg v

/-- Symmetry of `Optimization.hessianMatrix F w` when `F` is differentiable near `w` and
`gradient F` is differentiable at `w`. -/
theorem isSymm_hessianMatrix_of_differentiableAt {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {w : EuclideanSpace ℝ (Fin p)} (hf : ∀ᶠ y in 𝓝 w, DifferentiableAt ℝ F y)
    (hg : DifferentiableAt ℝ (gradient F) w) : (Optimization.hessianMatrix F w).IsSymm := by
  rw [← Matrix.isHermitian_iff_isSymm, ← Matrix.isSymmetric_toEuclideanLin_iff,
    toEuclideanLin_hessianMatrix_eq hf hg]
  exact PaperLib.Optimization.isSymmetric_hessianOperator_of_differentiableAt hf hg

/-- Operator-norm isometry between `Optimization.hessianMatrix F w` and
`TauCeti.hessianOperator F w`. -/
theorem norm_hessianMatrix (F : EuclideanSpace ℝ (Fin p) → ℝ) (w : EuclideanSpace ℝ (Fin p)) :
    ‖Optimization.hessianMatrix F w‖ = ‖TauCeti.hessianOperator F w‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ) (Optimization.hessianMatrix F w),
    toEuclideanCLM_hessianMatrix_eq_adjoint, ContinuousLinearMap.adjoint.norm_map]

/-- Operator-norm isometry for Hessian differences. -/
theorem norm_hessianMatrix_sub (F : EuclideanSpace ℝ (Fin p) → ℝ)
    (w₁ w₂ : EuclideanSpace ℝ (Fin p)) :
    ‖Optimization.hessianMatrix F w₁ - Optimization.hessianMatrix F w₂‖ =
      ‖TauCeti.hessianOperator F w₁ - TauCeti.hessianOperator F w₂‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ)
      (Optimization.hessianMatrix F w₁ - Optimization.hessianMatrix F w₂),
    map_sub, toEuclideanCLM_hessianMatrix_eq_adjoint, toEuclideanCLM_hessianMatrix_eq_adjoint,
    ← map_sub, ContinuousLinearMap.adjoint.norm_map]

/-- Negation rule for `Optimization.hessianMatrix`. -/
theorem hessianMatrix_neg (F : EuclideanSpace ℝ (Fin p) → ℝ) (w : EuclideanSpace ℝ (Fin p)) :
    Optimization.hessianMatrix (-F) w = -Optimization.hessianMatrix F w := by
  apply EquivLike.injective (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ))
  rw [map_neg, toEuclideanCLM_hessianMatrix_eq_adjoint, toEuclideanCLM_hessianMatrix_eq_adjoint,
    PaperLib.Optimization.hessianOperator_neg, map_neg]

/-- Hessian matrix of the uniform finite-sum average `(n : ℝ)⁻¹ * ∑ i : Fin n, f_comp i y`. -/
theorem hessianMatrix_avg_eq {n : ℕ} (f_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    {w : EuclideanSpace ℝ (Fin p)} (hf : ∀ i : Fin n, Differentiable ℝ (f_comp i))
    (hg : ∀ i : Fin n, DifferentiableAt ℝ (gradient (f_comp i)) w) :
    Optimization.hessianMatrix (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f_comp i y) w =
      (n : ℝ)⁻¹ • ∑ i : Fin n, Optimization.hessianMatrix (f_comp i) w := by
  apply EquivLike.injective (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ))
  rw [toEuclideanCLM_hessianMatrix_eq_adjoint,
    PaperLib.Optimization.hessianOperator_avg_eq f_comp hf hg,
    map_smul, map_sum, map_smul, map_sum]
  refine congrArg ((n : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  exact (toEuclideanCLM_hessianMatrix_eq_adjoint (f_comp i) w).symm

/-- Quadratic form `⟪v, A.toEuclideanLin v⟫_ℝ` on `EuclideanSpace ℝ (Fin p)`. -/
def quadNormSq (A : Matrix (Fin p) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ⟪v, A.toEuclideanLin v⟫_ℝ

theorem quadNormSq_def (A : Matrix (Fin p) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    quadNormSq A v = ⟪v, A.toEuclideanLin v⟫_ℝ := rfl

@[simp, grind =] theorem quadNormSq_zero_right (A : Matrix (Fin p) (Fin p) ℝ) :
    quadNormSq A 0 = 0 := by simp [quadNormSq_def]
@[simp, grind =] theorem quadNormSq_zero_left (v : EuclideanSpace ℝ (Fin p)) :
    quadNormSq (0 : Matrix (Fin p) (Fin p) ℝ) v = 0 := by simp [quadNormSq_def]
@[simp, grind =] theorem quadNormSq_neg_right (A : Matrix (Fin p) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) : quadNormSq A (-v) = quadNormSq A v := by simp [quadNormSq_def]
@[simp, grind =] theorem quadNormSq_smul_right (A : Matrix (Fin p) (Fin p) ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin p)) : quadNormSq A (c • v) = c ^ 2 * quadNormSq A v := by
  rw [quadNormSq_def, map_smul, real_inner_smul_left, real_inner_smul_right, quadNormSq_def]; ring
@[simp, grind =] theorem quadNormSq_smul_left (c : ℝ) (A : Matrix (Fin p) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) : quadNormSq (c • A) v = c * quadNormSq A v := by
  simp [quadNormSq_def, Matrix.toEuclideanLin, real_inner_smul_right]
@[simp, grind =] theorem quadNormSq_add_left (A B : Matrix (Fin p) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) :
    quadNormSq (A + B) v = quadNormSq A v + quadNormSq B v := by
  simp [quadNormSq_def, Matrix.toEuclideanLin, inner_add_right]
@[simp, grind =] theorem quadNormSq_sub_left (A B : Matrix (Fin p) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) :
    quadNormSq (A - B) v = quadNormSq A v - quadNormSq B v := by
  simp [quadNormSq_def, Matrix.toEuclideanLin, inner_sub_right]
@[simp, grind =] theorem quadNormSq_one (v : EuclideanSpace ℝ (Fin p)) :
    quadNormSq (1 : Matrix (Fin p) (Fin p) ℝ) v = ‖v‖ ^ 2 := by
  simp [quadNormSq_def, Matrix.toEuclideanLin]

/-- Coordinate dot-product formula `quadNormSq A v = v.ofLp ⬝ᵥ A *ᵥ v.ofLp`. -/
theorem quadNormSq_eq_dotProduct (A : Matrix (Fin p) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    quadNormSq A v = v.ofLp ⬝ᵥ A *ᵥ v.ofLp := by
  rw [quadNormSq_def, ← Matrix.toEuclideanCLM_apply]; exact Matrix.inner_toEuclideanCLM A v v

/-- For positive-semidefinite `A`, `quadNormSq A v` equals `(Matrix.weightedNorm A v) ^ 2`. -/
theorem quadNormSq_eq_weightedNorm_sq {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    (v : EuclideanSpace ℝ (Fin p)) : quadNormSq A v = Matrix.weightedNorm A v ^ 2 :=
  (Matrix.weightedNorm_sq_of_posSemidef hA v).symm

/-- Nonnegativity of `quadNormSq A v` for positive-semidefinite `A`. -/
theorem quadNormSq_nonneg_of_posSemidef {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    (v : EuclideanSpace ℝ (Fin p)) : 0 ≤ quadNormSq A v := by
  rw [quadNormSq_eq_weightedNorm_sq hA]; exact sq_nonneg _

/-- Strict positivity of `quadNormSq A v` for positive-definite `A` and `v ≠ 0`. -/
theorem quadNormSq_pos_of_posDef {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef)
    {v : EuclideanSpace ℝ (Fin p)} (hv : v ≠ 0) : 0 < quadNormSq A v := by
  rw [quadNormSq_eq_dotProduct]
  simpa only [star_trivial] using hA.dotProduct_mulVec_pos (fun h ↦ hv (WithLp.ofLp_injective 2 h))

/-- Monotonicity of `quadNormSq` with respect to the Loewner order `A ≤ B`. -/
theorem quadNormSq_mono {A B : Matrix (Fin p) (Fin p) ℝ} (hab : A ≤ B)
    (v : EuclideanSpace ℝ (Fin p)) : quadNormSq A v ≤ quadNormSq B v := by
  have h := quadNormSq_nonneg_of_posSemidef (Matrix.le_iff.mp hab) v
  rw [quadNormSq_sub_left] at h; linarith

/-- Matrix quadratic perturbation bound `|quadNormSq A d - quadNormSq B d| ≤ ‖A - B‖ * ‖d‖ ^ 2`. -/
theorem abs_quadNormSq_sub_le (A B : Matrix (Fin p) (Fin p) ℝ) (d : EuclideanSpace ℝ (Fin p)) :
    |quadNormSq A d - quadNormSq B d| ≤ ‖A - B‖ * ‖d‖ ^ 2 := by
  rw [← quadNormSq_sub_left, quadNormSq_def]
  calc |⟪d, (A - B).toEuclideanLin d⟫_ℝ|
      ≤ ‖d‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A - B) d‖ := by
        simpa using abs_real_inner_le_norm d ((A - B).toEuclideanLin d)
    _ ≤ ‖d‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A - B)‖ * ‖d‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖A - B‖ * ‖d‖ ^ 2 := by rw [Matrix.l2_opNorm_toEuclideanCLM]; ring

@[simp, grind =] theorem quadNormSq_hessianMatrix (F : EuclideanSpace ℝ (Fin p) → ℝ)
    (w v : EuclideanSpace ℝ (Fin p)) :
    quadNormSq (Optimization.hessianMatrix F w) v = ⟪v, TauCeti.hessianOperator F w v⟫_ℝ := by
  rw [quadNormSq_def, ← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM,
    ← Optimization.fderiv_fderiv_eq_dotProduct_mulVec, ← TauCeti.inner_hessianOperator_left,
    real_inner_comm]

end HessianAndQuadNorm

/-! ### 2. Quadratic Regularity, Taylor Bridge, Co-Coercivity, and Exact Quadratics -/

section QuadraticRegularity

variable {p : ℕ}

/-- `C`-upper quadratic regularity (`def:QuadReg`). -/
def IsUpperQuadRegular (F : EuclideanSpace ℝ (Fin p) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin p))) (γ_u : ℝ) : Prop :=
  0 ≤ γ_u ∧ ∀ w₀ ∈ C, ∀ w₁ ∈ C, ∀ w₂ ∈ C,
    F w₂ ≤ F w₁ + ⟪gradient F w₁, w₂ - w₁⟫_ℝ +
      (γ_u / 2) * quadNormSq (Optimization.hessianMatrix F w₀) (w₂ - w₁)

theorem isUpperQuadRegular_def (F : EuclideanSpace ℝ (Fin p) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin p))) (γ_u : ℝ) :
    IsUpperQuadRegular F C γ_u = (0 ≤ γ_u ∧ ∀ w₀ ∈ C, ∀ w₁ ∈ C, ∀ w₂ ∈ C,
      F w₂ ≤ F w₁ + ⟪gradient F w₁, w₂ - w₁⟫_ℝ +
        (γ_u / 2) * quadNormSq (Optimization.hessianMatrix F w₀) (w₂ - w₁)) := rfl

@[simp, grind =] theorem isUpperQuadRegular_iff {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin p))} {γ_u : ℝ} :
    IsUpperQuadRegular F C γ_u ↔ 0 ≤ γ_u ∧ ∀ w₀ ∈ C, ∀ w₁ ∈ C, ∀ w₂ ∈ C,
      F w₂ ≤ F w₁ + ⟪gradient F w₁, w₂ - w₁⟫_ℝ +
        (γ_u / 2) * quadNormSq (Optimization.hessianMatrix F w₀) (w₂ - w₁) := Iff.rfl

/-- `C`-lower quadratic regularity (`def:QuadReg`). -/
def IsLowerQuadRegular (F : EuclideanSpace ℝ (Fin p) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin p))) (γ_l : ℝ) : Prop :=
  0 < γ_l ∧ ∀ w₀ ∈ C, ∀ w₁ ∈ C, ∀ w₂ ∈ C,
    F w₁ + ⟪gradient F w₁, w₂ - w₁⟫_ℝ +
      (γ_l / 2) * quadNormSq (Optimization.hessianMatrix F w₀) (w₂ - w₁) ≤ F w₂

theorem isLowerQuadRegular_def (F : EuclideanSpace ℝ (Fin p) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin p))) (γ_l : ℝ) :
    IsLowerQuadRegular F C γ_l = (0 < γ_l ∧ ∀ w₀ ∈ C, ∀ w₁ ∈ C, ∀ w₂ ∈ C,
      F w₁ + ⟪gradient F w₁, w₂ - w₁⟫_ℝ +
        (γ_l / 2) * quadNormSq (Optimization.hessianMatrix F w₀) (w₂ - w₁) ≤ F w₂) := rfl

@[simp, grind =] theorem isLowerQuadRegular_iff {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin p))} {γ_l : ℝ} :
    IsLowerQuadRegular F C γ_l ↔ 0 < γ_l ∧ ∀ w₀ ∈ C, ∀ w₁ ∈ C, ∀ w₂ ∈ C,
      F w₁ + ⟪gradient F w₁, w₂ - w₁⟫_ℝ +
        (γ_l / 2) * quadNormSq (Optimization.hessianMatrix F w₀) (w₂ - w₁) ≤ F w₂ := Iff.rfl

/-- Combined `C`-quadratic regularity (`def:QuadReg`). -/
def IsQuadRegular (F : EuclideanSpace ℝ (Fin p) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin p))) (γ_l γ_u : ℝ) : Prop :=
  IsLowerQuadRegular F C γ_l ∧ IsUpperQuadRegular F C γ_u

theorem isQuadRegular_def (F : EuclideanSpace ℝ (Fin p) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin p))) (γ_l γ_u : ℝ) :
    IsQuadRegular F C γ_l γ_u = (IsLowerQuadRegular F C γ_l ∧ IsUpperQuadRegular F C γ_u) := rfl

@[simp, grind =] theorem isQuadRegular_iff {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin p))} {γ_l γ_u : ℝ} :
    IsQuadRegular F C γ_l γ_u ↔ IsLowerQuadRegular F C γ_l ∧ IsUpperQuadRegular F C γ_u := Iff.rfl

/-- Subset restriction of `IsQuadRegular`. -/
theorem IsQuadRegular.subset {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {C₁ C₂ : Set (EuclideanSpace ℝ (Fin p))} {γ_l γ_u : ℝ}
    (h : IsQuadRegular F C₂ γ_l γ_u) (hsub : C₁ ⊆ C₂) : IsQuadRegular F C₁ γ_l γ_u :=
  ⟨⟨h.1.1, fun w₀ hw₀ w₁ hw₁ w₂ hw₂ ↦ h.1.2 w₀ (hsub hw₀) w₁ (hsub hw₁) w₂ (hsub hw₂)⟩,
    ⟨h.2.1, fun w₀ hw₀ w₁ hw₁ w₂ hw₂ ↦ h.2.2 w₀ (hsub hw₀) w₁ (hsub hw₁) w₂ (hsub hw₂)⟩⟩

/-- The quadratic regularity ratio `q = γ_u / γ_l` (`def:QuadReg`). -/
def quadRegRatio (γ_l γ_u : ℝ) : ℝ := γ_u / γ_l

theorem quadRegRatio_def (γ_l γ_u : ℝ) : quadRegRatio γ_l γ_u = γ_u / γ_l := rfl

@[simp, grind =] theorem quadRegRatio_self {γ : ℝ} (hγ : γ ≠ 0) :
    quadRegRatio γ γ = 1 := div_self hγ

/-- `quadRegRatio 1 1 = 1`. -/
theorem quadRegRatio_one_one : quadRegRatio 1 1 = 1 := by simp

/-- Maximum upper quadratic regularity constant `γ_u^{max} = max_i γ_{u_i}` (`0` when `n = 0`). -/
def gammaMax {n : ℕ} (γ_u : Fin n → ℝ) : ℝ :=
  if h : 0 < n then Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) γ_u else 0

theorem gammaMax_def {n : ℕ} (γ_u : Fin n → ℝ) : gammaMax γ_u =
    if h : 0 < n then Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) γ_u else 0 := rfl

@[simp, grind =] theorem gammaMax_zero (γ_u : Fin 0 → ℝ) : gammaMax γ_u = 0 := by
  simp [gammaMax_def]

/-- Every component upper constant is at most `gammaMax γ_u`. -/
theorem le_gammaMax {n : ℕ} (γ_u : Fin n → ℝ) (i : Fin n) : γ_u i ≤ gammaMax γ_u := by
  have hn : 0 < n := Nat.pos_of_ne_zero (Fin.pos i).ne'
  simp only [gammaMax_def, hn, ↓reduceDIte]; exact Finset.le_sup' γ_u (Finset.mem_univ i)

/-- Least-upper-bound property of `gammaMax γ_u` for `0 < n`. -/
theorem gammaMax_le_iff {n : ℕ} (hn : 0 < n) (γ_u : Fin n → ℝ) {B : ℝ} :
    gammaMax γ_u ≤ B ↔ ∀ i : Fin n, γ_u i ≤ B := by
  simp only [gammaMax_def, hn, ↓reduceDIte, Finset.sup'_le_iff, Finset.mem_univ, forall_const]

/-- Minimum lower quadratic regularity constant `γ_l^{min} = min_i γ_{l_i}` (`0` when `n = 0`). -/
def gammaMin {n : ℕ} (γ_l : Fin n → ℝ) : ℝ :=
  if h : 0 < n then Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) γ_l else 0

theorem gammaMin_def {n : ℕ} (γ_l : Fin n → ℝ) : gammaMin γ_l =
    if h : 0 < n then Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) γ_l else 0 := rfl

@[simp, grind =] theorem gammaMin_zero (γ_l : Fin 0 → ℝ) : gammaMin γ_l = 0 := by
  simp [gammaMin_def]

/-- `gammaMin γ_l` is at most every component lower constant. -/
theorem gammaMin_le {n : ℕ} (γ_l : Fin n → ℝ) (i : Fin n) : gammaMin γ_l ≤ γ_l i := by
  have hn : 0 < n := Nat.pos_of_ne_zero (Fin.pos i).ne'
  simp only [gammaMin_def, hn, ↓reduceDIte]; exact Finset.inf'_le γ_l (Finset.mem_univ i)

/-- Greatest-lower-bound property of `gammaMin γ_l` for `0 < n`. -/
theorem le_gammaMin_iff {n : ℕ} (hn : 0 < n) (γ_l : Fin n → ℝ) {B : ℝ} :
    B ≤ gammaMin γ_l ↔ ∀ i : Fin n, B ≤ γ_l i := by
  simp only [gammaMin_def, hn, ↓reduceDIte, Finset.le_inf'_iff, Finset.mem_univ, forall_const]

/-- Preconditioned expected smoothness constant (`prop:precond_grad_var`). -/
def precondSmoothConst (n b_g : ℕ) (γ_u γ_max τ ζ : ℝ) : ℝ :=
  (((n : ℝ) * ((b_g : ℝ) - 1) / ((b_g : ℝ) * ((n : ℝ) - 1))) * γ_u +
    τ * (((n : ℝ) - (b_g : ℝ)) / ((b_g : ℝ) * ((n : ℝ) - 1))) * γ_max) * (1 + ζ)

theorem precondSmoothConst_def (n b_g : ℕ) (γ_u γ_max τ ζ : ℝ) :
    precondSmoothConst n b_g γ_u γ_max τ ζ =
      (((n : ℝ) * ((b_g : ℝ) - 1) / ((b_g : ℝ) * ((n : ℝ) - 1))) * γ_u +
        τ * (((n : ℝ) - (b_g : ℝ)) / ((b_g : ℝ) * ((n : ℝ) - 1))) * γ_max) * (1 + ζ) := rfl

/-- Weighted quadratic regularity ratio `q̄ = L_P / γ_l` (`theory.tex` lines 582–585). -/
def weightedQuadRegRatio (n b_g : ℕ) (γ_l γ_u γ_max τ ζ : ℝ) : ℝ :=
  precondSmoothConst n b_g γ_u γ_max τ ζ / γ_l

theorem weightedQuadRegRatio_def (n b_g : ℕ) (γ_l γ_u γ_max τ ζ : ℝ) :
    weightedQuadRegRatio n b_g γ_l γ_u γ_max τ ζ =
      precondSmoothConst n b_g γ_u γ_max τ ζ / γ_l := rfl

/-- Ratio expansion of `weightedQuadRegRatio` (`theory.tex` line 584). -/
theorem weightedQuadRegRatio_eq_ratios (n b_g : ℕ) {γ_l : ℝ} (hγ : γ_l ≠ 0)
    (γ_u γ_max τ ζ : ℝ) :
    weightedQuadRegRatio n b_g γ_l γ_u γ_max τ ζ =
      (((n : ℝ) * ((b_g : ℝ) - 1) / ((b_g : ℝ) * ((n : ℝ) - 1))) * quadRegRatio γ_l γ_u +
        τ * (((n : ℝ) - (b_g : ℝ)) / ((b_g : ℝ) * ((n : ℝ) - 1))) * quadRegRatio γ_l γ_max) *
        (1 + ζ) := by
  rw [weightedQuadRegRatio_def, precondSmoothConst_def, quadRegRatio_def, quadRegRatio_def]
  field_simp [hγ]

private lemma intervalIntegrable_one_sub_mul_quadNormSq_on {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin p))} (hC : Convex ℝ C)
    (hHcont : ContinuousOn (fun w ↦ TauCeti.hessianOperator F w) C)
    {w₁ w₂ : EuclideanSpace ℝ (Fin p)} (hw₁ : w₁ ∈ C) (hw₂ : w₂ ∈ C) :
    IntervalIntegrable (fun t : ℝ ↦
      (1 - t) * quadNormSq (Optimization.hessianMatrix F (w₁ + t • (w₂ - w₁))) (w₂ - w₁))
      volume 0 1 := by
  simp_rw [quadNormSq_hessianMatrix]
  have hseg : ContinuousOn (fun t : ℝ ↦ w₁ + t • (w₂ - w₁)) (Icc 0 1) :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  have hHseg : ContinuousOn (fun t : ℝ ↦ TauCeti.hessianOperator F (w₁ + t • (w₂ - w₁)))
      (Icc 0 1) :=
    hHcont.comp hseg fun t ht ↦ hC.add_smul_sub_mem hw₁ hw₂ ht
  have hc : ContinuousOn (fun t : ℝ ↦ (1 - t) *
      ⟪w₂ - w₁, TauCeti.hessianOperator F (w₁ + t • (w₂ - w₁)) (w₂ - w₁)⟫_ℝ) (Icc 0 1) :=
    (by fun_prop : Continuous fun t : ℝ ↦ 1 - t).continuousOn.mul
      (continuousOn_const.inner (hHseg.clm_apply continuousOn_const))
  exact hc.intervalIntegrable_of_Icc zero_le_one

/-- **Local second-order Taylor integral remainder identity** along `[w₁, w₂] ⊆ C` for a convex
set `C` on which `F` and `gradient F` are pointwise differentiable and `TauCeti.hessianOperator F`
is continuous on `C`. -/
theorem taylor_second_order_integral_remainder_on {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin p))} (hC : Convex ℝ C)
    (hF : ∀ w ∈ C, DifferentiableAt ℝ F w)
    (hgrad : ∀ w ∈ C, DifferentiableAt ℝ (gradient F) w)
    (hHcont : ContinuousOn (fun w ↦ TauCeti.hessianOperator F w) C)
    {w₁ w₂ : EuclideanSpace ℝ (Fin p)} (hw₁ : w₁ ∈ C) (hw₂ : w₂ ∈ C) :
    F w₂ = F w₁ + ⟪gradient F w₁, w₂ - w₁⟫_ℝ +
      ∫ t in (0 : ℝ)..1,
        (1 - t) * quadNormSq
          (Optimization.hessianMatrix F (w₁ + t • (w₂ - w₁))) (w₂ - w₁) := by
  set d := w₂ - w₁; set γ : ℝ → EuclideanSpace ℝ (Fin p) := fun t ↦ w₁ + t • d
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ C := fun t ht ↦ hC.add_smul_sub_mem hw₁ hw₂ ht
  have hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 1) :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  have hγ : ∀ t : ℝ, HasDerivAt γ d t := fun t ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add w₁
  have hf_deriv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ F (γ s)) ⟪gradient F (γ t), d⟫_ℝ t := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    have hg : HasFDerivAt F (innerSL ℝ (gradient F (γ t))) (γ t) :=
      (hasGradientAt_iff_hasFDerivAt.1 (hF (γ t) (hγ_mem t ht)).hasGradientAt).congr_fderiv
        (by ext v; simp)
    simpa [Function.comp_def] using hg.comp_hasDerivAt t (hγ t)
  have hgrad_cont : ContinuousOn (gradient F) C := fun w hw ↦
    (hgrad w hw).continuousAt.continuousWithinAt
  have hgrad_seg : ContinuousOn (fun t : ℝ ↦ gradient F (γ t)) (Icc 0 1) :=
    hgrad_cont.comp hγ_cont fun t ht ↦ hγ_mem t ht
  have hint_f : IntervalIntegrable (fun t : ℝ ↦ ⟪gradient F (γ t), d⟫_ℝ) volume 0 1 :=
    (hgrad_seg.inner continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have hftc1 : ∫ t in (0 : ℝ)..1, ⟪gradient F (γ t), d⟫_ℝ = F w₂ - F w₁ := by
    simpa [γ, d] using intervalIntegral.integral_eq_sub_of_hasDerivAt hf_deriv hint_f
  let ψ : ℝ → ℝ := fun t ↦ ⟪d, gradient F (γ t) - gradient F w₁⟫_ℝ
  have hψ_deriv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt ψ ⟪d, TauCeti.hessianOperator F (γ t) d⟫_ℝ t := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    have h1 : HasDerivAt (fun s ↦ gradient F (γ s)) (TauCeti.hessianOperator F (γ t) d) t := by
      simpa only [Function.comp_def, TauCeti.fderiv_gradient] using
        (hgrad (γ t) (hγ_mem t ht)).hasFDerivAt.comp_hasDerivAt t (hγ t)
    simpa only [ψ, Function.comp_def, innerSL_apply_apply] using
      (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt t (by simpa using h1.sub_const (gradient F w₁))
  have hc_ψ : ContinuousOn ψ (Icc 0 1) :=
    continuousOn_const.inner (hgrad_seg.sub continuousOn_const)
  have hc_H : ContinuousOn (fun t : ℝ ↦ ⟪d, TauCeti.hessianOperator F (γ t) d⟫_ℝ) (Icc 0 1) :=
    continuousOn_const.inner ((hHcont.comp hγ_cont fun t ht ↦ hγ_mem t ht).clm_apply
      continuousOn_const)
  have hftc2 :
      ∫ t in (0 : ℝ)..1, (ψ t + (t - 1) * ⟪d, TauCeti.hessianOperator F (γ t) d⟫_ℝ) = 0 := by
    have hφ : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt ((fun s : ℝ ↦ s - 1) * ψ)
        (ψ t + (t - 1) * ⟪d, TauCeti.hessianOperator F (γ t) d⟫_ℝ) t := fun t ht ↦ by
      simpa only [one_mul] using ((hasDerivAt_id' t).sub_const 1).mul (hψ_deriv t ht)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hφ
      ((hc_ψ.add ((by fun_prop : Continuous fun t : ℝ ↦ t - 1).continuousOn.mul
        hc_H)).intervalIntegrable_of_Icc zero_le_one)]
    simp [ψ, γ]
  have hdiff_eq : (∫ t in (0 : ℝ)..1, ψ t) -
      ∫ t in (0 : ℝ)..1, (1 - t) * quadNormSq (Optimization.hessianMatrix F (γ t)) d = 0 := by
    rw [← intervalIntegral.integral_sub (hc_ψ.intervalIntegrable_of_Icc zero_le_one)
        (intervalIntegrable_one_sub_mul_quadNormSq_on hC hHcont hw₁ hw₂)]
    have hcongr := intervalIntegral.integral_congr (a := (0 : ℝ)) (b := 1) (μ := volume)
      (f := fun t ↦ ψ t - (1 - t) * quadNormSq (Optimization.hessianMatrix F (γ t)) d)
      (g := fun t ↦ ψ t + (t - 1) * ⟪d, TauCeti.hessianOperator F (γ t) d⟫_ℝ) fun t _ ↦ by
        dsimp only; rw [quadNormSq_hessianMatrix]; ring
    rw [hcongr, hftc2]
  have hψ_int : ∫ t in (0 : ℝ)..1, ψ t = F w₂ - F w₁ - ⟪gradient F w₁, d⟫_ℝ := by
    have hsplit : ∀ t : ℝ, ψ t = ⟪gradient F (γ t), d⟫_ℝ - ⟪gradient F w₁, d⟫_ℝ := fun t ↦ by
      simp only [ψ, inner_sub_right, real_inner_comm]
    simp_rw [hsplit]
    rw [intervalIntegral.integral_sub hint_f intervalIntegrable_const, hftc1]; simp
  linarith

/-- **Second-order Taylor integral remainder identity** along `[w₁, w₂]` for a function `F` that
is differentiable with differentiable gradient and continuous Hessian operator. -/
theorem taylor_second_order_integral_remainder {F : EuclideanSpace ℝ (Fin p) → ℝ}
    (hF : Differentiable ℝ F) (hgrad : Differentiable ℝ (gradient F))
    (hHcont : Continuous (fun w ↦ TauCeti.hessianOperator F w))
    (w₁ w₂ : EuclideanSpace ℝ (Fin p)) :
    F w₂ = F w₁ + ⟪gradient F w₁, w₂ - w₁⟫_ℝ +
      ∫ t in (0 : ℝ)..1,
        (1 - t) * quadNormSq
          (Optimization.hessianMatrix F (w₁ + t • (w₂ - w₁))) (w₂ - w₁) :=
  taylor_second_order_integral_remainder_on convex_univ (fun w _ ↦ hF w) (fun w _ ↦ hgrad w)
    hHcont.continuousOn (mem_univ w₁) (mem_univ w₂)

/-- Hessian-ratio bridge to `C`-quadratic regularity for a function differentiable on `C` with
differentiable gradient on `C` and continuous Hessian operator on `C`. -/
theorem isQuadRegular_of_hessian_ratio_aux {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin p))} {Γ : ℝ} (hC : Convex ℝ C) (hΓ : 0 < Γ)
    (hF : ∀ w ∈ C, DifferentiableAt ℝ F w)
    (hgrad : ∀ w ∈ C, DifferentiableAt ℝ (gradient F) w)
    (hHcont : ContinuousOn (fun w ↦ TauCeti.hessianOperator F w) C)
    (hlow : ∀ w₀ ∈ C, ∀ w₁ ∈ C, ∀ u ∈ C, ∀ v ∈ C,
      Γ⁻¹ * quadNormSq (Optimization.hessianMatrix F w₀) (v - u) ≤
        quadNormSq (Optimization.hessianMatrix F w₁) (v - u))
    (hupp : ∀ w₀ ∈ C, ∀ w₁ ∈ C, ∀ u ∈ C, ∀ v ∈ C,
      quadNormSq (Optimization.hessianMatrix F w₁) (v - u) ≤
        Γ * quadNormSq (Optimization.hessianMatrix F w₀) (v - u)) :
    IsQuadRegular F C Γ⁻¹ Γ := by
  have hint_1mt : ∀ c : ℝ, c / 2 = ∫ t in (0 : ℝ)..1, (1 - t) * c := fun c ↦ by
    have h1 : ∫ t in (0 : ℝ)..1, (1 - t) = (1 / 2 : ℝ) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ s - s ^ 2 / 2)
        (fun t _ ↦ ((hasDerivAt_id' t).fun_sub
          ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by ring))
        ((by fun_prop : Continuous fun t : ℝ ↦ 1 - t).intervalIntegrable 0 1)]
      norm_num
    rw [intervalIntegral.integral_mul_const, h1]; ring
  have hint_c (c : ℝ) : IntervalIntegrable (fun t : ℝ ↦ (1 - t) * c) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ (1 - t) * c).intervalIntegrable 0 1
  refine ⟨⟨inv_pos.mpr hΓ, fun w₀ hw₀ w₁ hw₁ w₂ hw₂ ↦ ?_⟩,
    ⟨hΓ.le, fun w₀ hw₀ w₁ hw₁ w₂ hw₂ ↦ ?_⟩⟩
  · rw [taylor_second_order_integral_remainder_on hC hF hgrad hHcont hw₁ hw₂]
    have hle := intervalIntegral.integral_mono_on zero_le_one
      (hint_c (Γ⁻¹ * quadNormSq (Optimization.hessianMatrix F w₀) (w₂ - w₁)))
      (intervalIntegrable_one_sub_mul_quadNormSq_on hC hHcont hw₁ hw₂) fun t ht ↦
        mul_le_mul_of_nonneg_left
          (hlow w₀ hw₀ _ (hC.add_smul_sub_mem hw₁ hw₂ ht) w₁ hw₁ w₂ hw₂) (sub_nonneg.mpr ht.2)
    rw [← hint_1mt] at hle; linarith
  · rw [taylor_second_order_integral_remainder_on hC hF hgrad hHcont hw₁ hw₂]
    have hle := intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_one_sub_mul_quadNormSq_on hC hHcont hw₁ hw₂)
      (hint_c (Γ * quadNormSq (Optimization.hessianMatrix F w₀) (w₂ - w₁))) fun t ht ↦
        mul_le_mul_of_nonneg_left
          (hupp w₀ hw₀ _ (hC.add_smul_sub_mem hw₁ hw₂ ht) w₁ hw₁ w₂ hw₂) (sub_nonneg.mpr ht.2)
    rw [← hint_1mt] at hle; linarith

/-- **Local Hessian-ratio bridge to `C`-quadratic regularity** for a function `C^2` on an open
neighborhood `U ⊇ C`. -/
theorem isQuadRegular_of_hessian_ratio_on {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {C U : Set (EuclideanSpace ℝ (Fin p))} {Γ : ℝ}
    (hC : Convex ℝ C) (hU : IsOpen U) (hCU : C ⊆ U) (hΓ : 0 < Γ) (hF : ContDiffOn ℝ 2 F U)
    (hratio : ∀ w₀ ∈ C, ∀ w₁ ∈ C, ∀ d : EuclideanSpace ℝ (Fin p),
      (1 / Γ) * quadNormSq (Optimization.hessianMatrix F w₀) d ≤
          quadNormSq (Optimization.hessianMatrix F w₁) d ∧
        quadNormSq (Optimization.hessianMatrix F w₁) d ≤
          Γ * quadNormSq (Optimization.hessianMatrix F w₀) d) :
    IsQuadRegular F C Γ⁻¹ Γ := by
  have hF_diff : ∀ w ∈ C, DifferentiableAt ℝ F w := fun w hw ↦
    (hF.contDiffAt (hU.mem_nhds (hCU hw))).differentiableAt (by decide)
  have hgrad_diff : ∀ w ∈ C, DifferentiableAt ℝ (gradient F) w := fun w hw ↦
    ((hF.contDiffAt (hU.mem_nhds (hCU hw))).gradient_right (m := 1) le_rfl).differentiableAt
      one_ne_zero
  have hH_cont : ContinuousOn (fun w ↦ TauCeti.hessianOperator F w) C := fun w hw ↦ by
    have hc : ContinuousAt (fderiv ℝ (gradient F)) w :=
      (hF.contDiffAt (hU.mem_nhds (hCU hw))).continuousAt_fderiv_gradient le_rfl
    have heq : (fun y ↦ TauCeti.hessianOperator F y) = fderiv ℝ (gradient F) :=
      funext fun y ↦ (TauCeti.fderiv_gradient F y).symm
    rw [heq]; exact hc.continuousWithinAt
  exact isQuadRegular_of_hessian_ratio_aux hC hΓ hF_diff hgrad_diff hH_cont
    (fun w₀ hw₀ w₁ hw₁ u _ v _ ↦ by simpa only [one_div] using (hratio w₀ hw₀ w₁ hw₁ (v - u)).1)
    (fun w₀ hw₀ w₁ hw₁ u _ v _ ↦ (hratio w₀ hw₀ w₁ hw₁ (v - u)).2)

/-- **Hessian-ratio bridge to quadratic regularity for global `C^2` functions**. -/
theorem isQuadRegular_of_hessian_ratio {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin p))} {Γ : ℝ}
    (hC : Convex ℝ C) (hΓ : 0 < Γ) (hF : ContDiff ℝ 2 F)
    (hratio : ∀ w₀ ∈ C, ∀ w₁ ∈ C, ∀ d : EuclideanSpace ℝ (Fin p),
      (1 / Γ) * quadNormSq (Optimization.hessianMatrix F w₀) d ≤
          quadNormSq (Optimization.hessianMatrix F w₁) d ∧
        quadNormSq (Optimization.hessianMatrix F w₁) d ≤
          Γ * quadNormSq (Optimization.hessianMatrix F w₀) d) :
    IsQuadRegular F C Γ⁻¹ Γ :=
  isQuadRegular_of_hessian_ratio_on hC isOpen_univ (subset_univ C) hΓ hF.contDiffOn hratio

/-- **`A`-norm smoothness / Bregman co-coercivity lower bound (`lem:A-norm-smooth`,
`\ifpreprint`-only in `proofs_appendix.tex`)**: for positive-definite `A`, `0 < L`, and convex
differentiable `F` satisfying the global `A`-norm quadratic upper bound, the Bregman divergence at
`(x, y)` dominates `(1 / (2 * L)) * quadNormSq A⁻¹ (∇F x - ∇F y)`. -/
theorem bregman_ge_inv_quadNormSq_of_quad_upper_bound {A : Matrix (Fin p) (Fin p) ℝ}
    {L : ℝ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    (hA : A.PosDef) (hL : 0 < L) (hconv : ConvexOn ℝ univ F) (hdiff : Differentiable ℝ F)
    (hub : ∀ u v : EuclideanSpace ℝ (Fin p),
      F u ≤ F v + ⟪gradient F v, u - v⟫_ℝ + (L / 2) * quadNormSq A (u - v))
    (x y : EuclideanSpace ℝ (Fin p)) :
    F y + ⟪gradient F y, x - y⟫_ℝ +
      (1 / (2 * L)) * quadNormSq A⁻¹ (gradient F x - gradient F y) ≤ F x := by
  set g := gradient F x - gradient F y; set z := x - L⁻¹ • A⁻¹.toEuclideanLin g
  have hhd : ∀ w, HasFDerivAt F (innerSL ℝ (gradient F w)) w := fun w ↦
    (hasGradientAt_iff_hasFDerivAt.1 (hdiff w).hasGradientAt).congr_fderiv (by ext v; simp)
  have h1 : F y + ⟪gradient F y, z - y⟫_ℝ ≤ F z := hconv.add_inner_le_of_hasFDerivAt (hhd y) z
  have h2 : F z ≤ F x + ⟪gradient F x, z - x⟫_ℝ + (L / 2) * quadNormSq A (z - x) := hub z x
  have hzx : z - x = -(L⁻¹ • A⁻¹.toEuclideanLin g) := by dsimp [z]; abel
  have hsplit : ⟪gradient F y, z - y⟫_ℝ = ⟪gradient F y, x - y⟫_ℝ + ⟪gradient F y, z - x⟫_ℝ := by
    rw [← inner_add_right, show (x - y) + (z - x) = z - y by abel]
  have hAAinv : A.toEuclideanLin (A⁻¹.toEuclideanLin g) = g := by
    simpa only [Matrix.toEuclideanCLM_apply] using
      Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply (𝕜 := ℝ) hA.det_pos.ne' g
  have hquad_zx : quadNormSq A (z - x) = (L⁻¹) ^ 2 * quadNormSq A⁻¹ g := by
    rw [hzx, quadNormSq_neg_right, quadNormSq_smul_right, quadNormSq_def, hAAinv,
      real_inner_comm, ← quadNormSq_def]
  have hin_diff : ⟪gradient F x, z - x⟫_ℝ - ⟪gradient F y, z - x⟫_ℝ = -L⁻¹ * quadNormSq A⁻¹ g := by
    rw [← inner_sub_left, hzx, inner_neg_right, real_inner_smul_right, ← quadNormSq_def, neg_mul]
  have halg : -L⁻¹ * quadNormSq A⁻¹ g + (L / 2) * ((L⁻¹) ^ 2 * quadNormSq A⁻¹ g) =
      -(1 / (2 * L)) * quadNormSq A⁻¹ g := by field_simp [hL.ne']; ring
  rw [hquad_zx] at h2; linarith

/-- Exact quadratic objective `w ↦ (1 / 2) * ⟪w, Q.toEuclideanLin w⟫_ℝ + ⟪b, w⟫_ℝ + c`. -/
def quadraticObj (Q : Matrix (Fin p) (Fin p) ℝ) (b : EuclideanSpace ℝ (Fin p)) (c : ℝ)
    (w : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / 2 : ℝ) * ⟪w, Q.toEuclideanLin w⟫_ℝ + ⟪b, w⟫_ℝ + c

theorem quadraticObj_def (Q : Matrix (Fin p) (Fin p) ℝ) (b : EuclideanSpace ℝ (Fin p)) (c : ℝ)
    (w : EuclideanSpace ℝ (Fin p)) :
    quadraticObj Q b c w = (1 / 2 : ℝ) * ⟪w, Q.toEuclideanLin w⟫_ℝ + ⟪b, w⟫_ℝ + c := rfl

/-- Exact Fréchet derivative of `quadraticObj Q b c` for symmetric `Q`. -/
theorem hasFDerivAt_quadraticObj {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.IsSymm)
    (b : EuclideanSpace ℝ (Fin p)) (c : ℝ) (w : EuclideanSpace ℝ (Fin p)) :
    HasFDerivAt (quadraticObj Q b c) (innerSL ℝ (Q.toEuclideanLin w + b)) w := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) Q
  have hTsym : ∀ u v, ⟪u, Q.toEuclideanLin v⟫_ℝ = ⟪Q.toEuclideanLin u, v⟫_ℝ := fun u v ↦
    ((Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hQ)) u v).symm
  have hquad : HasFDerivAt (fun x ↦ (1 / 2 : ℝ) * ⟪x, Q.toEuclideanLin x⟫_ℝ)
      (innerSL ℝ (Q.toEuclideanLin w)) w := by
    rw [show (fun x ↦ (1 / 2 : ℝ) * ⟪x, Q.toEuclideanLin x⟫_ℝ) =
      fun x ↦ (1 / 2 : ℝ) * ⟪x, T x⟫_ℝ by ext x; simp [T]]
    refine (((hasFDerivAt_id w).inner ℝ T.hasFDerivAt).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, T, id_eq,
      Matrix.toEuclideanCLM_apply, innerSL_apply_apply, smul_eq_mul]
    rw [hTsym w v, real_inner_comm v (Q.toEuclideanLin w)]; ring
  refine ((hquad.add (innerSL ℝ b).hasFDerivAt).add_const c).congr_fderiv ?_
  ext v; simp

@[simp, grind =] theorem gradient_quadraticObj {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.IsSymm)
    (b : EuclideanSpace ℝ (Fin p)) (c : ℝ) (w : EuclideanSpace ℝ (Fin p)) :
    gradient (quadraticObj Q b c) w = Q.toEuclideanLin w + b :=
  (hasGradientAt_iff_hasFDerivAt.2
    ((hasFDerivAt_quadraticObj hQ b c w).congr_fderiv (by ext v; simp))).gradient

@[simp, grind =] theorem hessianOperator_quadraticObj {Q : Matrix (Fin p) (Fin p) ℝ}
    (hQ : Q.IsSymm) (b : EuclideanSpace ℝ (Fin p)) (c : ℝ) (w : EuclideanSpace ℝ (Fin p)) :
    TauCeti.hessianOperator (quadraticObj Q b c) w = Matrix.toEuclideanCLM (𝕜 := ℝ) Q := by
  rw [← TauCeti.fderiv_gradient,
    show gradient (quadraticObj Q b c) = fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) Q x + b from
      funext fun x ↦ by simp [gradient_quadraticObj hQ]]
  exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) Q).hasFDerivAt.add_const b).fderiv

@[simp, grind =] theorem hessianMatrix_quadraticObj {Q : Matrix (Fin p) (Fin p) ℝ}
    (hQ : Q.IsSymm) (b : EuclideanSpace ℝ (Fin p)) (c : ℝ) (w : EuclideanSpace ℝ (Fin p)) :
    Optimization.hessianMatrix (quadraticObj Q b c) w = Q := by
  apply EquivLike.injective (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ))
  rw [toEuclideanCLM_hessianMatrix_eq_adjoint, hessianOperator_quadraticObj hQ,
    Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial, hQ.eq]

/-- Exact Taylor identity for a symmetric quadratic objective `quadraticObj Q b c`. -/
theorem quadraticObj_taylor_exact {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.IsSymm)
    (b : EuclideanSpace ℝ (Fin p)) (c : ℝ) (w₁ w₂ : EuclideanSpace ℝ (Fin p)) :
    quadraticObj Q b c w₂ = quadraticObj Q b c w₁ +
      ⟪gradient (quadraticObj Q b c) w₁, w₂ - w₁⟫_ℝ +
      (1 / 2 : ℝ) * quadNormSq Q (w₂ - w₁) := by
  have hsym : ∀ u v, ⟪u, Q.toEuclideanLin v⟫_ℝ = ⟪Q.toEuclideanLin u, v⟫_ℝ := fun u v ↦
    ((Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hQ)) u v).symm
  rw [gradient_quadraticObj hQ, quadraticObj_def, quadraticObj_def, quadNormSq_def]
  have hexp : ⟪w₂, Q.toEuclideanLin w₂⟫_ℝ = ⟪w₁, Q.toEuclideanLin w₁⟫_ℝ +
      2 * ⟪Q.toEuclideanLin w₁, w₂ - w₁⟫_ℝ + ⟪w₂ - w₁, Q.toEuclideanLin (w₂ - w₁)⟫_ℝ := by
    conv_lhs => rw [show w₂ = w₁ + (w₂ - w₁) by abel]
    simp only [map_add, inner_add_left, inner_add_right]
    rw [hsym w₁ (w₂ - w₁), real_inner_comm (w₂ - w₁) (Q.toEuclideanLin w₁)]; ring
  rw [hexp, show ⟪b, w₂⟫_ℝ = ⟪b, w₁⟫_ℝ + ⟪b, w₂ - w₁⟫_ℝ by rw [← inner_add_right, add_sub_cancel],
    inner_add_left]; ring

/-- **Exact quadratic regularity (`theory.tex` lines 208–215)**: for `Q.PosDef`,
`quadraticObj Q b c` satisfies `IsQuadRegular (quadraticObj Q b c) Set.univ 1 1` and
`quadRegRatio 1 1 = 1`. -/
theorem isQuadRegular_quadratic {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.PosDef)
    (b : EuclideanSpace ℝ (Fin p)) (c : ℝ) :
    IsQuadRegular (quadraticObj Q b c) univ 1 1 ∧ quadRegRatio 1 1 = 1 := by
  have hsym : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian
  refine ⟨⟨⟨zero_lt_one, fun w₀ _ w₁ _ w₂ _ ↦ ?_⟩, ⟨zero_le_one, fun w₀ _ w₁ _ w₂ _ ↦ ?_⟩⟩,
    quadRegRatio_one_one⟩ <;>
  · rw [hessianMatrix_quadraticObj hsym, quadraticObj_taylor_exact hsym b c w₁ w₂]

end QuadraticRegularity

/-! ### 3. Concrete `Fin 2` Non-Vacuity Witness -/

section Witnesses

/-- **Concrete `Fin 2` non-vacuity witness** verifying positive definiteness, exact Hessian,
exact quadratic regularity `IsQuadRegular F Set.univ 1 1`, and `quadRegRatio 1 1 = 1` for
`F = quadraticObj (Matrix.diagonal ![2, 8]) 0 1`. -/
theorem exactQuadratic_witness_fin_two :
    Nontrivial (Fin 2) ∧
      let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 8]
      let b : EuclideanSpace ℝ (Fin 2) := 0
      let F : EuclideanSpace ℝ (Fin 2) → ℝ := quadraticObj Q b 1
      Q.PosDef ∧ Optimization.hessianMatrix F 0 = Q ∧
        IsQuadRegular F univ 1 1 ∧ quadRegRatio 1 1 = 1 := by
  refine ⟨⟨0, 1, by decide⟩, ?_⟩
  set Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 8]
  have hQ_pd : Q.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hqr := isQuadRegular_quadratic hQ_pd 0 1
  exact ⟨hQ_pd, hessianMatrix_quadraticObj
    (Matrix.isHermitian_iff_isSymm.mp hQ_pd.isHermitian) 0 1 0, hqr.1, hqr.2⟩

end Witnesses

end Papers.arxiv_2309_02014
