module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingcheng Luo, Thomas O'Leary-Roseberry,
   Peng Chen, Omar Ghattas, "Efficient PDE-Constrained optimization under high-dimensional
   uncertainty using derivative-informed neural operators", arXiv:2305.20053 (v1),
   https://arxiv.org/abs/2305.20053. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Contraction
public import PaperLib.NumericalAnalysis.ModelReduction.WeightedProj
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Order.Filter.Extr
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Multi-Input Reduced-Basis Neural Operators and Efficient Jacobian Training

Formalizes Sections 3.3 and 3.4 of Luo, O'Leary-Roseberry, Chen, and Ghattas (`arXiv:2305.20053v1`)
under standard Lean axioms:
* `sections/neural_operators.tex` (`\label{sec:reduced_basis_architecture}`): `\label{eq:rbnet}`
  (`rbReduceParam`, `mrnoOp`, `ofWeightedEuclidean_mrnoOp`), `quadratic_mrnoOp_zero_bias`,
  `quadratic_mrnoOp`, `tracking_mrnoOp`, `IsWeightedOrthonormal`,
  `isWeightedOrthonormal_invSqrt_mul`, `rbDecodeCLM`, `rbEncodeCLM`, `rbProjectorCLM`,
  `ofWeightedEuclidean_rbProjectorCLM`, `norm_rbDecodeCLM_add_sq`. POD covariance-operator spectral
  truncation and optimality are formalized in `Papers.«arxiv-2305.20053».POD`.
* `sections/neural_operators.tex` (`\label{sec:efficient_jacobian_training}`): `fderiv_mrnoOp`,
  `range_fderiv_mrnoOp_le`, `\label{eq:reduced_basis_derivative_equivalence}`
  (`reducedControlJacobian`, `frobeniusNormSq`, `pythagorean_controlJacobian_sq`,
  `fullDinoPointwiseLoss_eq_add_residual`, `isMinOn_fullDinoPointwiseLoss_iff`,
  `isMinOn_empiricalDinoLoss_iff`, `isMinOn_expectedDinoLoss_iff`), and
  `\label{eq:projected_sensitivity}` (`forward_sensitivity_col_iff`, `adjoint_sensitivity_col_iff`,
  `reducedControlJacobian_forward_eq`, `reducedControlJacobian_adjoint_eq`,
  `reducedControlJacobian_forward_eq_adjoint`, `reducedControlJacobian_implicit_eq`,
  `exists_reducedControlJacobian_min_solves`).
* **Formalization notes**: in `sections/neural_operators.tex` line 165 (`arXiv:2305.20053v1`), the
  squared Hilbert--Schmidt norm is written with an extra square `∑_i ⟨A e_i, A e_i⟩_𝒴^2`;
  `minimizer_equiv_fails_for_sumSqSelfInner` shows this breaks
  `\label{eq:reduced_basis_derivative_equivalence}`.
-/

public section

namespace Papers.arxiv_2305_20053

open MeasureTheory
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal

private lemma euclidean_inner_eq_dotProduct {n : Type*} [Fintype n] (x y : EuclideanSpace ℝ n) :
    ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [PiLp.inner_apply, dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma euclidean_norm_sq_eq_sum {n : Type*} [Fintype n] (x : EuclideanSpace ℝ n) :
    ‖x‖ ^ 2 = ∑ i : n, (x.ofLp i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, euclidean_inner_eq_dotProduct, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ (sq (x.ofLp i)).symm

private lemma add_const_isMinOn_iff {W : Type*} {S : Set W} {f g : W → ℝ} {c : ℝ} {w_star : W}
    (hw_star : w_star ∈ S) (heq : ∀ w ∈ S, f w = g w + c) :
    IsMinOn f S w_star ↔ IsMinOn g S w_star := by
  simp only [isMinOn_iff]; refine ⟨fun hf w hw ↦ ?_, fun hg w hw ↦ ?_⟩
  · have h := hf w hw; rw [heq w_star hw_star, heq w hw] at h; linarith
  · have h := hg w hw; rw [heq w_star hw_star, heq w hw]; linarith

/-! ### 1. Weighted Inner Products and $M_u$-Orthonormal Reduced Bases -/

/-- A basis matrix `Φ : Matrix n r ℝ` is `M_u`-orthonormal when `Φᵀ * M_u * Φ = 1`. -/
abbrev IsWeightedOrthonormal {n r : Type*} [Fintype n] [DecidableEq r]
    (M_u : Matrix n n ℝ) (Φ : Matrix n r ℝ) : Prop :=
  Matrix.IsQOrthonormal M_u Φ
/-- Matrix characterization `Φᵀ * M_u * Φ = 1` of `IsWeightedOrthonormal M_u Φ`. -/
theorem isWeightedOrthonormal_iff {n r : Type*} [Fintype n] [DecidableEq r]
    (M_u : Matrix n n ℝ) (Φ : Matrix n r ℝ) :
    IsWeightedOrthonormal M_u Φ ↔ Φᵀ * M_u * Φ = 1 :=
  Matrix.isQOrthonormal_def M_u Φ

/-- `Φ` is `M_u`-orthonormal iff `CFC.sqrt M_u * Φ` has Euclidean-orthonormal columns. -/
theorem isWeightedOrthonormal_iff_sqrt_mul_orthonormal {d_U r_U : ℕ}
    {M_u : Matrix (Fin d_U) (Fin d_U) ℝ} (hM : M_u.PosDef) (Φ : Matrix (Fin d_U) (Fin r_U) ℝ) :
    (CFC.sqrt M_u * Φ)ᵀ * (CFC.sqrt M_u * Φ) = 1 ↔ IsWeightedOrthonormal M_u Φ := by
  have hsymm : (CFC.sqrt M_u)ᵀ = CFC.sqrt M_u := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M_u)).isHermitian.eq
  have hsq : (CFC.sqrt M_u)ᵀ * CFC.sqrt M_u = M_u := by
    rw [hsymm, ← hsymm]; nth_rw 1 [hsymm]; exact hM.posSemidef.sqrt_mul_transpose_sqrt
  rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Φᵀ, hsq, isWeightedOrthonormal_iff]

/-- Left-multiplying Euclidean-orthonormal `V` (`Vᵀ * V = 1`) by `hM.invSqrt` gives an
`M_u`-orthonormal reduced basis. -/
theorem isWeightedOrthonormal_invSqrt_mul {n r : Type*} [Fintype n] [DecidableEq n]
    [DecidableEq r] {M_u : Matrix n n ℝ} (hM : M_u.PosDef) {V : Matrix n r ℝ} (hV : Vᵀ * V = 1) :
    IsWeightedOrthonormal M_u (hM.invSqrt * V) := by
  rw [isWeightedOrthonormal_iff, Matrix.transpose_mul, hM.isSymm_invSqrt.eq]
  calc Vᵀ * hM.invSqrt * M_u * (hM.invSqrt * V)
      = Vᵀ * (hM.invSqrt * M_u * hM.invSqrt) * V := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hM.invSqrt_mul_self_mul_invSqrt, Matrix.mul_one, hV]

section WeightedCodec
variable {d_U r_U : ℕ} (M_u : Matrix (Fin d_U) (Fin d_U) ℝ) [Fact M_u.PosDef]

section Defs
variable (Φ : Matrix (Fin d_U) (Fin r_U) ℝ)
/-- Continuous linear reduced-basis decoder `c ↦ Φ c` into `Matrix.WeightedEuclidean M_u`. -/
noncomputable def rbDecodeCLM : EuclideanSpace ℝ (Fin r_U) →L[ℝ] Matrix.WeightedEuclidean M_u :=
  (Matrix.toWeightedEuclidean.toLinearMap.comp ((Matrix.mulVecLin Φ).comp
    (WithLp.linearEquiv 2 ℝ (Fin r_U → ℝ)).toLinearMap)).toContinuousLinearMap
/-- Evaluation formula for `rbDecodeCLM M_u Φ`. -/
@[simp, grind =] theorem rbDecodeCLM_apply (c : EuclideanSpace ℝ (Fin r_U)) :
    rbDecodeCLM M_u Φ c = Matrix.toWeightedEuclidean (Φ *ᵥ c.ofLp) := by rfl
/-- Coordinate representation `Φ *ᵥ c.ofLp` of `rbDecodeCLM M_u Φ c`. -/
@[grind =] theorem ofWeightedEuclidean_rbDecodeCLM (c : EuclideanSpace ℝ (Fin r_U)) :
    Matrix.ofWeightedEuclidean (rbDecodeCLM M_u Φ c) = Φ *ᵥ c.ofLp := by
  rw [rbDecodeCLM_apply, Matrix.ofWeightedEuclidean_toWeightedEuclidean]
/-- Continuous linear `M_u`-weighted encoder `v ↦ Φᵀ M_u v` into `EuclideanSpace ℝ (Fin r_U)`. -/
noncomputable def rbEncodeCLM : Matrix.WeightedEuclidean M_u →L[ℝ] EuclideanSpace ℝ (Fin r_U) :=
  ((WithLp.linearEquiv 2 ℝ (Fin r_U → ℝ)).symm.toLinearMap.comp ((Matrix.mulVecLin Φᵀ).comp
    ((Matrix.mulVecLin M_u).comp Matrix.ofWeightedEuclidean.toLinearMap))).toContinuousLinearMap
/-- Coordinate formula `Φᵀ *ᵥ (M_u *ᵥ v)` for `rbEncodeCLM M_u Φ v`. -/
@[simp, grind =] theorem ofLp_rbEncodeCLM (v : Matrix.WeightedEuclidean M_u) :
    (rbEncodeCLM M_u Φ v).ofLp = Φᵀ *ᵥ (M_u *ᵥ Matrix.ofWeightedEuclidean v) := by rfl
/-- Continuous linear `M_u`-orthogonal projector `Φ Φᵀ M_u` onto the reduced state subspace. -/
noncomputable def rbProjectorCLM :
    Matrix.WeightedEuclidean M_u →L[ℝ] Matrix.WeightedEuclidean M_u :=
  (rbDecodeCLM M_u Φ).comp (rbEncodeCLM M_u Φ)
/-- Pointwise evaluation of `rbProjectorCLM M_u Φ`. -/
@[simp, grind =] theorem rbProjectorCLM_apply (v : Matrix.WeightedEuclidean M_u) :
    rbProjectorCLM M_u Φ v = rbDecodeCLM M_u Φ (rbEncodeCLM M_u Φ v) := by rfl
/-- Coordinate representation `Matrix.qOrthProj M_u Φ *ᵥ v` of `rbProjectorCLM M_u Φ v`. -/
theorem ofWeightedEuclidean_rbProjectorCLM (v : Matrix.WeightedEuclidean M_u) :
    Matrix.ofWeightedEuclidean (rbProjectorCLM M_u Φ v) =
      Matrix.qOrthProj M_u Φ *ᵥ Matrix.ofWeightedEuclidean v := by
  rw [rbProjectorCLM_apply, ofWeightedEuclidean_rbDecodeCLM, ofLp_rbEncodeCLM,
    Matrix.qOrthProj_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
/-- Hilbert-space adjointness `⟪rbDecodeCLM M_u Φ c, v⟫_ℝ = ⟪c, rbEncodeCLM M_u Φ v⟫_ℝ`. -/
theorem inner_rbDecodeCLM_left (c : EuclideanSpace ℝ (Fin r_U)) (v : Matrix.WeightedEuclidean M_u) :
    ⟪rbDecodeCLM M_u Φ c, v⟫_ℝ = ⟪c, rbEncodeCLM M_u Φ v⟫_ℝ := by
  rw [Matrix.inner_weightedEuclidean_apply, ofWeightedEuclidean_rbDecodeCLM,
    euclidean_inner_eq_dotProduct, ofLp_rbEncodeCLM, dotProduct_comm, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, dotProduct_comm]
/-- Self-adjointness of `rbProjectorCLM M_u Φ` on `Matrix.WeightedEuclidean M_u`. -/
theorem inner_rbProjectorCLM_left (u v : Matrix.WeightedEuclidean M_u) :
    ⟪rbProjectorCLM M_u Φ u, v⟫_ℝ = ⟪u, rbProjectorCLM M_u Φ v⟫_ℝ := by
  calc ⟪rbProjectorCLM M_u Φ u, v⟫_ℝ
      = ⟪rbEncodeCLM M_u Φ u, rbEncodeCLM M_u Φ v⟫_ℝ := by
          rw [rbProjectorCLM_apply, inner_rbDecodeCLM_left]
    _ = ⟪rbEncodeCLM M_u Φ v, rbEncodeCLM M_u Φ u⟫_ℝ := real_inner_comm _ _
    _ = ⟪rbProjectorCLM M_u Φ v, u⟫_ℝ := by rw [rbProjectorCLM_apply, inner_rbDecodeCLM_left]
    _ = ⟪u, rbProjectorCLM M_u Φ v⟫_ℝ := real_inner_comm _ _
end Defs

variable {Φ : Matrix (Fin d_U) (Fin r_U) ℝ}
/-- Left-inverse identity `rbEncodeCLM M_u Φ (rbDecodeCLM M_u Φ c) = c`. -/
theorem rbEncodeCLM_rbDecodeCLM (hΦ : IsWeightedOrthonormal M_u Φ)
    (c : EuclideanSpace ℝ (Fin r_U)) : rbEncodeCLM M_u Φ (rbDecodeCLM M_u Φ c) = c := by
  apply (WithLp.linearEquiv 2 ℝ (Fin r_U → ℝ)).injective
  change (rbEncodeCLM M_u Φ (rbDecodeCLM M_u Φ c)).ofLp = c.ofLp
  rw [isWeightedOrthonormal_iff] at hΦ
  rw [ofLp_rbEncodeCLM, ofWeightedEuclidean_rbDecodeCLM, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, hΦ, Matrix.one_mulVec]
/-- Operator composition `(rbEncodeCLM M_u Φ).comp (rbDecodeCLM M_u Φ) = id`. -/
theorem rbEncodeCLM_comp_rbDecodeCLM (hΦ : IsWeightedOrthonormal M_u Φ) :
    (rbEncodeCLM M_u Φ).comp (rbDecodeCLM M_u Φ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r_U)) :=
  ContinuousLinearMap.ext (rbEncodeCLM_rbDecodeCLM M_u hΦ)
/-- `rbDecodeCLM M_u Φ` preserves inner products under `IsWeightedOrthonormal M_u Φ`. -/
theorem inner_rbDecodeCLM (hΦ : IsWeightedOrthonormal M_u Φ)
    (c₁ c₂ : EuclideanSpace ℝ (Fin r_U)) :
    ⟪rbDecodeCLM M_u Φ c₁, rbDecodeCLM M_u Φ c₂⟫_ℝ = ⟪c₁, c₂⟫_ℝ := by
  rw [inner_rbDecodeCLM_left, rbEncodeCLM_rbDecodeCLM M_u hΦ]
/-- `rbDecodeCLM M_u Φ` is an isometry under `IsWeightedOrthonormal M_u Φ`. -/
theorem norm_rbDecodeCLM (hΦ : IsWeightedOrthonormal M_u Φ) (c : EuclideanSpace ℝ (Fin r_U)) :
    ‖rbDecodeCLM M_u Φ c‖ = ‖c‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_rbDecodeCLM M_u hΦ]
/-- Pointwise idempotence of `rbProjectorCLM M_u Φ` under `IsWeightedOrthonormal M_u Φ`. -/
theorem rbProjectorCLM_idem (hΦ : IsWeightedOrthonormal M_u Φ) (v : Matrix.WeightedEuclidean M_u) :
    rbProjectorCLM M_u Φ (rbProjectorCLM M_u Φ v) = rbProjectorCLM M_u Φ v := by
  rw [rbProjectorCLM_apply, rbProjectorCLM_apply, rbEncodeCLM_rbDecodeCLM M_u hΦ]
/-- Operator idempotence of `rbProjectorCLM M_u Φ` under `IsWeightedOrthonormal M_u Φ`. -/
theorem rbProjectorCLM_comp_self (hΦ : IsWeightedOrthonormal M_u Φ) :
    (rbProjectorCLM M_u Φ).comp (rbProjectorCLM M_u Φ) = rbProjectorCLM M_u Φ :=
  ContinuousLinearMap.ext (rbProjectorCLM_idem M_u hΦ)
/-- Orthogonality between `rbDecodeCLM M_u Φ c` and `v - rbProjectorCLM M_u Φ v`. -/
theorem inner_rbDecodeCLM_sub_rbProjectorCLM (hΦ : IsWeightedOrthonormal M_u Φ)
    (c : EuclideanSpace ℝ (Fin r_U)) (v : Matrix.WeightedEuclidean M_u) :
    ⟪rbDecodeCLM M_u Φ c, v - rbProjectorCLM M_u Φ v⟫_ℝ = 0 := by
  rw [inner_sub_right, rbProjectorCLM_apply, inner_rbDecodeCLM M_u hΦ, inner_rbDecodeCLM_left,
    sub_self]
/-- Weighted Pythagorean identity for `‖rbDecodeCLM M_u Φ c + v‖ ^ 2`. -/
theorem norm_rbDecodeCLM_add_sq (hΦ : IsWeightedOrthonormal M_u Φ)
    (c : EuclideanSpace ℝ (Fin r_U)) (v : Matrix.WeightedEuclidean M_u) :
    ‖rbDecodeCLM M_u Φ c + v‖ ^ 2 =
      ‖c + rbEncodeCLM M_u Φ v‖ ^ 2 + ‖v - rbProjectorCLM M_u Φ v‖ ^ 2 := by
  have hsplit : rbDecodeCLM M_u Φ c + v =
      rbDecodeCLM M_u Φ (c + rbEncodeCLM M_u Φ v) + (v - rbProjectorCLM M_u Φ v) := by
    rw [map_add, rbProjectorCLM_apply]; abel
  rw [hsplit, norm_add_sq_real, inner_rbDecodeCLM_sub_rbProjectorCLM M_u hΦ, mul_zero, add_zero,
    norm_rbDecodeCLM M_u hΦ]
end WeightedCodec

/-! ### 2. Multi-Input Reduced-Basis Neural Operator -/

/-- Parameter projection `m_r = Ψᵀ m` into `EuclideanSpace ℝ (Fin r_M)`. -/
def rbReduceParam {d_M r_M : ℕ} (Ψ : Matrix (Fin d_M) (Fin r_M) ℝ)
    (m : EuclideanSpace ℝ (Fin d_M)) : EuclideanSpace ℝ (Fin r_M) := WithLp.toLp 2 (Ψᵀ *ᵥ m.ofLp)
/-- Coordinate formula `Ψᵀ *ᵥ m.ofLp` for `rbReduceParam Ψ m`. -/
@[simp, grind =] theorem ofLp_rbReduceParam {d_M r_M : ℕ} (Ψ : Matrix (Fin d_M) (Fin r_M) ℝ)
    (m : EuclideanSpace ℝ (Fin d_M)) : (rbReduceParam Ψ m).ofLp = Ψᵀ *ᵥ m.ofLp := by rfl

section MRNO
variable {d_U r_U d_M r_M d_Z : ℕ} (M_u : Matrix (Fin d_U) (Fin d_U) ℝ) [Fact M_u.PosDef]
  (Ψ : Matrix (Fin d_M) (Fin r_M) ℝ) (Φ : Matrix (Fin d_U) (Fin r_U) ℝ)
/-- Multi-input reduced-basis neural operator `u_w(m, z) = Φ φ_w(Ψᵀ m, z) + b`. -/
noncomputable def mrnoOp (b : Matrix.WeightedEuclidean M_u)
    (φ_w : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin d_Z) → EuclideanSpace ℝ (Fin r_U))
    (m : EuclideanSpace ℝ (Fin d_M)) (z : EuclideanSpace ℝ (Fin d_Z)) :
    Matrix.WeightedEuclidean M_u := rbDecodeCLM M_u Φ (φ_w (rbReduceParam Ψ m) z) + b
/-- Definitional unfolding of `mrnoOp`. -/
theorem mrnoOp_def (b : Matrix.WeightedEuclidean M_u)
    (φ_w : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin d_Z) → EuclideanSpace ℝ (Fin r_U))
    (m : EuclideanSpace ℝ (Fin d_M)) (z : EuclideanSpace ℝ (Fin d_Z)) :
    mrnoOp M_u Ψ Φ b φ_w m z = rbDecodeCLM M_u Φ (φ_w (rbReduceParam Ψ m) z) + b := by rfl
/-- Coordinate representation `Φ *ᵥ φ_w(Ψᵀ m, z) + b` of `mrnoOp`. -/
@[simp, grind =] theorem ofWeightedEuclidean_mrnoOp (b : Matrix.WeightedEuclidean M_u)
    (φ_w : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin d_Z) → EuclideanSpace ℝ (Fin r_U))
    (m : EuclideanSpace ℝ (Fin d_M)) (z : EuclideanSpace ℝ (Fin d_Z)) :
    Matrix.ofWeightedEuclidean (mrnoOp M_u Ψ Φ b φ_w m z) =
      Φ *ᵥ (φ_w (rbReduceParam Ψ m) z).ofLp + Matrix.ofWeightedEuclidean b := by
  rw [mrnoOp_def, map_add, ofWeightedEuclidean_rbDecodeCLM]
/-- Precomputation identity for general-bias quadratic performance forms `u_wᵀ W u_w`. -/
theorem quadratic_mrnoOp (W : Matrix (Fin d_U) (Fin d_U) ℝ) (b : Matrix.WeightedEuclidean M_u)
    (φ_w : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin d_Z) → EuclideanSpace ℝ (Fin r_U))
    (m : EuclideanSpace ℝ (Fin d_M)) (z : EuclideanSpace ℝ (Fin d_Z)) :
    Matrix.ofWeightedEuclidean (mrnoOp M_u Ψ Φ b φ_w m z) ⬝ᵥ
        (W *ᵥ Matrix.ofWeightedEuclidean (mrnoOp M_u Ψ Φ b φ_w m z)) =
      (φ_w (rbReduceParam Ψ m) z).ofLp ⬝ᵥ ((Φᵀ * W * Φ) *ᵥ (φ_w (rbReduceParam Ψ m) z).ofLp) +
        (φ_w (rbReduceParam Ψ m) z).ofLp ⬝ᵥ ((Φᵀ * (W + Wᵀ)) *ᵥ Matrix.ofWeightedEuclidean b) +
        Matrix.ofWeightedEuclidean b ⬝ᵥ (W *ᵥ Matrix.ofWeightedEuclidean b) := by
  rw [ofWeightedEuclidean_mrnoOp]
  set c := (φ_w (rbReduceParam Ψ m) z).ofLp; set β := Matrix.ofWeightedEuclidean b
  have h1 : (Φ *ᵥ c) ⬝ᵥ (W *ᵥ (Φ *ᵥ c)) = c ⬝ᵥ ((Φᵀ * W * Φ) *ᵥ c) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, dotProduct_comm]
  have ha : (Φ *ᵥ c) ⬝ᵥ (W *ᵥ β) = c ⬝ᵥ ((Φᵀ * W) *ᵥ β) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      dotProduct_comm]
  have hb : β ⬝ᵥ (W *ᵥ (Φ *ᵥ c)) = c ⬝ᵥ ((Φᵀ * Wᵀ) *ᵥ β) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h1, add_assoc,
    ← add_assoc ((Φ *ᵥ c) ⬝ᵥ (W *ᵥ β)), ha, hb, ← dotProduct_add, ← Matrix.add_mulVec,
    ← Matrix.mul_add, add_assoc]
/-- Precomputation identity `u_wᵀ W u_w = φ_wᵀ (Φᵀ W Φ) φ_w` for zero-bias quadratic objectives. -/
theorem quadratic_mrnoOp_zero_bias (W : Matrix (Fin d_U) (Fin d_U) ℝ)
    (φ_w : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin d_Z) → EuclideanSpace ℝ (Fin r_U))
    (m : EuclideanSpace ℝ (Fin d_M)) (z : EuclideanSpace ℝ (Fin d_Z)) :
    Matrix.ofWeightedEuclidean (mrnoOp M_u Ψ Φ 0 φ_w m z) ⬝ᵥ
        (W *ᵥ Matrix.ofWeightedEuclidean (mrnoOp M_u Ψ Φ 0 φ_w m z)) =
      (φ_w (rbReduceParam Ψ m) z).ofLp ⬝ᵥ ((Φᵀ * W * Φ) *ᵥ (φ_w (rbReduceParam Ψ m) z).ofLp) := by
  simpa using quadratic_mrnoOp M_u Ψ Φ W 0 φ_w m z
/-- Precomputation identity for tracking objectives `(u_w - u_target)ᵀ W (u_w - u_target)`. -/
theorem tracking_mrnoOp (W : Matrix (Fin d_U) (Fin d_U) ℝ)
    (b u_target : Matrix.WeightedEuclidean M_u)
    (φ_w : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin d_Z) → EuclideanSpace ℝ (Fin r_U))
    (m : EuclideanSpace ℝ (Fin d_M)) (z : EuclideanSpace ℝ (Fin d_Z)) :
    (Matrix.ofWeightedEuclidean (mrnoOp M_u Ψ Φ b φ_w m z) -
        Matrix.ofWeightedEuclidean u_target) ⬝ᵥ
      (W *ᵥ (Matrix.ofWeightedEuclidean (mrnoOp M_u Ψ Φ b φ_w m z) -
        Matrix.ofWeightedEuclidean u_target)) =
      (φ_w (rbReduceParam Ψ m) z).ofLp ⬝ᵥ ((Φᵀ * W * Φ) *ᵥ (φ_w (rbReduceParam Ψ m) z).ofLp) +
        (φ_w (rbReduceParam Ψ m) z).ofLp ⬝ᵥ
          ((Φᵀ * (W + Wᵀ)) *ᵥ Matrix.ofWeightedEuclidean (b - u_target)) +
        Matrix.ofWeightedEuclidean (b - u_target) ⬝ᵥ
          (W *ᵥ Matrix.ofWeightedEuclidean (b - u_target)) := by
  have h : Matrix.ofWeightedEuclidean (mrnoOp M_u Ψ Φ b φ_w m z) -
    Matrix.ofWeightedEuclidean u_target =
      Matrix.ofWeightedEuclidean (mrnoOp M_u Ψ Φ (b - u_target) φ_w m z) := by
    simp only [ofWeightedEuclidean_mrnoOp, map_sub]; abel
  rw [h]; exact quadratic_mrnoOp M_u Ψ Φ W (b - u_target) φ_w m z
end MRNO

/-! ### 3. Efficient Jacobian Training and Pythagorean Loss Equivalence -/

/-- Canonical `r_U × d_Z` matrix of a continuous linear map between Euclidean spaces. -/
noncomputable def euclidClmMatrix {d_Z r_U : ℕ}
    (L : EuclideanSpace ℝ (Fin d_Z) →L[ℝ] EuclideanSpace ℝ (Fin r_U)) :
    Matrix (Fin r_U) (Fin d_Z) ℝ :=
  Matrix.of fun i j ↦ (L (EuclideanSpace.basisFun (Fin d_Z) ℝ j)).ofLp i
/-- Entry formula for `euclidClmMatrix L`. -/
@[simp, grind =] theorem euclidClmMatrix_apply {d_Z r_U : ℕ}
    (L : EuclideanSpace ℝ (Fin d_Z) →L[ℝ] EuclideanSpace ℝ (Fin r_U)) (i : Fin r_U) (j : Fin d_Z) :
    euclidClmMatrix L i j = (L (EuclideanSpace.basisFun (Fin d_Z) ℝ j)).ofLp i := by rfl
/-- Linearity of `euclidClmMatrix` under subtraction. -/
@[simp, grind =] theorem euclidClmMatrix_sub {d_Z r_U : ℕ}
    (L₁ L₂ : EuclideanSpace ℝ (Fin d_Z) →L[ℝ] EuclideanSpace ℝ (Fin r_U)) :
    euclidClmMatrix (L₁ - L₂) = euclidClmMatrix L₁ - euclidClmMatrix L₂ := by ext i j; rfl
/-- Canonical `d_U × d_Z` coordinate matrix of a control Jacobian `J`. -/
noncomputable def weightedClmMatrix {d_U d_Z : ℕ} (M_u : Matrix (Fin d_U) (Fin d_U) ℝ)
    [Fact M_u.PosDef] (J : EuclideanSpace ℝ (Fin d_Z) →L[ℝ] Matrix.WeightedEuclidean M_u) :
    Matrix (Fin d_U) (Fin d_Z) ℝ :=
  Matrix.of fun i j ↦ Matrix.ofWeightedEuclidean (J (EuclideanSpace.basisFun (Fin d_Z) ℝ j)) i
/-- Entry formula for `weightedClmMatrix M_u J`. -/
@[simp, grind =] theorem weightedClmMatrix_apply {d_U d_Z : ℕ}
    (M_u : Matrix (Fin d_U) (Fin d_U) ℝ) [Fact M_u.PosDef]
    (J : EuclideanSpace ℝ (Fin d_Z) →L[ℝ] Matrix.WeightedEuclidean M_u)
    (i : Fin d_U) (j : Fin d_Z) :
    weightedClmMatrix M_u J i j =
      Matrix.ofWeightedEuclidean (J (EuclideanSpace.basisFun (Fin d_Z) ℝ j)) i := by rfl
/-- Reduced control Jacobian `Φᵀ * M_u * ∂_z u` of size `r_U × d_Z`. -/
noncomputable def reducedControlJacobian {d_U r_U d_Z : ℕ}
    (M_u : Matrix (Fin d_U) (Fin d_U) ℝ) [Fact M_u.PosDef] (Φ : Matrix (Fin d_U) (Fin r_U) ℝ)
    (J : EuclideanSpace ℝ (Fin d_Z) →L[ℝ] Matrix.WeightedEuclidean M_u) :
    Matrix (Fin r_U) (Fin d_Z) ℝ := Φᵀ * M_u * weightedClmMatrix M_u J
/-- Definitional unfolding of `reducedControlJacobian`. -/
theorem reducedControlJacobian_def {d_U r_U d_Z : ℕ}
    (M_u : Matrix (Fin d_U) (Fin d_U) ℝ) [Fact M_u.PosDef] (Φ : Matrix (Fin d_U) (Fin r_U) ℝ)
    (J : EuclideanSpace ℝ (Fin d_Z) →L[ℝ] Matrix.WeightedEuclidean M_u) :
    reducedControlJacobian M_u Φ J = Φᵀ * M_u * weightedClmMatrix M_u J := by rfl

private lemma euclidClmMatrix_rbEncodeCLM_comp {d_U r_U d_Z : ℕ}
    (M_u : Matrix (Fin d_U) (Fin d_U) ℝ) [Fact M_u.PosDef] (Φ : Matrix (Fin d_U) (Fin r_U) ℝ)
    (J : EuclideanSpace ℝ (Fin d_Z) →L[ℝ] Matrix.WeightedEuclidean M_u) :
    euclidClmMatrix ((rbEncodeCLM M_u Φ).comp J) = reducedControlJacobian M_u Φ J := by
  ext i j; rw [euclidClmMatrix_apply, ContinuousLinearMap.comp_apply, ofLp_rbEncodeCLM,
    Matrix.mulVec_mulVec, reducedControlJacobian_def, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rfl

/-- Squared Frobenius norm `‖A‖_F ^ 2` of a real matrix via `Matrix.frobeniusNormedAddCommGroup`. -/
noncomputable def frobeniusNormSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  @Norm.norm (Matrix m n ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm A ^ 2
/-- Sum-of-squared-entries formula `∑ i, ∑ j, A i j ^ 2` for `frobeniusNormSq A`. -/
@[simp, grind =] theorem frobeniusNormSq_eq_sum {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : frobeniusNormSq A = ∑ i, ∑ j, A i j ^ 2 := by
  let _ : NormedAddCommGroup (Matrix m n ℝ) := Matrix.frobeniusNormedAddCommGroup
  change ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2; rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma sq_hilbertSchmidtNorm_euclideanSpace {d_Z : ℕ} {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (T : EuclideanSpace ℝ (Fin d_Z) →L[ℝ] F) :
    T.hilbertSchmidtNorm ^ 2 =
      ∑ j : Fin d_Z, ‖T (EuclideanSpace.basisFun (Fin d_Z) ℝ j)‖ ^ 2 := by
  let b := (EuclideanSpace.basisFun (Fin d_Z) ℝ).toHilbertBasis
  rw [T.sq_hilbertSchmidtNorm b, T.hilbertSchmidtEnergy_def b, tsum_fintype]
  simp_rw [show ∀ j : Fin d_Z, ‖T (b j)‖ₑ ^ 2 =
    ENNReal.ofReal (‖T (EuclideanSpace.basisFun (Fin d_Z) ℝ j)‖ ^ 2) from fun j ↦ by
      rw [congrFun (OrthonormalBasis.coe_toHilbertBasis _) j, ← ofReal_norm,
        ENNReal.ofReal_pow (norm_nonneg _)]]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- Squared Hilbert--Schmidt norm of `L` equals `frobeniusNormSq (euclidClmMatrix L)`. -/
theorem sq_hilbertSchmidtNorm_eq_frobeniusNormSq {d_Z r_U : ℕ}
    (L : EuclideanSpace ℝ (Fin d_Z) →L[ℝ] EuclideanSpace ℝ (Fin r_U)) :
    L.hilbertSchmidtNorm ^ 2 = frobeniusNormSq (euclidClmMatrix L) := by
  rw [sq_hilbertSchmidtNorm_euclideanSpace, frobeniusNormSq_eq_sum]
  simp_rw [euclidean_norm_sq_eq_sum, euclidClmMatrix_apply]; exact Finset.sum_comm

section DinoLosses
variable {d_U r_U d_M r_M d_Z : ℕ} (M_u : Matrix (Fin d_U) (Fin d_U) ℝ) [Fact M_u.PosDef]

section LossDefs
variable (Ψ : Matrix (Fin d_M) (Fin r_M) ℝ) (Φ : Matrix (Fin d_U) (Fin r_U) ℝ)
  (b : Matrix.WeightedEuclidean M_u)
/-- Full-space pointwise DINO loss at `(m, z)`. -/
noncomputable def fullDinoPointwiseLoss
    (φ_w : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin d_Z) → EuclideanSpace ℝ (Fin r_U))
    (m : EuclideanSpace ℝ (Fin d_M)) (z : EuclideanSpace ℝ (Fin d_Z))
    (u_mz : Matrix.WeightedEuclidean M_u)
    (J_mz : EuclideanSpace ℝ (Fin d_Z) →L[ℝ] Matrix.WeightedEuclidean M_u) : ℝ :=
  ‖mrnoOp M_u Ψ Φ b φ_w m z - u_mz‖ ^ 2 +
    (fderiv ℝ (mrnoOp M_u Ψ Φ b φ_w m) z - J_mz).hilbertSchmidtNorm ^ 2
/-- Reduced-space pointwise DINO loss in `ℝ^{r_U}` and `ℝ^{r_U × d_Z}`. -/
noncomputable def reducedDinoPointwiseLoss
    (φ_w : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin d_Z) → EuclideanSpace ℝ (Fin r_U))
    (m : EuclideanSpace ℝ (Fin d_M)) (z : EuclideanSpace ℝ (Fin d_Z))
    (u_mz : Matrix.WeightedEuclidean M_u)
    (J_mz : EuclideanSpace ℝ (Fin d_Z) →L[ℝ] Matrix.WeightedEuclidean M_u) : ℝ :=
  ‖φ_w (rbReduceParam Ψ m) z + rbEncodeCLM M_u Φ (b - u_mz)‖ ^ 2 +
    frobeniusNormSq
      (euclidClmMatrix (fderiv ℝ (φ_w (rbReduceParam Ψ m)) z) - reducedControlJacobian M_u Φ J_mz)
/-- Parameter-independent orthogonal truncation residual of the state and control Jacobian. -/
noncomputable def dinoOrthogonalResidual (u_mz : Matrix.WeightedEuclidean M_u)
    (J_mz : EuclideanSpace ℝ (Fin d_Z) →L[ℝ] Matrix.WeightedEuclidean M_u) : ℝ :=
  ‖(b - u_mz) - rbProjectorCLM M_u Φ (b - u_mz)‖ ^ 2 +
    ((ContinuousLinearMap.id ℝ (Matrix.WeightedEuclidean M_u) -
      rbProjectorCLM M_u Φ).comp J_mz).hilbertSchmidtNorm ^ 2
/-- Empirical multi-sample full-space DINO training risk over `N_s` samples. -/
noncomputable def empiricalFullDinoLoss {N_s : ℕ}
    (φ_w : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin d_Z) → EuclideanSpace ℝ (Fin r_U))
    (m_s : Fin N_s → EuclideanSpace ℝ (Fin d_M)) (z_s : Fin N_s → EuclideanSpace ℝ (Fin d_Z))
    (u_s : Fin N_s → Matrix.WeightedEuclidean M_u)
    (J_s : Fin N_s → (EuclideanSpace ℝ (Fin d_Z) →L[ℝ] Matrix.WeightedEuclidean M_u)) : ℝ :=
  (N_s : ℝ)⁻¹ * ∑ k : Fin N_s, fullDinoPointwiseLoss M_u Ψ Φ b φ_w (m_s k) (z_s k) (u_s k) (J_s k)
/-- Empirical multi-sample reduced-space DINO training risk over `N_s` samples. -/
noncomputable def empiricalReducedDinoLoss {N_s : ℕ}
    (φ_w : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin d_Z) → EuclideanSpace ℝ (Fin r_U))
    (m_s : Fin N_s → EuclideanSpace ℝ (Fin d_M)) (z_s : Fin N_s → EuclideanSpace ℝ (Fin d_Z))
    (u_s : Fin N_s → Matrix.WeightedEuclidean M_u)
    (J_s : Fin N_s → (EuclideanSpace ℝ (Fin d_Z) →L[ℝ] Matrix.WeightedEuclidean M_u)) : ℝ :=
  (N_s : ℝ)⁻¹ *
    ∑ k : Fin N_s, reducedDinoPointwiseLoss M_u Ψ Φ b φ_w (m_s k) (z_s k) (u_s k) (J_s k)
/-- Expected full-space $H^{(0,1)}_{\nu_m \otimes \nu_z}$ DINO training risk of `mrnoOp`. -/
noncomputable def expectedFullDinoLoss (ν_m : Measure (EuclideanSpace ℝ (Fin d_M)))
    (ν_z : Measure (EuclideanSpace ℝ (Fin d_Z)))
    (φ_w : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin d_Z) → EuclideanSpace ℝ (Fin r_U))
    (u : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Z) →
      Matrix.WeightedEuclidean M_u) : ℝ :=
  ∫ p, fullDinoPointwiseLoss M_u Ψ Φ b φ_w p.1 p.2 (u p.1 p.2) (fderiv ℝ (u p.1) p.2)
    ∂(ν_m.prod ν_z)
/-- Expected reduced-space $H^{(0,1)}_{\nu_m \otimes \nu_z}$ DINO training risk of `mrnoOp`. -/
noncomputable def expectedReducedDinoLoss (ν_m : Measure (EuclideanSpace ℝ (Fin d_M)))
    (ν_z : Measure (EuclideanSpace ℝ (Fin d_Z)))
    (φ_w : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin d_Z) → EuclideanSpace ℝ (Fin r_U))
    (u : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Z) →
      Matrix.WeightedEuclidean M_u) : ℝ :=
  ∫ p, reducedDinoPointwiseLoss M_u Ψ Φ b φ_w p.1 p.2 (u p.1 p.2) (fderiv ℝ (u p.1) p.2)
    ∂(ν_m.prod ν_z)
/-- Evaluation formula for `fullDinoPointwiseLoss`. -/
@[grind =] theorem fullDinoPointwiseLoss_apply
    (φ_w : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin d_Z) → EuclideanSpace ℝ (Fin r_U))
    (m : EuclideanSpace ℝ (Fin d_M)) (z : EuclideanSpace ℝ (Fin d_Z))
    (u_mz : Matrix.WeightedEuclidean M_u)
    (J_mz : EuclideanSpace ℝ (Fin d_Z) →L[ℝ] Matrix.WeightedEuclidean M_u) :
    fullDinoPointwiseLoss M_u Ψ Φ b φ_w m z u_mz J_mz = ‖mrnoOp M_u Ψ Φ b φ_w m z - u_mz‖ ^ 2 +
      (fderiv ℝ (mrnoOp M_u Ψ Φ b φ_w m) z - J_mz).hilbertSchmidtNorm ^ 2 := by rfl
/-- Evaluation formula for `reducedDinoPointwiseLoss`. -/
@[grind =] theorem reducedDinoPointwiseLoss_apply
    (φ_w : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin d_Z) → EuclideanSpace ℝ (Fin r_U))
    (m : EuclideanSpace ℝ (Fin d_M)) (z : EuclideanSpace ℝ (Fin d_Z))
    (u_mz : Matrix.WeightedEuclidean M_u)
    (J_mz : EuclideanSpace ℝ (Fin d_Z) →L[ℝ] Matrix.WeightedEuclidean M_u) :
    reducedDinoPointwiseLoss M_u Ψ Φ b φ_w m z u_mz J_mz =
      ‖φ_w (rbReduceParam Ψ m) z + rbEncodeCLM M_u Φ (b - u_mz)‖ ^ 2 + frobeniusNormSq
        (euclidClmMatrix (fderiv ℝ (φ_w (rbReduceParam Ψ m)) z) -
          reducedControlJacobian M_u Φ J_mz) := by rfl
/-- Evaluation formula for `dinoOrthogonalResidual`. -/
@[grind =] theorem dinoOrthogonalResidual_apply (u_mz : Matrix.WeightedEuclidean M_u)
    (J_mz : EuclideanSpace ℝ (Fin d_Z) →L[ℝ] Matrix.WeightedEuclidean M_u) :
    dinoOrthogonalResidual M_u Φ b u_mz J_mz = ‖(b - u_mz) - rbProjectorCLM M_u Φ (b - u_mz)‖ ^ 2 +
      ((ContinuousLinearMap.id ℝ (Matrix.WeightedEuclidean M_u) -
        rbProjectorCLM M_u Φ).comp J_mz).hilbertSchmidtNorm ^ 2 := by rfl
/-- Evaluation formula for `expectedFullDinoLoss`. -/
@[grind =] theorem expectedFullDinoLoss_apply (ν_m : Measure (EuclideanSpace ℝ (Fin d_M)))
    (ν_z : Measure (EuclideanSpace ℝ (Fin d_Z)))
    (φ_w : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin d_Z) → EuclideanSpace ℝ (Fin r_U))
    (u : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Z) → Matrix.WeightedEuclidean M_u) :
    expectedFullDinoLoss M_u Ψ Φ b ν_m ν_z φ_w u =
      ∫ p, fullDinoPointwiseLoss M_u Ψ Φ b φ_w p.1 p.2 (u p.1 p.2) (fderiv ℝ (u p.1) p.2)
        ∂(ν_m.prod ν_z) := by rfl
end LossDefs

variable {Ψ : Matrix (Fin d_M) (Fin r_M) ℝ} {Φ : Matrix (Fin d_U) (Fin r_U) ℝ}
  {φ_w : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin d_Z) → EuclideanSpace ℝ (Fin r_U)}
  {m : EuclideanSpace ℝ (Fin d_M)} {z : EuclideanSpace ℝ (Fin d_Z)}

private lemma hasFDerivAt_mrnoOp {b : Matrix.WeightedEuclidean M_u}
    (hdiff : DifferentiableAt ℝ (φ_w (rbReduceParam Ψ m)) z) :
    HasFDerivAt (mrnoOp M_u Ψ Φ b φ_w m)
      ((rbDecodeCLM M_u Φ).comp (fderiv ℝ (φ_w (rbReduceParam Ψ m)) z)) z :=
  ((rbDecodeCLM M_u Φ).hasFDerivAt.comp z hdiff.hasFDerivAt).add_const b
/-- Differentiability of `mrnoOp` with respect to the control variable `z`. -/
theorem differentiableAt_mrnoOp {b : Matrix.WeightedEuclidean M_u}
    (hdiff : DifferentiableAt ℝ (φ_w (rbReduceParam Ψ m)) z) :
    DifferentiableAt ℝ (mrnoOp M_u Ψ Φ b φ_w m) z :=
  (hasFDerivAt_mrnoOp M_u (b := b) hdiff).differentiableAt
/-- Control-Jacobian factorization `∂_z u_w(m, z) = Φ ∂_z φ_w(Ψᵀ m, z)`. -/
theorem fderiv_mrnoOp {b : Matrix.WeightedEuclidean M_u}
    (hdiff : DifferentiableAt ℝ (φ_w (rbReduceParam Ψ m)) z) :
    fderiv ℝ (mrnoOp M_u Ψ Φ b φ_w m) z =
      (rbDecodeCLM M_u Φ).comp (fderiv ℝ (φ_w (rbReduceParam Ψ m)) z) :=
  (hasFDerivAt_mrnoOp M_u (b := b) hdiff).fderiv
/-- Range inclusion of the control Jacobian `fderiv ℝ (mrnoOp M_u Ψ Φ b φ_w m) z` in `span(Φ)`. -/
theorem range_fderiv_mrnoOp_le {b : Matrix.WeightedEuclidean M_u}
    (hdiff : DifferentiableAt ℝ (φ_w (rbReduceParam Ψ m)) z) :
    LinearMap.range (fderiv ℝ (mrnoOp M_u Ψ Φ b φ_w m) z).toLinearMap ≤
      LinearMap.range (rbDecodeCLM M_u Φ).toLinearMap := by
  rw [fderiv_mrnoOp M_u hdiff]; exact LinearMap.range_comp_le_range _ _

/-- Exact Pythagorean identity for the control-Jacobian squared Hilbert--Schmidt error. -/
theorem pythagorean_controlJacobian_sq (hΦ : IsWeightedOrthonormal M_u Φ)
    (b : Matrix.WeightedEuclidean M_u) (hdiff : DifferentiableAt ℝ (φ_w (rbReduceParam Ψ m)) z)
    (J : EuclideanSpace ℝ (Fin d_Z) →L[ℝ] Matrix.WeightedEuclidean M_u) :
    (fderiv ℝ (mrnoOp M_u Ψ Φ b φ_w m) z - J).hilbertSchmidtNorm ^ 2 =
      frobeniusNormSq (euclidClmMatrix (fderiv ℝ (φ_w (rbReduceParam Ψ m)) z) -
        reducedControlJacobian M_u Φ J) +
      ((ContinuousLinearMap.id ℝ (Matrix.WeightedEuclidean M_u) -
        rbProjectorCLM M_u Φ).comp J).hilbertSchmidtNorm ^ 2 := by
  set L := fderiv ℝ (φ_w (rbReduceParam Ψ m)) z
  rw [fderiv_mrnoOp M_u hdiff, sq_hilbertSchmidtNorm_euclideanSpace,
    sq_hilbertSchmidtNorm_euclideanSpace, ← euclidClmMatrix_rbEncodeCLM_comp, ← euclidClmMatrix_sub,
    ← sq_hilbertSchmidtNorm_eq_frobeniusNormSq, sq_hilbertSchmidtNorm_euclideanSpace,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; set e := EuclideanSpace.basisFun (Fin d_Z) ℝ j
  have h2 : L e + rbEncodeCLM M_u Φ (-J e) = (L - (rbEncodeCLM M_u Φ).comp J) e := by
    rw [map_neg, ← sub_eq_add_neg]; rfl
  have h3 : -J e - rbProjectorCLM M_u Φ (-J e) =
      -((ContinuousLinearMap.id ℝ (Matrix.WeightedEuclidean M_u) -
        rbProjectorCLM M_u Φ).comp J e) := by
    rw [map_neg]; change -J e - -rbProjectorCLM M_u Φ (J e) = -(J e - rbProjectorCLM M_u Φ (J e))
    abel
  rw [show ((rbDecodeCLM M_u Φ).comp L - J) e = rbDecodeCLM M_u Φ (L e) + (-J e) from
    sub_eq_add_neg _ _, norm_rbDecodeCLM_add_sq M_u hΦ, h2, h3, norm_neg]

/-- Pointwise decomposition of `fullDinoPointwiseLoss` into reduced loss plus residual. -/
theorem fullDinoPointwiseLoss_eq_add_residual (hΦ : IsWeightedOrthonormal M_u Φ)
    (b u_mz : Matrix.WeightedEuclidean M_u) (hdiff : DifferentiableAt ℝ (φ_w (rbReduceParam Ψ m)) z)
    (J_mz : EuclideanSpace ℝ (Fin d_Z) →L[ℝ] Matrix.WeightedEuclidean M_u) :
    fullDinoPointwiseLoss M_u Ψ Φ b φ_w m z u_mz J_mz =
      reducedDinoPointwiseLoss M_u Ψ Φ b φ_w m z u_mz J_mz +
        dinoOrthogonalResidual M_u Φ b u_mz J_mz := by
  have hstate : mrnoOp M_u Ψ Φ b φ_w m z - u_mz =
      rbDecodeCLM M_u Φ (φ_w (rbReduceParam Ψ m) z) + (b - u_mz) := by rw [mrnoOp_def]; abel
  rw [fullDinoPointwiseLoss, hstate, norm_rbDecodeCLM_add_sq M_u hΦ,
    pythagorean_controlJacobian_sq M_u hΦ b hdiff J_mz, reducedDinoPointwiseLoss,
    dinoOrthogonalResidual]; ring

section MinEquiv
variable {W : Type*} {S : Set W}
  {φ : W → EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin d_Z) → EuclideanSpace ℝ (Fin r_U)}
  {w_star : W}
/-- Pointwise minimizer equivalence between full-space and reduced-space DINO losses over `S`. -/
theorem isMinOn_fullDinoPointwiseLoss_iff (hΦ : IsWeightedOrthonormal M_u Φ)
    (b u_mz : Matrix.WeightedEuclidean M_u)
    (J_mz : EuclideanSpace ℝ (Fin d_Z) →L[ℝ] Matrix.WeightedEuclidean M_u) (hw_star : w_star ∈ S)
    (hdiff : ∀ w ∈ S, DifferentiableAt ℝ (φ w (rbReduceParam Ψ m)) z) :
    IsMinOn (fun w ↦ fullDinoPointwiseLoss M_u Ψ Φ b (φ w) m z u_mz J_mz) S w_star ↔
      IsMinOn (fun w ↦ reducedDinoPointwiseLoss M_u Ψ Φ b (φ w) m z u_mz J_mz) S w_star :=
  add_const_isMinOn_iff hw_star fun w hw ↦
    fullDinoPointwiseLoss_eq_add_residual M_u hΦ b u_mz (hdiff w hw) J_mz
/-- Minimizer equivalence for the empirical multi-sample DINO training objective. -/
theorem isMinOn_empiricalDinoLoss_iff {N_s : ℕ} (hΦ : IsWeightedOrthonormal M_u Φ)
    (b : Matrix.WeightedEuclidean M_u) (m_s : Fin N_s → EuclideanSpace ℝ (Fin d_M))
    (z_s : Fin N_s → EuclideanSpace ℝ (Fin d_Z)) (u_s : Fin N_s → Matrix.WeightedEuclidean M_u)
    (J_s : Fin N_s → (EuclideanSpace ℝ (Fin d_Z) →L[ℝ] Matrix.WeightedEuclidean M_u))
    (hw_star : w_star ∈ S) (hdiff : ∀ w ∈ S, ∀ k : Fin N_s,
      DifferentiableAt ℝ (φ w (rbReduceParam Ψ (m_s k))) (z_s k)) :
    IsMinOn (fun w ↦ empiricalFullDinoLoss M_u Ψ Φ b (φ w) m_s z_s u_s J_s) S w_star ↔
      IsMinOn (fun w ↦ empiricalReducedDinoLoss M_u Ψ Φ b (φ w) m_s z_s u_s J_s) S w_star := by
  refine add_const_isMinOn_iff
    (c := (N_s : ℝ)⁻¹ * ∑ k : Fin N_s, dinoOrthogonalResidual M_u Φ b (u_s k) (J_s k))
    hw_star fun w hw ↦ ?_
  rw [empiricalFullDinoLoss, empiricalReducedDinoLoss, ← mul_add, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦
    fullDinoPointwiseLoss_eq_add_residual M_u hΦ b (u_s k) (hdiff w hw k) (J_s k)

section Expected
variable (ν_m : Measure (EuclideanSpace ℝ (Fin d_M))) (ν_z : Measure (EuclideanSpace ℝ (Fin d_Z)))
  (u : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Z) → Matrix.WeightedEuclidean M_u)
/-- Expected $H^{(0,1)}_{\nu_m \otimes \nu_z}$ DINO risk decomposition. -/
theorem expectedFullDinoLoss_eq_add_residual (hΦ : IsWeightedOrthonormal M_u Φ)
    (b : Matrix.WeightedEuclidean M_u)
    (hdiff : ∀ᵐ p ∂(ν_m.prod ν_z), DifferentiableAt ℝ (φ_w (rbReduceParam Ψ p.1)) p.2)
    (hint_red : Integrable (fun p ↦ reducedDinoPointwiseLoss M_u Ψ Φ b φ_w p.1 p.2 (u p.1 p.2)
      (fderiv ℝ (u p.1) p.2)) (ν_m.prod ν_z))
    (hint_orth : Integrable (fun p ↦ dinoOrthogonalResidual M_u Φ b (u p.1 p.2)
      (fderiv ℝ (u p.1) p.2)) (ν_m.prod ν_z)) :
    expectedFullDinoLoss M_u Ψ Φ b ν_m ν_z φ_w u =
      expectedReducedDinoLoss M_u Ψ Φ b ν_m ν_z φ_w u +
        ∫ p, dinoOrthogonalResidual M_u Φ b (u p.1 p.2) (fderiv ℝ (u p.1) p.2) ∂(ν_m.prod ν_z) := by
  rw [expectedFullDinoLoss, expectedReducedDinoLoss, ← integral_add hint_red hint_orth]
  exact integral_congr_ae (hdiff.mono fun p hp ↦
    fullDinoPointwiseLoss_eq_add_residual M_u hΦ b (u p.1 p.2) hp (fderiv ℝ (u p.1) p.2))
/-- Minimizer equivalence for the expected $H^{(0,1)}_{\nu_m \otimes \nu_z}$ DINO risk. -/
theorem isMinOn_expectedDinoLoss_iff (hΦ : IsWeightedOrthonormal M_u Φ)
    (b : Matrix.WeightedEuclidean M_u) (hw_star : w_star ∈ S)
    (hdiff : ∀ w ∈ S, ∀ᵐ p ∂(ν_m.prod ν_z), DifferentiableAt ℝ (φ w (rbReduceParam Ψ p.1)) p.2)
    (hint_red : ∀ w ∈ S, Integrable (fun p ↦ reducedDinoPointwiseLoss M_u Ψ Φ b (φ w) p.1 p.2
      (u p.1 p.2) (fderiv ℝ (u p.1) p.2)) (ν_m.prod ν_z))
    (hint_orth : Integrable (fun p ↦ dinoOrthogonalResidual M_u Φ b (u p.1 p.2)
      (fderiv ℝ (u p.1) p.2)) (ν_m.prod ν_z)) :
    IsMinOn (fun w ↦ expectedFullDinoLoss M_u Ψ Φ b ν_m ν_z (φ w) u) S w_star ↔
      IsMinOn (fun w ↦ expectedReducedDinoLoss M_u Ψ Φ b ν_m ν_z (φ w) u) S w_star :=
  add_const_isMinOn_iff hw_star fun w hw ↦
    expectedFullDinoLoss_eq_add_residual M_u ν_m ν_z u hΦ b (hdiff w hw) (hint_red w hw) hint_orth
end Expected
end MinEquiv
end DinoLosses

/-- Sum of squared self-inner-products `∑ j, ⟪A e_j, A e_j⟫_ℝ ^ 2` along the standard basis. -/
noncomputable def sumSqSelfInner {d_Z : ℕ} {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : EuclideanSpace ℝ (Fin d_Z) →L[ℝ] F) : ℝ :=
  ∑ j : Fin d_Z,
    ⟪A (EuclideanSpace.basisFun (Fin d_Z) ℝ j), A (EuclideanSpace.basisFun (Fin d_Z) ℝ j)⟫_ℝ ^ 2

/-- Counterexample showing that replacing `hilbertSchmidtNorm ^ 2` by `sumSqSelfInner` breaks the
reduced-basis DINO minimizer equivalence when the orthogonal Jacobian residual is nonzero. -/
theorem minimizer_equiv_fails_for_sumSqSelfInner :
    let M_u : Matrix (Fin 2) (Fin 2) ℝ := 1; let _ : Fact M_u.PosDef := ⟨Matrix.PosDef.one⟩
    ∃ (Ψ : Matrix (Fin 1) (Fin 1) ℝ) (Φ : Matrix (Fin 2) (Fin 1) ℝ)
      (φ : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (J : EuclideanSpace ℝ (Fin 2) →L[ℝ] Matrix.WeightedEuclidean M_u),
      IsWeightedOrthonormal M_u Φ ∧
      (∀ w : ℝ, DifferentiableAt ℝ (φ w (rbReduceParam Ψ 0)) 0) ∧
      IsMinOn (fun w : ℝ ↦ reducedDinoPointwiseLoss M_u Ψ Φ 0 (φ w) 0 0 0 J) Set.univ (1 / 2) ∧
      ¬ IsMinOn (fun w : ℝ ↦ ‖mrnoOp M_u Ψ Φ 0 (φ w) 0 0 - 0‖ ^ 2 +
          sumSqSelfInner (fderiv ℝ (mrnoOp M_u Ψ Φ 0 (φ w) 0) 0 - J)) Set.univ (1 / 2) := by
  let M_u : Matrix (Fin 2) (Fin 2) ℝ := 1; let _ : Fact M_u.PosDef := ⟨Matrix.PosDef.one⟩
  let Ψ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Φ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let L_sum : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ({ toFun := fun z ↦ WithLp.toLp 2 (fun _ ↦ z.ofLp 0 + z.ofLp 1)
       map_add' := fun x y ↦ by ext i; simp; ring
       map_smul' := fun c x ↦ by ext i; simp; ring } :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)).toContinuousLinearMap
  let φ : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
    fun w _ z ↦ (w • L_sum) z
  let M_J : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 2 else 0
  let J : EuclideanSpace ℝ (Fin 2) →L[ℝ] Matrix.WeightedEuclidean M_u :=
    (Matrix.toWeightedCLM M_u M_J).comp (Matrix.weightedEuclideanEquivLp M_u).toContinuousLinearMap
  have hLs : ∀ (v : ℝ) (j : Fin 2),
      ((v • L_sum) (EuclideanSpace.basisFun (Fin 2) ℝ j)).ofLp 0 = v := fun v j ↦ by
    change v * ((EuclideanSpace.basisFun (Fin 2) ℝ j).ofLp 0 +
      (EuclideanSpace.basisFun (Fin 2) ℝ j).ofLp 1) = v; fin_cases j <;> simp
  have hJe0 : Matrix.ofWeightedEuclidean (J (EuclideanSpace.basisFun (Fin 2) ℝ 0)) =
      fun i ↦ if i = 0 then 1 else 0 := by
    ext i; fin_cases i <;> simp [J, M_J, Matrix.mulVec, dotProduct, -Matrix.mulVec_single]
  have hJe1 : Matrix.ofWeightedEuclidean (J (EuclideanSpace.basisFun (Fin 2) ℝ 1)) =
      fun i ↦ if i = 1 then 2 else 0 := by
    ext i; fin_cases i <;> simp [J, M_J, Matrix.mulVec, dotProduct, -Matrix.mulVec_single]
  refine ⟨Ψ, Φ, φ, J, ?_, fun w ↦ (w • L_sum).differentiableAt, ?_, ?_⟩
  · rw [isWeightedOrthonormal_iff]; ext i j; fin_cases i; fin_cases j; simp [Φ, Matrix.mul_apply]
  · rw [isMinOn_univ_iff]; intro w
    have hrc0 : reducedControlJacobian M_u Φ J 0 0 = 1 := by
      rw [← euclidClmMatrix_rbEncodeCLM_comp, euclidClmMatrix_apply,
        ContinuousLinearMap.comp_apply, ofLp_rbEncodeCLM, hJe0]
      simp [M_u, Φ, Matrix.mulVec, dotProduct]
    have hrc1 : reducedControlJacobian M_u Φ J 0 1 = 0 := by
      rw [← euclidClmMatrix_rbEncodeCLM_comp, euclidClmMatrix_apply,
        ContinuousLinearMap.comp_apply, ofLp_rbEncodeCLM, hJe1]
      simp [M_u, Φ, Matrix.mulVec, dotProduct]
    have hred : ∀ v : ℝ,
        reducedDinoPointwiseLoss M_u Ψ Φ 0 (φ v) 0 0 0 J = (v - 1) ^ 2 + v ^ 2 := fun v ↦ by
      have h0 : φ v (rbReduceParam Ψ 0) 0 +
          rbEncodeCLM M_u Φ ((0 : Matrix.WeightedEuclidean M_u) - 0) = 0 := by
        change (v • L_sum) 0 + rbEncodeCLM M_u Φ (0 - 0) = 0
        rw [map_zero, sub_self, map_zero, add_zero]
      rw [reducedDinoPointwiseLoss, h0, norm_zero, sq, mul_zero, zero_add, (v • L_sum).fderiv,
        frobeniusNormSq_eq_sum, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.sub_apply,
        Matrix.sub_apply, euclidClmMatrix_apply, euclidClmMatrix_apply, hLs, hLs, hrc0, hrc1,
        sub_zero]
    rw [hred (1 / 2), hred w]; nlinarith [sq_nonneg (w - 1 / 2)]
  · rw [isMinOn_univ_iff]; push Not; refine ⟨0, ?_⟩
    have htypo : ∀ v : ℝ, ‖mrnoOp M_u Ψ Φ 0 (φ v) 0 0 - 0‖ ^ 2 +
          sumSqSelfInner (fderiv ℝ (mrnoOp M_u Ψ Φ 0 (φ v) 0) 0 - J) =
        ((v - 1) ^ 2) ^ 2 + (v ^ 2 + 4) ^ 2 := fun v ↦ by
      have hmr0 : mrnoOp M_u Ψ Φ 0 (φ v) 0 0 - 0 = 0 := by
        change rbDecodeCLM M_u Φ ((v • L_sum) 0) + 0 - 0 = 0
        rw [map_zero, map_zero, add_zero, sub_zero]
      have hfd : fderiv ℝ (mrnoOp M_u Ψ Φ 0 (φ v) 0) 0 =
          (rbDecodeCLM M_u Φ).comp (v • L_sum) := by
        rw [fderiv_mrnoOp M_u (v • L_sum).differentiableAt, (v • L_sum).fderiv]
      have hv0 : ∀ j : Fin 2, (Φ *ᵥ ((v • L_sum) (EuclideanSpace.basisFun (Fin 2) ℝ j)).ofLp) =
          fun i ↦ if i = 0 then v else 0 := fun j ↦ by
        ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hLs v j]; fin_cases i <;> simp [Φ]
      rw [hmr0, norm_zero, sq, mul_zero, zero_add, hfd, sumSqSelfInner, Fin.sum_univ_two]
      simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply,
        Matrix.inner_weightedEuclidean_apply, map_sub, ofWeightedEuclidean_rbDecodeCLM,
        hv0, hJe0, hJe1]
      simp [M_u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    rw [htypo 0, htypo (1 / 2)]; norm_num

/-! ### 4. Forward vs. Adjoint Reduced Control Jacobian -/

section Sensitivity
variable {d_U r_U d_Z : ℕ}
/-- Equivalence between `A * V_fwd = B` and `d_Z` column-wise linearized state systems. -/
theorem forward_sensitivity_col_iff (A : Matrix (Fin d_U) (Fin d_U) ℝ)
    (B V_fwd : Matrix (Fin d_U) (Fin d_Z) ℝ) :
    A * V_fwd = B ↔ ∀ j : Fin d_Z, A *ᵥ (fun i ↦ V_fwd i j) = fun i ↦ B i j := by
  refine ⟨fun h j ↦ funext fun i ↦ ?_, fun h ↦ Matrix.ext fun i j ↦ ?_⟩
  · rw [← h, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  · rw [Matrix.mul_apply, ← congrFun (h j) i, Matrix.mulVec, dotProduct]
/-- Equivalence between `Aᵀ * P_adj = M_u * Φ` and `r_U` column-wise adjoint PDE systems. -/
theorem adjoint_sensitivity_col_iff (M_u A : Matrix (Fin d_U) (Fin d_U) ℝ)
    (Φ P_adj : Matrix (Fin d_U) (Fin r_U) ℝ) :
    Aᵀ * P_adj = M_u * Φ ↔ ∀ k : Fin r_U, Aᵀ *ᵥ (fun i ↦ P_adj i k) = fun i ↦ (M_u * Φ) i k :=
  forward_sensitivity_col_iff Aᵀ (M_u * Φ) P_adj
/-- Unique solvability of the `d_Z`-column forward linearized state system `A * V_fwd = B`. -/
theorem forward_sensitivity_eq_inv_mul {A : Matrix (Fin d_U) (Fin d_U) ℝ} (hA : IsUnit A.det)
    {B V_fwd : Matrix (Fin d_U) (Fin d_Z) ℝ} : A * V_fwd = B ↔ V_fwd = A⁻¹ * B := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    rw [h, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA, Matrix.one_mul]⟩
  rw [← h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA, Matrix.one_mul]
/-- Unique solvability of the `r_U`-column adjoint linearized system `Aᵀ * P_adj = M_u * Φ`. -/
theorem adjoint_sensitivity_eq_transpose_inv_mul {M_u A : Matrix (Fin d_U) (Fin d_U) ℝ}
    (hA : IsUnit A.det) {Φ P_adj : Matrix (Fin d_U) (Fin r_U) ℝ} :
    Aᵀ * P_adj = M_u * Φ ↔ P_adj = (Aᵀ)⁻¹ * (M_u * Φ) := by
  have hAt : IsUnit Aᵀ.det := by rwa [Matrix.det_transpose]
  exact forward_sensitivity_eq_inv_mul hAt
/-- Forward-mode reduced control Jacobian `-(Φᵀ * M_u * A⁻¹ * B) = -(Φᵀ * M_u * V_fwd)`. -/
theorem reducedControlJacobian_forward_eq (M_u : Matrix (Fin d_U) (Fin d_U) ℝ)
    (Φ : Matrix (Fin d_U) (Fin r_U) ℝ) {A : Matrix (Fin d_U) (Fin d_U) ℝ} (hA : IsUnit A.det)
    {B V_fwd : Matrix (Fin d_U) (Fin d_Z) ℝ} (hfwd : A * V_fwd = B) :
    -(Φᵀ * M_u * A⁻¹ * B) = -(Φᵀ * M_u * V_fwd) := by
  rw [(forward_sensitivity_eq_inv_mul hA).mp hfwd, Matrix.mul_assoc]
/-- Adjoint-mode reduced control Jacobian `-(Φᵀ * M_u * A⁻¹ * B) = -(P_adjᵀ * B)`. -/
theorem reducedControlJacobian_adjoint_eq {M_u : Matrix (Fin d_U) (Fin d_U) ℝ} (hM : M_u.PosDef)
    (Φ : Matrix (Fin d_U) (Fin r_U) ℝ) {A : Matrix (Fin d_U) (Fin d_U) ℝ} (hA : IsUnit A.det)
    (B : Matrix (Fin d_U) (Fin d_Z) ℝ) {P_adj : Matrix (Fin d_U) (Fin r_U) ℝ}
    (hadj : Aᵀ * P_adj = M_u * Φ) : -(Φᵀ * M_u * A⁻¹ * B) = -(P_adjᵀ * B) := by
  have hMu : M_uᵀ = M_u := by simpa using hM.isHermitian.eq
  congr 1; calc Φᵀ * M_u * A⁻¹ * B
      = (M_u * Φ)ᵀ * (A⁻¹ * B) := by rw [Matrix.transpose_mul, hMu, Matrix.mul_assoc]
    _ = P_adjᵀ * (A * A⁻¹) * B := by
        rw [← hadj, Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
    _ = P_adjᵀ * B := by rw [Matrix.mul_nonsing_inv _ hA, Matrix.mul_one]
/-- Forward (`d_Z` linear solves) and adjoint (`r_U` adjoint linear solves) sensitivity equations
yield the exact same reduced control Jacobian. -/
theorem reducedControlJacobian_forward_eq_adjoint {M_u : Matrix (Fin d_U) (Fin d_U) ℝ}
    (hM : M_u.PosDef) (Φ : Matrix (Fin d_U) (Fin r_U) ℝ) {A : Matrix (Fin d_U) (Fin d_U) ℝ}
    (hA : IsUnit A.det) {B V_fwd : Matrix (Fin d_U) (Fin d_Z) ℝ} (hfwd : A * V_fwd = B)
    {P_adj : Matrix (Fin d_U) (Fin r_U) ℝ} (hadj : Aᵀ * P_adj = M_u * Φ) :
    -(Φᵀ * M_u * V_fwd) = -(P_adjᵀ * B) := by
  rw [← reducedControlJacobian_forward_eq M_u Φ hA hfwd,
    reducedControlJacobian_adjoint_eq hM Φ hA B hadj]
/-- Implicit-function-theorem reduced control Jacobian identity under `(toWeightedCLM M_u A) ∘
fderiv u z + J_R = 0`. -/
theorem reducedControlJacobian_implicit_eq (M_u : Matrix (Fin d_U) (Fin d_U) ℝ) [Fact M_u.PosDef]
    (Φ : Matrix (Fin d_U) (Fin r_U) ℝ) {A : Matrix (Fin d_U) (Fin d_U) ℝ} (hA : IsUnit A.det)
    {u : EuclideanSpace ℝ (Fin d_Z) → Matrix.WeightedEuclidean M_u} {z : EuclideanSpace ℝ (Fin d_Z)}
    {J_R : EuclideanSpace ℝ (Fin d_Z) →L[ℝ] Matrix.WeightedEuclidean M_u}
    (hlin : (Matrix.toWeightedCLM M_u A).comp (fderiv ℝ u z) + J_R = 0) :
    reducedControlJacobian M_u Φ (fderiv ℝ u z) =
      -(Φᵀ * M_u * A⁻¹ * weightedClmMatrix M_u J_R) := by
  have hmat : A * weightedClmMatrix M_u (fderiv ℝ u z) = -weightedClmMatrix M_u J_R := by
    ext i j; set e := EuclideanSpace.basisFun (Fin d_Z) ℝ j
    have heval := congrFun (congrArg Matrix.ofWeightedEuclidean
      (congrArg (fun T ↦ T e) (eq_neg_of_add_eq_zero_left hlin))) i
    change Matrix.ofWeightedEuclidean (Matrix.toWeightedCLM M_u A (fderiv ℝ u z e)) i =
      Matrix.ofWeightedEuclidean (-J_R e) i at heval
    rw [Matrix.ofWeightedEuclidean_toWeightedCLM, map_neg, Pi.neg_apply] at heval
    rw [Matrix.mul_apply, Matrix.neg_apply, weightedClmMatrix_apply, ← heval, Matrix.mulVec,
      dotProduct]; rfl
  rw [reducedControlJacobian_def, (forward_sensitivity_eq_inv_mul hA).mp hmat, Matrix.mul_neg,
    Matrix.mul_neg, ← Matrix.mul_assoc (Φᵀ * M_u)]
/-- Optimal forward-vs-adjoint linear-solve selection requiring `min d_Z r_U` solves with `A`
(when `d_Z < r_U`) or `Aᵀ` (when `r_U ≤ d_Z`) to evaluate `-(Φᵀ * M_u * A⁻¹ * B)`. -/
theorem exists_reducedControlJacobian_min_solves {M_u : Matrix (Fin d_U) (Fin d_U) ℝ}
    (hM : M_u.PosDef) (Φ : Matrix (Fin d_U) (Fin r_U) ℝ) {A : Matrix (Fin d_U) (Fin d_U) ℝ}
    (hA : IsUnit A.det) (B : Matrix (Fin d_U) (Fin d_Z) ℝ) :
    ∃ n_solves : ℕ, n_solves = min d_Z r_U ∧
      ((d_Z < r_U ∧ n_solves = d_Z ∧
          ∃ V_fwd : Matrix (Fin d_U) (Fin d_Z) ℝ,
            (∀ j : Fin d_Z, A *ᵥ (fun i ↦ V_fwd i j) = fun i ↦ B i j) ∧
            -(Φᵀ * M_u * A⁻¹ * B) = -(Φᵀ * M_u * V_fwd)) ∨
        (r_U ≤ d_Z ∧ n_solves = r_U ∧
          ∃ P_adj : Matrix (Fin d_U) (Fin r_U) ℝ,
            (∀ k : Fin r_U, Aᵀ *ᵥ (fun i ↦ P_adj i k) = fun i ↦ (M_u * Φ) i k) ∧
            -(Φᵀ * M_u * A⁻¹ * B) = -(P_adjᵀ * B))) := by
  rcases lt_or_ge d_Z r_U with hlt | hle
  · have hfwd : A * (A⁻¹ * B) = B := (forward_sensitivity_eq_inv_mul hA).mpr rfl
    exact ⟨d_Z, (Nat.min_eq_left hlt.le).symm, Or.inl ⟨hlt, rfl, A⁻¹ * B,
      (forward_sensitivity_col_iff A B _).mp hfwd, reducedControlJacobian_forward_eq M_u Φ hA hfwd⟩⟩
  · have hadj : Aᵀ * ((Aᵀ)⁻¹ * (M_u * Φ)) = M_u * Φ :=
      (adjoint_sensitivity_eq_transpose_inv_mul hA).mpr rfl
    exact ⟨r_U, (Nat.min_eq_right hle).symm, Or.inr ⟨hle, rfl, (Aᵀ)⁻¹ * (M_u * Φ),
      (adjoint_sensitivity_col_iff M_u A Φ _).mp hadj,
        reducedControlJacobian_adjoint_eq hM Φ hA B hadj⟩⟩
end Sensitivity

end Papers.arxiv_2305_20053
