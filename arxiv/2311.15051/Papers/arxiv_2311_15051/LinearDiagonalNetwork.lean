module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prin Phunyaphibarn, Junghyun Lee, Bohan
   Wang, Huishuai Zhang, Chulhee Yun, "Gradient Descent with Polyak's Momentum Finds Flatter
   Minima via Large Catapults", arXiv:2311.15051 (v3), https://arxiv.org/abs/2311.15051v3.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2311_15051.ToyRecurrence

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Depth-2 Linear Diagonal Network, Gradient Flow Limit, and Extended Catapult Quantities

Depth-2 linear diagonal network architecture, single-datapoint mean-squared-error loss, exact
first and second Fréchet derivatives, rank-1 Hessian decomposition and sharpness at global minima,
continuous-time gradient-flow hyperbolic conservation law and asymptotic limit, and generalized
catapult summary quantities `τ_u`, `C_u`, `C_v` from Prin Phunyaphibarn, Junghyun Lee, Bohan Wang,
Huishuai Zhang, and Chulhee Yun, *Gradient Descent with Polyak's Momentum Finds Flatter Minima via
Large Catapults* (`arXiv:2311.15051v3`).

## Main declarations

- `Papers.arxiv_2311_15051.ldnWeight`, `Papers.arxiv_2311_15051.ldnPredict`,
  `Papers.arxiv_2311_15051.ldnOnes`, `Papers.arxiv_2311_15051.ldnSingleLoss`,
  `Papers.arxiv_2311_15051.ldnSingleLoss_eq_mse_single`: depth-2 linear diagonal network,
  balanced-initialization zeroing identity, and single-datapoint MSE loss reduction.
- `Papers.arxiv_2311_15051.hasGradientAt_ldnSingleLoss`,
  `Papers.arxiv_2311_15051.gradient_ldnSingleLoss_ofUV`,
  `Papers.arxiv_2311_15051.ldnHessian`,
  `Papers.arxiv_2311_15051.hasFDerivAt_gradient_ldnSingleLoss`: exact Fréchet gradient and second
  Fréchet derivative (Hessian) of `ldnSingleLoss`.
- `Papers.arxiv_2311_15051.ldnMinLeadingVec`,
  `Papers.arxiv_2311_15051.ldnHessian_at_min_eq_vecMulVec`,
  `Papers.arxiv_2311_15051.toEuclideanLin_ldnHessian_at_min`,
  `Papers.arxiv_2311_15051.hessianSharpness_ldnHessian_at_min`,
  `Papers.arxiv_2311_15051.four_le_hessianSharpness_ldnHessian_of_min`: unit leading eigenvector,
  rank-1 Hessian factorization, eigenvalue `8 v_*^2 + 4`, and minimal sharpness `4` at `(1, 0)`.
- `Papers.arxiv_2311_15051.IsLDNGradientFlow`, `Papers.arxiv_2311_15051.ldnFlowLimitU`,
  `Papers.arxiv_2311_15051.ldnFlowLimitV`, `Papers.arxiv_2311_15051.ldnFlowLimit`,
  `Papers.arxiv_2311_15051.coord_mul_eq_of_isLDNGradientFlow`,
  `Papers.arxiv_2311_15051.pos_coord_zero_of_isLDNGradientFlow`,
  `Papers.arxiv_2311_15051.tendsto_of_isLDNGradientFlow`,
  `Papers.arxiv_2311_15051.ldnSampleFlow`: gradient-flow ODE conservation law, positivity
  invariance, closed-form limit uniqueness, asymptotic convergence, and explicit global witness.
- `Papers.arxiv_2311_15051.generalTauU`, `Papers.arxiv_2311_15051.generalCoeffCu`,
  `Papers.arxiv_2311_15051.generalCoeffCvENN`,
  `Papers.arxiv_2311_15051.generalTauU_toyIter_eq_tauU`,
  `Papers.arxiv_2311_15051.generalCoeffCu_toyIter_eq_coeffCu`,
  `Papers.arxiv_2311_15051.generalCoeffCvENN_toyIter_eq_coeffCvENN`: generalized crossing time
  and catapult coefficients recovering the ReLU scalar network quantities identically.

## Source correspondence

- `003LargeCatapults.tex:11-16, 24, 36`: `ldnWeight`, `ldnPredict`, `ldnOnes`, `ldnWeight_self`,
  `ldnWeight_balanced_ones`.
- `006LinearDiagonal.tex:36-45, 50-51`: `ldnSingleLoss`,
  `ldnSingleLoss_eq_mse_single`, `trajPrev`, `generalTauU`, `generalCoeffCu`, `generalCoeffCvENN`,
  `generalTauU_toyIter_eq_tauU`, `generalCoeffCu_toyIter_eq_coeffCu`,
  `generalCoeffCvENN_toyIter_eq_coeffCvENN`.
- `902Experiments.tex:55, 615-684`: `hasGradientAt_ldnSingleLoss`, `gradient_ldnSingleLoss_ofUV`,
  `ldnHessian`, `isHermitian_ldnHessian`, `hasFDerivAt_gradient_ldnSingleLoss`, `ldnMinLeadingVec`,
  `norm_ldnMinLeadingVec`, `ldnHessian_at_min_eq_vecMulVec`, `toEuclideanLin_ldnHessian_at_min`,
  `toEuclideanLin_ldnHessian_ldnMinLeadingVec`, `hessianSharpness_ldnHessian_at_min`,
  `four_le_hessianSharpness_ldnHessian_of_min`, `IsLDNGradientFlow`,
  `coord_mul_eq_of_isLDNGradientFlow`, `hasDerivAt_ldnSingleLoss_of_isLDNGradientFlow`,
  `antitoneOn_ldnSingleLoss_of_isLDNGradientFlow`, `pos_coord_zero_of_isLDNGradientFlow`,
  `ldnFlowLimitU`, `ldnFlowLimitV`, `ldnFlowLimit`, `eq_ldnFlowLimit_of_pos_mul_loss_eq_zero`,
  `tendsto_of_isLDNGradientFlow`, `ldnSampleFlow`, `isLDNGradientFlow_ldnSampleFlow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_15051

open Filter Topology Set
open scoped InnerProductSpace RealInnerProductSpace ENNReal

/-! ### Depth-2 Linear Diagonal Network and Single-Datapoint MSE Loss -/

/-- Effective linear weight vector `w = u ⊙ u - v ⊙ v` of a depth-2 linear diagonal network with
parameter vectors `u, v ∈ EuclideanSpace ℝ (Fin d)`. -/
noncomputable def ldnWeight {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i ↦ (u i) ^ 2 - (v i) ^ 2)

/-- Definitional unfolding of `ldnWeight`. -/
theorem ldnWeight_def {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ldnWeight u v = (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i ↦ (u i) ^ 2 - (v i) ^ 2) := by rfl

@[simp] theorem ldnWeight_apply {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ldnWeight u v i = (u i) ^ 2 - (v i) ^ 2 := by rfl

/-- Any balanced parameter pair `u = v` produces the zero effective linear weight vector. -/
@[simp] theorem ldnWeight_self {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) : ldnWeight u u = 0 := by
  ext i
  simp

/-- All-ones vector `(1, …, 1)` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def ldnOnes (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (fun _ ↦ 1)

/-- Definitional unfolding of `ldnOnes`. -/
theorem ldnOnes_def (d : ℕ) :
    ldnOnes d = (WithLp.equiv 2 (Fin d → ℝ)).symm (fun _ ↦ 1) := by rfl

@[simp] theorem ldnOnes_apply (d : ℕ) (i : Fin d) : ldnOnes d i = 1 := by rfl

/-- Balanced initialization `u₀ = v₀ = α • 1` yields zero effective linear weights. -/
theorem ldnWeight_balanced_ones {d : ℕ} (α : ℝ) :
    ldnWeight (α • ldnOnes d) (α • ldnOnes d) = 0 :=
  ldnWeight_self _

/-- Depth-2 linear diagonal network predictor `f(x; u, v) = ⟨u ⊙ u - v ⊙ v, x⟩` on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def ldnPredict {d : ℕ} (u v x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪ldnWeight u v, x⟫_ℝ

/-- Definitional unfolding of `ldnPredict`. -/
theorem ldnPredict_def {d : ℕ} (u v x : EuclideanSpace ℝ (Fin d)) :
    ldnPredict u v x = ⟪ldnWeight u v, x⟫_ℝ := by rfl

@[simp] theorem ldnPredict_apply {d : ℕ} (u v x : EuclideanSpace ℝ (Fin d)) :
    ldnPredict u v x = ⟪ldnWeight u v, x⟫_ℝ := by rfl

/-- Coordinate sum formula `f(x; u, v) = ∑ i, (u_i^2 - v_i^2) x_i` for `ldnPredict`. -/
theorem ldnPredict_eq_sum {d : ℕ} (u v x : EuclideanSpace ℝ (Fin d)) :
    ldnPredict u v x = ∑ i : Fin d, ((u i) ^ 2 - (v i) ^ 2) * x i := by
  rw [ldnPredict_def, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

/-- Single-datapoint mean-squared-error loss `𝓛(u, v) = (1 / 2) (u^2 - v^2 - 1)^2` for a
two-parameter linear diagonal network on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def ldnSingleLoss (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ((p 0) ^ 2 - (p 1) ^ 2 - 1) ^ 2

/-- Definitional unfolding of `ldnSingleLoss`. -/
theorem ldnSingleLoss_def (p : EuclideanSpace ℝ (Fin 2)) :
    ldnSingleLoss p = (1 / 2 : ℝ) * ((p 0) ^ 2 - (p 1) ^ 2 - 1) ^ 2 := by rfl

@[simp] theorem ldnSingleLoss_ofUV (u v : ℝ) :
    ldnSingleLoss (ofUV u v) = (1 / 2 : ℝ) * (u ^ 2 - v ^ 2 - 1) ^ 2 := by
  rw [ldnSingleLoss_def, ofUV_zero_coord, ofUV_one_coord]

@[simp] theorem ldnSingleLoss_nonneg (p : EuclideanSpace ℝ (Fin 2)) : 0 ≤ ldnSingleLoss p := by
  rw [ldnSingleLoss_def]
  positivity

/-- Global minima of `ldnSingleLoss` are characterized by the hyperbola `u^2 - v^2 = 1`. -/
theorem ldnSingleLoss_ofUV_eq_zero_iff (u v : ℝ) :
    ldnSingleLoss (ofUV u v) = 0 ↔ u ^ 2 - v ^ 2 = 1 := by
  rw [ldnSingleLoss_ofUV]
  constructor <;> intro h
  · nlinarith
  · rw [h]; ring

/-- Single-datapoint MSE loss `(1 / 2) (f(e₀; u e₀, v e₀) - 1)^2` of the depth-2 linear diagonal
network at `(x, y) = (e₀, 1)` reduces to `ldnSingleLoss (ofUV u v)`. -/
theorem ldnSingleLoss_eq_mse_single {d : ℕ} [NeZero d] (u v : ℝ) :
    (1 / 2 : ℝ) *
        (ldnPredict (EuclideanSpace.single (0 : Fin d) u)
          (EuclideanSpace.single (0 : Fin d) v) (EuclideanSpace.single (0 : Fin d) (1 : ℝ)) - 1) ^
          2 =
      ldnSingleLoss (ofUV u v) := by
  rw [ldnPredict_def, EuclideanSpace.inner_single_right]
  simp [ldnSingleLoss_ofUV]

/-! ### Exact Fréchet Gradient, Hessian, Rank-1 Decomposition, and Sharpness -/

private lemma ofUV_decomp (u v : ℝ) : ofUV u v = u • ofUV 1 0 + v • ofUV 0 1 := by
  rw [← ofUV_smul, ← ofUV_smul, ← ofUV_add]
  ring_nf

private lemma matrix_toEuclideanLin_zero (M : Matrix (Fin 2) (Fin 2) ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    M.toEuclideanLin w 0 = M 0 0 * w 0 + M 0 1 * w 1 := by
  simp [Matrix.toEuclideanLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma matrix_toEuclideanLin_one (M : Matrix (Fin 2) (Fin 2) ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    M.toEuclideanLin w 1 = M 1 0 * w 0 + M 1 1 * w 1 := by
  simp [Matrix.toEuclideanLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Exact Fréchet gradient `∇𝓛(u, v) = (2 (u^2 - v^2 - 1) u, -2 (u^2 - v^2 - 1) v)` of
`ldnSingleLoss` at `(u, v)`. -/
theorem hasGradientAt_ldnSingleLoss (u v : ℝ) :
    HasGradientAt ldnSingleLoss
      (ofUV (2 * (u ^ 2 - v ^ 2 - 1) * u) (-2 * (u ^ 2 - v ^ 2 - 1) * v)) (ofUV u v) := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let p := ofUV u v
  let π₀ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let π₁ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hr := ((π₀.hasFDerivAt (x := p).pow 2).sub (π₁.hasFDerivAt (x := p).pow 2)).sub
    (hasFDerivAt_const (1 : ℝ) p)
  have hloss : HasFDerivAt (𝕜 := ℝ) ldnSingleLoss _ p :=
    ((hr.pow 2).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  refine hloss.congr_fderiv ?_
  ext w
  rw [InnerProductSpace.toDual_apply_apply, ← ofUV_eta w, inner_ofUV]
  simp only [p, π₀, π₁, ofUV_zero_coord, ofUV_one_coord, ofUV_eta, PiLp.proj_apply,
    FunLike.coe_smul, FunLike.coe_sub, FunLike.coe_zero,
    Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul, nsmul_eq_mul]
  norm_num
  ring

@[simp] theorem gradient_ldnSingleLoss_ofUV (u v : ℝ) :
    gradient ldnSingleLoss (ofUV u v) =
      ofUV (2 * (u ^ 2 - v ^ 2 - 1) * u) (-2 * (u ^ 2 - v ^ 2 - 1) * v) :=
  (hasGradientAt_ldnSingleLoss u v).gradient

private lemma gradient_ldnSingleLoss_eq (p : EuclideanSpace ℝ (Fin 2)) :
    gradient ldnSingleLoss p =
      (2 * ((p 0) ^ 2 - (p 1) ^ 2 - 1) * p 0) • ofUV 1 0 +
        (-2 * ((p 0) ^ 2 - (p 1) ^ 2 - 1) * p 1) • ofUV 0 1 := by
  conv_lhs => rw [← ofUV_eta p, gradient_ldnSingleLoss_ofUV]
  exact ofUV_decomp _ _

/-- Exact `2 × 2` Hessian matrix
`[[6 u^2 - 2 v^2 - 2, -4 u v], [-4 u v, 6 v^2 - 2 u^2 + 2]]` of `ldnSingleLoss` at `(u, v)`. -/
def ldnHessian (u v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![6 * u ^ 2 - 2 * v ^ 2 - 2, -4 * u * v],
    ![-4 * u * v, 6 * v ^ 2 - 2 * u ^ 2 + 2]]

/-- Definitional unfolding of `ldnHessian`. -/
theorem ldnHessian_def (u v : ℝ) :
    ldnHessian u v =
      Matrix.of ![![6 * u ^ 2 - 2 * v ^ 2 - 2, -4 * u * v],
        ![-4 * u * v, 6 * v ^ 2 - 2 * u ^ 2 + 2]] := by rfl

/-- The Hessian matrix `ldnHessian u v` is real symmetric (`IsHermitian`). -/
theorem isHermitian_ldnHessian (u v : ℝ) : (ldnHessian u v).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ldnHessian_def]

/-- `ldnHessian u v` represents the genuine Fréchet derivative of `gradient ldnSingleLoss` at
`ofUV u v` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem hasFDerivAt_gradient_ldnSingleLoss (u v : ℝ) :
    HasFDerivAt (gradient ldnSingleLoss)
      (ldnHessian u v).toEuclideanLin.toContinuousLinearMap (ofUV u v) := by
  let p := ofUV u v
  let π₀ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let π₁ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have h0 := π₀.hasFDerivAt (x := p)
  have h1 := π₁.hasFDerivAt (x := p)
  have hr := ((h0.pow 2).sub (h1.pow 2)).sub (hasFDerivAt_const (1 : ℝ) p)
  have hg0 := ((hr.const_mul (2 : ℝ)).mul h0).smul_const (ofUV 1 0)
  have hg1 := ((hr.const_mul (-2 : ℝ)).mul h1).smul_const (ofUV 0 1)
  have hgrad : HasFDerivAt (𝕜 := ℝ) (gradient ldnSingleLoss) _ p :=
    (hg0.add hg1).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ (gradient_ldnSingleLoss_eq q).trans rfl)
  refine hgrad.congr_fderiv ?_
  ext w i
  have hw0 := matrix_toEuclideanLin_zero (ldnHessian u v) w
  have hw1 := matrix_toEuclideanLin_one (ldnHessian u v) w
  fin_cases i
  · change _ = (ldnHessian u v).toEuclideanLin w 0
    rw [hw0]
    simp only [p, π₀, π₁, ldnHessian_def, ofUV_zero_coord, ofUV_one_coord, PiLp.proj_apply,
      add_apply, ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, FunLike.coe_sub,
      FunLike.coe_zero, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, PiLp.add_apply,
      PiLp.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      nsmul_eq_mul]
    norm_num
    ring
  · change _ = (ldnHessian u v).toEuclideanLin w 1
    rw [hw1]
    simp only [p, π₀, π₁, ldnHessian_def, ofUV_zero_coord, ofUV_one_coord, PiLp.proj_apply,
      add_apply, ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, FunLike.coe_sub,
      FunLike.coe_zero, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, PiLp.add_apply,
      PiLp.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      nsmul_eq_mul]
    norm_num
    ring

/-- Leading unit eigenvector `(√(v_*^2 + 1) / √(2 v_*^2 + 1), -v_* / √(2 v_*^2 + 1))` of the
Hessian at a positive-`u` global minimum `(√(v_*^2 + 1), v_*)` of `ldnSingleLoss`. -/
noncomputable def ldnMinLeadingVec (vStar : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ofUV (Real.sqrt (vStar ^ 2 + 1) / Real.sqrt (2 * vStar ^ 2 + 1))
    (-vStar / Real.sqrt (2 * vStar ^ 2 + 1))

/-- Definitional unfolding of `ldnMinLeadingVec`. -/
theorem ldnMinLeadingVec_def (vStar : ℝ) :
    ldnMinLeadingVec vStar =
      ofUV (Real.sqrt (vStar ^ 2 + 1) / Real.sqrt (2 * vStar ^ 2 + 1))
        (-vStar / Real.sqrt (2 * vStar ^ 2 + 1)) := by rfl

/-- `ldnMinLeadingVec vStar` has unit Euclidean norm for every `vStar : ℝ`. -/
@[simp] theorem norm_ldnMinLeadingVec (vStar : ℝ) : ‖ldnMinLeadingVec vStar‖ = 1 := by
  have hden_pos : 0 < 2 * vStar ^ 2 + 1 := by positivity
  have hnum_nn : 0 ≤ vStar ^ 2 + 1 := by positivity
  have hsq : ‖ldnMinLeadingVec vStar‖ ^ 2 = 1 := by
    rw [ldnMinLeadingVec_def, norm_sq_ofUV, div_pow, div_pow, Real.sq_sqrt hnum_nn,
      Real.sq_sqrt hden_pos.le]
    field_simp [hden_pos.ne']
    ring
  nlinarith [norm_nonneg (ldnMinLeadingVec vStar)]

/-- Entrywise rank-1 outer-product factorization
`∇^2 𝓛(√(v_*^2 + 1), v_*) = (8 v_*^2 + 4) w_max(v_*) w_max(v_*)^⊤` at a global minimum. -/
theorem ldnHessian_at_min_eq_vecMulVec (vStar : ℝ) :
    ldnHessian (Real.sqrt (vStar ^ 2 + 1)) vStar =
      (8 * vStar ^ 2 + 4) • Matrix.vecMulVec (ldnMinLeadingVec vStar) (ldnMinLeadingVec vStar) := by
  have hden_pos : 0 < 2 * vStar ^ 2 + 1 := by positivity
  have hnum_nn : 0 ≤ vStar ^ 2 + 1 := by positivity
  have hsqrt_ne : Real.sqrt (2 * vStar ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr hden_pos).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    · change ldnHessian (Real.sqrt (vStar ^ 2 + 1)) vStar _ _ =
        (8 * vStar ^ 2 + 4) * (ldnMinLeadingVec vStar _ * ldnMinLeadingVec vStar _)
      simp only [Fin.zero_eta, Fin.mk_one, ldnHessian_def, ldnMinLeadingVec_def, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, ofUV_zero_coord, ofUV_one_coord,
        Real.sq_sqrt hnum_nn]
      field_simp [hsqrt_ne]
      rw [Real.sq_sqrt (by positivity : 0 ≤ vStar ^ 2 * 2 + 1)]
      try rw [Real.sq_sqrt hnum_nn]
      ring

/-- Operator rank-1 factorization of `(ldnHessian (√(v_*^2 + 1)) v_*).toEuclideanLin` along
`ldnMinLeadingVec v_*`. -/
theorem toEuclideanLin_ldnHessian_at_min (vStar : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    (ldnHessian (Real.sqrt (vStar ^ 2 + 1)) vStar).toEuclideanLin w =
      (8 * vStar ^ 2 + 4) • ⟪ldnMinLeadingVec vStar, w⟫_ℝ • ldnMinLeadingVec vStar := by
  let M := ldnHessian (Real.sqrt (vStar ^ 2 + 1)) vStar
  have hM : M =
      (8 * vStar ^ 2 + 4) • Matrix.vecMulVec (ldnMinLeadingVec vStar) (ldnMinLeadingVec vStar) :=
    ldnHessian_at_min_eq_vecMulVec vStar
  rw [← ofUV_eta (M.toEuclideanLin w), matrix_toEuclideanLin_zero, matrix_toEuclideanLin_one, hM]
  conv_rhs => rw [← ofUV_eta w, ldnMinLeadingVec_def, inner_ofUV]
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, ldnMinLeadingVec_def, ofUV_zero_coord,
    ofUV_one_coord, smul_eq_mul, ← ofUV_smul]
  congr 1 <;> ring

/-- `ldnMinLeadingVec v_*` is an eigenvector of `ldnHessian (√(v_*^2 + 1)) v_*` with eigenvalue
`8 v_*^2 + 4`. -/
theorem toEuclideanLin_ldnHessian_ldnMinLeadingVec (vStar : ℝ) :
    (ldnHessian (Real.sqrt (vStar ^ 2 + 1)) vStar).toEuclideanLin (ldnMinLeadingVec vStar) =
      (8 * vStar ^ 2 + 4) • ldnMinLeadingVec vStar := by
  rw [toEuclideanLin_ldnHessian_at_min, real_inner_self_eq_norm_sq, norm_ldnMinLeadingVec,
    one_pow, one_smul]

private lemma hessianSharpness_eq_of_rank_one {H : Matrix (Fin 2) (Fin 2) ℝ} (hH : H.IsHermitian)
    {s : ℝ} (hs : 0 < s) {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1)
    (hlin : ∀ w : EuclideanSpace ℝ (Fin 2), H.toEuclideanLin w = s • ⟪e, w⟫_ℝ • e) :
    hessianSharpness H hH = s := by
  have heig : ∀ i : Fin 2, hH.eigenvalues i = 0 ∨ hH.eigenvalues i = s := by
    intro i
    have hb := Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis hH i
    rw [hlin (hH.eigenvectorBasis i)] at hb
    by_cases hinner : ⟪e, hH.eigenvectorBasis i⟫_ℝ = 0
    · left
      rw [hinner, zero_smul, smul_zero] at hb
      have hb_ne : (hH.eigenvectorBasis i : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
        intro h0
        have hn := hH.eigenvectorBasis.orthonormal.1 i
        rw [h0, norm_zero] at hn
        exact zero_ne_one hn
      exact (smul_eq_zero.mp hb.symm).resolve_right hb_ne
    · right
      have hpair := congr_arg (fun z ↦ ⟪e, z⟫_ℝ) hb
      simp only [inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one] at hpair
      exact mul_right_cancel₀ hinner hpair.symm
  apply hessianSharpness_eq_of_isGreatest hH
  · by_contra! hall
    have hall0 : ∀ i : Fin 2, hH.eigenvalues i = 0 := fun i ↦ (heig i).resolve_right (hall i)
    have hsum : ∑ i : Fin 2, ⟪(hH.eigenvectorBasis i : EuclideanSpace ℝ (Fin 2)), e⟫_ℝ ^ 2 = 1 := by
      rw [hH.eigenvectorBasis.sum_sq_inner_right, he, one_pow]
    have hzero : ∀ i : Fin 2, ⟪(hH.eigenvectorBasis i : EuclideanSpace ℝ (Fin 2)), e⟫_ℝ = 0 := by
      intro i
      have hb := Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis hH i
      rw [hlin (hH.eigenvectorBasis i)] at hb
      have hpair := congr_arg (fun z ↦ ⟪e, z⟫_ℝ) hb
      simp only [hall0 i, RCLike.ofReal_zero, zero_smul, inner_zero_right, inner_smul_right,
        real_inner_self_eq_norm_sq, he, one_pow, mul_one] at hpair
      rw [real_inner_comm]
      exact (mul_eq_zero.mp hpair).resolve_left hs.ne'
    simp [hzero] at hsum
  · intro i
    rcases heig i with h | h <;> rw [h]
    exact hs.le

/-- At every global minimum `(√(v_*^2 + 1), v_*)`, the Hessian sharpness equals `8 v_*^2 + 4`. -/
theorem hessianSharpness_ldnHessian_at_min (vStar : ℝ) :
    hessianSharpness (ldnHessian (Real.sqrt (vStar ^ 2 + 1)) vStar)
      (isHermitian_ldnHessian _ _) = 8 * vStar ^ 2 + 4 :=
  hessianSharpness_eq_of_rank_one (isHermitian_ldnHessian _ _) (by positivity)
    (norm_ldnMinLeadingVec vStar) (toEuclideanLin_ldnHessian_at_min vStar)

/-- At any global minimum `(u_*, v_*)` satisfying `u_*^2 - v_*^2 = 1` (either branch of the
minimum hyperbola), the Hessian sharpness equals `8 v_*^2 + 4`. -/
theorem hessianSharpness_ldnHessian_of_sq_sub_sq_eq_one {uStar vStar : ℝ}
    (hmin : uStar ^ 2 - vStar ^ 2 = 1) :
    hessianSharpness (ldnHessian uStar vStar) (isHermitian_ldnHessian uStar vStar) =
      8 * vStar ^ 2 + 4 := by
  let e : EuclideanSpace ℝ (Fin 2) :=
    ofUV (uStar / Real.sqrt (2 * vStar ^ 2 + 1)) (-vStar / Real.sqrt (2 * vStar ^ 2 + 1))
  have hden_pos : 0 < 2 * vStar ^ 2 + 1 := by positivity
  have hsqrt_ne : Real.sqrt (2 * vStar ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr hden_pos).ne'
  have hu_sq : uStar ^ 2 = vStar ^ 2 + 1 := by linarith
  have he_norm : ‖e‖ = 1 := by
    have hsq : ‖e‖ ^ 2 = 1 := by
      rw [norm_sq_ofUV, div_pow, div_pow, Real.sq_sqrt hden_pos.le, hu_sq]
      field_simp [hden_pos.ne']
      ring
    nlinarith [norm_nonneg e]
  refine hessianSharpness_eq_of_rank_one (isHermitian_ldnHessian uStar vStar) (by positivity)
    he_norm ?_
  intro w
  rw [← ofUV_eta ((ldnHessian uStar vStar).toEuclideanLin w), matrix_toEuclideanLin_zero,
    matrix_toEuclideanLin_one]
  conv_rhs => rw [← ofUV_eta w, inner_ofUV]
  simp only [e, ldnHessian_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← ofUV_smul, hu_sq]
  congr 1
  · field_simp [hsqrt_ne]
    rw [Real.sq_sqrt (by positivity : 0 ≤ vStar ^ 2 * 2 + 1)]
    ring_nf
    rw [hu_sq]
    ring
  · field_simp [hsqrt_ne]
    rw [Real.sq_sqrt (by positivity : 0 ≤ vStar ^ 2 * 2 + 1)]
    ring

/-- Among all global minima `ldnSingleLoss (ofUV u_* v_*) = 0`, the point `(1, 0)` achieves the
minimum possible sharpness `4` (`8 v_*^2 + 4 ≥ 4`, with strict inequality for `v_* ≠ 0`). -/
theorem four_le_hessianSharpness_ldnHessian_of_min {uStar vStar : ℝ}
    (hmin : ldnSingleLoss (ofUV uStar vStar) = 0) :
    hessianSharpness (ldnHessian 1 0) (isHermitian_ldnHessian 1 0) = 4 ∧
      4 ≤ hessianSharpness (ldnHessian uStar vStar) (isHermitian_ldnHessian uStar vStar) := by
  have h10 : (1 : ℝ) ^ 2 - (0 : ℝ) ^ 2 = 1 := by norm_num
  rw [hessianSharpness_ldnHessian_of_sq_sub_sq_eq_one h10,
    hessianSharpness_ldnHessian_of_sq_sub_sq_eq_one
      ((ldnSingleLoss_ofUV_eq_zero_iff uStar vStar).mp hmin)]
  exact ⟨by norm_num, by nlinarith [sq_nonneg vStar]⟩

/-! ### Gradient-Flow ODE Conservation Law, Positivity, Limit, and Global Witness -/

/-- Continuous-time gradient-flow trajectory `γ : ℝ → EuclideanSpace ℝ (Fin 2)` for
`ldnSingleLoss` on `[0, ∞)`, satisfying `γ'(t) = -∇𝓛(γ(t))` for all `t ≥ 0`. -/
def IsLDNGradientFlow (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ t ≥ 0, HasDerivAt γ (-gradient ldnSingleLoss (γ t)) t

/-- Definitional unfolding of `IsLDNGradientFlow`. -/
theorem isLDNGradientFlow_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsLDNGradientFlow γ ↔ ∀ t ≥ 0, HasDerivAt γ (-gradient ldnSingleLoss (γ t)) t := by rfl

private lemma antitoneOn_Ici_of_hasDerivAt_nonpos {f f' : ℝ → ℝ}
    (hf : ∀ t ≥ 0, HasDerivAt f (f' t) t) (hnonpos : ∀ t ≥ 0, f' t ≤ 0) :
    AntitoneOn f (Ici 0) := by
  intro a ha b _ hab
  have hcont : ContinuousOn f (Icc a b) := fun x hx ↦
    (hf x (le_trans ha hx.1)).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ Ico a b, HasDerivWithinAt f (f' x) (Ici x) x := fun x hx ↦
    (hf x (le_trans ha hx.1)).hasDerivWithinAt
  exact image_le_of_deriv_right_le_deriv_boundary (B := fun _ ↦ f a) (B' := fun _ ↦ 0)
    hcont hderiv le_rfl continuousOn_const
    (fun x _ ↦ hasDerivWithinAt_const x (Ici x) (f a))
    (fun x hx ↦ hnonpos x (le_trans ha hx.1)) ⟨hab, le_rfl⟩

private lemma hasDerivAt_coords_of_isLDNGradientFlow {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsLDNGradientFlow γ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ γ s 0) (-2 * ((γ t 0) ^ 2 - (γ t 1) ^ 2 - 1) * γ t 0) t ∧
      HasDerivAt (fun s ↦ γ s 1) (2 * ((γ t 0) ^ 2 - (γ t 1) ^ 2 - 1) * γ t 1) t := by
  have hderiv := hγ t ht
  have hgrad : -gradient ldnSingleLoss (γ t) =
      ofUV (-2 * ((γ t 0) ^ 2 - (γ t 1) ^ 2 - 1) * γ t 0)
        (2 * ((γ t 0) ^ 2 - (γ t 1) ^ 2 - 1) * γ t 1) := by
    conv_lhs => rw [← ofUV_eta (γ t), gradient_ldnSingleLoss_ofUV, ← ofUV_neg]
    ring_nf
  rw [hgrad] at hderiv
  have h0 : HasDerivAt (fun s ↦ γ s 0) _ t :=
    ((hasDerivAt_const t (ofUV 1 0)).inner ℝ hderiv).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by
        change γ s 0 = ⟪ofUV 1 0, γ s⟫_ℝ
        conv_rhs => rw [← ofUV_eta (γ s), inner_ofUV]
        ring)
  have h1 : HasDerivAt (fun s ↦ γ s 1) _ t :=
    ((hasDerivAt_const t (ofUV 0 1)).inner ℝ hderiv).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by
        change γ s 1 = ⟪ofUV 0 1, γ s⟫_ℝ
        conv_rhs => rw [← ofUV_eta (γ s), inner_ofUV]
        ring)
  refine ⟨h0.congr_deriv ?_, h1.congr_deriv ?_⟩ <;>
    · rw [inner_ofUV, inner_zero_left]
      ring

/-- Hyperbolic conservation law: along any gradient-flow trajectory `γ` of `ldnSingleLoss`, the
product `u(t) v(t)` is constant for all `t ≥ 0`. -/
theorem coord_mul_eq_of_isLDNGradientFlow {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsLDNGradientFlow γ) {t : ℝ} (ht : 0 ≤ t) :
    γ t 0 * γ t 1 = γ 0 0 * γ 0 1 := by
  have hzero : ∀ s ≥ 0, HasDerivAt (fun r ↦ γ r 0 * γ r 1) 0 s := by
    intro s hs
    obtain ⟨hu, hv⟩ := hasDerivAt_coords_of_isLDNGradientFlow hγ hs
    refine (hu.mul hv).congr_deriv ?_
    ring
  exact constant_of_has_deriv_right_zero
    (fun s hs ↦ (hzero s hs.1).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hzero s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩

/-- Energy dissipation identity `(d/dt) 𝓛(γ(t)) = -‖∇𝓛(γ(t))‖^2` along gradient flow. -/
theorem hasDerivAt_ldnSingleLoss_of_isLDNGradientFlow {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsLDNGradientFlow γ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ ldnSingleLoss (γ s)) (-‖gradient ldnSingleLoss (γ t)‖ ^ 2) t := by
  have hg : HasGradientAt ldnSingleLoss (gradient ldnSingleLoss (γ t)) (γ t) := by
    rw [← ofUV_eta (γ t), gradient_ldnSingleLoss_ofUV]
    exact hasGradientAt_ldnSingleLoss (γ t 0) (γ t 1)
  have hcomp := ((hasGradientAt_iff_hasFDerivAt.mp hg).comp_hasDerivAt t (hγ t ht))
    |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  refine hcomp.congr_deriv ?_
  rw [InnerProductSpace.toDual_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq]

/-- `ldnSingleLoss (γ t)` is antitone on `[0, ∞)` along any gradient-flow trajectory `γ`. -/
theorem antitoneOn_ldnSingleLoss_of_isLDNGradientFlow {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsLDNGradientFlow γ) :
    AntitoneOn (fun s ↦ ldnSingleLoss (γ s)) (Ici 0) :=
  antitoneOn_Ici_of_hasDerivAt_nonpos
    (fun _ ht ↦ hasDerivAt_ldnSingleLoss_of_isLDNGradientFlow hγ ht)
    (fun _ _ ↦ neg_nonpos.mpr (sq_nonneg _))

private lemma sq_coord_zero_ge_of_isLDNGradientFlow {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsLDNGradientFlow γ) {t : ℝ} (ht : 0 ≤ t) :
    1 - Real.sqrt (2 * ldnSingleLoss (γ 0)) ≤ (γ t 0) ^ 2 := by
  have hle : ldnSingleLoss (γ t) ≤ ldnSingleLoss (γ 0) :=
    antitoneOn_ldnSingleLoss_of_isLDNGradientFlow hγ (le_rfl : (0 : ℝ) ≤ 0) ht ht
  have hL0 : 0 ≤ 2 * ldnSingleLoss (γ 0) := mul_nonneg zero_le_two (ldnSingleLoss_nonneg (γ 0))
  have hsq : ((γ t 0) ^ 2 - (γ t 1) ^ 2 - 1) ^ 2 ≤ (Real.sqrt (2 * ldnSingleLoss (γ 0))) ^ 2 := by
    rw [Real.sq_sqrt hL0]
    rw [ldnSingleLoss_def] at hle
    linarith
  have habs : |(γ t 0) ^ 2 - (γ t 1) ^ 2 - 1| ≤ Real.sqrt (2 * ldnSingleLoss (γ 0)) := by
    have h := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (Real.sqrt_nonneg _)] at h
  linarith [(abs_le.mp habs).1, sq_nonneg (γ t 1)]

/-- Positivity invariance: if `γ(0)_0 > 0` and `𝓛(γ(0)) < 1 / 2`, then `γ(t)_0 > 0` for all
`t ≥ 0`. -/
theorem pos_coord_zero_of_isLDNGradientFlow {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsLDNGradientFlow γ) (hu0 : 0 < γ 0 0) (hloss : ldnSingleLoss (γ 0) < 1 / 2)
    {t : ℝ} (ht : 0 ≤ t) : 0 < γ t 0 := by
  have hsqrt_lt : Real.sqrt (2 * ldnSingleLoss (γ 0)) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]
    linarith
  have hne : ∀ s ≥ 0, γ s 0 ≠ 0 := by
    intro s hs h0
    have hge := sq_coord_zero_ge_of_isLDNGradientFlow hγ hs
    rw [h0, zero_pow two_ne_zero] at hge
    linarith
  by_contra! hnonpos
  have hlt : γ t 0 < 0 := lt_of_le_of_ne hnonpos (hne t ht)
  have hcont : ContinuousOn (fun s ↦ γ s 0) (Icc 0 t) := fun s hs ↦
    (hasDerivAt_coords_of_isLDNGradientFlow hγ hs.1).1.continuousAt.continuousWithinAt
  have hmem : (0 : ℝ) ∈ Icc (γ t 0) (γ 0 0) := ⟨hlt.le, hu0.le⟩
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht hcont hmem
  exact hne s hs.1 hs0

/-- Closed-form positive `u`-coordinate limit `√((1 + √(1 + 4 u₀^2 v₀^2)) / 2)` of `ldnSingleLoss`
gradient flow. -/
noncomputable def ldnFlowLimitU (u₀ v₀ : ℝ) : ℝ :=
  Real.sqrt ((1 + Real.sqrt (1 + 4 * u₀ ^ 2 * v₀ ^ 2)) / 2)

/-- Definitional unfolding of `ldnFlowLimitU`. -/
theorem ldnFlowLimitU_def (u₀ v₀ : ℝ) :
    ldnFlowLimitU u₀ v₀ = Real.sqrt ((1 + Real.sqrt (1 + 4 * u₀ ^ 2 * v₀ ^ 2)) / 2) := by rfl

/-- Closed-form `v`-coordinate limit `u₀ v₀ / u(∞)` of `ldnSingleLoss` gradient flow. -/
noncomputable def ldnFlowLimitV (u₀ v₀ : ℝ) : ℝ :=
  u₀ * v₀ / ldnFlowLimitU u₀ v₀

/-- Definitional unfolding of `ldnFlowLimitV`. -/
theorem ldnFlowLimitV_def (u₀ v₀ : ℝ) :
    ldnFlowLimitV u₀ v₀ = u₀ * v₀ / ldnFlowLimitU u₀ v₀ := by rfl

/-- Closed-form gradient-flow limit point `(u(∞), v(∞))` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def ldnFlowLimit (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ofUV (ldnFlowLimitU (p 0) (p 1)) (ldnFlowLimitV (p 0) (p 1))

/-- Definitional unfolding of `ldnFlowLimit`. -/
theorem ldnFlowLimit_def (p : EuclideanSpace ℝ (Fin 2)) :
    ldnFlowLimit p = ofUV (ldnFlowLimitU (p 0) (p 1)) (ldnFlowLimitV (p 0) (p 1)) := by rfl

/-- `ldnFlowLimitU u₀ v₀` is strictly positive for all `(u₀, v₀)`. -/
theorem ldnFlowLimitU_pos (u₀ v₀ : ℝ) : 0 < ldnFlowLimitU u₀ v₀ := by
  rw [ldnFlowLimitU_def]
  exact Real.sqrt_pos.mpr (by positivity)

private lemma ldnFlowLimitU_sq (u₀ v₀ : ℝ) :
    (ldnFlowLimitU u₀ v₀) ^ 2 = (1 + Real.sqrt (1 + 4 * u₀ ^ 2 * v₀ ^ 2)) / 2 := by
  rw [ldnFlowLimitU_def, Real.sq_sqrt (by positivity)]

/-- The gradient-flow limit coordinates preserve the hyperbolic invariant `u_* v_* = u₀ v₀`. -/
theorem ldnFlowLimitU_mul_ldnFlowLimitV (u₀ v₀ : ℝ) :
    ldnFlowLimitU u₀ v₀ * ldnFlowLimitV u₀ v₀ = u₀ * v₀ := by
  rw [ldnFlowLimitV_def, mul_div_cancel₀ _ (ldnFlowLimitU_pos u₀ v₀).ne']

/-- The gradient-flow limit coordinates lie on the global-minimum hyperbola `u_*^2 - v_*^2 = 1`. -/
theorem ldnFlowLimit_sq_sub_sq (u₀ v₀ : ℝ) :
    (ldnFlowLimitU u₀ v₀) ^ 2 - (ldnFlowLimitV u₀ v₀) ^ 2 = 1 := by
  have hu_pos := ldnFlowLimitU_pos u₀ v₀
  have hS : (Real.sqrt (1 + 4 * u₀ ^ 2 * v₀ ^ 2)) ^ 2 = 1 + 4 * u₀ ^ 2 * v₀ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hprod : (ldnFlowLimitU u₀ v₀) ^ 2 * ((ldnFlowLimitU u₀ v₀) ^ 2 - 1) = u₀ ^ 2 * v₀ ^ 2 := by
    rw [ldnFlowLimitU_sq]
    nlinarith
  rw [ldnFlowLimitV_def, div_pow]
  field_simp [pow_ne_zero 2 hu_pos.ne']
  linarith

/-- `(ldnFlowLimitU u₀ v₀, ldnFlowLimitV u₀ v₀)` is a global minimum of `ldnSingleLoss`. -/
theorem ldnSingleLoss_ofUV_ldnFlowLimit (u₀ v₀ : ℝ) :
    ldnSingleLoss (ofUV (ldnFlowLimitU u₀ v₀) (ldnFlowLimitV u₀ v₀)) = 0 :=
  (ldnSingleLoss_ofUV_eq_zero_iff _ _).mpr (ldnFlowLimit_sq_sub_sq u₀ v₀)

@[simp] theorem ldnSingleLoss_ldnFlowLimit (p : EuclideanSpace ℝ (Fin 2)) :
    ldnSingleLoss (ldnFlowLimit p) = 0 := by
  rw [ldnFlowLimit_def, ldnSingleLoss_ofUV_ldnFlowLimit]

/-- `(ldnFlowLimitU u₀ v₀, ldnFlowLimitV u₀ v₀)` is the unique global minimum `(u_*, v_*)` with
`u_* > 0` and `u_* v_* = u₀ v₀`. -/
theorem eq_ldnFlowLimit_of_pos_mul_loss_eq_zero {u₀ v₀ uStar vStar : ℝ} (hu : 0 < uStar)
    (hmul : uStar * vStar = u₀ * v₀) (hloss : ldnSingleLoss (ofUV uStar vStar) = 0) :
    uStar = ldnFlowLimitU u₀ v₀ ∧ vStar = ldnFlowLimitV u₀ v₀ := by
  have hhyp : uStar ^ 2 - vStar ^ 2 = 1 := (ldnSingleLoss_ofUV_eq_zero_iff uStar vStar).mp hloss
  have hmul_sq : uStar ^ 2 * vStar ^ 2 = u₀ ^ 2 * v₀ ^ 2 := by
    calc uStar ^ 2 * vStar ^ 2 = (uStar * vStar) ^ 2 := by ring
      _ = (u₀ * v₀) ^ 2 := by rw [hmul]
      _ = u₀ ^ 2 * v₀ ^ 2 := by ring
  have hquad : (2 * uStar ^ 2 - 1) ^ 2 = 1 + 4 * u₀ ^ 2 * v₀ ^ 2 := by nlinarith
  have hpos : 0 ≤ 2 * uStar ^ 2 - 1 := by nlinarith [sq_nonneg vStar]
  have hsqrt : 2 * uStar ^ 2 - 1 = Real.sqrt (1 + 4 * u₀ ^ 2 * v₀ ^ 2) := by
    rw [← hquad, Real.sqrt_sq hpos]
  have hu_sq : uStar ^ 2 = (1 + Real.sqrt (1 + 4 * u₀ ^ 2 * v₀ ^ 2)) / 2 := by linarith
  have hu_eq : uStar = ldnFlowLimitU u₀ v₀ := by
    rw [ldnFlowLimitU_def, ← hu_sq, Real.sqrt_sq hu.le]
  refine ⟨hu_eq, ?_⟩
  rw [ldnFlowLimitV_def, ← hu_eq, ← hmul, mul_div_cancel_left₀ vStar hu.ne']

/-- Asymptotic convergence of gradient flow: every trajectory `γ` satisfying `IsLDNGradientFlow γ`
with `γ(0)_0 > 0` and `𝓛(γ(0)) < 1 / 2` converges as `t → ∞` to `ldnFlowLimit (γ 0)`. -/
theorem tendsto_of_isLDNGradientFlow {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsLDNGradientFlow γ) (hu0 : 0 < γ 0 0) (hloss : ldnSingleLoss (γ 0) < 1 / 2) :
    Tendsto γ atTop (𝓝 (ldnFlowLimit (γ 0))) := by
  let u₀ : ℝ := γ 0 0
  let v₀ : ℝ := γ 0 1
  let c : ℝ := u₀ * v₀
  let S : ℝ := Real.sqrt (1 + 4 * u₀ ^ 2 * v₀ ^ 2)
  let x : ℝ → ℝ := fun t ↦ (γ t 0) ^ 2
  let xStar : ℝ := (ldnFlowLimitU u₀ v₀) ^ 2
  let xMinus : ℝ := (1 - S) / 2
  let δ : ℝ := 1 - Real.sqrt (2 * ldnSingleLoss (γ 0))
  have hδ : 0 < δ := by
    have : Real.sqrt (2 * ldnSingleLoss (γ 0)) < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
    linarith
  have hS_sq : S ^ 2 = 1 + 4 * c ^ 2 := by
    dsimp [S, c]; rw [Real.sq_sqrt (by positivity)]; ring
  have hS_ge : 1 ≤ S := by
    dsimp [S]; rw [Real.le_sqrt zero_le_one (by positivity)]; nlinarith [sq_nonneg (u₀ * v₀)]
  have hxMinus_nonpos : xMinus ≤ 0 := by dsimp [xMinus]; linarith
  have hxStar_eq : xStar = (1 + S) / 2 := ldnFlowLimitU_sq u₀ v₀
  have hlyap : ∀ t ≥ 0,
      HasDerivAt (fun s ↦ Real.exp (8 * δ * s) * (x s - xStar) ^ 2)
        (-8 * Real.exp (8 * δ * t) * (x t - xMinus - δ) * (x t - xStar) ^ 2) t := by
    intro t ht
    obtain ⟨hu_deriv, _⟩ := hasDerivAt_coords_of_isLDNGradientFlow hγ ht
    have hcons : γ t 0 * γ t 1 = c := coord_mul_eq_of_isLDNGradientFlow hγ ht
    have hpoly : (γ t 0) ^ 2 * ((γ t 0) ^ 2 - (γ t 1) ^ 2 - 1) =
        (x t - xStar) * (x t - xMinus) := by
      have hmul_sq : (γ t 0) ^ 2 * (γ t 1) ^ 2 = c ^ 2 := by
        calc (γ t 0) ^ 2 * (γ t 1) ^ 2 = (γ t 0 * γ t 1) ^ 2 := by ring
          _ = c ^ 2 := by rw [hcons]
      dsimp [x, xMinus]
      rw [hxStar_eq]
      nlinarith [hS_sq, hmul_sq]
    have hx_deriv : HasDerivAt x (-4 * (x t - xStar) * (x t - xMinus)) t := by
      refine (hu_deriv.pow 2).congr_deriv ?_
      norm_num
      nlinarith [hpoly]
    have hsq_deriv : HasDerivAt (fun s ↦ (x s - xStar) ^ 2)
        (-8 * (x t - xMinus) * (x t - xStar) ^ 2) t := by
      refine ((hx_deriv.sub_const xStar).pow 2).congr_deriv ?_
      norm_num
      ring
    have hexp_deriv : HasDerivAt (fun s ↦ Real.exp (8 * δ * s))
        (8 * δ * Real.exp (8 * δ * t)) t := by
      refine (((hasDerivAt_id' t).const_mul (8 * δ)).exp).congr_deriv ?_
      ring
    exact (hexp_deriv.mul hsq_deriv).congr_deriv (by ring)
  have hant : AntitoneOn (fun s ↦ Real.exp (8 * δ * s) * (x s - xStar) ^ 2) (Ici 0) := by
    refine antitoneOn_Ici_of_hasDerivAt_nonpos hlyap (fun t ht ↦ ?_)
    have hx_ge : δ ≤ x t := sq_coord_zero_ge_of_isLDNGradientFlow hγ ht
    have hgap : 0 ≤ x t - xMinus - δ := by linarith
    have hprod : 0 ≤ Real.exp (8 * δ * t) * (x t - xMinus - δ) * (x t - xStar) ^ 2 := by
      positivity
    linarith
  have hexp_decay : Tendsto (fun t ↦ (x 0 - xStar) ^ 2 * Real.exp (-8 * δ * t)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ -8 * δ * t) atTop atBot := by
      have hpos_lin : Tendsto (fun t : ℝ ↦ (8 * δ) * t) atTop atTop :=
        Filter.Tendsto.const_mul_atTop (by positivity) tendsto_id
      refine (tendsto_neg_atTop_atBot.comp hpos_lin).congr (fun t ↦ ?_)
      simp only [Function.comp_apply]
      ring
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin)
  have hsq_tendsto : Tendsto (fun t ↦ (x t - xStar) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_decay
      (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    have hle := hant (le_rfl : (0 : ℝ) ≤ 0) ht ht
    simp only [mul_zero, Real.exp_zero, one_mul] at hle
    calc (x t - xStar) ^ 2
        = Real.exp (-8 * δ * t) * (Real.exp (8 * δ * t) * (x t - xStar) ^ 2) := by
            rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
      _ ≤ Real.exp (-8 * δ * t) * (x 0 - xStar) ^ 2 :=
            mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
      _ = (x 0 - xStar) ^ 2 * Real.exp (-8 * δ * t) := mul_comm _ _
  have hx_tendsto : Tendsto x atTop (𝓝 xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using hsqrt
  have hu_tendsto : Tendsto (fun t ↦ γ t 0) atTop (𝓝 (ldnFlowLimitU u₀ v₀)) := by
    have hsqrt := (Real.continuous_sqrt.tendsto xStar).comp hx_tendsto
    rw [Real.sqrt_sq (ldnFlowLimitU_pos u₀ v₀).le] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    exact Real.sqrt_sq (pos_coord_zero_of_isLDNGradientFlow hγ hu0 hloss ht).le
  have hv_tendsto : Tendsto (fun t ↦ γ t 1) atTop (𝓝 (ldnFlowLimitV u₀ v₀)) := by
    have hdiv : Tendsto (fun t ↦ c / γ t 0) atTop (𝓝 (ldnFlowLimitV u₀ v₀)) := by
      rw [ldnFlowLimitV_def]
      exact tendsto_const_nhds.div hu_tendsto (ldnFlowLimitU_pos u₀ v₀).ne'
    refine hdiv.congr' ?_
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    have hpos := pos_coord_zero_of_isLDNGradientFlow hγ hu0 hloss ht
    have hcons := coord_mul_eq_of_isLDNGradientFlow hγ ht
    dsimp [c, u₀, v₀]
    rw [← hcons, mul_div_cancel_left₀ _ hpos.ne']
  have hvec := (hu_tendsto.smul_const (ofUV 1 0)).add (hv_tendsto.smul_const (ofUV 0 1))
  rw [ldnFlowLimit_def, ofUV_decomp]
  refine hvec.congr (fun t ↦ ?_)
  conv_rhs => rw [← ofUV_eta (γ t)]
  exact (ofUV_decomp (γ t 0) (γ t 1)).symm

/-- Explicit global non-stationary trajectory `γ(t) = (1 / √(1 + (1/2) e^{-4 t}), 0)` solving the
`ldnSingleLoss` gradient-flow ODE on `[0, ∞)`. -/
noncomputable def ldnSampleFlow (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ofUV ((Real.sqrt (1 + (1 / 2 : ℝ) * Real.exp (-4 * t)))⁻¹) 0

/-- Definitional unfolding of `ldnSampleFlow`. -/
theorem ldnSampleFlow_def (t : ℝ) :
    ldnSampleFlow t = ofUV ((Real.sqrt (1 + (1 / 2 : ℝ) * Real.exp (-4 * t)))⁻¹) 0 := by rfl

/-- Non-vacuity witness: `ldnSampleFlow` is a genuine non-stationary `IsLDNGradientFlow` trajectory
satisfying `0 < γ(0)_0`, `0 < 𝓛(γ(0)) = 1 / 18 < 1 / 2`, and `γ(t) → (1, 0)`. -/
theorem isLDNGradientFlow_ldnSampleFlow :
    IsLDNGradientFlow ldnSampleFlow ∧ 0 < ldnSampleFlow 0 0 ∧
      ldnSingleLoss (ldnSampleFlow 0) = 1 / 18 ∧ ldnSingleLoss (ldnSampleFlow 0) < 1 / 2 ∧
      Tendsto ldnSampleFlow atTop (𝓝 (ofUV 1 0)) := by
  have hflow : IsLDNGradientFlow ldnSampleFlow := by
    intro t _
    let g : ℝ := 1 + (1 / 2 : ℝ) * Real.exp (-4 * t)
    have hg_pos : 0 < g := by dsimp [g]; positivity
    have hsqrt_ne : Real.sqrt g ≠ 0 := (Real.sqrt_pos.mpr hg_pos).ne'
    have hg_deriv : HasDerivAt (fun s ↦ 1 + (1 / 2 : ℝ) * Real.exp (-4 * s))
        (-2 * Real.exp (-4 * t)) t := by
      have hexp := (((hasDerivAt_id' t).const_mul (-4 : ℝ)).exp).const_mul (1 / 2 : ℝ)
      refine ((hasDerivAt_const t (1 : ℝ)).add hexp).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
      ring
    have hu_deriv := (hg_deriv.sqrt hg_pos.ne').inv hsqrt_ne
    have hvec : HasDerivAt ldnSampleFlow _ t :=
      (hu_deriv.smul_const (ofUV 1 0)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by
          change ldnSampleFlow s = (Real.sqrt (1 + (1 / 2 : ℝ) * Real.exp (-4 * s)))⁻¹ • ofUV 1 0
          rw [ldnSampleFlow_def,
            ofUV_decomp ((Real.sqrt (1 + (1 / 2 : ℝ) * Real.exp (-4 * s)))⁻¹) 0,
            zero_smul, add_zero])
    refine hvec.congr_deriv ?_
    rw [← ofUV_smul, mul_one, mul_zero, ldnSampleFlow_def, gradient_ldnSingleLoss_ofUV, ← ofUV_neg]
    simp only [zero_pow two_ne_zero, mul_zero, neg_zero]
    congr 1
    change -(-2 * Real.exp (-4 * t) / (2 * Real.sqrt g)) / (Real.sqrt g) ^ 2 =
      -(2 * (((Real.sqrt g)⁻¹) ^ 2 - 0 - 1) * (Real.sqrt g)⁻¹)
    have hgsq : (Real.sqrt g) ^ 2 = g := Real.sq_sqrt hg_pos.le
    have hexp_eq : Real.exp (-4 * t) = 2 * (g - 1) := by dsimp [g]; ring
    rw [hexp_eq, inv_pow, hgsq]
    field_simp [hsqrt_ne, hg_pos.ne']
    ring
  have hu0 : 0 < ldnSampleFlow 0 0 := by
    rw [ldnSampleFlow_def, ofUV_zero_coord]
    positivity
  have hloss_eq : ldnSingleLoss (ldnSampleFlow 0) = 1 / 18 := by
    rw [ldnSampleFlow_def, ldnSingleLoss_ofUV]
    simp only [mul_zero, Real.exp_zero, mul_one, inv_pow]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hloss_lt : ldnSingleLoss (ldnSampleFlow 0) < 1 / 2 := by linarith
  have hlim_eq : ldnFlowLimit (ldnSampleFlow 0) = ofUV 1 0 := by
    rw [ldnFlowLimit_def, ldnSampleFlow_def, ofUV_zero_coord, ofUV_one_coord, ldnFlowLimitU_def,
      ldnFlowLimitV_def]
    simp only [zero_pow two_ne_zero, mul_zero, zero_div]
    norm_num
  exact ⟨hflow, hu0, hloss_eq, hloss_lt,
    hlim_eq ▸ tendsto_of_isLDNGradientFlow hflow hu0 hloss_lt⟩

/-! ### Generalized Crossing Time and Catapult Summary Quantities `C_u`, `C_v` -/

/-- Lagged iterate `θ_{t-1}` under the standard zero-initial-velocity convention `θ_{-1} = θ_0`. -/
def trajPrev {E : Type*} (θ : ℕ → E) : ℕ → E
  | 0 => θ 0
  | t + 1 => θ t

/-- Definitional unfolding of `trajPrev`. -/
theorem trajPrev_def {E : Type*} (θ : ℕ → E) (t : ℕ) :
    trajPrev θ t = match t with
      | 0 => θ 0
      | k + 1 => θ k := by cases t <;> rfl

@[simp] theorem trajPrev_zero {E : Type*} (θ : ℕ → E) : trajPrev θ 0 = θ 0 := by rfl

@[simp] theorem trajPrev_succ {E : Type*} (θ : ℕ → E) (t : ℕ) :
    trajPrev θ (t + 1) = θ t := by rfl

/-- Generalized threshold crossing time `τ_u := inf {t ≥ 0 : S(θ^*(θ_t)) < (2 - ε) / η} ∈ ℕ∞` for
an iterate trajectory `θ` equipped with nearest-minimum map `θStar` and sharpness map `S`. -/
noncomputable def generalTauU {d : ℕ} (θ : ℕ → EuclideanSpace ℝ (Fin d))
    (θStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (S : EuclideanSpace ℝ (Fin d) → ℝ) (η ε : ℝ) : ℕ∞ :=
  sInf { t : ℕ∞ | ∃ n : ℕ, t = n ∧ S (θStar (θ n)) < (2 - ε) / η }

/-- Definitional unfolding of `generalTauU`. -/
theorem generalTauU_def {d : ℕ} (θ : ℕ → EuclideanSpace ℝ (Fin d))
    (θStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (S : EuclideanSpace ℝ (Fin d) → ℝ) (η ε : ℝ) :
    generalTauU θ θStar S η ε =
      sInf { t : ℕ∞ | ∃ n : ℕ, t = n ∧ S (θStar (θ n)) < (2 - ε) / η } := by rfl

/-- Generalized pre-crossing momentum coefficient
`C_u := (√S(θ^*_{τ_u}) - β √S(θ^*_{τ_u - 1})) / (1 - β)` under zero initial velocity. -/
noncomputable def generalCoeffCu {d : ℕ} (θ : ℕ → EuclideanSpace ℝ (Fin d))
    (θStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (S : EuclideanSpace ℝ (Fin d) → ℝ) (η β ε : ℝ) : ℝ :=
  let n := (generalTauU θ θStar S η ε).toNat
  (Real.sqrt (S (θStar (θ n))) - β * Real.sqrt (S (θStar (trajPrev θ n)))) / (1 - β)

/-- Definitional unfolding of `generalCoeffCu`. -/
theorem generalCoeffCu_def {d : ℕ} (θ : ℕ → EuclideanSpace ℝ (Fin d))
    (θStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (S : EuclideanSpace ℝ (Fin d) → ℝ) (η β ε : ℝ) :
    generalCoeffCu θ θStar S η β ε =
      (Real.sqrt (S (θStar (θ (generalTauU θ θStar S η ε).toNat))) -
        β * Real.sqrt (S (θStar (trajPrev θ (generalTauU θ θStar S η ε).toNat)))) / (1 - β) := by
  rfl

/-- Generalized extended-nonnegative oscillation accumulator
`C_v := ((1 + β) / (1 - β)) ∑_{t = τ_u}^∞ ⟨w_max(θ^*_t), θ_t - θ^*_t⟩^2 ∈ ℝ≥0∞`. -/
noncomputable def generalCoeffCvENN {d : ℕ} (θ : ℕ → EuclideanSpace ℝ (Fin d))
    (θStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (S : EuclideanSpace ℝ (Fin d) → ℝ)
    (wMax : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (η β ε : ℝ) : ℝ≥0∞ :=
  let n := (generalTauU θ θStar S η ε).toNat
  ENNReal.ofReal ((1 + β) / (1 - β)) *
    ∑' k : ℕ, ENNReal.ofReal (⟪wMax (θStar (θ (n + k))), θ (n + k) - θStar (θ (n + k))⟫_ℝ ^ 2)

/-- Definitional unfolding of `generalCoeffCvENN`. -/
theorem generalCoeffCvENN_def {d : ℕ} (θ : ℕ → EuclideanSpace ℝ (Fin d))
    (θStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (S : EuclideanSpace ℝ (Fin d) → ℝ)
    (wMax : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (η β ε : ℝ) :
    generalCoeffCvENN θ θStar S wMax η β ε =
      ENNReal.ofReal ((1 + β) / (1 - β)) *
        ∑' k : ℕ, ENNReal.ofReal
          (⟪wMax (θStar (θ ((generalTauU θ θStar S η ε).toNat + k))),
            θ ((generalTauU θ θStar S η ε).toNat + k) -
              θStar (θ ((generalTauU θ θStar S η ε).toNat + k))⟫_ℝ ^ 2) := by rfl

/-- Specializing `generalTauU` to the ReLU scalar network trajectory `toyIter` with axis projection
`p ↦ (p_0, 0)` and sharpness `p ↦ reluMinSharpness p_0` recovers `tauU` whenever `τ₀ = ∞`. -/
theorem generalTauU_toyIter_eq_tauU {η β ε v₀ : ℝ}
    (htop : tauZero η β (unstableInitU η ε) v₀ = ⊤) :
    generalTauU (toyIter η β (unstableInitU η ε) v₀) (fun p ↦ ofUV (p 0) 0)
        (fun p ↦ reluMinSharpness (p 0)) η ε =
      tauU η β ε v₀ := by
  have hnn : ∀ n : ℕ, 0 ≤ uSeq η β (unstableInitU η ε) v₀ n :=
    (tauZero_eq_top_iff η β (unstableInitU η ε) v₀).mp htop
  rw [generalTauU_def, tauU_def]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, ofUV_zero_coord, ← uSeq_def]
  refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
  rw [reluMinSharpness_of_nonneg (hnn n)]

/-- Specializing `generalCoeffCu` to the ReLU scalar network trajectory recovers `coeffCu`
identically whenever `τ₀ = ∞`. -/
theorem generalCoeffCu_toyIter_eq_coeffCu {η β ε v₀ : ℝ}
    (htop : tauZero η β (unstableInitU η ε) v₀ = ⊤) :
    generalCoeffCu (toyIter η β (unstableInitU η ε) v₀) (fun p ↦ ofUV (p 0) 0)
        (fun p ↦ reluMinSharpness (p 0)) η β ε =
      coeffCu η β ε v₀ := by
  have hnn : ∀ n : ℕ, 0 ≤ uSeq η β (unstableInitU η ε) v₀ n :=
    (tauZero_eq_top_iff η β (unstableInitU η ε) v₀).mp htop
  rw [generalCoeffCu_def, generalTauU_toyIter_eq_tauU htop, ← tauUNat_def, coeffCu_def]
  simp only [ofUV_zero_coord, ← uSeq_def]
  have hcur : Real.sqrt (reluMinSharpness (uSeq η β (unstableInitU η ε) v₀ (tauUNat η β ε v₀))) =
      uSeq η β (unstableInitU η ε) v₀ (tauUNat η β ε v₀) := by
    rw [reluMinSharpness_of_nonneg (hnn _), Real.sqrt_sq (hnn _)]
  have hprev : Real.sqrt (reluMinSharpness
      ((trajPrev (toyIter η β (unstableInitU η ε) v₀) (tauUNat η β ε v₀)) 0)) =
      uPrev η β (unstableInitU η ε) v₀ (tauUNat η β ε v₀) := by
    cases k : tauUNat η β ε v₀ with
    | zero =>
      simp only [trajPrev_zero, toyIter_zero, ofUV_zero_coord, uPrev_zero]
      rw [reluMinSharpness_of_nonneg (unstableInitU_nonneg η ε),
        Real.sqrt_sq (unstableInitU_nonneg η ε)]
    | succ m =>
      simp only [trajPrev_succ, ← uSeq_def, uPrev_succ]
      rw [reluMinSharpness_of_nonneg (hnn m), Real.sqrt_sq (hnn m)]
  rw [hcur, hprev]

/-- Specializing `generalCoeffCvENN` to the ReLU scalar network trajectory with leading eigenvector
`(0, 1)` recovers `coeffCvENN` identically whenever `τ₀ = ∞`. -/
theorem generalCoeffCvENN_toyIter_eq_coeffCvENN {η β ε v₀ : ℝ}
    (htop : tauZero η β (unstableInitU η ε) v₀ = ⊤) :
    generalCoeffCvENN (toyIter η β (unstableInitU η ε) v₀) (fun p ↦ ofUV (p 0) 0)
        (fun p ↦ reluMinSharpness (p 0)) (fun _ ↦ ofUV 0 1) η β ε =
      coeffCvENN η β ε v₀ := by
  rw [generalCoeffCvENN_def, generalTauU_toyIter_eq_tauU htop, ← tauUNat_def, coeffCvENN_def]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [toyIter_eq_ofUV]
  simp [← ofUV_sub, inner_ofUV]

end Papers.arxiv_2311_15051
