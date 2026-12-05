module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.FinTwo
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Geometry.Lie.Adjoint.OperatorExponential

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladyslav Bivziuk, Sergey Dashkovskiy,
   Vitalii Slynko, "Comparison theorem for infinite-dimensional linear impulsive systems",
   arXiv:2308.05615, https://arxiv.org/abs/2308.05615. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Section 5 Parabolic Matrix Inequalities, Erratum #2, and Numerical Verification

Formalizes Section 5 of `arXiv:2308.05615`: `matL2Norm`, `matNestedCommutator`, `matOmega`,
`parabolicMatrixFlow`, `repairedMIneq`, `printedMIneq`, Erratum #2 counterexamples, and the 2x2
numerical example (`exEll_def`, `exMu_def`, `exTheta_def`, `exChiMax_def`, `exA_def`, `exB_def`,
`exP₀_def`). All declarations live in `namespace Papers.arxiv_2308_05615`.
-/

public section
noncomputable section
namespace Papers.arxiv_2308_05615
open Filter Topology
open Matrix (toEuclideanCLM)
open scoped InnerProductSpace Matrix

/-! ### Euclidean ($L^2$) Matrix Operator Norm -/
section L2Norm
private lemma toEuclideanCLM_map_exp {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp M) =
      NormedSpace.exp (toEuclideanCLM (𝕜 := ℝ) M) := by
  let c := toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
  have hs := (NormedSpace.expSeries_summable' (𝕂 := ℝ) (c M)).hasSum.map c.symm
    Matrix.continuous_toEuclideanCLM_symm
  simp only [Function.comp_def, map_smul, map_pow, StarAlgEquiv.symm_apply_apply] at hs
  rw [congrFun (NormedSpace.exp_eq_tsum ℝ) M, congrFun (NormedSpace.exp_eq_tsum ℝ) (c M),
    hs.tsum_eq, StarAlgEquiv.apply_symm_apply]
/-- The Euclidean ($L^2$) operator norm of a real $n \times n$ matrix. -/
def matL2Norm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ := ‖toEuclideanCLM (𝕜 := ℝ) M‖
lemma matL2Norm_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    matL2Norm M = ‖toEuclideanCLM (𝕜 := ℝ) M‖ := by rfl
open scoped Matrix.Norms.L2Operator in
lemma matL2Norm_eq_l2_opNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : matL2Norm M = ‖M‖ :=
  (Matrix.l2_opNorm_toEuclideanCLM M).symm
lemma matL2Norm_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ matL2Norm M := norm_nonneg _
open scoped Matrix.Norms.L2Operator in
lemma matL2Norm_one_le {n : ℕ} : matL2Norm (1 : Matrix (Fin n) (Fin n) ℝ) ≤ 1 :=
  (matL2Norm_eq_l2_opNorm _).trans_le Matrix.l2_opNorm_one_le
private lemma matL2Norm_smul {n : ℕ} (r : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    matL2Norm (r • M) = |r| * matL2Norm M := by simp [matL2Norm_def, norm_smul]
private lemma matL2Norm_add_le {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    matL2Norm (M + N) ≤ matL2Norm M + matL2Norm N := by simpa [matL2Norm_def] using norm_add_le _ _
lemma matL2Norm_sub_le {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    matL2Norm (M - N) ≤ matL2Norm M + matL2Norm N := by simpa [matL2Norm_def] using norm_sub_le _ _
lemma matL2Norm_mul_le {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    matL2Norm (M * N) ≤ matL2Norm M * matL2Norm N := by
  rw [matL2Norm_def, map_mul, ContinuousLinearMap.mul_def]
  exact ContinuousLinearMap.opNorm_comp_le _ _
open scoped Matrix.Norms.L2Operator in
private lemma matL2Norm_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    matL2Norm Mᵀ = matL2Norm M := by
  simpa [matL2Norm_eq_l2_opNorm, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.l2_opNorm_conjTranspose M
lemma norm_toEuclideanLin_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ‖M.toEuclideanLin v‖ ≤ matL2Norm M * ‖v‖ := by
  simpa [matL2Norm_def] using (toEuclideanCLM (𝕜 := ℝ) M).le_opNorm v
lemma abs_inner_toEuclideanLin_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v w : EuclideanSpace ℝ (Fin n)) : |⟪v, M.toEuclideanLin w⟫_ℝ| ≤ matL2Norm M * ‖v‖ * ‖w‖ :=
  (abs_real_inner_le_norm v _).trans
    ((mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le M w) (norm_nonneg v)).trans_eq (by ring))
private lemma inner_toEuclideanLin_transpose_left {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v w : EuclideanSpace ℝ (Fin n)) : ⟪M.toEuclideanLin v, w⟫_ℝ = ⟪v, Mᵀ.toEuclideanLin w⟫_ℝ := by
  rw [← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply,
    ← ContinuousLinearMap.adjoint_inner_right, Matrix.adjoint_toEuclideanCLM,
    Matrix.conjTranspose_eq_transpose_of_trivial]
private lemma dotProduct_le_matL2Norm_mul_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : x ⬝ᵥ M *ᵥ x ≤ matL2Norm M * (x ⬝ᵥ x) := by
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  rw [show x ⬝ᵥ x = ‖v‖ ^ 2 by rw [← real_inner_self_eq_norm_sq]; rfl,
    show x ⬝ᵥ M *ᵥ x = ⟪v, M.toEuclideanLin v⟫_ℝ by
      rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]]
  exact (le_abs_self _).trans ((abs_inner_toEuclideanLin_le M v v).trans_eq (by ring))
end L2Norm

/-! ### 1. Matrix Nested Commutators, `ω`, and Hadamard Bound -/
section NestedCommutator
/-- Inductive matrix nested commutators `{B, A^m}` with `{B, A^0} = B`. -/
def matNestedCommutator {n : ℕ} (B A : Matrix (Fin n) (Fin n) ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => B | m + 1 => matNestedCommutator B A m * A - A * matNestedCommutator B A m
@[simp] lemma matNestedCommutator_zero {n : ℕ} (B A : Matrix (Fin n) (Fin n) ℝ) :
    matNestedCommutator B A 0 = B := by rfl
@[simp] lemma matNestedCommutator_succ {n : ℕ} (B A : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) :
    matNestedCommutator B A (m + 1) =
      matNestedCommutator B A m * A - A * matNestedCommutator B A m := by rfl
lemma matL2Norm_matNestedCommutator_le {n : ℕ} (B A : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) :
    matL2Norm (matNestedCommutator B A m) ≤ (2 * matL2Norm A) ^ m * matL2Norm B := by
  induction m with | zero => simp | succ m ih =>
    have := (matL2Norm_sub_le (matNestedCommutator B A m * A) (A * matNestedCommutator B A m)).trans
      (add_le_add (matL2Norm_mul_le _ _) (matL2Norm_mul_le _ _))
    have := mul_le_mul_of_nonneg_left ih (mul_nonneg zero_le_two (matL2Norm_nonneg A))
    rw [matNestedCommutator_succ]; linarith [show (2 * matL2Norm A) ^ (m + 1) * matL2Norm B =
      2 * matL2Norm A * ((2 * matL2Norm A) ^ m * matL2Norm B) by ring]
/-- The comparison perturbation bound `ω`. -/
def matOmega {n : ℕ} (B A : Matrix (Fin n) (Fin n) ℝ) (χmax : ℝ) : ℝ :=
  ∑' m : ℕ, ((2 * χmax) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
    matL2Norm (matNestedCommutator B A (m + 1))
lemma matOmega_def {n : ℕ} (B A : Matrix (Fin n) (Fin n) ℝ) (χmax : ℝ) :
    matOmega B A χmax = ∑' m : ℕ, ((2 * χmax) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
      matL2Norm (matNestedCommutator B A (m + 1)) := by rfl
lemma summable_matOmega {n : ℕ} (B A : Matrix (Fin n) (Fin n) ℝ) (χmax : ℝ) :
    Summable fun m : ℕ ↦ ((2 * χmax) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
      matL2Norm (matNestedCommutator B A (m + 1)) := by
  refine (((Real.summable_pow_div_factorial (|2 * χmax| * (2 * matL2Norm A))).comp_injective
    Nat.succ_injective).mul_left (matL2Norm B)).of_norm_bounded fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, abs_of_nonneg (matL2Norm_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (matL2Norm_matNestedCommutator_le B A (m + 1))
    (by positivity)).trans_eq (by
      simp only [Function.comp_def, Nat.succ_eq_add_one, div_eq_inv_mul, mul_pow]; ring)
lemma matOmega_nonneg {n : ℕ} (B A : Matrix (Fin n) (Fin n) ℝ) {χmax : ℝ} (hχ : 0 ≤ χmax) :
    0 ≤ matOmega B A χmax := tsum_nonneg fun _ ↦
  mul_nonneg (div_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)) (matL2Norm_nonneg _)
/-- Hadamard commutator series identity for matrix exponentials. -/
theorem hadamard_sub_eq_exp_mul_tsum {n : ℕ} (B A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (B * NormedSpace.exp (s • A) - NormedSpace.exp (s • A) * B) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (s • A)) *
        ∑' m : ℕ, (s ^ (m + 1) / ((m + 1).factorial : ℝ)) •
          Matrix.toEuclideanCLM (𝕜 := ℝ) (matNestedCommutator B A (m + 1)) := by
  set E := EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)
  set c := toEuclideanCLM (n := Fin n) (𝕜 := ℝ); set a := c A; set b := c B
  set ad : E →L[ℝ] E := TauCeti.Lie.continuousCommutator ℝ (-a)
  have had (m : ℕ) : (ad ^ m) b = c (matNestedCommutator B A m) := by
    induction m with | zero => simp [b] | succ m ih =>
      rw [pow_succ']; change ad ((ad ^ m) b) = _; rw [ih]
      simp only [ad, TauCeti.Lie.continuousCommutator_apply, matNestedCommutator_succ, map_sub,
        map_mul, neg_mul, mul_neg, a]; abel
  have hs_has : HasSum (fun m : ℕ ↦ (s ^ m / (m.factorial : ℝ)) • c (matNestedCommutator B A m))
      (NormedSpace.exp (-(s • a)) * b * NormedSpace.exp (s • a)) := by
    rw [← show NormedSpace.exp (s • ad) b =
        NormedSpace.exp (-(s • a)) * b * NormedSpace.exp (s • a) by
      simpa [ad, map_smul, map_neg] using TauCeti.Lie.exp_continuousCommutator_apply (-(s • a)) b,
      congrFun (NormedSpace.exp_eq_tsum ℝ) (s • ad)]
    exact ((ContinuousLinearMap.apply ℝ E b).hasSum (NormedSpace.expSeries_summable' (𝕂 := ℝ)
      (s • ad)).hasSum).congr_fun fun m ↦ by
        simp [smul_pow, had, div_eq_inv_mul, smul_smul, mul_comm]
  have hmul : NormedSpace.exp (s • a) * NormedSpace.exp (-(s • a)) = 1 := by
    let +nondep : NormedAlgebra ℚ E := .restrictScalars ℚ ℝ E
    rw [← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  have hkey : b * NormedSpace.exp (s • a) = NormedSpace.exp (s • a) * (b + ∑' m : ℕ,
      (s ^ (m + 1) / ((m + 1).factorial : ℝ)) • c (matNestedCommutator B A (m + 1))) := by
    rw [← one_mul (b * NormedSpace.exp (s • a)), ← hmul, mul_assoc _ _ (b * _),
      ← mul_assoc (NormedSpace.exp (-(s • a))), ← hs_has.tsum_eq,
      hs_has.summable.tsum_eq_zero_add]; simp [b]
  rw [map_sub, map_mul, map_mul, toEuclideanCLM_map_exp, map_smul]
  change b * NormedSpace.exp (s • a) - NormedSpace.exp (s • a) * b = _
  rw [hkey, mul_add, add_sub_cancel_left]
lemma matL2Norm_hadamard_sub_le {n : ℕ} (B A : Matrix (Fin n) (Fin n) ℝ)
    {s χmax : ℝ} (hs : |s| ≤ 2 * χmax) :
    matL2Norm (B * NormedSpace.exp (s • A) - NormedSpace.exp (s • A) * B) ≤
      matL2Norm (NormedSpace.exp (s • A)) * matOmega B A χmax := by
  have hle (m : ℕ) : ‖(s ^ (m + 1) / ((m + 1).factorial : ℝ)) • toEuclideanCLM (𝕜 := ℝ)
      (matNestedCommutator B A (m + 1))‖ ≤ ((2 * χmax) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
        matL2Norm (matNestedCommutator B A (m + 1)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg s) hs _) (Nat.cast_nonneg _)) (norm_nonneg _)
  have hsum := (summable_matOmega B A χmax).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  rw [matL2Norm_def, hadamard_sub_eq_exp_mul_tsum, ContinuousLinearMap.mul_def]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <| mul_le_mul_of_nonneg_left
    ((norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hle (summable_matOmega B A χmax)))
    (norm_nonneg _)
end NestedCommutator

/-! ### 2. Matrix Lyapunov Flow `P(s)` and Differential Equation -/
section LyapunovFlow
/-- The Lyapunov matrix flow `P(s)` on `(0, θ]`. -/
def parabolicMatrixFlow {n : ℕ} (A P₀ : Matrix (Fin n) (Fin n) ℝ) (ℓ μ s : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Real.exp (2 * Real.pi ^ 2 * μ ^ 2 * s / ℓ ^ 2) •
    (NormedSpace.exp (-s • Aᵀ) * P₀ * NormedSpace.exp (-s • A))
lemma parabolicMatrixFlow_def {n : ℕ} (A P₀ : Matrix (Fin n) (Fin n) ℝ) (ℓ μ s : ℝ) :
    parabolicMatrixFlow A P₀ ℓ μ s = Real.exp (2 * Real.pi ^ 2 * μ ^ 2 * s / ℓ ^ 2) •
      (NormedSpace.exp (-s • Aᵀ) * P₀ * NormedSpace.exp (-s • A)) := by rfl
@[simp] lemma parabolicMatrixFlow_zero {n : ℕ} (A P₀ : Matrix (Fin n) (Fin n) ℝ) (ℓ μ : ℝ) :
    parabolicMatrixFlow A P₀ ℓ μ 0 = P₀ := by simp [parabolicMatrixFlow_def, NormedSpace.exp_zero]
lemma parabolicMatrixFlow_isSymm {n : ℕ} {A P₀ : Matrix (Fin n) (Fin n) ℝ}
    (hP₀ : P₀.IsSymm) (ℓ μ s : ℝ) : (parabolicMatrixFlow A P₀ ℓ μ s).IsSymm := by
  rw [parabolicMatrixFlow_def, Matrix.IsSymm]; simp only [Matrix.transpose_smul,
    Matrix.transpose_mul, ← Matrix.exp_transpose, Matrix.transpose_transpose, mul_assoc, hP₀.eq]
lemma parabolicMatrixFlow_posDef {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {P₀ : Matrix (Fin n) (Fin n) ℝ} (hP₀ : P₀.PosDef) (ℓ μ s : ℝ) :
    (parabolicMatrixFlow A P₀ ℓ μ s).PosDef := by
  rw [parabolicMatrixFlow_def, show NormedSpace.exp (-s • Aᵀ) = (NormedSpace.exp (-s • A))ᴴ by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.exp_transpose,
      Matrix.transpose_smul]]
  exact (hP₀.conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_exp _))).smul (Real.exp_pos _)
lemma hasDerivAt_toEuclideanCLM_parabolicMatrixFlow {n : ℕ} (A P₀ : Matrix (Fin n) (Fin n) ℝ)
    (ℓ μ s : ℝ) :
    let c := Real.pi ^ 2 * μ ^ 2 / ℓ ^ 2; let P := parabolicMatrixFlow A P₀ ℓ μ s
    HasDerivAt (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (parabolicMatrixFlow A P₀ ℓ μ t))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (-((A - c • 1)ᵀ * P + P * (A - c • 1)))) s := by
  dsimp only; set c := Real.pi ^ 2 * μ ^ 2 / ℓ ^ 2
  set a := toEuclideanCLM (𝕜 := ℝ) A; set aT := toEuclideanCLM (𝕜 := ℝ) Aᵀ
  set p0 := toEuclideanCLM (𝕜 := ℝ) P₀
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (2 * c * t)) ((2 * c) * Real.exp (2 * c * s)) s := by
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_exp (2 * c * s)).comp s ((hasDerivAt_id s).const_mul (2 * c))
  have h23 : HasDerivAt (fun t ↦ NormedSpace.exp (t • (-aT)) * p0 * NormedSpace.exp (t • (-a)))
      (((-aT) * NormedSpace.exp (s • (-aT))) * p0 * NormedSpace.exp (s • (-a)) +
        (NormedSpace.exp (s • (-aT)) * p0) * (NormedSpace.exp (s • (-a)) * (-a))) s :=
    ((hasDerivAt_exp_smul_const' (-aT) s).mul_const p0).mul (hasDerivAt_exp_smul_const (-a) s)
  have hfun : (fun t ↦ toEuclideanCLM (𝕜 := ℝ) (parabolicMatrixFlow A P₀ ℓ μ t)) = fun t ↦
      Real.exp (2 * c * t) • (NormedSpace.exp (t • (-aT)) * p0 * NormedSpace.exp (t • (-a))) := by
    ext1 t; simp only [parabolicMatrixFlow_def, map_smul, map_mul, toEuclideanCLM_map_exp]
    rw [show 2 * Real.pi ^ 2 * μ ^ 2 * t / ℓ ^ 2 = 2 * c * t by simp [c]; ring,
      neg_smul, ← smul_neg, neg_smul, ← smul_neg]
  rw [hfun]; refine (h1.smul h23).congr_deriv ?_; have hP_eq := congrFun hfun s
  rw [add_comm, show (2 * c) * Real.exp (2 * c * s) =
    c * Real.exp (2 * c * s) + c * Real.exp (2 * c * s) by ring, add_smul, smul_add]
  simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, sub_mul, mul_sub,
    one_mul, mul_one, mul_smul_comm, smul_mul_assoc, map_neg, map_add, map_sub, map_mul, map_smul,
    hP_eq, smul_smul, neg_mul, mul_neg, smul_neg, mul_assoc, a, aT]; abel
open scoped Matrix.Norms.L2Operator in
/-- Matrix Lyapunov ODE satisfied by `parabolicMatrixFlow`. -/
theorem hasDerivAt_parabolicMatrixFlow {n : ℕ} (A P₀ : Matrix (Fin n) (Fin n) ℝ) (ℓ μ s : ℝ) :
    let c := Real.pi ^ 2 * μ ^ 2 / ℓ ^ 2; let P := parabolicMatrixFlow A P₀ ℓ μ s
    HasDerivAt (parabolicMatrixFlow A P₀ ℓ μ) (-((A - c • 1)ᵀ * P + P * (A - c • 1))) s := by
  let iso : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ]
      Matrix (Fin n) (Fin n) ℝ :=
    { toLinearEquiv := (toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm.toAlgEquiv.toLinearEquiv
      norm_map' := fun T ↦ by rw [← Matrix.l2_opNorm_toEuclideanCLM]; simp }
  have hd := hasDerivAt_toEuclideanCLM_parabolicMatrixFlow A P₀ ℓ μ s; dsimp only at hd ⊢
  have hc := iso.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hd
  rw [show (iso.toContinuousLinearEquiv.toContinuousLinearMap ∘ fun t ↦ toEuclideanCLM
      (𝕜 := ℝ) (parabolicMatrixFlow A P₀ ℓ μ t)) = parabolicMatrixFlow A P₀ ℓ μ from
    funext fun t ↦ (toEuclideanCLM (𝕜 := ℝ)).symm_apply_apply _] at hc
  exact hc.congr_deriv ((toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm_apply_apply _)
/-- Derivative of the quadratic form along `parabolicMatrixFlow`. -/
theorem hasDerivAt_parabolicMatrixFlow_quadratic {n : ℕ} (A P₀ : Matrix (Fin n) (Fin n) ℝ)
    (ℓ μ s : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    let c := Real.pi ^ 2 * μ ^ 2 / ℓ ^ 2; let P := parabolicMatrixFlow A P₀ ℓ μ s
    HasDerivAt (fun t ↦ ⟪v, (parabolicMatrixFlow A P₀ ℓ μ t).toEuclideanLin v⟫_ℝ)
      (-⟪v, ((A - c • 1)ᵀ * P + P * (A - c • 1)).toEuclideanLin v⟫_ℝ) s := by
  let L := (innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) v)
  have hd := hasDerivAt_toEuclideanCLM_parabolicMatrixFlow A P₀ ℓ μ s; dsimp only at hd ⊢
  refine (L.hasFDerivAt.comp_hasDerivAt s hd).congr_deriv ?_
  simp only [L, ContinuousLinearMap.coe_comp, Function.comp_def, ContinuousLinearMap.apply_apply,
    innerSL_apply_apply, Matrix.toEuclideanCLM_apply, map_neg]
end LyapunovFlow

/-! ### 3. Repaired Matrix Inequality `\eqref{MIneq}` and Spectral Bound -/
section RepairedMIneq
/-- Repaired matrix inequality `\eqref{MIneq}` using `Bᵀ * P₀` (Erratum #2 repair). -/
def repairedMIneq {n : ℕ} (A B P₀ : Matrix (Fin n) (Fin n) ℝ) (ℓ μ θ ω : ℝ) : Prop :=
  let Phi := B * NormedSpace.exp (θ • A)
  (P₀ - (Real.exp (-2 * Real.pi ^ 2 * μ ^ 2 * θ / ℓ ^ 2) • (Phiᵀ * P₀ * Phi +
    (2 * ω * matL2Norm (Bᵀ * P₀) + ω ^ 2 * matL2Norm P₀) •
      (NormedSpace.exp (θ • Aᵀ) * NormedSpace.exp (θ • A))))).PosDef
lemma repairedMIneq_iff {n : ℕ} (A B P₀ : Matrix (Fin n) (Fin n) ℝ) (ℓ μ θ ω : ℝ) :
    repairedMIneq A B P₀ ℓ μ θ ω ↔ let Phi := B * NormedSpace.exp (θ • A)
      (P₀ - (Real.exp (-2 * Real.pi ^ 2 * μ ^ 2 * θ / ℓ ^ 2) • (Phiᵀ * P₀ * Phi +
        (2 * ω * matL2Norm (Bᵀ * P₀) + ω ^ 2 * matL2Norm P₀) •
          (NormedSpace.exp (θ • Aᵀ) * NormedSpace.exp (θ • A))))).PosDef := by rfl
private lemma exp_smul_mul_exp_neg {n : ℕ} (s : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    NormedSpace.exp (s • M) * NormedSpace.exp (-s • M) = 1 := by
  rw [neg_smul, Matrix.exp_neg]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp _))
private lemma exists_pos_sub_smul_posDef {n : ℕ} {D H : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) (hH : H.IsHermitian) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, (D - t • H).PosDef := by
  let f : ℝ → selfAdjoint (Matrix (Fin n) (Fin n) ℝ) := fun t ↦
    ⟨D - t • H, hD.isHermitian.sub (hH.smul (isSelfAdjoint_iff.mpr (star_trivial t)))⟩
  have hf : Continuous f :=
    .subtype_mk (continuous_const.sub (continuous_id.smul continuous_const)) _
  have hmem0 : (0 : ℝ) ∈ f ⁻¹' {x : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) |
      (x : Matrix (Fin n) (Fin n) ℝ).PosDef} := by
    simpa [f] using hD
  obtain ⟨ε, hε, hmem⟩ := Metric.mem_nhds_iff.mp
    ((Matrix.isOpen_setOfPred_posDef_selfAdjoint.preimage hf).mem_nhds hmem0)
  refine ⟨min (1 / 2) (ε / 2), ⟨lt_min (by norm_num) (half_pos hε),
    (min_le_left _ _).trans_lt (by norm_num)⟩, hmem ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (lt_min (by norm_num) (half_pos hε))]
  exact (min_le_right _ _).trans_lt (half_lt_self hε)
private lemma repairedMIneq_congr_posDef {n : ℕ} {A B P₀ : Matrix (Fin n) (Fin n) ℝ}
    {ℓ μ θ ω : ℝ} (hM : repairedMIneq A B P₀ ℓ μ θ ω) : (parabolicMatrixFlow A P₀ ℓ μ θ -
      (Bᵀ * P₀ * B + (2 * ω * matL2Norm (Bᵀ * P₀) + ω ^ 2 * matL2Norm P₀) • 1)).PosDef := by
  set E := NormedSpace.exp (θ • A); set Einv := NormedSpace.exp (-θ • A)
  have hEE : E * Einv = 1 := exp_smul_mul_exp_neg θ A
  have hET : Einvᵀ * Eᵀ = 1 := by rw [← Matrix.transpose_mul, hEE, Matrix.transpose_one]
  convert (hM.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit
    (Matrix.isUnit_exp (-θ • A)))).smul (Real.exp_pos (2 * Real.pi ^ 2 * μ ^ 2 * θ / ℓ ^ 2))
    using 1
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, parabolicMatrixFlow_def,
    ← Matrix.transpose_smul θ A, ← Matrix.transpose_smul (-θ) A, Matrix.exp_transpose,
    Matrix.exp_transpose, Matrix.mul_sub, Matrix.sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc,
    smul_smul, show Real.exp (2 * Real.pi ^ 2 * μ ^ 2 * θ / ℓ ^ 2) * Real.exp
      (-2 * Real.pi ^ 2 * μ ^ 2 * θ / ℓ ^ 2) = 1 by rw [← Real.exp_add]; ring_nf; simp,
    one_smul, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul]; congr 2
  · rw [show Einvᵀ * (Eᵀ * Bᵀ * P₀ * (B * E)) * Einv = (Einvᵀ * Eᵀ) * Bᵀ * P₀ * B * (E * Einv)
      by simp only [Matrix.mul_assoc], hET, hEE, one_mul, mul_one]
  · simp only [mul_smul_comm, smul_mul_assoc]; congr 1
    rw [show Einvᵀ * (Eᵀ * E) * Einv = (Einvᵀ * Eᵀ) * (E * Einv) by simp only [Matrix.mul_assoc],
      hET, hEE, one_mul]
/-- Strict jump-contraction inequality from `repairedMIneq`. -/
theorem jump_quadratic_strict_lt_of_repairedMIneq {n : ℕ}
    {A B P₀ G : Matrix (Fin n) (Fin n) ℝ} {ℓ μ θ ω : ℝ}
    (hP₀ : P₀.PosDef) (hω : 0 ≤ ω) (hG : matL2Norm G ≤ ω) (hM : repairedMIneq A B P₀ ℓ μ θ ω) :
    ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∀ v : EuclideanSpace ℝ (Fin n),
      ⟪(B + G).toEuclideanLin v, P₀.toEuclideanLin ((B + G).toEuclideanLin v)⟫_ℝ ≤
        ρ * ⟪v, (parabolicMatrixFlow A P₀ ℓ μ θ).toEuclideanLin v⟫_ℝ := by
  set Q := parabolicMatrixFlow A P₀ ℓ μ θ
  set M₀ := Bᵀ * P₀ * B + (2 * ω * matL2Norm (Bᵀ * P₀) + ω ^ 2 * matL2Norm P₀) • 1
  obtain ⟨t, ⟨ht0, ht1⟩, hD⟩ := exists_pos_sub_smul_posDef (repairedMIneq_congr_posDef hM)
    (parabolicMatrixFlow_posDef A hP₀ ℓ μ θ).isHermitian
  refine ⟨1 - t, ⟨sub_nonneg.mpr ht1.le, sub_lt_self _ ht0⟩, fun v ↦ ?_⟩
  have hGv : ‖G.toEuclideanLin v‖ ≤ ω * ‖v‖ :=
    (norm_toEuclideanLin_le G v).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg _))
  have h1 : ⟪B.toEuclideanLin v, P₀.toEuclideanLin (B.toEuclideanLin v)⟫_ℝ =
      ⟪v, (Bᵀ * P₀ * B).toEuclideanLin v⟫_ℝ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.inner_toEuclideanLin_toEuclideanLin (𝕜 := ℝ) B P₀ v
  have h2 : ⟪B.toEuclideanLin v, P₀.toEuclideanLin (G.toEuclideanLin v)⟫_ℝ ≤
      ω * matL2Norm (Bᵀ * P₀) * ‖v‖ ^ 2 := by
    rw [inner_toEuclideanLin_transpose_left, show Bᵀ.toEuclideanLin (P₀.toEuclideanLin
      (G.toEuclideanLin v)) = (Bᵀ * P₀).toEuclideanLin (G.toEuclideanLin v) by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]]
    exact (le_abs_self _).trans ((abs_inner_toEuclideanLin_le _ _ _).trans <|
      (mul_le_mul_of_nonneg_left hGv (mul_nonneg (matL2Norm_nonneg _) (norm_nonneg _))).trans_eq
        (by ring))
  have h3 : ⟪G.toEuclideanLin v, P₀.toEuclideanLin (B.toEuclideanLin v)⟫_ℝ =
      ⟪B.toEuclideanLin v, P₀.toEuclideanLin (G.toEuclideanLin v)⟫_ℝ := by
    rw [real_inner_comm, inner_toEuclideanLin_transpose_left,
      ← Matrix.conjTranspose_eq_transpose_of_trivial P₀, hP₀.isHermitian.eq]
  have h4 : ⟪G.toEuclideanLin v, P₀.toEuclideanLin (G.toEuclideanLin v)⟫_ℝ ≤
      ω ^ 2 * matL2Norm P₀ * ‖v‖ ^ 2 :=
    (le_abs_self _).trans ((abs_inner_toEuclideanLin_le _ _ _).trans <|
      (mul_le_mul (mul_le_mul_of_nonneg_left hGv (matL2Norm_nonneg _)) hGv (norm_nonneg _)
        (mul_nonneg (matL2Norm_nonneg _) (mul_nonneg hω (norm_nonneg _)))).trans_eq (by ring))
  have hquad := hD.posSemidef.dotProduct_mulVec_nonneg v.ofLp
  rw [show Q - M₀ - t • Q = (1 - t) • Q - M₀ by rw [sub_smul, one_smul]; abel,
    ← Matrix.inner_toEuclideanCLM, Matrix.toEuclideanCLM_apply] at hquad
  simp only [M₀, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, inner_add_left, inner_add_right, inner_sub_right, inner_smul_right,
    h1, h3, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
    star_trivial, WithLp.toLp_ofLp, real_inner_self_eq_norm_sq] at hquad ⊢; linarith
/-- Exponential decay of powers of `B * exp(θ • A)` under `repairedMIneq`. -/
theorem repairedMIneq_implies_pow_matL2Norm_le {n : ℕ}
    {A B P₀ : Matrix (Fin n) (Fin n) ℝ} {ℓ μ θ ω : ℝ}
    (hP₀ : P₀.PosDef) (hω : 0 ≤ ω) (hM : repairedMIneq A B P₀ ℓ μ θ ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ r ∈ Set.Ico (0 : ℝ) (Real.exp (Real.pi ^ 2 * μ ^ 2 * θ / ℓ ^ 2)),
      ∀ k : ℕ, matL2Norm ((B * NormedSpace.exp (θ • A)) ^ k) ≤ C * r ^ k := by
  set Phi := B * NormedSpace.exp (θ • A); set c := Real.pi ^ 2 * μ ^ 2 * θ / ℓ ^ 2
  obtain ⟨ρ, ⟨hρ0, hρ1⟩, hcontr⟩ := jump_quadratic_strict_lt_of_repairedMIneq hP₀ hω
    (by simpa [matL2Norm_def] using hω : matL2Norm (0 : Matrix (Fin n) (Fin n) ℝ) ≤ ω) hM
  obtain ⟨δP, ⟨hδPpos, _⟩, hδP_pd⟩ := exists_pos_sub_smul_posDef hP₀ Matrix.isHermitian_one
  have hδP (v : EuclideanSpace ℝ (Fin n)) : δP * ‖v‖ ^ 2 ≤ ⟪v, P₀.toEuclideanLin v⟫_ℝ := by
    have hnn := hδP_pd.posSemidef.dotProduct_mulVec_nonneg v.ofLp
    rw [← Matrix.inner_toEuclideanCLM, Matrix.toEuclideanCLM_apply] at hnn
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_right,
      inner_smul_right, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      star_trivial, WithLp.toLp_ofLp, real_inner_self_eq_norm_sq] at hnn; linarith
  have hstep (w : EuclideanSpace ℝ (Fin n)) :
      ⟪Phi.toEuclideanLin w, P₀.toEuclideanLin (Phi.toEuclideanLin w)⟫_ℝ ≤
        ρ * Real.exp (2 * c) * ⟪w, P₀.toEuclideanLin w⟫_ℝ := by
    set E := NormedSpace.exp (θ • A)
    have hEE : NormedSpace.exp (-θ • A) * E = 1 := by simpa using exp_smul_mul_exp_neg (-θ) A
    have hET : Eᵀ * NormedSpace.exp (-θ • Aᵀ) = 1 := by rw [← Matrix.transpose_smul (-θ) A,
      Matrix.exp_transpose, ← Matrix.transpose_mul, hEE, Matrix.transpose_one]
    have hPθ : ⟪E.toEuclideanLin w, (parabolicMatrixFlow A P₀ ℓ μ θ).toEuclideanLin
        (E.toEuclideanLin w)⟫_ℝ = Real.exp (2 * c) * ⟪w, P₀.toEuclideanLin w⟫_ℝ := by
      rw [parabolicMatrixFlow_def, map_smul, LinearMap.smul_apply, inner_smul_right,
        show 2 * Real.pi ^ 2 * μ ^ 2 * θ / ℓ ^ 2 = 2 * c by ring,
        Matrix.inner_toEuclideanLin_toEuclideanLin (𝕜 := ℝ) E _ w,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      congr 2; rw [show Eᵀ * (NormedSpace.exp (-θ • Aᵀ) * P₀ * NormedSpace.exp (-θ • A)) * E =
        (Eᵀ * NormedSpace.exp (-θ • Aᵀ)) * P₀ * (NormedSpace.exp (-θ • A) * E)
        by simp only [Matrix.mul_assoc], hET, hEE, one_mul, mul_one]
    simpa [Phi, E, Matrix.toEuclideanLin, Matrix.toLpLin_mul, mul_assoc] using
      (hcontr (E.toEuclideanLin w)).trans_eq (by rw [hPθ])
  set r : ℝ := Real.sqrt ρ * Real.exp c
  have hr_sq : r ^ 2 = ρ * Real.exp (2 * c) := by
    rw [mul_pow, Real.sq_sqrt hρ0, two_mul, Real.exp_add, sq]
  refine ⟨Real.sqrt (matL2Norm P₀ / δP), Real.sqrt_nonneg _, r,
    ⟨mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le, (mul_lt_mul_of_pos_right
      ((Real.sqrt_lt' one_pos).mpr (by simpa using hρ1)) (Real.exp_pos c)).trans_eq
      (one_mul _)⟩, fun k ↦ ?_⟩
  rw [matL2Norm_def]; refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hpow : ⟪(Phi ^ k).toEuclideanLin v, P₀.toEuclideanLin ((Phi ^ k).toEuclideanLin v)⟫_ℝ ≤
      (r ^ 2) ^ k * ⟪v, P₀.toEuclideanLin v⟫_ℝ := by
    rw [hr_sq]; induction k with | zero => simp | succ k ih =>
      rw [pow_succ', Matrix.toEuclideanLin, Matrix.toLpLin_mul, LinearMap.comp_apply]
      exact (hstep _).trans <|
        (mul_le_mul_of_nonneg_left ih (mul_nonneg hρ0 (Real.exp_pos _).le)).trans_eq (by ring)
  have hright : ⟪v, P₀.toEuclideanLin v⟫_ℝ ≤ matL2Norm P₀ * ‖v‖ ^ 2 :=
    (le_abs_self _).trans ((abs_inner_toEuclideanLin_le P₀ v v).trans_eq (by ring))
  have hsq : ‖toEuclideanCLM (𝕜 := ℝ) (Phi ^ k) v‖ ^ 2 ≤
      (Real.sqrt (matL2Norm P₀ / δP) * r ^ k * ‖v‖) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (matL2Norm_nonneg _) hδPpos.le)]
    have h1 : δP * ‖toEuclideanCLM (𝕜 := ℝ) (Phi ^ k) v‖ ^ 2 ≤
        matL2Norm P₀ * (r ^ k) ^ 2 * ‖v‖ ^ 2 :=
      ((by rw [Matrix.toEuclideanCLM_apply]; exact hδP _ : δP * _ ≤ _).trans hpow).trans <|
        (mul_le_mul_of_nonneg_left hright (pow_nonneg (sq_nonneg r) k)).trans_eq
          (by rw [← pow_mul, mul_comm 2 k, pow_mul]; ring)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hδPpos]; linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
/-- Complex eigenvalue bound for `B * exp(θ • A)` from `repairedMIneq`. -/
theorem repairedMIneq_implies_eigenvalue_norm_lt {n : ℕ}
    {A B P₀ : Matrix (Fin n) (Fin n) ℝ} {ℓ μ θ ω : ℝ}
    (hP₀ : P₀.PosDef) (hω : 0 ≤ ω) (hM : repairedMIneq A B P₀ ℓ μ θ ω)
    {lam : ℂ} {w : Fin n → ℂ} (hw : w ≠ 0)
    (heig : ((B * NormedSpace.exp (θ • A)).map Complex.ofReal) *ᵥ w = lam • w) :
    ‖lam‖ < Real.exp (Real.pi ^ 2 * μ ^ 2 * θ / ℓ ^ 2) := by
  set Phi := B * NormedSpace.exp (θ • A)
  obtain ⟨C, _, r, ⟨hr0, hr_exp⟩, hpow⟩ := repairedMIneq_implies_pow_matL2Norm_le hP₀ hω hM
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ (w j).re
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ (w j).im
  have heig_pow (k : ℕ) : ((Phi ^ k).map Complex.ofReal) *ᵥ w = lam ^ k • w := by
    induction k with | zero => simp | succ k ih =>
      have hm (X Y : Matrix (Fin n) (Fin n) ℝ) :
          (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal := by
        ext a b; simp [Matrix.mul_apply]
      rw [pow_succ', hm, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig,
        smul_smul, mul_comm, pow_succ']
  have hcomp (M : Matrix (Fin n) (Fin n) ℝ) :
      ‖((M.map Complex.ofReal) *ᵥ w) i‖ ≤ matL2Norm M * (‖u‖ + ‖v‖) := by
    rw [show ((M.map Complex.ofReal) *ᵥ w) i = ((M.toEuclideanLin u i : ℝ) : ℂ) +
        ((M.toEuclideanLin v i : ℝ) : ℂ) * Complex.I by
      apply Complex.ext <;> simp [Matrix.mulVec, dotProduct, Matrix.toEuclideanLin, u, v]]
    have h1 := (PiLp.norm_apply_le (M.toEuclideanLin u) i).trans (norm_toEuclideanLin_le M u)
    have h2 := (PiLp.norm_apply_le (M.toEuclideanLin v) i).trans (norm_toEuclideanLin_le M v)
    exact (norm_add_le _ _).trans (by
      simp only [Complex.norm_mul, Complex.norm_real, Complex.norm_I, mul_one]; linarith)
  by_contra! hle; have hlam : 0 < ‖lam‖ := (Real.exp_pos _).trans_le hle
  have hbd (k : ℕ) : ‖w i‖ ≤ C * (‖u‖ + ‖v‖) * (r / ‖lam‖) ^ k := by
    have hk := hcomp (Phi ^ k); rw [heig_pow, Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow] at hk
    have h1 := hk.trans (mul_le_mul_of_nonneg_right (hpow k) (by positivity))
    rw [← le_div_iff₀' (pow_pos hlam k)] at h1; exact h1.trans_eq (by rw [div_pow]; ring)
  exact absurd (le_of_tendsto_of_tendsto' tendsto_const_nhds (by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr0 hlam.le)
      ((div_lt_one hlam).mpr (hr_exp.trans_le hle))).const_mul _) hbd)
    (not_le_of_gt (norm_pos_iff.mpr hi))
/-- Spectral radius bound `r_σ(B * exp(θ • A)) < exp(π² μ² θ / ℓ²)` from `repairedMIneq`. -/
theorem repairedMIneq_implies_spectralRadius_lt {n : ℕ}
    {A B P₀ : Matrix (Fin n) (Fin n) ℝ} {ℓ μ θ ω : ℝ}
    (hP₀ : P₀.PosDef) (hω : 0 ≤ ω) (hM : repairedMIneq A B P₀ ℓ μ θ ω) :
    spectralRadius ℂ ((B * NormedSpace.exp (θ • A)).map Complex.ofReal) <
      ENNReal.ofReal (Real.exp (Real.pi ^ 2 * μ ^ 2 * θ / ℓ ^ 2)) := by
  set PhiC := (B * NormedSpace.exp (θ • A)).map Complex.ofReal
  set R : ℝ := Real.exp (Real.pi ^ 2 * μ ^ 2 * θ / ℓ ^ 2); have hRpos : 0 < R := Real.exp_pos _
  rw [spectralRadius_eq_of_unital]
  have hfin : (spectrum ℂ PhiC).Finite := Matrix.finite_spectrum PhiC
  rcases (spectrum ℂ PhiC).eq_empty_or_nonempty with hemp | hne
  · simp [hemp, ENNReal.ofReal_pos.mpr hRpos]
  · obtain ⟨z, hz_mem, hz_max⟩ :=
      hfin.toFinset.exists_max_image (fun z : ℂ ↦ ‖z‖) (by simpa using hne)
    have hz_lt : ‖z‖ < R := by
      rw [Set.Finite.mem_toFinset, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det,
        isUnit_iff_ne_zero, not_not, ← Matrix.exists_mulVec_eq_zero_iff] at hz_mem
      obtain ⟨w, hw0, hzw⟩ := hz_mem
      exact repairedMIneq_implies_eigenvalue_norm_lt hP₀ hω hM hw0 <| by
        have : (z • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ w - PhiC *ᵥ w = 0 := by
          simpa [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec] using hzw
        simpa [Matrix.smul_mulVec] using (sub_eq_zero.mp this).symm
    refine (iSup₂_le fun k hk ↦ ?_).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hRpos).mpr hz_lt)
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hz_max k (hfin.mem_toFinset.mpr hk))
end RepairedMIneq

/-! ### 4. Two-by-Two Quantitative Helpers and Erratum #2 Counterexamples -/
section Erratum2
/-- Misprinted matrix inequality `\eqref{MIneq}` with `‖B P₀‖` instead of `‖Bᵀ P₀‖`. -/
def printedMIneq {n : ℕ} (A B P₀ : Matrix (Fin n) (Fin n) ℝ) (ℓ μ θ ω : ℝ) : Prop :=
  let Phi := B * NormedSpace.exp (θ • A)
  (P₀ - (Real.exp (-2 * Real.pi ^ 2 * μ ^ 2 * θ / ℓ ^ 2) • (Phiᵀ * P₀ * Phi +
    (2 * ω * matL2Norm (B * P₀) + ω ^ 2 * matL2Norm P₀) •
      (NormedSpace.exp (θ • Aᵀ) * NormedSpace.exp (θ • A))))).PosDef
lemma printedMIneq_iff {n : ℕ} (A B P₀ : Matrix (Fin n) (Fin n) ℝ) (ℓ μ θ ω : ℝ) :
    printedMIneq A B P₀ ℓ μ θ ω ↔ let Phi := B * NormedSpace.exp (θ • A)
      (P₀ - (Real.exp (-2 * Real.pi ^ 2 * μ ^ 2 * θ / ℓ ^ 2) • (Phiᵀ * P₀ * Phi +
        (2 * ω * matL2Norm (B * P₀) + ω ^ 2 * matL2Norm P₀) •
          (NormedSpace.exp (θ • Aᵀ) * NormedSpace.exp (θ • A))))).PosDef := by rfl
private lemma mat2_posDef {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2) :
    !![a, b; b, c].PosDef :=
  ((Matrix.posSemidef_fin_two_ofReal_iff (𝕜 := ℝ) a b c).mpr
    ⟨ha.le, by nlinarith, by linarith⟩).posDef_iff_det_ne_zero.mpr
      (by rw [Matrix.det_fin_two]; simp; linarith)
private lemma mat2_l2_le {a b c d r : ℝ} (hr : 0 ≤ r) (h0 : 0 ≤ r ^ 2 - (a ^ 2 + c ^ 2))
    (h1 : 0 ≤ r ^ 2 - (b ^ 2 + d ^ 2))
    (hdet : (a * b + c * d) ^ 2 ≤ (r ^ 2 - (a ^ 2 + c ^ 2)) * (r ^ 2 - (b ^ 2 + d ^ 2))) :
    matL2Norm !![a, b; c, d] ≤ r := by
  set M : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; c, d]
  have hpsd : (r ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Mᵀ * M).PosSemidef := by
    rw [show r ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Mᵀ * M = !![r ^ 2 - (a ^ 2 + c ^ 2),
        -(a * b + c * d); -(a * b + c * d), r ^ 2 - (b ^ 2 + d ^ 2)] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;>
        ring]
    exact (Matrix.posSemidef_fin_two_ofReal_iff (𝕜 := ℝ) _ _ _).mpr
      ⟨h0, h1, (neg_sq _).trans_le hdet⟩
  rw [matL2Norm_def]; refine ContinuousLinearMap.opNorm_le_bound _ hr fun v ↦ ?_
  have hnn := hpsd.dotProduct_mulVec_nonneg v.ofLp; simp only [star_trivial] at hnn
  rw [show v.ofLp ⬝ᵥ (r ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Mᵀ * M) *ᵥ v.ofLp =
      (r * ‖v‖) ^ 2 - ‖toEuclideanCLM (𝕜 := ℝ) M v‖ ^ 2 by
    rw [← Matrix.inner_toEuclideanCLM, map_sub, map_smul, map_one, map_mul, sub_apply, smul_apply,
      one_apply_eq_self, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      mul_apply_eq_comp, ← Matrix.conjTranspose_eq_transpose_of_trivial M,
      ← Matrix.adjoint_toEuclideanCLM, ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq]; ring, sub_nonneg] at hnn
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mp hnn
private lemma exp_add_smul_one {n : ℕ} (s : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    NormedSpace.exp (s • 1 + M) = Real.exp s • NormedSpace.exp M := by
  let +nondep : NormedAlgebra ℚ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    .restrictScalars ℚ ℝ _
  have h : toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (s • 1 + M)) =
      toEuclideanCLM (𝕜 := ℝ) (Real.exp s • NormedSpace.exp M) := by
    rw [map_smul, toEuclideanCLM_map_exp, toEuclideanCLM_map_exp, map_add, map_smul, map_one,
      NormedSpace.exp_add_of_commute ((Commute.one_left _).smul_left _),
      NormedSpace.exp_real_smul_one, smul_mul_assoc, one_mul]
  simpa using congrArg (toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm h
private lemma exp_of_sq_zero {M : Matrix (Fin 2) (Fin 2) ℝ} (h2 : M ^ 2 = 0) :
    NormedSpace.exp M = 1 + M := by
  rw [congrFun (NormedSpace.exp_eq_tsum ℝ) M, tsum_eq_sum (s := Finset.range 2) fun m h ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt (by simpa using h))
    simp [pow_add, h2], Finset.sum_range_succ]; simp
private lemma exp_neg_two_le :
    Real.exp (-2 * Real.pi ^ 2 * 1 ^ 2 * 1 / Real.pi ^ 2) ≤ 136 / 1000 := by
  rw [show -2 * Real.pi ^ 2 * 1 ^ 2 * 1 / Real.pi ^ 2 = -(1 + 1) by
    field_simp [Real.pi_ne_zero]; ring, Real.exp_neg, Real.exp_add,
    inv_le_iff_one_le_mul₀ (by positivity)]
  nlinarith [Real.exp_one_gt_d9]
private lemma matOmega_le_of_shift {n : ℕ} (B A : Matrix (Fin n) (Fin n) ℝ)
    {s χmax a₀ c₁ : ℝ} (hχ : 0 ≤ χmax) (ha₀ : matL2Norm (A - s • 1) ≤ a₀)
    (hc₁ : matL2Norm (matNestedCommutator B A 1) ≤ c₁) (hr : 4 * χmax * a₀ / 3 < 1) :
    matOmega B A χmax ≤
      2 * χmax * c₁ + 4 * χmax ^ 2 * a₀ * c₁ / (1 - 4 * χmax * a₀ / 3) := by
  set A₀ := A - s • 1
  have hsh (m : ℕ) : matNestedCommutator B A m = matNestedCommutator B A₀ m := by
    induction m with | zero => rfl | succ m ih =>
      simp only [matNestedCommutator_succ, ih, A₀, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
        mul_one, one_mul]; abel
  have hsp (k : ℕ) : matNestedCommutator B A₀ (k + 1) =
      matNestedCommutator (matNestedCommutator B A₀ 1) A₀ k := by
    induction k with | zero => rfl | succ k ih => rw [matNestedCommutator_succ, ih]; rfl
  have hfac (k : ℕ) : (2 : ℝ) * 3 ^ k ≤ ((k + 2).factorial : ℝ) := by
    induction k with | zero => norm_num | succ k ih =>
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [show k + 1 + 2 = (k + 2) + 1 by ring, Nat.factorial_succ, pow_succ]; push_cast; nlinarith
  have ha₀0 : 0 ≤ a₀ := (matL2Norm_nonneg _).trans ha₀
  have hc₁0 : 0 ≤ c₁ := (matL2Norm_nonneg _).trans hc₁
  set f : ℕ → ℝ := fun m ↦ ((2 * χmax) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
    matL2Norm (matNestedCommutator B A (m + 1))
  have hs := summable_matOmega B A χmax
  have hf0 : f 0 ≤ 2 * χmax * c₁ := by
    simpa [f, Nat.factorial_one] using mul_le_mul_of_nonneg_left hc₁ (by linarith)
  have htl (k : ℕ) : f (k + 1) ≤ (4 * χmax ^ 2 * a₀ * c₁) * (4 * χmax * a₀ / 3) ^ k := by
    have hC : matL2Norm (matNestedCommutator B A (k + 2)) ≤ (2 * a₀) ^ (k + 1) * c₁ := by
      rw [hsh (k + 2), hsp (k + 1)]
      exact (matL2Norm_matNestedCommutator_le _ A₀ (k + 1)).trans (mul_le_mul
        (pow_le_pow_left₀ (mul_nonneg zero_le_two (matL2Norm_nonneg _))
          (mul_le_mul_of_nonneg_left ha₀ zero_le_two) _)
        (hsh 1 ▸ hc₁) (matL2Norm_nonneg _) (by positivity))
    have hc : (2 * χmax) ^ (k + 2) / ((k + 2).factorial : ℝ) ≤
        (2 * χmax) ^ (k + 2) / (2 * 3 ^ k) :=
      div_le_div_of_nonneg_left (pow_nonneg (by linarith) _) (by positivity) (hfac k)
    refine ((mul_le_mul hc hC (matL2Norm_nonneg _) (by positivity)).trans_eq ?_)
    rw [show (4 * χmax * a₀ / 3 : ℝ) ^ k = (2 * χmax) ^ k * (2 * a₀) ^ k / 3 ^ k by
      rw [div_pow, ← mul_pow]; congr 1; ring_nf]
    rw [pow_add, pow_add]; ring
  have hg : HasSum (fun k : ℕ ↦ (4 * χmax ^ 2 * a₀ * c₁) * (4 * χmax * a₀ / 3) ^ k)
      (4 * χmax ^ 2 * a₀ * c₁ / (1 - 4 * χmax * a₀ / 3)) := by
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_lt_one (by positivity) hr).mul_left
      (4 * χmax ^ 2 * a₀ * c₁)
  have hts := (((summable_nat_add_iff 1).mpr hs).tsum_le_tsum htl hg.summable).trans_eq hg.tsum_eq
  dsimp only [f] at hf0 hts
  rw [matOmega_def, hs.tsum_eq_zero_add]; linarith
private lemma fin_two_posDef_sub_quad_of_approx {P₀ B E E₀ : Matrix (Fin 2) (Fin 2) ℝ}
    {c cHi α αHi rHi e₀Hi δ η : ℝ} (hP₀ : P₀.PosDef) (hc0 : 0 ≤ c) (hc : c ≤ cHi)
    (hα0 : 0 ≤ αHi) (hα : α ≤ αHi) (hE : matL2Norm (E - E₀) ≤ δ) (hE₀ : matL2Norm E₀ ≤ e₀Hi)
    (hR : matL2Norm (Bᵀ * P₀ * B + αHi • 1) ≤ rHi) (hη : cHi * rHi * (2 * e₀Hi + δ) * δ ≤ η)
    (hH : (P₀ - cHi • (E₀ᵀ * (Bᵀ * P₀ * B + αHi • 1) * E₀) - η • 1).PosDef) :
    (P₀ - c • ((B * E)ᵀ * P₀ * (B * E) + α • (Eᵀ * E))).PosDef := by
  set R := Bᵀ * P₀ * B + αHi • (1 : Matrix (Fin 2) (Fin 2) ℝ); set Δ := E - E₀
  have hR_psd : R.PosSemidef := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (hP₀.posSemidef.conjTranspose_mul_mul_same B).add (Matrix.PosSemidef.one.smul hα0)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial P₀, hP₀.isHermitian.eq]) fun x hx ↦ ?_
  have hE_bd : matL2Norm E ≤ e₀Hi + δ := by
    rw [show E = E₀ + Δ by simp [Δ]]; linarith [matL2Norm_add_le E₀ Δ]
  have hm (X Y : Matrix (Fin 2) (Fin 2) ℝ) {bx by_ : ℝ} (hx_ : matL2Norm X ≤ bx)
      (hy_ : matL2Norm Y ≤ by_) : matL2Norm (Xᵀ * R * Y) ≤ bx * rHi * by_ := by
    have := (matL2Norm_nonneg _).trans hx_; have := (matL2Norm_nonneg _).trans hR
    have := (matL2Norm_nonneg _).trans hy_
    exact (matL2Norm_mul_le _ Y).trans (mul_le_mul ((matL2Norm_mul_le Xᵀ R).trans
      (mul_le_mul (matL2Norm_transpose X ▸ hx_) hR (matL2Norm_nonneg _) (by positivity)))
      hy_ (matL2Norm_nonneg _) (by positivity))
  have hDE : matL2Norm (Eᵀ * R * E - E₀ᵀ * R * E₀) ≤ rHi * (2 * e₀Hi + δ) * δ := by
    rw [show Eᵀ * R * E - E₀ᵀ * R * E₀ = Δᵀ * R * E + E₀ᵀ * R * Δ by
      rw [show E = E₀ + Δ by simp [Δ]]
      simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]; abel]
    linarith [matL2Norm_add_le (Δᵀ * R * E) (E₀ᵀ * R * Δ), hm Δ E hE hE_bd, hm E₀ Δ hE₀ hE]
  have hRE :
      x ⬝ᵥ ((B * E)ᵀ * P₀ * (B * E) + α • (Eᵀ * E)) *ᵥ x ≤ x ⬝ᵥ (Eᵀ * R * E) *ᵥ x := by
    have hnn := ((by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self E : (Eᵀ * E).PosSemidef).smul
      (sub_nonneg.mpr hα)).dotProduct_mulVec_nonneg x
    rwa [← show Eᵀ * R * E - ((B * E)ᵀ * P₀ * (B * E) + α • (Eᵀ * E)) = (αHi - α) • (Eᵀ * E) by
      simp only [R, Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, mul_smul_comm,
        smul_mul_assoc, Matrix.mul_one, Matrix.mul_assoc, sub_smul]; abel,
      Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hnn
  have hER : 0 ≤ x ⬝ᵥ (Eᵀ * R * E) *ᵥ x := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      (hR_psd.conjTranspose_mul_mul_same E).dotProduct_mulVec_nonneg x
  have hxx : 0 ≤ x ⬝ᵥ x := by
    simpa using (Matrix.PosSemidef.one (n := Fin 2) (R := ℝ)).dotProduct_mulVec_nonneg x
  have hc_le := (mul_le_mul_of_nonneg_left hRE hc0).trans (mul_le_mul_of_nonneg_right hc hER)
  have hhid := mul_le_mul_of_nonneg_left ((dotProduct_le_matL2Norm_mul_one
    (Eᵀ * R * E - E₀ᵀ * R * E₀) x).trans (mul_le_mul_of_nonneg_right hDE hxx)) (hc0.trans hc)
  have hHpos := hH.dotProduct_mulVec_pos hx
  have hηx := mul_le_mul_of_nonneg_right hη hxx
  simp only [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.one_mulVec, star_trivial] at hHpos hhid ⊢; linarith
private lemma fin_two_posDef_sub_exact {P₀ B E E₀ : Matrix (Fin 2) (Fin 2) ℝ} {c cHi α αHi : ℝ}
    (hP₀ : P₀.PosDef) (hc0 : 0 ≤ c) (hc : c ≤ cHi) (hα0 : 0 ≤ αHi) (hα : α ≤ αHi) (hE : E = E₀)
    (hH : (P₀ - cHi • (E₀ᵀ * (Bᵀ * P₀ * B + αHi • 1) * E₀)).PosDef) :
    (P₀ - c • ((B * E)ᵀ * P₀ * (B * E) + α • (Eᵀ * E))).PosDef :=
  fin_two_posDef_sub_quad_of_approx hP₀ hc0 hc hα0 hα
    (by rw [hE, sub_self, matL2Norm_def, map_zero, norm_zero]) (le_rfl : matL2Norm E₀ ≤ _)
    (le_rfl : matL2Norm _ ≤ _) (by simp)
    (by simpa using hH : (P₀ - cHi • (E₀ᵀ * (Bᵀ * P₀ * B + αHi • 1) * E₀) - (0 : ℝ) • 1).PosDef)
/-- First Erratum #2 counterexample (`printedMIneq` breaks jump decrease). -/
theorem erratum2_jump_inequality_counterexample :
    ∃ (A B P₀ G : Matrix (Fin 2) (Fin 2) ℝ) (ℓ μ θ ω : ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      0 < ℓ ∧ 0 < μ ∧ 0 < θ ∧ P₀.PosDef ∧ 0 ≤ ω ∧ matL2Norm G ≤ ω ∧
      printedMIneq A B P₀ ℓ μ θ ω ∧
      ⟪v, (parabolicMatrixFlow A P₀ ℓ μ θ).toEuclideanLin v⟫_ℝ <
        ⟪(B + G).toEuclideanLin v, P₀.toEuclideanLin ((B + G).toEuclideanLin v)⟫_ℝ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; (1 / 2 : ℝ), 0]
  let P₀ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 25]
  let G : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; (1 / 20 : ℝ), 0]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hA2 : A ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, sq, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨A, B, P₀, G, Real.pi, 1, 1, 1 / 20, v, Real.pi_pos, one_pos, one_pos,
    mat2_posDef (by norm_num) (by norm_num), by norm_num,
    mat2_l2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_, ?_⟩
  · let E₀ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    have hE : NormedSpace.exp A = E₀ := by
      rw [exp_of_sq_zero hA2]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, E₀]
    have hBP₀ : matL2Norm (B * P₀) ≤ 1 / 2 := by
      rw [show B * P₀ = !![0, 0; (1 / 2 : ℝ), 0] by ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [B, P₀, Matrix.mul_apply, Fin.sum_univ_two]]
      exact mat2_l2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hP : matL2Norm P₀ ≤ 25 :=
      mat2_l2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hα : 2 * (1 / 20 : ℝ) * matL2Norm (B * P₀) + (1 / 20 : ℝ) ^ 2 * matL2Norm P₀ ≤ 9 / 80 := by
      nlinarith [matL2Norm_nonneg (B * P₀), matL2Norm_nonneg P₀]
    have hH : (P₀ - (1 / 7 : ℝ) • (E₀ᵀ * (Bᵀ * P₀ * B + (9 / 80 : ℝ) • 1) * E₀)).PosDef := by
      rw [show P₀ - (1 / 7 : ℝ) • (E₀ᵀ * (Bᵀ * P₀ * B + (9 / 80 : ℝ) • 1) * E₀) =
          !![51 / 560, -509 / 560; -509 / 560, 963 / 40] by ext i j; fin_cases i <;>
        fin_cases j <;> norm_num [P₀, E₀, B, Matrix.mul_apply, Fin.sum_univ_two]]
      exact mat2_posDef (by norm_num) (by norm_num)
    rw [printedMIneq_iff, one_smul, one_smul, Matrix.exp_transpose]
    exact fin_two_posDef_sub_exact (mat2_posDef (by norm_num) (by norm_num)) (Real.exp_pos _).le
      (exp_neg_two_le.trans (by norm_num)) (by norm_num) hα hE hH
  · have hE_neg : NormedSpace.exp ((-1 : ℝ) • A) = 1 + (-1 : ℝ) • A :=
      exp_of_sq_zero (by rw [smul_pow, hA2, smul_zero])
    have hET_neg : NormedSpace.exp ((-1 : ℝ) • Aᵀ) = 1 + (-1 : ℝ) • Aᵀ := by
      rw [← Matrix.transpose_smul, Matrix.exp_transpose, hE_neg, Matrix.transpose_add,
        Matrix.transpose_one, Matrix.transpose_smul]
    have hlhs : ⟪v, (parabolicMatrixFlow A P₀ Real.pi 1 1).toEuclideanLin v⟫_ℝ = Real.exp 2 := by
      rw [parabolicMatrixFlow_def, ← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM,
        show 2 * Real.pi ^ 2 * 1 ^ 2 * 1 / Real.pi ^ 2 = 2 by field_simp [Real.pi_ne_zero],
        show -(1 : ℝ) • A = (-1 : ℝ) • A by ring_nf, show -(1 : ℝ) • Aᵀ = (-1 : ℝ) • Aᵀ by
          ring_nf, hE_neg, hET_neg, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        show v.ofLp ⬝ᵥ ((1 + (-1 : ℝ) • Aᵀ) * P₀ * (1 + (-1 : ℝ) • A)) *ᵥ v.ofLp = 1 by
          norm_num [v, A, P₀, dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two],
        mul_one]
    have hrhs :
        ⟪(B + G).toEuclideanLin v, P₀.toEuclideanLin ((B + G).toEuclideanLin v)⟫_ℝ = 121 / 16 := by
      rw [← Matrix.toEuclideanCLM_apply P₀, Matrix.inner_toEuclideanCLM]
      change (B + G) *ᵥ v.ofLp ⬝ᵥ P₀ *ᵥ ((B + G) *ᵥ v.ofLp) = 121 / 16
      norm_num [v, B, G, P₀, dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two]
    have hexp2 : Real.exp 2 < 121 / 16 := by
      rw [show (2 : ℝ) = 1 + 1 by ring, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    linarith
open scoped Matrix.Norms.L2Operator in
/-- Second Erratum #2 counterexample (`printedMIneq` fails comparison-system stability). -/
theorem erratum2_comparison_instability_counterexample :
    ∃ (A B P₀ G : Matrix (Fin 2) (Fin 2) ℝ) (ℓ μ θ χmax : ℝ),
      0 < ℓ ∧ 0 < μ ∧ 0 < θ ∧ 0 ≤ χmax ∧ P₀.PosDef ∧ matL2Norm G ≤ matOmega B A χmax ∧
      printedMIneq A B P₀ ℓ μ θ (matOmega B A χmax) ∧ ∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧
        Tendsto (fun k : ℕ ↦ ‖(((B + G) *
          NormedSpace.exp (θ • (A - (Real.pi ^ 2 * μ ^ 2 / ℓ ^ 2) • 1))) ^ k).toEuclideanLin v‖)
          atTop atTop := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; -1, 1]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; (53 / 20 : ℝ), 0]
  let P₀ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, (100 : ℝ)]
  let G : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; (1 / 10 : ℝ), 0]
  let E₀ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 2]
  have hA2 : A ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hE : NormedSpace.exp A = E₀ := by
    rw [exp_of_sq_zero hA2]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, E₀]
  have hC1_eq : matNestedCommutator B A 1 = !![-(53 / 20 : ℝ), 0; -(53 / 10), 53 / 20] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [matNestedCommutator_succ, B, A, Matrix.mul_apply, Fin.sum_univ_two]
  have hC1_lo : 53 / 10 ≤ matL2Norm (matNestedCommutator B A 1) := by
    rw [matL2Norm_eq_l2_opNorm]
    exact (by rw [hC1_eq]; norm_num : (53 / 10 : ℝ) ≤ ‖matNestedCommutator B A 1 1 0‖).trans
      (Matrix.norm_apply_le_l2_opNorm _ 1 0)
  have hC1_hi : matL2Norm (matNestedCommutator B A 1) ≤ 53 / 8 :=
    hC1_eq ▸ mat2_l2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hA₀ : matL2Norm (A - (0 : ℝ) • 1) ≤ 2 := by
    rw [zero_smul, sub_zero]
    exact mat2_l2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hω_lo : 1 / 10 ≤ matOmega B A (1 / 100) := by
    have h0 := (summable_matOmega B A (1 / 100)).le_tsum 0 fun m _ ↦
      mul_nonneg (div_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _)) (matL2Norm_nonneg _)
    rw [matOmega_def]; simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one] at h0
    linarith
  have hω_hi : matOmega B A (1 / 100) ≤ 7 / 50 :=
    (matOmega_le_of_shift B A (by norm_num) hA₀ hC1_hi (by norm_num)).trans (by norm_num)
  refine ⟨A, B, P₀, G, Real.pi, 1, 1, 1 / 100, Real.pi_pos, one_pos, one_pos, by norm_num,
    mat2_posDef (by norm_num) (by norm_num),
    (mat2_l2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans hω_lo, ?_, ?_⟩
  · have hBP₀ : matL2Norm (B * P₀) ≤ 53 / 20 := by
      rw [show B * P₀ = !![0, 0; (53 / 20 : ℝ), 0] by ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [B, P₀, Matrix.mul_apply, Fin.sum_univ_two]]
      exact mat2_l2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hP : matL2Norm P₀ ≤ 100 :=
      mat2_l2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hα : 2 * matOmega B A (1 / 100) * matL2Norm (B * P₀) +
        matOmega B A (1 / 100) ^ 2 * matL2Norm P₀ ≤ 271 / 100 := by
      have : matOmega B A (1 / 100) ^ 2 ≤ (7 / 50 : ℝ) ^ 2 := by nlinarith
      nlinarith [matL2Norm_nonneg (B * P₀), matL2Norm_nonneg P₀]
    have hH :
        (P₀ - (136 / 1000 : ℝ) • (E₀ᵀ * (Bᵀ * P₀ * B + (271 / 100 : ℝ) • 1) * E₀)).PosDef := by
      rw [show P₀ - (136 / 1000 : ℝ) • (E₀ᵀ * (Bᵀ * P₀ * B + (271 / 100 : ℝ) • 1) * E₀) =
          !![7893 / 12500, 4607 / 6250; 4607 / 6250, 1657 / 625] by ext i j; fin_cases i <;>
        fin_cases j <;> norm_num [P₀, E₀, B, Matrix.mul_apply, Fin.sum_univ_two]]
      exact mat2_posDef (by norm_num) (by norm_num)
    rw [printedMIneq_iff, one_smul, one_smul, Matrix.exp_transpose]
    exact fin_two_posDef_sub_exact (mat2_posDef (by norm_num) (by norm_num)) (Real.exp_pos _).le
      exp_neg_two_le (by norm_num) hα hE hH
  · let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    set lam : ℝ := (11 / 4 : ℝ) * Real.exp (-1)
    set M : Matrix (Fin 2) (Fin 2) ℝ := Real.exp (-1) • !![0, 0; 0, (11 / 4 : ℝ)]
    have hΦ : (B + G) * NormedSpace.exp
        ((1 : ℝ) • (A - (Real.pi ^ 2 * 1 ^ 2 / Real.pi ^ 2) • 1)) = M := by
      rw [one_smul, show (Real.pi ^ 2 * 1 ^ 2 / Real.pi ^ 2 : ℝ) = 1 by
          field_simp [Real.pi_ne_zero],
        one_smul, show A - (1 : Matrix (Fin 2) (Fin 2) ℝ) = (-1 : ℝ) • 1 + A by
          rw [neg_smul, one_smul, sub_eq_add_neg, add_comm], exp_add_smul_one, hE, mul_smul_comm]
      congr 1; ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [B, G, E₀, Matrix.mul_apply, Fin.sum_univ_two]
    have hMv : M.toEuclideanLin v = lam • v := by
      apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
      ext i; fin_cases i <;> simp [M, v, lam, Matrix.toEuclideanLin]; ring
    have hpow (k : ℕ) : (M ^ k).toEuclideanLin v = lam ^ k • v := by
      induction k with | zero => simp | succ k ih =>
        rw [pow_succ', Matrix.toEuclideanLin, Matrix.toLpLin_mul, LinearMap.comp_apply, ih,
          map_smul, hMv, smul_smul, mul_comm, pow_succ']
    have hnorm (k : ℕ) : ‖(M ^ k).toEuclideanLin v‖ = lam ^ k := by
      rw [hpow, norm_smul, Real.norm_eq_abs, abs_pow,
        abs_of_pos (mul_pos (by norm_num) (Real.exp_pos _)),
        show ‖v‖ = 1 by simp [v, EuclideanSpace.norm_eq], mul_one]
    have hgt : 1 < lam := by
      rw [show lam = (11 / 4 : ℝ) / Real.exp 1 by simp [lam, Real.exp_neg, div_eq_mul_inv],
        one_lt_div (Real.exp_pos 1)]
      linarith [Real.exp_one_lt_d9]
    refine ⟨v, by intro h; simpa [v] using congrFun (congrArg WithLp.ofLp h) 1, ?_⟩
    simp_rw [hΦ, hnorm]; exact tendsto_pow_atTop_atTop_of_one_lt hgt
end Erratum2

/-! ### 5. Verification of the `2 x 2` Numerical Example -/
section NumericalExample
/-- Spatial length `ℓ = π` in the numerical example. -/
def exEll : ℝ := Real.pi
/-- Diffusion coefficient `μ = 1` in the numerical example. -/
def exMu : ℝ := 1
/-- Nominal jump period `θ = 1` in the numerical example. -/
def exTheta : ℝ := 1
/-- Dwell-time jitter bound `χmax = 0.1` in the numerical example. -/
def exChiMax : ℝ := 1 / 10
/-- Continuous coupling matrix `A` in the numerical example. -/
def exA : Matrix (Fin 2) (Fin 2) ℝ := !![6 / 5, 1 / 10; 1 / 10, -3]
/-- Jump matrix `B` in the numerical example. -/
def exB : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 5, 1 / 10; -1 / 10, 3 / 2]
/-- Lyapunov matrix `P₀ = I` in the numerical example. -/
def exP₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
lemma exEll_def : exEll = Real.pi := by rfl
lemma exMu_def : exMu = 1 := by rfl
lemma exTheta_def : exTheta = 1 := by rfl
lemma exChiMax_def : exChiMax = 1 / 10 := by rfl
lemma exA_def : exA = !![6 / 5, 1 / 10; 1 / 10, -3] := by rfl
lemma exB_def : exB = !![1 / 5, 1 / 10; -1 / 10, 3 / 2] := by rfl
lemma exP₀_def : exP₀ = 1 := by rfl
private lemma fin_two_exists_eigenvalue_gt {M : Matrix (Fin 2) (Fin 2) ℝ} {r : ℝ}
    (hlt : r ^ 2 - M.trace * r + M.det < 0) :
    ∃ (lam : ℝ) (v : Fin 2 → ℝ), r < lam ∧ v ≠ 0 ∧ M *ᵥ v = lam • v := by
  have hd : (M.trace - 2 * r) ^ 2 < M.trace ^ 2 - 4 * M.det := by linarith
  have hdn : 0 ≤ M.trace ^ 2 - 4 * M.det := (sq_nonneg _).trans hd.le
  set lam : ℝ := (M.trace + Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2
  have hrt : lam ^ 2 - M.trace * lam + M.det = 0 := by
    have := Real.sq_sqrt hdn; simp only [lam]; nlinarith
  have hdet0 : (M - lam • 1).det = 0 := by
    rw [Matrix.det_fin_two]; rw [Matrix.trace_fin_two, Matrix.det_fin_two] at hrt
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, sub_zero]; linear_combination hrt
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  refine ⟨lam, v, ?_, hv0,
    sub_eq_zero.mp (by simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using hv)⟩
  by_cases hs : 2 * r - M.trace ≤ 0
  · have := Real.sqrt_pos.mpr ((sq_nonneg _).trans_lt hd); simp only [lam]; linarith
  · push Not at hs
    have := (sq_lt_sq₀ hs.le (Real.sqrt_nonneg _)).mp (by rw [Real.sq_sqrt hdn]; linarith)
    simp only [lam]; linarith
/-- In the numerical example, `exA - (π² μ² / ℓ²) • 1` has a positive eigenvalue (not Hurwitz). -/
theorem exA_not_hurwitz : ∃ (lam : ℝ) (v : Fin 2 → ℝ), 0 < lam ∧ v ≠ 0 ∧
    (exA - (Real.pi ^ 2 * exMu ^ 2 / exEll ^ 2) • 1) *ᵥ v = lam • v := by
  rw [show exA - (Real.pi ^ 2 * exMu ^ 2 / exEll ^ 2) • 1 = exA - 1 by
    simp [exEll_def, exMu_def, Real.pi_ne_zero]]
  exact fin_two_exists_eigenvalue_gt
    (by norm_num [exA_def, Matrix.trace_fin_two, Matrix.det_fin_two])
/-- In the numerical example, `exB` has an eigenvalue `> 1` (not Schur). -/
theorem exB_not_schur : ∃ (lam : ℝ) (v : Fin 2 → ℝ), 1 < lam ∧ v ≠ 0 ∧ exB *ᵥ v = lam • v :=
  fin_two_exists_eigenvalue_gt (by norm_num [exB_def, Matrix.trace_fin_two, Matrix.det_fin_two])
/-- Bound `ω < 9 / 50` for the numerical example (`ω ≈ 0.1726`). -/
theorem ex_matOmega_lt : matOmega exB exA exChiMax < 9 / 50 := by
  have hA₀ : matL2Norm (exA - (-9 / 10 : ℝ) • 1) ≤ 211 / 100 := by
    rw [show exA - (-9 / 10 : ℝ) • 1 = !![21 / 10, 1 / 10; 1 / 10, -21 / 10] by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [exA_def]]
    exact mat2_l2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hC₁ : matL2Norm (matNestedCommutator exB exA 1) ≤ 551 / 1000 := by
    rw [show matNestedCommutator exB exA 1 = !![1 / 50, -11 / 20; -29 / 100, -1 / 50] by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [matNestedCommutator_succ, exA_def, exB_def, Matrix.mul_apply, Fin.sum_univ_two]]
    exact mat2_l2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact (matOmega_le_of_shift exB exA (by norm_num [exChiMax_def]) hA₀ hC₁
    (by norm_num [exChiMax_def])).trans_lt (by norm_num [exChiMax_def])
private lemma exp_tail10_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : matL2Norm M ≤ 22 / 10) :
    matL2Norm (NormedSpace.exp M - ∑ m ∈ Finset.range 10, (m.factorial⁻¹ : ℝ) • M ^ m) ≤
      ((22 / 10 : ℝ) ^ 10 / ((10 : ℕ).factorial : ℝ)) * (50 / 39) := by
  set a := toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M
  have hfac (m : ℕ) : ((10 : ℕ).factorial : ℝ) * (10 : ℝ) ^ m ≤ ((m + 10).factorial : ℝ) := by
    induction m with | zero => simp | succ m ih =>
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      rw [show m + 1 + 10 = (m + 10) + 1 by ring, Nat.factorial_succ (m + 10), pow_succ]
      push_cast; nlinarith
  have hg : HasSum (fun m : ℕ ↦ ((22 / 10 : ℝ) ^ 10 / ((10 : ℕ).factorial : ℝ)) *
      (11 / 50 : ℝ) ^ m) (((22 / 10 : ℝ) ^ 10 / ((10 : ℕ).factorial : ℝ)) * (50 / 39)) := by
    convert (hasSum_geometric_of_lt_one (r := (11 / 50 : ℝ)) (by norm_num) (by norm_num)).mul_left
      ((22 / 10 : ℝ) ^ 10 / ((10 : ℕ).factorial : ℝ)) using 1; norm_num
  have hs := NormedSpace.expSeries_summable' (𝕂 := ℝ) a
  have hsm := (summable_nat_add_iff 10).mpr (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) a)
  rw [matL2Norm_def, map_sub, toEuclideanCLM_map_exp, congrFun (NormedSpace.exp_eq_tsum ℝ) a,
    map_sum]; simp only [map_smul, map_pow]; rw [← hs.sum_add_tsum_nat_add 10, add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm hsm).trans ((hsm.tsum_le_tsum (fun m ↦ ?_) hg.summable).trans_eq
    hg.tsum_eq)
  rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
  refine (mul_le_mul (inv_anti₀ (by positivity) (hfac m)) ((norm_pow_le' _ (by positivity)).trans
    (pow_le_pow_left₀ (norm_nonneg _) hM _)) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [pow_add, mul_inv, mul_comm ((10 : ℕ).factorial : ℝ)⁻¹, ← inv_pow,
    show (11 / 50 : ℝ) = (10 : ℝ)⁻¹ * (22 / 10) by norm_num, mul_pow]; ring
private lemma ex_exp_approx :
    matL2Norm (NormedSpace.exp exA -
      !![332637 / 100000, 7797 / 100000; 7797 / 100000, (5163 / 100000 : ℝ)]) ≤ 1 / 500 := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := !![21 / 10, 1 / 10; 1 / 10, -21 / 10]
  let E₀ : Matrix (Fin 2) (Fin 2) ℝ := (1689 / 1000 : ℝ) • 1 + (7797 / 10000 : ℝ) • A₀
  rw [show !![332637 / 100000, 7797 / 100000; 7797 / 100000, (5163 / 100000 : ℝ)] = E₀ by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [E₀, A₀]]
  have hbA₀ : matL2Norm A₀ ≤ 22 / 10 :=
    mat2_l2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hex : NormedSpace.exp exA = Real.exp (-9 / 10) • NormedSpace.exp A₀ := by
    rw [show exA = (-9 / 10 : ℝ) • 1 + A₀ by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [exA_def, A₀], exp_add_smul_one]
  have hA₀2 : A₀ ^ 2 = (442 / 100 : ℝ) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A₀, sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hpow2 (k : ℕ) : A₀ ^ (2 * k) = (442 / 100 : ℝ) ^ k • 1 := by
    induction k with | zero => simp | succ k ih =>
      rw [mul_add, mul_one, pow_add, ih, smul_mul_assoc, one_mul, hA₀2, smul_smul, ← pow_succ]
  have hsplit (M : ℕ) (g : ℕ → Matrix (Fin 2) (Fin 2) ℝ) :
      ∑ m ∈ Finset.range (2 * M), g m = ∑ k ∈ Finset.range M, (g (2 * k) + g (2 * k + 1)) := by
    induction M with | zero => simp | succ M ih =>
      rw [mul_add, mul_one, Finset.sum_range_add, ih, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
  have hf : (3 : ℕ).factorial = 6 ∧ (4 : ℕ).factorial = 24 ∧ (5 : ℕ).factorial = 120 ∧
      (6 : ℕ).factorial = 720 ∧ (7 : ℕ).factorial = 5040 ∧ (8 : ℕ).factorial = 40320 ∧
      (9 : ℕ).factorial = 362880 ∧ (10 : ℕ).factorial = 3628800 := by decide
  set ce : ℝ := ∑ k ∈ Finset.range 5, ((2 * k).factorial⁻¹ : ℝ) * (442 / 100) ^ k
  set co : ℝ := ∑ k ∈ Finset.range 5, ((2 * k + 1).factorial⁻¹ : ℝ) * (442 / 100) ^ k
  have hS : ∑ m ∈ Finset.range 10, (m.factorial⁻¹ : ℝ) • A₀ ^ m = ce • 1 + co • A₀ := by
    rw [show (10 : ℕ) = 2 * 5 by rfl, hsplit, Finset.sum_add_distrib]
    simp only [ce, co, Finset.sum_smul]; congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_
    · rw [hpow2, smul_smul]
    · rw [pow_succ, hpow2, smul_mul_assoc, one_mul, smul_smul]
  have hrem : matL2Norm (NormedSpace.exp A₀ - (ce • 1 + co • A₀)) ≤ 1 / 1000 := by
    rw [← hS]; refine (exp_tail10_le hbA₀).trans ?_; rw [hf.2.2.2.2.2.2.2]; norm_num
  set e := Real.exp (-9 / 10)
  have he09 :
      (245949 : ℝ) / 100000 ≤ Real.exp (9 / 10) ∧ Real.exp (9 / 10) ≤ 245961 / 100000 :=
    ⟨(by norm_num [Finset.sum_range_succ, Nat.factorial_zero, Nat.factorial_one,
          Nat.factorial_two, hf] :
        (245949 : ℝ) / 100000 ≤ ∑ m ∈ Finset.range 7, (9 / 10 : ℝ) ^ m / (m.factorial : ℝ)).trans
      (Real.sum_le_exp_of_nonneg (by norm_num) 7),
     (Real.exp_bound' (by norm_num) (by norm_num) (n := 7) (by norm_num)).trans
      (by norm_num [Finset.sum_range_succ, Nat.factorial_zero, Nat.factorial_one,
        Nat.factorial_two, hf])⟩
  have he_inv : (40656 : ℝ) / 100000 ≤ e ∧ e ≤ 40659 / 100000 := by
    rw [show e = (Real.exp (9 / 10))⁻¹ by simp [e, ← Real.exp_neg]; ring_nf]
    exact ⟨(by norm_num : (40656 : ℝ) / 100000 ≤ (245961 / 100000 : ℝ)⁻¹).trans
      (inv_anti₀ (by positivity) he09.2), (inv_anti₀ (by positivity) he09.1).trans (by norm_num)⟩
  have hce : (415341 : ℝ) / 100000 ≤ ce ∧ ce ≤ 415342 / 100000 := by
    norm_num [ce, Finset.sum_range_succ, Nat.factorial_zero, Nat.factorial_one,
      Nat.factorial_two, hf]
  have hco : (191765 : ℝ) / 100000 ≤ co ∧ co ≤ 191766 / 100000 := by
    norm_num [co, Finset.sum_range_succ, Nat.factorial_zero, Nat.factorial_one,
      Nat.factorial_two, hf]
  rw [hex, show e • NormedSpace.exp A₀ - E₀ = e • (NormedSpace.exp A₀ - (ce • 1 + co • A₀)) +
      ((e * ce - 1689 / 1000) • 1 + (e * co - 7797 / 10000) • A₀) by
    simp only [E₀, smul_add, smul_sub, smul_smul, sub_smul]; abel]
  have h1 : matL2Norm (e • (NormedSpace.exp A₀ - (ce • 1 + co • A₀))) ≤ 40659 / 100000000 := by
    rw [matL2Norm_smul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul he_inv.2 hrem (matL2Norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have h2 : matL2Norm ((e * ce - 1689 / 1000) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≤ 4 / 10000 := by
    rw [matL2Norm_smul]; exact (mul_le_mul (abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
      matL2Norm_one_le (matL2Norm_nonneg _) (by norm_num)).trans_eq (mul_one _)
  have h3 : matL2Norm ((e * co - 7797 / 10000) • A₀) ≤ (1 / 10000) * (22 / 10) := by
    rw [matL2Norm_smul]
    exact mul_le_mul (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) hbA₀
      (matL2Norm_nonneg _) (by norm_num)
  linarith [matL2Norm_add_le (e • (NormedSpace.exp A₀ - (ce • 1 + co • A₀)))
      ((e * ce - 1689 / 1000) • 1 + (e * co - 7797 / 10000) • A₀),
    matL2Norm_add_le ((e * ce - 1689 / 1000) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      ((e * co - 7797 / 10000) • A₀)]
/-- The numerical example satisfies `repairedMIneq`. -/
theorem ex_repairedMIneq :
    repairedMIneq exA exB exP₀ exEll exMu exTheta (matOmega exB exA exChiMax) := by
  set ω := matOmega exB exA exChiMax
  have hω_nn : 0 ≤ ω := matOmega_nonneg exB exA (by norm_num [exChiMax_def])
  have hω_lt : ω < 9 / 50 := ex_matOmega_lt
  have hB_bnd : matL2Norm (exBᵀ * exP₀) ≤ 151 / 100 := by
    rw [show exBᵀ * exP₀ = !![1 / 5, -1 / 10; 1 / 10, 3 / 2] by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [exB_def, exP₀_def]]
    exact mat2_l2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP_bnd : matL2Norm exP₀ ≤ 1 := by simpa [exP₀_def] using matL2Norm_one_le (n := 2)
  have hα : 2 * ω * matL2Norm (exBᵀ * exP₀) + ω ^ 2 * matL2Norm exP₀ ≤ 58 / 100 := by
    have : ω ^ 2 ≤ (9 / 50 : ℝ) ^ 2 := by nlinarith
    nlinarith [matL2Norm_nonneg (exBᵀ * exP₀), matL2Norm_nonneg exP₀]
  have h_e2 : Real.exp (-2 * Real.pi ^ 2 * exMu ^ 2 * exTheta / exEll ^ 2) ≤ 136 / 1000 := by
    simpa [exEll_def, exMu_def, exTheta_def] using exp_neg_two_le
  let E₀ : Matrix (Fin 2) (Fin 2) ℝ :=
    !![332637 / 100000, 7797 / 100000; 7797 / 100000, 5163 / 100000]
  have hE₀ : matL2Norm E₀ ≤ 7 / 2 :=
    mat2_l2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hM_eq : exBᵀ * exP₀ * exB + (58 / 100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      !![63 / 100, -13 / 100; -13 / 100, 71 / 25] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [exB_def, exP₀_def, Matrix.mul_apply, Fin.sum_univ_two]
  have hR : matL2Norm (exBᵀ * exP₀ * exB + (58 / 100 : ℝ) • 1) ≤ 3 :=
    hM_eq ▸ mat2_l2_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hH : (exP₀ - (136 / 1000 : ℝ) • (E₀ᵀ * (exBᵀ * exP₀ * exB + (58 / 100 : ℝ) • 1) * E₀) -
      (1 / 100 : ℝ) • 1).PosDef := by
    rw [show exP₀ - (136 / 1000 : ℝ) • (E₀ᵀ * (exBᵀ * exP₀ * exB + (58 / 100 : ℝ) • 1) * E₀) -
        (1 / 100 : ℝ) • 1 = !![6099511324887 / 125000000000000, -2579087979387 / 125000000000000;
          -2579087979387 / 125000000000000, 123573985670691 / 125000000000000] by
      rw [hM_eq]; ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [exP₀_def, E₀, Matrix.mul_apply, Fin.sum_univ_two]]
    exact mat2_posDef (by norm_num) (by norm_num)
  rw [repairedMIneq_iff, exTheta_def, one_smul, one_smul, Matrix.exp_transpose]
  exact fin_two_posDef_sub_quad_of_approx
    (by simpa [exP₀_def] using Matrix.PosDef.one (n := Fin 2) (R := ℝ))
    (Real.exp_pos _).le h_e2 (by norm_num) hα ex_exp_approx hE₀ hR (by norm_num) hH
end NumericalExample
end Papers.arxiv_2308_05615
end
