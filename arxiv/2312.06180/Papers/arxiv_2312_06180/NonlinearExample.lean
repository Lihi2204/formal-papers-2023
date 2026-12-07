module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Yin, Bayu Jayawardhana, Stephan Trenn,
   "Contraction analysis of time-varying DAE systems via auxiliary ODE systems",
   arXiv:2312.06180 (v1), https://arxiv.org/abs/2312.06180. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06180.Preliminaries

import Papers.arxiv_2312_06180.MatrixMeasure

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Contractivity of a Nonlinear Time-Varying DAE System (Example IV.1)

Formalizes Section IV-A Example IV.1 (lines 923–978) of Yin, Jayawardhana, and Trenn
(*Contraction analysis of time-varying DAE systems
via auxiliary ODE systems*, arXiv:2312.06180v1), including:
1. The displayed $\gamma = 0, M = I_3$ matrix `exam1JM` and its $\mu_1 < -1/2$ bound
   (`lpLogNorm_one_exam1JM_lt_neg_half`).
2. The true $\gamma = 0, M = I_3$ auxiliary Jacobian discrepancy at $t = \pi/2$
   (`ex1DAE_auxiliaryBlockC_zero_eq`, `ex1DAE_weightedJacobian_lpLogNorm_one_at_pi_div_two`,
   `ex1DAE_exists_admissible_lpLogNorm_one_pos`, `ex1DAE_weightedJacobian_three_three_eq`,
   `ex1DAE_weightedJacobian_three_three_at_pi_div_two_ne`).
3. Repaired proof of global $\ell^1$ contraction (`isContracting_ex1DAE`) for all
   $t_0 \in \mathbb{R}$.
-/

public section

namespace Papers.arxiv_2312_06180

open Filter Function MeasureTheory Matrix Set
open scoped ENNReal InnerProductSpace NNReal Topology

private lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma toMatrix'_fderiv_eq {n m : ℕ} {F : (Fin n → ℝ) → (Fin m → ℝ)} {x : Fin n → ℝ}
    {M : Matrix (Fin m) (Fin n) ℝ}
    (hF : ∀ i : Fin m,
      HasFDerivAt (fun y ↦ F y i)
        (∑ j : Fin n, M i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) x) :
    LinearMap.toMatrix' (fderiv ℝ F x).toLinearMap = M := by
  rw [(hasFDerivAt_pi.mpr hF).fderiv]
  ext i k; simp [LinearMap.toMatrix'_apply, Pi.single_apply]

private lemma hasFDerivAt_comp_proj {n : ℕ} {φ : ℝ → ℝ} {dφ : ℝ}
    {x : Fin n → ℝ} (j : Fin n) (hφ : HasDerivAt φ dφ (x j)) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ φ (y j))
      (dφ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) x := by
  have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).hasFDerivAt (x := x)
  exact (hφ.comp_hasFDerivAt x hproj).congr_fderiv (by ext; simp)

private lemma hasFDerivAt_fin1 {g : (Fin 1 → ℝ) → ℝ} {φ : ℝ → ℝ} {d : ℝ} {x : Fin 1 → ℝ}
    (hg : ∀ y, g y = φ (y 0)) (hφ : HasDerivAt φ d (x 0)) :
    HasFDerivAt g
      (∑ j : Fin 1, d • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) j) x := by
  rw [funext hg]
  exact (hasFDerivAt_comp_proj 0 hφ).congr_fderiv (by ext; simp)

private lemma hasFDerivAt_affine_fin2 {g : (Fin 2 → ℝ) → ℝ} {a b c : ℝ} {x : Fin 2 → ℝ}
    (hg : ∀ y, g y = a * y 0 + b * y 1 + c) :
    HasFDerivAt g
      (∑ j : Fin 2,
        (if j = 0 then a else b) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j) x := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [funext hg]
  have h0 := hasFDerivAt_comp_proj (0 : Fin 2)
    (((hasDerivAt_id' (x 0)).const_mul a).congr_deriv (mul_one a))
  have h1 := hasFDerivAt_comp_proj (1 : Fin 2)
    (((hasDerivAt_id' (x 1)).const_mul b).congr_deriv (mul_one b))
  exact ((h0.fun_add h1).fun_add (hasFDerivAt_const c x)).congr_fderiv
    (by ext v; simp [Fin.sum_univ_two, h10])

private lemma inv_matrix_fin_one {c : ℝ} (hc : c ≠ 0) :
    (Matrix.of fun _ _ : Fin 1 ↦ c)⁻¹ = Matrix.of fun _ _ ↦ c⁻¹ := by
  apply Matrix.inv_eq_right_inv
  ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [Matrix.mul_apply, mul_inv_cancel₀ hc]

private lemma inv_one_matrix {I : Type*} [Fintype I] [DecidableEq I] :
    (1 : Matrix I I ℝ)⁻¹ = 1 := by
  exact Matrix.inv_eq_right_inv (mul_one (1 : Matrix I I ℝ))


/-- The displayed $3 \times 3$ auxiliary Jacobian matrix $J_M(t)$ at $M = I_3$. -/
noncomputable def exam1JM (t z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then -4 else if j = 1 then 0 else (1 / 2 : ℝ) * Real.sin z)
    else if i = 1 then
      if j = 0 then 4 / (3 + Real.sin t)
      else if j = 1 then -(3 + Real.cos t) / (3 + Real.sin t) else 0
    else (if j = 0 then 0 else if j = 1 then 0 else -4 / (3 + (1 / 2 : ℝ) * Real.cos z))

/-- Definitional unfolding of `exam1JM`. -/
theorem exam1JM_def (t z : ℝ) :
    exam1JM t z =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then -4 else if j = 1 then 0 else (1 / 2 : ℝ) * Real.sin z)
        else if i = 1 then
          if j = 0 then 4 / (3 + Real.sin t)
          else if j = 1 then -(3 + Real.cos t) / (3 + Real.sin t) else 0
        else (if j = 0 then 0 else if j = 1 then 0 else -4 / (3 + (1 / 2 : ℝ) * Real.cos z)) := by
  rfl

@[simp, grind =]
theorem exam1JM_apply (t z : ℝ) (i j : Fin 3) :
    exam1JM t z i j =
      if i = 0 then (if j = 0 then -4 else if j = 1 then 0 else (1 / 2 : ℝ) * Real.sin z)
      else if i = 1 then
        if j = 0 then 4 / (3 + Real.sin t)
        else if j = 1 then -(3 + Real.cos t) / (3 + Real.sin t) else 0
      else (if j = 0 then 0 else if j = 1 then 0 else -4 / (3 + (1 / 2 : ℝ) * Real.cos z)) := by
  rfl

/-- Column $0$ logarithmic norm sum of `exam1JM` is bounded above by $-2 < -1/2$. -/
theorem exam1JM_colSum_zero_lt_neg_half (t z : ℝ) :
    exam1JM t z 0 0 + |exam1JM t z 1 0| + |exam1JM t z 2 0| < -(1 / 2 : ℝ) := by
  have hpos : 0 < 3 + Real.sin t := by linarith [Real.neg_one_le_sin t]
  have hge2 : (2 : ℝ) ≤ 3 + Real.sin t := by linarith [Real.neg_one_le_sin t]
  have hdiv_pos : 0 < 4 / (3 + Real.sin t) := div_pos (by norm_num) hpos
  have hdiv_le : 4 / (3 + Real.sin t) ≤ 2 := by rw [div_le_iff₀ hpos]; linarith
  simp only [exam1JM_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    abs_of_pos hdiv_pos, abs_zero, add_zero]
  linarith

/-- Column $1$ logarithmic norm sum of `exam1JM` satisfies
$-\frac{3 + \cos t}{3 + \sin t} < -\frac{1}{2}$ for all $t \in \mathbb{R}$. -/
theorem exam1JM_colSum_one_lt_neg_half (t z : ℝ) :
    exam1JM t z 1 1 + |exam1JM t z 0 1| + |exam1JM t z 2 1| < -(1 / 2 : ℝ) := by
  have hpos : 0 < 3 + Real.sin t := by linarith [Real.neg_one_le_sin t]
  simp only [exam1JM_apply, Fin.isValue, one_ne_zero, ↓reduceIte,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, abs_zero, add_zero]
  rw [div_lt_iff₀ hpos]
  nlinarith [Real.sin_le_one t, Real.neg_one_le_cos t, Real.sin_sq_add_cos_sq t]

/-- Column $2$ logarithmic norm sum of `exam1JM` is bounded above by
$-8/7 + 1/2 = -9/14 < -1/2$. -/
theorem exam1JM_colSum_two_lt_neg_half (t z : ℝ) :
    exam1JM t z 2 2 + |exam1JM t z 0 2| + |exam1JM t z 1 2| < -(1 / 2 : ℝ) := by
  have hpos : 0 < 3 + (1 / 2 : ℝ) * Real.cos z := by linarith [Real.neg_one_le_cos z]
  have hle : 3 + (1 / 2 : ℝ) * Real.cos z ≤ 7 / 2 := by linarith [Real.cos_le_one z]
  have hdiv : -4 / (3 + (1 / 2 : ℝ) * Real.cos z) ≤ -(8 / 7 : ℝ) := by
    rw [div_le_iff₀ hpos]; linarith
  have hsin : |(1 / 2 : ℝ) * Real.sin z| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [Real.abs_sin_le_one z]
  simp only [exam1JM_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, abs_zero, add_zero]
  linarith

/-- **Uniform $1$-norm matrix measure bound**: $\mu_1(\mathrm{exam1JM}(t, z)) < -1/2$ for all
$t, z \in \mathbb{R}$. -/
theorem lpLogNorm_one_exam1JM_lt_neg_half (t z : ℝ) :
    Matrix.lpLogNorm 1 (exam1JM t z) < -(1 / 2 : ℝ) := by
  rw [lpLogNorm_one_lt_iff]
  intro j
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ j)]
  fin_cases j
  · simp only [Fin.sum_univ_three, Fin.zero_eta, Fin.isValue]
    linarith [exam1JM_colSum_zero_lt_neg_half t z]
  · simp only [Fin.sum_univ_three, Fin.mk_one, Fin.isValue]
    linarith [exam1JM_colSum_one_lt_neg_half t z]
  · simp only [Fin.sum_univ_three, Fin.reduceFinMk, Fin.isValue]
    linarith [exam1JM_colSum_two_lt_neg_half t z]

/-! ### 2. True auxiliary Jacobian discrepancy at $\gamma = 0, M = I_3$ -/

/-- The nonlinear time-varying index-1 DAE system. -/
noncomputable def ex1DAE : TimeVaryingDAE (Fin 2) (Fin 1) where
  f t w z i :=
    if i = 0 then -4 * w 0 - (1 / 2 : ℝ) * Real.cos (z 0)
    else 4 / (3 + Real.sin t) * w 0 - (3 + Real.cos t) / (3 + Real.sin t) * w 1 -
      4 / (3 + Real.sin t)
  g t w z _ := 4 * z 0 + (1 / 2 : ℝ) * Real.sin (z 0) + w 0 + (3 + Real.sin t) * w 1

/-- Definitional unfolding of `ex1DAE`. -/
theorem ex1DAE_def :
    ex1DAE =
      { f := fun t w z i ↦
          if i = 0 then -4 * w 0 - (1 / 2 : ℝ) * Real.cos (z 0)
          else 4 / (3 + Real.sin t) * w 0 - (3 + Real.cos t) / (3 + Real.sin t) * w 1 -
            4 / (3 + Real.sin t)
        g := fun t w z _ ↦
          4 * z 0 + (1 / 2 : ℝ) * Real.sin (z 0) + w 0 + (3 + Real.sin t) * w 1 } := by rfl

@[simp, grind =]
theorem ex1DAE_f (t : ℝ) (w : Fin 2 → ℝ) (z : Fin 1 → ℝ) (i : Fin 2) :
    ex1DAE.f t w z i =
      if i = 0 then -4 * w 0 - (1 / 2 : ℝ) * Real.cos (z 0)
      else 4 / (3 + Real.sin t) * w 0 - (3 + Real.cos t) / (3 + Real.sin t) * w 1 -
        4 / (3 + Real.sin t) := by rfl

@[simp, grind =]
theorem ex1DAE_g (t : ℝ) (w : Fin 2 → ℝ) (z : Fin 1 → ℝ) (i : Fin 1) :
    ex1DAE.g t w z i =
      4 * z 0 + (1 / 2 : ℝ) * Real.sin (z 0) + w 0 + (3 + Real.sin t) * w 1 := by rfl

/-- Both $f$ and $g$ of `ex1DAE` are $C^\infty$ smooth on
$\mathbb{R} \times \mathbb{R}^2 \times \mathbb{R}^1$ (since $3 + \sin t \ge 2 > 0$ everywhere). -/
theorem contDiff_ex1DAE :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun x : ℝ × (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦
        (ex1DAE.f x.1 x.2.1 x.2.2, ex1DAE.g x.1 x.2.1 x.2.2)) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hden : ∀ x : ℝ × (Fin 2 → ℝ) × (Fin 1 → ℝ), 3 + Real.sin x.1 ≠ 0 :=
    fun x ↦ by linarith [Real.neg_one_le_sin x.1]
  refine ContDiff.prodMk (contDiff_pi.mpr fun i ↦ ?_) (contDiff_pi.mpr fun _ ↦ ?_)
  · rcases fin_two_cases i with rfl | rfl
    · simp only [ex1DAE_f, ↓reduceIte]; fun_prop
    · simp only [ex1DAE_f, h10, ↓reduceIte]
      have hdiv : ContDiff ℝ (⊤ : ℕ∞)
          (fun x : ℝ × (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ (3 + Real.sin x.1)⁻¹) :=
        (contDiff_const.add (Real.contDiff_sin.comp contDiff_fst)).inv hden
      simp_rw [div_eq_mul_inv]
      have hw0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ x.2.1 0) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp
          (contDiff_fst.comp contDiff_snd)
      have hw1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ x.2.1 1) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp
          (contDiff_fst.comp contDiff_snd)
      exact (((contDiff_const.mul hdiv).mul hw0).sub
        (((contDiff_const.add (Real.contDiff_cos.comp contDiff_fst)).mul hdiv).mul hw1)).sub
        (contDiff_const.mul hdiv)
  · simp only [ex1DAE_g]; fun_prop

private lemma jacFw_ex1DAE (t : ℝ) (w : Fin 2 → ℝ) (z : Fin 1 → ℝ) :
    ex1DAE.jacFw t w z =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (-4 : ℝ) else 0)
        else if j = 0 then 4 / (3 + Real.sin t) else -(3 + Real.cos t) / (3 + Real.sin t) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [TimeVaryingDAE.jacFw_def]
  refine toMatrix'_fderiv_eq fun i ↦ ?_
  rcases fin_two_cases i with rfl | rfl
  · exact (hasFDerivAt_affine_fin2 (a := -4) (b := 0) (c := -(1 / 2 : ℝ) * Real.cos (z 0))
      fun y ↦ by simp; ring).congr_fderiv (by ext v; simp)
  · exact (hasFDerivAt_affine_fin2 (a := 4 / (3 + Real.sin t))
      (b := -(3 + Real.cos t) / (3 + Real.sin t)) (c := -4 / (3 + Real.sin t))
      fun y ↦ by simp [h10]; ring).congr_fderiv (by ext v; simp [Fin.sum_univ_two, h10])

private lemma jacFz_ex1DAE (t : ℝ) (w : Fin 2 → ℝ) (z : Fin 1 → ℝ) :
    ex1DAE.jacFz t w z =
      Matrix.of fun i _ ↦ if i = 0 then (1 / 2 : ℝ) * Real.sin (z 0) else 0 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [TimeVaryingDAE.jacFz_def]
  refine toMatrix'_fderiv_eq fun i ↦ ?_
  rcases fin_two_cases i with rfl | rfl
  · refine (hasFDerivAt_fin1 (d := (1 / 2 : ℝ) * Real.sin (z 0))
      (φ := fun s ↦ -4 * w 0 - (1 / 2 : ℝ) * Real.cos s)
      (fun y ↦ by simp) ?_).congr_fderiv (by ext; simp)
    exact ((hasDerivAt_const (z 0) (-4 * w 0)).sub
      ((Real.hasDerivAt_cos (z 0)).const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
  · refine (hasFDerivAt_fin1 (d := 0)
      (φ := fun _ ↦ 4 / (3 + Real.sin t) * w 0 - (3 + Real.cos t) / (3 + Real.sin t) * w 1 -
        4 / (3 + Real.sin t))
      (fun y ↦ by simp [h10]) (hasDerivAt_const (z 0) _)).congr_fderiv (by ext; simp [h10])

private lemma jacGw_ex1DAE (t : ℝ) (w : Fin 2 → ℝ) (z : Fin 1 → ℝ) :
    ex1DAE.jacGw t w z =
      Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 3 + Real.sin t := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [TimeVaryingDAE.jacGw_def]
  refine toMatrix'_fderiv_eq fun i ↦ ?_
  rw [Subsingleton.elim i 0]
  exact (hasFDerivAt_affine_fin2 (a := 1) (b := 3 + Real.sin t)
    (c := 4 * z 0 + (1 / 2 : ℝ) * Real.sin (z 0))
    fun y ↦ by simp; ring).congr_fderiv (by ext v; simp [Fin.sum_univ_two, h10])

private lemma jacGz_ex1DAE (t : ℝ) (w : Fin 2 → ℝ) (z : Fin 1 → ℝ) :
    ex1DAE.jacGz t w z = Matrix.of fun _ _ ↦ 4 + (1 / 2 : ℝ) * Real.cos (z 0) := by
  rw [TimeVaryingDAE.jacGz_def]
  refine toMatrix'_fderiv_eq fun i ↦ ?_
  rw [Subsingleton.elim i 0]
  refine hasFDerivAt_fin1 (d := 4 + (1 / 2 : ℝ) * Real.cos (z 0))
    (φ := fun s ↦ 4 * s + (1 / 2 : ℝ) * Real.sin s + w 0 + (3 + Real.sin t) * w 1)
    (fun y ↦ by simp) ?_
  have hlin : HasDerivAt (fun x : ℝ ↦ 4 * x) 4 (z 0) :=
    ((hasDerivAt_id' (z 0)).const_mul 4).congr_deriv (mul_one 4)
  exact (((hlin.add ((Real.hasDerivAt_sin (z 0)).const_mul (1 / 2 : ℝ))).add_const
    (w 0)).add_const ((3 + Real.sin t) * w 1)).congr_deriv (by ring)

/-- `ex1DAE` satisfies the global index-1 condition (`jacGz = 4 + 0.5 cos z ≥ 7/2 > 0`). -/
theorem isIndexOne_ex1DAE : ex1DAE.IsIndexOne := by
  rw [TimeVaryingDAE.isIndexOne_iff]
  intro t _ w z; rw [jacGz_ex1DAE, Matrix.det_fin_one]
  simp only [Matrix.of_apply]
  exact isUnit_iff_ne_zero.mpr (by linarith [Real.neg_one_le_cos (z 0)])

/-- The state $(w_0, z_0) = ([-4\pi, 0]^\top, [\pi])$ is admissible for `ex1DAE` at
$t_0 = \pi / 2$. -/
theorem isAdmissibleInit_ex1DAE_pi_div_two :
    ex1DAE.IsAdmissibleInit (Real.pi / 2)
      (fun i : Fin 2 ↦ if i = 0 then -4 * Real.pi else 0)
      (fun _ : Fin 1 ↦ Real.pi) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [TimeVaryingDAE.isAdmissibleInit_iff]
  ext i; rw [Subsingleton.elim i 0]
  simp only [ex1DAE_g, Pi.zero_apply, ↓reduceIte, h10, Real.sin_pi]; ring

/-- Along any curves $(w, z)$ of `ex1DAE` at $\gamma = 0$, the exact derivative of
$E(t) = \frac{\partial g}{\partial w}(t, w(t), z(t))$ is $dE(t) = \begin{bmatrix} 0 & \cos t
\end{bmatrix}$ and `auxiliaryBlockC E dE A 0 t` equals $\begin{bmatrix} 0 & -3 \end{bmatrix}$ for
all $t \in \mathbb{R}$, so the $(3, 2)$ entry of `auxiliaryODEMatrix` is
$\frac{3}{4 + \frac{1}{2}\cos z(t)_0} > 0$ rather than $0$ (line 961). -/
theorem ex1DAE_auxiliaryBlockC_zero_eq (w : ℝ → Fin 2 → ℝ) (z : ℝ → Fin 1 → ℝ) (t : ℝ) :
    let A := fun s ↦ ex1DAE.jacFw s (w s) (z s)
    let B := fun s ↦ ex1DAE.jacFz s (w s) (z s)
    let E := fun s ↦ ex1DAE.jacGw s (w s) (z s)
    let F := fun s ↦ ex1DAE.jacGz s (w s) (z s)
    let dE : ℝ → Matrix (Fin 1) (Fin 2) ℝ :=
      fun s ↦ Matrix.of fun _ j ↦ if j = 0 then 0 else Real.cos s
    HasDerivAt E (dE t) t ∧
    auxiliaryBlockC E dE A 0 t =
      Matrix.of (fun _ j ↦ if j = 0 then (0 : ℝ) else -3) ∧
    ∀ dF : ℝ → Matrix (Fin 1) (Fin 1) ℝ,
      auxiliaryODEMatrix A B E F dE dF 0 t (Sum.inr 0) (Sum.inl 1) =
        3 / (4 + (1 / 2 : ℝ) * Real.cos (z t 0)) := by
  dsimp only
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hden_pos : 0 < 3 + Real.sin t := by linarith [Real.neg_one_le_sin t]
  have hdE : HasDerivAt (fun s ↦ ex1DAE.jacGw s (w s) (z s))
      (Matrix.of fun _ j ↦ if j = 0 then 0 else Real.cos t) t := by
    have hE_eq : (fun s ↦ ex1DAE.jacGw s (w s) (z s)) =
        fun s ↦ Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 3 + Real.sin s := by
      ext s i j; rw [jacGw_ex1DAE]
    rw [hE_eq]
    refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
    rw [Subsingleton.elim i 0]; rcases fin_two_cases j with rfl | rfl
    · simpa using hasDerivAt_const t (1 : ℝ)
    · simpa [h10] using (Real.hasDerivAt_sin t).const_add 3
  have hC :
      auxiliaryBlockC
        (fun s ↦ ex1DAE.jacGw s (w s) (z s))
        (fun s ↦ Matrix.of fun _ j ↦ if j = 0 then 0 else Real.cos s)
        (fun s ↦ ex1DAE.jacFw s (w s) (z s)) 0 t =
      Matrix.of (fun _ j ↦ if j = 0 then (0 : ℝ) else -3) := by
    rw [auxiliaryBlockC_apply, jacGw_ex1DAE, jacFw_ex1DAE]
    ext i j; rw [Subsingleton.elim i 0]; rcases fin_two_cases j with rfl | rfl
    · simp only [zero_smul, zero_add, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, ↓reduceIte, h10]
      field_simp [hden_pos.ne']; ring
    · simp only [zero_smul, zero_add, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, ↓reduceIte, h10]
      field_simp [hden_pos.ne']; ring
  refine ⟨hdE, hC, fun dF ↦ ?_⟩
  have hF_pos : 0 < 4 + (1 / 2 : ℝ) * Real.cos (z t 0) := by linarith [Real.neg_one_le_cos (z t 0)]
  have hFinv : (ex1DAE.jacGz t (w t) (z t))⁻¹ =
      Matrix.of fun _ _ ↦ (4 + (1 / 2 : ℝ) * Real.cos (z t 0))⁻¹ := by
    rw [jacGz_ex1DAE, inv_matrix_fin_one hF_pos.ne']
  rw [auxiliaryODEMatrix_apply, hC, hFinv]
  simp only [fromBlocks_apply₂₁, Matrix.mul_apply, Fin.sum_univ_one, Matrix.neg_apply,
    Matrix.of_apply, h10, ↓reduceIte]
  ring

/-- Along any curves $(w, z)$ passing through the admissible state
$([-4\pi, 0]^\top, [\pi])$ at $t = \pi/2$ with $z$ differentiable at $\pi/2$, the state is
admissible at $t = \pi/2$, the exact time derivatives of $E$ and $F$ at $t = \pi/2$ satisfy
`HasDerivAt E (dE (π/2)) (π/2)` and `HasDerivAt F 0 (π/2)`, and the true $\gamma = 0, M = I_3$
weighted auxiliary Jacobian has $\ell^1$ matrix measure $\mu_1(J_M(\pi/2)) = 3/28 > 0$ (refuting
$\mu_1(J_M(t)) < -0.5$, line 965). -/
theorem ex1DAE_weightedJacobian_lpLogNorm_one_at_pi_div_two
    {w : ℝ → Fin 2 → ℝ} {z : ℝ → Fin 1 → ℝ}
    (hw : w (Real.pi / 2) = fun i ↦ if i = 0 then -4 * Real.pi else 0)
    (hz : z (Real.pi / 2) = fun _ ↦ Real.pi)
    (hz_diff : DifferentiableAt ℝ z (Real.pi / 2)) :
    let dE : ℝ → Matrix (Fin 1) (Fin 2) ℝ :=
      fun s ↦ Matrix.of fun _ j ↦ if j = 0 then 0 else Real.cos s
    ex1DAE.IsAdmissibleInit (Real.pi / 2) (w (Real.pi / 2)) (z (Real.pi / 2)) ∧
    HasDerivAt (fun s ↦ ex1DAE.jacGw s (w s) (z s)) (dE (Real.pi / 2)) (Real.pi / 2) ∧
    HasDerivAt (fun s ↦ ex1DAE.jacGz s (w s) (z s)) 0 (Real.pi / 2) ∧
    Matrix.lpLogNorm 1 (weightedAuxiliaryJacobian
      (fun s ↦ ex1DAE.jacFw s (w s) (z s)) (fun s ↦ ex1DAE.jacFz s (w s) (z s))
      (fun s ↦ ex1DAE.jacGw s (w s) (z s)) (fun s ↦ ex1DAE.jacGz s (w s) (z s))
      dE 0 0 (fun _ ↦ 1) 0 (Real.pi / 2)) = 3 / 28 := by
  dsimp only
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hadm : ex1DAE.IsAdmissibleInit (Real.pi / 2) (w (Real.pi / 2)) (z (Real.pi / 2)) := by
    rw [hw, hz]; exact isAdmissibleInit_ex1DAE_pi_div_two
  obtain ⟨hdE, hC, _⟩ := ex1DAE_auxiliaryBlockC_zero_eq w z (Real.pi / 2)
  have hz0_pi : z (Real.pi / 2) 0 = Real.pi := congrFun hz 0
  have hdF : HasDerivAt (fun s ↦ ex1DAE.jacGz s (w s) (z s)) 0 (Real.pi / 2) := by
    have hF_eq : (fun s ↦ ex1DAE.jacGz s (w s) (z s)) =
        fun s ↦ Matrix.of fun _ _ : Fin 1 ↦ 4 + (1 / 2 : ℝ) * Real.cos (z s 0) := by
      ext s i j; rw [jacGz_ex1DAE]
    rw [hF_eq]
    refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    have hz0_deriv := hasDerivAt_pi.mp hz_diff.hasDerivAt 0
    simpa using (((hz0_deriv.cos.const_mul (1 / 2 : ℝ)).const_add 4).congr_deriv
      (by rw [hz0_pi, Real.sin_pi]; ring))
  set J₀ := weightedAuxiliaryJacobian
    (fun s ↦ ex1DAE.jacFw s (w s) (z s)) (fun s ↦ ex1DAE.jacFz s (w s) (z s))
    (fun s ↦ ex1DAE.jacGw s (w s) (z s)) (fun s ↦ ex1DAE.jacGz s (w s) (z s))
    (fun s ↦ Matrix.of fun _ j ↦ if j = 0 then 0 else Real.cos s) 0 0 (fun _ ↦ 1) 0 (Real.pi / 2)
  have hFinv_pi : (ex1DAE.jacGz (Real.pi / 2) (w (Real.pi / 2)) (z (Real.pi / 2)))⁻¹ =
      Matrix.of fun _ _ ↦ (2 / 7 : ℝ) := by
    rw [jacGz_ex1DAE, hz0_pi, Real.cos_pi, inv_matrix_fin_one (by norm_num)]; ext; norm_num
  have hJ₀_eq : J₀ =
      Matrix.fromBlocks
        (Matrix.of fun i j : Fin 2 ↦
          if i = 0 then (if j = 0 then (-4 : ℝ) else 0) else (if j = 0 then 1 else -3 / 4))
        0 (Matrix.of fun _ j ↦ if j = 0 then (0 : ℝ) else 6 / 7) 0 := by
    dsimp only [J₀]
    rw [weightedAuxiliaryJacobian_apply, Pi.zero_apply, inv_one_matrix, zero_mul, zero_add,
      one_mul, mul_one, auxiliaryODEMatrix_apply, hFinv_pi, hC, auxiliaryBlockD_apply,
      jacFw_ex1DAE, jacFz_ex1DAE, jacGw_ex1DAE]
    ext (i | i) (j | j)
    · fin_cases i <;> fin_cases j <;>
        simp [Real.sin_pi_div_two, Real.cos_pi_div_two, h10] <;> norm_num
    · fin_cases i <;> rw [Subsingleton.elim j 0] <;> simp [hz0_pi, Real.sin_pi]
    · rw [Subsingleton.elim i 0]; fin_cases j <;> simp [Matrix.mul_apply, h10]; norm_num
    · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp [Matrix.mul_apply, hz0_pi, Real.sin_pi]
  have hcol : ∀ j : Fin 2 ⊕ Fin 1,
      J₀ j j + ∑ i ∈ Finset.univ.erase j, |J₀ i j| =
        J₀ j j + ((∑ i : Fin 2 ⊕ Fin 1, |J₀ i j|) - |J₀ j j|) := fun j ↦ by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ j)]
  refine ⟨hadm, hdE, hdF, le_antisymm ?_ ?_⟩
  · rw [lpLogNorm_one_le_iff]; intro j; rw [hcol j, hJ₀_eq]
    rcases j with (j | j)
    · fin_cases j <;>
        simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one, fromBlocks_apply₁₁,
          fromBlocks_apply₂₁, Matrix.of_apply, ↓reduceIte, h10] <;> norm_num
    · rw [Subsingleton.elim j 0]
      simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one, fromBlocks_apply₁₂,
        fromBlocks_apply₂₂, Matrix.zero_apply]
      norm_num
  · rw [lpLogNorm_one_eq_sup']
    have hle := Finset.le_sup'
      (fun j : Fin 2 ⊕ Fin 1 ↦ J₀ j j + ∑ i ∈ Finset.univ.erase j, |J₀ i j|)
      (Finset.mem_univ (Sum.inl (1 : Fin 2)))
    have hcol1 :
        J₀ (Sum.inl 1) (Sum.inl 1) + ∑ i ∈ Finset.univ.erase (Sum.inl 1), |J₀ i (Sum.inl 1)| =
          3 / 28 := by
      rw [hcol (Sum.inl 1), hJ₀_eq]
      simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one, fromBlocks_apply₁₁,
        fromBlocks_apply₂₁, Matrix.of_apply, ↓reduceIte, h10]
      norm_num
    linarith

/-- Smooth constraint-consistent trajectory witness instantiating
`ex1DAE_weightedJacobian_lpLogNorm_one_at_pi_div_two` at $(t_0, w_0, z_0) =
(\pi/2, [-4\pi, 0]^\top, [\pi])$: there exist $C^\infty$ curves $(w, z)$ satisfying the algebraic
constraint $g(t, w(t), z(t)) = 0$ for all $t \in \mathbb{R}$ and the differential equation
$\dot{w}(\pi/2) = f(\pi/2, w(\pi/2), z(\pi/2))$ at $t_0 = \pi/2$ for which the true
$\gamma = 0, M = I_3$ weighted auxiliary Jacobian has $\mu_1(J_M(\pi/2)) = 3/28 > 0$. -/
theorem ex1DAE_exists_admissible_lpLogNorm_one_pos :
    ∃ (w : ℝ → Fin 2 → ℝ) (z : ℝ → Fin 1 → ℝ) (dE : ℝ → Matrix (Fin 1) (Fin 2) ℝ)
      (dF : ℝ → Matrix (Fin 1) (Fin 1) ℝ),
      (∀ t, ex1DAE.g t (w t) (z t) = 0) ∧
      HasDerivAt w (ex1DAE.f (Real.pi / 2) (w (Real.pi / 2)) (z (Real.pi / 2))) (Real.pi / 2) ∧
      ex1DAE.IsAdmissibleInit (Real.pi / 2) (w (Real.pi / 2)) (z (Real.pi / 2)) ∧
      HasDerivAt (fun s ↦ ex1DAE.jacGw s (w s) (z s)) (dE (Real.pi / 2)) (Real.pi / 2) ∧
      HasDerivAt (fun s ↦ ex1DAE.jacGz s (w s) (z s)) (dF (Real.pi / 2)) (Real.pi / 2) ∧
      Matrix.lpLogNorm 1
        (weightedAuxiliaryJacobian
          (fun s ↦ ex1DAE.jacFw s (w s) (z s))
          (fun s ↦ ex1DAE.jacFz s (w s) (z s))
          (fun s ↦ ex1DAE.jacGw s (w s) (z s))
          (fun s ↦ ex1DAE.jacGz s (w s) (z s))
          dE dF 0 (fun _ ↦ 1) 0 (Real.pi / 2)) = 3 / 28 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let t₀ : ℝ := Real.pi / 2
  let z : ℝ → Fin 1 → ℝ := fun t _ ↦ Real.pi + (t - t₀)
  let w₁ : ℝ → ℝ := fun t ↦ (-4 * Real.pi - 1) * (t - t₀)
  let w : ℝ → Fin 2 → ℝ := fun t i ↦
    if i = 0 then
      -4 * z t 0 - (1 / 2 : ℝ) * Real.sin (z t 0) - (3 + Real.sin t) * w₁ t
    else w₁ t
  have hz_at : z t₀ = fun _ ↦ Real.pi := by ext; simp [z, t₀]
  have hw_at : w t₀ = fun i ↦ if i = 0 then -4 * Real.pi else 0 := by
    ext i; rcases fin_two_cases i with rfl | rfl <;> simp [w, w₁, z, t₀, h10]
  have hg_all : ∀ t, ex1DAE.g t (w t) (z t) = 0 := fun t ↦ by
    ext i; rw [Subsingleton.elim i 0]; simp [w, h10]; ring
  have hw_deriv : HasDerivAt w (ex1DAE.f t₀ (w t₀) (z t₀)) t₀ := by
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    have hlin : HasDerivAt (fun t ↦ t - t₀) 1 t₀ := (hasDerivAt_id' t₀).sub_const t₀
    have hz0 : HasDerivAt (fun t ↦ z t 0) 1 t₀ :=
      ((hasDerivAt_const t₀ Real.pi).add hlin).congr_deriv (zero_add 1)
    have hw1 : HasDerivAt w₁ (-4 * Real.pi - 1) t₀ :=
      (hlin.const_mul (-4 * Real.pi - 1)).congr_deriv (mul_one _)
    rcases fin_two_cases i with rfl | rfl
    · have hfn : (fun t ↦ w t 0) =
          fun t ↦ -4 * z t 0 - (1 / 2 : ℝ) * Real.sin (z t 0) - (3 + Real.sin t) * w₁ t := by
        ext t; simp [w]
      rw [hfn]
      have hd := (((hz0.const_mul (-4 : ℝ)).sub (hz0.sin.const_mul (1 / 2 : ℝ))).sub
        (((Real.hasDerivAt_sin t₀).const_add 3).mul hw1))
      refine hd.congr_deriv ?_
      simp only [hw_at, hz_at, ex1DAE_f, ↓reduceIte, z, w₁, t₀, sub_self, add_zero, mul_zero,
        Real.cos_pi, Real.sin_pi_div_two, Real.cos_pi_div_two]
      ring
    · have hfn : (fun t ↦ w t 1) = w₁ := by ext t; simp [w, h10]
      rw [hfn]
      refine hw1.congr_deriv ?_
      simp only [hw_at, hz_at, ex1DAE_f, h10, ↓reduceIte, t₀, Real.sin_pi_div_two,
        Real.cos_pi_div_two]
      ring
  have hz_diff : DifferentiableAt ℝ z t₀ := by dsimp only [z]; fun_prop
  obtain ⟨hadm, hdE, hdF, hlog⟩ :=
    ex1DAE_weightedJacobian_lpLogNorm_one_at_pi_div_two hw_at hz_at hz_diff
  exact ⟨w, z, fun s ↦ Matrix.of fun _ j ↦ if j = 0 then 0 else Real.cos s, 0,
    hg_all, hw_deriv, hadm, hdE, hdF, hlog⟩

/-- Exact $(3, 3)$ entry of the $\gamma = 0, M = I_3$ weighted auxiliary Jacobian of `ex1DAE`:
for any derivative matrix $dF(t)$, the $(3, 3)$ entry equals
$-\frac{dF(t)_{00} + \frac{1}{2}\sin z(t)_0}{4 + \frac{1}{2}\cos z(t)_0}$, and when
$z(\cdot)_0$ has derivative $dz_0$ at $t$, the exact derivative of $F$ gives
$-\frac{\frac{1}{2}\sin z(t)_0 (1 - dz_0)}{4 + \frac{1}{2}\cos z(t)_0}$ rather than
$-\frac{4}{3 + \frac{1}{2}\cos z(t)_0}$ (line 961). -/
theorem ex1DAE_weightedJacobian_three_three_eq (w : ℝ → Fin 2 → ℝ) (z : ℝ → Fin 1 → ℝ)
    (t : ℝ) :
    let A := fun s ↦ ex1DAE.jacFw s (w s) (z s)
    let B := fun s ↦ ex1DAE.jacFz s (w s) (z s)
    let E := fun s ↦ ex1DAE.jacGw s (w s) (z s)
    let F := fun s ↦ ex1DAE.jacGz s (w s) (z s)
    (∀ (dE : ℝ → Matrix (Fin 1) (Fin 2) ℝ) (dF : ℝ → Matrix (Fin 1) (Fin 1) ℝ),
      weightedAuxiliaryJacobian A B E F dE dF 0 (fun _ ↦ 1) 0 t (Sum.inr 0) (Sum.inr 0) =
        -(dF t 0 0 + (1 / 2 : ℝ) * Real.sin (z t 0)) /
          (4 + (1 / 2 : ℝ) * Real.cos (z t 0))) ∧
    (∀ {dz0 : ℝ}, HasDerivAt (fun s ↦ z s 0) dz0 t →
      let dF_true : ℝ → Matrix (Fin 1) (Fin 1) ℝ :=
        fun _ ↦ Matrix.of fun _ _ ↦ -(1 / 2 : ℝ) * Real.sin (z t 0) * dz0
      HasDerivAt F (dF_true t) t ∧
      ∀ dE : ℝ → Matrix (Fin 1) (Fin 2) ℝ,
        weightedAuxiliaryJacobian A B E F dE dF_true 0 (fun _ ↦ 1) 0 t (Sum.inr 0) (Sum.inr 0) =
          -((1 / 2 : ℝ) * Real.sin (z t 0) * (1 - dz0)) /
            (4 + (1 / 2 : ℝ) * Real.cos (z t 0))) := by
  dsimp only
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hF_pos : 0 < 4 + (1 / 2 : ℝ) * Real.cos (z t 0) := by
    linarith [Real.neg_one_le_cos (z t 0)]
  have hFinv : (ex1DAE.jacGz t (w t) (z t))⁻¹ =
      Matrix.of fun _ _ ↦ (4 + (1 / 2 : ℝ) * Real.cos (z t 0))⁻¹ := by
    rw [jacGz_ex1DAE, inv_matrix_fin_one hF_pos.ne']
  have h33 : ∀ (dE : ℝ → Matrix (Fin 1) (Fin 2) ℝ) (dF : ℝ → Matrix (Fin 1) (Fin 1) ℝ),
      weightedAuxiliaryJacobian
        (fun s ↦ ex1DAE.jacFw s (w s) (z s))
        (fun s ↦ ex1DAE.jacFz s (w s) (z s))
        (fun s ↦ ex1DAE.jacGw s (w s) (z s))
        (fun s ↦ ex1DAE.jacGz s (w s) (z s))
        dE dF 0 (fun _ ↦ 1) 0 t (Sum.inr 0) (Sum.inr 0) =
      -(dF t 0 0 + (1 / 2 : ℝ) * Real.sin (z t 0)) /
        (4 + (1 / 2 : ℝ) * Real.cos (z t 0)) := by
    intro dE dF
    rw [weightedAuxiliaryJacobian_apply, Pi.zero_apply, inv_one_matrix, zero_mul, zero_add,
      one_mul, mul_one, auxiliaryODEMatrix_apply, hFinv, auxiliaryBlockD_apply,
      jacGz_ex1DAE, jacGw_ex1DAE, jacFz_ex1DAE]
    simp only [fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.mul_apply, Matrix.add_apply,
      zero_smul, zero_add, Matrix.of_apply, Fin.sum_univ_one, Fin.sum_univ_two, h10, ↓reduceIte]
    ring
  refine ⟨h33, fun {dz0} hdz ↦ ?_⟩
  have hF_eq : (fun s ↦ ex1DAE.jacGz s (w s) (z s)) =
      fun s ↦ Matrix.of fun _ _ : Fin 1 ↦ 4 + (1 / 2 : ℝ) * Real.cos (z s 0) := by
    ext s i j; rw [jacGz_ex1DAE]
  have hdF : HasDerivAt (fun s ↦ ex1DAE.jacGz s (w s) (z s))
      (Matrix.of fun _ _ ↦ -(1 / 2 : ℝ) * Real.sin (z t 0) * dz0) t := by
    rw [hF_eq]
    refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simpa using ((hdz.cos.const_mul (1 / 2 : ℝ)).const_add 4).congr_deriv (by ring)
  refine ⟨hdF, fun dE ↦ ?_⟩
  rw [h33]
  simp only [Matrix.of_apply]
  ring

/-- At the admissible point $(t_0, w_0, z_0) = (\pi/2, [-4\pi, 0]^\top, [\pi])$ with
differentiable $z$, the true $(3, 3)$ entry of the $\gamma = 0, M = I_3$ weighted auxiliary
Jacobian equals $0$, whereas `exam1JM (π/2) π 2 2 = -8/5 ≠ 0`. -/
theorem ex1DAE_weightedJacobian_three_three_at_pi_div_two_ne
    {w : ℝ → Fin 2 → ℝ} {z : ℝ → Fin 1 → ℝ}
    (hz : z (Real.pi / 2) = fun _ ↦ Real.pi)
    (hz_diff : DifferentiableAt ℝ z (Real.pi / 2)) :
    let J := weightedAuxiliaryJacobian
      (fun s ↦ ex1DAE.jacFw s (w s) (z s))
      (fun s ↦ ex1DAE.jacFz s (w s) (z s))
      (fun s ↦ ex1DAE.jacGw s (w s) (z s))
      (fun s ↦ ex1DAE.jacGz s (w s) (z s))
      (fun s ↦ Matrix.of fun _ j ↦ if j = 0 then 0 else Real.cos s)
      0 0 (fun _ ↦ 1) 0 (Real.pi / 2) (Sum.inr 0) (Sum.inr 0)
    HasDerivAt (fun s ↦ ex1DAE.jacGz s (w s) (z s)) 0 (Real.pi / 2) ∧
    J = 0 ∧
    exam1JM (Real.pi / 2) Real.pi 2 2 = -8 / 5 ∧
    J ≠ exam1JM (Real.pi / 2) Real.pi 2 2 := by
  dsimp only
  have hdz0 := hasDerivAt_pi.mp hz_diff.hasDerivAt 0
  have hz0_pi : z (Real.pi / 2) 0 = Real.pi := congrFun hz 0
  obtain ⟨_, hd⟩ := ex1DAE_weightedJacobian_three_three_eq w z (Real.pi / 2)
  obtain ⟨hdF, h33⟩ := hd hdz0
  have hzero : (Matrix.of fun _ _ : Fin 1 ↦
      -(1 / 2 : ℝ) * Real.sin (z (Real.pi / 2) 0) * deriv z (Real.pi / 2) 0) = 0 := by
    ext i j; simp [hz0_pi, Real.sin_pi]
  have hdF_zero : HasDerivAt (fun s ↦ ex1DAE.jacGz s (w s) (z s)) 0 (Real.pi / 2) := by
    rw [hzero] at hdF; exact hdF
  have htrue : weightedAuxiliaryJacobian
      (fun s ↦ ex1DAE.jacFw s (w s) (z s))
      (fun s ↦ ex1DAE.jacFz s (w s) (z s))
      (fun s ↦ ex1DAE.jacGw s (w s) (z s))
      (fun s ↦ ex1DAE.jacGz s (w s) (z s))
      (fun s ↦ Matrix.of fun _ j ↦ if j = 0 then 0 else Real.cos s)
      0 0 (fun _ ↦ 1) 0 (Real.pi / 2) (Sum.inr 0) (Sum.inr 0) = 0 := by
    have hfun_zero : (fun _ : ℝ ↦ Matrix.of fun _ _ : Fin 1 ↦
        -(1 / 2 : ℝ) * Real.sin (z (Real.pi / 2) 0) * deriv z (Real.pi / 2) 0) =
        (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) := funext fun _ ↦ hzero
    have hspec := h33 (fun s ↦ Matrix.of fun _ j ↦ if j = 0 then 0 else Real.cos s)
    rw [hfun_zero] at hspec
    rw [hspec, hz0_pi, Real.sin_pi]
    ring
  have hdisp : exam1JM (Real.pi / 2) Real.pi 2 2 = -8 / 5 := by
    simp only [exam1JM_apply, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      ↓reduceIte, Real.cos_pi]
    norm_num
  exact ⟨hdF_zero, htrue, hdisp, by rw [htrue, hdisp]; norm_num⟩

/-! ### 3. Repaired global $\ell^1$ contraction proof for `ex1DAE` -/

private noncomputable def ex1Phi (x : ℝ) : ℝ := 4 * x + (1 / 2 : ℝ) * Real.sin x

private lemma hasDerivAt_ex1Phi (x : ℝ) :
    HasDerivAt ex1Phi (4 + (1 / 2 : ℝ) * Real.cos x) x := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 4 * s) 4 x :=
    ((hasDerivAt_id' x).const_mul 4).congr_deriv (mul_one 4)
  exact hlin.add ((Real.hasDerivAt_sin x).const_mul (1 / 2 : ℝ))

private lemma ex1Phi_biLipschitz (a b : ℝ) :
    (7 / 2 : ℝ) * |a - b| ≤ |ex1Phi a - ex1Phi b| := by
  wlog hab : a ≤ b generalizing a b
  · have h := this b a (le_of_not_ge hab)
    rwa [abs_sub_comm a b, abs_sub_comm (ex1Phi a) (ex1Phi b)]
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hcont : ContinuousOn ex1Phi (Icc a b) := fun s _ ↦
      (hasDerivAt_ex1Phi s).continuousAt.continuousWithinAt
    have hdiff : ∀ s ∈ Ioo a b, HasDerivAt ex1Phi (4 + (1 / 2 : ℝ) * Real.cos s) s :=
      fun s _ ↦ hasDerivAt_ex1Phi s
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope ex1Phi
      (fun s ↦ 4 + (1 / 2 : ℝ) * Real.cos s) hlt hcont hdiff
    have hba : 0 < b - a := sub_pos.mpr hlt
    have hslope : ex1Phi b - ex1Phi a = (4 + (1 / 2 : ℝ) * Real.cos c) * (b - a) := by
      exact (div_eq_iff hba.ne').mp hc.symm
    have hge : (7 / 2 : ℝ) ≤ 4 + (1 / 2 : ℝ) * Real.cos c := by
      linarith [Real.neg_one_le_cos c]
    have hmul : (7 / 2 : ℝ) * (b - a) ≤ ex1Phi b - ex1Phi a := by
      rw [hslope]; exact mul_le_mul_of_nonneg_right hge hba.le
    rw [abs_sub_comm a b, abs_sub_comm (ex1Phi a) (ex1Phi b), abs_of_nonneg hba.le,
      abs_of_nonneg (by linarith : 0 ≤ ex1Phi b - ex1Phi a)]
    exact hmul

private lemma ex1DAE_alg_diff_le (t : ℝ) (w₁ w₂ : Fin 2 → ℝ) (z₁ z₂ : Fin 1 → ℝ)
    (hg₁ : ex1DAE.g t w₁ z₁ = 0) (hg₂ : ex1DAE.g t w₂ z₂ = 0) :
    |z₁ 0 - z₂ 0| ≤ (8 / 7 : ℝ) * ‖WithLp.toLp 1 (w₁ - w₂)‖ := by
  have h1 : ex1Phi (z₁ 0) = -(w₁ 0 + (3 + Real.sin t) * w₁ 1) := by
    have hg := congrFun hg₁ 0
    simp only [ex1DAE_g, Pi.zero_apply] at hg
    dsimp only [ex1Phi]; linarith
  have h2 : ex1Phi (z₂ 0) = -(w₂ 0 + (3 + Real.sin t) * w₂ 1) := by
    have hg := congrFun hg₂ 0
    simp only [ex1DAE_g, Pi.zero_apply] at hg
    dsimp only [ex1Phi]; linarith
  have hdiff : |ex1Phi (z₁ 0) - ex1Phi (z₂ 0)| =
      |(w₁ 0 - w₂ 0) + (3 + Real.sin t) * (w₁ 1 - w₂ 1)| := by
    rw [h1, h2, ← abs_neg]; congr 1; ring
  have hsin_nn : 0 ≤ 3 + Real.sin t := by linarith [Real.neg_one_le_sin t]
  have hsin_le : 3 + Real.sin t ≤ 4 := by linarith [Real.sin_le_one t]
  have hnorm1 : ‖WithLp.toLp 1 (w₁ - w₂)‖ = |w₁ 0 - w₂ 0| + |w₁ 1 - w₂ 1| := by
    rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal), Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  have htri : |(w₁ 0 - w₂ 0) + (3 + Real.sin t) * (w₁ 1 - w₂ 1)| ≤
      4 * ‖WithLp.toLp 1 (w₁ - w₂)‖ := by
    calc |(w₁ 0 - w₂ 0) + (3 + Real.sin t) * (w₁ 1 - w₂ 1)|
      _ ≤ |w₁ 0 - w₂ 0| + |(3 + Real.sin t) * (w₁ 1 - w₂ 1)| := abs_add_le _ _
      _ = |w₁ 0 - w₂ 0| + (3 + Real.sin t) * |w₁ 1 - w₂ 1| := by
          rw [abs_mul, abs_of_nonneg hsin_nn]
      _ ≤ 4 * (|w₁ 0 - w₂ 0| + |w₁ 1 - w₂ 1|) := by
          nlinarith [abs_nonneg (w₁ 0 - w₂ 0), abs_nonneg (w₁ 1 - w₂ 1)]
      _ = 4 * ‖WithLp.toLp 1 (w₁ - w₂)‖ := by rw [hnorm1]
  have hbi := ex1Phi_biLipschitz (z₁ 0) (z₂ 0)
  rw [hdiff] at hbi
  linarith

private lemma ex1DAE_z_continuousOn_of_isSolution {t₀ : ℝ}
    {w : ℝ → Fin 2 → ℝ} {z : ℝ → Fin 1 → ℝ} (hsol : ex1DAE.IsSolution t₀ w z) :
    ContinuousOn z (Ici t₀) := by
  rw [TimeVaryingDAE.isSolution_iff] at hsol
  have hw_cont : ContinuousOn w (Ici t₀) := fun s hs ↦
    (hsol s hs).1.continuousAt.continuousWithinAt
  have hrhs_cont : ContinuousOn (fun s ↦ -(w s 0 + (3 + Real.sin s) * w s 1)) (Ici t₀) := by
    have hw0 : ContinuousOn (fun s ↦ w s 0) (Ici t₀) :=
      (continuous_apply 0).comp_continuousOn hw_cont
    have hw1 : ContinuousOn (fun s ↦ w s 1) (Ici t₀) :=
      (continuous_apply 1).comp_continuousOn hw_cont
    exact (hw0.add (((continuousOn_const.add Real.continuous_sin.continuousOn)).mul hw1)).neg
  have hz0_cont : ContinuousOn (fun s ↦ z s 0) (Ici t₀) := by
    intro s hs
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hdist⟩ :=
      Metric.continuousWithinAt_iff.mp (hrhs_cont s hs) ((7 / 2 : ℝ) * ε) (by positivity)
    refine ⟨δ, hδ, fun {s'} hs'mem hs'dist ↦ ?_⟩
    have hphi_eq : ∀ r ∈ Ici t₀, ex1Phi (z r 0) = -(w r 0 + (3 + Real.sin r) * w r 1) := by
      intro r hr
      have hg := congrFun (hsol r hr).2 0
      simp only [ex1DAE_g, Pi.zero_apply] at hg
      dsimp only [ex1Phi]; linarith
    have hbi := ex1Phi_biLipschitz (z s' 0) (z s 0)
    rw [hphi_eq s' hs'mem, hphi_eq s hs] at hbi
    have hlt := hdist hs'mem hs'dist
    rw [Real.dist_eq] at hlt ⊢
    linarith
  exact continuousOn_pi.mpr fun i ↦ by rw [Subsingleton.elim i 0]; exact hz0_cont

private lemma norm_le_exp_of_pointwise_linear_logNorm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x x' : ℝ → E} {a b β : ℝ} (hab : a ≤ b)
    (hx_deriv : ∀ s ∈ Icc a b, HasDerivAt x (x' s) s) (hx'_cont : ContinuousOn x' (Icc a b))
    (hlog : ∀ s ∈ Icc a b, ∃ L : E →L[ℝ] E, x' s = L (x s) ∧ L.logNorm ≤ -β) :
    ‖x b‖ ≤ Real.exp (-β * (b - a)) * ‖x a‖ := by
  have hx_cont : ContinuousOn x (Icc a b) := fun s hs ↦
    (hx_deriv s hs).continuousAt.continuousWithinAt
  have hx_ac : AbsolutelyContinuousOnInterval x a b :=
    ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (s := ∅) (by simpa only [uIcc_of_le hab] using hx_cont) countable_empty
      (fun s hs ↦ hx_deriv s ⟨(min_eq_left hab ▸ hs.1.1).le, (max_eq_right hab ▸ hs.1.2).le⟩)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (hx'_cont.integrableOn_compact isCompact_Icc))
  let v : ℝ → ℝ := fun s ↦ ‖x s‖
  have hv_ac : AbsolutelyContinuousOnInterval v a b :=
    lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hx_ac
  let K : ℝ → ℝ := fun s ↦ Real.exp (β * (s - a))
  have hK_deriv : ∀ s : ℝ, HasDerivAt K (K s * β) s := fun s ↦ by
    simpa [K] using (((hasDerivAt_id s).sub_const a).const_mul β).exp
  have hK_ac : AbsolutelyContinuousOnInterval K a b :=
    ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (s := ∅) (fun s _ ↦ (hK_deriv s).continuousAt.continuousWithinAt) countable_empty
      (fun s _ ↦ hK_deriv s) (Continuous.intervalIntegrable (by continuity) a b)
  let Φ : ℝ → ℝ := fun s ↦ v s * K s
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ a b := hv_ac.mul hK_ac
  have hd_np : ∀ᵐ s ∂volume.restrict (Icc a b), deriv Φ s ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hv_ac.ae_differentiableAt] with s hsv hst
    have hsv_d : DifferentiableAt ℝ v s := hsv (uIcc_of_le hab ▸ hst)
    obtain ⟨L, hLx, hLβ⟩ := hlog s hst
    have hdv : deriv v s ≤ -β * v s := by
      have h1 := (ODE.deriv_norm_comp_bounds (hx_deriv s hst) hsv_d).2
      rw [hLx] at h1
      exact (h1.trans (ContinuousLinearMap.normTangentPos_apply_le_logNorm_mul_norm L (x s))).trans
        (mul_le_mul_of_nonneg_right hLβ (norm_nonneg _))
    have hdΦ : HasDerivAt Φ ((deriv v s + β * v s) * K s) s :=
      (hsv_d.hasDerivAt.mul (hK_deriv s)).congr_deriv (by ring)
    rw [hdΦ.deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_nonneg _)
  have hint_le : Φ b - Φ a ≤ 0 := by
    rw [← hΦ_ac.integral_deriv_eq_sub, ← intervalIntegral.integral_zero (a := a) (b := b)]
    exact intervalIntegral.integral_mono_ae_restrict hab hΦ_ac.intervalIntegrable_deriv
      intervalIntegrable_const hd_np
  have hvb : ‖x b‖ * Real.exp (β * (b - a)) ≤ ‖x a‖ := by
    linarith [show Φ a = ‖x a‖ by simp [Φ, v, K]]
  calc ‖x b‖ = Real.exp (-β * (b - a)) * (‖x b‖ * Real.exp (β * (b - a))) := by
        rw [mul_left_comm, ← Real.exp_add, show -β * (b - a) + β * (b - a) = 0 by ring,
          Real.exp_zero, mul_one]
    _ ≤ Real.exp (-β * (b - a)) * ‖x a‖ := mul_le_mul_of_nonneg_left hvb (Real.exp_nonneg _)

private noncomputable def ex1SecantMatrix (s qVal : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then -4 + (1 / 2 : ℝ) * qVal else (1 / 2 : ℝ) * qVal * (3 + Real.sin s)
    else
      if j = 0 then 4 / (3 + Real.sin s) else -(3 + Real.cos s) / (3 + Real.sin s)

private lemma ex1SecantMatrix_lpLogNorm_one_le (s qVal : ℝ) (hq : |qVal| ≤ 2 / 7) :
    Matrix.lpLogNorm 1 (ex1SecantMatrix s qVal) ≤ -(1 / 35 : ℝ) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hsin_pos : 0 < 3 + Real.sin s := by linarith [Real.neg_one_le_sin s]
  have hsin_ge2 : (2 : ℝ) ≤ 3 + Real.sin s := by linarith [Real.neg_one_le_sin s]
  have hsin_le4 : 3 + Real.sin s ≤ 4 := by linarith [Real.sin_le_one s]
  have hq_le : qVal ≤ 2 / 7 := (abs_le.mp hq).2
  rw [lpLogNorm_one_le_iff]; intro j
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ j)]
  fin_cases j
  · simp only [Fin.sum_univ_two, Fin.zero_eta, Fin.isValue, ex1SecantMatrix, Matrix.of_apply,
      ↓reduceIte, h10]
    have h4div_pos : 0 < 4 / (3 + Real.sin s) := div_pos (by norm_num) hsin_pos
    have h4div_le : 4 / (3 + Real.sin s) ≤ 2 := (div_le_iff₀ hsin_pos).mpr (by linarith)
    rw [abs_of_pos h4div_pos]
    linarith
  · simp only [Fin.sum_univ_two, Fin.mk_one, Fin.isValue, ex1SecantMatrix, Matrix.of_apply,
      ↓reduceIte, h10]
    have hcol1_le : -(3 + Real.cos s) / (3 + Real.sin s) ≤ -(3 / 5 : ℝ) := by
      rw [div_le_iff₀ hsin_pos]
      have hcs : 3 * Real.sin s - 5 * Real.cos s ≤ 6 := by
        nlinarith [sq_nonneg (5 * Real.sin s + 3 * Real.cos s), Real.sin_sq_add_cos_sq s]
      linarith
    have hoff_le : |(1 / 2 : ℝ) * qVal * (3 + Real.sin s)| ≤ 4 / 7 := by
      calc |(1 / 2 : ℝ) * qVal * (3 + Real.sin s)|
        _ = (1 / 2 : ℝ) * |qVal| * (3 + Real.sin s) := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
              abs_of_pos hsin_pos]
        _ ≤ (1 / 2 : ℝ) * (2 / 7 : ℝ) * 4 := by gcongr
        _ = 4 / 7 := by norm_num
    linarith

private lemma abs_cos_sub_cos_le (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · have h := this b a (le_of_not_ge hab)
    rwa [abs_sub_comm a b, abs_sub_comm (Real.cos a) (Real.cos b)]
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.cos (fun r ↦ -Real.sin r) hlt
      Real.continuous_cos.continuousOn (fun r _ ↦ Real.hasDerivAt_cos r)
    have hba : 0 < b - a := sub_pos.mpr hlt
    have hsl : Real.cos b - Real.cos a = -Real.sin c * (b - a) :=
      (div_eq_iff hba.ne').mp hc.symm
    rw [abs_sub_comm a b, abs_sub_comm (Real.cos a) (Real.cos b), hsl, abs_mul, abs_neg,
      abs_of_pos hba]
    exact mul_le_of_le_one_left hba.le (Real.abs_sin_le_one c)

/-- **Repaired global $\ell^1$ contraction of `ex1DAE`**: for every $t_0 \in \mathbb{R}$,
`ex1DAE` is globally $\ell^1$-contracting on $[t_0, \infty)$ with rate $\alpha = 1/35$. -/
theorem isContracting_ex1DAE (t₀ : ℝ) : ex1DAE.IsContracting 1 t₀ := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [TimeVaryingDAE.isContracting_iff]
  refine ⟨(15 / 7 : ℝ) * Real.exp ((1 / 35 : ℝ) * t₀), by positivity, (1 / 35 : ℝ),
    by norm_num, fun w₁ z₁ w₂ z₂ hsol₁ hsol₂ t ht ↦ ?_⟩
  have hz₁_cont := ex1DAE_z_continuousOn_of_isSolution hsol₁
  have hz₂_cont := ex1DAE_z_continuousOn_of_isSolution hsol₂
  rw [TimeVaryingDAE.isSolution_iff] at hsol₁ hsol₂
  let x : ℝ → WithLp 1 (Fin 2 → ℝ) := fun s ↦ WithLp.toLp 1 (w₁ s - w₂ s)
  let x' : ℝ → WithLp 1 (Fin 2 → ℝ) :=
    fun s ↦ WithLp.toLp 1 (ex1DAE.f s (w₁ s) (z₁ s) - ex1DAE.f s (w₂ s) (z₂ s))
  have hx_deriv : ∀ s ∈ Icc t₀ t, HasDerivAt x (x' s) s := fun s hs ↦ by
    have hd := (hsol₁ s hs.1).1.sub (hsol₂ s hs.1).1
    let hL := (WithLp.linearEquiv 1 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv
    exact ((hL.hasFDerivAt.comp_hasDerivAt s hd).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by ext i; simp [hL, x])).congr_deriv
      (by ext i; simp [hL, x'])
  have hfk_cont : ∀ (w : ℝ → Fin 2 → ℝ) (z : ℝ → Fin 1 → ℝ),
      ContinuousOn w (Ici t₀) → ContinuousOn z (Ici t₀) →
      ContinuousOn (fun s ↦ ex1DAE.f s (w s) (z s)) (Icc t₀ t) := by
    intro w z hw_c hz_c
    refine continuousOn_pi.mpr fun i ↦ ?_
    have hw0 : ContinuousOn (fun s ↦ w s 0) (Icc t₀ t) :=
      (continuous_apply 0).comp_continuousOn (hw_c.mono Icc_subset_Ici_self)
    have hw1 : ContinuousOn (fun s ↦ w s 1) (Icc t₀ t) :=
      (continuous_apply 1).comp_continuousOn (hw_c.mono Icc_subset_Ici_self)
    have hz0 : ContinuousOn (fun s ↦ z s 0) (Icc t₀ t) :=
      (continuous_apply 0).comp_continuousOn (hz_c.mono Icc_subset_Ici_self)
    have hden : ∀ s ∈ Icc t₀ t, 3 + Real.sin s ≠ 0 :=
      fun s _ ↦ by linarith [Real.neg_one_le_sin s]
    rcases fin_two_cases i with rfl | rfl
    · simp only [ex1DAE_f, ↓reduceIte]
      have hcos : ContinuousOn (fun s ↦ Real.cos (z s 0)) (Icc t₀ t) :=
        Real.continuous_cos.continuousOn.comp hz0 (mapsTo_univ _ _)
      exact (continuousOn_const.mul hw0).sub (continuousOn_const.mul hcos)
    · simp only [ex1DAE_f, h10, ↓reduceIte]
      have hdiv : ContinuousOn (fun s ↦ 4 / (3 + Real.sin s)) (Icc t₀ t) :=
        continuousOn_const.div (continuousOn_const.add Real.continuous_sin.continuousOn) hden
      have hdiv2 : ContinuousOn (fun s ↦ (3 + Real.cos s) / (3 + Real.sin s)) (Icc t₀ t) :=
        (continuousOn_const.add Real.continuous_cos.continuousOn).div
          (continuousOn_const.add Real.continuous_sin.continuousOn) hden
      exact ((hdiv.mul hw0).sub (hdiv2.mul hw1)).sub hdiv
  have hx'_cont : ContinuousOn x' (Icc t₀ t) := by
    have hw₁_c : ContinuousOn w₁ (Ici t₀) :=
      fun s hs ↦ (hsol₁ s hs).1.continuousAt.continuousWithinAt
    have hw₂_c : ContinuousOn w₂ (Ici t₀) :=
      fun s hs ↦ (hsol₂ s hs).1.continuousAt.continuousWithinAt
    have hf1 := hfk_cont w₁ z₁ hw₁_c hz₁_cont
    have hf2 := hfk_cont w₂ z₂ hw₂_c hz₂_cont
    let hL := (WithLp.linearEquiv 1 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv
    exact (hL.continuous.comp_continuousOn (hf1.sub hf2)).congr (fun s _ ↦ by ext i; simp [hL, x'])
  have hlog : ∀ s ∈ Icc t₀ t, ∃ L : WithLp 1 (Fin 2 → ℝ) →L[ℝ] WithLp 1 (Fin 2 → ℝ),
      x' s = L (x s) ∧ L.logNorm ≤ -(1 / 35 : ℝ) := by
    intro s hs
    let Δφ : ℝ := ex1Phi (z₁ s 0) - ex1Phi (z₂ s 0)
    let qVal : ℝ := if Δφ = 0 then 0 else (Real.cos (z₁ s 0) - Real.cos (z₂ s 0)) / Δφ
    have hq_abs : |qVal| ≤ 2 / 7 := by
      by_cases h0 : Δφ = 0
      · simp only [qVal, h0, ↓reduceIte, abs_zero]; norm_num
      · simp only [qVal, h0, ↓reduceIte, abs_div]
        have hcos : |Real.cos (z₁ s 0) - Real.cos (z₂ s 0)| ≤ |z₁ s 0 - z₂ s 0| :=
          abs_cos_sub_cos_le (z₁ s 0) (z₂ s 0)
        have hbi := ex1Phi_biLipschitz (z₁ s 0) (z₂ s 0)
        change (7 / 2 : ℝ) * |z₁ s 0 - z₂ s 0| ≤ |Δφ| at hbi
        rw [div_le_iff₀ (abs_pos.mpr h0)]
        linarith
    have hq_mul : qVal * Δφ = Real.cos (z₁ s 0) - Real.cos (z₂ s 0) := by
      by_cases h0 : Δφ = 0
      · have hbi := ex1Phi_biLipschitz (z₁ s 0) (z₂ s 0)
        change (7 / 2 : ℝ) * |z₁ s 0 - z₂ s 0| ≤ |Δφ| at hbi
        rw [h0, abs_zero] at hbi
        have hz_eq : z₁ s 0 = z₂ s 0 := sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith))
        simp [qVal, h0, hz_eq]
      · simp only [qVal, h0, ↓reduceIte, div_mul_cancel₀ _ h0]
    have hΔφ_eq : Δφ = -((w₁ s 0 - w₂ s 0) + (3 + Real.sin s) * (w₁ s 1 - w₂ s 1)) := by
      have hg1 := congrFun (hsol₁ s hs.1).2 0
      have hg2 := congrFun (hsol₂ s hs.1).2 0
      simp only [ex1DAE_g, Pi.zero_apply] at hg1 hg2
      dsimp only [Δφ, ex1Phi]; linarith
    refine ⟨Matrix.toLpCLM 1 (ex1SecantMatrix s qVal), ?_, ?_⟩
    · ext i
      rw [Matrix.toLpCLM_apply]
      dsimp only [x', x]
      rcases fin_two_cases i with rfl | rfl
      · simp only [ex1SecantMatrix, Pi.sub_apply, ex1DAE_f, ↓reduceIte, mulVec, dotProduct,
          Fin.sum_univ_two, Matrix.of_apply, h10]
        have hcos_eq : -(1 / 2 : ℝ) * Real.cos (z₁ s 0) + (1 / 2 : ℝ) * Real.cos (z₂ s 0) =
            (1 / 2 : ℝ) * qVal * (w₁ s 0 - w₂ s 0) +
              (1 / 2 : ℝ) * qVal * (3 + Real.sin s) * (w₁ s 1 - w₂ s 1) := by
          have := congrArg (fun u ↦ -(1 / 2 : ℝ) * u) hq_mul
          rw [hΔφ_eq] at this
          linarith
        linarith
      · simp only [ex1SecantMatrix, Pi.sub_apply, ex1DAE_f, h10, ↓reduceIte, mulVec, dotProduct,
          Fin.sum_univ_two, Matrix.of_apply]
        ring
    · rw [← Matrix.lpLogNorm_def 1 (ex1SecantMatrix s qVal)]
      exact ex1SecantMatrix_lpLogNorm_one_le s qVal hq_abs
  have hw_decay : ‖WithLp.toLp 1 (w₁ t - w₂ t)‖ ≤
      Real.exp (-(1 / 35 : ℝ) * (t - t₀)) * ‖WithLp.toLp 1 (w₁ t₀ - w₂ t₀)‖ :=
    norm_le_exp_of_pointwise_linear_logNorm_le ht hx_deriv hx'_cont hlog
  have hnorm_sum : ‖WithLp.toLp 1 (Sum.elim (w₁ t - w₂ t) (z₁ t - z₂ t))‖ =
      ‖WithLp.toLp 1 (w₁ t - w₂ t)‖ + |z₁ t 0 - z₂ t 0| := by
    rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal),
      PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal),
      Fintype.sum_sum_type, Fin.sum_univ_one]
    simp [Real.norm_eq_abs]
  have halg_t := ex1DAE_alg_diff_le t (w₁ t) (w₂ t) (z₁ t) (z₂ t) (hsol₁ t ht).2 (hsol₂ t ht).2
  have hleft_init : ‖WithLp.toLp 1 (w₁ t₀ - w₂ t₀)‖ ≤
      ‖WithLp.toLp 1 (Sum.elim (w₁ t₀ - w₂ t₀) (z₁ t₀ - z₂ t₀))‖ :=
    norm_toLp_left_le_norm_toLp_sumElim 1 (w₁ t₀ - w₂ t₀) (z₁ t₀ - z₂ t₀)
  calc ‖WithLp.toLp 1 (Sum.elim (w₁ t - w₂ t) (z₁ t - z₂ t))‖
    _ = ‖WithLp.toLp 1 (w₁ t - w₂ t)‖ + |z₁ t 0 - z₂ t 0| := hnorm_sum
    _ ≤ (15 / 7 : ℝ) * ‖WithLp.toLp 1 (w₁ t - w₂ t)‖ := by linarith
    _ ≤ (15 / 7 : ℝ) * (Real.exp (-(1 / 35 : ℝ) * (t - t₀)) *
          ‖WithLp.toLp 1 (w₁ t₀ - w₂ t₀)‖) := by gcongr
    _ ≤ (15 / 7 : ℝ) * (Real.exp (-(1 / 35 : ℝ) * (t - t₀)) *
          ‖WithLp.toLp 1 (Sum.elim (w₁ t₀ - w₂ t₀) (z₁ t₀ - z₂ t₀))‖) := by gcongr
    _ = (15 / 7 : ℝ) * Real.exp ((1 / 35 : ℝ) * t₀) * Real.exp (-(1 / 35 : ℝ) * t) *
          ‖WithLp.toLp 1 (Sum.elim (w₁ t₀ - w₂ t₀) (z₁ t₀ - z₂ t₀))‖ := by
        rw [show -(1 / 35 : ℝ) * (t - t₀) = (1 / 35 : ℝ) * t₀ + -(1 / 35 : ℝ) * t by ring,
          Real.exp_add]
        ring

end Papers.arxiv_2312_06180
