/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk A Lorenz, Felix Schneppe, Lionel
   Tondji, "Linearly convergent adjoint free solution of least squares problems by random
   descent", arXiv:2306.01946v2, https://arxiv.org/abs/2306.01946, DOI:
   https://doi.org/10.1088/1361-6420/ad08ed. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_01946/README.md.
-/

public import PaperLib.Optimization.FirstOrder.ExactLineSearch
public import Papers.arxiv_2306_01946.Sampling.Defs
public import Papers.arxiv_2306_01946.StochasticIter

/-!
# Random Descent Algorithm, Exact Line-Search Optimality, and Trajectory Integrability

Formalization of Algorithm 2, Lemma `\label{lem:rdtau}`, and basic trajectory integrability for
Random Descent in `arXiv:2306.01946v2`:

1. **Optimal stepsize & update (`rdStepsize`, `rdStep`)**: exact line-search optimality
   (`Optimization.IsExactLineSearchStep`, `Optimization.descentLineObj`), ray scaling, pointwise
   non-expansiveness, and measurability.
2. **Trajectory & residual integrability (`rdIter`)**: pathwise boundedness
   `‖A v^k - b‖ ≤ ‖A v₀ - b‖`, unconditional integrability of residuals and normal residuals
   under finite measures, Fubini disintegration (`integral_sq_residual_rdIter_succ`), and
   contraction induction wrappers.

## Main declarations

- `rdStepsize`, `rdStepsize_def`, `rdStepsize_eq_ite`, `rdStepsize_zero_right`,
  `rdStepsize_smul_right`.
- `rdStep`, `rdStep_def`, `rdStep_eq_steepestDescentStep`, `rdStep_zero_right`, `rdStep_smul_right`,
  `measurable_rdStep`, `norm_toEuclideanLin_rdStep_sub_sq`,
  `norm_toEuclideanLin_add_smul_sub_sq_eq`, `norm_toEuclideanLin_rdStep_sub_sq_le`,
  `norm_toEuclideanLin_rdStep_sub_le`, `isExactLineSearchStep_rdStepsize`,
  `isExactLineSearchStep_descentLineObj_rdStepsize`.
- `rdIter`, `rdIter_def`, `rdIter_zero`, `rdIter_succ`, `aemeasurable_rdIter`,
  `norm_toEuclideanLin_rdIter_sub_le`, `integrable_comp_rdIter_of_bound`,
  `integrable_norm_residual_rdIter`, `integrable_sq_residual_rdIter`,
  `integrable_sq_normal_residual_rdIter`, `integral_sq_residual_rdIter_succ`,
  `rdIter_succ_integral_le_of_step`, `rdIter_integral_sq_le_pow_of_step`.

## Source correspondence

- `ip_article.tex`: `\label{lem:rdtau}`, `\label{alg:rd}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_01946

open Filter MeasureTheory Matrix Optimization ProbabilityTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace

private lemma l2_opNorm_transpose_eq {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]

section OptimalStepsizeAndStep

/-- Optimal line-search stepsize for Random Descent along `x` from `v` on `A v = b`:
`-(⟪A v - b, A x⟫ / ‖A x‖²)`, evaluating to `0` when `A x = 0` by totalized real division. -/
def rdStepsize {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (v x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(⟪A.toEuclideanLin v - b, A.toEuclideanLin x⟫_ℝ / ‖A.toEuclideanLin x‖ ^ 2)

/-- Definitional expansion of `rdStepsize`. -/
theorem rdStepsize_def {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (v x : EuclideanSpace ℝ (Fin d)) :
    rdStepsize A b v x =
      -(⟪A.toEuclideanLin v - b, A.toEuclideanLin x⟫_ℝ / ‖A.toEuclideanLin x‖ ^ 2) := by rfl

/-- Piecewise characterization of `rdStepsize` distinguishing `A x ≠ 0` and `A x = 0`. -/
theorem rdStepsize_eq_ite {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (v x : EuclideanSpace ℝ (Fin d)) :
    rdStepsize A b v x =
      if A.toEuclideanLin x ≠ 0 then
        -(⟪A.toEuclideanLin v - b, A.toEuclideanLin x⟫_ℝ / ‖A.toEuclideanLin x‖ ^ 2)
      else 0 := by
  by_cases hx : A.toEuclideanLin x = 0 <;> simp [rdStepsize_def, hx]

@[simp, grind =]
theorem rdStepsize_zero_right {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin d)) :
    rdStepsize A b v 0 = 0 := by simp [rdStepsize_def]

/-- Scaling invariance of `rdStepsize` under nonzero scalar multiplication of `x`. -/
theorem rdStepsize_smul_right {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (v x : EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : c ≠ 0) :
    rdStepsize A b v (c • x) = c⁻¹ * rdStepsize A b v x := by
  rw [rdStepsize_def, rdStepsize_def, map_smul, inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  by_cases hx : ‖A.toEuclideanLin x‖ = 0
  · simp [hx]
  · field_simp [hc, hx]

/-- One step of Random Descent (Algorithm 2): `v + rdStepsize A b v x • x`. -/
def rdStep {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (v x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  v + rdStepsize A b v x • x

/-- Definitional expansion of `rdStep`. -/
theorem rdStep_def {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (v x : EuclideanSpace ℝ (Fin d)) :
    rdStep A b v x = v + rdStepsize A b v x • x := by rfl

/-- Expression of `rdStep` as an `Optimization.steepestDescentStep` along `-x`. -/
theorem rdStep_eq_steepestDescentStep {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (v x : EuclideanSpace ℝ (Fin d)) :
    rdStep A b v x = steepestDescentStep v (-x) (rdStepsize A b v x) := by
  rw [rdStep_def, steepestDescentStep_def, smul_neg, sub_neg_eq_add]

@[simp, grind =]
theorem rdStep_zero_right {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin d)) :
    rdStep A b v 0 = v := by simp [rdStep_def]

/-- Scale invariance of `rdStep` under nonzero scaling of the search direction `x`. -/
theorem rdStep_smul_right {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (v x : EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : c ≠ 0) :
    rdStep A b v (c • x) = rdStep A b v x := by
  rw [rdStep_def, rdStep_def, rdStepsize_smul_right A b v x hc, smul_smul]
  congr 2; rw [mul_assoc, mul_comm _ c, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- Joint Borel measurability of `(v, x) ↦ rdStep A b v x`. -/
theorem measurable_rdStep {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    Measurable (Function.uncurry (rdStep A b)) := by
  have hlin := A.toEuclideanLin.continuous_of_finiteDimensional
  have hτ : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      rdStepsize A b p.1 p.2) := by
    simp only [rdStepsize_def]
    exact (((((hlin.comp continuous_fst).sub continuous_const).inner
      (hlin.comp continuous_snd)).measurable).div
      (((hlin.comp continuous_snd).norm.pow 2).measurable)).neg
  exact continuous_fst.measurable.add (hτ.smul continuous_snd.measurable)

/-- Exact residual decrease identity for one Random Descent step `rdStep A b v x`. -/
theorem norm_toEuclideanLin_rdStep_sub_sq {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (v x : EuclideanSpace ℝ (Fin d)) :
    ‖A.toEuclideanLin (rdStep A b v x) - b‖ ^ 2 =
      ‖A.toEuclideanLin v - b‖ ^ 2 -
        ⟪A.toEuclideanLin v - b, A.toEuclideanLin x⟫_ℝ ^ 2 / ‖A.toEuclideanLin x‖ ^ 2 := by
  rw [rdStep_def, rdStepsize_def]
  set r := A.toEuclideanLin v - b
  set y := A.toEuclideanLin x
  have hlin : A.toEuclideanLin (v + (-(⟪r, y⟫_ℝ / ‖y‖ ^ 2)) • x) - b =
      r + (-(⟪r, y⟫_ℝ / ‖y‖ ^ 2)) • y := by dsimp only [r, y]; rw [map_add, map_smul]; abel
  rw [hlin, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]
  by_cases hy : ‖y‖ = 0
  · simp [hy]
  · field_simp [hy]; ring

/-- Exact quadratic decomposition along `t ↦ A (v + t • x) - b` centered at `rdStepsize`. -/
theorem norm_toEuclideanLin_add_smul_sub_sq_eq {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (v x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ‖A.toEuclideanLin (v + t • x) - b‖ ^ 2 =
      ‖A.toEuclideanLin (rdStep A b v x) - b‖ ^ 2 +
        (t - rdStepsize A b v x) ^ 2 * ‖A.toEuclideanLin x‖ ^ 2 := by
  rw [norm_toEuclideanLin_rdStep_sub_sq, rdStepsize_def]
  set r := A.toEuclideanLin v - b
  set y := A.toEuclideanLin x
  have hlin : A.toEuclideanLin (v + t • x) - b = r + t • y := by
    dsimp only [r, y]; rw [map_add, map_smul]; abel
  rw [hlin, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]
  by_cases hy : ‖y‖ = 0
  · have hy0 : y = 0 := norm_eq_zero.mp hy; simp [hy0]
  · field_simp [hy]; ring

/-- Pointwise optimality comparison: `rdStep A b v x` minimizes `‖A (v + t • x) - b‖²` over `t`.
-/
theorem norm_toEuclideanLin_rdStep_sub_sq_le {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (v x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ‖A.toEuclideanLin (rdStep A b v x) - b‖ ^ 2 ≤ ‖A.toEuclideanLin (v + t • x) - b‖ ^ 2 := by
  rw [norm_toEuclideanLin_add_smul_sub_sq_eq]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Pointwise non-expansiveness of the residual norm under one Random Descent step. -/
theorem norm_toEuclideanLin_rdStep_sub_le {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (v x : EuclideanSpace ℝ (Fin d)) :
    ‖A.toEuclideanLin (rdStep A b v x) - b‖ ≤ ‖A.toEuclideanLin v - b‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by simpa using norm_toEuclideanLin_rdStep_sub_sq_le A b v x 0)

/-- Global exact line-search optimality (`Optimization.IsExactLineSearchStep`) of `rdStepsize`. -/
theorem isExactLineSearchStep_rdStepsize {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (v x : EuclideanSpace ℝ (Fin d)) :
    IsExactLineSearchStep (fun τ : ℝ ↦ (1 / 2 : ℝ) * ‖A.toEuclideanLin (v + τ • x) - b‖ ^ 2)
      (rdStepsize A b v x) := by
  rw [isExactLineSearchStep_iff]; intro t
  have hle := norm_toEuclideanLin_rdStep_sub_sq_le A b v x t
  rw [rdStep_def] at hle; nlinarith

/-- Exact line-search optimality of `rdStepsize` in `Optimization.descentLineObj` form along `-x`.
-/
theorem isExactLineSearchStep_descentLineObj_rdStepsize {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (v x : EuclideanSpace ℝ (Fin d)) :
    IsExactLineSearchStep
      (descentLineObj (fun w : EuclideanSpace ℝ (Fin d) ↦
        (1 / 2 : ℝ) * ‖A.toEuclideanLin w - b‖ ^ 2) v (-x))
      (rdStepsize A b v x) :=
  (isExactLineSearchStep_congr fun t ↦ by rw [descentLineObj_def, smul_neg, sub_neg_eq_add]).mp
    (isExactLineSearchStep_rdStepsize A b v x)

end OptimalStepsizeAndStep

section Trajectory

/-- Random Descent iterate sequence (Algorithm 2) generated by `rdStep A b` from `v₀` along `X`. -/
def rdIter {m d : ℕ} {Ω : Type*} (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin d))
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
  seqIter (fun _ v x ↦ rdStep A b v x) v₀ X

/-- Definitional expansion of `rdIter`. -/
theorem rdIter_def {m d : ℕ} {Ω : Type*} (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin d))
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    rdIter A b v₀ X = seqIter (fun _ v x ↦ rdStep A b v x) v₀ X := by rfl

@[simp, grind =]
theorem rdIter_zero {m d : ℕ} {Ω : Type*} (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin d))
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    rdIter A b v₀ X 0 ω = v₀ := by rw [rdIter_def, seqIter_zero]

@[simp, grind =]
theorem rdIter_succ {m d : ℕ} {Ω : Type*} (A : Matrix (Fin m) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin d))
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) :
    rdIter A b v₀ X (k + 1) ω = rdStep A b (rdIter A b v₀ X k ω) (X k ω) := by
  rw [rdIter_def, seqIter_succ]

/-- Almost-everywhere measurability of `rdIter A b v₀ X k`. -/
theorem aemeasurable_rdIter {m d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin d))
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ i, HasLaw (X i) μ P) (k : ℕ) :
    AEMeasurable (rdIter A b v₀ X k) P := by
  rw [rdIter_def]; exact aemeasurable_seqIter hX (fun _ ↦ measurable_rdStep A b) v₀ k

/-- Pathwise monotonicity of residual norms along `rdIter`: `‖A (rdIter ... k ω) - b‖ ≤ ‖A v₀ - b‖`.
-/
theorem norm_toEuclideanLin_rdIter_sub_le {m d : ℕ} {Ω : Type*}
    (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin d))
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) :
    ‖A.toEuclideanLin (rdIter A b v₀ X k ω) - b‖ ≤ ‖A.toEuclideanLin v₀ - b‖ := by
  induction k with
  | zero => simp
  | succ k ih => rw [rdIter_succ]; exact (norm_toEuclideanLin_rdStep_sub_le A b _ _).trans ih

/-- Bounded measurable observables composed with `rdIter A b v₀ X k` on the invariant residual
ball `‖A v - b‖ ≤ ‖A v₀ - b‖` are integrable under any finite measure. -/
theorem integrable_comp_rdIter_of_bound {m d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin d))
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ i, HasLaw (X i) μ P) (k : ℕ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ) {C : ℝ}
    (hb : ∀ v : EuclideanSpace ℝ (Fin d),
      ‖A.toEuclideanLin v - b‖ ≤ ‖A.toEuclideanLin v₀ - b‖ → ‖φ v‖ ≤ C) :
    Integrable (fun ω ↦ φ (rdIter A b v₀ X k ω)) P :=
  Integrable.of_bound
    ((hφ.measurable.comp_aemeasurable (aemeasurable_rdIter A b v₀ hX k)).aestronglyMeasurable) C
    (Eventually.of_forall fun ω ↦ hb _ (norm_toEuclideanLin_rdIter_sub_le A b v₀ X k ω))

/-- Integrability of `‖A (rdIter A b v₀ X k ω) - b‖` under any finite measure (without assuming
`M` exists). -/
theorem integrable_norm_residual_rdIter {m d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin d))
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ i, HasLaw (X i) μ P) (k : ℕ) :
    Integrable (fun ω ↦ ‖A.toEuclideanLin (rdIter A b v₀ X k ω) - b‖) P := by
  have hlin := A.toEuclideanLin.continuous_of_finiteDimensional
  exact integrable_comp_rdIter_of_bound A b v₀ hX k
    (φ := fun v ↦ ‖A.toEuclideanLin v - b‖) (by fun_prop) fun v hv ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hv

/-- Integrability of `‖A (rdIter A b v₀ X k ω) - b‖²` under any finite measure (without assuming
`M` exists). -/
theorem integrable_sq_residual_rdIter {m d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin d))
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ i, HasLaw (X i) μ P) (k : ℕ) :
    Integrable (fun ω ↦ ‖A.toEuclideanLin (rdIter A b v₀ X k ω) - b‖ ^ 2) P := by
  have hlin := A.toEuclideanLin.continuous_of_finiteDimensional
  exact integrable_comp_rdIter_of_bound A b v₀ hX k
    (φ := fun v ↦ ‖A.toEuclideanLin v - b‖ ^ 2) (by fun_prop) fun v hv ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) hv 2

/-- Integrability of `‖Aᵀ (A (rdIter A b v₀ X k ω) - b)‖²` under any finite measure. -/
theorem integrable_sq_normal_residual_rdIter {m d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin d))
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ i, HasLaw (X i) μ P) (k : ℕ) :
    Integrable (fun ω ↦ ‖Aᵀ.toEuclideanLin (A.toEuclideanLin (rdIter A b v₀ X k ω) - b)‖ ^ 2)
      P := by
  have hlinA := A.toEuclideanLin.continuous_of_finiteDimensional
  have hlinAT := Aᵀ.toEuclideanLin.continuous_of_finiteDimensional
  refine integrable_comp_rdIter_of_bound A b v₀ hX k
    (φ := fun v ↦ ‖Aᵀ.toEuclideanLin (A.toEuclideanLin v - b)‖ ^ 2) (by fun_prop)
    (C := (‖A‖ * ‖A.toEuclideanLin v₀ - b‖) ^ 2) fun v hv ↦ ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 := Aᵀ.l2_opNorm_mulVec (A.toEuclideanLin v - b)
  change ‖Aᵀ.toEuclideanLin (A.toEuclideanLin v - b)‖ ≤ ‖Aᵀ‖ * ‖A.toEuclideanLin v - b‖ at h1
  rw [l2_opNorm_transpose_eq] at h1
  exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))) 2

/-- Fubini disintegration identity for one Random Descent step of squared residual expectation. -/
theorem integral_sq_residual_rdIter_succ {m d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin d))
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) μ P) (k : ℕ) :
    ∫ ω, ‖A.toEuclideanLin (rdIter A b v₀ X (k + 1) ω) - b‖ ^ 2 ∂P =
      ∫ ω, ∫ x, ‖A.toEuclideanLin (rdStep A b (rdIter A b v₀ X k ω) x) - b‖ ^ 2 ∂μ ∂P := by
  let _ : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let _ : IsProbabilityMeasure μ := (hX k).isProbabilityMeasure_iff.mp inferInstance
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun v x ↦ ‖A.toEuclideanLin (rdStep A b v x) - b‖ ^ 2
  have hlin := A.toEuclideanLin.continuous_of_finiteDimensional
  have hφ_meas : Measurable (Function.uncurry φ) :=
    ((hlin.sub continuous_const).norm.pow 2).measurable.comp (measurable_rdStep A b)
  have hf_cont : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖A.toEuclideanLin v - b‖ ^ 2) := by
    fun_prop
  have hprod_int :
      Integrable (Function.uncurry φ)
        ((P.map (seqIter (fun _ v x ↦ rdStep A b v x) v₀ X k)).prod μ) :=
    integrable_prod_seqIter_of_mul_bound hX (fun _ ↦ measurable_rdStep A b) v₀ k
      hφ_meas.aestronglyMeasurable hf_cont.aestronglyMeasurable
      (integrable_sq_residual_rdIter A b v₀ hX k) (integrable_const (1 : ℝ)) fun v x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), mul_one]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_rdStep_sub_le A b v x) 2
  simpa only [rdIter_def, seqIter_succ, φ] using
    integral_seqIter_step_eq hind hX (fun _ ↦ measurable_rdStep A b) v₀ k hprod_int

/-- One-step full-trajectory contraction lifted from a deterministic one-step bound
`∫ x, ‖A (rdStep A b v x) - b‖² ∂μ ≤ ρ * ‖A v - b‖²`. -/
theorem rdIter_succ_integral_le_of_step {m d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin d))
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) μ P) {ρ : ℝ}
    (hstep : ∀ v : EuclideanSpace ℝ (Fin d),
      ∫ x, ‖A.toEuclideanLin (rdStep A b v x) - b‖ ^ 2 ∂μ ≤ ρ * ‖A.toEuclideanLin v - b‖ ^ 2)
    (k : ℕ) :
    ∫ ω, ‖A.toEuclideanLin (rdIter A b v₀ X (k + 1) ω) - b‖ ^ 2 ∂P ≤
      ρ * ∫ ω, ‖A.toEuclideanLin (rdIter A b v₀ X k ω) - b‖ ^ 2 ∂P := by
  let _ : IsProbabilityMeasure P := hind.isProbabilityMeasure
  rw [integral_sq_residual_rdIter_succ A b v₀ hind hX k]
  have hint_le :
      ∫ ω, ∫ x, ‖A.toEuclideanLin (rdStep A b (rdIter A b v₀ X k ω) x) - b‖ ^ 2 ∂μ ∂P ≤
        ∫ ω, ρ * ‖A.toEuclideanLin (rdIter A b v₀ X k ω) - b‖ ^ 2 ∂P :=
    integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      ((integrable_sq_residual_rdIter A b v₀ hX k).const_mul ρ)
      (Eventually.of_forall fun ω ↦ hstep (rdIter A b v₀ X k ω))
  rwa [integral_const_mul] at hint_le

/-- Geometric decay `E[‖A v^k - b‖²] ≤ ρ ^ k * ‖A v₀ - b‖²` lifted from a one-step bound with
factor `0 ≤ ρ`. -/
theorem rdIter_integral_sq_le_pow_of_step {m d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix (Fin m) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin d))
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) μ P) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hstep : ∀ v : EuclideanSpace ℝ (Fin d),
      ∫ x, ‖A.toEuclideanLin (rdStep A b v x) - b‖ ^ 2 ∂μ ≤ ρ * ‖A.toEuclideanLin v - b‖ ^ 2)
    (k : ℕ) :
    ∫ ω, ‖A.toEuclideanLin (rdIter A b v₀ X k ω) - b‖ ^ 2 ∂P ≤
      ρ ^ k * ‖A.toEuclideanLin v₀ - b‖ ^ 2 := by
  let _ : IsProbabilityMeasure P := hind.isProbabilityMeasure
  calc ∫ ω, ‖A.toEuclideanLin (rdIter A b v₀ X k ω) - b‖ ^ 2 ∂P
      ≤ ρ ^ k * ∫ ω, ‖A.toEuclideanLin (rdIter A b v₀ X 0 ω) - b‖ ^ 2 ∂P :=
        le_pow_mul_of_step_le
          (a := fun j ↦ ∫ ω, ‖A.toEuclideanLin (rdIter A b v₀ X j ω) - b‖ ^ 2 ∂P)
          hρ (rdIter_succ_integral_le_of_step A b v₀ hind hX hstep) k
    _ = ρ ^ k * ‖A.toEuclideanLin v₀ - b‖ ^ 2 := by simp [rdIter_zero]

end Trajectory

end Papers.arxiv_2306_01946

end

end
