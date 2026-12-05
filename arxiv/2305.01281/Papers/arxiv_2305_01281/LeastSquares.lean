module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius-Constantin Dinu, Markus Holzleitner,
   Maximilian Beck, Hoan Duc Nguyen, Andrea Huber, Hamid Eghbal-zadeh, Bernhard A. Moser, Sergei
   Pereverzyev, Sepp Hochreiter, Werner Zellinger, "Addressing Parameter Choice Issues in
   Unsupervised Domain Adaptation by Aggregation", arXiv:2305.01281 (v1),
   https://arxiv.org/abs/2305.01281. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2305_01281.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Algorithm 1 (IWA) and Population Least-Squares Optimality

Formalizes Algorithm 1 (Importance Weighted Least Squares Linear Aggregation, IWA), the
population Gram system, Lemma 4 (`\label{lem:least_squares_sol}`), and model-selection optimality
(`\label{eq:relation_to_selection}`) from `arXiv:2305.01281v1`.

## Main declarations
- `empGramMatrix`, `empRhsVector`, `iwaWeights`, `iwaAggregation`:
  Algorithm 1 (`\label{algo:IWLSLA}`).
- `popGramMatrix`, `popRhsVector`, `idealWeights`, `idealAggregation`: population least-squares
  system and optimal linear aggregation.
- `hasDerivAt_l2SqError_update`, `least_squares_sol`, `least_squares_sol_unique`:
  Lemma 4 (`\label{lem:least_squares_sol}`).
- `targetRisk_opt_le_binary`, `targetRisk_opt_le_model`:
  model-selection optimality (`\label{eq:relation_to_selection}`).

## Source correspondence
- Section 2 (`\label{sec:summary}`): Algorithm 1 (`\label{algo:IWLSLA}`),
  `\label{eq:relation_to_selection}`.
- Section 3 (`\label{sec:theory}`) & Appendix A (`\label{sec:method}`):
  Lemma 4 (`\label{lem:least_squares_sol}`).
-/

namespace Papers.arxiv_2305_01281

open MeasureTheory ProbabilityTheory Matrix
open scoped InnerProductSpace

public section

section Algorithm1AndPopulationLS

variable {X Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Empirical Gram matrix `G̃` of candidate models `f : Fin l → X → Y` on unlabeled target
sample `x' : Fin m → X` (Algorithm 1, Step 2). -/
noncomputable def empGramMatrix {l m : ℕ} (f : Fin l → X → Y) (x' : Fin m → X) :
    Matrix (Fin l) (Fin l) ℝ :=
  Matrix.of (fun i j ↦ (m : ℝ)⁻¹ * ∑ k : Fin m, ⟪f i (x' k), f j (x' k)⟫_ℝ)

theorem empGramMatrix_def {l m : ℕ} (f : Fin l → X → Y) (x' : Fin m → X) :
    empGramMatrix f x' =
      Matrix.of (fun i j ↦ (m : ℝ)⁻¹ * ∑ k : Fin m, ⟪f i (x' k), f j (x' k)⟫_ℝ) := by
  rw [empGramMatrix]

@[simp, grind =]
theorem empGramMatrix_apply {l m : ℕ} (f : Fin l → X → Y) (x' : Fin m → X) (i j : Fin l) :
    empGramMatrix f x' i j = (m : ℝ)⁻¹ * ∑ k : Fin m, ⟪f i (x' k), f j (x' k)⟫_ℝ := by
  rw [empGramMatrix_def, Matrix.of_apply]

/-- Empirical importance-weighted right-hand side vector `g̃` on labeled source sample `(x, y)`
(Algorithm 1, Step 2). -/
noncomputable def empRhsVector {l n : ℕ} (f : Fin l → X → Y) (β : X → ℝ)
    (x : Fin n → X) (y : Fin n → Y) : Fin l → ℝ :=
  fun i ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, β (x k) * ⟪y k, f i (x k)⟫_ℝ

theorem empRhsVector_def {l n : ℕ} (f : Fin l → X → Y) (β : X → ℝ)
    (x : Fin n → X) (y : Fin n → Y) :
    empRhsVector f β x y = fun i ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, β (x k) * ⟪y k, f i (x k)⟫_ℝ := by
  ext i
  rw [empRhsVector]

@[simp, grind =]
theorem empRhsVector_apply {l n : ℕ} (f : Fin l → X → Y) (β : X → ℝ)
    (x : Fin n → X) (y : Fin n → Y) (i : Fin l) :
    empRhsVector f β x y i = (n : ℝ)⁻¹ * ∑ k : Fin n, β (x k) * ⟪y k, f i (x k)⟫_ℝ := by
  rw [empRhsVector_def]

/-- Empirical IWA aggregation weights `c̃ = G̃⁻¹ g̃` (Algorithm 1, Step 2). -/
noncomputable def iwaWeights {l m n : ℕ} (f : Fin l → X → Y) (β : X → ℝ)
    (x : Fin n → X) (y : Fin n → Y) (x' : Fin m → X) : Fin l → ℝ :=
  (empGramMatrix f x')⁻¹ *ᵥ empRhsVector f β x y

theorem iwaWeights_def {l m n : ℕ} (f : Fin l → X → Y) (β : X → ℝ)
    (x : Fin n → X) (y : Fin n → Y) (x' : Fin m → X) :
    iwaWeights f β x y x' = (empGramMatrix f x')⁻¹ *ᵥ empRhsVector f β x y := by
  rw [iwaWeights]

@[simp, grind =]
theorem iwaWeights_apply {l m n : ℕ} (f : Fin l → X → Y) (β : X → ℝ)
    (x : Fin n → X) (y : Fin n → Y) (x' : Fin m → X) (i : Fin l) :
    iwaWeights f β x y x' i = ((empGramMatrix f x')⁻¹ *ᵥ empRhsVector f β x y) i := by
  rw [iwaWeights_def]

/-- Aggregated model `f̃ = ∑ i, c̃_i • f_i` returned by Algorithm 1 (`\label{algo:IWLSLA}`). -/
noncomputable def iwaAggregation {l m n : ℕ} (f : Fin l → X → Y) (β : X → ℝ)
    (x : Fin n → X) (y : Fin n → Y) (x' : Fin m → X) (z : X) : Y :=
  ∑ i : Fin l, iwaWeights f β x y x' i • f i z

theorem iwaAggregation_def {l m n : ℕ} (f : Fin l → X → Y) (β : X → ℝ)
    (x : Fin n → X) (y : Fin n → Y) (x' : Fin m → X) :
    iwaAggregation f β x y x' = fun z ↦ ∑ i : Fin l, iwaWeights f β x y x' i • f i z := by
  ext z
  rw [iwaAggregation]

@[simp, grind =]
theorem iwaAggregation_apply {l m n : ℕ} (f : Fin l → X → Y) (β : X → ℝ)
    (x : Fin n → X) (y : Fin n → Y) (x' : Fin m → X) (z : X) :
    iwaAggregation f β x y x' z = ∑ i : Fin l, iwaWeights f β x y x' i • f i z := by
  rw [iwaAggregation_def]

variable [MeasurableSpace X]

/-- Population Gram matrix `G = (⟨f_i, f_j⟩_{L²(q_X)})_{i,j}` (Section 3). -/
noncomputable def popGramMatrix {l : ℕ} (qX : Measure X) (f : Fin l → X → Y) :
    Matrix (Fin l) (Fin l) ℝ :=
  Matrix.of (fun i j ↦ ∫ x, ⟪f i x, f j x⟫_ℝ ∂qX)

theorem popGramMatrix_def {l : ℕ} (qX : Measure X) (f : Fin l → X → Y) :
    popGramMatrix qX f = Matrix.of (fun i j ↦ ∫ x, ⟪f i x, f j x⟫_ℝ ∂qX) := by
  rw [popGramMatrix]

@[simp, grind =]
theorem popGramMatrix_apply {l : ℕ} (qX : Measure X) (f : Fin l → X → Y) (i j : Fin l) :
    popGramMatrix qX f i j = ∫ x, ⟪f i x, f j x⟫_ℝ ∂qX := by
  rw [popGramMatrix_def, Matrix.of_apply]

/-- Population Gram matrix `G` is symmetric (`Gᵀ = G`). -/
theorem popGramMatrix_transpose {l : ℕ} (qX : Measure X) (f : Fin l → X → Y) :
    (popGramMatrix qX f)ᵀ = popGramMatrix qX f := by
  ext i j
  simp only [transpose_apply, popGramMatrix_apply]
  refine integral_congr_ae (ae_of_all _ fun x ↦ real_inner_comm _ _)

/-- Population right-hand side vector `ḡ = (∫ x, β x * ⟪f_p x, f_i x⟫ ∂p_X)_i` (Section 3). -/
noncomputable def popRhsVector {l : ℕ} (pX : Measure X) (β : X → ℝ)
    (f : Fin l → X → Y) (f_p : X → Y) : Fin l → ℝ :=
  fun i ↦ ∫ x, β x * ⟪f_p x, f i x⟫_ℝ ∂pX

theorem popRhsVector_def {l : ℕ} (pX : Measure X) (β : X → ℝ)
    (f : Fin l → X → Y) (f_p : X → Y) :
    popRhsVector pX β f f_p = fun i ↦ ∫ x, β x * ⟪f_p x, f i x⟫_ℝ ∂pX := by
  ext i
  rw [popRhsVector]

@[simp, grind =]
theorem popRhsVector_apply {l : ℕ} (pX : Measure X) (β : X → ℝ)
    (f : Fin l → X → Y) (f_p : X → Y) (i : Fin l) :
    popRhsVector pX β f f_p i = ∫ x, β x * ⟪f_p x, f i x⟫_ℝ ∂pX := by
  rw [popRhsVector_def]

/-- Ideal population aggregation weights `c* = G⁻¹ ḡ` (Section 3 & Lemma 4). -/
noncomputable def idealWeights {l : ℕ} (qX pX : Measure X) (β : X → ℝ)
    (f : Fin l → X → Y) (f_p : X → Y) : Fin l → ℝ :=
  (popGramMatrix qX f)⁻¹ *ᵥ popRhsVector pX β f f_p

theorem idealWeights_def {l : ℕ} (qX pX : Measure X) (β : X → ℝ)
    (f : Fin l → X → Y) (f_p : X → Y) :
    idealWeights qX pX β f f_p = (popGramMatrix qX f)⁻¹ *ᵥ popRhsVector pX β f f_p := by
  rw [idealWeights]

@[simp, grind =]
theorem idealWeights_apply {l : ℕ} (qX pX : Measure X) (β : X → ℝ)
    (f : Fin l → X → Y) (f_p : X → Y) (i : Fin l) :
    idealWeights qX pX β f f_p i = ((popGramMatrix qX f)⁻¹ *ᵥ popRhsVector pX β f f_p) i := by
  rw [idealWeights_def]

/-- Optimal linear aggregation `f* = ∑ i, c*_i • f_i` (Section 2 & Lemma 4). -/
noncomputable def idealAggregation {l : ℕ} (qX pX : Measure X) (β : X → ℝ)
    (f : Fin l → X → Y) (f_p : X → Y) (x : X) : Y :=
  ∑ i : Fin l, idealWeights qX pX β f f_p i • f i x

theorem idealAggregation_def {l : ℕ} (qX pX : Measure X) (β : X → ℝ)
    (f : Fin l → X → Y) (f_p : X → Y) :
    idealAggregation qX pX β f f_p =
      fun x ↦ ∑ i : Fin l, idealWeights qX pX β f f_p i • f i x := by
  ext x
  rw [idealAggregation]

@[simp, grind =]
theorem idealAggregation_apply {l : ℕ} (qX pX : Measure X) (β : X → ℝ)
    (f : Fin l → X → Y) (f_p : X → Y) (x : X) :
    idealAggregation qX pX β f f_p x =
      ∑ i : Fin l, idealWeights qX pX β f f_p i • f i x := by
  rw [idealAggregation_def]

/-- Under covariate shift and bounded density ratio `β`,
`popRhsVector p.fst β f (sourceRegressionFn p)` equals the target inner-product vector
`(∫ x, ⟪targetRegressionFn q x, f i x⟫_ℝ ∂q.fst)_i`. -/
theorem popRhsVector_eq_target [MeasurableSpace Y]
    [StandardBorelSpace Y]
    {p q : Measure (X × Y)} [IsFiniteMeasure p] [IsFiniteMeasure q]
    (hcs : HasCovariateShift p q) {β : X → ℝ} {B : ℝ} (hbdr : HasBoundedDensityRatio p q β B)
    {l : ℕ} (f : Fin l → X → Y) (i : Fin l) :
    popRhsVector p.fst β f (sourceRegressionFn p) i =
      ∫ x, ⟪targetRegressionFn q x, f i x⟫_ℝ ∂q.fst := by
  rw [popRhsVector_apply, hbdr.integral_eq (fun x ↦ ⟪targetRegressionFn q x, f i x⟫_ℝ)]
  refine integral_congr_ae ?_
  filter_upwards [hcs.sourceRegressionFn_ae_eq] with x hx
  simp [smul_eq_mul, hx]

private lemma integrable_inner_of_sq_integrable {qX : Measure X}
    {g₁ g₂ : X → Y} (hg₁_meas : AEStronglyMeasurable g₁ qX)
    (hg₂_meas : AEStronglyMeasurable g₂ qX)
    (hg₁_sq : Integrable (fun x ↦ ‖g₁ x‖ ^ 2) qX)
    (hg₂_sq : Integrable (fun x ↦ ‖g₂ x‖ ^ 2) qX) :
    Integrable (fun x ↦ ⟪g₁ x, g₂ x⟫_ℝ) qX := by
  refine Integrable.mono' ((hg₁_sq.add hg₂_sq).const_mul (1 / 2 : ℝ))
    (hg₁_meas.inner hg₂_meas) ?_
  filter_upwards with x
  have hcs : |⟪g₁ x, g₂ x⟫_ℝ| ≤ ‖g₁ x‖ * ‖g₂ x‖ := abs_real_inner_le_norm _ _
  have ham : ‖g₁ x‖ * ‖g₂ x‖ ≤ (1 / 2 : ℝ) * (‖g₁ x‖ ^ 2 + ‖g₂ x‖ ^ 2) := by
    nlinarith [sq_nonneg (‖g₁ x‖ - ‖g₂ x‖)]
  exact (Real.norm_eq_abs _ ▸ hcs).trans ham

private lemma integrable_linearComb_sq {l : ℕ} {qX : Measure X}
    {f : Fin l → X → Y} (hf_meas : ∀ i, AEStronglyMeasurable (f i) qX)
    (hf_sq : ∀ i, Integrable (fun x ↦ ‖f i x‖ ^ 2) qX) (c : Fin l → ℝ) :
    Integrable (fun x ↦ ‖∑ i : Fin l, c i • f i x‖ ^ 2) qX := by
  have hmeas : AEStronglyMeasurable (fun x ↦ ∑ i : Fin l, c i • f i x) qX :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ (hf_meas i).const_smul (c i)
  have hsum_int : Integrable (fun x ↦ (l : ℝ) * ∑ i : Fin l, c i ^ 2 * ‖f i x‖ ^ 2) qX :=
    (MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
      (hf_sq i).const_mul (c i ^ 2)).const_mul (l : ℝ)
  refine Integrable.mono' hsum_int (hmeas.norm.pow 2) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have htri : ‖∑ i : Fin l, c i • f i x‖ ≤ ∑ i : Fin l, |c i| * ‖f i x‖ := by
    refine (norm_sum_le Finset.univ fun i ↦ c i • f i x).trans_eq ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
  have hsq :
      (∑ i : Fin l, |c i| * ‖f i x‖) ^ 2 ≤
        (l : ℝ) * ∑ i : Fin l, (|c i| * ‖f i x‖) ^ 2 := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin l ↦ |c i| * ‖f i x‖)
  refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (hsq.trans_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_pow, sq_abs]

/-- Quadratic expansion of the `L²(qX)` approximation error `∫ x, ‖∑ i, c i • f i x - f_q x‖^2 ∂qX`
in terms of the population Gram matrix `G` and target inner-product vector. -/
theorem l2SqError_expand {l : ℕ} {qX : Measure X}
    {f : Fin l → X → Y} (hf_meas : ∀ i, AEStronglyMeasurable (f i) qX)
    (hf_sq : ∀ i, Integrable (fun x ↦ ‖f i x‖ ^ 2) qX)
    {f_q : X → Y} (hfq_meas : AEStronglyMeasurable f_q qX)
    (hfq_sq : Integrable (fun x ↦ ‖f_q x‖ ^ 2) qX)
    (c : Fin l → ℝ) :
    ∫ x, ‖(∑ i : Fin l, c i • f i x) - f_q x‖ ^ 2 ∂qX =
      dotProduct c (popGramMatrix qX f *ᵥ c) -
        2 * dotProduct c (fun i ↦ ∫ x, ⟪f_q x, f i x⟫_ℝ ∂qX) +
        ∫ x, ‖f_q x‖ ^ 2 ∂qX := by
  have h_pt (x : X) :
      ‖(∑ i : Fin l, c i • f i x) - f_q x‖ ^ 2 =
        (∑ i : Fin l, ∑ j : Fin l, (c i * c j) * ⟪f i x, f j x⟫_ℝ) -
          2 * (∑ i : Fin l, c i * ⟪f_q x, f i x⟫_ℝ) + ‖f_q x‖ ^ 2 := by
    rw [norm_sub_sq_real]
    have h1 : ‖∑ i : Fin l, c i • f i x‖ ^ 2 =
        ∑ i : Fin l, ∑ j : Fin l, (c i * c j) * ⟪f i x, f j x⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right]
      ring
    have h2 : 2 * ⟪∑ i : Fin l, c i • f i x, f_q x⟫_ℝ =
        2 * ∑ i : Fin l, c i * ⟪f_q x, f i x⟫_ℝ := by
      rw [sum_inner]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left, real_inner_comm]
    rw [h1, h2]
  simp_rw [h_pt]
  have h_int1 :
      Integrable (fun x ↦ ∑ i : Fin l, ∑ j : Fin l, (c i * c j) * ⟪f i x, f j x⟫_ℝ) qX :=
    MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
        (integrable_inner_of_sq_integrable (hf_meas i) (hf_meas j) (hf_sq i) (hf_sq j)).const_mul _
  have h_int2_base : Integrable (fun x ↦ ∑ i : Fin l, c i * ⟪f_q x, f i x⟫_ℝ) qX :=
    MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_inner_of_sq_integrable hfq_meas (hf_meas i) hfq_sq (hf_sq i)).const_mul _
  have h_int2 : Integrable (fun x ↦ 2 * ∑ i : Fin l, c i * ⟪f_q x, f i x⟫_ℝ) qX := by
    simpa only [Pi.mul_apply] using h_int2_base.const_mul 2
  have h_sub_int :
      Integrable
        (fun x ↦ (∑ i : Fin l, ∑ j : Fin l, (c i * c j) * ⟪f i x, f j x⟫_ℝ) -
          2 * (∑ i : Fin l, c i * ⟪f_q x, f i x⟫_ℝ))
        qX :=
    h_int1.sub h_int2
  rw [integral_add h_sub_int hfq_sq, integral_sub h_int1 h_int2, integral_const_mul]
  congr 1
  congr 1
  · rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
        (integrable_inner_of_sq_integrable (hf_meas i) (hf_meas j) (hf_sq i) (hf_sq j)).const_mul _]
    simp only [dotProduct, mulVec, popGramMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦
      (integrable_inner_of_sq_integrable (hf_meas i) (hf_meas j) (hf_sq i) (hf_sq j)).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]
    ring
  · congr 1
    rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
      (integrable_inner_of_sq_integrable hfq_meas (hf_meas i) hfq_sq (hf_sq i)).const_mul _]
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _

/-- Coordinate partial derivative of the `L²(qX)` least-squares objective (Lemma 4 proof):
`∂/∂c_i ∫ x, ‖∑ j, c_j • f_j(x) - f_q(x)‖^2 ∂qX = 2 * ((G *ᵥ c)_i - ∫ x, ⟪f_q(x), f_i(x)⟫ ∂qX)`. -/
theorem hasDerivAt_l2SqError_update {l : ℕ} {qX : Measure X}
    {f : Fin l → X → Y} (hf_meas : ∀ i, AEStronglyMeasurable (f i) qX)
    (hf_sq : ∀ i, Integrable (fun x ↦ ‖f i x‖ ^ 2) qX)
    {f_q : X → Y} (hfq_meas : AEStronglyMeasurable f_q qX)
    (hfq_sq : Integrable (fun x ↦ ‖f_q x‖ ^ 2) qX)
    (c : Fin l → ℝ) (i : Fin l) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ x, ‖(∑ j : Fin l, Function.update c i t j • f j x) - f_q x‖ ^ 2 ∂qX)
      (2 * ((popGramMatrix qX f *ᵥ c) i - ∫ x, ⟪f_q x, f i x⟫_ℝ ∂qX))
      (c i) := by
  let G := popGramMatrix qX f
  let b : Fin l → ℝ := fun k ↦ ∫ x, ⟪f_q x, f k x⟫_ℝ ∂qX
  let c₀ : Fin l → ℝ := Function.update c i 0
  have h_eq (t : ℝ) :
      ∫ x, ‖(∑ j : Fin l, Function.update c i t j • f j x) - f_q x‖ ^ 2 ∂qX =
        G i i * t ^ 2 +
          2 * ((∑ j ∈ Finset.univ.erase i, G i j * c j) - b i) * t +
          (dotProduct c₀ (G *ᵥ c₀) - 2 * dotProduct c₀ b + ∫ x, ‖f_q x‖ ^ 2 ∂qX) := by
    rw [l2SqError_expand hf_meas hf_sq hfq_meas hfq_sq (Function.update c i t)]
    have hG_sym : ∀ j k, G j k = G k j := fun j k ↦ by
      dsimp only [G]
      rw [popGramMatrix_apply, popGramMatrix_apply]
      exact integral_congr_ae (ae_of_all _ fun x ↦ real_inner_comm _ _)
    have h_quad :
        dotProduct (Function.update c i t) (G *ᵥ Function.update c i t) =
          G i i * t ^ 2 + 2 * (∑ j ∈ Finset.univ.erase i, G i j * c j) * t +
            dotProduct c₀ (G *ᵥ c₀) := by
      have h_decomp (u : Fin l → ℝ) :
          dotProduct u (G *ᵥ u) =
            G i i * u i ^ 2 + 2 * (∑ j ∈ Finset.univ.erase i, G i j * u j) * u i +
              ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i, u j * G j k * u k := by
        simp only [dotProduct, mulVec, Finset.mul_sum]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have h_row_i :
            ∑ x : Fin l, u i * (G i x * u x) =
              G i i * u i ^ 2 + (∑ j ∈ Finset.univ.erase i, G i j * u j) * u i := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_mul]
          congr 1
          · ring
          · refine Finset.sum_congr rfl fun j _ ↦ by ring
        have h_other_rows :
            ∑ j ∈ Finset.univ.erase i, ∑ k : Fin l, u j * (G j k * u k) =
              (∑ j ∈ Finset.univ.erase i, G i j * u j) * u i +
                ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i, u j * G j k * u k := by
          have h_split :
              ∑ j ∈ Finset.univ.erase i, ∑ k : Fin l, u j * (G j k * u k) =
                ∑ j ∈ Finset.univ.erase i,
                  (u j * (G j i * u i) + ∑ k ∈ Finset.univ.erase i, u j * (G j k * u k)) :=
            Finset.sum_congr rfl fun j _ ↦
              (Finset.add_sum_erase _ (fun k ↦ u j * (G j k * u k)) (Finset.mem_univ i)).symm
          rw [h_split, Finset.sum_add_distrib, Finset.sum_mul]
          congr 1
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hG_sym j i]
            ring
          · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
        rw [h_row_i, h_other_rows]
        conv_rhs => rw [← Finset.mul_sum]
        ring
      have h_upd := h_decomp (Function.update c i t)
      have h_c0 := h_decomp c₀
      have hc₀_i : c₀ i = 0 := Function.update_self i 0 c
      have h_upd_i : Function.update c i t i = t := Function.update_self i t c
      have h_upd_erase : ∀ j ∈ Finset.univ.erase i, Function.update c i t j = c j :=
        fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) t c
      have hc₀_erase : ∀ j ∈ Finset.univ.erase i, c₀ j = c j :=
        fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) 0 c
      rw [h_upd_i] at h_upd
      rw [hc₀_i] at h_c0
      have h_sum1 : ∑ j ∈ Finset.univ.erase i, G i j * Function.update c i t j =
          ∑ j ∈ Finset.univ.erase i, G i j * c j :=
        Finset.sum_congr rfl fun j hj ↦ by rw [h_upd_erase j hj]
      have h_sum2 :
          ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
            Function.update c i t j * G j k * Function.update c i t k =
          ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i, c₀ j * G j k * c₀ k :=
        Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ by
          rw [h_upd_erase j hj, h_upd_erase k hk, hc₀_erase j hj, hc₀_erase k hk]
      rw [h_sum1, h_sum2] at h_upd
      linarith
    have h_lin : dotProduct (Function.update c i t) b = b i * t + dotProduct c₀ b := by
      simp only [dotProduct]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ (fun j ↦ c₀ j * b j) (Finset.mem_univ i)]
      have hc₀_i : c₀ i = 0 := Function.update_self i 0 c
      have h_upd_i : Function.update c i t i = t := Function.update_self i t c
      rw [h_upd_i, hc₀_i, zero_mul, zero_add]
      have h_er : ∑ j ∈ Finset.univ.erase i, Function.update c i t j * b j =
          ∑ j ∈ Finset.univ.erase i, c₀ j * b j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : j ≠ i := Finset.ne_of_mem_erase hj
        dsimp only [c₀]
        rw [Function.update_of_ne hne t c, Function.update_of_ne hne 0 c]
      rw [h_er]
      ring
    rw [h_quad, h_lin]
    ring
  have h_fn_eq :
      (fun t : ℝ ↦ ∫ x, ‖(∑ j : Fin l, Function.update c i t j • f j x) - f_q x‖ ^ 2 ∂qX) =
        fun t : ℝ ↦ G i i * t ^ 2 +
          2 * ((∑ j ∈ Finset.univ.erase i, G i j * c j) - b i) * t +
          (dotProduct c₀ (G *ᵥ c₀) - 2 * dotProduct c₀ b + ∫ x, ‖f_q x‖ ^ 2 ∂qX) :=
    funext h_eq
  rw [h_fn_eq]
  have hd1 : HasDerivAt (fun t : ℝ ↦ G i i * t ^ 2) (G i i * (2 * c i)) (c i) := by
    simpa using (hasDerivAt_pow 2 (c i)).const_mul (G i i)
  have hd2 : HasDerivAt (fun t : ℝ ↦ 2 * ((∑ j ∈ Finset.univ.erase i, G i j * c j) - b i) * t)
      (2 * ((∑ j ∈ Finset.univ.erase i, G i j * c j) - b i)) (c i) := by
    simpa using (hasDerivAt_id (c i)).const_mul
      (2 * ((∑ j ∈ Finset.univ.erase i, G i j * c j) - b i))
  have hd3 : HasDerivAt
      (fun _ : ℝ ↦ dotProduct c₀ (G *ᵥ c₀) - 2 * dotProduct c₀ b + ∫ x, ‖f_q x‖ ^ 2 ∂qX)
      0 (c i) :=
    hasDerivAt_const _ _
  refine ((hd1.add hd2).add hd3).congr_deriv ?_
  have h_row : (G *ᵥ c) i = G i i * c i + ∑ j ∈ Finset.univ.erase i, G i j * c j := by
    simp only [mulVec, dotProduct]
    exact (Finset.add_sum_erase Finset.univ (fun j ↦ G i j * c j) (Finset.mem_univ i)).symm
  rw [h_row]
  ring

/-- **Lemma 4 (`\label{lem:least_squares_sol}`)**:
When the population Gram matrix `G = popGramMatrix q.fst f` is invertible (`IsUnit G.det`), the
ideal weights `c* = idealWeights q.fst p.fst β f (sourceRegressionFn p) = G⁻¹ ḡ` minimize
`c ↦ targetRisk q (fun x ↦ ∑ i, c i • f i x)` over `Fin l → ℝ`, with exact quadratic excess
`dotProduct (c - c*) (G *ᵥ (c - c*))`. -/
theorem least_squares_sol [MeasurableSpace Y] [TopologicalSpace.SeparableSpace Y] [BorelSpace Y]
    [CompleteSpace Y]
    {p q : Measure (X × Y)} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {y₀ : ℝ} (hbl : HasBoundedLabels q y₀)
    (hcs : HasCovariateShift p q) {β : X → ℝ} {B : ℝ} (hbdr : HasBoundedDensityRatio p q β B)
    {l : ℕ} {f : Fin l → X → Y}
    (hf_meas : ∀ i, AEStronglyMeasurable (f i) q.fst)
    (hf_sq : ∀ i, Integrable (fun x ↦ ‖f i x‖ ^ 2) q.fst)
    (hG : IsUnit (popGramMatrix q.fst f).det)
    (c : Fin l → ℝ) :
    let cStar := idealWeights q.fst p.fst β f (sourceRegressionFn p)
    targetRisk q (fun x ↦ ∑ i : Fin l, c i • f i x) -
        targetRisk q (fun x ↦ ∑ i : Fin l, cStar i • f i x) =
      dotProduct (c - cStar) (popGramMatrix q.fst f *ᵥ (c - cStar)) ∧
    targetRisk q (fun x ↦ ∑ i : Fin l, cStar i • f i x) ≤
      targetRisk q (fun x ↦ ∑ i : Fin l, c i • f i x) := by
  intro cStar
  have hy_int : Integrable (fun z : X × Y ↦ z.2) q := integrable_snd_of_hasBoundedLabels hbl
  have hreg_eq : (fun x ↦ ∫ y, y ∂(q.condKernel x)) = targetRegressionFn q :=
    funext fun x ↦ (targetRegressionFn_def q x ▸ regressionFn_def q x).symm
  have hfq_meas : AEStronglyMeasurable (targetRegressionFn q) q.fst :=
    hreg_eq ▸ hy_int.integral_condKernel.aestronglyMeasurable
  have hfq_sq : Integrable (fun x ↦ ‖targetRegressionFn q x‖ ^ 2) q.fst := by
    simpa only [targetRegressionFn_def] using integrable_regressionFn_sq hbl
  have hc_meas : AEStronglyMeasurable (fun x ↦ ∑ i : Fin l, c i • f i x) q.fst :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ (hf_meas i).const_smul (c i)
  have hcStar_meas : AEStronglyMeasurable (fun x ↦ ∑ i : Fin l, cStar i • f i x) q.fst :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ (hf_meas i).const_smul (cStar i)
  have hc_sq : Integrable (fun x ↦ ‖∑ i : Fin l, c i • f i x‖ ^ 2) q.fst :=
    integrable_linearComb_sq hf_meas hf_sq c
  have hcStar_sq : Integrable (fun x ↦ ‖∑ i : Fin l, cStar i • f i x‖ ^ 2) q.fst :=
    integrable_linearComb_sq hf_meas hf_sq cStar
  let G := popGramMatrix q.fst f
  let b : Fin l → ℝ := fun i ↦ ∫ x, ⟪targetRegressionFn q x, f i x⟫_ℝ ∂q.fst
  have hb_eq : b = popRhsVector p.fst β f (sourceRegressionFn p) := by
    ext i
    exact (popRhsVector_eq_target hcs hbdr f i).symm
  have hGcStar : G *ᵥ cStar = b := by
    dsimp only [cStar]
    rw [hb_eq, idealWeights_def, mulVec_mulVec, mul_nonsing_inv G hG, one_mulVec]
  have hG_sym : Gᵀ = G := popGramMatrix_transpose q.fst f
  have h_quad_eq :
      (dotProduct c (G *ᵥ c) - 2 * dotProduct c b + ∫ x, ‖targetRegressionFn q x‖ ^ 2 ∂q.fst) -
        (dotProduct cStar (G *ᵥ cStar) - 2 * dotProduct cStar b +
          ∫ x, ‖targetRegressionFn q x‖ ^ 2 ∂q.fst) =
        dotProduct (c - cStar) (G *ᵥ (c - cStar)) := by
    have h_sym_dot : dotProduct cStar (G *ᵥ c) = dotProduct c (G *ᵥ cStar) := by
      conv_lhs => rw [dotProduct_mulVec, ← hG_sym, vecMul_transpose, dotProduct_comm]
    rw [← hGcStar, mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct]
    linarith
  have h_diff :
      targetRisk q (fun x ↦ ∑ i : Fin l, c i • f i x) -
        targetRisk q (fun x ↦ ∑ i : Fin l, cStar i • f i x) =
      dotProduct (c - cStar) (G *ᵥ (c - cStar)) := by
    have h1 := targetRisk_sub_eq_integral_sq hbl hc_meas hc_sq
    have h2 := targetRisk_sub_eq_integral_sq hbl hcStar_meas hcStar_sq
    rw [l2SqError_expand hf_meas hf_sq hfq_meas hfq_sq c] at h1
    rw [l2SqError_expand hf_meas hf_sq hfq_meas hfq_sq cStar] at h2
    linarith
  refine ⟨h_diff, ?_⟩
  set d := c - cStar
  have h_nonneg : 0 ≤ dotProduct d (G *ᵥ d) := by
    have h_zero := l2SqError_expand hf_meas hf_sq
      (aestronglyMeasurable_zero : AEStronglyMeasurable (0 : X → Y) q.fst)
      (by simp) d
    simp only [Pi.zero_apply, sub_zero, inner_zero_left, integral_zero] at h_zero
    have h_simp :
        (dotProduct d (popGramMatrix q.fst f *ᵥ d) - 2 * dotProduct d (fun _ : Fin l ↦ (0 : ℝ)) +
          ∫ _ : X, ‖(0 : Y)‖ ^ 2 ∂q.fst) = dotProduct d (G *ᵥ d) := by
      simp [G]
    rw [← h_simp, ← h_zero]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  linarith

/-- Uniqueness of the optimal aggregation weights `c*` in Lemma 4 when `popGramMatrix q.fst f`
is invertible. -/
theorem least_squares_sol_unique [MeasurableSpace Y] [TopologicalSpace.SeparableSpace Y]
    [BorelSpace Y] [CompleteSpace Y]
    {p q : Measure (X × Y)} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {y₀ : ℝ} (hbl : HasBoundedLabels q y₀)
    (hcs : HasCovariateShift p q) {β : X → ℝ} {B : ℝ} (hbdr : HasBoundedDensityRatio p q β B)
    {l : ℕ} {f : Fin l → X → Y}
    (hf_meas : ∀ i, AEStronglyMeasurable (f i) q.fst)
    (hf_sq : ∀ i, Integrable (fun x ↦ ‖f i x‖ ^ 2) q.fst)
    (hG : IsUnit (popGramMatrix q.fst f).det)
    (c : Fin l → ℝ) :
    let cStar := idealWeights q.fst p.fst β f (sourceRegressionFn p)
    targetRisk q (fun x ↦ ∑ i : Fin l, c i • f i x) ≤
      targetRisk q (fun x ↦ ∑ i : Fin l, cStar i • f i x) ↔ c = cStar := by
  intro cStar
  constructor
  · intro hle
    have hsol := least_squares_sol hbl hcs hbdr hf_meas hf_sq hG c
    dsimp only at hsol
    set d := c - cStar
    have hd_quad_zero : dotProduct d (popGramMatrix q.fst f *ᵥ d) = 0 := by linarith
    have hd_sq : Integrable (fun x ↦ ‖∑ i : Fin l, d i • f i x‖ ^ 2) q.fst :=
      integrable_linearComb_sq hf_meas hf_sq d
    have h_int_zero : ∫ x, ‖∑ i : Fin l, d i • f i x‖ ^ 2 ∂q.fst = 0 := by
      have h_zero := l2SqError_expand hf_meas hf_sq
        (aestronglyMeasurable_zero : AEStronglyMeasurable (0 : X → Y) q.fst)
        (by simp) d
      simp only [Pi.zero_apply, sub_zero, inner_zero_left, integral_zero] at h_zero
      have h_simp :
          (dotProduct d (popGramMatrix q.fst f *ᵥ d) -
            2 * dotProduct d (fun _ : Fin l ↦ (0 : ℝ)) +
            ∫ _ : X, ‖(0 : Y)‖ ^ 2 ∂q.fst) = 0 := by
        simp [hd_quad_zero]
      rw [h_zero, h_simp]
    have hae_zero : ∀ᵐ x ∂q.fst, ∑ i : Fin l, d i • f i x = 0 := by
      have hae_sq := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hd_sq).1 h_int_zero
      filter_upwards [hae_sq] with x hx
      simpa using hx
    have hGd_zero : popGramMatrix q.fst f *ᵥ d = 0 := by
      ext i
      simp only [mulVec, dotProduct, popGramMatrix_apply, Pi.zero_apply]
      have h_int_sum :
          (∑ j : Fin l, (∫ x, ⟪f i x, f j x⟫_ℝ ∂q.fst) * d j) =
            ∫ x, ⟪f i x, ∑ j : Fin l, d j • f j x⟫_ℝ ∂q.fst := by
        have h_term : ∀ j : Fin l,
            Integrable (fun x ↦ ⟪f i x, f j x⟫_ℝ * d j) q.fst := fun j ↦
          (integrable_inner_of_sq_integrable (hf_meas i) (hf_meas j) (hf_sq i) (hf_sq j)).mul_const
            _
        simp_rw [← integral_mul_const]
        rw [← MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ h_term j]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_smul_right]
        ring
      rw [h_int_sum]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae_zero] with x hx
      rw [hx, inner_zero_right]
      rfl
    have hd_zero : d = 0 := by
      calc
        d = (popGramMatrix q.fst f)⁻¹ *ᵥ (popGramMatrix q.fst f *ᵥ d) := by
          rw [mulVec_mulVec, nonsing_inv_mul _ hG, one_mulVec]
        _ = (popGramMatrix q.fst f)⁻¹ *ᵥ 0 := by rw [hGd_zero]
        _ = 0 := mulVec_zero _
    exact sub_eq_zero.1 hd_zero
  · intro h_eq
    rw [h_eq]

/-- **Relation to model selection (`\label{eq:relation_to_selection}`), binary combinations**:
the optimal linear aggregation `f*` has target risk at most the infimum over `{0, 1}`-weighted
combinations `∑ i, (c i : ℝ) • f i`. -/
theorem targetRisk_opt_le_binary [MeasurableSpace Y] [TopologicalSpace.SeparableSpace Y]
    [BorelSpace Y] [CompleteSpace Y]
    {p q : Measure (X × Y)} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {y₀ : ℝ} (hbl : HasBoundedLabels q y₀)
    (hcs : HasCovariateShift p q) {β : X → ℝ} {B : ℝ} (hbdr : HasBoundedDensityRatio p q β B)
    {l : ℕ} {f : Fin l → X → Y}
    (hf_meas : ∀ i, AEStronglyMeasurable (f i) q.fst)
    (hf_sq : ∀ i, Integrable (fun x ↦ ‖f i x‖ ^ 2) q.fst)
    (hG : IsUnit (popGramMatrix q.fst f).det) :
    targetRisk q (idealAggregation q.fst p.fst β f (sourceRegressionFn p)) ≤
      ⨅ c : Fin l → ({0, 1} : Set ℝ), targetRisk q (fun x ↦ ∑ i : Fin l, (c i : ℝ) • f i x) := by
  refine le_ciInf fun c ↦ ?_
  simpa only [idealAggregation_def] using
    (least_squares_sol hbl hcs hbdr hf_meas hf_sq hG (fun i ↦ (c i : ℝ))).2

/-- **Relation to model selection (`\label{eq:relation_to_selection}`), individual models**:
for every `i : Fin l`, the optimal linear aggregation `f*` has target risk at most
`targetRisk q (f i)`. -/
theorem targetRisk_opt_le_model [MeasurableSpace Y] [TopologicalSpace.SeparableSpace Y]
    [BorelSpace Y] [CompleteSpace Y]
    {p q : Measure (X × Y)} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {y₀ : ℝ} (hbl : HasBoundedLabels q y₀)
    (hcs : HasCovariateShift p q) {β : X → ℝ} {B : ℝ} (hbdr : HasBoundedDensityRatio p q β B)
    {l : ℕ} {f : Fin l → X → Y}
    (hf_meas : ∀ i, AEStronglyMeasurable (f i) q.fst)
    (hf_sq : ∀ i, Integrable (fun x ↦ ‖f i x‖ ^ 2) q.fst)
    (hG : IsUnit (popGramMatrix q.fst f).det)
    (i : Fin l) :
    targetRisk q (idealAggregation q.fst p.fst β f (sourceRegressionFn p)) ≤
      targetRisk q (f i) := by
  classical
  have hsol := least_squares_sol hbl hcs hbdr hf_meas hf_sq hG
    (Pi.single (M := fun _ : Fin l ↦ ℝ) i (1 : ℝ))
  dsimp only at hsol
  have hsingle :
      (fun x ↦ ∑ j : Fin l, Pi.single (M := fun _ : Fin l ↦ ℝ) i (1 : ℝ) j • f j x) = f i := by
    ext x
    simp
  rw [hsingle] at hsol
  rw [idealAggregation_def]
  exact hsol.2

/-- **Relation to model selection (`\label{eq:relation_to_selection}`), binary vs single model**:
when `l ≥ 1`, the infimum of `targetRisk q` over `{0, 1}`-weighted combinations is at most the
infimum over single candidate models `f i`. -/
theorem binary_inf_targetRisk_le_model_inf [MeasurableSpace Y]
    {q : Measure (X × Y)} {l : ℕ} [NeZero l] (f : Fin l → X → Y) :
    (⨅ c : Fin l → ({0, 1} : Set ℝ), targetRisk q (fun x ↦ ∑ i : Fin l, (c i : ℝ) • f i x)) ≤
      ⨅ i : Fin l, targetRisk q (f i) := by
  classical
  have h_bdd : BddBelow
      (Set.range fun c : Fin l → ({0, 1} : Set ℝ) ↦
        targetRisk q (fun x ↦ ∑ i : Fin l, (c i : ℝ) • f i x)) :=
    ⟨0, by rintro _ ⟨c, rfl⟩; exact targetRisk_nonneg q _⟩
  refine le_ciInf fun i ↦ ?_
  let cSingle : Fin l → ({0, 1} : Set ℝ) :=
    fun j ↦ if j = i then ⟨1, by simp⟩ else ⟨0, by simp⟩
  have hsingle : (fun x ↦ ∑ j : Fin l, (cSingle j : ℝ) • f j x) = f i := by
    ext x
    rw [Finset.sum_eq_single i]
    · simp [cSingle]
    · intro j _ hji
      simp [cSingle, hji]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  rw [← hsingle]
  exact ciInf_le h_bdd cSingle

/-- **Minimizer equivalence for Eq. (1) (`\label{eq:objective_wo_assumptions}`)**:
minimizing `targetRisk q (∑ i, c i • f i)` over `c : Fin l → ℝ` is equivalent to minimizing
`∫ x, ‖∑ i, c i • f i x - targetRegressionFn q x‖ ^ 2 ∂q.fst`. -/
theorem isMinOn_targetRisk_iff_l2Sq [MeasurableSpace Y] [TopologicalSpace.SeparableSpace Y]
    [BorelSpace Y] [CompleteSpace Y]
    {q : Measure (X × Y)} [IsProbabilityMeasure q] {y₀ : ℝ} (hbl : HasBoundedLabels q y₀)
    {l : ℕ} {f : Fin l → X → Y}
    (hf_meas : ∀ i, AEStronglyMeasurable (f i) q.fst)
    (hf_sq : ∀ i, Integrable (fun x ↦ ‖f i x‖ ^ 2) q.fst)
    (c₀ : Fin l → ℝ) :
    IsMinOn (fun c : Fin l → ℝ ↦ targetRisk q (fun x ↦ ∑ i : Fin l, c i • f i x)) Set.univ c₀ ↔
      IsMinOn
        (fun c : Fin l → ℝ ↦ ∫ x, ‖(∑ i : Fin l, c i • f i x) - targetRegressionFn q x‖ ^ 2 ∂q.fst)
        Set.univ c₀ := by
  have h_id (c : Fin l → ℝ) :
      targetRisk q (fun x ↦ ∑ i : Fin l, c i • f i x) - targetRisk q (targetRegressionFn q) =
        ∫ x, ‖(∑ i : Fin l, c i • f i x) - targetRegressionFn q x‖ ^ 2 ∂q.fst :=
    targetRisk_sub_eq_integral_sq hbl
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ (hf_meas i).const_smul (c i))
      (integrable_linearComb_sq hf_meas hf_sq c)
  simp only [isMinOn_iff, Set.mem_univ, forall_const]
  exact ⟨fun h c ↦ by linarith [h c, h_id c, h_id c₀],
    fun h c ↦ by linarith [h c, h_id c, h_id c₀]⟩

/-- **Minimizer equivalence for Eq. (2) (`\label{eq:core_representation}`)**:
under covariate shift and bounded density ratio, minimizing `targetRisk q (∑ i, c i • f i)` over
`c : Fin l → ℝ` is equivalent to minimizing the importance-weighted objective
`∫ x, β x * ‖∑ i, c i • f i x - sourceRegressionFn p x‖ ^ 2 ∂p.fst`. -/
theorem isMinOn_targetRisk_iff_iwSq [MeasurableSpace Y] [TopologicalSpace.SeparableSpace Y]
    [BorelSpace Y] [CompleteSpace Y]
    {p q : Measure (X × Y)} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {y₀ : ℝ} (hbl : HasBoundedLabels q y₀)
    (hcs : HasCovariateShift p q) {β : X → ℝ} {B : ℝ} (hbdr : HasBoundedDensityRatio p q β B)
    {l : ℕ} {f : Fin l → X → Y}
    (hf_meas : ∀ i, AEStronglyMeasurable (f i) q.fst)
    (hf_sq : ∀ i, Integrable (fun x ↦ ‖f i x‖ ^ 2) q.fst)
    (c₀ : Fin l → ℝ) :
    IsMinOn (fun c : Fin l → ℝ ↦ targetRisk q (fun x ↦ ∑ i : Fin l, c i • f i x)) Set.univ c₀ ↔
      IsMinOn
        (fun c : Fin l → ℝ ↦
          ∫ x, β x * ‖(∑ i : Fin l, c i • f i x) - sourceRegressionFn p x‖ ^ 2 ∂p.fst)
        Set.univ c₀ := by
  have h_id (c : Fin l → ℝ) :
      targetRisk q (fun x ↦ ∑ i : Fin l, c i • f i x) - targetRisk q (targetRegressionFn q) =
        ∫ x, β x * ‖(∑ i : Fin l, c i • f i x) - sourceRegressionFn p x‖ ^ 2 ∂p.fst :=
    targetRisk_sub_eq_iw_integral_sq hbl hcs hbdr
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ (hf_meas i).const_smul (c i))
      (integrable_linearComb_sq hf_meas hf_sq c)
  simp only [isMinOn_iff, Set.mem_univ, forall_const]
  exact ⟨fun h c ↦ by linarith [h c, h_id c, h_id c₀],
    fun h c ↦ by linarith [h c, h_id c, h_id c₀]⟩

end Algorithm1AndPopulationLS

end

end Papers.arxiv_2305_01281
