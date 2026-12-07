module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheyuan Hu, Zekun Shi, George Em
   Karniadakis, Kenji Kawaguchi, "Hutchinson Trace Estimation for High-Dimensional and
   High-Order Physics-Informed Neural Networks", arXiv:2312.14499 (v2),
   https://arxiv.org/abs/2312.14499, DOI: https://doi.org/10.1016/j.cma.2024.116883. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Definitions for Hutchinson Trace Estimation in High-Dimensional and High-Order PINNs

This module defines the mathematical objects, probe distributions, trace estimators, and
physics-informed neural network (PINN) residual loss functions studied in Z. Hu, Z. Shi,
G. E. Karniadakis, and K. Kawaguchi, *Hutchinson Trace Estimation for High-Dimensional and
High-Order Physics-Informed Neural Networks* (`arXiv:2312.14499v2`).

## Main declarations

- `Papers.arxiv_2312_14499.quadForm`: quadratic form $v^{\mathsf{T}} A v$ on $\mathbb{R}^d$.
- `Papers.arxiv_2312_14499.IsIsotropicProbe`,
  `Papers.arxiv_2312_14499.IsIsotropicProbe.integral_quadForm_eq_trace`: isotropic random
  vectors $\mathbb{E}[v v^{\mathsf{T}}] = I_d$ and the Hutchinson trace identity
  $\mathbb{E}[v^{\mathsf{T}} A v] = \mathrm{Tr}(A)$.
- `Papers.arxiv_2312_14499.IsRademacherVector`,
  `Papers.arxiv_2312_14499.IsStdGaussianVector`: i.i.d. Rademacher and standard Gaussian
  probe vectors in $\mathbb{R}^d$ with their second- and fourth-moment formulas.
- `Papers.arxiv_2312_14499.partialDeriv`, `Papers.arxiv_2312_14499.coordHessianMatrix`,
  `Papers.arxiv_2312_14499.fourthGrad`, `Papers.arxiv_2312_14499.biharmonic`:
  coordinate partial derivatives, Hessian matrix, fourth-order derivative tensor, and
  biharmonic operator $\Delta^2 u = \Delta(\Delta u)$ on `EuclideanSpace ℝ (Fin d)`.
- `Papers.arxiv_2312_14499.pinnDatasetLoss`,
  `Papers.arxiv_2312_14499.parabolicMatrix`, `Papers.arxiv_2312_14499.parabolicLowerOrder`,
  `Papers.arxiv_2312_14499.pinnPointLoss`, `Papers.arxiv_2312_14499.hteTraceEst`,
  `Papers.arxiv_2312_14499.hteBiasedLoss`, `Papers.arxiv_2312_14499.hteUnbiasedLoss`:
  PINN residual loss, Hutchinson trace estimator, biased HTE loss, and two-sample unbiased
  HTE loss for second-order parabolic PDEs.
- `Papers.arxiv_2312_14499.sdgdBasisProbe`, `Papers.arxiv_2312_14499.sdgdTraceEst`:
  Stochastic Dimension Gradient Descent (SDGD) basis probe and subsampled trace estimator.
- `Papers.arxiv_2312_14499.fourthTensorVP`, `Papers.arxiv_2312_14499.hessianFourthTVP`,
  `Papers.arxiv_2312_14499.biharmonicHTEEst`: fourth-order tensor-vector product (TVP) and
  Gaussian HTE estimator for the biharmonic operator $\Delta^2 u$.
- `Papers.arxiv_2312_14499.gPinnLoss`, `Papers.arxiv_2312_14499.hteGPinnLoss`,
  `Papers.arxiv_2312_14499.ballAnsatz`, `Papers.arxiv_2312_14499.annulusAnsatz`,
  `Papers.arxiv_2312_14499.twoBodyExactSol`, `Papers.arxiv_2312_14499.threeBodyExactSol`,
  `Papers.arxiv_2312_14499.biharmonicExactSol`: gradient-enhanced PINN losses and exact
  boundary-constrained benchmark solutions.

## Source correspondence

- `main.tex` Section 3.1 (lines 91–120): PINN dataset loss (`eq:PDE`, lines 101–103) and
  Hutchinson trace identity $\mathrm{Tr}(A) = \mathbb{E}_v[v^{\mathsf{T}} A v]$ (lines
  109–116).
- `main.tex` Section 3.2 (lines 126–157): second-order parabolic PDE (`eq:FP`), exact PINN
  pointwise residual loss (`eq:PINN`), biased HTE loss (`eq:HTE`), and unbiased two-sample
  HTE loss (`eq:HTE_unbiased`).
- `main.tex` Section 3.3 (lines 220–245): SDGD basis probe and subsampled trace estimator.
- `main.tex` Section 3.4 (lines 288–325): fourth-order derivative tensor-vector product (TVP)
  and biharmonic HTE estimator.
- `main.tex` Section 4 (lines 369–390, 481–493, 531–546): Sine-Gordon two-body and three-body
  solutions, gPINN and HTE-gPINN losses, and biharmonic shell solution.
-/

namespace Papers.arxiv_2312_14499

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix

@[expose] public section

section QuadraticFormAndProbes

variable {d : ℕ}

/-- Real quadratic form $v^{\mathsf{T}} A v = \sum_{i, j} A_{ij} v_i v_j$ for
$A \in \mathbb{R}^{d \times d}$ and $v \in \mathbb{R}^d$. -/
def quadForm (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) : ℝ :=
  v ⬝ᵥ (A *ᵥ v)

theorem quadForm_def (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    quadForm A v = v ⬝ᵥ (A *ᵥ v) := rfl

@[simp]
theorem quadForm_apply (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    quadForm A v = ∑ i : Fin d, ∑ j : Fin d, A i j * v i * v j := by
  simp only [quadForm, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem quadForm_zero_matrix (v : Fin d → ℝ) :
    quadForm (0 : Matrix (Fin d) (Fin d) ℝ) v = 0 := by
  simp

theorem quadForm_zero_vec (A : Matrix (Fin d) (Fin d) ℝ) :
    quadForm A (0 : Fin d → ℝ) = 0 := by
  simp

theorem quadForm_single (A : Matrix (Fin d) (Fin d) ℝ) (k : Fin d) (c : ℝ) :
    quadForm A (Pi.single k c) = c ^ 2 * A k k := by
  simp only [quadForm_apply]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single k]
    · simp only [Pi.single_eq_same]
      ring
    · intro j _ hjk
      simp [Pi.single_eq_of_ne hjk]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  · intro i _ hik
    simp [Pi.single_eq_of_ne hik]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- A random vector $v : \Omega \to \mathbb{R}^d$ is an *isotropic probe* under $P$ if its
coordinates lie in $L^2(P)$ and satisfy $\mathbb{E}[v v^{\mathsf{T}}] = I_d$, i.e.,
$\mathbb{E}[v_i v_j] = \delta_{ij}$ for all $i, j$. -/
def IsIsotropicProbe {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (v : Ω → Fin d → ℝ) : Prop :=
  (∀ i : Fin d, MemLp (fun ω ↦ v ω i) 2 P) ∧
    (∀ i j : Fin d, ∫ ω, v ω i * v ω j ∂P = if i = j then 1 else 0)

theorem isIsotropicProbe_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Ω → Fin d → ℝ} :
    IsIsotropicProbe P v ↔
      (∀ i : Fin d, MemLp (fun ω ↦ v ω i) 2 P) ∧
        (∀ i j : Fin d, ∫ ω, v ω i * v ω j ∂P = if i = j then 1 else 0) :=
  Iff.rfl

theorem IsIsotropicProbe.memLp_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Ω → Fin d → ℝ} (hv : IsIsotropicProbe P v) (i : Fin d) :
    MemLp (fun ω ↦ v ω i) 2 P :=
  hv.1 i

theorem IsIsotropicProbe.integral_mul_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Ω → Fin d → ℝ} (hv : IsIsotropicProbe P v) (i j : Fin d) :
    ∫ ω, v ω i * v ω j ∂P = if i = j then 1 else 0 :=
  hv.2 i j

theorem IsIsotropicProbe.integrable_mul_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Ω → Fin d → ℝ} (hv : IsIsotropicProbe P v) (i j : Fin d) :
    Integrable (fun ω ↦ v ω i * v ω j) P :=
  (hv.memLp_coord i).integrable_mul (hv.memLp_coord j)

theorem IsIsotropicProbe.integrable_quadForm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {v : Ω → Fin d → ℝ} (hv : IsIsotropicProbe P v)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    Integrable (fun ω ↦ quadForm A (v ω)) P := by
  simp_rw [quadForm_apply]
  refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
  have hmul : Integrable (fun ω ↦ A i j * (v ω i * v ω j)) P :=
    (hv.integrable_mul_coord i j).const_mul (A i j)
  refine hmul.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  ring

/-- **Hutchinson Trace Identity** (`main.tex` lines 109–112): if
$\mathbb{E}[v v^{\mathsf{T}}] = I_d$, then $\mathbb{E}[v^{\mathsf{T}} A v] = \mathrm{Tr}(A)$
for every $A \in \mathbb{R}^{d \times d}$. -/
theorem IsIsotropicProbe.integral_quadForm_eq_trace {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {v : Ω → Fin d → ℝ} (hv : IsIsotropicProbe P v)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    ∫ ω, quadForm A (v ω) ∂P = A.trace := by
  simp_rw [quadForm_apply]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ by
    simpa [mul_assoc] using (hv.integrable_mul_coord i j).const_mul (A i j)]
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ by
    simpa [mul_assoc] using (hv.integrable_mul_coord i j).const_mul (A i j)]
  have hterm : ∀ j : Fin d,
      (∫ ω, A i j * v ω i * v ω j ∂P) = A i j * (if i = j then 1 else 0) := by
    intro j
    have heq : (fun ω ↦ A i j * v ω i * v ω j) = fun ω ↦ A i j * (v ω i * v ω j) := by
      ext ω; ring
    rw [heq, integral_const_mul, hv.integral_mul_coord i j]
  simp only [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- A random vector $v : \Omega \to \mathbb{R}^d$ has the $d$-dimensional Rademacher
distribution if its coordinates $v_1, \dots, v_d$ are mutually independent with symmetric
Rademacher law $\frac{1}{2}(\delta_{-1} + \delta_1)$. -/
def IsRademacherVector {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (v : Ω → Fin d → ℝ) : Prop :=
  iIndepFun (fun i ω ↦ v ω i) P ∧ ∀ i : Fin d, HasLaw (fun ω ↦ v ω i) rademacherMeasure P

theorem isRademacherVector_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Ω → Fin d → ℝ} :
    IsRademacherVector P v ↔
      iIndepFun (fun i ω ↦ v ω i) P ∧
        ∀ i : Fin d, HasLaw (fun ω ↦ v ω i) rademacherMeasure P :=
  Iff.rfl

theorem IsRademacherVector.aemeasurable_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Ω → Fin d → ℝ} (hv : IsRademacherVector P v) (i : Fin d) :
    AEMeasurable (fun ω ↦ v ω i) P :=
  (hv.2 i).aemeasurable

theorem IsRademacherVector.ae_eq_one_or_neg_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Ω → Fin d → ℝ} (hv : IsRademacherVector P v) (i : Fin d) :
    ∀ᵐ ω ∂P, v ω i = 1 ∨ v ω i = -1 :=
  ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hv.2 i).map_eq

theorem IsRademacherVector.ae_sq_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Ω → Fin d → ℝ} (hv : IsRademacherVector P v) (i : Fin d) :
    ∀ᵐ ω ∂P, v ω i ^ 2 = 1 := by
  filter_upwards [hv.ae_eq_one_or_neg_one i] with ω hω
  rcases hω with h | h <;> simp [h]

theorem IsRademacherVector.memLp_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Ω → Fin d → ℝ} (hv : IsRademacherVector P v) (i : Fin d) (p : ℝ≥0) :
    MemLp (fun ω ↦ v ω i) p P := by
  have hlaw : HasLaw (fun ω ↦ v ω i) rademacherMeasure P := hv.2 i
  have hm : MemLp id (p : ℝ≥0∞) rademacherMeasure := by
    refine memLp_of_bounded (a := -1) (b := 1) ?_ measurable_id.aestronglyMeasurable (p : ℝ≥0∞)
    filter_upwards [ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (HasLaw.id (μ := rademacherMeasure)).map_eq] with x hx
    dsimp at hx
    rcases hx with rfl | rfl <;> norm_num
  exact hlaw.memLp hm

theorem IsRademacherVector.integral_pow_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Ω → Fin d → ℝ} (hv : IsRademacherVector P v) (i : Fin d) (n : ℕ) :
    ∫ ω, v ω i ^ n ∂P = if Even n then 1 else 0 := by
  change ∫ ω, ((fun x : ℝ ↦ x ^ n) ∘ (fun ω ↦ v ω i)) ω ∂P = if Even n then 1 else 0
  rw [(hv.2 i).integral_comp (continuous_pow n).measurable.aestronglyMeasurable,
    integral_pow_rademacherMeasure]

/-- Every $d$-dimensional Rademacher vector is an isotropic probe
($\mathbb{E}[v v^{\mathsf{T}}] = I_d$). -/
theorem IsRademacherVector.isIsotropicProbe {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Ω → Fin d → ℝ} (hv : IsRademacherVector P v) :
    IsIsotropicProbe P v := by
  refine ⟨fun i ↦ hv.memLp_coord i 2, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    have hsq : (fun ω ↦ v ω i * v ω i) = fun ω ↦ v ω i ^ 2 := by ext ω; ring
    rw [hsq, hv.integral_pow_coord i 2]
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    have hind : (fun ω ↦ v ω i) ⟂ᵢ[P] (fun ω ↦ v ω j) := hv.1.indepFun hij
    rw [hind.integral_fun_mul_eq_mul_integral
      (hv.aemeasurable_coord i).aestronglyMeasurable
      (hv.aemeasurable_coord j).aestronglyMeasurable]
    have hi1 : ∫ ω, v ω i ∂P = 0 := by
      simpa using hv.integral_pow_coord i 1
    simp [hi1]

/-- A random vector $v : \Omega \to \mathbb{R}^d$ has the standard $d$-dimensional Gaussian
distribution $\mathcal{N}(0, I_d)$ if its coordinates $v_1, \dots, v_d$ are mutually independent
with standard normal law $\mathcal{N}(0, 1)$. -/
def IsStdGaussianVector {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (v : Ω → Fin d → ℝ) : Prop :=
  iIndepFun (fun i ω ↦ v ω i) P ∧ ∀ i : Fin d, HasLaw (fun ω ↦ v ω i) (gaussianReal 0 1) P

theorem isStdGaussianVector_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Ω → Fin d → ℝ} :
    IsStdGaussianVector P v ↔
      iIndepFun (fun i ω ↦ v ω i) P ∧
        ∀ i : Fin d, HasLaw (fun ω ↦ v ω i) (gaussianReal 0 1) P :=
  Iff.rfl

theorem IsStdGaussianVector.aemeasurable_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Ω → Fin d → ℝ} (hv : IsStdGaussianVector P v) (i : Fin d) :
    AEMeasurable (fun ω ↦ v ω i) P :=
  (hv.2 i).aemeasurable

theorem IsStdGaussianVector.memLp_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Ω → Fin d → ℝ} (hv : IsStdGaussianVector P v) (i : Fin d) (p : ℝ≥0) :
    MemLp (fun ω ↦ v ω i) p P :=
  (hv.2 i).memLp (memLp_id_gaussianReal p)

theorem IsStdGaussianVector.integral_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Ω → Fin d → ℝ} (hv : IsStdGaussianVector P v) (i : Fin d) :
    ∫ ω, v ω i ∂P = 0 := by
  rw [(hv.2 i).integral_eq, integral_id_gaussianReal]

theorem IsStdGaussianVector.integral_sq_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Ω → Fin d → ℝ} (hv : IsStdGaussianVector P v) (i : Fin d) :
    ∫ ω, v ω i ^ 2 ∂P = 1 := by
  change ∫ ω, ((fun x : ℝ ↦ x ^ 2) ∘ (fun ω ↦ v ω i)) ω ∂P = 1
  rw [(hv.2 i).integral_comp (continuous_pow 2).measurable.aestronglyMeasurable,
    integral_sq_gaussianReal]
  norm_num

theorem IsStdGaussianVector.integral_pow_four_coord {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {v : Ω → Fin d → ℝ} (hv : IsStdGaussianVector P v) (i : Fin d) :
    ∫ ω, v ω i ^ 4 ∂P = 3 := by
  change ∫ ω, ((fun x : ℝ ↦ x ^ 4) ∘ (fun ω ↦ v ω i)) ω ∂P = 3
  rw [(hv.2 i).integral_comp (continuous_pow 4).measurable.aestronglyMeasurable]
  have h4 := integral_sub_pow_four_gaussianReal 0 1
  simp only [sub_zero, NNReal.coe_one, one_pow, mul_one] at h4
  exact h4

/-- Every standard Gaussian vector $\mathcal{N}(0, I_d)$ is an isotropic probe
($\mathbb{E}[v v^{\mathsf{T}}] = I_d$). -/
theorem IsStdGaussianVector.isIsotropicProbe {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Ω → Fin d → ℝ} (hv : IsStdGaussianVector P v) :
    IsIsotropicProbe P v := by
  refine ⟨fun i ↦ hv.memLp_coord i 2, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    have hsq : (fun ω ↦ v ω i * v ω i) = fun ω ↦ v ω i ^ 2 := by ext ω; ring
    rw [hsq, hv.integral_sq_coord i, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    have hind : (fun ω ↦ v ω i) ⟂ᵢ[P] (fun ω ↦ v ω j) := hv.1.indepFun hij
    rw [hind.integral_fun_mul_eq_mul_integral
      (hv.aemeasurable_coord i).aestronglyMeasurable
      (hv.aemeasurable_coord j).aestronglyMeasurable,
      hv.integral_coord i, zero_mul]

end QuadraticFormAndProbes

section DifferentialOperatorsAndPINN

variable {d : ℕ}

/-- Coordinate partial derivative $\partial_{x_i} f(x)$ on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def partialDeriv (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

theorem partialDeriv_def (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i f x = fderiv ℝ f x (EuclideanSpace.single i 1) :=
  rfl

/-- Coordinate Hessian matrix
$(\mathrm{Hess}_x f(x))_{ij} = \partial_{x_i}\partial_{x_j} f(x)$. -/
noncomputable def coordHessianMatrix (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ partialDeriv i (partialDeriv j f) x

theorem coordHessianMatrix_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordHessianMatrix f x = Matrix.of fun i j ↦ partialDeriv i (partialDeriv j f) x :=
  rfl

@[simp]
theorem coordHessianMatrix_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    coordHessianMatrix f x i j = partialDeriv i (partialDeriv j f) x :=
  rfl

/-- Fourth-order partial derivative tensor
$\left[\frac{\partial^4 u}{\partial x^4}(x)\right]_{ijkl} =
\partial_{x_i}\partial_{x_j}\partial_{x_k}\partial_{x_l} u(x)$ (`main.tex` line 301). -/
noncomputable def fourthGrad (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j k l : Fin d) : ℝ :=
  partialDeriv i (partialDeriv j (partialDeriv k (partialDeriv l f))) x

theorem fourthGrad_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j k l : Fin d) :
    fourthGrad f x i j k l =
      partialDeriv i (partialDeriv j (partialDeriv k (partialDeriv l f))) x :=
  rfl

/-- Biharmonic operator $\Delta^2 u(x) = \Delta(\Delta u)(x)$ on `EuclideanSpace ℝ (Fin d)`
(`main.tex` line 288). -/
noncomputable def biharmonic (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Laplacian.laplacian (Laplacian.laplacian f) x

theorem biharmonic_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    biharmonic f x = Laplacian.laplacian (Laplacian.laplacian f) x :=
  rfl

/-- Full PINN dataset loss $\mathcal{L}(\theta) = \frac{\lambda_b}{n_b} \sum_{i=1}^{n_b}
|\mathcal{B}u_\theta(x_{b,i}) - B(x_{b,i})|^2 + \frac{\lambda_r}{n_r} \sum_{i=1}^{n_r}
|\mathcal{L}u_\theta(x_{r,i}) - g(x_{r,i})|^2$ (`main.tex` lines 101–103). -/
noncomputable def pinnDatasetLoss {nB nR : ℕ} (lambdaB lambdaR : ℝ)
    (bRes : Fin nB → ℝ) (rRes : Fin nR → ℝ) : ℝ :=
  (lambdaB / (nB : ℝ)) * ∑ i : Fin nB, (bRes i) ^ 2 +
    (lambdaR / (nR : ℝ)) * ∑ i : Fin nR, (rRes i) ^ 2

theorem pinnDatasetLoss_def {nB nR : ℕ} (lambdaB lambdaR : ℝ)
    (bRes : Fin nB → ℝ) (rRes : Fin nR → ℝ) :
    pinnDatasetLoss lambdaB lambdaR bRes rRes =
      (lambdaB / (nB : ℝ)) * ∑ i : Fin nB, (bRes i) ^ 2 +
        (lambdaR / (nR : ℝ)) * ∑ i : Fin nR, (rRes i) ^ 2 :=
  rfl

/-- Second-order parabolic diffusion matrix $A(x, t) := \sigma(x, t)\sigma(x, t)^{\mathsf{T}}
\mathrm{Hess}_x u(x, t) \in \mathbb{R}^{d \times d}$ (`main.tex` line 143). -/
noncomputable def parabolicMatrix
    (σ : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (σ x t * (σ x t)ᵀ) * coordHessianMatrix (fun y ↦ u y t) x

theorem parabolicMatrix_def
    (σ : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    parabolicMatrix σ u x t =
      (σ x t * (σ x t)ᵀ) * coordHessianMatrix (fun y ↦ u y t) x :=
  rfl

/-- Lower-order parabolic PDE term $B(x, t) := \partial_t u(x, t) + f(x, t, u(x, t),
\nabla_x u(x, t)) \in \mathbb{R}$ (`main.tex` line 143). -/
noncomputable def parabolicLowerOrder
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  deriv (fun s ↦ u x s) t + f x t (u x t) (gradient (fun y ↦ u y t) x)

theorem parabolicLowerOrder_def
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    parabolicLowerOrder f u x t =
      deriv (fun s ↦ u x s) t + f x t (u x t) (gradient (fun y ↦ u y t) x) :=
  rfl

/-- Exact pointwise PINN residual loss $L_{\mathrm{PINN}} = \frac{1}{2}[\mathrm{Tr}(A) + B]^2$
(`main.tex` equation `eq:PINN`, line 139). -/
noncomputable def pinnPointLoss (A : Matrix (Fin d) (Fin d) ℝ) (B : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (A.trace + B) ^ 2

theorem pinnPointLoss_def (A : Matrix (Fin d) (Fin d) ℝ) (B : ℝ) :
    pinnPointLoss A B = (1 / 2 : ℝ) * (A.trace + B) ^ 2 :=
  rfl

/-- Hutchinson Monte Carlo trace estimator $\frac{1}{V} \sum_{i=1}^V v_i^{\mathsf{T}} A v_i$
(`main.tex` line 115). -/
noncomputable def hteTraceEst (A : Matrix (Fin d) (Fin d) ℝ) (V : ℕ) (v : Fin V → Fin d → ℝ) : ℝ :=
  (1 / (V : ℝ)) * ∑ i : Fin V, quadForm A (v i)

theorem hteTraceEst_def (A : Matrix (Fin d) (Fin d) ℝ) (V : ℕ) (v : Fin V → Fin d → ℝ) :
    hteTraceEst A V v = (1 / (V : ℝ)) * ∑ i : Fin V, quadForm A (v i) :=
  rfl

/-- Single-sample (biased) HTE pointwise residual loss
$L_{\mathrm{HTE}}(\{v_i\}_{i=1}^V) = \frac{1}{2}\left(\frac{1}{V}\sum_{i=1}^V
v_i^{\mathsf{T}} A v_i + B\right)^2$ (`main.tex` equation `eq:HTE`, line 147). -/
noncomputable def hteBiasedLoss (A : Matrix (Fin d) (Fin d) ℝ) (B : ℝ) (V : ℕ)
    (v : Fin V → Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (hteTraceEst A V v + B) ^ 2

theorem hteBiasedLoss_def (A : Matrix (Fin d) (Fin d) ℝ) (B : ℝ) (V : ℕ)
    (v : Fin V → Fin d → ℝ) :
    hteBiasedLoss A B V v = (1 / 2 : ℝ) * (hteTraceEst A V v + B) ^ 2 :=
  rfl

/-- Two-sample unbiased HTE pointwise residual loss
$L_{\mathrm{HTE, unbiased}}(\{v_i, \hat{v}_i\}_{i=1}^V) = \frac{1}{2}\left(\frac{1}{V}\sum_{i=1}^V
v_i^{\mathsf{T}} A v_i + B\right)\left(\frac{1}{V}\sum_{i=1}^V \hat{v}_i^{\mathsf{T}} A \hat{v}_i
+ B\right)$ (`main.tex` equation `eq:HTE_unbiased`, line 154). -/
noncomputable def hteUnbiasedLoss (A : Matrix (Fin d) (Fin d) ℝ) (B : ℝ) (V : ℕ)
    (v vHat : Fin V → Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (hteTraceEst A V v + B) * (hteTraceEst A V vHat + B)

theorem hteUnbiasedLoss_def (A : Matrix (Fin d) (Fin d) ℝ) (B : ℝ) (V : ℕ)
    (v vHat : Fin V → Fin d → ℝ) :
    hteUnbiasedLoss A B V v vHat =
      (1 / 2 : ℝ) * (hteTraceEst A V v + B) * (hteTraceEst A V vHat + B) :=
  rfl

/-- Scaled standard basis vector $\sqrt{d}\, e_i \in \mathbb{R}^d$ used to represent SDGD as a
special case of HTE (`main.tex` line 220). -/
noncomputable def sdgdBasisProbe (d : ℕ) (i : Fin d) : Fin d → ℝ :=
  Pi.single i (Real.sqrt d)

theorem sdgdBasisProbe_def (d : ℕ) (i : Fin d) :
    sdgdBasisProbe d i = Pi.single i (Real.sqrt d) :=
  rfl

@[simp]
theorem sdgdBasisProbe_apply_self (d : ℕ) (i : Fin d) :
    sdgdBasisProbe d i i = Real.sqrt d := by
  simp [sdgdBasisProbe]

@[simp]
theorem sdgdBasisProbe_apply_of_ne (d : ℕ) {i j : Fin d} (hij : j ≠ i) :
    sdgdBasisProbe d i j = 0 := by
  simp [sdgdBasisProbe, Pi.single_eq_of_ne hij]

/-- SDGD trace estimator $\frac{d}{|I|} \sum_{i \in I} A_{ii}$ over a sampled dimension subset
$I \subseteq \{1, \dots, d\}$ (`main.tex` lines 220, 237). -/
noncomputable def sdgdTraceEst (A : Matrix (Fin d) (Fin d) ℝ) (I : Finset (Fin d)) : ℝ :=
  ((d : ℝ) / (I.card : ℝ)) * ∑ i ∈ I, A i i

theorem sdgdTraceEst_def (A : Matrix (Fin d) (Fin d) ℝ) (I : Finset (Fin d)) :
    sdgdTraceEst A I = ((d : ℝ) / (I.card : ℝ)) * ∑ i ∈ I, A i i :=
  rfl

/-- Fourth-order tensor-vector product $T[v, v, v, v] = \sum_{i,j,k,l=1}^d T_{ijkl} v_i v_j v_k v_l$
(`main.tex` equation at line 305). -/
def fourthTensorVP (T : Fin d → Fin d → Fin d → Fin d → ℝ) (v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, T i j k l * v i * v j * v k * v l

theorem fourthTensorVP_def (T : Fin d → Fin d → Fin d → Fin d → ℝ) (v : Fin d → ℝ) :
    fourthTensorVP T v =
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, T i j k l * v i * v j * v k * v l :=
  rfl

/-- Fourth-order derivative tensor-vector product
$\frac{\partial^4 u}{\partial x^4}(x)[v, v, v, v]$ (`main.tex` lines 301–305). -/
noncomputable def hessianFourthTVP (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (v : Fin d → ℝ) : ℝ :=
  fourthTensorVP (fourthGrad u x) v

theorem hessianFourthTVP_def (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (v : Fin d → ℝ) :
    hessianFourthTVP u x v = fourthTensorVP (fourthGrad u x) v :=
  rfl

/-- Gaussian HTE estimator $\frac{1}{3V} \sum_{k=1}^V \frac{\partial^4 u}{\partial x^4}(x)
[v_k, v_k, v_k, v_k]$ for the biharmonic operator $\Delta^2 u(x)$ (`main.tex` lines 296, 322). -/
noncomputable def biharmonicHTEEst (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (V : ℕ) (v : Fin V → Fin d → ℝ) : ℝ :=
  (1 / (3 * (V : ℝ))) * ∑ k : Fin V, hessianFourthTVP u x (v k)

theorem biharmonicHTEEst_def (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (V : ℕ) (v : Fin V → Fin d → ℝ) :
    biharmonicHTEEst u x V v = (1 / (3 * (V : ℝ))) * ∑ k : Fin V, hessianFourthTVP u x (v k) :=
  rfl

/-- Gradient-enhanced PINN (gPINN) loss $\frac{1}{2} r(x)^2 + \frac{1}{2} \lambda_{\mathrm{gPINN}}
\|\nabla_x r(x)\|_2^2$ (`main.tex` line 486). -/
noncomputable def gPinnLoss (lambdaGPinn : ℝ) (r : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * r x ^ 2 + (1 / 2 : ℝ) * lambdaGPinn * ‖gradient r x‖ ^ 2

theorem gPinnLoss_def (lambdaGPinn : ℝ) (r : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gPinnLoss lambdaGPinn r x =
      (1 / 2 : ℝ) * r x ^ 2 + (1 / 2 : ℝ) * lambdaGPinn * ‖gradient r x‖ ^ 2 :=
  rfl

/-- HTE-based gPINN loss $\frac{1}{2} \hat{r}(x)^2 + \frac{1}{2} \lambda_{\mathrm{gPINN}}
\|\nabla_x \hat{r}(x)\|_2^2$ (`main.tex` line 491). -/
noncomputable def hteGPinnLoss (lambdaGPinn : ℝ) (rHat : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * rHat x ^ 2 + (1 / 2 : ℝ) * lambdaGPinn * ‖gradient rHat x‖ ^ 2

theorem hteGPinnLoss_def (lambdaGPinn : ℝ) (rHat : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hteGPinnLoss lambdaGPinn rHat x =
      (1 / 2 : ℝ) * rHat x ^ 2 + (1 / 2 : ℝ) * lambdaGPinn * ‖gradient rHat x‖ ^ 2 :=
  rfl

/-- Hard-constraint unit-ball ansatz $(1 - \|x\|_2^2) u_\theta(x)$ (`main.tex` line 389). -/
noncomputable def ballAnsatz (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 - ‖x‖ ^ 2) * u x

theorem ballAnsatz_def (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ballAnsatz u x = (1 - ‖x‖ ^ 2) * u x :=
  rfl

/-- Hard-constraint spherical-shell ansatz $(1 - \|x\|_2^2)(4 - \|x\|_2^2) u_\theta(x)$
(`main.tex` line 545). -/
noncomputable def annulusAnsatz (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 - ‖x‖ ^ 2) * (4 - ‖x‖ ^ 2) * u x

theorem annulusAnsatz_def (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    annulusAnsatz u x = (1 - ‖x‖ ^ 2) * (4 - ‖x‖ ^ 2) * u x :=
  rfl

/-- Two-body inseparable Sine-Gordon benchmark solution on $\mathbb{B}^d$ (`main.tex` equation
`eq:sol_2body`, line 369). -/
noncomputable def twoBodyExactSol {d : ℕ} (c : Fin (d - 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 - ‖x‖ ^ 2) * ∑ i : Fin (d - 1),
    let i0 : Fin d := ⟨i.1, by omega⟩
    let i1 : Fin d := ⟨i.1 + 1, by omega⟩
    c i * Real.sin (x i0 + Real.cos (x i1) + x i1 * Real.cos (x i0))

/-- Three-body inseparable Sine-Gordon benchmark solution on $\mathbb{B}^d$ (`main.tex` equation
`eq:sol_3body`, line 376). -/
noncomputable def threeBodyExactSol {d : ℕ} (c : Fin (d - 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 - ‖x‖ ^ 2) * ∑ i : Fin (d - 2),
    let i0 : Fin d := ⟨i.1, by omega⟩
    let i1 : Fin d := ⟨i.1 + 1, by omega⟩
    let i2 : Fin d := ⟨i.1 + 2, by omega⟩
    c i * Real.exp (x i0 * x i1 * x i2)

/-- Three-body inseparable biharmonic benchmark solution on $\{1 < \|x\|_2 < 2\}$ (`main.tex`
equation at line 531). -/
noncomputable def biharmonicExactSol {d : ℕ} (c : Fin (d - 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 - ‖x‖ ^ 2) * (4 - ‖x‖ ^ 2) * ∑ i : Fin (d - 2),
    let i0 : Fin d := ⟨i.1, by omega⟩
    let i1 : Fin d := ⟨i.1 + 1, by omega⟩
    let i2 : Fin d := ⟨i.1 + 2, by omega⟩
    c i * Real.exp (x i0 * x i1 * x i2)

end DifferentialOperatorsAndPINN

end

end Papers.arxiv_2312_14499
