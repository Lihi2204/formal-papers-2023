module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ergun Akleman, Alan Freed, "Multi-Axis and
   Multi-Vector Gradient Estimations: Using Multi-Sampled Complex Unit Vectors to Estimate
   Gradients of Real Functions", arXiv:2312.00228, https://arxiv.org/abs/2312.00228v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00228.DirectionalDerivatives
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Multi-Axis Gradient Estimation on $\mathbb{R}^n$ and 2D Half-Circle Analysis

This module formalizes Section 4.1 and Section 4.2 of Akleman and Freed (`arXiv:2312.00228`),
establishing single-axis and multi-axis gradient estimators over orthonormal frames in
$\mathbb{R}^n$ and the closed-form 2D half-circle trigonometric analysis:

1. **Orthonormal Frame Gradient Identity & Single-Axis Estimators (Section 4.1)**:
   - `gradient_eq_sum_orthonormalBasis`: exact representation
     $g = \sum_{j=0}^{n-1} \langle g, \vec{\mathbf{n}}_j \rangle \vec{\mathbf{n}}_j$ for any
     orthonormal basis $\{\vec{\mathbf{n}}_j\}_{j=0}^{n-1}$ of $\mathbb{R}^n$.
   - `singleAxisCentralDiff` and `singleAxisSquireTrapp`: single-axis finite-difference and
     Squire–Trapp complex-step gradient estimators, their convergence to $\nabla F(\mathbf{p}_0)$ as
     $h \to 0$, and exactness of `singleAxisSquireTrapp` on general real quadratic forms.
   - `rotFrame2DPos` and `rotFrame2DRefl`: explicit verification of both positively oriented
     $\{(\cos\theta,\sin\theta),(-\sin\theta,\cos\theta)\}$ and reflected
     $\{(\cos\theta,\sin\theta),(\sin\theta,-\cos\theta)\}$ orthonormal frames in $\mathbb{R}^2$.
2. **Multi-Axis Gradient Estimators over $O(n)$ (Section 4.1)**:
   - `gradient_eq_multiAxis_avg`: exact average identity
     $g = \frac{1}{K}\sum_{k=0}^{K-1}\sum_{j=0}^{n-1} \langle g, M_k\vec{\mathbf{n}}_j \rangle
     M_k\vec{\mathbf{n}}_j$ for any $K > 0$ orthogonal transformations $M_k \in O(n)$.
   - `multiAxisCentralDiff`, `multiAxisSquireTrapp`, convergence theorems, quadratic exactness,
     and symmetric error cancellation (`multiAxis_error_cancellation`).
3. **2D Half-Circle Multi-Axis Analysis & Trigonometric Sums (Section 4.2)**:
   - `halfCircleVec`: uniformly spaced half-circle unit vectors
     $\vec{\mathbf{n}}_k = (\cos(\pi k / K), \sin(\pi k / K))$, unit norm, and pairwise
     orthogonality of $(k, k + K/2)$ for even $K$.
   - `sum_cos_sq_halfCircle`, `sum_sin_sq_halfCircle`, and `sum_sin_mul_cos_halfCircle`: exact
     trigonometric sum identities $\sum_{k=0}^{K-1}\cos^2(\pi k/K) = K/2$,
     $\sum_{k=0}^{K-1}\sin^2(\pi k/K) = K/2$, and
     $\sum_{k=0}^{K-1}\sin(\pi k/K)\cos(\pi k/K) = 0$ for every even $K > 0$.
   - `halfCircleSquireTrappSum_circle` and `halfCircleSquireTrapp_quadratic`: closed-form
     exactness on $F(x, y) = x^2 + y^2$ (yielding $(Kx, Ky)$ before normalization and $(2x, 2y)$
     after dividing by $K/2$) and on general 2D quadratic forms.

## Main declarations

- `Papers.arxiv_2312_00228.gradient_eq_sum_orthonormalBasis`,
  `Papers.arxiv_2312_00228.singleAxisCentralDiff`,
  `Papers.arxiv_2312_00228.singleAxisSquireTrapp`,
  `Papers.arxiv_2312_00228.tendsto_singleAxisCentralDiff`,
  `Papers.arxiv_2312_00228.tendsto_singleAxisSquireTrapp`,
  `Papers.arxiv_2312_00228.singleAxisSquireTrapp_quadratic`
- `Papers.arxiv_2312_00228.rotFrame2DPos`, `Papers.arxiv_2312_00228.rotFrame2DRefl`,
  `Papers.arxiv_2312_00228.gradient_eq_sum_rotFrame2DPos`,
  `Papers.arxiv_2312_00228.gradient_eq_sum_rotFrame2DRefl`
- `Papers.arxiv_2312_00228.gradient_eq_multiAxis_avg`,
  `Papers.arxiv_2312_00228.multiAxisCentralDiff`,
  `Papers.arxiv_2312_00228.multiAxisSquireTrapp`,
  `Papers.arxiv_2312_00228.tendsto_multiAxisCentralDiff`,
  `Papers.arxiv_2312_00228.tendsto_multiAxisSquireTrapp`,
  `Papers.arxiv_2312_00228.multiAxisSquireTrapp_quadratic`,
  `Papers.arxiv_2312_00228.multiAxis_error_cancellation`
- `Papers.arxiv_2312_00228.halfCircleVec`,
  `Papers.arxiv_2312_00228.sum_cos_sq_halfCircle`,
  `Papers.arxiv_2312_00228.sum_sin_sq_halfCircle`,
  `Papers.arxiv_2312_00228.sum_sin_mul_cos_halfCircle`,
  `Papers.arxiv_2312_00228.halfCircleSquireTrappSum_circle`,
  `Papers.arxiv_2312_00228.halfCircleSquireTrapp_quadratic`

## Source correspondence

- `main.tex`:
  - Section 4.1 (lines 194–233): `gradient_eq_sum_orthonormalBasis`, `singleAxisCentralDiff`,
    `singleAxisSquireTrapp`, `rotFrame2DPos`, `rotFrame2DRefl`, `gradient_eq_multiAxis_avg`,
    `multiAxisCentralDiff`, `multiAxisSquireTrapp`, `multiAxis_error_cancellation`.
  - Section 4.2, `\label{sec_2DMulti-Axis}` and Equations (4)–(7) (`\label{Equation_1}`–
    `\label{Equation_4}`, lines 234–291): `halfCircleVec`, `norm_halfCircleVec`,
    `inner_halfCircleVec_orth`, `sum_cos_sq_halfCircle`, `sum_sin_sq_halfCircle`,
    `sum_sin_mul_cos_halfCircle`, `halfCircleSquireTrappSum_circle`,
    `halfCircleSquireTrapp_quadratic`.

## Formalization Notes

- None.
-/

@[expose] public section

open Filter Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2312_00228

/-! ### 1. Orthonormal Basis Decomposition & Single-Axis Estimators (Section 4.1) -/

section SingleAxis

/-- Any vector $g \in \mathbb{R}^n$ decomposes along an orthonormal basis
$\{\vec{\mathbf{n}}_j\}_{j=0}^{n-1}$ as
$g = \sum_{j=0}^{n-1} \langle g, \vec{\mathbf{n}}_j \rangle \vec{\mathbf{n}}_j$. -/
theorem gradient_eq_sum_orthonormalBasis {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin n, ⟪g, b j⟫ • b j = g := by
  have hcomm : ∀ j : Fin n, ⟪g, b j⟫ = ⟪b j, g⟫ := fun j ↦ real_inner_comm (b j) g
  simp_rw [hcomm]
  exact b.sum_repr' g

private lemma tendsto_sum_univ {ι α E : Type*} [Fintype ι] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {l : Filter α} {f : ι → α → E} {g : ι → E}
    (hf : ∀ i : ι, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i : ι, f i x) l (𝓝 (∑ i : ι, g i)) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a).add ih

/-- Single-axis central finite-difference gradient estimator along an orthonormal basis $b$:
$\sum_{j=0}^{n-1} D^{\mathrm{FD}}_h F(\mathbf{p}_0; \vec{\mathbf{n}}_j) \vec{\mathbf{n}}_j$. -/
noncomputable def singleAxisCentralDiff {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (p₀ : EuclideanSpace ℝ (Fin n))
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (h : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  ∑ j : Fin n, dirCentralDiff F p₀ (b j) h • b j

/-- Definitional unfolding of `singleAxisCentralDiff`. -/
theorem singleAxisCentralDiff_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (p₀ : EuclideanSpace ℝ (Fin n))
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (h : ℝ) :
    singleAxisCentralDiff F p₀ b h = ∑ j : Fin n, dirCentralDiff F p₀ (b j) h • b j :=
  rfl

/-- Pointwise evaluation of `singleAxisCentralDiff`. -/
@[simp, grind =]
theorem singleAxisCentralDiff_apply {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (p₀ : EuclideanSpace ℝ (Fin n))
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (h : ℝ) :
    singleAxisCentralDiff F p₀ b h = ∑ j : Fin n, dirCentralDiff F p₀ (b j) h • b j :=
  rfl

/-- Single-axis Squire–Trapp complex-step gradient estimator along an orthonormal basis $b$:
$\sum_{j=0}^{n-1} D^{\mathrm{ST}}_h F(\mathbf{p}_0; \vec{\mathbf{n}}_j) \vec{\mathbf{n}}_j$. -/
noncomputable def singleAxisSquireTrapp {n : ℕ} (F : EuclideanSpace ℂ (Fin n) → ℂ)
    (p₀ : EuclideanSpace ℝ (Fin n))
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (h : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  ∑ j : Fin n, dirSquireTrapp F p₀ (b j) h • b j

/-- Definitional unfolding of `singleAxisSquireTrapp`. -/
theorem singleAxisSquireTrapp_def {n : ℕ} (F : EuclideanSpace ℂ (Fin n) → ℂ)
    (p₀ : EuclideanSpace ℝ (Fin n))
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (h : ℝ) :
    singleAxisSquireTrapp F p₀ b h = ∑ j : Fin n, dirSquireTrapp F p₀ (b j) h • b j :=
  rfl

/-- Pointwise evaluation of `singleAxisSquireTrapp`. -/
@[simp, grind =]
theorem singleAxisSquireTrapp_apply {n : ℕ} (F : EuclideanSpace ℂ (Fin n) → ℂ)
    (p₀ : EuclideanSpace ℝ (Fin n))
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (h : ℝ) :
    singleAxisSquireTrapp F p₀ b h = ∑ j : Fin n, dirSquireTrapp F p₀ (b j) h • b j :=
  rfl

/-- Convergence of `singleAxisCentralDiff F p₀ b h` to the gradient $g = \nabla F(\mathbf{p}_0)$
as $h \to 0$ ($h \ne 0$). -/
theorem tendsto_singleAxisCentralDiff {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {p₀ g : EuclideanSpace ℝ (Fin n)}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hF : HasGradientAt F g p₀) :
    Tendsto (singleAxisCentralDiff F p₀ b) (𝓝[≠] 0) (𝓝 g) := by
  have hsum : Tendsto (fun h ↦ ∑ j : Fin n, dirCentralDiff F p₀ (b j) h • b j)
      (𝓝[≠] 0) (𝓝 (∑ j : Fin n, ⟪g, b j⟫ • b j)) :=
    tendsto_sum_univ fun j ↦ (tendsto_dirCentralDiff hF).smul_const (b j)
  rwa [gradient_eq_sum_orthonormalBasis b g] at hsum

/-- Convergence of `singleAxisSquireTrapp F p₀ b h` to the gradient $g = \nabla F(\mathbf{p}_0)$
as $h \to 0$ ($h \ne 0$). -/
theorem tendsto_singleAxisSquireTrapp {n : ℕ} {F : EuclideanSpace ℂ (Fin n) → ℂ}
    {p₀ g : EuclideanSpace ℝ (Fin n)}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hreal : (F (realToComplexVec p₀)).im = 0)
    (hF : HasGradientAt F (realToComplexVec g) (realToComplexVec p₀)) :
    Tendsto (singleAxisSquireTrapp F p₀ b) (𝓝[≠] 0) (𝓝 g) := by
  have hsum : Tendsto (fun h ↦ ∑ j : Fin n, dirSquireTrapp F p₀ (b j) h • b j)
      (𝓝[≠] 0) (𝓝 (∑ j : Fin n, ⟪g, b j⟫ • b j)) :=
    tendsto_sum_univ fun j ↦ (tendsto_dirSquireTrapp hreal hF).smul_const (b j)
  rwa [gradient_eq_sum_orthonormalBasis b g] at hsum

/-- Exactness of `singleAxisSquireTrapp` on any real quadratic form
$F(z) = \sum_{i, j} A_{ij} z_i z_j + \sum_i b_i z_i + c$ for every $h \ne 0$ and every
orthonormal basis `e`: the estimator equals the exact gradient
$g_i = \sum_j (A_{ij} + A_{ji}) p_{0,j} + b_i$. -/
theorem singleAxisSquireTrapp_quadratic {n : ℕ} (A : Fin n → Fin n → ℝ) (b : Fin n → ℝ) (c : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin n))
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (h : ℝ) (hh : h ≠ 0) :
    singleAxisSquireTrapp
      (fun z : EuclideanSpace ℂ (Fin n) ↦
        ∑ i : Fin n, ∑ j : Fin n, (A i j : ℂ) * z i * z j +
        ∑ i : Fin n, (b i : ℂ) * z i + (c : ℂ)) p₀ e h =
      WithLp.toLp 2 (fun i ↦ ∑ j : Fin n, (A i j + A j i) * p₀ j + b i) := by
  let g : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i ↦ ∑ j : Fin n, (A i j + A j i) * p₀ j + b i)
  have hdir : ∀ k : Fin n,
      dirSquireTrapp
        (fun z : EuclideanSpace ℂ (Fin n) ↦
          ∑ i : Fin n, ∑ j : Fin n, (A i j : ℂ) * z i * z j +
          ∑ i : Fin n, (b i : ℂ) * z i + (c : ℂ)) p₀ (e k) h = ⟪g, e k⟫ := by
    intro k
    rw [dirSquireTrapp_quadratic A b c p₀ (e k) h hh, PiLp.inner_apply]
    have hg_apply : ∀ i : Fin n, g i = ∑ j : Fin n, (A i j + A j i) * p₀ j + b i := fun _ ↦ rfl
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, hg_apply, mul_add,
      Finset.mul_sum, Finset.sum_add_distrib]
    simp_rw [mul_comm (b _)]
    congr 1
    rw [Finset.sum_comm (f := fun i j ↦ A i j * (p₀ i * e k j)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [singleAxisSquireTrapp_apply]
  simp_rw [hdir]
  exact gradient_eq_sum_orthonormalBasis e g

end SingleAxis

/-! ### 2. Explicit 2D Rotated and Reflected Orthonormal Frames (Section 4.1) -/

section TwoDimFrames

/-- Positively oriented 2D rotated orthonormal frame
$\vec{\mathbf{n}}_0 = (\cos\theta, \sin\theta)$,
$\vec{\mathbf{n}}_1 = (-\sin\theta, \cos\theta)$. -/
noncomputable def rotFrame2DPos (θ : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
  | 1 => WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]

/-- Reflected 2D rotated orthonormal frame
$\vec{\mathbf{n}}_0 = (\cos\theta, \sin\theta)$,
$\vec{\mathbf{n}}_1 = (\sin\theta, -\cos\theta)$. -/
noncomputable def rotFrame2DRefl (θ : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
  | 1 => WithLp.toLp 2 ![Real.sin θ, -Real.cos θ]

private lemma norm_rotFrame2DPos_zero (θ : ℝ) : ‖rotFrame2DPos θ 0‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [rotFrame2DPos, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs]
  rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]

private lemma norm_rotFrame2DPos_one (θ : ℝ) : ‖rotFrame2DPos θ 1‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [rotFrame2DPos, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs, neg_sq]
  rw [add_comm, Real.cos_sq_add_sin_sq, Real.sqrt_one]

private lemma norm_rotFrame2DRefl_one (θ : ℝ) : ‖rotFrame2DRefl θ 1‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [rotFrame2DRefl, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs, neg_sq]
  rw [add_comm, Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- The frame `rotFrame2DPos θ` is orthonormal in $\mathbb{R}^2$ for every
$\theta \in \mathbb{R}$. -/
theorem orthonormal_rotFrame2DPos (θ : ℝ) : Orthonormal ℝ (rotFrame2DPos θ) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i
    · exact norm_rotFrame2DPos_zero θ
    · exact norm_rotFrame2DPos_one θ
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp only [PiLp.inner_apply, rotFrame2DPos, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.inner_apply, starRingEnd_apply, star_trivial]
      ring
    · simp only [PiLp.inner_apply, rotFrame2DPos, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.inner_apply, starRingEnd_apply, star_trivial]
      ring
    · exact absurd rfl hij

/-- The frame `rotFrame2DRefl θ` is orthonormal in $\mathbb{R}^2$ for every
$\theta \in \mathbb{R}$. -/
theorem orthonormal_rotFrame2DRefl (θ : ℝ) : Orthonormal ℝ (rotFrame2DRefl θ) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i
    · exact norm_rotFrame2DPos_zero θ
    · exact norm_rotFrame2DRefl_one θ
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp only [PiLp.inner_apply, rotFrame2DRefl, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.inner_apply, starRingEnd_apply, star_trivial]
      ring
    · simp only [PiLp.inner_apply, rotFrame2DRefl, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.inner_apply, starRingEnd_apply, star_trivial]
      ring
    · exact absurd rfl hij

/-- Explicit 2D verification for `rotFrame2DPos θ`:
$\langle g, \vec{\mathbf{n}}_0 \rangle \vec{\mathbf{n}}_0 +
\langle g, \vec{\mathbf{n}}_1 \rangle \vec{\mathbf{n}}_1 = g$ for every
$g \in \mathbb{R}^2$ and $\theta \in \mathbb{R}$. -/
theorem gradient_eq_sum_rotFrame2DPos (θ : ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    ⟪g, rotFrame2DPos θ 0⟫ • rotFrame2DPos θ 0 +
    ⟪g, rotFrame2DPos θ 1⟫ • rotFrame2DPos θ 1 = g := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, PiLp.inner_apply, rotFrame2DPos,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
      starRingEnd_apply, star_trivial, smul_eq_mul]
    calc
      (Real.cos θ * g 0 + Real.sin θ * g 1) * Real.cos θ +
          (-Real.sin θ * g 0 + Real.cos θ * g 1) * -Real.sin θ
        = g 0 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = g 0 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = g 0 := mul_one _
  · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, PiLp.inner_apply, rotFrame2DPos,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
      starRingEnd_apply, star_trivial, smul_eq_mul]
    calc
      (Real.cos θ * g 0 + Real.sin θ * g 1) * Real.sin θ +
          (-Real.sin θ * g 0 + Real.cos θ * g 1) * Real.cos θ
        = g 1 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = g 1 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = g 1 := mul_one _

/-- Explicit 2D verification for `rotFrame2DRefl θ`:
$\langle g, \vec{\mathbf{n}}_0 \rangle \vec{\mathbf{n}}_0 +
\langle g, \vec{\mathbf{n}}_1 \rangle \vec{\mathbf{n}}_1 = g$ for every
$g \in \mathbb{R}^2$ and $\theta \in \mathbb{R}$. -/
theorem gradient_eq_sum_rotFrame2DRefl (θ : ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    ⟪g, rotFrame2DRefl θ 0⟫ • rotFrame2DRefl θ 0 +
    ⟪g, rotFrame2DRefl θ 1⟫ • rotFrame2DRefl θ 1 = g := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, PiLp.inner_apply, rotFrame2DRefl,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
      starRingEnd_apply, star_trivial, smul_eq_mul]
    calc
      (Real.cos θ * g 0 + Real.sin θ * g 1) * Real.cos θ +
          (Real.sin θ * g 0 + -Real.cos θ * g 1) * Real.sin θ
        = g 0 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = g 0 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = g 0 := mul_one _
  · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, PiLp.inner_apply, rotFrame2DRefl,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
      starRingEnd_apply, star_trivial, smul_eq_mul]
    calc
      (Real.cos θ * g 0 + Real.sin θ * g 1) * Real.sin θ +
          (Real.sin θ * g 0 + -Real.cos θ * g 1) * -Real.cos θ
        = g 1 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = g 1 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = g 1 := mul_one _

end TwoDimFrames

/-! ### 3. Multi-Axis Gradient Estimators over $O(n)$ (Section 4.1) -/

section MultiAxis

/-- Exact multi-axis gradient average identity in $\mathbb{R}^n$: for any $K > 0$, any
orthonormal basis $b$, and any family of orthogonal transformations $M_0, \dots, M_{K-1} \in O(n)$,
$\frac{1}{K} \sum_{k=0}^{K-1} \sum_{j=0}^{n-1} \langle g, M_k(\vec{\mathbf{n}}_j) \rangle
M_k(\vec{\mathbf{n}}_j) = g$. -/
theorem gradient_eq_multiAxis_avg {n K : ℕ} (hK : 0 < K)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (M : Fin K → (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n)) :
    ((K : ℝ))⁻¹ • ∑ k : Fin K, ∑ j : Fin n, ⟪g, M k (b j)⟫ • M k (b j) = g := by
  have hinner : ∀ k : Fin K, ∑ j : Fin n, ⟪g, M k (b j)⟫ • M k (b j) = g := fun k ↦ by
    have hb := gradient_eq_sum_orthonormalBasis (b.map (M k)) g
    simpa only [OrthonormalBasis.map_apply] using hb
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ K g, ← mul_smul]
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [inv_mul_cancel₀ hKne, one_smul]

/-- Multi-axis central finite-difference gradient estimator averaging `singleAxisCentralDiff`
across $K$ orthogonal frames $b \circ M_k$ ($k = 0, \dots, K-1$). -/
noncomputable def multiAxisCentralDiff {n K : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (p₀ : EuclideanSpace ℝ (Fin n))
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (M : Fin K → (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (h : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  ((K : ℝ))⁻¹ • ∑ k : Fin K, singleAxisCentralDiff F p₀ (b.map (M k)) h

/-- Definitional unfolding of `multiAxisCentralDiff`. -/
theorem multiAxisCentralDiff_def {n K : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (p₀ : EuclideanSpace ℝ (Fin n))
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (M : Fin K → (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (h : ℝ) :
    multiAxisCentralDiff F p₀ b M h =
      ((K : ℝ))⁻¹ • ∑ k : Fin K, singleAxisCentralDiff F p₀ (b.map (M k)) h :=
  rfl

/-- Pointwise evaluation of `multiAxisCentralDiff`. -/
@[simp, grind =]
theorem multiAxisCentralDiff_apply {n K : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (p₀ : EuclideanSpace ℝ (Fin n))
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (M : Fin K → (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (h : ℝ) :
    multiAxisCentralDiff F p₀ b M h =
      ((K : ℝ))⁻¹ • ∑ k : Fin K, singleAxisCentralDiff F p₀ (b.map (M k)) h :=
  rfl

/-- Multi-axis Squire–Trapp complex-step gradient estimator averaging `singleAxisSquireTrapp`
across $K$ orthogonal frames $b \circ M_k$ ($k = 0, \dots, K-1$). -/
noncomputable def multiAxisSquireTrapp {n K : ℕ} (F : EuclideanSpace ℂ (Fin n) → ℂ)
    (p₀ : EuclideanSpace ℝ (Fin n))
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (M : Fin K → (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (h : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  ((K : ℝ))⁻¹ • ∑ k : Fin K, singleAxisSquireTrapp F p₀ (b.map (M k)) h

/-- Definitional unfolding of `multiAxisSquireTrapp`. -/
theorem multiAxisSquireTrapp_def {n K : ℕ} (F : EuclideanSpace ℂ (Fin n) → ℂ)
    (p₀ : EuclideanSpace ℝ (Fin n))
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (M : Fin K → (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (h : ℝ) :
    multiAxisSquireTrapp F p₀ b M h =
      ((K : ℝ))⁻¹ • ∑ k : Fin K, singleAxisSquireTrapp F p₀ (b.map (M k)) h :=
  rfl

/-- Pointwise evaluation of `multiAxisSquireTrapp`. -/
@[simp, grind =]
theorem multiAxisSquireTrapp_apply {n K : ℕ} (F : EuclideanSpace ℂ (Fin n) → ℂ)
    (p₀ : EuclideanSpace ℝ (Fin n))
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (M : Fin K → (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (h : ℝ) :
    multiAxisSquireTrapp F p₀ b M h =
      ((K : ℝ))⁻¹ • ∑ k : Fin K, singleAxisSquireTrapp F p₀ (b.map (M k)) h :=
  rfl

/-- Convergence of `multiAxisCentralDiff F p₀ b M h` to $g = \nabla F(\mathbf{p}_0)$ as
$h \to 0$ ($h \ne 0$) for any $K > 0$ orthogonal frames. -/
theorem tendsto_multiAxisCentralDiff {n K : ℕ} (hK : 0 < K)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {p₀ g : EuclideanSpace ℝ (Fin n)}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (M : Fin K → (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)))
    (hF : HasGradientAt F g p₀) :
    Tendsto (multiAxisCentralDiff F p₀ b M) (𝓝[≠] 0) (𝓝 g) := by
  have hsum : Tendsto
      (fun h ↦ ((K : ℝ))⁻¹ • ∑ k : Fin K, singleAxisCentralDiff F p₀ (b.map (M k)) h)
      (𝓝[≠] 0) (𝓝 (((K : ℝ))⁻¹ • ∑ _k : Fin K, g)) :=
    (tendsto_sum_univ fun k ↦
      tendsto_singleAxisCentralDiff (b.map (M k)) hF).const_smul ((K : ℝ))⁻¹
  have hlim : ((K : ℝ))⁻¹ • ∑ _k : Fin K, g = g := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ K g, ← mul_smul]
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hK.ne'), one_smul]
  rwa [hlim] at hsum

/-- Convergence of `multiAxisSquireTrapp F p₀ b M h` to $g = \nabla F(\mathbf{p}_0)$ as
$h \to 0$ ($h \ne 0$) for any $K > 0$ orthogonal frames. -/
theorem tendsto_multiAxisSquireTrapp {n K : ℕ} (hK : 0 < K)
    {F : EuclideanSpace ℂ (Fin n) → ℂ} {p₀ g : EuclideanSpace ℝ (Fin n)}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (M : Fin K → (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)))
    (hreal : (F (realToComplexVec p₀)).im = 0)
    (hF : HasGradientAt F (realToComplexVec g) (realToComplexVec p₀)) :
    Tendsto (multiAxisSquireTrapp F p₀ b M) (𝓝[≠] 0) (𝓝 g) := by
  have hsum : Tendsto
      (fun h ↦ ((K : ℝ))⁻¹ • ∑ k : Fin K, singleAxisSquireTrapp F p₀ (b.map (M k)) h)
      (𝓝[≠] 0) (𝓝 (((K : ℝ))⁻¹ • ∑ _k : Fin K, g)) :=
    (tendsto_sum_univ fun k ↦
      tendsto_singleAxisSquireTrapp (b.map (M k)) hreal hF).const_smul ((K : ℝ))⁻¹
  have hlim : ((K : ℝ))⁻¹ • ∑ _k : Fin K, g = g := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ K g, ← mul_smul]
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hK.ne'), one_smul]
  rwa [hlim] at hsum

/-- Exactness of `multiAxisSquireTrapp` on any real quadratic form in $\mathbb{R}^n$ for every
$K > 0$ and $h \ne 0$. -/
theorem multiAxisSquireTrapp_quadratic {n K : ℕ} (hK : 0 < K)
    (A : Fin n → Fin n → ℝ) (b : Fin n → ℝ) (c : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin n))
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (M : Fin K → (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)))
    (h : ℝ) (hh : h ≠ 0) :
    multiAxisSquireTrapp
      (fun z : EuclideanSpace ℂ (Fin n) ↦
        ∑ i : Fin n, ∑ j : Fin n, (A i j : ℂ) * z i * z j +
        ∑ i : Fin n, (b i : ℂ) * z i + (c : ℂ)) p₀ e M h =
      WithLp.toLp 2 (fun i ↦ ∑ j : Fin n, (A i j + A j i) * p₀ j + b i) := by
  let g : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i ↦ ∑ j : Fin n, (A i j + A j i) * p₀ j + b i)
  have hk : ∀ k : Fin K,
      singleAxisSquireTrapp
        (fun z : EuclideanSpace ℂ (Fin n) ↦
          ∑ i : Fin n, ∑ j : Fin n, (A i j : ℂ) * z i * z j +
          ∑ i : Fin n, (b i : ℂ) * z i + (c : ℂ)) p₀ (e.map (M k)) h = g := fun k ↦
    singleAxisSquireTrapp_quadratic A b c p₀ (e.map (M k)) h hh
  rw [multiAxisSquireTrapp_apply]
  simp only [hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ K g, ← mul_smul]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hK.ne'), one_smul]

/-- Symmetric error cancellation for multi-axis gradient estimation: if directional derivative
estimates $\hat{d}_{k,j} = \langle g, M_k(\vec{\mathbf{n}}_j) \rangle + \varepsilon_{k,j}$ have
zero-sum vector error $\sum_{k, j} \varepsilon_{k,j} M_k(\vec{\mathbf{n}}_j) = 0$, then their
multi-axis average recovers $g$ identically. -/
theorem multiAxis_error_cancellation {n K : ℕ} (hK : 0 < K)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (M : Fin K → (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n)) (d err : Fin K → Fin n → ℝ)
    (hd : ∀ k j, d k j = ⟪g, M k (b j)⟫ + err k j)
    (herr : ∑ k : Fin K, ∑ j : Fin n, err k j • M k (b j) = 0) :
    ((K : ℝ))⁻¹ • ∑ k : Fin K, ∑ j : Fin n, d k j • M k (b j) = g := by
  have hsplit : ∑ k : Fin K, ∑ j : Fin n, d k j • M k (b j) =
      (∑ k : Fin K, ∑ j : Fin n, ⟪g, M k (b j)⟫ • M k (b j)) +
      (∑ k : Fin K, ∑ j : Fin n, err k j • M k (b j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hd k j, add_smul]
  rw [hsplit, herr, add_zero]
  exact gradient_eq_multiAxis_avg hK b M g

end MultiAxis

/-! ### 4. 2D Half-Circle Multi-Axis Analysis & Trigonometric Sums (Section 4.2) -/

section HalfCircle2D

/-- Uniformly spaced unit vector on the 2D upper half-circle:
$\vec{\mathbf{n}}_k = (\cos(\pi k / K), \sin(\pi k / K))$. -/
noncomputable def halfCircleVec (K k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![Real.cos (Real.pi * (k : ℝ) / (K : ℝ)), Real.sin (Real.pi * (k : ℝ) / (K : ℝ))]

/-- Coordinate $0$ of `halfCircleVec K k` is $\cos(\pi k / K)$. -/
@[simp, grind =]
theorem halfCircleVec_apply_zero (K k : ℕ) :
    halfCircleVec K k 0 = Real.cos (Real.pi * (k : ℝ) / (K : ℝ)) :=
  rfl

/-- Coordinate $1$ of `halfCircleVec K k` is $\sin(\pi k / K)$. -/
@[simp, grind =]
theorem halfCircleVec_apply_one (K k : ℕ) :
    halfCircleVec K k 1 = Real.sin (Real.pi * (k : ℝ) / (K : ℝ)) :=
  rfl

/-- Every half-circle direction vector `halfCircleVec K k` has Euclidean norm $1$. -/
theorem norm_halfCircleVec (K k : ℕ) : ‖halfCircleVec K k‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, halfCircleVec_apply_zero, halfCircleVec_apply_one,
    Real.norm_eq_abs, sq_abs]
  rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- When $K = 2m$ ($m > 0$), pairing index $k$ with $k + m$ yields orthogonal unit vectors
$\langle \vec{\mathbf{n}}_k, \vec{\mathbf{n}}_{k+m} \rangle = 0$. -/
theorem inner_halfCircleVec_orth {m : ℕ} (hm : 0 < m) (k : ℕ) :
    ⟪halfCircleVec (2 * m) k, halfCircleVec (2 * m) (k + m)⟫ = 0 := by
  have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hang : Real.pi * ((k + m : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) =
      Real.pi * (k : ℝ) / ((2 * m : ℕ) : ℝ) + Real.pi / 2 := by
    push_cast
    field_simp [hmne]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, halfCircleVec_apply_zero,
    halfCircleVec_apply_one, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    hang, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  ring

private lemma two_pi_div_ne_mul_two_pi {K : ℕ} (hK : 2 ≤ K) (m : ℤ) :
    2 * Real.pi / (K : ℝ) ≠ (m : ℝ) * (2 * Real.pi) := by
  intro heq
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hm1 : (m : ℝ) * (K : ℝ) = 1 := by
    have hmul : (2 * Real.pi / (K : ℝ)) * (K : ℝ) = ((m : ℝ) * (2 * Real.pi)) * (K : ℝ) :=
      congrArg (· * (K : ℝ)) heq
    rw [div_mul_cancel₀ _ hKne] at hmul
    apply mul_left_cancel₀ hpi
    linarith
  have hm_int : m * (K : ℤ) = 1 := by exact_mod_cast hm1
  have hK_dvd : (K : ℤ) ∣ 1 := ⟨m, by linarith⟩
  have hKle : (K : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hK_dvd
  omega

private lemma sum_cos_two_pi_div_halfCircle {K : ℕ} (hK : 2 ≤ K) :
    ∑ k ∈ Finset.range K, Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ)) = 0 := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrew : ∀ k : ℕ, Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ)) =
      Real.cos ((2 * Real.pi / (K : ℝ)) * (k : ℝ) + 0) := fun k ↦ by
    congr 1
    ring
  simp_rw [hrew]
  rw [Real.sum_cos K (two_pi_div_ne_mul_two_pi hK) 0]
  have hsin : Real.sin ((K : ℝ) * (2 * Real.pi / (K : ℝ)) / 2) = 0 := by
    have harg : (K : ℝ) * (2 * Real.pi / (K : ℝ)) / 2 = Real.pi := by
      field_simp [hKne]
    rw [harg, Real.sin_pi]
  rw [hsin, zero_mul, zero_div]

private lemma sum_sin_two_pi_div_halfCircle {K : ℕ} (hK : 2 ≤ K) :
    ∑ k ∈ Finset.range K, Real.sin (2 * Real.pi * (k : ℝ) / (K : ℝ)) = 0 := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrew : ∀ k : ℕ, Real.sin (2 * Real.pi * (k : ℝ) / (K : ℝ)) =
      Real.sin ((2 * Real.pi / (K : ℝ)) * (k : ℝ) + 0) := fun k ↦ by
    congr 1
    ring
  simp_rw [hrew]
  rw [Real.sum_sin K (two_pi_div_ne_mul_two_pi hK) 0]
  have hsin : Real.sin ((K : ℝ) * (2 * Real.pi / (K : ℝ)) / 2) = 0 := by
    have harg : (K : ℝ) * (2 * Real.pi / (K : ℝ)) / 2 = Real.pi := by
      field_simp [hKne]
    rw [harg, Real.sin_pi]
  rw [hsin, zero_mul, zero_div]

/-- Exact trigonometric sum identity (Equation 5 in Section 4.2): for every even $K > 0$,
$\sum_{k=0}^{K-1} \cos^2(\pi k / K) = K / 2$. -/
theorem sum_cos_sq_halfCircle {K : ℕ} (hK : 0 < K) (hKeven : Even K) :
    ∑ k ∈ Finset.range K, Real.cos (Real.pi * (k : ℝ) / (K : ℝ)) ^ 2 = (K : ℝ) / 2 := by
  have hK2 : 2 ≤ K := by
    rcases hKeven with ⟨m, rfl⟩
    omega
  have hid : ∀ k : ℕ, Real.cos (Real.pi * (k : ℝ) / (K : ℝ)) ^ 2 =
      (1 + Real.cos (2 * Real.pi * (k : ℝ) / (K : ℝ))) / 2 := fun k ↦ by
    have h2 : 2 * Real.pi * (k : ℝ) / (K : ℝ) = 2 * (Real.pi * (k : ℝ) / (K : ℝ)) := by ring
    rw [h2, Real.cos_two_mul]
    ring
  simp_rw [hid, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one, sum_cos_two_pi_div_halfCircle hK2, add_zero]

/-- Exact trigonometric sum identity for sine squares: for every even $K > 0$,
$\sum_{k=0}^{K-1} \sin^2(\pi k / K) = K / 2$. -/
theorem sum_sin_sq_halfCircle {K : ℕ} (hK : 0 < K) (hKeven : Even K) :
    ∑ k ∈ Finset.range K, Real.sin (Real.pi * (k : ℝ) / (K : ℝ)) ^ 2 = (K : ℝ) / 2 := by
  have hsum : (∑ k ∈ Finset.range K, Real.cos (Real.pi * (k : ℝ) / (K : ℝ)) ^ 2) +
      (∑ k ∈ Finset.range K, Real.sin (Real.pi * (k : ℝ) / (K : ℝ)) ^ 2) = (K : ℝ) := by
    rw [← Finset.sum_add_distrib]
    simp_rw [Real.cos_sq_add_sin_sq, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  linarith [sum_cos_sq_halfCircle hK hKeven]

/-- Exact trigonometric orthogonality identity (Equation 6 in Section 4.2): for every even $K > 0$,
$\sum_{k=0}^{K-1} \sin(\pi k / K) \cos(\pi k / K) = 0$. -/
theorem sum_sin_mul_cos_halfCircle {K : ℕ} (hK : 0 < K) (hKeven : Even K) :
    ∑ k ∈ Finset.range K,
      Real.sin (Real.pi * (k : ℝ) / (K : ℝ)) * Real.cos (Real.pi * (k : ℝ) / (K : ℝ)) = 0 := by
  have hK2 : 2 ≤ K := by
    rcases hKeven with ⟨m, rfl⟩
    omega
  have hid : ∀ k : ℕ,
      Real.sin (Real.pi * (k : ℝ) / (K : ℝ)) * Real.cos (Real.pi * (k : ℝ) / (K : ℝ)) =
      Real.sin (2 * Real.pi * (k : ℝ) / (K : ℝ)) / 2 := fun k ↦ by
    have h2 : 2 * Real.pi * (k : ℝ) / (K : ℝ) = 2 * (Real.pi * (k : ℝ) / (K : ℝ)) := by ring
    rw [h2, Real.sin_two_mul]
    ring
  simp_rw [hid, ← Finset.sum_div, sum_sin_two_pi_div_halfCircle hK2, zero_div]

/-- Unnormalized 2D half-circle Squire–Trapp gradient sum
$\sum_{k=0}^{K-1} D^{\mathrm{ST}}_h F(\mathbf{p}_0; \vec{\mathbf{n}}_k) \vec{\mathbf{n}}_k$. -/
noncomputable def halfCircleSquireTrappSum (F : EuclideanSpace ℂ (Fin 2) → ℂ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) (K : ℕ) (h : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ∑ k ∈ Finset.range K, dirSquireTrapp F p₀ (halfCircleVec K k) h • halfCircleVec K k

/-- Pointwise evaluation of `halfCircleSquireTrappSum`. -/
@[simp, grind =]
theorem halfCircleSquireTrappSum_apply (F : EuclideanSpace ℂ (Fin 2) → ℂ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) (K : ℕ) (h : ℝ) :
    halfCircleSquireTrappSum F p₀ K h =
      ∑ k ∈ Finset.range K, dirSquireTrapp F p₀ (halfCircleVec K k) h • halfCircleVec K k :=
  rfl

/-- Normalized 2D half-circle Squire–Trapp gradient estimator (dividing by $K/2$, the number of
orthogonal axes). -/
noncomputable def halfCircleSquireTrapp (F : EuclideanSpace ℂ (Fin 2) → ℂ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) (K : ℕ) (h : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ((K : ℝ) / 2)⁻¹ • halfCircleSquireTrappSum F p₀ K h

/-- Pointwise evaluation of `halfCircleSquireTrapp`. -/
@[simp, grind =]
theorem halfCircleSquireTrapp_apply (F : EuclideanSpace ℂ (Fin 2) → ℂ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) (K : ℕ) (h : ℝ) :
    halfCircleSquireTrapp F p₀ K h = ((K : ℝ) / 2)⁻¹ • halfCircleSquireTrappSum F p₀ K h :=
  rfl

/-- Closed-form exactness of the 2D half-circle Squire–Trapp sum on $F(x, y) = x^2 + y^2$
(Equations 4–7 in Section 4.2): for every even $K > 0$ and every $h \ne 0$, the unnormalized sum
equals $(K x, K y)$ and the normalized estimator equals $(2x, 2y) = \nabla(x^2 + y^2)$. -/
theorem halfCircleSquireTrappSum_circle (p₀ : EuclideanSpace ℝ (Fin 2)) {K : ℕ}
    (hK : 0 < K) (hKeven : Even K) {h : ℝ} (hh : h ≠ 0) :
    halfCircleSquireTrappSum (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 0 ^ 2 + z 1 ^ 2) p₀ K h =
      (K : ℝ) • p₀ ∧
    halfCircleSquireTrapp (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 0 ^ 2 + z 1 ^ 2) p₀ K h =
      (2 : ℝ) • p₀ := by
  have hdir : ∀ k : ℕ,
      dirSquireTrapp (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 0 ^ 2 + z 1 ^ 2)
        p₀ (halfCircleVec K k) h =
      2 * p₀ 0 * Real.cos (Real.pi * (k : ℝ) / (K : ℝ)) +
      2 * p₀ 1 * Real.sin (Real.pi * (k : ℝ) / (K : ℝ)) := fun k ↦ by
    rw [dirSquireTrapp_apply]
    have him : ((realToComplexVec p₀ +
        (Complex.I * (h : ℂ)) • realToComplexVec (halfCircleVec K k)) 0 ^ 2 +
        (realToComplexVec p₀ +
        (Complex.I * (h : ℂ)) • realToComplexVec (halfCircleVec K k)) 1 ^ 2).im =
        (2 * p₀ 0 * Real.cos (Real.pi * (k : ℝ) / (K : ℝ)) +
        2 * p₀ 1 * Real.sin (Real.pi * (k : ℝ) / (K : ℝ))) * h := by
      simp only [sq, PiLp.add_apply, PiLp.smul_apply, realToComplexVec_apply,
        halfCircleVec_apply_zero, halfCircleVec_apply_one, smul_eq_mul,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        zero_mul, sub_zero, zero_add, one_mul]
      ring
    rw [him, mul_div_cancel_right₀ _ hh]
  have hcoord : ∀ idx : Fin 2, ∀ s : Finset ℕ, ∀ f : ℕ → EuclideanSpace ℝ (Fin 2),
      (∑ k ∈ s, f k) idx = ∑ k ∈ s, f k idx := fun idx s f ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hsum_eq : halfCircleSquireTrappSum
      (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 0 ^ 2 + z 1 ^ 2) p₀ K h = (K : ℝ) • p₀ := by
    ext i
    fin_cases i
    · rw [Fin.zero_eta, halfCircleSquireTrappSum_apply, PiLp.smul_apply, smul_eq_mul, hcoord 0]
      simp_rw [PiLp.smul_apply, hdir, halfCircleVec_apply_zero, smul_eq_mul]
      have hterms : ∀ k ∈ Finset.range K,
          (2 * p₀ 0 * Real.cos (Real.pi * (k : ℝ) / (K : ℝ)) +
           2 * p₀ 1 * Real.sin (Real.pi * (k : ℝ) / (K : ℝ))) *
          Real.cos (Real.pi * (k : ℝ) / (K : ℝ)) =
          2 * p₀ 0 * Real.cos (Real.pi * (k : ℝ) / (K : ℝ)) ^ 2 +
          2 * p₀ 1 * (Real.sin (Real.pi * (k : ℝ) / (K : ℝ)) *
            Real.cos (Real.pi * (k : ℝ) / (K : ℝ))) := fun k _ ↦ by ring
      rw [Finset.sum_congr rfl hterms, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, sum_cos_sq_halfCircle hK hKeven,
        sum_sin_mul_cos_halfCircle hK hKeven]
      ring
    · rw [Fin.mk_one, halfCircleSquireTrappSum_apply, PiLp.smul_apply, smul_eq_mul, hcoord 1]
      simp_rw [PiLp.smul_apply, hdir, halfCircleVec_apply_one, smul_eq_mul]
      have hterms : ∀ k ∈ Finset.range K,
          (2 * p₀ 0 * Real.cos (Real.pi * (k : ℝ) / (K : ℝ)) +
           2 * p₀ 1 * Real.sin (Real.pi * (k : ℝ) / (K : ℝ))) *
          Real.sin (Real.pi * (k : ℝ) / (K : ℝ)) =
          2 * p₀ 1 * Real.sin (Real.pi * (k : ℝ) / (K : ℝ)) ^ 2 +
          2 * p₀ 0 * (Real.sin (Real.pi * (k : ℝ) / (K : ℝ)) *
            Real.cos (Real.pi * (k : ℝ) / (K : ℝ))) := fun k _ ↦ by ring
      rw [Finset.sum_congr rfl hterms, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, sum_sin_sq_halfCircle hK hKeven,
        sum_sin_mul_cos_halfCircle hK hKeven]
      ring
  refine ⟨hsum_eq, ?_⟩
  rw [halfCircleSquireTrapp_apply, hsum_eq, ← mul_smul]
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hnorm : ((K : ℝ) / 2)⁻¹ * (K : ℝ) = 2 := by field_simp [hKne]
  rw [hnorm]

/-- Exactness of `halfCircleSquireTrapp` on any general 2D real quadratic form
$F(z) = \sum_{i, j} A_{ij} z_i z_j + \sum_i b_i z_i + c$ for every even $K > 0$ and every
$h \ne 0$. -/
theorem halfCircleSquireTrapp_quadratic (A : Fin 2 → Fin 2 → ℝ) (b : Fin 2 → ℝ) (c : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) {K : ℕ} (hK : 0 < K) (hKeven : Even K)
    {h : ℝ} (hh : h ≠ 0) :
    halfCircleSquireTrapp
      (fun z : EuclideanSpace ℂ (Fin 2) ↦
        ∑ i : Fin 2, ∑ j : Fin 2, (A i j : ℂ) * z i * z j +
        ∑ i : Fin 2, (b i : ℂ) * z i + (c : ℂ)) p₀ K h =
      WithLp.toLp 2 (fun i ↦ ∑ j : Fin 2, (A i j + A j i) * p₀ j + b i) := by
  let g : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i ↦ ∑ j : Fin 2, (A i j + A j i) * p₀ j + b i)
  have hdir : ∀ k : ℕ,
      dirSquireTrapp
        (fun z : EuclideanSpace ℂ (Fin 2) ↦
          ∑ i : Fin 2, ∑ j : Fin 2, (A i j : ℂ) * z i * z j +
          ∑ i : Fin 2, (b i : ℂ) * z i + (c : ℂ)) p₀ (halfCircleVec K k) h =
      g 0 * Real.cos (Real.pi * (k : ℝ) / (K : ℝ)) +
      g 1 * Real.sin (Real.pi * (k : ℝ) / (K : ℝ)) := fun k ↦ by
    rw [dirSquireTrapp_quadratic A b c p₀ (halfCircleVec K k) h hh]
    have hg0 : g 0 = (A 0 0 + A 0 0) * p₀ 0 + (A 0 1 + A 1 0) * p₀ 1 + b 0 := by
      simp [g, Fin.sum_univ_two]
    have hg1 : g 1 = (A 1 0 + A 0 1) * p₀ 0 + (A 1 1 + A 1 1) * p₀ 1 + b 1 := by
      simp [g, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, halfCircleVec_apply_zero, halfCircleVec_apply_one, hg0, hg1]
    ring
  have hcoord : ∀ idx : Fin 2, ∀ s : Finset ℕ, ∀ f : ℕ → EuclideanSpace ℝ (Fin 2),
      (∑ k ∈ s, f k) idx = ∑ k ∈ s, f k idx := fun idx s f ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [halfCircleSquireTrapp_apply, halfCircleSquireTrappSum_apply]
  ext idx
  fin_cases idx
  · rw [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, hcoord 0]
    simp_rw [PiLp.smul_apply, hdir, halfCircleVec_apply_zero, smul_eq_mul]
    have hterms : ∀ k ∈ Finset.range K,
        (g 0 * Real.cos (Real.pi * (k : ℝ) / (K : ℝ)) +
         g 1 * Real.sin (Real.pi * (k : ℝ) / (K : ℝ))) *
        Real.cos (Real.pi * (k : ℝ) / (K : ℝ)) =
        g 0 * Real.cos (Real.pi * (k : ℝ) / (K : ℝ)) ^ 2 +
        g 1 * (Real.sin (Real.pi * (k : ℝ) / (K : ℝ)) *
          Real.cos (Real.pi * (k : ℝ) / (K : ℝ))) := fun k _ ↦ by ring
    rw [Finset.sum_congr rfl hterms, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, sum_cos_sq_halfCircle hK hKeven, sum_sin_mul_cos_halfCircle hK hKeven]
    field_simp [hKne]
    ring
  · rw [Fin.mk_one, PiLp.smul_apply, smul_eq_mul, hcoord 1]
    simp_rw [PiLp.smul_apply, hdir, halfCircleVec_apply_one, smul_eq_mul]
    have hterms : ∀ k ∈ Finset.range K,
        (g 0 * Real.cos (Real.pi * (k : ℝ) / (K : ℝ)) +
         g 1 * Real.sin (Real.pi * (k : ℝ) / (K : ℝ))) *
        Real.sin (Real.pi * (k : ℝ) / (K : ℝ)) =
        g 1 * Real.sin (Real.pi * (k : ℝ) / (K : ℝ)) ^ 2 +
        g 0 * (Real.sin (Real.pi * (k : ℝ) / (K : ℝ)) *
          Real.cos (Real.pi * (k : ℝ) / (K : ℝ))) := fun k _ ↦ by ring
    rw [Finset.sum_congr rfl hterms, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, sum_sin_sq_halfCircle hK hKeven, sum_sin_mul_cos_halfCircle hK hKeven]
    field_simp [hKne]
    ring

end HalfCircle2D

end Papers.arxiv_2312_00228

end
