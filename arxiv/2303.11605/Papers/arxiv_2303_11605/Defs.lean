module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shouvik Datta Choudhury, "2-Radical Laplace
   Operators", arXiv:2303.11605, https://arxiv.org/abs/2303.11605. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Core Definitions and Pointwise Laws for 2-Radical Laplace Operators

This module formalizes the foundational definitions and valid algebraic and analytic properties
from Sections 1–3 of Shouvik Datta Choudhury, *2-Radical Laplace Operators* (`arXiv:2303.11605v1`,
`main.tex:66–351`), working on canonical `Mathlib` and `TauCeti` carriers:

1. **Section 1 Preliminaries (`main.tex:66–188`)**:
   - Real $L^2(\mu)$ pairing `l2Inner`, squared $L^2(\mu)$ energy `l2EnergySq`, finite orthogonal
     expansion coefficients `orthoCoeff`, and finite orthogonal decomposition.
   - Formal self-adjointness on homogeneous Dirichlet test functions (`IsFormallySelfAdjointOn`,
     `main.tex:150–155`) and uniform matrix ellipticity (`IsUniformlyEllipticMatrix`,
     `main.tex:158–167`) with diagonal and trace bounds plus non-degenerate inhabitants.
   - Smooth curve parametrizations of the unit circle (`unitCircleParam`, `main.tex:173`) and
     affine line segments (`segmentParam`, `main.tex:174`).

2. **Section 2 Discrete Spectral Functional Calculus (`main.tex:189–206`)**:
   - Finite modal functional calculus `modalSpectralOp` and modal square-root operator
     `modalSqrtOp`, proving linearity, symmetry, and recording the sign relation for
     $f(x) = -x$ (`main.tex:196–199`).

3. **Section 3 The 2-Radical Laplace Operator (`main.tex:207–351`)**:
   - Canonical Riemannian gradient and divergence identities on `TauCeti` Riemannian manifolds
     (`main.tex:219–255`).
   - The **2-radical Laplace–Beltrami operator**
     `radicalLaplaceBeltrami I f x = Real.sqrt |TauCeti.Manifold.laplaceBeltrami I f x|`
     (`main.tex:256–260, 350`), the flat Euclidean **2-radical Laplacian**
     `radicalLaplacian f x = Real.sqrt |Δ f x|`, and the one-dimensional specialization
     `radicalLaplacian1D f x = Real.sqrt |iteratedDeriv 2 f x|`, together with exact
     compatibility theorems connecting all three representations.
   - Sharp nonlinear pointwise properties: nonnegativity, square law
     $(\mathfrak{D}f)^2 = |\Delta f|$, evenness $\mathfrak{D}(-f) = \mathfrak{D}f$, exact
     $\tfrac{1}{2}$-homogeneity $\mathfrak{D}(cf) = \sqrt{|c|}\,\mathfrak{D}f$, subadditivity
     $\mathfrak{D}(f + h) \le \mathfrak{D}f + \mathfrak{D}h$ with exact equality characterization
     $\Delta f = 0 \vee \Delta h = 0$, reverse triangle inequality, harmonic kernel equivalence
     $\mathfrak{D}f = 0 \iff \Delta f = 0$, vector-subspace structure of the harmonic kernel,
     and squared Leibniz product bound.

## Main declarations

* `Papers.arxiv_2303_11605.l2Inner`, `Papers.arxiv_2303_11605.l2EnergySq`
* `Papers.arxiv_2303_11605.IsFormallySelfAdjointOn`,
  `Papers.arxiv_2303_11605.IsUniformlyEllipticMatrix`
* `Papers.arxiv_2303_11605.modalSpectralOp`, `Papers.arxiv_2303_11605.modalSqrtOp`
* `Papers.arxiv_2303_11605.radicalLaplaceBeltrami`,
  `Papers.arxiv_2303_11605.radicalLaplacian`,
  `Papers.arxiv_2303_11605.radicalLaplacian1D`
* `Papers.arxiv_2303_11605.radicalLaplaceBeltrami_smul`,
  `Papers.arxiv_2303_11605.radicalLaplaceBeltrami_add_le`,
  `Papers.arxiv_2303_11605.radicalLaplaceBeltrami_add_eq_add_iff`,
  `Papers.arxiv_2303_11605.radicalLaplaceBeltrami_eq_zero_iff`

## Source correspondence

* `main.tex:67–104` — `l2Inner`, `l2EnergySq`, `orthoCoeff`, `orthoCoeff_sum_smul_eq`
* `main.tex:150–170` — `IsFormallySelfAdjointOn`, `IsUniformlyEllipticMatrix`
* `main.tex:171–174` — `unitCircleParam`, `segmentParam`
* `main.tex:190–206` — `modalSpectralOp`, `modalSqrtOp`,
  `modalSpectralOp_neg_id_eq_neg_modalSqrtOp`
* `main.tex:219–260, 350` — `radicalLaplaceBeltrami`, `radicalLaplacian`, `radicalLaplacian1D`

## Formalization Notes

In `main.tex:196–199`, substituting $f(x) = -x$ into
$f(\sqrt{-\Delta}) = \int_0^\infty f(\lambda)\,dE_\lambda$ yields $-\sqrt{-\Delta}$ rather than
$+\int_0^\infty \lambda\,dE_\lambda$; see `modalSpectralOp_neg_id_eq_neg_modalSqrtOp`. Pointwise
regularity and linearity claims from `main.tex:261–269` are audited and refuted in
`OperatorCounterexamples.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_11605

open Bundle FiberBundle InnerProductSpace MeasureTheory Set TauCeti TauCeti.Manifold
open scoped ContDiff Laplacian Manifold Topology

/-! ### Real-number square-root algebra for 2-radical operators -/

/-- Exact real algebra lemma: for nonnegative `a, b`, `√(a + b) ≤ √a + √b`. -/
theorem sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have hsum : 0 ≤ Real.sqrt a + Real.sqrt b := add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
  rw [← Real.sqrt_sq hsum]
  apply Real.sqrt_le_sqrt
  have hmul : 0 ≤ 2 * (Real.sqrt a * Real.sqrt b) := by positivity
  calc
    a + b = Real.sqrt a ^ 2 + Real.sqrt b ^ 2 := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
    _ ≤ Real.sqrt a ^ 2 + Real.sqrt b ^ 2 + 2 * (Real.sqrt a * Real.sqrt b) :=
      le_add_of_nonneg_right hmul
    _ = (Real.sqrt a + Real.sqrt b) ^ 2 := by ring

/-- Subadditivity of `x ↦ √|x|` on all real numbers: `√|x + y| ≤ √|x| + √|y|`. -/
theorem sqrt_abs_add_le (x y : ℝ) :
    Real.sqrt |x + y| ≤ Real.sqrt |x| + Real.sqrt |y| :=
  (Real.sqrt_le_sqrt (abs_add_le x y)).trans (sqrt_add_le_add_sqrt (abs_nonneg x) (abs_nonneg y))

/-- Reverse triangle inequality for `x ↦ √|x|`: `|(√|x| - √|y|)| ≤ √|x - y|`. -/
theorem abs_sqrt_abs_sub_sqrt_abs_le (x y : ℝ) :
    |(Real.sqrt |x| - Real.sqrt |y|)| ≤ Real.sqrt |x - y| := by
  rw [abs_sub_le_iff]
  constructor
  · have h := sqrt_abs_add_le (x - y) y
    rw [sub_add_cancel] at h
    linarith
  · have h := sqrt_abs_add_le (y - x) x
    rw [sub_add_cancel, abs_sub_comm y x] at h
    linarith

/-- Exact additivity characterization for `x ↦ √|x|`: equality `√|x + y| = √|x| + √|y|` holds if
and only if at least one summand vanishes (`x = 0 ∨ y = 0`). Even same-sign nonzero reals fail
additivity since `√(|x| + |y|) < √|x| + √|y|` whenever `x ≠ 0` and `y ≠ 0`. -/
theorem sqrt_abs_add_eq_add_iff (x y : ℝ) :
    Real.sqrt |x + y| = Real.sqrt |x| + Real.sqrt |y| ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h
    have hsq : (Real.sqrt |x + y|) ^ 2 = (Real.sqrt |x| + Real.sqrt |y|) ^ 2 := by rw [h]
    rw [Real.sq_sqrt (abs_nonneg (x + y))] at hsq
    have hexp : (Real.sqrt |x| + Real.sqrt |y|) ^ 2 =
        |x| + |y| + 2 * (Real.sqrt |x| * Real.sqrt |y|) := by
      calc
        (Real.sqrt |x| + Real.sqrt |y|) ^ 2
            = Real.sqrt |x| ^ 2 + Real.sqrt |y| ^ 2 + 2 * (Real.sqrt |x| * Real.sqrt |y|) := by
                ring
        _ = |x| + |y| + 2 * (Real.sqrt |x| * Real.sqrt |y|) := by
            rw [Real.sq_sqrt (abs_nonneg x), Real.sq_sqrt (abs_nonneg y)]
    rw [hexp] at hsq
    have htri : |x + y| ≤ |x| + |y| := abs_add_le x y
    have hnonneg : 0 ≤ Real.sqrt |x| * Real.sqrt |y| := by positivity
    have hprod_zero : Real.sqrt |x| * Real.sqrt |y| = 0 := by linarith
    rcases mul_eq_zero.mp hprod_zero with hx | hy
    · left
      have hx0 : |x| = 0 := (Real.sqrt_eq_zero (abs_nonneg x)).mp hx
      exact abs_eq_zero.mp hx0
    · right
      have hy0 : |y| = 0 := (Real.sqrt_eq_zero (abs_nonneg y)).mp hy
      exact abs_eq_zero.mp hy0
  · rintro (rfl | rfl) <;> simp

/-- Exact characterization of fixed points of `t ↦ √|t|`: a real number satisfies `t = √|t|` if
and only if `t = 0` or `t = 1`. -/
theorem eq_sqrt_abs_iff (t : ℝ) : t = Real.sqrt |t| ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro h
    have ht0 : 0 ≤ t := by
      rw [h]
      exact Real.sqrt_nonneg |t|
    have hsq : t ^ 2 = |t| := by
      calc
        t ^ 2 = (Real.sqrt |t|) ^ 2 := by rw [← h]
        _ = |t| := Real.sq_sqrt (abs_nonneg t)
    rw [abs_of_nonneg ht0] at hsq
    have hfac : t * (t - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with ht | ht1
    · exact Or.inl ht
    · exact Or.inr (sub_eq_zero.mp ht1)
  · rintro (rfl | rfl) <;> simp

/-! ### Section 1: $L^2(\mu)$ inner-product preliminaries, formal symmetry, and ellipticity -/

section Preliminaries

variable {α : Type*} [MeasurableSpace α]

/-- The real $L^2(\mu)$ integral pairing $\langle f, g \rangle = \int f(x) g(x)\,d\mu(x)$
(`main.tex:71`). -/
def l2Inner (μ : Measure α) (f g : α → ℝ) : ℝ :=
  ∫ x, f x * g x ∂μ

/-- Unfolding identity for `l2Inner`. -/
theorem l2Inner_def (μ : Measure α) (f g : α → ℝ) :
    l2Inner μ f g = ∫ x, f x * g x ∂μ := by rfl

/-- The squared $L^2(\mu)$ norm $\int f(x)^2\,d\mu(x)$ (`main.tex:73`). -/
def l2EnergySq (μ : Measure α) (f : α → ℝ) : ℝ :=
  ∫ x, f x ^ 2 ∂μ

/-- Unfolding identity for `l2EnergySq`. -/
theorem l2EnergySq_def (μ : Measure α) (f : α → ℝ) :
    l2EnergySq μ f = ∫ x, f x ^ 2 ∂μ := by rfl

/-- Symmetry of the real $L^2(\mu)$ pairing (`main.tex:71`). -/
theorem l2Inner_comm (μ : Measure α) (f g : α → ℝ) :
    l2Inner μ f g = l2Inner μ g f := by
  simp only [l2Inner, mul_comm]

/-- Self-pairing equals `l2EnergySq` (`main.tex:73`). -/
@[local simp]
theorem l2Inner_self_eq_l2EnergySq (μ : Measure α) (f : α → ℝ) :
    l2Inner μ f f = l2EnergySq μ f := by
  simp only [l2Inner, l2EnergySq, sq]

/-- Nonnegativity of `l2EnergySq` (`main.tex:73`). -/
theorem l2EnergySq_nonneg (μ : Measure α) (f : α → ℝ) :
    0 ≤ l2EnergySq μ f :=
  integral_nonneg fun x ↦ sq_nonneg (f x)

/-- Left scalar homogeneity of `l2Inner`. -/
theorem l2Inner_smul_left (μ : Measure α) (c : ℝ) (f g : α → ℝ) :
    l2Inner μ (c • f) g = c * l2Inner μ f g := by
  simp only [l2Inner, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

/-- Right scalar homogeneity of `l2Inner`. -/
theorem l2Inner_smul_right (μ : Measure α) (c : ℝ) (f g : α → ℝ) :
    l2Inner μ f (c • g) = c * l2Inner μ f g := by
  rw [l2Inner_comm, l2Inner_smul_left, l2Inner_comm]

/-- Quadratic scaling of `l2EnergySq` under scalar multiplication. -/
theorem l2EnergySq_smul (μ : Measure α) (c : ℝ) (f : α → ℝ) :
    l2EnergySq μ (c • f) = c ^ 2 * l2EnergySq μ f := by
  have hfun : (fun x ↦ (c • f) x ^ 2) = fun x ↦ c ^ 2 * f x ^ 2 := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [l2EnergySq, hfun, integral_const_mul]

/-- Orthogonal projection coefficient $c_i = \frac{\int f u_i\,d\mu}{\int u_i^2\,d\mu}$ for a mode
$u_i$ (`main.tex:102`). -/
def orthoCoeff (μ : Measure α) (u f : α → ℝ) : ℝ :=
  l2Inner μ f u / l2EnergySq μ u

/-- Unfolding identity for `orthoCoeff`. -/
theorem orthoCoeff_def (μ : Measure α) (u f : α → ℝ) :
    orthoCoeff μ u f = l2Inner μ f u / l2EnergySq μ u := by rfl

/-- Exact recovery of expansion coefficients for a finite pairwise $L^2(\mu)$-orthogonal basis of
positive-energy functions (`main.tex:93–103`). -/
theorem orthoCoeff_sum_smul_eq {ι : Type*} (s : Finset ι) (μ : Measure α)
    (u : ι → α → ℝ) (c : ι → ℝ) {i : ι} (hi : i ∈ s)
    (hpos : 0 < l2EnergySq μ (u i))
    (hint : ∀ j ∈ s, ∀ k ∈ s, Integrable (fun x ↦ u j x * u k x) μ)
    (horth : ∀ j ∈ s, j ≠ i → l2Inner μ (u j) (u i) = 0) :
    orthoCoeff μ (u i) (fun x ↦ ∑ j ∈ s, c j * u j x) = c i := by
  have hfun :
      (fun x ↦ (∑ j ∈ s, c j * u j x) * u i x) =
        fun x ↦ ∑ j ∈ s, c j * (u j x * u i x) := by
    ext x
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hinner :
      l2Inner μ (fun x ↦ ∑ j ∈ s, c j * u j x) (u i) = c i * l2EnergySq μ (u i) := by
    rw [l2Inner, hfun, integral_finsetSum s fun j hj ↦ (hint j hj i hi).const_mul (c j)]
    rw [Finset.sum_eq_single i]
    · rw [integral_const_mul]
      simp only [l2EnergySq, sq]
    · intro j hj hji
      rw [integral_const_mul, show ∫ x, u j x * u i x ∂μ = 0 from horth j hj hji, mul_zero]
    · intro hni
      exact absurd hi hni
  rw [orthoCoeff, hinner, mul_div_cancel_right₀ (c i) (ne_of_gt hpos)]

/-- Concrete non-vacuity witness for `orthoCoeff_sum_smul_eq` on `(0, 1]` using the orthogonal
pair `u₀(x) = 1` and `u₁(x) = 2x - 1`. -/
theorem exists_orthogonal_pair_orthoCoeff_witness :
    ∃ (μ : Measure ℝ) (u : Fin 2 → ℝ → ℝ),
      (∀ i, 0 < l2EnergySq μ (u i)) ∧
      l2Inner μ (u 0) (u 1) = 0 ∧
      orthoCoeff μ (u 0) (fun x ↦ 3 * u 0 x - 5 * u 1 x) = 3 := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  let u : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun x ↦ 2 * x - 1]
  have hu0 : l2EnergySq μ (u 0) = 1 := by
    change ∫ x in Ioc (0 : ℝ) 1, (1 : ℝ) ^ 2 = 1
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num
  refine ⟨μ, u, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · change 0 < l2EnergySq μ (u 0)
      linarith [hu0]
    · change 0 < l2EnergySq μ (u 1)
      have hcont : Continuous (fun x : ℝ ↦ (2 * x - 1) ^ 2) := by continuity
      have hint : IntervalIntegrable (fun x : ℝ ↦ (2 * x - 1) ^ 2) volume 0 1 :=
        hcont.intervalIntegrable 0 1
      have h1 : l2EnergySq μ (u 1) = 1 / 3 := by
        change ∫ x in Ioc (0 : ℝ) 1, (2 * x - 1) ^ 2 = 1 / 3
        rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
            HasDerivAt (fun t : ℝ ↦ (2 * t - 1) ^ 3 / 6) ((2 * x - 1) ^ 2) x := by
          intro x _
          have hd := ((hasDerivAt_id x).const_mul 2 |>.sub_const 1).pow 3 |>.div_const 6
          convert hd using 1
          · ext t; simp
          · simp; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
        norm_num
      linarith
  · change ∫ x in Ioc (0 : ℝ) 1, 1 * (2 * x - 1) = 0
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hcont : Continuous (fun x : ℝ ↦ 1 * (2 * x - 1)) := by continuity
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ t ^ 2 - t) (1 * (2 * x - 1)) x := by
      intro x _
      have hd := (hasDerivAt_pow 2 x).sub (hasDerivAt_id x)
      convert hd using 1
      · ext t; simp
      · simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    norm_num
  · have hlin : l2Inner μ (fun x ↦ 3 * u 0 x - 5 * u 1 x) (u 0) = 3 := by
      change ∫ x in Ioc (0 : ℝ) 1, (3 * (1 : ℝ) - 5 * (2 * x - 1)) * 1 = 3
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      have hcont : Continuous (fun x : ℝ ↦ (3 * (1 : ℝ) - 5 * (2 * x - 1)) * 1) := by continuity
      have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ 8 * t - 5 * t ^ 2)
            ((3 * (1 : ℝ) - 5 * (2 * x - 1)) * 1) x := by
        intro x _
        have hd := ((hasDerivAt_id x).const_mul 8).sub ((hasDerivAt_pow 2 x).const_mul 5)
        convert hd using 1
        · ext t; simp
        · simp; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
      norm_num
    rw [orthoCoeff, hlin, hu0, div_one]

/-- Definition of formal symmetry (self-adjointness) of an operator $L$ on $C^2$ functions on $E$
satisfying homogeneous Dirichlet boundary conditions on $\partial D$ (`main.tex:150–155`). -/
def IsFormallySelfAdjointOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (D : Set E) (L : (E → ℝ) → (E → ℝ)) : Prop :=
  ∀ u v : E → ℝ, ContDiff ℝ 2 u → ContDiff ℝ 2 v →
    EqOn u 0 (frontier D) → EqOn v 0 (frontier D) →
      ∫ x in D, L u x * v x ∂μ = ∫ x in D, u x * L v x ∂μ

/-- Unfolding equivalence for `IsFormallySelfAdjointOn`. -/
@[local simp]
theorem isFormallySelfAdjointOn_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (D : Set E) (L : (E → ℝ) → (E → ℝ)) :
    IsFormallySelfAdjointOn μ D L ↔
      ∀ u v : E → ℝ, ContDiff ℝ 2 u → ContDiff ℝ 2 v →
        EqOn u 0 (frontier D) → EqOn v 0 (frontier D) →
          ∫ x in D, L u x * v x ∂μ = ∫ x in D, u x * L v x ∂μ := by rfl

/-- Uniform ellipticity and symmetry of a smooth second-order coefficient matrix $a_{ij}(x)$ on a
domain $U \subseteq E$, matching `main.tex:158–168`: $a_{ij}(x) = a_{ji}(x)$ and
$\lambda \|\xi\|^2 \le \sum_{i,j} a_{ij}(x)\xi_i\xi_j \le \Lambda \|\xi\|^2$ with $0 < \lambda$. -/
structure IsUniformlyEllipticMatrix {E : Type*} (n : ℕ) (U : Set E)
    (a : E → Fin n → Fin n → ℝ) (lam Lam : ℝ) : Prop where
  /-- Strictly positive lower ellipticity constant. -/
  lam_pos : 0 < lam
  /-- Upper ellipticity constant dominates lower ellipticity constant. -/
  lam_le_Lam : lam ≤ Lam
  /-- Pointwise symmetry $a_{ij}(x) = a_{ji}(x)$ on $U$ (`main.tex:162`). -/
  symm : ∀ x ∈ U, ∀ i j : Fin n, a x i j = a x j i
  /-- Uniform lower quadratic bound on $U$ (`main.tex:166`). -/
  lower_bound : ∀ x ∈ U, ∀ ξ : EuclideanSpace ℝ (Fin n),
    lam * ‖ξ‖ ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, a x i j * ξ i * ξ j
  /-- Uniform upper quadratic bound on $U$ (`main.tex:166`). -/
  upper_bound : ∀ x ∈ U, ∀ ξ : EuclideanSpace ℝ (Fin n),
    ∑ i : Fin n, ∑ j : Fin n, a x i j * ξ i * ξ j ≤ Lam * ‖ξ‖ ^ 2

/-- Every diagonal coefficient $a_{ii}(x)$ of a uniformly elliptic matrix lies in
$[\lambda, \Lambda]$. -/
theorem IsUniformlyEllipticMatrix.diag_mem_Icc {E : Type*} {n : ℕ} {U : Set E}
    {a : E → Fin n → Fin n → ℝ} {lam Lam : ℝ}
    (ha : IsUniformlyEllipticMatrix n U a lam Lam) {x : E} (hx : x ∈ U) (i : Fin n) :
    a x i i ∈ Icc lam Lam := by
  let e : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun k : Fin n ↦ if k = i then (1 : ℝ) else 0)
  have he (k : Fin n) : e k = if k = i then (1 : ℝ) else 0 := rfl
  have hnorm : ‖e‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ by positivity)]
    rw [Finset.sum_eq_single i]
    · simp [he]
    · intro k _ hki
      simp [he, hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hquad : (∑ p : Fin n, ∑ q : Fin n, a x p q * e p * e q) = a x i i := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp [he]
      · intro q _ hqi
        simp [he, hqi]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · intro p _ hpi
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      simp [he, hpi]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  refine ⟨?_, ?_⟩
  · have hlow := ha.lower_bound x hx e
    rw [hnorm, mul_one, hquad] at hlow
    exact hlow
  · have hupp := ha.upper_bound x hx e
    rw [hnorm, mul_one, hquad] at hupp
    exact hupp

/-- Trace bounds $n\lambda \le \sum_i a_{ii}(x) \le n\Lambda$ for a uniformly elliptic matrix. -/
theorem IsUniformlyEllipticMatrix.trace_mem_Icc {E : Type*} {n : ℕ} {U : Set E}
    {a : E → Fin n → Fin n → ℝ} {lam Lam : ℝ}
    (ha : IsUniformlyEllipticMatrix n U a lam Lam) {x : E} (hx : x ∈ U) :
    (∑ i : Fin n, a x i i) ∈ Icc ((n : ℝ) * lam) ((n : ℝ) * Lam) := by
  refine ⟨?_, ?_⟩
  · calc
      (n : ℝ) * lam = ∑ _i : Fin n, lam := by simp
      _ ≤ ∑ i : Fin n, a x i i := Finset.sum_le_sum fun i _ ↦ (ha.diag_mem_Icc hx i).1
  · calc
      ∑ i : Fin n, a x i i ≤ ∑ _i : Fin n, Lam :=
        Finset.sum_le_sum fun i _ ↦ (ha.diag_mem_Icc hx i).2
      _ = (n : ℝ) * Lam := by simp

/-- Non-vacuity witness for `IsUniformlyEllipticMatrix` in dimension $n + 2$: an anisotropic
position-dependent diagonal matrix $a_{ij}(x) = \delta_{ij} (1 + (i + 1) \sin^2 x_0)$ is uniformly
elliptic with $\lambda = 1$ and $\Lambda = n + 3$. -/
theorem exists_anisotropic_uniformlyEllipticMatrix (n : ℕ) :
    ∃ a : EuclideanSpace ℝ (Fin (n + 2)) → Fin (n + 2) → Fin (n + 2) → ℝ,
      IsUniformlyEllipticMatrix (n + 2) univ a 1 (n + 3 : ℝ) ∧
      ∃ x : EuclideanSpace ℝ (Fin (n + 2)), a x 0 0 ≠ a x 1 1 := by
  let a : EuclideanSpace ℝ (Fin (n + 2)) → Fin (n + 2) → Fin (n + 2) → ℝ :=
    fun x i j ↦ if i = j then 1 + ((i.val + 1 : ℕ) : ℝ) * Real.sin (x 0) ^ 2 else 0
  refine ⟨a, ?_, ?_⟩
  · refine ⟨by norm_num, by linarith [Nat.cast_nonneg (α := ℝ) n], ?_, ?_, ?_⟩
    · intro x _ i j
      by_cases hij : i = j
      · subst hij; rfl
      · have hji : j ≠ i := Ne.symm hij
        simp [a, hij, hji]
    · intro x _ ξ
      have hnorm : ‖ξ‖ ^ 2 = ∑ i : Fin (n + 2), ξ i ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ by positivity)]
        simp [Real.norm_eq_abs, sq_abs]
      rw [one_mul, hnorm]
      have hdiag :
          (∑ i : Fin (n + 2), ∑ j : Fin (n + 2), a x i j * ξ i * ξ j) =
            ∑ i : Fin (n + 2), (1 + ((i.val + 1 : ℕ) : ℝ) * Real.sin (x 0) ^ 2) * ξ i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · simp [a, sq]; ring
        · intro j _ hji
          have hij : i ≠ j := Ne.symm hji
          simp [a, hij]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hdiag]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hcoef : 1 ≤ 1 + ((i.val + 1 : ℕ) : ℝ) * Real.sin (x 0) ^ 2 :=
        le_add_of_nonneg_right (by positivity)
      nlinarith [sq_nonneg (ξ i)]
    · intro x _ ξ
      have hnorm : ‖ξ‖ ^ 2 = ∑ i : Fin (n + 2), ξ i ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ by positivity)]
        simp [Real.norm_eq_abs, sq_abs]
      rw [hnorm, Finset.mul_sum]
      have hdiag :
          (∑ i : Fin (n + 2), ∑ j : Fin (n + 2), a x i j * ξ i * ξ j) =
            ∑ i : Fin (n + 2), (1 + ((i.val + 1 : ℕ) : ℝ) * Real.sin (x 0) ^ 2) * ξ i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · simp [a, sq]; ring
        · intro j _ hji
          have hij : i ≠ j := Ne.symm hji
          simp [a, hij]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hdiag]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsin : Real.sin (x 0) ^ 2 ≤ 1 := Real.sin_sq_le_one (x 0)
      have hi_le : ((i.val + 1 : ℕ) : ℝ) ≤ (n + 2 : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt i.isLt
      have hcoef : 1 + ((i.val + 1 : ℕ) : ℝ) * Real.sin (x 0) ^ 2 ≤ (n + 3 : ℝ) := by
        nlinarith
      nlinarith [sq_nonneg (ξ i)]
  · let x0 : EuclideanSpace ℝ (Fin (n + 2)) :=
      WithLp.toLp 2 (fun k : Fin (n + 2) ↦ if k = 0 then Real.pi / 2 else 0)
    refine ⟨x0, ?_⟩
    have hx0 : x0 0 = Real.pi / 2 := rfl
    simp [a, hx0, Real.sin_pi_div_two]

/-- Angle parametrization $t \mapsto (\cos t, \sin t)$ of the unit circle in $\mathbb{R}^2$
(`main.tex:173`). -/
def unitCircleParam (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos t, Real.sin t]

/-- Every point of `unitCircleParam` lies on the unit circle $\|(\cos t, \sin t)\| = 1$
(`main.tex:173`). -/
@[local simp]
theorem norm_unitCircleParam (t : ℝ) : ‖unitCircleParam t‖ = 1 := by
  have hsq : ‖unitCircleParam t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ by positivity)]
    simp [unitCircleParam, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (unitCircleParam t)]

/-- Affine parametrization $t \mapsto a t + b$ of a line segment in $\mathbb{R}$
(`main.tex:174`). -/
def segmentParam (a b t : ℝ) : ℝ :=
  a * t + b

/-- Smoothness of `segmentParam` (`main.tex:174`). -/
theorem contDiff_segmentParam (a b : ℝ) : ContDiff ℝ ∞ (segmentParam a b) :=
  (contDiff_const.mul contDiff_id).add contDiff_const

end Preliminaries

/-! ### Section 2: Discrete spectral functional calculus vs. sign prescription -/

section SpectralCalculus

variable {α : Type*} [MeasurableSpace α]

/-- Finite modal spectral functional calculus
$f(\sqrt{-\Delta}) u = \sum_{k \in s} f(\sqrt{\lambda_k}) \langle u, \phi_k\rangle \phi_k$
associated with eigenvalues $\lambda_k$ and modes $\phi_k$ (`main.tex:204–206`). -/
def modalSpectralOp {ι : Type*} (s : Finset ι) (μ : Measure α)
    (lam : ι → ℝ) (phi : ι → α → ℝ) (f : ℝ → ℝ) (u : α → ℝ) (x : α) : ℝ :=
  ∑ k ∈ s, f (Real.sqrt (lam k)) * l2Inner μ u (phi k) * phi k x

/-- Unfolding identity for `modalSpectralOp`. -/
theorem modalSpectralOp_def {ι : Type*} (s : Finset ι) (μ : Measure α)
    (lam : ι → ℝ) (phi : ι → α → ℝ) (f : ℝ → ℝ) (u : α → ℝ) (x : α) :
    modalSpectralOp s μ lam phi f u x =
      ∑ k ∈ s, f (Real.sqrt (lam k)) * l2Inner μ u (phi k) * phi k x := by rfl

/-- The modal spectral square-root operator
$\sqrt{-\Delta}\,u = \sum_{k \in s} \sqrt{\lambda_k} \langle u, \phi_k\rangle \phi_k$
(`main.tex:204`). -/
def modalSqrtOp {ι : Type*} (s : Finset ι) (μ : Measure α)
    (lam : ι → ℝ) (phi : ι → α → ℝ) (u : α → ℝ) (x : α) : ℝ :=
  modalSpectralOp s μ lam phi id u x

/-- Unfolding identity for `modalSqrtOp`. -/
theorem modalSqrtOp_def {ι : Type*} (s : Finset ι) (μ : Measure α)
    (lam : ι → ℝ) (phi : ι → α → ℝ) (u : α → ℝ) (x : α) :
    modalSqrtOp s μ lam phi u x =
      ∑ k ∈ s, Real.sqrt (lam k) * l2Inner μ u (phi k) * phi k x := by
  simp [modalSqrtOp, modalSpectralOp]

/-- Substituting the identity $f(r) = r$ yields `modalSqrtOp` (`main.tex:203–204`). -/
@[local simp]
theorem modalSpectralOp_id_eq_modalSqrtOp {ι : Type*} (s : Finset ι) (μ : Measure α)
    (lam : ι → ℝ) (phi : ι → α → ℝ) (u : α → ℝ) (x : α) :
    modalSpectralOp s μ lam phi id u x = modalSqrtOp s μ lam phi u x := by rfl

/-- Substituting $f(r) = -r$ into $f(\sqrt{-\Delta})$ yields the negative $-\sqrt{-\Delta}$, not
$+\sqrt{-\Delta}$ (`main.tex:196–199` sign audit). -/
theorem modalSpectralOp_neg_id_eq_neg_modalSqrtOp {ι : Type*} (s : Finset ι) (μ : Measure α)
    (lam : ι → ℝ) (phi : ι → α → ℝ) (u : α → ℝ) (x : α) :
    modalSpectralOp s μ lam phi (fun r ↦ -r) u x = -modalSqrtOp s μ lam phi u x := by
  simp only [modalSpectralOp, modalSqrtOp, id_eq, neg_mul, Finset.sum_neg_distrib]

/-- Scalar homogeneity of the linear modal square-root operator `modalSqrtOp`, contrasting with
the $\tfrac{1}{2}$-homogeneity of the pointwise 2-radical operator of Section 3. -/
theorem modalSqrtOp_smul {ι : Type*} (s : Finset ι) (μ : Measure α)
    (lam : ι → ℝ) (phi : ι → α → ℝ) (c : ℝ) (u : α → ℝ) (x : α) :
    modalSqrtOp s μ lam phi (c • u) x = c * modalSqrtOp s μ lam phi u x := by
  simp only [modalSqrtOp, modalSpectralOp, id_eq, l2Inner_smul_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

end SpectralCalculus

/-! ### Section 3: The 2-radical Laplace operator on Riemannian manifolds and Euclidean spaces -/

section RadicalManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- **The 2-radical Laplace–Beltrami operator**
$\mathfrak{D} f(x) = \sqrt{|\mathrm{div}(\mathrm{grad}\,f)(x)|} = \sqrt{|\Delta_g f(x)|}$ on a
Riemannian manifold $(M, g)$ (`main.tex:256–260, 350`). -/
def radicalLaplaceBeltrami (f : M → ℝ) (x : M) : ℝ :=
  Real.sqrt |TauCeti.Manifold.laplaceBeltrami I f x|

/-- Unfolding identity expressing `radicalLaplaceBeltrami` via `laplaceBeltrami`. -/
theorem radicalLaplaceBeltrami_def (f : M → ℝ) (x : M) :
    radicalLaplaceBeltrami I f x = Real.sqrt |TauCeti.Manifold.laplaceBeltrami I f x| := by rfl

/-- Expression of `radicalLaplaceBeltrami` directly in terms of `divergence` and `mgradient`,
matching Definition 3.3 (`main.tex:258`). -/
theorem radicalLaplaceBeltrami_eq_sqrt_abs_divergence_mgradient (f : M → ℝ) (x : M) :
    radicalLaplaceBeltrami I f x =
      Real.sqrt |TauCeti.Manifold.divergence I (TauCeti.Manifold.mgradient I f) x| := by
  rw [radicalLaplaceBeltrami, TauCeti.Manifold.laplaceBeltrami_def]

/-- Pointwise nonnegativity $\mathfrak{D} f(x) \ge 0$ (`main.tex:258`). -/
theorem radicalLaplaceBeltrami_nonneg (f : M → ℝ) (x : M) :
    0 ≤ radicalLaplaceBeltrami I f x :=
  Real.sqrt_nonneg _

/-- Exact square law $(\mathfrak{D} f(x))^2 = |\Delta_g f(x)|$. -/
@[local simp]
theorem radicalLaplaceBeltrami_sq (f : M → ℝ) (x : M) :
    radicalLaplaceBeltrami I f x ^ 2 = |TauCeti.Manifold.laplaceBeltrami I f x| :=
  Real.sq_sqrt (abs_nonneg _)

/-- Vanishing of `radicalLaplaceBeltrami` on constant functions. -/
@[local simp]
theorem radicalLaplaceBeltrami_const (c : ℝ) (x : M) :
    radicalLaplaceBeltrami I (fun _ : M ↦ c) x = 0 := by
  simp [radicalLaplaceBeltrami, TauCeti.Manifold.laplaceBeltrami_const]

/-- Vanishing of `radicalLaplaceBeltrami` on the zero function. -/
@[local simp]
theorem radicalLaplaceBeltrami_zero (x : M) :
    radicalLaplaceBeltrami I (0 : M → ℝ) x = 0 := by
  simp [radicalLaplaceBeltrami, TauCeti.Manifold.laplaceBeltrami_zero]

/-- Harmonic kernel characterization: $\mathfrak{D} f(x) = 0 \iff \Delta_g f(x) = 0$. -/
@[local simp]
theorem radicalLaplaceBeltrami_eq_zero_iff {f : M → ℝ} {x : M} :
    radicalLaplaceBeltrami I f x = 0 ↔ TauCeti.Manifold.laplaceBeltrami I f x = 0 := by
  rw [radicalLaplaceBeltrami, Real.sqrt_eq_zero (abs_nonneg _), abs_eq_zero]

/-- Evenness (sign invariance) of `radicalLaplaceBeltrami` on $C^2$ functions:
$\mathfrak{D}(-f)(x) = \mathfrak{D}f(x)$. -/
theorem radicalLaplaceBeltrami_neg {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) (x : M) :
    radicalLaplaceBeltrami I (-f) x = radicalLaplaceBeltrami I f x := by
  rw [radicalLaplaceBeltrami, TauCeti.Manifold.laplaceBeltrami_neg I hf x, abs_neg,
    ← radicalLaplaceBeltrami]

/-- Exact $\tfrac{1}{2}$-homogeneity of `radicalLaplaceBeltrami` on $C^2$ functions:
$\mathfrak{D}(c \cdot f)(x) = \sqrt{|c|} \, \mathfrak{D} f(x)$. -/
theorem radicalLaplaceBeltrami_smul (c : ℝ) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) (x : M) :
    radicalLaplaceBeltrami I (c • f) x = Real.sqrt |c| * radicalLaplaceBeltrami I f x := by
  rw [radicalLaplaceBeltrami, TauCeti.Manifold.laplaceBeltrami_smul I c hf x, abs_mul,
    Real.sqrt_mul (abs_nonneg c), ← radicalLaplaceBeltrami]

/-- Squared subadditivity
$(\mathfrak{D}(f + h)(x))^2 \le (\mathfrak{D}f(x))^2 + (\mathfrak{D}h(x))^2$ for $C^2$ functions
on a Riemannian manifold. -/
theorem radicalLaplaceBeltrami_add_sq_le {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hh : ContMDiff I 𝓘(ℝ) 2 h) (x : M) :
    radicalLaplaceBeltrami I (f + h) x ^ 2 ≤
      radicalLaplaceBeltrami I f x ^ 2 + radicalLaplaceBeltrami I h x ^ 2 := by
  rw [radicalLaplaceBeltrami_sq, radicalLaplaceBeltrami_sq, radicalLaplaceBeltrami_sq,
    TauCeti.Manifold.laplaceBeltrami_add I hf hh x]
  exact abs_add_le _ _

/-- Pointwise subadditivity $\mathfrak{D}(f + h)(x) \le \mathfrak{D}f(x) + \mathfrak{D}h(x)$ for
$C^2$ functions on a Riemannian manifold (genuine nonlinear replacement for `main.tex:264`). -/
theorem radicalLaplaceBeltrami_add_le {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hh : ContMDiff I 𝓘(ℝ) 2 h) (x : M) :
    radicalLaplaceBeltrami I (f + h) x ≤
      radicalLaplaceBeltrami I f x + radicalLaplaceBeltrami I h x := by
  rw [radicalLaplaceBeltrami, TauCeti.Manifold.laplaceBeltrami_add I hf hh x]
  exact sqrt_abs_add_le _ _

/-- Reverse triangle inequality $|\mathfrak{D}f(x) - \mathfrak{D}h(x)| \le \mathfrak{D}(f - h)(x)$
for $C^2$ functions on a Riemannian manifold. -/
theorem abs_radicalLaplaceBeltrami_sub_le {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hh : ContMDiff I 𝓘(ℝ) 2 h) (x : M) :
    |radicalLaplaceBeltrami I f x - radicalLaplaceBeltrami I h x| ≤
      radicalLaplaceBeltrami I (f - h) x := by
  rw [radicalLaplaceBeltrami, radicalLaplaceBeltrami,
    radicalLaplaceBeltrami, TauCeti.Manifold.laplaceBeltrami_sub I hf hh x]
  exact abs_sqrt_abs_sub_sqrt_abs_le _ _

/-- Sharp pointwise characterization of additivity: for $C^2$ functions $f, h$ on $(M, g)$,
$\mathfrak{D}(f + h)(x) = \mathfrak{D}f(x) + \mathfrak{D}h(x)$ holds if and only if
$\Delta_g f(x) = 0$ or $\Delta_g h(x) = 0$. -/
theorem radicalLaplaceBeltrami_add_eq_add_iff {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hh : ContMDiff I 𝓘(ℝ) 2 h) (x : M) :
    radicalLaplaceBeltrami I (f + h) x =
        radicalLaplaceBeltrami I f x + radicalLaplaceBeltrami I h x ↔
      TauCeti.Manifold.laplaceBeltrami I f x = 0 ∨
        TauCeti.Manifold.laplaceBeltrami I h x = 0 := by
  rw [radicalLaplaceBeltrami, TauCeti.Manifold.laplaceBeltrami_add I hf hh x,
    radicalLaplaceBeltrami, radicalLaplaceBeltrami]
  exact sqrt_abs_add_eq_add_iff _ _

/-- Squared Leibniz bound for the product of two $C^2$ functions on $(M, g)$ (genuine nonlinear
replacement for `main.tex:266`):
$(\mathfrak{D}(fh))^2 \le |f|(\mathfrak{D}h)^2 + 2|\langle \nabla f, \nabla h\rangle|
+ |h|(\mathfrak{D}f)^2$. -/
theorem radicalLaplaceBeltrami_mul_sq_le {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hh : ContMDiff I 𝓘(ℝ) 2 h) (x : M) :
    radicalLaplaceBeltrami I (f * h) x ^ 2 ≤
      |f x| * radicalLaplaceBeltrami I h x ^ 2 +
        2 * |inner ℝ (TauCeti.Manifold.mgradient I f x) (TauCeti.Manifold.mgradient I h x)| +
        |h x| * radicalLaplaceBeltrami I f x ^ 2 := by
  rw [radicalLaplaceBeltrami_sq, radicalLaplaceBeltrami_sq, radicalLaplaceBeltrami_sq,
    TauCeti.Manifold.laplaceBeltrami_mul I hf hh x]
  have h1 := abs_add_le
    (f x * TauCeti.Manifold.laplaceBeltrami I h x +
      2 * inner ℝ (TauCeti.Manifold.mgradient I f x) (TauCeti.Manifold.mgradient I h x))
    (h x * TauCeti.Manifold.laplaceBeltrami I f x)
  have h2 := abs_add_le
    (f x * TauCeti.Manifold.laplaceBeltrami I h x)
    (2 * inner ℝ (TauCeti.Manifold.mgradient I f x) (TauCeti.Manifold.mgradient I h x))
  rw [abs_mul] at h1
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h2
  linarith

/-- Global continuity of `radicalLaplaceBeltrami I f` for every $C^2$ function $f$ on $(M, g)$. -/
theorem continuous_radicalLaplaceBeltrami {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    Continuous (radicalLaplaceBeltrami I f) :=
  Real.continuous_sqrt.comp (continuous_abs.comp (TauCeti.Manifold.continuous_laplaceBeltrami hf))

/-- Even though `radicalLaplaceBeltrami` is nonlinear, its kernel on $C^2(M)$ coincides with the
harmonic subspace and therefore forms a genuine real `Submodule` of `M → ℝ`. -/
def radicalHarmonicSubmodule : Submodule ℝ (M → ℝ) where
  carrier := {f : M → ℝ | ContMDiff I 𝓘(ℝ) 2 f ∧ ∀ x : M, radicalLaplaceBeltrami I f x = 0}
  add_mem' := by
    rintro f h ⟨hf, hf0⟩ ⟨hh, hh0⟩
    refine ⟨hf.add hh, fun x ↦ ?_⟩
    have hf0' : TauCeti.Manifold.laplaceBeltrami I f x = 0 :=
      (radicalLaplaceBeltrami_eq_zero_iff I).mp (hf0 x)
    have hh0' : TauCeti.Manifold.laplaceBeltrami I h x = 0 :=
      (radicalLaplaceBeltrami_eq_zero_iff I).mp (hh0 x)
    rw [radicalLaplaceBeltrami_eq_zero_iff,
      TauCeti.Manifold.laplaceBeltrami_add I hf hh x, hf0', hh0', add_zero]
  zero_mem' := ⟨contMDiff_const, fun x ↦ radicalLaplaceBeltrami_zero I x⟩
  smul_mem' := by
    rintro c f ⟨hf, hf0⟩
    refine ⟨(contMDiff_const (I := I) (I' := 𝓘(ℝ)) (c := c)).smul hf, fun x ↦ ?_⟩
    rw [radicalLaplaceBeltrami_smul I c hf x, hf0 x, mul_zero]

/-- Membership characterization for `radicalHarmonicSubmodule`. -/
@[local simp]
theorem mem_radicalHarmonicSubmodule_iff {f : M → ℝ} :
    f ∈ radicalHarmonicSubmodule I ↔
      ContMDiff I 𝓘(ℝ) 2 f ∧ ∀ x : M, TauCeti.Manifold.laplaceBeltrami I f x = 0 := by
  simp [radicalHarmonicSubmodule]

end RadicalManifold

/-! ### Flat Euclidean and one-dimensional specializations and compatibility bridges -/

section RadicalEuclidean

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The flat Euclidean 2-radical Laplacian** $\mathfrak{D} f(x) = \sqrt{|\Delta f(x)|}$ on a
finite-dimensional real inner-product space $F$ (`main.tex:258, 350`). -/
def radicalLaplacian (f : F → ℝ) (x : F) : ℝ :=
  Real.sqrt |Δ f x|

/-- Unfolding identity for `radicalLaplacian`. -/
theorem radicalLaplacian_def (f : F → ℝ) (x : F) :
    radicalLaplacian f x = Real.sqrt |Δ f x| := by rfl

/-- Exact compatibility between `radicalLaplaceBeltrami` on the model Riemannian space `𝓘(ℝ, F)`
and `radicalLaplacian` for every $C^2$ function $f : F \to \mathbb{R}$. -/
theorem radicalLaplaceBeltrami_modelSpace_eq {f : F → ℝ} (hf : ContDiff ℝ 2 f) (x : F) :
    radicalLaplaceBeltrami 𝓘(ℝ, F) f x = radicalLaplacian f x := by
  rw [radicalLaplaceBeltrami, TauCeti.Manifold.laplaceBeltrami_eq_laplacian hf x, radicalLaplacian]

/-- Nonnegativity of `radicalLaplacian`. -/
theorem radicalLaplacian_nonneg (f : F → ℝ) (x : F) :
    0 ≤ radicalLaplacian f x :=
  Real.sqrt_nonneg _

/-- Square identity $(\mathfrak{D} f(x))^2 = |\Delta f(x)|$ on Euclidean space. -/
@[local simp]
theorem radicalLaplacian_sq (f : F → ℝ) (x : F) :
    radicalLaplacian f x ^ 2 = |Δ f x| :=
  Real.sq_sqrt (abs_nonneg _)

/-- Vanishing of `radicalLaplacian` on constant functions. -/
@[local simp]
theorem radicalLaplacian_const (c : ℝ) (x : F) :
    radicalLaplacian (fun _ : F ↦ c) x = 0 := by
  simp [radicalLaplacian, InnerProductSpace.laplacian_const]

/-- Harmonic kernel equivalence on Euclidean space: $\mathfrak{D} f(x) = 0 \iff \Delta f(x) = 0$. -/
@[local simp]
theorem radicalLaplacian_eq_zero_iff {f : F → ℝ} {x : F} :
    radicalLaplacian f x = 0 ↔ Δ f x = 0 := by
  rw [radicalLaplacian, Real.sqrt_eq_zero (abs_nonneg _), abs_eq_zero]

/-- Exact $\tfrac{1}{2}$-homogeneity of `radicalLaplacian` at any $C^2$ point $x$:
$\mathfrak{D}(c \cdot f)(x) = \sqrt{|c|} \, \mathfrak{D} f(x)$. -/
theorem radicalLaplacian_smul (c : ℝ) {f : F → ℝ} {x : F} (hf : ContDiffAt ℝ 2 f x) :
    radicalLaplacian (c • f) x = Real.sqrt |c| * radicalLaplacian f x := by
  rw [radicalLaplacian, InnerProductSpace.laplacian_smul c hf, smul_eq_mul, abs_mul,
    Real.sqrt_mul (abs_nonneg c), ← radicalLaplacian]

/-- Pointwise subadditivity $\mathfrak{D}(f + h)(x) \le \mathfrak{D}f(x) + \mathfrak{D}h(x)$ at
any $C^2$ point $x \in F$. -/
theorem radicalLaplacian_add_le {f h : F → ℝ} {x : F}
    (hf : ContDiffAt ℝ 2 f x) (hh : ContDiffAt ℝ 2 h x) :
    radicalLaplacian (f + h) x ≤ radicalLaplacian f x + radicalLaplacian h x := by
  rw [radicalLaplacian, hf.laplacian_add hh]
  exact sqrt_abs_add_le _ _

/-- Explicit value of `radicalLaplacian` on $y \mapsto \|y\|^2$: at every $x \in F$,
$\mathfrak{D}(\|\cdot\|^2)(x) = \sqrt{2 \dim_{\mathbb{R}} F}$. -/
@[local simp]
theorem radicalLaplacian_norm_sq (x : F) :
    radicalLaplacian (fun y : F ↦ ‖y‖ ^ 2) x = Real.sqrt (2 * Module.finrank ℝ F) := by
  have h := radicalLaplaceBeltrami_modelSpace_eq (contDiff_norm_sq ℝ (E := F) (n := 2)) x
  rw [← h, radicalLaplaceBeltrami, TauCeti.Manifold.laplaceBeltrami_norm_sq x,
    abs_of_nonneg (by positivity)]

end RadicalEuclidean

section Radical1D

/-- **The one-dimensional 2-radical Laplacian** $\mathfrak{D} f(x) = \sqrt{|f''(x)|}$ used in
one-dimensional boundary-value specializations (`main.tex:470–518`). -/
def radicalLaplacian1D (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.sqrt |iteratedDeriv 2 f x|

/-- Unfolding identity for `radicalLaplacian1D`. -/
theorem radicalLaplacian1D_def (f : ℝ → ℝ) (x : ℝ) :
    radicalLaplacian1D f x = Real.sqrt |iteratedDeriv 2 f x| := by rfl

/-- Exact agreement between `radicalLaplacian` on $\mathbb{R}$ and `radicalLaplacian1D` at every
point $x \in \mathbb{R}$, without extra hypotheses. -/
@[local simp]
theorem radicalLaplacian_real_eq_1D (f : ℝ → ℝ) (x : ℝ) :
    radicalLaplacian f x = radicalLaplacian1D f x := by
  rw [radicalLaplacian, InnerProductSpace.laplacian_eq_iteratedDeriv_real, radicalLaplacian1D]

/-- Expressing `radicalLaplacian1D` via `deriv (deriv f) x`. -/
theorem radicalLaplacian1D_eq_sqrt_abs_deriv_deriv (f : ℝ → ℝ) (x : ℝ) :
    radicalLaplacian1D f x = Real.sqrt |deriv (deriv f) x| := by
  rw [radicalLaplacian1D, iteratedDeriv_succ, iteratedDeriv_one]

/-- Nonnegativity of `radicalLaplacian1D`. -/
theorem radicalLaplacian1D_nonneg (f : ℝ → ℝ) (x : ℝ) :
    0 ≤ radicalLaplacian1D f x :=
  Real.sqrt_nonneg _

/-- Square identity $(\mathfrak{D} f(x))^2 = |f''(x)|$ in dimension $1$. -/
@[local simp]
theorem radicalLaplacian1D_sq (f : ℝ → ℝ) (x : ℝ) :
    radicalLaplacian1D f x ^ 2 = |iteratedDeriv 2 f x| :=
  Real.sq_sqrt (abs_nonneg _)

/-- Harmonic kernel equivalence in dimension $1$: $\mathfrak{D} f(x) = 0 \iff f''(x) = 0$. -/
@[local simp]
theorem radicalLaplacian1D_eq_zero_iff {f : ℝ → ℝ} {x : ℝ} :
    radicalLaplacian1D f x = 0 ↔ iteratedDeriv 2 f x = 0 := by
  rw [radicalLaplacian1D, Real.sqrt_eq_zero (abs_nonneg _), abs_eq_zero]

/-- Exact $\tfrac{1}{2}$-homogeneity of `radicalLaplacian1D` for all functions
$f : \mathbb{R} \to \mathbb{R}$ and scalars $c \in \mathbb{R}$. -/
theorem radicalLaplacian1D_smul (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    radicalLaplacian1D (c • f) x = Real.sqrt |c| * radicalLaplacian1D f x := by
  rw [radicalLaplacian1D, iteratedDeriv_const_smul_field c f, smul_eq_mul, abs_mul,
    Real.sqrt_mul (abs_nonneg c), ← radicalLaplacian1D]

/-- Explicit non-vacuity witness for `radicalLaplaceBeltrami_add_le` and strict inequality
$\mathfrak{D}(f + h)(0) < \mathfrak{D}f(0) + \mathfrak{D}h(0)$ on
`EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem exists_strict_subadditivity_witness (n : ℕ) :
    ∃ f h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ h ∧
      radicalLaplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (f + h) 0 <
        radicalLaplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) f 0 +
          radicalLaplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) h 0 := by
  let f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y ↦ ‖y‖ ^ 2
  refine ⟨f, f, contDiff_norm_sq ℝ, contDiff_norm_sq ℝ, ?_⟩
  have hf2 : ContDiff ℝ 2 f := contDiff_norm_sq ℝ
  have hsum_eq : f + f = (2 : ℝ) • f := by
    ext y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h2f : ContDiff ℝ 2 ((2 : ℝ) • f) := (contDiff_const (c := (2 : ℝ))).smul hf2
  rw [hsum_eq, radicalLaplaceBeltrami_modelSpace_eq h2f 0,
    radicalLaplaceBeltrami_modelSpace_eq hf2 0,
    radicalLaplacian_smul (2 : ℝ) hf2.contDiffAt, radicalLaplacian_norm_sq 0]
  have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 :=
    finrank_euclideanSpace_fin
  rw [hrank]
  have hpos : 0 < Real.sqrt (2 * ((n + 1 : ℕ) : ℝ)) := by
    apply Real.sqrt_pos.mpr
    positivity
  have hlt : Real.sqrt |(2 : ℝ)| < 2 := by
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hsq : Real.sqrt 2 ^ 2 < (2 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]
  nlinarith

end Radical1D

end Papers.arxiv_2303_11605
